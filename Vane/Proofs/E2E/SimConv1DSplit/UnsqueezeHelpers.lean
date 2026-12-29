module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimConv1DSplit.Shared
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
public import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# SimConv1DSplit.UnsqueezeHelpers (`Vane.Proofs.E2E.SimConv1DSplit.UnsqueezeHelpers`)

Helpers for `Unsqueeze`/`Squeeze` via `emitReshapeBridged`, split from `SimConv1DSplit`.
-/

namespace Vane.Proofs.E2E

open Vane.Float16
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 5. `Unsqueeze` (`lowerUnsqueeze_sim`) & `Squeeze` (`lowerSqueeze_sim`)
-- ============================================================================

private theorem insertSortedNat_mem (x a : Nat) (xs : List Nat) :
    a ∈ insertSortedNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    unfold insertSortedNat
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

private theorem insertSortedNat_length (x : Nat) (xs : List Nat) :
    (insertSortedNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedNat
    split
    · rfl
    · simp [ih]

private theorem insertSortedNat_nodup {x : Nat} {xs : List Nat}
    (hx : x ∉ xs) (hNd : xs.Nodup) : (insertSortedNat x xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons y ys ih =>
    obtain ⟨hyNot, hYsNd⟩ := List.nodup_cons.mp hNd
    have hxNeY : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxNotYs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertSortedNat
    split
    · exact List.nodup_cons.mpr ⟨hx, hNd⟩
    · refine List.nodup_cons.mpr ⟨fun hIn => ?_, ih hxNotYs hYsNd⟩
      rcases (insertSortedNat_mem x y ys).mp hIn with hEq | hInYs
      · exact hxNeY hEq.symm
      · exact hyNot hInYs

private theorem normalizeSortUniqueAxesAux_props {opName : String} {rank : Nat}
    {seen res : List Nat} {raw : List Int}
    (hSeenNd : seen.Nodup)
    (hSeenLt : ∀ a ∈ seen, a < rank)
    (hOk : normalizeSortUniqueAxesAux opName rank seen raw = .ok res) :
    res.Nodup ∧ (∀ a ∈ res, a < rank) ∧ res.length = seen.length + raw.length := by
  induction raw generalizing seen with
  | nil =>
    unfold normalizeSortUniqueAxesAux at hOk
    cases hOk
    exact ⟨hSeenNd, hSeenLt, by simp⟩
  | cons aRaw rest ih =>
    unfold normalizeSortUniqueAxesAux at hOk
    dsimp only at hOk
    by_cases hBad : ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) < 0 ||
        (if aRaw < 0 then aRaw + (rank : Int) else aRaw) >= (rank : Int)) = true
    · simp [hBad] at hOk
    · have hBadF : (decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) < 0) ||
          decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) ≥ (rank : Int))) = false :=
        Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBadF
      by_cases hDup : seen.contains (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat = true
      · simp only [hDup, ↓reduceIte] at hOk; cases hOk
      · have hDupF : seen.contains (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat = false :=
          Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hOk
        have hNotMem : (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat ∉ seen := fun hIn =>
          hDup (List.contains_iff_mem.mpr hIn)
        have hAxLt : (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat < rank := by omega
        have hInsNd := insertSortedNat_nodup hNotMem hSeenNd
        have hInsLt : ∀ a ∈ insertSortedNat (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat seen, a < rank := by
          intro a ha
          rcases (insertSortedNat_mem _ _ _).mp ha with rfl | hM
          · exact hAxLt
          · exact hSeenLt a hM
        obtain ⟨hNd, hLt, hLen⟩ := ih hInsNd hInsLt hOk
        refine ⟨hNd, hLt, ?_⟩
        rw [hLen, insertSortedNat_length]
        simp; omega

private theorem filter_range_step_mem {idx rem : Nat} {axes : List Nat}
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
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ idx := fun h => hHdNot (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a <;> by_cases h2 : a < idx + 1 + rem <;> simp [h1, h2] <;> omega
      have hT : (decide (idx ≤ idx) && decide (idx < idx + (rem + 1))) = true := by
        simp
      have hF : (decide (idx + 1 ≤ idx) && decide (idx < idx + 1 + rem)) = false := by
        have hN : ¬(idx + 1 ≤ idx) := by omega
        simp [hN]
      simp only [List.filter_cons, hT, hF, ↓reduceIte, Bool.false_eq_true, List.length_cons, hEqTail]
    · have hNe : hd ≠ idx := fun h => hHdNot (h ▸ hInTl)
      have hSame : (decide (idx ≤ hd) && decide (hd < idx + (rem + 1))) =
          (decide (idx + 1 ≤ hd) && decide (hd < idx + 1 + rem)) := by
        by_cases h1 : idx + 1 ≤ hd <;> by_cases h2 : hd < idx + 1 + rem <;> simp [h1, h2] <;> omega
      simp only [List.filter_cons, hSame]
      split
      · simp only [List.length_cons, ih hTlNd hInTl]
      · exact ih hTlNd hInTl

private theorem filter_nodup_range_le (l : List Nat) (lo n : Nat) (hNd : l.Nodup) :
    (l.filter (fun a => decide (lo ≤ a) && decide (a < lo + n))).length ≤ n := by
  induction n generalizing lo with
  | zero =>
    have hEmpty : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a _; simp
    rw [hEmpty]; exact Nat.zero_le 0
  | succ n' ihn =>
    by_cases hLo : lo ∈ l
    · rw [filter_range_step_mem (rem := n') hNd hLo]
      exact Nat.succ_le_succ (ihn (lo + 1))
    · have hEq : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + (n' + 1))) =
          l.filter (fun a => decide (lo + 1 ≤ a) && decide (a < lo + 1 + n')) := by
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ lo := fun h => hLo (h ▸ ha)
        by_cases h1 : lo + 1 ≤ a <;> by_cases h2 : a < lo + 1 + n' <;> simp [h1, h2] <;> omega
      rw [hEq]
      exact Nat.le_trans (ihn (lo + 1)) (Nat.le_succ _)

private theorem shapeProd_insertUnitAxesAux (idx : Nat) (axes : List Nat) (rem : Nat)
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
      have hStep := filter_range_step_mem (rem := rem) hNd hMem
      have hCnt' : (axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem))).length +
          inDims.length = rem := by omega
      simp only [shapeProd, Nat.one_mul]
      exact ih (idx + 1) inDims hCnt'
    · have hContF : axes.contains idx = false := Bool.eq_false_iff.mpr hCont
      simp only [hContF, Bool.false_eq_true, ↓reduceIte]
      have hNotMem : idx ∉ axes := fun h => hCont (List.contains_iff_mem.mpr h)
      have hFiltEq : axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1))) =
          axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem)) := by
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ idx := fun h => hNotMem (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a <;> by_cases h2 : a < idx + 1 + rem <;> simp [h1, h2] <;> omega
      rw [hFiltEq] at hCnt
      have hLenLe := filter_nodup_range_le axes (idx + 1) rem hNd
      cases inDims with
      | nil => simp at hCnt; omega
      | cons d ds =>
        simp only [List.length_cons] at hCnt
        simp only [shapeProd]
        rw [ih (idx + 1) ds (by omega)]

private theorem shapeProd_dropAxesFromShapeAux_units (idx : Nat) (axes sh : List Nat)
    (hUnits : ∀ a ∈ axes, idx ≤ a → sh.getD (a - idx) 0 = 1) :
    shapeProd (dropAxesFromShapeAux idx axes sh) = shapeProd sh := by
  induction sh generalizing idx with
  | nil => rfl
  | cons d ds ih =>
    unfold dropAxesFromShapeAux
    have hNext : ∀ a ∈ axes, idx + 1 ≤ a → ds.getD (a - (idx + 1)) 0 = 1 := by
      intro a ha hLe
      have hCur := hUnits a ha (by omega)
      have hSub : a - idx = (a - (idx + 1)) + 1 := by omega
      rw [hSub] at hCur
      exact hCur
    by_cases hCont : axes.contains idx = true
    · simp only [hCont, ↓reduceIte]
      have hD1 : d = 1 := by
        have hCur := hUnits idx (List.contains_iff_mem.mp hCont) (Nat.le_refl _)
        simpa using hCur
      rw [ih (idx + 1) hNext, hD1]; simp [shapeProd]
    · have hContF : axes.contains idx = false := Bool.eq_false_iff.mpr hCont
      simp only [hContF, Bool.false_eq_true, ↓reduceIte, shapeProd]
      rw [ih (idx + 1) hNext]

private theorem shapeProd_filter_ne_one (sh : List Nat) :
    shapeProd (sh.filter (· != 1)) = shapeProd sh := by
  induction sh with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filter_cons]
    by_cases h1 : (d != 1) = true
    · simp only [h1, ↓reduceIte, shapeProd, ih]
    · have h1F : (d != 1) = false := Bool.eq_false_iff.mpr h1
      have hEq1 : d = 1 := by simpa [bne_eq_false_iff_eq] using h1F
      rw [h1F]; simp only [Bool.false_eq_true, ↓reduceIte, ih, hEq1, shapeProd, Nat.one_mul]

theorem evalReshape_of_shapeProd
    {x : TensorVal UInt16} {outShape : List Nat}
    (hOutPos : outShape.all (· > 0) = true)
    (hProd : shapeProd outShape = shapeProd x.shape) :
    ∃ y : TensorVal UInt16,
      evalReshape outShape.toArray x = some y ∧
      y.shape = outShape ∧
      evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal x) =
        some (liftOnnxToCoreTensorVal y) ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  let y : TensorVal UInt16 := {
    shape := outShape
    data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
  }
  have hEval : evalReshape outShape.toArray x = some y := by
    unfold evalReshape
    have hProdA : shapeProd outShape.toArray.toList = shapeProd x.shape := by simpa using hProd
    simp only [dite_eq_left hProdA, array_all_pos_of_list hOutPos, ↓reduceIte]
    rfl
  have hCorePos : (onnxShapeToCoreShape outShape).all (· > 0) = true :=
    onnxShapeToCoreShape_all_pos hOutPos
  have hCoreProd : shapeProd (onnxShapeToCoreShape outShape).toArray.toList =
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    simp only [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hProd]
  have hEvalCore : evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal x) =
      some (liftOnnxToCoreTensorVal y) := by
    unfold evalReshape
    simp only [dite_eq_left hCoreProd, array_all_pos_of_list hCorePos, ↓reduceIte]
    rfl
  exact ⟨y, hEval, rfl, hEvalCore, fun hNN idx => hNN _⟩

theorem resolveOnnxUnsqueezeShape_props {inShape outShape : List Nat} {axesVals : Array Int}
    (h : resolveOnnxUnsqueezeShape inShape axesVals = .ok outShape) :
    (onnxShapeToDims? outShape).isSome = true ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape = shapeProd inShape := by
  unfold resolveOnnxUnsqueezeShape at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨sortedAxes, hSort, h4⟩ := except_bind_ok h3
  obtain ⟨hOutDimsNone, hPure⟩ := except_ite_throw_ok h4
  cases hPure
  obtain ⟨dOut, hDOut⟩ : ∃ d, onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) = some d := by
    cases hD : onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) with
    | none => rw [hD] at hOutDimsNone; cases hOutDimsNone
    | some d => exact ⟨d, rfl⟩
  obtain ⟨hNd, hLt, hLen⟩ :=
    normalizeSortUniqueAxesAux_props List.nodup_nil (fun _ h => by cases h) hSort
  have hFiltAll : sortedAxes.filter (fun a => decide (0 ≤ a) && decide (a < 0 + (inShape.length + axesVals.size))) = sortedAxes := by
    rw [List.filter_eq_self]
    intro a ha
    have := hLt a ha
    simp; omega
  have hProd : shapeProd (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) = shapeProd inShape := by
    apply shapeProd_insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape hNd
    rw [hFiltAll, hLen]
    simp; omega
  exact ⟨by rw [hDOut]; rfl, onnxShapeToDims?_all_pos hDOut, hProd⟩

theorem resolveOnnxSqueezeShape_props {inShape outShape : List Nat}
    {axesVals? : Option (Array Int)}
    (h : resolveOnnxSqueezeShape inShape axesVals? = .ok outShape) :
    (onnxShapeToDims? outShape).isSome = true ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape = shapeProd inShape := by
  unfold resolveOnnxSqueezeShape at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  have hFinish : ∀ cand : List Nat,
      (do
        if cand.length < 2 || cand.length > 4 then
          throw s!"Squeeze: output rank {cand.length} out of supported range [2, 4] for shape {cand}"
        if (onnxShapeToDims? cand).isNone then
          throw s!"Squeeze: unsupported output shape {cand}"
        pure cand) = Except.ok outShape →
      cand = outShape ∧ (onnxShapeToDims? outShape).isSome = true ∧ outShape.all (· > 0) = true := by
    intro cand hc
    obtain ⟨_, hc⟩ := except_ite_throw_ok hc
    obtain ⟨hNone, hP⟩ := except_ite_throw_ok hc
    cases hP
    obtain ⟨dOut, hDOut⟩ : ∃ d, onnxShapeToDims? outShape = some d := by
      cases hD : onnxShapeToDims? outShape with
      | none => rw [hD] at hNone; cases hNone
      | some d => exact ⟨d, rfl⟩
    exact ⟨rfl, by rw [hDOut]; rfl, onnxShapeToDims?_all_pos hDOut⟩
  cases axesVals? with
  | none =>
    dsimp only at h1
    obtain ⟨rfl, hDims, hPos⟩ := hFinish (inShape.filter (· != 1)) (by simpa [bind, Except.bind, pure, Except.pure] using h1)
    exact ⟨hDims, hPos, shapeProd_filter_ne_one inShape⟩
  | some axesVals =>
    dsimp only at h1
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨sortedAxes, hSort, h3⟩ := except_bind_ok h2
    obtain ⟨hAll1Neg, h4⟩ := except_ite_throw_ok h3
    obtain ⟨rfl, hDims, hPos⟩ := hFinish (dropAxesFromShapeAux 0 sortedAxes inShape)
      (by simpa [bind, Except.bind, pure, Except.pure] using h4)
    have hAll1 : sortedAxes.all (fun a => inShape.getD a 0 == 1) = true := by
      simpa only [Bool.not_eq_false'] using hAll1Neg
    have hUnits : ∀ a ∈ sortedAxes, 0 ≤ a → inShape.getD (a - 0) 0 = 1 := by
      intro a ha _
      simpa [Nat.sub_zero] using List.all_eq_true.mp hAll1 a ha
    exact ⟨hDims, hPos, shapeProd_dropAxesFromShapeAux_units 0 sortedAxes inShape hUnits⟩

/-- Shared `emitReshapeBridged` + `lowerOnnxNodeResult_single` tail for single-input shape-only
    ops (`Unsqueeze`, `Squeeze`). -/
theorem lowerReshapeBridged_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {opName : String} {nd : OnnxNode} {inVid : ValueId} {inShape outShape : List Nat}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hInAct : lookupActivation opName mp nd.inputs[0]! = .ok (inVid, inShape))
    (hNotDupMp : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hOutProps : (onnxShapeToDims? outShape).isSome = true ∧
      outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape)
    (hTail :
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let coreInSh := onnxShapeToCoreShape inShape
       let coreOutSh := onnxShapeToCoreShape outShape
       let (nvR, outVidR, ndsR) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
       pure (nvR, (nd.outputs[0]!, outVidR, outShape, false) :: mp, ndsR) :
         Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))) = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEvalNode : ∀ (tvIn yOnnx : TensorVal UInt16),
      onnxValEnvLookup envOnnx nd.inputs[0]! = some tvIn →
      tvIn.shape = inShape →
      evalReshape outShape.toArray tvIn = some yOnnx →
      (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv)) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let outName := nd.outputs[0]!
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  let coreOutSh := onnxShapeToCoreShape outShape
  cases hEmit : emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid with
  | mk nvR pairR =>
    cases pairR with
    | mk outVidR ndsR =>
      dsimp only at hTail
      rw [show (if nd.name.isEmpty then nd.outputs[0]! else nd.name) = baseName from rfl,
          show onnxShapeToCoreShape inShape = coreInSh from rfl,
          show onnxShapeToCoreShape outShape = coreOutSh from rfl, hEmit] at hTail
      dsimp only at hTail
      cases hTail
      have hLu := lookupActivation_ok hInAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      obtain ⟨hOutDims, hOutPos, hProdIn⟩ := hOutProps
      obtain ⟨yOnnx, hEvalRsh, hYSh, hEvalRshCore, hYNN⟩ :=
        evalReshape_of_shapeProd hOutPos (hProdIn.trans (congrArg shapeProd hTvSh.symm))
      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
        rw [← hRel.1 outName]; exact hNotDupMp
      have hEvalOnnxNd := hEvalNode tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx
      have hCoreInSh : (liftOnnxToCoreTensorVal tvIn).shape = coreInSh := by
        rw [liftOnnxToCoreTensorVal_shape, hTvSh]
      obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
        emitReshapeBridged_sim hEmit hInLt hCoreIn hCoreInSh hEvalRshCore
      rw [hNvEq]
      exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidR)
        hRel hLeOut hFrLo hFrHi hYSh hOutDims hNotDupOnnx hEvalOnnxNd hEvalOnnxStep
        (fun hNN =>
          ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]; exact hEvalOnnxStep,
           hYNN (allNonNaN_val hNN hLu hOnnxIn)⟩)

end Vane.Proofs.E2E
