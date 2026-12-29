module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import all Vane.Frontend.Lower
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.Step
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

/-!
# Generalized `Concat` (`Vane.Proofs.E2E.SimTensorOpsHelpers.ConcatGeneral`)

Generalized `Concat` helpers: `PairwiseRel`, general/singleton/H1W concat, and H1W/2D input preparation. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Generalized `Concat` Helpers
-- ============================================================================

inductive PairwiseRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PairwiseRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → PairwiseRel R as bs → PairwiseRel R (a :: as) (b :: bs)

private theorem PairwiseRel.imp {α β : Type} {R S : α → β → Prop}
    (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β} (hp : PairwiseRel R as bs) :
    PairwiseRel S as bs := by
  induction hp with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

private theorem foldl_add_shape_map (ax : Nat) (ts : List (TensorVal UInt16)) (acc : Nat) :
    ts.foldl (fun a t => a + t.shape.getD ax 0) acc =
      (ts.map (·.shape)).foldl (fun a sh => a + sh.getD ax 0) acc := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih => exact ih (acc + t.shape.getD ax 0)

theorem evalConcat_general_exists {ax : Nat} {ts : List (TensorVal UInt16)} {outSh : List Nat}
    (hRes : resolveOnnxConcatGeneralShape ax (ts.map (·.shape)) = .ok outSh) :
    ∃ y : TensorVal UInt16,
      evalConcat ax ts = some y ∧
      y.shape = outSh ∧
      ((∀ t ∈ ts, ∀ idx, isF16NaN (t.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  cases hTs : ts with
  | nil => rw [hTs] at hRes; cases hRes
  | cons t0 rest =>
    rw [hTs] at hRes
    simp only [List.map_cons] at hRes
    unfold resolveOnnxConcatGeneralShape at hRes
    dsimp only at hRes
    split at hRes
    · cases hRes
    · rename_i hCond1
      have hCond1F : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false :=
        Bool.eq_false_iff.mpr hCond1
      have hPos0 : t0.shape.all (· > 0) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hCond1F
        exact hCond1F.2
      have hN0Pos : 0 < shapeProd t0.shape :=
        shapeProd_pos t0.shape (list_all_pos_iff t0.shape |>.mp hPos0)
      split at hRes
      · cases hRes
      · rename_i hCompatNeg
        cases hRes
        have hCompatMap : ((t0.shape :: rest.map (·.shape)).all (fun sh =>
            sh.length == t0.shape.length && sh.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0)) = true := by
          cases hc : ((t0.shape :: rest.map (·.shape)).all (fun sh =>
              sh.length == t0.shape.length && sh.all (· > 0) &&
              (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0))
          · rw [hc] at hCompatNeg; exact absurd rfl hCompatNeg
          · rfl
        have hCompat : ((t0 :: rest).all fun t =>
            t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
          simpa [List.all_cons, List.all_map] using hCompatMap
        unfold evalConcat
        simp only [hCond1F, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
        refine ⟨_, rfl, ?_, fun hNN idx => ?_⟩
        · dsimp only
          congr 1; funext i
          split
          · exact (foldl_add_shape_map ax (t0 :: rest) 0)
          · rfl
        · dsimp only
          split
          · rename_i srcT localAx hCL
            have hMem := concatLookup_mem hCL
            split
            · exact hNN srcT hMem _
            · exact hNN t0 List.mem_cons_self _
          · exact hNN t0 List.mem_cons_self _

theorem evalConcat_singleton {ax : Nat} {t : TensorVal UInt16}
    (hAx : ax < t.shape.length) (hPos : t.shape.all (· > 0) = true) :
    evalConcat ax [t] = some t := by
  have hPosAll : ∀ d ∈ t.shape, d > 0 := (list_all_pos_iff t.shape).mp hPos
  have hN0Pos : 0 < shapeProd t.shape := shapeProd_pos t.shape hPosAll
  have hCond1 : (decide (ax ≥ t.shape.length) || !t.shape.all (· > 0)) = false := by
    simp [hPos, show ¬(ax ≥ t.shape.length) by omega]
  have hCompat : ([t].all fun t' =>
      t'.shape.length == t.shape.length && t'.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == ax || t'.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp [hPos]
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == ax then [t].foldl (fun acc t' => acc + t'.shape.getD ax 0) 0
      else t.shape.getD i 0) = t.shape := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    have hGetD : t.shape.getD i 0 = t.shape[i]'hi2 := by
      simp [List.getD, List.getElem?_eq_getElem hi2]
    split
    · rename_i hEq
      have hiAx : i = ax := beq_iff_eq.mp hEq
      subst hiAx; exact hGetD
    · exact hGetD
  unfold evalConcat
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext_u16 hOutSh
  intro i h1 h2
  have hUnfLt := unflatten_lt t.shape hPosAll i h2
  have hUnfLen := unflatten_length t.shape i
  have hAxLt : (unflatten t.shape i).getD ax 0 < t.shape.getD ax 0 := by
    have h1' : ax < (unflatten t.shape i).length := hUnfLen.symm ▸ hAx
    simp only [List.getD, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hAx, Option.getD_some]
    exact hUnfLt ax hAx
  have hCoordEq : ((List.range t.shape.length).map fun j =>
      if j == ax then (unflatten t.shape i).getD ax 0 else (unflatten t.shape i).getD j 0) =
      unflatten t.shape i := by
    apply List.ext_getElem (by simp [hUnfLen])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hGet : (unflatten t.shape i).getD j 0 = (unflatten t.shape i)[j]'hj2 := by
      simp [List.getD, List.getElem?_eq_getElem hj2]
    split
    · rename_i hEq; have : j = ax := beq_iff_eq.mp hEq; subst this; exact hGet
    · exact hGet
  have hFl : flatIndex t.shape (unflatten t.shape i) = i := flatIndex_unflatten t.shape hPosAll i h2
  dsimp only
  simp only [hOutSh, concatLookup, hAxLt, ↓reduceIte, hCoordEq, hFl, h2, ↓reduceDIte]

private theorem concatLookup_h1w_corresp (cO coord : Nat)
    (ts ts' : List (TensorVal UInt16))
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ wi, t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts') :
    (concatLookup 3 ts coord = none ∧ concatLookup 2 ts' coord = none) ∨
    (∃ t t' loc wi,
      concatLookup 3 ts coord = some (t, loc) ∧
      concatLookup 2 ts' coord = some (t', loc) ∧
      loc < wi ∧
      t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
        t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) := by
  induction hCorresp generalizing coord with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHead _ ih =>
    rcases hHead with ⟨wi, hSh, hSh', hData⟩
    unfold concatLookup
    rw [hSh, hSh']
    by_cases hLt : coord < wi
    · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hLt, ↓reduceIte]
      exact Or.inr ⟨_, _, coord, wi, rfl, rfl, hLt, hSh, hSh', hData⟩
    · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hLt, ↓reduceIte]
      exact ih (coord - wi)

theorem evalConcat_h1w_reshape_eq (cO wO : Nat) (hc : 0 < cO) (hw : 0 < wO)
    (ts ts' : List (TensorVal UInt16))
    (hNe : ts ≠ [])
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts')
    (y : TensorVal UInt16)
    (hCat3 : evalConcat 3 ts = some y)
    (hYSh : y.shape = [1, cO, 1, wO]) :
    ∃ y2 : TensorVal UInt16,
      evalConcat 2 ts' = some y2 ∧
      y2.shape = [1, cO, wO, 1] ∧
      evalReshape #[1, cO, 1, wO] y2 = some y := by
  have hSumEq : ∀ (ls ls' : List (TensorVal UInt16)) (acc : Nat),
      PairwiseRel (fun t t' => ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ls ls' →
      ls'.foldl (fun a t => a + t.shape.getD 2 0) acc =
        ls.foldl (fun a t => a + t.shape.getD 3 0) acc := by
    intro ls ls' acc hF
    induction hF generalizing acc with
    | nil => rfl
    | cons hH _ ih =>
      rcases hH with ⟨wi, _, hS, hS', _⟩
      simp only [List.foldl_cons, hS, hS']; exact ih _
  cases hCorresp with
  | nil => exact absurd rfl hNe
  | @cons t0 t0' rest rest' hHead hTail =>
    rcases hHead with ⟨w0, hw0, hSh0, hSh0', hData0⟩
    have hCat3' := hCat3
    unfold evalConcat at hCat3'
    have hCond3 : (decide (3 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hSh0]; simp [hc, hw0]
    have hN0Pos3 : 0 < shapeProd t0.shape := by rw [hSh0]; simp [shapeProd, hc, hw0]
    have hCompat3 : ((t0 :: rest).all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      rcases List.mem_cons.mp ht with rfl | htRest
      · rw [hSh0]; simp [hc, hw0]
      · have hMem : ∀ (ls ls' : List (TensorVal UInt16)),
            PairwiseRel (fun (a b : TensorVal UInt16) => ∃ wi, 0 < wi ∧ a.shape = [1, cO, 1, wi] ∧ b.shape = [1, cO, wi, 1] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
            ∀ x ∈ ls, ∃ wi, 0 < wi ∧ x.shape = [1, cO, 1, wi] := by
          intro ls ls' hF; induction hF with
          | nil => intro _ hx; cases hx
          | cons hA _ ihF =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hA with ⟨wi, hwi, hs1, _, _⟩; exact ⟨wi, hwi, hs1⟩
            · exact ihF x hx'
        obtain ⟨wi, hwi, hSt⟩ := hMem rest rest' hTail t htRest
        rw [hSh0, hSt]; simp [hc, hwi, List.range, List.range.loop]
    simp only [hCond3, Bool.false_eq_true, ↓reduceIte, hCompat3, Bool.not_true, dite_eq_left hN0Pos3, Option.some.injEq] at hCat3'
    have hSumWO : (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0 = wO := by
      have hY3 : y.shape.getD 3 0 = wO := by rw [hYSh]; rfl
      rw [← hCat3'] at hY3
      simpa [hSh0, List.range, List.range.loop] using hY3
    have hSumWO' : (t0' :: rest').foldl (fun acc t => acc + t.shape.getD 2 0) 0 = wO :=
      (hSumEq (t0 :: rest) (t0' :: rest') 0 (PairwiseRel.cons ⟨w0, hw0, hSh0, hSh0', hData0⟩ hTail)).trans hSumWO
    have hCond2 : (decide (2 ≥ t0'.shape.length) || !t0'.shape.all (· > 0)) = false := by
      rw [hSh0']; simp [hc, hw0]
    have hN0Pos2 : 0 < shapeProd t0'.shape := by rw [hSh0']; simp [shapeProd, hc, hw0]
    have hCompat2 : ((t0' :: rest').all fun t =>
        t.shape.length == t0'.shape.length && t.shape.all (· > 0) &&
        (List.range t0'.shape.length).all fun i => i == 2 || t.shape.getD i 0 == t0'.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | htRest
      · rw [hSh0']; simp [hc, hw0]
      · have hMem : ∀ (ls ls' : List (TensorVal UInt16)),
            PairwiseRel (fun (a b : TensorVal UInt16) => ∃ wi, 0 < wi ∧ a.shape = [1, cO, 1, wi] ∧ b.shape = [1, cO, wi, 1] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
            ∀ b ∈ ls', ∃ wi, 0 < wi ∧ b.shape = [1, cO, wi, 1] := by
          intro ls ls' hF; induction hF with
          | nil => intro _ hx; cases hx
          | cons hA _ ihF =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hA with ⟨wi, hwi, _, hs2, _⟩; exact ⟨wi, hwi, hs2⟩
            · exact ihF x hx'
        obtain ⟨wi, hwi, hSt'⟩ := hMem rest rest' hTail t' htRest
        rw [hSh0', hSt']; simp [hc, hwi, List.range, List.range.loop]
    have hOutSh2 : ((List.range t0'.shape.length).map fun i =>
        if i == 2 then (t0' :: rest').foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0'.shape.getD i 0) = [1, cO, wO, 1] := by
      rw [hSumWO', hSh0']; simp [List.range, List.range.loop]
    have hOutSh3 : ((List.range t0.shape.length).map fun i =>
        if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
        else t0.shape.getD i 0) = [1, cO, 1, wO] := by
      rw [hSumWO, hSh0]; simp [List.range, List.range.loop]
    unfold evalConcat
    simp only [hCond2, Bool.false_eq_true, ↓reduceIte, hCompat2, Bool.not_true, dite_eq_left hN0Pos2]
    refine ⟨_, rfl, hOutSh2, ?_⟩
    unfold evalReshape
    have hProdEq : shapeProd (#[1, cO, 1, wO] : Array Nat).toList = shapeProd [1, cO, wO, 1] := by
      simp [shapeProd]
    have hPosArr : (#[1, cO, 1, wO] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
      match i with | 0 => simp | 1 => simp [hc] | 2 => simp | 3 => simp [hw]
    rw [dite_eq_left (by dsimp only; rw [hOutSh2]; exact hProdEq), ite_eq_left hPosArr]
    apply congrArg some
    apply tensorVal_ext_u16 (by simpa using hYSh.symm)
    intro i h1 h2
    have hiLt : i < cO * wO := by simpa [shapeProd] using h1
    have hChLt : i / wO < cO := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hUnf2 : unflatten [1, cO, wO, 1] i = [0, i / wO, i % wO, 0] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.mod_one]
    have hUnf3 : unflatten [1, cO, 1, wO] i = [0, i / wO, 0, i % wO] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hCongr : ∀ (z : TensorVal UInt16) (hz : z = y) (h : i < shapeProd z.shape),
        y.data ⟨i, h2⟩ = z.data ⟨i, h⟩ := by rintro _ rfl _; rfl
    rw [hCongr _ hCat3' (hCat3'.symm ▸ h2)]
    dsimp only
    simp only [hOutSh2, hOutSh3, hUnf2, hUnf3]
    have hG2 : ([0, i / wO, i % wO, 0] : List Nat).getD 2 0 = i % wO := rfl
    have hG3 : ([0, i / wO, 0, i % wO] : List Nat).getD 3 0 = i % wO := rfl
    rw [hG2, hG3]
    have hCorrespWeak : PairwiseRel (fun t t' =>
        ∃ wi, t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) (t0 :: rest) (t0' :: rest') :=
      PairwiseRel.cons ⟨w0, hSh0, hSh0', hData0⟩
        (PairwiseRel.imp (fun _ _ h => by rcases h with ⟨wi, _, hs1, hs2, hd⟩; exact ⟨wi, hs1, hs2, hd⟩) hTail)
    rcases concatLookup_h1w_corresp cO (i % wO) (t0 :: rest) (t0' :: rest') hCorrespWeak with
      ⟨hN3, hN2⟩ | ⟨tk, tk', loc, wk, hS3, hS2, hLocLt, hSk, hSk', hDk⟩
    · rw [hN2, hN3]; exact (hData0 0 hN0Pos3 hN0Pos2).symm
    · rw [hS2, hS3]; dsimp only
      have hFl2 : flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0) = (i / wO) * wk + loc := by
        rw [hSh0', hSk']; simp [List.range, List.range.loop, flatIndex, shapeProd]
      have hFl3 : flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0) = (i / wO) * wk + loc := by
        rw [hSh0, hSk]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      have hBound : (i / wO) * wk + loc < cO * wk := ProofHelpers.mul_add_lt_mul hChLt hLocLt
      have hLt2 : flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0) < shapeProd tk'.shape := by
        rw [hFl2, hSk']; simpa [shapeProd] using hBound
      have hLt3 : flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0) < shapeProd tk.shape := by
        rw [hFl3, hSk]; simpa [shapeProd] using hBound
      simp only [hLt2, hLt3, ↓reduceDIte]
      have hB2 : (i / wO) * wk + loc < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBound
      have hB3 : (i / wO) * wk + loc < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBound
      have hEq2 : (⟨flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0), hLt2⟩ : Fin (shapeProd tk'.shape)) =
          ⟨(i / wO) * wk + loc, hB2⟩ := Fin.ext hFl2
      have hEq3 : (⟨flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0), hLt3⟩ : Fin (shapeProd tk.shape)) =
          ⟨(i / wO) * wk + loc, hB3⟩ := Fin.ext hFl3
      rw [hEq2, hEq3]
      exact (hDk _ hB3 hB2).symm

theorem resolveOnnxConcatGeneralShape_mem {ax : Nat} {inShapes : List (List Nat)} {outSh : List Nat}
    (hRes : resolveOnnxConcatGeneralShape ax inShapes = .ok outSh) :
    inShapes ≠ [] ∧
    ax < outSh.length ∧
    outSh.all (· > 0) = true ∧
    ∀ sh ∈ inShapes,
      sh.length = outSh.length ∧
      sh.all (· > 0) = true ∧
      (∀ i < outSh.length, i ≠ ax → sh.getD i 0 = outSh.getD i 0) ∧
      sh.getD ax 0 ≤ outSh.getD ax 0 := by
  have hFoldLe : ∀ (ls : List (List Nat)) (acc : Nat),
      acc ≤ ls.foldl (fun a s => a + s.getD ax 0) acc ∧
      ∀ s ∈ ls, s.getD ax 0 ≤ ls.foldl (fun a s => a + s.getD ax 0) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons s rest ih =>
      intro acc
      have ⟨hAcc, hRest⟩ := ih (acc + s.getD ax 0)
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) hAcc, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (Nat.le_add_left _ _) hAcc
      · exact hRest x hx'
  cases hIn : inShapes with
  | nil => rw [hIn] at hRes; cases hRes
  | cons sh0 rest =>
    rw [hIn] at hRes
    unfold resolveOnnxConcatGeneralShape at hRes
    dsimp only at hRes
    split at hRes
    · cases hRes
    · rename_i hCond1
      split at hRes
      · cases hRes
      · rename_i hCompatNeg
        cases hRes
        have hCond1F : (decide (ax ≥ sh0.length) || !sh0.all (· > 0)) = false := Bool.eq_false_iff.mpr hCond1
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hCond1F
        have hAxLt : ax < sh0.length := Nat.lt_of_not_le hCond1F.1
        have hPos0 : sh0.all (· > 0) = true := hCond1F.2
        have hCompat : ((sh0 :: rest).all fun sh =>
            sh.length == sh0.length && sh.all (· > 0) &&
            (List.range sh0.length).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0) = true := by
          cases hc : ((sh0 :: rest).all fun sh =>
              sh.length == sh0.length && sh.all (· > 0) &&
              (List.range sh0.length).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0)
          · rw [hc] at hCompatNeg; exact absurd rfl hCompatNeg
          · rfl
        have hLenOut : ((List.range sh0.length).map fun i =>
            if i == ax then (sh0 :: rest).foldl (fun acc sh => acc + sh.getD ax 0) 0
            else sh0.getD i 0).length = sh0.length := by simp
        have hOutPos : ((List.range sh0.length).map fun i =>
            if i == ax then (sh0 :: rest).foldl (fun acc sh => acc + sh.getD ax 0) 0
            else sh0.getD i 0).all (· > 0) = true := by
          rw [List.all_eq_true]; intro d hd
          rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
          have hiLt : i < sh0.length := List.mem_range.mp hi
          have hSh0i : 0 < sh0.getD i 0 := by
            have hAll := (list_all_pos_iff sh0).mp hPos0
            simp only [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            exact hAll _ (List.getElem_mem hiLt)
          split
          · rename_i hEq
            have hiAx : i = ax := beq_iff_eq.mp hEq
            subst hiAx
            have hLe := (hFoldLe (sh0 :: rest) 0).2 sh0 List.mem_cons_self
            exact decide_eq_true (Nat.lt_of_lt_of_le hSh0i hLe)
          · exact decide_eq_true hSh0i
        refine ⟨List.cons_ne_nil _ _, hLenOut.symm ▸ hAxLt, hOutPos, fun sh hMem => ?_⟩
        have hShC := (List.all_eq_true.mp hCompat) sh hMem
        simp only [Bool.and_eq_true, beq_iff_eq] at hShC
        refine ⟨hShC.1.1.trans hLenOut.symm, hShC.1.2, fun i hi hNe => ?_, ?_⟩
        · have hiLt : i < sh0.length := hLenOut ▸ hi
          have hMi := (List.all_eq_true.mp hShC.2) i (List.mem_range.mpr hiLt)
          simp only [Bool.or_eq_true, beq_iff_eq] at hMi
          have hEq0 : sh.getD i 0 = sh0.getD i 0 := hMi.resolve_left hNe
          have hGetOut : ((List.range sh0.length).map fun j =>
              if j == ax then (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0
              else sh0.getD j 0).getD i 0 = sh0.getD i 0 := by
            simp only [List.getD, List.getElem?_map, List.getElem?_range hiLt, Option.map_some,
              Option.getD_some, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          exact hEq0.trans hGetOut.symm
        · have hGetAx : ((List.range sh0.length).map fun j =>
              if j == ax then (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0
              else sh0.getD j 0).getD ax 0 =
              (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0 := by
            simp only [List.getD, List.getElem?_map, List.getElem?_range hAxLt, Option.map_some,
              Option.getD_some, beq_self_eq_true, ↓reduceIte]
          rw [hGetAx]
          exact (hFoldLe (sh0 :: rest) 0).2 sh hMem

theorem evalTranspose_0132_h1w {α : Type} {c w : Nat} (hc : 0 < c) (hw : 0 < w)
    (t : TensorVal α) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal α,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hc, hw]) (by simp only [shapeProd, Nat.one_mul, Nat.mul_one]; exact Nat.mul_pos hc hw)
    rfl fun i hi => by
      have hCw : i < c * w := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
      rw [hInv, show List.range ([1, c, 1, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.mod_eq_of_lt hCw, Nat.div_eq_of_lt hCw, Nat.div_one, Nat.mod_one]
      have hDm := Nat.div_add_mod i w
      have hComm := Nat.mul_comm (i / w) w
      omega

theorem evalTranspose_0132_hw1 {α : Type} {c w : Nat} (hc : 0 < c) (hw : 0 < w)
    (t : TensorVal α) (hSh : t.shape = [1, c, w, 1]) :
    ∃ y : TensorVal α,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, 1, w] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hc, hw]) (by simp only [shapeProd, Nat.one_mul, Nat.mul_one]; exact Nat.mul_pos hc hw)
    rfl fun i hi => by
      have hCw : i < c * w := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
      rw [hInv, show List.range ([1, c, w, 1] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.mod_eq_of_lt hCw, Nat.div_eq_of_lt hCw, Nat.div_one]
      have hModW : i % w < w := Nat.mod_lt i hw
      rw [Nat.div_eq_of_lt hModW, Nat.mod_eq_of_lt hModW]
      have hDm := Nat.div_add_mod i w
      have hComm := Nat.mul_comm (i / w) w
      omega

theorem prepareConcatH1WInputs_sim
    {baseName : String} {inits : List OnnxInitSpec} {cO nextVid nv1 : Nat}
    {named : List (String × ValueId × List Nat × Bool)}
    {prepVids : List ValueId} {prepNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {ts : List (TensorVal UInt16)}
    (hc : 0 < cO)
    (hPrep : prepareConcatH1WInputs baseName inits cO nextVid named = .ok (nv1, prepVids, prepNds))
    (hLen : named.length = ts.length)
    (hAt : ∀ (i : Nat) (hi : i < named.length),
      let (nm, vid, sh, isC) := named[i]'hi
      let tv := ts[i]'(hLen ▸ hi)
      vid < nextVid ∧
      onnxValEnvLookup envOnnx nm = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      sh.getD 1 0 = cO ∧
      sh.all (· > 0) = true)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envMid : Env CoreQuantScalar) (ts' : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ prepNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore prepNds = some envMid ∧
      lookupAll envMid prepVids = some (ts'.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      PairwiseRel (fun t t' =>
        ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts' := by
  induction named generalizing ts nextVid nv1 prepVids prepNds envCore with
  | nil =>
    cases ts with
    | cons _ _ => simp at hLen
    | nil =>
      unfold prepareConcatH1WInputs at hPrep; cases hPrep
      exact ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), PairwiseRel.nil⟩
  | cons entry rest ih =>
    cases ts with
    | nil => simp at hLen
    | cons tv0 tsRest =>
      rcases entry with ⟨nm, vid, sh, isC⟩
      have h0 := hAt 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hVidLt, hOnnx0, hCore0, hSh0, hC1, hPos0⟩
      unfold prepareConcatH1WInputs at hPrep
      cases hSh : sh with
      | nil => rw [hSh] at hPrep; cases hPrep
      | cons d0 r1 =>
        cases d0 with
        | zero => rw [hSh] at hPrep; cases hPrep
        | succ d0' =>
          cases d0' with
          | succ _ => rw [hSh] at hPrep; cases hPrep
          | zero =>
            cases r1 with
            | nil => rw [hSh] at hPrep; cases hPrep
            | cons cIn r2 =>
              cases r2 with
              | nil => rw [hSh] at hPrep; cases hPrep
              | cons d2 r3 =>
                cases d2 with
                | zero => rw [hSh] at hPrep; cases hPrep
                | succ d2' =>
                  cases d2' with
                  | succ _ => rw [hSh] at hPrep; cases hPrep
                  | zero =>
                    cases r3 with
                    | nil => rw [hSh] at hPrep; cases hPrep
                    | cons wi r4 =>
                      cases r4 with
                      | cons _ _ => rw [hSh] at hPrep; cases hPrep
                      | nil =>
                        rw [hSh] at hPrep hSh0 hC1 hPos0
                        have hcEq : cIn = cO := hC1
                        subst hcEq
                        dsimp only at hPrep
                        have hWiPos : 0 < wi := by simp at hPos0; exact hPos0.2
                        have hStep : ∃ (env1 : Env CoreQuantScalar) (tv0' : TensorVal UInt16)
                            (v1 : ValueId) (nds1 : List (IRNode CoreOp))
                            (vidsRest : List ValueId) (ndsRest : List (IRNode CoreOp)),
                            v1 = nextVid ∧ prepVids = v1 :: vidsRest ∧ prepNds = nds1 ++ ndsRest ∧
                            prepareConcatH1WInputs baseName inits cIn (nextVid + 1) rest = .ok (nv1, vidsRest, ndsRest) ∧
                            (∀ nd ∈ nds1, ∀ a, nd.op ≠ .lut a) ∧
                            evalNodes onnxCoreQuantSem envCore nds1 = some env1 ∧
                            env1 nextVid = some (liftFp16Tensor tv0') ∧
                            (∀ v, v ≠ nextVid → env1 v = envCore v) ∧
                            tv0'.shape = [1, cIn, wi, 1] ∧
                            (∀ (i : Nat) (h1 : i < shapeProd tv0.shape) (h2 : i < shapeProd tv0'.shape),
                              tv0.data ⟨i, h1⟩ = tv0'.data ⟨i, h2⟩) := by
                          cases hIsC : isC with
                          | true =>
                            rw [hIsC] at hPrep; simp only [↓reduceIte] at hPrep
                            cases hSpec : lookupOnnxInitSpec inits nm with
                            | none => rw [hSpec] at hPrep; cases hPrep
                            | some spec =>
                              rw [hSpec] at hPrep
                              simp only [bind, Except.bind, pure, Except.pure] at hPrep
                              obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hPrep
                              cases hPure
                              have hLuSpec := hInit nm spec hSpec
                              have hEqT := Option.some.inj (hOnnx0.symm.trans hLuSpec)
                              subst hEqT
                              have hSz' : spec.fp16Bytes.size = 2 * shapeProd [1, cIn, wi, 1] := by
                                rw [spec.bytesSize]; dsimp only at hSh0; rw [hSh0]; simp [shapeProd]
                              have hPosT : ([1, cIn, wi, 1] : List Nat).all (· > 0) = true := by simp [hc, hWiPos]
                              have hEvalC := evalCoreConstNode_sim envCore
                                s!"{baseName}_cw_{nextVid}" spec.fp16Bytes [1, cIn, wi, 1] nextVid hPosT hSz'
                              let tv0' : TensorVal UInt16 := {
                                shape := [1, cIn, wi, 1]
                                data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
                              }
                              refine ⟨Env.set envCore nextVid (liftFp16Tensor tv0'), tv0', nextVid, _, vidsRest, ndsRest,
                                rfl, rfl, rfl, hRestPrep,
                                (fun nd hnd a => by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
                                  subst hnd; intro h; cases h),
                                by simp only [evalNodes, tv0']; rw [hEvalC],
                                by simp [Env.set],
                                (fun v hv => by simp [Env.set, beq_false_of_ne hv]),
                                rfl, fun i h1 h2 => rfl⟩
                          | false =>
                            rw [hIsC] at hPrep hCore0
                            simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hPrep hCore0
                            obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hPrep
                            cases hPure
                            have hLift0 : liftOnnxToCoreTensorVal tv0 = tv0 :=
                              liftOnnxToCoreTensorVal_eq_self tv0 (by rw [hSh0]; rfl)
                            rw [hLift0] at hCore0
                            obtain ⟨tv0', hTr0, hSh0', hData0'⟩ :=
                              evalTranspose_0132_h1w hc hWiPos tv0 hSh0
                            have hTr0Lift := evalTranspose_liftFp16Tensor #[0, 1, 3, 2] tv0 tv0' hTr0
                            have hEvalR : evalNode onnxCoreQuantSem envCore {
                                name := s!"{baseName}_rw_{nextVid}"
                                op := .transpose #[0, 1, 3, 2]
                                inputs := #[vid]
                                outputs := #[(nextVid, { shape := #[1, cIn, wi, 1], dtype := .fp16 })]
                              } = some (Env.set envCore nextVid (liftFp16Tensor tv0')) := by
                              exact evalSingleOutputNode_sem onnxCoreQuantSem envCore _
                                [liftFp16Tensor tv0] nextVid _ tv0' rfl
                                (by simp [lookupAll, hCore0])
                                (by simp [onnxCoreQuantSem, mkCoreSemantics, hTr0Lift])
                                (by rw [hSh0'])
                            refine ⟨Env.set envCore nextVid (liftFp16Tensor tv0'), tv0', nextVid, _, vidsRest, ndsRest,
                              rfl, rfl, rfl, hRestPrep,
                              (fun nd hnd a => by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
                                subst hnd; intro h; cases h),
                              by simp only [evalNodes, hEvalR],
                              by simp [Env.set],
                              (fun v hv => by simp [Env.set, beq_false_of_ne hv]),
                              hSh0', hData0'⟩
                        obtain ⟨env1, tv0', v1, nds1, vidsRest, ndsRest, hV1, hPV, hPN, hRestPrep,
                          hNoLut1, hEval1, hEnv1Self, hEnv1Frame, hSh0', hData0'⟩ := hStep
                        subst v1 hPV hPN
                        have hAtRest : ∀ (i : Nat) (hi : i < rest.length),
                            let (nm, vid, sh, isC) := rest[i]'hi
                            let tv := tsRest[i]'(Nat.succ.inj hLen ▸ hi)
                            vid < nextVid + 1 ∧
                            onnxValEnvLookup envOnnx nm = some tv ∧
                            env1 vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
                            tv.shape = sh ∧ sh.getD 1 0 = cIn ∧ sh.all (· > 0) = true := by
                          intro i hi
                          have hI := hAt (i + 1) (Nat.succ_lt_succ hi)
                          simp only [List.getElem_cons_succ] at hI
                          rcases hEntry : rest[i]'hi with ⟨nm', vid', sh', isC'⟩
                          simp only [hEntry] at hI ⊢
                          rcases hI with ⟨hV, hO, hC, hS, hC1', hP⟩
                          refine ⟨Nat.lt_succ_of_lt hV, hO, ?_, hS, hC1', hP⟩
                          rw [hEnv1Frame _ (Nat.ne_of_lt hV)]; exact hC
                        obtain ⟨envMid, tsRest', hLe2, hNoLut2, hEval2, hLu2, hFrLo2, hFrHi2, hForall2⟩ :=
                          ih hRestPrep (Nat.succ.inj hLen) hAtRest
                        refine ⟨envMid, tv0' :: tsRest', by omega,
                          (fun nd hnd a => by
                            rcases List.mem_append.mp hnd with h1 | h2
                            · exact hNoLut1 nd h1 a
                            · exact hNoLut2 nd h2 a),
                          by rw [evalNodes_append, hEval1]; exact hEval2,
                          ?_,
                          (fun v hv => (hFrLo2 v (by omega)).trans (hEnv1Frame v (by omega))),
                          (fun v hv => (hFrHi2 v hv).trans (hEnv1Frame v (by omega))),
                          PairwiseRel.cons ⟨wi, hWiPos, hSh0, hSh0', hData0'⟩ hForall2⟩
                        simp only [lookupAll, List.map_cons]
                        rw [hFrLo2 nextVid (by omega), hEnv1Self, hLu2]

end Vane.Proofs.E2E
