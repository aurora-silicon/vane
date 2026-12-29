module

public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary

public section

/-!
# SimExtendedRuntime.ExpandHelpers (`Vane.Proofs.E2E.SimExtendedRuntime.ExpandHelpers`)

Private Expand geometry helpers for `lowerExpandFp16_sim`, split from `SimExtendedRuntime`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 4. `lowerExpandFp16_sim`
-- ============================================================================

theorem flatIndex_unflatten_id (sh : List Nat) (hPos : sh.all (· > 0) = true) :
    ∀ i, i < shapeProd sh → flatIndex sh (unflatten sh i) = i := by
  induction sh with
  | nil =>
    intro i hi; simp [shapeProd] at hi; subst hi; rfl
  | cons d rest ih =>
    intro i hi
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    simp only [shapeProd] at hi
    have hRestPos : 0 < shapeProd rest := by
      have hR := hPos.2
      clear hi hPos ih
      induction rest with
      | nil => exact Nat.zero_lt_one
      | cons a rs ihr =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hR
        simp only [shapeProd]; exact Nat.mul_pos hR.1 (ihr hR.2)
    have hMod : i % shapeProd rest < shapeProd rest := Nat.mod_lt i hRestPos
    simp only [unflatten, flatIndex]
    rw [ih hPos.2 (i % shapeProd rest) hMod]
    rw [Nat.mul_comm (i / shapeProd rest) (shapeProd rest)]
    exact Nat.div_add_mod i (shapeProd rest)

private theorem unflatten_length (sh : List Nat) (i : Nat) :
    (unflatten sh i).length = sh.length := by
  induction sh generalizing i with
  | nil => rfl
  | cons d rest ih => simp [unflatten, ih]

private theorem unflatten_lt (sh : List Nat) (hPos : sh.all (· > 0) = true) :
    ∀ i, i < shapeProd sh → ∀ j, j < sh.length → (unflatten sh i).getD j 0 < sh.getD j 0 := by
  induction sh with
  | nil => intro _ _ _ hj; cases hj
  | cons d rest ih =>
    intro i hi j hj
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have hRestPos : 0 < shapeProd rest := by
      have hR := hPos.2
      clear ih hi hPos hj
      induction rest with
      | nil => exact Nat.zero_lt_one
      | cons a rs ihr =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hR
        simp only [shapeProd]; exact Nat.mul_pos hR.1 (ihr hR.2)
    cases j with
    | zero =>
      simp only [unflatten, List.getD_cons_zero]
      simp only [shapeProd] at hi
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    | succ j' =>
      simp only [unflatten, List.getD_cons_succ]
      exact ih hPos.2 (i % shapeProd rest) (Nat.mod_lt i hRestPos) j' (by simpa using hj)

theorem broadcastInCoords_self (sh : List Nat) (hPos : sh.all (· > 0) = true)
    (i : Nat) (hi : i < shapeProd sh) :
    broadcastInCoords sh sh.length (unflatten sh i) = unflatten sh i := by
  unfold broadcastInCoords
  rw [Nat.sub_self]
  apply List.ext_getElem
  · simp [unflatten_length]
  · intro j hj1 hj2
    have hjSh : j < sh.length := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    have hLt := unflatten_lt sh hPos i hi j hjSh
    have hGet : (unflatten sh i).getD j 0 = (unflatten sh i)[j]'hj2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [hGet]
    by_cases h1 : sh.getD j 0 = 1
    · rw [h1] at hLt ⊢
      have hZ : (unflatten sh i)[j]'hj2 = 0 := by omega
      simp [hZ]
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]

private theorem flatIndex_replicate_ones (k : Nat) (sh coords : List Nat) :
    flatIndex (List.replicate k 1 ++ sh) (List.replicate k 0 ++ coords) = flatIndex sh coords := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [List.replicate_succ, List.cons_append, flatIndex, Nat.zero_mul, Nat.zero_add]
    exact ih

theorem broadcastInCoords_prepend_ones (k : Nat) (sh : List Nat) (outRank : Nat)
    (outCoords : List Nat) (hLe : k + sh.length ≤ outRank) :
    flatIndex sh (broadcastInCoords sh outRank outCoords) =
      flatIndex (List.replicate k 1 ++ sh) (broadcastInCoords (List.replicate k 1 ++ sh) outRank outCoords) := by
  have hBc : broadcastInCoords (List.replicate k 1 ++ sh) outRank outCoords =
      List.replicate k 0 ++ broadcastInCoords sh outRank outCoords := by
    unfold broadcastInCoords
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_range] at hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        have hGet1 : (List.replicate k 1 ++ sh).getD i 0 = 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
              List.getElem_append_left (by simp [hik]), List.getElem_replicate]; rfl
        rw [hGet1]; rfl
      · have hGe : k ≤ i := Nat.le_of_not_lt hik
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_map, List.getElem_range]
        have hGetS : (List.replicate k 1 ++ sh).getD i 0 = sh.getD (i - k) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
              List.getElem_append_right (by simp; omega)]; simp
        rw [hGetS]
        simp only [List.length_append, List.length_replicate]
        have hOff : outRank - (k + sh.length) + i = outRank - sh.length + (i - k) := by omega
        rw [hOff]
  rw [hBc, flatIndex_replicate_ones]

theorem onnxBroadcastShapeAux_pos_and_compat :
    ∀ (a b out : List Nat),
      onnxBroadcastShapeAux a b = some out →
      a.length = b.length ∧ out.length = a.length ∧
      a.all (· > 0) = true ∧ b.all (· > 0) = true ∧ out.all (· > 0) = true ∧
      ∀ i, i < a.length → a.getD i 0 = out.getD i 0 ∨ a.getD i 0 = 1
  | [], [], out, h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ hi => by cases hi⟩
  | a :: as, b :: bs, out, h => by
    unfold onnxBroadcastShapeAux at h
    split at h
    · cases h
    · rename_i hNz
      have hPosAB : 0 < a ∧ 0 < b := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNz; omega
      cases hD : (if a == b then some a else if a == 1 then some b else if b == 1 then some a else none) with
      | none => rw [hD] at h; cases h
      | some d =>
        cases hRest : onnxBroadcastShapeAux as bs with
        | none => rw [hD, hRest] at h; cases h
        | some rest =>
          rw [hD, hRest] at h; cases h
          obtain ⟨hLen, hOLen, hPosA, hPosB, hPosO, hComp⟩ := onnxBroadcastShapeAux_pos_and_compat as bs rest hRest
          have hdProps : 0 < d ∧ (a = d ∨ a = 1) := by
            by_cases hab : a = b
            · simp only [hab, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
              subst hD; exact ⟨hPosAB.2, Or.inl hab⟩
            · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hD
              by_cases ha1 : a = 1
              · simp only [ha1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
                subst hD; exact ⟨hPosAB.2, Or.inr ha1⟩
              · simp only [beq_false_of_ne ha1, Bool.false_eq_true, ↓reduceIte] at hD
                by_cases hb1 : b = 1
                · simp only [hb1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
                  subst hD; exact ⟨hPosAB.1, Or.inl rfl⟩
                · simp only [beq_false_of_ne hb1, Bool.false_eq_true, ↓reduceIte] at hD; cases hD
          refine ⟨by simp [hLen], by simp [hOLen], by simp [hPosAB.1, hPosA], by simp [hPosAB.2, hPosB],
            by simp [hdProps.1, hPosO], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hdProps.2
          | succ i' => exact hComp i' (by simpa using hi)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

private theorem flatIndex_3d_eq (h m k hi mi ki : Nat) :
    flatIndex [h, m, k] [hi, mi, ki] = hi * (m * k) + mi * k + ki := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]; omega

private theorem flatIndex_2d_eq (m k mi ki : Nat) :
    flatIndex [m, k] [mi, ki] = mi * k + ki := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]

theorem evalConcat_replicate_3d_axis1 {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (t : TensorVal UInt16) (hSh : t.shape = [1, 1, k]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 (List.replicate m t) = some y ∧
      y.shape = [1, m, k] ∧
      ∀ (mi ki : Nat), mi < m → ki < k →
        ∀ (h1 : mi * k + ki < shapeProd y.shape) (h2 : ki < shapeProd t.shape),
          y.data ⟨mi * k + ki, h1⟩ = t.data ⟨ki, h2⟩ := by
  have hRepCons : List.replicate m t = t :: List.replicate (m - 1) t := by
    cases m with | zero => omega | succ r => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hk]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hk]
  have hCompat : (List.replicate m t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 1 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 = m := by
    suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 1 0) init = init + n by
      simpa using this m 0
    intro n; induction n with
    | zero => intro _; simp
    | succ r ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh, List.getD_cons_succ, List.getD_cons_zero]; rw [ih]; omega
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) = [1, m, k] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 1 0 = 1 := by rw [hSh]; rfl
  have hNotGe : decide (1 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 3 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]; dsimp only; rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun mi ki hMi hKi h1 h2 => ?_⟩
  dsimp only
  have hMkLt : mi * k + ki < m * k := by
    have hMul : (mi + 1) * k ≤ m * k := Nat.mul_le_mul_right k hMi
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) (mi * k + ki) = [0, mi, ki] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hMkLt, Nat.mod_eq_of_lt hMkLt]
    rw [Nat.mul_comm mi k, Nat.mul_add_div hk, Nat.div_eq_of_lt hKi, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hKi]
  rw [hUnf]
  have hCLu : concatLookup 1 (List.replicate m t) mi = some (t, 0) := by
    clear hUnf hMkLt h1 h2 hOutSh hSum hCompat hT0Pos hRepCons
    induction m generalizing mi with
    | zero => omega
    | succ r ih =>
      cases mi with
      | zero => simp only [List.replicate_succ, concatLookup, hDim1]; rfl
      | succ mi' =>
        simp only [List.replicate_succ, concatLookup, hDim1]
        have hN : ¬ (mi' + 1 < 1) := by omega
        simp only [hN, ↓reduceIte, Nat.add_sub_cancel]
        exact ih (by omega) mi' (by omega)
  rw [show ([0, mi, ki] : List Nat).getD 1 0 = mi from rfl, hCLu]
  dsimp only
  have hInC : ((List.range t.shape.length).map fun i =>
      if i == 1 then 0 else ([0, mi, ki] : List Nat).getD i 0) = [0, 0, ki] := by
    rw [hRkEq]; rfl
  rw [hInC]
  have hFl : flatIndex t.shape [0, 0, ki] = ki := by rw [hSh]; simp [flatIndex, shapeProd]
  simp only [hFl, h2, ↓reduceDIte]

end Vane.Proofs.E2E
