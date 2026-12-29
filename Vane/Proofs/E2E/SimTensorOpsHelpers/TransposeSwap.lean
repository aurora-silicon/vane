module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.Lowering
public section

/-!
# `Reshape`/`Transpose` via Axis Swap (`Vane.Proofs.E2E.SimTensorOpsHelpers.TransposeSwap`)

Reshape resolution, transpose permutation resolution, and 4D transpose via axis-0 swap. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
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
-- `Reshape`, `Transpose`, `Slice`, and `MatMul` Helpers
-- ============================================================================

theorem evalReshape_of_resolveOnnxReshapeShape {allowZero : Nat} {x : TensorVal UInt16}
    {shapeVals : Array Int} {outSh : List Nat}
    (hRes : resolveOnnxReshapeShape allowZero x.shape shapeVals = .ok outSh) :
    outSh.all (· > 0) = true ∧
    shapeProd outSh = shapeProd x.shape ∧
    ∃ y : TensorVal UInt16,
      evalReshape outSh.toArray x = some y ∧
      y.shape = outSh ∧
      evalReshape (onnxShapeToCoreShape outSh).toArray (liftOnnxToCoreTensorVal x) =
        some (liftOnnxToCoreTensorVal y) ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  unfold resolveOnnxReshapeShape at hRes
  obtain ⟨⟨rawResolved, negOneIdx?, knownProd⟩, _, hR1⟩ := except_bind_ok hRes
  dsimp only at hR1
  have hPost : outSh.all (· > 0) = true ∧ shapeProd outSh = shapeProd x.shape := by
    cases negOneIdx? with
    | none =>
      dsimp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hR1
      split at hR1
      · cases hR1
      · rename_i hP
        split at hR1
        · cases hR1
        · rename_i hQ
          cases hR1
          exact ⟨by cases hp : outSh.all (· > 0) <;> simp_all,
            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hQ)⟩
    | some p =>
      dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hR1
      split at hR1
      · cases hR1
      · split at hR1
        · cases hR1
        · dsimp only [pure, Except.pure] at hR1
          split at hR1
          · cases hR1
          · rename_i hP
            split at hR1
            · cases hR1
            · rename_i hQ
              cases hR1
              exact ⟨by cases hp : (rawResolved.set p (shapeProd x.shape / knownProd)).all (· > 0) <;> simp_all,
                bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hQ)⟩
  obtain ⟨hPos, hProd⟩ := hPost
  have hPosArr : outSh.toArray.all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi
    exact (List.all_eq_true.mp hPos) outSh[i] (List.getElem_mem hi)
  have hCorePosArr : (onnxShapeToCoreShape outSh).toArray.all (· > 0) = true := by
    have hCP := onnxShapeToCoreShape_all_pos hPos
    rw [Array.all_eq_true]; intro i hi
    exact (List.all_eq_true.mp hCP) (onnxShapeToCoreShape outSh)[i] (List.getElem_mem hi)
  have hProdCore : shapeProd (onnxShapeToCoreShape outSh).toArray.toList =
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    simp [shapeProd_onnxShapeToCoreShape, liftOnnxToCoreTensorVal_shape, hProd]
  let y : TensorVal UInt16 := {
    shape := outSh
    data := fun idx => x.data ⟨idx.val, hProd ▸ idx.isLt⟩
  }
  refine ⟨hPos, hProd, y, ?_, rfl, ?_, fun hNN idx => hNN _⟩
  · unfold evalReshape
    rw [dite_eq_left (by simpa using hProd), ite_eq_left hPosArr]
  · unfold evalReshape
    rw [dite_eq_left hProdCore, ite_eq_left hCorePosArr]
    congr 1

theorem resolveOnnxTransposePerm_ok {rank : Nat} {perm? : Option (Array Int)} {perm : Array Nat}
    (hRes : resolveOnnxTransposePerm rank perm? = .ok perm) :
    isValidPerm perm = true ∧ perm.size = rank := by
  have hParseLen : ∀ (l : List Int) (ps : List Nat),
      parseOnnxPermList rank l = .ok ps → ps.length = l.length := by
    intro l
    induction l with
    | nil => intro ps h; cases h; rfl
    | cons p rest ih =>
      intro ps h; unfold parseOnnxPermList at h
      split at h
      · cases h
      · cases hT : parseOnnxPermList rank rest with
        | error _ => rw [hT] at h; cases h
        | ok tail => rw [hT] at h; cases h; simp [ih tail hT]
  unfold resolveOnnxTransposePerm at hRes
  cases perm? with
  | none =>
    dsimp only [bind, Except.bind, pure, Except.pure] at hRes
    split at hRes
    · cases hRes
    · rename_i hValNeg
      cases hRes
      exact ⟨by cases h : isValidPerm _ <;> simp_all, by simp⟩
  | some raw =>
    dsimp only [bind, Except.bind, pure, Except.pure] at hRes
    split at hRes
    · cases hRes
    · rename_i hSzNeg
      have hSz : raw.size = rank := by simpa using hSzNeg
      cases hPs : parseOnnxPermList rank raw.toList with
      | error _ => rw [hPs] at hRes; cases hRes
      | ok ps =>
        rw [hPs] at hRes; dsimp only at hRes
        split at hRes
        · cases hRes
        · rename_i hValNeg
          cases hRes
          exact ⟨by cases h : isValidPerm _ <;> simp_all, by simpa [hSz] using hParseLen raw.toList ps hPs⟩

theorem evalTranspose_exists_of_resolve {x : TensorVal UInt16} {perm? : Option (Array Int)}
    {perm : Array Nat}
    (hPos : x.shape.all (· > 0) = true)
    (hRes : resolveOnnxTransposePerm x.shape.length perm? = .ok perm) :
    isValidPerm perm = true ∧ perm.size = x.shape.length ∧
    ∃ y : TensorVal UInt16,
      evalTranspose perm x = some y ∧
      y.shape = transposeShape x.shape perm ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  obtain ⟨hVal, hSz⟩ := resolveOnnxTransposePerm_ok hRes
  have hNInPos : 0 < shapeProd x.shape :=
    shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hPos)
  have hCond : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) = true := by
    simp [hVal, hSz, hPos]
  refine ⟨hVal, hSz, ?_⟩
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, rfl, fun hNN idx => ?_⟩
  dsimp only; split <;> exact hNN _

private def swap0 (p0 a : Nat) : Nat :=
  if a == p0 then 0 else if a == 0 then p0 else a

private theorem swap0_inv (p0 a : Nat) : swap0 p0 (swap0 p0 a) = a := by
  unfold swap0
  by_cases h1 : a = p0
  · subst h1; by_cases h2 : a = 0 <;> simp [h2]
  · by_cases h2 : a = 0
    · subst h2; simp
    · simp [h1, h2]

private theorem listElem_map_swap0 (p0 x : Nat) (ys : List Nat) :
    List.elem (swap0 p0 x) (ys.map (swap0 p0)) = List.elem x ys := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    simp only [List.map_cons, List.elem_cons]
    have hEq : (swap0 p0 x == swap0 p0 y) = (x == y) := by
      cases h : (x == y)
      · have hNe : x ≠ y := by simpa using h
        have hNeS : swap0 p0 x ≠ swap0 p0 y := fun hs =>
          hNe (by have := congrArg (swap0 p0) hs; simpa [swap0_inv] using this)
        exact beq_false_of_ne hNeS
      · have hE : x = y := beq_iff_eq.mp h; subst hE; simp
    rw [hEq, ih]

private theorem listNodupB_map_swap0 (p0 : Nat) (l : List Nat) :
    listNodupB (l.map (swap0 p0)) = listNodupB l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listNodupB, listElem_map_swap0, ih]

private theorem findIdxNat_map_swap0 (p0 : Nat) (l : List Nat) (a : Nat) :
    findIdxNat (l.map (swap0 p0)) a = findIdxNat l (swap0 p0 a) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, findIdxNat]
    have hEq : (swap0 p0 x == a) = (x == swap0 p0 a) := by
      by_cases h : x = swap0 p0 a
      · subst h; simp [swap0_inv]
      · have hNe : swap0 p0 x ≠ a := fun hs =>
          h (by have := congrArg (swap0 p0) hs; simpa [swap0_inv] using this)
        rw [beq_false_of_ne h, beq_false_of_ne hNe]
    rw [hEq, ih]

private theorem findIdxNat_getElem_lt {l : List Nat} {a : Nat}
    (hNd : listNodupB l = true) (hLt : ∀ x ∈ l, x < l.length) (ha : a < l.length) :
    findIdxNat l a < l.length ∧ l.getD (findIdxNat l a) 0 = a := by
  have hMem : a ∈ l := by
    have hNodup : l.Nodup := by
      have aux : ∀ xs : List Nat, listNodupB xs = true → xs.Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
          refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
          intro hIn
          have hEl : List.elem x xs = true := List.elem_eq_true_of_mem hIn
          rw [hEl] at h; exact Bool.noConfusion h.1
      exact aux l hNd
    have hAllMem : ∀ n (xs : List Nat), xs.length = n → xs.Nodup → (∀ x ∈ xs, x < n) →
        ∀ k < n, k ∈ xs := by
      intro n xs hLen hN hB k hk
      induction n generalizing xs k with
      | zero => omega
      | succ n ih =>
        by_cases hMemK : k ∈ xs
        · exact hMemK
        · by_cases hMemN : n ∈ xs
          · have hKN : k ≠ n := fun h => hMemK (h ▸ hMemN)
            have hkLtN : k < n := by omega
            have hErLen : (xs.erase n).length = n := by
              rw [List.length_erase_of_mem hMemN, hLen]; omega
            have hErNd : (xs.erase n).Nodup := hN.erase n
            have hErB : ∀ x ∈ xs.erase n, x < n := by
              intro x hx
              have hIn : x ∈ xs := List.mem_of_mem_erase hx
              have hNeN : x ≠ n := fun h => by
                subst h; exact List.Nodup.not_mem_erase hN hx
              have := hB x hIn; omega
            exact List.mem_of_mem_erase (ih (xs.erase n) hErLen hErNd hErB k hkLtN)
          · have hSub : ∀ x ∈ xs, x < n := fun x hx => by
              have := hB x hx; have : x ≠ n := fun h => hMemN (h ▸ hx); omega
            cases xs with
            | nil => simp at hLen
            | cons x0 xr =>
              have hXrLen : xr.length = n := by simpa using hLen
              have hXrNd : xr.Nodup := (List.nodup_cons.mp hN).2
              have hX0NotIn : x0 ∉ xr := (List.nodup_cons.mp hN).1
              have hX0In := ih xr hXrLen hXrNd (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
                x0 (hSub x0 List.mem_cons_self)
              exact False.elim (hX0NotIn hX0In)
    exact hAllMem l.length l rfl hNodup hLt a ha
  have aux2 : ∀ (ys : List Nat), a ∈ ys → findIdxNat ys a < ys.length ∧ ys.getD (findIdxNat ys a) 0 = a := by
    intro ys; induction ys with
    | nil => intro h; cases h
    | cons y ys' ihy =>
      intro h; simp only [findIdxNat]
      by_cases hy : y = a
      · subst hy; simp
      · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2⟩ := ihy ((List.mem_cons.mp h).resolve_left (Ne.symm hy))
        refine ⟨by simp; omega, ?_⟩
        rw [show 1 + findIdxNat ys' a = (findIdxNat ys' a) + 1 by omega]
        exact h2
  exact aux2 l hMem

theorem evalTranspose_4d_swap_axis0 {x : TensorVal UInt16} {c h w : Nat} {perm : Array Nat}
    (hSh : x.shape = [1, c, h, w])
    (hPos : x.shape.all (· > 0) = true)
    (hVal : isValidPerm perm = true)
    (hSz : perm.size = 4)
    (hUnit : x.shape.getD (perm.getD 0 0) 0 = 1) :
    let p0 := perm.getD 0 0
    let perm' := perm.map fun a => if a == p0 then 0 else if a == 0 then p0 else a
    evalTranspose perm' x = evalTranspose perm x := by
  intro p0 perm'
  have hValSplit : perm.all (· < perm.size) = true ∧ listNodupB perm.toList = true := by
    simpa [isValidPerm, Bool.and_eq_true] using hVal
  have hp0Lt : p0 < 4 := by
    have h0Lt : 0 < perm.size := by omega
    have hGet : p0 = perm[0]'h0Lt := by simp [p0, Array.getElem?_eq_getElem h0Lt]
    rw [hGet, ← hSz]
    exact of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 0 h0Lt)
  have hPerm'Eq : perm' = perm.map (swap0 p0) := rfl
  have hPerm'Sz : perm'.size = 4 := by simp [perm', hSz]
  have hVal' : isValidPerm perm' = true := by
    simp only [isValidPerm, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Array.all_eq_true]; intro i hi
      rw [hPerm'Sz]
      have hiP : i < perm.size := by simpa [perm'] using hi
      have hAi : perm[i]'hiP < 4 := by
        have := of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 i hiP)
        omega
      simp only [perm', Array.getElem_map]
      by_cases h1 : perm[i]'hiP = p0
      · simp [h1]
      · by_cases h2 : perm[i]'hiP = 0
        · have h0Ne : 0 ≠ p0 := h2 ▸ h1
          simp [h2, h0Ne, hp0Lt]
        · simp [h1, h2, hAi]
    · rw [hPerm'Eq, Array.toList_map, listNodupB_map_swap0]
      exact hValSplit.2
  have hUnitSh : ([1, c, h, w] : List Nat).getD p0 0 = 1 := hSh ▸ hUnit
  have hGetSwap : ∀ a, x.shape.getD (swap0 p0 a) 0 = x.shape.getD a 0 := by
    intro a; unfold swap0
    by_cases h1 : a = p0
    · subst h1; simp [hSh]; exact hUnitSh.symm
    · by_cases h2 : a = 0
      · subst h2; simp [beq_false_of_ne h1, hSh]; exact hUnitSh
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
  have hOutShEq : transposeShape x.shape perm' = transposeShape x.shape perm := by
    unfold transposeShape
    rw [hPerm'Eq, Array.toList_map, List.map_map]
    congr 1; funext a; exact hGetSwap a
  have hNInPos : 0 < shapeProd x.shape := shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hPos)
  have hCond1 : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) = true := by
    rw [hVal, hPos, hSz, hSh]; rfl
  have hCond2 : (isValidPerm perm' && perm'.size == x.shape.length && x.shape.all (· > 0)) = true := by
    rw [hVal', hPos, hPerm'Sz, hSh]; rfl
  unfold evalTranspose
  simp only [hCond2, hCond1, ↓reduceIte, hNInPos, ↓reduceDIte]
  apply congrArg some
  apply tensorVal_ext_u16 hOutShEq
  intro i h1 h2
  dsimp only
  simp only [hOutShEq]
  have hOutPos : ∀ d ∈ transposeShape x.shape perm, d > 0 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    have haLt : a < 4 := by
      rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
      have hj' : j < perm.size := by simpa using hj
      have hGet : perm.toList[j]'hj = perm[j]'hj' := rfl
      rw [hGet]
      have := of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 j hj')
      omega
    have haX : a < x.shape.length := by rw [hSh]; exact haLt
    simp only [List.getD, List.getElem?_eq_getElem haX, Option.getD_some]
    exact (list_all_pos_iff x.shape).mp hPos _ (List.getElem_mem haX)
  have hUnfLt := unflatten_lt (transposeShape x.shape perm) hOutPos i h2
  have hUnfLen := unflatten_length (transposeShape x.shape perm) i
  have hOutLen : (transposeShape x.shape perm).length = 4 := by
    simp [transposeShape, hSz]
  have hPermMemLt : ∀ a ∈ perm.toList, a < perm.toList.length := by
    intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
    have hj' : j < perm.size := by simpa using hj
    simpa using of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 j hj')
  have hCoordZero : ∀ a < 4, x.shape.getD a 0 = 1 →
      (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm).getD a 0) 0 = 0 := by
    intro a ha hA1
    have haLen : a < perm.toList.length := by simpa [hSz] using ha
    have ⟨hFiLt, hFiEq⟩ := findIdxNat_getElem_lt hValSplit.2 hPermMemLt haLen
    have hInvA : (invPerm perm).getD a 0 = findIdxNat perm.toList a := by
      have haP : a < perm.size := by omega
      simp [invPerm, Array.getD, haP]
    rw [hInvA]
    have hFiOut : findIdxNat perm.toList a < (transposeShape x.shape perm).length := by
      rw [hOutLen]; simpa [hSz] using hFiLt
    have hFiUnf : findIdxNat perm.toList a < (unflatten (transposeShape x.shape perm) i).length :=
      hUnfLen.symm ▸ hFiOut
    have hLtDim := hUnfLt (findIdxNat perm.toList a) hFiOut
    have hDimEq : (transposeShape x.shape perm)[findIdxNat perm.toList a]'hFiOut = 1 := by
      simp only [transposeShape, List.getElem_map]
      have hPermElem : perm.toList[findIdxNat perm.toList a]'(by simpa [hSz, hOutLen] using hFiOut) = a := by
        simpa [List.getD, List.getElem?_eq_getElem hFiLt] using hFiEq
      rw [hPermElem]; exact hA1
    have hZero : (unflatten (transposeShape x.shape perm) i)[findIdxNat perm.toList a]'hFiUnf = 0 := by
      omega
    simp [List.getD, List.getElem?_eq_getElem hFiUnf, hZero]
  have hInCoordsEq :
      ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm').getD a 0) 0) =
      ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm).getD a 0) 0) := by
    apply List.map_congr_left
    intro a ha
    have ha4 : a < 4 := by have := List.mem_range.mp ha; rw [hSh] at this; exact this
    have hInv' : (invPerm perm').getD a 0 = (invPerm perm).getD (swap0 p0 a) 0 := by
      have hSwapLt : swap0 p0 a < 4 := by
        unfold swap0
        by_cases h1 : a = p0
        · simp [h1]
        · by_cases h2 : a = 0
          · have h0Ne : 0 ≠ p0 := h2 ▸ h1
            simp [h2, h0Ne, hp0Lt]
          · simp [h1, h2, ha4]
      simp [invPerm, Array.getD, hSz, ha4, hSwapLt, hPerm'Eq, Array.toList_map, findIdxNat_map_swap0]
    rw [hInv']
    by_cases h1 : a = p0
    · subst h1
      rw [show swap0 p0 p0 = 0 by simp [swap0]]
      rw [hCoordZero 0 (by decide) (by rw [hSh]; rfl), hCoordZero p0 hp0Lt hUnit]
    · by_cases h2 : a = 0
      · subst h2
        rw [show swap0 p0 0 = p0 by simp [swap0, beq_false_of_ne h1]]
        rw [hCoordZero p0 hp0Lt hUnit, hCoordZero 0 (by decide) (by rw [hSh]; rfl)]
      · rw [show swap0 p0 a = a by simp [swap0, beq_false_of_ne h1, beq_false_of_ne h2]]
  simp only [hInCoordsEq]

end Vane.Proofs.E2E
