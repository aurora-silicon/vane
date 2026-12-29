module

public import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
public import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
public import Vane.Proofs.E2E.SimTensorOpsHelpers.Materialize
public import Vane.Proofs.E2E.SimTensorOpsHelpers.ConcatGeneral
public import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
public import Vane.Proofs.E2E.SimTensorOpsHelpers.TransposeSwap
import all Vane.Frontend.Lower
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimHelpers.ConcatReshape
import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# ONNX → CoreIR Tensor-Op Simulation Helpers (`Vane.Proofs.E2E.SimTensorOpsHelpers`)

Helper lemmas for tensor view, const-binary, and matrix operators (`Div`, 2D binary lifting,
generalized `Concat`, `Reshape`, `Transpose`, `Slice`, and `MatMul`).

This module holds the final 3D/2D transpose, 2D slice, and `MatMul` preparation lemmas.
The earlier foundational helpers live in the split submodules `SimTensorOpsHelpers.Const`,
`SimTensorOpsHelpers.ChannelRow`, `SimTensorOpsHelpers.Bridged`,
`SimTensorOpsHelpers.Materialize`, `SimTensorOpsHelpers.ConcatGeneral`,
`SimTensorOpsHelpers.Concat2D`, and `SimTensorOpsHelpers.TransposeSwap`,
which are publicly re-exported above.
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

theorem evalTranspose_3d_h1_210_via4d {x : TensorVal UInt16} {m k : Nat}
    (hSh : x.shape = [1, m, k]) (hm : 0 < m) (hk : 0 < k) :
    ∃ t1 t2 : TensorVal UInt16,
      evalReshape #[1, m, 1, k] x = some t1 ∧
      t1.shape = [1, m, 1, k] ∧
      evalTranspose #[0, 3, 1, 2] t1 = some t2 ∧
      t2.shape = [1, k, m, 1] ∧
      evalReshape #[k, m, 1] t2 = evalTranspose #[2, 1, 0] x := by
  have hProd1 : shapeProd (#[1, m, 1, k] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd]
  have hPos1 : (#[1, m, 1, k] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp [hm] | 2 => simp | 3 => simp [hk]
  let t1 : TensorVal UInt16 := { shape := [1, m, 1, k], data := fun idx => x.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, m, 1, k] x = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  have hPerm4 : isValidPerm #[0, 3, 1, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv4 : invPerm #[0, 3, 1, 2] = #[0, 2, 3, 1] := by decide
  have hInv3 : invPerm #[2, 1, 0] = #[2, 1, 0] := by decide
  have hPosT1 : t1.shape.all (· > 0) = true := by simp [t1, hm, hk]
  have hN1Pos : 0 < shapeProd t1.shape := by simp [t1, shapeProd, hm, hk]
  have hNXPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, hm, hk]
  have hC4 : (isValidPerm #[0, 3, 1, 2] && (#[0, 3, 1, 2] : Array Nat).size == t1.shape.length &&
      t1.shape.all (· > 0)) = true := by
    rw [hPerm4, hPosT1]; rfl
  have hC3 : (isValidPerm #[2, 1, 0] && (#[2, 1, 0] : Array Nat).size == x.shape.length &&
      x.shape.all (· > 0)) = true := by
    rw [hSh]; simp [isValidPerm, listNodupB, hm, hk]
  have hTr4Sh : transposeShape t1.shape #[0, 3, 1, 2] = [1, k, m, 1] := by simp [t1, transposeShape]
  have hTr3Sh : transposeShape x.shape #[2, 1, 0] = [k, m, 1] := by rw [hSh]; rfl
  let t2 : TensorVal UInt16 := {
    shape := transposeShape t1.shape #[0, 3, 1, 2]
    data := fun outIdx =>
      let outCoords := unflatten (transposeShape t1.shape #[0, 3, 1, 2]) outIdx.val
      let inCoords := (List.range t1.shape.length).map fun a =>
        outCoords.getD ((invPerm #[0, 3, 1, 2]).getD a 0) 0
      let fIdx := flatIndex t1.shape inCoords
      if hlt : fIdx < shapeProd t1.shape then t1.data ⟨fIdx, hlt⟩ else t1.data ⟨0, hN1Pos⟩
  }
  have hTr4 : evalTranspose #[0, 3, 1, 2] t1 = some t2 := by
    unfold evalTranspose; simp only [hC4, ↓reduceIte, dite_eq_left hN1Pos]; rfl
  refine ⟨t1, t2, hRsh1, rfl, hTr4, hTr4Sh, ?_⟩
  unfold evalTranspose evalReshape
  simp only [hC3, ↓reduceIte, dite_eq_left hNXPos]
  have hProd2 : shapeProd (#[k, m, 1] : Array Nat).toList = shapeProd t2.shape := by
    dsimp only [t2]; rw [hTr4Sh]; simp [shapeProd]
  have hPos2 : (#[k, m, 1] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
    match i with | 0 => simp [hk] | 1 => simp [hm] | 2 => simp
  rw [dite_eq_left hProd2, ite_eq_left hPos2]
  apply congrArg some
  apply tensorVal_ext_u16 (by simpa using hTr3Sh.symm)
  intro i h1 h2
  have hiLt : i < k * m := by simpa [shapeProd] using h1
  have hUnf4 : unflatten [1, k, m, 1] i = [0, i / m, i % m, 0] := by
    simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.mod_one]
  have hUnf3 : unflatten [k, m, 1] i = [i / m, i % m, 0] := by
    simp [unflatten, shapeProd, Nat.mod_one]
  have hR4 : List.range ([1, m, 1, k] : List Nat).length = [0, 1, 2, 3] := rfl
  have hR3 : List.range ([1, m, k] : List Nat).length = [0, 1, 2] := rfl
  have hG0 : (#[0, 2, 3, 1] : Array Nat).getD 0 0 = 0 := rfl
  have hG1 : (#[0, 2, 3, 1] : Array Nat).getD 1 0 = 2 := rfl
  have hG2 : (#[0, 2, 3, 1] : Array Nat).getD 2 0 = 3 := rfl
  have hG3 : (#[0, 2, 3, 1] : Array Nat).getD 3 0 = 1 := rfl
  have hH0 : (#[2, 1, 0] : Array Nat).getD 0 0 = 2 := rfl
  have hH1 : (#[2, 1, 0] : Array Nat).getD 1 0 = 1 := rfl
  have hH2 : (#[2, 1, 0] : Array Nat).getD 2 0 = 0 := rfl
  have hFlEq : flatIndex t1.shape ((List.range t1.shape.length).map fun a =>
        (unflatten (transposeShape t1.shape #[0, 3, 1, 2]) i).getD ((invPerm #[0, 3, 1, 2]).getD a 0) 0) =
      flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape #[2, 1, 0]) i).getD ((invPerm #[2, 1, 0]).getD a 0) 0) := by
    rw [hTr4Sh, hTr3Sh, hUnf4, hUnf3, hInv4, hInv3, hSh]
    change flatIndex [1, m, 1, k] ((List.range ([1, m, 1, k] : List Nat).length).map _) =
      flatIndex [1, m, k] ((List.range ([1, m, k] : List Nat).length).map _)
    rw [hR4, hR3]
    simp only [List.map_cons, List.map_nil, hG0, hG1, hG2, hG3, hH0, hH1, hH2,
      List.getD_cons_zero, List.getD_cons_succ,
      flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  dsimp only [t2]
  simp only [hFlEq]
  have hProdEq : shapeProd t1.shape = shapeProd x.shape := by simp [t1, hSh, shapeProd]
  split
  · rename_i hlt1
    have hlt2 : flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape #[2, 1, 0]) i).getD ((invPerm #[2, 1, 0]).getD a 0) 0) < shapeProd x.shape :=
      hProdEq ▸ hlt1
    simp only [hlt2, ↓reduceDIte]; rfl
  · rename_i hlt1
    have hlt2 : ¬(flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape #[2, 1, 0]) i).getD ((invPerm #[2, 1, 0]).getD a 0) 0) < shapeProd x.shape) :=
      hProdEq ▸ hlt1
    simp only [hlt2, ↓reduceDIte]; rfl

theorem evalTranspose_3d_flat_id {x : TensorVal UInt16} {h m k : Nat} {perm : Array Nat}
    (hSh : x.shape = [h, m, k]) (hh : 0 < h) (hm : 0 < m) (hk : 0 < k)
    (hCase : (h = 1 ∧ (perm = #[1, 0, 2] ∨ perm = #[1, 2, 0])) ∨ (k = 1 ∧ perm = #[2, 0, 1])) :
    evalReshape (transposeShape x.shape perm).toArray x = evalTranspose perm x := by
  have hNInPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, hh, hm, hk]
  rcases hCase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · have hTr : transposeShape x.shape #[1, 0, 2] = [m, 1, k] := by rw [hSh]; rfl
    have hC : (isValidPerm #[1, 0, 2] && (#[1, 0, 2] : Array Nat).size == x.shape.length && x.shape.all (· > 0)) = true := by
      rw [hSh]; simp [isValidPerm, listNodupB, hm, hk]
    have hProd : shapeProd (#[m, 1, k] : Array Nat).toList = shapeProd x.shape := by rw [hSh]; simp [shapeProd]
    have hPosArr : (#[m, 1, k] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
      match i with | 0 => simp [hm] | 1 => simp | 2 => simp [hk]
    unfold evalReshape evalTranspose
    rw [hTr, ite_eq_left hC, dite_eq_left hNInPos, dite_eq_left hProd, ite_eq_left hPosArr]
    apply congrArg some; apply tensorVal_ext_u16 (by rfl)
    intro i h1 h2; dsimp only
    have hiLt : i < m * k := by simpa [shapeProd] using h1
    have hUnf : unflatten [m, 1, k] i = [i / k, 0, i % k] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt (Nat.mod_lt i hk)]
    have hInv : invPerm #[1, 0, 2] = #[1, 0, 2] := by decide
    have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten [m, 1, k] i).getD ((invPerm #[1, 0, 2]).getD a 0) 0) = i := by
      rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      rw [Nat.mul_comm (i / k) k, Nat.div_add_mod]
    have hLtX : i < shapeProd x.shape := by rw [hSh]; simpa [shapeProd] using hiLt
    simp only [hFl, hLtX, ↓reduceDIte]
  · have hTr : transposeShape x.shape #[1, 2, 0] = [m, k, 1] := by rw [hSh]; rfl
    have hC : (isValidPerm #[1, 2, 0] && (#[1, 2, 0] : Array Nat).size == x.shape.length && x.shape.all (· > 0)) = true := by
      rw [hSh]; simp [isValidPerm, listNodupB, hm, hk]
    have hProd : shapeProd (#[m, k, 1] : Array Nat).toList = shapeProd x.shape := by rw [hSh]; simp [shapeProd]
    have hPosArr : (#[m, k, 1] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
      match i with | 0 => simp [hm] | 1 => simp [hk] | 2 => simp
    unfold evalReshape evalTranspose
    rw [hTr, ite_eq_left hC, dite_eq_left hNInPos, dite_eq_left hProd, ite_eq_left hPosArr]
    apply congrArg some; apply tensorVal_ext_u16 (by rfl)
    intro i h1 h2; dsimp only
    have hiLt : i < m * k := by simpa [shapeProd] using h1
    have hUnf : unflatten [m, k, 1] i = [i / k, i % k, 0] := by simp [unflatten, shapeProd, Nat.mod_one]
    have hInv : invPerm #[1, 2, 0] = #[2, 0, 1] := by decide
    have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten [m, k, 1] i).getD ((invPerm #[1, 2, 0]).getD a 0) 0) = i := by
      rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      rw [Nat.mul_comm (i / k) k, Nat.div_add_mod]
    have hLtX : i < shapeProd x.shape := by rw [hSh]; simpa [shapeProd] using hiLt
    simp only [hFl, hLtX, ↓reduceDIte]
  · have hTr : transposeShape x.shape #[2, 0, 1] = [1, h, m] := by rw [hSh]; rfl
    have hC : (isValidPerm #[2, 0, 1] && (#[2, 0, 1] : Array Nat).size == x.shape.length && x.shape.all (· > 0)) = true := by
      rw [hSh]; simp [isValidPerm, listNodupB, hh, hm]
    have hProd : shapeProd (#[1, h, m] : Array Nat).toList = shapeProd x.shape := by rw [hSh]; simp [shapeProd]
    have hPosArr : (#[1, h, m] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
      match i with | 0 => simp | 1 => simp [hh] | 2 => simp [hm]
    unfold evalReshape evalTranspose
    rw [hTr, ite_eq_left hC, dite_eq_left hNInPos, dite_eq_left hProd, ite_eq_left hPosArr]
    apply congrArg some; apply tensorVal_ext_u16 (by rfl)
    intro i h1 h2; dsimp only
    have hiLt : i < h * m := by simpa [shapeProd] using h1
    have hUnf : unflatten [1, h, m] i = [0, i / m, i % m] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hInv : invPerm #[2, 0, 1] = #[1, 2, 0] := by decide
    have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
        (unflatten [1, h, m] i).getD ((invPerm #[2, 0, 1]).getD a 0) 0) = i := by
      rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      rw [Nat.mul_comm (i / m) m, Nat.div_add_mod]
    have hLtX : i < shapeProd x.shape := by rw [hSh]; simpa [shapeProd] using hiLt
    simp only [hFl, hLtX, ↓reduceDIte]

theorem evalTranspose_3d_h1_120_via4d {x : TensorVal UInt16} {m k : Nat}
    (hSh : x.shape = [1, m, k]) (hm : 0 < m) (hk : 0 < k) :
    ∃ t1 t2 : TensorVal UInt16,
      evalReshape #[1, m, 1, k] x = some t1 ∧
      t1.shape = [1, m, 1, k] ∧
      evalTranspose #[0, 1, 3, 2] t1 = some t2 ∧
      t2.shape = [1, m, k, 1] ∧
      evalReshape #[m, k, 1] t2 = evalTranspose #[1, 2, 0] x := by
  have hProd1 : shapeProd (#[1, m, 1, k] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd]
  have hPos1 : (#[1, m, 1, k] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp [hm] | 2 => simp | 3 => simp [hk]
  let t1 : TensorVal UInt16 := { shape := [1, m, 1, k], data := fun idx => x.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, m, 1, k] x = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  obtain ⟨t2, hTr2, hT2Sh, hT2Data⟩ := evalTranspose_0132_h1w hm hk t1 rfl
  have hFlat3 := evalTranspose_3d_flat_id hSh (by decide : 0 < 1) hm hk (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hTrSh3 : transposeShape x.shape #[1, 2, 0] = [m, k, 1] := by rw [hSh]; rfl
  rw [hTrSh3] at hFlat3
  refine ⟨t1, t2, hRsh1, rfl, hTr2, hT2Sh, ?_⟩
  rw [← hFlat3]
  unfold evalReshape
  have hProdT2 : shapeProd (#[m, k, 1] : Array Nat).toList = shapeProd t2.shape := by
    rw [hT2Sh]; simp [shapeProd]
  have hProdX : shapeProd (#[m, k, 1] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd]
  have hPos2 : (#[m, k, 1] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
    match i with | 0 => simp [hm] | 1 => simp [hk] | 2 => simp
  simp only [dite_eq_left hProdT2, dite_eq_left hProdX, hPos2, ↓reduceIte]
  apply congrArg some
  apply tensorVal_ext_u16 (by rfl)
  intro i h1 h2
  have h1' : i < shapeProd t1.shape := by simpa [t1, shapeProd] using h1
  rw [← hT2Data i h1' (hProdT2 ▸ h1)]

theorem validPerm_size2 {perm : Array Nat} (hVal : isValidPerm perm = true) (hSz : perm.size = 2) :
    perm = #[0, 1] ∨ perm = #[1, 0] := by
  have hL : perm.toList.length = 2 := by simpa using hSz
  rcases hEq : perm.toList with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [hEq] at hL
  · simp [hEq] at hL
  · have hArr : perm = #[a, b] := by
      cases perm with | mk data => dsimp only at hEq; subst hEq; rfl
    subst hArr
    simp [isValidPerm, listNodupB] at hVal
    rcases hVal with ⟨⟨ha, hb⟩, hNe⟩
    have hAB : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [hEq] at hL

theorem evalTranspose_2d_flat_id {x y : TensorVal UInt16} {m k : Nat} {perm : Array Nat}
    (hSh : x.shape = [m, k]) (hm : 0 < m) (hk : 0 < k)
    (hVal : isValidPerm perm = true) (hSz : perm.size = 2)
    (hCase : perm = #[0, 1] ∨ m = 1 ∨ k = 1)
    (hEval : evalTranspose perm x = some y) :
    evalReshape (onnxShapeToCoreShape y.shape).toArray (liftOnnxToCoreTensorVal x) =
      some (liftOnnxToCoreTensorVal y) := by
  have hNInPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, hm, hk]
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp [hm, hk]
  have hDataId : shapeProd y.shape = shapeProd x.shape ∧ y.shape.all (· > 0) = true ∧
      ∀ (i : Nat) (h1 : i < shapeProd y.shape) (h2 : i < shapeProd x.shape),
        y.data ⟨i, h1⟩ = x.data ⟨i, h2⟩ := by
    have hC : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) = true := by
      rw [hVal, hPos, hSz, hSh]; rfl
    unfold evalTranspose at hEval
    rw [ite_eq_left hC, dite_eq_left hNInPos, Option.some.injEq] at hEval
    subst hEval
    rcases validPerm_size2 hVal hSz with rfl | rfl
    · have hTr : transposeShape x.shape #[0, 1] = [m, k] := by rw [hSh]; rfl
      refine ⟨by dsimp only; rw [hTr, hSh], by dsimp only; rw [hTr]; simp [hm, hk], fun i h1 h2 => ?_⟩
      dsimp only
      have hUnf : unflatten [m, k] i = [i / k, i % k] := by simp [unflatten, shapeProd]
      have hInv : invPerm #[0, 1] = #[0, 1] := by decide
      have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
          (unflatten [m, k] i).getD ((invPerm #[0, 1]).getD a 0) 0) = i := by
        rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
        rw [Nat.mul_comm (i / k) k, Nat.div_add_mod]
      simp only [hTr, hFl, h2, ↓reduceDIte]
    · have hTr : transposeShape x.shape #[1, 0] = [k, m] := by rw [hSh]; rfl
      have hMK : m = 1 ∨ k = 1 := by
        rcases hCase with h01 | hRest
        · cases h01
        · exact hRest
      refine ⟨by dsimp only; rw [hTr, hSh]; simp [shapeProd, Nat.mul_comm],
        by dsimp only; rw [hTr]; simp [hm, hk], fun i h1 h2 => ?_⟩
      dsimp only
      have hInv : invPerm #[1, 0] = #[1, 0] := by decide
      rcases hMK with rfl | rfl
      · have hUnf : unflatten [k, 1] i = [i, 0] := by simp [unflatten, shapeProd, Nat.mod_one]
        have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
            (unflatten [k, 1] i).getD ((invPerm #[1, 0]).getD a 0) 0) = i := by
          rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
        simp only [hTr, hFl, h2, ↓reduceDIte]
      · have hiLt : i < m := by simpa [hTr, shapeProd] using h1
        have hUnf : unflatten [1, m] i = [0, i] := by
          simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
        have hFl : flatIndex x.shape ((List.range x.shape.length).map fun a =>
            (unflatten [1, m] i).getD ((invPerm #[1, 0]).getD a 0) 0) = i := by
          rw [hSh, hUnf, hInv]; simp [List.range, List.range.loop, flatIndex, shapeProd]
        simp only [hTr, hFl, h2, ↓reduceDIte]
  obtain ⟨hProdY, hPosY, hId⟩ := hDataId
  have hProdCore : shapeProd (onnxShapeToCoreShape y.shape).toArray.toList =
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    simp [shapeProd_onnxShapeToCoreShape, liftOnnxToCoreTensorVal_shape, hProdY]
  have hPosArr : (onnxShapeToCoreShape y.shape).toArray.all (· > 0) = true := by
    have hCP := onnxShapeToCoreShape_all_pos hPosY
    rw [Array.all_eq_true]; intro i hi
    exact (List.all_eq_true.mp hCP) (onnxShapeToCoreShape y.shape)[i] (List.getElem_mem hi)
  unfold evalReshape
  rw [dite_eq_left hProdCore, ite_eq_left hPosArr]
  apply congrArg some
  apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal_shape])
  intro i h1 h2
  have hLtY : i < shapeProd y.shape := by simpa [shapeProd_onnxShapeToCoreShape] using h1
  have hLtX : i < shapeProd x.shape := hProdY ▸ hLtY
  dsimp only
  rw [liftOnnxToCoreTensorVal_data x i _ hLtX, liftOnnxToCoreTensorVal_data y i h2 hLtY]
  exact (hId i hLtY hLtX).symm

theorem evalTranspose_2d_lift {x y : TensorVal UInt16} {m k : Nat} {perm : Array Nat}
    (hSh : x.shape = [m, k]) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hVal : isValidPerm perm = true) (hSz : perm.size = 2) (hNe01 : perm ≠ #[0, 1])
    (hEval : evalTranspose perm x = some y) :
    evalTranspose #[0, 2, 1] (liftOnnxToCoreTensorVal x) = some (liftOnnxToCoreTensorVal y) := by
  have hPerm10 : perm = #[1, 0] := (validPerm_size2 hVal hSz).resolve_left hNe01
  subst hPerm10
  have hNInPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, show 0 < m by omega, show 0 < k by omega]
  have hC1 : (isValidPerm #[1, 0] && (#[1, 0] : Array Nat).size == x.shape.length && x.shape.all (· > 0)) = true := by
    rw [hSh]; simp [isValidPerm, listNodupB, show 0 < m by omega, show 0 < k by omega]
  unfold evalTranspose at hEval
  rw [ite_eq_left hC1, dite_eq_left hNInPos, Option.some.injEq] at hEval
  subst hEval
  have hTr1 : transposeShape x.shape #[1, 0] = [k, m] := by rw [hSh]; rfl
  have hLXSh : (liftOnnxToCoreTensorVal x).shape = [1, m, k] := by
    rw [liftOnnxToCoreTensorVal_shape, hSh]; simp [onnxShapeToCoreShape, hm, show 1 ≤ k by omega]
  have hLYSh : onnxShapeToCoreShape (transposeShape x.shape #[1, 0]) = [1, k, m] := by
    rw [hTr1]; simp [onnxShapeToCoreShape, hk, show 1 ≤ m by omega]
  have hC2 : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == (liftOnnxToCoreTensorVal x).shape.length &&
      (liftOnnxToCoreTensorVal x).shape.all (· > 0)) = true := by
    rw [hLXSh]; simp [isValidPerm, listNodupB, show 0 < m by omega, show 0 < k by omega]
  have hNInPos2 : 0 < shapeProd (liftOnnxToCoreTensorVal x).shape := by
    rw [hLXSh]; simp [shapeProd, show 0 < m by omega, show 0 < k by omega]
  have hTr2 : transposeShape (liftOnnxToCoreTensorVal x).shape #[0, 2, 1] = [1, k, m] := by
    rw [hLXSh]; rfl
  unfold evalTranspose
  rw [ite_eq_left hC2, dite_eq_left hNInPos2]
  apply congrArg some
  apply tensorVal_ext_u16 (by
    change transposeShape (liftOnnxToCoreTensorVal x).shape #[0, 2, 1] =
      onnxShapeToCoreShape (transposeShape x.shape #[1, 0])
    exact hTr2.trans hLYSh.symm)
  intro i h1 h2
  have hiLt : i < k * m := by simpa [hTr2, shapeProd] using h1
  have hUnf3 : unflatten [1, k, m] i = [0, i / m, i % m] := by
    simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
  have hUnf2 : unflatten [k, m] i = [i / m, i % m] := by simp [unflatten, shapeProd]
  have hInv3 : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
  have hInv2 : invPerm #[1, 0] = #[1, 0] := by decide
  have hFl3 : flatIndex (liftOnnxToCoreTensorVal x).shape ((List.range (liftOnnxToCoreTensorVal x).shape.length).map fun a =>
      (unflatten [1, k, m] i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) = (i % m) * k + i / m := by
    rw [hLXSh, hUnf3, hInv3]; simp [List.range, List.range.loop, flatIndex, shapeProd]
  have hFl2 : flatIndex x.shape ((List.range x.shape.length).map fun a =>
      (unflatten [k, m] i).getD ((invPerm #[1, 0]).getD a 0) 0) = (i % m) * k + i / m := by
    rw [hSh, hUnf2, hInv2]; simp [List.range, List.range.loop, flatIndex, shapeProd]
  have hBnd : (i % m) * k + i / m < m * k :=
    ProofHelpers.mul_add_lt_mul (Nat.mod_lt i (by omega)) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  have hLt3 : flatIndex (liftOnnxToCoreTensorVal x).shape
      ((List.range (liftOnnxToCoreTensorVal x).shape.length).map fun a =>
        (unflatten [1, k, m] i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) <
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    rw [hFl3, hLXSh]; simpa [shapeProd] using hBnd
  have hLt2 : flatIndex x.shape
      ((List.range x.shape.length).map fun a =>
        (unflatten [k, m] i).getD ((invPerm #[1, 0]).getD a 0) 0) <
      shapeProd x.shape := by
    rw [hFl2, hSh]; simpa [shapeProd] using hBnd
  have hLtY : i < shapeProd (transposeShape x.shape #[1, 0]) := by rw [hTr1]; simpa [shapeProd] using hiLt
  rw [liftOnnxToCoreTensorVal_data _ i h2 hLtY]
  dsimp only
  simp only [hTr2, hTr1, hLt3, hLt2, ↓reduceDIte]
  have hLtX3 : flatIndex (liftOnnxToCoreTensorVal x).shape
      ((List.range (liftOnnxToCoreTensorVal x).shape.length).map fun a =>
        (unflatten [1, k, m] i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) <
      shapeProd x.shape := by rw [hFl3, hSh]; simpa [shapeProd] using hBnd
  rw [liftOnnxToCoreTensorVal_data x _ hLt3 hLtX3]
  congr 1; exact Fin.ext (hFl3.trans hFl2.symm)

theorem evalSlice_exists_of_valid {x : TensorVal UInt16} {beg en st : Array Nat}
    (hPos : x.shape.all (· > 0) = true)
    (hVal : validSliceParams x.shape beg en st = true) :
    ∃ y : TensorVal UInt16,
      evalSlice beg en st x = some y ∧
      y.shape = sliceShape x.shape beg en st ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hNInPos : 0 < shapeProd x.shape := shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hPos)
  unfold evalSlice
  rw [ite_eq_left (by simp [hVal, hPos]), dite_eq_left hNInPos]
  refine ⟨_, rfl, rfl, fun hNN idx => ?_⟩
  dsimp only; split <;> exact hNN _

theorem evalSlice_2d_lift {x y : TensorVal UInt16} {m k : Nat} {beg en st : Array Nat}
    (hSh : x.shape = [m, k]) (hm : 2 ≤ m) (hk : 0 < k)
    (hVal : validSliceParams x.shape beg en st = true)
    (hEval : evalSlice beg en st x = some y) :
    let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
    let en3 := #[1, en.getD 0 0, en.getD 1 0]
    let st3 := #[1, st.getD 0 0, st.getD 1 0]
    let o0 := y.shape.getD 0 0
    let o1 := y.shape.getD 1 0
    y.shape = [o0, o1] ∧ 0 < o0 ∧ 0 < o1 ∧
    ∃ y3 : TensorVal UInt16,
      evalSlice beg3 en3 st3 (liftOnnxToCoreTensorVal x) = some y3 ∧
      y3.shape = [1, o0, o1] ∧
      (o0 = 1 → evalReshape #[1, o1] y3 = some (liftOnnxToCoreTensorVal y)) ∧
      (o0 ≠ 1 → y3 = liftOnnxToCoreTensorVal y) := by
  intro beg3 en3 st3 o0 o1
  have hPosX : x.shape.all (· > 0) = true := by rw [hSh]; simp [show 0 < m by omega, hk]
  have hNInPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, show 0 < m by omega, hk]
  have hV := hVal
  rw [hSh] at hV
  unfold validSliceParams at hV
  simp only [List.length_cons, List.length_nil, List.range, List.range.loop, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hV
  obtain ⟨⟨⟨hBSz, hESz⟩, hSSz⟩, ⟨⟨⟨hs0, hb0⟩, he0⟩, ⟨⟨hs1, hb1⟩, he1⟩⟩⟩ := hV
  unfold evalSlice at hEval
  rw [ite_eq_left (by simp [hVal, hPosX]), dite_eq_left hNInPos, Option.some.injEq] at hEval
  subst hEval
  have hSlSh : sliceShape x.shape beg en st =
      [sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0),
       sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0)] := by
    rw [hSh]; simp [sliceShape, List.range, List.range.loop]
  have hO0 : o0 = sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0) := by
    simp [o0, hSlSh]
  have hO1 : o1 = sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0) := by
    simp [o1, hSlSh]
  have hO0Pos : 0 < o0 := by
    rw [hO0]; unfold sliceAxisDim
    have h1 : (st.getD 0 0 == 0 || decide (en.getD 0 0 ≤ beg.getD 0 0)) = false := by
      rw [beq_false_of_ne (by omega), decide_eq_false (by omega)]; rfl
    simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact Nat.div_pos (by omega) hs0
  have hO1Pos : 0 < o1 := by
    rw [hO1]; unfold sliceAxisDim
    have h1 : (st.getD 1 0 == 0 || decide (en.getD 1 0 ≤ beg.getD 1 0)) = false := by
      rw [beq_false_of_ne (by omega), decide_eq_false (by omega)]; rfl
    simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact Nat.div_pos (by omega) hs1
  have hYSh : sliceShape x.shape beg en st = [o0, o1] := by rw [hSlSh, ← hO0, ← hO1]
  have hLXSh : (liftOnnxToCoreTensorVal x).shape = [1, m, k] := by
    rw [liftOnnxToCoreTensorVal_shape, hSh]; simp [onnxShapeToCoreShape, hm, show 1 ≤ k by omega]
  have hVal3 : validSliceParams (liftOnnxToCoreTensorVal x).shape beg3 en3 st3 = true := by
    rw [hLXSh]; unfold validSliceParams
    simp only [beg3, en3, st3, List.length_cons, List.length_nil,
      List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    have hg0 : ([1, m, k] : List Nat).getD 0 0 = 1 := rfl
    have hg1 : ([1, m, k] : List Nat).getD 1 0 = m := rfl
    have hg2 : ([1, m, k] : List Nat).getD 2 0 = k := rfl
    have hb3_0 : (#[0, beg.getD 0 0, beg.getD 1 0] : Array Nat).getD 0 0 = 0 := rfl
    have hb3_1 : (#[0, beg.getD 0 0, beg.getD 1 0] : Array Nat).getD 1 0 = beg.getD 0 0 := rfl
    have hb3_2 : (#[0, beg.getD 0 0, beg.getD 1 0] : Array Nat).getD 2 0 = beg.getD 1 0 := rfl
    have he3_0 : (#[1, en.getD 0 0, en.getD 1 0] : Array Nat).getD 0 0 = 1 := rfl
    have he3_1 : (#[1, en.getD 0 0, en.getD 1 0] : Array Nat).getD 1 0 = en.getD 0 0 := rfl
    have he3_2 : (#[1, en.getD 0 0, en.getD 1 0] : Array Nat).getD 2 0 = en.getD 1 0 := rfl
    have hs3_0 : (#[1, st.getD 0 0, st.getD 1 0] : Array Nat).getD 0 0 = 1 := rfl
    have hs3_1 : (#[1, st.getD 0 0, st.getD 1 0] : Array Nat).getD 1 0 = st.getD 0 0 := rfl
    have hs3_2 : (#[1, st.getD 0 0, st.getD 1 0] : Array Nat).getD 2 0 = st.getD 1 0 := rfl
    rw [hg0, hg1, hg2, hb3_0, hb3_1, hb3_2, he3_0, he3_1, he3_2, hs3_0, hs3_1, hs3_2]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨⟨hs0, hb0⟩, he0⟩, ⟨⟨hs1, hb1⟩, he1⟩⟩⟩⟩
  have hPos3 : (liftOnnxToCoreTensorVal x).shape.all (· > 0) = true := by
    rw [hLXSh]; simp [show 0 < m by omega, hk]
  have hNInPos3 : 0 < shapeProd (liftOnnxToCoreTensorVal x).shape := by
    rw [hLXSh]; simp [shapeProd, show 0 < m by omega, hk]
  have hSlSh3 : sliceShape (liftOnnxToCoreTensorVal x).shape beg3 en3 st3 = [1, o0, o1] := by
    rw [hLXSh, hO0, hO1]
    simp [sliceShape, List.range, List.range.loop, beg3, en3, st3, sliceAxisDim]
  refine ⟨hYSh, hO0Pos, hO1Pos, ?_⟩
  unfold evalSlice
  rw [ite_eq_left (by simp [hVal3, hPos3]), dite_eq_left hNInPos3]
  refine ⟨_, rfl, hSlSh3, ?_, ?_⟩
  · intro hO01
    unfold evalReshape
    have hProd : shapeProd (#[1, o1] : Array Nat).toList = shapeProd (sliceShape (liftOnnxToCoreTensorVal x).shape beg3 en3 st3) := by
      rw [hSlSh3, hO01]; simp [shapeProd]
    have hPosArr : (#[1, o1] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 2 := hi
      match i with | 0 => simp | 1 => simp [hO1Pos]
    rw [dite_eq_left hProd, ite_eq_left hPosArr]
    have hLYSh : onnxShapeToCoreShape (sliceShape x.shape beg en st) = [1, o1] := by
      rw [hYSh, hO01]; rfl
    apply congrArg some
    apply tensorVal_ext_u16 (by
      change #[1, o1].toList = onnxShapeToCoreShape (sliceShape x.shape beg en st)
      exact hLYSh.symm)
    intro i h1 h2
    have hiLt : i < o0 * o1 := by rw [hO01]; simpa [shapeProd] using h1
    have hUnf3 : unflatten [1, o0, o1] i = [0, i / o1, i % o1] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hUnf2 : unflatten [o0, o1] i = [i / o1, i % o1] := by simp [unflatten, shapeProd]
    have hLtY : i < shapeProd (sliceShape x.shape beg en st) := by rw [hYSh]; simpa [shapeProd] using hiLt
    rw [liftOnnxToCoreTensorVal_data _ i h2 hLtY]
    dsimp only
    simp only [hSlSh3, hYSh, hUnf3, hUnf2]
    have hFlEq : flatIndex (liftOnnxToCoreTensorVal x).shape
        ((List.range (liftOnnxToCoreTensorVal x).shape.length).map fun j =>
          beg3.getD j 0 + ([0, i / o1, i % o1] : List Nat).getD j 0 * st3.getD j 0) =
        flatIndex x.shape
          ((List.range x.shape.length).map fun j =>
            beg.getD j 0 + ([i / o1, i % o1] : List Nat).getD j 0 * st.getD j 0) := by
      rw [hLXSh, hSh]; simp [List.range, List.range.loop, beg3, st3, flatIndex, shapeProd]
    have hProdEq : shapeProd (liftOnnxToCoreTensorVal x).shape = shapeProd x.shape := by
      rw [hLXSh, hSh]; simp [shapeProd]
    simp only [hFlEq, hProdEq]
    split
    · rename_i hLt; exact liftOnnxToCoreTensorVal_data x _ (hProdEq ▸ hLt) hLt
    · exact liftOnnxToCoreTensorVal_data x 0 hNInPos3 hNInPos
  · intro hO0Ne1
    have hO0Ge2 : o0 ≥ 2 := by omega
    have hLYSh : onnxShapeToCoreShape (sliceShape x.shape beg en st) = [1, o0, o1] := by
      rw [hYSh]; simp [onnxShapeToCoreShape, hO0Ge2, show 1 ≤ o1 by omega]
    apply tensorVal_ext_u16 (by
      change sliceShape (liftOnnxToCoreTensorVal x).shape beg3 en3 st3 =
        onnxShapeToCoreShape (sliceShape x.shape beg en st)
      exact hSlSh3.trans hLYSh.symm)
    intro i h1 h2
    have hiLt : i < o0 * o1 := by simpa [hSlSh3, shapeProd] using h1
    have hUnf3 : unflatten [1, o0, o1] i = [0, i / o1, i % o1] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hUnf2 : unflatten [o0, o1] i = [i / o1, i % o1] := by simp [unflatten, shapeProd]
    have hLtY : i < shapeProd (sliceShape x.shape beg en st) := by rw [hYSh]; simpa [shapeProd] using hiLt
    rw [liftOnnxToCoreTensorVal_data _ i h2 hLtY]
    dsimp only
    simp only [hSlSh3, hYSh, hUnf3, hUnf2]
    have hFlEq : flatIndex (liftOnnxToCoreTensorVal x).shape
        ((List.range (liftOnnxToCoreTensorVal x).shape.length).map fun j =>
          beg3.getD j 0 + ([0, i / o1, i % o1] : List Nat).getD j 0 * st3.getD j 0) =
        flatIndex x.shape
          ((List.range x.shape.length).map fun j =>
            beg.getD j 0 + ([i / o1, i % o1] : List Nat).getD j 0 * st.getD j 0) := by
      rw [hLXSh, hSh]; simp [List.range, List.range.loop, beg3, st3, flatIndex, shapeProd]
    have hProdEq : shapeProd (liftOnnxToCoreTensorVal x).shape = shapeProd x.shape := by
      rw [hLXSh, hSh]; simp [shapeProd]
    simp only [hFlEq, hProdEq]
    split
    · rename_i hLt; exact liftOnnxToCoreTensorVal_data x _ (hProdEq ▸ hLt) hLt
    · exact liftOnnxToCoreTensorVal_data x 0 hNInPos3 hNInPos

theorem prepareMatMulOperand_sim
    {baseName : String} {inits : List OnnxInitSpec} {nextVid nv1 vid outVid : Nat}
    {inName : String} {sh targetSh : List Nat} {isConst : Bool}
    {nds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hPrep : prepareMatMulOperand baseName inits nextVid inName vid sh isConst targetSh = .ok (nv1, outVid, nds))
    (hVidLt : vid < nextVid)
    (hOnnx : onnxValEnvLookup envOnnx inName = some tv)
    (hCore : envCore vid = some (liftFp16Tensor (if isConst then tv else liftOnnxToCoreTensorVal tv)))
    (hSh : tv.shape = sh)
    (hProd : shapeProd targetSh = shapeProd sh)
    (hPosT : targetSh.all (· > 0) = true)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envMid : Env CoreQuantScalar) (tvOut : TensorVal UInt16),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid outVid = some (liftFp16Tensor tvOut) ∧
      tvOut.shape = targetSh ∧
      (∀ (i : Nat) (h1 : i < shapeProd tvOut.shape) (h2 : i < shapeProd tv.shape),
        tvOut.data ⟨i, h1⟩ = tv.data ⟨i, h2⟩) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) := by
  unfold prepareMatMulOperand at hPrep
  cases hIsC : isConst with
  | true =>
    rw [hIsC] at hPrep hCore; dsimp only [↓reduceIte] at hPrep hCore
    cases hSpec : lookupOnnxInitSpec inits inName with
    | none => rw [hSpec] at hPrep; cases hPrep
    | some spec =>
      rw [hSpec] at hPrep
      have hLuSpec := hInit inName spec hSpec
      have hEqT := Option.some.inj (hOnnx.symm.trans hLuSpec)
      subst hEqT
      obtain ⟨envMid, hNv1, hLe, _, _, hNoLut, hEval, _, hFrLo, hFrHi, hEnvOut⟩ :=
        materializeConstAsActivation_sim hPrep
      refine ⟨envMid, { shape := targetSh, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 },
        by omega, by omega, hNoLut, hEval, hEnvOut, rfl, (fun _ _ _ => rfl), hFrLo, hFrHi⟩
  | false =>
    rw [hIsC] at hPrep hCore; dsimp only [Bool.false_eq_true, ↓reduceIte] at hPrep hCore
    by_cases hEqSh : onnxShapeToCoreShape sh == targetSh
    · rw [ite_eq_left hEqSh] at hPrep; cases hPrep
      have hCoreSh : (liftOnnxToCoreTensorVal tv).shape = targetSh := by
        rw [liftOnnxToCoreTensorVal_shape, hSh]; exact beq_iff_eq.mp hEqSh
      exact ⟨envCore, liftOnnxToCoreTensorVal tv, Nat.le_refl _, hVidLt,
        (fun _ h => by cases h), rfl, hCore, hCoreSh,
        (fun i h1 h2 => liftOnnxToCoreTensorVal_data tv i h1 h2),
        (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hNe : (onnxShapeToCoreShape sh == targetSh) = false := Bool.eq_false_iff.mpr hEqSh
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hPrep
      cases hEmit : emitReshapeBridged s!"{baseName}_rsh" vid (onnxShapeToCoreShape sh) targetSh nextVid with
      | mk nvR pairR =>
        cases pairR with
        | mk outVidR ndsR =>
          rw [hEmit] at hPrep; dsimp only at hPrep; cases hPrep
          have hProdCore : shapeProd targetSh.toArray.toList = shapeProd (liftOnnxToCoreTensorVal tv).shape := by
            simp [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hSh, hProd]
          have hPosArr : targetSh.toArray.all (· > 0) = true := by
            rw [Array.all_eq_true]; intro i hi
            exact (List.all_eq_true.mp hPosT) targetSh[i] (List.getElem_mem hi)
          let tvOut : TensorVal UInt16 := {
            shape := targetSh
            data := fun idx => (liftOnnxToCoreTensorVal tv).data ⟨idx.val, hProdCore ▸ idx.isLt⟩
          }
          have hRsh : evalReshape targetSh.toArray (liftOnnxToCoreTensorVal tv) = some tvOut := by
            unfold evalReshape
            rw [dite_eq_left hProdCore, ite_eq_left hPosArr]
          have hCoreSh : (liftOnnxToCoreTensorVal tv).shape = onnxShapeToCoreShape sh := by
            rw [liftOnnxToCoreTensorVal_shape, hSh]
          obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalNds, hFrLo, hFrHi⟩ :=
            emitReshapeBridged_sim hEmit hVidLt hCore hCoreSh hRsh
          refine ⟨Env.set envMid outVid (liftFp16Tensor tvOut), tvOut,
            by rw [hNvEq]; exact Nat.le_succ_of_le hLeOut,
            by rw [hNvEq]; exact Nat.lt_succ_self _,
            hNoLut, hEvalNds, by simp [Env.set], rfl,
            (fun i h1 h2 => liftOnnxToCoreTensorVal_data tv i _ h2),
            (fun v hv => by
              simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVid)]
              exact hFrLo v hv),
            (fun v hv => by
              simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVid)]
              exact hFrHi v (by omega))⟩

private theorem concatLookup_replicate_dim1 (n coord : Nat) (b4 : TensorVal UInt16)
    (hD1 : b4.shape.getD 1 0 = 1) (hLt : coord < n) :
    concatLookup 1 (List.replicate n b4) coord = some (b4, 0) := by
  induction n generalizing coord with
  | zero => omega
  | succ m ih =>
    simp only [List.replicate_succ, concatLookup, hD1]
    cases coord with
    | zero => simp
    | succ c' =>
      simp only [show ¬(c' + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact ih c' (by omega)

theorem evalConcat_replicate_broadcastMatMulRhs2D (heads k n : Nat) (b b4 : TensorVal UInt16)
    (hh : 0 < heads) (hk : 0 < k) (hn : 0 < n)
    (hB : b.shape = [k, n]) (hB4 : b4.shape = [1, 1, k, n])
    (hData : ∀ (i : Nat) (h1 : i < shapeProd b4.shape) (h2 : i < shapeProd b.shape),
      b4.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) :
    evalConcat 1 (List.replicate heads b4) =
      some (broadcastMatMulRhs2D true heads k n b hB (Nat.mul_pos hk hn)) := by
  have hFoldSum : ∀ (m acc : Nat),
      (List.replicate m b4).foldl (fun a t => a + t.shape.getD 1 0) acc = acc + m := by
    have hD1 : b4.shape.getD 1 0 = 1 := by rw [hB4]; rfl
    intro m; induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc; simp only [List.replicate_succ, List.foldl_cons, hD1]
      rw [ih]; omega
  cases hH : heads with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ]
    have hCond1 : (decide (1 ≥ b4.shape.length) || !b4.shape.all (· > 0)) = false := by
      rw [hB4]; simp [hk, hn]
    have hN0Pos : 0 < shapeProd b4.shape := by rw [hB4]; simp [shapeProd, hk, hn]
    have hCompat : ((b4 :: List.replicate m b4).all fun t =>
        t.shape.length == b4.shape.length && t.shape.all (· > 0) &&
        (List.range b4.shape.length).all fun i => i == 1 || t.shape.getD i 0 == b4.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      have hEq : t = b4 := by
        rcases List.mem_cons.mp ht with rfl | hR
        · rfl
        · exact List.eq_of_mem_replicate hR
      subst hEq; rw [hB4]; simp [hk, hn]
    have hOutSh : ((List.range b4.shape.length).map fun i =>
        if i == 1 then (b4 :: List.replicate m b4).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else b4.shape.getD i 0) = [1, m + 1, k, n] := by
      have hSum : (b4 :: List.replicate m b4).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = m + 1 := by
        simpa [List.replicate_succ] using hFoldSum (m + 1) 0
      rw [hSum, hB4]; simp [List.range, List.range.loop]
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    congr 1
    apply tensorVal_ext_u16 (by simpa [broadcastMatMulRhs2D] using hOutSh)
    intro i h1 h2
    have hiLt : i < (m + 1) * (k * n) := by
      simpa [broadcastMatMulRhs2D, shapeProd, Nat.mul_assoc] using h2
    have hHeadLt : i / (k * n) < m + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hUnf : unflatten [1, m + 1, k, n] i = [0, i / (k * n), (i % (k * n)) / n, i % n] := by
      have hModN : (i % (k * n)) % n = i % n := Nat.mod_mul_left_mod i k n
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, hModN]
    dsimp only [broadcastMatMulRhs2D]
    simp only [hOutSh, hUnf]
    have hCL : concatLookup 1 (b4 :: List.replicate m b4) (([0, i / (k * n), (i % (k * n)) / n, i % n] : List Nat).getD 1 0) =
        some (b4, 0) := by
      change concatLookup 1 (List.replicate (m + 1) b4) (i / (k * n)) = some (b4, 0)
      exact concatLookup_replicate_dim1 (m + 1) (i / (k * n)) b4 (by rw [hB4]; rfl) hHeadLt
    rw [hCL]; dsimp only
    have hFl : flatIndex b4.shape ((List.range b4.shape.length).map fun j =>
        if j == 1 then 0 else ([0, i / (k * n), (i % (k * n)) / n, i % n] : List Nat).getD j 0) = i % (k * n) := by
      rw [hB4]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      have hModN : (i % (k * n)) % n = i % n := Nat.mod_mul_left_mod i k n
      rw [← hModN, Nat.mul_comm ((i % (k * n)) / n) n, Nat.div_add_mod]
    have hModLt : i % (k * n) < shapeProd b4.shape := by
      rw [hB4]; simpa [shapeProd] using Nat.mod_lt i (Nat.mul_pos hk hn)
    have hLtFl : flatIndex b4.shape ((List.range b4.shape.length).map fun j =>
        if j == 1 then 0 else ([0, i / (k * n), (i % (k * n)) / n, i % n] : List Nat).getD j 0) < shapeProd b4.shape := by
      rw [hFl]; exact hModLt
    rw [dite_eq_left hLtFl]
    have hFin : (⟨flatIndex b4.shape ((List.range b4.shape.length).map fun j =>
        if j == 1 then 0 else ([0, i / (k * n), (i % (k * n)) / n, i % n] : List Nat).getD j 0), hLtFl⟩ :
        Fin (shapeProd b4.shape)) = ⟨i % (k * n), hModLt⟩ := Fin.ext hFl
    rw [hFin]
    exact hData (i % (k * n)) hModLt (by rw [hB]; simpa [shapeProd] using Nat.mod_lt i (Nat.mul_pos hk hn))

theorem prepareMatMulBroadcastRhs2D_sim
    {baseName : String} {inits : List OnnxInitSpec} {is4D : Bool}
    {heads k n nextVid nv1 vid outVid : Nat}
    {inName : String} {isConst : Bool} {nds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hPrep : prepareMatMulBroadcastRhs2D baseName inits is4D heads k n nextVid inName vid isConst =
      .ok (nv1, outVid, nds))
    (hh : 0 < heads) (hk : 0 < k) (hn : 0 < n)
    (hVidLt : vid < nextVid)
    (hOnnx : onnxValEnvLookup envOnnx inName = some tv)
    (hCore : envCore vid = some (liftFp16Tensor (if isConst then tv else liftOnnxToCoreTensorVal tv)))
    (hSh : tv.shape = [k, n])
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ envMid : Env CoreQuantScalar,
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid outVid = some (liftFp16Tensor (broadcastMatMulRhs2D is4D heads k n tv hSh (Nat.mul_pos hk hn))) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) := by
  have hLookupRep : ∀ (m : Nat) (env : Env CoreQuantScalar) (v : ValueId) (x : TensorVal CoreQuantScalar),
      env v = some x → lookupAll env (List.replicate m v) = some (List.replicate m x) := by
    intro m env v x hV
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, lookupAll, hV, ih]
  unfold prepareMatMulBroadcastRhs2D at hPrep
  by_cases hH1 : heads == 1
  · rw [ite_eq_left hH1] at hPrep
    have hH1' : heads = 1 := beq_iff_eq.mp hH1
    subst hH1'
    have hProd : shapeProd (if is4D then [1, 1, k, n] else [1, k, n]) = shapeProd [k, n] := by
      cases is4D <;> simp [shapeProd]
    have hPosT : (if is4D then [1, 1, k, n] else [1, k, n]).all (· > 0) = true := by
      cases is4D <;> simp [hk, hn]
    obtain ⟨envMid, tvOut, hLe, hOutLt, hNoLut, hEval, hEnvOut, hShOut, hDataOut, hFrLo, hFrHi⟩ :=
      prepareMatMulOperand_sim hPrep hVidLt hOnnx hCore hSh hProd hPosT hInit
    have hEqBroad : tvOut = broadcastMatMulRhs2D is4D 1 k n tv hSh (Nat.mul_pos hk hn) := by
      apply tensorVal_ext_u16 hShOut
      intro i h1 h2
      have hiLt : i < k * n := by
        cases is4D <;> simpa [broadcastMatMulRhs2D, shapeProd] using h2
      have hModEq : i % (k * n) = i := Nat.mod_eq_of_lt hiLt
      dsimp only [broadcastMatMulRhs2D]
      have hLtB : i < shapeProd tv.shape := by rw [hSh]; simpa [shapeProd] using hiLt
      rw [hDataOut i h1 hLtB]
      congr 1; exact Fin.ext hModEq.symm
    rw [hEqBroad] at hEnvOut
    exact ⟨envMid, hLe, hOutLt, hNoLut, hEval, hEnvOut, hFrLo, hFrHi⟩
  · have hHNe1 : (heads == 1) = false := Bool.eq_false_iff.mpr hH1
    simp only [hHNe1, Bool.false_eq_true, ↓reduceIte] at hPrep
    -- Both isConst = true and isConst = false construct b4 at nextVid with shape [1, 1, k, n],
    -- then .concat 1 into nextVid+1, then optional .reshape #[heads, k, n] into nextVid+2.
    have hStep0 : ∃ (nd0 : IRNode CoreOp) (b4 : TensorVal UInt16),
        (∀ a, nd0.op ≠ .lut a) ∧
        evalNode onnxCoreQuantSem envCore nd0 = some (Env.set envCore nextVid (liftFp16Tensor b4)) ∧
        b4.shape = [1, 1, k, n] ∧
        (∀ (i : Nat) (h1 : i < shapeProd b4.shape) (h2 : i < shapeProd tv.shape),
          b4.data ⟨i, h1⟩ = tv.data ⟨i, h2⟩) ∧
        (if is4D then
          nv1 = nextVid + 2 ∧ outVid = nextVid + 1 ∧
          nds = [nd0, { name := s!"{baseName}_bcat", op := .concat 1,
                        inputs := Array.replicate heads nextVid,
                        outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })] }]
        else
          nv1 = nextVid + 3 ∧ outVid = nextVid + 2 ∧
          nds = [nd0, { name := s!"{baseName}_bcat", op := .concat 1,
                        inputs := Array.replicate heads nextVid,
                        outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })] },
                      { name := s!"{baseName}_brsh", op := .reshape #[heads, k, n],
                        inputs := #[nextVid + 1],
                        outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })] }]) := by
      cases hIsC : isConst with
      | true =>
        rw [hIsC] at hPrep
        cases hSpec : lookupOnnxInitSpec inits inName with
        | none => rw [hSpec] at hPrep; cases hPrep
        | some spec =>
          rw [hSpec] at hPrep
          have hLuSpec := hInit inName spec hSpec
          have hEqT := Option.some.inj (hOnnx.symm.trans hLuSpec)
          subst hEqT
          have hSz' : spec.fp16Bytes.size = 2 * shapeProd [1, 1, k, n] := by
            rw [spec.bytesSize]; dsimp only at hSh; rw [hSh]; simp [shapeProd]
          have hPos4 : ([1, 1, k, n] : List Nat).all (· > 0) = true := by simp [hk, hn]
          let b4 : TensorVal UInt16 := {
            shape := [1, 1, k, n]
            data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
          }
          have hEvalC := evalCoreConstNode_sim envCore
            s!"{baseName}_bc0" spec.fp16Bytes [1, 1, k, n] nextVid hPos4 hSz'
          refine ⟨{ name := s!"{baseName}_bc0", op := .const (.fp16 spec.fp16Bytes),
                    inputs := #[], outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })] },
            b4, (fun a h => by cases h), hEvalC, rfl,
            (fun i h1 h2 => rfl), ?_⟩
          cases is4D <;> (cases hPrep; simp)
      | false =>
        rw [hIsC] at hPrep hCore
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrep hCore
        have hProd4 : shapeProd (#[1, 1, k, n] : Array Nat).toList = shapeProd (liftOnnxToCoreTensorVal tv).shape := by
          rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hSh]; simp [shapeProd]
        have hPos4 : (#[1, 1, k, n] : Array Nat).all (· > 0) = true := by
          rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
          match i with | 0 => simp | 1 => simp | 2 => simp [hk] | 3 => simp [hn]
        let b4 : TensorVal UInt16 := {
          shape := [1, 1, k, n]
          data := fun idx => (liftOnnxToCoreTensorVal tv).data ⟨idx.val, hProd4 ▸ idx.isLt⟩
        }
        have hRsh : evalReshape #[1, 1, k, n] (liftOnnxToCoreTensorVal tv) = some b4 := by
          unfold evalReshape; rw [dite_eq_left hProd4, ite_eq_left hPos4]
        have hEvalR : evalNode onnxCoreQuantSem envCore {
            name := s!"{baseName}_b4d"
            op := .reshape #[1, 1, k, n]
            inputs := #[vid]
            outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })]
          } = some (Env.set envCore nextVid (liftFp16Tensor b4)) := by
          exact evalSingleOutputNode_sem onnxCoreQuantSem envCore _
            [liftFp16Tensor (liftOnnxToCoreTensorVal tv)] nextVid _ b4 rfl
            (by simp [lookupAll, hCore])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh]) rfl
        refine ⟨_, b4, (fun a h => by cases h), hEvalR, rfl,
          (fun i h1 h2 => liftOnnxToCoreTensorVal_data tv i _ h2), ?_⟩
        cases is4D <;> (cases hPrep; simp)
    obtain ⟨nd0, b4, hNoLut0, hEval0, hB4Sh, hB4Data, hShapeCase⟩ := hStep0
    let env1 := Env.set envCore nextVid (liftFp16Tensor b4)
    let br4 := broadcastMatMulRhs2D true heads k n tv hSh (Nat.mul_pos hk hn)
    have hCat := evalConcat_replicate_broadcastMatMulRhs2D heads k n tv b4 hh hk hn hSh hB4Sh hB4Data
    have hCatLift : evalConcat 1 (List.replicate heads (liftFp16Tensor b4)) = some (liftFp16Tensor br4) := by
      have hMap : List.replicate heads (liftFp16Tensor b4) = (List.replicate heads b4).map liftFp16Tensor := by
        simp [List.map_replicate]
      rw [hMap]
      exact evalConcat_liftFp16Tensor hCat
    have hEvalCat : evalNode onnxCoreQuantSem env1 {
        name := s!"{baseName}_bcat"
        op := .concat 1
        inputs := Array.replicate heads nextVid
        outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })]
      } = some (Env.set env1 (nextVid + 1) (liftFp16Tensor br4)) := by
      exact evalSingleOutputNode_sem onnxCoreQuantSem env1 _
        (List.replicate heads (liftFp16Tensor b4)) (nextVid + 1) _ br4 rfl
        (by
          rw [Array.toList_replicate]
          exact hLookupRep heads env1 nextVid (liftFp16Tensor b4) (by simp [env1, Env.set]))
        (by simp [onnxCoreQuantSem, mkCoreSemantics, hCatLift]) rfl
    cases hIs4D : is4D with
    | true =>
      rw [hIs4D] at hShapeCase
      simp only [↓reduceIte] at hShapeCase
      obtain ⟨rfl, rfl, rfl⟩ := hShapeCase
      refine ⟨Env.set env1 (nextVid + 1) (liftFp16Tensor br4), by omega, by omega,
        (fun nd hnd a => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with rfl | rfl
          · exact hNoLut0 a
          · intro h; cases h),
        by simp [evalNodes, hEval0, env1, hEvalCat],
        by simp [Env.set, br4],
        (fun v hv => by simp [Env.set, env1, beq_false_of_ne (by omega : v ≠ nextVid + 1),
          beq_false_of_ne (by omega : v ≠ nextVid)]),
        (fun v hv => by simp [Env.set, env1, beq_false_of_ne (by omega : v ≠ nextVid + 1),
          beq_false_of_ne (by omega : v ≠ nextVid)])⟩
    | false =>
      rw [hIs4D] at hShapeCase
      simp only [Bool.false_eq_true, ↓reduceIte] at hShapeCase
      obtain ⟨rfl, rfl, rfl⟩ := hShapeCase
      let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor br4)
      let br3 := broadcastMatMulRhs2D false heads k n tv hSh (Nat.mul_pos hk hn)
      have hProd3 : shapeProd (#[heads, k, n] : Array Nat).toList = shapeProd br4.shape := by
        simp [br4, broadcastMatMulRhs2D, shapeProd]
      have hPos3 : (#[heads, k, n] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
        match i with | 0 => simp [hh] | 1 => simp [hk] | 2 => simp [hn]
      have hRsh3 : evalReshape #[heads, k, n] br4 = some br3 := by
        unfold evalReshape; rw [dite_eq_left hProd3, ite_eq_left hPos3]
        apply congrArg some; apply tensorVal_ext_u16 rfl; intro i _ _; rfl
      have hEvalR3 : evalNode onnxCoreQuantSem env2 {
          name := s!"{baseName}_brsh"
          op := .reshape #[heads, k, n]
          inputs := #[nextVid + 1]
          outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })]
        } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor br3)) := by
        exact evalSingleOutputNode_sem onnxCoreQuantSem env2 _
          [liftFp16Tensor br4] (nextVid + 2) _ br3 rfl
          (by simp [lookupAll, env2, Env.set])
          (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh3]) rfl
      refine ⟨Env.set env2 (nextVid + 2) (liftFp16Tensor br3), by omega, by omega,
        (fun nd hnd a => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with rfl | rfl | rfl
          · exact hNoLut0 a
          · intro h; cases h
          · intro h; cases h),
        by simp [evalNodes, hEval0, env1, hEvalCat, env2, hEvalR3],
        by simp [Env.set, br3],
        (fun v hv => by simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
          beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]),
        (fun v hv => by simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
          beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)])⟩

end Vane.Proofs.E2E
