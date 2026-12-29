module

public import Vane.Proofs.LayoutLift.Rels
import Vane.Proofs.ProofHelpers

public section

/-!
# View Lemmas (`Vane.Proofs.LayoutLift.Views`)

QKV-view, transpose, slice, reshape and contiguous-chunk view lemmas.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem qkvViewRel_of_sdcf_reshape {α : Type} {s f a b : Nat}
    {tSD tCF t4 : TensorVal α}
    (ha : 0 < a) (hb : 0 < b) (hf : f = a * b)
    (hRel : SDCFRel s f tSD tCF)
    (hRsh : evalReshape #[1, s, a, b] tSD = some t4) :
    QkvViewRel s f 0 a b tCF t4 := by
  obtain ⟨hs, hfPos, htSDSh, htCFSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, a, b] : Array Nat).toList = shapeProd tSD.shape := by
    rw [htSDSh]; simp [shapeProd, hf]
  have hPos : (#[1, s, a, b] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, ha, hb]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hfPos, ha, hb, by omega, htCFSh, rfl, fun si ai bi hsi hai hbi h1 h2 => ?_⟩
  dsimp only
  have hdiLt : ai * b + bi < f := by rw [hf]; exact mul_add_lt_mul hai hbi
  have hIdxEq : (si * a + ai) * b + bi = si * f + (ai * b + bi) := by
    rw [hf, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have h2' : si * f + (ai * b + bi) < shapeProd tSD.shape := by
    rw [← hIdxEq]; exact hProd ▸ h1
  have hCF := hData si (ai * b + bi) hsi hdiLt (by simpa [Nat.zero_add] using h2) h2'
  have hL : tSD.data ⟨(si * a + ai) * b + bi, hProd ▸ h1⟩ = tSD.data ⟨si * f + (ai * b + bi), h2'⟩ := by
    congr 1; apply Fin.ext; exact hIdxEq
  rw [hL, ← hCF]
  congr 1; apply Fin.ext; simp

theorem qkvViewRel_of_reshape {α : Type} {s f off a b h dh : Nat}
    {tCF tIn tOut : TensorVal α}
    (hh : 0 < h) (hdh : 0 < dh) (hEq : h * dh = a * b)
    (hRel : QkvViewRel s f off a b tCF tIn)
    (hRsh : evalReshape #[1, s, h, dh] tIn = some tOut) :
    QkvViewRel s f off h dh tCF tOut := by
  obtain ⟨hs, hfPos, ha, hb, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, h, dh] : Array Nat).toList = shapeProd tIn.shape := by
    rw [htInSh]; simp [shapeProd, hEq]
  have hPos : (#[1, s, h, dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hh, hdh]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hfPos, hh, hdh, by omega, htCFSh, rfl, fun si hi ji hsi hhi hji h1 h2 => ?_⟩
  dsimp only
  let m := hi * dh + ji
  have hmLt : m < a * b := by rw [← hEq]; exact mul_add_lt_mul hhi hji
  let ai := m / b
  let bi := m % b
  have hai : ai < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmLt)
  have hbi : bi < b := Nat.mod_lt m hb
  have hmEq : ai * b + bi = m := by
    have := Nat.div_add_mod m b
    rw [Nat.mul_comm] at this; exact this
  have hIdxEq : (si * h + hi) * dh + ji = (si * a + ai) * b + bi := by
    calc (si * h + hi) * dh + ji = si * (h * dh) + m := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = si * (a * b) + (ai * b + bi) := by rw [hEq, hmEq]
      _ = (si * a + ai) * b + bi := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hInLt : (si * a + ai) * b + bi < shapeProd tIn.shape := by
    rw [← hIdxEq]; exact hProd ▸ h1
  have hStep := hData si ai bi hsi hai hbi hInLt (by simpa [hmEq] using h2)
  have hEqData : tIn.data ⟨(si * h + hi) * dh + ji, hProd ▸ h1⟩ = tIn.data ⟨(si * a + ai) * b + bi, hInLt⟩ := by
    congr 1; apply Fin.ext; exact hIdxEq
  rw [hEqData, hStep]
  congr 1; apply Fin.ext; simp [hmEq, m]

theorem qkvViewRel_of_slice_axis2 {α : Type} {s f off a b idx : Nat}
    {tCF tIn tSl : TensorVal α}
    (hidx : idx < a)
    (hRel : QkvViewRel s f off a b tCF tIn)
    (hSl : evalSlice #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] tIn = some tSl) :
    QkvViewRel s f (off + idx * b) 1 b tCF tSl := by
  obtain ⟨hs, hfPos, ha, hb, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hOffBound : off + idx * b + 1 * b ≤ f := by
    have h1 : (idx + 1) * b ≤ a * b := Nat.mul_le_mul_right b hidx
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  cases tIn with | mk shIn dataIn =>
  dsimp only at htInSh hData; subst htInSh
  have hVal : validSliceParams [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, s, a, b] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hs, hb]; omega
  have hPos : ([1, s, a, b] : List Nat).all (· > 0) = true := by simp [hs, ha, hb]
  have hNPos : 0 < shapeProd [1, s, a, b] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hs (Nat.mul_pos ha hb)
  have hOutSh : sliceShape [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] = [1, s, 1, b] := by
    unfold sliceShape
    have hR : List.range ([1, s, a, b] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (s ≤ 0) := by omega
    have h2 : ¬ (idx + 1 ≤ idx) := by omega
    have h3 : ¬ (b ≤ 0) := by omega
    simp [h1, h2, h3]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos] at hSl
  cases hSl
  refine ⟨hs, hfPos, Nat.zero_lt_one, hb, hOffBound, htCFSh, hOutSh, fun si ai bi hsi hai hbi h1 h2 => ?_⟩
  have hai0 : ai = 0 := by omega
  subst hai0
  dsimp only
  have hIdxLt : (si * 1 + 0) * b + bi < s * b := by simpa using mul_add_lt_mul hsi hbi
  have hUnf : unflatten (sliceShape [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1]) ((si * 1 + 0) * b + bi) =
      [0, si, 0, bi] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul, Nat.add_zero]
    rw [Nat.div_eq_of_lt (by simpa using hIdxLt), Nat.mod_eq_of_lt (by simpa using hIdxLt),
        mul_add_div hbi, mul_add_mod hbi,
        Nat.div_eq_of_lt hbi, Nat.mod_eq_of_lt hbi, Nat.div_one]
  rw [hUnf]
  have hInC : ((List.range ([1, s, a, b] : List Nat).length).map fun i =>
      (#[0, 0, idx, 0] : Array Nat).getD i 0 +
        ([0, si, 0, bi] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, si, idx, bi] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, s, a, b] [0, si, idx, bi] = (si * a + idx) * b + bi := by
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, s, a, b] [0, si, idx, bi] < shapeProd [1, s, a, b] := by
    rw [hFl, shapeProd_1_a_b_c]
    have h1' : (si * a + idx) * b + bi = si * (a * b) + (idx * b + bi) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [h1']; exact mul_add_lt_mul hsi (mul_add_lt_mul hidx hbi)
  rw [dite_eq_left hFlLt]
  have hOffEq : off + (idx * b + bi) = off + idx * b + (0 * b + bi) := by omega
  have hStep := hData si idx bi hsi hidx hbi (hFl ▸ hFlLt) (by simpa [hOffEq] using h2)
  have hDataEq : dataIn ⟨flatIndex [1, s, a, b] [0, si, idx, bi], hFlLt⟩ =
      dataIn ⟨(si * a + idx) * b + bi, hFl ▸ hFlLt⟩ := by
    congr 1; apply Fin.ext; exact hFl
  rw [hDataEq, hStep]
  congr 1; apply Fin.ext; dsimp only; rw [hOffEq]

theorem evalQkvCFExtract_eq_transpose0213 {α : Type} {s f off h dh : Nat}
    {tCF tIn tOrigOut : TensorVal α}
    (hRel : QkvViewRel s f off h dh tCF tIn)
    (hTrOrig : evalTranspose #[0, 2, 1, 3] tIn = some tOrigOut) :
    ∃ tSl tRsh,
      evalSlice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] tCF = some tSl ∧
      tSl.shape = [1, h * dh, 1, s] ∧
      evalReshape #[1, h, dh, s] tSl = some tRsh ∧
      tRsh.shape = [1, h, dh, s] ∧
      evalTranspose #[0, 1, 3, 2] tRsh = some tOrigOut := by
  obtain ⟨hs, hfPos, hh, hdh, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hdKPos : 0 < h * dh := Nat.mul_pos hh hdh
  have hValSl : validSliceParams [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, f, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hs, hBound]; omega
  have hPosCF : ([1, f, 1, s] : List Nat).all (· > 0) = true := by simp [hfPos, hs]
  have hNPosCF : 0 < shapeProd [1, f, 1, s] := by simp [shapeProd]; exact Nat.mul_pos hfPos hs
  have hSlSh : sliceShape [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] = [1, h * dh, 1, s] := by
    unfold sliceShape
    have hR : List.range ([1, f, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (off + h * dh ≤ off) := by omega
    have h2 : ¬ (s ≤ 0) := by omega
    simp [h1, h2]
  have hEvSl : ∃ tSl, evalSlice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] tCF = some tSl ∧
      tSl.shape = [1, h * dh, 1, s] ∧
      ∀ (ci si : Nat) (_hci : ci < h * dh) (_hsi : si < s)
        (h1 : ci * s + si < shapeProd tSl.shape) (h2 : (off + ci) * s + si < shapeProd tCF.shape),
        tSl.data ⟨ci * s + si, h1⟩ = tCF.data ⟨(off + ci) * s + si, h2⟩ := by
    cases tCF with | mk shCF dataCF =>
    dsimp only at htCFSh; subst htCFSh
    unfold evalSlice
    rw [ite_eq_left (by rw [hValSl, hPosCF]; rfl), dite_eq_left hNPosCF]
    refine ⟨_, rfl, hSlSh, fun ci si hci hsi h1 h2 => ?_⟩
    dsimp only
    have hIdxLt : ci * s + si < (h * dh) * s := mul_add_lt_mul hci hsi
    have hUnf : unflatten (sliceShape [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]) (ci * s + si) =
        [0, ci, 0, si] := by
      rw [hSlSh]
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
      rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
          mul_add_div hsi, mul_add_mod hsi, Nat.div_eq_of_lt hsi, Nat.mod_eq_of_lt hsi, Nat.div_one]
    rw [hUnf]
    have hInC : ((List.range ([1, f, 1, s] : List Nat).length).map fun i =>
        (#[0, off, 0, 0] : Array Nat).getD i 0 +
          ([0, ci, 0, si] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
        [0, off + ci, 0, si] := by
      have hR : List.range 4 = [0, 1, 2, 3] := rfl
      change ((List.range 4).map _) = _
      rw [hR]; simp
    rw [hInC]
    have hFl : flatIndex [1, f, 1, s] [0, off + ci, 0, si] = (off + ci) * s + si := by
      simp [flatIndex, shapeProd]
    have hFlLt : flatIndex [1, f, 1, s] [0, off + ci, 0, si] < shapeProd [1, f, 1, s] := by
      rw [hFl]; simp [shapeProd]; exact mul_add_lt_mul (by omega) hsi
    rw [dite_eq_left hFlLt]; congr 1; apply Fin.ext; exact hFl
  obtain ⟨tSl, hSlEq, hSlShEq, hSlData⟩ := hEvSl
  have hRshProd : shapeProd (#[1, h, dh, s] : Array Nat).toList = shapeProd tSl.shape := by
    rw [hSlShEq]; simp [shapeProd, Nat.mul_assoc]
  have hRshPos : (#[1, h, dh, s] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hh, hdh, hs]
  let tRsh : TensorVal α := {
    shape := [1, h, dh, s]
    data := fun idx => tSl.data ⟨idx.val, hRshProd ▸ idx.isLt⟩
  }
  have hEvRsh : evalReshape #[1, h, dh, s] tSl = some tRsh := by
    unfold evalReshape; rw [dite_eq_left hRshProd, ite_eq_left hRshPos]
  have hPermCF : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInvCF : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hPosRsh : ([1, h, dh, s] : List Nat).all (· > 0) = true := by simp [hh, hdh, hs]
  have hNPosRsh : 0 < shapeProd [1, h, dh, s] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hh (Nat.mul_pos hdh hs)
  have hOutShCF : transposeShape [1, h, dh, s] #[0, 1, 3, 2] = [1, h, s, dh] := by
    simp [transposeShape]
  have hPermOrig : isValidPerm #[0, 2, 1, 3] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInvOrig : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hPosIn : ([1, s, h, dh] : List Nat).all (· > 0) = true := by simp [hs, hh, hdh]
  have hNPosIn : 0 < shapeProd [1, s, h, dh] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hs (Nat.mul_pos hh hdh)
  have hOutShOrig : transposeShape [1, s, h, dh] #[0, 2, 1, 3] = [1, h, s, dh] := by
    simp [transposeShape]
  cases tIn with | mk shIn dataIn =>
  dsimp only at htInSh hData; subst htInSh
  unfold evalTranspose at hTrOrig
  rw [ite_eq_left (by rw [hPermOrig, hPosIn]; rfl), dite_eq_left hNPosIn] at hTrOrig
  cases hTrOrig
  refine ⟨tSl, tRsh, hSlEq, hSlShEq, hEvRsh, rfl, ?_⟩
  unfold evalTranspose
  rw [ite_eq_left (by rw [hPermCF, hPosRsh]; rfl), dite_eq_left hNPosRsh]
  congr 1
  have hShEq : transposeShape [1, h, dh, s] #[0, 1, 3, 2] = transposeShape [1, s, h, dh] #[0, 2, 1, 3] := by
    rw [hOutShCF, hOutShOrig]
  apply tensorVal_ext hShEq
  intro idx hIdxCF hIdxOrig
  dsimp only
  have hIdxLt : idx < h * (s * dh) := by
    rw [hOutShCF, shapeProd_1_a_b_c] at hIdxCF; exact hIdxCF
  let hi := idx / (s * dh)
  let rem := idx % (s * dh)
  let si := rem / dh
  let ji := rem % dh
  have hhi : hi < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hIdxLt)
  have hrem : rem < s * dh := Nat.mod_lt idx (Nat.mul_pos hs hdh)
  have hsi : si < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)
  have hji : ji < dh := Nat.mod_lt rem hdh
  have hUnf : unflatten [1, h, s, dh] idx = [0, hi, si, ji] := by
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  have hUnfCF : unflatten (transposeShape tRsh.shape #[0, 1, 3, 2]) idx = [0, hi, si, ji] := by
    change unflatten (transposeShape [1, h, dh, s] #[0, 1, 3, 2]) idx = [0, hi, si, ji]
    rw [hOutShCF]; exact hUnf
  have hUnfOrig : unflatten (transposeShape [1, s, h, dh] #[0, 2, 1, 3]) idx = [0, hi, si, ji] := by
    rw [hOutShOrig]; exact hUnf
  rw [hUnfCF, hUnfOrig, hInvCF, hInvOrig]
  have hInCF : ((List.range tRsh.shape.length).map fun a =>
      ([0, hi, si, ji] : List Nat).getD ((#[0, 1, 3, 2] : Array Nat).getD a 0) 0) = [0, hi, ji, si] := rfl
  have hInOrig : ((List.range ([1, s, h, dh] : List Nat).length).map fun a =>
      ([0, hi, si, ji] : List Nat).getD ((#[0, 2, 1, 3] : Array Nat).getD a 0) 0) = [0, si, hi, ji] := rfl
  rw [hInCF, hInOrig]
  have hFlCF : flatIndex tRsh.shape [0, hi, ji, si] = (hi * dh + ji) * s + si := by
    change flatIndex [1, h, dh, s] [0, hi, ji, si] = _
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlOrig : flatIndex [1, s, h, dh] [0, si, hi, ji] = (si * h + hi) * dh + ji := by
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hciLt : hi * dh + ji < h * dh := mul_add_lt_mul hhi hji
  have hFlCFLt : flatIndex tRsh.shape [0, hi, ji, si] < shapeProd tRsh.shape := by
    rw [hFlCF]; change (hi * dh + ji) * s + si < shapeProd [1, h, dh, s]
    rw [shapeProd_1_a_b_c, ← Nat.mul_assoc]; exact mul_add_lt_mul hciLt hsi
  have hFlOrigLt : flatIndex [1, s, h, dh] [0, si, hi, ji] < shapeProd [1, s, h, dh] := by
    rw [hFlOrig, shapeProd_1_a_b_c]
    rw [show (si * h + hi) * dh + ji = si * (h * dh) + (hi * dh + ji) by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
    exact mul_add_lt_mul hsi hciLt
  rw [dite_eq_left hFlCFLt, dite_eq_left hFlOrigLt]
  dsimp only [tRsh]
  have hSlLt : (hi * dh + ji) * s + si < shapeProd tSl.shape := by
    rw [hSlShEq]; simp [shapeProd]; exact mul_add_lt_mul hciLt hsi
  have hCFLt : (off + (hi * dh + ji)) * s + si < shapeProd tCF.shape := by
    rw [htCFSh]; simp [shapeProd]; exact mul_add_lt_mul (by omega) hsi
  have h1 := hSlData (hi * dh + ji) si hciLt hsi hSlLt hCFLt
  have h2 := hData si hi ji hsi hhi hji (hFlOrig ▸ hFlOrigLt) hCFLt
  have hL : tSl.data ⟨flatIndex [1, h, dh, s] [0, hi, ji, si], hRshProd ▸ hFlCFLt⟩ =
      tSl.data ⟨(hi * dh + ji) * s + si, hSlLt⟩ := by
    congr 1; apply Fin.ext; exact hFlCF
  have hR : dataIn ⟨flatIndex [1, s, h, dh] [0, si, hi, ji], hFlOrigLt⟩ =
      dataIn ⟨(si * h + hi) * dh + ji, hFlOrig ▸ hFlOrigLt⟩ := by
    congr 1; apply Fin.ext; exact hFlOrig
  rw [hL, h1, hR, h2]

theorem evalTranspose_0321_rel {α : Type} {d s : Nat} (hd : 0 < d) (hs : 0 < s)
    (t : TensorVal α) (hsh : t.shape = [1, d, 1, s]) :
    ∃ t', evalTranspose #[0, 3, 2, 1] t = some t' ∧ Tr0321Rel s d t t' := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 3, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
  have hPos : ([1, d, 1, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, 1, s] := by rw [shapeProd_1_a_1_b]; exact Nat.mul_pos hd hs
  have hCond : (isValidPerm #[0, 3, 2, 1] && (#[0, 3, 2, 1] : Array Nat).size == ([1, d, 1, s] : List Nat).length &&
      ([1, d, 1, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, d, 1, s] #[0, 3, 2, 1] = [1, s, 1, d] := by
    simp [transposeShape]
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNPos]
  refine ⟨_, rfl, hs, hd, rfl, hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten (transposeShape [1, d, 1, s] #[0, 3, 2, 1]) (si * d + di) = [0, si, 0, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi,
        Nat.div_eq_of_lt hdi, Nat.mod_eq_of_lt hdi,
        Nat.div_one]
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, d, 1, s] : List Nat).length).map fun a =>
      ([0, si, 0, di] : List Nat).getD ((#[0, 3, 2, 1] : Array Nat).getD a 0) 0) = [0, di, 0, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, d, 1, s] [0, di, 0, si] = di * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, 1, s] [0, di, 0, si] < shapeProd [1, d, 1, s] := by
    rw [hFl, shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

theorem evalTranspose_021_rel {α : Type} {d s : Nat} (hd : 0 < d) (hs : 0 < s)
    {t t' : TensorVal α} (hsh : t.shape = [1, d, s])
    (hTr : evalTranspose #[0, 2, 1] t = some t') :
    t'.shape = [1, s, d] ∧
    ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
      (h1 : si * d + di < shapeProd t'.shape)
      (h2 : di * s + si < shapeProd t.shape),
      t'.data ⟨si * d + di, h1⟩ = t.data ⟨di * s + si, h2⟩ := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
  have hPos : ([1, d, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, s] := by rw [shapeProd_1_a_b]; exact Nat.mul_pos hd hs
  have hCond : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == ([1, d, s] : List Nat).length &&
      ([1, d, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, d, s] #[0, 2, 1] = [1, s, d] := by
    simp [transposeShape]
  unfold evalTranspose at hTr
  rw [ite_eq_left hCond, dite_eq_left hNPos] at hTr
  cases hTr
  refine ⟨hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten (transposeShape [1, d, s] #[0, 2, 1]) (si * d + di) = [0, si, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi, Nat.div_one]
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, d, s] : List Nat).length).map fun a =>
      ([0, si, di] : List Nat).getD ((#[0, 2, 1] : Array Nat).getD a 0) 0) = [0, di, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, d, s] [0, di, si] = di * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, s] [0, di, si] < shapeProd [1, d, s] := by
    rw [hFl, shapeProd_1_a_b]; exact mul_add_lt_mul hdi hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

theorem evalReshape_sd_of_tr0321 {α : Type} {s d : Nat} {t4 t4t tSD : TensorVal α}
    (hRel : Tr0321Rel s d t4 t4t)
    (hRsh : evalReshape #[1, s, d] t4t = some tSD) :
    SDCFRel s d tSD t4 := by
  obtain ⟨hs, hd, ht4Sh, ht4tSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, d] : Array Nat).toList = shapeProd t4t.shape := by
    rw [ht4tSh]; simp [shapeProd]
  have hPos : (#[1, s, d] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hd]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hd, rfl, ht4Sh, fun si di hsi hdi h1 h2 => ?_⟩
  exact (hData si di hsi hdi (hProd ▸ h2) h1).symm

theorem evalSlice_c1_rel {α : Type} {off endOff d s : Nat}
    (hs : 0 < s) (hd : 0 < d) (hoff : off < endOff) (hend : endOff ≤ d)
    (t4 : TensorVal α) (hsh : t4.shape = [1, d, 1, s]) :
    ∃ tSl, evalSlice #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] t4 = some tSl ∧
      SliceC1Rel off endOff d s t4 tSl := by
  cases t4 with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hVal : validSliceParams [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, d, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp [hoff, hend, hs]
  have hPos : ([1, d, 1, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, 1, s] := by rw [shapeProd_1_a_1_b]; exact Nat.mul_pos hd hs
  have hOutSh : sliceShape [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] = [1, endOff - off, 1, s] := by
    unfold sliceShape
    have hR : List.range ([1, d, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (endOff ≤ off) := by omega
    have h2 : ¬ (s ≤ 0) := by omega
    simp [h1, h2]
  unfold evalSlice
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos]
  refine ⟨_, rfl, hs, hd, hoff, hend, rfl, hOutSh, fun ci si hci hsi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : ci * s + si < (endOff - off) * s := mul_add_lt_mul hci hsi
  have hUnf : unflatten (sliceShape [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1]) (ci * s + si) =
      [0, ci, 0, si] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hsi, mul_add_mod hsi,
        Nat.div_eq_of_lt hsi, Nat.mod_eq_of_lt hsi,
        Nat.div_one]
  rw [hUnf]
  have hInC : ((List.range ([1, d, 1, s] : List Nat).length).map fun i =>
      (#[0, off, 0, 0] : Array Nat).getD i 0 +
        ([0, ci, 0, si] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, off + ci, 0, si] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, d, 1, s] [0, off + ci, 0, si] = (off + ci) * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, 1, s] [0, off + ci, 0, si] < shapeProd [1, d, 1, s] := by
    rw [hFl, shapeProd_1_a_1_b]; exact mul_add_lt_mul (by omega : off + ci < d) hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

theorem trChunkRel_of_slice_tr {α : Type} {off endOff d s : Nat}
    {t4 tSl tTr : TensorVal α}
    (hSl : SliceC1Rel off endOff d s t4 tSl)
    (hTr : evalTranspose #[0, 3, 2, 1] tSl = some tTr) :
    TrChunkRel off endOff d s t4 tTr := by
  obtain ⟨hs, hd, hoff, hend, ht4Sh, htSlSh, hSlData⟩ := hSl
  have hChunkPos : 0 < endOff - off := Nat.sub_pos_of_lt hoff
  obtain ⟨tTr', hTr', hTrRel⟩ := evalTranspose_0321_rel hChunkPos hs tSl htSlSh
  obtain rfl := some_eq_of_eq_some hTr' hTr
  obtain ⟨_, _, _, htTrSh, hTrData⟩ := hTrRel
  refine ⟨hs, hd, hoff, hend, ht4Sh, htTrSh, fun si ci hsi hci h1 h2 => ?_⟩
  have hMid : ci * s + si < shapeProd tSl.shape := by
    rw [htSlSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi
  exact (hTrData si ci hsi hci h1 hMid).trans (hSlData ci si hci hsi hMid h2)

/-- Inductive predicate for a list of `TrChunkRel` chunks contiguously covering `[curOff, d)`. -/
inductive ContigTrChunks {α : Type} (d s : Nat) (t4 : TensorVal α) :
    Nat → List (TensorVal α) → Prop where
  | nil : ContigTrChunks d s t4 d []
  | cons {off endOff : Nat} {tTr : TensorVal α} {rest : List (TensorVal α)} :
      TrChunkRel off endOff d s t4 tTr →
      ContigTrChunks d s t4 endOff rest →
      ContigTrChunks d s t4 off (tTr :: rest)

theorem contigTrChunks_sum {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ acc, ts.foldl (fun a t => a + t.shape.getD 3 0) acc = acc + (d - off) := by
  induction h with
  | nil => intro acc; simp
  | @cons off endOff tTr rest hHead hTail ih =>
    intro acc
    have hSh : tTr.shape = [1, s, 1, endOff - off] := hHead.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.1
    have hend : endOff ≤ d := hHead.2.2.2.1
    have hGet3 : tTr.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    simp only [List.foldl_cons, hGet3]
    rw [ih (acc + (endOff - off))]
    omega

theorem contigTrChunks_compat {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ t ∈ ts, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
      t.shape.getD 0 0 = 1 ∧ t.shape.getD 1 0 = s ∧ t.shape.getD 2 0 = 1 := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons off endOff tTr rest hHead _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · obtain ⟨hs, _, hoff, _, _, htSh, _⟩ := hHead
      have hcp : 0 < endOff - off := Nat.sub_pos_of_lt hoff
      rw [htSh]
      exact ⟨rfl, by simp [hs, hcp], rfl, rfl, rfl⟩
    · exact ih t hrest

theorem contigTrChunks_lookup {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ (ci : Nat), ci < d - off →
      ∃ off' endOff' srcT,
        concatLookup 3 ts ci = some (srcT, off + ci - off') ∧
        TrChunkRel off' endOff' d s t4 srcT ∧
        off' ≤ off + ci ∧ off + ci < endOff' := by
  induction h with
  | nil => intro ci hci; omega
  | @cons off endOff tTr rest hHead hTail ih =>
    intro ci hci
    have hSh : tTr.shape = [1, s, 1, endOff - off] := hHead.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.1
    have hend : endOff ≤ d := hHead.2.2.2.1
    unfold concatLookup
    have hD : tTr.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    rw [hD]
    by_cases hlt : ci < endOff - off
    · simp only [hlt, ↓reduceIte]
      refine ⟨off, endOff, tTr, ?_, hHead, by omega, by omega⟩
      congr 2; omega
    · simp only [hlt, ↓reduceIte]
      obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ := ih (ci - (endOff - off)) (by omega)
      refine ⟨off', endOff', srcT, ?_, hRel, by omega, by omega⟩
      rw [hLu]; congr 2; omega

theorem evalConcat_w3_contigTrChunks {α : Type} {d s : Nat} {t4 : TensorVal α}
    {t0 : TensorVal α} {rest : List (TensorVal α)}
    (hs : 0 < s) (hd : 0 < d) (ht4Sh : t4.shape = [1, d, 1, s])
    (hChunks : ContigTrChunks d s t4 0 (t0 :: rest)) :
    ∃ tCat, evalConcat 3 (t0 :: rest) = some tCat ∧ Tr0321Rel s d t4 tCat := by
  have hAll := contigTrChunks_compat hChunks
  have hT0 := hAll t0 (List.mem_cons_self ..)
  have hT0ShLen : t0.shape.length = 4 := hT0.1
  have hT0Pos : t0.shape.all (· > 0) = true := hT0.2.1
  have hSum := contigTrChunks_sum hChunks 0
  simp only [Nat.zero_add, Nat.sub_zero] at hSum
  have hCompat : (t0 :: rest).all (fun t =>
      t.shape.length == t0.shape.length &&
      t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    rw [List.all_eq_true]
    intro t ht
    have hT := hAll t ht
    rw [hT0ShLen, hT.1, hT.2.1]
    simp only [beq_self_eq_true, Bool.true_and]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_or,
      hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2, Bool.or_true]
  have hN0Pos : 0 < shapeProd t0.shape := by
    cases hChunks with
    | @cons _ endOff _ _ hHead _ =>
      rw [hHead.2.2.2.2.2.1, shapeProd_1_a_1_b]
      exact Nat.mul_pos hs (Nat.sub_pos_of_lt hHead.2.2.1)
  have hOutSh : ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) = [1, s, 1, d] := by
    rw [hT0ShLen, hSum]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
      show (0 == 3) = false from rfl, show (1 == 3) = false from rfl, show (2 == 3) = false from rfl,
      Bool.false_eq_true, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2]
  unfold evalConcat
  have hPre : (3 ≥ t0.shape.length || !t0.shape.all (· > 0)) = false := by
    rw [hT0ShLen, hT0Pos]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  refine ⟨_, rfl, hs, hd, ht4Sh, hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) (si * d + di) = [0, si, 0, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi,
        Nat.div_eq_of_lt hdi, Nat.mod_eq_of_lt hdi,
        Nat.div_one]
  rw [hUnf]
  have hAx : ([0, si, 0, di] : List Nat).getD 3 0 = di := rfl
  rw [hAx]
  obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ :=
    contigTrChunks_lookup hChunks di (by omega)
  simp only [Nat.zero_add] at hLu hLe hLt
  rw [hLu]
  dsimp only
  rw [hT0ShLen]
  have hInC : ((List.range 4).map fun i =>
      if i == 3 then di - off' else ([0, si, 0, di] : List Nat).getD i 0) =
      [0, si, 0, di - off'] := rfl
  rw [hInC]
  obtain ⟨_, _, _, _, _, hSrcSh, hSrcData⟩ := hRel
  have hFl : flatIndex srcT.shape [0, si, 0, di - off'] = si * (endOff' - off') + (di - off') := by
    rw [hSrcSh]; simp [flatIndex, shapeProd]
  have hFlLt : flatIndex srcT.shape [0, si, 0, di - off'] < shapeProd srcT.shape := by
    rw [hFl, hSrcSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hsi (by omega)
  rw [dite_eq_left hFlLt]
  have hFinEq : (⟨flatIndex srcT.shape [0, si, 0, di - off'], hFlLt⟩ : Fin (shapeProd srcT.shape)) =
      ⟨si * (endOff' - off') + (di - off'), hFl ▸ hFlLt⟩ := Fin.ext hFl
  rw [hFinEq]
  have hArg2 : off' + (di - off') = di := by omega
  have h2' : (off' + (di - off')) * s + si < shapeProd t4.shape := by rwa [hArg2]
  rw [hSrcData si (di - off') hsi (by omega) (hFl ▸ hFlLt) h2']
  congr 1; apply Fin.ext; simp [hArg2]

theorem unflatten_1_a_b_c {a b c ai bi ci : Nat}
    (ha : ai < a) (hb : bi < b) (hc : ci < c) :
    unflatten [1, a, b, c] ((ai * b + bi) * c + ci) = [0, ai, bi, ci] := by
  have hbc : bi * c + ci < b * c := mul_add_lt_mul hb hc
  have hEq : (ai * b + bi) * c + ci = ai * (b * c) + (bi * c + ci) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hAll : (ai * b + bi) * c + ci < a * (b * c) := by
    rw [hEq]; exact mul_add_lt_mul ha hbc
  simp only [unflatten, shapeProd, Nat.mul_one]
  rw [Nat.div_eq_of_lt hAll, Nat.mod_eq_of_lt hAll, hEq,
      mul_add_div hbc, mul_add_mod hbc,
      mul_add_div hc, mul_add_mod hc, Nat.div_one]

theorem evalTranspose_0132_rel {α : Type} {c w s : Nat}
    (hc : 0 < c) (hw : 0 < w) (hs : 0 < s)
    (t : TensorVal α) (hsh : t.shape = [1, c, w, s]) :
    ∃ t', evalTranspose #[0, 1, 3, 2] t = some t' ∧ Tr0132Rel c w s t t' := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hPos : ([1, c, w, s] : List Nat).all (· > 0) = true := by simp [hc, hw, hs]
  have hNPos : 0 < shapeProd [1, c, w, s] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hc (Nat.mul_pos hw hs)
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == ([1, c, w, s] : List Nat).length &&
      ([1, c, w, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, c, w, s] #[0, 1, 3, 2] = [1, c, s, w] := by
    simp [transposeShape]
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNPos]
  refine ⟨_, rfl, hc, hw, hs, rfl, hOutSh, fun ci si wi hci hsi hwi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (transposeShape [1, c, w, s] #[0, 1, 3, 2]) ((ci * s + si) * w + wi) = [0, ci, si, wi] := by
    rw [hOutSh]; exact unflatten_1_a_b_c hci hsi hwi
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, c, w, s] : List Nat).length).map fun a =>
      ([0, ci, si, wi] : List Nat).getD ((#[0, 1, 3, 2] : Array Nat).getD a 0) 0) = [0, ci, wi, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, c, w, s] [0, ci, wi, si] = (ci * w + wi) * s + si := by
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, c, w, s] [0, ci, wi, si] < shapeProd [1, c, w, s] := by
    rw [hFl]; exact h2
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

theorem evalSlice_h2_of_tr0132 {α : Type} {c w s off endOff : Nat}
    (hoff : off < endOff) (hend : endOff ≤ s)
    {tSrc tTr tSl : TensorVal α}
    (hTr : Tr0132Rel c w s tSrc tTr)
    (hSl : evalSlice #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] tTr = some tSl) :
    SliceH2Rel c w s off endOff tSrc tSl := by
  obtain ⟨hc, hw, hs, hSrcSh, hTrSh, hTrData⟩ := hTr
  cases tTr with | mk sh data =>
  dsimp only at hTrSh hTrData; subst hTrSh
  have hVal : validSliceParams [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, c, s, w] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hc, hw, hoff, hend]
  have hPos : ([1, c, s, w] : List Nat).all (· > 0) = true := by simp [hc, hs, hw]
  have hNPos : 0 < shapeProd [1, c, s, w] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hc (Nat.mul_pos hs hw)
  have hOutSh : sliceShape [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] =
      [1, c, endOff - off, w] := by
    unfold sliceShape
    have hR : List.range ([1, c, s, w] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (c ≤ 0) := by omega
    have h2 : ¬ (endOff ≤ off) := by omega
    have h3 : ¬ (w ≤ 0) := by omega
    simp [h1, h2, h3]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos] at hSl
  cases hSl
  refine ⟨hc, hw, hs, hoff, hend, hSrcSh, hOutSh, fun ci ri wi hci hri hwi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1])
      ((ci * (endOff - off) + ri) * w + wi) = [0, ci, ri, wi] := by
    rw [hOutSh]; exact unflatten_1_a_b_c hci hri hwi
  rw [hUnf]
  have hInC : ((List.range ([1, c, s, w] : List Nat).length).map fun i =>
      (#[0, 0, off, 0] : Array Nat).getD i 0 +
        ([0, ci, ri, wi] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, ci, off + ri, wi] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, c, s, w] [0, ci, off + ri, wi] = (ci * s + (off + ri)) * w + wi := by
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul (ci * s), Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, c, s, w] [0, ci, off + ri, wi] < shapeProd [1, c, s, w] := by
    rw [hFl, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul (by omega) hwi)
  rw [dite_eq_left hFlLt]
  have hMid : (ci * s + (off + ri)) * w + wi < shapeProd [1, c, s, w] := hFl ▸ hFlLt
  have hEqFin : (⟨flatIndex [1, c, s, w] [0, ci, off + ri, wi], hFlLt⟩ : Fin (shapeProd [1, c, s, w])) =
      ⟨(ci * s + (off + ri)) * w + wi, hMid⟩ := Fin.ext hFl
  rw [hEqFin]
  exact hTrData ci (off + ri) wi hci (by omega) hwi hMid h2

theorem trHWChunkRel_of_sliceH2_tr {α : Type} {c w s off endOff : Nat}
    {tSrc tSl tCh : TensorVal α}
    (hSl : SliceH2Rel c w s off endOff tSrc tSl)
    (hTr : evalTranspose #[0, 1, 3, 2] tSl = some tCh) :
    TrHWChunkRel c w s off endOff tSrc tCh := by
  obtain ⟨hc, hw, hs, hoff, hend, hSrcSh, hSlSh, hSlData⟩ := hSl
  have hChunkPos : 0 < endOff - off := Nat.sub_pos_of_lt hoff
  obtain ⟨tCh', hTr', hRel⟩ := evalTranspose_0132_rel hc hChunkPos hw tSl hSlSh
  obtain rfl := some_eq_of_eq_some hTr' hTr
  obtain ⟨_, _, _, _, hChSh, hTrData⟩ := hRel
  refine ⟨hc, hw, hs, hoff, hend, hSrcSh, hChSh, fun ci wi ri hci hwi hri h1 h2 => ?_⟩
  have hMid : (ci * (endOff - off) + ri) * w + wi < shapeProd tSl.shape := by
    rw [hSlSh, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul hri hwi)
  exact (hTrData ci wi ri hci hwi hri h1 hMid).trans (hSlData ci ri wi hci hri hwi hMid h2)

/-- Inductive predicate for a list of `TrHWChunkRel` chunks contiguously covering `[curOff, s)`. -/
inductive ContigHWChunks {α : Type} (c w s : Nat) (tSrc : TensorVal α) :
    Nat → List (TensorVal α) → Prop where
  | nil : ContigHWChunks c w s tSrc s []
  | cons {off endOff : Nat} {tCh : TensorVal α} {rest : List (TensorVal α)} :
      TrHWChunkRel c w s off endOff tSrc tCh →
      ContigHWChunks c w s tSrc endOff rest →
      ContigHWChunks c w s tSrc off (tCh :: rest)

theorem contigHWChunks_sum {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ acc, ts.foldl (fun a t => a + t.shape.getD 3 0) acc = acc + (s - off) := by
  induction h with
  | nil => intro acc; simp
  | @cons off endOff tCh rest hHead _ ih =>
    intro acc
    have hSh : tCh.shape = [1, c, w, endOff - off] := hHead.2.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.2.1
    have hend : endOff ≤ s := hHead.2.2.2.2.1
    have hGet3 : tCh.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    simp only [List.foldl_cons, hGet3]
    rw [ih (acc + (endOff - off))]
    omega

theorem contigHWChunks_compat {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ t ∈ ts, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
      t.shape.getD 0 0 = 1 ∧ t.shape.getD 1 0 = c ∧ t.shape.getD 2 0 = w := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons off endOff tCh rest hHead _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · obtain ⟨hc, hw, _, hoff, _, _, htSh, _⟩ := hHead
      have hcp : 0 < endOff - off := Nat.sub_pos_of_lt hoff
      rw [htSh]
      exact ⟨rfl, by simp [hc, hw, hcp], rfl, rfl, rfl⟩
    · exact ih t hrest

theorem contigHWChunks_lookup {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ (si : Nat), si < s - off →
      ∃ off' endOff' srcT,
        concatLookup 3 ts si = some (srcT, off + si - off') ∧
        TrHWChunkRel c w s off' endOff' tSrc srcT ∧
        off' ≤ off + si ∧ off + si < endOff' := by
  induction h with
  | nil => intro si hsi; omega
  | @cons off endOff tCh rest hHead _ ih =>
    intro si hsi
    have hSh : tCh.shape = [1, c, w, endOff - off] := hHead.2.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.2.1
    have hend : endOff ≤ s := hHead.2.2.2.2.1
    unfold concatLookup
    have hD : tCh.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    rw [hD]
    by_cases hlt : si < endOff - off
    · simp only [hlt, ↓reduceIte]
      refine ⟨off, endOff, tCh, ?_, hHead, by omega, by omega⟩
      congr 2; omega
    · simp only [hlt, ↓reduceIte]
      obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ := ih (si - (endOff - off)) (by omega)
      refine ⟨off', endOff', srcT, ?_, hRel, by omega, by omega⟩
      rw [hLu]; congr 2; omega

theorem evalConcat_w3_contigHWChunks_eq_reshape {α : Type} {c w s : Nat} {tSrc : TensorVal α}
    {t0 : TensorVal α} {rest : List (TensorVal α)}
    (hc : 0 < c) (hw : 0 < w) (hs : 0 < s) (hSrcSh : tSrc.shape = [1, c, w, s])
    (hChunks : ContigHWChunks c w s tSrc 0 (t0 :: rest)) :
    evalConcat 3 (t0 :: rest) = evalReshape #[1, c, w, s] tSrc ∧
    evalReshape #[1, c, w, s] tSrc = some tSrc := by
  have hRsh : evalReshape #[1, c, w, s] tSrc = some tSrc := by
    have hProd : shapeProd (#[1, c, w, s] : Array Nat).toList = shapeProd tSrc.shape := by
      rw [hSrcSh]
    have hPos : (#[1, c, w, s] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hc, hw, hs]
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
    congr 1
    apply tensorVal_ext hSrcSh.symm
    intro i h1 h2; rfl
  refine ⟨?_, hRsh⟩
  rw [hRsh]
  have hAll := contigHWChunks_compat hChunks
  have hT0 := hAll t0 (List.mem_cons_self ..)
  have hT0ShLen : t0.shape.length = 4 := hT0.1
  have hT0Pos : t0.shape.all (· > 0) = true := hT0.2.1
  have hSum := contigHWChunks_sum hChunks 0
  simp only [Nat.zero_add, Nat.sub_zero] at hSum
  have hCompat : (t0 :: rest).all (fun t =>
      t.shape.length == t0.shape.length &&
      t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    rw [List.all_eq_true]
    intro t ht
    have hT := hAll t ht
    rw [hT0ShLen, hT.1, hT.2.1]
    simp only [beq_self_eq_true, Bool.true_and]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_or,
      hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2, Bool.or_true]
  have hN0Pos : 0 < shapeProd t0.shape := by
    cases hChunks with
    | @cons _ endOff _ _ hHead _ =>
      rw [hHead.2.2.2.2.2.2.1, shapeProd_1_a_b_c]
      exact Nat.mul_pos hc (Nat.mul_pos hw (Nat.sub_pos_of_lt hHead.2.2.2.1))
  have hOutSh : ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) = [1, c, w, s] := by
    rw [hT0ShLen, hSum]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
      show (0 == 3) = false from rfl, show (1 == 3) = false from rfl, show (2 == 3) = false from rfl,
      Bool.false_eq_true, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2]
  unfold evalConcat
  have hPre : (3 ≥ t0.shape.length || !t0.shape.all (· > 0)) = false := by
    rw [hT0ShLen, hT0Pos]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext (by rw [hOutSh, hSrcSh])
  intro idx h1 h2
  dsimp only
  have hIdxLt : idx < c * (w * s) := by rw [hSrcSh, shapeProd_1_a_b_c] at h2; exact h2
  let ci := idx / (w * s)
  let rem := idx % (w * s)
  let wi := rem / s
  let si := rem % s
  have hwsPos : 0 < w * s := Nat.mul_pos hw hs
  have hci : ci < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hIdxLt)
  have hrem : rem < w * s := Nat.mod_lt idx hwsPos
  have hwi : wi < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hrem)
  have hsi : si < s := Nat.mod_lt rem hs
  have hIdxEq : idx = (ci * w + wi) * s + si := by
    have h1' : idx = ci * (w * s) + rem := by rw [Nat.mul_comm]; exact (Nat.div_add_mod idx (w * s)).symm
    have h2' : rem = wi * s + si := by rw [Nat.mul_comm]; exact (Nat.div_add_mod rem s).symm
    rw [h1', h2', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) idx = [0, ci, wi, si] := by
    rw [hOutSh, hIdxEq]; exact unflatten_1_a_b_c hci hwi hsi
  rw [hUnf]
  have hAx : ([0, ci, wi, si] : List Nat).getD 3 0 = si := rfl
  rw [hAx]
  obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ :=
    contigHWChunks_lookup hChunks si (by omega)
  simp only [Nat.zero_add] at hLu hLe hLt
  rw [hLu]
  dsimp only
  rw [hT0ShLen]
  have hInC : ((List.range 4).map fun i =>
      if i == 3 then si - off' else ([0, ci, wi, si] : List Nat).getD i 0) =
      [0, ci, wi, si - off'] := rfl
  rw [hInC]
  obtain ⟨_, _, _, _, _, _, hChSh, hChData⟩ := hRel
  have hFl : flatIndex srcT.shape [0, ci, wi, si - off'] =
      (ci * w + wi) * (endOff' - off') + (si - off') := by
    rw [hChSh]; simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex srcT.shape [0, ci, wi, si - off'] < shapeProd srcT.shape := by
    rw [hFl, hChSh, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul hwi (by omega))
  rw [dite_eq_left hFlLt]
  have hFinEq : (⟨flatIndex srcT.shape [0, ci, wi, si - off'], hFlLt⟩ : Fin (shapeProd srcT.shape)) =
      ⟨(ci * w + wi) * (endOff' - off') + (si - off'), hFl ▸ hFlLt⟩ := Fin.ext hFl
  rw [hFinEq]
  have hArg2 : off' + (si - off') = si := by omega
  have h2' : (ci * w + wi) * s + (off' + (si - off')) < shapeProd tSrc.shape := by
    rw [hArg2, ← hIdxEq]; exact h2
  rw [hChData ci wi (si - off') hci hwi (by omega) (hFl ▸ hFlLt) h2']
  congr 1; apply Fin.ext; dsimp only; rw [hArg2, ← hIdxEq]

end Vane.Proofs
