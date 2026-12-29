module
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimHelpers
public import Vane.Proofs.E2E.OnnxCoreSem

import all Vane.Frontend.Lower

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers — `GatherSlices` (`Vane.Proofs.E2E.SimExtendedHelpers.GatherSlices`)

`emitGatherSlices4D_sim` slice/concat evaluation helpers; fourth submodule of `Vane.Proofs.E2E.SimExtendedHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 6. `emitGatherSlices4D_sim` & `emitGatherAxis4D_sim`
-- ============================================================================

theorem contiguousRun?_props :
    ∀ (idxs : List Nat) (s len : Nat),
      contiguousRun? idxs = some (s, len) →
      len = idxs.length ∧ 0 < len ∧ ∀ (j : Nat), j < idxs.length → idxs.getD j 0 = s + j := by
  have hAux : ∀ (exp : Nat) (l : List Nat),
      isContiguousRunAux exp l = true →
      ∀ j, j < l.length → l.getD j 0 = exp + j := by
    intro exp l; induction l generalizing exp with
    | nil => intro _ _ hj; cases hj
    | cons x rest ih =>
      intro h j hj
      unfold isContiguousRunAux at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hRest⟩
      cases j with
      | zero => simp
      | succ j' =>
        have h' := ih (x + 1) hRest j' (by simpa using hj)
        rw [List.getD_cons_succ, h']; omega
  intro idxs s len h
  cases idxs with
  | nil => simp [contiguousRun?] at h
  | cons x rest =>
    unfold contiguousRun? at h
    cases hOk : isContiguousRunAux (x + 1) rest with
    | false => simp [hOk] at h
    | true =>
      simp only [hOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, Nat.zero_lt_succ _, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        have h' := hAux (x + 1) rest hOk j' (by simpa using hj)
        rw [List.getD_cons_succ, h']; omega

theorem evalSlice_4d_axis {c h w ax s len : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2 ∨ ax = 3)
    (hLen : 0 < len)
    (hLe : s + len ≤ ([1, c, h, w] : List Nat).getD ax 0)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    let beg := (Array.replicate 4 0).set! ax s
    let en := ([1, c, h, w] : List Nat).toArray.set! ax (s + len)
    let outSh := ([1, c, h, w] : List Nat).set ax len
    ∃ y : TensorVal UInt16,
      evalSlice beg en #[1, 1, 1, 1] t = some y ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let ciIn := if ax = 1 then s + ci else ci
        let hiIn := if ax = 2 then s + hi else hi
        let wiIn := if ax = 3 then s + wi else wi
        ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd t.shape),
          y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
  have hDimEq : sliceAxisDim s (s + len) 1 = len := by
    unfold sliceAxisDim
    have hF : (1 == 0 || decide (s + len ≤ s)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hDimFull : ∀ d, 0 < d → sliceAxisDim 0 d 1 = d := by
    intro d hd; unfold sliceAxisDim
    have hF : (1 == 0 || decide (d ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  rcases hAx with rfl | rfl | rfl
  · -- ax = 1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 1 s = #[0, s, 0, 0] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 1 (s + len) = #[1, s + len, h, w] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 1 len = [1, len, h, w] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, s, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 1 0 = s from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 1 0 = s + len from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1] = [1, len, h, w] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, s, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 1 0 = s from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 1 0 = s + len from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull h hh, hDimFull w hw]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, s, 0, 0].getD i 0 +
          (unflatten (sliceShape t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1])
            (flatIndex [1, len, h, w] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, s + ci, hi, wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]
  · -- ax = 2
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 2 s = #[0, 0, s, 0] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 2 (s + len) = #[1, c, s + len, w] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 2 len = [1, c, len, w] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, 0, s, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 2 0 = s from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 2 0 = s + len from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1] = [1, c, len, w] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 0, s, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 2 0 = s from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 2 0 = s + len from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull c hc, hDimFull w hw]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, 0, s, 0].getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1])
            (flatIndex [1, c, len, w] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, ci, s + hi, wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]
  · -- ax = 3
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 3 s = #[0, 0, 0, s] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 3 (s + len) = #[1, c, h, s + len] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 3 len = [1, c, h, len] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, 0, 0, s] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 3 0 = s from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 3 0 = s + len from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1] = [1, c, h, len] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 0, 0, s] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 3 0 = s from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 3 0 = s + len from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull c hc, hDimFull h hh]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, 0, 0, s].getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1])
            (flatIndex [1, c, h, len] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, ci, hi, s + wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]

theorem evalNode_slice_4d
    (envCore : Env CoreQuantScalar) (nm : String) (beg en : Array Nat)
    (inVid outVid : ValueId) (outSh : List Nat) (t y : TensorVal UInt16)
    (hCore : envCore inVid = some (liftFp16Tensor t))
    (hSl : evalSlice beg en #[1, 1, 1, 1] t = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCore {
      name := nm, op := .slice beg en #[1, 1, 1, 1], inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCore outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor t] outVid _ y rfl
    (by simp [lookupAll, hCore])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          evalSlice_liftFp16Tensor beg en #[1, 1, 1, 1] t y hSl])
    (by simpa using hYSh)

private theorem concatLookup_unit_list {ax : Nat} :
    ∀ (ts : List (TensorVal UInt16)) (j : Nat),
      (∀ t ∈ ts, t.shape.getD ax 0 = 1) →
      j < ts.length →
      ∃ t, ts[j]? = some t ∧ concatLookup ax ts j = some (t, 0)
  | [], _, _, hj => by cases hj
  | t :: rest, 0, hAll, _ => by
    exact ⟨t, rfl, by simp only [concatLookup, hAll t List.mem_cons_self, Nat.zero_lt_one, ↓reduceIte]⟩
  | t :: rest, j + 1, hAll, hj => by
    obtain ⟨t', hGet, hLu⟩ :=
      concatLookup_unit_list rest j (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) (by simpa using hj)
    refine ⟨t', hGet, ?_⟩
    simp only [concatLookup, hAll t List.mem_cons_self]
    have hNotLt : ¬ (j + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact hLu

private theorem foldl_add_unit_list (ax : Nat) :
    ∀ (ts : List (TensorVal UInt16)) (init : Nat),
      (∀ t ∈ ts, t.shape.getD ax 0 = 1) →
      ts.foldl (fun acc t => acc + t.shape.getD ax 0) init = init + ts.length
  | [], init, _ => by simp
  | t :: rest, init, hAll => by
    simp only [List.foldl_cons, List.length_cons, hAll t List.mem_cons_self]
    rw [foldl_add_unit_list ax rest (init + 1) (fun x hx => hAll x (List.mem_cons_of_mem _ hx))]
    omega

theorem emitGatherSlices4D_sim
    {baseName : String} {inVid nextVid nv1 c h w ax : Nat}
    {idxs : List Nat} {slVids : List ValueId} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitGatherSlices4D baseName inVid [1, c, h, w] ax idxs nextVid = (nv1, slVids, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2)
    (hBounds : ∀ sel ∈ idxs, sel < ([1, c, h, w] : List Nat).getD ax 0)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (ts : List (TensorVal UInt16)) (envCore' : Env CoreQuantScalar) (hTLen : ts.length = idxs.length),
      nv1 = nextVid + idxs.length ∧
      slVids.length = idxs.length ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      lookupAll envCore' slVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      ∀ (j : Nat) (hj : j < idxs.length),
        let t := ts[j]'(hTLen ▸ hj)
        let sel := idxs[j]'hj
        t.shape = ([1, c, h, w] : List Nat).set ax 1 ∧
        ∀ (ci hi wi : Nat),
          ci < t.shape.getD 1 0 → hi < t.shape.getD 2 0 → wi < t.shape.getD 3 0 →
          let ciIn := if ax = 1 then sel else ci
          let hiIn := if ax = 2 then sel else hi
          ∀ (h1 : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape)
            (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wi] < shapeProd tv.shape),
            t.data ⟨flatIndex t.shape [0, ci, hi, wi], h1⟩ =
              tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wi], h2⟩ := by
  induction idxs generalizing nextVid nv1 slVids nds envCore with
  | nil =>
    cases hEmit
    exact ⟨[], envCore, rfl, by simp, rfl, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun _ hj => by cases hj)⟩
  | cons sel rest ih =>
    unfold emitGatherSlices4D at hEmit
    cases hRec : emitGatherSlices4D baseName inVid [1, c, h, w] ax rest (nextVid + 1) with
    | mk nvR pR =>
      rcases pR with ⟨vidsR, ndsR⟩
      rw [hRec] at hEmit; cases hEmit
      have hSelLt : sel < ([1, c, h, w] : List Nat).getD ax 0 := hBounds sel List.mem_cons_self
      have hAx3 : ax = 1 ∨ ax = 2 ∨ ax = 3 := hAx.elim Or.inl (fun h => Or.inr (Or.inl h))
      obtain ⟨t0, hSl0, hT0Sh, hT0Data⟩ :=
        evalSlice_4d_axis hc hh hw hAx3 Nat.zero_lt_one (Nat.succ_le_of_lt hSelLt) tv hTvSh
      have hNd0 := evalNode_slice_4d envCore s!"{baseName}_gsl_{nextVid}"
        ((Array.replicate 4 0).set! ax sel) (([1, c, h, w] : List Nat).toArray.set! ax (sel + 1))
        inVid nextVid (([1, c, h, w] : List Nat).set ax 1) tv t0 hCore hSl0 hT0Sh
      let env1 := Env.set envCore nextVid (liftFp16Tensor t0)
      have hCore1 : env1 inVid = some (liftFp16Tensor tv) := by
        dsimp only [env1]; rw [Env.set_ne envCore nextVid _ inVid (Nat.ne_of_lt hVidLt)]; exact hCore
      obtain ⟨tsR, env2, hTLen, hNvR, hVLen, hNoLR, hEvR, hLuR, hLoR, hHiR, hAtR⟩ :=
        ih hRec (fun s hs => hBounds s (List.mem_cons_of_mem _ hs)) (Nat.lt_succ_of_lt hVidLt) hCore1
      refine ⟨t0 :: tsR, env2, by simp [hTLen], by simp [hNvR]; omega, by simp [hVLen],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro nd hMem a; rcases List.mem_cons.mp hMem with rfl | hm
        · intro h; cases h
        · exact hNoLR nd hm a
      · unfold evalNodes; rw [hNd0]; exact hEvR
      · simp only [lookupAll, List.map_cons, hLoR nextVid (Nat.lt_succ_self _), env1, Env.set_eq, hLuR]
      · intro v hv
        rw [hLoR v (Nat.lt_succ_of_lt hv)]; dsimp only [env1]
        rw [Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)]
      · intro v hv
        rw [hHiR v (by omega)]; dsimp only [env1]
        rw [Env.set_ne envCore nextVid _ v (by omega)]
      · intro j hj
        cases j with
        | zero =>
          refine ⟨hT0Sh, fun ci hi wi hCi hHi hWi => ?_⟩
          intro ciIn hiIn h1 h2
          dsimp only [ciIn, hiIn] at h2 ⊢
          simp only [List.getElem_cons_zero] at hCi hHi hWi h1 h2 ⊢
          have hCi' : ci < ([1, c, h, w].set ax 1).getD 1 0 := by rw [← hT0Sh]; exact hCi
          have hHi' : hi < ([1, c, h, w].set ax 1).getD 2 0 := by rw [← hT0Sh]; exact hHi
          have hWi' : wi < ([1, c, h, w].set ax 1).getD 3 0 := by rw [← hT0Sh]; exact hWi
          have h1' : flatIndex ([1, c, h, w].set ax 1) [0, ci, hi, wi] < shapeProd t0.shape := by
            rw [← hT0Sh]; exact h1
          have hEqIdx : (⟨flatIndex t0.shape [0, ci, hi, wi], h1⟩ : Fin (shapeProd t0.shape)) =
              ⟨flatIndex ([1, c, h, w].set ax 1) [0, ci, hi, wi], h1'⟩ := by
            apply Fin.ext; dsimp only; rw [hT0Sh]
          rw [hEqIdx]
          have hStep := hT0Data ci hi wi hCi' hHi' hWi' h1'
          rcases hAx with rfl | rfl
          · have hCi0 : ci = 0 := by simp at hCi'; omega
            subst hCi0; exact hStep h2
          · have hHi0 : hi = 0 := by simp at hHi'; omega
            subst hHi0; exact hStep h2
        | succ j' =>
          exact hAtR j' (by simpa using hj)

theorem evalConcat_4d_unit_slices {c h w ax : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2)
    {ts : List (TensorVal UInt16)} (hNe : ts ≠ [])
    (hShAll : ∀ t ∈ ts, t.shape = ([1, c, h, w] : List Nat).set ax 1) :
    let outSh := ([1, c, h, w] : List Nat).set ax ts.length
    ∃ y : TensorVal UInt16,
      evalConcat ax ts = some y ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let j := if ax = 1 then ci else hi
        ∀ (hj : j < ts.length),
          let t := ts[j]'hj
          let ciIn := if ax = 1 then 0 else ci
          let hiIn := if ax = 2 then 0 else hi
          ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, ciIn, hiIn, wi] < shapeProd t.shape),
            y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, ciIn, hiIn, wi], h2⟩ := by
  cases hTs : ts with
  | nil => exact absurd hTs hNe
  | cons t0 rest =>
    subst hTs
    have hT0Sh := hShAll t0 List.mem_cons_self
    have hDim1 : ∀ t ∈ (t0 :: rest), t.shape.getD ax 0 = 1 := by
      intro t ht; rw [hShAll t ht]; rcases hAx with rfl | rfl <;> rfl
    have hT0Pos : t0.shape.all (· > 0) = true := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> simp [hc, hh, hw]
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> simp [shapeProd, hc, hh, hw]
    have hCompat : (t0 :: rest).all (fun x =>
        x.shape.length == t0.shape.length &&
        x.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || x.shape.getD i 0 == t0.shape.getD i 0) = true := by
      simp only [List.all_eq_true]
      intro t ht; rw [hShAll t ht, hT0Sh]
      have hTPos : (([1, c, h, w] : List Nat).set ax 1).all (· > 0) = true := by
        rcases hAx with rfl | rfl <;> simp [hc, hh, hw]
      simp only [beq_self_eq_true, hTPos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
    have hSum : (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 = (t0 :: rest).length := by
      simpa using foldl_add_unit_list ax (t0 :: rest) 0 hDim1
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
        else t0.shape.getD i 0) = ([1, c, h, w] : List Nat).set ax (t0 :: rest).length := by
      rw [hSum, hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    have hNotGe : decide (ax ≥ t0.shape.length) = false := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    have hRkEq : t0.shape.length = 4 := by rw [hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    unfold evalConcat
    simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi hj h1 h2 => ?_⟩
    rcases hAx with rfl | rfl
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
      simp only [↓reduceIte, ite_eq_right (by decide : (1 : Nat) ≠ 2)] at hj h2 ⊢
      have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
          if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
          else t0.shape.getD i 0) (flatIndex ([1, c, h, w].set 1 (t0 :: rest).length) [0, ci, hi, wi]) = [0, ci, hi, wi] := by
        rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
      rw [hUnf]
      obtain ⟨src, hSrcGet, hCLu⟩ := concatLookup_unit_list (t0 :: rest) ci hDim1 hj
      have hSrcEq : src = (t0 :: rest)[ci]'hj := Option.some.inj (hSrcGet.symm.trans (List.getElem?_eq_getElem hj))
      subst hSrcEq
      rw [show ([0, ci, hi, wi] : List Nat).getD 1 0 = ci from rfl, hCLu]
      dsimp only
      have hInC : ((List.range t0.shape.length).map fun i =>
          if i == 1 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, 0, hi, wi] := by
        rw [hRkEq]; rfl
      simp only [hInC, h2, ↓reduceDIte]; rfl
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
      simp only [↓reduceIte, ite_eq_right (by decide : (2 : Nat) ≠ 1)] at hj h2 ⊢
      have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
          if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
          else t0.shape.getD i 0) (flatIndex ([1, c, h, w].set 2 (t0 :: rest).length) [0, ci, hi, wi]) = [0, ci, hi, wi] := by
        rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
      rw [hUnf]
      obtain ⟨src, hSrcGet, hCLu⟩ := concatLookup_unit_list (t0 :: rest) hi hDim1 hj
      have hSrcEq : src = (t0 :: rest)[hi]'hj := Option.some.inj (hSrcGet.symm.trans (List.getElem?_eq_getElem hj))
      subst hSrcEq
      rw [show ([0, ci, hi, wi] : List Nat).getD 2 0 = hi from rfl, hCLu]
      dsimp only
      have hInC : ((List.range t0.shape.length).map fun i =>
          if i == 2 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
        rw [hRkEq]; rfl
      simp only [hInC, h2, ↓reduceDIte]; rfl

end Vane.Proofs.E2E
