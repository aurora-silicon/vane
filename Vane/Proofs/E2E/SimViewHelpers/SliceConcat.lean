module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
Shared 4D slice / concat helpers (`Vane.Proofs.E2E.SimViewHelpers.SliceConcat`).
-/

namespace Vane.Proofs.E2E
open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- ============================================================================
-- 1. Reusable 4D Slice & Concat Helpers (Axes 1, 2, 3 + Strided Axis 2)
-- ============================================================================

private theorem sliceAxisDim_unit_ext {d : Nat} (hd : 0 < d) : sliceAxisDim 0 d 1 = d := by
  unfold sliceAxisDim
  have hF : (1 == 0 || decide (d ≤ 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
  simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega

private theorem sliceAxisDim_range_ext {off chunk : Nat} (hChunk : 0 < chunk) :
    sliceAxisDim off (off + chunk) 1 = chunk := by
  unfold sliceAxisDim
  have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
  simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega

theorem evalNode_concat_step_ext
    {nodeName : String} {ax : Nat} {inVids : List ValueId} {outVid : ValueId}
    {outSh : List Nat} {envCur : Env CoreQuantScalar}
    {ts : List (TensorVal UInt16)} {y : TensorVal UInt16}
    (hLu : lookupAll envCur inVids = some (ts.map liftFp16Tensor))
    (hEv : evalConcat ax ts = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .concat ax, inputs := inVids.toArray,
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ (ts.map liftFp16Tensor) outVid _ y rfl
    (by simpa using hLu)
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEv])
    (by simpa using hYSh)

theorem evalSlice_ax1_4d_ext {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ c)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, chunk, h, w] ∧
      ∀ (ci hi wi : Nat), ci < chunk → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, chunk, h, w] [0, ci, hi, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, off + ci, hi, wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, chunk, h, w] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, off + ci, hi, wi], h2⟩ := by
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, off, 0, 0] : Array Nat).size = 4 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 1 0 = off + chunk from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = [1, chunk, h, w] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    simp only [List.map_cons, List.map_nil,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 1 0 = off + chunk from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_unit_ext (by decide : 0 < 1), sliceAxisDim_range_ext hChunk,
      sliceAxisDim_unit_ext hh, sliceAxisDim_unit_ext hw]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
      (flatIndex [1, chunk, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, off, 0, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
            (flatIndex [1, chunk, h, w] [0, ci, hi, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, off + ci, hi, wi] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalSlice_ax2_4d_ext {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ h)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, c, chunk, w] ∧
      ∀ (ci di wi : Nat), ci < c → di < chunk → wi < w →
        ∀ (h1 : flatIndex [1, c, chunk, w] [0, ci, di, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, off + di, wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, c, chunk, w] [0, ci, di, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, off + di, wi], h2⟩ := by
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, off, 0] : Array Nat).size = 4 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = [1, c, chunk, w] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    simp only [List.map_cons, List.map_nil,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_unit_ext (by decide : 0 < 1), sliceAxisDim_unit_ext hc,
      sliceAxisDim_range_ext hChunk, sliceAxisDim_unit_ext hw]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci di wi hCi hDi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1])
      (flatIndex [1, c, chunk, w] [0, ci, di, wi]) = [0, ci, di, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hDi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, 0, off, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1])
            (flatIndex [1, c, chunk, w] [0, ci, di, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, ci, off + di, wi] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalSlice_ax3_4d_ext {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, 0, 0, off] #[1, c, h, off + chunk] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, c, h, chunk] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < chunk →
        ∀ (h1 : flatIndex [1, c, h, chunk] [0, ci, hi, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, off + wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, c, h, chunk] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, off + wi], h2⟩ := by
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, 0, 0, off] #[1, c, h, off + chunk] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, 0, off] : Array Nat).size = 4 from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 3 0 = off from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 3 0 = off + chunk from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, 0, 0, off] #[1, c, h, off + chunk] #[1, 1, 1, 1] = [1, c, h, chunk] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    simp only [List.map_cons, List.map_nil,
      show (#[0, 0, 0, off] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 3 0 = off from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, c, h, off + chunk] : Array Nat).getD 3 0 = off + chunk from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_unit_ext (by decide : 0 < 1), sliceAxisDim_unit_ext hc,
      sliceAxisDim_unit_ext hh, sliceAxisDim_range_ext hChunk]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, 0, 0, off] #[1, c, h, off + chunk] #[1, 1, 1, 1])
      (flatIndex [1, c, h, chunk] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, 0, 0, off] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, 0, off] #[1, c, h, off + chunk] #[1, 1, 1, 1])
            (flatIndex [1, c, h, chunk] [0, ci, hi, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, ci, hi, off + wi] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, 0, off] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, 0, 0, off] : Array Nat).getD 3 0 = off from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalSlice_ax2_strided_4d_ext {c q d r : Nat}
    (hc : 0 < c) (hq : 0 < q) (hd : 0 < d) (hr : r < d)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, q * d, 1]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, 0, r, 0] #[1, c, q * d, 1] #[1, 1, d, 1] t = some tSl ∧
      tSl.shape = [1, c, q, 1] ∧
      ∀ (ci ji : Nat), ci < c → ji < q →
        ∀ (h1 : flatIndex [1, c, q, 1] [0, ci, ji, 0] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, q * d, 1] [0, ci, r + ji * d, 0] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, c, q, 1] [0, ci, ji, 0], h1⟩ =
            t.data ⟨flatIndex [1, c, q * d, 1] [0, ci, r + ji * d, 0], h2⟩ := by
  have hQdPos : 0 < q * d := Nat.mul_pos hq hd
  have hRLtQd : r < q * d := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_left d hq)
  have hR4 : List.range ([1, c, q * d, 1] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, 0, r, 0] #[1, c, q * d, 1] #[1, 1, d, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, r, 0] : Array Nat).size = 4 from rfl,
      show (#[1, c, q * d, 1] : Array Nat).size = 4 from rfl,
      show (#[1, 1, d, 1] : Array Nat).size = 4 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 2 0 = r from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 2 0 = q * d from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 3 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 2 0 = d from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hQdPos]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc hQdPos
  have hDim2 : sliceAxisDim r (q * d) d = q := by
    unfold sliceAxisDim
    have hF : (d == 0 || decide (q * d ≤ r)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨Nat.ne_of_gt hd, Nat.not_le.mpr hRLtQd⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have hEq : q * d - r + d - 1 = (q - 1) * d + (d - 1 - r) + d := by
      cases q with
      | zero => omega
      | succ q' =>
        simp only [Nat.succ_mul, Nat.add_sub_cancel]
        omega
    have hNum : q * d - r + d - 1 = (d - 1 - r) + q * d := by omega
    rw [hNum, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hOutSh : sliceShape t.shape #[0, 0, r, 0] #[1, c, q * d, 1] #[1, 1, d, 1] = [1, c, q, 1] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    simp only [List.map_cons, List.map_nil,
      show (#[0, 0, r, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 2 0 = r from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 2 0 = q * d from rfl,
      show (#[1, c, q * d, 1] : Array Nat).getD 3 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 2 0 = d from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_unit_ext (by decide : 0 < 1), sliceAxisDim_unit_ext hc, hDim2]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci ji hCi hJi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, 0, r, 0] #[1, c, q * d, 1] #[1, 1, d, 1])
      (flatIndex [1, c, q, 1] [0, ci, ji, 0]) = [0, ci, ji, 0] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hJi (by decide : 0 < 1)
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, 0, r, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, r, 0] #[1, c, q * d, 1] #[1, 1, d, 1])
            (flatIndex [1, c, q, 1] [0, ci, ji, 0])).getD i 0 *
          (#[1, 1, d, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, q * d, 1] [0, ci, r + ji * d, 0] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, r, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 2 0 = r from rfl,
      show (#[0, 0, r, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 2 0 = d from rfl,
      show (#[1, 1, d, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalConcat_ax1_4d_ext {c h w : Nat} (_hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, d, h, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup 1 ts ci = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, loc, hi, wi] < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, loc, hi, wi], h2⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (1 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hd0, hh, hw]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      have hR4 : List.range ([1, d0, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp [hdt, hh, hw]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [hSum, hT0Sh]
      have hR4 : List.range ([1, d0, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hd0 (Nat.mul_pos hh hw)
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf]
    have hGet1 : ([0, ci, hi, wi] : List Nat).getD 1 0 = ci := rfl
    rw [hGet1, hCL]; dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 1 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, loc, hi, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

theorem evalConcat_ax2_4d_ext {c h w : Nat} (hc : 0 < c) (_hh : 0 < h) (hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup 2 ts hi = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, ci, loc, wi], h2⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (2 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hc, hd0, hw]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 2 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      have hR4 : List.range ([1, c, d0, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp [hc, hdt, hw]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [hSum, hT0Sh]
      have hR4 : List.range ([1, c, d0, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hc (Nat.mul_pos hd0 hw)
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf]
    have hGet2 : ([0, ci, hi, wi] : List Nat).getD 2 0 = hi := rfl
    rw [hGet2, hCL]; dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 2 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, ci, loc, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

theorem evalConcat_ax3_4d_ext {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (_hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = w)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, h, d]) :
    ∃ y : TensorVal UInt16,
      evalConcat 3 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup 3 ts wi = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, ci, hi, loc] < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, ci, hi, loc], h2⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (3 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hc, hh, hd0]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      have hR4 : List.range ([1, c, h, d0] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp [hc, hh, hdt]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
        else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [hSum, hT0Sh]
      have hR4 : List.range ([1, c, h, d0] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hc (Nat.mul_pos hh hd0)
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf]
    have hGet3 : ([0, ci, hi, wi] : List Nat).getD 3 0 = wi := rfl
    rw [hGet3, hCL]; dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 3 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, ci, hi, loc] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

theorem foldl_add_init_ext {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

theorem lookupAll_append_ext {env : Env CoreQuantScalar} {v1 v2 : List ValueId}
    {t1 t2 : List (TensorVal CoreQuantScalar)}
    (h1 : lookupAll env v1 = some t1) (h2 : lookupAll env v2 = some t2) :
    lookupAll env (v1 ++ v2) = some (t1 ++ t2) := by
  induction v1 generalizing t1 with
  | nil =>
    simp only [lookupAll, Option.some.injEq] at h1
    subst h1; exact h2
  | cons v rest ih =>
    simp only [List.cons_append, lookupAll] at h1 ⊢
    cases hv : env v with
    | none => simp [hv] at h1
    | some val =>
      simp only [hv] at h1 ⊢
      cases hr : lookupAll env rest with
      | none => simp [hr] at h1
      | some vals =>
        simp only [hr, Option.some.injEq] at h1
        subst h1
        rw [ih hr]; rfl

theorem lookupAll_env_congr_ext {env1 env2 : Env CoreQuantScalar} {vids : List ValueId}
    (hEq : ∀ v ∈ vids, env1 v = env2 v) :
    lookupAll env1 vids = lookupAll env2 vids := by
  induction vids with
  | nil => rfl
  | cons v rest ih =>
    simp only [lookupAll, hEq v (List.mem_cons_self ..)]
    rw [ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

theorem tensorVal_eq_of_4d_ext {c h w : Nat} {a b : TensorVal UInt16}
    (hA : a.shape = [1, c, h, w]) (hB : b.shape = [1, c, h, w])
    (hAt : ∀ ci hi wi, ci < c → hi < h → wi < w →
      ∀ (ha : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd a.shape)
        (hb : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd b.shape),
        a.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], ha⟩ =
          b.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], hb⟩) :
    a = b := by
  apply tensorVal_ext_u16 (hA.trans hB.symm)
  intro i hiA hiB
  have hProdA : shapeProd a.shape = c * (h * w) := by rw [hA]; simp [shapeProd]
  have hiCW : i < c * (h * w) := hProdA ▸ hiA
  have hHwPos : 0 < h * w := Nat.pos_of_ne_zero fun hZ => by
    rw [hZ, Nat.mul_zero] at hiCW; omega
  have hwPos : 0 < w := Nat.pos_of_ne_zero fun hZ => by
    rw [hZ, Nat.mul_zero] at hHwPos; omega
  have hhPos : 0 < h := Nat.pos_of_ne_zero fun hZ => by
    rw [hZ, Nat.zero_mul] at hHwPos; omega
  let ci := i / (h * w)
  let rem := i % (h * w)
  let hi := rem / w
  let wi := rem % w
  have hCi : ci < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hiCW)
  have hRem : rem < h * w := Nat.mod_lt i hHwPos
  have hHi : hi < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hRem)
  have hWi : wi < w := Nat.mod_lt rem hwPos
  have hFlat : flatIndex [1, c, h, w] [0, ci, hi, wi] = i := by
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    have h1 : hi * w + wi = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem w
    have h2 : ci * (h * w) + rem = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i (h * w)
    have h3 : (ci * h + hi) * w + wi = ci * (h * w) + (hi * w + wi) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    omega
  have ha' : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd a.shape := hFlat.symm ▸ hiA
  have hb' : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd b.shape := hFlat.symm ▸ hiB
  have hEq := hAt ci hi wi hCi hHi hWi ha' hb'
  have hFinA : (⟨flatIndex [1, c, h, w] [0, ci, hi, wi], ha'⟩ : Fin (shapeProd a.shape)) = ⟨i, hiA⟩ :=
    Fin.ext hFlat
  have hFinB : (⟨flatIndex [1, c, h, w] [0, ci, hi, wi], hb'⟩ : Fin (shapeProd b.shape)) = ⟨i, hiB⟩ :=
    Fin.ext hFlat
  rw [hFinA, hFinB] at hEq
  exact hEq

theorem evalTranspose_0132_4d_ext {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ (ci wi hi : Nat), ci < c → wi < w → hi < h →
        ∀ (h1 : flatIndex [1, c, w, h] [0, ci, wi, hi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, w, h] [0, ci, wi, hi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun ci wi hi hCi hWi hHi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 1, 3, 2]) (flatIndex [1, c, w, h] [0, ci, wi, hi])).getD
          ((invPerm #[0, 1, 3, 2]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hCi hWi hHi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalTranspose_0321_4d_ext {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 3, 2, 1] t = some y ∧
      y.shape = [1, w, h, c] ∧
      ∀ (wi hi ci : Nat), wi < w → hi < h → ci < c →
        ∀ (h1 : flatIndex [1, w, h, c] [0, wi, hi, ci] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, w, h, c] [0, wi, hi, ci], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 3, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 3, 2, 1] && (#[0, 3, 2, 1] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 3, 2, 1] = [1, w, h, c] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun wi hi ci hWi hHi hCi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 3, 2, 1]) (flatIndex [1, w, h, c] [0, wi, hi, ci])).getD
          ((invPerm #[0, 3, 2, 1]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hWi hHi hCi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 3, 2, 1] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 3, 2, 1] : Array Nat).getD 1 0 = 3 from rfl,
      show (#[0, 3, 2, 1] : Array Nat).getD 2 0 = 2 from rfl,
      show (#[0, 3, 2, 1] : Array Nat).getD 3 0 = 1 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalTranspose_0231_4d_ext {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 2, 3, 1] t = some y ∧
      y.shape = [1, h, w, c] ∧
      ∀ (hi wi ci : Nat), hi < h → wi < w → ci < c →
        ∀ (h1 : flatIndex [1, h, w, c] [0, hi, wi, ci] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, h, w, c] [0, hi, wi, ci], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 2, 3, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 2, 3, 1] && (#[0, 2, 3, 1] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 2, 3, 1] = [1, h, w, c] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun hi wi ci hHi hWi hCi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 2, 3, 1] = #[0, 3, 1, 2] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 2, 3, 1]) (flatIndex [1, h, w, c] [0, hi, wi, ci])).getD
          ((invPerm #[0, 2, 3, 1]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hHi hWi hCi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 3, 1, 2] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 3, 1, 2] : Array Nat).getD 1 0 = 3 from rfl,
      show (#[0, 3, 1, 2] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[0, 3, 1, 2] : Array Nat).getD 3 0 = 2 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalTranspose_0312_4d_ext {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 3, 1, 2] t = some y ∧
      y.shape = [1, w, c, h] ∧
      ∀ (wi ci hi : Nat), wi < w → ci < c → hi < h →
        ∀ (h1 : flatIndex [1, w, c, h] [0, wi, ci, hi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, w, c, h] [0, wi, ci, hi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 3, 1, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 3, 1, 2] && (#[0, 3, 1, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 3, 1, 2] = [1, w, c, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun wi ci hi hWi hCi hHi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 3, 1, 2] = #[0, 2, 3, 1] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 3, 1, 2]) (flatIndex [1, w, c, h] [0, wi, ci, hi])).getD
          ((invPerm #[0, 3, 1, 2]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hWi hCi hHi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 2, 3, 1] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 2, 3, 1] : Array Nat).getD 1 0 = 2 from rfl,
      show (#[0, 2, 3, 1] : Array Nat).getD 2 0 = 3 from rfl,
      show (#[0, 2, 3, 1] : Array Nat).getD 3 0 = 1 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem evalTranspose_0213_4d_ext {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 2, 1, 3] t = some y ∧
      y.shape = [1, h, c, w] ∧
      ∀ (hi ci wi : Nat), hi < h → ci < c → wi < w →
        ∀ (h1 : flatIndex [1, h, c, w] [0, hi, ci, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, h, c, w] [0, hi, ci, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 2, 1, 3] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 2, 1, 3] && (#[0, 2, 1, 3] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 2, 1, 3] = [1, h, c, w] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun hi ci wi hHi hCi hWi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 2, 1, 3]) (flatIndex [1, h, c, w] [0, hi, ci, wi])).getD
          ((invPerm #[0, 2, 1, 3]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hHi hCi hWi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 2, 1, 3] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 1 0 = 2 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 3 0 = 3 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem flatIndex_4d_lt {c h w ci hi wi : Nat}
    (hCi : ci < c) (hHi : hi < h) (hWi : wi < w) :
    flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd [1, c, h, w] := by
  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
  have h1 : hi * w + wi < (hi + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (hi + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
  have h3 : ci * (h * w) + (hi * w + wi) < (ci + 1) * (h * w) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h4 : (ci + 1) * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) (by omega)
  have h5 : ci * (h * w) + hi * w + wi = ci * (h * w) + (hi * w + wi) := Nat.add_assoc _ _ _
  omega

theorem concatLookup_mem_and_lt {ax : Nat} {ts : List (TensorVal UInt16)} {coord : Nat}
    {t : TensorVal UInt16} {loc : Nat}
    (h : concatLookup ax ts coord = some (t, loc)) :
    t ∈ ts ∧ loc < t.shape.getD ax 0 := by
  induction ts generalizing coord with
  | nil => simp [concatLookup] at h
  | cons t0 rest ih =>
    unfold concatLookup at h
    dsimp only at h
    by_cases hLt : coord < t0.shape.getD ax 0
    · simp only [hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self .., hLt⟩
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨hMem, hLoc⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hMem, hLoc⟩


end Vane.Proofs.E2E

