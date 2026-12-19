module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower

public section

/-!
# Shared 4D Pure-View Simulation Helpers (`Vane.Proofs.E2E.SimViewHelpers`)

Provides reusable 0-ULP 4D slice (axes 1, 2, 3, and strided axis 2), concat (axes 1, 2, 3),
and scalable constant-32 flattening simulation lemmas shared by `SimReflectPad`,
`SimDenseConvT1D`, and `SimDilatedConv1D`.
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

-- ============================================================================
-- 2. Scalable Constant-32 Pure-View Flatten Simulation (`emitFlattenHWScalable_sim`)
-- ============================================================================

private theorem emitFlattenHWBlock32Fast_sim
    {baseName : String} {inVid c m w nextVid : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w)
    (_hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, 32 * m, w])
    (hRsh : evalReshape #[1, c, 1, 32 * m * w] tv = some y) :
    let (nvOut, outVid, nds) := emitFlattenHWBlock32Fast baseName inVid c m w nextVid
    ∃ envMid : Env CoreQuantScalar,
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, outVid ≤ v → envMid v = envCur v) := by
  dsimp only [emitFlattenHWBlock32Fast]
  have hCmPos : 0 < c * m := Nat.mul_pos hc hm
  have hW32Pos : 0 < 32 * w := Nat.mul_pos (by decide : 0 < 32) hw
  have hMWPos : 0 < 32 * m * w := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hw
  have hProd0 : shapeProd [1, c * m, 32, w] = shapeProd tv.shape := by
    rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    rw [Nat.mul_assoc c m (32 * w), Nat.mul_left_comm m 32 w, ← Nat.mul_assoc 32 m w]
  let tv0 : TensorVal UInt16 := {
    shape := [1, c * m, 32, w]
    data := fun idx => tv.data ⟨idx.val, hProd0 ▸ idx.isLt⟩
  }
  have hEvR0 : evalReshape #[1, c * m, 32, w] tv = some tv0 :=
    evalReshape_exact (by simp [hCmPos, hw]) hProd0
  have hR0Nd := evalNode_reshape_step (nodeName := s!"{baseName}_r0")
    (inVid := inVid) (outVid := nextVid) hCore hEvR0 rfl
  let env0 := Env.set envCur nextVid (liftFp16Tensor tv0)
  have hProd1 : shapeProd [1, c * m, 1, 32 * w] = shapeProd tv0.shape := by
    dsimp only [tv0]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  let tv1 : TensorVal UInt16 := {
    shape := [1, c * m, 1, 32 * w]
    data := fun idx => tv0.data ⟨idx.val, hProd1 ▸ idx.isLt⟩
  }
  have hEvF : evalReshape #[1, c * m, 1, 32 * w] tv0 = some tv1 :=
    evalReshape_exact (by simp [hCmPos, hW32Pos]) hProd1
  cases hEF : emitFlattenHW s!"{baseName}_f32" nextVid (c * m) 32 w [1, c * m, 1, 32 * w] (nextVid + 1) with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk vFlat flatNds =>
      dsimp only
      obtain ⟨envM1, hNv1, hLe1, hNoLutF, hEvFl, hPres1, hHi1⟩ :=
        emitFlattenHW_sim hEF hCmPos (by decide : 0 < 32) hw (Or.inr rfl)
          (Nat.lt_succ_self _) (Env.set_eq envCur nextVid _) rfl hEvF
      let env1 := Env.set envM1 vFlat (liftFp16Tensor tv1)
      have hProd2 : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv1.shape := by
        dsimp only [tv1]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        rw [Nat.mul_assoc c m (32 * w), Nat.mul_left_comm m 32 w, ← Nat.mul_assoc 32 m w]
      let tv2 : TensorVal UInt16 := {
        shape := [1, c, 1, 32 * m * w]
        data := fun idx => tv1.data ⟨idx.val, hProd2 ▸ idx.isLt⟩
      }
      have hEvR1 : evalReshape #[1, c, 1, 32 * m * w] tv1 = some tv2 :=
        evalReshape_exact (by simp [hc, hMWPos]) hProd2
      have hProdY : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
        rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      have hYRef : evalReshape #[1, c, 1, 32 * m * w] tv =
          some { shape := [1, c, 1, 32 * m * w], data := fun idx => tv.data ⟨idx.val, hProdY ▸ idx.isLt⟩ } :=
        evalReshape_exact (by simp [hc, hMWPos]) hProdY
      have hYEq : y = tv2 := Option.some.inj (hRsh.symm.trans hYRef)
      subst hYEq
      have hR1Nd := evalNode_reshape_step (nodeName := baseName)
        (inVid := vFlat) (outVid := nv1) (Env.set_eq envM1 vFlat _) hEvR1 rfl
      refine ⟨env1, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro nd hnd a
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | hm | rfl
        · intro h; cases h
        · exact hNoLutF nd hm a
        · intro h; cases h
      · simp only [List.cons_append]
        dsimp only [evalNodes]; rw [hR0Nd]; dsimp only
        rw [evalNodes_append, hEvFl]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hR1Nd]
      · intro v hv
        have hvN : (v : Nat) < nextVid := hv
        dsimp only [env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres1 v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)
      · intro v hv
        have hvN : nv1 ≤ (v : Nat) := hv
        dsimp only [env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHi1 v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))

private theorem emitFlattenHWBlock32ChunkM_sim
    {baseName : String} {inVid c m w chunkM : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w) (hChunkM : 0 < chunkM)
    {tv : TensorVal UInt16} (hTvSh : tv.shape = [1, c, 32 * m, w]) :
    ∀ (fuel offM nextVid : Nat) (envCur : Env CoreQuantScalar),
      offM ≤ m → m - offM ≤ fuel → inVid < nextVid →
      envCur inVid = some (liftFp16Tensor tv) →
      let (nvOut, vids, nds) := emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM fuel offM nextVid
      ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
        nextVid ≤ nvOut ∧
        (∀ v ∈ vids, nextVid ≤ v ∧ v < nvOut) ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
        lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
        ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = 32 * (m - offM) * w ∧
        (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, 1, d]) ∧
        (offM < m → ts ≠ []) ∧
        (∀ (ci wi : Nat), ci < c → wi < 32 * (m - offM) * w →
          ∃ t loc, concatLookup 3 ts wi = some (t, loc) ∧
            ∀ (h1 : flatIndex t.shape [0, ci, 0, loc] < shapeProd t.shape)
              (h2 : flatIndex [1, c, 32 * m, w] [0, ci, 32 * offM + wi / w, wi % w] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, 0, loc], h1⟩ =
                tv.data ⟨flatIndex [1, c, 32 * m, w] [0, ci, 32 * offM + wi / w, wi % w], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro offM nextVid envCur hOffLe hFuel _ _
    have hEq : m - offM = 0 := by omega
    dsimp only [emitFlattenHWBlock32ChunkM]
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, by simp [hEq], (fun _ h => by cases h), (fun hLt => by omega),
      (fun _ wi _ hWi => by rw [hEq] at hWi; simp at hWi), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    intro offM nextVid envCur hOffLe hFuel hVidLt hCore
    dsimp only [emitFlattenHWBlock32ChunkM]
    by_cases hDone : offM ≥ m
    · simp only [hDone, ↓reduceIte]
      have hEq : m - offM = 0 := by omega
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, by simp [hEq], (fun _ h => by cases h), (fun hLt => by omega),
        (fun _ wi _ hWi => by rw [hEq] at hWi; simp at hWi), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · simp only [hDone, ↓reduceIte]
      let chunk := min chunkM (m - offM)
      have hChPos : 0 < chunk := by dsimp only [chunk]; omega
      have hChLe : offM + chunk ≤ m := by dsimp only [chunk]; omega
      have hSlOffLe : 32 * offM + 32 * chunk ≤ 32 * m := by omega
      have h32mPos : 0 < 32 * m := Nat.mul_pos (by decide : 0 < 32) hm
      have h32cPos : 0 < 32 * chunk := Nat.mul_pos (by decide : 0 < 32) hChPos
      have hSlEnd : 32 * (offM + chunk) = 32 * offM + 32 * chunk := Nat.mul_add 32 offM chunk
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax2_4d_ext (off := 32 * offM) (chunk := 32 * chunk) hc h32mPos hw h32cPos hSlOffLe tv hTvSh
      have hSlNd : evalNode onnxCoreQuantSem envCur {
          name := s!"{baseName}_msl_{offM}"
          op := .slice #[0, 0, 32 * offM, 0] #[1, c, 32 * (offM + chunk), w] #[1, 1, 1, 1]
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := #[1, c, 32 * chunk, w], dtype := .fp16 })]
        } = some (Env.set envCur nextVid (liftFp16Tensor tSl)) := by
        rw [hSlEnd]
        exact evalNode_slice_step (nodeName := s!"{baseName}_msl_{offM}")
          (inVid := inVid) (outVid := nextVid) hCore hEvSl hSlSh
      let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
      have hCwPos : 0 < 32 * chunk * w := Nat.mul_pos h32cPos hw
      have hProdFl : shapeProd [1, c, 1, 32 * chunk * w] = shapeProd tSl.shape := by
        rw [hSlSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let tFl : TensorVal UInt16 := {
        shape := [1, c, 1, 32 * chunk * w]
        data := fun idx => tSl.data ⟨idx.val, hProdFl ▸ idx.isLt⟩
      }
      have hEvFlRsh : evalReshape #[1, c, 1, 32 * chunk * w] tSl = some tFl :=
        evalReshape_exact (by simp [hc, hCwPos]) hProdFl
      have hFlSim := emitFlattenHWBlock32Fast_sim (baseName := s!"{baseName}_mf_{offM}")
        hc hChPos hw (Nat.lt_succ_self _) (Env.set_eq envCur nextVid _) hSlSh hEvFlRsh
      cases hEF : emitFlattenHWBlock32Fast s!"{baseName}_mf_{offM}" nextVid c chunk w (nextVid + 1) with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk flVid flNds =>
          rw [hEF] at hFlSim
          obtain ⟨envM1, hNv1, hLe1, hNoLutF, hEvF, hPresF, hHiF⟩ := hFlSim
          let env1 := Env.set envM1 flVid (liftFp16Tensor tFl)
          have hCore1 : env1 inVid = some (liftFp16Tensor tv) := by
            dsimp only [env1]
            rw [Env.set_ne _ _ _ inVid (Nat.ne_of_lt (by omega)), hPresF inVid (by omega)]
            exact (Env.set_ne _ _ _ inVid (Nat.ne_of_lt hVidLt)).trans hCore
          have hIH := ih (offM + chunk) nv1 env1 hChLe (by omega) (by omega) hCore1
          cases hRec : emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM f (offM + chunk) nv1 with
          | mk nv2 pair2 =>
            cases pair2 with
            | mk vidsR ndsR =>
              rw [hRec] at hIH
              dsimp only
              obtain ⟨envOut, tsR, hLe2, hVidsR, hNoLutR, hEvR, hLuR, hSumR, hShsR, _, hAtR, hPresR, hHiR⟩ := hIH
              refine ⟨envOut, tFl :: tsR, by omega, ?_, ?_, ?_, ?_, ?_, ?_, (by simp), ?_, ?_, ?_⟩
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hMem
                · exact ⟨by omega, Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hLe2⟩
                · exact ⟨by have h := (hVidsR v hMem).1; omega, (hVidsR v hMem).2⟩
              · intro nd hnd a
                simp only [List.cons_append, List.mem_cons, List.mem_append] at hnd
                rcases hnd with rfl | hm | hm
                · intro h; cases h
                · exact hNoLutF nd hm a
                · exact hNoLutR nd hm a
              · simp only [List.cons_append]
                dsimp only [evalNodes]; rw [hSlNd]; dsimp only
                rw [evalNodes_append, hEvF]; simp only [Option.bind_some]; exact hEvR
              · simp only [lookupAll, List.map_cons]
                have hSelf : envOut flVid = some (liftFp16Tensor tFl) :=
                  (hPresR flVid (by omega)).trans (Env.set_eq _ _ _)
                rw [hSelf, hLuR]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_init_ext, hSumR]
                have hGet3 : tFl.shape.getD 3 0 = 32 * chunk * w := rfl
                rw [hGet3]
                have hSub : chunk + (m - (offM + chunk)) = m - offM := by omega
                calc 32 * chunk * w + 32 * (m - (offM + chunk)) * w
                    = (32 * chunk + 32 * (m - (offM + chunk))) * w := (Nat.add_mul _ _ w).symm
                  _ = 32 * (chunk + (m - (offM + chunk))) * w := by rw [← Nat.mul_add]
                  _ = 32 * (m - offM) * w := by rw [hSub]
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | hm
                · exact ⟨32 * chunk * w, hCwPos, rfl⟩
                · exact hShsR t hm
              · intro ci wi hCi hWi
                unfold concatLookup
                have hGet3 : tFl.shape.getD 3 0 = 32 * chunk * w := rfl
                rw [hGet3]
                by_cases hLt : wi < 32 * chunk * w
                · simp only [hLt, ↓reduceIte]
                  refine ⟨tFl, wi, rfl, fun h1 h2 => ?_⟩
                  have hDivLt : wi / w < 32 * chunk := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hLt)
                  have hModLt : wi % w < w := Nat.mod_lt wi hw
                  have hFlatEq : flatIndex tFl.shape [0, ci, 0, wi] = flatIndex [1, c, 32 * chunk, w] [0, ci, wi / w, wi % w] := by
                    dsimp only [tFl]
                    simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                    have hDM : wi / w * w + wi % w = wi := by rw [Nat.mul_comm]; exact Nat.div_add_mod wi w
                    rw [Nat.mul_assoc 32 chunk w]
                    omega
                  have hS1 : flatIndex [1, c, 32 * chunk, w] [0, ci, wi / w, wi % w] < shapeProd tSl.shape := by
                    rw [hSlSh]; exact flatIndex_4d_lt hCi hDivLt hModLt
                  dsimp only [tFl]
                  have hFinEq : (⟨flatIndex [1, c, 1, 32 * chunk * w] [0, ci, 0, wi], hProdFl ▸ h1⟩ : Fin (shapeProd tSl.shape)) =
                      ⟨flatIndex [1, c, 32 * chunk, w] [0, ci, wi / w, wi % w], hS1⟩ :=
                    Fin.ext hFlatEq
                  rw [hFinEq]
                  exact hSlAt ci (wi / w) (wi % w) hCi hDivLt hModLt hS1 h2
                · simp only [hLt, ↓reduceIte]
                  have hRemLt : wi - 32 * chunk * w < 32 * (m - (offM + chunk)) * w := by
                    have hSub : chunk + (m - (offM + chunk)) = m - offM := by omega
                    have hTot : 32 * chunk * w + 32 * (m - (offM + chunk)) * w = 32 * (m - offM) * w := by
                      rw [← Nat.add_mul, ← Nat.mul_add, hSub]
                    omega
                  obtain ⟨t, loc, hCL, hDat⟩ := hAtR ci (wi - 32 * chunk * w) hCi hRemLt
                  refine ⟨t, loc, hCL, fun h1 h2 => ?_⟩
                  have hDivEq : 32 * (offM + chunk) + (wi - 32 * chunk * w) / w = 32 * offM + wi / w := by
                    have hWiGe : 32 * chunk * w ≤ wi := Nat.le_of_not_lt hLt
                    have hAdd : wi - 32 * chunk * w + 32 * chunk * w = wi := Nat.sub_add_cancel hWiGe
                    have hDiv := Nat.add_mul_div_right (wi - 32 * chunk * w) (32 * chunk) hw
                    rw [hAdd] at hDiv
                    omega
                  have hModEq : (wi - 32 * chunk * w) % w = wi % w := by
                    have hWiGe : 32 * chunk * w ≤ wi := Nat.le_of_not_lt hLt
                    have hAdd : wi - 32 * chunk * w + 32 * chunk * w = wi := Nat.sub_add_cancel hWiGe
                    have hMod := Nat.add_mul_mod_self_right (wi - 32 * chunk * w) (32 * chunk) w
                    rw [hAdd] at hMod
                    exact hMod.symm
                  have h2' : flatIndex [1, c, 32 * m, w] [0, ci, 32 * (offM + chunk) + (wi - 32 * chunk * w) / w, (wi - 32 * chunk * w) % w] < shapeProd tv.shape := by
                    rw [hDivEq, hModEq]; exact h2
                  rw [hDat h1 h2']
                  apply congrArg tv.data; apply Fin.ext; dsimp only; rw [hDivEq, hModEq]
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                rw [hPresR v (by omega)]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresF v (by omega)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)
              · intro v hv
                have hvN : nv2 ≤ (v : Nat) := hv
                have hFlLtV : flVid < v := Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) (Nat.le_trans hLe2 hvN)
                rw [hHiR v hvN]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hFlLtV), hHiF v (Nat.le_of_lt hFlLtV)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))

private theorem emitFlattenHWBlock32SmallC_sim
    {baseName : String} {inVid c m w nextVid : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, 32 * m, w])
    (hRsh : evalReshape #[1, c, 1, 32 * m * w] tv = some y) :
    let (nvOut, outVid, nds) := emitFlattenHWBlock32SmallC baseName inVid c m w nextVid
    ∃ envMid : Env CoreQuantScalar,
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, outVid ≤ v → envMid v = envCur v) := by
  dsimp only [emitFlattenHWBlock32SmallC]
  by_cases hFast : c * m ≤ 512
  · simp only [hFast, ↓reduceIte]
    exact emitFlattenHWBlock32Fast_sim hc hm hw hVidLt hCore hTvSh hRsh
  · simp only [hFast, ↓reduceIte]
    let chunkM := max 1 (512 / c)
    have hChMPos : 0 < chunkM := by dsimp only [chunkM]; omega
    have hChunks := emitFlattenHWBlock32ChunkM_sim (baseName := baseName)
      hc hm hw hChMPos hTvSh m 0 nextVid envCur (Nat.zero_le _) (by omega) hVidLt hCore
    cases hEC : emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM m 0 nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk chunkVids chunkNds =>
        rw [hEC] at hChunks
        dsimp only
        obtain ⟨env1, ts, hLe1, _, hNoLutC, hEvC, hLuC, hSumC, hShsC, hNEC, hAtC, hPresC, hHiC⟩ := hChunks
        have hMWPos : 0 < 32 * m * w := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hw
        obtain ⟨yCat, hEvCat, hYCatSh, hYCatAt⟩ :=
          evalConcat_ax3_4d_ext hc (by decide : 0 < 1) hMWPos ts (hNEC hm) (by simpa using hSumC) hShsC
        have hProdY : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
          rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have hYRef : evalReshape #[1, c, 1, 32 * m * w] tv =
            some { shape := [1, c, 1, 32 * m * w], data := fun idx => tv.data ⟨idx.val, hProdY ▸ idx.isLt⟩ } :=
          evalReshape_exact (by simp [hc, hMWPos]) hProdY
        have hYEqCat : yCat = y := by
          rw [Option.some.inj (hRsh.symm.trans hYRef)]
          apply tensorVal_eq_of_4d_ext (c := c) (h := 1) (w := 32 * m * w) hYCatSh rfl
          intro ci hi wi hCi hHi hWi ha hb
          have hHi0 : hi = 0 := by omega
          subst hHi0
          obtain ⟨t, loc, hCL, hDat⟩ := hAtC ci wi hCi (by simpa using hWi)
          have hDivLt : wi / w < 32 * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hWi)
          have hModLt : wi % w < w := Nat.mod_lt wi hw
          have hFlatEq : flatIndex [1, c, 1, 32 * m * w] [0, ci, 0, wi] =
              flatIndex [1, c, 32 * m, w] [0, ci, 32 * 0 + wi / w, wi % w] := by
            simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
            have hDM : wi / w * w + wi % w = wi := by rw [Nat.mul_comm]; exact Nat.div_add_mod wi w
            rw [Nat.mul_assoc 32 m w]; omega
          obtain ⟨hTMem, hLocLtD⟩ := concatLookup_mem_and_lt hCL
          obtain ⟨dt, _, hTSh⟩ := hShsC t hTMem
          have hLocLt : loc < dt := by rw [hTSh] at hLocLtD; exact hLocLtD
          have hLocIn : flatIndex t.shape [0, ci, 0, loc] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt hCi (by decide : 0 < 1) hLocLt
          have hSrcIn : flatIndex [1, c, 32 * m, w] [0, ci, 32 * 0 + wi / w, wi % w] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt hCi (by simpa using hDivLt) hModLt
          rw [hYCatAt ci 0 wi hCi (by decide : 0 < 1) hWi t loc hCL ha hLocIn, hDat hLocIn hSrcIn]
          apply congrArg tv.data; apply Fin.ext; exact hFlatEq.symm
        subst hYEqCat
        have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (outVid := nv1) hLuC hEvCat hYCatSh
        refine ⟨env1, trivial, hLe1, ?_, ?_, hPresC, hHiC⟩
        · intro nd hnd a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with hm | rfl
          · exact hNoLutC nd hm a
          · intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]

private theorem emitFlattenHWBlock32ChunkC_sim
    {baseName : String} {inVid c m w : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w)
    {tv : TensorVal UInt16} (hTvSh : tv.shape = [1, c, 32 * m, w]) :
    ∀ (fuel offC nextVid : Nat) (envCur : Env CoreQuantScalar),
      offC ≤ c → c - offC ≤ fuel → inVid < nextVid →
      envCur inVid = some (liftFp16Tensor tv) →
      let (nvOut, vids, nds) := emitFlattenHWBlock32ChunkC baseName inVid c m w fuel offC nextVid
      ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
        nextVid ≤ nvOut ∧
        (∀ v ∈ vids, nextVid ≤ v ∧ v < nvOut) ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
        lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
        ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - offC ∧
        (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, d, 1, 32 * m * w]) ∧
        (offC < c → ts ≠ []) ∧
        (∀ (ci wi : Nat), ci < c - offC → wi < 32 * m * w →
          ∃ t loc, concatLookup 1 ts ci = some (t, loc) ∧
            ∀ (h1 : flatIndex t.shape [0, loc, 0, wi] < shapeProd t.shape)
              (h2 : flatIndex [1, c, 32 * m, w] [0, offC + ci, wi / w, wi % w] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, loc, 0, wi], h1⟩ =
                tv.data ⟨flatIndex [1, c, 32 * m, w] [0, offC + ci, wi / w, wi % w], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro offC nextVid envCur hOffLe hFuel _ _
    have hEq : c - offC = 0 := by omega
    dsimp only [emitFlattenHWBlock32ChunkC]
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, by simp [hEq], (fun _ h => by cases h), (fun hLt => by omega),
      (fun ci _ hCi _ => by omega), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    intro offC nextVid envCur hOffLe hFuel hVidLt hCore
    dsimp only [emitFlattenHWBlock32ChunkC]
    by_cases hDone : offC ≥ c
    · simp only [hDone, ↓reduceIte]
      have hEq : c - offC = 0 := by omega
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, by simp [hEq], (fun _ h => by cases h), (fun hLt => by omega),
        (fun ci _ hCi _ => by omega), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · simp only [hDone, ↓reduceIte]
      let chunk := min 512 (c - offC)
      have hChPos : 0 < chunk := by dsimp only [chunk]; omega
      have hChLe : offC + chunk ≤ c := by dsimp only [chunk]; omega
      have h32mPos : 0 < 32 * m := Nat.mul_pos (by decide : 0 < 32) hm
      have hMWPos : 0 < 32 * m * w := Nat.mul_pos h32mPos hw
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax1_4d_ext (off := offC) (chunk := chunk) hc h32mPos hw hChPos hChLe tv hTvSh
      have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_csl_{offC}")
        (inVid := inVid) (outVid := nextVid) hCore hEvSl hSlSh
      have hProdFl : shapeProd [1, chunk, 1, 32 * m * w] = shapeProd tSl.shape := by
        rw [hSlSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let tFl : TensorVal UInt16 := {
        shape := [1, chunk, 1, 32 * m * w]
        data := fun idx => tSl.data ⟨idx.val, hProdFl ▸ idx.isLt⟩
      }
      have hEvFlRsh : evalReshape #[1, chunk, 1, 32 * m * w] tSl = some tFl :=
        evalReshape_exact (by simp [hChPos, hMWPos]) hProdFl
      have hFlSim := emitFlattenHWBlock32SmallC_sim (baseName := s!"{baseName}_cf_{offC}")
        hChPos hm hw (Nat.lt_succ_self _) (Env.set_eq envCur nextVid _) hSlSh hEvFlRsh
      cases hEF : emitFlattenHWBlock32SmallC s!"{baseName}_cf_{offC}" nextVid chunk m w (nextVid + 1) with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk flVid flNds =>
          rw [hEF] at hFlSim
          obtain ⟨envM1, hNv1, hLe1, hNoLutF, hEvF, hPresF, hHiF⟩ := hFlSim
          let env1 := Env.set envM1 flVid (liftFp16Tensor tFl)
          have hCore1 : env1 inVid = some (liftFp16Tensor tv) := by
            dsimp only [env1]
            rw [Env.set_ne _ _ _ inVid (Nat.ne_of_lt (by omega)), hPresF inVid (by omega)]
            exact (Env.set_ne _ _ _ inVid (Nat.ne_of_lt hVidLt)).trans hCore
          have hIH := ih (offC + chunk) nv1 env1 hChLe (by omega) (by omega) hCore1
          cases hRec : emitFlattenHWBlock32ChunkC baseName inVid c m w f (offC + chunk) nv1 with
          | mk nv2 pair2 =>
            cases pair2 with
            | mk vidsR ndsR =>
              rw [hRec] at hIH
              dsimp only
              obtain ⟨envOut, tsR, hLe2, hVidsR, hNoLutR, hEvR, hLuR, hSumR, hShsR, _, hAtR, hPresR, hHiR⟩ := hIH
              refine ⟨envOut, tFl :: tsR, by omega, ?_, ?_, ?_, ?_, ?_, ?_, (by simp), ?_, ?_, ?_⟩
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hMem
                · exact ⟨by omega, Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hLe2⟩
                · exact ⟨by have h := (hVidsR v hMem).1; omega, (hVidsR v hMem).2⟩
              · intro nd hnd a
                simp only [List.cons_append, List.mem_cons, List.mem_append] at hnd
                rcases hnd with rfl | hm | hm
                · intro h; cases h
                · exact hNoLutF nd hm a
                · exact hNoLutR nd hm a
              · simp only [List.cons_append]
                dsimp only [evalNodes]; rw [hSlNd]; dsimp only
                rw [evalNodes_append, hEvF]; simp only [Option.bind_some]; exact hEvR
              · simp only [lookupAll, List.map_cons]
                have hSelf : envOut flVid = some (liftFp16Tensor tFl) :=
                  (hPresR flVid (by omega)).trans (Env.set_eq _ _ _)
                rw [hSelf, hLuR]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_init_ext, hSumR]
                have hGet1 : tFl.shape.getD 1 0 = chunk := rfl
                rw [hGet1]; omega
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | hm
                · exact ⟨chunk, hChPos, rfl⟩
                · exact hShsR t hm
              · intro ci wi hCi hWi
                unfold concatLookup
                have hGet1 : tFl.shape.getD 1 0 = chunk := rfl
                rw [hGet1]
                by_cases hLt : ci < chunk
                · simp only [hLt, ↓reduceIte]
                  refine ⟨tFl, ci, rfl, fun h1 h2 => ?_⟩
                  have hDivLt : wi / w < 32 * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hWi)
                  have hModLt : wi % w < w := Nat.mod_lt wi hw
                  have hFlatEq : flatIndex tFl.shape [0, ci, 0, wi] = flatIndex [1, chunk, 32 * m, w] [0, ci, wi / w, wi % w] := by
                    dsimp only [tFl]
                    simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                    have hDM : wi / w * w + wi % w = wi := by rw [Nat.mul_comm]; exact Nat.div_add_mod wi w
                    rw [Nat.mul_assoc 32 m w]; omega
                  have hS1 : flatIndex [1, chunk, 32 * m, w] [0, ci, wi / w, wi % w] < shapeProd tSl.shape := by
                    rw [hSlSh]; exact flatIndex_4d_lt hLt hDivLt hModLt
                  dsimp only [tFl]
                  have hFinEq : (⟨flatIndex [1, chunk, 1, 32 * m * w] [0, ci, 0, wi], hProdFl ▸ h1⟩ : Fin (shapeProd tSl.shape)) =
                      ⟨flatIndex [1, chunk, 32 * m, w] [0, ci, wi / w, wi % w], hS1⟩ :=
                    Fin.ext hFlatEq
                  rw [hFinEq]
                  exact hSlAt ci (wi / w) (wi % w) hLt hDivLt hModLt hS1 h2
                · simp only [hLt, ↓reduceIte]
                  obtain ⟨t, loc, hCL, hDat⟩ := hAtR (ci - chunk) wi (by omega) hWi
                  refine ⟨t, loc, hCL, fun h1 h2 => ?_⟩
                  have hCEq : offC + chunk + (ci - chunk) = offC + ci := by omega
                  have h2' : flatIndex [1, c, 32 * m, w] [0, offC + chunk + (ci - chunk), wi / w, wi % w] < shapeProd tv.shape := by
                    rw [hCEq]; exact h2
                  rw [hDat h1 h2']
                  apply congrArg tv.data; apply Fin.ext; dsimp only; rw [hCEq]
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                rw [hPresR v (by omega)]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresF v (by omega)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)
              · intro v hv
                have hvN : nv2 ≤ (v : Nat) := hv
                have hFlLtV : flVid < v := Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) (Nat.le_trans hLe2 hvN)
                rw [hHiR v hvN]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hFlLtV), hHiF v (Nat.le_of_lt hFlLtV)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))

private theorem emitFlattenHWBlock32_sim
    {baseName : String} {inVid c m w nextVid : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, 32 * m, w])
    (hRsh : evalReshape #[1, c, 1, 32 * m * w] tv = some y) :
    let (nvOut, outVid, nds) := emitFlattenHWBlock32 baseName inVid c m w nextVid
    ∃ envMid : Env CoreQuantScalar,
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, outVid ≤ v → envMid v = envCur v) := by
  dsimp only [emitFlattenHWBlock32]
  by_cases hSmall : c ≤ 512
  · simp only [hSmall, ↓reduceIte]
    exact emitFlattenHWBlock32SmallC_sim hc hm hw hVidLt hCore hTvSh hRsh
  · simp only [hSmall, ↓reduceIte]
    have hChunks := emitFlattenHWBlock32ChunkC_sim (baseName := baseName)
      hc hm hw hTvSh c 0 nextVid envCur (Nat.zero_le _) (by omega) hVidLt hCore
    cases hEC : emitFlattenHWBlock32ChunkC baseName inVid c m w c 0 nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk chunkVids chunkNds =>
        rw [hEC] at hChunks
        dsimp only
        obtain ⟨env1, ts, hLe1, _, hNoLutC, hEvC, hLuC, hSumC, hShsC, hNEC, hAtC, hPresC, hHiC⟩ := hChunks
        have hMWPos : 0 < 32 * m * w := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hw
        obtain ⟨yCat, hEvCat, hYCatSh, hYCatAt⟩ :=
          evalConcat_ax1_4d_ext hc (by decide : 0 < 1) hMWPos ts (hNEC hc) (by simpa using hSumC) hShsC
        have hProdY : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
          rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have hYRef : evalReshape #[1, c, 1, 32 * m * w] tv =
            some { shape := [1, c, 1, 32 * m * w], data := fun idx => tv.data ⟨idx.val, hProdY ▸ idx.isLt⟩ } :=
          evalReshape_exact (by simp [hc, hMWPos]) hProdY
        have hYEqCat : yCat = y := by
          rw [Option.some.inj (hRsh.symm.trans hYRef)]
          apply tensorVal_eq_of_4d_ext (c := c) (h := 1) (w := 32 * m * w) hYCatSh rfl
          intro ci hi wi hCi hHi hWi ha hb
          have hHi0 : hi = 0 := by omega
          subst hHi0
          obtain ⟨t, loc, hCL, hDat⟩ := hAtC ci wi (by simpa using hCi) hWi
          have hDivLt : wi / w < 32 * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hWi)
          have hModLt : wi % w < w := Nat.mod_lt wi hw
          have hFlatEq : flatIndex [1, c, 1, 32 * m * w] [0, ci, 0, wi] =
              flatIndex [1, c, 32 * m, w] [0, 0 + ci, wi / w, wi % w] := by
            simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
            have hDM : wi / w * w + wi % w = wi := by rw [Nat.mul_comm]; exact Nat.div_add_mod wi w
            rw [Nat.mul_assoc 32 m w]; omega
          obtain ⟨hTMem, hLocLtD⟩ := concatLookup_mem_and_lt hCL
          obtain ⟨dt, _, hTSh⟩ := hShsC t hTMem
          have hLocLt : loc < dt := by rw [hTSh] at hLocLtD; exact hLocLtD
          have hLocIn : flatIndex t.shape [0, loc, 0, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt hLocLt (by decide : 0 < 1) hWi
          have hSrcIn : flatIndex [1, c, 32 * m, w] [0, 0 + ci, wi / w, wi % w] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt (by simpa using hCi) hDivLt hModLt
          rw [hYCatAt ci 0 wi hCi (by decide : 0 < 1) hWi t loc hCL ha hLocIn, hDat hLocIn hSrcIn]
          apply congrArg tv.data; apply Fin.ext; exact hFlatEq.symm
        subst hYEqCat
        have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (outVid := nv1) hLuC hEvCat hYCatSh
        refine ⟨env1, trivial, hLe1, ?_, ?_, hPresC, hHiC⟩
        · intro nd hnd a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with hm | rfl
          · exact hNoLutC nd hm a
          · intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]

/-- 0-ULP simulation of `emitFlattenHWCasW` (C-as-W contiguous flatten `[1, c, h, w] → outCoreSh`). -/
private theorem emitFlattenHWCasW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHWCasW baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOutSh : outCoreSh = [1, c, h * w] ∨ outCoreSh = [1, c, 1, h * w])
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hRsh : evalReshape outCoreSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hHwPos : 0 < h * w := Nat.mul_pos hh hw
  unfold emitFlattenHWCasW at hEmit
  dsimp only at hEmit
  obtain ⟨t1, hTr1, hT1Sh, hT1At⟩ := evalTranspose_0231_4d_ext hc hh hw tv hTvSh
  cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c h w h w #[0, 2, 3, 1] nextVid with
  | mk nvA pairA =>
    cases pairA with
    | mk vTr1 tr1Nds =>
      rw [hE1] at hEmit
      obtain ⟨envM1, hNvA, hLeA, hNoLut1, hEv1, hPres1, hHi1⟩ :=
        emitChunkedTransposeC4D_sim hE1 hc hh hw (Or.inr ⟨rfl, rfl, rfl⟩) hVidLt hCore hTvSh hTr1
      let env1 := Env.set envM1 vTr1 (liftFp16Tensor t1)
      have hProdF : shapeProd [1, h * w, 1, c] = shapeProd t1.shape := by
        rw [hT1Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let tF : TensorVal UInt16 := {
        shape := [1, h * w, 1, c]
        data := fun idx => t1.data ⟨idx.val, hProdF ▸ idx.isLt⟩
      }
      have hEvF : evalReshape #[1, h * w, 1, c] t1 = some tF :=
        evalReshape_exact (by simp [hHwPos, hc]) hProdF
      have hRFNd := evalNode_reshape_step (nodeName := s!"{baseName}_cwf")
        (inVid := vTr1) (outVid := nvA) (Env.set_eq envM1 vTr1 _) hEvF rfl
      let envF := Env.set env1 nvA (liftFp16Tensor tF)
      obtain ⟨t4, hTr2, hT4Sh, hT4At⟩ := evalTranspose_0321_4d_ext hHwPos (by decide : 0 < 1) hc tF rfl
      have hProd4 : shapeProd [1, c, 1, h * w] = shapeProd tv.shape := by
        rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      let y4 : TensorVal UInt16 := {
        shape := [1, c, 1, h * w]
        data := fun idx => tv.data ⟨idx.val, hProd4 ▸ idx.isLt⟩
      }
      have hT4Eq : t4 = y4 := by
        apply tensorVal_eq_of_4d_ext hT4Sh rfl
        intro ci zi ow hCi hZi hOw h1 h2
        have hZi0 : zi = 0 := by omega
        subst hZi0
        have hHi : ow / w < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hWi : ow % w < w := Nat.mod_lt ow hw
        have hIdxF : flatIndex [1, h * w, 1, c] [0, ow, 0, ci] < shapeProd tF.shape :=
          flatIndex_4d_lt hOw (by decide : 0 < 1) hCi
        have hIdx1 : flatIndex [1, h, w, c] [0, ow / w, ow % w, ci] < shapeProd t1.shape := by
          rw [hT1Sh]; exact flatIndex_4d_lt hHi hWi hCi
        have hIdxTv : flatIndex [1, c, h, w] [0, ci, ow / w, ow % w] < shapeProd tv.shape := by
          rw [hTvSh]; exact flatIndex_4d_lt hCi hHi hWi
        rw [hT4At ci 0 ow hCi (by decide : 0 < 1) hOw h1 hIdxF]
        have hFEq : flatIndex [1, h * w, 1, c] [0, ow, 0, ci] =
            flatIndex [1, h, w, c] [0, ow / w, ow % w, ci] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ow / w * w + ow % w = ow := by
            have := Nat.div_add_mod ow w; rw [Nat.mul_comm] at this; exact this
          rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hDM]
        have hTvEq : flatIndex [1, c, h, w] [0, ci, ow / w, ow % w] =
            flatIndex [1, c, 1, h * w] [0, ci, 0, ow] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ow / w * w + ow % w = ow := by
            have := Nat.div_add_mod ow w; rw [Nat.mul_comm] at this; exact this
          omega
        dsimp only [tF, y4]
        have hFin1 : (⟨flatIndex [1, h * w, 1, c] [0, ow, 0, ci], hProdF ▸ hIdxF⟩ : Fin (shapeProd t1.shape)) =
            ⟨flatIndex [1, h, w, c] [0, ow / w, ow % w, ci], hIdx1⟩ := Fin.ext hFEq
        rw [hFin1, hT1At (ow / w) (ow % w) ci hHi hWi hCi hIdx1 hIdxTv]
        congr 1; exact Fin.ext hTvEq
      subst hT4Eq
      cases hE2 : emitChunkedTransposeC4D (if outCoreSh.length == 4 then baseName else s!"{baseName}_cw2")
          nvA (h * w) 1 c c 1 #[0, 3, 2, 1] (nvA + 1) with
      | mk nvB pairB =>
        cases pairB with
        | mk v4d tr2Nds =>
          rw [hE2] at hEmit
          obtain ⟨envM2, hNvB, hLeB, hNoLut2, hEv2, hPres2, hHi2⟩ :=
            emitChunkedTransposeC4D_sim hE2 hHwPos (by decide : 0 < 1) hc (Or.inl ⟨rfl, rfl, rfl⟩)
              (Nat.lt_succ_self nvA) (Env.set_eq env1 nvA _) rfl hTr2
          rcases hOutSh with rfl | rfl
          · simp only [List.length_cons, List.length_nil, show (3 == 4) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEmit
            rcases hEmit with ⟨rfl, rfl, rfl⟩
            have hProd3 : shapeProd [1, c, h * w] = shapeProd y4.shape := by
              dsimp only [y4]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            let y3 : TensorVal UInt16 := {
              shape := [1, c, h * w]
              data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩
            }
            have hEv3 : evalReshape #[1, c, h * w] y4 = some y3 :=
              evalReshape_exact (by simp [hc, hHwPos]) hProd3
            have hProdY : shapeProd [1, c, h * w] = shapeProd tv.shape := by
              rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have hYEq3 : y = y3 :=
              Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProdY))
            subst hYEq3
            let env2 := Env.set envM2 v4d (liftFp16Tensor y4)
            have hR3Nd := evalNode_reshape_step (nodeName := baseName)
              (inVid := v4d) (outVid := nvB) (Env.set_eq envM2 v4d _) hEv3 rfl
            refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
            · intro nd hnd a
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with ((hm | rfl) | hm) | rfl
              · exact hNoLut1 nd hm a
              · intro h; cases h
              · exact hNoLut2 nd hm a
              · intro h; cases h
            · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
              simp only [Option.bind_some, evalNodes]; rw [hRFNd]; simp only [Option.bind_some]
              rw [hEv2]; simp only [Option.bind_some]; rw [hR3Nd]
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              dsimp only [env2]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres2 v (by omega)]
              dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPres1 v hvN
            · intro v hv
              have hvN : nvB ≤ (v : Nat) := hv
              have hV4dLtV : v4d < v := Nat.lt_of_lt_of_le (hNvB ▸ Nat.lt_succ_self _) hvN
              dsimp only [env2]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hV4dLtV), hHi2 v (Nat.le_of_lt hV4dLtV)]
              dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHi1 v (by omega)
          · simp only [List.length_cons, List.length_nil, show (4 == 4) = true from rfl,
              ↓reduceIte, Prod.mk.injEq] at hEmit
            rcases hEmit with ⟨rfl, rfl, rfl⟩
            have hYEq4 : y = y4 :=
              Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProd4))
            subst hYEq4
            refine ⟨envM2, hNvB, by omega, ?_, ?_, ?_, ?_⟩
            · intro nd hnd a
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with (hm | rfl) | hm
              · exact hNoLut1 nd hm a
              · intro h; cases h
              · exact hNoLut2 nd hm a
            · rw [evalNodes_append, evalNodes_append, hEv1]
              simp only [Option.bind_some, evalNodes]; rw [hRFNd]; simp only [Option.bind_some]
              exact hEv2
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              rw [hPres2 v (by omega)]; dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPres1 v hvN
            · intro v hv
              have hvN : v4d ≤ (v : Nat) := hv
              rw [hHi2 v hvN]; dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHi1 v (by omega)

/-- 0-ULP simulation of `emitFlattenHWScalable`, matching `emitFlattenHW_sim` across all four
    branches (aligned/single-row direct reshape, C-as-W contiguous flatten, constant-32 blocked
    flatten, and general flatten). -/
theorem emitFlattenHWScalable_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHWScalable baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOutSh : outCoreSh = [1, c, h * w] ∨ outCoreSh = [1, c, 1, h * w])
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hRsh : evalReshape outCoreSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hHwPos : 0 < h * w := Nat.mul_pos hh hw
  have hYSh : y.shape = outCoreSh := by
    have hPos : outCoreSh.all (· > 0) = true := by
      rcases hOutSh with rfl | rfl <;> simp [hc, hHwPos]
    have hProd : shapeProd outCoreSh = shapeProd tv.shape := by
      rcases hOutSh with rfl | rfl <;> (rw [hTvSh]; simp [shapeProd])
    have hRef := evalReshape_exact hPos hProd
    rw [Option.some.inj (hRsh.symm.trans hRef)]
  unfold emitFlattenHWScalable at hEmit
  by_cases hDir : (h == 1 || w % 32 == 0) = true
  · simp only [hDir, ↓reduceIte, Prod.mk.injEq] at hEmit
    rcases hEmit with ⟨rfl, rfl, rfl⟩
    have hNd := evalNode_reshape_step (nodeName := baseName) (inVid := inVid) (outVid := nextVid) hCore hRsh hYSh
    exact ⟨envCore, rfl, Nat.le_refl _, (fun nd hnd a => by simp at hnd; subst hnd; intro h; cases h),
      by dsimp only [evalNodes]; rw [hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [Bool.eq_false_iff.mpr hDir, Bool.false_eq_true, ↓reduceIte] at hEmit
    by_cases hCasW : (c % 32 == 0 && decide (c <= 512) && decide (h * w <= 32000)) = true
    · simp only [hCasW, ↓reduceIte] at hEmit
      exact emitFlattenHWCasW_sim hEmit hc hh hw hOutSh hVidLt hCore hTvSh hRsh
    · simp only [Bool.eq_false_iff.mpr hCasW, Bool.false_eq_true, ↓reduceIte] at hEmit
      by_cases hBlk : (decide (h > 32) && h % 32 == 0) = true
      · simp only [hBlk, ↓reduceIte] at hEmit
        have hH32 : h > 32 ∧ h % 32 = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBlk; exact hBlk
        let m := h / 32
        have hmPos : 0 < m := by dsimp only [m]; omega
        have hEq32m : 32 * m = h := by dsimp only [m]; omega
        have hTvSh32 : tv.shape = [1, c, 32 * m, w] := by rw [hTvSh, hEq32m]
        have hProd4 : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
          rw [hTvSh32]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        let y4 : TensorVal UInt16 := {
          shape := [1, c, 1, 32 * m * w]
          data := fun idx => tv.data ⟨idx.val, hProd4 ▸ idx.isLt⟩
        }
        have hEv4 : evalReshape #[1, c, 1, 32 * m * w] tv = some y4 :=
          evalReshape_exact (by simp [hc, hEq32m, hHwPos]) hProd4
        have hBlkSim := emitFlattenHWBlock32_sim
          (baseName := if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
          hc hmPos hw hVidLt hCore hTvSh32 hEv4
        cases hEB : emitFlattenHWBlock32 (if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
            inVid c m w nextVid with
        | mk nvB pairB =>
          cases pairB with
          | mk v4d flNds =>
            rw [hEB] at hEmit hBlkSim
            obtain ⟨envM1, hNvB, hLeB, hNoLutB, hEvB, hPresB, hHiB⟩ := hBlkSim
            rcases hOutSh with rfl | rfl
            · simp only [List.length_cons, List.length_nil, show (3 == 4) = false from rfl,
                Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEmit
              rcases hEmit with ⟨rfl, rfl, rfl⟩
              have hProd3 : shapeProd [1, c, h * w] = shapeProd y4.shape := by
                dsimp only [y4]; rw [hEq32m]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              let y3 : TensorVal UInt16 := {
                shape := [1, c, h * w]
                data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩
              }
              have hEv3 : evalReshape #[1, c, h * w] y4 = some y3 :=
                evalReshape_exact (by simp [hc, hHwPos]) hProd3
              have hProdY : shapeProd [1, c, h * w] = shapeProd tv.shape := by
                rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have hYEq3 : y = y3 :=
                Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProdY))
              subst hYEq3
              let env1 := Env.set envM1 v4d (liftFp16Tensor y4)
              have hR3Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := v4d) (outVid := nvB) (Env.set_eq envM1 v4d _) hEv3 rfl
              refine ⟨env1, rfl, by omega, ?_, ?_, ?_, ?_⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
                rcases hnd with hm | rfl
                · exact hNoLutB nd hm a
                · intro h; cases h
              · rw [evalNodes_append, hEvB]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hR3Nd]
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresB v hvN
              · intro v hv
                have hvN : nvB ≤ (v : Nat) := hv
                have hV4dLtV : v4d < v := Nat.lt_of_lt_of_le (hNvB ▸ Nat.lt_succ_self _) hvN
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hV4dLtV)]; exact hHiB v (Nat.le_of_lt hV4dLtV)
            · simp only [List.length_cons, List.length_nil, show (4 == 4) = true from rfl,
                ↓reduceIte, Prod.mk.injEq] at hEmit
              rcases hEmit with ⟨rfl, rfl, rfl⟩
              have hYEq4 : y = y4 := by
                have hEv4' : evalReshape #[1, c, 1, h * w] tv = some y4 := by rw [← hEq32m]; exact hEv4
                exact Option.some.inj (hRsh.symm.trans hEv4')
              subst hYEq4
              exact ⟨envM1, hNvB, hLeB, hNoLutB, hEvB, hPresB, hHiB⟩
      · simp only [Bool.eq_false_iff.mpr hBlk, Bool.false_eq_true, ↓reduceIte] at hEmit
        exact emitFlattenHW_sim hEmit hc hh hw hOutSh hVidLt hCore hTvSh hRsh

end Vane.Proofs.E2E
