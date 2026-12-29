module

import Vane.Proofs.E2E.SimHelpers
public import Vane.Proofs.E2E.OnnxCoreSem

public section

/-!
# Extended ONNX Resize — Reshape / Slice Step Helpers (`Vane.Proofs.E2E.SimDenseResize.StepHelpers`)

Shared `evalNode` step helpers for `Reshape` and `Slice` (including prefix `Slice` existence lemmas) used by the resize emission simulations. Split from `Vane.Proofs.E2E.SimDenseResize`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- Reshape / Slice Step Helpers (moved from the shared CoreOp step section)
-- ============================================================================

theorem sliceAxisDim_zero_one {d : Nat} (hd : 0 < d) : sliceAxisDim 0 d 1 = d := by
  unfold sliceAxisDim
  have hF : (1 == 0 || decide (d ≤ 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
  simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega

theorem evalSlice_prefix4D_exists
    {c h w oh ow : Nat} (hc : 0 < c) (hoh : 0 < oh) (how : 0 < ow)
    (hLeH : oh ≤ h) (hLeW : ow ≤ w)
    {x : TensorVal UInt16} (hSh : x.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, 0, 0, 0] #[1, c, oh, ow] #[1, 1, 1, 1] x = some y ∧
      y.shape = [1, c, oh, ow] ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProdPos : 0 < shapeProd x.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos (by omega) (by omega))
  have hValid : (List.range 4).all (fun i =>
      let b := (#[0, 0, 0, 0] : Array Nat).getD i 0
      let e := (#[1, c, oh, ow] : Array Nat).getD i 0
      let s := (#[1, 1, 1, 1] : Array Nat).getD i 0
      let d := x.shape.getD i 0
      s > 0 && b < e && e ≤ d) = true := by
    rw [hSh]; simp [List.range_succ, hc, hoh, how, hLeH, hLeW]
  have hOutSh : (List.range 4).map (fun i =>
      sliceAxisDim ((#[0, 0, 0, 0] : Array Nat).getD i 0) ((#[1, c, oh, ow] : Array Nat).getD i 0)
        ((#[1, 1, 1, 1] : Array Nat).getD i 0)) = [1, c, oh, ow] := by
    simp [List.range_succ, sliceAxisDim_zero_one (by decide : 0 < 1),
      sliceAxisDim_zero_one hc, sliceAxisDim_zero_one hoh, sliceAxisDim_zero_one how]
  have hLen : x.shape.length = 4 := by rw [hSh]; rfl
  have hV : validSliceParams x.shape #[0, 0, 0, 0] #[1, c, oh, ow] #[1, 1, 1, 1] = true := by
    unfold validSliceParams; rw [hLen]
    simpa [show (#[0, 0, 0, 0] : Array Nat).size = 4 from rfl,
      show (#[1, c, oh, ow] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl] using hValid
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp; omega
  unfold evalSlice
  simp only [hV, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, ?_, fun hNN idx => by dsimp only; split <;> exact hNN _⟩
  unfold sliceShape; rw [hLen]; exact hOutSh

theorem evalSlice_prefix3D_exists
    {c w ow : Nat} (hc : 0 < c) (how : 0 < ow) (hLeW : ow ≤ w)
    {x : TensorVal UInt16} (hSh : x.shape = [1, c, w]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, 0, 0] #[1, c, ow] #[1, 1, 1] x = some y ∧
      y.shape = [1, c, ow] ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProdPos : 0 < shapeProd x.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (by omega)
  have hValid : (List.range 3).all (fun i =>
      let b := (#[0, 0, 0] : Array Nat).getD i 0
      let e := (#[1, c, ow] : Array Nat).getD i 0
      let s := (#[1, 1, 1] : Array Nat).getD i 0
      let d := x.shape.getD i 0
      s > 0 && b < e && e ≤ d) = true := by
    rw [hSh]; simp [List.range_succ, hc, how, hLeW]
  have hOutSh : (List.range 3).map (fun i =>
      sliceAxisDim ((#[0, 0, 0] : Array Nat).getD i 0) ((#[1, c, ow] : Array Nat).getD i 0)
        ((#[1, 1, 1] : Array Nat).getD i 0)) = [1, c, ow] := by
    simp [List.range_succ, sliceAxisDim_zero_one (by decide : 0 < 1),
      sliceAxisDim_zero_one hc, sliceAxisDim_zero_one how]
  have hLen : x.shape.length = 3 := by rw [hSh]; rfl
  have hV : validSliceParams x.shape #[0, 0, 0] #[1, c, ow] #[1, 1, 1] = true := by
    unfold validSliceParams; rw [hLen]
    simpa [show (#[0, 0, 0] : Array Nat).size = 3 from rfl,
      show (#[1, c, ow] : Array Nat).size = 3 from rfl,
      show (#[1, 1, 1] : Array Nat).size = 3 from rfl] using hValid
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp; omega
  unfold evalSlice
  simp only [hV, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, ?_, fun hNN idx => by dsimp only; split <;> exact hNN _⟩
  unfold sliceShape; rw [hLen]; exact hOutSh

theorem evalNode_slice_step
    {nodeName : String} {beg en stp : Array Nat} {inVid outVid : Nat} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {x y : TensorVal UInt16}
    (hX : envCur inVid = some (liftFp16Tensor x))
    (hEv : evalSlice beg en stp x = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .slice beg en stp, inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hX])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalSlice_liftFp16Tensor _ _ _ _ _ hEv])
    (by simpa using hYSh)

theorem evalNode_reshape_step
    {nodeName : String} {inVid outVid : Nat} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {x y : TensorVal UInt16}
    (hX : envCur inVid = some (liftFp16Tensor x))
    (hEv : evalReshape outSh.toArray x = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .reshape outSh.toArray, inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hX])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEv])
    (by simpa using hYSh)

end Vane.Proofs.E2E
