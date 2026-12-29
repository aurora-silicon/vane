module

import all Vane.Frontend.Lower

import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel

public section

/-!
# Extended ONNX Resize — Core Resize Helpers (`Vane.Proofs.E2E.SimDenseResize.ResizeCore`)

Core resize helpers: scale-exponent lifting, nearest-neighbour tensor evaluation, and 4D concat/slice/transpose emission lemmas. Split from `Vane.Proofs.E2E.SimDenseResize`.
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
-- 2. `lowerResize_sim`
-- ============================================================================

theorem resolveOnnxResizeScaleExps_lift
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {is3D : Bool} {c h w : Nat} {scalesName? sizesName? : Option String} {ky kx : Nat}
    (hRel : LowerStateRel st evalSt envCore)
    (hRes : resolveOnnxResizeScaleExps
      (st.toEvalState (match scalesName? with
        | some sName => match lookupStaticFp16TensorVal? st sName with
          | some tv => [(sName, tv)]
          | none => []
        | none => [])) is3D c h w scalesName? sizesName? = .ok (ky, kx)) :
    resolveOnnxResizeScaleExps evalSt is3D c h w scalesName? sizesName? = .ok (ky, kx) := by
  unfold resolveOnnxResizeScaleExps at hRes ⊢
  cases scalesName? with
  | none =>
    cases sizesName? with
    | none => exact hRes
    | some szName =>
      dsimp only [LowerState.toEvalState] at hRes
      rw [hRel.int64InitsEq] at hRes; exact hRes
  | some sName =>
    cases sizesName? with
    | some _ => exact hRes
    | none =>
      dsimp only [LowerState.toEvalState] at hRes
      rw [hRel.f32InitsEq] at hRes
      cases hF32 : onnxF32EnvLookup evalSt.f32Inits sName with
      | some fSpec => simpa [hF32] using hRes
      | none =>
        simp only [hF32] at hRes ⊢
        cases hStat : lookupStaticFp16TensorVal? st sName with
        | none => simp [hStat, onnxValEnvLookup] at hRes
        | some tv =>
          have hEvalLu := hRel.lookupStaticFp16TensorVal_eq hStat
          simp only [hStat, onnxValEnvLookup, beq_self_eq_true, ↓reduceIte] at hRes
          simpa [hEvalLu] using hRes

theorem tensorVal_eq_of_shape_data {a b : TensorVal UInt16}
    (hSh : a.shape = b.shape)
    (hData : ∀ i (ha : i < shapeProd a.shape) (hb : i < shapeProd b.shape),
      a.data ⟨i, ha⟩ = b.data ⟨i, hb⟩) : a = b := by
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  dsimp only at hSh hData
  subst hSh
  congr 1; funext ⟨i, hi⟩
  exact hData i hi hi

theorem evalResizeNearestTensor_nonNaN {is3D : Bool} {c h w sy sx : Nat}
    {x : TensorVal UInt16} (hNN : ∀ i, isF16NaN (x.data i) = false) :
    ∀ i, isF16NaN ((evalResizeNearestTensor is3D c h w sy sx x).data i) = false := by
  intro i
  cases is3D <;> (
    dsimp only [evalResizeNearestTensor]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hNN _
    · decide)

theorem evalResizeNearestTensor_4d_at {c h w sy sx : Nat}
    (_hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hsy : 0 < sy) (hsx : 0 < sx)
    (x : TensorVal UInt16) (_hXSh : x.shape = [1, c, h, w])
    {ci oy ox : Nat} (_hCi : ci < c) (hOy : oy < h * sy) (hOx : ox < w * sx)
    (h1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] <
      shapeProd (evalResizeNearestTensor false c h w sy sx x).shape)
    (h2 : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd x.shape) :
    (evalResizeNearestTensor false c h w sy sx x).data
      ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], h1⟩ =
    x.data ⟨flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx], h2⟩ := by
  have hOutH : 0 < h * sy := Nat.mul_pos hh hsy
  have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
  have hFl := flatIndex_4d_eq' c (h * sy) (w * sx) ci oy ox
  have hIdx : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] =
      (ci * (h * sy) + oy) * (w * sx) + ox := by
    rw [hFl, Nat.add_mul, Nat.mul_assoc ci (h * sy) (w * sx)]
  have hModW : ((ci * (h * sy) + oy) * (w * sx) + ox) % (w * sx) = ox := by
    rw [Nat.mul_comm (ci * (h * sy) + oy) (w * sx), Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
  have hDivW : ((ci * (h * sy) + oy) * (w * sx) + ox) / (w * sx) = ci * (h * sy) + oy := by
    rw [Nat.mul_comm (ci * (h * sy) + oy) (w * sx), Nat.mul_add_div hOutW,
      Nat.div_eq_of_lt hOx, Nat.add_zero]
  have hModH : (ci * (h * sy) + oy) % (h * sy) = oy := by
    rw [Nat.mul_comm ci (h * sy), Nat.mul_add_mod, Nat.mod_eq_of_lt hOy]
  have hDivH : (ci * (h * sy) + oy) / (h * sy) = ci := by
    rw [Nat.mul_comm ci (h * sy), Nat.mul_add_div hOutH, Nat.div_eq_of_lt hOy, Nat.add_zero]
  have hInEq : (ci * h + oy / sy) * w + ox / sx = flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] := by
    rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
  dsimp only [evalResizeNearestTensor]
  simp only [hIdx, hModW, hDivW, hModH, hDivH, Bool.false_eq_true, ↓reduceIte, hInEq, h2, ↓reduceDIte]

theorem evalResizeNearestTensor_3d_at {c w sx : Nat}
    (_hc : 0 < c) (hw : 0 < w) (hsx : 0 < sx)
    (x : TensorVal UInt16) (_hXSh : x.shape = [1, c, w])
    {ci ox : Nat} (_hCi : ci < c) (hOx : ox < w * sx)
    (h1 : ci * (w * sx) + ox < shapeProd (evalResizeNearestTensor true c 1 w 1 sx x).shape)
    (h2 : ci * w + ox / sx < shapeProd x.shape) :
    (evalResizeNearestTensor true c 1 w 1 sx x).data ⟨ci * (w * sx) + ox, h1⟩ =
    x.data ⟨ci * w + ox / sx, h2⟩ := by
  have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
  have hModW : (ci * (w * sx) + ox) % (w * sx) = ox := by
    rw [Nat.mul_comm ci (w * sx), Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
  have hDivW : (ci * (w * sx) + ox) / (w * sx) = ci := by
    rw [Nat.mul_comm ci (w * sx), Nat.mul_add_div hOutW, Nat.div_eq_of_lt hOx, Nat.add_zero]
  dsimp only [evalResizeNearestTensor]
  simp only [hModW, hDivW, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.add_zero, h2, ↓reduceDIte]

private theorem concatLookup_replicate_unit_rsz (ax : Nat) (t : TensorVal UInt16)
    (hDim1 : t.shape.getD ax 0 = 1) :
    ∀ (n coord : Nat), coord < n →
      concatLookup ax (List.replicate n t) coord = some (t, 0)
  | 0, _, h => by cases h
  | k + 1, 0, _ => by
    simp only [List.replicate_succ, concatLookup, hDim1, Nat.zero_lt_one, ↓reduceIte]
  | k + 1, c + 1, h => by
    simp only [List.replicate_succ, concatLookup, hDim1]
    have hNotLt : ¬ (c + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact concatLookup_replicate_unit_rsz ax t hDim1 k c (by omega)

private theorem foldl_add_const_rsz {α : Type} (c : Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc _ => acc + c) init = init + l.length * c
  | [], init => by simp
  | _ :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_const_rsz c rest (init + c), Nat.add_mul, Nat.one_mul]
    omega

theorem evalConcat_replicate_4d_ax2 {c f w : Nat}
    (hc : 0 < c) (hf : 0 < f) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 (List.replicate f t) = some y ∧
      y.shape = [1, c, f, w] ∧
      ∀ (ci fi wi : Nat), ci < c → fi < f → wi < w →
        ∀ (h1 : flatIndex [1, c, f, w] [0, ci, fi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, f, w] [0, ci, fi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h2⟩ := by
  have hRepCons : List.replicate f t = t :: List.replicate (f - 1) t := by
    cases f with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hw]
  have hCompat : (List.replicate f t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 2 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 = f := by
    have hEq : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 =
        (List.replicate f t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 2 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this f 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const_rsz]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) = [1, c, f, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 2 0 = 1 := by rw [hSh]; rfl
  have hNotGe : decide (2 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]; dsimp only; rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci fi wi hCi hFi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, f, w] [0, ci, fi, wi]) = [0, ci, fi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hFi hWi
  rw [hUnf]
  have hGet2 : ([0, ci, fi, wi] : List Nat).getD 2 0 = fi := rfl
  rw [hGet2, concatLookup_replicate_unit_rsz 2 t hDim1 f fi hFi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 2 then 0 else ([0, ci, fi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, ci, 0, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

theorem evalSlice_ax1_4d {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ c)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, chunk, h, w] ∧
      ∀ (di hi wi : Nat), di < chunk → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, chunk, h, w] [0, di, hi, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, off + di, hi, wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, chunk, h, w] [0, di, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, off + di, hi, wi], h2⟩ := by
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
    have hD1 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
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
      sliceAxisDim_zero_one (by decide : 0 < 1), hD1,
      sliceAxisDim_zero_one hh, sliceAxisDim_zero_one hw]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun di hi wi hDi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
      (flatIndex [1, chunk, h, w] [0, di, hi, wi]) = [0, di, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hDi hHi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, off, 0, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
            (flatIndex [1, chunk, h, w] [0, di, hi, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, off + di, hi, wi] := by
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

theorem evalSlice_ax2_4d {c h w off chunk : Nat}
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
    have hD2 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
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
      sliceAxisDim_zero_one (by decide : 0 < 1), sliceAxisDim_zero_one hc,
      hD2, sliceAxisDim_zero_one hw]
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

theorem evalConcat_ax1_4d {c h w : Nat} (_hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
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
      rw [List.all_eq_true]
      intro t ht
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
    rw [hGet1, hCL]
    dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 1 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, loc, hi, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

theorem evalConcat_ax2_4d {c h w : Nat} (hc : 0 < c) (_hh : 0 < h) (hw : 0 < w)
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
      rw [List.all_eq_true]
      intro t ht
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
    rw [hGet2, hCL]
    dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 2 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, ci, loc, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

theorem evalTranspose_0132_4d_rsz {c h w : Nat}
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

end Vane.Proofs.E2E
