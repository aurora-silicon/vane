module


import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat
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
  have hNE : List.replicate f t ≠ [] := by cases f with | zero => omega | succ _ => simp
  have hSum : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 = f := by
    have hEq : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 =
        (List.replicate f t).foldl (fun acc _ => acc + 1) 0 := by
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 2 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this f 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const_rsz]; simp
  have hShs : ∀ x ∈ List.replicate f t, ∃ d, 0 < d ∧ x.shape = [1, c, d, w] := by
    intro x hx; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx; exact ⟨1, by decide, hSh⟩
  obtain ⟨y, hEv, hYSh, hYAt⟩ := evalConcat_ax2_4d_ext hc hf hw (List.replicate f t) hNE hSum hShs
  refine ⟨y, hEv, hYSh, fun ci fi wi hCi hFi hWi h1 h2 => ?_⟩
  have hCL := concatLookup_replicate_unit_rsz 2 t (by rw [hSh]; rfl) f fi hFi
  have hAt := hYAt ci fi wi hCi hFi hWi t 0 hCL h1 (by simpa [hSh] using h2)
  refine hAt.trans ?_; congr 1; apply Fin.ext; simp [hSh]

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
            t.data ⟨flatIndex [1, c, h, w] [0, off + di, hi, wi], h2⟩ :=
  evalSlice_ax1_4d_ext hc hh hw hChunk hLe t hSh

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, off + di, wi], h2⟩ :=
  evalSlice_ax2_4d_ext hc hh hw hChunk hLe t hSh

theorem evalConcat_ax1_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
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
              t.data ⟨flatIndex t.shape [0, loc, hi, wi], h2⟩ :=
  evalConcat_ax1_4d_ext hc hh hw ts hNE hSum hShs

theorem evalConcat_ax2_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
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
              t.data ⟨flatIndex t.shape [0, ci, loc, wi], h2⟩ :=
  evalConcat_ax2_4d_ext hc hh hw ts hNE hSum hShs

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_0132_4d_ext hc hh hw t hSh

end Vane.Proofs.E2E
