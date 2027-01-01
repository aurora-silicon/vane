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

private theorem list_all_pos_4_ext {a b c d : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ([a, b, c, d] : List Nat).all (· > 0) = true := by
  simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true, Bool.and_eq_true]
  exact ⟨ha, hb, hc, hd⟩

private theorem shapeProd_pos_4_ext {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    0 < shapeProd [1, c, h, w] := by
  simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  exact Nat.mul_pos hc (Nat.mul_pos hh hw)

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

private theorem array4_getD_0 (a b c d : Nat) : (#[a, b, c, d] : Array Nat).getD 0 0 = a := rfl
private theorem array4_getD_1 (a b c d : Nat) : (#[a, b, c, d] : Array Nat).getD 1 0 = b := rfl
private theorem array4_getD_2 (a b c d : Nat) : (#[a, b, c, d] : Array Nat).getD 2 0 = c := rfl
private theorem array4_getD_3 (a b c d : Nat) : (#[a, b, c, d] : Array Nat).getD 3 0 = d := rfl
private theorem array4_size (a b c d : Nat) : (#[a, b, c, d] : Array Nat).size = 4 := rfl

private theorem evalSlice_4d_gen {c h w oc oh ow b1 b2 b3 e1 e2 e3 s1 s2 s3 : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (h1B : 0 < s1 ∧ b1 < e1 ∧ e1 ≤ c)
    (h2B : 0 < s2 ∧ b2 < e2 ∧ e2 ≤ h)
    (h3B : 0 < s3 ∧ b3 < e3 ∧ e3 ≤ w)
    (ho1 : sliceAxisDim b1 e1 s1 = oc)
    (ho2 : sliceAxisDim b2 e2 s2 = oh)
    (ho3 : sliceAxisDim b3 e3 s3 = ow)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, b1, b2, b3] #[1, e1, e2, e3] #[1, s1, s2, s3] t = some tSl ∧
      tSl.shape = [1, oc, oh, ow] ∧
      ∀ (ci hi wi : Nat), ci < oc → hi < oh → wi < ow →
        ∀ (h1 : flatIndex [1, oc, oh, ow] [0, ci, hi, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, b1 + ci * s1, b2 + hi * s2, b3 + wi * s3] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, oc, oh, ow] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, b1 + ci * s1, b2 + hi * s2, b3 + wi * s3], h2⟩ := by
  have h1Pos : 0 < 1 := by decide
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, b1, b2, b3] #[1, e1, e2, e3] #[1, s1, s2, s3] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, List.getD_cons_zero, List.getD_cons_succ,
      array4_size, array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩,
      ⟨⟨⟨decide_eq_true h1Pos, decide_eq_true h1Pos⟩, decide_eq_true (Nat.le_refl 1)⟩,
       ⟨⟨decide_eq_true h1B.1, decide_eq_true h1B.2.1⟩, decide_eq_true h1B.2.2⟩,
       ⟨⟨decide_eq_true h2B.1, decide_eq_true h2B.2.1⟩, decide_eq_true h2B.2.2⟩,
       ⟨⟨decide_eq_true h3B.1, decide_eq_true h3B.2.1⟩, decide_eq_true h3B.2.2⟩⟩⟩
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; exact list_all_pos_4_ext h1Pos hc hh hw
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; exact shapeProd_pos_4_ext hc hh hw
  have hOutSh : sliceShape t.shape #[0, b1, b2, b3] #[1, e1, e2, e3] #[1, s1, s2, s3] = [1, oc, oh, ow] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    simp only [List.map_cons, List.map_nil,
      array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3,
      sliceAxisDim_unit_ext h1Pos, ho1, ho2, ho3]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, b1, b2, b3] #[1, e1, e2, e3] #[1, s1, s2, s3])
      (flatIndex [1, oc, oh, ow] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, b1, b2, b3] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, b1, b2, b3] #[1, e1, e2, e3] #[1, s1, s2, s3])
            (flatIndex [1, oc, oh, ow] [0, ci, hi, wi])).getD i 0 *
          (#[1, s1, s2, s3] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, b1 + ci * s1, b2 + hi * s2, b3 + wi * s3] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3, Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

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
    hLu
    (by simp only [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEv, Option.map_some])
    hYSh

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
  have h1Pos : 0 < 1 := by decide
  obtain ⟨tSl, hEv, hSlSh, hAt⟩ := evalSlice_4d_gen hc hh hw
    ⟨h1Pos, by omega, hLe⟩ ⟨h1Pos, hh, Nat.le_refl h⟩ ⟨h1Pos, hw, Nat.le_refl w⟩
    (sliceAxisDim_range_ext hChunk) (sliceAxisDim_unit_ext hh) (sliceAxisDim_unit_ext hw) t hSh
  refine ⟨tSl, hEv, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  have hAt' := hAt ci hi wi hCi hHi hWi h1
  simp only [Nat.zero_add, Nat.mul_one] at hAt'
  exact hAt' h2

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
  have h1Pos : 0 < 1 := by decide
  obtain ⟨tSl, hEv, hSlSh, hAt⟩ := evalSlice_4d_gen hc hh hw
    ⟨h1Pos, hc, Nat.le_refl c⟩ ⟨h1Pos, by omega, hLe⟩ ⟨h1Pos, hw, Nat.le_refl w⟩
    (sliceAxisDim_unit_ext hc) (sliceAxisDim_range_ext hChunk) (sliceAxisDim_unit_ext hw) t hSh
  refine ⟨tSl, hEv, hSlSh, fun ci di wi hCi hDi hWi h1 h2 => ?_⟩
  have hAt' := hAt ci di wi hCi hDi hWi h1
  simp only [Nat.zero_add, Nat.mul_one] at hAt'
  exact hAt' h2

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
  have h1Pos : 0 < 1 := by decide
  obtain ⟨tSl, hEv, hSlSh, hAt⟩ := evalSlice_4d_gen hc hh hw
    ⟨h1Pos, hc, Nat.le_refl c⟩ ⟨h1Pos, hh, Nat.le_refl h⟩ ⟨h1Pos, by omega, hLe⟩
    (sliceAxisDim_unit_ext hc) (sliceAxisDim_unit_ext hh) (sliceAxisDim_range_ext hChunk) t hSh
  refine ⟨tSl, hEv, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  have hAt' := hAt ci hi wi hCi hHi hWi h1
  simp only [Nat.zero_add, Nat.mul_one] at hAt'
  exact hAt' h2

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
  have h1Pos : 0 < 1 := by decide
  have hQdPos : 0 < q * d := Nat.mul_pos hq hd
  have hRLtQd : r < q * d := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_left d hq)
  have hDim2 : sliceAxisDim r (q * d) d = q := by
    unfold sliceAxisDim
    have hF : (d == 0 || decide (q * d ≤ r)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨Nat.ne_of_gt hd, Nat.not_le.mpr hRLtQd⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have hEq : q * d - r + d - 1 = (q - 1) * d + (d - 1 - r) + d := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.succ_mul, Nat.add_sub_cancel]; omega
    have hNum : q * d - r + d - 1 = (d - 1 - r) + q * d := by omega
    rw [hNum, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  obtain ⟨tSl, hEv, hSlSh, hAt⟩ := evalSlice_4d_gen hc hQdPos h1Pos
    ⟨h1Pos, hc, Nat.le_refl c⟩ ⟨hd, hRLtQd, Nat.le_refl (q * d)⟩ ⟨h1Pos, h1Pos, Nat.le_refl 1⟩
    (sliceAxisDim_unit_ext hc) hDim2 (sliceAxisDim_unit_ext h1Pos) t hSh
  refine ⟨tSl, hEv, hSlSh, fun ci ji hCi hJi h1 h2 => ?_⟩
  have hAt' := hAt ci ji 0 hCi hJi h1Pos h1
  simp only [Nat.zero_add, Nat.mul_one] at hAt'
  exact hAt' h2

private theorem evalConcat_4d_gen {ax c h w : Nat} (hAx : ax < 4)
    (ts : List (TensorVal UInt16)) (hNE : ts ≠ [])
    (hT0s : ∀ t ∈ ts, ∃ d1 d2 d3, 0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ t.shape = [1, d1, d2, d3] ∧
      (ax = 1 ∨ d1 = c) ∧ (ax = 2 ∨ d2 = h) ∧ (ax = 3 ∨ d3 = w))
    (hOutSh : ∀ t0 ∈ ts,
      ((List.range t0.shape.length).map fun i =>
        if i == ax then ts.foldl (fun acc t => acc + t.shape.getD ax 0) 0 else t0.shape.getD i 0) = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat ax ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup ax ts ([0, ci, hi, wi].getD ax 0) = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape ((List.range 4).map fun j => if j == ax then loc else [0, ci, hi, wi].getD j 0) < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape ((List.range 4).map fun j => if j == ax then loc else [0, ci, hi, wi].getD j 0), h2⟩ := by
  have h1Pos : 0 < 1 := by decide
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d1, d2, d3, hd1, hd2, hd3, hT0Sh, ha1, ha2, ha3⟩ := hT0s t0 (List.mem_cons_self ..)
    have hPosT0 : t0.shape.all (· > 0) = true := by rw [hT0Sh]; exact list_all_pos_4_ext h1Pos hd1 hd2 hd3
    have hCond1 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hPosT0, hT0Sh]
      simp only [List.length_cons, List.length_nil, Bool.not_true, Bool.or_false,
        decide_eq_false_iff_not]; omega
    have hR4 : List.range ([1, d1, d2, d3] : List Nat).length = [0, 1, 2, 3] := rfl
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨e1, e2, e3, he1, he2, he3, hTSh, hb1, hb2, hb3⟩ := hT0s t ht
      have hPosT : t.shape.all (· > 0) = true := by rw [hTSh]; exact list_all_pos_4_ext h1Pos he1 he2 he3
      rw [hPosT, hTSh, hT0Sh, hR4]
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_true, Bool.true_and,
        List.all_cons, List.all_nil, List.getD_cons_zero, List.getD_cons_succ, Bool.or_true,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨by omega, by omega, by omega⟩
    have hOut := hOutSh t0 (List.mem_cons_self ..)
    have hN0Pos : 0 < shapeProd t0.shape := by rw [hT0Sh]; exact shapeProd_pos_4_ext hd1 hd2 hd3
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOut, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOut]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf, hCL]; dsimp only
    have hLen4 : t0.shape.length = 4 := by rw [hT0Sh]; rfl
    rw [hLen4]
    simp only [h2, ↓reduceDIte]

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
  exact evalConcat_4d_gen (by decide : 1 < 4) ts hNE
    (fun t ht => by
      obtain ⟨d, hd, hSh⟩ := hShs t ht
      exact ⟨d, h, w, hd, hh, hw, hSh, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩)
    (fun t0 ht0 => by
      obtain ⟨d, _, hSh⟩ := hShs t0 ht0
      rw [hSum, hSh]; rfl)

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
  exact evalConcat_4d_gen (by decide : 2 < 4) ts hNE
    (fun t ht => by
      obtain ⟨d, hd, hSh⟩ := hShs t ht
      exact ⟨c, d, w, hc, hd, hw, hSh, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩)
    (fun t0 ht0 => by
      obtain ⟨d, _, hSh⟩ := hShs t0 ht0
      rw [hSum, hSh]; rfl)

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
  exact evalConcat_4d_gen (by decide : 3 < 4) ts hNE
    (fun t ht => by
      obtain ⟨d, hd, hSh⟩ := hShs t ht
      exact ⟨c, h, d, hc, hh, hd, hSh, Or.inr rfl, Or.inr rfl, Or.inl rfl⟩)
    (fun t0 ht0 => by
      obtain ⟨d, _, hSh⟩ := hShs t0 ht0
      rw [hSum, hSh]; rfl)

theorem foldl_add_init_ext {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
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
    | none => rw [hv] at h1; cases h1
    | some val =>
      rw [hv] at h1
      cases hr : lookupAll env rest with
      | none => rw [hr] at h1; cases h1
      | some vals =>
        rw [hr] at h1; dsimp only at h1; cases h1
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
  have hProdA : shapeProd a.shape = c * (h * w) := by
    rw [hA]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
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

private theorem evalTranspose_4d_gen {c h w oc oh ow : Nat} {perm inv : Array Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w])
    (hPerm : isValidPerm perm = true) (hSz : perm.size = 4) (hInv : invPerm perm = inv)
    (hTrSh : transposeShape [1, c, h, w] perm = [1, oc, oh, ow]) :
    ∃ y : TensorVal UInt16,
      evalTranspose perm t = some y ∧
      y.shape = [1, oc, oh, ow] ∧
      ∀ (i1 i2 i3 : Nat), i1 < oc → i2 < oh → i3 < ow →
        let coords := [0, i1, i2, i3]
        let inC := [coords.getD (inv.getD 0 0) 0, coords.getD (inv.getD 1 0) 0,
                    coords.getD (inv.getD 2 0) 0, coords.getD (inv.getD 3 0) 0]
        ∀ (h1 : flatIndex [1, oc, oh, ow] coords < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] inC < shapeProd t.shape),
          y.data ⟨flatIndex [1, oc, oh, ow] coords, h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] inC, h2⟩ := by
  have h1Pos : 0 < 1 := by decide
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; exact list_all_pos_4_ext h1Pos hc hh hw
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; exact shapeProd_pos_4_ext hc hh hw
  have hCond : (isValidPerm perm && perm.size == t.shape.length && t.shape.all (· > 0)) = true := by
    rw [hPerm, hSz, hPos, hSh]; rfl
  have hTrSh' : transposeShape t.shape perm = [1, oc, oh, ow] := by rw [hSh]; exact hTrSh
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh', fun i1 i2 i3 hI1 hI2 hI3 h1 h2 => ?_⟩
  dsimp only
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape perm) (flatIndex [1, oc, oh, ow] [0, i1, i2, i3])).getD
          ((invPerm perm).getD a 0) 0) =
      flatIndex [1, c, h, w]
        [([0, i1, i2, i3] : List Nat).getD (inv.getD 0 0) 0,
         ([0, i1, i2, i3] : List Nat).getD (inv.getD 1 0) 0,
         ([0, i1, i2, i3] : List Nat).getD (inv.getD 2 0) 0,
         ([0, i1, i2, i3] : List Nat).getD (inv.getD 3 0) 0] := by
    rw [hInv, hTrSh', unflatten_flatIndex_4d' hI1 hI2 hI3, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    rfl
  simp only [hInIdx, h2, ↓reduceDIte]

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_4d_gen hc hh hw t hSh (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by decide : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2]) rfl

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_4d_gen hc hh hw t hSh (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by decide : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1]) rfl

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_4d_gen hc hh hw t hSh (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by decide : invPerm #[0, 2, 3, 1] = #[0, 3, 1, 2]) rfl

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_4d_gen hc hh hw t hSh (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by decide : invPerm #[0, 3, 1, 2] = #[0, 2, 3, 1]) rfl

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
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ :=
  evalTranspose_4d_gen hc hh hw t hSh (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by decide : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3]) rfl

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
  | nil => cases h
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
