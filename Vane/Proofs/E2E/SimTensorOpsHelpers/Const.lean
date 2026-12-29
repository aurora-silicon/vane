module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimHelpers.EnvRel
public section

/-!
# FP16 Constant & 4D View Primitives (`Vane.Proofs.E2E.SimTensorOpsHelpers.Const`)

General FP16 constant evaluation, byte-array extraction, 4D flat-index/unflatten helpers, and 4D transpose/slice/concat primitives. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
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
-- General FP16 Constant Evaluation & ByteArray Extraction Helpers
-- ============================================================================

theorem tensorVal_ext_u16 {t1 t2 : TensorVal UInt16}
    (hSh : t1.shape = t2.shape)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) :
    t1 = t2 := by
  cases t1; cases t2; dsimp only at hSh hData; subst hSh
  congr 1; funext ⟨i, hi⟩; exact hData i hi hi

theorem evalCoreConstVal_fp16 (bytes : ByteArray) (sh : List Nat)
    (hPos : sh.all (· > 0) = true) (hSz : bytes.size = 2 * shapeProd sh) :
    let tv : TensorVal UInt16 := {
      shape := sh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    coreFp16EvalCompute (.const (.fp16 bytes)) [] [{ shape := sh.toArray, dtype := .fp16 }] =
      some [tv] := by
  intro tv
  have hPosArr : TensorType.hasPositiveDims { shape := sh.toArray, dtype := .fp16 } = true := by
    unfold TensorType.hasPositiveDims
    simp only [Array.all_eq_true, List.all_eq_true] at hPos ⊢
    intro i hi
    have hMem : sh.toArray[i]'hi ∈ sh := by simp
    exact hPos _ hMem
  have hWords : constPayloadToF16Words? (.fp16 bytes) .fp16 (shapeProd sh) =
      some (f16BytesToWords bytes) := by
    unfold constPayloadToF16Words?; simp [hSz]
  simp only [coreFp16EvalCompute, List.toList_toArray, hPosArr, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hWords]
  rfl

theorem evalCoreConstNode_sim (envCore : Env CoreQuantScalar) (nm : String)
    (bytes : ByteArray) (sh : List Nat) (vid : ValueId)
    (hPos : sh.all (· > 0) = true) (hSz : bytes.size = 2 * shapeProd sh) :
    let tv : TensorVal UInt16 := {
      shape := sh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    let nd : IRNode CoreOp := {
      name := nm
      op := .const (.fp16 bytes)
      inputs := #[]
      outputs := #[(vid, { shape := sh.toArray, dtype := .fp16 })]
    }
    evalNode onnxCoreQuantSem envCore nd = some (Env.set envCore vid (liftFp16Tensor tv)) := by
  intro tv nd
  exact evalSingleOutputNode_sem onnxCoreQuantSem envCore nd [] vid _ tv rfl rfl
    (by simp [nd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
          coreFp16QuantEvalCompute, unliftFp16Tensors?, evalCoreConstVal_fp16 bytes sh hPos hSz, tv])
    rfl

theorem f16BytesToWords_extract_getD (bytes : ByteArray) (b e i : Nat)
    (hEven : b % 2 = 0) (hStop : e ≤ bytes.size) (hi : b + 2 * i + 1 < e) :
    (f16BytesToWords (bytes.extract b e)).getD i 0x0000 =
      (f16BytesToWords bytes).getD (b / 2 + i) 0x0000 := by
  have hSzExt : (bytes.extract b e).size = e - b := by
    rw [ByteArray.size_extract, Nat.min_eq_left hStop]
  have hLt1 : i < (f16BytesToWords (bytes.extract b e)).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hSzExt]; omega
  have hLt2 : b / 2 + i < (f16BytesToWords bytes).size := by
    simp only [f16BytesToWords, Array.size_ofFn]; omega
  change (if h : i < (f16BytesToWords (bytes.extract b e)).size then (f16BytesToWords (bytes.extract b e))[i] else 0x0000) =
    (if h : b / 2 + i < (f16BytesToWords bytes).size then (f16BytesToWords bytes)[b / 2 + i] else 0x0000)
  rw [dite_eq_left hLt1, dite_eq_left hLt2]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have hB2 : 2 * (b / 2 + i) = b + 2 * i := by omega
  have hGet1 : (bytes.extract b e)[2 * i]'(by rw [hSzExt]; omega) = bytes[b + 2 * i]'(by omega) :=
    ByteArray.getElem_extract (by omega)
  have hGet2 : (bytes.extract b e)[2 * i + 1]'(by rw [hSzExt]; omega) = bytes[b + (2 * i + 1)]'(by omega) :=
    ByteArray.getElem_extract (by omega)
  rw [hGet1, hGet2]
  simp only [hB2, Nat.add_assoc]

theorem liftOnnxTensorVal2DTo3D_data (tv : TensorVal UInt16) {a b : Nat}
    (hSh : tv.shape = [a, b]) (i : Nat) (h1 : i < shapeProd (liftOnnxTensorVal2DTo3D tv).shape)
    (h2 : i < shapeProd tv.shape) :
    (liftOnnxTensorVal2DTo3D tv).data ⟨i, h1⟩ = tv.data ⟨i, h2⟩ := by
  rcases tv with ⟨sh, d⟩
  dsimp only at hSh; subst hSh
  rfl

-- ============================================================================
-- Bridged Reshape & Chunked 4D Transpose Helpers
-- ============================================================================

theorem foldl_add_shift_h {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | a :: rest, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_h f rest (init + f a), foldl_add_shift_h f rest (f a)]
    omega

private theorem flatIndex_4d_eq (c a b ci ai bi : Nat) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] = ci * (a * b) + ai * b + bi := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  omega

theorem flatIndex_4d_lt_aux {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] < shapeProd [1, c, a, b] := by
  rw [flatIndex_4d_eq]
  simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have h1 : ai * b + bi < a * b := by
    have hLe : ai + 1 ≤ a := ha
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b hLe
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  have h2 : (ci + 1) * (a * b) ≤ c * (a * b) := Nat.mul_le_mul_right (a * b) hc
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hAssoc : c * (a * b) = c * a * b := (Nat.mul_assoc c a b).symm
  omega

theorem unflatten_4d_coords {c a b i : Nat}
    (_hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hi : i < shapeProd [1, c, a, b]) :
    let ci := i / (a * b)
    let ai := (i % (a * b)) / b
    let bi := i % b
    ci < c ∧ ai < a ∧ bi < b ∧
    unflatten [1, c, a, b] i = [0, ci, ai, bi] ∧
    flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
  intro ci ai bi
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hi' : i < c * (a * b) := by
    simp only [shapeProd, Nat.one_mul, Nat.mul_one] at hi; exact hi
  have hCi : ci < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hModAb : i % (a * b) < a * b := Nat.mod_lt i hab
  have hAi : ai < a := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hModAb (Nat.mul_comm a b))
  have hBi : bi < b := Nat.mod_lt i hb
  have hModB : (i % (a * b)) % b = i % b := Nat.mod_mul_left_mod i a b
  have hUnf : unflatten [1, c, a, b] i = [0, ci, ai, bi] := by
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', hModB, ci, ai, bi]
  have hFlat : flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
    rw [flatIndex_4d_eq]
    have hDm1 := Nat.div_add_mod i (a * b)
    have hDm2 := Nat.div_add_mod (i % (a * b)) b
    rw [hModB] at hDm2
    have hC1 := Nat.mul_comm ci (a * b)
    have hC2 := Nat.mul_comm ai b
    dsimp only [ci, ai, bi] at hC1 hC2 ⊢
    omega
  exact ⟨hCi, hAi, hBi, hUnf, hFlat⟩

private theorem unflatten_flatIndex_4d {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    unflatten [1, c, a, b] (flatIndex [1, c, a, b] [0, ci, ai, bi]) = [0, ci, ai, bi] := by
  have hLt := flatIndex_4d_lt_aux hc ha hb
  obtain ⟨_, _, _, hUnf, _⟩ :=
    unflatten_4d_coords (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hb) hLt
  rw [hUnf]
  have hFl := flatIndex_4d_eq c a b ci ai bi
  have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hSub : ai * b + bi < a * b := by
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hDiv1 : (ci * (a * b) + ai * b + bi) / (a * b) = ci := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_div hab, Nat.div_eq_of_lt hSub, Nat.add_zero]
  have hMod1 : (ci * (a * b) + ai * b + bi) % (a * b) = ai * b + bi := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hSub]
  have hDiv2 : (ai * b + bi) / b = ai := by
    rw [Nat.mul_comm ai b, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hb, Nat.add_zero]
  have hMod2 : (ci * (a * b) + ai * b + bi) % b = bi := by
    have hMulB : ci * (a * b) + ai * b + bi = b * (ci * a + ai) + bi := by
      have h1 : ci * (a * b) = (ci * a) * b := (Nat.mul_assoc ci a b).symm
      rw [h1, ← Nat.add_mul, Nat.mul_comm]
    rw [hMulB, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [hFl, hDiv1, hMod1, hDiv2, hMod2]

theorem evalTranspose_flat_id_of_flatIndex {α : Type} {perm : Array Nat}
    {inSh outSh : List Nat} (t : TensorVal α) (hSh : t.shape = inSh)
    (hPerm : isValidPerm perm = true) (hSz : perm.size = inSh.length)
    (hPos : inSh.all (· > 0) = true) (hProdPos : 0 < shapeProd inSh)
    (hTrSh : transposeShape inSh perm = outSh)
    (hFlat : ∀ i, i < shapeProd inSh →
      flatIndex inSh ((List.range inSh.length).map fun a =>
        (unflatten outSh i).getD ((invPerm perm).getD a 0) 0) = i) :
    ∃ y : TensorVal α,
      evalTranspose perm t = some y ∧
      y.shape = outSh ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ := by
  have hCond : (isValidPerm perm && perm.size == t.shape.length && t.shape.all (· > 0)) = true := by
    rw [hSh, hPerm, hSz, hPos]; simp
  have hProdPosT : 0 < shapeProd t.shape := by rwa [hSh]
  have hTrShT : transposeShape t.shape perm = outSh := by rwa [hSh]
  refine ⟨{
    shape := transposeShape t.shape perm
    data := fun outIdx =>
      let outCoords := unflatten (transposeShape t.shape perm) outIdx.val
      let inCoords := (List.range t.shape.length).map fun a =>
        outCoords.getD ((invPerm perm).getD a 0) 0
      let fIdx := flatIndex t.shape inCoords
      if hlt : fIdx < shapeProd t.shape then t.data ⟨fIdx, hlt⟩ else t.data ⟨0, hProdPosT⟩
  }, ?_, hTrShT, ?_⟩
  · unfold evalTranspose; simp only [hCond, ↓reduceIte, dite_eq_left hProdPosT]
  · intro i h1 _
    have hFi : flatIndex t.shape ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape perm) i).getD ((invPerm perm).getD a 0) 0) = i := by
      rw [hTrShT, hSh]; exact hFlat i (by rwa [← hSh])
    dsimp only
    simp only [hFi, h1, ↓reduceDIte]

theorem evalTranspose_0321_111n {n : Nat} (hn : 0 < n)
    (t : TensorVal UInt16) (hSh : t.shape = [1, 1, 1, n]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 3, 2, 1] t = some y ∧
      y.shape = [1, n, 1, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hn]) (by simp [shapeProd, hn]) rfl fun i hi => by
      have hiLt : i < n := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
      rw [hInv, show List.range ([1, 1, 1, n] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 3, 2, 1] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 1 0 = 3 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 2 0 = 2 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 3 0 = 1 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt,
        Nat.zero_mul, Nat.zero_add]

theorem evalTranspose_0321_1n11 {n : Nat} (hn : 0 < n)
    (t : TensorVal UInt16) (hSh : t.shape = [1, n, 1, 1]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 3, 2, 1] t = some y ∧
      y.shape = [1, 1, 1, n] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hn]) (by simp [shapeProd, hn]) rfl fun i hi => by
      have hiLt : i < n := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
      rw [hInv, show List.range ([1, n, 1, 1] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 3, 2, 1] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 1 0 = 3 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 2 0 = 2 from rfl,
        show (#[0, 3, 2, 1] : Array Nat).getD 3 0 = 1 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.div_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt,
        Nat.zero_mul, Nat.zero_add]

theorem evalSlice_axis1_1n11 {n off chunk : Nat}
    (hn : 0 < n) (hChunk : 0 < chunk) (hLe : off + chunk ≤ n)
    (t : TensorVal UInt16) (hSh : t.shape = [1, n, 1, 1]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, chunk, 1, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd tSl.shape) (h2 : off + i < shapeProd t.shape),
        tSl.data ⟨i, h1⟩ = t.data ⟨off + i, h2⟩ := by
  have hVal : validSliceParams t.shape #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams
    have hR4 : List.range ([1, n, 1, 1] : List Nat).length = [0, 1, 2, 3] := rfl
    have hSzB : (#[0, off, 0, 0] : Array Nat).size = 4 := rfl
    have hSzE : (#[1, off + chunk, 1, 1] : Array Nat).size = 4 := rfl
    have hSzS : (#[1, 1, 1, 1] : Array Nat).size = 4 := rfl
    have hB0 : (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 := rfl
    have hB1 : (#[0, off, 0, 0] : Array Nat).getD 1 0 = off := rfl
    have hB2 : (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 := rfl
    have hB3 : (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 := rfl
    have hE0 : (#[1, off + chunk, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hE1 : (#[1, off + chunk, 1, 1] : Array Nat).getD 1 0 = off + chunk := rfl
    have hE2 : (#[1, off + chunk, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hE3 : (#[1, off + chunk, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
    have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    rw [hR4, hSzB, hSzE, hSzS]
    simp only [List.length_cons, List.length_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3, hS0, hS1, hS2, hS3,
      List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hn]
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hn]
  have hOutSh : sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1] = [1, chunk, 1, 1] := by
    rw [hSh]; unfold sliceShape
    have hR4 : List.range ([1, n, 1, 1] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR4]
    simp only [List.map_cons, List.map_nil]
    have hD1 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD0 : sliceAxisDim 0 1 1 = 1 := rfl
    have hB0 : (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 := rfl
    have hB1 : (#[0, off, 0, 0] : Array Nat).getD 1 0 = off := rfl
    have hB2 : (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 := rfl
    have hB3 : (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 := rfl
    have hE0 : (#[1, off + chunk, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hE1 : (#[1, off + chunk, 1, 1] : Array Nat).getD 1 0 = off + chunk := rfl
    have hE2 : (#[1, off + chunk, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hE3 : (#[1, off + chunk, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
    have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    simp only [hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3, hS0, hS1, hS2, hS3, hD0, hD1]
  unfold evalSlice
  rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, ?_⟩
  intro i h1 h2
  have hiLt : i < chunk := by rw [hOutSh] at h1; simpa [shapeProd] using h1
  have hFlat : flatIndex t.shape ((List.range t.shape.length).map fun k =>
      (#[0, off, 0, 0] : Array Nat).getD k 0 +
        (unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1]) i).getD k 0 *
        (#[1, 1, 1, 1] : Array Nat).getD k 0) = off + i := by
    rw [hOutSh, hSh]
    have hR4 : List.range ([1, n, 1, 1] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR4]
    have hB0 : (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 := rfl
    have hB1 : (#[0, off, 0, 0] : Array Nat).getD 1 0 = off := rfl
    have hB2 : (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 := rfl
    have hB3 : (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 := rfl
    have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
    have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    simp only [List.map_cons, List.map_nil, hB0, hB1, hB2, hB3, hS0, hS1, hS2, hS3,
      unflatten, shapeProd, Nat.mul_one, List.getD_cons_zero, List.getD_cons_succ,
      flatIndex, Nat.add_zero, Nat.div_one, Nat.mod_one,
      Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.zero_mul, Nat.zero_add]
  dsimp only
  simp only [hFlat, h2, ↓reduceDIte]

theorem evalSlice_axis2_4d {c h w off chunk : Nat}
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
  have hVal : validSliceParams t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams
    have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
    have hSzB : (#[0, 0, off, 0] : Array Nat).size = 4 := rfl
    have hSzE : (#[1, c, off + chunk, w] : Array Nat).size = 4 := rfl
    have hSzS : (#[1, 1, 1, 1] : Array Nat).size = 4 := rfl
    have hB0 : (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 := rfl
    have hB1 : (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 := rfl
    have hB2 : (#[0, 0, off, 0] : Array Nat).getD 2 0 = off := rfl
    have hB3 : (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 := rfl
    have hE0 : (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 := rfl
    have hE1 : (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c := rfl
    have hE2 : (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk := rfl
    have hE3 : (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w := rfl
    have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
    have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    rw [hR4, hSzB, hSzE, hSzS]
    simp only [List.length_cons, List.length_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3, hS0, hS1, hS2, hS3,
      List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = [1, c, chunk, w] := by
    rw [hSh]; unfold sliceShape
    have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR4]
    simp only [List.map_cons, List.map_nil]
    have hD1 : sliceAxisDim 0 c 1 = c := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (c ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD2 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD3 : sliceAxisDim 0 w 1 = w := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (w ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD0 : sliceAxisDim 0 1 1 = 1 := rfl
    have hB0 : (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 := rfl
    have hB1 : (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 := rfl
    have hB2 : (#[0, 0, off, 0] : Array Nat).getD 2 0 = off := rfl
    have hB3 : (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 := rfl
    have hE0 : (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 := rfl
    have hE1 : (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c := rfl
    have hE2 : (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk := rfl
    have hE3 : (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w := rfl
    have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
    have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
    have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
    have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
    simp only [hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3, hS0, hS1, hS2, hS3, hD0, hD1, hD2, hD3]
  unfold evalSlice
  rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, ?_⟩
  intro ci di wi hCi hDi hWi h1 h2
  have hUnf := unflatten_flatIndex_4d hCi hDi hWi
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hB0 : (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 := rfl
  have hB1 : (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 := rfl
  have hB2 : (#[0, 0, off, 0] : Array Nat).getD 2 0 = off := rfl
  have hB3 : (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 := rfl
  have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
  have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
  have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
  have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
  have hInC : ((List.range t.shape.length).map fun k =>
      (#[0, 0, off, 0] : Array Nat).getD k 0 +
        (unflatten (sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1])
          (flatIndex [1, c, chunk, w] [0, ci, di, wi])).getD k 0 *
        (#[1, 1, 1, 1] : Array Nat).getD k 0) = [0, ci, off + di, wi] := by
    rw [hOutSh, hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, hB0, hB1, hB2, hB3, hS0, hS1, hS2, hS3,
      List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.mul_one]
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, ci, off + di, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux hCi (by omega) hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalTranspose_0132_4d {c h w : Nat}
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
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hTrSh : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by
    rw [hSh]; simp [transposeShape]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [hPerm, hPos, hSh]; rfl
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, hTrSh, ?_⟩
  intro ci wi hi hCi hWi hHi h1 h2
  have hUnf := unflatten_flatIndex_4d hCi hWi hHi
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hG0 : (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 := rfl
  have hG1 : (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 := rfl
  have hG2 : (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 := rfl
  have hG3 : (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 := rfl
  have hInC : ((List.range t.shape.length).map fun a =>
      (unflatten (transposeShape t.shape #[0, 1, 3, 2])
        (flatIndex [1, c, w, h] [0, ci, wi, hi])).getD ((invPerm #[0, 1, 3, 2]).getD a 0) 0) =
      [0, ci, hi, wi] := by
    rw [hTrSh, hUnf, hInv, hSh, hR4]
    simp only [List.map_cons, List.map_nil, hG0, hG1, hG2, hG3,
      List.getD_cons_zero, List.getD_cons_succ]
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalConcat_axis3_4d {c w h : Nat} (hc : 0 < c) (hw : 0 < w) (hh : 0 < h)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = h)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, w, d]) :
    ∃ y : TensorVal UInt16,
      evalConcat 3 ts = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ (i : Nat) (hi : i < shapeProd y.shape),
        let ci := i / (w * h)
        let wi := (i % (w * h)) / h
        let di := i % h
        ∀ t loc, concatLookup 3 ts di = some (t, loc) →
          ∀ (hFlt : flatIndex t.shape [0, ci, wi, loc] < shapeProd t.shape),
            y.data ⟨i, hi⟩ = t.data ⟨flatIndex t.shape [0, ci, wi, loc], hFlt⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (3 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hc, hw, hd0]
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hc (Nat.mul_pos hw hd0)
    have hCompat : ((t0 :: rest).all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      simp [hc, hw, hdt, List.range, List.range.loop]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
        else t0.shape.getD i 0) = [1, c, w, h] := by
      rw [hSum, hT0Sh]; simp [List.range, List.range.loop]
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, ?_⟩
    intro i hi t loc hCL hFlt
    have hi' : i < shapeProd [1, c, w, h] := by rw [hOutSh] at hi; exact hi
    obtain ⟨_, _, _, hUnf, _⟩ := unflatten_4d_coords hc hw hh hi'
    have hAx : (unflatten [1, c, w, h] i).getD 3 0 = i % h := by
      rw [hUnf]; rfl
    have hInC : ((List.range t0.shape.length).map fun k =>
        if k == 3 then loc else (unflatten [1, c, w, h] i).getD k 0) =
        [0, i / (w * h), (i % (w * h)) / h, loc] := by
      rw [hT0Sh, hUnf]; simp [List.range, List.range.loop]
    dsimp only
    simp only [hOutSh]
    rw [hAx, hCL]
    dsimp only
    simp only [hInC, hFlt, ↓reduceDIte]

theorem evalSlice_axis1_4d {c h w off chunk : Nat}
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
  have hB0 : (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 := rfl
  have hB1 : (#[0, off, 0, 0] : Array Nat).getD 1 0 = off := rfl
  have hB2 : (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 := rfl
  have hB3 : (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 := rfl
  have hE0 : (#[1, off + chunk, h, w] : Array Nat).getD 0 0 = 1 := rfl
  have hE1 : (#[1, off + chunk, h, w] : Array Nat).getD 1 0 = off + chunk := rfl
  have hE2 : (#[1, off + chunk, h, w] : Array Nat).getD 2 0 = h := rfl
  have hE3 : (#[1, off + chunk, h, w] : Array Nat).getD 3 0 = w := rfl
  have hS0 : (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 := rfl
  have hS1 : (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 := rfl
  have hS2 : (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 := rfl
  have hS3 : (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 := rfl
  have hVal : validSliceParams t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams
    have hSzB : (#[0, off, 0, 0] : Array Nat).size = 4 := rfl
    have hSzE : (#[1, off + chunk, h, w] : Array Nat).size = 4 := rfl
    have hSzS : (#[1, 1, 1, 1] : Array Nat).size = 4 := rfl
    rw [hR4, hSzB, hSzE, hSzS]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq,
      hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3, hS0, hS1, hS2, hS3,
      List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = [1, chunk, h, w] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    have hD0 : sliceAxisDim 0 1 1 = 1 := rfl
    have hD1 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD2 : sliceAxisDim 0 h 1 = h := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (h ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    have hD3 : sliceAxisDim 0 w 1 = w := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (w ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [List.map_cons, List.map_nil, hB0, hB1, hB2, hB3, hE0, hE1, hE2, hE3,
      hS0, hS1, hS2, hS3, hD0, hD1, hD2, hD3]
  unfold evalSlice
  rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, ?_⟩
  intro di hi wi hDi hHi hWi h1 h2
  have hUnf := unflatten_flatIndex_4d hDi hHi hWi
  have hInC : ((List.range t.shape.length).map fun k =>
      (#[0, off, 0, 0] : Array Nat).getD k 0 +
        (unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
          (flatIndex [1, chunk, h, w] [0, di, hi, wi])).getD k 0 *
        (#[1, 1, 1, 1] : Array Nat).getD k 0) = [0, off + di, hi, wi] := by
    rw [hOutSh, hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, hB0, hB1, hB2, hB3, hS0, hS1, hS2, hS3,
      List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.mul_one]
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, off + di, hi, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux (by omega) hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalTranspose_0321_4d {c h w : Nat}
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
  have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hTrSh : transposeShape t.shape #[0, 3, 2, 1] = [1, w, h, c] := by
    rw [hSh]; simp [transposeShape]
  have hCond : (isValidPerm #[0, 3, 2, 1] && (#[0, 3, 2, 1] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; rfl
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, hTrSh, ?_⟩
  intro wi hi ci hWi hHi hCi h1 h2
  have hUnf := unflatten_flatIndex_4d hWi hHi hCi
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hInC : ((List.range t.shape.length).map fun a =>
      (unflatten (transposeShape t.shape #[0, 3, 2, 1])
        (flatIndex [1, w, h, c] [0, wi, hi, ci])).getD ((invPerm #[0, 3, 2, 1]).getD a 0) 0) =
      [0, ci, hi, wi] := by
    rw [hTrSh, hUnf, hInv, hSh, hR4]; simp
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalTranspose_0231_4d {c h w : Nat}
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
  have hInv : invPerm #[0, 2, 3, 1] = #[0, 3, 1, 2] := by decide
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hTrSh : transposeShape t.shape #[0, 2, 3, 1] = [1, h, w, c] := by
    rw [hSh]; simp [transposeShape]
  have hCond : (isValidPerm #[0, 2, 3, 1] && (#[0, 2, 3, 1] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; rfl
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, hTrSh, ?_⟩
  intro hi wi ci hHi hWi hCi h1 h2
  have hUnf := unflatten_flatIndex_4d hHi hWi hCi
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hInC : ((List.range t.shape.length).map fun a =>
      (unflatten (transposeShape t.shape #[0, 2, 3, 1])
        (flatIndex [1, h, w, c] [0, hi, wi, ci])).getD ((invPerm #[0, 2, 3, 1]).getD a 0) 0) =
      [0, ci, hi, wi] := by
    rw [hTrSh, hUnf, hInv, hSh, hR4]; simp
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalTranspose_0312_4d {c h w : Nat}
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
  have hInv : invPerm #[0, 3, 1, 2] = #[0, 2, 3, 1] := by decide
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hTrSh : transposeShape t.shape #[0, 3, 1, 2] = [1, w, c, h] := by
    rw [hSh]; simp [transposeShape]
  have hCond : (isValidPerm #[0, 3, 1, 2] && (#[0, 3, 1, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; rfl
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, hTrSh, ?_⟩
  intro wi ci hi hWi hCi hHi h1 h2
  have hUnf := unflatten_flatIndex_4d hWi hCi hHi
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hInC : ((List.range t.shape.length).map fun a =>
      (unflatten (transposeShape t.shape #[0, 3, 1, 2])
        (flatIndex [1, w, c, h] [0, wi, ci, hi])).getD ((invPerm #[0, 3, 1, 2]).getD a 0) 0) =
      [0, ci, hi, wi] := by
    rw [hTrSh, hUnf, hInv, hSh, hR4]; simp
  dsimp only
  rw [hInC]
  have hLtT : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape := by
    rw [hSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

theorem evalConcat_axis2_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (i : Nat) (hi : i < shapeProd y.shape),
        let ci := i / (h * w)
        let di := (i % (h * w)) / w
        let wi := i % w
        ∀ t loc, concatLookup 2 ts di = some (t, loc) →
          ∀ (hFlt : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape),
            y.data ⟨i, hi⟩ = t.data ⟨flatIndex t.shape [0, ci, loc, wi], hFlt⟩ := by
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
    refine ⟨_, rfl, hOutSh, ?_⟩
    intro i hi t loc hCL hFlt
    have hi' : i < shapeProd [1, c, h, w] := by rw [hOutSh] at hi; exact hi
    obtain ⟨_, _, _, hUnf, _⟩ := unflatten_4d_coords hc hh hw hi'
    have hAx : (unflatten [1, c, h, w] i).getD 2 0 = (i % (h * w)) / w := by rw [hUnf]; rfl
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 2 then loc else (unflatten [1, c, h, w] i).getD j 0) =
        [0, i / (h * w), loc, i % w] := by
      rw [hT0Sh, hUnf]; simp [List.range, List.range.loop]
    dsimp only
    simp only [hOutSh]
    rw [hAx, hCL]
    dsimp only
    simp only [hInC, hFlt, ↓reduceDIte]

end Vane.Proofs.E2E
