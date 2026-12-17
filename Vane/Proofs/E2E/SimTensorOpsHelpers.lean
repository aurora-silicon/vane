module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreToHwx.Common
import Vane.Proofs.ProofHelpers

public section

/-!
# ONNX → CoreIR Tensor-Op Simulation Helpers (`Vane.Proofs.E2E.SimTensorOpsHelpers`)

Helper lemmas for tensor view, const-binary, and matrix operators (`Div`, 2D binary lifting,
generalized `Concat`, `Reshape`, `Transpose`, `Slice`, and `MatMul`).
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

private theorem foldl_add_shift_h {α : Type} (f : α → Nat) :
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

private theorem flatIndex_4d_lt {c a b ci ai bi : Nat}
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

private theorem unflatten_4d_coords {c a b i : Nat}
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
  have hLt := flatIndex_4d_lt hc ha hb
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

private theorem evalSlice_axis1_1n11 {n off chunk : Nat}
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

private theorem evalSlice_axis2_4d {c h w off chunk : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt hCi (by omega) hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalTranspose_0132_4d {c h w : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalConcat_axis3_4d {c w h : Nat} (hc : 0 < c) (hw : 0 < w) (hh : 0 < h)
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

private theorem evalSlice_axis1_4d {c h w off chunk : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt (by omega) hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalTranspose_0321_4d {c h w : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalTranspose_0231_4d {c h w : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalTranspose_0312_4d {c h w : Nat}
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
    rw [hSh]; exact flatIndex_4d_lt hCi hHi hWi
  simp only [hLtT, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; rw [hSh]

private theorem evalConcat_axis2_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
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

theorem emitRowToChannel_sim
    {baseName : String} {inVid outVid nextVid nv1 n : Nat}
    {outSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitRowToChannel baseName inVid n outSh nextVid = (nv1, outVid, nds))
    (hn : 0 < n)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvProd : shapeProd tv.shape = n)
    (hRsh : evalReshape outSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitRowToChannel at hEmit
  rcases Prod.mk.inj hEmit with ⟨rfl, hEmit'⟩
  rcases Prod.mk.inj hEmit' with ⟨rfl, rfl⟩
  have hProd1 : shapeProd (#[1, 1, 1, n] : Array Nat).toList = shapeProd tv.shape := by
    rw [hTvProd]; simp [shapeProd]
  have hPos1 : (#[1, 1, 1, n] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp [hn]
  let t1 : TensorVal UInt16 := { shape := [1, 1, 1, n], data := fun idx => tv.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, 1, 1, n] tv = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  obtain ⟨t2, hTr, hT2Sh, hT2Data⟩ := evalTranspose_0321_111n hn t1 rfl
  have hRsh2 : evalReshape outSh.toArray t2 = some y := by
    unfold evalReshape at hRsh ⊢
    split at hRsh
    · rename_i hPOut
      split at hRsh
      · rename_i hPosOut
        have hPOut2 : shapeProd outSh.toArray.toList = shapeProd t2.shape := by
          rw [hPOut, hTvProd, hT2Sh]; simp [shapeProd]
        rw [dite_eq_left hPOut2, ite_eq_left hPosOut]
        cases hRsh
        apply congrArg some
        apply tensorVal_ext_u16 (by rfl)
        intro i h1 h2
        have h1' : i < shapeProd t1.shape := by rw [hPOut2, hT2Sh] at h1; simpa [t1, shapeProd] using h1
        rw [← hT2Data i h1' (hPOut2 ▸ h1)]
      · cases hRsh
    · cases hRsh
  have hYSh : y.shape = outSh := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · cases hRsh; simp
      · cases hRsh
    · cases hRsh
  let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t2)
  have hNd1 : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r4d", op := .reshape #[1, 1, 1, n],
      inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    } = some env1 :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ t1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1]) rfl
  have hNd2 : evalNode onnxCoreQuantSem env1 {
      name := s!"{baseName}_w2c", op := .transpose #[0, 3, 2, 1],
      inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, n, 1, 1], dtype := .fp16 })]
    } = some env2 :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor t1] (nextVid + 1) _ t2 rfl
      (by simp [lookupAll, env1, Env.set])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
      (by simpa using hT2Sh)
  have hNd3 : evalNode onnxCoreQuantSem env2 {
      name := baseName, op := .reshape outSh.toArray,
      inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor y)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor t2] (nextVid + 2) _ y rfl
      (by simp [lookupAll, env2, Env.set])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
      (by simpa using hYSh)
  refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro nd hnd a hOp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases hOp
  · simp [evalNodes, hNd1, hNd2, hNd3]
  · intro v hv
    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
      beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv
    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
      beq_false_of_ne (by omega : v ≠ nextVid)]

/-- Generic chunk-induction lemma for 128-element slice+transpose emitters
    (`emitChannelToRowChunks` and `emitChunkedTransposeHWChunks`). -/
private theorem emitSliceTransposeChunks_sim
    {inVid total outC outH : Nat}
    {emitFn : Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)}
    {tv : TensorVal UInt16}
    {P : Nat → TensorVal UInt16 → Nat → Prop}
    (hZero : ∀ off nv, emitFn 0 off nv = (nv, [], []))
    (hSuccGe : ∀ f off nv, off ≥ total → emitFn (f + 1) off nv = (nv, [], []))
    (hSuccStep : ∀ f off nv, off < total →
      let chunk := min 128 (total - off)
      ∃ (slNd trNd : IRNode CoreOp),
        (∀ a, slNd.op ≠ .lut a) ∧
        (∀ a, trNd.op ≠ .lut a) ∧
        (∀ nvR vidsR ndsR,
          emitFn f (off + chunk) (nv + 2) = (nvR, vidsR, ndsR) →
          emitFn (f + 1) off nv = (nvR, (nv + 1) :: vidsR, slNd :: trNd :: ndsR)) ∧
        (∀ env : Env CoreQuantScalar,
          env inVid = some (liftFp16Tensor tv) →
          ∃ tSl tTr : TensorVal UInt16,
            evalNode onnxCoreQuantSem env slNd = some (Env.set env nv (liftFp16Tensor tSl)) ∧
            evalNode onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) trNd =
              some (Env.set (Env.set env nv (liftFp16Tensor tSl)) (nv + 1) (liftFp16Tensor tTr)) ∧
            tTr.shape = [1, outC, outH, chunk] ∧
            ∀ coord, coord < chunk → P (off + coord) tTr coord))
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar)
    (hEmit : emitFn fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hOffLe : off ≤ total) (hFuel : total - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv)) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < total → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = total - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, outC, outH, d]) ∧
      (∀ coord, coord < total - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          P (off + coord) t loc) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCore with
  | zero =>
    rw [hZero] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hOffEq : off = total := by omega
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), by simp [hOffEq],
      (fun _ h => by cases h), (fun _ h => by omega)⟩
  | succ f ih =>
    by_cases hGe : off ≥ total
    · rw [hSuccGe f off nextVid hGe] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hOffEq : off = total := by omega
      refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), by simp [hOffEq],
        (fun _ h => by cases h), (fun _ h => by omega)⟩
    · have hLt : off < total := by omega
      let chunk := min 128 (total - off)
      have hChunkPos : 0 < chunk := by omega
      have hOffChunkLe : off + chunk ≤ total := by omega
      obtain ⟨slNd, trNd, hSlNoLut, hTrNoLut, hUnf, hStepEval⟩ := hSuccStep f off nextVid hLt
      cases hRec : emitFn f (off + chunk) (nextVid + 2) with
      | mk nvR pairR =>
        rcases pairR with ⟨vidsR, ndsR⟩
        rw [hUnf nvR vidsR ndsR hRec] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨tSl, tTr, hNdSl, hNdTr, hTTrSh, hStepP⟩ := hStepEval envCore hCore
        let env1 := Env.set envCore nextVid (liftFp16Tensor tSl)
        let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tTr)
        have hCore2 : env2 inVid = some (liftFp16Tensor tv) := by
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : inVid ≠ nextVid + 1),
            beq_false_of_ne (by omega : inVid ≠ nextVid), hCore]
        obtain ⟨envMid, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, _, hSumR, hShsR, hCL_R⟩ :=
          ih (off + chunk) (nextVid + 2) nvR vidsR ndsR env2 hRec hOffChunkLe (by omega) (by omega) hCore2
        have hEnvMidTr : envMid (nextVid + 1) = some (liftFp16Tensor tTr) := by
          rw [hFrLoR (nextVid + 1) (by omega)]; simp [env2, Env.set]
        refine ⟨envMid, tTr :: tsR, by omega, ?_, ?_, ?_, ?_, ?_,
          (fun _ => List.cons_ne_nil tTr tsR), ?_, ?_, ?_⟩
        · intro nd hnd a
          rcases List.mem_cons.mp hnd with rfl | hnd1
          · exact hSlNoLut a
          · rcases List.mem_cons.mp hnd1 with rfl | hnd2
            · exact hTrNoLut a
            · exact hNoLutR nd hnd2 a
        · simp only [evalNodes]; rw [hNdSl]; dsimp only; rw [hNdTr]; exact hEvalR
        · simp [lookupAll, hEnvMidTr, hLuR]
        · intro v hv
          rw [hFrLoR v (by omega)]
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
            beq_false_of_ne (by omega : v ≠ nextVid)]
        · intro v hv
          rw [hFrHiR v hv]
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
            beq_false_of_ne (by omega : v ≠ nextVid)]
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift_h (fun t : TensorVal UInt16 => t.shape.getD 3 0) tsR, hSumR, hTTrSh]
          simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | htR
          · exact ⟨chunk, hChunkPos, hTTrSh⟩
          · exact hShsR t htR
        · intro coord hCoord
          by_cases hLtC : coord < chunk
          · refine ⟨tTr, coord, by rw [hTTrSh]; exact hLtC, ?_, hStepP coord hLtC⟩
            unfold concatLookup
            simp only [hTTrSh, List.getD_cons_zero, List.getD_cons_succ]
            exact ite_eq_left hLtC
          · obtain ⟨t, loc, hLoc, hCL, hDat⟩ := hCL_R (coord - chunk) (by omega)
            have hIdx : off + chunk + (coord - chunk) = off + coord := by omega
            rw [hIdx] at hDat
            refine ⟨t, loc, hLoc, ?_, hDat⟩
            unfold concatLookup
            simp only [hTTrSh, List.getD_cons_zero, List.getD_cons_succ]
            rw [ite_eq_right hLtC]; exact hCL

private theorem emitChannelToRowChunks_sim
    {baseName : String} {v4d n : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (t1 : TensorVal UInt16)
    (hEmit : emitChannelToRowChunks baseName v4d n fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hn : 0 < n) (hOffLe : off ≤ n) (hFuel : n - off ≤ fuel)
    (hVidLt : v4d < nextVid)
    (hCore : envCore v4d = some (liftFp16Tensor t1))
    (hT1Sh : t1.shape = [1, n, 1, 1]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < n → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = n - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, 1, 1, d]) ∧
      (∀ coord, coord < n - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          ∀ (h1 : loc < shapeProd t.shape) (h2 : off + coord < shapeProd t1.shape),
            t.data ⟨loc, h1⟩ = t1.data ⟨off + coord, h2⟩) :=
  emitSliceTransposeChunks_sim (inVid := v4d) (total := n) (outC := 1) (outH := 1)
    (emitFn := emitChannelToRowChunks baseName v4d n) (tv := t1)
    (P := fun absIdx t loc =>
      ∀ (h1 : loc < shapeProd t.shape) (h2 : absIdx < shapeProd t1.shape),
        t.data ⟨loc, h1⟩ = t1.data ⟨absIdx, h2⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hGe => by unfold emitChannelToRowChunks; simp [hGe])
    (fun f off' nv hLt => by
      refine ⟨
        { name := s!"{baseName}_sl_{off'}",
          op := .slice #[0, off', 0, 0] #[1, off' + min 128 (n - off'), 1, 1] #[1, 1, 1, 1],
          inputs := #[v4d], outputs := #[(nv, { shape := #[1, min 128 (n - off'), 1, 1], dtype := .fp16 })] },
        { name := s!"{baseName}_tr_{off'}",
          op := .transpose #[0, 3, 2, 1],
          inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, 1, 1, min 128 (n - off')], dtype := .fp16 })] },
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun nvR vidsR ndsR hRec => by
          unfold emitChannelToRowChunks
          simp only [show ¬(off' ≥ n) by omega, ↓reduceIte, hRec]),
        fun env hEnv => by
          have hChunkPos : 0 < min 128 (n - off') := by omega
          have hOffChunk : off' + min 128 (n - off') ≤ n := by omega
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ := evalSlice_axis1_1n11 hn hChunkPos hOffChunk t1 hT1Sh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ := evalTranspose_0321_1n11 hChunkPos tSl hTSlSh
          refine ⟨tSl, tTr,
            evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor t1] nv _ tSl rfl
              (by simp [lookupAll, hEnv])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh),
            evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
              [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
              (by simp [lookupAll, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh),
            hTTrSh, fun coord hLtC h1 h2 => by
              have h1' : coord < shapeProd tSl.shape := by rw [hTSlSh]; simpa [shapeProd] using hLtC
              rw [← hTTrData coord h1' h1, hTSlData coord h1' h2]⟩⟩)
    fuel off nextVid nv1 chunkVids chunkNds envCore hEmit hOffLe hFuel hVidLt hCore

theorem emitChannelToRow_sim
    {baseName : String} {inVid outVid nextVid nv1 n : Nat}
    {outSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChannelToRow baseName inVid n outSh nextVid = (nv1, outVid, nds))
    (hn : 0 < n)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvProd : shapeProd tv.shape = n)
    (hRsh : evalReshape outSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hProd1 : shapeProd (#[1, n, 1, 1] : Array Nat).toList = shapeProd tv.shape := by
    rw [hTvProd]; simp [shapeProd]
  have hPos1 : (#[1, n, 1, 1] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp [hn] | 2 => simp | 3 => simp
  let t1 : TensorVal UInt16 := { shape := [1, n, 1, 1], data := fun idx => tv.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, n, 1, 1] tv = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  have hYSh : y.shape = outSh := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · cases hRsh; simp
      · cases hRsh
    · cases hRsh
  let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
  have hNd1 : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r4d", op := .reshape #[1, n, 1, 1],
      inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, n, 1, 1], dtype := .fp16 })]
    } = some env1 :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ t1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1]) rfl
  have hRshFrom111n : ∀ (tW : TensorVal UInt16), tW.shape = [1, 1, 1, n] →
      (∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd tW.shape),
        t1.data ⟨i, h1⟩ = tW.data ⟨i, h2⟩) →
      evalReshape outSh.toArray tW = some y := by
    intro tW hTWSh hTWData
    unfold evalReshape at hRsh ⊢
    split at hRsh
    · rename_i hPOut
      split at hRsh
      · rename_i hPosOut
        have hPOut2 : shapeProd outSh.toArray.toList = shapeProd tW.shape := by
          rw [hPOut, hTvProd, hTWSh]; simp [shapeProd]
        rw [dite_eq_left hPOut2, ite_eq_left hPosOut]
        cases hRsh
        apply congrArg some
        apply tensorVal_ext_u16 (by rfl)
        intro i h1 h2
        have h1' : i < shapeProd t1.shape := by rw [hPOut2, hTWSh] at h1; simpa [t1, shapeProd] using h1
        rw [← hTWData i h1' (hPOut2 ▸ h1)]
      · cases hRsh
    · cases hRsh
  unfold emitChannelToRow at hEmit
  by_cases hLe128 : n ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    obtain ⟨t2, hTr, hT2Sh, hT2Data⟩ := evalTranspose_0321_1n11 hn t1 rfl
    have hRsh2 := hRshFrom111n t2 hT2Sh hT2Data
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t2)
    have hNd2 : evalNode onnxCoreQuantSem env1 {
        name := s!"{baseName}_c2w", op := .transpose #[0, 3, 2, 1],
        inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, 1, 1, n], dtype := .fp16 })]
      } = some env2 :=
      evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor t1] (nextVid + 1) _ t2 rfl
        (by simp [lookupAll, env1, Env.set])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
        (by simpa using hT2Sh)
    have hNd3 : evalNode onnxCoreQuantSem env2 {
        name := baseName, op := .reshape outSh.toArray,
        inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
      } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor t2] (nextVid + 2) _ y rfl
        (by simp [lookupAll, env2, Env.set])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
        (by simpa using hYSh)
    refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · intro nd hnd a hOp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl <;> cases hOp
    · simp [evalNodes, hNd1, hNd2, hNd3]
    · intro v hv
      simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
        beq_false_of_ne (by omega : v ≠ nextVid)]
    · intro v hv
      simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
        beq_false_of_ne (by omega : v ≠ nextVid)]
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChannelToRowChunks baseName nextVid n n 0 (nextVid + 1) with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitChannelToRowChunks_sim n 0 (nextVid + 1) nvC vidsC ndsC env1 t1 hChunks
            hn (Nat.zero_le _) (by omega) (by omega) (by simp [env1, Env.set]) rfl
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d (by decide : 0 < 1) (by decide : 0 < 1) hn tsC (hNEC hn) (by simpa using hSumC) hShsC
        have hTCatEq : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd tCat.shape),
            t1.data ⟨i, h1⟩ = tCat.data ⟨i, h2⟩ := by
          intro i h1 h2
          have hiLt : i < n := by rw [hTCatSh] at h2; simpa [shapeProd] using h2
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C i (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hCi : i / (1 * n) = 0 := by rw [Nat.one_mul]; exact Nat.div_eq_of_lt hiLt
          have hWi : (i % (1 * n)) / n = 0 := by
            rw [Nat.one_mul, Nat.mod_eq_of_lt hiLt]; exact Nat.div_eq_of_lt hiLt
          have hDi : i % n = i := Nat.mod_eq_of_lt hiLt
          have hFlSrc : flatIndex tSrc.shape [0, 0, 0, loc] = loc := by
            rw [hTSrcSh]; simp [flatIndex, shapeProd]
          have hLocLt : loc < shapeProd tSrc.shape := by
            rw [hTSrcSh] at hLoc ⊢; simpa [shapeProd] using hLoc
          have hFlt : flatIndex tSrc.shape [0, i / (1 * n), (i % (1 * n)) / n, loc] < shapeProd tSrc.shape := by
            rw [hCi, hWi, hFlSrc]; exact hLocLt
          have hCatVal := hTCatData i h2 tSrc loc (by rwa [hDi]) hFlt
          rw [hCatVal]
          have hArg : (⟨flatIndex tSrc.shape [0, i / (1 * n), (i % (1 * n)) / n, loc], hFlt⟩ : Fin (shapeProd tSrc.shape)) =
              ⟨loc, hLocLt⟩ := by apply Fin.ext; dsimp only; rw [hCi, hWi, hFlSrc]
          rw [hArg]
          have hDat' := hDat hLocLt (by simpa using h1)
          rw [hDat']; congr 1; exact Fin.ext (Nat.zero_add i).symm
        have hRsh2 := hRshFrom111n tCat hTCatSh hTCatEq
        let envCat := Env.set envC nvC (liftFp16Tensor tCat)
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := s!"{baseName}_cat", op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, 1, 1, n], dtype := .fp16 })]
          } = some envCat :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
            (by simpa using hTCatSh)
        have hNdR2 : evalNode onnxCoreQuantSem envCat {
            name := baseName, op := .reshape outSh.toArray,
            inputs := #[nvC], outputs := #[(nvC + 1, { shape := outSh.toArray, dtype := .fp16 })]
          } = some (Env.set envCat (nvC + 1) (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCat _ [liftFp16Tensor tCat] (nvC + 1) _ y rfl
            (by simp [lookupAll, envCat, Env.set])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
            (by simpa using hYSh)
        refine ⟨envCat, rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · rcases List.mem_singleton.mp h1a with rfl; cases hOp
            · exact hNoLutC nd h1b a hOp
          · rcases List.mem_cons.mp h2 with rfl | h2b
            · cases hOp
            · rcases List.mem_singleton.mp h2b with rfl; cases hOp
        · rw [evalNodes_append, evalNodes_append]
          simp only [evalNodes, hNd1, Option.bind_some, hEvalC, hNdCat, hNdR2]
        · intro v hv
          simp only [envCat, Env.set, beq_false_of_ne (by omega : v ≠ nvC)]
          rw [hFrLoC v (by omega)]
          simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
        · intro v hv
          simp only [envCat, Env.set, beq_false_of_ne (by omega : v ≠ nvC)]
          rw [hFrHiC v (by omega)]
          simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem emitChunkedTransposeHWChunks_sim
    {baseName : String} {inVid c h w : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitChunkedTransposeHWChunks baseName inVid c h w fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOffLe : off ≤ h) (hFuel : h - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = h - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, w, d]) ∧
      (∀ coord, coord < h - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          ∀ ci wi, ci < c → wi < w →
            ∀ (h1 : flatIndex t.shape [0, ci, wi, loc] < shapeProd t.shape)
              (h2 : flatIndex tv.shape [0, ci, off + coord, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, wi, loc], h1⟩ =
                tv.data ⟨flatIndex tv.shape [0, ci, off + coord, wi], h2⟩) :=
  emitSliceTransposeChunks_sim (inVid := inVid) (total := h) (outC := c) (outH := w)
    (emitFn := emitChunkedTransposeHWChunks baseName inVid c h w) (tv := tv)
    (P := fun absIdx t loc =>
      ∀ ci wi, ci < c → wi < w →
        ∀ (h1 : flatIndex t.shape [0, ci, wi, loc] < shapeProd t.shape)
          (h2 : flatIndex tv.shape [0, ci, absIdx, wi] < shapeProd tv.shape),
          t.data ⟨flatIndex t.shape [0, ci, wi, loc], h1⟩ =
            tv.data ⟨flatIndex tv.shape [0, ci, absIdx, wi], h2⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hGe => by unfold emitChunkedTransposeHWChunks; simp [hGe])
    (fun f off' nv hLt => by
      refine ⟨
        { name := s!"{baseName}_sl_{off'}",
          op := .slice #[0, 0, off', 0] #[1, c, off' + min 128 (h - off'), w] #[1, 1, 1, 1],
          inputs := #[inVid], outputs := #[(nv, { shape := #[1, c, min 128 (h - off'), w], dtype := .fp16 })] },
        { name := s!"{baseName}_tr_{off'}",
          op := .transpose #[0, 1, 3, 2],
          inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, c, w, min 128 (h - off')], dtype := .fp16 })] },
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun nvR vidsR ndsR hRec => by
          unfold emitChunkedTransposeHWChunks
          simp only [show ¬(off' ≥ h) by omega, ↓reduceIte, hRec]),
        fun env hEnv => by
          have hChunkPos : 0 < min 128 (h - off') := by omega
          have hOffChunk : off' + min 128 (h - off') ≤ h := by omega
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
            evalSlice_axis2_4d hc hh hw hChunkPos hOffChunk tv hTvSh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ :=
            evalTranspose_0132_4d hc hChunkPos hw tSl hTSlSh
          refine ⟨tSl, tTr,
            evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
              (by simp [lookupAll, hEnv])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh),
            evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
              [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
              (by simp [lookupAll, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh),
            hTTrSh, fun coord hLtC ci wi hCi hWi h1 h2 => by
              have h1' : flatIndex [1, c, w, min 128 (h - off')] [0, ci, wi, coord] < shapeProd tTr.shape := by
                rw [hTTrSh]; exact flatIndex_4d_lt hCi hWi hLtC
              have hSlLt : flatIndex [1, c, min 128 (h - off'), w] [0, ci, coord, wi] < shapeProd tSl.shape := by
                rw [hTSlSh]; exact flatIndex_4d_lt hCi hLtC hWi
              have h2' : flatIndex [1, c, h, w] [0, ci, off' + coord, wi] < shapeProd tv.shape := by
                rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) hWi
              have hArg1 : (⟨flatIndex tTr.shape [0, ci, wi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                  ⟨flatIndex [1, c, w, min 128 (h - off')] [0, ci, wi, coord], h1'⟩ := by
                apply Fin.ext; dsimp only; rw [hTTrSh]
              have hArg2 : (⟨flatIndex tv.shape [0, ci, off' + coord, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                  ⟨flatIndex [1, c, h, w] [0, ci, off' + coord, wi], h2'⟩ := by
                apply Fin.ext; dsimp only; rw [hTvSh]
              rw [hArg1, hArg2, hTTrData ci wi coord hCi hWi hLtC h1' hSlLt,
                hTSlData ci coord wi hCi hLtC hWi hSlLt h2']⟩⟩)
    fuel off nextVid nv1 chunkVids chunkNds envCore hEmit hOffLe hFuel hVidLt hCore

theorem emitChunkedTransposeHW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeHW baseName inVid c h w nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose #[0, 1, 3, 2] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0132_4d hc hh hw tv hTvSh
  have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef)
  subst hYEq
  unfold emitChunkedTransposeHW at hEmit
  by_cases hLe128 : h ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose #[0, 1, 3, 2],
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, c, w, h], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTrRef])
        (by simpa using hYRefSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeHWChunks baseName inVid c h w h 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitChunkedTransposeHWChunks_sim h 0 nextVid nvC vidsC ndsC envCore tv hChunks
            hc hh hw (Nat.zero_le _) (by omega) hVidLt hCore hTvSh
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d hc hw hh tsC (hNEC hh) (by simpa using hSumC) hShsC
        have hCatEq : tCat = y := by
          apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
          intro i h1 h2
          have hi' : i < shapeProd [1, c, w, h] := by rw [hTCatSh] at h1; exact h1
          obtain ⟨hCi, hWi, hDi, _, hFlOut⟩ := unflatten_4d_coords hc hw hh hi'
          let ci := i / (w * h)
          let wi := (i % (w * h)) / h
          let di := i % h
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C di (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
          have hFltSrc : flatIndex tSrc.shape [0, ci, wi, loc] < shapeProd tSrc.shape := by
            rw [hTSrcSh]; exact flatIndex_4d_lt hCi hWi hLocLt
          have hFltTv : flatIndex tv.shape [0, ci, 0 + di, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) hWi
          have hCatVal := hTCatData i h1 tSrc loc hCL hFltSrc
          rw [hCatVal, hDat ci wi hCi hWi hFltSrc hFltTv]
          have hYFlLt : flatIndex [1, c, w, h] [0, ci, wi, di] < shapeProd y.shape := by
            rw [hFlOut]; exact h2
          have hTvFlLt : flatIndex [1, c, h, w] [0, ci, di, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt hCi hDi hWi
          have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) =
              ⟨flatIndex [1, c, w, h] [0, ci, wi, di], hYFlLt⟩ := Fin.ext hFlOut.symm
          rw [hArgY, hYRefData ci wi di hCi hWi hDi hYFlLt hTvFlLt]
          congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
        subst hCatEq
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, c, w, h], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
            (by simpa using hTCatSh)
        refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · exact hNoLutC nd h1 a hOp
          · rcases List.mem_singleton.mp h2 with rfl; cases hOp
        · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]

private theorem emitFlattenHWRows_sim
    {baseName : String} {inVid c h w : Nat}
    (fuel row nextVid nv1 : Nat) (rowVids : List ValueId) (rowNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitFlattenHWRows baseName inVid c h w fuel row nextVid = (nv1, rowVids, rowNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hRowLe : row ≤ h) (hFuel : h - row ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ rowNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore rowNds = some envMid ∧
      lookupAll envMid rowVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (row < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = (h - row) * w ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, 1]) ∧
      (∀ coord, coord < (h - row) * w →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 2 0 ∧
          concatLookup 2 ts coord = some (t, loc) ∧
          ∀ ci, ci < c →
            ∀ (h1 : flatIndex t.shape [0, ci, loc, 0] < shapeProd t.shape)
              (h2 : flatIndex tv.shape [0, ci, row + coord / w, coord % w] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, loc, 0], h1⟩ =
                tv.data ⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩) := by
  induction fuel generalizing row nextVid nv1 rowVids rowNds envCore with
  | zero =>
    have hGe : row ≥ h := by omega
    unfold emitFlattenHWRows at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun hLt => by omega),
      (by simp [show h - row = 0 by omega]), (fun _ h => by cases h),
      (fun coord hC => by simp [show h - row = 0 by omega] at hC)⟩
  | succ f ih =>
    unfold emitFlattenHWRows at hEmit
    by_cases hGe : row ≥ h
    · simp only [hGe, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun hLt => by omega),
        (by simp [show h - row = 0 by omega]), (fun _ h => by cases h),
        (fun coord hC => by simp [show h - row = 0 by omega] at hC)⟩
    · simp only [hGe, ↓reduceIte] at hEmit
      cases hRec : emitFlattenHWRows baseName inVid c h w f (row + 1) (nextVid + 2) with
      | mk nvR pairR =>
        cases pairR with
        | mk vidsR ndsR =>
          rw [hRec] at hEmit
          dsimp only at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
            evalSlice_axis2_4d hc hh hw (by omega : 0 < 1) (by omega : row + 1 ≤ h) tv hTvSh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ :=
            evalTranspose_0132_4d hc (by omega : 0 < 1) hw tSl hTSlSh
          let env1 := Env.set envCore nextVid (liftFp16Tensor tSl)
          let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tTr)
          have hNdSl : evalNode onnxCoreQuantSem envCore {
              name := s!"{baseName}_fsl_{row}",
              op := .slice #[0, 0, row, 0] #[1, c, row + 1, w] #[1, 1, 1, 1],
              inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
            } = some env1 :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ tSl rfl
              (by simp [lookupAll, hCore])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh)
          have hNdTr : evalNode onnxCoreQuantSem env1 {
              name := s!"{baseName}_ftr_{row}",
              op := .transpose #[0, 1, 3, 2],
              inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, c, w, 1], dtype := .fp16 })]
            } = some env2 :=
            evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor tSl] (nextVid + 1) _ tTr rfl
              (by simp [lookupAll, env1, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh)
          have hCore2 : env2 inVid = some (liftFp16Tensor tv) := by
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : inVid ≠ nextVid + 1),
              beq_false_of_ne (by omega : inVid ≠ nextVid), hCore]
          obtain ⟨envMid, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, _, hSumR, hShsR, hCLR⟩ :=
            ih (row + 1) (nextVid + 2) nvR vidsR ndsR env2 hRec (by omega) (by omega) (by omega) hCore2
          have hSumFold : ∀ (xs : List (TensorVal UInt16)) (a : Nat),
              xs.foldl (fun acc t => acc + t.shape.getD 2 0) a =
              a + xs.foldl (fun acc t => acc + t.shape.getD 2 0) 0 := by
            intro xs; induction xs with
            | nil => intro a; simp
            | cons x rs ihs => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihs, ihs (x.shape.getD 2 0)]; omega
          refine ⟨envMid, tTr :: tsR, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ => by simp), ?_, ?_, ?_⟩
          · intro nd hnd a hOp
            rcases List.mem_cons.mp hnd with rfl | hnd1
            · cases hOp
            · rcases List.mem_cons.mp hnd1 with rfl | hMem
              · cases hOp
              · exact hNoLutR nd hMem a hOp
          · simp only [evalNodes, hNdSl, hNdTr, hEvalR]
          · simp only [lookupAll, List.map_cons]
            rw [hFrLoR (nextVid + 1) (by omega)]
            simp [env2, Env.set, hLuR]
          · intro v hv
            rw [hFrLoR v (by omega)]
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
              beq_false_of_ne (by omega : v ≠ nextVid)]
          · intro v hv
            rw [hFrHiR v hv]
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
              beq_false_of_ne (by omega : v ≠ nextVid)]
          · simp only [List.foldl_cons, Nat.zero_add]
            rw [hSumFold tsR (tTr.shape.getD 2 0), hSumR, hTTrSh]
            have hSub : h - row = 1 + (h - (row + 1)) := by omega
            rw [hSub, Nat.add_mul, Nat.one_mul]; rfl
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | hMem
            · exact ⟨w, hw, hTTrSh⟩
            · exact hShsR t hMem
          · intro coord hCoord
            by_cases hLtW : coord < w
            · refine ⟨tTr, coord, by rw [hTTrSh]; exact hLtW, ?_, ?_⟩
              · simp [concatLookup, hTTrSh, hLtW]
              · intro ci hCi h1 h2
                have hDiv0 : coord / w = 0 := Nat.div_eq_of_lt hLtW
                have hModId : coord % w = coord := Nat.mod_eq_of_lt hLtW
                have h1' : flatIndex [1, c, w, 1] [0, ci, coord, 0] < shapeProd tTr.shape := by
                  rw [hTTrSh]; exact flatIndex_4d_lt hCi hLtW (by omega)
                have hSlLt : flatIndex [1, c, 1, w] [0, ci, 0, coord] < shapeProd tSl.shape := by
                  rw [hTSlSh]; exact flatIndex_4d_lt hCi (by omega) hLtW
                have h2' : flatIndex [1, c, h, w] [0, ci, row + 0, coord] < shapeProd tv.shape := by
                  rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) hLtW
                have hA1 : (⟨flatIndex tTr.shape [0, ci, coord, 0], h1⟩ : Fin (shapeProd tTr.shape)) =
                    ⟨flatIndex [1, c, w, 1] [0, ci, coord, 0], h1'⟩ := Fin.ext (by dsimp only; rw [hTTrSh])
                have hA2 : (⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex [1, c, h, w] [0, ci, row + 0, coord], h2'⟩ :=
                  Fin.ext (by dsimp only; rw [hTvSh, hDiv0, hModId])
                rw [hA1, hA2, hTTrData ci coord 0 hCi hLtW (by omega) h1' hSlLt,
                  hTSlData ci 0 coord hCi (by omega) hLtW hSlLt h2']
            · have hGeW : w ≤ coord := Nat.le_of_not_lt hLtW
              have hSub : (h - row) * w = w + (h - (row + 1)) * w := by
                have hS : h - row = 1 + (h - (row + 1)) := by omega
                rw [hS, Nat.add_mul, Nat.one_mul]
              have hRemLt : coord - w < (h - (row + 1)) * w := by omega
              obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCLR (coord - w) hRemLt
              refine ⟨tSrc, loc, hLoc, ?_, ?_⟩
              · simp [concatLookup, hTTrSh, show ¬(coord < w) by omega, hCL]
              · intro ci hCi h1 h2
                have hEqW : coord = (coord - w) + w := by omega
                have hDiv : coord / w = 1 + (coord - w) / w := by
                  have := Nat.add_div_right (coord - w) hw
                  rw [← hEqW] at this; omega
                have hMod : coord % w = (coord - w) % w := by
                  have := Nat.add_mod_right (coord - w) w
                  rw [← hEqW] at this; exact this
                have h2' : flatIndex tv.shape [0, ci, row + 1 + (coord - w) / w, (coord - w) % w] < shapeProd tv.shape := by
                  have hEqC : row + coord / w = row + 1 + (coord - w) / w := by omega
                  rw [← hEqC, ← hMod]; exact h2
                have hArg : (⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex tv.shape [0, ci, row + 1 + (coord - w) / w, (coord - w) % w], h2'⟩ := by
                  apply Fin.ext; dsimp only; rw [hMod, show row + coord / w = row + 1 + (coord - w) / w by omega]
                rw [hArg]
                exact hDat ci hCi h1 h2'

theorem emitFlattenHW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHW baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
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
  have hProdFlat : shapeProd [1, c, h * w, 1] = shapeProd tv.shape := by
    rw [hTvSh]; simp [shapeProd]
  let tFlatH : TensorVal UInt16 := {
    shape := [1, c, h * w, 1]
    data := fun idx => tv.data ⟨idx.val, hProdFlat ▸ idx.isLt⟩
  }
  unfold emitFlattenHW at hEmit
  dsimp only at hEmit
  have hPre :
      ∃ (nv1Pre vFlatH : Nat) (preNds : List (IRNode CoreOp)) (envPre : Env CoreQuantScalar),
        (if w == 1 then (nextVid, inVid, [])
         else
           let (nvR, rowVids, rowNds) := emitFlattenHWRows baseName inVid c h w h 0 nextVid
           let catVid := nvR
           let catNode : IRNode CoreOp := {
             name := s!"{baseName}_fcat"
             op := .concat 2
             inputs := rowVids.toArray
             outputs := #[(catVid, { shape := #[1, c, h * w, 1], dtype := .fp16 })]
           }
           (nvR + 1, catVid, rowNds ++ [catNode])) = (nv1Pre, vFlatH, preNds) ∧
        nextVid ≤ nv1Pre ∧
        vFlatH < nv1Pre ∧
        (∀ nd ∈ preNds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore preNds = some envPre ∧
        envPre vFlatH = some (liftFp16Tensor tFlatH) ∧
        (∀ v, v < nextVid → envPre v = envCore v) ∧
        (∀ v, nv1Pre ≤ v → envPre v = envCore v) := by
    by_cases hw1 : w = 1
    · subst hw1
      have hTvEq : tv = tFlatH := by
        apply tensorVal_ext_u16 (by rw [hTvSh]; simp [tFlatH])
        intro i _ _; rfl
      refine ⟨nextVid, inVid, [], envCore, by simp, Nat.le_refl _, hVidLt,
        (fun _ h => by cases h), rfl, hTvEq ▸ hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hw1F : (w == 1) = false := beq_false_of_ne hw1
      cases hRows : emitFlattenHWRows baseName inVid c h w h 0 nextVid with
      | mk nvR pairR =>
        cases pairR with
        | mk vidsR ndsR =>
          obtain ⟨envR, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, hNER, hSumR, hShsR, hCLR⟩ :=
            emitFlattenHWRows_sim h 0 nextVid nvR vidsR ndsR envCore tv hRows
              hc hh hw (Nat.zero_le _) (by omega) hVidLt hCore hTvSh
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis2_4d hc hHwPos (by omega : 0 < 1) tsR (hNER hh) (by simpa using hSumR) hShsR
          have hCatEq : tCat = tFlatH := by
            apply tensorVal_ext_u16 (by rw [hTCatSh])
            intro i h1 h2
            have hi' : i < shapeProd [1, c, h * w, 1] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hCi, hDi, _, _, hFl⟩ := unflatten_4d_coords hc hHwPos (by omega : 0 < 1) hi'
            let ci := i / (h * w * 1)
            let di := i % (h * w * 1) / 1
            have hDiEq : di = i % (h * w) := by simp [di]
            have hDiLt : di < (h - 0) * w := by rw [hDiEq]; simpa using hDi
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCLR di hDiLt
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsR tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, ci, loc, 0] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt hCi hLocLt (by omega)
            have hDivLtH : di / w < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hDiEq]; simpa using hDi)
            have hFltTv : flatIndex tv.shape [0, ci, 0 + di / w, di % w] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) (Nat.mod_lt di hw)
            have hMod1 : i % 1 = 0 := Nat.mod_one i
            have hFltSrcMod : flatIndex tSrc.shape [0, ci, loc, i % 1] < shapeProd tSrc.shape := by
              rw [hMod1]; exact hFltSrc
            have hCatVal := hTCatData i h1 tSrc loc hCL hFltSrcMod
            rw [hCatVal]
            have hA : (⟨flatIndex tSrc.shape [0, ci, loc, i % 1], hFltSrcMod⟩ : Fin (shapeProd tSrc.shape)) =
                ⟨flatIndex tSrc.shape [0, ci, loc, 0], hFltSrc⟩ := Fin.ext (by dsimp only; rw [hMod1])
            rw [hA, hDat ci hCi hFltSrc hFltTv]
            dsimp only [tFlatH]
            congr 1; apply Fin.ext; dsimp only
            rw [hTvSh]
            simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
            have h1' : ci * (h * w) + di = i := by
              have hFl' := hFl
              simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero,
                Nat.div_one, Nat.mod_one] at hFl'
              simpa [ci, di] using hFl'
            have h2' : di / w * w + di % w = di := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod di w
            rw [h2', h1']
          let catNd : IRNode CoreOp := {
            name := s!"{baseName}_fcat"
            op := .concat 2
            inputs := vidsR.toArray
            outputs := #[(nvR, { shape := #[1, c, h * w, 1], dtype := .fp16 })]
          }
          have hNdCat : evalNode onnxCoreQuantSem envR catNd =
              some (Env.set envR nvR (liftFp16Tensor tFlatH)) := by
            rw [← hCatEq]
            exact evalSingleOutputNode_sem onnxCoreQuantSem envR catNd (tsR.map liftFp16Tensor) nvR _ tCat rfl
              (by simpa [catNd] using hLuR)
              (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa [catNd] using hTCatSh)
          refine ⟨nvR + 1, nvR, ndsR ++ [catNd], Env.set envR nvR (liftFp16Tensor tFlatH),
            by simp [hw1F, catNd], by omega, by omega, ?_, ?_,
            by simp [Env.set], ?_, ?_⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutR nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalR]; simp [evalNodes, hNdCat]
          · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nvR), hFrLoR v hv]
          · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nvR), hFrHiR v (by omega)]
  obtain ⟨nv1Pre, vFlatH, preNds, envPre, hPreEq, hLePre, hVFlatLt, hNoLutPre, hEvalPre, hEnvFlat, hFrLoPre, hFrHiPre⟩ := hPre
  rw [hPreEq] at hEmit
  dsimp only at hEmit
  obtain ⟨t4d, hTr4d, hT4dSh, hT4dData⟩ := evalTranspose_0132_4d hc hHwPos (by omega : 0 < 1) tFlatH rfl
  have hT4dFlat : ∀ (i : Nat) (h1 : i < shapeProd t4d.shape) (h2 : i < shapeProd tv.shape),
      t4d.data ⟨i, h1⟩ = tv.data ⟨i, h2⟩ := by
    intro i h1 h2
    have hi' : i < shapeProd [1, c, 1, h * w] := by rw [hT4dSh] at h1; exact h1
    obtain ⟨hCi, _, hDi, _, hFl⟩ := unflatten_4d_coords hc (by omega : 0 < 1) hHwPos hi'
    let ci := i / (1 * (h * w))
    let di := i % (h * w)
    have hZ : (i % (1 * (h * w))) / (h * w) = 0 := by
      have : i % (1 * (h * w)) < h * w := by simpa [Nat.one_mul] using Nat.mod_lt i hHwPos
      exact Nat.div_eq_of_lt this
    have hDiLt' : di < h * w := by simpa [di] using hDi
    have h1' : flatIndex [1, c, 1, h * w] [0, ci, 0, di] < shapeProd t4d.shape := by
      rw [hT4dSh]; exact flatIndex_4d_lt hCi (by omega) hDiLt'
    have h2' : flatIndex [1, c, h * w, 1] [0, ci, di, 0] < shapeProd tFlatH.shape :=
      flatIndex_4d_lt hCi hDiLt' (by omega)
    have hEqI : flatIndex [1, c, 1, h * w] [0, ci, 0, di] = i := by
      simpa [ci, di, hZ, Nat.one_mul] using hFl
    have hArg1 : (⟨i, h1⟩ : Fin (shapeProd t4d.shape)) = ⟨flatIndex [1, c, 1, h * w] [0, ci, 0, di], h1'⟩ :=
      Fin.ext hEqI.symm
    rw [hArg1, hT4dData ci 0 di hCi (by omega) hDiLt' h1' h2']
    dsimp only [tFlatH]
    congr 1; apply Fin.ext; dsimp only
    have hEqF : flatIndex [1, c, h * w, 1] [0, ci, di, 0] = flatIndex [1, c, 1, h * w] [0, ci, 0, di] := by
      simp [flatIndex, shapeProd]
    rw [hEqF, hEqI]
  cases hTrEmit : emitChunkedTransposeHW (if outCoreSh.length == 4 then baseName else s!"{baseName}_f4d")
      vFlatH c (h * w) 1 nv1Pre with
  | mk nv2 pair2 =>
    cases pair2 with
    | mk v4d trNds =>
      rw [hTrEmit] at hEmit
      dsimp only at hEmit
      obtain ⟨envMidTr, hNv2Eq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeHW_sim hTrEmit hc hHwPos (by omega : 0 < 1) hVFlatLt hEnvFlat rfl hTr4d
      rcases hOutSh with rfl | rfl
      · -- 3D `[1, c, h * w]`
        have hLen3 : ([1, c, h * w] : List Nat).length = 3 := rfl
        have hNe34 : (3 == 4) = false := by decide
        rw [hLen3, hNe34] at hEmit
        simp only [Bool.false_eq_true, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        have hRshOut : evalReshape #[1, c, h * w] t4d = some y := by
          unfold evalReshape at hRsh ⊢
          split at hRsh
          · rename_i hP
            split at hRsh
            · rename_i hPosO
              have hP2 : shapeProd (#[1, c, h * w] : Array Nat).toList = shapeProd t4d.shape := by
                rw [hT4dSh]; simp [shapeProd]
              rw [dite_eq_left hP2, ite_eq_left hPosO]
              cases hRsh
              apply congrArg some
              apply tensorVal_ext_u16 (by simp)
              intro i h1 h2
              exact hT4dFlat i _ _
            · cases hRsh
          · cases hRsh
        let env4 := Env.set envMidTr v4d (liftFp16Tensor t4d)
        let rNd : IRNode CoreOp := {
          name := baseName, op := .reshape #[1, c, h * w], inputs := #[v4d],
          outputs := #[(nv2, { shape := #[1, c, h * w], dtype := .fp16 })]
        }
        have hYSh : y.shape = [1, c, h * w] := by
          unfold evalReshape at hRsh; split at hRsh; split at hRsh; cases hRsh; rfl; cases hRsh; cases hRsh
        have hNdR : evalNode onnxCoreQuantSem env4 rNd = some (Env.set env4 nv2 (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem env4 rNd [liftFp16Tensor t4d] nv2 _ y rfl
            (by simp [rNd, lookupAll, env4, Env.set])
            (by simp [rNd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshOut])
            (by simpa [rNd] using hYSh)
        refine ⟨env4, rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact hNoLutPre nd h1a a hOp
            · exact hNoLutTr nd h1b a hOp
          · rcases List.mem_singleton.mp h2 with rfl; cases hOp
        · rw [evalNodes_append, evalNodes_append, hEvalPre, Option.bind_some, hEvalTr, Option.bind_some]
          change evalNodes onnxCoreQuantSem env4 [rNd] = some (Env.set env4 nv2 (liftFp16Tensor y))
          simp [evalNodes, hNdR]
        · intro v hv
          have hNe : v ≠ v4d := by omega
          simp only [env4, Env.set, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          rw [hFrLoTr v (by omega), hFrLoPre v hv]
        · intro v hv
          have hNe : v ≠ v4d := by omega
          simp only [env4, Env.set, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          rw [hFrHiTr v (by omega), hFrHiPre v (by omega)]
      · -- 4D `[1, c, 1, h * w]`
        have hLen4 : ([1, c, 1, h * w] : List Nat).length = 4 := rfl
        rw [hLen4] at hEmit
        simp only [beq_self_eq_true, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        have hT4dEqY : t4d = y := by
          unfold evalReshape at hRsh
          split at hRsh
          · split at hRsh
            · cases hRsh
              apply tensorVal_ext_u16 (by simpa using hT4dSh)
              intro i h1 h2
              exact hT4dFlat i h1 _
            · cases hRsh
          · cases hRsh
        subst hT4dEqY
        refine ⟨envMidTr, hNv2Eq, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · exact hNoLutPre nd h1 a hOp
          · exact hNoLutTr nd h2 a hOp
        · rw [evalNodes_append, hEvalPre, Option.bind_some, hEvalTr]
        · intro v hv; rw [hFrLoTr v (by omega), hFrLoPre v hv]
        · intro v hv; rw [hFrHiTr v hv, hFrHiPre v (by omega)]

theorem emitReshapeBridged_sim
    {baseName : String} {inVid outVid nextVid nv1 : Nat}
    {inCoreSh outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitReshapeBridged baseName inVid inCoreSh outCoreSh nextVid = (nv1, outVid, nds))
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = inCoreSh)
    (hRsh : evalReshape outCoreSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hDirect : (nv1, outVid, nds) = (nextVid + 1, nextVid, [{
      name := baseName, op := .reshape outCoreSh.toArray,
      inputs := #[inVid], outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }]) →
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧ nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
    intro hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
    have hYSh : y.shape = outCoreSh := by
      unfold evalReshape at hRsh
      split at hRsh
      · split at hRsh
        · cases hRsh; simp
        · cases hRsh
      · cases hRsh
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .reshape outCoreSh.toArray,
        inputs := #[inVid], outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCore outVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] outVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh])
        (by simpa using hYSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  have hOutPos : outCoreSh.all (· > 0) = true := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · rename_i hP; simpa [Array.all_toList] using hP
      · cases hRsh
    · cases hRsh
  unfold emitReshapeBridged at hEmit
  split at hEmit
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨hCEq, hhGt⟩, hwGt⟩, _⟩, hHwEq⟩
      subst hCEq hHwEq
      exact emitFlattenHW_sim hEmit (by simp at hOutPos; exact hOutPos.1) (by omega) hwGt (Or.inl rfl) hVidLt hCore hTvSh hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨hCEq, hhGt⟩, hwGt⟩, _⟩, hHwEq⟩
      subst hCEq hHwEq
      exact emitFlattenHW_sim hEmit (by simp at hOutPos; exact hOutPos.1) (by omega) hwGt (Or.inr rfl) hVidLt hCore hTvSh hRsh
    · exact hDirect hEmit.symm
  · exact hDirect hEmit.symm

theorem emitChunkedTransposeC4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w outC outH : Nat}
    {effPerm : Array Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeC4D baseName inVid c h w outC outH effPerm nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hPerm : (effPerm = #[0, 3, 2, 1] ∧ outC = w ∧ outH = h) ∨
             (effPerm = #[0, 2, 3, 1] ∧ outC = h ∧ outH = w))
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose effPerm tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hOutPos : 0 < outC ∧ 0 < outH := by
    rcases hPerm with ⟨_, hOC, hOH⟩ | ⟨_, hOC, hOH⟩ <;> exact ⟨hOC ▸ ‹_›, hOH ▸ ‹_›⟩
  unfold emitChunkedTransposeC4D at hEmit
  by_cases hLe128 : c ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hYSh : y.shape = [1, outC, outH, c] := by
      rcases hPerm with ⟨rfl, hOC, hOH⟩ | ⟨rfl, hOC, hOH⟩
      · subst hOC hOH
        obtain ⟨yR, hR, hShR, _⟩ := evalTranspose_0321_4d hc hh hw tv hTvSh
        rw [Option.some.inj (hTr.symm.trans hR)]; exact hShR
      · subst hOC hOH
        obtain ⟨yR, hR, hShR, _⟩ := evalTranspose_0231_4d hc hh hw tv hTvSh
        rw [Option.some.inj (hTr.symm.trans hR)]; exact hShR
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose effPerm,
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
        (by simpa using hYSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm c 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit; dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        rcases hPerm with ⟨rfl, hOC, hOH⟩ | ⟨rfl, hOC, hOH⟩
        · subst outC; subst outH
          obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0321_4d hc hh hw tv hTvSh
          have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
          obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
            emitSliceTransposeChunks_sim (inVid := inVid) (total := c) (outC := w) (outH := h)
              (emitFn := emitChunkedTransposeC4DChunks baseName inVid c h w w h #[0, 3, 2, 1]) (tv := tv)
              (P := fun absIdx t loc =>
                ∀ wi hi, wi < w → hi < h →
                  ∀ (h1 : flatIndex t.shape [0, wi, hi, loc] < shapeProd t.shape)
                    (h2 : flatIndex tv.shape [0, absIdx, hi, wi] < shapeProd tv.shape),
                    t.data ⟨flatIndex t.shape [0, wi, hi, loc], h1⟩ =
                      tv.data ⟨flatIndex tv.shape [0, absIdx, hi, wi], h2⟩)
              (fun _ _ => rfl)
              (fun _ _ _ hGe => by unfold emitChunkedTransposeC4DChunks; simp [hGe])
              (fun f off' nv hLt => by
                refine ⟨
                  { name := s!"{baseName}_csl_{off'}",
                    op := .slice #[0, off', 0, 0] #[1, off' + min 128 (c - off'), h, w] #[1, 1, 1, 1],
                    inputs := #[inVid], outputs := #[(nv, { shape := #[1, min 128 (c - off'), h, w], dtype := .fp16 })] },
                  { name := s!"{baseName}_ctr_{off'}",
                    op := .transpose #[0, 3, 2, 1],
                    inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, w, h, min 128 (c - off')], dtype := .fp16 })] },
                  (fun _ h => by cases h), (fun _ h => by cases h),
                  (fun nvR vidsR ndsR hRec => by
                    unfold emitChunkedTransposeC4DChunks
                    simp only [show ¬(off' ≥ c) by omega, ↓reduceIte, hRec]),
                  fun env hEnv => by
                    have hChunkPos : 0 < min 128 (c - off') := by omega
                    have hOffChunk : off' + min 128 (c - off') ≤ c := by omega
                    obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                      evalSlice_axis1_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                    obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                      evalTranspose_0321_4d hChunkPos hh hw tSl hTSlSh
                    refine ⟨tSl, tTr,
                      evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                        (by simp [lookupAll, hEnv])
                        (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                            exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                        (by simpa using hTSlSh),
                      evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                        [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                        (by simp [lookupAll, Env.set])
                        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                        (by simpa using hTTrSh),
                      hTTrSh, fun coord hLtC wi hi hWi hHi h1 h2 => by
                        have h1' : flatIndex [1, w, h, min 128 (c - off')] [0, wi, hi, coord] < shapeProd tTr.shape := by
                          rw [hTTrSh]; exact flatIndex_4d_lt hWi hHi hLtC
                        have hSlLt : flatIndex [1, min 128 (c - off'), h, w] [0, coord, hi, wi] < shapeProd tSl.shape := by
                          rw [hTSlSh]; exact flatIndex_4d_lt hLtC hHi hWi
                        have h2' : flatIndex [1, c, h, w] [0, off' + coord, hi, wi] < shapeProd tv.shape := by
                          rw [hTvSh]; exact flatIndex_4d_lt (by omega) hHi hWi
                        have hA1 : (⟨flatIndex tTr.shape [0, wi, hi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                            ⟨flatIndex [1, w, h, min 128 (c - off')] [0, wi, hi, coord], h1'⟩ :=
                          Fin.ext (by dsimp only; rw [hTTrSh])
                        have hA2 : (⟨flatIndex tv.shape [0, off' + coord, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                            ⟨flatIndex [1, c, h, w] [0, off' + coord, hi, wi], h2'⟩ :=
                          Fin.ext (by dsimp only; rw [hTvSh])
                        rw [hA1, hA2, hTTrData wi hi coord hWi hHi hLtC h1' hSlLt,
                          hTSlData coord hi wi hLtC hHi hWi hSlLt h2']⟩⟩)
              c 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis3_4d hw hh hc tsC (hNEC hc) (by simpa using hSumC) hShsC
          have hCatEq : tCat = y := by
            apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
            intro i h1 h2
            have hi' : i < shapeProd [1, w, h, c] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hWi, hHi, hCi, _, hFlOut⟩ := unflatten_4d_coords hw hh hc hi'
            let wi := i / (h * c); let hi := (i % (h * c)) / c; let ci := i % c
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C ci (by omega)
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, wi, hi, loc] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt hWi hHi hLocLt
            have hFltTv : flatIndex tv.shape [0, 0 + ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt (by omega) hHi hWi
            rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat wi hi hWi hHi hFltSrc hFltTv]
            have hYFlLt : flatIndex [1, w, h, c] [0, wi, hi, ci] < shapeProd y.shape := by rw [hFlOut]; exact h2
            have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt hCi hHi hWi
            have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, w, h, c] [0, wi, hi, ci], hYFlLt⟩ :=
              Fin.ext hFlOut.symm
            rw [hArgY, hYRefData wi hi ci hWi hHi hCi hYFlLt hTvFlLt]
            congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
          subst hCatEq
          have hNdCat : evalNode onnxCoreQuantSem envC {
              name := baseName, op := .concat 3,
              inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, w, h, c], dtype := .fp16 })]
            } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
              (by simpa using hLuC)
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa using hTCatSh)
          refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutC nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]
        · subst outC; subst outH
          obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0231_4d hc hh hw tv hTvSh
          have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
          obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
            emitSliceTransposeChunks_sim (inVid := inVid) (total := c) (outC := h) (outH := w)
              (emitFn := emitChunkedTransposeC4DChunks baseName inVid c h w h w #[0, 2, 3, 1]) (tv := tv)
              (P := fun absIdx t loc =>
                ∀ hi wi, hi < h → wi < w →
                  ∀ (h1 : flatIndex t.shape [0, hi, wi, loc] < shapeProd t.shape)
                    (h2 : flatIndex tv.shape [0, absIdx, hi, wi] < shapeProd tv.shape),
                    t.data ⟨flatIndex t.shape [0, hi, wi, loc], h1⟩ =
                      tv.data ⟨flatIndex tv.shape [0, absIdx, hi, wi], h2⟩)
              (fun _ _ => rfl)
              (fun _ _ _ hGe => by unfold emitChunkedTransposeC4DChunks; simp [hGe])
              (fun f off' nv hLt => by
                refine ⟨
                  { name := s!"{baseName}_csl_{off'}",
                    op := .slice #[0, off', 0, 0] #[1, off' + min 128 (c - off'), h, w] #[1, 1, 1, 1],
                    inputs := #[inVid], outputs := #[(nv, { shape := #[1, min 128 (c - off'), h, w], dtype := .fp16 })] },
                  { name := s!"{baseName}_ctr_{off'}",
                    op := .transpose #[0, 2, 3, 1],
                    inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, h, w, min 128 (c - off')], dtype := .fp16 })] },
                  (fun _ h => by cases h), (fun _ h => by cases h),
                  (fun nvR vidsR ndsR hRec => by
                    unfold emitChunkedTransposeC4DChunks
                    simp only [show ¬(off' ≥ c) by omega, ↓reduceIte, hRec]),
                  fun env hEnv => by
                    have hChunkPos : 0 < min 128 (c - off') := by omega
                    have hOffChunk : off' + min 128 (c - off') ≤ c := by omega
                    obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                      evalSlice_axis1_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                    obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                      evalTranspose_0231_4d hChunkPos hh hw tSl hTSlSh
                    refine ⟨tSl, tTr,
                      evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                        (by simp [lookupAll, hEnv])
                        (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                            exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                        (by simpa using hTSlSh),
                      evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                        [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                        (by simp [lookupAll, Env.set])
                        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                        (by simpa using hTTrSh),
                      hTTrSh, fun coord hLtC hi wi hHi hWi h1 h2 => by
                        have h1' : flatIndex [1, h, w, min 128 (c - off')] [0, hi, wi, coord] < shapeProd tTr.shape := by
                          rw [hTTrSh]; exact flatIndex_4d_lt hHi hWi hLtC
                        have hSlLt : flatIndex [1, min 128 (c - off'), h, w] [0, coord, hi, wi] < shapeProd tSl.shape := by
                          rw [hTSlSh]; exact flatIndex_4d_lt hLtC hHi hWi
                        have h2' : flatIndex [1, c, h, w] [0, off' + coord, hi, wi] < shapeProd tv.shape := by
                          rw [hTvSh]; exact flatIndex_4d_lt (by omega) hHi hWi
                        have hA1 : (⟨flatIndex tTr.shape [0, hi, wi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                            ⟨flatIndex [1, h, w, min 128 (c - off')] [0, hi, wi, coord], h1'⟩ :=
                          Fin.ext (by dsimp only; rw [hTTrSh])
                        have hA2 : (⟨flatIndex tv.shape [0, off' + coord, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                            ⟨flatIndex [1, c, h, w] [0, off' + coord, hi, wi], h2'⟩ :=
                          Fin.ext (by dsimp only; rw [hTvSh])
                        rw [hA1, hA2, hTTrData hi wi coord hHi hWi hLtC h1' hSlLt,
                          hTSlData coord hi wi hLtC hHi hWi hSlLt h2']⟩⟩)
              c 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis3_4d hh hw hc tsC (hNEC hc) (by simpa using hSumC) hShsC
          have hCatEq : tCat = y := by
            apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
            intro i h1 h2
            have hi' : i < shapeProd [1, h, w, c] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hHi, hWi, hCi, _, hFlOut⟩ := unflatten_4d_coords hh hw hc hi'
            let hi := i / (w * c); let wi := (i % (w * c)) / c; let ci := i % c
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C ci (by omega)
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, hi, wi, loc] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt hHi hWi hLocLt
            have hFltTv : flatIndex tv.shape [0, 0 + ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt (by omega) hHi hWi
            rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat hi wi hHi hWi hFltSrc hFltTv]
            have hYFlLt : flatIndex [1, h, w, c] [0, hi, wi, ci] < shapeProd y.shape := by rw [hFlOut]; exact h2
            have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt hCi hHi hWi
            have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, h, w, c] [0, hi, wi, ci], hYFlLt⟩ :=
              Fin.ext hFlOut.symm
            rw [hArgY, hYRefData hi wi ci hHi hWi hCi hYFlLt hTvFlLt]
            congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
          subst hCatEq
          have hNdCat : evalNode onnxCoreQuantSem envC {
              name := baseName, op := .concat 3,
              inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, h, w, c], dtype := .fp16 })]
            } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
              (by simpa using hLuC)
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa using hTCatSh)
          refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutC nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]

theorem emitChunkedTransposeH312_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeH312 baseName inVid c h w nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose #[0, 3, 1, 2] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0312_4d hc hh hw tv hTvSh
  have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
  unfold emitChunkedTransposeH312 at hEmit
  by_cases hLe128 : h ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose #[0, 3, 1, 2],
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, w, c, h], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTrRef])
        (by simpa using hYRefSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeH312Chunks baseName inVid c h w h 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit; dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitSliceTransposeChunks_sim (inVid := inVid) (total := h) (outC := w) (outH := c)
            (emitFn := emitChunkedTransposeH312Chunks baseName inVid c h w) (tv := tv)
            (P := fun absIdx t loc =>
              ∀ wi ci, wi < w → ci < c →
                ∀ (h1 : flatIndex t.shape [0, wi, ci, loc] < shapeProd t.shape)
                  (h2 : flatIndex tv.shape [0, ci, absIdx, wi] < shapeProd tv.shape),
                  t.data ⟨flatIndex t.shape [0, wi, ci, loc], h1⟩ =
                    tv.data ⟨flatIndex tv.shape [0, ci, absIdx, wi], h2⟩)
            (fun _ _ => rfl)
            (fun _ _ _ hGe => by unfold emitChunkedTransposeH312Chunks; simp [hGe])
            (fun f off' nv hLt => by
              refine ⟨
                { name := s!"{baseName}_hsl_{off'}",
                  op := .slice #[0, 0, off', 0] #[1, c, off' + min 128 (h - off'), w] #[1, 1, 1, 1],
                  inputs := #[inVid], outputs := #[(nv, { shape := #[1, c, min 128 (h - off'), w], dtype := .fp16 })] },
                { name := s!"{baseName}_htr_{off'}",
                  op := .transpose #[0, 3, 1, 2],
                  inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, w, c, min 128 (h - off')], dtype := .fp16 })] },
                (fun _ h => by cases h), (fun _ h => by cases h),
                (fun nvR vidsR ndsR hRec => by
                  unfold emitChunkedTransposeH312Chunks
                  simp only [show ¬(off' ≥ h) by omega, ↓reduceIte, hRec]),
                fun env hEnv => by
                  have hChunkPos : 0 < min 128 (h - off') := by omega
                  have hOffChunk : off' + min 128 (h - off') ≤ h := by omega
                  obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                    evalSlice_axis2_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                  obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                    evalTranspose_0312_4d hc hChunkPos hw tSl hTSlSh
                  refine ⟨tSl, tTr,
                    evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                      (by simp [lookupAll, hEnv])
                      (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                          exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                      (by simpa using hTSlSh),
                    evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                      [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                      (by simp [lookupAll, Env.set])
                      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                      (by simpa using hTTrSh),
                    hTTrSh, fun coord hLtC wi ci hWi hCi h1 h2 => by
                      have h1' : flatIndex [1, w, c, min 128 (h - off')] [0, wi, ci, coord] < shapeProd tTr.shape := by
                        rw [hTTrSh]; exact flatIndex_4d_lt hWi hCi hLtC
                      have hSlLt : flatIndex [1, c, min 128 (h - off'), w] [0, ci, coord, wi] < shapeProd tSl.shape := by
                        rw [hTSlSh]; exact flatIndex_4d_lt hCi hLtC hWi
                      have h2' : flatIndex [1, c, h, w] [0, ci, off' + coord, wi] < shapeProd tv.shape := by
                        rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) hWi
                      have hA1 : (⟨flatIndex tTr.shape [0, wi, ci, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                          ⟨flatIndex [1, w, c, min 128 (h - off')] [0, wi, ci, coord], h1'⟩ :=
                        Fin.ext (by dsimp only; rw [hTTrSh])
                      have hA2 : (⟨flatIndex tv.shape [0, ci, off' + coord, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                          ⟨flatIndex [1, c, h, w] [0, ci, off' + coord, wi], h2'⟩ :=
                        Fin.ext (by dsimp only; rw [hTvSh])
                      rw [hA1, hA2, hTTrData wi ci coord hWi hCi hLtC h1' hSlLt,
                        hTSlData ci coord wi hCi hLtC hWi hSlLt h2']⟩⟩)
            h 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d hw hc hh tsC (hNEC hh) (by simpa using hSumC) hShsC
        have hCatEq : tCat = y := by
          apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
          intro i h1 h2
          have hi' : i < shapeProd [1, w, c, h] := by rw [hTCatSh] at h1; exact h1
          obtain ⟨hWi, hCi, hHi, _, hFlOut⟩ := unflatten_4d_coords hw hc hh hi'
          let wi := i / (c * h); let ci := (i % (c * h)) / h; let hi := i % h
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C hi (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
          have hFltSrc : flatIndex tSrc.shape [0, wi, ci, loc] < shapeProd tSrc.shape := by
            rw [hTSrcSh]; exact flatIndex_4d_lt hWi hCi hLocLt
          have hFltTv : flatIndex tv.shape [0, ci, 0 + hi, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt hCi (by omega) hWi
          rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat wi ci hWi hCi hFltSrc hFltTv]
          have hYFlLt : flatIndex [1, w, c, h] [0, wi, ci, hi] < shapeProd y.shape := by rw [hFlOut]; exact h2
          have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt hCi hHi hWi
          have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, w, c, h] [0, wi, ci, hi], hYFlLt⟩ :=
            Fin.ext hFlOut.symm
          rw [hArgY, hYRefData wi ci hi hWi hCi hHi hYFlLt hTvFlLt]
          congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
        subst hCatEq
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, w, c, h], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
            (by simpa using hTCatSh)
        refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · exact hNoLutC nd h1 a hOp
          · rcases List.mem_singleton.mp h2 with rfl; cases hOp
        · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]

theorem emitChunkedTranspose3DCW_sim
    {baseName : String} {inVid outVid nextVid nv1 m k : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTranspose3DCW baseName inVid m k nextVid = (nv1, outVid, nds))
    (hm : 0 < m) (hk : 0 < k)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, m, k])
    (hTr : evalTranspose #[0, 2, 1] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitChunkedTranspose3DCW at hEmit
  dsimp only at hEmit
  cases hC4 : emitChunkedTransposeC4D s!"{baseName}_c4d" nextVid m 1 k k 1 #[0, 3, 2, 1] (nextVid + 1) with
  | mk nvC pairC =>
    cases pairC with
    | mk vTr trNds =>
      rw [hC4] at hEmit; dsimp only at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hP1 : shapeProd (#[1, m, 1, k] : Array Nat).toList = shapeProd tv.shape := by
        rw [hTvSh]; simp [shapeProd]
      have hPos1 : (#[1, m, 1, k] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
        match i with | 0 => simp | 1 => simp [hm] | 2 => simp | 3 => simp [hk]
      let t1 : TensorVal UInt16 := { shape := [1, m, 1, k], data := fun idx => tv.data ⟨idx.val, hP1 ▸ idx.isLt⟩ }
      have hRsh1 : evalReshape #[1, m, 1, k] tv = some t1 := by
        unfold evalReshape; rw [dite_eq_left hP1, ite_eq_left hPos1]
      obtain ⟨t2, hTr2, hT2Sh, hT2Data⟩ := evalTranspose_0321_4d hm (by omega : 0 < 1) hk t1 rfl
      have hRsh2 : evalReshape #[1, k, m] t2 = some y := by
        have hPerm3 : isValidPerm #[0, 2, 1] = true := by
          unfold isValidPerm; rw [← Array.all_toList]; rfl
        have hInv3 : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
        have hPos3 : tv.shape.all (· > 0) = true := by rw [hTvSh]; simp [hm, hk]
        have hNInPos : 0 < shapeProd tv.shape := by rw [hTvSh]; simp [shapeProd]; exact Nat.mul_pos hm hk
        have hTrSh3 : transposeShape tv.shape #[0, 2, 1] = [1, k, m] := by rw [hTvSh]; simp [transposeShape]
        have hCond3 : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == tv.shape.length &&
            tv.shape.all (· > 0)) = true := by rw [hPerm3, hPos3, hTvSh]; rfl
        unfold evalTranspose at hTr
        rw [ite_eq_left hCond3, dite_eq_left hNInPos] at hTr
        cases hTr
        have hP2 : shapeProd (#[1, k, m] : Array Nat).toList = shapeProd t2.shape := by
          rw [hT2Sh]; simp [shapeProd]
        have hPos2 : (#[1, k, m] : Array Nat).all (· > 0) = true := by
          rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
          match i with | 0 => simp | 1 => simp [hk] | 2 => simp [hm]
        unfold evalReshape; rw [dite_eq_left hP2, ite_eq_left hPos2]
        apply congrArg some
        apply tensorVal_ext_u16 (by simpa using hTrSh3.symm)
        intro i h1 h2
        have hi' : i < shapeProd [1, k, 1, m] := by simpa [shapeProd] using h1
        obtain ⟨hKi, _, hMi, _, hFl⟩ := unflatten_4d_coords hk (by omega : 0 < 1) hm hi'
        let ki := i / (1 * m); let mi := i % m
        have hKiLt : ki < k := hKi
        have hMiLt : mi < m := hMi
        have hZ : (i % (1 * m)) / m = 0 := Nat.div_eq_of_lt (by simpa [Nat.one_mul] using Nat.mod_lt i hm)
        have hEqI : flatIndex [1, k, 1, m] [0, ki, 0, mi] = i := by simpa [ki, mi, hZ, Nat.one_mul] using hFl
        have h1' : flatIndex [1, k, 1, m] [0, ki, 0, mi] < shapeProd t2.shape := by rw [hT2Sh]; exact flatIndex_4d_lt hKiLt (by omega) hMiLt
        have h2' : flatIndex [1, m, 1, k] [0, mi, 0, ki] < shapeProd t1.shape := flatIndex_4d_lt hMiLt (by omega) hKiLt
        have hArg : (⟨i, hP2 ▸ h1⟩ : Fin (shapeProd t2.shape)) = ⟨flatIndex [1, k, 1, m] [0, ki, 0, mi], h1'⟩ := Fin.ext hEqI.symm
        dsimp only
        rw [hArg, hT2Data ki 0 mi hKiLt (by omega) hMiLt h1' h2']
        dsimp only [t1]
        have hUnf3 : unflatten [1, k, m] i = [0, ki, mi] := by
          have hILtKM : i < k * m := by simpa [shapeProd] using hi'
          simp [unflatten, shapeProd, ki, mi, Nat.div_eq_of_lt hILtKM, Nat.mod_eq_of_lt hILtKM]
        have hR3 : List.range ([1, m, k] : List Nat).length = [0, 1, 2] := rfl
        have hInC : ((List.range tv.shape.length).map fun a =>
            (unflatten (transposeShape tv.shape #[0, 2, 1]) i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) =
            [0, mi, ki] := by rw [hTrSh3, hUnf3, hInv3, hTvSh, hR3]; simp
        rw [hInC]
        have hLtTv : flatIndex tv.shape [0, mi, ki] < shapeProd tv.shape := by
          rw [hTvSh]; simp [flatIndex, shapeProd]
          have : (mi + 1) * k ≤ m * k := Nat.mul_le_mul_right k hMiLt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        simp only [hLtTv, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; rw [hTvSh]; simp [flatIndex, shapeProd]
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_r4d", op := .reshape #[1, m, 1, k], inputs := #[inVid],
        outputs := #[(nextVid, { shape := #[1, m, 1, k], dtype := .fp16 })]
      }
      let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
      have hNd1 : evalNode onnxCoreQuantSem envCore r1Nd = some env1 :=
        evalSingleOutputNode_sem onnxCoreQuantSem envCore r1Nd [liftFp16Tensor tv] nextVid _ t1 rfl
          (by simp [r1Nd, lookupAll, hCore])
          (by simp [r1Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1])
          rfl
      obtain ⟨envMidTr, hNvCEq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeC4D_sim (envCore := env1) hC4 hm (by omega : 0 < 1) hk
          (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by simp [env1, Env.set]) rfl hTr2
      let env2 := Env.set envMidTr vTr (liftFp16Tensor t2)
      let r2Nd : IRNode CoreOp := {
        name := baseName, op := .reshape #[1, k, m], inputs := #[vTr],
        outputs := #[(nvC, { shape := #[1, k, m], dtype := .fp16 })]
      }
      have hYSh : y.shape = [1, k, m] := by
        unfold evalReshape at hRsh2; split at hRsh2; split at hRsh2; cases hRsh2; rfl; cases hRsh2; cases hRsh2
      have hNd2 : evalNode onnxCoreQuantSem env2 r2Nd = some (Env.set env2 nvC (liftFp16Tensor y)) :=
        evalSingleOutputNode_sem onnxCoreQuantSem env2 r2Nd [liftFp16Tensor t2] nvC _ y rfl
          (by simp [r2Nd, lookupAll, env2, Env.set])
          (by simp [r2Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
          (by simpa [r2Nd] using hYSh)
      refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro nd hnd a hOp
        rcases List.mem_append.mp hnd with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · rcases List.mem_singleton.mp h1a with rfl; cases hOp
          · exact hNoLutTr nd h1b a hOp
        · rcases List.mem_singleton.mp h2 with rfl; cases hOp
      · rw [evalNodes_append, evalNodes_append]
        change ((evalNodes onnxCoreQuantSem envCore [r1Nd]).bind
          (fun e => evalNodes onnxCoreQuantSem e trNds)).bind
          (fun e => evalNodes onnxCoreQuantSem e [r2Nd]) = some (Env.set env2 nvC (liftFp16Tensor y))
        simp [evalNodes, hNd1, hEvalTr, env2, hNd2]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrLoTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrHiTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

theorem emitChunkedTranspose3DBatched_sim
    {baseName : String} {inVid outVid nextVid nv1 h m k : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTranspose3DBatched baseName inVid h m k nextVid = (nv1, outVid, nds))
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [h, m, k])
    (hTr : evalTranspose #[0, 2, 1] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitChunkedTranspose3DBatched at hEmit
  dsimp only at hEmit
  cases hHW : emitChunkedTransposeHW s!"{baseName}_btr" nextVid h m k (nextVid + 1) with
  | mk nvC pairC =>
    cases pairC with
    | mk vTr trNds =>
      rw [hHW] at hEmit; dsimp only at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hP1 : shapeProd (#[1, h, m, k] : Array Nat).toList = shapeProd tv.shape := by
        rw [hTvSh]; simp [shapeProd]
      have hPos1 : (#[1, h, m, k] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
        match i with | 0 => simp | 1 => simp [hh] | 2 => simp [hm] | 3 => simp [hk]
      let t1 : TensorVal UInt16 := { shape := [1, h, m, k], data := fun idx => tv.data ⟨idx.val, hP1 ▸ idx.isLt⟩ }
      have hRsh1 : evalReshape #[1, h, m, k] tv = some t1 := by
        unfold evalReshape; rw [dite_eq_left hP1, ite_eq_left hPos1]
      obtain ⟨t2, hTr2, hT2Sh, hT2Data⟩ := evalTranspose_0132_4d hh hm hk t1 rfl
      have hRsh2 : evalReshape #[h, k, m] t2 = some y := by
        have hPerm3 : isValidPerm #[0, 2, 1] = true := by
          unfold isValidPerm; rw [← Array.all_toList]; rfl
        have hInv3 : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
        have hPos3 : tv.shape.all (· > 0) = true := by rw [hTvSh]; simp [hh, hm, hk]
        have hNInPos : 0 < shapeProd tv.shape := by rw [hTvSh]; simp [shapeProd]; exact Nat.mul_pos hh (Nat.mul_pos hm hk)
        have hTrSh3 : transposeShape tv.shape #[0, 2, 1] = [h, k, m] := by rw [hTvSh]; simp [transposeShape]
        have hCond3 : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == tv.shape.length &&
            tv.shape.all (· > 0)) = true := by rw [hPerm3, hPos3, hTvSh]; rfl
        unfold evalTranspose at hTr
        rw [ite_eq_left hCond3, dite_eq_left hNInPos] at hTr
        cases hTr
        have hP2 : shapeProd (#[h, k, m] : Array Nat).toList = shapeProd t2.shape := by
          rw [hT2Sh]; simp [shapeProd]
        have hPos2 : (#[h, k, m] : Array Nat).all (· > 0) = true := by
          rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
          match i with | 0 => simp [hh] | 1 => simp [hk] | 2 => simp [hm]
        unfold evalReshape; rw [dite_eq_left hP2, ite_eq_left hPos2]
        apply congrArg some
        apply tensorVal_ext_u16 (by simpa using hTrSh3.symm)
        intro i h1 h2
        have hi' : i < shapeProd [1, h, k, m] := by simpa [shapeProd] using h1
        obtain ⟨hHi, hKi, hMi, _, hFl⟩ := unflatten_4d_coords hh hk hm hi'
        let hi := i / (k * m); let ki := (i % (k * m)) / m; let mi := i % m
        have h1' : flatIndex [1, h, k, m] [0, hi, ki, mi] < shapeProd t2.shape := by
          rw [hT2Sh]; exact flatIndex_4d_lt hHi hKi hMi
        have h2' : flatIndex [1, h, m, k] [0, hi, mi, ki] < shapeProd t1.shape :=
          flatIndex_4d_lt hHi hMi hKi
        have hArg : (⟨i, hP2 ▸ h1⟩ : Fin (shapeProd t2.shape)) = ⟨flatIndex [1, h, k, m] [0, hi, ki, mi], h1'⟩ :=
          Fin.ext hFl.symm
        dsimp only
        rw [hArg, hT2Data hi ki mi hHi hKi hMi h1' h2']
        dsimp only [t1]
        have hUnf3 : unflatten [h, k, m] i = [hi, ki, mi] := by
          simp [unflatten, shapeProd, hi, ki, mi, Nat.mod_mod_of_dvd i (Nat.dvd_mul_left m k)]
        have hR3 : List.range ([h, m, k] : List Nat).length = [0, 1, 2] := rfl
        have hInC : ((List.range tv.shape.length).map fun a =>
            (unflatten (transposeShape tv.shape #[0, 2, 1]) i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) =
            [hi, mi, ki] := by rw [hTrSh3, hUnf3, hInv3, hTvSh, hR3]; simp
        rw [hInC]
        have hLtTv : flatIndex tv.shape [hi, mi, ki] < shapeProd tv.shape := by
          rw [hTvSh]
          have := flatIndex_4d_lt hHi hMi hKi
          simpa [flatIndex, shapeProd] using this
        simp only [hLtTv, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; rw [hTvSh]; simp [flatIndex, shapeProd]
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_b4d", op := .reshape #[1, h, m, k], inputs := #[inVid],
        outputs := #[(nextVid, { shape := #[1, h, m, k], dtype := .fp16 })]
      }
      let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
      have hNd1 : evalNode onnxCoreQuantSem envCore r1Nd = some env1 :=
        evalSingleOutputNode_sem onnxCoreQuantSem envCore r1Nd [liftFp16Tensor tv] nextVid _ t1 rfl
          (by simp [r1Nd, lookupAll, hCore])
          (by simp [r1Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1])
          rfl
      obtain ⟨envMidTr, hNvCEq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeHW_sim (envCore := env1) hHW hh hm hk (by omega) (by simp [env1, Env.set]) rfl hTr2
      let env2 := Env.set envMidTr vTr (liftFp16Tensor t2)
      let r2Nd : IRNode CoreOp := {
        name := baseName, op := .reshape #[h, k, m], inputs := #[vTr],
        outputs := #[(nvC, { shape := #[h, k, m], dtype := .fp16 })]
      }
      have hYSh : y.shape = [h, k, m] := by
        unfold evalReshape at hRsh2; split at hRsh2; split at hRsh2; cases hRsh2; rfl; cases hRsh2; cases hRsh2
      have hNd2 : evalNode onnxCoreQuantSem env2 r2Nd = some (Env.set env2 nvC (liftFp16Tensor y)) :=
        evalSingleOutputNode_sem onnxCoreQuantSem env2 r2Nd [liftFp16Tensor t2] nvC _ y rfl
          (by simp [r2Nd, lookupAll, env2, Env.set])
          (by simp [r2Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
          (by simpa [r2Nd] using hYSh)
      refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro nd hnd a hOp
        rcases List.mem_append.mp hnd with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · rcases List.mem_singleton.mp h1a with rfl; cases hOp
          · exact hNoLutTr nd h1b a hOp
        · rcases List.mem_singleton.mp h2 with rfl; cases hOp
      · rw [evalNodes_append, evalNodes_append]
        change ((evalNodes onnxCoreQuantSem envCore [r1Nd]).bind
          (fun e => evalNodes onnxCoreQuantSem e trNds)).bind
          (fun e => evalNodes onnxCoreQuantSem e [r2Nd]) = some (Env.set env2 nvC (liftFp16Tensor y))
        simp [evalNodes, hNd1, hEvalTr, env2, hNd2]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrLoTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrHiTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

-- ============================================================================
-- 2D Binary Operand Lifting (`liftBinaryOperand2D`)
-- ============================================================================

theorem liftBinaryOperand2D_sim
    {opName baseName inName : String} {inits : List OnnxInitSpec}
    {nextVid nv1 : Nat} {vid vid1 : ValueId} {sh sh1 : List Nat} {isConst : Bool}
    {nds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar} {tvO : TensorVal UInt16}
    (hLift : liftBinaryOperand2D opName baseName inits nextVid inName vid sh isConst =
      .ok (nv1, vid1, sh1, nds))
    (hVidLt : vid < nextVid)
    (hOnnx : onnxValEnvLookup envOnnx inName = some tvO)
    (hCore : envCore vid = some (liftFp16Tensor (if isConst then tvO else liftOnnxToCoreTensorVal tvO)))
    (hShO : tvO.shape = sh)
    (hInit : InitEnvMatch inits envOnnx)
    (hPos : sh.all (· > 0) = true) :
    ∃ envMid : Env CoreQuantScalar,
      nextVid ≤ nv1 ∧
      vid1 < nv1 ∧
      sh1 = (liftOnnxTensorVal2DTo3D tvO).shape ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid vid1 = some (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) := by
  unfold liftBinaryOperand2D at hLift
  cases hSh : sh with
  | nil =>
    rw [hSh] at hLift; cases hLift
    have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
      unfold liftOnnxTensorVal2DTo3D; split
      · rename_i _ _ h; rw [hShO, hSh] at h; cases h
      · rfl
    have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
      cases isConst
      · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
      · rfl
    rw [hCoreEq] at hCore
    exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
      rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | cons a r1 =>
    cases r1 with
    | nil =>
      rw [hSh] at hLift; cases hLift
      have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
        unfold liftOnnxTensorVal2DTo3D; split
        · rename_i _ _ h; rw [hShO, hSh] at h; cases h
        · rfl
      have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
        cases isConst
        · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
        · rfl
      rw [hCoreEq] at hCore
      exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
        rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
    | cons b r2 =>
      cases r2 with
      | cons c r3 =>
        rw [hSh] at hLift; cases hLift
        have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
          unfold liftOnnxTensorVal2DTo3D; split
          · rename_i _ _ h; rw [hShO, hSh] at h; cases h
          · rfl
        have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
          cases isConst
          · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
          · rfl
        rw [hCoreEq] at hCore
        exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
          rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
      | nil =>
        rw [hSh] at hLift hShO hPos
        have hPosAB : 0 < a ∧ 0 < b := by
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq] at hPos
          exact hPos
        have hLift3Sh : (liftOnnxTensorVal2DTo3D tvO).shape = [1, a, b] := by
          unfold liftOnnxTensorVal2DTo3D; split
          · rename_i m k hEq; rw [hShO] at hEq; injection hEq with h1 h2; injection h2 with h3 _; subst h1 h3; rfl
          · rename_i hC; exact absurd hShO (hC a b)
        cases isConst with
        | true =>
          dsimp only at hLift
          cases hSp : lookupOnnxInitSpec inits inName with
          | none => simp [hSp] at hLift
          | some spec =>
            simp only [hSp] at hLift
            rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
            have hSpecOnnx := hInit inName spec hSp
            have hTvEq : tvO = { shape := spec.shape, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 } :=
              Option.some.inj (hOnnx.symm.trans hSpecOnnx)
            have hSpSh : spec.shape = [a, b] := by
              have : tvO.shape = spec.shape := by rw [hTvEq]
              exact this.symm.trans hShO
            have hSz3 : spec.fp16Bytes.size = 2 * shapeProd [1, a, b] := by
              have hSz := spec.bytesSize
              rw [hSpSh] at hSz
              simpa [shapeProd] using hSz
            have hPos3 : ([1, a, b] : List Nat).all (· > 0) = true := by
              simp [hPosAB.1, hPosAB.2]
            let tvC : TensorVal UInt16 := { shape := [1, a, b], data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 }
            have hEvalC : evalNode onnxCoreQuantSem envCore {
                name := s!"{baseName}_c3d", op := .const (.fp16 spec.fp16Bytes),
                inputs := #[], outputs := #[(nextVid, { shape := #[1, a, b], dtype := .fp16 })]
              } = some (Env.set envCore nextVid (liftFp16Tensor tvC)) :=
              evalCoreConstNode_sim envCore s!"{baseName}_c3d" spec.fp16Bytes [1, a, b] nextVid hPos3 hSz3
            have hTvCEq : tvC = liftOnnxTensorVal2DTo3D tvO := by
              apply tensorVal_ext_u16 hLift3Sh.symm
              intro i h1 h2
              have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [tvC, shapeProd] using h1
              rw [liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2']
              generalize hTvGen : tvO = tvG at hTvEq h2' ⊢
              subst hTvEq; rfl
            refine ⟨Env.set envCore nextVid (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)),
              Nat.le_succ _, Nat.lt_succ_self _, hLift3Sh.symm, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx c hOp; rcases List.mem_singleton.mp hx with rfl; cases hOp
            · unfold evalNodes; rw [hEvalC, hTvCEq]; rfl
            · simp [Env.set]
            · intro v hv; simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)]
            · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLift hCore
          by_cases hGe : (a >= 2 && b >= 1) = true
          · simp only [hGe, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLift
            rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
            have hLiftEq : liftOnnxToCoreTensorVal tvO = liftOnnxTensorVal2DTo3D tvO := by
              apply tensorVal_ext_u16
              · rw [liftOnnxToCoreTensorVal_shape, hShO, hLift3Sh]; simp [onnxShapeToCoreShape, hGe]
              · intro i h1 h2
                have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [hLift3Sh, shapeProd] using h2
                rw [liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2']; rfl
            rw [hLiftEq] at hCore
            exact ⟨envCore, Nat.le_refl _, hVidLt, hLift3Sh.symm, (fun _ h => by cases h),
              rfl, hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          · have hGeF : (a >= 2 && b >= 1) = false := Bool.eq_false_iff.mpr hGe
            simp only [hGeF, Bool.false_eq_true, ↓reduceIte] at hLift
            cases hEmit : emitReshapeBridged s!"{baseName}_r3d" vid (onnxShapeToCoreShape [a, b]) [1, a, b] nextVid with
            | mk nvR pairR =>
              cases pairR with
              | mk outVidR ndsR =>
                rw [hEmit] at hLift
                dsimp only at hLift
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLift
                rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
                have hSelf : liftOnnxToCoreTensorVal tvO = tvO :=
                  liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO]; simp [onnxShapeToCoreShape, hGeF])
                rw [hSelf] at hCore
                have hTvCoreSh : tvO.shape = onnxShapeToCoreShape [a, b] := by
                  rw [hShO]; simp [onnxShapeToCoreShape, hGeF]
                have hRsh : evalReshape #[1, a, b] tvO = some (liftOnnxTensorVal2DTo3D tvO) := by
                  unfold evalReshape
                  have hProd : shapeProd (#[1, a, b] : Array Nat).toList = shapeProd tvO.shape := by
                    rw [hShO]; simp [shapeProd]
                  have hPosArr : (#[1, a, b] : Array Nat).all (· > 0) = true := by
                    rw [Array.all_eq_true]; intro i hi
                    have : i < 3 := hi
                    match i with | 0 => simp | 1 => simp [hPosAB.1] | 2 => simp [hPosAB.2]
                  rw [dite_eq_left hProd, ite_eq_left hPosArr]
                  congr 1
                  apply tensorVal_ext_u16 hLift3Sh.symm
                  intro i h1 h2
                  have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [shapeProd] using h1
                  exact (liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2').symm
                obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalNds, hFrLo, hFrHi⟩ :=
                  emitReshapeBridged_sim hEmit hVidLt hCore hTvCoreSh hRsh
                refine ⟨Env.set envMid outVidR (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)),
                  by rw [hNvEq]; exact Nat.le_succ_of_le hLeOut,
                  by rw [hNvEq]; exact Nat.lt_succ_self _,
                  hLift3Sh.symm, hNoLut, hEvalNds, ?_, ?_, ?_⟩
                · simp [Env.set]
                · intro v hv
                  simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR)]
                  exact hFrLo v hv
                · intro v hv
                  simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR)]
                  exact hFrHi v (by omega)

-- ============================================================================
-- Constant Materialization (`materializeConstAsActivation`)
-- ============================================================================

private theorem evalConcat_pair_split_flat (bytes : ByteArray)
    (ax n stride : Nat) (sh0 sh1 outSh : List Nat)
    (hn : 2 ≤ n) (hStride : 0 < stride) (hSz : bytes.size = 2 * (n * stride))
    (hAxLt : ax < sh0.length) (hSh1Len : sh1.length = sh0.length)
    (hPos0 : sh0.all (· > 0) = true) (hPos1 : sh1.all (· > 0) = true)
    (hSh0Ax : sh0.getD ax 0 = 1) (hSh1Ax : sh1.getD ax 0 = n - 1)
    (hCompatAxes : ∀ i < sh0.length, i ≠ ax → sh1.getD i 0 = sh0.getD i 0)
    (hOutSh : ((List.range sh0.length).map fun i => if i == ax then n else sh0.getD i 0) = outSh)
    (hProd0 : shapeProd sh0 = stride) (hProd1 : shapeProd sh1 = (n - 1) * stride)
    (hProdOut : shapeProd outSh = n * stride)
    (hCoordAx : ∀ i, i < n * stride → (unflatten outSh i).getD ax 0 = i / stride)
    (hFl0 : ∀ i, i < stride →
      flatIndex sh0 ((List.range sh0.length).map fun j =>
        if j == ax then 0 else (unflatten outSh i).getD j 0) = i)
    (hFl1 : ∀ i, stride ≤ i → i < n * stride →
      flatIndex sh1 ((List.range sh0.length).map fun j =>
        if j == ax then i / stride - 1 else (unflatten outSh i).getD j 0) = i - stride) :
    let mid := 2 * stride
    let t0 : TensorVal UInt16 := {
      shape := sh0
      data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000
    }
    let t1 : TensorVal UInt16 := {
      shape := sh1
      data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000
    }
    let tFull : TensorVal UInt16 := {
      shape := outSh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    evalConcat ax [t0, t1] = some tFull := by
  intro mid t0 t1 tFull
  have hN0Pos : 0 < shapeProd t0.shape := by rw [show t0.shape = sh0 from rfl, hProd0]; exact hStride
  have hCompat : ([t0, t1].all fun t =>
      t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      show t0.shape = sh0 from rfl, show t1.shape = sh1 from rfl]
    refine ⟨⟨⟨beq_self_eq_true _, hPos0⟩, List.all_eq_true.mpr fun i _ => by simp⟩,
      ⟨⟨beq_iff_eq.mpr hSh1Len, hPos1⟩, List.all_eq_true.mpr fun i hi => ?_⟩⟩
    by_cases hEq : i = ax
    · simp [hEq]
    · simp only [Bool.or_eq_true, beq_iff_eq]
      exact Or.inr (hCompatAxes i (List.mem_range.mp hi) hEq)
  have hSum : [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0 = n := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, show t0.shape = sh0 from rfl,
      show t1.shape = sh1 from rfl, hSh0Ax, hSh1Ax]; omega
  have hOutSh' : ((List.range t0.shape.length).map fun i =>
      if i == ax then [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0
      else t0.shape.getD i 0) = outSh := by
    rw [hSum]; exact hOutSh
  have hCond1 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
    simp [show t0.shape = sh0 from rfl, hPos0, show ¬(ax ≥ sh0.length) by omega]
  unfold evalConcat
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext_u16 hOutSh'
  intro i h1 h2
  have hiLt : i < n * stride := by rwa [show tFull.shape = outSh from rfl, hProdOut] at h2
  have hMidLe : mid ≤ bytes.size := by
    have : 1 * stride ≤ n * stride := Nat.mul_le_mul_right stride (by omega)
    omega
  dsimp only
  have hUnfEq : unflatten ((List.range t0.shape.length).map fun j =>
      if j == ax then [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0
      else t0.shape.getD j 0) i = unflatten outSh i := by rw [hOutSh']
  rw [hUnfEq, hCoordAx i hiLt]
  by_cases hRow0 : i / stride < 1
  · have hRowEq : i / stride = 0 := Nat.lt_one_iff.mp hRow0
    have hILtS : i < stride := by
      have := Nat.div_add_mod i stride; rw [hRowEq, Nat.mul_zero, Nat.zero_add] at this
      have := Nat.mod_lt i hStride; omega
    have hCL : concatLookup ax [t0, t1] (i / stride) = some (t0, 0) := by
      rw [hRowEq]; unfold concatLookup; rw [show t0.shape = sh0 from rfl, hSh0Ax]; rfl
    rw [hCL]; dsimp only
    have hFl := hFl0 i hILtS
    have hFlLt : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == ax then 0 else (unflatten outSh i).getD j 0) < shapeProd t0.shape := by
      rw [show t0.shape = sh0 from rfl, hFl, hProd0]; exact hILtS
    simp only [hFlLt, ↓reduceDIte]
    change (f16BytesToWords (bytes.extract 0 mid)).getD (flatIndex sh0 _) 0x0000 =
      (f16BytesToWords bytes).getD i 0x0000
    rw [hFl]
    simpa using f16BytesToWords_extract_getD bytes 0 mid i (by omega) hMidLe (by omega)
  · have hRowGe : 1 ≤ i / stride := by omega
    have hRowLt : i / stride < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hSubLt : i / stride - 1 < n - 1 := by omega
    have hCL : concatLookup ax [t0, t1] (i / stride) = some (t1, i / stride - 1) := by
      unfold concatLookup
      have h0F : ¬(i / stride < t0.shape.getD ax 0) := by rw [show t0.shape = sh0 from rfl, hSh0Ax]; omega
      rw [ite_eq_right h0F]
      unfold concatLookup
      have h1T : i / stride - t0.shape.getD ax 0 < t1.shape.getD ax 0 := by
        rw [show t0.shape = sh0 from rfl, show t1.shape = sh1 from rfl, hSh0Ax, hSh1Ax]; omega
      rw [ite_eq_left h1T]
      simp only [show t0.shape = sh0 from rfl, hSh0Ax]
    rw [hCL]; dsimp only
    have hILe : stride ≤ i := by
      have := Nat.div_add_mod i stride
      have h1 : 1 * stride ≤ (i / stride) * stride := Nat.mul_le_mul_right stride hRowGe
      rw [Nat.mul_comm] at this; omega
    have hFl := hFl1 i hILe hiLt
    have hFlLt : flatIndex t1.shape ((List.range t0.shape.length).map fun j =>
        if j == ax then i / stride - 1 else (unflatten outSh i).getD j 0) < shapeProd t1.shape := by
      rw [show t1.shape = sh1 from rfl, show t0.shape = sh0 from rfl, hFl, hProd1]
      have hSubM : (n - 1) * stride = n * stride - stride := by rw [Nat.sub_mul, Nat.one_mul]
      rw [hSubM]; omega
    simp only [hFlLt, ↓reduceDIte]
    change (f16BytesToWords (bytes.extract mid bytes.size)).getD (flatIndex sh1 _) 0x0000 =
      (f16BytesToWords bytes).getD i 0x0000
    rw [hFl]
    have hEq := f16BytesToWords_extract_getD bytes mid bytes.size (i - stride) (by omega) (Nat.le_refl _) (by omega)
    have hAdd : mid / 2 + (i - stride) = i := by simp only [mid]; omega
    rwa [hAdd] at hEq

private theorem evalSlice_of_dup_axis1 (t0 : TensorVal UInt16)
    (sh dupSh : List Nat) (beg en st : Array Nat) (c : Nat)
    (hSh : t0.shape = sh) (hc : 0 < c)
    (hProd0 : shapeProd sh = c) (hProdDup : shapeProd dupSh = 2 * c)
    (hPos0 : sh.all (· > 0) = true) (hPosDup : dupSh.all (· > 0) = true)
    (hAxLt : 1 < sh.length) (hSh1 : sh.getD 1 0 = 1)
    (hOutSh : ((List.range sh.length).map fun i => if i == 1 then 2 else sh.getD i 0) = dupSh)
    (hValid : validSliceParams dupSh beg en st = true)
    (hSlSh : sliceShape dupSh beg en st = sh)
    (hUnfDup : ∀ i, i < c → (unflatten dupSh i).getD 1 0 = 0 ∧
      flatIndex sh ((List.range sh.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) = i)
    (hUnfSl : ∀ i, i < c →
      flatIndex dupSh ((List.range dupSh.length).map fun j =>
        beg.getD j 0 + (unflatten sh i).getD j 0 * st.getD j 0) = i) :
    ∃ tDup : TensorVal UInt16,
      evalConcat 1 [t0, t0] = some tDup ∧
      tDup.shape = dupSh ∧
      evalSlice beg en st tDup = some t0 := by
  have hN0Pos : 0 < shapeProd t0.shape := by rw [hSh, hProd0]; exact hc
  have hCompat : ([t0, t0].all fun t =>
      t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    simp [hSh, hPos0]
  have hCond1 : (decide (1 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
    simp [hSh, hPos0, show ¬(1 ≥ sh.length) by omega]
  have hSum : [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0 = 2 := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hSh, hSh1]
  have hOutSh' : ((List.range t0.shape.length).map fun i =>
      if i == 1 then [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else t0.shape.getD i 0) = dupSh := by
    rw [hSum, hSh]; exact hOutSh
  have hCat : ∃ tDup : TensorVal UInt16,
      evalConcat 1 [t0, t0] = some tDup ∧
      tDup.shape = dupSh ∧
      ∀ (i : Nat) (h1 : i < shapeProd tDup.shape) (h2 : i < shapeProd t0.shape),
        tDup.data ⟨i, h1⟩ = t0.data ⟨i, h2⟩ := by
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh', fun i h1 h2 => ?_⟩
    have hiLt : i < c := by rwa [hSh, hProd0] at h2
    obtain ⟨hG1, hFl⟩ := hUnfDup i hiLt
    dsimp only
    have hUnfEq : unflatten ((List.range t0.shape.length).map fun j =>
        if j == 1 then [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD j 0) i = unflatten dupSh i := by rw [hOutSh']
    rw [hUnfEq, hG1]
    have h0Lt : (0 : Nat) < t0.shape.getD 1 0 := by rw [hSh, hSh1]; omega
    simp only [concatLookup, h0Lt, ↓reduceIte]
    have hFl' : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) = i := by rw [hSh]; exact hFl
    have hFlLt : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) < shapeProd t0.shape := hFl'.symm ▸ h2
    simp only [hFlLt, ↓reduceDIte]
    congr 1; exact Fin.ext hFl'
  obtain ⟨tDup, hCatEq, hDupSh, hDupData⟩ := hCat
  refine ⟨tDup, hCatEq, hDupSh, ?_⟩
  have hNDupPos : 0 < shapeProd tDup.shape := by rw [hDupSh, hProdDup]; omega
  unfold evalSlice
  simp only [hDupSh, hValid, hPosDup, Bool.and_self, ↓reduceIte,
    dite_eq_left (show 0 < shapeProd dupSh by rw [hProdDup]; omega)]
  congr 1
  apply tensorVal_ext_u16 (by dsimp only; rw [hDupSh, hSlSh, hSh])
  intro i h1 h2
  have hiLt : i < c := by rwa [hSh, hProd0] at h2
  have hFl := hUnfSl i hiLt
  have hiDup : i < shapeProd tDup.shape := by rw [hDupSh, hProdDup]; omega
  dsimp only
  have hFl' : flatIndex dupSh ((List.range dupSh.length).map fun j =>
      beg.getD j 0 + (unflatten (sliceShape dupSh beg en st) i).getD j 0 * st.getD j 0) = i := by
    rw [hSlSh]; exact hFl
  have hFlLt : flatIndex dupSh ((List.range dupSh.length).map fun j =>
      beg.getD j 0 + (unflatten (sliceShape dupSh beg en st) i).getD j 0 * st.getD j 0) < shapeProd dupSh := by
    rw [hFl', hProdDup]; omega
  rw [dite_eq_left hFlLt]
  rw [show (⟨flatIndex dupSh _, _⟩ : Fin (shapeProd tDup.shape)) = ⟨i, hiDup⟩ from Fin.ext hFl']
  exact hDupData i hiDup h2

private theorem emitSplitConstConcat_sim
    {baseName catName : String} {bytes : ByteArray} {mid axis nextVid : Nat}
    {sh0 sh1 outSh : List Nat} {envCore : Env CoreQuantScalar}
    (hPos0 : sh0.all (· > 0) = true) (hPos1 : sh1.all (· > 0) = true)
    (hSz0 : (bytes.extract 0 mid).size = 2 * shapeProd sh0)
    (hSz1 : (bytes.extract mid bytes.size).size = 2 * shapeProd sh1)
    (hCat :
      let t0 : TensorVal UInt16 := { shape := sh0, data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 }
      let t1 : TensorVal UInt16 := { shape := sh1, data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
      let tFull : TensorVal UInt16 := { shape := outSh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
      evalConcat axis [t0, t1] = some tFull) :
    let tFull : TensorVal UInt16 := { shape := outSh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    let nds := emitSplitConstConcat baseName bytes mid sh0.toArray sh1.toArray outSh.toArray catName axis nextVid
    ∃ envMid : Env CoreQuantScalar,
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid (nextVid + 2) (liftFp16Tensor tFull) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nextVid + 3 ≤ v → envMid v = envCore v) ∧
      envMid (nextVid + 2) = some (liftFp16Tensor tFull) := by
  intro tFull nds
  let t0 : TensorVal UInt16 := { shape := sh0, data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 }
  let t1 : TensorVal UInt16 := { shape := sh1, data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
  have hE0 := evalCoreConstNode_sim envCore s!"{baseName}_c0" (bytes.extract 0 mid) sh0 nextVid hPos0 hSz0
  let env1 := Env.set envCore nextVid (liftFp16Tensor t0)
  have hE1 := evalCoreConstNode_sim env1 s!"{baseName}_c1" (bytes.extract mid bytes.size) sh1 (nextVid + 1) hPos1 hSz1
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t1)
  have hCatL : evalConcat axis [liftFp16Tensor t0, liftFp16Tensor t1] = some (liftFp16Tensor tFull) := by
    change evalConcat axis ([t0, t1].map liftFp16Tensor) = _; rw [evalConcat_lift, hCat]; rfl
  let catNd : IRNode CoreOp := {
    name := catName, op := .concat axis, inputs := #[nextVid, nextVid + 1],
    outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
  }
  have hE2 : evalNode onnxCoreQuantSem env2 catNd = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tFull)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 catNd [liftFp16Tensor t0, liftFp16Tensor t1] (nextVid + 2) _ tFull rfl
      (by simp [catNd, lookupAll, env2, env1, Env.set, beq_false_of_ne (by omega : nextVid ≠ nextVid + 1)])
      (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, hCatL]) (by simp [tFull])
  refine ⟨Env.set env2 (nextVid + 2) (liftFp16Tensor tFull), ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
  · intro x hx a hOp; simp only [nds, emitSplitConstConcat, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases hOp
  · dsimp only [nds, emitSplitConstConcat]
    unfold evalNodes; rw [hE0]; dsimp only; unfold evalNodes; rw [hE1]; dsimp only; unfold evalNodes; rw [hE2]; rfl
  · funext v; unfold Env.set; by_cases hv : v = nextVid + 2 <;> simp [hv]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem emitDupSliceConst_sim
    {baseName : String} {bytes : ByteArray} {nextVid : Nat}
    {sh dupSh : List Nat} {beg en st : Array Nat} {envCore : Env CoreQuantScalar}
    (hPos : sh.all (· > 0) = true) (hSz : bytes.size = 2 * shapeProd sh)
    (hDup :
      let tv : TensorVal UInt16 := { shape := sh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
      ∃ tDup : TensorVal UInt16,
        evalConcat 1 [tv, tv] = some tDup ∧ tDup.shape = dupSh ∧ evalSlice beg en st tDup = some tv) :
    let tv : TensorVal UInt16 := { shape := sh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    let nds := emitDupSliceConst baseName bytes sh.toArray dupSh.toArray beg en st nextVid
    ∃ envMid : Env CoreQuantScalar,
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid (nextVid + 2) (liftFp16Tensor tv) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nextVid + 3 ≤ v → envMid v = envCore v) ∧
      envMid (nextVid + 2) = some (liftFp16Tensor tv) := by
  intro tv nds
  have hE0 := evalCoreConstNode_sim envCore s!"{baseName}_c0" bytes sh nextVid hPos hSz
  let env1 := Env.set envCore nextVid (liftFp16Tensor tv)
  obtain ⟨tDup, hCatEq, hDupSh, hSlEq⟩ := hDup
  have hCatL : evalConcat 1 [liftFp16Tensor tv, liftFp16Tensor tv] = some (liftFp16Tensor tDup) := by
    change evalConcat 1 ([tv, tv].map liftFp16Tensor) = _; rw [evalConcat_lift, hCatEq]; rfl
  let catNd : IRNode CoreOp := {
    name := s!"{baseName}_dup", op := .concat 1, inputs := #[nextVid, nextVid],
    outputs := #[(nextVid + 1, { shape := dupSh.toArray, dtype := .fp16 })]
  }
  have hE1 : evalNode onnxCoreQuantSem env1 catNd = some (Env.set env1 (nextVid + 1) (liftFp16Tensor tDup)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 catNd [liftFp16Tensor tv, liftFp16Tensor tv] (nextVid + 1) _ tDup rfl
      (by simp [catNd, lookupAll, env1, Env.set]) (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, hCatL])
      (by simpa using hDupSh)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tDup)
  have hSlL : evalSlice beg en st (liftFp16Tensor tDup) = some (liftFp16Tensor tv) := by
    rw [evalSlice_lift, hSlEq]; rfl
  let slNd : IRNode CoreOp := {
    name := s!"{baseName}_mat", op := .slice beg en st, inputs := #[nextVid + 1],
    outputs := #[(nextVid + 2, { shape := sh.toArray, dtype := .fp16 })]
  }
  have hE2 : evalNode onnxCoreQuantSem env2 slNd = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tv)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 slNd [liftFp16Tensor tDup] (nextVid + 2) _ tv rfl
      (by simp [slNd, lookupAll, env2, Env.set]) (by simp [slNd, onnxCoreQuantSem, mkCoreSemantics, hSlL])
      (by simp [tv])
  refine ⟨Env.set env2 (nextVid + 2) (liftFp16Tensor tv), ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
  · intro x hx a hOp; simp only [nds, emitDupSliceConst, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases hOp
  · dsimp only [nds, emitDupSliceConst]
    unfold evalNodes; rw [hE0]; dsimp only; unfold evalNodes; rw [hE1]; dsimp only; unfold evalNodes; rw [hE2]; rfl
  · funext v; unfold Env.set; by_cases hv : v = nextVid + 2 <;> simp [hv]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem except_ite_throw_else_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {a : α}
    (h : (if c = true then throw msg else k) = Except.ok a) : c = false ∧ k = Except.ok a := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

theorem materializeConstAsActivation_sim
    {baseName : String} {bytes : ByteArray} {targetSh : List Nat}
    {nextVid nv1 : Nat} {outVid : ValueId} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar}
    (hMat : materializeConstAsActivation baseName bytes targetSh nextVid = .ok (nv1, outVid, nds)) :
    let tv : TensorVal UInt16 := {
      shape := targetSh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      targetSh.all (· > 0) = true ∧
      bytes.size = 2 * shapeProd targetSh ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid outVid (liftFp16Tensor tv) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      envMid outVid = some (liftFp16Tensor tv) := by
  intro tv
  have hCat4d1 : ∀ (h r c : Nat), 2 ≤ h → 0 < r → 0 < c → bytes.size = 2 * (h * (r * c)) →
      let mid := 2 * (r * c)
      evalConcat 1 [
        { shape := [1, 1, r, c], data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 },
        { shape := [1, h - 1, r, c], data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
      ] = some { shape := [1, h, r, c], data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 } := by
    intro h r c hh hr hc hSz
    refine evalConcat_pair_split_flat bytes 1 h (r * c) [1, 1, r, c] [1, h - 1, r, c] [1, h, r, c]
      hh (Nat.mul_pos hr hc) hSz (by simp) rfl (by simp [hr, hc]) (by simp [show 0 < h - 1 by omega, hr, hc])
      rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => contradiction | 2 => rfl | 3 => rfl)
      (by simp [List.range, List.range.loop])
      (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
      (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
      (fun i hi => by
        have hLt : i < h * (r * c) := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega)
        have hDM2 : ((i % (r * c)) / c) * c + (i % (r * c)) % c = i % (r * c) := by
          have := Nat.div_add_mod (i % (r * c)) c; rw [Nat.mul_comm] at this; exact this
        have hModC : (i % (r * c)) % c = i % c := Nat.mod_mul_left_mod i r c
        have hMod : i % (r * c) = i := Nat.mod_eq_of_lt hi
        simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
        rw [← hModC, hDM2, hMod])
      (fun i hiGe hiLt => by
        have hDM2 : ((i % (r * c)) / c) * c + (i % (r * c)) % c = i % (r * c) := by
          have := Nat.div_add_mod (i % (r * c)) c; rw [Nat.mul_comm] at this; exact this
        have hModC : (i % (r * c)) % c = i % c := Nat.mod_mul_left_mod i r c
        have hDM1 : (i / (r * c)) * (r * c) + i % (r * c) = i := by
          have := Nat.div_add_mod i (r * c); rw [Nat.mul_comm] at this; exact this
        have hHGe : 1 ≤ i / (r * c) := (Nat.le_div_iff_mul_le (Nat.mul_pos hr hc)).mpr (by omega)
        have hSM : (i / (r * c) - 1) * (r * c) = (i / (r * c)) * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
        have h1 : 1 * (r * c) ≤ (i / (r * c)) * (r * c) := Nat.mul_le_mul_right (r * c) hHGe
        simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
        rw [hSM, ← hModC, hDM2]; omega)
  unfold materializeConstAsActivation at hMat
  split at hMat
  · -- [1, r, c]
    rename_i r c
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (r * c) := hBadF.2
    have hPosT : ([1, r, c] : List Nat).all (· > 0) = true := by simp [hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [1, r, c] := by simpa [shapeProd] using hSz
    by_cases hR2 : r ≥ 2
    · simp only [hR2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hMidLe : 2 * c ≤ bytes.size := by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega
      have hCat := evalConcat_pair_split_flat bytes 1 r c [1, 1, c] [1, r - 1, c] [1, r, c]
        hR2 hcPos hSz (by simp) rfl (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
        rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => contradiction | 2 => rfl)
        (by simp [List.range, List.range.loop])
        (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
        (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
        (fun i hi => by
          have hLt : i < r * c := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega)
          simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt,
            Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hi])
        (fun i hiGe hiLt => by
          have hDM : (i / c) * c + i % c = i := by have := Nat.div_add_mod i c; rw [Nat.mul_comm] at this; exact this
          have hRGe : 1 ≤ i / c := (Nat.le_div_iff_mul_le hcPos).mpr (by omega)
          have h1 : 1 * c ≤ (i / c) * c := Nat.mul_le_mul_right c hRGe
          have hSM : (i / c - 1) * c = (i / c) * c - c := by rw [Nat.sub_mul, Nat.one_mul]
          simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
          rw [hSM]; omega)
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
        (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
        (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
        (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have : (r - 1) * c = r * c - c := by rw [Nat.sub_mul, Nat.one_mul]
            omega) hCat
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
    · have hR1 : r = 1 := by omega
      subst hR1
      simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte, emitDupSliceConst, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hDup := evalSlice_of_dup_axis1 tv [1, 1, c] [1, 2, c] #[0, 0, 0] #[1, 1, c] #[1, 1, 1] c
        rfl hcPos (by simp [shapeProd]) (by simp [shapeProd]) hPosT (by simp [hcPos]) (by simp) rfl
        (by simp [List.range, List.range.loop])
        (by unfold validSliceParams; simp [List.range, List.range.loop, hcPos])
        (by unfold sliceShape sliceAxisDim; simp [List.range, List.range.loop, Nat.not_le.mpr hcPos])
        (fun i hi => by
          have hUnf : unflatten [1, 2, c] i = [0, 0, i] := by
            simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt (by omega : i < 2 * c),
              Nat.mod_eq_of_lt (by omega : i < 2 * c), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.div_one]
          rw [hUnf]; exact ⟨rfl, by simp [List.range, List.range.loop, flatIndex, shapeProd]⟩)
        (fun i hi => by
          have hUnf : unflatten [1, 1, c] i = [0, 0, i] := by
            simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
          rw [hUnf]; simp [List.range, List.range.loop, flatIndex, shapeProd])
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ :=
        emitDupSliceConst_sim (envCore := envCore) hPosT hSzT hDup
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
  · -- [h, r, c] with h >= 2
    rename_i h r c hNot1
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hh2 : 2 ≤ h := hBadF.1.1.1
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1.2
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (h * (r * c)) := hBadF.2
    have hPosT : ([h, r, c] : List Nat).all (· > 0) = true := by simp [show 0 < h by omega, hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [h, r, c] := by simpa [shapeProd] using hSz
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hMidLe : 2 * (r * c) ≤ bytes.size := by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega
    let t4 : TensorVal UInt16 := { shape := [1, h, r, c], data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    obtain ⟨env3, hNoLut3, hEv3, _, hLo3, hHi3, hOut3⟩ := emitSplitConstConcat_sim
      (baseName := baseName) (catName := s!"{baseName}_cat4") (nextVid := nextVid) (envCore := envCore)
      (by simp [hrPos, hcPos]) (by simp [show 0 < h - 1 by omega, hrPos, hcPos])
      (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
      (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
          have : (h - 1) * (r * c) = h * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
          omega)
      (hCat4d1 h r c hh2 hrPos hcPos hSz)
    have hRsh : evalReshape #[h, r, c] t4 = some tv := by
      unfold evalReshape
      have hProd : shapeProd (#[h, r, c] : Array Nat).toList = shapeProd t4.shape := by simp [t4, shapeProd]
      have hPosArr : (#[h, r, c] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
        match i with | 0 => simp [show 0 < h by omega] | 1 => simp [hrPos] | 2 => simp [hcPos]
      rw [dite_eq_left hProd, ite_eq_left hPosArr]
    let rshNd : IRNode CoreOp := {
      name := s!"{baseName}_mat", op := .reshape #[h, r, c], inputs := #[nextVid + 2],
      outputs := #[(nextVid + 3, { shape := #[h, r, c], dtype := .fp16 })]
    }
    have hE3 : evalNode onnxCoreQuantSem env3 rshNd = some (Env.set env3 (nextVid + 3) (liftFp16Tensor tv)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env3 rshNd [liftFp16Tensor t4] (nextVid + 3) _ tv rfl
        (by simp [rshNd, lookupAll, t4, hOut3])
        (by simp [rshNd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_lift, hRsh]) rfl
    refine ⟨Env.set env3 (nextVid + 3) (liftFp16Tensor tv), rfl, by omega, hPosT, hSzT, ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
    · intro x hx a hOp
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hNoLut3 x hx1 a hOp
      · rcases List.mem_singleton.mp hx2 with rfl; cases hOp
    · rw [evalNodes_append, hEv3]
      simp only [Option.bind_some, evalNodes]
      dsimp only [rshNd] at hE3
      rw [hE3]
    · funext v; unfold Env.set; by_cases hv : v = nextVid + 3 <;> simp [hv]
    · intro v hv; simp only [Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 3)]; exact hLo3 v hv
    · intro v hv; simp only [Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 3)]; exact hHi3 v (by omega)
  · -- [1, h, r, c]
    rename_i h r c
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hhPos : 0 < h := Nat.pos_of_ne_zero hBadF.1.1.1
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1.2
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (h * (r * c)) := hBadF.2
    have hPosT : ([1, h, r, c] : List Nat).all (· > 0) = true := by simp [hhPos, hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [1, h, r, c] := by simpa [shapeProd] using hSz
    by_cases hH2 : h ≥ 2
    · simp only [hH2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hMidLe : 2 * (r * c) ≤ bytes.size := by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
        (by simp [hrPos, hcPos]) (by simp [show 0 < h - 1 by omega, hrPos, hcPos])
        (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
        (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have : (h - 1) * (r * c) = h * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
            omega)
        (hCat4d1 h r c hH2 hrPos hcPos hSz)
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
    · have hH1 : h = 1 := by omega
      subst hH1
      simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte] at h1
      by_cases hR2 : r ≥ 2
      · simp only [hR2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        have hSzRC : bytes.size = 2 * (r * c) := by simpa using hSz
        have hMidLe : 2 * c ≤ bytes.size := by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega
        have hCat := evalConcat_pair_split_flat bytes 2 r c [1, 1, 1, c] [1, 1, r - 1, c] [1, 1, r, c]
          hR2 hcPos hSzRC (by simp) rfl (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
          rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => rfl | 2 => contradiction | 3 => rfl)
          (by simp [List.range, List.range.loop])
          (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
          (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
          (fun i hi => by
            have hLt : i < r * c := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega)
            simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt,
              Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hi])
          (fun i hiGe hiLt => by
            have hDM : (i / c) * c + i % c = i := by have := Nat.div_add_mod i c; rw [Nat.mul_comm] at this; exact this
            have hRGe : 1 ≤ i / c := (Nat.le_div_iff_mul_le hcPos).mpr (by omega)
            have h1 : 1 * c ≤ (i / c) * c := Nat.mul_le_mul_right c hRGe
            have hSM : (i / c - 1) * c = (i / c) * c - c := by rw [Nat.sub_mul, Nat.one_mul]
            simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
            rw [hSM]; omega)
        obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
          (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
          (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
          (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have : (r - 1) * c = r * c - c := by rw [Nat.sub_mul, Nat.one_mul]
              omega) hCat
        exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
      · have hR1 : r = 1 := by omega
        subst hR1
        simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte, emitDupSliceConst, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        have hDup := evalSlice_of_dup_axis1 tv [1, 1, 1, c] [1, 2, 1, c] #[0, 0, 0, 0] #[1, 1, 1, c] #[1, 1, 1, 1] c
          rfl hcPos (by simp [shapeProd]) (by simp [shapeProd]) hPosT (by simp [hcPos]) (by simp) rfl
          (by simp [List.range, List.range.loop])
          (by unfold validSliceParams; simp [List.range, List.range.loop, hcPos])
          (by unfold sliceShape sliceAxisDim; simp [List.range, List.range.loop, Nat.not_le.mpr hcPos])
          (fun i hi => by
            have hUnf : unflatten [1, 2, 1, c] i = [0, 0, 0, i] := by
              simp [unflatten, shapeProd, Nat.div_eq_of_lt (by omega : i < 2 * c),
                Nat.mod_eq_of_lt (by omega : i < 2 * c), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
            rw [hUnf]; exact ⟨rfl, by simp [List.range, List.range.loop, flatIndex, shapeProd]⟩)
          (fun i hi => by
            have hUnf : unflatten [1, 1, 1, c] i = [0, 0, 0, i] := by
              simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
            rw [hUnf]; simp [List.range, List.range.loop, flatIndex, shapeProd])
        obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ :=
          emitDupSliceConst_sim (envCore := envCore) hPosT hSzT hDup
        exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
  · cases hMat

-- ============================================================================
-- Generalized `Concat` Helpers
-- ============================================================================

inductive PairwiseRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PairwiseRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → PairwiseRel R as bs → PairwiseRel R (a :: as) (b :: bs)

private theorem PairwiseRel.imp {α β : Type} {R S : α → β → Prop}
    (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β} (hp : PairwiseRel R as bs) :
    PairwiseRel S as bs := by
  induction hp with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

private theorem foldl_add_shape_map (ax : Nat) (ts : List (TensorVal UInt16)) (acc : Nat) :
    ts.foldl (fun a t => a + t.shape.getD ax 0) acc =
      (ts.map (·.shape)).foldl (fun a sh => a + sh.getD ax 0) acc := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih => exact ih (acc + t.shape.getD ax 0)

theorem evalConcat_general_exists {ax : Nat} {ts : List (TensorVal UInt16)} {outSh : List Nat}
    (hRes : resolveOnnxConcatGeneralShape ax (ts.map (·.shape)) = .ok outSh) :
    ∃ y : TensorVal UInt16,
      evalConcat ax ts = some y ∧
      y.shape = outSh ∧
      ((∀ t ∈ ts, ∀ idx, isF16NaN (t.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  cases hTs : ts with
  | nil => rw [hTs] at hRes; cases hRes
  | cons t0 rest =>
    rw [hTs] at hRes
    simp only [List.map_cons] at hRes
    unfold resolveOnnxConcatGeneralShape at hRes
    dsimp only at hRes
    split at hRes
    · cases hRes
    · rename_i hCond1
      have hCond1F : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false :=
        Bool.eq_false_iff.mpr hCond1
      have hPos0 : t0.shape.all (· > 0) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hCond1F
        exact hCond1F.2
      have hN0Pos : 0 < shapeProd t0.shape :=
        shapeProd_pos t0.shape (list_all_pos_iff t0.shape |>.mp hPos0)
      split at hRes
      · cases hRes
      · rename_i hCompatNeg
        cases hRes
        have hCompatMap : ((t0.shape :: rest.map (·.shape)).all (fun sh =>
            sh.length == t0.shape.length && sh.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0)) = true := by
          cases hc : ((t0.shape :: rest.map (·.shape)).all (fun sh =>
              sh.length == t0.shape.length && sh.all (· > 0) &&
              (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0))
          · rw [hc] at hCompatNeg; exact absurd rfl hCompatNeg
          · rfl
        have hCompat : ((t0 :: rest).all fun t =>
            t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
          simpa [List.all_cons, List.all_map] using hCompatMap
        unfold evalConcat
        simp only [hCond1F, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
        refine ⟨_, rfl, ?_, fun hNN idx => ?_⟩
        · dsimp only
          congr 1; funext i
          split
          · exact (foldl_add_shape_map ax (t0 :: rest) 0)
          · rfl
        · dsimp only
          split
          · rename_i srcT localAx hCL
            have hMem := concatLookup_mem hCL
            split
            · exact hNN srcT hMem _
            · exact hNN t0 List.mem_cons_self _
          · exact hNN t0 List.mem_cons_self _

theorem evalConcat_singleton {ax : Nat} {t : TensorVal UInt16}
    (hAx : ax < t.shape.length) (hPos : t.shape.all (· > 0) = true) :
    evalConcat ax [t] = some t := by
  have hPosAll : ∀ d ∈ t.shape, d > 0 := (list_all_pos_iff t.shape).mp hPos
  have hN0Pos : 0 < shapeProd t.shape := shapeProd_pos t.shape hPosAll
  have hCond1 : (decide (ax ≥ t.shape.length) || !t.shape.all (· > 0)) = false := by
    simp [hPos, show ¬(ax ≥ t.shape.length) by omega]
  have hCompat : ([t].all fun t' =>
      t'.shape.length == t.shape.length && t'.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == ax || t'.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp [hPos]
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == ax then [t].foldl (fun acc t' => acc + t'.shape.getD ax 0) 0
      else t.shape.getD i 0) = t.shape := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    have hGetD : t.shape.getD i 0 = t.shape[i]'hi2 := by
      simp [List.getD, List.getElem?_eq_getElem hi2]
    split
    · rename_i hEq
      have hiAx : i = ax := beq_iff_eq.mp hEq
      subst hiAx; exact hGetD
    · exact hGetD
  unfold evalConcat
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext_u16 hOutSh
  intro i h1 h2
  have hUnfLt := unflatten_lt t.shape hPosAll i h2
  have hUnfLen := unflatten_length t.shape i
  have hAxLt : (unflatten t.shape i).getD ax 0 < t.shape.getD ax 0 := by
    have h1' : ax < (unflatten t.shape i).length := hUnfLen.symm ▸ hAx
    simp only [List.getD, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hAx, Option.getD_some]
    exact hUnfLt ax hAx
  have hCoordEq : ((List.range t.shape.length).map fun j =>
      if j == ax then (unflatten t.shape i).getD ax 0 else (unflatten t.shape i).getD j 0) =
      unflatten t.shape i := by
    apply List.ext_getElem (by simp [hUnfLen])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hGet : (unflatten t.shape i).getD j 0 = (unflatten t.shape i)[j]'hj2 := by
      simp [List.getD, List.getElem?_eq_getElem hj2]
    split
    · rename_i hEq; have : j = ax := beq_iff_eq.mp hEq; subst this; exact hGet
    · exact hGet
  have hFl : flatIndex t.shape (unflatten t.shape i) = i := flatIndex_unflatten t.shape hPosAll i h2
  dsimp only
  simp only [hOutSh, concatLookup, hAxLt, ↓reduceIte, hCoordEq, hFl, h2, ↓reduceDIte]

private theorem concatLookup_h1w_corresp (cO coord : Nat)
    (ts ts' : List (TensorVal UInt16))
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ wi, t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts') :
    (concatLookup 3 ts coord = none ∧ concatLookup 2 ts' coord = none) ∨
    (∃ t t' loc wi,
      concatLookup 3 ts coord = some (t, loc) ∧
      concatLookup 2 ts' coord = some (t', loc) ∧
      loc < wi ∧
      t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
        t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) := by
  induction hCorresp generalizing coord with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHead _ ih =>
    rcases hHead with ⟨wi, hSh, hSh', hData⟩
    unfold concatLookup
    rw [hSh, hSh']
    by_cases hLt : coord < wi
    · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hLt, ↓reduceIte]
      exact Or.inr ⟨_, _, coord, wi, rfl, rfl, hLt, hSh, hSh', hData⟩
    · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hLt, ↓reduceIte]
      exact ih (coord - wi)

theorem evalConcat_h1w_reshape_eq (cO wO : Nat) (hc : 0 < cO) (hw : 0 < wO)
    (ts ts' : List (TensorVal UInt16))
    (hNe : ts ≠ [])
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts')
    (y : TensorVal UInt16)
    (hCat3 : evalConcat 3 ts = some y)
    (hYSh : y.shape = [1, cO, 1, wO]) :
    ∃ y2 : TensorVal UInt16,
      evalConcat 2 ts' = some y2 ∧
      y2.shape = [1, cO, wO, 1] ∧
      evalReshape #[1, cO, 1, wO] y2 = some y := by
  have hSumEq : ∀ (ls ls' : List (TensorVal UInt16)) (acc : Nat),
      PairwiseRel (fun t t' => ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ls ls' →
      ls'.foldl (fun a t => a + t.shape.getD 2 0) acc =
        ls.foldl (fun a t => a + t.shape.getD 3 0) acc := by
    intro ls ls' acc hF
    induction hF generalizing acc with
    | nil => rfl
    | cons hH _ ih =>
      rcases hH with ⟨wi, _, hS, hS', _⟩
      simp only [List.foldl_cons, hS, hS']; exact ih _
  cases hCorresp with
  | nil => exact absurd rfl hNe
  | @cons t0 t0' rest rest' hHead hTail =>
    rcases hHead with ⟨w0, hw0, hSh0, hSh0', hData0⟩
    have hCat3' := hCat3
    unfold evalConcat at hCat3'
    have hCond3 : (decide (3 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hSh0]; simp [hc, hw0]
    have hN0Pos3 : 0 < shapeProd t0.shape := by rw [hSh0]; simp [shapeProd, hc, hw0]
    have hCompat3 : ((t0 :: rest).all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      rcases List.mem_cons.mp ht with rfl | htRest
      · rw [hSh0]; simp [hc, hw0]
      · have hMem : ∀ (ls ls' : List (TensorVal UInt16)),
            PairwiseRel (fun (a b : TensorVal UInt16) => ∃ wi, 0 < wi ∧ a.shape = [1, cO, 1, wi] ∧ b.shape = [1, cO, wi, 1] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
            ∀ x ∈ ls, ∃ wi, 0 < wi ∧ x.shape = [1, cO, 1, wi] := by
          intro ls ls' hF; induction hF with
          | nil => intro _ hx; cases hx
          | cons hA _ ihF =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hA with ⟨wi, hwi, hs1, _, _⟩; exact ⟨wi, hwi, hs1⟩
            · exact ihF x hx'
        obtain ⟨wi, hwi, hSt⟩ := hMem rest rest' hTail t htRest
        rw [hSh0, hSt]; simp [hc, hwi, List.range, List.range.loop]
    simp only [hCond3, Bool.false_eq_true, ↓reduceIte, hCompat3, Bool.not_true, dite_eq_left hN0Pos3, Option.some.injEq] at hCat3'
    have hSumWO : (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0 = wO := by
      have hY3 : y.shape.getD 3 0 = wO := by rw [hYSh]; rfl
      rw [← hCat3'] at hY3
      simpa [hSh0, List.range, List.range.loop] using hY3
    have hSumWO' : (t0' :: rest').foldl (fun acc t => acc + t.shape.getD 2 0) 0 = wO :=
      (hSumEq (t0 :: rest) (t0' :: rest') 0 (PairwiseRel.cons ⟨w0, hw0, hSh0, hSh0', hData0⟩ hTail)).trans hSumWO
    have hCond2 : (decide (2 ≥ t0'.shape.length) || !t0'.shape.all (· > 0)) = false := by
      rw [hSh0']; simp [hc, hw0]
    have hN0Pos2 : 0 < shapeProd t0'.shape := by rw [hSh0']; simp [shapeProd, hc, hw0]
    have hCompat2 : ((t0' :: rest').all fun t =>
        t.shape.length == t0'.shape.length && t.shape.all (· > 0) &&
        (List.range t0'.shape.length).all fun i => i == 2 || t.shape.getD i 0 == t0'.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | htRest
      · rw [hSh0']; simp [hc, hw0]
      · have hMem : ∀ (ls ls' : List (TensorVal UInt16)),
            PairwiseRel (fun (a b : TensorVal UInt16) => ∃ wi, 0 < wi ∧ a.shape = [1, cO, 1, wi] ∧ b.shape = [1, cO, wi, 1] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
            ∀ b ∈ ls', ∃ wi, 0 < wi ∧ b.shape = [1, cO, wi, 1] := by
          intro ls ls' hF; induction hF with
          | nil => intro _ hx; cases hx
          | cons hA _ ihF =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hA with ⟨wi, hwi, _, hs2, _⟩; exact ⟨wi, hwi, hs2⟩
            · exact ihF x hx'
        obtain ⟨wi, hwi, hSt'⟩ := hMem rest rest' hTail t' htRest
        rw [hSh0', hSt']; simp [hc, hwi, List.range, List.range.loop]
    have hOutSh2 : ((List.range t0'.shape.length).map fun i =>
        if i == 2 then (t0' :: rest').foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0'.shape.getD i 0) = [1, cO, wO, 1] := by
      rw [hSumWO', hSh0']; simp [List.range, List.range.loop]
    have hOutSh3 : ((List.range t0.shape.length).map fun i =>
        if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
        else t0.shape.getD i 0) = [1, cO, 1, wO] := by
      rw [hSumWO, hSh0]; simp [List.range, List.range.loop]
    unfold evalConcat
    simp only [hCond2, Bool.false_eq_true, ↓reduceIte, hCompat2, Bool.not_true, dite_eq_left hN0Pos2]
    refine ⟨_, rfl, hOutSh2, ?_⟩
    unfold evalReshape
    have hProdEq : shapeProd (#[1, cO, 1, wO] : Array Nat).toList = shapeProd [1, cO, wO, 1] := by
      simp [shapeProd]
    have hPosArr : (#[1, cO, 1, wO] : Array Nat).all (· > 0) = true := by
      rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
      match i with | 0 => simp | 1 => simp [hc] | 2 => simp | 3 => simp [hw]
    rw [dite_eq_left (by dsimp only; rw [hOutSh2]; exact hProdEq), ite_eq_left hPosArr]
    apply congrArg some
    apply tensorVal_ext_u16 (by simpa using hYSh.symm)
    intro i h1 h2
    have hiLt : i < cO * wO := by simpa [shapeProd] using h1
    have hChLt : i / wO < cO := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hUnf2 : unflatten [1, cO, wO, 1] i = [0, i / wO, i % wO, 0] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.mod_one]
    have hUnf3 : unflatten [1, cO, 1, wO] i = [0, i / wO, 0, i % wO] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hCongr : ∀ (z : TensorVal UInt16) (hz : z = y) (h : i < shapeProd z.shape),
        y.data ⟨i, h2⟩ = z.data ⟨i, h⟩ := by rintro _ rfl _; rfl
    rw [hCongr _ hCat3' (hCat3'.symm ▸ h2)]
    dsimp only
    simp only [hOutSh2, hOutSh3, hUnf2, hUnf3]
    have hG2 : ([0, i / wO, i % wO, 0] : List Nat).getD 2 0 = i % wO := rfl
    have hG3 : ([0, i / wO, 0, i % wO] : List Nat).getD 3 0 = i % wO := rfl
    rw [hG2, hG3]
    have hCorrespWeak : PairwiseRel (fun t t' =>
        ∃ wi, t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) (t0 :: rest) (t0' :: rest') :=
      PairwiseRel.cons ⟨w0, hSh0, hSh0', hData0⟩
        (PairwiseRel.imp (fun _ _ h => by rcases h with ⟨wi, _, hs1, hs2, hd⟩; exact ⟨wi, hs1, hs2, hd⟩) hTail)
    rcases concatLookup_h1w_corresp cO (i % wO) (t0 :: rest) (t0' :: rest') hCorrespWeak with
      ⟨hN3, hN2⟩ | ⟨tk, tk', loc, wk, hS3, hS2, hLocLt, hSk, hSk', hDk⟩
    · rw [hN2, hN3]; exact (hData0 0 hN0Pos3 hN0Pos2).symm
    · rw [hS2, hS3]; dsimp only
      have hFl2 : flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0) = (i / wO) * wk + loc := by
        rw [hSh0', hSk']; simp [List.range, List.range.loop, flatIndex, shapeProd]
      have hFl3 : flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0) = (i / wO) * wk + loc := by
        rw [hSh0, hSk]; simp [List.range, List.range.loop, flatIndex, shapeProd]
      have hBound : (i / wO) * wk + loc < cO * wk := ProofHelpers.mul_add_lt_mul hChLt hLocLt
      have hLt2 : flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0) < shapeProd tk'.shape := by
        rw [hFl2, hSk']; simpa [shapeProd] using hBound
      have hLt3 : flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0) < shapeProd tk.shape := by
        rw [hFl3, hSk]; simpa [shapeProd] using hBound
      simp only [hLt2, hLt3, ↓reduceDIte]
      have hB2 : (i / wO) * wk + loc < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBound
      have hB3 : (i / wO) * wk + loc < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBound
      have hEq2 : (⟨flatIndex tk'.shape ((List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / wO, i % wO, 0] : List Nat).getD j 0), hLt2⟩ : Fin (shapeProd tk'.shape)) =
          ⟨(i / wO) * wk + loc, hB2⟩ := Fin.ext hFl2
      have hEq3 : (⟨flatIndex tk.shape ((List.range t0.shape.length).map fun j =>
          if j == 3 then loc else ([0, i / wO, 0, i % wO] : List Nat).getD j 0), hLt3⟩ : Fin (shapeProd tk.shape)) =
          ⟨(i / wO) * wk + loc, hB3⟩ := Fin.ext hFl3
      rw [hEq2, hEq3]
      exact (hDk _ hB3 hB2).symm

theorem resolveOnnxConcatGeneralShape_mem {ax : Nat} {inShapes : List (List Nat)} {outSh : List Nat}
    (hRes : resolveOnnxConcatGeneralShape ax inShapes = .ok outSh) :
    inShapes ≠ [] ∧
    ax < outSh.length ∧
    outSh.all (· > 0) = true ∧
    ∀ sh ∈ inShapes,
      sh.length = outSh.length ∧
      sh.all (· > 0) = true ∧
      (∀ i < outSh.length, i ≠ ax → sh.getD i 0 = outSh.getD i 0) ∧
      sh.getD ax 0 ≤ outSh.getD ax 0 := by
  have hFoldLe : ∀ (ls : List (List Nat)) (acc : Nat),
      acc ≤ ls.foldl (fun a s => a + s.getD ax 0) acc ∧
      ∀ s ∈ ls, s.getD ax 0 ≤ ls.foldl (fun a s => a + s.getD ax 0) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons s rest ih =>
      intro acc
      have ⟨hAcc, hRest⟩ := ih (acc + s.getD ax 0)
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) hAcc, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (Nat.le_add_left _ _) hAcc
      · exact hRest x hx'
  cases hIn : inShapes with
  | nil => rw [hIn] at hRes; cases hRes
  | cons sh0 rest =>
    rw [hIn] at hRes
    unfold resolveOnnxConcatGeneralShape at hRes
    dsimp only at hRes
    split at hRes
    · cases hRes
    · rename_i hCond1
      split at hRes
      · cases hRes
      · rename_i hCompatNeg
        cases hRes
        have hCond1F : (decide (ax ≥ sh0.length) || !sh0.all (· > 0)) = false := Bool.eq_false_iff.mpr hCond1
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hCond1F
        have hAxLt : ax < sh0.length := Nat.lt_of_not_le hCond1F.1
        have hPos0 : sh0.all (· > 0) = true := hCond1F.2
        have hCompat : ((sh0 :: rest).all fun sh =>
            sh.length == sh0.length && sh.all (· > 0) &&
            (List.range sh0.length).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0) = true := by
          cases hc : ((sh0 :: rest).all fun sh =>
              sh.length == sh0.length && sh.all (· > 0) &&
              (List.range sh0.length).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0)
          · rw [hc] at hCompatNeg; exact absurd rfl hCompatNeg
          · rfl
        have hLenOut : ((List.range sh0.length).map fun i =>
            if i == ax then (sh0 :: rest).foldl (fun acc sh => acc + sh.getD ax 0) 0
            else sh0.getD i 0).length = sh0.length := by simp
        have hOutPos : ((List.range sh0.length).map fun i =>
            if i == ax then (sh0 :: rest).foldl (fun acc sh => acc + sh.getD ax 0) 0
            else sh0.getD i 0).all (· > 0) = true := by
          rw [List.all_eq_true]; intro d hd
          rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
          have hiLt : i < sh0.length := List.mem_range.mp hi
          have hSh0i : 0 < sh0.getD i 0 := by
            have hAll := (list_all_pos_iff sh0).mp hPos0
            simp only [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            exact hAll _ (List.getElem_mem hiLt)
          split
          · rename_i hEq
            have hiAx : i = ax := beq_iff_eq.mp hEq
            subst hiAx
            have hLe := (hFoldLe (sh0 :: rest) 0).2 sh0 List.mem_cons_self
            exact decide_eq_true (Nat.lt_of_lt_of_le hSh0i hLe)
          · exact decide_eq_true hSh0i
        refine ⟨List.cons_ne_nil _ _, hLenOut.symm ▸ hAxLt, hOutPos, fun sh hMem => ?_⟩
        have hShC := (List.all_eq_true.mp hCompat) sh hMem
        simp only [Bool.and_eq_true, beq_iff_eq] at hShC
        refine ⟨hShC.1.1.trans hLenOut.symm, hShC.1.2, fun i hi hNe => ?_, ?_⟩
        · have hiLt : i < sh0.length := hLenOut ▸ hi
          have hMi := (List.all_eq_true.mp hShC.2) i (List.mem_range.mpr hiLt)
          simp only [Bool.or_eq_true, beq_iff_eq] at hMi
          have hEq0 : sh.getD i 0 = sh0.getD i 0 := hMi.resolve_left hNe
          have hGetOut : ((List.range sh0.length).map fun j =>
              if j == ax then (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0
              else sh0.getD j 0).getD i 0 = sh0.getD i 0 := by
            simp only [List.getD, List.getElem?_map, List.getElem?_range hiLt, Option.map_some,
              Option.getD_some, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          exact hEq0.trans hGetOut.symm
        · have hGetAx : ((List.range sh0.length).map fun j =>
              if j == ax then (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0
              else sh0.getD j 0).getD ax 0 =
              (sh0 :: rest).foldl (fun acc s => acc + s.getD ax 0) 0 := by
            simp only [List.getD, List.getElem?_map, List.getElem?_range hAxLt, Option.map_some,
              Option.getD_some, beq_self_eq_true, ↓reduceIte]
          rw [hGetAx]
          exact (hFoldLe (sh0 :: rest) 0).2 sh hMem

theorem evalTranspose_0132_h1w {α : Type} {c w : Nat} (hc : 0 < c) (hw : 0 < w)
    (t : TensorVal α) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal α,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, 1] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hc, hw]) (by simp only [shapeProd, Nat.one_mul, Nat.mul_one]; exact Nat.mul_pos hc hw)
    rfl fun i hi => by
      have hCw : i < c * w := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
      rw [hInv, show List.range ([1, c, 1, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.mod_eq_of_lt hCw, Nat.div_eq_of_lt hCw, Nat.div_one, Nat.mod_one]
      have hDm := Nat.div_add_mod i w
      have hComm := Nat.mul_comm (i / w) w
      omega

theorem evalTranspose_0132_hw1 {α : Type} {c w : Nat} (hc : 0 < c) (hw : 0 < w)
    (t : TensorVal α) (hSh : t.shape = [1, c, w, 1]) :
    ∃ y : TensorVal α,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, 1, w] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd y.shape),
        t.data ⟨i, h1⟩ = y.data ⟨i, h2⟩ :=
  evalTranspose_flat_id_of_flatIndex t hSh
    (by unfold isValidPerm; rw [← Array.all_toList]; rfl) rfl
    (by simp [hc, hw]) (by simp only [shapeProd, Nat.one_mul, Nat.mul_one]; exact Nat.mul_pos hc hw)
    rfl fun i hi => by
      have hCw : i < c * w := by simpa [shapeProd] using hi
      have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
      rw [hInv, show List.range ([1, c, w, 1] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
        show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl,
        unflatten, shapeProd, Nat.one_mul, Nat.mul_one,
        List.getD_cons_zero, List.getD_cons_succ, flatIndex, Nat.add_zero,
        Nat.mod_eq_of_lt hCw, Nat.div_eq_of_lt hCw, Nat.div_one]
      have hModW : i % w < w := Nat.mod_lt i hw
      rw [Nat.div_eq_of_lt hModW, Nat.mod_eq_of_lt hModW]
      have hDm := Nat.div_add_mod i w
      have hComm := Nat.mul_comm (i / w) w
      omega

theorem prepareConcatH1WInputs_sim
    {baseName : String} {inits : List OnnxInitSpec} {cO nextVid nv1 : Nat}
    {named : List (String × ValueId × List Nat × Bool)}
    {prepVids : List ValueId} {prepNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {ts : List (TensorVal UInt16)}
    (hc : 0 < cO)
    (hPrep : prepareConcatH1WInputs baseName inits cO nextVid named = .ok (nv1, prepVids, prepNds))
    (hLen : named.length = ts.length)
    (hAt : ∀ (i : Nat) (hi : i < named.length),
      let (nm, vid, sh, isC) := named[i]'hi
      let tv := ts[i]'(hLen ▸ hi)
      vid < nextVid ∧
      onnxValEnvLookup envOnnx nm = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      sh.getD 1 0 = cO ∧
      sh.all (· > 0) = true)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envMid : Env CoreQuantScalar) (ts' : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ prepNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore prepNds = some envMid ∧
      lookupAll envMid prepVids = some (ts'.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      PairwiseRel (fun t t' =>
        ∃ wi, 0 < wi ∧ t.shape = [1, cO, 1, wi] ∧ t'.shape = [1, cO, wi, 1] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts' := by
  induction named generalizing ts nextVid nv1 prepVids prepNds envCore with
  | nil =>
    cases ts with
    | cons _ _ => simp at hLen
    | nil =>
      unfold prepareConcatH1WInputs at hPrep; cases hPrep
      exact ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), PairwiseRel.nil⟩
  | cons entry rest ih =>
    cases ts with
    | nil => simp at hLen
    | cons tv0 tsRest =>
      rcases entry with ⟨nm, vid, sh, isC⟩
      have h0 := hAt 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hVidLt, hOnnx0, hCore0, hSh0, hC1, hPos0⟩
      unfold prepareConcatH1WInputs at hPrep
      cases hSh : sh with
      | nil => rw [hSh] at hPrep; cases hPrep
      | cons d0 r1 =>
        cases d0 with
        | zero => rw [hSh] at hPrep; cases hPrep
        | succ d0' =>
          cases d0' with
          | succ _ => rw [hSh] at hPrep; cases hPrep
          | zero =>
            cases r1 with
            | nil => rw [hSh] at hPrep; cases hPrep
            | cons cIn r2 =>
              cases r2 with
              | nil => rw [hSh] at hPrep; cases hPrep
              | cons d2 r3 =>
                cases d2 with
                | zero => rw [hSh] at hPrep; cases hPrep
                | succ d2' =>
                  cases d2' with
                  | succ _ => rw [hSh] at hPrep; cases hPrep
                  | zero =>
                    cases r3 with
                    | nil => rw [hSh] at hPrep; cases hPrep
                    | cons wi r4 =>
                      cases r4 with
                      | cons _ _ => rw [hSh] at hPrep; cases hPrep
                      | nil =>
                        rw [hSh] at hPrep hSh0 hC1 hPos0
                        have hcEq : cIn = cO := hC1
                        subst hcEq
                        dsimp only at hPrep
                        have hWiPos : 0 < wi := by simp at hPos0; exact hPos0.2
                        have hStep : ∃ (env1 : Env CoreQuantScalar) (tv0' : TensorVal UInt16)
                            (v1 : ValueId) (nds1 : List (IRNode CoreOp))
                            (vidsRest : List ValueId) (ndsRest : List (IRNode CoreOp)),
                            v1 = nextVid ∧ prepVids = v1 :: vidsRest ∧ prepNds = nds1 ++ ndsRest ∧
                            prepareConcatH1WInputs baseName inits cIn (nextVid + 1) rest = .ok (nv1, vidsRest, ndsRest) ∧
                            (∀ nd ∈ nds1, ∀ a, nd.op ≠ .lut a) ∧
                            evalNodes onnxCoreQuantSem envCore nds1 = some env1 ∧
                            env1 nextVid = some (liftFp16Tensor tv0') ∧
                            (∀ v, v ≠ nextVid → env1 v = envCore v) ∧
                            tv0'.shape = [1, cIn, wi, 1] ∧
                            (∀ (i : Nat) (h1 : i < shapeProd tv0.shape) (h2 : i < shapeProd tv0'.shape),
                              tv0.data ⟨i, h1⟩ = tv0'.data ⟨i, h2⟩) := by
                          cases hIsC : isC with
                          | true =>
                            rw [hIsC] at hPrep; simp only [↓reduceIte] at hPrep
                            cases hSpec : lookupOnnxInitSpec inits nm with
                            | none => rw [hSpec] at hPrep; cases hPrep
                            | some spec =>
                              rw [hSpec] at hPrep
                              simp only [bind, Except.bind, pure, Except.pure] at hPrep
                              obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hPrep
                              cases hPure
                              have hLuSpec := hInit nm spec hSpec
                              have hEqT := Option.some.inj (hOnnx0.symm.trans hLuSpec)
                              subst hEqT
                              have hSz' : spec.fp16Bytes.size = 2 * shapeProd [1, cIn, wi, 1] := by
                                rw [spec.bytesSize]; dsimp only at hSh0; rw [hSh0]; simp [shapeProd]
                              have hPosT : ([1, cIn, wi, 1] : List Nat).all (· > 0) = true := by simp [hc, hWiPos]
                              have hEvalC := evalCoreConstNode_sim envCore
                                s!"{baseName}_cw_{nextVid}" spec.fp16Bytes [1, cIn, wi, 1] nextVid hPosT hSz'
                              let tv0' : TensorVal UInt16 := {
                                shape := [1, cIn, wi, 1]
                                data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
                              }
                              refine ⟨Env.set envCore nextVid (liftFp16Tensor tv0'), tv0', nextVid, _, vidsRest, ndsRest,
                                rfl, rfl, rfl, hRestPrep,
                                (fun nd hnd a => by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
                                  subst hnd; intro h; cases h),
                                by simp only [evalNodes, tv0']; rw [hEvalC],
                                by simp [Env.set],
                                (fun v hv => by simp [Env.set, beq_false_of_ne hv]),
                                rfl, fun i h1 h2 => rfl⟩
                          | false =>
                            rw [hIsC] at hPrep hCore0
                            simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hPrep hCore0
                            obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hPrep
                            cases hPure
                            have hLift0 : liftOnnxToCoreTensorVal tv0 = tv0 :=
                              liftOnnxToCoreTensorVal_eq_self tv0 (by rw [hSh0]; rfl)
                            rw [hLift0] at hCore0
                            obtain ⟨tv0', hTr0, hSh0', hData0'⟩ :=
                              evalTranspose_0132_h1w hc hWiPos tv0 hSh0
                            have hTr0Lift := evalTranspose_liftFp16Tensor #[0, 1, 3, 2] tv0 tv0' hTr0
                            have hEvalR : evalNode onnxCoreQuantSem envCore {
                                name := s!"{baseName}_rw_{nextVid}"
                                op := .transpose #[0, 1, 3, 2]
                                inputs := #[vid]
                                outputs := #[(nextVid, { shape := #[1, cIn, wi, 1], dtype := .fp16 })]
                              } = some (Env.set envCore nextVid (liftFp16Tensor tv0')) := by
                              exact evalSingleOutputNode_sem onnxCoreQuantSem envCore _
                                [liftFp16Tensor tv0] nextVid _ tv0' rfl
                                (by simp [lookupAll, hCore0])
                                (by simp [onnxCoreQuantSem, mkCoreSemantics, hTr0Lift])
                                (by rw [hSh0'])
                            refine ⟨Env.set envCore nextVid (liftFp16Tensor tv0'), tv0', nextVid, _, vidsRest, ndsRest,
                              rfl, rfl, rfl, hRestPrep,
                              (fun nd hnd a => by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
                                subst hnd; intro h; cases h),
                              by simp only [evalNodes, hEvalR],
                              by simp [Env.set],
                              (fun v hv => by simp [Env.set, beq_false_of_ne hv]),
                              hSh0', hData0'⟩
                        obtain ⟨env1, tv0', v1, nds1, vidsRest, ndsRest, hV1, hPV, hPN, hRestPrep,
                          hNoLut1, hEval1, hEnv1Self, hEnv1Frame, hSh0', hData0'⟩ := hStep
                        subst v1 hPV hPN
                        have hAtRest : ∀ (i : Nat) (hi : i < rest.length),
                            let (nm, vid, sh, isC) := rest[i]'hi
                            let tv := tsRest[i]'(Nat.succ.inj hLen ▸ hi)
                            vid < nextVid + 1 ∧
                            onnxValEnvLookup envOnnx nm = some tv ∧
                            env1 vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
                            tv.shape = sh ∧ sh.getD 1 0 = cIn ∧ sh.all (· > 0) = true := by
                          intro i hi
                          have hI := hAt (i + 1) (Nat.succ_lt_succ hi)
                          simp only [List.getElem_cons_succ] at hI
                          rcases hEntry : rest[i]'hi with ⟨nm', vid', sh', isC'⟩
                          simp only [hEntry] at hI ⊢
                          rcases hI with ⟨hV, hO, hC, hS, hC1', hP⟩
                          refine ⟨Nat.lt_succ_of_lt hV, hO, ?_, hS, hC1', hP⟩
                          rw [hEnv1Frame _ (Nat.ne_of_lt hV)]; exact hC
                        obtain ⟨envMid, tsRest', hLe2, hNoLut2, hEval2, hLu2, hFrLo2, hFrHi2, hForall2⟩ :=
                          ih hRestPrep (Nat.succ.inj hLen) hAtRest
                        refine ⟨envMid, tv0' :: tsRest', by omega,
                          (fun nd hnd a => by
                            rcases List.mem_append.mp hnd with h1 | h2
                            · exact hNoLut1 nd h1 a
                            · exact hNoLut2 nd h2 a),
                          by rw [evalNodes_append, hEval1]; exact hEval2,
                          ?_,
                          (fun v hv => (hFrLo2 v (by omega)).trans (hEnv1Frame v (by omega))),
                          (fun v hv => (hFrHi2 v hv).trans (hEnv1Frame v (by omega))),
                          PairwiseRel.cons ⟨wi, hWiPos, hSh0, hSh0', hData0'⟩ hForall2⟩
                        simp only [lookupAll, List.map_cons]
                        rw [hFrLo2 nextVid (by omega), hEnv1Self, hLu2]

theorem prepareConcat2DInputs_sim
    {baseName : String} {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {named : List (String × ValueId × List Nat × Bool)}
    {prepVids : List ValueId} {prepNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {ts : List (TensorVal UInt16)}
    (hPrep : prepareConcat2DInputs baseName inits nextVid named = .ok (nv1, prepVids, prepNds))
    (hLen : named.length = ts.length)
    (hAt : ∀ (i : Nat) (hi : i < named.length),
      let (nm, vid, sh, isC) := named[i]'hi
      let tv := ts[i]'(hLen ▸ hi)
      vid < nextVid ∧
      onnxValEnvLookup envOnnx nm = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      sh.length = 2 ∧
      sh.all (· > 0) = true)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envMid : Env CoreQuantScalar) (ts' : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ prepNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore prepNds = some envMid ∧
      lookupAll envMid prepVids = some (ts'.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      PairwiseRel (fun t t' =>
        ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts' := by
  induction named generalizing ts nextVid nv1 prepVids prepNds envCore with
  | nil =>
    cases ts with
    | cons _ _ => simp at hLen
    | nil =>
      unfold prepareConcat2DInputs at hPrep; cases hPrep
      exact ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), PairwiseRel.nil⟩
  | cons entry rest ih =>
    cases ts with
    | nil => simp at hLen
    | cons tv0 tsRest =>
      rcases entry with ⟨nm, vid, sh, isC⟩
      have h0 := hAt 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hVidLt, hOnnx0, hCore0, hSh0, hLen2, hPos0⟩
      unfold prepareConcat2DInputs at hPrep
      obtain ⟨⟨nvStep, v1, sh3, nds1⟩, hLift1, hRestBind⟩ := except_bind_ok hPrep
      obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hRestBind
      cases hPure
      obtain ⟨env1, hLe1, hV1Lt, hSh3Eq, hNoLut1, hEval1, hEnv1V1, hFrLo1, hFrHi1⟩ :=
        liftBinaryOperand2D_sim hLift1 hVidLt hOnnx0 hCore0 hSh0 hInit hPos0
      cases hSh : sh with
      | nil => rw [hSh] at hLen2; cases hLen2
      | cons r0 rRest =>
        cases rRest with
        | nil => rw [hSh] at hLen2; cases hLen2
        | cons c0 rTail =>
          cases rTail with
          | cons _ _ => rw [hSh] at hLen2; cases hLen2
          | nil =>
            rw [hSh] at hSh0 hPos0
            have hr0 : 0 < r0 := by simp at hPos0; exact hPos0.1
            have hc0 : 0 < c0 := by simp at hPos0; exact hPos0.2
            have hAtRest : ∀ (i : Nat) (hi : i < rest.length),
                let (nm, vid, sh, isC) := rest[i]'hi
                let tv := tsRest[i]'(Nat.succ.inj hLen ▸ hi)
                vid < nvStep ∧
                onnxValEnvLookup envOnnx nm = some tv ∧
                env1 vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
                tv.shape = sh ∧ sh.length = 2 ∧ sh.all (· > 0) = true := by
              intro i hi
              have hI := hAt (i + 1) (Nat.succ_lt_succ hi)
              simp only [List.getElem_cons_succ] at hI
              rcases hEntry : rest[i]'hi with ⟨nm', vid', sh', isC'⟩
              simp only [hEntry] at hI ⊢
              rcases hI with ⟨hV, hO, hC, hS, hL2, hP⟩
              refine ⟨Nat.lt_of_lt_of_le hV hLe1, hO, ?_, hS, hL2, hP⟩
              rw [hFrLo1 _ hV]; exact hC
            obtain ⟨envMid, tsRest', hLe2, hNoLut2, hEval2, hLu2, hFrLo2, hFrHi2, hForall2⟩ :=
              ih hRestPrep (Nat.succ.inj hLen) hAtRest
            have hLiftedSh : (liftOnnxTensorVal2DTo3D tv0).shape = [1, r0, c0] := by
              unfold liftOnnxTensorVal2DTo3D; split
              · rename_i m' k' heq
                have := hSh0.symm.trans heq
                rcases List.cons.inj this with ⟨rfl, h2⟩
                rcases List.cons.inj h2 with ⟨rfl, _⟩
                rfl
              · rename_i hne; exact absurd hSh0 (hne r0 c0)
            refine ⟨envMid, liftOnnxTensorVal2DTo3D tv0 :: tsRest', Nat.le_trans hLe1 hLe2,
              (fun nd hnd a => by
                rcases List.mem_append.mp hnd with h1 | h2
                · exact hNoLut1 nd h1 a
                · exact hNoLut2 nd h2 a),
              by rw [evalNodes_append, hEval1]; exact hEval2,
              ?_,
              (fun v hv => (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv)),
              (fun v hv => (hFrHi2 v hv).trans (hFrHi1 v (Nat.le_trans hLe2 hv))),
              PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hLiftedSh, fun i h1 h2 =>
                (liftOnnxTensorVal2DTo3D_data tv0 hSh0 i h2 h1).symm⟩ hForall2⟩
            simp only [lookupAll, List.map_cons]
            rw [hFrLo2 v1 hV1Lt, hEnv1V1, hLu2]

private theorem concatLookup_2d_corresp (ax coord : Nat) (hAx : ax < 2)
    (ts ts' : List (TensorVal UInt16))
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts') :
    (concatLookup ax ts coord = none ∧ concatLookup (ax + 1) ts' coord = none) ∨
    (∃ t t' loc r c,
      concatLookup ax ts coord = some (t, loc) ∧
      concatLookup (ax + 1) ts' coord = some (t', loc) ∧
      loc < (if ax = 0 then r else c) ∧
      t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
        t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) := by
  induction hCorresp generalizing coord with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHead _ ih =>
    rcases hHead with ⟨r, c, hr, hc, hSh, hSh', hData⟩
    unfold concatLookup
    have hD : (List.getD [r, c] ax 0 : Nat) = (if ax = 0 then r else c) ∧
        (List.getD [1, r, c] (ax + 1) 0 : Nat) = (if ax = 0 then r else c) := by
      match ax with | 0 => simp | 1 => simp
    rw [hSh, hSh', hD.1, hD.2]
    by_cases hLt : coord < (if ax = 0 then r else c)
    · simp only [hLt, ↓reduceIte]
      exact Or.inr ⟨_, _, coord, r, c, rfl, rfl, hLt, hSh, hSh', hData⟩
    · simp only [hLt, ↓reduceIte]
      exact ih (coord - (if ax = 0 then r else c))

theorem shapeProd_onnxShapeToCoreShape (sh : List Nat) :
    shapeProd (onnxShapeToCoreShape sh) = shapeProd sh := by
  unfold onnxShapeToCoreShape
  match sh with
  | [m, k] => by_cases hm : m >= 2 <;> by_cases hk : k >= 1 <;> simp [hm, hk, shapeProd]
  | [] | [_] | _ :: _ :: _ :: _ => rfl

theorem onnxShapeToCoreShape_all_pos {sh : List Nat} (hPos : sh.all (· > 0) = true) :
    (onnxShapeToCoreShape sh).all (· > 0) = true := by
  unfold onnxShapeToCoreShape
  match sh with
  | [m, k] =>
    by_cases hm : m >= 2
    · by_cases hk : k >= 1
      · simp [hm, hk, show 0 < m by omega, show 0 < k by omega]
      · simpa [show ¬(m ≥ 2 ∧ k ≥ 1) by omega] using hPos
    · simpa [show ¬(m ≥ 2 ∧ k ≥ 1) by omega] using hPos
  | [] | [_] | _ :: _ :: _ :: _ => exact hPos

theorem liftOnnxToCoreTensorVal_data (x : TensorVal UInt16)
    (i : Nat) (h1 : i < shapeProd (liftOnnxToCoreTensorVal x).shape) (h2 : i < shapeProd x.shape) :
    (liftOnnxToCoreTensorVal x).data ⟨i, h1⟩ = x.data ⟨i, h2⟩ := rfl

theorem evalConcat_2d_lift_eq (ax m k : Nat) (hAx : ax < 2) (hm : 2 ≤ m) (hk : 0 < k)
    (ts ts' : List (TensorVal UInt16))
    (hNe : ts ≠ [])
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts')
    (y : TensorVal UInt16)
    (hCat : evalConcat ax ts = some y)
    (hYSh : y.shape = [m, k]) :
    evalConcat (ax + 1) ts' = some (liftOnnxToCoreTensorVal y) := by
  have hAx01 : ax = 0 ∨ ax = 1 := by omega
  have hSumEq : ∀ (ls ls' : List (TensorVal UInt16)) (acc : Nat),
      PairwiseRel (fun t t' => ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ls ls' →
      ls'.foldl (fun a t => a + t.shape.getD (ax + 1) 0) acc =
        ls.foldl (fun a t => a + t.shape.getD ax 0) acc := by
    intro ls ls' acc hF
    induction hF generalizing acc with
    | nil => rfl
    | cons hH _ ih =>
      rcases hH with ⟨r, c, _, _, hS, hS', _⟩
      have hG : ([1, r, c] : List Nat).getD (ax + 1) 0 = ([r, c] : List Nat).getD ax 0 := by
        rcases hAx01 with rfl | rfl <;> rfl
      simp only [List.foldl_cons, hS, hS', hG]; exact ih _
  cases hCorresp with
  | nil => exact absurd rfl hNe
  | @cons t0 t0' rest rest' hHead hTail =>
    rcases hHead with ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩
    have hCat' := hCat
    unfold evalConcat at hCat'
    have hCond0 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hSh0]; simp [hr0, hc0, show ¬(ax ≥ 2) by omega]
    have hN0Pos : 0 < shapeProd t0.shape := by rw [hSh0]; simp [shapeProd, hr0, hc0]
    have hCompat : ((t0 :: rest).all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      cases h : ((t0 :: rest).all fun t =>
          t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
          (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0)
      · simp only [hCond0, Bool.false_eq_true, ↓reduceIte, h, Bool.not_false, ↓reduceIte] at hCat'
        cases hCat'
      · rfl
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos, Option.some.injEq] at hCat'
    have hCond1 : (decide (ax + 1 ≥ t0'.shape.length) || !t0'.shape.all (· > 0)) = false := by
      rw [hSh0']; simp [hr0, hc0, show ¬(ax + 1 ≥ 3) by omega]
    have hN0Pos' : 0 < shapeProd t0'.shape := by rw [hSh0']; simp [shapeProd, hr0, hc0]
    have hCompat' : ((t0' :: rest').all fun t' =>
        t'.shape.length == t0'.shape.length && t'.shape.all (· > 0) &&
        (List.range t0'.shape.length).all fun i => i == ax + 1 || t'.shape.getD i 0 == t0'.shape.getD i 0) = true := by
      have hPair : ∀ (ls ls' : List (TensorVal UInt16)),
          PairwiseRel (fun a b => ∃ r c, 0 < r ∧ 0 < c ∧ a.shape = [r, c] ∧ b.shape = [1, r, c] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
          (ls.all fun t => t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true →
          (ls'.all fun t' => t'.shape.length == t0'.shape.length && t'.shape.all (· > 0) &&
            (List.range t0'.shape.length).all fun i => i == ax + 1 || t'.shape.getD i 0 == t0'.shape.getD i 0) = true := by
        intro ls ls' hF hA
        induction hF with
        | nil => rfl
        | cons hH _ ihF =>
          simp only [List.all_cons, Bool.and_eq_true] at hA ⊢
          refine ⟨?_, ihF hA.2⟩
          rcases hH with ⟨r, c, hr, hc, hS, hS', _⟩
          have hA1 := hA.1
          rw [hSh0, hS] at hA1
          rw [hSh0', hS']
          rcases hAx01 with rfl | rfl
          · simp [hr, hc, List.range, List.range.loop] at hA1 ⊢; exact hA1
          · simp [hr, hc, List.range, List.range.loop] at hA1 ⊢; exact hA1
      exact hPair (t0 :: rest) (t0' :: rest') (PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail) hCompat
    have hOutSh0 : ((List.range t0.shape.length).map fun i =>
        if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
        else t0.shape.getD i 0) = [m, k] := by
      have hY : y.shape = _ := congrArg TensorVal.shape hCat'.symm
      exact hY.symm.trans hYSh
    have hOutSh1 : ((List.range t0'.shape.length).map fun i =>
        if i == ax + 1 then (t0' :: rest').foldl (fun acc t => acc + t.shape.getD (ax + 1) 0) 0
        else t0'.shape.getD i 0) = [1, m, k] := by
      have hSum := hSumEq (t0 :: rest) (t0' :: rest') 0 (PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail)
      rw [hSum, hSh0']
      rw [hSh0] at hOutSh0
      rcases hAx01 with rfl | rfl
      · simp [List.range, List.range.loop] at hOutSh0 ⊢; exact hOutSh0
      · simp [List.range, List.range.loop] at hOutSh0 ⊢; exact hOutSh0
    have hLiftY : (liftOnnxToCoreTensorVal y).shape = [1, m, k] := by
      rw [liftOnnxToCoreTensorVal_shape, hYSh]; simp [onnxShapeToCoreShape, hm, show 1 ≤ k by omega]
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat', Bool.not_true, dite_eq_left hN0Pos']
    apply congrArg some
    apply tensorVal_ext_u16 (hOutSh1.trans hLiftY.symm)
    intro i h1 h2
    have hLtY : i < shapeProd y.shape := by rw [hYSh]; simpa [hLiftY, shapeProd] using h2
    rw [liftOnnxToCoreTensorVal_data y i h2 hLtY]
    have hiLt : i < m * k := by rw [hOutSh1] at h1; simpa [shapeProd] using h1
    have hRowLt : i / k < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hColLt : i % k < k := Nat.mod_lt i hk
    have hUnf3 : unflatten [1, m, k] i = [0, i / k, i % k] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hUnf2 : unflatten [m, k] i = [i / k, i % k] := by
      simp [unflatten, shapeProd]
    have hYData : y.data ⟨i, hLtY⟩ =
        (let outCoords := unflatten [m, k] i
         match concatLookup ax (t0 :: rest) (outCoords.getD ax 0) with
         | some (srcT, localAx) =>
           let inCoords := (List.range t0.shape.length).map fun j =>
             if j == ax then localAx else outCoords.getD j 0
           let fIdx := flatIndex srcT.shape inCoords
           if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩ else t0.data ⟨0, hN0Pos⟩
         | none => t0.data ⟨0, hN0Pos⟩) := by
      have hCongr : ∀ (z : TensorVal UInt16) (hz : z = y) (h : i < shapeProd z.shape),
          y.data ⟨i, hLtY⟩ = z.data ⟨i, h⟩ := by rintro _ rfl _; rfl
      rw [hCongr _ hCat' (hCat'.symm ▸ hLtY)]
      dsimp only
      simp only [hOutSh0]
      cases concatLookup ax (t0 :: rest) ((unflatten [m, k] i).getD ax 0) with
      | none => rfl
      | some p => rcases p with ⟨srcT, localAx⟩; rfl
    rw [hYData]; dsimp only
    simp only [hOutSh1, hUnf3, hUnf2]
    have hCoord : ([0, i / k, i % k] : List Nat).getD (ax + 1) 0 = ([i / k, i % k] : List Nat).getD ax 0 := by
      rcases hAx01 with rfl | rfl <;> rfl
    rw [hCoord]
    have hCorrespAll := PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail
    rcases concatLookup_2d_corresp ax (([i / k, i % k] : List Nat).getD ax 0) hAx (t0 :: rest) (t0' :: rest') hCorrespAll with
      ⟨hN0, hN1⟩ | ⟨tk, tk', loc, rk, ck, hS0, hS1, hLocLt, hSk, hSk', hDk⟩
    · rw [hN1, hN0]; exact (hData0 0 hN0Pos hN0Pos').symm
    · rw [hS1, hS0]; dsimp only
      have hMemK : tk ∈ t0 :: rest := concatLookup_mem hS0
      have hCompatK := (List.all_eq_true.mp hCompat) tk hMemK
      simp only [Bool.and_eq_true, beq_iff_eq] at hCompatK
      rcases hAx01 with rfl | rfl
      · have hCkEq : ck = k := by
          have h1' := (List.all_eq_true.mp hCompatK.2) 1 (by rw [hSh0]; simp)
          rw [hSh0, hSk] at h1'; simp at h1'
          rw [hSh0] at hOutSh0; simp [List.range, List.range.loop] at hOutSh0
          omega
        subst ck
        let coords3 := (List.range t0'.shape.length).map fun j =>
          if j == 1 then loc else ([0, i / k, i % k] : List Nat).getD j 0
        let coords2 := (List.range t0.shape.length).map fun j =>
          if j == 0 then loc else ([i / k, i % k] : List Nat).getD j 0
        have hFl3 : flatIndex tk'.shape coords3 = loc * k + i % k := by
          rw [hSk']; simp [coords3, hSh0', List.range, List.range.loop, flatIndex, shapeProd]
        have hFl2 : flatIndex tk.shape coords2 = loc * k + i % k := by
          rw [hSk]; simp [coords2, hSh0, List.range, List.range.loop, flatIndex, shapeProd]
        have hBnd : loc * k + i % k < rk * k := ProofHelpers.mul_add_lt_mul (by simpa using hLocLt) hColLt
        have hLt3 : flatIndex tk'.shape coords3 < shapeProd tk'.shape := by rw [hFl3, hSk']; simpa [shapeProd] using hBnd
        have hLt2 : flatIndex tk.shape coords2 < shapeProd tk.shape := by rw [hFl2, hSk]; simpa [shapeProd] using hBnd
        change (if hlt : flatIndex tk'.shape coords3 < shapeProd tk'.shape then tk'.data ⟨flatIndex tk'.shape coords3, hlt⟩ else _) =
               (if hlt : flatIndex tk.shape coords2 < shapeProd tk.shape then tk.data ⟨flatIndex tk.shape coords2, hlt⟩ else _)
        simp only [hLt3, hLt2, ↓reduceDIte]
        have hB3 : loc * k + i % k < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBnd
        have hB2 : loc * k + i % k < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBnd
        have hE3 : (⟨flatIndex tk'.shape coords3, hLt3⟩ : Fin (shapeProd tk'.shape)) = ⟨loc * k + i % k, hB3⟩ := Fin.ext hFl3
        have hE2 : (⟨flatIndex tk.shape coords2, hLt2⟩ : Fin (shapeProd tk.shape)) = ⟨loc * k + i % k, hB2⟩ := Fin.ext hFl2
        rw [hE3, hE2]
        exact (hDk _ hB2 hB3).symm
      · have hRkEq : rk = m := by
          have h0' := (List.all_eq_true.mp hCompatK.2) 0 (by rw [hSh0]; simp)
          rw [hSh0, hSk] at h0'; simp at h0'
          rw [hSh0] at hOutSh0; simp [List.range, List.range.loop] at hOutSh0
          omega
        subst rk
        let coords3 := (List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / k, i % k] : List Nat).getD j 0
        let coords2 := (List.range t0.shape.length).map fun j =>
          if j == 1 then loc else ([i / k, i % k] : List Nat).getD j 0
        have hFl3 : flatIndex tk'.shape coords3 = (i / k) * ck + loc := by
          rw [hSk']; simp [coords3, hSh0', List.range, List.range.loop, flatIndex, shapeProd]
        have hFl2 : flatIndex tk.shape coords2 = (i / k) * ck + loc := by
          rw [hSk]; simp [coords2, hSh0, List.range, List.range.loop, flatIndex, shapeProd]
        have hBnd : (i / k) * ck + loc < m * ck := ProofHelpers.mul_add_lt_mul hRowLt (by simpa using hLocLt)
        have hLt3 : flatIndex tk'.shape coords3 < shapeProd tk'.shape := by rw [hFl3, hSk']; simpa [shapeProd] using hBnd
        have hLt2 : flatIndex tk.shape coords2 < shapeProd tk.shape := by rw [hFl2, hSk]; simpa [shapeProd] using hBnd
        change (if hlt : flatIndex tk'.shape coords3 < shapeProd tk'.shape then tk'.data ⟨flatIndex tk'.shape coords3, hlt⟩ else _) =
               (if hlt : flatIndex tk.shape coords2 < shapeProd tk.shape then tk.data ⟨flatIndex tk.shape coords2, hlt⟩ else _)
        simp only [hLt3, hLt2, ↓reduceDIte]
        have hB3 : (i / k) * ck + loc < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBnd
        have hB2 : (i / k) * ck + loc < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBnd
        have hE3 : (⟨flatIndex tk'.shape coords3, hLt3⟩ : Fin (shapeProd tk'.shape)) = ⟨(i / k) * ck + loc, hB3⟩ := Fin.ext hFl3
        have hE2 : (⟨flatIndex tk.shape coords2, hLt2⟩ : Fin (shapeProd tk.shape)) = ⟨(i / k) * ck + loc, hB2⟩ := Fin.ext hFl2
        rw [hE3, hE2]
        exact (hDk _ hB2 hB3).symm

-- ============================================================================
-- `Reshape`, `Transpose`, `Slice`, and `MatMul` Helpers
-- ============================================================================

theorem evalReshape_of_resolveOnnxReshapeShape {allowZero : Nat} {x : TensorVal UInt16}
    {shapeVals : Array Int} {outSh : List Nat}
    (hRes : resolveOnnxReshapeShape allowZero x.shape shapeVals = .ok outSh) :
    outSh.all (· > 0) = true ∧
    shapeProd outSh = shapeProd x.shape ∧
    ∃ y : TensorVal UInt16,
      evalReshape outSh.toArray x = some y ∧
      y.shape = outSh ∧
      evalReshape (onnxShapeToCoreShape outSh).toArray (liftOnnxToCoreTensorVal x) =
        some (liftOnnxToCoreTensorVal y) ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  unfold resolveOnnxReshapeShape at hRes
  obtain ⟨⟨rawResolved, negOneIdx?, knownProd⟩, _, hR1⟩ := except_bind_ok hRes
  dsimp only at hR1
  have hPost : outSh.all (· > 0) = true ∧ shapeProd outSh = shapeProd x.shape := by
    cases negOneIdx? with
    | none =>
      dsimp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hR1
      split at hR1
      · cases hR1
      · rename_i hP
        split at hR1
        · cases hR1
        · rename_i hQ
          cases hR1
          exact ⟨by cases hp : outSh.all (· > 0) <;> simp_all,
            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hQ)⟩
    | some p =>
      dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hR1
      split at hR1
      · cases hR1
      · split at hR1
        · cases hR1
        · dsimp only [pure, Except.pure] at hR1
          split at hR1
          · cases hR1
          · rename_i hP
            split at hR1
            · cases hR1
            · rename_i hQ
              cases hR1
              exact ⟨by cases hp : (rawResolved.set p (shapeProd x.shape / knownProd)).all (· > 0) <;> simp_all,
                bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hQ)⟩
  obtain ⟨hPos, hProd⟩ := hPost
  have hPosArr : outSh.toArray.all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi
    exact (List.all_eq_true.mp hPos) outSh[i] (List.getElem_mem hi)
  have hCorePosArr : (onnxShapeToCoreShape outSh).toArray.all (· > 0) = true := by
    have hCP := onnxShapeToCoreShape_all_pos hPos
    rw [Array.all_eq_true]; intro i hi
    exact (List.all_eq_true.mp hCP) (onnxShapeToCoreShape outSh)[i] (List.getElem_mem hi)
  have hProdCore : shapeProd (onnxShapeToCoreShape outSh).toArray.toList =
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    simp [shapeProd_onnxShapeToCoreShape, liftOnnxToCoreTensorVal_shape, hProd]
  let y : TensorVal UInt16 := {
    shape := outSh
    data := fun idx => x.data ⟨idx.val, hProd ▸ idx.isLt⟩
  }
  refine ⟨hPos, hProd, y, ?_, rfl, ?_, fun hNN idx => hNN _⟩
  · unfold evalReshape
    rw [dite_eq_left (by simpa using hProd), ite_eq_left hPosArr]
  · unfold evalReshape
    rw [dite_eq_left hProdCore, ite_eq_left hCorePosArr]
    congr 1

theorem resolveOnnxTransposePerm_ok {rank : Nat} {perm? : Option (Array Int)} {perm : Array Nat}
    (hRes : resolveOnnxTransposePerm rank perm? = .ok perm) :
    isValidPerm perm = true ∧ perm.size = rank := by
  have hParseLen : ∀ (l : List Int) (ps : List Nat),
      parseOnnxPermList rank l = .ok ps → ps.length = l.length := by
    intro l
    induction l with
    | nil => intro ps h; cases h; rfl
    | cons p rest ih =>
      intro ps h; unfold parseOnnxPermList at h
      split at h
      · cases h
      · cases hT : parseOnnxPermList rank rest with
        | error _ => rw [hT] at h; cases h
        | ok tail => rw [hT] at h; cases h; simp [ih tail hT]
  unfold resolveOnnxTransposePerm at hRes
  cases perm? with
  | none =>
    dsimp only [bind, Except.bind, pure, Except.pure] at hRes
    split at hRes
    · cases hRes
    · rename_i hValNeg
      cases hRes
      exact ⟨by cases h : isValidPerm _ <;> simp_all, by simp⟩
  | some raw =>
    dsimp only [bind, Except.bind, pure, Except.pure] at hRes
    split at hRes
    · cases hRes
    · rename_i hSzNeg
      have hSz : raw.size = rank := by simpa using hSzNeg
      cases hPs : parseOnnxPermList rank raw.toList with
      | error _ => rw [hPs] at hRes; cases hRes
      | ok ps =>
        rw [hPs] at hRes; dsimp only at hRes
        split at hRes
        · cases hRes
        · rename_i hValNeg
          cases hRes
          exact ⟨by cases h : isValidPerm _ <;> simp_all, by simpa [hSz] using hParseLen raw.toList ps hPs⟩

theorem evalTranspose_exists_of_resolve {x : TensorVal UInt16} {perm? : Option (Array Int)}
    {perm : Array Nat}
    (hPos : x.shape.all (· > 0) = true)
    (hRes : resolveOnnxTransposePerm x.shape.length perm? = .ok perm) :
    isValidPerm perm = true ∧ perm.size = x.shape.length ∧
    ∃ y : TensorVal UInt16,
      evalTranspose perm x = some y ∧
      y.shape = transposeShape x.shape perm ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  obtain ⟨hVal, hSz⟩ := resolveOnnxTransposePerm_ok hRes
  have hNInPos : 0 < shapeProd x.shape :=
    shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hPos)
  have hCond : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) = true := by
    simp [hVal, hSz, hPos]
  refine ⟨hVal, hSz, ?_⟩
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNInPos]
  refine ⟨_, rfl, rfl, fun hNN idx => ?_⟩
  dsimp only; split <;> exact hNN _

private def swap0 (p0 a : Nat) : Nat :=
  if a == p0 then 0 else if a == 0 then p0 else a

private theorem swap0_inv (p0 a : Nat) : swap0 p0 (swap0 p0 a) = a := by
  unfold swap0
  by_cases h1 : a = p0
  · subst h1; by_cases h2 : a = 0 <;> simp [h2]
  · by_cases h2 : a = 0
    · subst h2; simp
    · simp [h1, h2]

private theorem listElem_map_swap0 (p0 x : Nat) (ys : List Nat) :
    List.elem (swap0 p0 x) (ys.map (swap0 p0)) = List.elem x ys := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    simp only [List.map_cons, List.elem_cons]
    have hEq : (swap0 p0 x == swap0 p0 y) = (x == y) := by
      cases h : (x == y)
      · have hNe : x ≠ y := by simpa using h
        have hNeS : swap0 p0 x ≠ swap0 p0 y := fun hs =>
          hNe (by have := congrArg (swap0 p0) hs; simpa [swap0_inv] using this)
        exact beq_false_of_ne hNeS
      · have hE : x = y := beq_iff_eq.mp h; subst hE; simp
    rw [hEq, ih]

private theorem listNodupB_map_swap0 (p0 : Nat) (l : List Nat) :
    listNodupB (l.map (swap0 p0)) = listNodupB l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listNodupB, listElem_map_swap0, ih]

private theorem findIdxNat_map_swap0 (p0 : Nat) (l : List Nat) (a : Nat) :
    findIdxNat (l.map (swap0 p0)) a = findIdxNat l (swap0 p0 a) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, findIdxNat]
    have hEq : (swap0 p0 x == a) = (x == swap0 p0 a) := by
      by_cases h : x = swap0 p0 a
      · subst h; simp [swap0_inv]
      · have hNe : swap0 p0 x ≠ a := fun hs =>
          h (by have := congrArg (swap0 p0) hs; simpa [swap0_inv] using this)
        rw [beq_false_of_ne h, beq_false_of_ne hNe]
    rw [hEq, ih]

private theorem findIdxNat_getElem_lt {l : List Nat} {a : Nat}
    (hNd : listNodupB l = true) (hLt : ∀ x ∈ l, x < l.length) (ha : a < l.length) :
    findIdxNat l a < l.length ∧ l.getD (findIdxNat l a) 0 = a := by
  have hMem : a ∈ l := by
    have hNodup : l.Nodup := by
      have aux : ∀ xs : List Nat, listNodupB xs = true → xs.Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
          refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
          intro hIn
          have hEl : List.elem x xs = true := List.elem_eq_true_of_mem hIn
          rw [hEl] at h; exact Bool.noConfusion h.1
      exact aux l hNd
    have hAllMem : ∀ n (xs : List Nat), xs.length = n → xs.Nodup → (∀ x ∈ xs, x < n) →
        ∀ k < n, k ∈ xs := by
      intro n xs hLen hN hB k hk
      induction n generalizing xs k with
      | zero => omega
      | succ n ih =>
        by_cases hMemK : k ∈ xs
        · exact hMemK
        · by_cases hMemN : n ∈ xs
          · have hKN : k ≠ n := fun h => hMemK (h ▸ hMemN)
            have hkLtN : k < n := by omega
            have hErLen : (xs.erase n).length = n := by
              rw [List.length_erase_of_mem hMemN, hLen]; omega
            have hErNd : (xs.erase n).Nodup := hN.erase n
            have hErB : ∀ x ∈ xs.erase n, x < n := by
              intro x hx
              have hIn : x ∈ xs := List.mem_of_mem_erase hx
              have hNeN : x ≠ n := fun h => by
                subst h; exact List.Nodup.not_mem_erase hN hx
              have := hB x hIn; omega
            exact List.mem_of_mem_erase (ih (xs.erase n) hErLen hErNd hErB k hkLtN)
          · have hSub : ∀ x ∈ xs, x < n := fun x hx => by
              have := hB x hx; have : x ≠ n := fun h => hMemN (h ▸ hx); omega
            cases xs with
            | nil => simp at hLen
            | cons x0 xr =>
              have hXrLen : xr.length = n := by simpa using hLen
              have hXrNd : xr.Nodup := (List.nodup_cons.mp hN).2
              have hX0NotIn : x0 ∉ xr := (List.nodup_cons.mp hN).1
              have hX0In := ih xr hXrLen hXrNd (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
                x0 (hSub x0 List.mem_cons_self)
              exact False.elim (hX0NotIn hX0In)
    exact hAllMem l.length l rfl hNodup hLt a ha
  have aux2 : ∀ (ys : List Nat), a ∈ ys → findIdxNat ys a < ys.length ∧ ys.getD (findIdxNat ys a) 0 = a := by
    intro ys; induction ys with
    | nil => intro h; cases h
    | cons y ys' ihy =>
      intro h; simp only [findIdxNat]
      by_cases hy : y = a
      · subst hy; simp
      · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2⟩ := ihy ((List.mem_cons.mp h).resolve_left (Ne.symm hy))
        refine ⟨by simp; omega, ?_⟩
        rw [show 1 + findIdxNat ys' a = (findIdxNat ys' a) + 1 by omega]
        exact h2
  exact aux2 l hMem

theorem evalTranspose_4d_swap_axis0 {x : TensorVal UInt16} {c h w : Nat} {perm : Array Nat}
    (hSh : x.shape = [1, c, h, w])
    (hPos : x.shape.all (· > 0) = true)
    (hVal : isValidPerm perm = true)
    (hSz : perm.size = 4)
    (hUnit : x.shape.getD (perm.getD 0 0) 0 = 1) :
    let p0 := perm.getD 0 0
    let perm' := perm.map fun a => if a == p0 then 0 else if a == 0 then p0 else a
    evalTranspose perm' x = evalTranspose perm x := by
  intro p0 perm'
  have hValSplit : perm.all (· < perm.size) = true ∧ listNodupB perm.toList = true := by
    simpa [isValidPerm, Bool.and_eq_true] using hVal
  have hp0Lt : p0 < 4 := by
    have h0Lt : 0 < perm.size := by omega
    have hGet : p0 = perm[0]'h0Lt := by simp [p0, Array.getElem?_eq_getElem h0Lt]
    rw [hGet, ← hSz]
    exact of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 0 h0Lt)
  have hPerm'Eq : perm' = perm.map (swap0 p0) := rfl
  have hPerm'Sz : perm'.size = 4 := by simp [perm', hSz]
  have hVal' : isValidPerm perm' = true := by
    simp only [isValidPerm, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Array.all_eq_true]; intro i hi
      rw [hPerm'Sz]
      have hiP : i < perm.size := by simpa [perm'] using hi
      have hAi : perm[i]'hiP < 4 := by
        have := of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 i hiP)
        omega
      simp only [perm', Array.getElem_map]
      by_cases h1 : perm[i]'hiP = p0
      · simp [h1]
      · by_cases h2 : perm[i]'hiP = 0
        · have h0Ne : 0 ≠ p0 := h2 ▸ h1
          simp [h2, h0Ne, hp0Lt]
        · simp [h1, h2, hAi]
    · rw [hPerm'Eq, Array.toList_map, listNodupB_map_swap0]
      exact hValSplit.2
  have hUnitSh : ([1, c, h, w] : List Nat).getD p0 0 = 1 := hSh ▸ hUnit
  have hGetSwap : ∀ a, x.shape.getD (swap0 p0 a) 0 = x.shape.getD a 0 := by
    intro a; unfold swap0
    by_cases h1 : a = p0
    · subst h1; simp [hSh]; exact hUnitSh.symm
    · by_cases h2 : a = 0
      · subst h2; simp [beq_false_of_ne h1, hSh]; exact hUnitSh
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
  have hOutShEq : transposeShape x.shape perm' = transposeShape x.shape perm := by
    unfold transposeShape
    rw [hPerm'Eq, Array.toList_map, List.map_map]
    congr 1; funext a; exact hGetSwap a
  have hNInPos : 0 < shapeProd x.shape := shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hPos)
  have hCond1 : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) = true := by
    rw [hVal, hPos, hSz, hSh]; rfl
  have hCond2 : (isValidPerm perm' && perm'.size == x.shape.length && x.shape.all (· > 0)) = true := by
    rw [hVal', hPos, hPerm'Sz, hSh]; rfl
  unfold evalTranspose
  simp only [hCond2, hCond1, ↓reduceIte, hNInPos, ↓reduceDIte]
  apply congrArg some
  apply tensorVal_ext_u16 hOutShEq
  intro i h1 h2
  dsimp only
  simp only [hOutShEq]
  have hOutPos : ∀ d ∈ transposeShape x.shape perm, d > 0 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨a, ha, rfl⟩
    have haLt : a < 4 := by
      rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
      have hj' : j < perm.size := by simpa using hj
      have hGet : perm.toList[j]'hj = perm[j]'hj' := rfl
      rw [hGet]
      have := of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 j hj')
      omega
    have haX : a < x.shape.length := by rw [hSh]; exact haLt
    simp only [List.getD, List.getElem?_eq_getElem haX, Option.getD_some]
    exact (list_all_pos_iff x.shape).mp hPos _ (List.getElem_mem haX)
  have hUnfLt := unflatten_lt (transposeShape x.shape perm) hOutPos i h2
  have hUnfLen := unflatten_length (transposeShape x.shape perm) i
  have hOutLen : (transposeShape x.shape perm).length = 4 := by
    simp [transposeShape, hSz]
  have hPermMemLt : ∀ a ∈ perm.toList, a < perm.toList.length := by
    intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
    have hj' : j < perm.size := by simpa using hj
    simpa using of_decide_eq_true (Array.all_eq_true.mp hValSplit.1 j hj')
  have hCoordZero : ∀ a < 4, x.shape.getD a 0 = 1 →
      (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm).getD a 0) 0 = 0 := by
    intro a ha hA1
    have haLen : a < perm.toList.length := by simpa [hSz] using ha
    have ⟨hFiLt, hFiEq⟩ := findIdxNat_getElem_lt hValSplit.2 hPermMemLt haLen
    have hInvA : (invPerm perm).getD a 0 = findIdxNat perm.toList a := by
      have haP : a < perm.size := by omega
      simp [invPerm, Array.getD, haP]
    rw [hInvA]
    have hFiOut : findIdxNat perm.toList a < (transposeShape x.shape perm).length := by
      rw [hOutLen]; simpa [hSz] using hFiLt
    have hFiUnf : findIdxNat perm.toList a < (unflatten (transposeShape x.shape perm) i).length :=
      hUnfLen.symm ▸ hFiOut
    have hLtDim := hUnfLt (findIdxNat perm.toList a) hFiOut
    have hDimEq : (transposeShape x.shape perm)[findIdxNat perm.toList a]'hFiOut = 1 := by
      simp only [transposeShape, List.getElem_map]
      have hPermElem : perm.toList[findIdxNat perm.toList a]'(by simpa [hSz, hOutLen] using hFiOut) = a := by
        simpa [List.getD, List.getElem?_eq_getElem hFiLt] using hFiEq
      rw [hPermElem]; exact hA1
    have hZero : (unflatten (transposeShape x.shape perm) i)[findIdxNat perm.toList a]'hFiUnf = 0 := by
      omega
    simp [List.getD, List.getElem?_eq_getElem hFiUnf, hZero]
  have hInCoordsEq :
      ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm').getD a 0) 0) =
      ((List.range x.shape.length).map fun a =>
        (unflatten (transposeShape x.shape perm) i).getD ((invPerm perm).getD a 0) 0) := by
    apply List.map_congr_left
    intro a ha
    have ha4 : a < 4 := by have := List.mem_range.mp ha; rw [hSh] at this; exact this
    have hInv' : (invPerm perm').getD a 0 = (invPerm perm).getD (swap0 p0 a) 0 := by
      have hSwapLt : swap0 p0 a < 4 := by
        unfold swap0
        by_cases h1 : a = p0
        · simp [h1]
        · by_cases h2 : a = 0
          · have h0Ne : 0 ≠ p0 := h2 ▸ h1
            simp [h2, h0Ne, hp0Lt]
          · simp [h1, h2, ha4]
      simp [invPerm, Array.getD, hSz, ha4, hSwapLt, hPerm'Eq, Array.toList_map, findIdxNat_map_swap0]
    rw [hInv']
    by_cases h1 : a = p0
    · subst h1
      rw [show swap0 p0 p0 = 0 by simp [swap0]]
      rw [hCoordZero 0 (by decide) (by rw [hSh]; rfl), hCoordZero p0 hp0Lt hUnit]
    · by_cases h2 : a = 0
      · subst h2
        rw [show swap0 p0 0 = p0 by simp [swap0, beq_false_of_ne h1]]
        rw [hCoordZero p0 hp0Lt hUnit, hCoordZero 0 (by decide) (by rw [hSh]; rfl)]
      · rw [show swap0 p0 a = a by simp [swap0, beq_false_of_ne h1, beq_false_of_ne h2]]
  simp only [hInCoordsEq]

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
