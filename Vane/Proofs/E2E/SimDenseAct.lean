module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimNormActHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.E2E.Surface
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Dense Activation & InstanceNorm Simulation (`Vane.Proofs.E2E.SimDenseAct`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerLeakyRelu_sim` (`LeakyRelu`, opset ≥ 6)
- `lowerElu_sim` (`Elu`, opset ≥ 6)
- `lowerSwish_sim` (`Swish`, opset ≥ 24, `alpha = 1.0`)
- `lowerAbs_sim` (`Abs`, opset ≥ 6)
- `lowerExp_sim` (`Exp`, opset ≥ 6)
- `lowerPReLU_sim` (`PRelu`, opset ≥ 9, unidirectional broadcast)
- `lowerInstanceNorm_sim` (`InstanceNormalization`, opset ≥ 6, 4D & 3D)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Constant Serialization & Binary Helpers (Reused by `SimDenseSpatial`)
-- ============================================================================

/-- Evaluating a `CoreOp.const (.fp16 (tensorValToFp16Bytes tv))` node with shape `outSh`
    matching `shapeProd outSh = shapeProd tv.shape` yields the reshaped `TensorVal UInt16`. -/
theorem evalNode_const_tensorValToFp16Bytes
    {nodeName : String} {outVid : ValueId} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hPos : outSh.all (· > 0) = true)
    (hProd : shapeProd outSh = shapeProd tv.shape) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .const (.fp16 (tensorValToFp16Bytes tv))
      inputs := #[]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor {
      shape := outSh
      data := fun idx => tv.data ⟨idx.val, hProd ▸ idx.isLt⟩
    })) := by
  let tvOut : TensorVal UInt16 := {
    shape := outSh
    data := fun idx => tv.data ⟨idx.val, hProd ▸ idx.isLt⟩
  }
  have hWordsSz : (Array.ofFn (n := shapeProd tv.shape) fun i => tv.data i).size = shapeProd tv.shape :=
    Array.size_ofFn
  have hBytesSz : (tensorValToFp16Bytes tv).size = 2 * shapeProd outSh := by
    unfold tensorValToFp16Bytes
    rw [wordsToFp16Bytes_size, hWordsSz, hProd]
  have hPosArr : TensorType.hasPositiveDims { shape := outSh.toArray, dtype := .fp16 } = true := by
    unfold TensorType.hasPositiveDims
    rw [← Array.all_toList]; simpa using hPos
  have hPayload : constPayloadToF16Words? (.fp16 (tensorValToFp16Bytes tv)) .fp16 (shapeProd outSh) =
      some (f16BytesToWords (tensorValToFp16Bytes tv)) := by
    unfold constPayloadToF16Words?; simp [hBytesSz]
  have hTvEq : ({ shape := outSh, data := fun idx => (f16BytesToWords (tensorValToFp16Bytes tv)).getD idx.val 0 } : TensorVal UInt16) = tvOut := by
    have hDataEq : (fun idx : Fin (shapeProd outSh) => (f16BytesToWords (tensorValToFp16Bytes tv)).getD idx.val 0) =
        (fun idx : Fin (shapeProd outSh) => tv.data ⟨idx.val, hProd ▸ idx.isLt⟩) := by
      funext idx
      unfold tensorValToFp16Bytes
      have hiT : idx.val < shapeProd tv.shape := hProd ▸ idx.isLt
      have hGet := f16BytesToWords_wordsToFp16Bytes_getD
        (Array.ofFn (n := shapeProd tv.shape) fun j => tv.data j) idx.val (by rw [hWordsSz]; exact hiT)
      simpa [Array.getElem_ofFn] using hGet
    exact congrArg (TensorVal.mk outSh) hDataEq
  exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [] outVid
    { shape := outSh.toArray, dtype := .fp16 } tvOut rfl (by simp [lookupAll])
    (by
      simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
        unliftFp16Tensors?, coreFp16EvalCompute, hPosArr, List.toList_toArray, hPayload,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, List.map_cons, List.map_nil,
        Option.some.injEq, List.cons.injEq, and_true]
      exact congrArg liftFp16Tensor hTvEq)
    rfl

/-- Specialization of `evalNode_const_tensorValToFp16Bytes` when `outSh = tv.shape`. -/
theorem evalNode_const_tensorValToFp16Bytes_self
    {nodeName : String} {outVid : ValueId}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hPos : tv.shape.all (· > 0) = true) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .const (.fp16 (tensorValToFp16Bytes tv))
      inputs := #[]
      outputs := #[(outVid, { shape := tv.shape.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor tv)) := by
  simpa using evalNode_const_tensorValToFp16Bytes (nodeName := nodeName) (outVid := outVid)
    (envCur := envCur) (tv := tv) hPos rfl

private theorem bcastCompatible_props_dense {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; dsimp only at hoc hoh how; rw [hoc, hoh, how]; rfl

/-- `evalCoreBinaryVal` existence and non-NaN guarantee for `.max` and `.min`. -/
theorem evalCoreBinaryVal_max_min_exists
    {bop : ElemBinaryOp} (hBop : bop = .max ∨ bop = .min)
    (lhs rhs : TensorVal UInt16) (outSh : List Nat) (outD lhsD rhsD : TensorDims)
    (hOutD : logicalToDims? outSh = some outD)
    (hAlignL : alignToLogical? lhs.shape outSh = some lhsD)
    (hAlignR : alignToLogical? rhs.shape outSh = some rhsD)
    (hRank : max lhs.shape.length rhs.shape.length = outSh.length)
    (hBc : bcastCompatible lhsD rhsD outD = true) :
    ∃ y : TensorVal UInt16,
      evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hLPos := alignToLogical_pos hAlignL
  have hRPos := alignToLogical_pos hAlignR
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props_dense hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by simp [hRank]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  rcases hBop with rfl | rfl
  · refine ⟨tensorToTensorValLogical outSh outD hOutD fun ch r col =>
      peF16Binary .max ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col), ?_, rfl,
      fun idx => isF16NaN_peF16Binary .max _ _⟩
    unfold evalCoreBinaryVal
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · refine ⟨tensorToTensorValLogical outSh outD hOutD fun ch r col =>
      peF16Binary .min ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col), ?_, rfl,
      fun idx => isF16NaN_peF16Binary .min _ _⟩
    unfold evalCoreBinaryVal
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl

-- ============================================================================
-- 2. Scalar Bit-Exact Identity: `peF16Binary .max u 0x0000 = neRelu u`
-- ============================================================================

private theorem nat_log2_subnormal_lt_ten {f : Nat} (hf : f < 1024) : Nat.log2 f < 10 := by
  by_cases h0 : f = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mpr (by simpa using hf)

private theorem nat_log2_normal_eq_ten {f : Nat} (hf : f < 1024) : Nat.log2 (1024 + f) = 10 := by
  have hGe : 10 ≤ Nat.log2 (1024 + f) := (Nat.le_log2 (by omega)).mpr (by omega)
  have hLt : Nat.log2 (1024 + f) < 11 := (Nat.log2_lt (by omega)).mpr (by omega)
  omega

private theorem scaleRna_roundtrip_pos (f k : Nat) (hk : 0 < k) :
    scaleRna (f * 2 ^ k) (-(k : Int)) = f := by
  unfold scaleRna
  have hNotGe : ¬(-(k : Int) ≥ 0) := by omega
  simp only [hNotGe, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
  have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hHalfLt : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hPowPos (by omega)
  have hEq : (f * 2 ^ k + 2 ^ k / 2) / 2 ^ k = f + (2 ^ k / 2) / 2 ^ k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPowPos, Nat.add_comm]
  rw [hEq, Nat.div_eq_of_lt hHalfLt, Nat.add_zero]

private theorem u16_and_7c00_eq_e_mul (u : UInt16) (huLt32k : u.toNat < 32768) :
    (u &&& 0x7c00).toNat = (u.toNat / 1024) * 1024 := by
  rw [UInt16.toNat_and]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hMul : ((u.toNat / 1024) * 1024).testBit i =
      if i ≥ 10 then (u.toNat / 1024).testBit (i - 10) else false := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases h10 : i ≥ 10 <;> simp [h10]
  rw [hMul]
  by_cases h10 : i < 10
  · have hNot10 : ¬(i ≥ 10) := by omega
    have h7c : (31744 : Nat).testBit i = false := by
      have hC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hNot10, show (0x7c00 : UInt16).toNat = 31744 from rfl, h7c]
  · have hGe10 : i ≥ 10 := by omega
    simp only [hGe10, ↓reduceIte]
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      show 10 + (i - 10) = i by omega]
    by_cases h15 : i < 15
    · have h7c : (31744 : Nat).testBit i = true := by
        have hCases : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide
      simp [show (0x7c00 : UInt16).toNat = 31744 from rfl, h7c]
    · have huI : u.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc u.toNat < 2 ^ 15 := huLt32k
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
      simp [huI]

private theorem f16Exact_round16_ofBits_nonneg (u : UInt16)
    (hSign : (u >>> 15 == 1) = false) :
    F16Exact.round16 (F16Exact.ofBits u) = neNorm u := by
  have huLt : u.toNat < 65536 := UInt16.toNat_lt_size u
  have hSign0 : u.toNat / 32768 = 0 := by
    have hSh : (u >>> 15).toNat = u.toNat / 32768 := by
      rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hNe1 : (u >>> 15).toNat ≠ 1 := by
      intro h1
      have hEq : (u >>> 15 == 1) = true :=
        beq_iff_eq.mpr (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1)))
      rw [hSign] at hEq; cases hEq
    omega
  have huLt32k : u.toNat < 32768 := by omega
  let e := ((u >>> 10) &&& 0x1f).toNat
  let f := (u &&& 0x3ff).toNat
  have heEq : e = u.toNat / 1024 := by
    show ((u >>> 10) &&& 0x1f).toNat = u.toNat / 1024
    rw [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change (u.toNat / 1024) &&& 31 = u.toNat / 1024
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hfEq : f = u.toNat % 1024 := by
    show (u &&& 0x3ff).toNat = u.toNat % 1024
    rw [UInt16.toNat_and, show (0x3ff : UInt16).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hfLt : f < 1024 := by rw [hfEq]; exact Nat.mod_lt _ (by omega)
  have huDecomp : u.toNat = e * 1024 + f := by rw [heEq, hfEq]; omega
  have huNeNegZero : (u == 0x8000) = false := by
    rw [beq_eq_false_iff_ne]; intro h; subst h; simp at huLt32k
  have hAnd7c : (u &&& 0x7c00).toNat = e * 1024 := by
    rw [u16_and_7c00_eq_e_mul u huLt32k, heEq]
  by_cases he0 : e = 0
  · have hOf : F16Exact.ofBits u = ⟨false, f, -24⟩ := by
      unfold F16Exact.ofBits; simp [show ((u >>> 10) &&& 0x1f).toNat = e from rfl, he0, hSign,
        show (u &&& 0x3ff).toNat = f from rfl]
    have hNotInf : ((u &&& 0x7c00) == 0x7c00) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg UInt16.toNat h; rw [hAnd7c, he0] at this; simp at this
    rw [hOf]; unfold F16Exact.round16 neNorm
    simp only [huNeNegZero, hNotInf, Bool.false_eq_true, ↓reduceIte]
    by_cases hf0 : f = 0
    · simp only [hf0, beq_self_eq_true, ↓reduceIte]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change 0 = u.toNat; omega
    · have hfNe0 : (f == 0) = false := beq_false_of_ne hf0
      simp only [hfNe0, Bool.false_eq_true, ↓reduceIte]
      have hlLt : Nat.log2 f < 10 := nat_log2_subnormal_lt_ten hfLt
      have hKPos : 0 < 10 - Nat.log2 f := by omega
      have hN1Eq : scaleRna f (10 - (Nat.log2 f : Int)) = f * 2 ^ (10 - Nat.log2 f) := by
        unfold scaleRna
        have hGe0 : (10 - (Nat.log2 f : Int)) ≥ 0 := by omega
        have hToNat : (10 - (Nat.log2 f : Int)).toNat = 10 - Nat.log2 f := by omega
        simp only [hGe0, ↓reduceIte, hToNat]
      have hN1Lt : f * 2 ^ (10 - Nat.log2 f) < 2048 := by
        have hfLtPow : f < 2 ^ (Nat.log2 f + 1) := (Nat.log2_lt hf0).mp (Nat.lt_succ_self _)
        calc f * 2 ^ (10 - Nat.log2 f) < 2 ^ (Nat.log2 f + 1) * 2 ^ (10 - Nat.log2 f) :=
              Nat.mul_lt_mul_of_pos_right hfLtPow (Nat.two_pow_pos _)
          _ = 2 ^ (Nat.log2 f + 1 + (10 - Nat.log2 f)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ 11 := by congr 1; omega
          _ = 2048 := by decide
      have hN1Ne : (f * 2 ^ (10 - Nat.log2 f) == 2048) = false := beq_false_of_ne (by omega)
      have hNotGe16 : ¬((Nat.log2 f : Int) + (-24 : Int) ≥ 16) := by omega
      have hNotGeM14 : ¬((Nat.log2 f : Int) + (-24 : Int) ≥ -14) := by omega
      have hN2Eq : scaleRna (f * 2 ^ (10 - Nat.log2 f)) ((Nat.log2 f : Int) + (-24 : Int) + 14) = f := by
        rw [show ((Nat.log2 f : Int) + (-24 : Int) + 14) = -((10 - Nat.log2 f : Nat) : Int) by omega]
        exact scaleRna_roundtrip_pos f (10 - Nat.log2 f) hKPos
      simp only [hN1Eq, hN1Ne, Bool.false_eq_true, ↓reduceIte, hNotGe16, hNotGeM14, hN2Eq, hfNe0, Nat.zero_add]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change f.toUInt16.toNat = u.toNat
      rw [show f.toUInt16 = UInt16.ofNat f from rfl, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  · have hOf : F16Exact.ofBits u = ⟨false, 1024 + f, (e : Int) - 25⟩ := by
      unfold F16Exact.ofBits; simp [show ((u >>> 10) &&& 0x1f).toNat = e from rfl, beq_false_of_ne he0, hSign,
        show (u &&& 0x3ff).toNat = f from rfl]
    have hMagNe0 : (1024 + f == 0) = false := beq_false_of_ne (by omega)
    have hL10 : Nat.log2 (1024 + f) = 10 := nat_log2_normal_eq_ten hfLt
    have hCast10 : ((10 : Nat) : Int) = 10 := rfl
    have hN1Eq : scaleRna (1024 + f) (10 - (10 : Int)) = 1024 + f := by unfold scaleRna; simp
    have hN1Ne : (1024 + f == 2048) = false := beq_false_of_ne (by omega)
    rw [hOf]; unfold F16Exact.round16 neNorm
    dsimp only
    simp only [huNeNegZero, hMagNe0, Bool.false_eq_true, ↓reduceIte, hL10, hCast10, hN1Eq, hN1Ne]
    by_cases he31 : e = 31
    · have hIsInf : ((u &&& 0x7c00) == 0x7c00) = true := by
        rw [beq_iff_eq]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (u &&& 0x7c00).toNat = 0x7c00
        rw [hAnd7c, he31]
      have hGe16 : (10 : Int) + ((e : Int) - 25) ≥ 16 := by omega
      simp only [hIsInf, hGe16, ↓reduceIte, Nat.zero_add]
      have hAndFc : (u &&& 0xfc00) = 0x7c00 := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (u &&& 0xfc00).toNat = (0x7c00 : UInt16).toNat
        have hEq : (u &&& 0xfc00).toNat = (u &&& 0x7c00).toNat := by
          rw [UInt16.toNat_and, UInt16.toNat_and]
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and]
          by_cases hi : i = 15
          · subst hi; simp [Nat.testBit_lt_two_pow (show u.toNat < 2 ^ 15 from huLt32k)]
          · have h1 : (0xfc00 : UInt16).toNat.testBit i = (0x7c00 : UInt16).toNat.testBit i := by
              by_cases hi16 : i < 15
              · exact (by decide : ∀ j : Fin 15, (0xfc00 : UInt16).toNat.testBit j.val = (0x7c00 : UInt16).toNat.testBit j.val) ⟨i, hi16⟩
              · rw [Nat.testBit_lt_two_pow (by calc (0xfc00 : UInt16).toNat < 2 ^ 16 := by decide
                      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)),
                    Nat.testBit_lt_two_pow (by calc (0x7c00 : UInt16).toNat < 2 ^ 16 := by decide
                      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))]
            rw [h1]
        rw [hEq, hAnd7c, he31]; rfl
      rw [hAndFc]; rfl
    · have hNotInf : ((u &&& 0x7c00) == 0x7c00) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := congrArg UInt16.toNat h; rw [hAnd7c] at this
        have : e * 1024 = 31 * 1024 := this; omega
      have hNotGe16 : ¬((10 : Int) + ((e : Int) - 25) ≥ 16) := by omega
      have hGeM14 : (10 : Int) + ((e : Int) - 25) ≥ -14 := by omega
      have hExpNat : ((10 : Int) + ((e : Int) - 25) + 15).toNat = e := by omega
      simp only [hNotInf, hNotGe16, hGeM14, Bool.false_eq_true, ↓reduceIte, hExpNat, Nat.zero_add]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (e * 1024 + (1024 + f - 1024)).toUInt16.toNat = u.toNat
      rw [show (e * 1024 + (1024 + f - 1024)).toUInt16 = UInt16.ofNat (e * 1024 + (1024 + f - 1024)) from rfl,
        UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

/-- Hardware PE binary `max(u, +0.0)` equals `neRelu u` identically on all 65,536 FP16 words
    (including `-0.0`, subnormals, `±Inf`, and every NaN payload). -/
theorem peF16Binary_max_zero_eq_neRelu (u : UInt16) :
    peF16Binary .max u 0x0000 = neRelu u := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    (if (F16Exact.ofBits 0x0000).le (F16Exact.ofBits u) then F16Exact.ofBits u else F16Exact.ofBits 0x0000))) = neRelu u
  have hOf0 : F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ := rfl
  rw [hOf0]
  have huLt65 : u.toNat < 65536 := UInt16.toNat_lt_size u
  cases hS : (u >>> 15 == 1) with
  | false =>
    have hLe : F16Exact.le ⟨false, 0, -24⟩ (F16Exact.ofBits u) = true := by
      unfold F16Exact.le F16Exact.sigAt F16Exact.ofBits
      simp only [hS, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.zero_mul]
      split <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
        exact Int.natCast_nonneg _
    simp only [hLe, ↓reduceIte]
    have hR1 := f16Exact_round16_ofBits_nonneg u hS
    have huLt : u.toNat < 32768 := by
      have hSh : (u >>> 15).toNat = u.toNat / 32768 := by
        rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hNe1 : (u >>> 15).toNat ≠ 1 := by
        intro h1; rw [beq_eq_false_iff_ne] at hS
        exact hS (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1)))
      omega
    have hNLt : (neNorm u).toNat < 32768 := by
      unfold neNorm
      split
      · decide
      · split
        · rw [UInt16.toNat_and]
          calc (u.toNat &&& (0xfc00 : UInt16).toNat) ≤ u.toNat := Nat.and_le_left
            _ < 32768 := huLt
        · exact huLt
    have hNormSign0 : ((neNorm u) >>> 15 == 1) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg UInt16.toNat h
      rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h1
      change (neNorm u).toNat / 32768 = 1 at h1; omega
    have hNormBit : ((neNorm u) &&& 0x8000 != 0) = false := by
      rw [bne_eq_false_iff_eq]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((neNorm u) &&& 0x8000).toNat = 0
      rw [UInt16.toNat_and]; change (neNorm u).toNat &&& 32768 = 0
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases hi : i = 15
      · subst hi; simp [Nat.testBit_lt_two_pow (show (neNorm u).toNat < 2 ^ 15 from hNLt)]
      · have : (32768 : Nat).testBit i = false := by
          rw [show (32768 : Nat) = 2 ^ 15 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm hi)
        simp [this]
    rw [hR1, f16Exact_round16_ofBits_nonneg _ hNormSign0, neNorm_idem]
    unfold neRelu; simp only [hNormBit, Bool.false_eq_true, ↓reduceIte]
  | true =>
    by_cases hNeg0 : u = 0x8000
    · subst hNeg0; decide
    · have huGe : u.toNat ≥ 32768 := by
        have h1 : (u >>> 15).toNat = 1 := congrArg UInt16.toNat (beq_iff_eq.mp hS)
        rw [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h1
        change u.toNat / 32768 = 1 at h1; omega
      have huGt : u.toNat > 32768 := by
        have hNe : u.toNat ≠ 32768 := fun h => hNeg0 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
      have hMagPos : 0 < (F16Exact.ofBits u).mag := by
        unfold F16Exact.ofBits
        by_cases he0 : (((u >>> 10) &&& 0x1f).toNat == 0) = true
        · simp only [he0, ↓reduceIte]
          have heZ : ((u >>> 10) &&& 0x1f).toNat = 0 := beq_iff_eq.mp he0
          have hE : (u.toNat / 1024) % 32 = 0 := by
            rw [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at heZ
            change (u.toNat / 1024) &&& 31 = 0 at heZ
            rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at heZ
            exact heZ
          have hF : (u &&& 0x3ff).toNat = u.toNat % 1024 := by
            rw [UInt16.toNat_and, show (0x3ff : UInt16).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          rw [hF]; omega
        · simp only [Bool.eq_false_iff.mpr he0, Bool.false_eq_true, ↓reduceIte]; omega
      have hNegTrue : (F16Exact.ofBits u).neg = true := by
        unfold F16Exact.ofBits
        by_cases he0 : (((u >>> 10) &&& 0x1f).toNat == 0) = true
        · simp only [he0, ↓reduceIte, hS]
        · simp only [Bool.eq_false_iff.mpr he0, Bool.false_eq_true, ↓reduceIte, hS]
      have hLeFalse : F16Exact.le ⟨false, 0, -24⟩ (F16Exact.ofBits u) = false := by
        unfold F16Exact.le F16Exact.sigAt
        simp only [hNegTrue, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.zero_mul, decide_eq_false_iff_not]
        have hCastPos : (0 : Int) < ((F16Exact.ofBits u).mag : Int) * (2 : Int) ^ ((F16Exact.ofBits u).exp - min (-24) (F16Exact.ofBits u).exp).toNat :=
          Int.mul_pos (Int.natCast_pos.mpr hMagPos) (Int.pow_pos (by decide))
        omega
      have hNormSign1 : ((neNorm u) &&& 0x8000 != 0) = true := by
        have hNeNeg0B : (u == 0x8000) = false := beq_false_of_ne hNeg0
        unfold neNorm; simp only [hNeNeg0B, Bool.false_eq_true, ↓reduceIte]
        have hBit15 : u.toNat.testBit 15 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show u.toNat / 2 ^ 15 % 2 = 1 by omega]
        have hTest : ∀ x : UInt16, x.toNat.testBit 15 = true → (x &&& 0x8000 != 0) = true := by
          intro x hx
          rw [bne_iff_ne]; intro h
          have h0 := congrArg (fun y : UInt16 => y.toNat.testBit 15) h
          rw [UInt16.toNat_and, Nat.testBit_and, hx] at h0
          have h15 : (0x8000 : UInt16).toNat.testBit 15 = true := by decide
          rw [h15] at h0; cases h0
        split
        · apply hTest; rw [UInt16.toNat_and, Nat.testBit_and, hBit15]; decide
        · exact hTest u hBit15
      simp only [hLeFalse, Bool.false_eq_true, ↓reduceIte]
      unfold neRelu; simp only [hNormSign1, ↓reduceIte]; rfl

-- ============================================================================
-- 3. Single-Op Activations: `LeakyRelu`, `Elu`, `Swish`, `Abs`, `Exp`
-- ============================================================================

/-- Shared helper closing `lowerUnshiftedLutOp` proofs for `LeakyRelu`, `Elu`, `Swish`, `Exp`. -/
private theorem lowerUnshiftedLutOp_ext_sim
    {opName : String} {lspec : Lut.LutSpec}
    {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap} {nds : List (IRNode CoreOp)}
    {nd : OnnxNode} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOut1 : nd.outputs.size = 1)
    (hStep : lowerUnshiftedLutOp opName lspec st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ (tvIn yOnnx : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn ∧
      evalOnnxCoreLutTensor opName (.lut lspec) tvIn = .ok yOnnx ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      LowerStateRel { st with nextVid := nv1, mp := mp1 }
        { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } envCore' ∧
      (AllNonNaNExt st evalSt →
        evalNodes coreFp16QuantSem envCore nds = some envCore' ∧
        AllNonNaNExt { st with nextVid := nv1, mp := mp1 }
          { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env }) := by
  obtain ⟨_, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  unfold lowerUnshiftedLutOp at hStep
  dsimp only at hStep
  obtain ⟨⟨⟩, _, h5⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hAct, h6⟩ := except_bind_ok h5
  obtain ⟨coreSh, hValSh, h7⟩ := except_bind_ok h6
  obtain ⟨⟨⟩, hLutOk, h8⟩ := except_bind_ok h7
  cases h8
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, hEvLut, hYSh, hYNN, hNdOnnx, hNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (outVid := st.nextVid) hValSh hLutOk hTvSh hCoreIn
  refine ⟨tvIn, yOnnx, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    hOnnxIn, hEvLut, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
  · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
      hYSh (hDimsFn rfl) (Env.set_eq _ _ _)
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
      (fun v hv => by
        have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN

theorem lowerLeakyRelu_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "LeakyRelu")
    (hStep : lowerLeakyRelu opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerLeakyRelu at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨alphaBits, hAttr, h3⟩ := except_bind_ok h2
  obtain ⟨hFin32, h4⟩ := except_ite_throw_any h3
  obtain ⟨hFin16, h5⟩ := except_ite_throw_any h4
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨tvIn, yOnnx, envCore', hOnnxIn, hEvLut, hEvNds, hRel', hNN'⟩ :=
    lowerUnshiftedLutOp_ext_sim hFresh hOut1 h5 hRel
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxLeakyRelu
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAttr, hFin32, hFin16, hOnnxIn, hEvLut]
  exact ⟨_, envCore', hEval, hEvNds, hRel', hNN'⟩

theorem lowerElu_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Elu")
    (hStep : lowerElu opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerElu at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨alphaBits, hAttr, h3⟩ := except_bind_ok h2
  obtain ⟨hFin32, h4⟩ := except_ite_throw_any h3
  obtain ⟨hFin16, h5⟩ := except_ite_throw_any h4
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨tvIn, yOnnx, envCore', hOnnxIn, hEvLut, hEvNds, hRel', hNN'⟩ :=
    lowerUnshiftedLutOp_ext_sim hFresh hOut1 h5 hRel
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxElu
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAttr, hFin32, hFin16, hOnnxIn, hEvLut]
  exact ⟨_, envCore', hEval, hEvNds, hRel', hNN'⟩

theorem lowerSwish_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Swish")
    (hStep : lowerSwish opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerSwish at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨alphaBits, hAttr, h3⟩ := except_bind_ok h2
  obtain ⟨hOne, h4⟩ := except_ite_throw_any h3
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨tvIn, yOnnx, envCore', hOnnxIn, hEvLut, hEvNds, hRel', hNN'⟩ :=
    lowerUnshiftedLutOp_ext_sim hFresh hOut1 h4 hRel
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxSwish
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAttr, hOne, hOnnxIn, hEvLut]
  exact ⟨_, envCore', hEval, hEvNds, hRel', hNN'⟩

theorem lowerExp_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Exp")
    (hStep : lowerExp opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerExp at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨tvIn, yOnnx, envCore', hOnnxIn, hEvLut, hEvNds, hRel', hNN'⟩ :=
    lowerUnshiftedLutOp_ext_sim hFresh hOut1 h3 hRel
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxExp
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAt, hOnnxIn, hEvLut]
  exact ⟨_, envCore', hEval, hEvNds, hRel', hNN'⟩

theorem lowerAbs_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Abs")
    (hStep : lowerAbs opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerAbs at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨⟨⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨⟨inVid, inShape⟩, hAct, h5⟩ := except_bind_ok h4
  dsimp only at h5
  obtain ⟨coreSh, hValSh, h6⟩ := except_bind_ok h5
  cases h6
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, hEvAbs, hYSh, hNdOnnx⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .abs) (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (outVid := st.nextVid) (dagOp := .peAbs) rfl hValSh hTvSh hCoreIn
  have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    evalOnnxCoreUnaryTensor_nonNaN (dagOp := .peAbs) rfl trivial hEvAbs
  have hNdCore := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdOnnx
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxAbs
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAt, hOnnxIn, hEvAbs]
  refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    hEval, by simp only [evalNodes, hNdOnnx], ?_,
    fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
  · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
      hYSh (hDimsFn rfl) (Env.set_eq _ _ _)
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
      (fun v hv => by
        have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN

-- ============================================================================
-- 4. `lowerPReLU_sim`
-- ============================================================================

private theorem alignToLogical?_self {sh : List Nat} {d : TensorDims} (hD : logicalToDims? sh = some d) :
    alignToLogical? sh sh = some d := by
  have hPos := logicalToDims?_all_pos hD
  unfold alignToLogical?
  simp only [hPos, Bool.not_true, Nat.lt_irrefl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_self, List.replicate_zero, List.nil_append]
  unfold logicalToDims? at hD
  split at hD
  · split at hD
    · rename_i c h w hc; cases hD; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [hc]
    · cases hD
  · split at hD
    · rename_i h m k hc; cases hD; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [hc]
    · cases hD
  · split at hD
    · rename_i c hc; cases hD; simp [hc]
    · cases hD
  · cases hD

private theorem alignToLogical?_nil {sh : List Nat} {d : TensorDims} (hD : logicalToDims? sh = some d) :
    alignToLogical? [] sh = some { c := 1, h := 1, w := 1 } := by
  unfold alignToLogical?
  simp only [show ([] : List Nat).all (· > 0) = true from rfl, Bool.not_true, List.length_nil,
    Nat.not_lt_zero, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_zero, List.append_nil]
  unfold logicalToDims? at hD
  split at hD
  · split at hD
    · rename_i c h w hc; cases hD; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [hc]
    · cases hD
  · split at hD
    · rename_i h m k hc; cases hD; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [hc]
    · cases hD
  · split at hD
    · rename_i c hc; cases hD; simp [hc]
    · cases hD
  · cases hD

private theorem validateCoreLutShape_none_2D {opName : String} {xShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName xShape = .ok coreSh)
    (hNone : logicalToDims? xShape = none) :
    ∃ m k, xShape = [m, k] ∧ m ≥ 2 ∧ k ≥ 1 ∧ coreSh = [1, m, k] ∧
      ∃ d3, logicalToDims? [1, m, k] = some d3 ∧ validateTensorDims d3 opName = .ok () := by
  unfold validateCoreLutShape at hVal
  rw [hNone] at hVal; dsimp only at hVal
  split at hVal
  · rename_i m k
    by_cases hMk : (decide (m ≥ 2) && decide (k ≥ 1)) = true
    · simp only [hMk, ↓reduceIte] at hVal
      have hB : m ≥ 2 ∧ k ≥ 1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hMk; exact hMk
      cases hD3 : logicalToDims? [1, m, k] with
      | none => rw [hD3] at hVal; cases hVal
      | some d3 =>
        rw [hD3] at hVal
        obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hVal; cases hP
        exact ⟨m, k, rfl, hB.1, hB.2, rfl, d3, hD3, hV⟩
    · simp only [Bool.eq_false_iff.mpr hMk, Bool.false_eq_true, ↓reduceIte] at hVal; cases hVal
  · cases hVal

private theorem alignToLogical?_all_pos_dense {sh outSh : List Nat} {d : TensorDims}
    (h : alignToLogical? sh outSh = some d) : sh.all (· > 0) = true := by
  unfold alignToLogical? at h
  by_cases hP : sh.all (· > 0) = true
  · exact hP
  · simp [Bool.eq_false_iff.mpr hP] at h

private theorem onnxBroadcastShape?_comm_dense (a b : List Nat) :
    onnxBroadcastShape? a b = onnxBroadcastShape? b a := by
  have hAux : ∀ l1 l2 : List Nat, onnxBroadcastShapeAux l1 l2 = onnxBroadcastShapeAux l2 l1 := by
    intro l1; induction l1 with
    | nil => intro l2; cases l2 <;> rfl
    | cons x xs ih =>
      intro l2; cases l2 with
      | nil => rfl
      | cons y ys =>
        unfold onnxBroadcastShapeAux
        by_cases hx0 : (x == 0) = true <;> by_cases hy0 : (y == 0) = true
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · have hxF := Bool.eq_false_iff.mpr hx0; have hyF := Bool.eq_false_iff.mpr hy0
          simp only [hxF, hyF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp [ih ys]
          · have h1 : (x == y) = false := beq_false_of_ne hxy
            have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            by_cases hx1 : x = 1
            · subst hx1; simp [h1, h2, ih ys]
            · by_cases hy1 : y = 1
              · subst hy1; simp [h1, h2, ih ys]
              · simp [h1, h2, beq_false_of_ne hx1, beq_false_of_ne hy1]
  unfold onnxBroadcastShape?
  rw [Nat.max_comm]; exact hAux _ _

private theorem evalCoreBinaryVal_max_zero_eq_relu
    {xCore zeroTv : TensorVal UInt16} {coreSh : List Nat} {d : TensorDims}
    (hCoreD : logicalToDims? coreSh = some d)
    (hXSh : xCore.shape = coreSh)
    (hZSh : zeroTv.shape = [])
    (hZData : ∀ idx, zeroTv.data idx = 0x0000) :
    ∃ yCore : TensorVal UInt16,
      evalCoreBinaryVal .max xCore zeroTv { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      evalCoreLutVal .relu xCore { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      yCore.shape = coreSh := by
  have hAlignSelf : alignToLogical? coreSh coreSh = some d := alignToLogical?_self hCoreD
  have hAlignZero : alignToLogical? [] coreSh = some { c := 1, h := 1, w := 1 } := alignToLogical?_nil hCoreD
  have hDPos := logicalToDims_pos hCoreD
  have hBc : bcastCompatible d { c := 1, h := 1, w := 1 } d = true := by
    unfold bcastCompatible; simp; omega
  have hLPos := alignToLogical_pos (hXSh.symm ▸ hAlignSelf)
  have hRPos := alignToLogical_pos (hZSh.symm ▸ hAlignZero)
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props_dense hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical (hXSh.symm ▸ hAlignSelf)
  have hProdR := shapeProd_of_alignToLogical (hZSh.symm ▸ hAlignZero)
  obtain ⟨yCore, hEvMax, hYSh, _⟩ :=
    evalCoreBinaryVal_max_min_exists (Or.inl rfl) xCore zeroTv coreSh d d { c := 1, h := 1, w := 1 }
      hCoreD (hXSh.symm ▸ hAlignSelf) (hZSh.symm ▸ hAlignZero) (by rw [hXSh, hZSh]; simp) hBc
  refine ⟨yCore, hEvMax, ?_, hYSh⟩
  have hExtRelu : extractNeActOp? .relu = some .relu := rfl
  have hAX : alignToLogical? xCore.shape coreSh = some d := by rw [hXSh]; exact hAlignSelf
  have hAZ : alignToLogical? zeroTv.shape coreSh = some { c := 1, h := 1, w := 1 } := by rw [hZSh]; exact hAlignZero
  unfold evalCoreLutVal coreFp16EvalCompute
  simp only [List.toList_toArray, show (DType.fp16 != DType.fp16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hExtRelu, hXSh]
  unfold evalCoreBinaryVal at hEvMax
  have hRankB : (max xCore.shape.length zeroTv.shape.length != coreSh.length) = false := by
    rw [hXSh, hZSh]; simp
  simp only [List.toList_toArray, show (DType.fp16 != DType.fp16) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hRankB] at hEvMax
  split at hEvMax
  · rename_i hN; rw [hCoreD] at hN; cases hN
  · rename_i outD' hOutD'
    have hEqD : outD' = d := Option.some.inj (hOutD'.symm.trans hCoreD)
    rcases hEqD.symm with rfl
    rw [hAX, hAZ] at hEvMax
    dsimp only at hEvMax
    rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩] at hEvMax
    simp only [coreBinaryToPeBinOp?, peBinOpToMachine, Option.some.injEq, List.cons.injEq, and_true] at hEvMax
    rw [← hEvMax]
    split
    · rename_i actOp outD2 hAct2 hOut2
      have hEqAct : actOp = .relu := Option.some.inj hAct2.symm
      have hEqD2 : outD2 = d := Option.some.inj (hOut2.symm.trans hCoreD)
      rcases hEqAct with rfl; rcases hEqD2.symm with rfl
      simp only [↓reduceDIte, Option.some.injEq, List.cons.injEq, and_true]
      have hDataEq : (fun idx : Fin (shapeProd coreSh) =>
          (tensorToTensorValLogical coreSh d hCoreD fun ch r col =>
            NeActOpDesc.eval .relu (tensorValToTensorLogical d xCore (hXSh.symm ▸ hCoreD) ch r col)).data idx) =
          (fun idx : Fin (shapeProd coreSh) =>
          (tensorToTensorValLogical coreSh d hCoreD fun ch r col =>
            peF16Binary .max ((tensorValToTensorAligned d xCore hProdL).bget hBxL ch r col)
              ((tensorValToTensorAligned { c := 1, h := 1, w := 1 } zeroTv hProdR).bget hBxR ch r col)).data idx) := by
        funext idx
        simp only [tensorToTensorValLogical]
        have hZeroEl : ∀ ch r col, (tensorValToTensorAligned { c := 1, h := 1, w := 1 } zeroTv hProdR).bget hBxR ch r col = 0x0000 := by
          intro ch r col; unfold Tensor.bget tensorValToTensorAligned; exact hZData _
        have hXEl : ∀ ch r col,
            (tensorValToTensorAligned d xCore hProdL).bget hBxL ch r col =
            tensorValToTensorLogical d xCore (hXSh.symm ▸ hCoreD) ch r col := by
          intro ch r col
          unfold Tensor.bget tensorValToTensorAligned tensorValToTensorLogical bcastIdx
          congr 1; ext; dsimp only
          have hc : (if d.c == 1 then 0 else ch.val) = ch.val := by
            split; · rename_i h; have := beq_iff_eq.mp h; have := ch.isLt; omega
            · rfl
          have hr : (if d.h == 1 then 0 else r.val) = r.val := by
            split; · rename_i h; have := beq_iff_eq.mp h; have := r.isLt; omega
            · rfl
          have hw : (if d.w == 1 then 0 else col.val) = col.val := by
            split; · rename_i h; have := beq_iff_eq.mp h; have := col.isLt; omega
            · rfl
          rw [hc, hr, hw]
        simp only [hZeroEl, hXEl, NeActOpDesc.eval]
        exact (peF16Binary_max_zero_eq_neRelu _).symm
      exact congrArg (TensorVal.mk coreSh) hDataEq
    · rename_i hN; simp [hCoreD] at hN

private theorem onnxBroadcastShape?_zero_right {sh : List Nat} (hPos : sh.all (· > 0) = true) :
    onnxBroadcastShape? sh [] = some sh := by
  have hAux : ∀ l : List Nat, l.all (· > 0) = true → onnxBroadcastShapeAux l (List.replicate l.length 1) = some l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a r ih =>
      intro hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      unfold onnxBroadcastShapeAux
      have ha0 : (a == 0) = false := beq_false_of_ne (by omega)
      simp only [List.length_cons, List.replicate_succ, ha0,
        show ((1 : Nat) == 0) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih hl.2]
      by_cases h1 : a = 1 <;> simp [h1]
  unfold onnxBroadcastShape?
  simp [hAux sh hPos]

private theorem onnxBroadcastShape?_self {sh : List Nat} (hPos : sh.all (· > 0) = true) :
    onnxBroadcastShape? sh sh = some sh := by
  have hAux : ∀ l : List Nat, l.all (· > 0) = true → onnxBroadcastShapeAux l l = some l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a r ih =>
      intro hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      unfold onnxBroadcastShapeAux
      have ha0 : (a == 0) = false := beq_false_of_ne (by omega)
      simp [ha0, ih hl.2]
  unfold onnxBroadcastShape?
  simp [hAux sh hPos]

private theorem evalOnnxCoreBinaryTensor_bop_step
    {opName nodeName : String} {bop : ElemBinaryOp}
    (hBop : bop = .add ∨ bop = .mul ∨ bop = .min)
    {xShape coreSh aSh bSh : List Nat} {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {aOnnx bOnnx aCore bCore : TensorVal UInt16}
    (hVal : validateCoreLutShape opName xShape = .ok coreSh)
    (hBcast : onnxBroadcastShape? aOnnx.shape bOnnx.shape = some xShape)
    (hCheck : checkCoreBinaryBroadcast opName aSh bSh coreSh = .ok ())
    (hACoreSh : aCore.shape = aSh) (hBCoreSh : bCore.shape = bSh)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor aCore))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor bCore))
    (hRelA : ∀ dOut, logicalToDims? xShape = some dOut →
      aCore = aOnnx ∨ (bop ≠ .min ∧ aCore = liftOnnxToCoreTensorVal aOnnx ∧
        checkCoreBinaryBroadcast opName aOnnx.shape bOnnx.shape xShape = .ok ()))
    (hRelB : ∀ dOut, logicalToDims? xShape = some dOut → bCore = bOnnx)
    (hRel2DA : logicalToDims? xShape = none → aCore = liftOnnxTensorVal2DTo3D aOnnx)
    (hRel2DB : logicalToDims? xShape = none → bCore = liftOnnxTensorVal2DTo3D bOnnx) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName bop aOnnx bOnnx = .ok yOnnx ∧
      yOnnx.shape = xShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hCoreShEq := validateCoreLutShape_coreShape hVal
  have hDimsSome := validateCoreLutShape_dimsSome hVal
  obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hCheckCore : checkCoreBinaryBroadcast opName aCore.shape bCore.shape coreSh = .ok () := by
    rw [hACoreSh, hBCoreSh]; exact hCheck
  have hEvCoreEx : ∃ yCore : TensorVal UInt16,
      evalCoreBinaryVal bop aCore bCore { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      yCore.shape = coreSh ∧ ∀ idx, isF16NaN (yCore.data idx) = false := by
    rcases hBop with rfl | rfl | rfl
    · exact evalCoreBinaryVal_of_check (Or.inl rfl) hCheckCore
    · exact evalCoreBinaryVal_of_check (Or.inr (Or.inr rfl)) hCheckCore
    · unfold checkCoreBinaryBroadcast at hCheckCore
      cases hO : logicalToDims? coreSh with | none => rw [hO] at hCheckCore; cases hCheckCore | some outD =>
      rw [hO] at hCheckCore
      cases hL : alignToLogical? aCore.shape coreSh with | none => rw [hL] at hCheckCore; cases hCheckCore | some lhsD =>
      rw [hL] at hCheckCore
      cases hR : alignToLogical? bCore.shape coreSh with | none => rw [hR] at hCheckCore; cases hCheckCore | some rhsD =>
      rw [hR] at hCheckCore
      obtain ⟨hCondF, _⟩ := except_ite_throw_ok hCheckCore
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCondF
      exact evalCoreBinaryVal_max_min_exists (Or.inr rfl) aCore bCore coreSh outD lhsD rhsD hO hL hR hCondF.1 hCondF.2
  obtain ⟨yCore, hEvCore, hYCoreSh, hYCoreNN⟩ := hEvCoreEx
  have hNd : evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .elemBinary bop, inputs := #[lhsVid, rhsVid],
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor yCore)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor aCore, liftFp16Tensor bCore]
      outVid _ yCore rfl (by simp [lookupAll, hEnvL, hEnvR])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvCore])
      (by simpa using hYCoreSh)
  cases hLog : logicalToDims? xShape with
  | some dIn =>
    have hCoreEq : coreSh = xShape := by
      rw [hCoreShEq]; exact onnxShapeToCoreShape_of_logicalToDims? hLog
    have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
      liftOnnxToCoreTensorVal_of_logicalToDims (by rw [hYCoreSh, hCoreEq]; exact hLog)
    have hBEq := hRelB dIn hLog
    have hEvOnnxCore : evalCoreBinaryVal bop aOnnx bOnnx { shape := xShape.toArray, dtype := .fp16 } = some [yCore] := by
      rw [hCoreEq, hBEq] at hEvCore
      rcases hRelA dIn hLog with rfl | ⟨hNeMin, rfl, hChkRaw⟩
      · exact hEvCore
      · unfold checkCoreBinaryBroadcast at hChkRaw
        rw [hLog] at hChkRaw
        cases hAL : alignToLogical? aOnnx.shape xShape with | none => rw [hAL] at hChkRaw; cases hChkRaw | some lhsD =>
        rw [hAL] at hChkRaw
        cases hAR : alignToLogical? bOnnx.shape xShape with | none => rw [hAR] at hChkRaw; cases hChkRaw | some rhsD =>
        rw [hAR] at hChkRaw
        obtain ⟨hCF, _⟩ := except_ite_throw_ok hChkRaw
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCF
        have hSupp : IsSupportedPeBin bop := by
          rcases hBop with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd rfl hNeMin
        have hNoDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true := by
          intro h; rcases hBop with rfl | rfl | rfl <;> cases h
        have hEq := evalCoreBinaryVal_liftOnnxToCore bop hSupp hNoDiv aOnnx bOnnx false true xShape dIn lhsD rhsD
          hLog hAL hAR hCF.1 hCF.2
        simpa using hEq.symm.trans hEvCore
    have hEvOnnx : evalOnnxCoreBinaryTensor opName bop aOnnx bOnnx = .ok yCore := by
      unfold evalOnnxCoreBinaryTensor
      rw [hBcast]; dsimp only; rw [hEvOnnxCore]; rfl
    exact ⟨yCore, hEvOnnx, hYCoreSh.trans hCoreEq, hYCoreNN, by rw [hLiftY]; exact hNd⟩
  | none =>
    obtain ⟨m, k, rfl, hm2, hk1, hCore3, _, _, _⟩ := validateCoreLutShape_none_2D hVal hLog
    obtain ⟨y2, hUnlift, hY2Sh, hY2Data⟩ := unliftOnnxTensorVal3DTo2D_some (hYCoreSh.trans hCore3)
    have hLiftY2 := liftOnnxToCoreTensorVal_unlift3DTo2D hm2 hk1 (hYCoreSh.trans hCore3) hUnlift
    have hCoreNone : evalCoreBinaryVal bop aOnnx bOnnx { shape := [m, k].toArray } = none := by
      unfold evalCoreBinaryVal
      simp only [List.toList_toArray, show (DType.fp16 != DType.fp16) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hLen : (max aOnnx.shape.length bOnnx.shape.length != [m, k].length) = true
      · simp only [hLen, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hLen, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rename_i hS; rw [hLog] at hS; cases hS
    have hEvOnnx : evalOnnxCoreBinaryTensor opName bop aOnnx bOnnx = .ok y2 := by
      unfold evalOnnxCoreBinaryTensor
      rw [hBcast]; dsimp only
      rw [hCoreNone]; dsimp only
      unfold evalOnnxPeBinary2DFallback
      simp only [hm2, hk1, decide_true, Bool.and_self, ↓reduceIte]
      rw [hRel2DA hLog, hRel2DB hLog, hCore3] at hEvCore
      simp only [hEvCore]
      unfold unliftOnnxTensorVal3DTo2D at hUnlift
      have hShY3 : yCore.shape = [1, m, k] := hYCoreSh.trans hCore3
      rw [dite_eq_left hShY3] at hUnlift ⊢
      simp only [Option.some.injEq] at hUnlift
      rw [hUnlift]; rfl
    refine ⟨y2, hEvOnnx, hY2Sh, fun idx => ?_, by rw [hLiftY2]; exact hNd⟩
    have hLt3 : idx.val < shapeProd yCore.shape := by
      rw [hYCoreSh, hCore3]
      have h := idx.isLt
      simp only [hY2Sh, shapeProd, Nat.one_mul, Nat.mul_one] at h ⊢; exact h
    rw [hY2Data idx.val idx.isLt hLt3]; exact hYCoreNN ⟨idx.val, hLt3⟩

theorem lowerPReLU_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "PRelu")
    (hStep : lowerPReLU opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerPReLU at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hMat : materializeStaticToMp st nd.inputs[1]! with
  | mk stM matNds =>
    simp only [hMat] at h3
    obtain ⟨envCoreM, _, hNoLutM, hEvMat, _, hRelM, hNNM⟩ := materializeStaticToMp_sim hMat hRel
    obtain ⟨⟨xVid, xShape⟩, hXAct, h4⟩ := except_bind_ok h3
    dsimp only at h4
    obtain ⟨⟨sVid, sShape, sIsConst⟩, hSLu, h5⟩ := except_bind_ok h4
    dsimp only at h5
    obtain ⟨hUni, h6⟩ := except_ite_throw_any h5
    obtain ⟨coreSh, hValSh, h7⟩ := except_bind_ok h6
    have hXLu := lookupActivation_ok hXAct
    have hSLu' : lookupLowerMap stM.mp nd.inputs[1]! = some (sVid, sShape, sIsConst) := by
      unfold lookupAnyTensor at hSLu
      cases hG : lookupLowerMap stM.mp nd.inputs[1]! with
      | none => rw [hG] at hSLu; cases hSLu
      | some v => rw [hG] at hSLu; cases hSLu; rfl
    obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hXDims⟩ := hRelM.mpValid nd.inputs[0]! xVid xShape false hXLu
    simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
    obtain ⟨hSLt, sOnnx, hSOnnx, hSCore, hSSh, _⟩ := hRelM.mpValid nd.inputs[1]! sVid sShape sIsConst hSLu'
    have hUniParts := Bool.or_eq_false_iff.mp hUni
    have hBcastXS : onnxBroadcastShape? xShape sShape = some xShape := by
      simpa [bne_eq_false_iff_eq] using hUniParts.2
    have hBcastSX : onnxBroadcastShape? sShape xShape = some xShape := by
      rw [onnxBroadcastShape?_comm_dense]; exact hBcastXS
    -- Extract `(nv1, sUseVid, slopePrepNds)` and prove preparation postconditions
    have hPrepSpec : ∃ (nv1 sUseVid : Nat) (slopePrepNds : List (IRNode CoreOp))
        (envPrep : Env CoreQuantScalar) (sCore : TensorVal UInt16),
        st' = { stM with nextVid := nv1 + 5, mp := (nd.outputs[0]!, nv1 + 4, xShape, false) :: stM.mp } ∧
        nds = matNds ++ slopePrepNds ++
          [{ name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_zero",
             op := .const (.fp16 (wordsToFp16Bytes #[0x0000])), inputs := #[],
             outputs := #[(nv1, { shape := #[], dtype := .fp16 })] },
           { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_relu",
             op := .elemBinary .max, inputs := #[xVid, nv1],
             outputs := #[(nv1 + 1, { shape := coreSh.toArray, dtype := .fp16 })] },
           { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_min",
             op := .elemBinary .min, inputs := #[xVid, nv1],
             outputs := #[(nv1 + 2, { shape := coreSh.toArray, dtype := .fp16 })] },
           { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_mul",
             op := .elemBinary .mul, inputs := #[sUseVid, nv1 + 2],
             outputs := #[(nv1 + 3, { shape := coreSh.toArray, dtype := .fp16 })] },
           { name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
             op := .elemBinary .add, inputs := #[nv1 + 1, nv1 + 3],
             outputs := #[(nv1 + 4, { shape := coreSh.toArray, dtype := .fp16 })] }] ∧
        stM.nextVid ≤ nv1 ∧ sUseVid < nv1 ∧
        (∀ nd0 ∈ slopePrepNds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCoreM slopePrepNds = some envPrep ∧
        envPrep sUseVid = some (liftFp16Tensor sCore) ∧
        checkCoreBinaryBroadcast "PReLU" sCore.shape coreSh coreSh = .ok () ∧
        (∀ dOut, logicalToDims? xShape = some dOut →
          sCore = sOnnx ∨ (ElemBinaryOp.mul ≠ .min ∧ sCore = liftOnnxToCoreTensorVal sOnnx ∧
            checkCoreBinaryBroadcast "PReLU" sOnnx.shape xShape xShape = .ok ())) ∧
        (logicalToDims? xShape = none → sCore = liftOnnxTensorVal2DTo3D sOnnx) ∧
        (∀ v, v < stM.nextVid → envPrep v = envCoreM v) ∧
        (∀ v, nv1 ≤ v → envPrep v = envCoreM v) := by
      cases hLog : logicalToDims? xShape with
      | some dIn =>
        simp only [hLog] at h7
        obtain ⟨⟨⟩, hChk, hP⟩ := except_bind_ok h7
        cases hP
        have hCoreEq : coreSh = xShape := by
          rw [validateCoreLutShape_coreShape hValSh]; exact onnxShapeToCoreShape_of_logicalToDims? hLog
        let sCore := if sIsConst then sOnnx else liftOnnxToCoreTensorVal sOnnx
        have hChkRaw : checkCoreBinaryBroadcast "PReLU" sOnnx.shape xShape xShape = .ok () := by
          rw [hSSh, ← hCoreEq]; exact hChk
        have hChkCore : checkCoreBinaryBroadcast "PReLU" sCore.shape coreSh coreSh = .ok () := by
          cases sIsConst
          · have hShS : sCore.shape = onnxShapeToCoreShape sShape := by
              simp [sCore, liftOnnxToCoreTensorVal_shape, hSSh]
            rw [hShS, hCoreEq]
            rw [hCoreEq] at hChk
            unfold checkCoreBinaryBroadcast at hChk ⊢
            rw [hLog] at hChk ⊢
            cases hA : alignToLogical? sShape xShape with
            | none => rw [hA] at hChk; cases hChk
            | some lhsD =>
              rw [hA] at hChk
              obtain ⟨hA2, hLenLe⟩ := alignToLogical_onnxShapeToCoreShape hLog hA
              rw [hA2]
              cases hR : alignToLogical? xShape xShape with
              | none => rw [hR] at hChk; cases hChk
              | some rhsD =>
                rw [hR] at hChk
                obtain ⟨hCF, _⟩ := except_ite_throw_ok hChk
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCF
                have hMax : max (onnxShapeToCoreShape sShape).length xShape.length = xShape.length :=
                  Nat.max_eq_right hLenLe
                simp [hMax, hCF.2, pure, Except.pure]
          · simpa [sCore, hSSh] using hChk
        refine ⟨stM.nextVid, sVid, [], envCoreM, sCore, rfl, rfl, Nat.le_refl _, hSLt,
          (fun _ h => by cases h), rfl, hSCore, hChkCore,
          (fun _ _ => by
            cases sIsConst
            · exact Or.inr ⟨by decide, rfl, hChkRaw⟩
            · exact Or.inl rfl),
          (fun h => by cases h), (fun _ _ => rfl), (fun _ _ => rfl)⟩
      | none =>
        simp only [hLog] at h7
        obtain ⟨⟨nvS, s3Vid, s3Sh, sPrep⟩, hLift, h7b⟩ := except_bind_ok h7
        obtain ⟨⟨⟩, hChk3, hP⟩ := except_bind_ok h7b
        cases hP
        have hPosS : sShape.all (· > 0) = true := by
          unfold checkCoreBinaryBroadcast at hChk3
          cases hO : logicalToDims? coreSh with | none => rw [hO] at hChk3; cases hChk3 | some outD =>
          rw [hO] at hChk3
          cases hA : alignToLogical? s3Sh coreSh with | none => rw [hA] at hChk3; cases hChk3 | some lhsD =>
          have hPos3 := alignToLogical?_all_pos_dense hA
          unfold liftBinaryOperand2D at hLift
          split at hLift
          · split at hLift
            · split at hLift
              · cases hLift; simp only [List.all_cons, List.all_nil, Bool.and_true] at hPos3 ⊢; exact (Bool.and_eq_true _ _ |>.mp hPos3).2
              · cases hLift
            · split at hLift
              · cases hLift; simp only [List.all_cons, List.all_nil, Bool.and_true] at hPos3 ⊢; exact (Bool.and_eq_true _ _ |>.mp hPos3).2
              · cases hLift; simp only [List.all_cons, List.all_nil, Bool.and_true] at hPos3 ⊢; exact (Bool.and_eq_true _ _ |>.mp hPos3).2
          · cases hLift; exact hPos3
        have hInitAll : InitEnvMatch (stM.constSpecs ++ stM.fp16Inits) evalSt.env :=
          initEnvMatch_append hRelM.constSpecsMatch hRelM.fp16InitsMatch
        obtain ⟨envPrep, hLeP, hSLtP, hS3Eq, hNoLutP, hEvP, hEnvS, hPresP, hHiP⟩ :=
          liftBinaryOperand2D_sim hLift hSLt hSOnnx hSCore hSSh hInitAll hPosS
        refine ⟨nvS, s3Vid, sPrep, envPrep, liftOnnxTensorVal2DTo3D sOnnx, rfl, rfl, hLeP, hSLtP,
          hNoLutP, hEvP, hEnvS, by rw [← hS3Eq]; exact hChk3,
          (fun _ h => by cases h), (fun _ => rfl), hPresP, hHiP⟩
    obtain ⟨nv1, sUseVid, slopePrepNds, envPrep, sCore, rfl, rfl, hLeP, hSLtP, hNoLutP, hEvP, hEnvS, hChkS, hRelS, hRel2DS, hPresP, hHiP⟩ := hPrepSpec
    have hEnvPX : envPrep xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) :=
      (hPresP xVid hXLt).trans hXCore
    -- Step 1: zero constant
    let zeroTv : TensorVal UInt16 := mkConstFp16TensorVal [] 0x0000
    have hZeroBytes : wordsToFp16Bytes #[0x0000] = tensorValToFp16Bytes zeroTv := rfl
    have hZeroNd : evalNode onnxCoreQuantSem envPrep {
        name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_zero"
        op := .const (.fp16 (wordsToFp16Bytes #[0x0000]))
        inputs := #[], outputs := #[(nv1, { shape := #[], dtype := .fp16 })]
      } = some (Env.set envPrep nv1 (liftFp16Tensor zeroTv)) := by
      rw [hZeroBytes]; exact evalNode_const_tensorValToFp16Bytes_self (tv := zeroTv) rfl
    let env1 := Env.set envPrep nv1 (liftFp16Tensor zeroTv)
    -- Step 2: pos = max(x, zero) = evalOnnxCoreLutTensor "PReLU" .relu x
    have hCoreShEq := validateCoreLutShape_coreShape hValSh
    have hDimsSome := validateCoreLutShape_dimsSome hValSh
    obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
    have hCoreD : logicalToDims? coreSh = some d := by
      rw [hCoreShEq]; exact (onnxShapeToDims?_eq_logicalToDims?_core xShape).symm.trans hDOnnx
    have hXCoreSh : (liftOnnxToCoreTensorVal xOnnx).shape = coreSh := by
      rw [liftOnnxToCoreTensorVal_shape, hXSh, hCoreShEq]
    obtain ⟨posCore, hEvMaxPos, hEvReluPos, hPosCoreSh⟩ :=
      evalCoreBinaryVal_max_zero_eq_relu (zeroTv := zeroTv) hCoreD hXCoreSh rfl (fun _ => rfl)
    have hPosNd : evalNode onnxCoreQuantSem env1 {
        name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_relu"
        op := .elemBinary .max, inputs := #[xVid, nv1],
        outputs := #[(nv1 + 1, { shape := coreSh.toArray, dtype := .fp16 })]
      } = some (Env.set env1 (nv1 + 1) (liftFp16Tensor posCore)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env1 _
        [liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx), liftFp16Tensor zeroTv]
        (nv1 + 1) _ posCore rfl
        (by simp [lookupAll, env1, Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hXLt hLeP)), hEnvPX])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
              unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvMaxPos])
        (by simpa using hPosCoreSh)
    have hPosOnnxEx : ∃ posOnnx : TensorVal UInt16,
        evalOnnxCoreLutTensor "PReLU" .relu xOnnx = .ok posOnnx ∧
        posOnnx.shape = xShape ∧
        liftOnnxToCoreTensorVal posOnnx = posCore := by
      cases hLog : logicalToDims? xShape with
      | some dIn =>
        have hCoreEq : coreSh = xShape := by rw [hCoreShEq]; exact onnxShapeToCoreShape_of_logicalToDims? hLog
        have hValD : validateTensorDims dIn "PReLU" = .ok () := by
          unfold validateCoreLutShape at hValSh; rw [hLog] at hValSh
          obtain ⟨⟨⟩, hV, _⟩ := except_bind_ok hValSh; exact hV
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
          liftOnnxToCoreTensorVal_of_logicalToDims (hXSh.symm ▸ hLog)
        have hLiftP : liftOnnxToCoreTensorVal posCore = posCore :=
          liftOnnxToCoreTensorVal_of_logicalToDims (by rw [hPosCoreSh, hCoreEq]; exact hLog)
        refine ⟨posCore, ?_, hPosCoreSh.trans hCoreEq, hLiftP⟩
        unfold evalOnnxCoreLutTensor
        rw [hXSh, hLog]; simp only [bind, Except.bind, pure, Except.pure, hValD]
        rw [hCoreEq, hLiftX] at hEvReluPos; simp only [hEvReluPos]
      | none =>
        obtain ⟨m, k, hXEq2, hm2, hk1, hCore3, d3, hD3, hValD3⟩ := validateCoreLutShape_none_2D hValSh hLog
        obtain ⟨pos2, hUnl, hP2Sh, _⟩ := unliftOnnxTensorVal3DTo2D_some (hPosCoreSh.trans hCore3)
        have hLiftP2 := liftOnnxToCoreTensorVal_unlift3DTo2D hm2 hk1 (hPosCoreSh.trans hCore3) hUnl
        have hLiftX := liftOnnxToCoreTensorVal_eq_2DTo3D (hXSh.trans hXEq2) hm2 hk1
        have hLiftXSh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
          rw [← hLiftX, hXCoreSh, hCore3]
        have hEvReluPos' : evalCoreLutVal .relu (liftOnnxTensorVal2DTo3D xOnnx)
            { shape := #[1, m, k], dtype := .fp16 } = some [posCore] := by
          simpa [hCore3, hLiftX] using hEvReluPos
        refine ⟨pos2, ?_, hP2Sh.trans hXEq2.symm, hLiftP2⟩
        unfold evalOnnxCoreLutTensor
        rw [hXSh, hLog]; dsimp only
        rw [hXEq2]; simp only [hm2, hk1, decide_true, Bool.and_self, ↓reduceIte,
          hLiftXSh, hD3, bind, Except.bind, pure, Except.pure, hValD3, hEvReluPos', hUnl]
    obtain ⟨posOnnx, hEvPosOnnx, hPosOnnxSh, hLiftPosEq⟩ := hPosOnnxEx
    let env2 := Env.set env1 (nv1 + 1) (liftFp16Tensor posCore)
    -- Step 3: neg = min(x, zero)
    have hPosX : xShape.all (· > 0) = true := validateCoreLutShape_all_pos hValSh
    have hDPos := logicalToDims_pos hCoreD
    have hChkZero : checkCoreBinaryBroadcast "PReLU" coreSh [] coreSh = .ok () := by
      unfold checkCoreBinaryBroadcast
      simp [hCoreD, alignToLogical?_self hCoreD, alignToLogical?_nil hCoreD, bcastCompatible, pure, Except.pure]
      omega
    have hXLtNv1 : (xVid : Nat) < nv1 := Nat.lt_of_lt_of_le hXLt hLeP
    have hEnv2X : env2 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
      dsimp only [env2, env1]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_trans hXLtNv1 (Nat.lt_succ_self _))),
        Env.set_ne _ _ _ _ (Nat.ne_of_lt hXLtNv1)]
      exact hEnvPX
    have hEnv2Z : env2 nv1 = some (liftFp16Tensor zeroTv) := by
      dsimp only [env2, env1]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), Env.set_eq]
    have hLift2DOfSh : ∀ (tv : TensorVal UInt16), tv.shape = xShape →
        logicalToDims? xShape = none → liftOnnxToCoreTensorVal tv = liftOnnxTensorVal2DTo3D tv := by
      intro tv hSh hNone
      obtain ⟨m, k, hXEq2, hm2, hk1, _, _, _, _⟩ := validateCoreLutShape_none_2D hValSh hNone
      exact liftOnnxToCoreTensorVal_eq_2DTo3D (hSh.trans hXEq2) hm2 hk1
    obtain ⟨negOnnx, hEvNeg, hNegSh, _, hNegNd⟩ :=
      evalOnnxCoreBinaryTensor_bop_step (opName := "PReLU")
        (nodeName := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_min")
        (Or.inr (Or.inr rfl)) hValSh (by rw [hXSh]; exact onnxBroadcastShape?_zero_right hPosX)
        hChkZero hXCoreSh rfl hEnv2X hEnv2Z
        (fun dIn hLog => Or.inl (liftOnnxToCoreTensorVal_of_logicalToDims (hXSh.symm ▸ hLog)))
        (fun _ _ => rfl) (hLift2DOfSh xOnnx hXSh) (fun _ => rfl)
    dsimp only [zeroTv] at hEvNeg
    let env3 := Env.set env2 (nv1 + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal negOnnx))
    -- Step 4: scaled = mul(slope, neg)
    have hNegCoreSh : (liftOnnxToCoreTensorVal negOnnx).shape = coreSh := by
      rw [liftOnnxToCoreTensorVal_shape, hNegSh, hCoreShEq]
    have hEnv3S : env3 sUseVid = some (liftFp16Tensor sCore) := by
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)),
        Env.set_ne _ _ _ _ (Nat.ne_of_lt hSLtP)]
      exact hEnvS
    have hEnv3Neg : env3 (nv1 + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal negOnnx)) := Env.set_eq _ _ _
    obtain ⟨scOnnx, hEvSc, hScSh, _, hScNd⟩ :=
      evalOnnxCoreBinaryTensor_bop_step (opName := "PReLU")
        (nodeName := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_mul")
        (Or.inr (Or.inl rfl)) hValSh (by rw [hSSh, hNegSh]; exact hBcastSX)
        hChkS rfl hNegCoreSh hEnv3S hEnv3Neg
        (fun dIn hLog => by
          rcases hRelS dIn hLog with h1 | ⟨hNe, h2, hChkR⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hNe, h2, by rw [hNegSh]; exact hChkR⟩)
        (fun dIn hLog => liftOnnxToCoreTensorVal_of_logicalToDims (hNegSh.symm ▸ hLog))
        hRel2DS (hLift2DOfSh negOnnx hNegSh)
    let env4 := Env.set env3 (nv1 + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal scOnnx))
    -- Step 5: y = add(pos, scaled)
    have hPosCoreSh2 : (liftOnnxToCoreTensorVal posOnnx).shape = coreSh := by rw [hLiftPosEq]; exact hPosCoreSh
    have hScCoreSh : (liftOnnxToCoreTensorVal scOnnx).shape = coreSh := by
      rw [liftOnnxToCoreTensorVal_shape, hScSh, hCoreShEq]
    have hChkSelf : checkCoreBinaryBroadcast "PReLU" coreSh coreSh coreSh = .ok () := by
      unfold checkCoreBinaryBroadcast
      simp [hCoreD, alignToLogical?_self hCoreD, bcastCompatible, pure, Except.pure]
    have hEnv4Pos : env4 (nv1 + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal posOnnx)) := by
      rw [hLiftPosEq]; dsimp only [env4, env3, env2]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_eq]
    have hEnv4Sc : env4 (nv1 + 3) = some (liftFp16Tensor (liftOnnxToCoreTensorVal scOnnx)) := Env.set_eq _ _ _
    obtain ⟨yOnnx, hEvY, hYSh, hYNN, hAddNd⟩ :=
      evalOnnxCoreBinaryTensor_bop_step (opName := "PReLU")
        (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
        (Or.inl rfl) hValSh (by rw [hPosOnnxSh, hScSh]; exact onnxBroadcastShape?_self hPosX)
        hChkSelf hPosCoreSh2 hScCoreSh hEnv4Pos hEnv4Sc
        (fun dIn hLog => Or.inl (liftOnnxToCoreTensorVal_of_logicalToDims (hPosOnnxSh.symm ▸ hLog)))
        (fun dIn hLog => liftOnnxToCoreTensorVal_of_logicalToDims (hScSh.symm ▸ hLog))
        (hLift2DOfSh posOnnx hPosOnnxSh) (hLift2DOfSh scOnnx hScSh)
    let env5 := Env.set env4 (nv1 + 4) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))
    let tailNds : List (IRNode CoreOp) :=
      [{ name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_zero",
         op := .const (.fp16 (wordsToFp16Bytes #[0x0000])), inputs := #[],
         outputs := #[(nv1, { shape := #[], dtype := .fp16 })] },
       { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_relu",
         op := .elemBinary .max, inputs := #[xVid, nv1],
         outputs := #[(nv1 + 1, { shape := coreSh.toArray, dtype := .fp16 })] },
       { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_min",
         op := .elemBinary .min, inputs := #[xVid, nv1],
         outputs := #[(nv1 + 2, { shape := coreSh.toArray, dtype := .fp16 })] },
       { name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_mul",
         op := .elemBinary .mul, inputs := #[sUseVid, nv1 + 2],
         outputs := #[(nv1 + 3, { shape := coreSh.toArray, dtype := .fp16 })] },
       { name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
         op := .elemBinary .add, inputs := #[nv1 + 1, nv1 + 3],
         outputs := #[(nv1 + 4, { shape := coreSh.toArray, dtype := .fp16 })] }]
    have hNoLutAll : ∀ nd0 ∈ (matNds ++ slopePrepNds ++ tailNds), ∀ a, nd0.op ≠ .lut a := by
      intro nd0 hMem a
      simp only [tailNds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with (hM | hP) | (rfl | rfl | rfl | rfl | rfl)
      · exact hNoLutM nd0 hM a
      · exact hNoLutP nd0 hP a
      all_goals (intro h; cases h)
    have hEvNds : evalNodes onnxCoreQuantSem envCore (matNds ++ slopePrepNds ++ tailNds) = some env5 := by
      rw [evalNodes_append, evalNodes_append, hEvMat]
      simp only [Option.bind_some, hEvP]
      dsimp only [tailNds, evalNodes]
      rw [hZeroNd]; dsimp only [Option.bind]
      rw [hPosNd]; dsimp only [Option.bind]
      rw [hNegNd]; dsimp only [Option.bind]
      rw [hScNd]; dsimp only [Option.bind]
      rw [hAddNd]
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxPReLU
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hOps, hIO, hAt, hXOnnx, hSOnnx, hXSh, hSSh, hUni, hEvPosOnnx, hEvNeg, hEvSc, hEvY]
    refine ⟨_, env5, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
    · exact lowerStateRel_add_mp_act hRelM hFreshEnv (Nat.le_trans hLeP (by omega)) (Nat.lt_succ_self _)
        hYSh (hXDims rfl) (Env.set_eq _ _ _)
        (fun v hv => by
          dsimp only [env5, env4, env3, env2, env1]
          have hvN : (v : Nat) < nv1 := Nat.lt_of_lt_of_le hv hLeP
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
          exact hPresP v hv)
        (fun v hv => by
          dsimp only [env5, env4, env3, env2, env1]
          have hvN : nv1 + 5 ≤ (v : Nat) := hv
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          rw [hHiP v (by omega)]; exact hRelM.freshCore v (by omega))
    · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLutAll]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRelM hFreshEnv (hNNM hNN) hYNN


/-- Evaluating `evalReshape outSh.toArray tv` when `outSh` has positive dims and matching element count. -/
theorem evalReshape_exact {tv : TensorVal UInt16} {outSh : List Nat}
    (hPos : outSh.all (· > 0) = true) (hProd : shapeProd outSh = shapeProd tv.shape) :
    evalReshape outSh.toArray tv = some {
      shape := outSh
      data := fun idx => tv.data ⟨idx.val, hProd ▸ idx.isLt⟩
    } := by
  have hPosArr : outSh.toArray.all (· > 0) = true := by rw [← Array.all_toList]; simpa using hPos
  unfold evalReshape
  simp only [List.toList_toArray, hProd, ↓reduceDIte, hPosArr, ↓reduceIte]

end Vane.Proofs.E2E
