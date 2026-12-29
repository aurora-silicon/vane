module

import Vane.Proofs.Fp16Helpers
import Vane.Proofs.E2E.Surface
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State
public import Vane.Proofs.E2E.SimExtendedOps.Core
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
# Extended ONNX Dense Activation Simulation (`Vane.Proofs.E2E.SimDenseAct`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerLeakyRelu_sim` (`LeakyRelu`, opset ≥ 6)
- `lowerElu_sim` (`Elu`, opset ≥ 6)
- `lowerSwish_sim` (`Swish`, opset ≥ 24, `alpha = 1.0`)
- `lowerAbs_sim` (`Abs`, opset ≥ 6)
- `lowerExp_sim` (`Exp`, opset ≥ 6)
- `lowerPReLU_sim` (`PRelu`, opset ≥ 9, unidirectional broadcast)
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
-- 1. Shared Constant Serialization & Binary Helpers (Reused by `SimDenseNorm`,
--    `SimDenseResize`, `SimDenseConvT2D`, `SimDenseConvT1D`)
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

theorem bcastCompatible_props_dense {dx dz outD : TensorDims}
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
end Vane.Proofs.E2E
