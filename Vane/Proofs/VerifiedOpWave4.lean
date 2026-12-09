module

public import Vane.Spec.FrozenVerifiedOpWave4Math
import Vane.Proofs.CoreToHwx.ConstBinary
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import all Vane.Pool
import all Vane.Spec.Machine

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering — Wave 4 (`VerifiedOpWave4`)

Proves all 16 frozen Wave 4 specifications from `Vane/Spec/FrozenVerifiedOpWave4.lean` (Specs 1–13)
and `Vane/Spec/FrozenVerifiedOpWave4Math.lean` (Specs 14–16), typed directly `: Vane.Spec.S_...`:
1. `wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound` (`ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`, `ReduceSumSquare`);
2. `wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound` (`Softmax`, both `wave4HighFp16Sem` and decomposed 5/6-step CoreIR);
3. `wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound` (`LogSoftmax`, size-1 exact-zero, 6-step direct, 8-step C↔H transpose-wrapped);
4. `wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound` (`ArgMax`, `ArgMin`, size-1 exact-zero, 10-step direct, 11/12-step C↔H transpose-wrapped);
5. `verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup`;
6. `verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint`;
7. `verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete`;
8. `wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous` (concrete tensor-level non-vacuity across all 11 Wave 4 ops);
9. `wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math` (independent binary16 exactness, finiteness, strict monotonicity & sentinel order over `0..2048`);
10. `wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math` (independent finite-FP16 candidate gadget & full-slice PE/NE reducer correctness);
11. `wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math` (size-1 exact-zero correctness for `LogSoftmax`/`ArgMax`/`ArgMin`);
12. `wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq` (exact equivalence with `Vane/IR/Passes/Decompose.lean`);
13. `wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math` (independent rank, deduplication, bounds & `keepdims=1` shape invariants);
14. `wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge` (end-to-end 4D tensor-to-slice bridge across all 4 axes including C↔H transposes);
15. `wave4_softmax_math : Vane.Spec.S_wave4_softmax_math` (independent finite-FP16 max-shift, PE `invSum`, PE `mul`, and Softmax `[0, 1]` range bounds);
16. `wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math` (independent finite-FP16 PE/NE `sum ≥ 1`, `ln(2)` scaling, and LogSoftmax `≤ 0` upper bounds).

Also provides explicit named per-op soundness witnesses `verifiedOpWave4Proof_<Op>` for every op
in `verifiedOnnxOpsWave4` (enforced 1-to-1 by `lean-guard legacy-ratchet`).
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Core Helper Lemmas (Reduce, Binary, Unary, LUT, Log, Transpose, Const, DAG)
-- ============================================================================

private theorem dtype_eq_fp16_of_not_bne {d : DType} (h : (d != .fp16) = false) : d = .fp16 := by
  cases d <;> first | rfl | cases h

private theorem evalFp16ReduceTensorWith_evalOp {redOp : ReduceOp} {axes : Array Nat}
    {x y : TensorVal UInt16} {redTy : TensorType}
    (h : evalFp16ReduceTensorWith redOp axes x redTy = some y) :
    coreFp16Sem.evalOp (.reduce redOp axes true 0) [x] [redTy] = some [y] ∧
    y.shape = redTy.shape.toList := by
  unfold evalFp16ReduceTensorWith at h
  cases hdt : (redTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i inD outD rc rh rw hIn hOut hAx
      split at h
      · rename_i hExp
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨outT, hRed, rfl⟩ := h
        refine ⟨?_, rfl⟩
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreReduceVal,
          Bool.not_true, hdt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
          rw [hIn] at hIn'; cases hIn'
          rw [hOut] at hOut'; cases hOut'
          rw [hAx] at hAx'; cases hAx'
          simp only [hExp, ↓reduceIte, hRed, Option.map_some]
        · rename_i hNone
          exact absurd hAx (hNone inD outD rc rh rw hIn hOut)
      · cases h
    · cases h

private theorem evalFp16BinaryTensorWith_evalOp {bop : ElemBinaryOp} {peBin : PeBinOp}
    {a b y : TensorVal UInt16} {outTy : TensorType}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (h : evalFp16BinaryTensorWith (peF16Binary (peBinOpToMachine peBin)) a b outTy = some y) :
    coreFp16Sem.evalOp (.elemBinary bop) [a, b] [outTy] = some [y] ∧
    y.shape = outTy.shape.toList := by
  unfold evalFp16BinaryTensorWith at h
  dsimp only at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hLenNot
      have hLenF : (max a.shape.length b.shape.length != outTy.shape.toList.length) = false :=
        Bool.eq_false_iff.mpr hLenNot
      split at h
      · cases h
      · rename_i outD hOut
        split at h
        · rename_i da db hAlA hAlB
          split at h
          · rename_i hCond
            split at h
            · rename_i hBv
              cases h
              refine ⟨?_, rfl⟩
              simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
                hdt, Bool.false_eq_true, ↓reduceIte, hLenF]
              split
              · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
              · rename_i outD' hOut'
                rw [hOut] at hOut'; cases hOut'
                simp only [hAlA, hAlB]
                rw [dite_eq_left hCond, dite_eq_left hBv]
                simp only [hPe]
            · cases h
          · cases h
        · cases h

private theorem evalFp16UnaryTensorWith_lut_evalOp {spec : NeActSpec} {actOp : NeActOpDesc}
    {x y : TensorVal UInt16} {outTy : TensorType}
    (hAct : extractNeActOp? spec = some actOp)
    (h : evalFp16UnaryTensorWith actOp.eval x outTy = some y) :
    coreFp16Sem.evalOp (.lut spec) [x] [outTy] = some [y] ∧
    y.shape = outTy.shape.toList := by
  unfold evalFp16UnaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hSh
        cases h
        refine ⟨?_, rfl⟩
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
          hdt, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i actOp' outD' hAct' hOut'
          rw [hAct] at hAct'; cases hAct'
          rw [hOut] at hOut'; cases hOut'
          simp only [hSh, ↓reduceDIte]
        · rename_i hNone
          exact absurd hOut (hNone actOp outD hAct)
      · cases h

private theorem evalFp16UnaryTensorWith_dag_evalOp {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {x y : TensorVal UInt16} {outTy : TensorType}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (h : evalFp16UnaryTensorWith (evalDagUnaryOp dagOp) x outTy = some y) :
    coreFp16Sem.evalOp (.elemUnary uop) [x] [outTy] = some [y] ∧
    y.shape = outTy.shape.toList := by
  unfold evalFp16UnaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hSh
        cases h
        refine ⟨?_, rfl⟩
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
          hdt, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
        · rename_i outD' hOut'
          rw [hOut] at hOut'; cases hOut'
          simp only [hSh, ↓reduceDIte, hDag]
      · cases h

private theorem evalFp16UnaryTensorWith_log_evalOp {log2Act : NeActOpDesc}
    {x y : TensorVal UInt16} {outTy : TensorType}
    (hLog2 : extractNeActOp? (.lut .log2) = some log2Act)
    (h : evalFp16UnaryTensorWith (evalWave4LogScalarFp16 log2Act) x outTy = some y) :
    coreFp16Sem.evalOp (.elemUnary .log) [x] [outTy] = some [y] ∧
    y.shape = outTy.shape.toList := by
  unfold evalFp16UnaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hSh
        cases h
        refine ⟨?_, rfl⟩
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
          hdt, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
        · rename_i outD' hOut'
          rw [hOut] at hOut'; cases hOut'
          simp only [hSh, ↓reduceDIte, coreUnaryToDagOp?, hLog2, evalWave4LogScalarFp16]
      · cases h

private theorem evalTranspose_evalOp {perm : Array Nat} {x y : TensorVal UInt16}
    {outTy : TensorType} (h : evalTranspose perm x = some y) :
    coreFp16Sem.evalOp (.transpose perm) [x] [outTy] = some [y] := by
  simp only [coreFp16Sem, mkCoreSemantics, h, Option.map_some]

private theorem evalTranspose_shape {perm : Array Nat} {x y : TensorVal UInt16}
    (h : evalTranspose perm x = some y) :
    y.shape = transposeShape x.shape perm := by
  unfold evalTranspose at h
  cases hOk : (isValidPerm perm && perm.size == x.shape.length && x.shape.all (· > 0)) with
  | false => simp [hOk] at h
  | true =>
    simp only [hOk, ↓reduceIte] at h
    by_cases hn : 0 < shapeProd x.shape
    · simp only [hn, ↓reduceDIte] at h
      cases h; rfl
    · simp only [hn, ↓reduceDIte] at h
      cases h

private theorem array_eq_4_of_size {sh : Array Nat} (h4 : sh.size = 4) :
    sh = #[sh.getD 0 0, sh.getD 1 0, sh.getD 2 0, sh.getD 3 0] := by
  rcases sh with ⟨l⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h4
  rfl

private theorem transposeShape_swapCH {sh : Array Nat} (h4 : sh.size = 4) :
    transposeShape sh.toList #[0, 2, 1, 3] =
      [sh.getD 0 0, sh.getD 2 0, sh.getD 1 0, sh.getD 3 0] := by
  conv => lhs; rw [array_eq_4_of_size h4]
  rfl

private theorem transposeShape_swapCH_inv (a b c d : Nat) :
    transposeShape [a, c, b, d] #[0, 2, 1, 3] = [a, b, c, d] := rfl

private theorem dtype_fp16_bne_self : (DType.fp16 != DType.fp16) = false := rfl

private theorem byteArray_mk_getElem (d : Array UInt8) (k : Nat) (hk : k < d.size) :
    (ByteArray.mk d)[k] = d[k] := rfl

private theorem uint16_lo_hi_reassemble (w : UInt16) :
    (w &&& 0xff).toUInt8.toUInt16 ||| (((w >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.toNat_inj.mp
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_and,
    UInt16.toNat_shiftRight, UInt16.toNat_toUInt8, UInt8.toNat_toUInt16]
  have hlt : w.toNat < 65536 := w.toBitVec.isLt
  have h1 : w.toNat &&& (0xff : UInt16).toNat = w.toNat % 256 :=
    Nat.and_two_pow_sub_one_eq_mod w.toNat 8
  have h2 : w.toNat >>> ((8 : UInt16).toNat % 16) = w.toNat / 256 :=
    Nat.shiftRight_eq_div_pow w.toNat 8
  have h3 : (w.toNat / 256) &&& (0xff : UInt16).toNat = (w.toNat / 256) % 256 :=
    Nat.and_two_pow_sub_one_eq_mod (w.toNat / 256) 8
  have h4 : (w.toNat / 256 % 256) % 2 ^ 8 = w.toNat / 256 := by omega
  have h5 : (w.toNat % 256) % 2 ^ 8 = w.toNat % 256 := by omega
  have h6 : (w.toNat / 256) <<< ((8 : UInt16).toNat % 16) = (w.toNat / 256) * 256 :=
    Nat.shiftLeft_eq _ 8
  have hMod : ((w.toNat / 256) * 256) % 2 ^ 16 = (w.toNat / 256) * 256 := by omega
  rw [h1, h2, h3, h4, h5, h6, hMod]
  have hOr : (w.toNat % 256) ||| ((w.toNat / 256) * 256) = w.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    have hLo : (w.toNat % 256).testBit i = (decide (i < 8) && w.toNat.testBit i) :=
      Nat.testBit_mod_two_pow w.toNat 8 i
    have hHiEq : (w.toNat / 256) * 256 = (w.toNat >>> 8) <<< 8 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hHi : ((w.toNat / 256) * 256).testBit i =
        (decide (8 ≤ i) && w.toNat.testBit i) := by
      rw [hHiEq, Nat.testBit_shiftLeft]
      by_cases hi : 8 ≤ i
      · simp [hi, Nat.testBit_shiftRight, show 8 + (i - 8) = i by omega]
      · simp [hi]
    rw [hLo, hHi]
    by_cases hi : i < 8
    · have hge : ¬(8 ≤ i) := by omega
      simp [hi, hge]
    · have hge : 8 ≤ i := by omega
      simp [hi, hge]
  exact hOr

private theorem f16WordsToBytes_size (words : Array UInt16) :
    (f16WordsToBytes words).size = 2 * words.size := by
  simp [f16WordsToBytes, ByteArray.size]

private theorem f16BytesToWords_f16WordsToBytes (words : Array UInt16) :
    f16BytesToWords (f16WordsToBytes words) = words := by
  apply Array.ext
  · simp [f16BytesToWords, f16WordsToBytes_size]
  · intro i hi1 hi2
    simp only [f16BytesToWords, f16WordsToBytes, byteArray_mk_getElem, Array.getElem_ofFn]
    have hEvenMod : ((2 * i) % 2 == 0) = true := by simp
    have hOddMod : ((2 * i + 1) % 2 == 0) = false := by
      have : (2 * i + 1) % 2 = 1 := by omega
      simp [this]
    have hEvenDiv : (2 * i) / 2 = i := by omega
    have hOddDiv : (2 * i + 1) / 2 = i := by omega
    simp only [hEvenMod, hOddMod, hEvenDiv, hOddDiv, ↓reduceIte, Bool.false_eq_true]
    exact uint16_lo_hi_reassemble words[i]

private theorem shapeProd_list_replicate_set (rank axis axisDim : Nat) (hax : axis < rank) :
    shapeProd ((List.replicate rank 1).set axis axisDim) = axisDim := by
  induction rank generalizing axis with
  | zero => omega
  | succ r ih =>
    cases axis with
    | zero =>
      have hProdOne : ∀ k, shapeProd (List.replicate k 1) = 1 := by
        intro k; induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, shapeProd, ihk]
      simp [List.replicate_succ, shapeProd, hProdOne]
    | succ a =>
      simp [List.replicate_succ, shapeProd, ih a (by omega)]

private theorem shapeProd_replicate_set (rank axis axisDim : Nat) (hax : axis < rank) :
    shapeProd ((Array.replicate rank 1).set! axis axisDim).toList = axisDim := by
  have hL : ((Array.replicate rank 1).set! axis axisDim).toList =
      (List.replicate rank 1).set axis axisDim := by
    simp [Array.set!]
  rw [hL]
  exact shapeProd_list_replicate_set rank axis axisDim hax

private theorem evalCoreConst_argIndexRamp {rank workAxis axisDim : Nat}
    (hax : workAxis < rank)
    (hPos : (((Array.replicate rank 1).set! workAxis axisDim).toList.all (· > 0)) = true) :
    let idxTy : TensorType :=
      { shape := (Array.replicate rank 1).set! workAxis axisDim, dtype := .fp16 }
    coreFp16Sem.evalOp (.const (.fp16 (argExtremumIndexBytes axisDim))) [] [idxTy] =
      some [evalWave4ArgIndexRamp rank workAxis axisDim] := by
  intro idxTy
  have hPosArr : idxTy.hasPositiveDims = true := by
    unfold TensorType.hasPositiveDims
    rw [Array.all_eq_true]
    intro i hi
    have hMem : idxTy.shape[i] ∈ idxTy.shape.toList := Array.getElem_mem_toList hi
    exact List.all_eq_true.mp hPos idxTy.shape[i] hMem
  have hProd : shapeProd idxTy.shape.toList = axisDim :=
    shapeProd_replicate_set rank workAxis axisDim hax
  have hSz : (argExtremumIndexBytes axisDim).size = 2 * axisDim := by
    simp [argExtremumIndexBytes, f16WordsToBytes_size]
  have hWords : f16BytesToWords (argExtremumIndexBytes axisDim) =
      Array.ofFn (n := axisDim) fun i => natToF16Exact i.val :=
    f16BytesToWords_f16WordsToBytes _
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, hPosArr, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, constPayloadToF16Words?, idxTy, hProd, hSz,
    beq_self_eq_true, hWords]
  rfl

private theorem evalNodes_cons_step {Op α : Type} {sem : OpSemantics Op α}
    {env : Env α} {nd : IRNode Op} {rest : List (IRNode Op)} {outV : TensorVal α}
    {inVals : List (TensorVal α)} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs = #[(outId, outTy)])
    (hLookup : lookupAll env nd.inputs.toList = some inVals)
    (hEval : sem.evalOp nd.op inVals [outTy] = some [outV])
    (hSh : outV.shape = outTy.shape.toList) :
    evalNodes sem env (nd :: rest) = evalNodes sem (Env.set env outId outV) rest := by
  simp only [evalNodes, evalNode, hLookup, hOut, List.map, hEval, shapesMatch,
    hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]

-- ============================================================================
-- 2. Frozen Spec 1: Reductions (7 Ops)
-- ============================================================================

/-- Frozen Spec 1: Soundness of all 7 Wave 4 reduction operators (`ReduceL1`, `ReduceL2`,
    `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`, `ReduceSumSquare`) plus fail-closed
    validation of `keepdims` and out-of-range axes. -/
theorem wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro opType attrs optAxes? inShape plan hLow
  unfold lowerVerifiedReduceOp? at hLow
  cases hp : parseReduceOp? opType with
  | none => rw [hp] at hLow; cases hLow
  | some redOp =>
    rw [hp] at hLow
    refine ⟨rfl, ?_⟩
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hLow
    cases hKd0 : (attrIntWave4 attrs "keepdims" 1 == 0) with
    | true => simp only [hKd0, ↓reduceIte] at hLow; cases hLow
    | false =>
      simp only [hKd0, Bool.false_eq_true, ↓reduceIte] at hLow
      cases hKd1 : (attrIntWave4 attrs "keepdims" 1 != 1) with
      | true => simp only [hKd1, ↓reduceIte] at hLow; cases hLow
      | false =>
        simp only [hKd1, Bool.false_eq_true, ↓reduceIte] at hLow
        cases hAttr : attrIntsWave4? attrs "axes" <;>
        · rw [hAttr] at hLow
          dsimp only at hLow
          let rawAxes : Array Int := match attrIntsWave4? attrs "axes" with
            | some ax => ax
            | none => optAxes?.getD #[]
          have hNoopCases : (rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0) = true ∨
              ¬((rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0) = true) :=
            Classical.em _
          rcases hNoopCases with hNoop | hNoopNeg
          · simp only [rawAxes, hAttr] at hNoop
            rw [ite_eq_left hNoop] at hLow
            cases hLow
            refine ⟨rfl, fun target x y env hEval hEnv0 => ?_⟩
            unfold evalWave4ReduceFp16 at hEval
            rw [hp, hAttr] at hEval
            simp only [hKd1, Bool.false_eq_true, ↓reduceIte] at hEval
            rw [ite_eq_left hNoop] at hEval
            simp only [dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte] at hEval
            cases hDim : logicalToDims? inShape.toList with
            | none => rw [hDim] at hEval; cases hEval
            | some _ =>
              rw [hDim] at hEval
              cases hShB : (x.shape == inShape.toList) with
              | false => simp [hShB] at hEval
              | true =>
                simp only [hShB, ↓reduceIte] at hEval
                cases hEval
                have hxSh : x.shape = inShape.toList := beq_iff_eq.mp hShB
                apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                simp [evalGraphOutputs, evalGraph, mkWave4CoreGraph, inputShapesMatch,
                  hEnv0, hxSh, evalNodes, lookupAll]
          · simp only [rawAxes, hAttr] at hNoopNeg
            rw [ite_eq_right hNoopNeg] at hLow
            let effRaw : Array Int :=
              if rawAxes.isEmpty then
                if inShape.size == 3 then #[0, 1, 2]
                else if inShape.size == 2 then #[1]
                else #[1, 2, 3]
              else rawAxes
            have hNormCases :
                (∃ e, normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape = .error e) ∨
                (∃ axes outShape, normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape = .ok (axes, outShape)) := by
              cases normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape with
              | error e => exact Or.inl ⟨e, rfl⟩
              | ok res => exact Or.inr ⟨res.1, res.2, rfl⟩
            rcases hNormCases with ⟨e, hNorm⟩ | ⟨axes, outShape, hNorm⟩
            · simp only [effRaw, rawAxes, hAttr] at hNorm
              rw [hNorm] at hLow; cases hLow
            · simp only [effRaw, rawAxes, hAttr] at hNorm
              rw [hNorm] at hLow
              cases hLow
              intro target x y inTy env hInSh hxSh hEval hEnv0
              unfold evalWave4ReduceFp16 at hEval
              rw [hp, hAttr] at hEval
              simp only [hKd1, Bool.false_eq_true, ↓reduceIte] at hEval
              rw [ite_eq_right hNoopNeg] at hEval
              have hxArr : x.shape.toArray = inShape := by rw [hxSh, Array.toArray_toList]
              simp only [hxArr] at hEval
              rw [hNorm] at hEval
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEval
              obtain ⟨hCoreOp, hySh⟩ := evalFp16ReduceTensorWith_evalOp hEval
              refine ⟨hCoreOp, ?_⟩
              apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
              simp only [evalGraphOutputs, evalGraph, mkWave4CoreGraph, Array.toList_ofFn,
                List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
                Fin.val_zero, inputShapesMatch, hEnv0, hxSh, hInSh, beq_self_eq_true, Bool.and_true,
                ↓reduceIte]
              rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hCoreOp hySh]
              simp [evalNodes, lookupAll, Env.set]

-- ============================================================================
-- 3. Frozen Spec 2: Softmax (HighIR + 5/6-Step CoreIR Decomposition)
-- ============================================================================

private theorem evalSoftmax_core_steps_graph {target : Target} {redAxes : Array Nat}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hEnv0 : env 0 = some x)
    (hEval : evalWave4SoftmaxCoreFp16 redAxes x outTy = some y) :
    let redTy : TensorType := { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := outTy.dtype }
    let steps : Array TypedCoreStep :=
      if outTy.shape.size == 4 && redAxes == #[1] && outTy.shape.getD 3 0 > 1 then
        #[
          { suffix := "max",    op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := redTy },
          { suffix := "sub",    op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := outTy },
          { suffix := "exp",    op := .lut (.lut .exp),            inputRefs := #[2],    outTy := outTy },
          { suffix := "sum",    op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := redTy },
          { suffix := "invsum", op := .lut (.lut .inverse),        inputRefs := #[4],    outTy := redTy },
          { suffix := "",       op := .elemBinary .mul,            inputRefs := #[3, 5], outTy := outTy }
        ]
      else
        #[
          { suffix := "max",    op := .reduce .max redAxes true 0,    inputRefs := #[0],    outTy := redTy },
          { suffix := "sub",    op := .elemBinary .sub,               inputRefs := #[0, 1], outTy := outTy },
          { suffix := "exp",    op := .lut (.lut .exp),               inputRefs := #[2],    outTy := outTy },
          { suffix := "invsum", op := .reduce .invSum redAxes true 0, inputRefs := #[3],    outTy := redTy },
          { suffix := "",       op := .elemBinary .mul,               inputRefs := #[3, 4], outTy := outTy }
        ]
    evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y] ∧
    x.shape = outTy.shape.toList ∧ y.shape = outTy.shape.toList := by
  intro redTy steps
  unfold evalWave4SoftmaxCoreFp16 at hEval
  simp only [bind, Option.bind] at hEval
  cases hPre : (outTy.dtype != .fp16 || x.shape != outTy.shape.toList) with
  | true => simp [hPre] at hEval
  | false =>
    simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hEval
    have hdtEq : outTy.dtype = .fp16 :=
      dtype_eq_fp16_of_not_bne (Bool.or_eq_false_iff.mp hPre).1
    have hxSh : x.shape = outTy.shape.toList := by
      have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
    have hRedTyEq : redTy = { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 } := by
      simp [redTy, hdtEq]
    cases hExp : extractNeActOp? (.lut .exp) with
    | none => rw [hExp] at hEval; cases hEval
    | some expAct =>
      rw [hExp] at hEval; dsimp only at hEval
      cases hM : evalFp16ReduceTensorWith .max redAxes x { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 } with
      | none => rw [hM] at hEval; cases hEval
      | some m =>
        rw [hM] at hEval; dsimp only at hEval
        cases hShf : evalFp16BinaryTensorWith (peF16Binary .sub) x m outTy with
        | none => rw [hShf] at hEval; cases hEval
        | some shifted =>
          rw [hShf] at hEval; dsimp only at hEval
          cases hEx : evalFp16UnaryTensorWith expAct.eval shifted outTy with
          | none => rw [hEx] at hEval; cases hEval
          | some ex =>
            rw [hEx] at hEval; dsimp only at hEval
            obtain ⟨hS0, hMSh⟩ := evalFp16ReduceTensorWith_evalOp hM
            obtain ⟨hS1, hShfSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hShf
            obtain ⟨hS2, hExSh⟩ := evalFp16UnaryTensorWith_lut_evalOp hExp hEx
            cases hChan : (outTy.shape.size == 4 && redAxes == #[1] && outTy.shape.getD 3 0 > 1) with
            | true =>
              simp only [hChan, ↓reduceIte] at hEval
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hEval; cases hEval
              | some invAct =>
                rw [hInv] at hEval; dsimp only at hEval
                cases hSum : evalFp16ReduceTensorWith .sum redAxes ex { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 } with
                | none => rw [hSum] at hEval; cases hEval
                | some s =>
                  rw [hSum] at hEval; dsimp only at hEval
                  cases hIS : evalFp16UnaryTensorWith invAct.eval s { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 } with
                  | none => rw [hIS] at hEval; cases hEval
                  | some invSum =>
                    rw [hIS] at hEval; dsimp only at hEval
                    obtain ⟨hS3, hSumSh⟩ := evalFp16ReduceTensorWith_evalOp hSum
                    obtain ⟨hS4, hISSh⟩ := evalFp16UnaryTensorWith_lut_evalOp hInv hIS
                    obtain ⟨hS5, hySh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .mul) (peBin := .mul) rfl hEval
                    refine ⟨?_, hxSh, hySh⟩
                    apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                    simp only [steps, hChan, ↓reduceIte, hRedTyEq]
                    simp only [evalGraphOutputs, evalGraph, mkWave4CoreGraph,
                      Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
                      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
                      inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hMSh]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 hShfSh]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hExSh]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hSumSh]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hISSh]
                    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 hySh]
                    simp [evalNodes, lookupAll, Env.set]
            | false =>
              simp only [hChan, Bool.false_eq_true, ↓reduceIte] at hEval
              cases hIS : evalFp16ReduceTensorWith .invSum redAxes ex { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 } with
              | none => rw [hIS] at hEval; cases hEval
              | some invSum =>
                rw [hIS] at hEval; dsimp only at hEval
                obtain ⟨hS3, hISSh⟩ := evalFp16ReduceTensorWith_evalOp hIS
                obtain ⟨hS4, hySh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .mul) (peBin := .mul) rfl hEval
                refine ⟨?_, hxSh, hySh⟩
                apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                simp only [steps, hChan, Bool.false_eq_true, ↓reduceIte, hRedTyEq]
                simp only [evalGraphOutputs, evalGraph, mkWave4CoreGraph,
                  Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
                  List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
                  inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hMSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 hShfSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hExSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hISSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hySh]
                simp [evalNodes, lookupAll, Env.set]

/-- Frozen Spec 2: Soundness of `Softmax` under `wave4HighFp16Sem` AND bit-exact 5/6-step
    CoreIR decomposition under `evalCoreFp16Outputs`, plus fail-closed axis/rank checks. -/
theorem wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro opType attrs legacySoftmax inShape hop hLow
  unfold lowerVerifiedSoftmaxOp? at hLow
  cases hIs : isVerifiedSoftmaxOp opType with
  | false => simp [hIs] at hLow
  | true =>
    simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure] at hLow
    let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
    cases hAx : resolveSoftmaxRedAxesWave4 inShape.size axis legacySoftmax with
    | error e =>
      simp only [axis] at hAx
      rw [hAx] at hLow; cases hLow
    | ok redAxes =>
      simp only [axis] at hAx
      rw [hAx] at hLow; cases hLow
      refine ⟨rfl, fun outTy hOutSh => ?_⟩
      have hAxOut : resolveSoftmaxRedAxesWave4 outTy.shape.size axis legacySoftmax = .ok redAxes := by
        rw [hOutSh]; exact hAx
      dsimp only [axis] at hAxOut
      refine ⟨?_, ?_⟩
      · intro x
        unfold wave4HighFp16Sem evalWave4HighOpFp16 evalWave4SoftmaxFp16
        dsimp only [axis] at hAxOut ⊢
        simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAxOut]
      · let redTy : TensorType := { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := outTy.dtype }
        cases hChan : (outTy.shape.size == 4 && redAxes == #[1] && outTy.shape.getD 3 0 > 1) with
        | true =>
          refine ⟨#[
            { suffix := "max",    op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := redTy },
            { suffix := "sub",    op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := outTy },
            { suffix := "exp",    op := .lut (.lut .exp),            inputRefs := #[2],    outTy := outTy },
            { suffix := "sum",    op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := redTy },
            { suffix := "invsum", op := .lut (.lut .inverse),        inputRefs := #[4],    outTy := redTy },
            { suffix := "",       op := .elemBinary .mul,            inputRefs := #[3, 5], outTy := outTy }
          ], ?_, by simp, ?_, ?_⟩
          · simp only [decomposeWave4SoftmaxSteps?, hAxOut, hChan, ↓reduceIte, redTy]
          · intro k hk r hr
            match k, hk with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp at hr; omega
          · intro target x y env hEval hEnv0
            unfold evalWave4SoftmaxFp16 at hEval
            simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAxOut] at hEval
            obtain ⟨hCore, hxSh, hySh⟩ := evalSoftmax_core_steps_graph (target := target) hEnv0 hEval
            simp only [hChan, ↓reduceIte] at hCore
            refine ⟨?_, hCore⟩
            have hHighOp : wave4HighFp16Sem.evalOp (.softmax axis legacySoftmax) [x] [outTy] = some [y] := by
              simp only [wave4HighFp16Sem, evalWave4HighOpFp16, axis, hAxOut, hEval, Option.map_some]
            simp only [evalGraphOutputs, evalGraph, mkSingleHighUnaryGraph,
              inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hHighOp hySh]
            simp [evalNodes, lookupAll, Env.set]
        | false =>
          refine ⟨#[
            { suffix := "max",    op := .reduce .max redAxes true 0,    inputRefs := #[0],    outTy := redTy },
            { suffix := "sub",    op := .elemBinary .sub,               inputRefs := #[0, 1], outTy := outTy },
            { suffix := "exp",    op := .lut (.lut .exp),               inputRefs := #[2],    outTy := outTy },
            { suffix := "invsum", op := .reduce .invSum redAxes true 0, inputRefs := #[3],    outTy := redTy },
            { suffix := "",       op := .elemBinary .mul,               inputRefs := #[3, 4], outTy := outTy }
          ], ?_, by simp, ?_, ?_⟩
          · simp only [decomposeWave4SoftmaxSteps?, hAxOut, hChan, Bool.false_eq_true, ↓reduceIte, redTy]
          · intro k hk r hr
            match k, hk with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp at hr; omega
          · intro target x y env hEval hEnv0
            unfold evalWave4SoftmaxFp16 at hEval
            simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAxOut] at hEval
            obtain ⟨hCore, hxSh, hySh⟩ := evalSoftmax_core_steps_graph (target := target) hEnv0 hEval
            simp only [hChan, Bool.false_eq_true, ↓reduceIte] at hCore
            refine ⟨?_, hCore⟩
            have hHighOp : wave4HighFp16Sem.evalOp (.softmax axis legacySoftmax) [x] [outTy] = some [y] := by
              simp only [wave4HighFp16Sem, evalWave4HighOpFp16, axis, hAxOut, hEval, Option.map_some]
            simp only [evalGraphOutputs, evalGraph, mkSingleHighUnaryGraph,
              inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hHighOp hySh]
            simp [evalNodes, lookupAll, Env.set]

-- ============================================================================
-- 4. Frozen Spec 3: LogSoftmax (Size-1, 6-Step Direct, 8-Step Transpose)
-- ============================================================================

private theorem evalLogSoftmax_body_6_graph {target : Target} {redAxes : Array Nat}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hEnv0 : env 0 = some x)
    (hEval : evalWave4LogSoftmaxBodyFp16 redAxes x outTy = some y) :
    let redTy : TensorType := { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 }
    let xFp16 : TensorType := { shape := outTy.shape, dtype := .fp16 }
    let steps : Array TypedCoreStep := #[
      { suffix := "max",   op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := redTy },
      { suffix := "shift", op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := xFp16 },
      { suffix := "exp",   op := .lut (.lut .exp),            inputRefs := #[2],    outTy := xFp16 },
      { suffix := "sum",   op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := redTy },
      { suffix := "log",   op := .elemUnary .log,             inputRefs := #[4],    outTy := redTy },
      { suffix := "",      op := .elemBinary .sub,            inputRefs := #[2, 5], outTy := xFp16 }
    ]
    evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y] := by
  intro redTy xFp16 steps
  unfold evalWave4LogSoftmaxBodyFp16 at hEval
  simp only [bind, Option.bind] at hEval
  cases hPre : (outTy.dtype != .fp16 || x.shape != outTy.shape.toList) with
  | true => simp [hPre] at hEval
  | false =>
    simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hEval
    have hdtEq : outTy.dtype = .fp16 :=
      dtype_eq_fp16_of_not_bne (Bool.or_eq_false_iff.mp hPre).1
    have hxSh : x.shape = outTy.shape.toList := by
      have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
    have hXTyEq : xFp16 = outTy := by cases outTy; dsimp [xFp16] at *; rw [hdtEq]
    cases hExp : extractNeActOp? (.lut .exp) with
    | none => rw [hExp] at hEval; cases hEval
    | some expAct =>
      rw [hExp] at hEval; dsimp only at hEval
      cases hLog2 : extractNeActOp? (.lut .log2) with
      | none => rw [hLog2] at hEval; cases hEval
      | some log2Act =>
        rw [hLog2] at hEval; dsimp only at hEval
        cases hM : evalFp16ReduceTensorWith .max redAxes x redTy with
        | none => rw [hM] at hEval; cases hEval
        | some m =>
          rw [hM] at hEval; dsimp only at hEval
          cases hShf : evalFp16BinaryTensorWith (peF16Binary .sub) x m outTy with
          | none => rw [hShf] at hEval; cases hEval
          | some shifted =>
            rw [hShf] at hEval; dsimp only at hEval
            cases hEx : evalFp16UnaryTensorWith expAct.eval shifted outTy with
            | none => rw [hEx] at hEval; cases hEval
            | some ex =>
              rw [hEx] at hEval; dsimp only at hEval
              cases hSum : evalFp16ReduceTensorWith .sum redAxes ex redTy with
              | none => rw [hSum] at hEval; cases hEval
              | some s =>
                rw [hSum] at hEval; dsimp only at hEval
                cases hLs : evalFp16UnaryTensorWith (evalWave4LogScalarFp16 log2Act) s redTy with
                | none => rw [hLs] at hEval; cases hEval
                | some ls =>
                  rw [hLs] at hEval; dsimp only at hEval
                  obtain ⟨hS0, hMSh⟩ := evalFp16ReduceTensorWith_evalOp hM
                  obtain ⟨hS1, hShfSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hShf
                  obtain ⟨hS2, hExSh⟩ := evalFp16UnaryTensorWith_lut_evalOp hExp hEx
                  obtain ⟨hS3, hSumSh⟩ := evalFp16ReduceTensorWith_evalOp hSum
                  obtain ⟨hS4, hLsSh⟩ := evalFp16UnaryTensorWith_log_evalOp hLog2 hLs
                  obtain ⟨hS5, hySh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hEval
                  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                  simp only [steps, hXTyEq, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
                    Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
                    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
                    inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hMSh]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 hShfSh]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hExSh]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hSumSh]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hLsSh]
                  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 hySh]
                  simp [evalNodes, lookupAll, Env.set]

private theorem evalLogSoftmax_swap_8_graph {target : Target}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hRank4 : outTy.shape.size = 4)
    (hxSh : x.shape = outTy.shape.toList)
    (hEnv0 : env 0 = some x)
    (hTrIn : ∃ xTr yTr,
      evalTranspose #[0, 2, 1, 3] x = some xTr ∧
      evalWave4LogSoftmaxBodyFp16 #[1] xTr
        { shape := #[outTy.shape.getD 0 0, outTy.shape.getD 2 0, outTy.shape.getD 1 0, outTy.shape.getD 3 0], dtype := .fp16 } = some yTr ∧
      evalTranspose #[0, 2, 1, 3] yTr = some y) :
    let swShape : Array Nat :=
      #[outTy.shape.getD 0 0, outTy.shape.getD 2 0, outTy.shape.getD 1 0, outTy.shape.getD 3 0]
    let workTy : TensorType := { shape := swShape, dtype := .fp16 }
    let redTy : TensorType := { shape := softmaxRedShapeWave4 swShape #[1], dtype := .fp16 }
    let xFp16 : TensorType := { shape := outTy.shape, dtype := .fp16 }
    let steps : Array TypedCoreStep := #[
      { suffix := "tr_in", op := .transpose #[0, 2, 1, 3], inputRefs := #[0],    outTy := workTy },
      { suffix := "max",   op := .reduce .max #[1] true 0, inputRefs := #[1],    outTy := redTy },
      { suffix := "shift", op := .elemBinary .sub,         inputRefs := #[1, 2], outTy := workTy },
      { suffix := "exp",   op := .lut (.lut .exp),         inputRefs := #[3],    outTy := workTy },
      { suffix := "sum",   op := .reduce .sum #[1] true 0, inputRefs := #[4],    outTy := redTy },
      { suffix := "log",   op := .elemUnary .log,          inputRefs := #[5],    outTy := redTy },
      { suffix := "sub",   op := .elemBinary .sub,         inputRefs := #[3, 6], outTy := workTy },
      { suffix := "",      op := .transpose #[0, 2, 1, 3], inputRefs := #[7],    outTy := xFp16 }
    ]
    evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y] := by
  intro swShape workTy redTy xFp16 steps
  obtain ⟨xTr, yTr, hT1, hBody, hT2⟩ := hTrIn
  have hXTrSh : xTr.shape = workTy.shape.toList := by
    rw [evalTranspose_shape hT1, hxSh, transposeShape_swapCH hRank4]
  unfold evalWave4LogSoftmaxBodyFp16 at hBody
  simp only [bind, Option.bind] at hBody
  have hBodyPreF : (workTy.dtype != .fp16 || xTr.shape != workTy.shape.toList) = false := by
    rw [hXTrSh]; simp [workTy, dtype_fp16_bne_self]
  change (if (workTy.dtype != .fp16 || xTr.shape != workTy.shape.toList) = true then none else _) = some yTr at hBody
  simp only [hBodyPreF, Bool.false_eq_true, ↓reduceIte] at hBody
  cases hExp : extractNeActOp? (.lut .exp) with
  | none => rw [hExp] at hBody; cases hBody
  | some expAct =>
    rw [hExp] at hBody; dsimp only at hBody
    cases hLog2 : extractNeActOp? (.lut .log2) with
    | none => rw [hLog2] at hBody; cases hBody
    | some log2Act =>
      rw [hLog2] at hBody; dsimp only at hBody
      cases hM : evalFp16ReduceTensorWith .max #[1] xTr redTy with
      | none => rw [hM] at hBody; cases hBody
      | some m =>
        rw [hM] at hBody; dsimp only at hBody
        cases hShf : evalFp16BinaryTensorWith (peF16Binary .sub) xTr m workTy with
        | none => rw [hShf] at hBody; cases hBody
        | some shifted =>
          rw [hShf] at hBody; dsimp only at hBody
          cases hEx : evalFp16UnaryTensorWith expAct.eval shifted workTy with
          | none => rw [hEx] at hBody; cases hBody
          | some ex =>
            rw [hEx] at hBody; dsimp only at hBody
            cases hSum : evalFp16ReduceTensorWith .sum #[1] ex redTy with
            | none => rw [hSum] at hBody; cases hBody
            | some s =>
              rw [hSum] at hBody; dsimp only at hBody
              cases hLs : evalFp16UnaryTensorWith (evalWave4LogScalarFp16 log2Act) s redTy with
              | none => rw [hLs] at hBody; cases hBody
              | some ls =>
                rw [hLs] at hBody; dsimp only at hBody
                have hS0 : coreFp16Sem.evalOp (.transpose #[0, 2, 1, 3]) [x] [workTy] = some [xTr] :=
                  evalTranspose_evalOp hT1
                obtain ⟨hS1, hMSh⟩ := evalFp16ReduceTensorWith_evalOp hM
                obtain ⟨hS2, hShfSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hShf
                obtain ⟨hS3, hExSh⟩ := evalFp16UnaryTensorWith_lut_evalOp hExp hEx
                obtain ⟨hS4, hSumSh⟩ := evalFp16ReduceTensorWith_evalOp hSum
                obtain ⟨hS5, hLsSh⟩ := evalFp16UnaryTensorWith_log_evalOp hLog2 hLs
                obtain ⟨hS6, hyTrSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hBody
                have hS7 : coreFp16Sem.evalOp (.transpose #[0, 2, 1, 3]) [yTr] [xFp16] = some [y] :=
                  evalTranspose_evalOp hT2
                have hySh : y.shape = xFp16.shape.toList := by
                  rw [evalTranspose_shape hT2, hyTrSh]
                  change transposeShape [outTy.shape.getD 0 0, outTy.shape.getD 2 0, outTy.shape.getD 1 0, outTy.shape.getD 3 0] #[0, 2, 1, 3] = outTy.shape.toList
                  rw [transposeShape_swapCH_inv]
                  conv => rhs; rw [array_eq_4_of_size hRank4]
                apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                simp only [steps, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
                  Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
                  List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
                  inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hXTrSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 hMSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hShfSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hExSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hSumSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 hLsSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS6 hyTrSh]
                rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS7 hySh]
                simp [evalNodes, lookupAll, Env.set]

/-- Frozen Spec 3: Soundness of `LogSoftmax` across all 3 lowering branches (size-1 exact-zero,
    6-step direct, 8-step C↔H transpose-wrapped) plus fail-closed checks. -/
theorem wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound := by
  refine ⟨?_, rfl, rfl⟩
  intro opType attrs legacySoftmax allowViewOps inShape steps hLow
  unfold lowerVerifiedLogSoftmaxOp? at hLow
  cases hIs : isVerifiedLogSoftmaxOp opType with
  | false => simp [hIs] at hLow
  | true =>
    simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hLow
    let rank := inShape.size
    let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
    let axInt := if axis < 0 then axis + (rank : Int) else axis
    cases hAxBad : (axInt < 0 || axInt >= (rank : Int)) with
    | true =>
      simp only [rank, axis, axInt] at hAxBad
      simp only [hAxBad, ↓reduceIte] at hLow; cases hLow
    | false =>
      simp only [rank, axis, axInt] at hAxBad
      simp only [hAxBad, Bool.false_eq_true, ↓reduceIte] at hLow
      cases hSz1 : (!legacySoftmax && inShape.getD axInt.toNat 0 == 1) with
      | true =>
        simp only [rank, axis, axInt] at hSz1
        simp only [hSz1, ↓reduceIte] at hLow
        cases hLow
        refine ⟨rfl, by simp, ?_, ?_⟩
        · intro idx hidx r hr
          match idx, hidx with
          | 0, _ => simp at hr; omega
        · intro target x y outTy env hOutSh hEval hEnv0
          unfold evalWave4LogSoftmaxFp16 at hEval
          simp only [bind, Option.bind, hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          cases hPre : (outTy.dtype != .fp16 || x.shape != outTy.shape.toList) with
          | true => simp [hPre] at hEval
          | false =>
            simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hEval
            simp only [hOutSh, hAxBad, hSz1, Bool.false_eq_true, ↓reduceIte] at hEval
            have hdtEq : outTy.dtype = .fp16 :=
              dtype_eq_fp16_of_not_bne (Bool.or_eq_false_iff.mp hPre).1
            have hxSh : x.shape = outTy.shape.toList := by
              have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
            have hOutEq : ({ shape := inShape, dtype := .fp16 } : TensorType) = outTy := by
              cases outTy; dsimp at hOutSh hdtEq; rw [hOutSh, hdtEq]
            obtain ⟨hS0, hySh⟩ :=
              evalFp16UnaryTensorWith_dag_evalOp (uop := .linearAct f16PosZero f16PosZero) rfl hEval
            apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
            simp only [hOutEq, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
              Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
              List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
              inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hySh]
            simp [evalNodes, lookupAll, Env.set]
      | false =>
        simp only [rank, axis, axInt] at hSz1
        simp only [hSz1, Bool.false_eq_true, ↓reduceIte] at hLow
        cases hRedAx : resolveSoftmaxRedAxesWave4 rank axis legacySoftmax with
        | error e =>
          simp only [rank, axis] at hRedAx
          rw [hRedAx] at hLow; cases hLow
        | ok redAxes =>
          simp only [rank, axis] at hRedAx
          rw [hRedAx] at hLow; dsimp only at hLow
          cases hViewBad : ((inShape.size == 4 && redAxes == #[2] && inShape.getD 3 0 > 1) && !allowViewOps) with
          | true => simp only [hViewBad, ↓reduceIte] at hLow; cases hLow
          | false =>
            simp only [hViewBad, Bool.false_eq_true, ↓reduceIte] at hLow
            cases hSwap : (inShape.size == 4 && redAxes == #[2] && inShape.getD 3 0 > 1) with
            | true =>
              simp only [hSwap, ↓reduceIte] at hLow
              cases hLow
              refine ⟨rfl, by simp, ?_, ?_⟩
              · intro idx hidx r hr
                match idx, hidx with
                | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp at hr; omega
              · intro target x y outTy env hOutSh hEval hEnv0
                unfold evalWave4LogSoftmaxFp16 at hEval
                simp only [bind, Option.bind, hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
                cases hPre : (outTy.dtype != .fp16 || x.shape != outTy.shape.toList) with
                | true => simp [hPre] at hEval
                | false =>
                  simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hEval
                  simp only [hOutSh, hAxBad, hSz1, hRedAx, hViewBad,
                    Bool.false_eq_true, ↓reduceIte] at hEval
                  simp only [hSwap, ↓reduceIte] at hEval
                  have hxSh : x.shape = outTy.shape.toList := by
                    have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
                  have hRank4 : outTy.shape.size = 4 := by
                    rw [hOutSh]
                    have h1 := (Bool.and_eq_true _ _).mp hSwap
                    have h2 := (Bool.and_eq_true _ _).mp h1.1
                    exact beq_iff_eq.mp h2.1
                  cases hT1 : evalTranspose #[0, 2, 1, 3] x with
                  | none => rw [hT1] at hEval; cases hEval
                  | some xTr =>
                    rw [hT1] at hEval; dsimp only at hEval
                    cases hBd : evalWave4LogSoftmaxBodyFp16 #[1] xTr
                      { shape := #[inShape.getD 0 0, inShape.getD 2 0, inShape.getD 1 0, inShape.getD 3 0], dtype := .fp16 } with
                    | none => rw [hBd] at hEval; cases hEval
                    | some yTr =>
                      rw [hBd] at hEval; dsimp only at hEval
                      have hSwap8 := evalLogSoftmax_swap_8_graph (target := target) hRank4 hxSh hEnv0
                        ⟨xTr, yTr, hT1, by simpa only [hOutSh] using hBd, hEval⟩
                      simpa only [hOutSh] using hSwap8
            | false =>
              simp only [hSwap, Bool.false_eq_true, ↓reduceIte] at hLow
              cases hLow
              refine ⟨rfl, by simp, ?_, ?_⟩
              · intro idx hidx r hr
                match idx, hidx with
                | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp at hr; omega
              · intro target x y outTy env hOutSh hEval hEnv0
                unfold evalWave4LogSoftmaxFp16 at hEval
                simp only [bind, Option.bind, hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
                cases hPre : (outTy.dtype != .fp16 || x.shape != outTy.shape.toList) with
                | true => simp [hPre] at hEval
                | false =>
                  simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hEval
                  simp only [hOutSh, hAxBad, hSz1, hRedAx, hViewBad,
                    Bool.false_eq_true, ↓reduceIte] at hEval
                  simp only [hSwap, Bool.false_eq_true, ↓reduceIte] at hEval
                  have h6 := evalLogSoftmax_body_6_graph (target := target) (redAxes := redAxes)
                    (outTy := outTy) hEnv0 hEval
                  simpa only [hOutSh] using h6

-- ============================================================================
-- 5. Frozen Spec 4: ArgMax / ArgMin (Size-1, 10-Step, 11-Step, 12-Step)
-- ============================================================================

private theorem evalArgExtremum_body_steps {kind : ArgExtremumKind} {selectLast : Bool}
    {workAxis axisDim : Nat} {workVal y : TensorVal UInt16} {workTy : TensorType}
    (hAxLt : workAxis < workTy.shape.size)
    (hBody : evalWave4ArgExtremumBodyFp16 kind selectLast workAxis axisDim workVal workTy = some y) :
    let redTy : TensorType := { shape := workTy.shape.set! workAxis 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := (Array.replicate workTy.shape.size 1).set! workAxis axisDim, dtype := .fp16 }
    let extOp : ReduceOp := if kind == .argMax then .max else .min
    let tieOp : ReduceOp := if selectLast then .max else .min
    let sentinelBits : UInt16 := if selectLast then f16NegOne else natToF16Exact axisDim
    workTy.dtype = .fp16 ∧ workVal.shape = workTy.shape.toList ∧ y.shape = redTy.shape.toList ∧
    ∃ ext diff sgn neq mask sel pen cand,
      coreFp16Sem.evalOp (.reduce extOp #[workAxis] true 0) [workVal] [redTy] = some [ext] ∧ ext.shape = redTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemBinary .sub) [workVal, ext] [workTy] = some [diff] ∧ diff.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.lut (.lut .sign)) [diff] [workTy] = some [sgn] ∧ sgn.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemUnary .abs) [sgn] [workTy] = some [neq] ∧ neq.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [neq] [workTy] = some [mask] ∧ mask.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.const (.fp16 (argExtremumIndexBytes axisDim))) [] [idxTy] = some [evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim] ∧
      (evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim).shape = idxTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemBinary .mul) [mask, evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim] [workTy] = some [sel] ∧ sel.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemUnary (.scalarMul sentinelBits)) [neq] [workTy] = some [pen] ∧ pen.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.elemBinary .add) [sel, pen] [workTy] = some [cand] ∧ cand.shape = workTy.shape.toList ∧
      coreFp16Sem.evalOp (.reduce tieOp #[workAxis] true 0) [cand] [redTy] = some [y] := by
  intro redTy idxTy extOp tieOp sentinelBits
  unfold evalWave4ArgExtremumBodyFp16 at hBody
  simp only [bind, Option.bind] at hBody
  cases hPre : (workTy.dtype != .fp16 || workVal.shape != workTy.shape.toList) with
  | true => simp [hPre] at hBody
  | false =>
    simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hBody
    have hdtEq : workTy.dtype = .fp16 :=
      dtype_eq_fp16_of_not_bne (Bool.or_eq_false_iff.mp hPre).1
    have hWSh : workVal.shape = workTy.shape.toList := by
      have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
    cases hExt : evalFp16ReduceTensorWith extOp #[workAxis] workVal redTy with
    | none => rw [hExt] at hBody; cases hBody
    | some ext =>
      rw [hExt] at hBody; dsimp only at hBody
      cases hDiff : evalFp16BinaryTensorWith (peF16Binary .sub) workVal ext workTy with
      | none => rw [hDiff] at hBody; cases hBody
      | some diff =>
        rw [hDiff] at hBody; dsimp only at hBody
        cases hSgn : evalFp16UnaryTensorWith (NeActOpDesc.eval .sign) diff workTy with
        | none => rw [hSgn] at hBody; cases hBody
        | some sgn =>
          rw [hSgn] at hBody; dsimp only at hBody
          cases hNeq : evalFp16UnaryTensorWith (peF16Unary .abs) sgn workTy with
          | none => rw [hNeq] at hBody; cases hBody
          | some neq =>
            rw [hNeq] at hBody; dsimp only at hBody
            cases hMask : evalFp16UnaryTensorWith evalWave3OneMinusScalarFp16 neq workTy with
            | none => rw [hMask] at hBody; cases hBody
            | some mask =>
              rw [hMask] at hBody; dsimp only at hBody
              cases hIdxPos : ((evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim).shape.all (· > 0)) with
              | false => simp [hIdxPos] at hBody
              | true =>
                simp only [hIdxPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBody
                cases hSel : evalFp16BinaryTensorWith (peF16Binary .mul) mask (evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim) workTy with
                | none => rw [hSel] at hBody; cases hBody
                | some sel =>
                  rw [hSel] at hBody; dsimp only at hBody
                  cases hPen : evalFp16UnaryTensorWith (evalDagUnaryOp (.peChain none none (some sentinelBits))) neq workTy with
                  | none => rw [hPen] at hBody; cases hBody
                  | some pen =>
                    rw [hPen] at hBody; dsimp only at hBody
                    cases hCand : evalFp16BinaryTensorWith (peF16Binary .add) sel pen workTy with
                    | none => rw [hCand] at hBody; cases hBody
                    | some cand =>
                      rw [hCand] at hBody; dsimp only at hBody
                      obtain ⟨hS0, hExtSh⟩ := evalFp16ReduceTensorWith_evalOp hExt
                      obtain ⟨hS1, hDiffSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .sub) (peBin := .sub) rfl hDiff
                      obtain ⟨hS2, hSgnSh⟩ := evalFp16UnaryTensorWith_lut_evalOp (spec := .lut .sign) (actOp := .sign) rfl hSgn
                      obtain ⟨hS3, hNeqSh⟩ := evalFp16UnaryTensorWith_dag_evalOp (uop := .abs) (dagOp := .peAbs) rfl hNeq
                      obtain ⟨hS4, hMaskSh⟩ := evalFp16UnaryTensorWith_dag_evalOp (uop := .scalarRSub f16PosOne) rfl hMask
                      have hS5 := evalCoreConst_argIndexRamp hAxLt hIdxPos
                      obtain ⟨hS6, hSelSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .mul) (peBin := .mul) rfl hSel
                      obtain ⟨hS7, hPenSh⟩ := evalFp16UnaryTensorWith_dag_evalOp (uop := .scalarMul sentinelBits) rfl hPen
                      obtain ⟨hS8, hCandSh⟩ := evalFp16BinaryTensorWith_evalOp (bop := .add) (peBin := .add) rfl hCand
                      obtain ⟨hS9, hySh⟩ := evalFp16ReduceTensorWith_evalOp hBody
                      exact ⟨hdtEq, hWSh, hySh, ext, diff, sgn, neq, mask, sel, pen, cand,
                        hS0, hExtSh, hS1, hDiffSh, hS2, hSgnSh, hS3, hNeqSh, hS4, hMaskSh,
                        hS5, rfl, hS6, hSelSh, hS7, hPenSh, hS8, hCandSh, hS9⟩

private theorem evalArgExtremum_10_graph {target : Target} {kind : ArgExtremumKind}
    {selectLast : Bool} {axis axisDim : Nat} {x y : TensorVal UInt16} {inTy : TensorType}
    {env : Env UInt16}
    (hAxLt : axis < inTy.shape.size)
    (hEnv0 : env 0 = some x)
    (hBody : evalWave4ArgExtremumBodyFp16 kind selectLast axis axisDim x inTy = some y) :
    let workTy : TensorType := { shape := inTy.shape, dtype := .fp16 }
    let redTy : TensorType := { shape := inTy.shape.set! axis 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := (Array.replicate inTy.shape.size 1).set! axis axisDim, dtype := .fp16 }
    let extOp : ReduceOp := if kind == .argMax then .max else .min
    let tieOp : ReduceOp := if selectLast then .max else .min
    let sentinelBits : UInt16 := if selectLast then f16NegOne else natToF16Exact axisDim
    let steps : Array TypedCoreStep := #[
      { suffix := "ext",  op := .reduce extOp #[axis] true 0,                    inputRefs := #[0],    outTy := redTy },
      { suffix := "diff", op := .elemBinary .sub,                                inputRefs := #[0, 1], outTy := workTy },
      { suffix := "sgn",  op := .lut (.lut .sign),                               inputRefs := #[2],    outTy := workTy },
      { suffix := "neq",  op := .elemUnary .abs,                                 inputRefs := #[3],    outTy := workTy },
      { suffix := "mask", op := .elemUnary (.scalarRSub f16PosOne),              inputRefs := #[4],    outTy := workTy },
      { suffix := "idx",  op := .const (.fp16 (argExtremumIndexBytes axisDim)),  inputRefs := #[],     outTy := idxTy },
      { suffix := "sel",  op := .elemBinary .mul,                                inputRefs := #[5, 6], outTy := workTy },
      { suffix := "pen",  op := .elemUnary (.scalarMul sentinelBits),            inputRefs := #[4],    outTy := workTy },
      { suffix := "cand", op := .elemBinary .add,                                inputRefs := #[7, 8], outTy := workTy },
      { suffix := "",     op := .reduce tieOp #[axis] true 0,                    inputRefs := #[9],    outTy := redTy }
    ]
    evalCoreFp16Outputs (mkWave4CoreGraph target inTy steps) env = some [y] := by
  intro workTy redTy idxTy extOp tieOp sentinelBits steps
  obtain ⟨hdt, hxSh, hySh, ext, diff, sgn, neq, mask, sel, pen, cand,
    hS0, hExtSh, hS1, hDiffSh, hS2, hSgnSh, hS3, hNeqSh, hS4, hMaskSh,
    hS5, hIdxSh, hS6, hSelSh, hS7, hPenSh, hS8, hCandSh, hS9⟩ :=
    evalArgExtremum_body_steps hAxLt hBody
  have hWorkEq : workTy = inTy := by cases inTy; dsimp [workTy] at *; rw [hdt]
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  simp only [steps, hWorkEq, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
    Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hExtSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 hDiffSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hSgnSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hNeqSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hMaskSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll]) hS5 hIdxSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS6 hSelSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS7 hPenSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS8 hCandSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS9 hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem evalArgExtremum_swap_11_graph {target : Target} {kind : ArgExtremumKind}
    {selectLast : Bool} {axisDim : Nat} {x xTr y : TensorVal UInt16} {inTy : TensorType}
    {env : Env UInt16}
    (hRank4 : inTy.shape.size = 4)
    (hxSh : x.shape = inTy.shape.toList)
    (hEnv0 : env 0 = some x)
    (hT1 : evalTranspose #[0, 2, 1, 3] x = some xTr)
    (hBody : evalWave4ArgExtremumBodyFp16 kind selectLast 1 axisDim xTr
      { shape := #[inTy.shape.getD 0 0, inTy.shape.getD 2 0, inTy.shape.getD 1 0, inTy.shape.getD 3 0], dtype := .fp16 } = some y) :
    let swShape : Array Nat :=
      #[inTy.shape.getD 0 0, inTy.shape.getD 2 0, inTy.shape.getD 1 0, inTy.shape.getD 3 0]
    let workTy : TensorType := { shape := swShape, dtype := .fp16 }
    let redTy : TensorType := { shape := swShape.set! 1 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := #[1, axisDim, 1, 1], dtype := .fp16 }
    let extOp : ReduceOp := if kind == .argMax then .max else .min
    let tieOp : ReduceOp := if selectLast then .max else .min
    let sentinelBits : UInt16 := if selectLast then f16NegOne else natToF16Exact axisDim
    let steps : Array TypedCoreStep := #[
      { suffix := "tr_in", op := .transpose #[0, 2, 1, 3],                      inputRefs := #[0],    outTy := workTy },
      { suffix := "ext",   op := .reduce extOp #[1] true 0,                     inputRefs := #[1],    outTy := redTy },
      { suffix := "diff",  op := .elemBinary .sub,                              inputRefs := #[1, 2], outTy := workTy },
      { suffix := "sgn",   op := .lut (.lut .sign),                             inputRefs := #[3],    outTy := workTy },
      { suffix := "neq",   op := .elemUnary .abs,                               inputRefs := #[4],    outTy := workTy },
      { suffix := "mask",  op := .elemUnary (.scalarRSub f16PosOne),            inputRefs := #[5],    outTy := workTy },
      { suffix := "idx",   op := .const (.fp16 (argExtremumIndexBytes axisDim)),inputRefs := #[],     outTy := idxTy },
      { suffix := "sel",   op := .elemBinary .mul,                              inputRefs := #[6, 7], outTy := workTy },
      { suffix := "pen",   op := .elemUnary (.scalarMul sentinelBits),          inputRefs := #[5],    outTy := workTy },
      { suffix := "cand",  op := .elemBinary .add,                              inputRefs := #[8, 9], outTy := workTy },
      { suffix := "",      op := .reduce tieOp #[1] true 0,                     inputRefs := #[10],   outTy := redTy }
    ]
    evalCoreFp16Outputs (mkWave4CoreGraph target inTy steps) env = some [y] := by
  intro swShape workTy redTy idxTy extOp tieOp sentinelBits steps
  have hXTrSh : xTr.shape = workTy.shape.toList := by
    rw [evalTranspose_shape hT1, hxSh, transposeShape_swapCH hRank4]
  have hWorkAxLt : 1 < workTy.shape.size := by simp [workTy, swShape]
  obtain ⟨_, _, hySh, ext, diff, sgn, neq, mask, sel, pen, cand,
    hS1, hExtSh, hS2, hDiffSh, hS3, hSgnSh, hS4, hNeqSh, hS5, hMaskSh,
    hS6, hIdxSh, hS7, hSelSh, hS8, hPenSh, hS9, hCandSh, hS10⟩ :=
    evalArgExtremum_body_steps (workTy := workTy) hWorkAxLt hBody
  have hS0 : coreFp16Sem.evalOp (.transpose #[0, 2, 1, 3]) [x] [workTy] = some [xTr] :=
    evalTranspose_evalOp hT1
  have hIdxTyEq : ({ shape := (Array.replicate workTy.shape.size 1).set! 1 axisDim, dtype := .fp16 } : TensorType) = idxTy := rfl
  rw [hIdxTyEq] at hS6 hIdxSh
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  simp only [steps, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
    Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hXTrSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 hExtSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hDiffSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hSgnSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hNeqSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 hMaskSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll]) hS6 hIdxSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS7 hSelSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS8 hPenSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS9 hCandSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS10 hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem evalArgExtremum_swap_12_graph {target : Target} {kind : ArgExtremumKind}
    {selectLast : Bool} {axisDim : Nat} {x xTr resTr y : TensorVal UInt16} {inTy : TensorType}
    {env : Env UInt16}
    (hRank4 : inTy.shape.size = 4)
    (hxSh : x.shape = inTy.shape.toList)
    (hEnv0 : env 0 = some x)
    (hT1 : evalTranspose #[0, 2, 1, 3] x = some xTr)
    (hBody : evalWave4ArgExtremumBodyFp16 kind selectLast 1 axisDim xTr
      { shape := #[inTy.shape.getD 0 0, inTy.shape.getD 2 0, inTy.shape.getD 1 0, inTy.shape.getD 3 0], dtype := .fp16 } = some resTr)
    (hT2 : evalTranspose #[0, 2, 1, 3] resTr = some y) :
    let swShape : Array Nat :=
      #[inTy.shape.getD 0 0, inTy.shape.getD 2 0, inTy.shape.getD 1 0, inTy.shape.getD 3 0]
    let workTy : TensorType := { shape := swShape, dtype := .fp16 }
    let redTy : TensorType := { shape := swShape.set! 1 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := #[1, axisDim, 1, 1], dtype := .fp16 }
    let outTy : TensorType := { shape := inTy.shape.set! 2 1, dtype := .fp16 }
    let extOp : ReduceOp := if kind == .argMax then .max else .min
    let tieOp : ReduceOp := if selectLast then .max else .min
    let sentinelBits : UInt16 := if selectLast then f16NegOne else natToF16Exact axisDim
    let steps : Array TypedCoreStep := #[
      { suffix := "tr_in", op := .transpose #[0, 2, 1, 3],                      inputRefs := #[0],    outTy := workTy },
      { suffix := "ext",   op := .reduce extOp #[1] true 0,                     inputRefs := #[1],    outTy := redTy },
      { suffix := "diff",  op := .elemBinary .sub,                              inputRefs := #[1, 2], outTy := workTy },
      { suffix := "sgn",   op := .lut (.lut .sign),                             inputRefs := #[3],    outTy := workTy },
      { suffix := "neq",   op := .elemUnary .abs,                               inputRefs := #[4],    outTy := workTy },
      { suffix := "mask",  op := .elemUnary (.scalarRSub f16PosOne),            inputRefs := #[5],    outTy := workTy },
      { suffix := "idx",   op := .const (.fp16 (argExtremumIndexBytes axisDim)),inputRefs := #[],     outTy := idxTy },
      { suffix := "sel",   op := .elemBinary .mul,                              inputRefs := #[6, 7], outTy := workTy },
      { suffix := "pen",   op := .elemUnary (.scalarMul sentinelBits),          inputRefs := #[5],    outTy := workTy },
      { suffix := "cand",  op := .elemBinary .add,                              inputRefs := #[8, 9], outTy := workTy },
      { suffix := "red",   op := .reduce tieOp #[1] true 0,                     inputRefs := #[10],   outTy := redTy },
      { suffix := "",      op := .transpose #[0, 2, 1, 3],                      inputRefs := #[11],   outTy := outTy }
    ]
    evalCoreFp16Outputs (mkWave4CoreGraph target inTy steps) env = some [y] := by
  intro swShape workTy redTy idxTy outTy extOp tieOp sentinelBits steps
  have hXTrSh : xTr.shape = workTy.shape.toList := by
    rw [evalTranspose_shape hT1, hxSh, transposeShape_swapCH hRank4]
  have hWorkAxLt : 1 < workTy.shape.size := by simp [workTy, swShape]
  obtain ⟨_, _, hResSh, ext, diff, sgn, neq, mask, sel, pen, cand,
    hS1, hExtSh, hS2, hDiffSh, hS3, hSgnSh, hS4, hNeqSh, hS5, hMaskSh,
    hS6, hIdxSh, hS7, hSelSh, hS8, hPenSh, hS9, hCandSh, hS10⟩ :=
    evalArgExtremum_body_steps (workTy := workTy) hWorkAxLt hBody
  have hS0 : coreFp16Sem.evalOp (.transpose #[0, 2, 1, 3]) [x] [workTy] = some [xTr] :=
    evalTranspose_evalOp hT1
  have hS11 : coreFp16Sem.evalOp (.transpose #[0, 2, 1, 3]) [resTr] [outTy] = some [y] :=
    evalTranspose_evalOp hT2
  have hIdxTyEq : ({ shape := (Array.replicate workTy.shape.size 1).set! 1 axisDim, dtype := .fp16 } : TensorType) = idxTy := rfl
  rw [hIdxTyEq] at hS6 hIdxSh
  have hySh : y.shape = outTy.shape.toList := by
    rw [evalTranspose_shape hT2, hResSh]
    change transposeShape [inTy.shape.getD 0 0, 1, inTy.shape.getD 1 0, inTy.shape.getD 3 0] #[0, 2, 1, 3] = (inTy.shape.set! 2 1).toList
    rw [transposeShape_swapCH_inv]
    conv => rhs; rw [array_eq_4_of_size hRank4]
    rfl
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  simp only [steps, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
    Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hXTrSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 hExtSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 hDiffSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 hSgnSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 hNeqSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 hMaskSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll]) hS6 hIdxSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS7 hSelSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS8 hPenSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS9 hCandSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS10 hResSh]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS11 hySh]
  simp [evalNodes, lookupAll, Env.set]

/-- Frozen Spec 4: Soundness of `ArgMax` and `ArgMin` across all 4 lowering branches (size-1
    exact-zero, direct 10-step, H-axis `W > 1` 11-step `C = 1`, and 12-step `C > 1`), plus
    fail-closed validation checks. -/
theorem wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro opType attrs allowViewOps inShape steps hLow
  unfold lowerVerifiedArgExtremumOp? at hLow
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hLow
  cases hVal : validateArgExtremumAttrs? opType attrs with
  | error e => rw [hVal] at hLow; cases hLow
  | ok optVa =>
    rw [hVal] at hLow
    cases optVa with
    | none => cases hLow
    | some va =>
      dsimp only at hLow
      have hParseSome : (parseArgExtremumOp? opType).isSome = true := by
        unfold validateArgExtremumAttrs? at hVal
        cases hp : parseArgExtremumOp? opType with
        | none => rw [hp] at hVal; cases hVal
        | some _ => simp
      let rank := inShape.size
      let axInt := if va.axisRaw < 0 then va.axisRaw + (rank : Int) else va.axisRaw
      cases hAxBad : (axInt < 0 || axInt >= (rank : Int)) with
      | true =>
        simp only [rank, axInt] at hAxBad
        simp only [hAxBad, ↓reduceIte] at hLow; cases hLow
      | false =>
        have hAxLt : axInt.toNat < rank := by
          have h1 := Bool.or_eq_false_iff.mp hAxBad
          have hGe0 : ¬(axInt < 0) := by simpa using h1.1
          have hLtR : ¬(axInt ≥ (rank : Int)) := by simpa using h1.2
          omega
        simp only [rank, axInt] at hAxBad
        simp only [hAxBad, Bool.false_eq_true, ↓reduceIte] at hLow
        cases hRankBad : (rank != 4 && rank != 3 && rank != 2) with
        | true =>
          simp only [rank] at hRankBad
          simp only [hRankBad, ↓reduceIte] at hLow; cases hLow
        | false =>
          simp only [rank] at hRankBad
          simp only [hRankBad, Bool.false_eq_true, ↓reduceIte] at hLow
          cases hBatchBad : ((rank == 4 || rank == 2) && inShape.getD 0 0 != 1) with
          | true =>
            simp only [rank] at hBatchBad
            simp only [hBatchBad, ↓reduceIte] at hLow; cases hLow
          | false =>
            simp only [rank] at hBatchBad
            simp only [hBatchBad, Bool.false_eq_true, ↓reduceIte] at hLow
            cases hDimBad : (inShape.getD axInt.toNat 0 == 0 || inShape.getD axInt.toNat 0 > 2048) with
            | true =>
              simp only [rank, axInt] at hDimBad
              simp only [hDimBad, ↓reduceIte] at hLow; cases hLow
            | false =>
              simp only [rank, axInt] at hDimBad
              simp only [hDimBad, Bool.false_eq_true, ↓reduceIte] at hLow
              cases h3DBad : (rank == 3 && axInt.toNat != 2 && inShape.getD axInt.toNat 0 > 1) with
              | true =>
                simp only [rank, axInt] at h3DBad
                simp only [h3DBad, ↓reduceIte] at hLow; cases hLow
              | false =>
                simp only [rank, axInt] at h3DBad
                simp only [h3DBad, Bool.false_eq_true, ↓reduceIte] at hLow
                cases hDim1 : (inShape.getD axInt.toNat 0 == 1) with
                | true =>
                  simp only [rank, axInt] at hDim1
                  simp only [hDim1, ↓reduceIte] at hLow
                  cases hLow
                  refine ⟨hParseSome, by simp, ?_, ?_⟩
                  · intro idx hidx r hr
                    match idx, hidx with
                    | 0, _ => simp at hr; omega
                  · intro target x y inTy env hInSh hEval hEnv0
                    unfold evalWave4ArgExtremumFp16 at hEval
                    simp only [bind, Option.bind] at hEval
                    cases hPre : (inTy.dtype != .fp16 || x.shape != inTy.shape.toList) with
                    | true => simp [hPre] at hEval
                    | false =>
                      simp only [hPre, Bool.false_eq_true, ↓reduceIte, hVal, Option.join,
                        Except.toOption, Option.bind_some, id_eq] at hEval
                      simp only [hInSh, hAxBad, hRankBad, hBatchBad, hDimBad, h3DBad, hDim1,
                        Bool.false_eq_true, ↓reduceIte] at hEval
                      have hdtEq : inTy.dtype = .fp16 :=
                        dtype_eq_fp16_of_not_bne (Bool.or_eq_false_iff.mp hPre).1
                      have hxSh : x.shape = inTy.shape.toList := by
                        have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
                      have hInEq : ({ shape := inShape, dtype := .fp16 } : TensorType) = inTy := by
                        cases inTy; dsimp at hInSh hdtEq; rw [hInSh, hdtEq]
                      obtain ⟨hS0, hySh⟩ :=
                        evalFp16UnaryTensorWith_dag_evalOp (uop := .linearAct f16PosZero f16PosZero) rfl hEval
                      apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                      simp only [hInEq, evalGraphOutputs, evalGraph, mkWave4CoreGraph,
                        Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
                        List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
                        inputShapesMatch, hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                      rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 hySh]
                      simp [evalNodes, lookupAll, Env.set]
                | false =>
                  simp only [rank, axInt] at hDim1
                  simp only [hDim1, Bool.false_eq_true, ↓reduceIte] at hLow
                  cases hViewBad : ((rank == 4 && axInt.toNat == 2 && inShape.getD 3 0 > 1) && !allowViewOps) with
                  | true =>
                    simp only [rank, axInt] at hViewBad
                    simp only [hViewBad, ↓reduceIte] at hLow; cases hLow
                  | false =>
                    simp only [rank, axInt] at hViewBad
                    simp only [hViewBad, Bool.false_eq_true, ↓reduceIte] at hLow
                    cases hSwap : (rank == 4 && axInt.toNat == 2 && inShape.getD 3 0 > 1) with
                    | false =>
                      simp only [rank, axInt] at hSwap
                      simp only [hSwap, Bool.not_false, ↓reduceIte] at hLow
                      cases hLow
                      refine ⟨hParseSome, by simp, ?_, ?_⟩
                      · intro idx hidx r hr
                        match idx, hidx with
                        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
                          simp at hr; try omega
                      · intro target x y inTy env hInSh hEval hEnv0
                        unfold evalWave4ArgExtremumFp16 at hEval
                        simp only [bind, Option.bind] at hEval
                        cases hPre : (inTy.dtype != .fp16 || x.shape != inTy.shape.toList) with
                        | true => simp [hPre] at hEval
                        | false =>
                          simp only [hPre, Bool.false_eq_true, ↓reduceIte, hVal, Option.join,
                            Except.toOption, Option.bind_some, id_eq] at hEval
                          simp only [hInSh, hAxBad, hRankBad, hBatchBad, hDimBad, h3DBad,
                            hDim1, hSwap, Bool.false_and, Bool.not_false, Bool.false_eq_true,
                            ↓reduceIte] at hEval
                          have hAxLtIn : axInt.toNat < inTy.shape.size := by rw [hInSh]; exact hAxLt
                          have h10 := evalArgExtremum_10_graph (target := target) hAxLtIn hEnv0 hEval
                          simpa only [hInSh] using h10
                    | true =>
                      have hRank4 : inShape.size = 4 := by
                        have h1 := (Bool.and_eq_true _ _).mp hSwap
                        have h2 := (Bool.and_eq_true _ _).mp h1.1
                        exact beq_iff_eq.mp h2.1
                      simp only [rank, axInt] at hSwap
                      simp only [hSwap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLow
                      cases hCgt1 : decide (inShape.getD 1 0 > 1) with
                      | false =>
                        simp only [hCgt1, Bool.not_false, ↓reduceIte] at hLow
                        cases hLow
                        refine ⟨hParseSome, by simp, ?_, ?_⟩
                        · intro idx hidx r hr
                          match idx, hidx with
                          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
                            simp at hr; try omega
                        · intro target x y inTy env hInSh hEval hEnv0
                          unfold evalWave4ArgExtremumFp16 at hEval
                          simp only [bind, Option.bind] at hEval
                          cases hPre : (inTy.dtype != .fp16 || x.shape != inTy.shape.toList) with
                          | true => simp [hPre] at hEval
                          | false =>
                            simp only [hPre, Bool.false_eq_true, ↓reduceIte, hVal, Option.join,
                              Except.toOption, Option.bind_some, id_eq] at hEval
                            simp only [hInSh, hAxBad, hRankBad, hBatchBad, hDimBad, h3DBad,
                              hDim1, hViewBad, Bool.false_eq_true, ↓reduceIte] at hEval
                            simp only [hSwap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
                            have hxSh : x.shape = inTy.shape.toList := by
                              have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
                            cases hT1 : evalTranspose #[0, 2, 1, 3] x with
                            | none => rw [hT1] at hEval; cases hEval
                            | some xTr =>
                              rw [hT1] at hEval; dsimp only at hEval
                              cases hBd : evalWave4ArgExtremumBodyFp16 va.kind va.selectLast 1 (inShape.getD axInt.toNat 0) xTr
                                { shape := #[inShape.getD 0 0, inShape.getD 2 0, inShape.getD 1 0, inShape.getD 3 0], dtype := .fp16 } with
                              | none => rw [hBd] at hEval; cases hEval
                              | some resTr =>
                                rw [hBd] at hEval
                                have hCgt1' : ¬(inShape.getD 1 0 > 1) := of_decide_eq_false hCgt1
                                simp only [hCgt1', ↓reduceIte] at hEval
                                cases hEval
                                have h11 := evalArgExtremum_swap_11_graph (target := target)
                                  (inTy := inTy) (by rw [hInSh]; exact hRank4) hxSh hEnv0 hT1
                                  (by simpa only [hInSh] using hBd)
                                simpa only [hInSh] using h11
                      | true =>
                        simp only [hCgt1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLow
                        cases hLow
                        refine ⟨hParseSome, by simp, ?_, ?_⟩
                        · intro idx hidx r hr
                          match idx, hidx with
                          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
                            simp at hr; try omega
                        · intro target x y inTy env hInSh hEval hEnv0
                          unfold evalWave4ArgExtremumFp16 at hEval
                          simp only [bind, Option.bind] at hEval
                          cases hPre : (inTy.dtype != .fp16 || x.shape != inTy.shape.toList) with
                          | true => simp [hPre] at hEval
                          | false =>
                            simp only [hPre, Bool.false_eq_true, ↓reduceIte, hVal, Option.join,
                              Except.toOption, Option.bind_some, id_eq] at hEval
                            simp only [hInSh, hAxBad, hRankBad, hBatchBad, hDimBad, h3DBad,
                              hDim1, hViewBad, Bool.false_eq_true, ↓reduceIte] at hEval
                            simp only [hSwap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
                            have hxSh : x.shape = inTy.shape.toList := by
                              have h2 := (Bool.or_eq_false_iff.mp hPre).2; simpa [bne] using h2
                            cases hT1 : evalTranspose #[0, 2, 1, 3] x with
                            | none => rw [hT1] at hEval; cases hEval
                            | some xTr =>
                              rw [hT1] at hEval; dsimp only at hEval
                              cases hBd : evalWave4ArgExtremumBodyFp16 va.kind va.selectLast 1 (inShape.getD axInt.toNat 0) xTr
                                { shape := #[inShape.getD 0 0, inShape.getD 2 0, inShape.getD 1 0, inShape.getD 3 0], dtype := .fp16 } with
                              | none => rw [hBd] at hEval; cases hEval
                              | some resTr =>
                                rw [hBd] at hEval
                                have hCgt1' : inShape.getD 1 0 > 1 := of_decide_eq_true hCgt1
                                simp only [hCgt1', ↓reduceIte] at hEval
                                have h12 := evalArgExtremum_swap_12_graph (target := target)
                                  (inTy := inTy) (by rw [hInSh]; exact hRank4) hxSh hEnv0 hT1
                                  (by simpa only [hInSh] using hBd) hEval
                                simpa only [hInSh] using h12

-- ============================================================================
-- 6. Per-Op Named Soundness Witnesses (11 Ops, 1-to-1 with `verifiedOnnxOpsWave4`)
-- ============================================================================

private theorem mkWave4ReduceProof {opType : String} {rop : ReduceOp}
    (h : parseReduceOp? opType = some rop) : VerifiedOpWave4Proof opType :=
  .reduce rop h fun attrs optAxes? inShape plan hLow =>
    (wave4_reduce_sound.1 opType attrs optAxes? inShape plan hLow).2

private theorem mkWave4ArgExtremumProof {opType : String} {k : ArgExtremumKind}
    (h : parseArgExtremumOp? opType = some k) : VerifiedOpWave4Proof opType :=
  .argExtremum k h fun attrs allowViewOps inShape steps hLow =>
    (wave4_argMaxMin_sound.1 opType attrs allowViewOps inShape steps hLow).2

-- Explicit named per-op Wave 4 soundness witnesses (1-to-1 with `verifiedOnnxOpsWave4`,
-- enforced structurally by `lean-guard legacy-ratchet`).
theorem verifiedOpWave4Proof_ArgMax          : VerifiedOpWave4Proof "ArgMax"          := mkWave4ArgExtremumProof rfl
theorem verifiedOpWave4Proof_ArgMin          : VerifiedOpWave4Proof "ArgMin"          := mkWave4ArgExtremumProof rfl
theorem verifiedOpWave4Proof_LogSoftmax      : VerifiedOpWave4Proof "LogSoftmax"      :=
  .logSoftmax rfl fun attrs legacySoftmax allowViewOps inShape steps hLow =>
    (wave4_logSoftmax_sound.1 "LogSoftmax" attrs legacySoftmax allowViewOps inShape steps hLow).2
theorem verifiedOpWave4Proof_ReduceL1        : VerifiedOpWave4Proof "ReduceL1"        := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceL2        : VerifiedOpWave4Proof "ReduceL2"        := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceMax       : VerifiedOpWave4Proof "ReduceMax"       := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceMean      : VerifiedOpWave4Proof "ReduceMean"      := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceMin       : VerifiedOpWave4Proof "ReduceMin"       := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceSum       : VerifiedOpWave4Proof "ReduceSum"       := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_ReduceSumSquare : VerifiedOpWave4Proof "ReduceSumSquare" := mkWave4ReduceProof rfl
theorem verifiedOpWave4Proof_Softmax         : VerifiedOpWave4Proof "Softmax"         :=
  .softmax rfl fun attrs legacySoftmax inShape hop hLow =>
    (wave4_softmax_sound.1 "Softmax" attrs legacySoftmax inShape hop hLow).2

-- ============================================================================
-- 7. Frozen Specs 5, 6, 7, 8: Nodup, Disjointness, Completeness, Non-Vacuity
-- ============================================================================

/-- Frozen Spec 5: `verifiedOnnxOpsWave4` has no duplicate entries. -/
theorem verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup := by
  unfold S_verifiedOnnxOpsWave4_nodup
  decide

/-- Frozen Spec 6: `verifiedOnnxOpsWave4` is strictly disjoint from Waves 1, 2, and 3. -/
theorem verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint := by
  intro opType hmem
  simp only [verifiedOnnxOpsWave4, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

/-- Frozen Spec 7: Completeness, mutual family disjointness, and per-op soundness across all 11
    Wave 4 operators. -/
theorem verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete := by
  refine ⟨fun opType h => ?_, fun opType hmem => ?_⟩
  · rcases h with hR | hS | hLS | hA
    · unfold parseReduceOp? at hR
      split at hR <;> simp_all [verifiedOnnxOpsWave4]
    · unfold isVerifiedSoftmaxOp at hS
      have heq : opType = "Softmax" := beq_iff_eq.mp hS
      subst heq; decide
    · unfold isVerifiedLogSoftmaxOp at hLS
      have heq : opType = "LogSoftmax" := beq_iff_eq.mp hLS
      subst heq; decide
    · unfold parseArgExtremumOp? at hA
      split at hA <;> simp_all [verifiedOnnxOpsWave4]
  · simp only [verifiedOnnxOpsWave4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, verifiedOpWave4Proof_ArgMax⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ArgMin⟩
    · exact ⟨rfl, verifiedOpWave4Proof_LogSoftmax⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceL1⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceL2⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceMax⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceMean⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceMin⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceSum⟩
    · exact ⟨rfl, verifiedOpWave4Proof_ReduceSumSquare⟩
    · exact ⟨rfl, verifiedOpWave4Proof_Softmax⟩

private theorem evalFp16UnaryTensorWith_isSome_of_shape {fn : UInt16 → UInt16}
    {x : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hSh : x.shape = outTy.shape.toList) :
    ∃ y, evalFp16UnaryTensorWith fn x outTy = some y ∧ y.shape = outTy.shape.toList := by
  refine ⟨tensorToTensorValLogical outTy.shape.toList outD hOut
    (fun ch r col => fn (tensorValToTensorLogical outD x (hSh ▸ hOut) ch r col)), ?_, rfl⟩
  unfold evalFp16UnaryTensorWith
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hSh, ↓reduceDIte]

private theorem evalFp16BinaryTensorWith_isSome_of_valid {fn : UInt16 → UInt16 → UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType} {outD da db : TensorDims}
    (hdt : outTy.dtype = .fp16)
    (hLen : max a.shape.length b.shape.length = outTy.shape.toList.length)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hAlA : alignToLogical? a.shape outTy.shape.toList = some da)
    (hAlB : alignToLogical? b.shape outTy.shape.toList = some db)
    (hCond : shapeProd a.shape = da.c * (da.h * da.w) ∧
             shapeProd b.shape = db.c * (db.h * db.w) ∧
             outD = bcastDims da db)
    (hBv : BcastValid da outD ∧ BcastValid db outD) :
    ∃ y, evalFp16BinaryTensorWith fn a b outTy = some y ∧ y.shape = outTy.shape.toList := by
  refine ⟨tensorToTensorValLogical outTy.shape.toList outD hOut
    (fun ch r col =>
      fn ((tensorValToTensorAligned da a hCond.1).bget hBv.1 ch r col)
         ((tensorValToTensorAligned db b hCond.2.1).bget hBv.2 ch r col)), ?_, rfl⟩
  unfold evalFp16BinaryTensorWith
  have hLenF : (max a.shape.length b.shape.length != outTy.shape.toList.length) = false := by
    rw [hLen]; exact bne_self_eq_false _
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte, hLenF]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAlA, hAlB]
    rw [dite_eq_left hCond, dite_eq_left hBv]

private theorem evalFp16ReduceTensorWith_isSome_pe {redOp : ReduceOp} {axes : Array Nat}
    {x : TensorVal UInt16} {redTy : TensorType} {inD outD : TensorDims} {rc rh rw : Bool}
    (hdt : redTy.dtype = .fp16)
    (hIn : logicalToDims? x.shape = some inD)
    (hOut : logicalToDims? redTy.shape.toList = some outD)
    (hAx : parseCoreReduceAxesLogical? x.shape.length axes = some (rc, rh, rw))
    (hExp : expectedReduceLogicalShape? x.shape rc rh rw = some redTy.shape.toList)
    (hDims : outD.c = (if rc then 1 else inD.c) ∧
             outD.h = (if rh then 1 else inD.h) ∧
             outD.w = (if rw then 1 else inD.w))
    (hPe : rw = true ∨ inD.w = 1)
    (hBnd : inD.c ≤ 65535 ∧ inD.h ≤ 65535 ∧ inD.w ≤ 65535)
    (hNoEps : redOp.usesEps = false) :
    ∃ y, evalFp16ReduceTensorWith redOp axes x redTy = some y ∧ y.shape = redTy.shape.toList := by
  let count := (if rc then inD.c else 1) * (if rh then inD.h else 1) * inD.w
  refine ⟨tensorToTensorValLogical redTy.shape.toList outD hOut
    (peReduceEvalTensor inD outD rc rh (peReduceKindOf redOp count 0)
      (tensorValToTensorLogical inD x hIn)), ?_, rfl⟩
  unfold evalFp16ReduceTensorWith
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
    rw [hIn] at hIn'; cases hIn'
    rw [hOut] at hOut'; cases hOut'
    rw [hAx] at hAx'; cases hAx'
    have hRw : (rw || inD.w == 1) = true := by
      rcases hPe with rfl | hw
      · rfl
      · simp [hw]
    have hDimsF : (outD.c != (if rc then 1 else inD.c) || outD.h != (if rh then 1 else inD.h) ||
        outD.w != (if rw then 1 else inD.w)) = false := by
      simp [hDims.1, hDims.2.1, hDims.2.2]
    have hBndT : (inD.c ≤ 65535 && inD.h ≤ 65535 && inD.w ≤ 65535 && (!redOp.usesEps ||
        (f16IsFinite (0 : UInt16) && !(((0 : UInt16) &&& 0x8000) != 0 && ((0 : UInt16) &&& 0x7fff) != 0)))) = true := by
      simp [hBnd.1, hBnd.2.1, hBnd.2.2, hNoEps]
    simp only [hExp, beq_self_eq_true, ↓reduceIte, evalCoreReduceTensor?, hDimsF, Bool.false_eq_true,
      hRw, hBndT, Option.map_some, count]
  · rename_i hNone
    exact absurd hAx (hNone inD outD rc rh rw hIn hOut)

private theorem evalFp16ReduceTensorWith_isSome_neSum {x : TensorVal UInt16}
    {redTy : TensorType} {inD outD : TensorDims}
    (hdt : redTy.dtype = .fp16)
    (hIn : logicalToDims? x.shape = some inD)
    (hOut : logicalToDims? redTy.shape.toList = some outD)
    (hAx : parseCoreReduceAxesLogical? x.shape.length #[1] = some (true, false, false))
    (hExp : expectedReduceLogicalShape? x.shape true false false = some redTy.shape.toList)
    (hDims : outD.c = 1 ∧ outD.h = inD.h ∧ outD.w = inD.w)
    (hWgt1 : inD.w > 1)
    (hBnd : inD.c ≤ 65535) :
    ∃ y, evalFp16ReduceTensorWith .sum #[1] x redTy = some y ∧ y.shape = redTy.shape.toList := by
  let tx := tensorValToTensorLogical inD x hIn
  let readIn (ch y x_ : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y < inD.h ∧ x_ < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x_, hc.2.2⟩ else 0x0000
  refine ⟨tensorToTensorValLogical redTy.shape.toList outD hOut
    (fun _ r col => evalNeChannelReducePixel inD.c (.sum 0x3c00) readIn r.val col.val), ?_, rfl⟩
  unfold evalFp16ReduceTensorWith
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
    rw [hIn] at hIn'; cases hIn'
    rw [hOut] at hOut'; cases hOut'
    rw [hAx] at hAx'; cases hAx'
    have hWne1 : (inD.w == 1) = false := by
      cases h : (inD.w == 1) with | false => rfl | true => have := beq_iff_eq.mp h; omega
    have hDimsF : (outD.c != 1 || outD.h != inD.h || outD.w != inD.w) = false := by
      simp [hDims.1, hDims.2.1, hDims.2.2]
    simp only [hExp, beq_self_eq_true, ↓reduceIte, evalCoreReduceTensor?, hDimsF, Bool.false_eq_true,
      hWne1, Bool.false_or, Bool.not_false, hWgt1, decide_true, Bool.and_self,
      ReduceOp.isNeChannelSupported, hBnd, Option.map_some, tx, readIn]
  · rename_i hNone
    exact absurd hAx (hNone inD outD true false false hIn hOut)

private theorem evalFp16ReduceTensorWith_isSome_neMax {x : TensorVal UInt16}
    {redTy : TensorType} {inD outD : TensorDims}
    (hdt : redTy.dtype = .fp16)
    (hIn : logicalToDims? x.shape = some inD)
    (hOut : logicalToDims? redTy.shape.toList = some outD)
    (hAx : parseCoreReduceAxesLogical? x.shape.length #[1] = some (true, false, false))
    (hExp : expectedReduceLogicalShape? x.shape true false false = some redTy.shape.toList)
    (hDims : outD.c = 1 ∧ outD.h = inD.h ∧ outD.w = inD.w)
    (hWgt1 : inD.w > 1)
    (hBnd : inD.c ≤ 65535) :
    ∃ y, evalFp16ReduceTensorWith .max #[1] x redTy = some y ∧ y.shape = redTy.shape.toList := by
  let tx := tensorValToTensorLogical inD x hIn
  let readIn (ch y x_ : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y < inD.h ∧ x_ < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x_, hc.2.2⟩ else 0x0000
  refine ⟨tensorToTensorValLogical redTy.shape.toList outD hOut
    (fun _ r col => evalNeChannelReducePixel inD.c .max readIn r.val col.val), ?_, rfl⟩
  unfold evalFp16ReduceTensorWith
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
    rw [hIn] at hIn'; cases hIn'
    rw [hOut] at hOut'; cases hOut'
    rw [hAx] at hAx'; cases hAx'
    have hWne1 : (inD.w == 1) = false := by
      cases h : (inD.w == 1) with | false => rfl | true => have := beq_iff_eq.mp h; omega
    have hDimsF : (outD.c != 1 || outD.h != inD.h || outD.w != inD.w) = false := by
      simp [hDims.1, hDims.2.1, hDims.2.2]
    simp only [hExp, beq_self_eq_true, ↓reduceIte, evalCoreReduceTensor?, hDimsF, Bool.false_eq_true,
      hWne1, Bool.false_or, Bool.not_false, hWgt1, decide_true, Bool.and_self,
      ReduceOp.isNeChannelSupported, hBnd, Option.map_some, tx, readIn]
  · rename_i hNone
    exact absurd hAx (hNone inD outD true false false hIn hOut)

private theorem evalFp16ReduceTensorWith_isSome_neMin {x : TensorVal UInt16}
    {redTy : TensorType} {inD outD : TensorDims}
    (hdt : redTy.dtype = .fp16)
    (hIn : logicalToDims? x.shape = some inD)
    (hOut : logicalToDims? redTy.shape.toList = some outD)
    (hAx : parseCoreReduceAxesLogical? x.shape.length #[1] = some (true, false, false))
    (hExp : expectedReduceLogicalShape? x.shape true false false = some redTy.shape.toList)
    (hDims : outD.c = 1 ∧ outD.h = inD.h ∧ outD.w = inD.w)
    (hWgt1 : inD.w > 1)
    (hBnd : inD.c ≤ 65535) :
    ∃ y, evalFp16ReduceTensorWith .min #[1] x redTy = some y ∧ y.shape = redTy.shape.toList := by
  let tx := tensorValToTensorLogical inD x hIn
  let readIn (ch y x_ : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y < inD.h ∧ x_ < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x_, hc.2.2⟩ else 0x0000
  refine ⟨tensorToTensorValLogical redTy.shape.toList outD hOut
    (fun _ r col => evalNeChannelReducePixel inD.c .min readIn r.val col.val), ?_, rfl⟩
  unfold evalFp16ReduceTensorWith
  simp only [hdt, dtype_fp16_bne_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
    rw [hIn] at hIn'; cases hIn'
    rw [hOut] at hOut'; cases hOut'
    rw [hAx] at hAx'; cases hAx'
    have hWne1 : (inD.w == 1) = false := by
      cases h : (inD.w == 1) with | false => rfl | true => have := beq_iff_eq.mp h; omega
    have hDimsF : (outD.c != 1 || outD.h != inD.h || outD.w != inD.w) = false := by
      simp [hDims.1, hDims.2.1, hDims.2.2]
    simp only [hExp, beq_self_eq_true, ↓reduceIte, evalCoreReduceTensor?, hDimsF, Bool.false_eq_true,
      hWne1, Bool.false_or, Bool.not_false, hWgt1, decide_true, Bool.and_self,
      ReduceOp.isNeChannelSupported, hBnd, Option.map_some, tx, readIn]
  · rename_i hNone
    exact absurd hAx (hNone inD outD true false false hIn hOut)

private theorem nonvacuous_reduce_isSome (opType : String) (rop : ReduceOp)
    (hp : parseReduceOp? opType = some rop) (hNoEps : rop.usesEps = false) :
    (evalWave4ReduceFp16 opType #[{ name := "axes", attrType := 7, ints := #[3] }] none
      (nonvacuousW2Val 0x3c00 0x4000) nonvacuousFp16TensorTy).isSome = true := by
  unfold evalWave4ReduceFp16
  rw [hp]
  have hKd : (attrIntWave4 #[{ name := "axes", attrType := 7, ints := #[3] }] "keepdims" 1 != 1) = false := rfl
  have hAttr : attrIntsWave4? #[{ name := "axes", attrType := 7, ints := #[3] }] "axes" = some #[3] := rfl
  have hArr : (nonvacuousW2Val 0x3c00 0x4000).shape.toArray = #[1, 1, 1, 2] := rfl
  have hSize : (#[1, 1, 1, 2] : Array Nat).size = 4 := rfl
  have hEmpty : (#[3] : Array Int).isEmpty = false := rfl
  have hToList : (#[3] : Array Int).toList = [3] := rfl
  have hNorm : normalizeReduceAxesAux 4 [3] #[] #[1, 1, 1, 2] = .ok (#[3], #[1, 1, 1, 1]) := by
    simp [normalizeReduceAxesAux]
  have hOutEq : (nonvacuousFp16TensorTy.shape != #[1, 1, 1, 1]) = false := rfl
  simp only [hKd, hAttr, hArr, hSize, hEmpty, Bool.false_and, hToList, hNorm, hOutEq,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨y, hy, _⟩ := evalFp16ReduceTensorWith_isSome_pe
    (redOp := rop) (axes := #[3]) (x := nonvacuousW2Val 0x3c00 0x4000)
    (redTy := nonvacuousFp16TensorTy)
    (inD := { c := 1, h := 1, w := 2 }) (outD := { c := 1, h := 1, w := 1 })
    (rc := false) (rh := false) (rw := true)
    rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨by decide, by decide, by decide⟩ hNoEps
  rw [hy]
  rfl

private theorem nonvacuous_evalTranspose_4D222 :
    ∃ xTr, evalTranspose #[0, 2, 1, 3] nonvacuous4D222Val = some xTr ∧ xTr.shape = [1, 2, 2, 2] := by
  have hSome : (evalTranspose #[0, 2, 1, 3] nonvacuous4D222Val).isSome = true := by
    unfold evalTranspose
    simp [nonvacuous4D222Val, isValidPerm, listNodupB, shapeProd]
  obtain ⟨xTr, hxTr⟩ := Option.isSome_iff_exists.mp hSome
  exact ⟨xTr, hxTr, by rw [evalTranspose_shape hxTr]; rfl⟩

private theorem nonvacuous_argMax_4D222_isSome :
    (evalWave4ArgExtremumFp16 "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] true
      nonvacuous4D222Val nonvacuous4D222Ty).isSome = true := by
  have hVal : validateArgExtremumAttrs? "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] =
      .ok (some { kind := .argMax, axisRaw := 2, selectLast := false }) := rfl
  unfold evalWave4ArgExtremumFp16
  have hPre0 : (nonvacuous4D222Ty.dtype != .fp16 || nonvacuous4D222Val.shape != nonvacuous4D222Ty.shape.toList) = false := rfl
  simp only [hPre0, Bool.false_eq_true, ↓reduceIte, hVal, Except.toOption, Option.join, id_eq,
    bind, Option.bind]
  have hCheck1 : (decide ((if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2) < 0) ||
      decide ((if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2) ≥ ↑nonvacuous4D222Ty.shape.size)) = false := rfl
  have hCheck2 : (nonvacuous4D222Ty.shape.size != 4 && nonvacuous4D222Ty.shape.size != 3 &&
      nonvacuous4D222Ty.shape.size != 2) = false := rfl
  have hCheck3 : ((nonvacuous4D222Ty.shape.size == 4 || nonvacuous4D222Ty.shape.size == 2) &&
      nonvacuous4D222Ty.shape.getD 0 0 != 1) = false := rfl
  have hCheck4 : (nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 == 0 ||
      decide (nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 > 2048)) = false := rfl
  have hCheck5 : (nonvacuous4D222Ty.shape.size == 3 &&
      (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat != 2 &&
      decide (nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 > 1)) = false := rfl
  have hCheck6 : (nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 == 1) = false := rfl
  have hCheck7 : ((nonvacuous4D222Ty.shape.size == 4 &&
      (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat == 2 &&
      decide (nonvacuous4D222Ty.shape.getD 3 0 > 1)) && !true) = false := rfl
  have hCheck8 : (!(nonvacuous4D222Ty.shape.size == 4 &&
      (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat == 2 &&
      decide (nonvacuous4D222Ty.shape.getD 3 0 > 1))) = false := rfl
  simp only [hCheck1, hCheck2, hCheck3, hCheck4, hCheck5, hCheck6, hCheck7, hCheck8,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨xTr, hxTr, hxTrSh⟩ := nonvacuous_evalTranspose_4D222
  rw [hxTr]
  dsimp only
  have hSwTy : ({ shape := #[nonvacuous4D222Ty.shape.getD 0 0, nonvacuous4D222Ty.shape.getD 2 0,
      nonvacuous4D222Ty.shape.getD 1 0, nonvacuous4D222Ty.shape.getD 3 0], dtype := .fp16 } : TensorType) =
      { shape := #[1, 2, 2, 2], dtype := .fp16 } := rfl
  have hDim2 : nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 = 2 := rfl
  have hCgt1 : nonvacuous4D222Ty.shape.getD 1 0 > 1 := by decide
  rw [hSwTy, hDim2]
  unfold evalWave4ArgExtremumBodyFp16
  have hPre : (DType.fp16 != DType.fp16 || xTr.shape != [1, 2, 2, 2]) = false := by
    rw [hxTrSh]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨ext, hExt, hExtSh⟩ := evalFp16ReduceTensorWith_isSome_neMax
    (x := xTr) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
    (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
    rfl (by rw [hxTrSh]; rfl) rfl (by rw [hxTrSh]; rfl) (by rw [hxTrSh]; rfl)
    ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
  obtain ⟨diff, hDiff, hDiffSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
    (fn := peF16Binary .sub) (a := xTr) (b := ext)
    (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) (da := { c := 2, h := 2, w := 2 }) (db := { c := 1, h := 2, w := 2 })
    rfl (by rw [hxTrSh, hExtSh]; rfl) rfl (by rw [hxTrSh]; rfl) (by rw [hExtSh]; rfl)
    ⟨by rw [hxTrSh]; rfl, by rw [hExtSh]; rfl, rfl⟩
    ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
     ⟨by decide, by decide, by decide, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
  obtain ⟨sgn, hSgn, hSgnSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
    (fn := NeActOpDesc.eval .sign) (x := diff) (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) rfl rfl hDiffSh
  obtain ⟨neq, hNeq, hNeqSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
    (fn := peF16Unary .abs) (x := sgn) (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) rfl rfl hSgnSh
  obtain ⟨mask, hMask, hMaskSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
    (fn := evalWave3OneMinusScalarFp16) (x := neq) (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) rfl rfl hNeqSh
  obtain ⟨sel, hSel, hSelSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
    (fn := peF16Binary .mul) (a := mask) (b := evalWave4ArgIndexRamp 4 1 2)
    (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) (da := { c := 2, h := 2, w := 2 }) (db := { c := 2, h := 1, w := 1 })
    rfl (by rw [hMaskSh]; rfl) rfl (by rw [hMaskSh]; rfl) rfl
    ⟨by rw [hMaskSh]; rfl, rfl, rfl⟩
    ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
     ⟨by decide, by decide, by decide, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩⟩
  obtain ⟨pen, hPen, hPenSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
    (fn := evalDagUnaryOp (.peChain none none (some (natToF16Exact 2)))) (x := neq)
    (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) rfl rfl hNeqSh
  obtain ⟨cand, hCand, hCandSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
    (fn := peF16Binary .add) (a := sel) (b := pen)
    (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
    (outD := { c := 2, h := 2, w := 2 }) (da := { c := 2, h := 2, w := 2 }) (db := { c := 2, h := 2, w := 2 })
    rfl (by rw [hSelSh, hPenSh]; rfl) rfl (by rw [hSelSh]; rfl) (by rw [hPenSh]; rfl)
    ⟨by rw [hSelSh]; rfl, by rw [hPenSh]; rfl, rfl⟩
    ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
     ⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩⟩
  obtain ⟨resTr, hResTr, hResTrSh⟩ := evalFp16ReduceTensorWith_isSome_neMin
    (x := cand) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
    (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
    rfl (by rw [hCandSh]; rfl) rfl (by rw [hCandSh]; rfl) (by rw [hCandSh]; rfl)
    ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
  have hRedTy : ({ shape := (#[1, 2, 2, 2] : Array Nat).set! 1 1, dtype := .fp16 } : TensorType) =
      { shape := #[1, 1, 2, 2], dtype := .fp16 } := by simp
  have hKindEq : (ArgExtremumKind.argMax == ArgExtremumKind.argMax) = true := rfl
  have hSz4 : (#[1, 2, 2, 2] : Array Nat).size = 4 := rfl
  have hIdxPos : (!(evalWave4ArgIndexRamp 4 1 2).shape.all (· > 0)) = false := rfl
  simp only [hKindEq, hSz4, hRedTy, hExt, hDiff, hSgn, hNeq, hMask, hIdxPos, Bool.false_eq_true, ↓reduceIte,
    hSel, hPen, hCand, hResTr, hCgt1]
  unfold evalTranspose
  simp [hResTrSh, isValidPerm, listNodupB]
  decide

/-- Frozen Spec 8: Tensor-level non-vacuity across ALL 11 Wave 4 ops. -/
theorem wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous := by
  refine ⟨
    nonvacuous_reduce_isSome "ReduceL1" .l1 rfl rfl,
    nonvacuous_reduce_isSome "ReduceL2" .l2 rfl rfl,
    nonvacuous_reduce_isSome "ReduceMax" .max rfl rfl,
    nonvacuous_reduce_isSome "ReduceMean" .mean rfl rfl,
    nonvacuous_reduce_isSome "ReduceMin" .min rfl rfl,
    nonvacuous_reduce_isSome "ReduceSum" .sum rfl rfl,
    nonvacuous_reduce_isSome "ReduceSumSquare" .sumSquare rfl rfl,
    rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    nonvacuous_argMax_4D222_isSome, ?_, ?_⟩
  · -- CoreIR single-step ReduceMean graph non-vacuity via soundness
    have hMean := nonvacuous_reduce_isSome "ReduceMean" .mean rfl rfl
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hMean
    have hLow : lowerVerifiedReduceOp? "ReduceMean" #[{ name := "axes", attrType := 7, ints := #[3] }] none #[1, 1, 1, 2] =
        .ok (some (.reduce (.reduce .mean #[3] true 0) nonvacuousFp16TensorTy)) := by
      simp [lowerVerifiedReduceOp?, parseReduceOp?, attrIntWave4, attrIntsWave4?, attrWave2?,
        normalizeReduceAxesAux, nonvacuousFp16TensorTy]; rfl
    have hGraph := ((wave4_reduce_sound.1 "ReduceMean" #[{ name := "axes", attrType := 7, ints := #[3] }] none #[1, 1, 1, 2]
      (.reduce (.reduce .mean #[3] true 0) nonvacuousFp16TensorTy) hLow).2 .h17 (nonvacuousW2Val 0x3c00 0x4000) y
      nonvacuousW2Ty (Env.set Env.empty 0 (nonvacuousW2Val 0x3c00 0x4000)) rfl rfl hy rfl).2
    simp [hGraph]
  · -- ArgMax 4D H-axis W>1 12-step graph: follows directly from soundness + concrete eval
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp nonvacuous_argMax_4D222_isSome
    cases hLow : lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] true #[1, 2, 2, 2] with
    | error e =>
      have : (lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] true #[1, 2, 2, 2]).isOk = true := rfl
      rw [hLow] at this; cases this
    | ok optSteps =>
      cases optSteps with
      | none =>
        have : (match lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] true #[1, 2, 2, 2] with
                | .ok (some _) => true | _ => false) = true := rfl
        rw [hLow] at this; cases this
      | some steps =>
        have hGraph := (wave4_argMaxMin_sound.1 "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] true #[1, 2, 2, 2] steps hLow).2.2.2
          .h17 nonvacuous4D222Val y nonvacuous4D222Ty (Env.set Env.empty 0 nonvacuous4D222Val) rfl hy rfl
        simp [hGraph]
  · intro hReady
    obtain ⟨log2Act, hLog2⟩ := Option.isSome_iff_exists.mp hReady.1
    obtain ⟨expAct, hExp⟩ := Option.isSome_iff_exists.mp hReady.2.1
    obtain ⟨invAct, hInv⟩ := Option.isSome_iff_exists.mp hReady.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Softmax 5-step PE invSum on [1, 1, 1, 2], axis=3
      unfold evalWave4SoftmaxFp16 evalWave4SoftmaxCoreFp16
      have hIs : isVerifiedSoftmaxOp "Softmax" = true := rfl
      have hAx : resolveSoftmaxRedAxesWave4 nonvacuousW2Ty.shape.size
          (attrIntWave4 #[{ name := "axis", attrType := 2, i := 3 }] "axis" (-1)) false = .ok #[3] := rfl
      have hPre : (nonvacuousW2Ty.dtype != .fp16 || (nonvacuousW2Val 0x3c00 0x4000).shape != nonvacuousW2Ty.shape.toList) = false := rfl
      have hRed : softmaxRedShapeWave4 nonvacuousW2Ty.shape #[3] = #[1, 1, 1, 1] := by simp [softmaxRedShapeWave4, nonvacuousW2Ty]
      have hChan : (nonvacuousW2Ty.shape.size == 4 && #[3] == #[1] && nonvacuousW2Ty.shape.getD 3 0 > 1) = false := rfl
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAx, hPre, hRed, hChan,
        bind, Option.bind, hExp]
      obtain ⟨m, hM, hMSh⟩ := evalFp16ReduceTensorWith_isSome_pe
        (redOp := .max) (axes := #[3]) (x := nonvacuousW2Val 0x3c00 0x4000)
        (redTy := { shape := #[1, 1, 1, 1], dtype := .fp16 })
        (inD := { c := 1, h := 1, w := 2 }) (outD := { c := 1, h := 1, w := 1 })
        (rc := false) (rh := false) (rw := true)
        rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨by decide, by decide, by decide⟩ rfl
      obtain ⟨shf, hShf, hShfSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := nonvacuousW2Val 0x3c00 0x4000) (b := m)
        (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 })
        (da := { c := 1, h := 1, w := 2 }) (db := { c := 1, h := 1, w := 1 })
        rfl (by simp [nonvacuousW2Val, hMSh, nonvacuousW2Ty]) rfl rfl
        (by rw [hMSh]; rfl) ⟨rfl, by rw [hMSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
      obtain ⟨ex, hEx, hExSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape (fn := expAct.eval)
        (x := shf) (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 }) rfl rfl hShfSh
      obtain ⟨invS, hInvS, hInvSSh⟩ := evalFp16ReduceTensorWith_isSome_pe
        (redOp := .invSum) (axes := #[3]) (x := ex)
        (redTy := { shape := #[1, 1, 1, 1], dtype := .fp16 })
        (inD := { c := 1, h := 1, w := 2 }) (outD := { c := 1, h := 1, w := 1 })
        (rc := false) (rh := false) (rw := true)
        rfl (by rw [hExSh]; rfl) rfl (by rw [hExSh]; rfl) (by rw [hExSh]; rfl)
        ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨by decide, by decide, by decide⟩ rfl
      obtain ⟨outV, hOutV, _⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .mul) (a := ex) (b := invS)
        (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 })
        (da := { c := 1, h := 1, w := 2 }) (db := { c := 1, h := 1, w := 1 })
        rfl (by simp [hExSh, hInvSSh, nonvacuousW2Ty]) rfl (by rw [hExSh]; rfl)
        (by rw [hInvSSh]; rfl) ⟨by rw [hExSh]; rfl, by rw [hInvSSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
      simp [hM, hShf, hEx, hInvS, hOutV]
    · -- Softmax 6-step NE channel-sum + LUT inverse on [1, 2, 2, 2], axis=1
      unfold evalWave4SoftmaxFp16 evalWave4SoftmaxCoreFp16
      have hIs : isVerifiedSoftmaxOp "Softmax" = true := rfl
      have hAx : resolveSoftmaxRedAxesWave4 nonvacuous4D222Ty.shape.size
          (attrIntWave4 #[{ name := "axis", attrType := 2, i := 1 }] "axis" (-1)) false = .ok #[1] := rfl
      have hPre : (nonvacuous4D222Ty.dtype != .fp16 || nonvacuous4D222Val.shape != nonvacuous4D222Ty.shape.toList) = false := rfl
      have hRed : softmaxRedShapeWave4 nonvacuous4D222Ty.shape #[1] = #[1, 1, 2, 2] := by simp [softmaxRedShapeWave4, nonvacuous4D222Ty]
      have hChan : (nonvacuous4D222Ty.shape.size == 4 && #[1] == #[1] && nonvacuous4D222Ty.shape.getD 3 0 > 1) = true := rfl
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAx, hPre, hRed, hChan,
        bind, Option.bind, hExp, hInv]
      obtain ⟨m, hM, hMSh⟩ := evalFp16ReduceTensorWith_isSome_neMax
        (x := nonvacuous4D222Val) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
        rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
      obtain ⟨shf, hShf, hShfSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := nonvacuous4D222Val) (b := m)
        (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 })
        (da := { c := 2, h := 2, w := 2 }) (db := { c := 1, h := 2, w := 2 })
        rfl (by simp [nonvacuous4D222Val, hMSh, nonvacuous4D222Ty]) rfl rfl
        (by rw [hMSh]; rfl) ⟨rfl, by rw [hMSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
      obtain ⟨ex, hEx, hExSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape (fn := expAct.eval)
        (x := shf) (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 }) rfl rfl hShfSh
      obtain ⟨s, hS, hSSh⟩ := evalFp16ReduceTensorWith_isSome_neSum
        (x := ex) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
        rfl (by rw [hExSh]; rfl) rfl (by rw [hExSh]; rfl) (by rw [hExSh]; rfl)
        ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
      obtain ⟨invS, hInvS, hInvSSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape (fn := invAct.eval)
        (x := s) (outTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (outD := { c := 1, h := 2, w := 2 }) rfl rfl hSSh
      obtain ⟨outV, hOutV, _⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .mul) (a := ex) (b := invS)
        (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 })
        (da := { c := 2, h := 2, w := 2 }) (db := { c := 1, h := 2, w := 2 })
        rfl (by simp [hExSh, hInvSSh, nonvacuous4D222Ty]) rfl (by rw [hExSh]; rfl)
        (by rw [hInvSSh]; rfl) ⟨by rw [hExSh]; rfl, by rw [hInvSSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
      simp [hM, hShf, hEx, hS, hInvS, hOutV]
    · -- LogSoftmax 6-step direct on [1, 1, 1, 2], axis=3
      unfold evalWave4LogSoftmaxFp16 evalWave4LogSoftmaxBodyFp16
      have hIs : isVerifiedLogSoftmaxOp "LogSoftmax" = true := rfl
      have hPre : (nonvacuousW2Ty.dtype != .fp16 || (nonvacuousW2Val 0x3c00 0x4000).shape != nonvacuousW2Ty.shape.toList) = false := rfl
      have hAxVal : attrIntWave4 #[{ name := "axis", attrType := 2, i := 3 }] "axis" (-1) = 3 := rfl
      have hAxBad : (decide ((if (3 : Int) < 0 then (3 : Int) + ↑nonvacuousW2Ty.shape.size else 3) < 0) ||
          decide ((if (3 : Int) < 0 then (3 : Int) + ↑nonvacuousW2Ty.shape.size else 3) ≥ ↑nonvacuousW2Ty.shape.size)) = false := rfl
      have hSz1 : (!false && nonvacuousW2Ty.shape.getD (if (3 : Int) < 0 then (3 : Int) + ↑nonvacuousW2Ty.shape.size else 3).toNat 0 == 1) = false := rfl
      have hRedAx : resolveSoftmaxRedAxesWave4 nonvacuousW2Ty.shape.size 3 false = .ok #[3] := rfl
      have hSwap : (nonvacuousW2Ty.shape.size == 4 && #[3] == #[2] && nonvacuousW2Ty.shape.getD 3 0 > 1) = false := rfl
      have hRed : softmaxRedShapeWave4 nonvacuousW2Ty.shape #[3] = #[1, 1, 1, 1] := by simp [softmaxRedShapeWave4, nonvacuousW2Ty]
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPre, hAxVal, hAxBad, hSz1,
        hRedAx, hSwap, Bool.false_and, hRed, bind, Option.bind, hExp, hLog2]
      obtain ⟨m, hM, hMSh⟩ := evalFp16ReduceTensorWith_isSome_pe
        (redOp := .max) (axes := #[3]) (x := nonvacuousW2Val 0x3c00 0x4000)
        (redTy := { shape := #[1, 1, 1, 1], dtype := .fp16 })
        (inD := { c := 1, h := 1, w := 2 }) (outD := { c := 1, h := 1, w := 1 })
        (rc := false) (rh := false) (rw := true)
        rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨by decide, by decide, by decide⟩ rfl
      obtain ⟨shf, hShf, hShfSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := nonvacuousW2Val 0x3c00 0x4000) (b := m)
        (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 })
        (da := { c := 1, h := 1, w := 2 }) (db := { c := 1, h := 1, w := 1 })
        rfl (by simp [nonvacuousW2Val, hMSh, nonvacuousW2Ty]) rfl rfl
        (by rw [hMSh]; rfl) ⟨rfl, by rw [hMSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
      obtain ⟨ex, hEx, hExSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape (fn := expAct.eval)
        (x := shf) (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 }) rfl rfl hShfSh
      obtain ⟨s, hS, hSSh⟩ := evalFp16ReduceTensorWith_isSome_pe
        (redOp := .sum) (axes := #[3]) (x := ex)
        (redTy := { shape := #[1, 1, 1, 1], dtype := .fp16 })
        (inD := { c := 1, h := 1, w := 2 }) (outD := { c := 1, h := 1, w := 1 })
        (rc := false) (rh := false) (rw := true)
        rfl (by rw [hExSh]; rfl) rfl (by rw [hExSh]; rfl) (by rw [hExSh]; rfl)
        ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨by decide, by decide, by decide⟩ rfl
      obtain ⟨ls, hLs, hLsSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
        (fn := evalWave4LogScalarFp16 log2Act) (x := s)
        (outTy := { shape := #[1, 1, 1, 1], dtype := .fp16 })
        (outD := { c := 1, h := 1, w := 1 }) rfl rfl hSSh
      obtain ⟨outV, hOutV, _⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := shf) (b := ls)
        (outTy := nonvacuousW2Ty) (outD := { c := 1, h := 1, w := 2 })
        (da := { c := 1, h := 1, w := 2 }) (db := { c := 1, h := 1, w := 1 })
        rfl (by simp [hShfSh, hLsSh, nonvacuousW2Ty]) rfl (by rw [hShfSh]; rfl)
        (by rw [hLsSh]; rfl) ⟨by rw [hShfSh]; rfl, by rw [hLsSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
      simp [hM, hShf, hEx, hS, hLs, hOutV]
    · -- LogSoftmax 8-step transpose-wrapped on [1, 2, 2, 2], axis=2
      unfold evalWave4LogSoftmaxFp16 evalWave4LogSoftmaxBodyFp16
      have hIs : isVerifiedLogSoftmaxOp "LogSoftmax" = true := rfl
      have hPre : (nonvacuous4D222Ty.dtype != .fp16 || nonvacuous4D222Val.shape != nonvacuous4D222Ty.shape.toList) = false := rfl
      have hAxVal : attrIntWave4 #[{ name := "axis", attrType := 2, i := 2 }] "axis" (-1) = 2 := rfl
      have hAxBad : (decide ((if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2) < 0) ||
          decide ((if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2) ≥ ↑nonvacuous4D222Ty.shape.size)) = false := rfl
      have hSz1 : (!false && nonvacuous4D222Ty.shape.getD (if (2 : Int) < 0 then (2 : Int) + ↑nonvacuous4D222Ty.shape.size else 2).toNat 0 == 1) = false := rfl
      have hRedAx : resolveSoftmaxRedAxesWave4 nonvacuous4D222Ty.shape.size 2 false = .ok #[2] := rfl
      have hSwap : (nonvacuous4D222Ty.shape.size == 4 && #[2] == #[2] && nonvacuous4D222Ty.shape.getD 3 0 > 1) = true := rfl
      have hSwArr : #[nonvacuous4D222Ty.shape.getD 0 0, nonvacuous4D222Ty.shape.getD 2 0,
          nonvacuous4D222Ty.shape.getD 1 0, nonvacuous4D222Ty.shape.getD 3 0] = #[1, 2, 2, 2] := rfl
      have hSwTy : ({ shape := #[1, 2, 2, 2], dtype := .fp16 } : TensorType) = nonvacuous4D222Ty := rfl
      have hRed : softmaxRedShapeWave4 #[1, 2, 2, 2] #[1] = #[1, 1, 2, 2] := by simp [softmaxRedShapeWave4]
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPre, hAxVal, hAxBad, hSz1,
        hRedAx, hSwap, Bool.true_and, hSwArr, hSwTy, hRed, bind, Option.bind, hExp, hLog2]
      obtain ⟨xTr, hT1, hXTrSh⟩ := nonvacuous_evalTranspose_4D222
      have hSwList : [nonvacuous4D222Ty.shape.getD 0 0, nonvacuous4D222Ty.shape.getD 2 0,
          nonvacuous4D222Ty.shape.getD 1 0, nonvacuous4D222Ty.shape.getD 3 0] = [1, 2, 2, 2] := rfl
      obtain ⟨m, hM, hMSh⟩ := evalFp16ReduceTensorWith_isSome_neMax
        (x := xTr) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
        rfl (by rw [hXTrSh]; rfl) rfl (by rw [hXTrSh]; rfl) (by rw [hXTrSh]; rfl)
        ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
      obtain ⟨shf, hShf, hShfSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := xTr) (b := m)
        (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 })
        (da := { c := 2, h := 2, w := 2 }) (db := { c := 1, h := 2, w := 2 })
        rfl (by simp [hXTrSh, hMSh, nonvacuous4D222Ty]) rfl (by rw [hXTrSh]; rfl)
        (by rw [hMSh]; rfl) ⟨by rw [hXTrSh]; rfl, by rw [hMSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
      obtain ⟨ex, hEx, hExSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape (fn := expAct.eval)
        (x := shf) (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 }) rfl rfl hShfSh
      obtain ⟨s, hS, hSSh⟩ := evalFp16ReduceTensorWith_isSome_neSum
        (x := ex) (redTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (inD := { c := 2, h := 2, w := 2 }) (outD := { c := 1, h := 2, w := 2 })
        rfl (by rw [hExSh]; rfl) rfl (by rw [hExSh]; rfl) (by rw [hExSh]; rfl)
        ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
      obtain ⟨ls, hLs, hLsSh⟩ := evalFp16UnaryTensorWith_isSome_of_shape
        (fn := evalWave4LogScalarFp16 log2Act) (x := s)
        (outTy := { shape := #[1, 1, 2, 2], dtype := .fp16 })
        (outD := { c := 1, h := 2, w := 2 }) rfl rfl hSSh
      obtain ⟨yTr, hYTr, hYTrSh⟩ := evalFp16BinaryTensorWith_isSome_of_valid
        (fn := peF16Binary .sub) (a := shf) (b := ls)
        (outTy := nonvacuous4D222Ty) (outD := { c := 2, h := 2, w := 2 })
        (da := { c := 2, h := 2, w := 2 }) (db := { c := 1, h := 2, w := 2 })
        rfl (by simp [hShfSh, hLsSh, nonvacuous4D222Ty]) rfl (by rw [hShfSh]; rfl)
        (by rw [hLsSh]; rfl) ⟨by rw [hShfSh]; rfl, by rw [hLsSh]; rfl, rfl⟩
        ⟨⟨by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
         ⟨by decide, by decide, by decide, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
      simp only [hT1, hSwList, hXTrSh, dtype_fp16_bne_self, bne_self_eq_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, hM, hShf, hEx, hS, hLs, hYTr]
      unfold evalTranspose
      simp [hYTrSh, nonvacuous4D222Ty, isValidPerm, listNodupB]
      decide

-- ============================================================================
-- 9. Frozen Spec 9: Independent `natToF16Exact` Exactness & Order (`0..2048`)
-- ============================================================================

private theorem w4_u16_toNat_lt_65536 (u : UInt16) : u.toNat < 65536 := u.toBitVec.isLt

private theorem w4_u16_shr15_toNat (u : UInt16) : (u >>> 15).toNat = u.toNat / 32768 := by
  rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem w4_u16_shr15_eq_one_iff (u : UInt16) :
    (u >>> 15 == 1) = decide (32768 ≤ u.toNat) := by
  have hlt := w4_u16_toNat_lt_65536 u
  have hdiv := w4_u16_shr15_toNat u
  have h1Nat : (1 : UInt16).toNat = 1 := rfl
  by_cases h : 32768 ≤ u.toNat
  · have hEq : u >>> 15 = 1 := u16_eq_of_toNat (by omega)
    rw [beq_iff_eq.mpr hEq, decide_eq_true h]
  · have hNe : u >>> 15 ≠ 1 := fun heq => by have := congrArg UInt16.toNat heq; omega
    rw [beq_false_of_ne hNe, decide_eq_false h]

private theorem w4_u16_and_8000_bne_iff (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  have h := u16_and_8000_toNat u
  have h0Nat : (0 : UInt16).toNat = 0 := rfl
  by_cases hs : 32768 ≤ u.toNat
  · have hNotLt : ¬ u.toNat < 32768 := by omega
    simp only [hNotLt, ↓reduceIte] at h
    have hNe : (u &&& 0x8000) ≠ 0 := fun heq => by have := congrArg UInt16.toNat heq; omega
    rw [bne, beq_false_of_ne hNe, decide_eq_true hs]; rfl
  · have hLt : u.toNat < 32768 := by omega
    simp only [hLt, ↓reduceIte] at h
    have hEq : (u &&& 0x8000) = 0 := u16_eq_of_toNat h
    rw [bne, beq_iff_eq.mpr hEq, decide_eq_false hs]; rfl

private theorem w4_f16IsFinite_iff_mod (u : UInt16) :
    f16IsFinite u = true ↔ u.toNat % 32768 < 31744 := by
  unfold f16IsFinite
  rw [bne, u16_and_7c00_eq_iff]
  by_cases h : 31744 ≤ u.toNat % 32768
  · rw [decide_eq_true h]; simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega
  · rw [decide_eq_false h]; simp only [Bool.not_false, true_iff]; omega

private theorem w4_f16IsZero_iff_mod (u : UInt16) :
    f16IsZero u = true ↔ u.toNat % 32768 = 0 := by
  unfold f16IsZero
  rw [beq_iff_eq]
  constructor
  · intro h; have := congrArg UInt16.toNat h; rwa [u16_and_7fff_toNat] at this
  · intro h; apply u16_eq_of_toNat; rw [u16_and_7fff_toNat]; exact h

private theorem w4_f16IsZero_false_iff_mod (u : UInt16) :
    f16IsZero u = false ↔ 0 < u.toNat % 32768 := by
  rw [Bool.eq_false_iff, ne_eq, w4_f16IsZero_iff_mod]; omega

private theorem w4_cmp_int_lt {a b : Int} (h : a < b) : compare a b = .lt := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .lt
  simp [h]

private theorem w4_cmp_int_eq {a b : Int} (h : a = b) : compare a b = .eq := by
  subst h
  change (if a < a then Ordering.lt else if a = a then Ordering.eq else Ordering.gt) = .eq
  simp

private theorem w4_cmp_int_gt {a b : Int} (h : b < a) : compare a b = .gt := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .gt
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [h1, h2]

private theorem w4_cmp_u16_lt {a b : UInt16} (h : a.toNat < b.toNat) : compare a b = .lt := by
  have hlt : a < b := UInt16.lt_iff_toNat_lt.mpr h
  change compareOfLessAndEq a b = .lt
  unfold compareOfLessAndEq; simp [hlt]

private theorem w4_cmp_u16_eq {a b : UInt16} (h : a = b) : compare a b = .eq := by
  subst h
  have hnl : ¬ a < a := by rw [UInt16.lt_iff_toNat_lt]; omega
  change compareOfLessAndEq a a = .eq
  unfold compareOfLessAndEq; simp [hnl]

private theorem w4_cmp_u16_gt {a b : UInt16} (h : b.toNat < a.toNat) : compare a b = .gt := by
  have hnl : ¬ a < b := by rw [UInt16.lt_iff_toNat_lt]; omega
  have hne : a ≠ b := fun heq => by subst heq; omega
  change compareOfLessAndEq a b = .gt
  unfold compareOfLessAndEq; simp [hnl, hne]

private def w4Mag24 (u : UInt16) : Nat :=
  let e := (u.toNat % 32768) / 1024
  let f := u.toNat % 1024
  if e == 0 then f else (1024 + f) * 2 ^ (e - 1)

private def w4Val24 (u : UInt16) : Int :=
  (F16Exact.ofBits u).sigAt (-24)

private theorem w4Val24_eq (u : UInt16) :
    w4Val24 u = if 32768 ≤ u.toNat then -(w4Mag24 u : Int) else (w4Mag24 u : Int) := by
  unfold w4Val24 F16Exact.ofBits F16Exact.sigAt w4Mag24
  rw [u16_expRaw_toNat, u16_and_3ff_toNat, w4_u16_shr15_eq_one_iff]
  by_cases he : (u.toNat % 32768) / 1024 = 0
  · simp only [beq_iff_eq.mpr he, ↓reduceIte, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs]
  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
    have hExpToNat : ((((u.toNat % 32768) / 1024 : Nat) : Int) - 25 - (-24 : Int)).toNat =
        (u.toNat % 32768) / 1024 - 1 := by omega
    rw [hExpToNat]
    have hCast : (((1024 + u.toNat % 1024) * 2 ^ ((u.toNat % 32768) / 1024 - 1) : Nat) : Int) =
        ((1024 + u.toNat % 1024 : Nat) : Int) * (2 : Int) ^ ((u.toNat % 32768) / 1024 - 1) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    rw [hCast]
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs]

private theorem w4Mag24_eq_zero_iff (u : UInt16) :
    w4Mag24 u = 0 ↔ u.toNat % 32768 = 0 := by
  unfold w4Mag24
  by_cases he : (u.toNat % 32768) / 1024 = 0
  · simp only [beq_iff_eq.mpr he, ↓reduceIte]; omega
  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
    have hPos : 0 < (1024 + u.toNat % 1024) * 2 ^ ((u.toNat % 32768) / 1024 - 1) :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    omega

private theorem w4Mag24_strictMono {a b : UInt16}
    (h : (a &&& 0x7fff).toNat < (b &&& 0x7fff).toNat) :
    w4Mag24 a < w4Mag24 b := by
  rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at h
  unfold w4Mag24
  let ea := (a.toNat % 32768) / 1024
  let fa := a.toNat % 1024
  let eb := (b.toNat % 32768) / 1024
  let fb := b.toNat % 1024
  have hDec : ea * 1024 + fa < eb * 1024 + fb := by omega
  have hfa : fa < 1024 := by omega
  have hfb : fb < 1024 := by omega
  change (if ea == 0 then fa else (1024 + fa) * 2 ^ (ea - 1)) <
         (if eb == 0 then fb else (1024 + fb) * 2 ^ (eb - 1))
  by_cases heq : ea = eb
  · rw [heq]
    by_cases h0 : eb = 0
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte]; omega
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hlt : ea < eb := by omega
    have hebNe : eb ≠ 0 := by omega
    simp only [beq_false_of_ne hebNe, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ea = 0
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte]
      have hPow : 1 ≤ 2 ^ (eb - 1) := Nat.two_pow_pos _
      calc fa < 1024 := hfa
        _ = 1024 * 1 := (Nat.mul_one 1024).symm
        _ ≤ (1024 + fb) * 2 ^ (eb - 1) := Nat.mul_le_mul (by omega) hPow
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hStep : 2048 * 2 ^ (ea - 1) = 1024 * 2 ^ ea := by
        have hPow : 2 ^ ea = 2 * 2 ^ (ea - 1) := by
          conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ ea), Nat.pow_succ, Nat.mul_comm]
        rw [hPow]; omega
      calc (1024 + fa) * 2 ^ (ea - 1)
          < 2048 * 2 ^ (ea - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 1024 * 2 ^ ea := hStep
        _ ≤ (1024 + fb) * 2 ^ (eb - 1) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

private theorem w4_f16FiniteCmp_eq_compare_val24 (a b : UInt16) :
    f16FiniteCmp a b = compare (w4Val24 a) (w4Val24 b) := by
  have hva := w4Val24_eq a
  have hvb := w4Val24_eq b
  unfold f16FiniteCmp
  rw [w4_u16_and_8000_bne_iff a, w4_u16_and_8000_bne_iff b]
  cases hza : f16IsZero a <;> cases hzb : f16IsZero b
  · have hmaPos : 0 < w4Mag24 a := by
      have h := (w4_f16IsZero_false_iff_mod a).mp hza
      have hne := mt (w4Mag24_eq_zero_iff a).mp (by omega); omega
    have hmbPos : 0 < w4Mag24 b := by
      have h := (w4_f16IsZero_false_iff_mod b).mp hzb
      have hne := mt (w4Mag24_eq_zero_iff b).mp (by omega); omega
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hsa : 32768 ≤ a.toNat <;> by_cases hsb : 32768 ≤ b.toNat
    · simp only [hsa, hsb, decide_true, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]
      rcases Nat.lt_trichotomy (a &&& 0x7fff).toNat (b &&& 0x7fff).toNat with hlt | heq | hgt
      · have hm := w4Mag24_strictMono hlt
        rw [w4_cmp_u16_gt hlt, w4_cmp_int_gt (by omega)]
      · have hEqU : (b &&& 0x7fff) = (a &&& 0x7fff) := u16_eq_of_toNat heq.symm
        have hModEq : a.toNat % 32768 = b.toNat % 32768 := by
          rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at heq; exact heq
        have hMagEq : w4Mag24 a = w4Mag24 b := by
          unfold w4Mag24
          have h1 : a.toNat % 1024 = b.toNat % 1024 := by omega
          rw [hModEq, h1]
        rw [w4_cmp_u16_eq hEqU, w4_cmp_int_eq (by rw [hMagEq])]
      · have hm := w4Mag24_strictMono hgt
        rw [w4_cmp_u16_lt hgt, w4_cmp_int_lt (by omega)]
    · simp only [hsa, hsb, decide_true, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]; exact (w4_cmp_int_lt (by omega)).symm
    · simp only [hsa, hsb, decide_true, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]; exact (w4_cmp_int_gt (by omega)).symm
    · simp only [hsa, hsb, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]
      rcases Nat.lt_trichotomy (a &&& 0x7fff).toNat (b &&& 0x7fff).toNat with hlt | heq | hgt
      · have hm := w4Mag24_strictMono hlt
        rw [w4_cmp_u16_lt hlt, w4_cmp_int_lt (by omega)]
      · have hEqU : (a &&& 0x7fff) = (b &&& 0x7fff) := u16_eq_of_toNat heq
        have hModEq : a.toNat % 32768 = b.toNat % 32768 := by
          rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at heq; exact heq
        have hMagEq : w4Mag24 a = w4Mag24 b := by
          unfold w4Mag24
          have h1 : a.toNat % 1024 = b.toNat % 1024 := by omega
          rw [hModEq, h1]
        rw [w4_cmp_u16_eq hEqU, w4_cmp_int_eq (by rw [hMagEq])]
      · have hm := w4Mag24_strictMono hgt
        rw [w4_cmp_u16_gt hgt, w4_cmp_int_gt (by omega)]
  · have hmaPos : 0 < w4Mag24 a := by
      have h := (w4_f16IsZero_false_iff_mod a).mp hza
      have hne := mt (w4Mag24_eq_zero_iff a).mp (by omega); omega
    have hmb0 : w4Mag24 b = 0 := (w4Mag24_eq_zero_iff b).mpr ((w4_f16IsZero_iff_mod b).mp hzb)
    have hvb0 : w4Val24 b = 0 := by rw [hvb, hmb0]; split <;> rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hvb0]
    by_cases hsa : 32768 ≤ a.toNat
    · simp only [hsa, decide_true, ↓reduceIte] at hva ⊢
      rw [hva]; exact (w4_cmp_int_lt (by omega)).symm
    · simp only [hsa, decide_false, Bool.false_eq_true, ↓reduceIte] at hva ⊢
      rw [hva]; exact (w4_cmp_int_gt (by omega)).symm
  · have hma0 : w4Mag24 a = 0 := (w4Mag24_eq_zero_iff a).mpr ((w4_f16IsZero_iff_mod a).mp hza)
    have hva0 : w4Val24 a = 0 := by rw [hva, hma0]; split <;> rfl
    have hmbPos : 0 < w4Mag24 b := by
      have h := (w4_f16IsZero_false_iff_mod b).mp hzb
      have hne := mt (w4Mag24_eq_zero_iff b).mp (by omega); omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hva0]
    by_cases hsb : 32768 ≤ b.toNat
    · simp only [hsb, decide_true, ↓reduceIte] at hvb ⊢
      rw [hvb]; exact (w4_cmp_int_gt (by omega)).symm
    · simp only [hsb, decide_false, Bool.false_eq_true, ↓reduceIte] at hvb ⊢
      rw [hvb]; exact (w4_cmp_int_lt (by omega)).symm
  · have hma0 : w4Mag24 a = 0 := (w4Mag24_eq_zero_iff a).mpr ((w4_f16IsZero_iff_mod a).mp hza)
    have hmb0 : w4Mag24 b = 0 := (w4Mag24_eq_zero_iff b).mpr ((w4_f16IsZero_iff_mod b).mp hzb)
    have hva0 : w4Val24 a = 0 := by rw [hva, hma0]; split <;> rfl
    have hvb0 : w4Val24 b = 0 := by rw [hvb, hmb0]; split <;> rfl
    simp [hva0, hvb0]

private theorem nat_shl_or_disjoint {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm (a * 2 ^ k) b, Nat.mul_comm a (2 ^ k),
    nat_testBit_add_two_pow_mul hb]
  by_cases hi : i < k
  · have ha0 : (2 ^ k * a).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
        decide_eq_false (by omega), Bool.false_and]
    rw [ha0, Bool.false_or, ite_eq_left hi]
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [hb0, Bool.or_false, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
      decide_eq_true (by omega), Bool.true_and, ite_eq_right hi]

private theorem natToF16Exact_pos_bits {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 2048) :
    let w := natToF16Exact n
    let e := Nat.log2 n
    let frac := if e ≤ 10 then (n - 2 ^ e) * 2 ^ (10 - e) else 0
    e ≤ 11 ∧ frac < 1024 ∧
    w.toNat = (15 + e) * 1024 + frac ∧
    w.toNat < 27648 ∧
    ((w >>> 10) &&& 0x1f).toNat = 15 + e ∧
    (w &&& 0x3ff).toNat = frac ∧
    (1024 + frac) * 2 ^ e = n * 1024 := by
  have hnNe : n ≠ 0 := by omega
  have heLe11 : Nat.log2 n ≤ 11 :=
    Nat.le_of_lt_succ ((Nat.log2_lt hnNe).mpr (by omega : n < 2 ^ 12))
  have h2eLe : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hnNe
  have hnLt2e1 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hnNe).mp (Nat.lt_succ_self _)
  have hShift1 : (1 <<< Nat.log2 n) = 2 ^ Nat.log2 n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hFracLt : (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0) < 1024 := by
    by_cases h10 : Nat.log2 n ≤ 10
    · simp only [h10, ↓reduceIte]
      have hSubLt : n - 2 ^ Nat.log2 n < 2 ^ Nat.log2 n := by
        rw [Nat.pow_succ] at hnLt2e1; omega
      calc (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n)
          < 2 ^ Nat.log2 n * 2 ^ (10 - Nat.log2 n) :=
            Nat.mul_lt_mul_of_pos_right hSubLt (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.log2 n + (10 - Nat.log2 n)) := (Nat.pow_add 2 _ _).symm
        _ = 1024 := by rw [Nat.add_sub_cancel' h10]
    · simp [h10]
  have hFracEq :
      (if Nat.log2 n ≤ 10 then (n - (1 <<< Nat.log2 n)) <<< (10 - Nat.log2 n) else 0) =
      (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0) := by
    by_cases h10 : Nat.log2 n ≤ 10
    · simp only [h10, ↓reduceIte, hShift1, Nat.shiftLeft_eq]
    · simp [h10]
  have hToNat : (natToF16Exact n).toNat =
      (15 + Nat.log2 n) * 1024 + (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0) := by
    unfold natToF16Exact
    simp only [beq_false_of_ne hnNe, Bool.false_eq_true, ↓reduceIte]
    rw [nat_toUInt16_toNat, hFracEq, nat_shl_or_disjoint (k := 10) (by exact hFracLt)]
    have hPow10 : 2 ^ 10 = 1024 := rfl
    rw [hPow10]
    exact Nat.mod_eq_of_lt (by omega)
  have hLt : (natToF16Exact n).toNat < 27648 := by omega
  have hExp : (((natToF16Exact n) >>> 10) &&& 0x1f).toNat = 15 + Nat.log2 n := by
    rw [u16_expRaw_toNat, Nat.mod_eq_of_lt (by omega), hToNat]; omega
  have hFracOut : ((natToF16Exact n) &&& 0x3ff).toNat =
      (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0) := by
    rw [u16_and_3ff_toNat, hToNat]; omega
  have hVal : (1024 + (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0)) *
      2 ^ Nat.log2 n = n * 1024 := by
    by_cases h10 : Nat.log2 n ≤ 10
    · simp only [h10, ↓reduceIte]
      have hPow : 2 ^ (10 - Nat.log2 n) * 2 ^ Nat.log2 n = 1024 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel h10]
      calc (1024 + (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n)) * 2 ^ Nat.log2 n
          = 1024 * 2 ^ Nat.log2 n + (n - 2 ^ Nat.log2 n) * (2 ^ (10 - Nat.log2 n) * 2 ^ Nat.log2 n) := by
              rw [Nat.add_mul, Nat.mul_assoc]
        _ = 2 ^ Nat.log2 n * 1024 + (n - 2 ^ Nat.log2 n) * 1024 := by rw [hPow, Nat.mul_comm 1024]
        _ = (2 ^ Nat.log2 n + (n - 2 ^ Nat.log2 n)) * 1024 := (Nat.add_mul _ _ _).symm
        _ = n * 1024 := by rw [Nat.add_sub_cancel' h2eLe]
    · have he11 : Nat.log2 n = 11 := by omega
      have hn2048 : n = 2048 := by rw [he11] at h2eLe; omega
      simp only [hn2048]; decide
  exact ⟨heLe11, hFracLt, hToNat, hLt, hExp, hFracOut, hVal⟩

private theorem w4_list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

private theorem w4_round16_mag_zero (n : Bool) (e : Int) :
    F16Exact.round16 ⟨n, 0, e⟩ = 0 := rfl

private theorem w4_round11_mag_zero (n : Bool) (e : Int) :
    F16Exact.round11 ⟨n, 0, e⟩ = ⟨n, 0, e⟩ := rfl

private theorem natToF16Exact_finite_pos {n : Nat} (hn : n ≤ 2048) :
    f16IsFinite (natToF16Exact n) = true ∧
    (natToF16Exact n).toNat < 31744 ∧
    f16CanonZero (natToF16Exact n) = natToF16Exact n ∧
    neNorm (natToF16Exact n) = natToF16Exact n := by
  by_cases h0 : n = 0
  · subst h0; exact ⟨rfl, by decide, rfl, rfl⟩
  · obtain ⟨_, _, _, hLt, _, _, _⟩ := natToF16Exact_pos_bits (by omega) hn
    have hMod : (natToF16Exact n).toNat % 32768 = (natToF16Exact n).toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hFin : f16IsFinite (natToF16Exact n) = true :=
      (w4_f16IsFinite_iff_mod _).mpr (by omega)
    have hCan : f16CanonZero (natToF16Exact n) = natToF16Exact n := by
      unfold f16CanonZero
      by_cases hz : f16IsZero (natToF16Exact n) = true
      · have h0m := (w4_f16IsZero_iff_mod _).mp hz
        have hEq0 : natToF16Exact n = 0x0000 := u16_eq_of_toNat (by omega)
        simp [hEq0, f16PosZero]
      · simp [hz]
    have hNorm : neNorm (natToF16Exact n) = natToF16Exact n :=
      (neNorm_iff_toNat _).mpr ⟨by omega, by omega⟩
    exact ⟨hFin, by omega, hCan, hNorm⟩

private theorem w4Val24_natToF16Exact {n : Nat} (hn : n ≤ 2048) :
    w4Val24 (natToF16Exact n) = (n : Int) * (16777216 : Int) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · obtain ⟨heLe, hFracLt, hToNat, hLt, _, _, hVal⟩ := natToF16Exact_pos_bits (by omega) hn
    rw [w4Val24_eq]
    have hNotNeg : ¬ (32768 ≤ (natToF16Exact n).toNat) := by omega
    simp only [hNotNeg, ↓reduceIte]
    unfold w4Mag24
    have hMod : (natToF16Exact n).toNat % 32768 = (natToF16Exact n).toNat := Nat.mod_eq_of_lt (by omega)
    have hDiv : (natToF16Exact n).toNat % 32768 / 1024 = 15 + Nat.log2 n := by omega
    have hRem : (natToF16Exact n).toNat % 1024 =
        if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0 := by omega
    rw [hDiv, hRem]
    have hNe0 : (15 + Nat.log2 n == 0) = false := beq_false_of_ne (by omega)
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    have hPowSplit : 2 ^ (15 + Nat.log2 n - 1) = 2 ^ Nat.log2 n * 16384 := by
      rw [show 15 + Nat.log2 n - 1 = Nat.log2 n + 14 by omega, Nat.pow_add]
    have hMag : (1024 + (if Nat.log2 n ≤ 10 then (n - 2 ^ Nat.log2 n) * 2 ^ (10 - Nat.log2 n) else 0)) *
        2 ^ (15 + Nat.log2 n - 1) = n * 16777216 := by
      rw [hPowSplit, ← Nat.mul_assoc, hVal, Nat.mul_assoc]
    rw [hMag]; rfl

/-- Frozen Spec 9: Independent bit-decoding exactness, finiteness, non-negativity, strict
    monotonicity under `f16FiniteCmp`, and sentinel ordering for `natToF16Exact` over `0..2048`. -/
theorem wave4_natToF16Exact_math : Vane.Spec.S_wave4_natToF16Exact_math := by
  have hMono : ∀ m n : Nat, m < n → n ≤ 2048 →
      f16FiniteCmp (natToF16Exact m) (natToF16Exact n) = .lt := by
    intro m n hmn hn
    rw [w4_f16FiniteCmp_eq_compare_val24, w4Val24_natToF16Exact (by omega), w4Val24_natToF16Exact hn]
    exact w4_cmp_int_lt (by omega)
  refine ⟨?_, rfl, ?_, hMono, rfl, fun n hn => hMono n 2048 hn (Nat.le_refl _)⟩
  · intro n hn
    obtain ⟨hFin, hLt, _, _⟩ := natToF16Exact_finite_pos hn
    refine ⟨hFin, ?_⟩
    have h0 := u16_and_8000_toNat (natToF16Exact n)
    have hLt32 : (natToF16Exact n).toNat < 32768 := by omega
    simp only [hLt32, ↓reduceIte] at h0
    have hEq0 : (natToF16Exact n &&& 0x8000) = 0 := u16_eq_of_toNat h0
    exact beq_iff_eq.mpr hEq0
  · intro n h1 h2
    obtain ⟨_, _, _, _, hExp, hFrac, hVal⟩ := natToF16Exact_pos_bits h1 h2
    dsimp only
    rw [hExp, hFrac]
    exact ⟨by omega, by rw [show 15 + Nat.log2 n - 15 = Nat.log2 n by omega]; exact hVal⟩

-- ============================================================================
-- 10. Frozen Spec 11: Size-1 Exact-Zero Mathematical Correctness
-- ============================================================================

/-- Frozen Spec 11: `linearAct 0 0` (`peChain (some +0.0) (some +0.0) none`) maps every finite
    FP16 word to exact `+0.0` (`f16PosZero`). -/
theorem wave4_size1_zero_math : Vane.Spec.S_wave4_size1_zero_math := by
  intro u _hu
  unfold evalDagUnaryOp peF16Chain chainApply
  change F16Exact.round16 (PeScalar.roundOut (PeScalar.step (PeScalar.add
    (PeScalar.step (PeScalar.mul (F16Exact.ofBits u) (F16Exact.ofReg (f16ToF32Bits f16PosZero))))
    (F16Exact.ofReg (f16ToF32Bits f16PosZero))))) = f16PosZero
  have hk0 : F16Exact.ofReg (f16ToF32Bits f16PosZero) = ⟨false, 0, -24⟩ := by
    have hF32 : f16ToF32Bits f16PosZero = (0 : UInt32) := rfl
    have hF16 : f32ToF16 (0 : UInt32) = (0 : UInt16) := rfl
    unfold F16Exact.ofReg
    rw [hF32, hF16]; rfl
  rw [hk0]
  have hMul0 : PeScalar.step (PeScalar.mul (F16Exact.ofBits u) (⟨false, 0, -24⟩ : F16Exact)) =
      ⟨(F16Exact.ofBits u).neg != false, 0, (F16Exact.ofBits u).exp + (-24)⟩ := by
    change F16Exact.round11 ⟨(F16Exact.ofBits u).neg != false, (F16Exact.ofBits u).mag * 0, (F16Exact.ofBits u).exp + (-24)⟩ = _
    rw [Nat.mul_zero, w4_round11_mag_zero]
  rw [hMul0]
  have hSig0 : ∀ (n : Bool) (e e' : Int), F16Exact.sigAt ⟨n, 0, e⟩ e' = 0 := fun n e e' => by
    unfold F16Exact.sigAt; dsimp only; rw [Int.ofNat_zero, Int.zero_mul]; cases n <;> rfl
  have hAdd0 : PeScalar.add (⟨(F16Exact.ofBits u).neg != false, 0, (F16Exact.ofBits u).exp + (-24)⟩ : F16Exact)
      ⟨false, 0, -24⟩ = ⟨false, 0, min ((F16Exact.ofBits u).exp + (-24)) (-24)⟩ := by
    change F16Exact.add _ _ = _
    unfold F16Exact.add
    dsimp only
    rw [hSig0, hSig0]; rfl
  rw [hAdd0]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11 ⟨false, 0, _⟩))) = f16PosZero
  rw [w4_round11_mag_zero, w4_round16_mag_zero]; rfl

-- ============================================================================
-- 11. Frozen Spec 10: Independent Finite-FP16 `ArgMax`/`ArgMin` Math
-- ============================================================================

private theorem w4_sigAt_mag_zero (n : Bool) (e e' : Int) :
    F16Exact.sigAt ⟨n, 0, e⟩ e' = 0 := by
  unfold F16Exact.sigAt; dsimp only; rw [Int.ofNat_zero, Int.zero_mul]; cases n <;> rfl

private theorem w4_f16Exact_ofBits_exp_ge_neg24 (u : UInt16) :
    (-24 : Int) ≤ (F16Exact.ofBits u).exp := by
  unfold F16Exact.ofBits; dsimp only; split
  · exact Int.le_refl _
  · next hne =>
    dsimp only
    have : ((u >>> 10) &&& 0x1f).toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr h)
    omega

private theorem w4_sigAt_shift (v : F16Exact) {e1 e2 : Int} (hle : e2 ≤ e1) (h1 : e1 ≤ v.exp) :
    v.sigAt e2 = v.sigAt e1 * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
  unfold F16Exact.sigAt
  have hpow : 2 ^ (v.exp - e2).toNat = 2 ^ (v.exp - e1).toNat * 2 ^ (e1 - e2).toNat := by
    rw [← Nat.pow_add, ← Int.toNat_add (Int.sub_nonneg.mpr h1) (Int.sub_nonneg.mpr hle),
      ← Int.add_sub_assoc, Int.sub_add_cancel]
  have hInt : ((v.mag : Int) * ((2 ^ (v.exp - e2).toNat : Nat) : Int)) =
      ((v.mag : Int) * ((2 ^ (v.exp - e1).toNat : Nat) : Int)) * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
    rw [hpow, Int.natCast_mul, Int.mul_assoc]
  cases v.neg
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hInt
  · simp only [↓reduceIte, Int.neg_mul]; exact congrArg Neg.neg hInt

private theorem w4_round16_add_at (a b : F16Exact) {e : Int} (he : e ≤ min a.exp b.exp) :
    let s := a.sigAt e + b.sigAt e
    F16Exact.round16 (F16Exact.add a b) = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩ := by
  let e1 := min a.exp b.exp; let s1 := a.sigAt e1 + b.sigAt e1
  let s := a.sigAt e + b.sigAt e; let k := (e1 - e).toNat
  have hScale : s = s1 * ((2 ^ k : Nat) : Int) := by
    dsimp only [s, s1, k]
    rw [w4_sigAt_shift a he (Int.min_le_left ..), w4_sigAt_shift b he (Int.min_le_right ..), Int.add_mul]
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  have hNeg : decide (s < 0) = decide (s1 < 0) := by
    rw [hScale]; by_cases h : s1 < 0
    · rw [decide_eq_true (Int.mul_neg_of_neg_of_pos h hp), decide_eq_true h]
    · rw [decide_eq_false (Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt hp))), decide_eq_false h]
  have hAbs : s.natAbs = s1.natAbs * 2 ^ k := by rw [hScale, Int.natAbs_mul, Int.natAbs_natCast]
  unfold F16Exact.add
  change F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩ = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩
  rw [← round16_scale2 _ _ _ k, ← hNeg, ← hAbs, Int.toNat_sub_of_le he, Int.sub_sub_self]

private theorem w4_round16_neg24_form (n : Bool) {m : Nat} (hm : m ≠ 0) :
    ∃ body : Nat, 1 ≤ body ∧ body ≤ 31744 ∧
      F16Exact.round16 ⟨n, m, -24⟩ = ((if n then (0x8000 : Nat) else 0) + body).toUInt16 := by
  unfold F16Exact.round16
  simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
  rcases scaleRna_norm_bounds hm with ⟨hnLo, hnHi⟩
  let l := Nat.log2 m
  let n1 := scaleRna m (10 - (l : Int))
  let ne_pair := if n1 == 2048 then (1024, (l : Int) + (-24 : Int) + 1) else (n1, (l : Int) + (-24 : Int))
  have hNRange : 1024 ≤ ne_pair.1 ∧ ne_pair.1 < 2048 ∧ (-24 : Int) ≤ ne_pair.2 := by
    dsimp only [ne_pair]
    by_cases h2 : n1 = 2048
    · simp only [beq_iff_eq.mpr h2, ↓reduceIte]; omega
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hnLo, Nat.lt_of_le_of_ne hnHi h2, by omega⟩
  let res : UInt16 :=
    if ne_pair.2 ≥ 16 then ((if n then 0x8000 else 0) + 0x7c00).toUInt16
    else if ne_pair.2 ≥ -14 then ((if n then 0x8000 else 0) + (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024)).toUInt16
    else
      let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
      if n2 == 0 then 0 else ((if n then 0x8000 else 0) + n2).toUInt16
  change ∃ body, 1 ≤ body ∧ body ≤ 31744 ∧ res = ((if n then (0x8000 : Nat) else 0) + body).toUInt16
  dsimp only [res]
  by_cases h16 : ne_pair.2 ≥ 16
  · simp only [h16, ↓reduceIte]; exact ⟨0x7c00, by omega, by omega, rfl⟩
  · simp only [h16, ↓reduceIte]
    by_cases h14 : ne_pair.2 ≥ -14
    · simp only [h14, ↓reduceIte]
      have he1 : 1 ≤ (ne_pair.2 + 15).toNat ∧ (ne_pair.2 + 15).toNat ≤ 30 := by omega
      exact ⟨(ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024), by omega, by omega, by rw [Nat.add_assoc]⟩
    · simp only [h14, ↓reduceIte]
      let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
      have hn2Range : 1 ≤ n2 ∧ n2 ≤ 1024 := by
        dsimp only [n2]; unfold scaleRna
        have hNeg : ¬ (ne_pair.2 + 14 ≥ 0) := by omega
        simp only [hNeg, ↓reduceIte]
        let k := (-(ne_pair.2 + 14)).toNat
        have hkRange : 1 ≤ k ∧ k ≤ 10 := by omega
        have hPowLe : 2 ^ k ≤ 1024 := by
          calc 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right Nat.zero_lt_two hkRange.2
            _ = 1024 := rfl
        have hLo : 1 ≤ (ne_pair.1 + 2 ^ k / 2) / 2 ^ k :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv => lhs; rw [← Nat.sub_add_cancel hkRange.1, Nat.pow_succ, Nat.mul_comm]
        have hHalf : 2 ^ k / 2 = 2 ^ (k - 1) := by rw [h2k, Nat.mul_div_right _ Nat.zero_lt_two]
        have hHi : (ne_pair.1 + 2 ^ k / 2) / 2 ^ k ≤ 1024 := by
          have hNum : ne_pair.1 + 2 ^ k / 2 < 1025 * 2 ^ k := by
            rw [hHalf]; have hPowGe1 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
            have h2kEq : 2 ^ k = 2 * 2 ^ (k - 1) := h2k; omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hNum)
        exact ⟨hLo, hHi⟩
      have hn2Ne : n2 ≠ 0 := by omega
      simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = false from beq_false_of_ne hn2Ne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨n2, hn2Range.1, by omega, rfl⟩

private theorem w4_round16_ofBits_eq (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744) :
    F16Exact.round16 (F16Exact.ofBits u) = f16CanonZero u := by
  have hlt := w4_u16_toNat_lt_65536 u
  have hExp := u16_expRaw_toNat u
  have hFrac := u16_and_3ff_toNat u
  have hSign := w4_u16_shr15_eq_one_iff u
  let e := (u.toNat % 32768) / 1024
  let f := u.toNat % 1024
  have hFull : u.toNat = (if 32768 ≤ u.toNat then 32768 else 0) + e * 1024 + f := by
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs, e, f] <;> omega
  unfold F16Exact.ofBits
  simp only [hExp, hFrac, hSign]
  change F16Exact.round16
    (if e == 0 then ⟨decide (32768 ≤ u.toNat), f, -24⟩
     else ⟨decide (32768 ≤ u.toNat), 1024 + f, (e : Int) - 25⟩) = f16CanonZero u
  by_cases he0 : e = 0
  · simp only [beq_iff_eq.mpr he0, ↓reduceIte]
    by_cases hf0 : f = 0
    · have hz : f16IsZero u = true := (w4_f16IsZero_iff_mod u).mpr (by omega)
      simp [hf0, F16Exact.round16, f16CanonZero, hz, f16PosZero]
    · have hnz : f16IsZero u = false := (w4_f16IsZero_false_iff_mod u).mpr (by omega)
      simp only [f16CanonZero, hnz, Bool.false_eq_true, ↓reduceIte]
      unfold F16Exact.round16
      simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte]
      have hfLt1024 : f < 1024 := by omega
      have hlLt10 : Nat.log2 f < 10 := (Nat.log2_lt hf0).mpr hfLt1024
      have hGe0 : (10 : Int) - (Nat.log2 f : Int) ≥ 0 := by omega
      have hToNat : ((10 : Int) - (Nat.log2 f : Int)).toNat = 10 - Nat.log2 f := by omega
      have hn1Eq : scaleRna f (10 - (Nat.log2 f : Int)) = f * 2 ^ (10 - Nat.log2 f) := by
        unfold scaleRna; simp only [hGe0, ↓reduceIte, hToNat]
      have hn1Bnd := shiftLeft_log2_bounds hf0 (by omega : Nat.log2 f ≤ 10)
      rw [Nat.shiftLeft_eq] at hn1Bnd
      have hn1Ne : scaleRna f (10 - (Nat.log2 f : Int)) ≠ 2048 := by rw [hn1Eq]; omega
      simp only [beq_false_of_ne hn1Ne, Bool.false_eq_true, ↓reduceIte]
      have hNot16 : ¬ ((Nat.log2 f : Int) + (-24 : Int) ≥ 16) := by omega
      have hNot14 : ¬ ((Nat.log2 f : Int) + (-24 : Int) ≥ -14) := by omega
      simp only [hNot16, hNot14, ↓reduceIte]
      have hn2Eq : scaleRna (scaleRna f (10 - (Nat.log2 f : Int))) ((Nat.log2 f : Int) + (-24 : Int) + 14) = f := by
        rw [hn1Eq]; unfold scaleRna
        have hNeg : ¬ ((Nat.log2 f : Int) + (-24 : Int) + 14 ≥ 0) := by omega
        have hK : (-((Nat.log2 f : Int) + (-24 : Int) + 14)).toNat = 10 - Nat.log2 f := by omega
        simp only [hNeg, ↓reduceIte, hK]
        have hPos : 0 < 2 ^ (10 - Nat.log2 f) := Nat.two_pow_pos _
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos,
          Nat.div_eq_of_lt (Nat.div_lt_self hPos Nat.one_lt_two), Nat.zero_add]
      rw [hn2Eq]
      simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte]
      apply u16_eq_of_toNat; rw [nat_toUInt16_toNat]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega
  · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
    have hnz : f16IsZero u = false := (w4_f16IsZero_false_iff_mod u).mpr (by omega)
    simp only [f16CanonZero, hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases he31 : e = 31
    · have hf0 : f = 0 := by omega
      have hU : u = 0x7c00 ∨ u = 0xfc00 := by
        have h7c : (0x7c00 : UInt16).toNat = 31744 := rfl
        have hfc : (0xfc00 : UInt16).toNat = 64512 := rfl
        by_cases hs : 32768 ≤ u.toNat
        · right; apply u16_eq_of_toNat; omega
        · left; apply u16_eq_of_toNat; omega
      rcases hU with rfl | rfl <;> (dsimp only [e, f]; rfl)
    · have heRange : 1 ≤ e ∧ e ≤ 30 := by omega
      have hfLt : f < 1024 := by omega
      unfold F16Exact.round16
      have hmNe : 1024 + f ≠ 0 := by omega
      simp only [beq_false_of_ne hmNe, Bool.false_eq_true, ↓reduceIte]
      have hLog : Nat.log2 (1024 + f) = 10 :=
        Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.log2_lt hmNe).mpr (by omega : 1024 + f < 2 ^ 11)))
          ((Nat.le_log2 hmNe).mpr (by omega : 2 ^ 10 ≤ 1024 + f))
      rw [hLog]
      have hn1Eq : scaleRna (1024 + f) (10 - ((10 : Nat) : Int)) = 1024 + f := by
        unfold scaleRna; simp
      rw [hn1Eq]
      have hn1Ne : 1024 + f ≠ 2048 := by omega
      simp only [beq_false_of_ne hn1Ne, Bool.false_eq_true, ↓reduceIte]
      have hNot16 : ¬ (((10 : Nat) : Int) + ((e : Int) - 25) ≥ 16) := by omega
      have hGe14 : ((10 : Nat) : Int) + ((e : Int) - 25) ≥ -14 := by omega
      simp only [hNot16, hGe14, ↓reduceIte]
      apply u16_eq_of_toNat; rw [nat_toUInt16_toNat]
      have hEToNat : (((10 : Nat) : Int) + ((e : Int) - 25) + 15).toNat = e := by omega
      rw [hEToNat]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega

private theorem w4_sign_peF16Binary_sub (a b : UInt16) :
    NeActOpDesc.eval .sign (peF16Binary .sub a b) =
      match f16FiniteCmp a b with
      | .lt => f16NegOne
      | .eq => f16PosZero
      | .gt => f16PosOne := by
  unfold peF16Binary BinaryOp.apply
  change NeActOpDesc.eval .sign
    (F16Exact.round16 (F16Exact.ofBits
      (F16Exact.round16 (F16Exact.add (F16Exact.ofBits a)
        { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg })))) = _
  have hMin : (-24 : Int) ≤ min (F16Exact.ofBits a).exp
      ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).exp :=
    Int.le_min.mpr ⟨w4_f16Exact_ofBits_exp_ge_neg24 a, w4_f16Exact_ofBits_exp_ge_neg24 b⟩
  rw [w4_round16_add_at _ _ hMin]
  dsimp only
  have hNegSig : ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).sigAt (-24) =
      -(F16Exact.ofBits b).sigAt (-24) := by
    unfold F16Exact.sigAt; dsimp only; cases (F16Exact.ofBits b).neg <;> simp
  rw [hNegSig]
  change NeActOpDesc.eval .sign
    (F16Exact.round16 (F16Exact.ofBits
      (F16Exact.round16 ⟨decide (w4Val24 a + -w4Val24 b < 0), (w4Val24 a + -w4Val24 b).natAbs, -24⟩))) = _
  rw [w4_f16FiniteCmp_eq_compare_val24]
  have hSignRound : ∀ (n : Bool) (m : Nat),
      NeActOpDesc.eval .sign (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 ⟨n, m, -24⟩))) =
        if m == 0 then f16PosZero else if n then f16NegOne else f16PosOne := by
    intro n m
    by_cases hm : m = 0
    · subst hm; rw [w4_round16_mag_zero]; rfl
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨body, h1, h2, hEq⟩ := w4_round16_neg24_form n hm
      rw [hEq]
      let w := ((if n then (0x8000 : Nat) else 0) + body).toUInt16
      have hNat : w.toNat = (if n then 32768 else 0) + body := by
        dsimp only [w]; rw [nat_toUInt16_toNat]; cases n <;> simp <;> omega
      have hModLe : w.toNat % 32768 ≤ 31744 := by cases n <;> simp at hNat <;> omega
      rw [w4_round16_ofBits_eq w hModLe]
      have hnz : f16IsZero w = false := (w4_f16IsZero_false_iff_mod w).mpr (by cases n <;> simp at hNat <;> omega)
      have hCan : f16CanonZero w = w := by simp [f16CanonZero, hnz]
      have hNorm : neNorm w = w := (neNorm_iff_toNat w).mpr (by cases n <;> simp at hNat <;> omega)
      rw [hCan]; simp only [NeActOpDesc.eval, hNorm]
      unfold f16Ord; rw [u16_and_7fff_toNat, w4_u16_and_8000_bne_iff]
      cases n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hNat
        have hNotGe : ¬ (32768 ≤ w.toNat) := by omega
        have hModW : w.toNat % 32768 = body := by omega
        simp only [hNotGe, decide_false, Bool.false_eq_true, ↓reduceIte, hModW]
        have hPos : (0 : Int) < (body : Int) := by omega
        have hNotNeg : ¬ ((body : Int) < 0) := by omega
        simp only [hNotNeg, hPos, ↓reduceIte]; rfl
      | true =>
        simp only [↓reduceIte] at hNat
        have hGe : 32768 ≤ w.toNat := by omega
        have hModW : w.toNat % 32768 = body := by omega
        simp only [hGe, decide_true, ↓reduceIte, hModW]
        have hNeg : -(body : Int) < 0 := by omega
        simp only [hNeg, ↓reduceIte]; rfl
  rw [hSignRound]
  rcases Int.lt_trichotomy (w4Val24 a) (w4Val24 b) with hlt | heq | hgt
  · have hCmp : compare (w4Val24 a) (w4Val24 b) = .lt := w4_cmp_int_lt hlt
    have hAbsNe : (w4Val24 a + -w4Val24 b).natAbs ≠ 0 := by omega
    have hNeg : w4Val24 a + -w4Val24 b < 0 := by omega
    rw [hCmp, beq_false_of_ne hAbsNe, decide_eq_true hNeg]; rfl
  · rw [heq, w4_cmp_int_eq rfl]
    have h0 : w4Val24 b + -w4Val24 b = 0 := by omega
    rw [h0]; rfl
  · have hCmp : compare (w4Val24 a) (w4Val24 b) = .gt := w4_cmp_int_gt hgt
    have hAbsNe : (w4Val24 a + -w4Val24 b).natAbs ≠ 0 := by omega
    have hNotNeg : ¬ (w4Val24 a + -w4Val24 b < 0) := by omega
    rw [hCmp, beq_false_of_ne hAbsNe, decide_eq_false hNotNeg]; rfl

private theorem w4_peF16Binary_mul_zero_left (u : UInt16) :
    peF16Binary .mul f16PosZero u = f16PosZero := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    ⟨false != (F16Exact.ofBits u).neg, 0 * (F16Exact.ofBits u).mag, -24 + (F16Exact.ofBits u).exp⟩)) = 0
  rw [Nat.zero_mul, w4_round16_mag_zero]; rfl

private theorem w4_peF16Binary_mul_one_left (u : UInt16) (hu : f16IsFinite u = true)
    (hCan : f16CanonZero u = u) :
    peF16Binary .mul f16PosOne u = u := by
  have hLe : u.toNat % 32768 ≤ 31744 := Nat.le_of_lt ((w4_f16IsFinite_iff_mod u).mp hu)
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    ⟨false != (F16Exact.ofBits u).neg, 1024 * (F16Exact.ofBits u).mag, (-10 : Int) + (F16Exact.ofBits u).exp⟩)) = _
  have hMul : F16Exact.round16
      ⟨false != (F16Exact.ofBits u).neg, 1024 * (F16Exact.ofBits u).mag, (-10 : Int) + (F16Exact.ofBits u).exp⟩ =
      F16Exact.round16 (F16Exact.ofBits u) := by
    have hNeg : (false != (F16Exact.ofBits u).neg) = (F16Exact.ofBits u).neg := Bool.false_bne _
    have hMag : 1024 * (F16Exact.ofBits u).mag = (F16Exact.ofBits u).mag * 2 ^ 10 := Nat.mul_comm _ _
    have hExp : (-10 : Int) + (F16Exact.ofBits u).exp = (F16Exact.ofBits u).exp - ((10 : Nat) : Int) := by omega
    rw [hNeg, hMag, hExp, round16_scale2]
  rw [hMul, w4_round16_ofBits_eq u hLe, hCan, w4_round16_ofBits_eq u hLe, hCan]

private theorem w4_round16_of_sigAt_neg24 (v : F16Exact) (hvExp : (-24 : Int) ≤ v.exp) :
    F16Exact.round16 ⟨decide (v.sigAt (-24) < 0), (v.sigAt (-24)).natAbs, -24⟩ =
      F16Exact.round16 v := by
  cases v with | mk vn vm ve =>
  dsimp only at hvExp
  by_cases hm : vm = 0
  · subst hm; rw [w4_sigAt_mag_zero vn ve (-24), w4_round16_mag_zero]; rfl
  · let k := (ve - (-24 : Int)).toNat
    have hExpEq : (-24 : Int) = ve - (k : Int) := by omega
    have hAbs : (F16Exact.sigAt ⟨vn, vm, ve⟩ (-24)).natAbs = vm * 2 ^ k := by
      unfold F16Exact.sigAt; dsimp only [k]; cases vn <;> simp [Int.natAbs_mul]
    have hNeg : decide (F16Exact.sigAt ⟨vn, vm, ve⟩ (-24) < 0) = vn := by
      unfold F16Exact.sigAt; dsimp only
      cases vn
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Int.not_lt]
        exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
      · simp only [↓reduceIte, decide_eq_true_eq]
        have hPos : (0 : Int) < (vm : Int) * (2 : Int) ^ (ve - (-24 : Int)).toNat :=
          Int.mul_pos (Int.natCast_pos.mpr (by omega)) (Int.pow_pos (by omega))
        omega
    rw [hNeg, hAbs, hExpEq, round16_scale2]

private theorem w4_peF16Binary_add_zero_right (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744)
    (hCan : f16CanonZero u = u) :
    peF16Binary .add u f16PosZero = u := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits
    (F16Exact.round16 (F16Exact.add (F16Exact.ofBits u) ⟨false, 0, -24⟩))) = _
  have hMin : (-24 : Int) ≤ min (F16Exact.ofBits u).exp (-24) :=
    Int.le_min.mpr ⟨w4_f16Exact_ofBits_exp_ge_neg24 u, Int.le_refl _⟩
  rw [w4_round16_add_at _ _ hMin, w4_sigAt_mag_zero false (-24) (-24), Int.add_zero,
    w4_round16_of_sigAt_neg24 _ (w4_f16Exact_ofBits_exp_ge_neg24 u),
    w4_round16_ofBits_eq u hLe, hCan, w4_round16_ofBits_eq u hLe, hCan]

private theorem w4_peF16Binary_add_zero_left (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744)
    (hCan : f16CanonZero u = u) :
    peF16Binary .add f16PosZero u = u := by
  rw [peF16Binary_add_comm]
  exact w4_peF16Binary_add_zero_right u hLe hCan

private theorem w4_peChain_scale_zero (scBits : UInt16) :
    evalDagUnaryOp (.peChain none none (some scBits)) f16PosZero = f16PosZero := by
  unfold evalDagUnaryOp peF16Chain chainApply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
    ⟨false != (F16Exact.ofReg (f16ToF32Bits scBits)).neg,
     0 * (F16Exact.ofReg (f16ToF32Bits scBits)).mag,
     -24 + (F16Exact.ofReg (f16ToF32Bits scBits)).exp⟩))) = f16PosZero
  rw [Nat.zero_mul, w4_round11_mag_zero, w4_round16_mag_zero]; rfl

private theorem w4_ofReg_f16ToF32Bits_natToF16Exact {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 2048) :
    F16Exact.ofReg (f16ToF32Bits (natToF16Exact n)) = F16Exact.ofBits (natToF16Exact n) := by
  obtain ⟨heLe, hFracLt, hToNat, hLt, hExp, hFrac, _⟩ := natToF16Exact_pos_bits h1 h2
  let w := natToF16Exact n
  have hwLt : w.toNat < 27648 := hLt
  have hwFracLt : (w &&& 0x3ff).toNat < 1024 := by dsimp only [w]; rw [hFrac]; exact hFracLt
  have hSign0 : ((w.toUInt32 >>> 15) &&& 1) <<< 31 = (0 : UInt32) := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_shiftLeft, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt16.toNat_toUInt32]
    have hDiv0 : w.toNat / 2 ^ 15 = 0 := by omega
    rw [show (15 : UInt32).toNat % 32 = 15 from rfl, Nat.shiftRight_eq_div_pow, hDiv0]; rfl
  have hExpNe0 : (((w >>> 10) &&& 0x1f).toNat == 0) = false := by
    dsimp only [w]; rw [hExp]; exact beq_false_of_ne (by omega)
  have hExpNe31 : (((w >>> 10) &&& 0x1f).toNat == 0x1f) = false := by
    dsimp only [w]; rw [hExp]; exact beq_false_of_ne (by omega)
  have hF32 : f16ToF32Bits w =
      ((15 + Nat.log2 n + 112).toUInt32 <<< 23) |||
      (((w &&& 0x3ff).toNat).toUInt32 <<< 13) := by
    unfold f16ToF32Bits
    simp only [hSign0, hExpNe0, hExpNe31, Bool.false_eq_true, ↓reduceIte, UInt32.zero_or]
    change (((((w >>> 10) &&& 0x1f).toNat + (127 - 15)).toUInt32 <<< 23) |||
      ((w &&& 0x3ff).toNat.toUInt32 <<< 13)) = _
    rw [show ((w >>> 10) &&& 0x1f).toNat = 15 + Nat.log2 n from hExp]
  have hF32ToNat : (f16ToF32Bits w).toNat =
      (15 + Nat.log2 n + 112) * 8388608 + (w &&& 0x3ff).toNat * 8192 := by
    rw [hF32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft]
    have hE : (15 + Nat.log2 n + 112).toUInt32.toNat = 15 + Nat.log2 n + 112 := by
      simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hF : (w &&& 0x3ff).toNat.toUInt32.toNat = (w &&& 0x3ff).toNat := by
      simp only [Nat.toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have h23 : (23 : UInt32).toNat % 32 = 23 := rfl
    have h13 : (13 : UInt32).toNat % 32 = 13 := rfl
    rw [hE, hF, h23, h13]
    have hShE : (15 + Nat.log2 n + 112) <<< 23 % 2 ^ 32 = (15 + Nat.log2 n + 112) <<< 23 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hShF : (w &&& 0x3ff).toNat <<< 13 % 2 ^ 32 = (w &&& 0x3ff).toNat * 8192 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [hShE, hShF]
    exact nat_shl_or_disjoint (k := 23) (by omega)
  have hF32Sign : (f16ToF32Bits w >>> 31) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, show (31 : UInt32).toNat % 32 = 31 from rfl,
      Nat.shiftRight_eq_div_pow, hF32ToNat]
    have : ((15 + Nat.log2 n + 112) * 8388608 + (w &&& 0x3ff).toNat * 8192) / 2 ^ 31 = 0 := by omega
    exact this
  have hF32Exp : ((f16ToF32Bits w >>> 23) &&& 0xff).toNat = 15 + Nat.log2 n + 112 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (23 : UInt32).toNat % 32 = 23 from rfl,
      Nat.shiftRight_eq_div_pow, show (0xff : UInt32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hF32ToNat]
    omega
  have hF32Frac : (f16ToF32Bits w &&& 0x7fffff).toNat = (w &&& 0x3ff).toNat * 8192 := by
    rw [UInt32.toNat_and, show (0x7fffff : UInt32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hF32ToNat]
    omega
  have hRoundTrip : f32ToF16 (f16ToF32Bits w) = w := by
    unfold f32ToF16
    rw [hF32Sign, hF32Exp, hF32Frac]
    have hSignF : ((0 : UInt32) == 1) = false := rfl
    have hE255 : ((15 + Nat.log2 n + 112) == 0xff) = false := beq_false_of_ne (by omega)
    have hNotGt : ¬ (15 + Nat.log2 n + 112 > 142) := by omega
    have hGe113 : 15 + Nat.log2 n + 112 ≥ 113 := by omega
    simp only [hSignF, hE255, hNotGt, hGe113, Bool.false_eq_true, ↓reduceIte, UInt16.zero_or]
    have hShr13 : ((w &&& 0x3ff).toNat * 8192) >>> 13 = (w &&& 0x3ff).toNat := by
      rw [Nat.shiftRight_eq_div_pow, show (2 ^ 13 : Nat) = 8192 from rfl, Nat.mul_div_cancel _ (by decide)]
    rw [hShr13]
    apply u16_eq_of_toNat
    rw [nat_toUInt16_toNat, show w.toNat = (15 + Nat.log2 n) * 1024 + (w &&& 0x3ff).toNat by
      dsimp only [w]; rw [hToNat, hFrac]]
    have hSub : 15 + Nat.log2 n + 112 - 112 = 15 + Nat.log2 n := by omega
    rw [hSub]
    exact Nat.mod_eq_of_lt (by omega)
  unfold F16Exact.ofReg
  rw [show f32ToF16 (f16ToF32Bits (natToF16Exact n)) = w from hRoundTrip]
  have hFinF : ((w &&& 0x7c00) == 0x7c00) = false := by
    rw [u16_and_7c00_eq_iff]; exact decide_eq_false (by omega)
  simp only [hFinF, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem w4_peChain_scale_one_natToF16Exact {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 2048) :
    evalDagUnaryOp (.peChain none none (some (natToF16Exact n))) f16PosOne = natToF16Exact n := by
  obtain ⟨_, hFracLt, _, hLt, hExp, hFrac, _⟩ := natToF16Exact_pos_bits h1 h2
  obtain ⟨_, _, hCan, _⟩ := natToF16Exact_finite_pos h2
  let w := natToF16Exact n
  have hwLt : w.toNat < 27648 := hLt
  have hwExp : ((w >>> 10) &&& 0x1f).toNat = 15 + Nat.log2 n := hExp
  have hwFracLt : (w &&& 0x3ff).toNat < 1024 := by dsimp only [w]; rw [hFrac]; exact hFracLt
  unfold evalDagUnaryOp peF16Chain chainApply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    (F16Exact.round11 (PeScalar.mul ⟨false, 1024, -10⟩ (F16Exact.ofReg (f16ToF32Bits w)))))) = w
  rw [w4_ofReg_f16ToF32Bits_natToF16Exact h1 h2]
  have hOfBitsW : F16Exact.ofBits w =
      ⟨false, 1024 + (w &&& 0x3ff).toNat, (((w >>> 10) &&& 0x1f).toNat : Int) - 25⟩ := by
    unfold F16Exact.ofBits
    have hExpNe0 : (((w >>> 10) &&& 0x1f).toNat == 0) = false := by
      rw [hwExp]; exact beq_false_of_ne (by omega)
    have hSignF : (w >>> 15 == 1) = false := by
      rw [w4_u16_shr15_eq_one_iff]; exact decide_eq_false (by omega)
    simp only [hExpNe0, Bool.false_eq_true, ↓reduceIte, hSignF]
  rw [hOfBitsW]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    (F16Exact.round11 ⟨false, 1024 * (1024 + (w &&& 0x3ff).toNat),
      -10 + ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)⟩))) = w
  have hStep : F16Exact.round11
      ⟨false, 1024 * (1024 + (w &&& 0x3ff).toNat),
       -10 + ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)⟩ =
      ⟨false, 1024 + (w &&& 0x3ff).toNat, (((w >>> 10) &&& 0x1f).toNat : Int) - 25⟩ := by
    let m := 1024 + (w &&& 0x3ff).toNat
    have hmRange : 1024 ≤ m ∧ m < 2048 := by omega
    have hMagEq : 1024 * m = m * 2 ^ 10 := Nat.mul_comm 1024 m
    have hMagNe : m * 2 ^ 10 ≠ 0 := by omega
    have hLog20 : Nat.log2 (m * 2 ^ 10) = 20 :=
      Nat.le_antisymm
        (Nat.le_of_lt_succ ((Nat.log2_lt hMagNe).mpr (by omega : m * 2 ^ 10 < 2 ^ 21)))
        ((Nat.le_log2 hMagNe).mpr (by omega : 2 ^ 20 ≤ m * 2 ^ 10))
    have hScale : scaleRna (m * 2 ^ 10) (10 - ((20 : Nat) : Int)) = m := by
      unfold scaleRna
      have hNeg : ¬ ((10 : Int) - ((20 : Nat) : Int) ≥ 0) := by omega
      have hK : (-((10 : Int) - ((20 : Nat) : Int))).toNat = 10 := by omega
      simp only [hNeg, ↓reduceIte, hK]
      have hPos : 0 < 2 ^ 10 := by decide
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos,
        Nat.div_eq_of_lt (by decide : 2 ^ 10 / 2 < 2 ^ 10), Nat.zero_add]
    unfold F16Exact.round11
    change (if (1024 * m == 0) = true then _ else _) = _
    rw [hMagEq]
    simp only [beq_false_of_ne hMagNe, Bool.false_eq_true, ↓reduceIte]
    rw [hLog20, hScale]
    have hExpEq : ∀ a : Int, -((10 : Nat) : Int) + (a - 25) + ((20 : Nat) : Int) - 10 = a - 25 :=
      fun a => by omega
    rw [hExpEq]
    have hNotTop : F16Exact.top.le ⟨false, m, (((w >>> 10) &&& 0x1f).toNat : Int) - 25⟩ = false := by
      unfold F16Exact.le F16Exact.top F16Exact.sigAt
      dsimp only
      have hMinEq : min (128 : Int) ((((w >>> 10) &&& 0x1f).toNat : Int) - 25) =
          (((w >>> 10) &&& 0x1f).toNat : Int) - 25 := by
        have : (((w >>> 10) &&& 0x1f).toNat : Int) - 25 ≤ 1 := by omega
        omega
      rw [hMinEq]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.toNat_zero, Int.pow_zero,
        Int.mul_one, Int.ofNat_one, Int.one_mul]
      have hExpGe : 127 ≤ ((128 : Int) - ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)).toNat := by omega
      have hPowGt : (2048 : Int) < (2 : Int) ^ ((128 : Int) - ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)).toNat := by
        have hNat : 2048 < 2 ^ ((128 : Int) - ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)).toNat :=
          show 2 ^ 11 < _ from Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
        have hInt : (2048 : Int) < ((2 ^ ((128 : Int) - ((((w >>> 10) &&& 0x1f).toNat : Int) - 25)).toNat : Nat) : Int) :=
          Int.ofNat_lt.mpr hNat
        rw [Int.natCast_pow] at hInt
        exact hInt
      exact decide_eq_false (by omega)
    rw [hNotTop]
    rfl
  rw [hStep, ← hOfBitsW]
  have hModLe : w.toNat % 32768 ≤ 31744 := by omega
  rw [w4_round16_ofBits_eq w hModLe, hCan, w4_round16_ofBits_eq w hModLe, hCan]

private theorem w4_argCandidate_math (selectLast : Bool) (axisDim idx : Nat) (v ext : UInt16)
    (hIdx : idx < axisDim) (hDim : axisDim ≤ 2048)
    (_hv : f16IsFinite v = true) (_hext : f16IsFinite ext = true) :
    evalWave4ArgCandidateFp16 selectLast axisDim v ext idx =
      if f16FiniteCmp v ext == .eq then natToF16Exact idx
      else if selectLast then f16NegOne else natToF16Exact axisDim := by
  unfold evalWave4ArgCandidateFp16
  dsimp only
  rw [w4_sign_peF16Binary_sub]
  obtain ⟨hIdxFin, hIdxLt, hIdxCan, _⟩ := natToF16Exact_finite_pos (by omega : idx ≤ 2048)
  obtain ⟨_, hDimLt, hDimCan, _⟩ := natToF16Exact_finite_pos hDim
  cases hCmp : f16FiniteCmp v ext with
  | eq =>
    have hAbs : peF16Unary .abs f16PosZero = f16PosZero := rfl
    have hMask : evalWave3OneMinusScalarFp16 f16PosZero = f16PosOne := rfl
    simp only [hAbs, hMask, beq_self_eq_true, ↓reduceIte]
    rw [w4_peF16Binary_mul_one_left _ hIdxFin hIdxCan, w4_peChain_scale_zero,
      w4_peF16Binary_add_zero_right _ (by omega) hIdxCan]
  | lt =>
    have hAbs : peF16Unary .abs f16NegOne = f16PosOne := rfl
    have hMask : evalWave3OneMinusScalarFp16 f16PosOne = f16PosZero := rfl
    simp only [hAbs, hMask]
    change peF16Binary .add (peF16Binary .mul f16PosZero (natToF16Exact idx))
      (evalDagUnaryOp (.peChain none none (some (if selectLast then f16NegOne else natToF16Exact axisDim))) f16PosOne) =
      if selectLast then f16NegOne else natToF16Exact axisDim
    rw [w4_peF16Binary_mul_zero_left]
    cases selectLast with
    | true => simp only [↓reduceIte]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [w4_peChain_scale_one_natToF16Exact (by omega) hDim,
        w4_peF16Binary_add_zero_left _ (by omega) hDimCan]
  | gt =>
    have hAbs : peF16Unary .abs f16PosOne = f16PosOne := rfl
    have hMask : evalWave3OneMinusScalarFp16 f16PosOne = f16PosZero := rfl
    simp only [hAbs, hMask]
    change peF16Binary .add (peF16Binary .mul f16PosZero (natToF16Exact idx))
      (evalDagUnaryOp (.peChain none none (some (if selectLast then f16NegOne else natToF16Exact axisDim))) f16PosOne) =
      if selectLast then f16NegOne else natToF16Exact axisDim
    rw [w4_peF16Binary_mul_zero_left]
    cases selectLast with
    | true => simp only [↓reduceIte]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [w4_peChain_scale_one_natToF16Exact (by omega) hDim,
        w4_peF16Binary_add_zero_left _ (by omega) hDimCan]

private theorem w4_f16Exact_le_iff_val24 (a b : UInt16) :
    (F16Exact.ofBits a).le (F16Exact.ofBits b) = decide (w4Val24 a ≤ w4Val24 b) := by
  unfold F16Exact.le w4Val24
  let ea := F16Exact.ofBits a
  let eb := F16Exact.ofBits b
  let e := min ea.exp eb.exp
  have hMin : (-24 : Int) ≤ e := Int.le_min.mpr ⟨w4_f16Exact_ofBits_exp_ge_neg24 a, w4_f16Exact_ofBits_exp_ge_neg24 b⟩
  have hSa := w4_sigAt_shift ea hMin (Int.min_le_left ..)
  have hSb := w4_sigAt_shift eb hMin (Int.min_le_right ..)
  have hPowPos : (0 : Int) < ((2 ^ (e - (-24 : Int)).toNat : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  change decide (ea.sigAt e ≤ eb.sigAt e) = decide (ea.sigAt (-24) ≤ eb.sigAt (-24))
  rw [hSa, hSb]
  by_cases hle : ea.sigAt e ≤ eb.sigAt e
  · rw [decide_eq_true hle, decide_eq_true (Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hPowPos))]
  · have hgt : eb.sigAt e < ea.sigAt e := by omega
    have hgt' : eb.sigAt e * ((2 ^ (e - (-24 : Int)).toNat : Nat) : Int) <
        ea.sigAt e * ((2 ^ (e - (-24 : Int)).toNat : Nat) : Int) :=
      Int.mul_lt_mul_of_pos_right hgt hPowPos
    rw [decide_eq_false hle, decide_eq_false (by omega)]

private theorem w4_f16Ord_neNorm_le_iff_val24 (a b : UInt16)
    (ha : f16IsFinite a = true) (hb : f16IsFinite b = true) :
    f16Ord (neNorm a) ≤ f16Ord (neNorm b) ↔ w4Val24 a ≤ w4Val24 b := by
  have hOrd : ∀ u : UInt16, f16IsFinite u = true →
      f16Ord (neNorm u) = if 32768 ≤ u.toNat then -((u.toNat % 32768 : Nat) : Int) else ((u.toNat % 32768 : Nat) : Int) := by
    intro u hu
    have hModLt := (w4_f16IsFinite_iff_mod u).mp hu
    by_cases hNeg0 : u = 0x8000
    · subst hNeg0; rfl
    · have hFinNe : (u &&& 0x7c00) ≠ 0x7c00 := fun heq => by
        have hiff := u16_and_7c00_eq_iff u; rw [beq_iff_eq.mpr heq] at hiff
        have := of_decide_eq_true hiff.symm; omega
      rw [neNorm_of_fin_ne_negZero hFinNe hNeg0]
      unfold f16Ord; rw [u16_and_7fff_toNat, w4_u16_and_8000_bne_iff]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs]
  rw [hOrd a ha, hOrd b hb, w4Val24_eq a, w4Val24_eq b]
  have hMagPos : ∀ u : UInt16, 0 < u.toNat % 32768 → 0 < w4Mag24 u := fun u h => by
    have hne := mt (w4Mag24_eq_zero_iff u).mp (by omega); omega
  have hMag0 : ∀ u : UInt16, u.toNat % 32768 = 0 → w4Mag24 u = 0 := fun u h =>
    (w4Mag24_eq_zero_iff u).mpr h
  have hMagLe : ∀ u v : UInt16, u.toNat % 32768 ≤ v.toNat % 32768 ↔ w4Mag24 u ≤ w4Mag24 v := by
    intro u v
    constructor
    · intro hle
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · unfold w4Mag24
        have h1 : u.toNat % 1024 = v.toNat % 1024 := by omega
        rw [heq, h1]; exact Nat.le_refl _
      · exact Nat.le_of_lt (w4Mag24_strictMono (by rw [u16_and_7fff_toNat, u16_and_7fff_toNat]; exact hlt))
    · intro hle
      exact Nat.le_of_not_lt fun hlt => by
        have := w4Mag24_strictMono (a := v) (b := u) (by rw [u16_and_7fff_toNat, u16_and_7fff_toNat]; exact hlt)
        omega
  by_cases hsa : 32768 ≤ a.toNat <;> by_cases hsb : 32768 ≤ b.toNat
  · simp only [hsa, hsb, ↓reduceIte]; have := hMagLe b a; omega
  · simp only [hsa, hsb, ↓reduceIte]; omega
  · simp only [hsa, hsb, ↓reduceIte]
    by_cases ha0 : a.toNat % 32768 = 0 <;> by_cases hb0 : b.toNat % 32768 = 0
    · rw [ha0, hb0, hMag0 a ha0, hMag0 b hb0]
    · have := hMagPos b (by omega); rw [ha0, hMag0 a ha0]; omega
    · have := hMagPos a (by omega); rw [hb0, hMag0 b hb0]; omega
    · have := hMagPos a (by omega); have := hMagPos b (by omega); omega
  · simp only [hsa, hsb, ↓reduceIte]; have := hMagLe a b; omega

private theorem w4_f16CanonZero_props (u : UInt16) (hu : f16IsFinite u = true) :
    f16IsFinite (f16CanonZero u) = true ∧ w4Val24 (f16CanonZero u) = w4Val24 u := by
  unfold f16CanonZero
  cases hz : f16IsZero u with
  | false => exact ⟨by simp [hu], by simp⟩
  | true =>
    simp only [↓reduceIte]
    have h0 := (w4_f16IsZero_iff_mod u).mp hz
    have hm0 := (w4Mag24_eq_zero_iff u).mpr h0
    refine ⟨rfl, ?_⟩
    rw [w4Val24_eq u, hm0]
    split <;> rfl

private theorem w4_neNorm_props (u : UInt16) (hu : f16IsFinite u = true) :
    f16IsFinite (neNorm u) = true ∧ w4Val24 (neNorm u) = w4Val24 u := by
  by_cases hNeg0 : u = 0x8000
  · subst hNeg0; exact ⟨rfl, rfl⟩
  · have hModLt := (w4_f16IsFinite_iff_mod u).mp hu
    have hFinNe : (u &&& 0x7c00) ≠ 0x7c00 := fun heq => by
      have hiff := u16_and_7c00_eq_iff u; rw [beq_iff_eq.mpr heq] at hiff
      have := of_decide_eq_true hiff.symm; omega
    rw [neNorm_of_fin_ne_negZero hFinNe hNeg0]
    exact ⟨hu, rfl⟩

private theorem w4_peSliceExt_spec (isMax : Bool) (ys : List UInt16)
    (hLen : 1 ≤ ys.length) (hFin : ∀ v ∈ ys, f16IsFinite v = true) :
    ∃ k < ys.length,
      evalWave4PeSliceExt isMax ys = f16CanonZero (ys.getD k 0x0000) ∧
      f16IsFinite (evalWave4PeSliceExt isMax ys) = true ∧
      (∀ j < ys.length,
        if isMax then w4Val24 (ys.getD j 0x0000) ≤ w4Val24 (evalWave4PeSliceExt isMax ys)
        else w4Val24 (evalWave4PeSliceExt isMax ys) ≤ w4Val24 (ys.getD j 0x0000)) := by
  have hRed : (peReduceKindOf (if isMax then .max else .min) ys.length 0).reducer =
      if isMax then 2 else 3 := by
    cases isMax <;> rfl
  have hCond : ((peReduceKindOf (if isMax then .max else .min) ys.length 0).reducer == 2 ||
      (peReduceKindOf (if isMax then .max else .min) ys.length 0).reducer == 3) = true := by
    rw [hRed]; cases isMax <;> rfl
  have hIsMaxEq : ((peReduceKindOf (if isMax then .max else .min) ys.length 0).reducer == 2) = isMax := by
    rw [hRed]; cases isMax <;> rfl
  let step : Option F16Exact → Nat → Option F16Exact := fun acc i =>
    let v := F16Exact.ofBits (ys.getD i 0x0000)
    match acc with
    | none => some v
    | some cur => some (if isMax then (if cur.le v then v else cur) else (if v.le cur then v else cur))
  have hUnfold : evalWave4PeSliceExt isMax ys =
      match (List.range ys.length).foldl step none with
      | none => 0x0000
      | some best => F16Exact.round16 best := by
    unfold evalWave4PeSliceExt evalPeReduceCell
    rw [hCond, hIsMaxEq]
    simp only [↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  have hFold : ∀ m : Nat, 1 ≤ m → m ≤ ys.length →
      ∃ k < m, (List.range m).foldl step none = some (F16Exact.ofBits (ys.getD k 0x0000)) ∧
        (∀ j < m, if isMax then w4Val24 (ys.getD j 0x0000) ≤ w4Val24 (ys.getD k 0x0000)
                  else w4Val24 (ys.getD k 0x0000) ≤ w4Val24 (ys.getD j 0x0000)) := by
    intro m hm1 hmLe
    induction m with
    | zero => omega
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases r with
      | zero =>
        refine ⟨0, by omega, rfl, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; cases isMax <;> exact Int.le_refl _
      | succ r' =>
        obtain ⟨k, hkLt, hAcc, hDom⟩ := ih (by omega) (by omega)
        rw [hAcc]
        dsimp only [step]
        cases isMax with
        | true =>
          simp only [↓reduceIte, w4_f16Exact_le_iff_val24]
          by_cases hle : w4Val24 (ys.getD k 0x0000) ≤ w4Val24 (ys.getD (r' + 1) 0x0000)
          · simp only [decide_eq_true hle, ↓reduceIte]
            refine ⟨r' + 1, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact Int.le_trans (hDom j hjr) hle
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_refl _
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
            refine ⟨k, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact hDom j hjr
            · have : j = r' + 1 := by omega
              subst this; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, w4_f16Exact_le_iff_val24]
          by_cases hle : w4Val24 (ys.getD (r' + 1) 0x0000) ≤ w4Val24 (ys.getD k 0x0000)
          · simp only [decide_eq_true hle, ↓reduceIte]
            refine ⟨r' + 1, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact Int.le_trans hle (hDom j hjr)
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_refl _
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
            refine ⟨k, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact hDom j hjr
            · have : j = r' + 1 := by omega
              subst this; omega
  obtain ⟨k, hkLt, hRes, hDom⟩ := hFold ys.length hLen (Nat.le_refl _)
  rw [hUnfold, hRes]
  dsimp only
  have hkMem : ys.getD k 0x0000 ∈ ys := by
    rw [w4_list_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
  have hkFin : f16IsFinite (ys.getD k 0x0000) = true := hFin _ hkMem
  have hkLe : (ys.getD k 0x0000).toNat % 32768 ≤ 31744 :=
    Nat.le_of_lt ((w4_f16IsFinite_iff_mod _).mp hkFin)
  have hRound := w4_round16_ofBits_eq (ys.getD k 0x0000) hkLe
  obtain ⟨hCanFin, hCanVal⟩ := w4_f16CanonZero_props _ hkFin
  refine ⟨k, hkLt, hRound, by rw [hRound]; exact hCanFin, fun j hj => ?_⟩
  rw [hRound, hCanVal]; exact hDom j hj

private theorem w4_neSliceExt_spec (isMax : Bool) (ys : List UInt16)
    (hLen : 1 ≤ ys.length) (hFin : ∀ v ∈ ys, f16IsFinite v = true) :
    ∃ k < ys.length,
      evalWave4NeSliceExt isMax ys = neNorm (ys.getD k 0x0000) ∧
      f16IsFinite (evalWave4NeSliceExt isMax ys) = true ∧
      (∀ j < ys.length,
        if isMax then w4Val24 (ys.getD j 0x0000) ≤ w4Val24 (evalWave4NeSliceExt isMax ys)
        else w4Val24 (evalWave4NeSliceExt isMax ys) ≤ w4Val24 (ys.getD j 0x0000)) := by
  have hGetFin : ∀ i < ys.length, f16IsFinite (ys.getD i 0x0000) = true := fun i hi => by
    rw [w4_list_getD_eq_getElem _ _ _ hi]; exact hFin _ (List.getElem_mem hi)
  cases isMax with
  | true =>
    let step : Option UInt16 → Nat → Option UInt16 := fun acc ch =>
      let v := neNorm (ys.getD ch 0x0000)
      match acc with
      | none => some v
      | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
    have hFold : ∀ m : Nat, 1 ≤ m → m ≤ ys.length →
        ∃ k < m, (List.range m).foldl step none = some (neNorm (ys.getD k 0x0000)) ∧
          (∀ j < m, w4Val24 (ys.getD j 0x0000) ≤ w4Val24 (ys.getD k 0x0000)) := by
      intro m hm1 hmLe
      induction m with
      | zero => omega
      | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases r with
        | zero =>
          refine ⟨0, by omega, rfl, fun j hj => ?_⟩
          have : j = 0 := by omega
          subst this; exact Int.le_refl _
        | succ r' =>
          obtain ⟨k, hkLt, hAcc, hDom⟩ := ih (by omega) (by omega)
          rw [hAcc]; dsimp only [step]
          have hIff := w4_f16Ord_neNorm_le_iff_val24 (ys.getD k 0x0000) (ys.getD (r' + 1) 0x0000)
            (hGetFin k (by omega)) (hGetFin (r' + 1) (by omega))
          by_cases hge : f16Ord (neNorm (ys.getD (r' + 1) 0x0000)) ≥ f16Ord (neNorm (ys.getD k 0x0000))
          · simp only [hge, ↓reduceIte]
            have hleVal : w4Val24 (ys.getD k 0x0000) ≤ w4Val24 (ys.getD (r' + 1) 0x0000) := hIff.mp hge
            refine ⟨r' + 1, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact Int.le_trans (hDom j hjr) hleVal
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_refl _
          · simp only [hge, ↓reduceIte]
            have hgtVal : w4Val24 (ys.getD (r' + 1) 0x0000) < w4Val24 (ys.getD k 0x0000) := by
              have : ¬ (w4Val24 (ys.getD k 0x0000) ≤ w4Val24 (ys.getD (r' + 1) 0x0000)) :=
                fun h => hge (hIff.mpr h)
              omega
            refine ⟨k, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact hDom j hjr
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_of_lt hgtVal
    obtain ⟨k, hkLt, hRes, hDom⟩ := hFold ys.length hLen (Nat.le_refl _)
    have hUnfold : evalWave4NeSliceExt true ys = ((List.range ys.length).foldl step none).getD 0x0000 := rfl
    rw [hUnfold, hRes]
    obtain ⟨hNFin, hNVal⟩ := w4_neNorm_props _ (hGetFin k hkLt)
    exact ⟨k, hkLt, rfl, hNFin, fun j hj => by simp only [Option.getD, hNVal]; exact hDom j hj⟩
  | false =>
    let step : Option UInt16 → Nat → Option UInt16 := fun acc ch =>
      let v := neNorm (ys.getD ch 0x0000)
      match acc with
      | none => some v
      | some cur => some (if f16Ord v ≤ f16Ord cur then v else cur)
    have hFold : ∀ m : Nat, 1 ≤ m → m ≤ ys.length →
        ∃ k < m, (List.range m).foldl step none = some (neNorm (ys.getD k 0x0000)) ∧
          (∀ j < m, w4Val24 (ys.getD k 0x0000) ≤ w4Val24 (ys.getD j 0x0000)) := by
      intro m hm1 hmLe
      induction m with
      | zero => omega
      | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases r with
        | zero =>
          refine ⟨0, by omega, rfl, fun j hj => ?_⟩
          have : j = 0 := by omega
          subst this; exact Int.le_refl _
        | succ r' =>
          obtain ⟨k, hkLt, hAcc, hDom⟩ := ih (by omega) (by omega)
          rw [hAcc]; dsimp only [step]
          have hIff := w4_f16Ord_neNorm_le_iff_val24 (ys.getD (r' + 1) 0x0000) (ys.getD k 0x0000)
            (hGetFin (r' + 1) (by omega)) (hGetFin k (by omega))
          by_cases hle : f16Ord (neNorm (ys.getD (r' + 1) 0x0000)) ≤ f16Ord (neNorm (ys.getD k 0x0000))
          · simp only [hle, ↓reduceIte]
            have hleVal : w4Val24 (ys.getD (r' + 1) 0x0000) ≤ w4Val24 (ys.getD k 0x0000) := hIff.mp hle
            refine ⟨r' + 1, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact Int.le_trans hleVal (hDom j hjr)
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_refl _
          · simp only [hle, ↓reduceIte]
            have hgtVal : w4Val24 (ys.getD k 0x0000) < w4Val24 (ys.getD (r' + 1) 0x0000) := by
              have : ¬ (w4Val24 (ys.getD (r' + 1) 0x0000) ≤ w4Val24 (ys.getD k 0x0000)) :=
                fun h => hle (hIff.mpr h)
              omega
            refine ⟨k, by omega, rfl, fun j hj => ?_⟩
            by_cases hjr : j < r' + 1
            · exact hDom j hjr
            · have : j = r' + 1 := by omega
              subst this; exact Int.le_of_lt hgtVal
    obtain ⟨k, hkLt, hRes, hDom⟩ := hFold ys.length hLen (Nat.le_refl _)
    have hUnfold : evalWave4NeSliceExt false ys = ((List.range ys.length).foldl step none).getD 0x0000 := rfl
    rw [hUnfold, hRes]
    obtain ⟨hNFin, hNVal⟩ := w4_neNorm_props _ (hGetFin k hkLt)
    exact ⟨k, hkLt, rfl, hNFin, fun j hj => by simp only [Option.getD, hNVal]; exact hDom j hj⟩

private theorem w4_exists_mathArgExtremumIdx (isMax selectLast : Bool) (xs : List UInt16)
    (hLen : 1 ≤ xs.length) :
    ∃ bestIdx : Nat, IsMathArgExtremumIdx isMax selectLast xs bestIdx := by
  have hPrefix : ∀ m : Nat, 1 ≤ m → m ≤ xs.length →
      ∃ b < m,
        (∀ j < m, if isMax then w4Val24 (xs.getD j 0x0000) ≤ w4Val24 (xs.getD b 0x0000)
                  else w4Val24 (xs.getD b 0x0000) ≤ w4Val24 (xs.getD j 0x0000)) ∧
        (selectLast = false → ∀ j < m, j < b → w4Val24 (xs.getD j 0x0000) ≠ w4Val24 (xs.getD b 0x0000)) ∧
        (selectLast = true → ∀ j < m, b < j → w4Val24 (xs.getD j 0x0000) ≠ w4Val24 (xs.getD b 0x0000)) := by
    intro m hm1 hmLe
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        refine ⟨0, by omega, fun j hj => ?_, fun _ j _ hlt => by omega, fun _ j hj hgt => by omega⟩
        have : j = 0 := by omega
        subst this; cases isMax <;> exact Int.le_refl _
      | succ r' =>
        obtain ⟨b, hbLt, hDom, hFirst, hLast⟩ := ih (by omega) (by omega)
        cases isMax with
        | true =>
          simp only [↓reduceIte] at hDom ⊢
          cases selectLast with
          | true =>
            by_cases hle : w4Val24 (xs.getD b 0x0000) ≤ w4Val24 (xs.getD (r' + 1) 0x0000)
            · refine ⟨r' + 1, by omega, fun j hj => ?_, fun h => Bool.noConfusion h, fun _ j hj hgt => by omega⟩
              by_cases hjr : j < r' + 1
              · exact Int.le_trans (hDom j hjr) hle
              · have : j = r' + 1 := by omega
                subst this; exact Int.le_refl _
            · refine ⟨b, by omega, fun j hj => ?_, fun h => Bool.noConfusion h, fun _ j hj hgt => ?_⟩
              · by_cases hjr : j < r' + 1
                · exact hDom j hjr
                · have : j = r' + 1 := by omega
                  subst this; omega
              · by_cases hjr : j < r' + 1
                · exact hLast rfl j hjr hgt
                · have : j = r' + 1 := by omega
                  subst this; omega
          | false =>
            by_cases hlt : w4Val24 (xs.getD b 0x0000) < w4Val24 (xs.getD (r' + 1) 0x0000)
            · refine ⟨r' + 1, by omega, fun j hj => ?_, fun _ j hj hltj => ?_, fun h => Bool.noConfusion h⟩
              · by_cases hjr : j < r' + 1
                · exact Int.le_trans (hDom j hjr) (Int.le_of_lt hlt)
                · have : j = r' + 1 := by omega
                  subst this; exact Int.le_refl _
              · have hjr : j < r' + 1 := by omega
                have := hDom j hjr; omega
            · refine ⟨b, by omega, fun j hj => ?_, fun _ j hj hltj => ?_, fun h => Bool.noConfusion h⟩
              · by_cases hjr : j < r' + 1
                · exact hDom j hjr
                · have : j = r' + 1 := by omega
                  subst this; omega
              · exact hFirst rfl j (by omega) hltj
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hDom ⊢
          cases selectLast with
          | true =>
            by_cases hle : w4Val24 (xs.getD (r' + 1) 0x0000) ≤ w4Val24 (xs.getD b 0x0000)
            · refine ⟨r' + 1, by omega, fun j hj => ?_, fun h => Bool.noConfusion h, fun _ j hj hgt => by omega⟩
              by_cases hjr : j < r' + 1
              · exact Int.le_trans hle (hDom j hjr)
              · have : j = r' + 1 := by omega
                subst this; exact Int.le_refl _
            · refine ⟨b, by omega, fun j hj => ?_, fun h => Bool.noConfusion h, fun _ j hj hgt => ?_⟩
              · by_cases hjr : j < r' + 1
                · exact hDom j hjr
                · have : j = r' + 1 := by omega
                  subst this; omega
              · by_cases hjr : j < r' + 1
                · exact hLast rfl j hjr hgt
                · have : j = r' + 1 := by omega
                  subst this; omega
          | false =>
            by_cases hlt : w4Val24 (xs.getD (r' + 1) 0x0000) < w4Val24 (xs.getD b 0x0000)
            · refine ⟨r' + 1, by omega, fun j hj => ?_, fun _ j hj hltj => ?_, fun h => Bool.noConfusion h⟩
              · by_cases hjr : j < r' + 1
                · exact Int.le_trans (Int.le_of_lt hlt) (hDom j hjr)
                · have : j = r' + 1 := by omega
                  subst this; exact Int.le_refl _
              · have hjr : j < r' + 1 := by omega
                have := hDom j hjr; omega
            · refine ⟨b, by omega, fun j hj => ?_, fun _ j hj hltj => ?_, fun h => Bool.noConfusion h⟩
              · by_cases hjr : j < r' + 1
                · exact hDom j hjr
                · have : j = r' + 1 := by omega
                  subst this; omega
              · exact hFirst rfl j (by omega) hltj
  obtain ⟨b, hbLt, hDom, hFirst, hLast⟩ := hPrefix xs.length hLen (Nat.le_refl _)
  refine ⟨b, hbLt, ?_, ?_, ?_⟩
  · intro j hj
    have hdj := hDom j hj
    rw [w4_list_getD_eq_getElem _ _ _ hj, w4_list_getD_eq_getElem _ _ _ hbLt] at hdj
    rw [w4_f16FiniteCmp_eq_compare_val24]
    cases isMax with
    | true =>
      simp only [↓reduceIte] at hdj ⊢
      intro hgt
      rcases Int.lt_trichotomy (w4Val24 xs[j]) (w4Val24 xs[b]) with hlt | heq | hgt'
      · rw [w4_cmp_int_lt hlt] at hgt; cases hgt
      · rw [w4_cmp_int_eq heq] at hgt; cases hgt
      · omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdj ⊢
      intro hlt
      rcases Int.lt_trichotomy (w4Val24 xs[j]) (w4Val24 xs[b]) with hlt' | heq | hgt
      · omega
      · rw [w4_cmp_int_eq heq] at hlt; cases hlt
      · rw [w4_cmp_int_gt hgt] at hlt; cases hlt
  · intro hSel j hj hlt
    have hne := hFirst hSel j hj hlt
    rw [w4_list_getD_eq_getElem _ _ _ hj, w4_list_getD_eq_getElem _ _ _ hbLt] at hne
    rw [w4_f16FiniteCmp_eq_compare_val24]
    intro heq
    rcases Int.lt_trichotomy (w4Val24 xs[j]) (w4Val24 xs[b]) with hlt' | heq' | hgt
    · rw [w4_cmp_int_lt hlt'] at heq; cases heq
    · exact hne heq'
    · rw [w4_cmp_int_gt hgt] at heq; cases heq
  · intro hSel j hj hgt
    have hne := hLast hSel j hj hgt
    rw [w4_list_getD_eq_getElem _ _ _ hj, w4_list_getD_eq_getElem _ _ _ hbLt] at hne
    rw [w4_f16FiniteCmp_eq_compare_val24]
    intro heq
    rcases Int.lt_trichotomy (w4Val24 xs[j]) (w4Val24 xs[b]) with hlt' | heq' | hgt'
    · rw [w4_cmp_int_lt hlt'] at heq; cases heq
    · exact hne heq'
    · rw [w4_cmp_int_gt hgt'] at heq; cases heq

private theorem w4_argCand_list_props (isMax selectLast : Bool) (xs : List UInt16)
    (bestIdx : Nat) (ext : UInt16)
    (hLen : 1 ≤ xs.length) (hMax : xs.length ≤ 2048)
    (hFin : ∀ v ∈ xs, f16IsFinite v = true)
    (hExtFin : f16IsFinite ext = true)
    (hBest : IsMathArgExtremumIdx isMax selectLast xs bestIdx)
    (hExtEq : w4Val24 ext = w4Val24 (xs[bestIdx]'hBest.1)) :
    let cands := (List.range xs.length).map fun i =>
      evalWave4ArgCandidateFp16 selectLast xs.length (xs.getD i 0x0000) ext i
    cands.length = xs.length ∧
    (∀ w ∈ cands, f16IsFinite w = true) ∧
    cands.getD bestIdx 0x0000 = natToF16Exact bestIdx ∧
    (∀ j < cands.length,
      if selectLast then w4Val24 (cands.getD j 0x0000) ≤ w4Val24 (natToF16Exact bestIdx)
      else w4Val24 (natToF16Exact bestIdx) ≤ w4Val24 (cands.getD j 0x0000)) ∧
    (∀ k < cands.length,
      w4Val24 (cands.getD k 0x0000) = w4Val24 (natToF16Exact bestIdx) →
      cands.getD k 0x0000 = natToF16Exact bestIdx) := by
  intro cands
  obtain ⟨hbLt, _, hFirst, hLast⟩ := hBest
  have hcLen : cands.length = xs.length := by simp [cands]
  have hElem : ∀ i (hi : i < xs.length),
      cands.getD i 0x0000 =
        if f16FiniteCmp xs[i] ext == .eq then natToF16Exact i
        else if selectLast then f16NegOne else natToF16Exact xs.length := by
    intro i hi
    have hiC : i < cands.length := by omega
    rw [w4_list_getD_eq_getElem _ _ _ hiC]
    simp only [cands, List.getElem_map, List.getElem_range]
    rw [w4_list_getD_eq_getElem _ _ _ hi]
    exact w4_argCandidate_math selectLast xs.length i xs[i] ext hi hMax
      (hFin _ (List.getElem_mem hi)) hExtFin
  have hEqBest : f16FiniteCmp xs[bestIdx] ext = .eq := by
    rw [w4_f16FiniteCmp_eq_compare_val24, hExtEq, w4_cmp_int_eq rfl]
  have hAtBest : cands.getD bestIdx 0x0000 = natToF16Exact bestIdx := by
    rw [hElem bestIdx hbLt, hEqBest]; rfl
  have hCandFin : ∀ w ∈ cands, f16IsFinite w = true := by
    intro w hw
    rw [List.mem_iff_getElem] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hiX : i < xs.length := by omega
    have hE := hElem i hiX
    rw [w4_list_getD_eq_getElem _ _ _ hi] at hE
    rw [hE]
    split
    · exact (natToF16Exact_finite_pos (by omega)).1
    · cases selectLast with
      | true => simp only [↓reduceIte]; rfl
      | false => exact (natToF16Exact_finite_pos hMax).1
  have hNegOneVal : w4Val24 f16NegOne = -16777216 := rfl
  have hDom : ∀ j < cands.length,
      if selectLast then w4Val24 (cands.getD j 0x0000) ≤ w4Val24 (natToF16Exact bestIdx)
      else w4Val24 (natToF16Exact bestIdx) ≤ w4Val24 (cands.getD j 0x0000) := by
    intro j hj
    have hjX : j < xs.length := by omega
    rw [hElem j hjX]
    cases hCmp : f16FiniteCmp xs[j] ext with
    | eq =>
      simp only [beq_self_eq_true, ↓reduceIte]
      have hSame : f16FiniteCmp xs[j] xs[bestIdx] = .eq := by
        rw [w4_f16FiniteCmp_eq_compare_val24, ← hExtEq, ← w4_f16FiniteCmp_eq_compare_val24]; exact hCmp
      rw [w4Val24_natToF16Exact (by omega), w4Val24_natToF16Exact (by omega)]
      cases selectLast with
      | true =>
        simp only [↓reduceIte]
        have hNotGt : ¬ (bestIdx < j) := fun hgt => hLast rfl j hjX hgt hSame
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (j < bestIdx) := fun hlt => hFirst rfl j hjX hlt hSame
        omega
    | lt =>
      simp only [show (Ordering.lt == Ordering.eq) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases selectLast with
      | true =>
        simp only [↓reduceIte]
        rw [hNegOneVal, w4Val24_natToF16Exact (by omega : bestIdx ≤ 2048)]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [w4Val24_natToF16Exact (by omega : bestIdx ≤ 2048), w4Val24_natToF16Exact hMax]; omega
    | gt =>
      simp only [show (Ordering.gt == Ordering.eq) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases selectLast with
      | true =>
        simp only [↓reduceIte]
        rw [hNegOneVal, w4Val24_natToF16Exact (by omega : bestIdx ≤ 2048)]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [w4Val24_natToF16Exact (by omega : bestIdx ≤ 2048), w4Val24_natToF16Exact hMax]; omega
  have hUniq : ∀ k < cands.length,
      w4Val24 (cands.getD k 0x0000) = w4Val24 (natToF16Exact bestIdx) →
      cands.getD k 0x0000 = natToF16Exact bestIdx := by
    intro k hk hValEq
    have hkX : k < xs.length := by omega
    rw [hElem k hkX] at hValEq ⊢
    rw [w4Val24_natToF16Exact (by omega)] at hValEq
    split at hValEq
    · next hEq =>
      simp only [hEq, ↓reduceIte]
      rw [w4Val24_natToF16Exact (by omega)] at hValEq
      have hkEq : k = bestIdx := by omega
      subst hkEq; rfl
    · next hNe =>
      cases selectLast with
      | true => simp only [↓reduceIte, hNegOneVal] at hValEq; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, w4Val24_natToF16Exact hMax] at hValEq; omega
  exact ⟨hcLen, hCandFin, hAtBest, hDom, hUniq⟩

/-- Frozen Spec 10: Independent finite-FP16 mathematical correctness of the `ArgMax`/`ArgMin`
    candidate gadget and full-slice extremum + tie-breaking reduction over BOTH hardware reducers
    (`evalPeReduceCell` and `evalNeChannelReducePixel`). -/
theorem wave4_argMaxMin_math : Vane.Spec.S_wave4_argMaxMin_math := by
  refine ⟨w4_argCandidate_math, ?_⟩
  intro isMax selectLast xs hLen hMax hFin
  obtain ⟨bestIdx, hBest⟩ := w4_exists_mathArgExtremumIdx isMax selectLast xs hLen
  have hbLt : bestIdx < xs.length := hBest.1
  obtain ⟨_, _, hBestCan, hBestNorm⟩ := natToF16Exact_finite_pos (by omega : bestIdx ≤ 2048)
  refine ⟨bestIdx, hBest, ?_, ?_⟩
  · -- PE reducer (`evalPeReduceCell`)
    obtain ⟨k1, hk1Lt, hExtEqPe, hExtFin, hExtDom⟩ := w4_peSliceExt_spec isMax xs hLen hFin
    have hExtEq : w4Val24 (evalWave4PeSliceExt isMax xs) = w4Val24 xs[bestIdx] := by
      have h1 := hExtDom bestIdx hbLt
      rw [w4_list_getD_eq_getElem _ _ _ hbLt] at h1
      have h2 := hBest.2.1 k1 hk1Lt
      have hExtVal : w4Val24 (evalWave4PeSliceExt isMax xs) = w4Val24 xs[k1] := by
        rw [hExtEqPe, w4_list_getD_eq_getElem _ _ _ hk1Lt]
        exact (w4_f16CanonZero_props _ (hFin _ (List.getElem_mem hk1Lt))).2
      rw [w4_f16FiniteCmp_eq_compare_val24] at h2
      cases isMax with
      | true =>
        simp only [↓reduceIte] at h1 h2
        have hLeB : w4Val24 xs[k1] ≤ w4Val24 xs[bestIdx] :=
          Int.not_lt.mp fun hgt => h2 (w4_cmp_int_gt hgt)
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        have hGeB : w4Val24 xs[bestIdx] ≤ w4Val24 xs[k1] :=
          Int.not_lt.mp fun hlt => h2 (w4_cmp_int_lt hlt)
        omega
    obtain ⟨hcLen, hcFin, hAtBest, hcDom, hcUniq⟩ :=
      w4_argCand_list_props isMax selectLast xs bestIdx (evalWave4PeSliceExt isMax xs)
        hLen hMax hFin hExtFin hBest hExtEq
    let cands := (List.range xs.length).map fun i =>
      evalWave4ArgCandidateFp16 selectLast xs.length (xs.getD i 0x0000) (evalWave4PeSliceExt isMax xs) i
    have hcLen' : cands.length = xs.length := hcLen
    obtain ⟨k2, hk2Lt, hResEq, _, hResDom⟩ := w4_peSliceExt_spec selectLast cands (by omega) hcFin
    have hValTie : w4Val24 (cands.getD k2 0x0000) = w4Val24 (natToF16Exact bestIdx) := by
      have h1 := hResDom bestIdx (by omega)
      rw [hAtBest] at h1
      have h2 : if selectLast then w4Val24 (cands.getD k2 0x0000) ≤ w4Val24 (natToF16Exact bestIdx)
                else w4Val24 (natToF16Exact bestIdx) ≤ w4Val24 (cands.getD k2 0x0000) := hcDom k2 hk2Lt
      have hk2Fin : f16IsFinite (cands.getD k2 0x0000) = true := by
        rw [w4_list_getD_eq_getElem _ _ _ hk2Lt]; exact hcFin _ (List.getElem_mem hk2Lt)
      have hResVal : w4Val24 (evalWave4PeSliceExt selectLast cands) = w4Val24 (cands.getD k2 0x0000) := by
        rw [hResEq]; exact (w4_f16CanonZero_props _ hk2Fin).2
      rw [hResVal] at h1
      cases selectLast <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 <;> omega
    have hk2Eq := hcUniq k2 hk2Lt hValTie
    change evalWave4PeSliceExt selectLast cands = natToF16Exact bestIdx
    rw [hResEq, hk2Eq, hBestCan]
  · -- NE channel reducer (`evalNeChannelReducePixel`)
    obtain ⟨k1, hk1Lt, hExtEqNe, hExtFin, hExtDom⟩ := w4_neSliceExt_spec isMax xs hLen hFin
    have hExtEq : w4Val24 (evalWave4NeSliceExt isMax xs) = w4Val24 xs[bestIdx] := by
      have h1 := hExtDom bestIdx hbLt
      rw [w4_list_getD_eq_getElem _ _ _ hbLt] at h1
      have h2 := hBest.2.1 k1 hk1Lt
      have hExtVal : w4Val24 (evalWave4NeSliceExt isMax xs) = w4Val24 xs[k1] := by
        rw [hExtEqNe, w4_list_getD_eq_getElem _ _ _ hk1Lt]
        exact (w4_neNorm_props _ (hFin _ (List.getElem_mem hk1Lt))).2
      rw [w4_f16FiniteCmp_eq_compare_val24] at h2
      cases isMax with
      | true =>
        simp only [↓reduceIte] at h1 h2
        have hLeB : w4Val24 xs[k1] ≤ w4Val24 xs[bestIdx] :=
          Int.not_lt.mp fun hgt => h2 (w4_cmp_int_gt hgt)
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        have hGeB : w4Val24 xs[bestIdx] ≤ w4Val24 xs[k1] :=
          Int.not_lt.mp fun hlt => h2 (w4_cmp_int_lt hlt)
        omega
    obtain ⟨hcLen, hcFin, hAtBest, hcDom, hcUniq⟩ :=
      w4_argCand_list_props isMax selectLast xs bestIdx (evalWave4NeSliceExt isMax xs)
        hLen hMax hFin hExtFin hBest hExtEq
    let cands := (List.range xs.length).map fun i =>
      evalWave4ArgCandidateFp16 selectLast xs.length (xs.getD i 0x0000) (evalWave4NeSliceExt isMax xs) i
    have hcLen' : cands.length = xs.length := hcLen
    obtain ⟨k2, hk2Lt, hResEq, _, hResDom⟩ := w4_neSliceExt_spec selectLast cands (by omega) hcFin
    have hValTie : w4Val24 (cands.getD k2 0x0000) = w4Val24 (natToF16Exact bestIdx) := by
      have h1 := hResDom bestIdx (by omega)
      rw [hAtBest] at h1
      have h2 : if selectLast then w4Val24 (cands.getD k2 0x0000) ≤ w4Val24 (natToF16Exact bestIdx)
                else w4Val24 (natToF16Exact bestIdx) ≤ w4Val24 (cands.getD k2 0x0000) := hcDom k2 hk2Lt
      have hk2Fin : f16IsFinite (cands.getD k2 0x0000) = true := by
        rw [w4_list_getD_eq_getElem _ _ _ hk2Lt]; exact hcFin _ (List.getElem_mem hk2Lt)
      have hResVal : w4Val24 (evalWave4NeSliceExt selectLast cands) = w4Val24 (cands.getD k2 0x0000) := by
        rw [hResEq]; exact (w4_neNorm_props _ hk2Fin).2
      rw [hResVal] at h1
      cases selectLast <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 <;> omega
    have hk2Eq := hcUniq k2 hk2Lt hValTie
    change evalWave4NeSliceExt selectLast cands = natToF16Exact bestIdx
    rw [hResEq, hk2Eq, hBestNorm]

-- ============================================================================
-- 12. Frozen Spec 12: Exact Equivalence with `Vane/IR/Passes/Decompose.lean`
-- ============================================================================

private theorem w4_resolveSoftmaxRedAxes_toOption_eq (rank : Nat) (axis : Int)
    (legacyOpset : Bool) (ctx : String) :
    (resolveSoftmaxRedAxesWave4 rank axis legacyOpset).toOption =
      (Vane.IR.resolveSoftmaxRedAxes rank axis legacyOpset ctx).toOption := by
  unfold resolveSoftmaxRedAxesWave4 Vane.IR.resolveSoftmaxRedAxes
  generalize (if axis < 0 then axis + (rank : Int) else axis) = ax
  cases legacyOpset <;>
  · by_cases h3 : (rank == 3) = true
    · simp only [h3, ↓reduceIte, Bool.false_eq_true]
      by_cases hax2 : (ax == 2) = true <;> simp [hax2, Except.toOption, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    · simp only [h3, ↓reduceIte, Bool.false_eq_true]
      by_cases h4 : (rank == 4) = true
      · simp only [h4, ↓reduceIte]
        rcases ax with n | n
        · rcases n with _ | _ | _ | _ | n <;> rfl
        · rfl
      · simp only [h4]
        by_cases h2 : (rank == 2) = true
        · simp only [h2, ↓reduceIte]
          by_cases hax1 : (ax == 1) = true <;> simp [hax1, Except.toOption, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · simp only [h2]; rfl

private theorem w4_except_ok_of_toOption_eq {ε₁ ε₂ α : Type} {e1 : Except ε₁ α} {e2 : Except ε₂ α}
    {a : α} (h1 : e1 = .ok a) (hOpt : e1.toOption = e2.toOption) : e2 = .ok a := by
  rw [h1] at hOpt
  cases e2 with
  | error _ => cases hOpt
  | ok b => simp only [Except.toOption, Option.some.injEq] at hOpt; rw [hOpt]

private theorem w4_array_getElemBang_eq_getD (arr : Array Nat) (i : Nat) (hi : i < arr.size) :
    arr[i]! = arr.getD i 0 := by
  simp [Array.getD, hi]

/-- Frozen Spec 12: Exact equivalence between Wave 4's pure Softmax helpers and
    `Vane/IR/Passes/Decompose.lean` (`softmaxRedShape`, `resolveSoftmaxRedAxes`, `decomposeNode`). -/
theorem wave4_softmax_decompose_eq : Vane.Spec.S_wave4_softmax_decompose_eq := by
  refine ⟨fun _ _ => rfl, w4_resolveSoftmaxRedAxes_toOption_eq, ?_⟩
  intro gInputs allowViewOps st lbl axis legacyOpset xId outId xTy outTy steps xId' hTy hDec
  unfold decomposeWave4SoftmaxSteps? at hDec
  dsimp only at hDec
  cases hAx : resolveSoftmaxRedAxesWave4 xTy.shape.size axis legacyOpset with
  | error _ => rw [hAx] at hDec; cases hDec
  | ok redAxes =>
    rw [hAx] at hDec
    have hAxIR : Vane.IR.resolveSoftmaxRedAxes xTy.shape.size axis legacyOpset
        (if lbl.isEmpty then "decompose" else s!"node '{lbl}'") = .ok redAxes :=
      w4_except_ok_of_toOption_eq hAx (w4_resolveSoftmaxRedAxes_toOption_eq _ _ _ _)
    have hChanEq :
        (xTy.shape.size == 4 && redAxes == #[1] && xTy.shape[3]! > 1) =
        (xTy.shape.size == 4 && redAxes == #[1] && xTy.shape.getD 3 0 > 1) := by
      cases h4 : (xTy.shape.size == 4) with
      | false => simp
      | true =>
        have hSz4 : xTy.shape.size = 4 := beq_iff_eq.mp h4
        simp only [Bool.true_and, w4_array_getElemBang_eq_getD xTy.shape 3 (by omega)]
    have hMap : (#[xId].map (lookupAlias st.aliases)) = #[xId'] := by simp [xId']
    have hGet0 : (#[xId'])[0]! = xId' := rfl
    have hOut0 : (#[(outId, outTy)])[0]! = (outId, outTy) := rfl
    have hRedShEq : Vane.IR.softmaxRedShape xTy.shape redAxes = softmaxRedShapeWave4 xTy.shape redAxes := rfl
    cases hChan : (xTy.shape.size == 4 && redAxes == #[1] && xTy.shape.getD 3 0 > 1) with
    | true =>
      simp only [hChan, ↓reduceIte, Option.some.injEq] at hDec
      subst hDec
      unfold Vane.IR.decomposeNode
      dsimp only
      rw [hMap]
      simp only [List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hGet0, hOut0, hTy, hAxIR, hChanEq, hChan, hRedShEq]
      apply congrArg Except.ok
      have hNodes :
          (((((st.outNodes.push
                { name := s!"{lbl}_max", op := .reduce .max redAxes true 0, inputs := #[xId'],
                  outputs := #[(st.nextId, { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype })] }).push
              { name := s!"{lbl}_sub", op := .elemBinary .sub, inputs := #[xId', st.nextId],
                outputs := #[(st.nextId + 1, xTy)] }).push
            { name := s!"{lbl}_exp", op := .lut (.lut .exp), inputs := #[st.nextId + 1],
              outputs := #[(st.nextId + 2, xTy)] }).push
          { name := s!"{lbl}_sum", op := .reduce .sum redAxes true 0, inputs := #[st.nextId + 2],
            outputs := #[(st.nextId + 3, { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype })] }).push
        { name := s!"{lbl}_invsum", op := .lut (.lut .inverse), inputs := #[st.nextId + 3],
          outputs := #[(st.nextId + 3 + 1, { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype })] }).push
        { name := lbl, op := .elemBinary .mul, inputs := #[st.nextId + 2, st.nextId + 3 + 1],
          outputs := #[(outId, outTy)] } =
          st.outNodes ++ instantiateWave4DecomposeSteps lbl xId' st.nextId (outId, outTy)
            #[{ suffix := "max",    op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype } },
              { suffix := "sub",    op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := xTy },
              { suffix := "exp",    op := .lut (.lut .exp),            inputRefs := #[2],    outTy := xTy },
              { suffix := "sum",    op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype } },
              { suffix := "invsum", op := .lut (.lut .inverse),        inputRefs := #[4],    outTy := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype } },
              { suffix := "",       op := .elemBinary .mul,            inputRefs := #[3, 5], outTy := xTy }] := by
        apply Array.ext'
        simp only [Array.toList_push, Array.toList_append, List.append_assoc, List.cons_append, List.nil_append]
        apply congrArg (st.outNodes.toList ++ ·)
        simp [instantiateWave4DecomposeSteps, TypedCoreStep.nodeName, Array.toList_ofFn,
          List.ofFn_succ, List.ofFn_zero, Nat.add_assoc, String.append_assoc]
        decide
      have hNext : st.nextId + 3 + 2 = st.nextId + (6 - 1) := Nat.add_assoc st.nextId 3 2
      rw [hNodes, hNext]
    | false =>
      simp only [hChan, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDec
      subst hDec
      unfold Vane.IR.decomposeNode
      dsimp only
      rw [hMap]
      simp only [List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hGet0, hOut0, hTy, hAxIR, hChanEq, hChan, hRedShEq]
      apply congrArg Except.ok
      have hNodes :
          ((((st.outNodes.push
                { name := s!"{lbl}_max", op := .reduce .max redAxes true 0, inputs := #[xId'],
                  outputs := #[(st.nextId, { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype })] }).push
              { name := s!"{lbl}_sub", op := .elemBinary .sub, inputs := #[xId', st.nextId],
                outputs := #[(st.nextId + 1, xTy)] }).push
            { name := s!"{lbl}_exp", op := .lut (.lut .exp), inputs := #[st.nextId + 1],
              outputs := #[(st.nextId + 2, xTy)] }).push
          { name := s!"{lbl}_invsum", op := .reduce .invSum redAxes true 0, inputs := #[st.nextId + 2],
            outputs := #[(st.nextId + 3, { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype })] }).push
        { name := lbl, op := .elemBinary .mul, inputs := #[st.nextId + 2, st.nextId + 3],
          outputs := #[(outId, outTy)] } =
          st.outNodes ++ instantiateWave4DecomposeSteps lbl xId' st.nextId (outId, outTy)
            #[{ suffix := "max",    op := .reduce .max redAxes true 0,    inputRefs := #[0],    outTy := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype } },
              { suffix := "sub",    op := .elemBinary .sub,               inputRefs := #[0, 1], outTy := xTy },
              { suffix := "exp",    op := .lut (.lut .exp),               inputRefs := #[2],    outTy := xTy },
              { suffix := "invsum", op := .reduce .invSum redAxes true 0, inputRefs := #[3],    outTy := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype } },
              { suffix := "",       op := .elemBinary .mul,               inputRefs := #[3, 4], outTy := xTy }] := by
        apply Array.ext'
        simp only [Array.toList_push, Array.toList_append, List.append_assoc, List.cons_append, List.nil_append]
        apply congrArg (st.outNodes.toList ++ ·)
        simp [instantiateWave4DecomposeSteps, TypedCoreStep.nodeName, Array.toList_ofFn,
          List.ofFn_succ, List.ofFn_zero, Nat.add_assoc, String.append_assoc]
        decide
      have hNext : st.nextId + 3 + 1 = st.nextId + (5 - 1) := Nat.add_assoc st.nextId 3 1
      rw [hNodes, hNext]

-- ============================================================================
-- 13. Frozen Spec 13: Independent Reduce Axes & Shape Invariants
-- ============================================================================

private theorem w4_array_contains_iff_mem (arr : Array Nat) (x : Nat) :
    arr.contains x = true ↔ x ∈ arr.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

private theorem w4_normalizeReduceAxesAux_subset (rank : Nat) (raw : List Int)
    (axesIn outIn axesOut outOut : Array Nat)
    (h : normalizeReduceAxesAux rank raw axesIn outIn = .ok (axesOut, outOut)) :
    ∀ a, axesIn.contains a = true → axesOut.contains a = true := by
  induction raw generalizing axesIn outIn with
  | nil =>
    cases h; exact fun _ ha => ha
  | cons ax0 rest ih =>
    unfold normalizeReduceAxesAux at h
    dsimp only at h
    generalize hAxDef : (if ax0 < 0 then ax0 + (rank : Int) else ax0) = ax at h
    by_cases hBad : (decide (ax < 0) || decide (ax ≥ (rank : Int))) = true
    · simp only [hBad, ↓reduceIte] at h; cases h
    · simp only [hBad] at h
      by_cases hHas : axesIn.contains ax.toNat = true
      · simp only [hHas, ↓reduceIte] at h
        exact ih axesIn outIn h
      · simp only [hHas] at h
        intro a ha
        apply ih _ _ h
        rw [w4_array_contains_iff_mem] at ha ⊢
        rw [Array.toList_push, List.mem_append]; exact Or.inl ha

private theorem w4_normalizeReduceAxesAux_inv (rank : Nat) (raw : List Int)
    (axesIn outIn axesOut outOut : Array Nat)
    (hSz : outIn.size = rank)
    (hNodup : axesIn.toList.Nodup)
    (hBnd : ∀ a ∈ axesIn.toList, a < rank)
    (hNorm : normalizeReduceAxesAux rank raw axesIn outIn = .ok (axesOut, outOut)) :
    outOut.size = rank ∧
    axesOut.toList.Nodup ∧
    (∀ a ∈ axesOut.toList, a < rank) ∧
    (∀ j : Nat, j < rank →
      outOut[j]! = if axesOut.contains j then (if axesIn.contains j then outIn[j]! else 1) else outIn[j]!) := by
  induction raw generalizing axesIn outIn with
  | nil =>
    cases hNorm
    refine ⟨hSz, hNodup, hBnd, fun j _ => ?_⟩
    cases axesOut.contains j <;> rfl
  | cons ax0 rest ih =>
    unfold normalizeReduceAxesAux at hNorm
    dsimp only at hNorm
    generalize hAxDef : (if ax0 < 0 then ax0 + (rank : Int) else ax0) = ax at hNorm
    by_cases hBad : (decide (ax < 0) || decide (ax ≥ (rank : Int))) = true
    · simp only [hBad, ↓reduceIte] at hNorm; cases hNorm
    · simp only [hBad] at hNorm
      have hAxGe : 0 ≤ ax := Int.not_lt.mp fun hlt =>
        hBad (by simp [hlt])
      have hAxLt : ax < (rank : Int) := Int.lt_of_not_ge fun hge =>
        hBad (by simp [hge])
      let aNat := ax.toNat
      have haLt : aNat < rank := by omega
      cases hHas : axesIn.contains ax.toNat with
      | true =>
        simp only [hHas, ↓reduceIte] at hNorm
        exact ih axesIn outIn hSz hNodup hBnd hNorm
      | false =>
        simp only [hHas, Bool.false_eq_true, ↓reduceIte] at hNorm
        have hHasA : axesIn.contains aNat = false := hHas
        have hNotMem : aNat ∉ axesIn.toList := fun hm => by
          have := (w4_array_contains_iff_mem axesIn aNat).mpr hm
          rw [hHasA] at this; cases this
        have hNodup' : (axesIn.push aNat).toList.Nodup := by
          rw [Array.toList_push, List.nodup_append]
          refine ⟨hNodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy; exact fun heq => hNotMem (heq ▸ hx)
        have hBnd' : ∀ a ∈ (axesIn.push aNat).toList, a < rank := by
          intro a ha
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
          rcases ha with hm | rfl
          · exact hBnd a hm
          · exact haLt
        have hSz' : (outIn.set! aNat 1).size = rank := by simp [hSz]
        obtain ⟨hOutSz, hOutNodup, hOutBnd, hOutGet⟩ :=
          ih (axesIn.push aNat) (outIn.set! aNat 1) hSz' hNodup' hBnd' hNorm
        have hSubA : axesOut.contains aNat = true := by
          apply w4_normalizeReduceAxesAux_subset rank rest (axesIn.push aNat) (outIn.set! aNat 1) _ _ hNorm
          rw [w4_array_contains_iff_mem, Array.toList_push]; simp
        refine ⟨hOutSz, hOutNodup, hOutBnd, fun j hj => ?_⟩
        rw [hOutGet j hj]
        by_cases hja : j = aNat
        · rw [hja]
          have hIn' : (axesIn.push aNat).contains aNat = true := by
            rw [w4_array_contains_iff_mem, Array.toList_push]; simp
          have hSet : (outIn.set! aNat 1)[aNat]! = 1 := by
            simp [hSz, haLt, Array.set!]
          simp only [hSubA, hIn', hHasA, hSet, ↓reduceIte, Bool.false_eq_true]
        · have hIn' : (axesIn.push aNat).contains j = axesIn.contains j := by
            cases hc : axesIn.contains j with
            | true =>
              rw [w4_array_contains_iff_mem] at hc ⊢
              rw [Array.toList_push]; simp [hc]
            | false =>
              apply Bool.eq_false_iff.mpr
              intro hT
              rw [w4_array_contains_iff_mem, Array.toList_push, List.mem_append, List.mem_singleton] at hT
              rcases hT with hm | heq
              · have := (w4_array_contains_iff_mem axesIn j).mpr hm
                rw [hc] at this; cases this
              · exact hja heq
          have hSet : (outIn.set! aNat 1)[j]! = outIn[j]! := by
            simp [hSz, hj, Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < outIn.size) (by omega : aNat ≠ j)]
          rw [hIn', hSet]

/-- Frozen Spec 13: Independent rank preservation, deduplication, bounds, and `keepdims = 1`
    shape mapping invariants for `normalizeReduceAxesAux` and `lowerVerifiedReduceOp?`. -/
theorem wave4_reduce_axes_shape_math : Vane.Spec.S_wave4_reduce_axes_shape_math := by
  refine ⟨w4_normalizeReduceAxesAux_inv, ?_⟩
  intro opType attrs optAxes? inShape plan hLow
  unfold lowerVerifiedReduceOp? at hLow
  cases hp : parseReduceOp? opType with
  | none => rw [hp] at hLow; cases hLow
  | some redOp =>
    rw [hp] at hLow
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hLow
    cases hKd0 : (attrIntWave4 attrs "keepdims" 1 == 0) with
    | true => simp only [hKd0, ↓reduceIte] at hLow; cases hLow
    | false =>
      simp only [hKd0, Bool.false_eq_true, ↓reduceIte] at hLow
      cases hKd1 : (attrIntWave4 attrs "keepdims" 1 != 1) with
      | true => simp only [hKd1, ↓reduceIte] at hLow; cases hLow
      | false =>
        simp only [hKd1, Bool.false_eq_true, ↓reduceIte] at hLow
        cases hAttr : attrIntsWave4? attrs "axes" <;>
        · rw [hAttr] at hLow
          dsimp only at hLow
          let rawAxes : Array Int := match attrIntsWave4? attrs "axes" with
            | some ax => ax
            | none => optAxes?.getD #[]
          have hNoopCases : (rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0) = true ∨
              ¬((rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0) = true) :=
            Classical.em _
          rcases hNoopCases with hNoop | hNoopNeg
          · simp only [rawAxes, hAttr] at hNoop
            rw [ite_eq_left hNoop] at hLow
            cases hLow
            exact ⟨rfl, fun _ _ => rfl⟩
          · simp only [rawAxes, hAttr] at hNoopNeg
            rw [ite_eq_right hNoopNeg] at hLow
            let effRaw : Array Int :=
              if rawAxes.isEmpty then
                if inShape.size == 3 then #[0, 1, 2]
                else if inShape.size == 2 then #[1]
                else #[1, 2, 3]
              else rawAxes
            have hNormCases :
                (∃ e, normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape = .error e) ∨
                (∃ axes outShape, normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape = .ok (axes, outShape)) := by
              cases normalizeReduceAxesAux inShape.size effRaw.toList #[] inShape with
              | error e => exact Or.inl ⟨e, rfl⟩
              | ok res => exact Or.inr ⟨res.1, res.2, rfl⟩
            rcases hNormCases with ⟨e, hNorm⟩ | ⟨axes, outShape, hNorm⟩
            · simp only [effRaw, rawAxes, hAttr] at hNorm
              rw [hNorm] at hLow; cases hLow
            · simp only [effRaw, rawAxes, hAttr] at hNorm
              rw [hNorm] at hLow; cases hLow
              obtain ⟨hSz, hNd, hBd, hGet⟩ :=
                w4_normalizeReduceAxesAux_inv inShape.size _ #[] inShape axes outShape
                  rfl List.nodup_nil (fun _ h => by cases h) hNorm
              refine ⟨redOp, axes, rfl, hSz, hNd, hBd, fun j hj => ?_⟩
              have hEmpty : (#[] : Array Nat).contains j = false := by simp
              simpa only [hEmpty, Bool.false_eq_true, ↓reduceIte] using hGet j hj

-- ============================================================================
-- 7. Frozen Spec 14: 4D ArgMax / ArgMin Tensor-to-Slice Bridge
-- ============================================================================

private theorem w4_unflatten_4D (c h w : Nat) (ch : Fin c) (r : Fin h) (col : Fin w) :
    unflatten [1, c, h, w] (flatIdx4D { c := c, h := h, w := w } ch.val r.val col.val) =
      [0, ch.val, r.val, col.val] := by
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hHPos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hHwPos : 0 < h * w := Nat.mul_pos hHPos hWPos
  have hLt : ch.val * (h * w) + r.val * w + col.val < c * (h * w) := by
    have h0 := flatIdx4D_lt { c := c, h := h, w := w } ch r col
    rw [shapeProd_dimsToShape4D] at h0; exact h0
  have hrw : r.val * w + col.val < h * w := by
    have h1 : (r.val + 1) * w ≤ h * w := Nat.mul_le_mul_right w r.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hAssoc : ch.val * (h * w) + r.val * w + col.val =
      ch.val * (h * w) + (r.val * w + col.val) := Nat.add_assoc ..
  have hDiv1 : (ch.val * (h * w) + r.val * w + col.val) / (h * w) = ch.val := by
    rw [hAssoc, Nat.mul_comm ch.val (h * w), Nat.mul_add_div hHwPos, Nat.div_eq_of_lt hrw, Nat.add_zero]
  have hMod1 : (ch.val * (h * w) + r.val * w + col.val) % (h * w) = r.val * w + col.val := by
    rw [hAssoc, Nat.mul_comm ch.val (h * w), Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
  have hDiv2 : (r.val * w + col.val) / w = r.val := by
    rw [Nat.mul_comm r.val w, Nat.mul_add_div hWPos, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hMod2 : (r.val * w + col.val) % w = col.val := by
    rw [Nat.mul_comm r.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
  simp only [unflatten, shapeProd, Nat.mul_one, flatIdx4D]
  rw [Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt, hDiv1, hMod1, hDiv2, hMod2]
  simp

private theorem w4_flatIndex_4D (c h w ch r col : Nat) :
    flatIndex [1, c, h, w] [0, ch, r, col] =
      flatIdx4D { c := c, h := h, w := w } ch r col := by
  simp [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    Nat.add_assoc]

private theorem w4_isValidPerm_0213 : isValidPerm #[0, 2, 1, 3] = true := by
  simp [isValidPerm]; decide

private theorem w4_invPerm_0213 : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by
  simp [invPerm]; decide

private theorem w4_evalTranspose_0213_shape {a b d : Nat} {t t' : TensorVal UInt16}
    (hsh : t.shape = [1, a, b, d])
    (htr : evalTranspose #[0, 2, 1, 3] t = some t') :
    t'.shape = [1, b, a, d] := by
  unfold evalTranspose at htr
  split at htr
  · dsimp only at htr
    split at htr
    · cases htr; change transposeShape t.shape #[0, 2, 1, 3] = [1, b, a, d]; rw [hsh]; rfl
    · cases htr
  · cases htr

private theorem w4_evalTranspose_0213 {a b d : Nat} {t t' : TensorVal UInt16}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hsh : t.shape = [1, a, b, d])
    (htr : evalTranspose #[0, 2, 1, 3] t = some t') :
    t'.shape = [1, b, a, d] ∧
    ∀ (bi : Fin b) (ai : Fin a) (di : Fin d),
      t'.data ⟨flatIdx4D { c := b, h := a, w := d } bi.val ai.val di.val,
        by rw [w4_evalTranspose_0213_shape hsh htr]; exact flatIdx4D_lt { c := b, h := a, w := d } bi ai di⟩ =
      t.data ⟨flatIdx4D { c := a, h := b, w := d } ai.val bi.val di.val,
        by rw [hsh]; exact flatIdx4D_lt { c := a, h := b, w := d } ai bi di⟩ := by
  have hOutSh' : t'.shape = [1, b, a, d] := w4_evalTranspose_0213_shape hsh htr
  unfold evalTranspose at htr
  have hPosAll : t.shape.all (· > 0) = true := by rw [hsh]; simp [ha, hb, hd]
  have hLen : t.shape.length = 4 := by rw [hsh]; rfl
  have hCond : (isValidPerm #[0, 2, 1, 3] && (#[0, 2, 1, 3] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [w4_isValidPerm_0213, hLen, hPosAll]; rfl
  simp only [hCond, ↓reduceIte] at htr
  have hnPos : 0 < shapeProd t.shape := by
    rw [hsh, shapeProd_dimsToShape4D { c := a, h := b, w := d }]
    exact Nat.mul_pos ha (Nat.mul_pos hb hd)
  simp only [hnPos, ↓reduceDIte] at htr
  cases htr
  have hOutSh : transposeShape t.shape #[0, 2, 1, 3] = [1, b, a, d] := by
    rw [hsh]; rfl
  refine ⟨hOutSh, fun bi ai di => ?_⟩
  dsimp only
  have hUnf : unflatten (transposeShape t.shape #[0, 2, 1, 3])
      (flatIdx4D { c := b, h := a, w := d } bi.val ai.val di.val) = [0, bi.val, ai.val, di.val] := by
    rw [hOutSh]; exact w4_unflatten_4D b a d bi ai di
  have hInC : (List.range t.shape.length).map (fun ax =>
      (unflatten (transposeShape t.shape #[0, 2, 1, 3])
        (flatIdx4D { c := b, h := a, w := d } bi.val ai.val di.val)).getD
        ((invPerm #[0, 2, 1, 3]).getD ax 0) 0) = [0, ai.val, bi.val, di.val] := by
    rw [hLen, w4_invPerm_0213, hUnf]; rfl
  have hFIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun ax =>
        (unflatten (transposeShape t.shape #[0, 2, 1, 3])
          (flatIdx4D { c := b, h := a, w := d } bi.val ai.val di.val)).getD
          ((invPerm #[0, 2, 1, 3]).getD ax 0) 0) =
      flatIdx4D { c := a, h := b, w := d } ai.val bi.val di.val := by
    rw [hInC, hsh]; exact w4_flatIndex_4D a b d ai.val bi.val di.val
  have hLtIn : flatIdx4D { c := a, h := b, w := d } ai.val bi.val di.val < shapeProd t.shape := by
    rw [hsh]; exact flatIdx4D_lt { c := a, h := b, w := d } ai bi di
  have hLtF : flatIndex t.shape
      ((List.range t.shape.length).map fun ax =>
        (unflatten (transposeShape t.shape #[0, 2, 1, 3])
          (flatIdx4D { c := b, h := a, w := d } bi.val ai.val di.val)).getD
          ((invPerm #[0, 2, 1, 3]).getD ax 0) 0) < shapeProd t.shape := by
    rw [hFIdx]; exact hLtIn
  simp only [hLtF, ↓reduceDIte]
  congr 1
  exact Fin.ext hFIdx

private theorem w4_peReduceCell_ext_sH_1_1 (isMax : Bool) (n cnt : Nat) (f : Nat → Nat → Nat → UInt16) :
    evalPeReduceCell n 1 1 (peReduceKindOf (if isMax then .max else .min) cnt 0) f =
    evalPeReduceCell 1 1 n (peReduceKindOf (if isMax then .max else .min) cnt 0)
      (fun _ _ x => f x 0 0) := by
  have hRed : (peReduceKindOf (if isMax then .max else .min) cnt 0).reducer =
      if isMax then 2 else 3 := by cases isMax <;> rfl
  have hCond : ((peReduceKindOf (if isMax then .max else .min) cnt 0).reducer == 2 ||
      (peReduceKindOf (if isMax then .max else .min) cnt 0).reducer == 3) = true := by
    rw [hRed]; cases isMax <;> rfl
  unfold evalPeReduceCell
  rw [hCond]
  simp only [↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_cons, List.foldl_nil]

private theorem w4_evalFp16Unary_4D_shape {fn : UInt16 → UInt16} {c h w : Nat}
    {x y : TensorVal UInt16}
    (heval : evalFp16UnaryTensorWith fn x { shape := #[1, c, h, w], dtype := .fp16 } = some y) :
    y.shape = [1, c, h, w] := by
  unfold evalFp16UnaryTensorWith at heval
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at heval
  split at heval
  · cases heval
  · split at heval
    · cases heval; rfl
    · cases heval

private theorem w4_evalFp16Unary_4D {fn : UInt16 → UInt16} {c h w : Nat}
    {x y : TensorVal UInt16}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hx : x.shape = [1, c, h, w])
    (heval : evalFp16UnaryTensorWith fn x { shape := #[1, c, h, w], dtype := .fp16 } = some y) :
    y.shape = [1, c, h, w] ∧
    ∀ (ci : Fin c) (ri : Fin h) (wi : Fin w),
      y.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
        by rw [w4_evalFp16Unary_4D_shape heval]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩ =
      fn (x.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
        by rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩) := by
  unfold evalFp16UnaryTensorWith at heval
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at heval
  have hLog : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } :=
    logicalToDims_of_4D (d := { c := c, h := h, w := w }) ⟨hc, hh, hw⟩
  split at heval
  · rename_i hNone
    change logicalToDims? [1, c, h, w] = none at hNone
    rw [hLog] at hNone; cases hNone
  · rename_i outD hOut
    have hdEq : outD = { c := c, h := h, w := w } := by
      have h1 : logicalToDims? [1, c, h, w] = some outD := hOut
      rw [hLog] at h1; cases h1; rfl
    subst hdEq
    split at heval
    · cases heval
      refine ⟨rfl, fun ci ri wi => ?_⟩
      exact tensorToTensorValLogical_data_flatIdx4D [1, c, h, w] { c := c, h := h, w := w } hOut _ ci ri wi
    · rename_i hNe; exact absurd hx hNe

private theorem w4_evalFp16Binary_4D {fn : UInt16 → UInt16 → UInt16}
    {c h w c1 h1 w1 c2 h2 w2 : Nat}
    {a b y : TensorVal UInt16}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (ha : a.shape = [1, c1, h1, w1]) (hb : b.shape = [1, c2, h2, w2])
    (h1c : c1 = c ∨ c1 = 1) (h1h : h1 = h ∨ h1 = 1) (h1w : w1 = w ∨ w1 = 1)
    (h2c : c2 = c ∨ c2 = 1) (h2h : h2 = h ∨ h2 = 1) (h2w : w2 = w ∨ w2 = 1)
    (heval : evalFp16BinaryTensorWith fn a b { shape := #[1, c, h, w], dtype := .fp16 } = some y) :
    y.shape = [1, c, h, w] ∧
    ∀ (ci : Fin c) (ri : Fin h) (wi : Fin w),
      ∃ (h1lt : flatIdx4D { c := c1, h := h1, w := w1 }
          (if c1 == 1 then 0 else ci.val) (if h1 == 1 then 0 else ri.val) (if w1 == 1 then 0 else wi.val) < shapeProd a.shape)
        (h2lt : flatIdx4D { c := c2, h := h2, w := w2 }
          (if c2 == 1 then 0 else ci.val) (if h2 == 1 then 0 else ri.val) (if w2 == 1 then 0 else wi.val) < shapeProd b.shape)
        (hylt : flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val < shapeProd y.shape),
        y.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hylt⟩ =
          fn (a.data ⟨flatIdx4D { c := c1, h := h1, w := w1 }
                (if c1 == 1 then 0 else ci.val) (if h1 == 1 then 0 else ri.val) (if w1 == 1 then 0 else wi.val), h1lt⟩)
             (b.data ⟨flatIdx4D { c := c2, h := h2, w := w2 }
                (if c2 == 1 then 0 else ci.val) (if h2 == 1 then 0 else ri.val) (if w2 == 1 then 0 else wi.val), h2lt⟩) := by
  unfold evalFp16BinaryTensorWith at heval
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at heval
  have hLenA : a.shape.length = 4 := by rw [ha]; rfl
  have hLenB : b.shape.length = 4 := by rw [hb]; rfl
  have hLog : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } :=
    logicalToDims_of_4D (d := { c := c, h := h, w := w }) ⟨hc, hh, hw⟩
  have hc1Pos : 0 < c1 := by rcases h1c with rfl | rfl <;> omega
  have hh1Pos : 0 < h1 := by rcases h1h with rfl | rfl <;> omega
  have hw1Pos : 0 < w1 := by rcases h1w with rfl | rfl <;> omega
  have hc2Pos : 0 < c2 := by rcases h2c with rfl | rfl <;> omega
  have hh2Pos : 0 < h2 := by rcases h2h with rfl | rfl <;> omega
  have hw2Pos : 0 < w2 := by rcases h2w with rfl | rfl <;> omega
  have hAlA : alignToLogical? a.shape [1, c, h, w] = some { c := c1, h := h1, w := w1 } := by
    rw [ha]; unfold alignToLogical?
    have hAll : ([1, c1, h1, w1] : List Nat).all (· > 0) = true := by simp [hc1Pos, hh1Pos, hw1Pos]
    have hCond : (c > 0 && h > 0 && w > 0 &&
        (c1 == c || c1 == 1) && (h1 == h || h1 == 1) && (w1 == w || w1 == 1)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hc, hh⟩, hw⟩, h1c⟩, h1h⟩, h1w⟩
    simp [hAll, hCond]
  have hAlB : alignToLogical? b.shape [1, c, h, w] = some { c := c2, h := h2, w := w2 } := by
    rw [hb]; unfold alignToLogical?
    have hAll : ([1, c2, h2, w2] : List Nat).all (· > 0) = true := by simp [hc2Pos, hh2Pos, hw2Pos]
    have hCond : (c > 0 && h > 0 && w > 0 &&
        (c2 == c || c2 == 1) && (h2 == h || h2 == 1) && (w2 == w || w2 == 1)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hc, hh⟩, hw⟩, h2c⟩, h2h⟩, h2w⟩
    simp [hAll, hCond]
  rw [hLenA, hLenB] at heval
  simp only [Nat.max_self, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte] at heval
  split at heval
  · rename_i hNone; rw [hLog] at hNone; cases hNone
  · rename_i outD hOut
    have hdEq : outD = { c := c, h := h, w := w } := by
      rw [hLog] at hOut; cases hOut; rfl
    subst hdEq
    rw [hAlA, hAlB] at heval
    dsimp only at heval
    split at heval
    · split at heval
      · cases heval
        refine ⟨rfl, fun ci ri wi => ?_⟩
        have hylt : flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val < shapeProd [1, c, h, w] :=
          flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
        have h1lt : flatIdx4D { c := c1, h := h1, w := w1 }
            (if c1 == 1 then 0 else ci.val) (if h1 == 1 then 0 else ri.val) (if w1 == 1 then 0 else wi.val) <
            shapeProd a.shape := by
          rw [ha]
          exact flatIdx4D_lt { c := c1, h := h1, w := w1 }
            ⟨if c1 == 1 then 0 else ci.val, by have := ci.isLt; by_cases h' : c1 = 1 <;> rcases h1c with rfl | rfl <;> simp [h'] <;> omega⟩
            ⟨if h1 == 1 then 0 else ri.val, by have := ri.isLt; by_cases h' : h1 = 1 <;> rcases h1h with rfl | rfl <;> simp [h'] <;> omega⟩
            ⟨if w1 == 1 then 0 else wi.val, by have := wi.isLt; by_cases h' : w1 = 1 <;> rcases h1w with rfl | rfl <;> simp [h'] <;> omega⟩
        have h2lt : flatIdx4D { c := c2, h := h2, w := w2 }
            (if c2 == 1 then 0 else ci.val) (if h2 == 1 then 0 else ri.val) (if w2 == 1 then 0 else wi.val) <
            shapeProd b.shape := by
          rw [hb]
          exact flatIdx4D_lt { c := c2, h := h2, w := w2 }
            ⟨if c2 == 1 then 0 else ci.val, by have := ci.isLt; by_cases h' : c2 = 1 <;> rcases h2c with rfl | rfl <;> simp [h'] <;> omega⟩
            ⟨if h2 == 1 then 0 else ri.val, by have := ri.isLt; by_cases h' : h2 = 1 <;> rcases h2h with rfl | rfl <;> simp [h'] <;> omega⟩
            ⟨if w2 == 1 then 0 else wi.val, by have := wi.isLt; by_cases h' : w2 = 1 <;> rcases h2w with rfl | rfl <;> simp [h'] <;> omega⟩
        refine ⟨h1lt, h2lt, hylt, ?_⟩
        rw [tensorToTensorValLogical_data_flatIdx4D [1, c, h, w] { c := c, h := h, w := w } hOut _ ci ri wi]
        rfl
      · cases heval
    · cases heval

private theorem w4_ite_some_none_eq {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact h
  · simp only [hp, ↓reduceIte] at h; cases h

private theorem w4_evalFp16Reduce_4D_axis (isMax : Bool) {c h w workAxis : Nat}
    {x y : TensorVal UInt16}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : workAxis = 1 ∨ workAxis = 2 ∨ workAxis = 3)
    (hx : x.shape = [1, c, h, w])
    (hred : evalFp16ReduceTensorWith (if isMax then .max else .min) #[workAxis] x
      { shape := (#[1, c, h, w] : Array Nat).set! workAxis 1, dtype := .fp16 } = some y) :
    let oc := if workAxis == 1 then 1 else c
    let oh := if workAxis == 2 then 1 else h
    let ow := if workAxis == 3 then 1 else w
    y.shape = [1, oc, oh, ow] ∧
    (workAxis = 2 → w = 1) ∧
    ∀ (ch : Fin oc) (r : Fin oh) (col : Fin ow),
      ∃ hylt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val < shapeProd y.shape,
        y.data ⟨flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val, hylt⟩ =
          if workAxis == 1 && w > 1 then
            evalWave4NeSliceExt isMax (wave4Slice4D c h w workAxis ch.val r.val col.val x)
          else
            evalWave4PeSliceExt isMax (wave4Slice4D c h w workAxis ch.val r.val col.val x) := by
  intro oc oh ow
  have hSetSh : ((#[1, c, h, w] : Array Nat).set! workAxis 1).toList = [1, oc, oh, ow] := by
    rcases hAx with rfl | rfl | rfl <;> rfl
  have hocPos : 0 < oc := by rcases hAx with rfl | rfl | rfl <;> dsimp [oc] <;> omega
  have hohPos : 0 < oh := by rcases hAx with rfl | rfl | rfl <;> dsimp [oh] <;> omega
  have howPos : 0 < ow := by rcases hAx with rfl | rfl | rfl <;> dsimp [ow] <;> omega
  have hLogIn : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hx]; exact logicalToDims_of_4D (d := { c := c, h := h, w := w }) ⟨hc, hh, hw⟩
  have hLogOut : logicalToDims? ((#[1, c, h, w] : Array Nat).set! workAxis 1).toList =
      some { c := oc, h := oh, w := ow } := by
    rw [hSetSh]; exact logicalToDims_of_4D (d := { c := oc, h := oh, w := ow }) ⟨hocPos, hohPos, howPos⟩
  unfold evalFp16ReduceTensorWith at hred
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hred
  split at hred
  · rename_i inD outD rc rh rw hIn hOut hParse
    have hinEq : inD = { c := c, h := h, w := w } := by rw [hLogIn] at hIn; cases hIn; rfl
    have houtEq : outD = { c := oc, h := oh, w := ow } := by rw [hLogOut] at hOut; cases hOut; rfl
    subst hinEq; subst houtEq
    have hParseVal : rc = (workAxis == 1) ∧ rh = (workAxis == 2) ∧ rw = (workAxis == 3) := by
      rcases hAx with rfl | rfl | rfl <;> (
        rw [hx] at hParse
        simp [parseCoreReduceAxesLogical?, parseCoreReduceAxes?] at hParse
        obtain ⟨rfl, rfl, rfl⟩ := hParse
        exact ⟨rfl, rfl, rfl⟩)
    obtain ⟨rfl, rfl, rfl⟩ := hParseVal
    split at hred
    · simp only [Option.map_eq_some_iff] at hred
      obtain ⟨outT, hCore, rfl⟩ := hred
      have hySh : (tensorToTensorValLogical ((#[1, c, h, w] : Array Nat).set! workAxis 1).toList
          { c := oc, h := oh, w := ow } hOut outT).shape = [1, oc, oh, ow] := hSetSh
      rcases hAx with rfl | rfl | rfl
      · -- workAxis = 1 (C-axis)
        refine ⟨hySh, (fun h => by cases h), fun ch r col => ?_⟩
        have hylt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val <
            shapeProd (tensorToTensorValLogical ((#[1, c, h, w] : Array Nat).set! 1 1).toList
              { c := oc, h := oh, w := ow } hOut outT).shape := by
          rw [hySh]; exact flatIdx4D_lt { c := oc, h := oh, w := ow } ch r col
        refine ⟨hylt, ?_⟩
        have hData := tensorToTensorValLogical_data_flatIdx4D _ { c := oc, h := oh, w := ow } hOut outT ch r col
        dsimp only at hData ⊢
        rw [hData]
        unfold evalCoreReduceTensor? at hCore
        dsimp only at hCore
        simp only [oc, oh, ow, show (1 == 1) = true from rfl, show (1 == 2) = false from rfl,
          show (1 == 3) = false from rfl, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          Bool.not_false, Bool.true_and, Bool.false_or, Bool.or_false] at hCore
        by_cases hw1 : w = 1
        · -- W = 1 -> PE path
          have hwGt : decide (w > 1) = false := by simp [hw1]
          simp only [hw1, show (1 == 1) = true from rfl, ↓reduceIte] at hCore
          have hOutEq := w4_ite_some_none_eq hCore
          subst hOutEq
          simp only [beq_self_eq_true, hwGt, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold peReduceEvalTensor peReduceAxes
          dsimp only
          have hwCell : ∀ (f : Nat → Nat → Nat → UInt16),
              evalPeReduceCell c 1 w (peReduceKindOf (if isMax then ReduceOp.max else ReduceOp.min) (c * 1 * 1) 0) f =
              evalPeReduceCell c 1 1 (peReduceKindOf (if isMax then ReduceOp.max else ReduceOp.min) (c * 1 * 1) 0) f := by
            rw [hw1]; intro; rfl
          rw [hwCell, w4_peReduceCell_ext_sH_1_1 isMax c (c * 1 * 1)]
          unfold evalWave4PeSliceExt
          have hLenSl : (wave4Slice4D c h w 1 ch.val r.val col.val x).length = c := by
            simp [wave4Slice4D]
          rw [hLenSl]
          have hC1 : c * 1 * 1 = c := by omega
          rw [hC1]
          congr 1
          funext _ _ i
          by_cases hi : i < c
          · have hInBnd : i < c ∧ r.val < h ∧ 0 < w := ⟨hi, r.isLt, by omega⟩
            simp only [hInBnd]
            have hSl : (wave4Slice4D c h w 1 ch.val r.val col.val x).getD i 0x0000 =
                x.data ⟨flatIdx4D { c := c, h := h, w := w } i r.val 0,
                  by rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ⟨i, hi⟩ r ⟨0, by omega⟩⟩ := by
              have hiSl : i < (wave4Slice4D c h w 1 ch.val r.val col.val x).length := by rw [hLenSl]; exact hi
              rw [w4_list_getD_eq_getElem _ _ _ hiSl]
              simp only [wave4Slice4D, List.getElem_map, List.getElem_range]
              have hCol0 : col.val = 0 := by have : col.val < w := col.isLt; omega
              have hLtX : flatIdx4D { c := c, h := h, w := w } i r.val col.val < shapeProd x.shape := by
                rw [hx, hCol0]; exact flatIdx4D_lt { c := c, h := h, w := w } ⟨i, hi⟩ r ⟨0, by omega⟩
              simp only [hLtX, ↓reduceDIte]
              congr 1; apply Fin.ext; simp [flatIdx4D, hCol0]
            rw [hSl]; rfl
          · have hNotBnd : ¬(i < c ∧ r.val < h ∧ 0 < w) := fun hm => hi hm.1
            simp only [hNotBnd, ↓reduceDIte]
            have hOutSl : (wave4Slice4D c h w 1 ch.val r.val col.val x).getD i 0x0000 = 0x0000 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hLenSl]; omega)]; rfl
            rw [hOutSl]
        · -- W > 1 -> NE channel path
          have hwGt : w > 1 := by omega
          have hwNe1 : (w == 1) = false := by simp [hw1]
          simp only [hwNe1, Bool.false_eq_true, ↓reduceIte, decide_eq_true hwGt] at hCore
          have hCore' : (if c ≤ 65535 then
              some (fun (_ : Fin 1) (r : Fin h) (col : Fin w) =>
                evalNeChannelReducePixel c (if isMax then NeChannelReduceKind.max else NeChannelReduceKind.min)
                  (fun ch y x_1 =>
                    if hc' : ch < c ∧ y < h ∧ x_1 < w then
                      tensorValToTensorLogical { c := c, h := h, w := w } x hIn ⟨ch, hc'.1⟩ ⟨y, hc'.2.1⟩ ⟨x_1, hc'.2.2⟩
                    else 0) r.val col.val)
              else none) = some outT := by
            cases isMax <;> simpa [ReduceOp.isNeChannelSupported] using hCore
          by_cases hcLe : c ≤ 65535
          · simp only [hcLe, ↓reduceIte] at hCore'
            cases hCore'
            simp only [beq_self_eq_true, decide_eq_true hwGt, Bool.and_true, ↓reduceIte]
            unfold evalWave4NeSliceExt
            have hLenSl : (wave4Slice4D c h w 1 ch.val r.val col.val x).length = c := by
              simp [wave4Slice4D]
            rw [hLenSl]
            have hReadEq : ∀ i < c,
                (if hc' : i < c ∧ r.val < h ∧ col.val < w then
                  tensorValToTensorLogical { c := c, h := h, w := w } x hIn ⟨i, hc'.1⟩ ⟨r.val, hc'.2.1⟩ ⟨col.val, hc'.2.2⟩
                else 0x0000) =
                (wave4Slice4D c h w 1 ch.val r.val col.val x).getD i 0x0000 := by
              intro i hi
              have hBnd : i < c ∧ r.val < h ∧ col.val < w := ⟨hi, r.isLt, col.isLt⟩
              simp only [hBnd]
              have hiSl : i < (wave4Slice4D c h w 1 ch.val r.val col.val x).length := by rw [hLenSl]; exact hi
              rw [w4_list_getD_eq_getElem _ _ _ hiSl]
              simp only [wave4Slice4D, List.getElem_map, List.getElem_range]
              have hLtX : flatIdx4D { c := c, h := h, w := w } i r.val col.val < shapeProd x.shape := by
                rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ⟨i, hi⟩ r col
              simp only [hLtX, ↓reduceDIte]
              rfl
            have hFoldCongr : ∀ (f1 f2 : Nat → UInt16), (∀ i < c, f1 i = f2 i) →
                evalNeChannelReducePixel c (if isMax then .max else .min) (fun i _ _ => f1 i) 0 0 =
                evalNeChannelReducePixel c (if isMax then .max else .min) (fun i _ _ => f2 i) 0 0 := by
              intro f1 f2 hfeq
              have hgen : ∀ (comb : UInt16 → UInt16 → UInt16) (m : Nat), m ≤ c → ∀ init,
                  (List.range m).foldl (fun acc ch => let v := neNorm (f1 ch); match acc with | none => some v | some cur => some (comb cur v)) init =
                  (List.range m).foldl (fun acc ch => let v := neNorm (f2 ch); match acc with | none => some v | some cur => some (comb cur v)) init := by
                intro comb m hm
                induction m with
                | zero => intro init; rfl
                | succ k ih =>
                  intro init
                  rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
                  simp only [List.foldl_cons, List.foldl_nil, hfeq k (by omega)]
              cases isMax
              · unfold evalNeChannelReducePixel
                simp only [Bool.false_eq_true, ↓reduceIte]
                congr 1
                exact hgen (fun cur v => if f16Ord v ≤ f16Ord cur then v else cur) c (Nat.le_refl _) none
              · unfold evalNeChannelReducePixel
                simp only [↓reduceIte]
                congr 1
                exact hgen (fun cur v => if f16Ord v ≥ f16Ord cur then v else cur) c (Nat.le_refl _) none
            exact hFoldCongr _ _ hReadEq
          · simp only [hcLe, ↓reduceIte] at hCore'; cases hCore'
      · -- workAxis = 2 (H-axis): only succeeds when w = 1
        unfold evalCoreReduceTensor? at hCore
        dsimp only at hCore
        simp only [oc, oh, ow, show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
          show (2 == 3) = false from rfl, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          Bool.false_or, Bool.or_false, Bool.false_and] at hCore
        by_cases hw1 : w = 1
        · simp only [hw1, show (1 == 1) = true from rfl, ↓reduceIte] at hCore
          have hOutEq := w4_ite_some_none_eq hCore
          refine ⟨hySh, (fun _ => hw1), fun ch r col => ?_⟩
          have hylt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val <
              shapeProd (tensorToTensorValLogical ((#[1, c, h, w] : Array Nat).set! 2 1).toList
                { c := oc, h := oh, w := ow } hOut outT).shape := by
            rw [hySh]; exact flatIdx4D_lt { c := oc, h := oh, w := ow } ch r col
          refine ⟨hylt, ?_⟩
          have hData := tensorToTensorValLogical_data_flatIdx4D _ { c := oc, h := oh, w := ow } hOut outT ch r col
          dsimp only at hData ⊢
          rw [hData, ← hOutEq]
          simp only [show (2 == 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          unfold peReduceEvalTensor peReduceAxes
          dsimp only
          have hwCell : ∀ (f : Nat → Nat → Nat → UInt16),
              evalPeReduceCell h 1 w (peReduceKindOf (if isMax then ReduceOp.max else ReduceOp.min) (1 * h * 1) 0) f =
              evalPeReduceCell h 1 1 (peReduceKindOf (if isMax then ReduceOp.max else ReduceOp.min) (1 * h * 1) 0) f := by
            rw [hw1]; intro; rfl
          rw [hwCell, w4_peReduceCell_ext_sH_1_1 isMax h (1 * h * 1)]
          unfold evalWave4PeSliceExt
          have hLenSl : (wave4Slice4D c h w 2 ch.val r.val col.val x).length = h := by
            simp [wave4Slice4D]
          rw [hLenSl]
          have hH1 : 1 * h * 1 = h := by omega
          rw [hH1]
          congr 1
          funext _ _ i
          by_cases hi : i < h
          · have hBnd : ch.val < c ∧ i < h ∧ 0 < w := ⟨ch.isLt, hi, by omega⟩
            simp only [hBnd, and_self, ↓reduceDIte]
            have hiSl : i < (wave4Slice4D c h w 2 ch.val r.val col.val x).length := by rw [hLenSl]; exact hi
            rw [w4_list_getD_eq_getElem _ _ _ hiSl]
            simp only [wave4Slice4D, List.getElem_map, List.getElem_range]
            have hCol0 : col.val = 0 := by have : col.val < w := col.isLt; omega
            have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val i col.val < shapeProd x.shape := by
              rw [hx, hCol0]; exact flatIdx4D_lt { c := c, h := h, w := w } ch ⟨i, hi⟩ ⟨0, by omega⟩
            simp only [hLtX, ↓reduceDIte]
            unfold tensorValToTensorLogical
            congr 1; apply Fin.ext; simp [flatIdx4D, hCol0]
          · have hNotBnd : ¬(ch.val < c ∧ i < h ∧ 0 < w) := fun hm => hi hm.2.1
            simp only [hNotBnd, ↓reduceDIte]
            have hOutSl : (wave4Slice4D c h w 2 ch.val r.val col.val x).getD i 0x0000 = 0x0000 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hLenSl]; omega)]; rfl
            rw [hOutSl]
        · have hwNe1 : (w == 1) = false := by simp [hw1]
          simp only [hwNe1, Bool.false_eq_true, ↓reduceIte] at hCore
          cases hCore
      · -- workAxis = 3 (W-axis): always PE path
        unfold evalCoreReduceTensor? at hCore
        dsimp only at hCore
        simp only [oc, oh, ow, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
          show (3 == 3) = true from rfl, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          Bool.or_false, Bool.true_or] at hCore
        have hOutEq := w4_ite_some_none_eq hCore
        refine ⟨hySh, (fun h => by cases h), fun ch r col => ?_⟩
        have hylt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val <
            shapeProd (tensorToTensorValLogical ((#[1, c, h, w] : Array Nat).set! 3 1).toList
              { c := oc, h := oh, w := ow } hOut outT).shape := by
          rw [hySh]; exact flatIdx4D_lt { c := oc, h := oh, w := ow } ch r col
        refine ⟨hylt, ?_⟩
        have hData := tensorToTensorValLogical_data_flatIdx4D _ { c := oc, h := oh, w := ow } hOut outT ch r col
        dsimp only at hData ⊢
        rw [hData, ← hOutEq]
        simp only [show (3 == 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold peReduceEvalTensor peReduceAxes
        dsimp only
        have hAx1 : (if c == 1 then
            ({ sN := 1, sC := h, sH := 1, sD := 1, axN := .none, axC := .logH, axH := .none, axD := .none, outC := 1, outH := h } : PeReduceAxisMap)
          else
            { sN := h, sC := c, sH := 1, sD := 1, axN := .logH, axC := .logC, axH := .none, axD := .none, outC := c, outH := h }).sH = 1 ∧
          (if c == 1 then
            ({ sN := 1, sC := h, sH := 1, sD := 1, axN := .none, axC := .logH, axH := .none, axD := .none, outC := 1, outH := h } : PeReduceAxisMap)
          else
            { sN := h, sC := c, sH := 1, sD := 1, axN := .logH, axC := .logC, axH := .none, axD := .none, outC := c, outH := h }).sD = 1 := by
          split <;> exact ⟨rfl, rfl⟩
        rw [hAx1.1, hAx1.2]
        unfold evalWave4PeSliceExt
        have hLenSl : (wave4Slice4D c h w 3 ch.val r.val col.val x).length = w := by
          simp [wave4Slice4D]
        rw [hLenSl]
        have hW1 : 1 * 1 * w = w := by omega
        rw [hW1]
        congr 1
        funext _ _ i
        by_cases hi : i < w
        · have hBnd : ch.val < c ∧ r.val < h ∧ i < w := ⟨ch.isLt, r.isLt, hi⟩
          simp only [hBnd, and_self, ↓reduceDIte]
          have hiSl : i < (wave4Slice4D c h w 3 ch.val r.val col.val x).length := by rw [hLenSl]; exact hi
          rw [w4_list_getD_eq_getElem _ _ _ hiSl]
          simp only [wave4Slice4D, List.getElem_map, List.getElem_range]
          have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val r.val i < shapeProd x.shape := by
            rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ch r ⟨i, hi⟩
          simp only [hLtX, ↓reduceDIte]
          rfl
        · have hNotBnd : ¬(ch.val < c ∧ r.val < h ∧ i < w) := fun hm => hi hm.2.2
          simp only [hNotBnd, ↓reduceDIte]
          have hOutSl : (wave4Slice4D c h w 3 ch.val r.val col.val x).getD i 0x0000 = 0x0000 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hLenSl]; omega)]; rfl
          rw [hOutSl]
    · cases hred
  · cases hred

private theorem w4_argExtremumBody_4D_bridge (kind : ArgExtremumKind) (selectLast : Bool)
    {c h w workAxis axisDim : Nat} {x y : TensorVal UInt16}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : workAxis = 1 ∨ workAxis = 2 ∨ workAxis = 3)
    (hDim : axisDim = (#[1, c, h, w] : Array Nat).getD workAxis 0)
    (hDimLe : axisDim ≤ 2048)
    (hx : x.shape = [1, c, h, w])
    (hFin : ∀ i : Fin (shapeProd x.shape), f16IsFinite (x.data i) = true)
    (hBody : evalWave4ArgExtremumBodyFp16 kind selectLast workAxis axisDim x
      { shape := #[1, c, h, w], dtype := .fp16 } = some y) :
    let oc := if workAxis == 1 then 1 else c
    let oh := if workAxis == 2 then 1 else h
    let ow := if workAxis == 3 then 1 else w
    y.shape = [1, oc, oh, ow] ∧
    ∀ (ch : Fin oc) (r : Fin oh) (col : Fin ow),
      ∃ (hlt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val < shapeProd y.shape)
        (bestIdx : Nat),
        IsMathArgExtremumIdx (kind == .argMax) selectLast
          (wave4Slice4D c h w workAxis ch.val r.val col.val x) bestIdx ∧
        y.data ⟨flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val, hlt⟩ =
          natToF16Exact bestIdx := by
  intro oc oh ow
  unfold evalWave4ArgExtremumBodyFp16 at hBody
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, hx, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hBody
  cases hExt : evalFp16ReduceTensorWith (if kind == .argMax then .max else .min) #[workAxis] x
      { shape := (#[1, c, h, w] : Array Nat).set! workAxis 1, dtype := .fp16 } with
  | none => rw [hExt] at hBody; cases hBody
  | some ext =>
    rw [hExt] at hBody; dsimp only at hBody
    cases hDiff : evalFp16BinaryTensorWith (peF16Binary .sub) x ext { shape := #[1, c, h, w], dtype := .fp16 } with
    | none => rw [hDiff] at hBody; cases hBody
    | some diff =>
      rw [hDiff] at hBody; dsimp only at hBody
      cases hSgn : evalFp16UnaryTensorWith (NeActOpDesc.eval .sign) diff { shape := #[1, c, h, w], dtype := .fp16 } with
      | none => rw [hSgn] at hBody; cases hBody
      | some sgn =>
        rw [hSgn] at hBody; dsimp only at hBody
        cases hNeq : evalFp16UnaryTensorWith (peF16Unary .abs) sgn { shape := #[1, c, h, w], dtype := .fp16 } with
        | none => rw [hNeq] at hBody; cases hBody
        | some neq =>
          rw [hNeq] at hBody; dsimp only at hBody
          cases hMask : evalFp16UnaryTensorWith evalWave3OneMinusScalarFp16 neq { shape := #[1, c, h, w], dtype := .fp16 } with
          | none => rw [hMask] at hBody; cases hBody
          | some mask =>
            rw [hMask] at hBody; dsimp only at hBody
            have hSz4 : (#[1, c, h, w] : Array Nat).size = 4 := rfl
            rw [hSz4] at hBody
            split at hBody
            · cases hBody
            · cases hSel : evalFp16BinaryTensorWith (peF16Binary .mul) mask
                (evalWave4ArgIndexRamp 4 workAxis axisDim) { shape := #[1, c, h, w], dtype := .fp16 } with
              | none => rw [hSel] at hBody; cases hBody
              | some sel =>
                rw [hSel] at hBody; dsimp only at hBody
                cases hPen : evalFp16UnaryTensorWith
                    (evalDagUnaryOp (.peChain none none (some (if selectLast then f16NegOne else natToF16Exact axisDim))))
                    neq { shape := #[1, c, h, w], dtype := .fp16 } with
                | none => rw [hPen] at hBody; cases hBody
                | some pen =>
                  rw [hPen] at hBody; dsimp only at hBody
                  cases hCand : evalFp16BinaryTensorWith (peF16Binary .add) sel pen
                      { shape := #[1, c, h, w], dtype := .fp16 } with
                  | none => rw [hCand] at hBody; cases hBody
                  | some cand =>
                    rw [hCand] at hBody; dsimp only at hBody
                    obtain ⟨hExtSh, _, hExtAt⟩ :=
                      w4_evalFp16Reduce_4D_axis (kind == .argMax) hc hh hw hAx hx hExt
                    have hocEq : oc = c ∨ oc = 1 := by rcases hAx with rfl | rfl | rfl <;> dsimp [oc] <;> simp
                    have hohEq : oh = h ∨ oh = 1 := by rcases hAx with rfl | rfl | rfl <;> dsimp [oh] <;> simp
                    have howEq : ow = w ∨ ow = 1 := by rcases hAx with rfl | rfl | rfl <;> dsimp [ow] <;> simp
                    obtain ⟨hDiffSh, hDiffAt⟩ := w4_evalFp16Binary_4D hc hh hw hx hExtSh
                      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hocEq hohEq howEq hDiff
                    obtain ⟨hSgnSh, hSgnAt⟩ := w4_evalFp16Unary_4D hc hh hw hDiffSh hSgn
                    obtain ⟨hNeqSh, hNeqAt⟩ := w4_evalFp16Unary_4D hc hh hw hSgnSh hNeq
                    obtain ⟨hMaskSh, hMaskAt⟩ := w4_evalFp16Unary_4D hc hh hw hNeqSh hMask
                    let ic := if workAxis == 1 then axisDim else 1
                    let ih := if workAxis == 2 then axisDim else 1
                    let iw := if workAxis == 3 then axisDim else 1
                    have hIdxSh : (evalWave4ArgIndexRamp 4 workAxis axisDim).shape = [1, ic, ih, iw] := by
                      rcases hAx with rfl | rfl | rfl <;> rfl
                    have hicEq : ic = c ∨ ic = 1 := by rcases hAx with rfl | rfl | rfl <;> simp [ic, hDim]
                    have hihEq : ih = h ∨ ih = 1 := by rcases hAx with rfl | rfl | rfl <;> simp [ih, hDim]
                    have hiwEq : iw = w ∨ iw = 1 := by rcases hAx with rfl | rfl | rfl <;> simp [iw, hDim]
                    obtain ⟨hSelSh, hSelAt⟩ := w4_evalFp16Binary_4D hc hh hw hMaskSh hIdxSh
                      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hicEq hihEq hiwEq hSel
                    obtain ⟨hPenSh, hPenAt⟩ := w4_evalFp16Unary_4D hc hh hw hNeqSh hPen
                    obtain ⟨hCandSh, hCandAt⟩ := w4_evalFp16Binary_4D hc hh hw hSelSh hPenSh
                      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hCand
                    obtain ⟨hySh, _, hyAt⟩ :=
                      w4_evalFp16Reduce_4D_axis selectLast hc hh hw hAx hCandSh hBody
                    refine ⟨hySh, fun ch r col => ?_⟩
                    obtain ⟨hylt, hyEq⟩ := hyAt ch r col
                    let sl := wave4Slice4D c h w workAxis ch.val r.val col.val x
                    have hslLen : sl.length = axisDim := by
                      rcases hAx with rfl | rfl | rfl <;> simp [sl, wave4Slice4D, hDim]
                    have hslPos : 1 ≤ sl.length := by
                      rw [hslLen]; rcases hAx with rfl | rfl | rfl <;> simp [hDim] <;> omega
                    have hslFin : ∀ v ∈ sl, f16IsFinite v = true := by
                      intro v hv
                      rcases hAx with rfl | rfl | rfl
                      · simp only [sl, wave4Slice4D, List.mem_map, List.mem_range] at hv
                        obtain ⟨i, hi, rfl⟩ := hv
                        have hLtX : flatIdx4D { c := c, h := h, w := w } i r.val col.val < shapeProd x.shape := by
                          rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ⟨i, hi⟩ r col
                        simp only [hLtX, ↓reduceDIte]; exact hFin _
                      · simp only [sl, wave4Slice4D, List.mem_map, List.mem_range] at hv
                        obtain ⟨i, hi, rfl⟩ := hv
                        have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val i col.val < shapeProd x.shape := by
                          rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ch ⟨i, hi⟩ col
                        simp only [hLtX, ↓reduceDIte]; exact hFin _
                      · simp only [sl, wave4Slice4D, List.mem_map, List.mem_range] at hv
                        obtain ⟨i, hi, rfl⟩ := hv
                        have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val r.val i < shapeProd x.shape := by
                          rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ch r ⟨i, hi⟩
                        simp only [hLtX, ↓reduceDIte]; exact hFin _
                    obtain ⟨bestIdx, hBest, hPeEq, hNeEq⟩ :=
                      wave4_argMaxMin_math.2 (kind == .argMax) selectLast sl hslPos (by omega) hslFin
                    refine ⟨hylt, bestIdx, hBest, ?_⟩
                    let extVal :=
                      if workAxis == 1 && w > 1 then evalWave4NeSliceExt (kind == .argMax) sl
                      else evalWave4PeSliceExt (kind == .argMax) sl
                    have hCandSlEq : wave4Slice4D c h w workAxis ch.val r.val col.val cand =
                        (List.range sl.length).map fun i =>
                          evalWave4ArgCandidateFp16 selectLast sl.length (sl.getD i 0x0000) extVal i := by
                      apply List.ext_getElem
                      · rcases hAx with rfl | rfl | rfl <;> simp [wave4Slice4D, sl]
                      · intro i hi1 hi2
                        have hiAx : i < axisDim := by
                          rcases hAx with rfl | rfl | rfl <;> simp [wave4Slice4D, hDim] at hi1 ⊢ <;> omega
                        have hiSl : i < sl.length := by rw [hslLen]; exact hiAx
                        let ci : Fin c := ⟨if workAxis == 1 then i else ch.val, by
                          rcases hAx with rfl | rfl | rfl
                          · simp [hDim] at hiAx ⊢; exact hiAx
                          · exact ch.isLt
                          · exact ch.isLt⟩
                        let ri : Fin h := ⟨if workAxis == 2 then i else r.val, by
                          rcases hAx with rfl | rfl | rfl
                          · exact r.isLt
                          · simp [hDim] at hiAx ⊢; exact hiAx
                          · exact r.isLt⟩
                        let wi : Fin w := ⟨if workAxis == 3 then i else col.val, by
                          rcases hAx with rfl | rfl | rfl
                          · exact col.isLt
                          · exact col.isLt
                          · simp [hDim] at hiAx ⊢; exact hiAx⟩
                        have hCandElem : (wave4Slice4D c h w workAxis ch.val r.val col.val cand)[i] =
                            cand.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                              by rw [hCandSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩ := by
                          rcases hAx with rfl | rfl | rfl
                          · have hLtC : flatIdx4D { c := c, h := h, w := w } i r.val col.val < shapeProd cand.shape := by
                              rw [hCandSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [wave4Slice4D, List.getElem_map, List.getElem_range, hLtC, ↓reduceDIte]; rfl
                          · have hLtC : flatIdx4D { c := c, h := h, w := w } ch.val i col.val < shapeProd cand.shape := by
                              rw [hCandSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [wave4Slice4D, List.getElem_map, List.getElem_range, hLtC, ↓reduceDIte]; rfl
                          · have hLtC : flatIdx4D { c := c, h := h, w := w } ch.val r.val i < shapeProd cand.shape := by
                              rw [hCandSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [wave4Slice4D, List.getElem_map, List.getElem_range, hLtC, ↓reduceDIte]; rfl
                        have hXElem : sl.getD i 0x0000 =
                            x.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                              by rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩ := by
                          rw [w4_list_getD_eq_getElem _ _ _ hiSl]
                          rcases hAx with rfl | rfl | rfl
                          · have hLtX : flatIdx4D { c := c, h := h, w := w } i r.val col.val < shapeProd x.shape := by
                              rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [sl, wave4Slice4D, List.getElem_map, List.getElem_range, hLtX, ↓reduceDIte]; rfl
                          · have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val i col.val < shapeProd x.shape := by
                              rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [sl, wave4Slice4D, List.getElem_map, List.getElem_range, hLtX, ↓reduceDIte]; rfl
                          · have hLtX : flatIdx4D { c := c, h := h, w := w } ch.val r.val i < shapeProd x.shape := by
                              rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                            simp only [sl, wave4Slice4D, List.getElem_map, List.getElem_range, hLtX, ↓reduceDIte]; rfl
                        rw [hCandElem]
                        simp only [List.getElem_map, List.getElem_range, hslLen, hXElem]
                        have hSelfBcast :
                            flatIdx4D { c := c, h := h, w := w }
                              (if c == 1 then 0 else ci.val) (if h == 1 then 0 else ri.val) (if w == 1 then 0 else wi.val) =
                            flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val := by
                          have h1 : (if c == 1 then 0 else ci.val) = ci.val := by
                            by_cases h1 : c = 1
                            · have := ci.isLt; simp [h1]; omega
                            · simp [h1]
                          have h2 : (if h == 1 then 0 else ri.val) = ri.val := by
                            by_cases h2 : h = 1
                            · have := ri.isLt; simp [h2]; omega
                            · simp [h2]
                          have h3 : (if w == 1 then 0 else wi.val) = wi.val := by
                            by_cases h3 : w = 1
                            · have := wi.isLt; simp [h3]; omega
                            · simp [h3]
                          rw [h1, h2, h3]
                        obtain ⟨hSlt, hPlt, hClt, hCeq⟩ := hCandAt ci ri wi
                        have hClt0 : flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val < shapeProd cand.shape := by
                          rw [hCandSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                        have hCeq' : cand.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hClt0⟩ =
                            peF16Binary .add
                              (sel.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                                by rw [hSelSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩)
                              (pen.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                                by rw [hPenSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩) := by
                          rw [show (⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hClt0⟩ : Fin (shapeProd cand.shape)) =
                              ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hClt⟩ from Fin.ext rfl]
                          rw [hCeq]
                          congr 1 <;> (congr 1; exact Fin.ext hSelfBcast)
                        rw [hCeq', hPenAt ci ri wi]
                        obtain ⟨hMlt, hIlt, hSlt', hSeq⟩ := hSelAt ci ri wi
                        have hSlt0 : flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val < shapeProd sel.shape := by
                          rw [hSelSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                        have hSeq' : sel.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hSlt0⟩ =
                            peF16Binary .mul
                              (mask.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                                by rw [hMaskSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩)
                              ((evalWave4ArgIndexRamp 4 workAxis axisDim).data ⟨flatIdx4D { c := ic, h := ih, w := iw }
                                (if ic == 1 then 0 else ci.val) (if ih == 1 then 0 else ri.val) (if iw == 1 then 0 else wi.val), hIlt⟩) := by
                          rw [show (⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hSlt0⟩ : Fin (shapeProd sel.shape)) =
                              ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hSlt'⟩ from Fin.ext rfl]
                          rw [hSeq]
                          congr 1; congr 1; exact Fin.ext hSelfBcast
                        rw [hSeq', hMaskAt ci ri wi, hNeqAt ci ri wi, hSgnAt ci ri wi]
                        have hIdxValEq : (evalWave4ArgIndexRamp 4 workAxis axisDim).data
                            ⟨flatIdx4D { c := ic, h := ih, w := iw }
                              (if ic == 1 then 0 else ci.val) (if ih == 1 then 0 else ri.val) (if iw == 1 then 0 else wi.val), hIlt⟩ =
                            natToF16Exact i := by
                          have hFlatI : flatIdx4D { c := ic, h := ih, w := iw }
                              (if ic == 1 then 0 else ci.val) (if ih == 1 then 0 else ri.val) (if iw == 1 then 0 else wi.val) = i := by
                            rcases hAx with rfl | rfl | rfl <;>
                            · simp only [ic, ih, iw, flatIdx4D, ci, ri, wi]
                              by_cases h1 : axisDim = 1
                              · have hi0 : i = 0 := by omega
                                simp [h1, hi0]
                              · simp [h1]
                          dsimp only [evalWave4ArgIndexRamp]
                          rw [hFlatI]
                          simp [Array.getD, hiAx]
                        rw [hIdxValEq]
                        obtain ⟨hXlt', hElt', hDlt', hDeq⟩ := hDiffAt ci ri wi
                        have hExtAtEq : ext.data ⟨flatIdx4D { c := oc, h := oh, w := ow }
                            (if oc == 1 then 0 else ci.val) (if oh == 1 then 0 else ri.val) (if ow == 1 then 0 else wi.val), hElt'⟩ =
                            extVal := by
                          obtain ⟨hElt0, hEeq0⟩ := hExtAt ch r col
                          have hFlatE : flatIdx4D { c := oc, h := oh, w := ow }
                              (if oc == 1 then 0 else ci.val) (if oh == 1 then 0 else ri.val) (if ow == 1 then 0 else wi.val) =
                              flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val := by
                            have hcE : (if oc == 1 then 0 else ci.val) = ch.val := by
                              rcases hAx with rfl | rfl | rfl
                              · have hlt := ch.isLt; simp only [oc, beq_self_eq_true, ↓reduceIte] at hlt ⊢; omega
                              · by_cases h1 : c = 1
                                · have hlt := ch.isLt; simp only [oc, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [oc, ci, h1]
                              · by_cases h1 : c = 1
                                · have hlt := ch.isLt; simp only [oc, show (3 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [oc, ci, h1]
                            have hrE : (if oh == 1 then 0 else ri.val) = r.val := by
                              rcases hAx with rfl | rfl | rfl
                              · by_cases h1 : h = 1
                                · have hlt := r.isLt; simp only [oh, show (1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [oh, ri, h1]
                              · have hlt := r.isLt; simp only [oh, beq_self_eq_true, ↓reduceIte] at hlt ⊢; omega
                              · by_cases h1 : h = 1
                                · have hlt := r.isLt; simp only [oh, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [oh, ri, h1]
                            have hwE : (if ow == 1 then 0 else wi.val) = col.val := by
                              rcases hAx with rfl | rfl | rfl
                              · by_cases h1 : w = 1
                                · have hlt := col.isLt; simp only [ow, show (1 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [ow, wi, h1]
                              · by_cases h1 : w = 1
                                · have hlt := col.isLt; simp only [ow, show (2 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true] at hlt ⊢; omega
                                · simp [ow, wi, h1]
                              · have hlt := col.isLt; simp only [ow, beq_self_eq_true, ↓reduceIte] at hlt ⊢; omega
                            rw [hcE, hrE, hwE]
                          have hFinEq : (⟨flatIdx4D { c := oc, h := oh, w := ow }
                              (if oc == 1 then 0 else ci.val) (if oh == 1 then 0 else ri.val) (if ow == 1 then 0 else wi.val), hElt'⟩ :
                              Fin (shapeProd ext.shape)) =
                              ⟨flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val, hElt0⟩ :=
                            Fin.ext hFlatE
                          rw [hFinEq, hEeq0]
                        have hDlt0 : flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val < shapeProd diff.shape := by
                          rw [hDiffSh]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi
                        have hDeq' : diff.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hDlt0⟩ =
                            peF16Binary .sub
                              (x.data ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val,
                                by rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ci ri wi⟩)
                              extVal := by
                          rw [show (⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hDlt0⟩ : Fin (shapeProd diff.shape)) =
                              ⟨flatIdx4D { c := c, h := h, w := w } ci.val ri.val wi.val, hDlt'⟩ from Fin.ext rfl]
                          rw [hDeq, hExtAtEq]
                          congr 1; congr 1; exact Fin.ext hSelfBcast
                        rw [hDeq']
                        rfl
                    rw [hyEq, hCandSlEq]
                    by_cases hNeCond : (workAxis == 1 && w > 1) = true
                    · simp only [hNeCond, ↓reduceIte, extVal] at hNeEq ⊢
                      exact hNeEq
                    · simp only [hNeCond, Bool.false_eq_true, ↓reduceIte, extVal] at hPeEq ⊢
                      exact hPeEq

/-- Frozen Spec 14: End-to-end 4D tensor-to-slice mathematical bridge for `ArgMax` and `ArgMin`
    across ALL 4D axes (`0, 1, 2, 3`), connecting `evalWave4ArgExtremumFp16` (size-1 exact-zero,
    direct PE/NE paths, and 11/12-step C↔H transpose-wrapped H-axis paths) to per-slice
    `IsMathArgExtremumIdx` + `natToF16Exact bestIdx`. -/
theorem wave4_argMaxMin_tensor_bridge : Vane.Spec.S_wave4_argMaxMin_tensor_bridge := by
  intro opType attrs allowViewOps c h w x y inTy hc hh hw hx hFin hEval
  unfold evalWave4ArgExtremumFp16 at hEval
  simp only [inTy, show (DType.fp16 != DType.fp16) = false from rfl, hx, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hEval
  cases hVa : (validateArgExtremumAttrs? opType attrs) with
  | error e => rw [hVa] at hEval; cases hEval
  | ok optVa =>
    cases optVa with
    | none => rw [hVa] at hEval; cases hEval
    | some va =>
      rw [hVa] at hEval
      dsimp only [Except.toOption, Option.join] at hEval
      have hSz4 : (#[1, c, h, w] : Array Nat).size = 4 := rfl
      rw [hSz4] at hEval
      let axInt : Int := if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw
      have hAxCond : ¬(axInt < 0 || axInt >= 4) = true := by
        intro hBad
        change (if (axInt < 0 || axInt >= 4) = true then none else _) = some y at hEval
        simp only [hBad, ↓reduceIte] at hEval; cases hEval
      have hAxGe0 : 0 ≤ axInt := Int.not_lt.mp fun hlt => hAxCond (by simp [hlt])
      have hAxLt4 : axInt < 4 := Int.lt_of_not_ge fun hge => hAxCond (by simp [hge])
      have hAxBadFalse : (axInt < 0 || axInt >= 4) = false := by
        cases hb : (axInt < 0 || axInt >= 4) with | false => rfl | true => exact absurd hb hAxCond
      change (if (axInt < 0 || axInt >= 4) = true then none else _) = some y at hEval
      simp only [hAxBadFalse, Bool.false_eq_true, ↓reduceIte] at hEval
      let axis := axInt.toNat
      have hAxisLt4 : axis < 4 := by omega
      let axisDim := (#[1, c, h, w] : Array Nat).getD axis 0
      have hDimOk : (axisDim == 0 || axisDim > 2048) = false := by
        cases hb : (axisDim == 0 || axisDim > 2048) with
        | false => rfl
        | true =>
          change (if (axisDim == 0 || axisDim > 2048) = true then none else _) = some y at hEval
          simp only [hb, ↓reduceIte] at hEval; cases hEval
      have hDimLe : axisDim ≤ 2048 := by
        have hNotGt : ¬(axisDim > 2048) := fun hgt => by
          have : (axisDim == 0 || axisDim > 2048) = true := by simp [hgt]
          rw [hDimOk] at this; cases this
        omega
      change (if (axisDim == 0 || axisDim > 2048) = true then none else _) = some y at hEval
      simp only [hDimOk, Bool.false_eq_true, ↓reduceIte] at hEval
      refine ⟨va, rfl, hAxGe0, hAxLt4, ?_⟩
      by_cases hDim1 : axisDim = 1
      · change (if (axisDim == 1) = true then _ else _) = some y at hEval
        simp only [hDim1, beq_self_eq_true, ↓reduceIte] at hEval
        obtain ⟨hySh, hyAt⟩ := w4_evalFp16Unary_4D hc hh hw hx hEval
        have hAxisDimEq : (if axis == 1 then 1 else c) = c ∧
            (if axis == 2 then 1 else h) = h ∧
            (if axis == 3 then 1 else w) = w := by
          have : axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · simp [h0]
          · simp [h1]; simpa [axisDim, h1] using hDim1.symm
          · simp [h2]; simpa [axisDim, h2] using hDim1.symm
          · simp [h3]; simpa [axisDim, h3] using hDim1.symm
        rw [hAxisDimEq.1, hAxisDimEq.2.1, hAxisDimEq.2.2]
        refine ⟨hySh, fun ch r col => ?_⟩
        have hylt : flatIdx4D { c := c, h := h, w := w } ch.val r.val col.val < shapeProd y.shape := by
          rw [hySh]; exact flatIdx4D_lt { c := c, h := h, w := w } ch r col
        have hSlLen1 : (wave4Slice4D c h w axis ch.val r.val col.val x).length = 1 := by
          have : axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · simp [wave4Slice4D, h0]
          · simp [wave4Slice4D, h1]; simpa [axisDim, h1] using hDim1
          · simp [wave4Slice4D, h2]; simpa [axisDim, h2] using hDim1
          · simp [wave4Slice4D, h3]; simpa [axisDim, h3] using hDim1
        have hSlLen1' : (wave4Slice4D c h w (if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw).toNat ch.val r.val col.val x).length = 1 :=
          hSlLen1
        refine ⟨hylt, 0, ?_, ?_⟩
        · refine ⟨by omega, fun j hj => ?_, fun _ j _ hlt => by omega, fun _ j hj hgt => by omega⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rw [w4_f16FiniteCmp_eq_compare_val24, w4_cmp_int_eq rfl]
          cases (va.kind == .argMax) <;> simp
        · rw [hyAt ch r col]
          exact wave4_size1_zero_math _ (hFin _)
      · have hDimNe1 : (axisDim == 1) = false := by simp [hDim1]
        change (if (axisDim == 1) = true then _ else _) = some y at hEval
        simp only [hDimNe1, Bool.false_eq_true, ↓reduceIte] at hEval
        have hAx123 : axis = 1 ∨ axis = 2 ∨ axis = 3 := by
          have : axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by omega
          rcases this with h0 | h123
          · exfalso; apply hDim1; dsimp only [axisDim]; rw [h0]; rfl
          · exact h123
        have hNeedEq : (4 == 4 && axis == 2 && (#[1, c, h, w] : Array Nat).getD 3 0 > 1) = (axis == 2 && w > 1) := rfl
        change (let needSwapCH := (4 == 4 && axis == 2 && (#[1, c, h, w] : Array Nat).getD 3 0 > 1);
          if needSwapCH && !allowViewOps then none else if !needSwapCH then _ else _) = some y at hEval
        dsimp only at hEval
        rw [hNeedEq] at hEval
        by_cases hSwap : (axis == 2 && w > 1) = true
        · have hAx2 : axis = 2 := by
            have := (Bool.and_eq_true _ _).mp hSwap
            exact of_decide_eq_true this.1
          have hwGt1 : w > 1 := by
            have := (Bool.and_eq_true _ _).mp hSwap
            exact of_decide_eq_true this.2
          simp only [hSwap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          cases hView : allowViewOps with
          | false => rw [hView] at hEval; simp at hEval
          | true =>
            rw [hView] at hEval
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hEval
            cases hTr : evalTranspose #[0, 2, 1, 3] x with
            | none => rw [hTr] at hEval; cases hEval
            | some xTr =>
              rw [hTr] at hEval; dsimp only at hEval
              obtain ⟨hxTrSh, hxTrAt⟩ := w4_evalTranspose_0213 hc hh hw hx hTr
              have hxTrFin : ∀ i : Fin (shapeProd xTr.shape), f16IsFinite (xTr.data i) = true := by
                intro i
                have hSzEq : shapeProd xTr.shape = h * (c * w) := by
                  rw [hxTrSh, shapeProd_dimsToShape4D { c := h, h := c, w := w }]
                have hiLt : i.val < h * (c * w) := hSzEq ▸ i.isLt
                have hCwPos : 0 < c * w := Nat.mul_pos hc hw
                let ri : Fin h := ⟨i.val / (c * w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
                let rem := i.val % (c * w)
                have hRemLt : rem < c * w := Nat.mod_lt _ hCwPos
                let ci : Fin c := ⟨rem / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
                let wi : Fin w := ⟨rem % w, Nat.mod_lt _ hw⟩
                have hIdxEq : flatIdx4D { c := h, h := c, w := w } ri.val ci.val wi.val = i.val := by
                  simp only [flatIdx4D, ri, ci, wi, rem]
                  have h1 := Nat.div_add_mod (i.val % (c * w)) w
                  have h2 := Nat.div_add_mod i.val (c * w)
                  rw [Nat.mul_comm (i.val / (c * w)), Nat.mul_comm ((i.val % (c * w)) / w)]
                  omega
                have hFinEq : i = ⟨flatIdx4D { c := h, h := c, w := w } ri.val ci.val wi.val,
                    by rw [hxTrSh]; exact flatIdx4D_lt { c := h, h := c, w := w } ri ci wi⟩ :=
                  Fin.ext hIdxEq.symm
                rw [hFinEq, hxTrAt ri ci wi]
                exact hFin _
              change (Option.bind (evalWave4ArgExtremumBodyFp16 va.kind va.selectLast 1 axisDim xTr
                  { shape := #[1, h, c, w], dtype := .fp16 })
                  (fun resTr => if c > 1 then evalTranspose #[0, 2, 1, 3] resTr else some resTr)) = some y at hEval
              cases hRes : evalWave4ArgExtremumBodyFp16 va.kind va.selectLast 1 axisDim xTr
                  { shape := #[1, h, c, w], dtype := .fp16 } with
              | none => rw [hRes] at hEval; cases hEval
              | some resTr =>
                rw [hRes] at hEval; dsimp only [Option.bind] at hEval
                have hDimH : axisDim = (#[1, h, c, w] : Array Nat).getD 1 0 := by
                  simp [axisDim, hAx2]
                obtain ⟨hResSh, hResAt⟩ :=
                  w4_argExtremumBody_4D_bridge va.kind va.selectLast hh hc hw (Or.inl rfl)
                    hDimH hDimLe hxTrSh hxTrFin hRes
                have hSliceEq : ∀ (ch : Fin c) (r : Fin 1) (col : Fin w),
                    wave4Slice4D h c w 1 0 ch.val col.val xTr =
                    wave4Slice4D c h w 2 ch.val r.val col.val x := by
                  intro ch r col
                  apply List.ext_getElem
                  · simp [wave4Slice4D]
                  · intro i hi1 hi2
                    have hiH : i < h := by simp [wave4Slice4D] at hi1; exact hi1
                    simp only [wave4Slice4D, List.getElem_map, List.getElem_range]
                    have hLt1 : flatIdx4D { c := h, h := c, w := w } i ch.val col.val < shapeProd xTr.shape := by
                      rw [hxTrSh]; exact flatIdx4D_lt { c := h, h := c, w := w } ⟨i, hiH⟩ ch col
                    have hLt2 : flatIdx4D { c := c, h := h, w := w } ch.val i col.val < shapeProd x.shape := by
                      rw [hx]; exact flatIdx4D_lt { c := c, h := h, w := w } ch ⟨i, hiH⟩ col
                    simp only [hLt1, hLt2, ↓reduceDIte]
                    exact hxTrAt ⟨i, hiH⟩ ch col
                have hAxDim2 : (if axis == 1 then 1 else c) = c ∧
                    (if axis == 2 then 1 else h) = 1 ∧
                    (if axis == 3 then 1 else w) = w := by
                  simp [hAx2]
                rw [hAxDim2.1, hAxDim2.2.1, hAxDim2.2.2]
                by_cases hcGt1 : c > 1
                · simp only [hcGt1, ↓reduceIte] at hEval
                  obtain ⟨hySh, hyAt⟩ := w4_evalTranspose_0213 Nat.zero_lt_one hc hw hResSh hEval
                  refine ⟨hySh, fun ch r col => ?_⟩
                  have hr0 : r.val = 0 := by omega
                  have hylt : flatIdx4D { c := c, h := 1, w := w } ch.val r.val col.val < shapeProd y.shape := by
                    rw [hySh]; exact flatIdx4D_lt { c := c, h := 1, w := w } ch r col
                  obtain ⟨hResLt, bestIdx, hBest, hResEq⟩ := hResAt ⟨0, Nat.zero_lt_one⟩ ch col
                  rw [hSliceEq ch r col] at hBest
                  have hBest' : IsMathArgExtremumIdx (va.kind == .argMax) va.selectLast
                      (wave4Slice4D c h w (if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw).toNat ch.val r.val col.val x)
                      bestIdx := by
                    rw [show (if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw).toNat = 2 from hAx2]
                    exact hBest
                  refine ⟨hylt, bestIdx, hBest', ?_⟩
                  have hFinEq : (⟨flatIdx4D { c := c, h := 1, w := w } ch.val r.val col.val, hylt⟩ : Fin (shapeProd y.shape)) =
                      ⟨flatIdx4D { c := c, h := 1, w := w } ch.val 0 col.val,
                        by rw [hySh]; exact flatIdx4D_lt { c := c, h := 1, w := w } ch ⟨0, Nat.zero_lt_one⟩ col⟩ :=
                    Fin.ext (by simp)
                  rw [hFinEq, hyAt ch ⟨0, Nat.zero_lt_one⟩ col]
                  exact hResEq
                · have hc1 : c = 1 := by omega
                  simp only [hcGt1, ↓reduceIte] at hEval
                  cases hEval
                  refine ⟨by simpa [hc1] using hResSh, fun ch r col => ?_⟩
                  have hch0 : ch.val = 0 := by omega
                  have hylt : flatIdx4D { c := c, h := 1, w := w } ch.val r.val col.val < shapeProd y.shape := by
                    have hResSh' : y.shape = [1, 1, 1, w] := by simpa [hc1] using hResSh
                    rw [hResSh']
                    have hIdx : flatIdx4D { c := c, h := 1, w := w } ch.val r.val col.val = col.val := by
                      simp [flatIdx4D, hch0]
                    rw [hIdx]; simp [shapeProd]
                  obtain ⟨hResLt, bestIdx, hBest, hResEq⟩ := hResAt ⟨0, Nat.zero_lt_one⟩ ch col
                  rw [hSliceEq ch r col] at hBest
                  have hBest' : IsMathArgExtremumIdx (va.kind == .argMax) va.selectLast
                      (wave4Slice4D c h w (if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw).toNat ch.val r.val col.val x)
                      bestIdx := by
                    rw [show (if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw).toNat = 2 from hAx2]
                    exact hBest
                  refine ⟨hylt, bestIdx, hBest', ?_⟩
                  have hFinEq : (⟨flatIdx4D { c := c, h := 1, w := w } ch.val r.val col.val, hylt⟩ : Fin (shapeProd y.shape)) =
                      ⟨flatIdx4D { c := 1, h := c, w := w } 0 ch.val col.val, hResLt⟩ :=
                    Fin.ext (by simp [flatIdx4D, hch0])
                  rw [hFinEq]
                  exact hResEq
        · have hSwapFalse : (axis == 2 && w > 1) = false := by
            cases hb : (axis == 2 && w > 1) with | false => rfl | true => exact absurd hb hSwap
          simp only [hSwapFalse, Bool.false_and, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hEval
          exact w4_argExtremumBody_4D_bridge va.kind va.selectLast hc hh hw hAx123 rfl hDimLe hx hFin hEval

-- ============================================================================
-- 8. Frozen Specs 15 & 16: Independent Softmax & LogSoftmax Finite-FP16 Math
-- ============================================================================

private def W4NonNeg (v : F16Exact) : Prop :=
  v.mag = 0 ∨ v.neg = false

private def W4GeOne (v : F16Exact) : Prop :=
  v.neg = false ∧ 0 < v.mag ∧ (0 : Int) ≤ v.exp + (Nat.log2 v.mag : Int)

private def W4LeOne (v : F16Exact) : Prop :=
  v.mag = 0 ∨ (v.neg = false ∧
    (v.exp + (Nat.log2 v.mag : Int) < 0 ∨
     (v.exp + (Nat.log2 v.mag : Int) = 0 ∧ v.mag = 2 ^ Nat.log2 v.mag)))

private theorem w4_toUInt16_toNat (n : Nat) : n.toUInt16.toNat = n % 65536 := by
  simp [Nat.toUInt16]

private theorem w4_u16_and_8000_eq_zero_of_lt {n : Nat} (hn : n < 32768) :
    (n.toUInt16 &&& 0x8000) == 0 := by
  have hBne := w4_u16_and_8000_bne_iff n.toUInt16
  rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)] at hBne
  have hFalse : (n.toUInt16 &&& 0x8000 != 0) = false := by
    rw [hBne]; simp; omega
  simpa [bne] using hFalse

private theorem w4_scaleRna_pos {m : Nat} {s : Int} (hm : 0 < m)
    (hBnd : 0 ≤ (Nat.log2 m : Int) + s) :
    2 ^ ((Nat.log2 m : Int) + s).toNat ≤ scaleRna m s := by
  have hLogLo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  unfold scaleRna
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    have hExp : Nat.log2 m + s.toNat = ((Nat.log2 m : Int) + s).toNat := by omega
    rw [← hExp, Nat.pow_add]
    exact Nat.mul_le_mul_right (2 ^ s.toNat) hLogLo
  · simp only [hs, ↓reduceIte]
    have hSplit : Nat.log2 m = ((Nat.log2 m : Int) + s).toNat + (-s).toNat := by omega
    rw [hSplit, Nat.pow_add] at hLogLo
    have hPowPos : 0 < 2 ^ (-s).toNat := Nat.two_pow_pos _
    exact (Nat.le_div_iff_mul_le hPowPos).mpr (by omega)

private theorem w4_scaleRna_le_2048 {m : Nat} (_hm : 0 < m) :
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  have hLogHi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  unfold scaleRna
  by_cases hs : (0 : Int) ≤ 10 - (Nat.log2 m : Int)
  · simp only [hs, ↓reduceIte]
    have hExp : (Nat.log2 m + 1) + (10 - (Nat.log2 m : Int)).toNat = 11 := by omega
    have h1 : m * 2 ^ (10 - (Nat.log2 m : Int)).toNat <
        2 ^ (Nat.log2 m + 1) * 2 ^ (10 - (Nat.log2 m : Int)).toNat :=
      Nat.mul_lt_mul_of_pos_right hLogHi (Nat.two_pow_pos _)
    rw [← Nat.pow_add, hExp] at h1
    omega
  · simp only [hs, ↓reduceIte]
    let k := (-(10 - (Nat.log2 m : Int))).toNat
    have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hExp : Nat.log2 m + 1 = 11 + k := by omega
    rw [hExp, Nat.pow_add] at hLogHi
    have hHalf : 2 ^ k / 2 < 2 ^ k := by omega
    have hSum : m + 2 ^ k / 2 < (2048 + 1) * 2 ^ k := by
      have : 2 ^ 11 = 2048 := rfl
      omega
    have hDiv : (m + 2 ^ k / 2) / 2 ^ k < 2049 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    exact Nat.le_of_lt_succ hDiv

private theorem w4_scaleRna_pow2_eq (l : Nat) :
    scaleRna (2 ^ l) (10 - (l : Int)) = 1024 := by
  unfold scaleRna
  by_cases hs : (0 : Int) ≤ 10 - (l : Int)
  · simp only [hs, ↓reduceIte, ← Nat.pow_add]
    have h10 : l + (10 - (l : Int)).toNat = 10 := by omega
    rw [h10]
  · simp only [hs, ↓reduceIte]
    let k := (-(10 - (l : Int))).toNat
    have hSplit : l = 10 + k := by omega
    have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hHalf : 2 ^ k / 2 < 2 ^ k := by omega
    change (2 ^ l + 2 ^ k / 2) / 2 ^ k = 1024
    rw [hSplit, Nat.pow_add, Nat.mul_comm (2 ^ 10) (2 ^ k), Nat.mul_add_div hPowPos,
      Nat.div_eq_of_lt hHalf, Nat.add_zero]

private theorem w4_scaleRna_ge_1024 {m : Nat} (hm : 0 < m) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) := by
  have h := w4_scaleRna_pos hm (s := 10 - (Nat.log2 m : Int)) (by omega)
  have h10 : ((Nat.log2 m : Int) + (10 - (Nat.log2 m : Int))).toNat = 10 := by omega
  rw [h10] at h; exact h

private theorem w4_scaleRna_subnorm_le_1024 {n : Nat} {s : Int} (hn : n ≤ 2047) (hs : s < 0) :
    scaleRna n s ≤ 1024 := by
  unfold scaleRna
  have hNotGe : ¬(0 ≤ s) := by omega
  simp only [hNotGe, ↓reduceIte]
  let k := (-s).toNat
  have hk1 : 1 ≤ k := by omega
  have hPowGe2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1; omega
  change (n + 2 ^ k / 2) / 2 ^ k ≤ 1024
  exact Nat.div_le_of_le_mul (by omega)

private theorem w4_round16_nonNeg {v : F16Exact} (hv : W4NonNeg v) :
    f16IsNonNegOrPosInf (F16Exact.round16 v) = true := by
  unfold F16Exact.round16
  by_cases hm0 : v.mag = 0
  · simp [hm0, f16IsNonNegOrPosInf]
  · have hNeg : v.neg = false := by rcases hv with h | h; exact absurd h hm0; exact h
    have hmPos : 0 < v.mag := by omega
    have hGe := w4_scaleRna_ge_1024 hmPos
    have hLe := w4_scaleRna_le_2048 hmPos
    simp only [beq_iff_eq, hm0, ↓reduceIte, hNeg, Bool.false_eq_true, Nat.zero_add]
    generalize hN1 : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) = n1 at hGe hLe ⊢
    generalize hE0 : (Nat.log2 v.mag : Int) + v.exp = e0
    by_cases hn : n1 = 2048
    · simp only [hn, ↓reduceIte]
      by_cases he16 : e0 + 1 ≥ 16
      · simp only [he16, ↓reduceIte]; decide
      · simp only [he16, ↓reduceIte]
        by_cases he14 : e0 + 1 ≥ -14
        · simp only [he14, ↓reduceIte]
          have hValLt : (e0 + 1 + 15).toNat * 1024 + (1024 - 1024) ≤ 0x7c00 := by omega
          unfold f16IsNonNegOrPosInf
          have hToNat : ((e0 + 1 + 15).toNat * 1024 + (1024 - 1024)).toUInt16.toNat =
              (e0 + 1 + 15).toNat * 1024 + (1024 - 1024) := by
            rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
          have hSign := w4_u16_and_8000_eq_zero_of_lt (n := (e0 + 1 + 15).toNat * 1024 + (1024 - 1024)) (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hSign, by rw [hToNat]; exact hValLt⟩
        · simp only [he14, ↓reduceIte]
          have hn2Le := w4_scaleRna_subnorm_le_1024 (n := 1024) (s := e0 + 1 + 14) (by omega) (by omega)
          by_cases hn2 : scaleRna 1024 (e0 + 1 + 14) = 0
          · simp only [hn2, ↓reduceIte]; decide
          · simp only [hn2, ↓reduceIte]
            unfold f16IsNonNegOrPosInf
            have hToNat : (scaleRna 1024 (e0 + 1 + 14)).toUInt16.toNat = scaleRna 1024 (e0 + 1 + 14) := by
              rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
            have hSign := w4_u16_and_8000_eq_zero_of_lt (n := scaleRna 1024 (e0 + 1 + 14)) (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hSign, by rw [hToNat]; omega⟩
    · simp only [hn, ↓reduceIte]
      by_cases he16 : e0 ≥ 16
      · simp only [he16, ↓reduceIte]; decide
      · simp only [he16, ↓reduceIte]
        by_cases he14 : e0 ≥ -14
        · simp only [he14, ↓reduceIte]
          have hValLt : (e0 + 15).toNat * 1024 + (n1 - 1024) ≤ 0x7bff := by omega
          unfold f16IsNonNegOrPosInf
          have hToNat : ((e0 + 15).toNat * 1024 + (n1 - 1024)).toUInt16.toNat =
              (e0 + 15).toNat * 1024 + (n1 - 1024) := by
            rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
          have hSign := w4_u16_and_8000_eq_zero_of_lt (n := (e0 + 15).toNat * 1024 + (n1 - 1024)) (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hSign, by rw [hToNat]; omega⟩
        · simp only [he14, ↓reduceIte]
          have hn2Le := w4_scaleRna_subnorm_le_1024 (n := n1) (s := e0 + 14) (by omega) (by omega)
          by_cases hn2 : scaleRna n1 (e0 + 14) = 0
          · simp only [hn2, ↓reduceIte]; decide
          · simp only [hn2, ↓reduceIte]
            unfold f16IsNonNegOrPosInf
            have hToNat : (scaleRna n1 (e0 + 14)).toUInt16.toNat = scaleRna n1 (e0 + 14) := by
              rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
            have hSign := w4_u16_and_8000_eq_zero_of_lt (n := scaleRna n1 (e0 + 14)) (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hSign, by rw [hToNat]; omega⟩

private theorem w4_round16_nonPos {v : F16Exact} (hv : v.mag = 0 ∨ v.neg = true) :
    f16IsNonPosOrNegInf (F16Exact.round16 v) = true := by
  by_cases hm0 : v.mag = 0
  · simp [F16Exact.round16, hm0, f16IsNonPosOrNegInf, f16PosZero]
  · have hNeg : v.neg = true := by rcases hv with h | h; exact absurd h hm0; exact h
    have hPos := w4_round16_nonNeg (v := { v with neg := false }) (Or.inr rfl)
    unfold f16IsNonNegOrPosInf at hPos
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPos
    have hRoundRel : F16Exact.round16 v = 0x0000 ∨
        (F16Exact.round16 v).toNat = 0x8000 + (F16Exact.round16 { v with neg := false }).toNat := by
      have hmPos : 0 < v.mag := by omega
      have hGe := w4_scaleRna_ge_1024 hmPos
      have hLe := w4_scaleRna_le_2048 hmPos
      unfold F16Exact.round16
      simp only [beq_iff_eq, hm0, ↓reduceIte, hNeg, Bool.false_eq_true, Nat.zero_add]
      generalize hN1 : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) = n1 at hGe hLe ⊢
      generalize hE0 : (Nat.log2 v.mag : Int) + v.exp = e0
      by_cases hn : n1 = 2048
      · simp only [hn, ↓reduceIte]
        by_cases he16 : e0 + 1 ≥ 16
        · simp only [he16, ↓reduceIte]; right; decide
        · simp only [he16, ↓reduceIte]
          by_cases he14 : e0 + 1 ≥ -14
          · simp only [he14, ↓reduceIte]; right
            rw [w4_toUInt16_toNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [he14, ↓reduceIte]
            have hn2Le := w4_scaleRna_subnorm_le_1024 (n := 1024) (s := e0 + 1 + 14) (by omega) (by omega)
            by_cases hn2 : scaleRna 1024 (e0 + 1 + 14) = 0
            · simp only [hn2, ↓reduceIte, true_or]
            · simp only [hn2, ↓reduceIte]; right
              rw [w4_toUInt16_toNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp only [hn, ↓reduceIte]
        by_cases he16 : e0 ≥ 16
        · simp only [he16, ↓reduceIte]; right; decide
        · simp only [he16, ↓reduceIte]
          by_cases he14 : e0 ≥ -14
          · simp only [he14, ↓reduceIte]; right
            rw [w4_toUInt16_toNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [he14, ↓reduceIte]
            have hn2Le := w4_scaleRna_subnorm_le_1024 (n := n1) (s := e0 + 14) (by omega) (by omega)
            by_cases hn2 : scaleRna n1 (e0 + 14) = 0
            · simp only [hn2, ↓reduceIte, true_or]
            · simp only [hn2, ↓reduceIte]; right
              rw [w4_toUInt16_toNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases hRoundRel with h0 | hOff
    · rw [h0]; rfl
    · unfold f16IsNonPosOrNegInf
      have hSign : ((F16Exact.round16 v &&& 0x8000) != 0) = true := by
        rw [w4_u16_and_8000_bne_iff, hOff]; simp
      have hMod : (F16Exact.round16 v).toNat % 32768 ≤ 31744 := by
        rw [hOff]
        have hLe := hPos.2
        have : (0x8000 + (F16Exact.round16 { v with neg := false }).toNat) % 32768 =
            (F16Exact.round16 { v with neg := false }).toNat := by omega
        omega
      simp [hSign, hMod]

private theorem w4_round16_geOne {v : F16Exact} (hv : W4GeOne v) :
    f16GeOneOrPosInf (F16Exact.round16 v) = true := by
  obtain ⟨hNeg, hmPos, hGe0⟩ := hv
  have hNN := w4_round16_nonNeg (Or.inr hNeg)
  unfold f16IsNonNegOrPosInf at hNN
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNN
  unfold f16GeOneOrPosInf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨hNN.1, ?_⟩, hNN.2⟩
  unfold F16Exact.round16
  have hmNe0 : v.mag ≠ 0 := by omega
  have hGe := w4_scaleRna_ge_1024 hmPos
  have hLe := w4_scaleRna_le_2048 hmPos
  simp only [beq_iff_eq, hmNe0, ↓reduceIte, hNeg, Bool.false_eq_true, Nat.zero_add]
  generalize hN1 : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) = n1 at hGe hLe ⊢
  generalize hE0 : (Nat.log2 v.mag : Int) + v.exp = e0
  have he0 : 0 ≤ e0 := by omega
  by_cases hn : n1 = 2048
  · simp only [hn, ↓reduceIte]
    by_cases he16 : e0 + 1 ≥ 16
    · simp only [he16, ↓reduceIte]; decide
    · have he14 : e0 + 1 ≥ -14 := by omega
      simp only [he16, he14, ↓reduceIte]
      rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hn, ↓reduceIte]
    by_cases he16 : e0 ≥ 16
    · simp only [he16, ↓reduceIte]; decide
    · have he14 : e0 ≥ -14 := by omega
      simp only [he16, he14, ↓reduceIte]
      rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem w4_round16_leOne {v : F16Exact} (hv : W4LeOne v) :
    f16InUnitInterval (F16Exact.round16 v) = true := by
  by_cases hm0 : v.mag = 0
  · simp [F16Exact.round16, hm0, f16InUnitInterval]
  · have hPos : v.neg = false ∧
        (v.exp + (Nat.log2 v.mag : Int) < 0 ∨
         (v.exp + (Nat.log2 v.mag : Int) = 0 ∧ v.mag = 2 ^ Nat.log2 v.mag)) := by
      rcases hv with h | h; exact absurd h hm0; exact h
    obtain ⟨hNeg, hTop⟩ := hPos
    have hNN := w4_round16_nonNeg (Or.inr hNeg)
    unfold f16IsNonNegOrPosInf at hNN
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNN
    unfold f16InUnitInterval
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hNN.1, ?_⟩
    have hmPos : 0 < v.mag := by omega
    have hGe := w4_scaleRna_ge_1024 hmPos
    have hLe := w4_scaleRna_le_2048 hmPos
    unfold F16Exact.round16
    simp only [beq_iff_eq, hm0, ↓reduceIte, hNeg, Bool.false_eq_true, Nat.zero_add]
    rcases hTop with hLt0 | ⟨hEq0, hPow⟩
    · generalize hN1 : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) = n1 at hGe hLe ⊢
      generalize hE0 : (Nat.log2 v.mag : Int) + v.exp = e0
      have he0Lt : e0 < 0 := by omega
      by_cases hn : n1 = 2048
      · have hNot16 : ¬(e0 + 1 ≥ 16) := by omega
        simp only [hn, hNot16, ↓reduceIte]
        by_cases he14 : e0 + 1 ≥ -14
        · simp only [he14, ↓reduceIte]
          rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [he14, ↓reduceIte]
          have hn2Le := w4_scaleRna_subnorm_le_1024 (n := 1024) (s := e0 + 1 + 14) (by omega) (by omega)
          by_cases hn2 : scaleRna 1024 (e0 + 1 + 14) = 0
          · simp only [hn2, ↓reduceIte]; decide
          · simp only [hn2, ↓reduceIte]
            rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
      · have hNot16 : ¬(e0 ≥ 16) := by omega
        simp only [hn, hNot16, ↓reduceIte]
        by_cases he14 : e0 ≥ -14
        · simp only [he14, ↓reduceIte]
          rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [he14, ↓reduceIte]
          have hn2Le := w4_scaleRna_subnorm_le_1024 (n := n1) (s := e0 + 14) (by omega) (by omega)
          by_cases hn2 : scaleRna n1 (e0 + 14) = 0
          · simp only [hn2, ↓reduceIte]; decide
          · simp only [hn2, ↓reduceIte]
            rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
    · have hn1Eq : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) = 1024 := by
        have h1 : scaleRna v.mag (10 - (Nat.log2 v.mag : Int)) =
            scaleRna (2 ^ Nat.log2 v.mag) (10 - (Nat.log2 v.mag : Int)) := by
          exact congrArg (fun x => scaleRna x (10 - (Nat.log2 v.mag : Int))) hPow
        rw [h1, w4_scaleRna_pow2_eq]
      have he0Eq : (Nat.log2 v.mag : Int) + v.exp = 0 := by omega
      simp [hn1Eq, he0Eq]

private theorem w4_ofBits_nonNeg {u : UInt16} (hu : f16IsNonNegOrPosInf u = true) :
    W4NonNeg (F16Exact.ofBits u) := by
  unfold f16IsNonNegOrPosInf at hu
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  have hShr : (u >>> 15 == 1) = false := by
    rw [w4_u16_shr15_eq_one_iff u]; simp; omega
  unfold F16Exact.ofBits
  simp only [hShr]
  split <;> exact Or.inr rfl

private theorem w4_ofBits_nonPos {u : UInt16} (hu : f16IsNonPosOrNegInf u = true) :
    (F16Exact.ofBits u).mag = 0 ∨ (F16Exact.ofBits u).neg = true := by
  unfold f16IsNonPosOrNegInf at hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  rcases hu with rfl | ⟨hSign, _⟩
  · exact Or.inl rfl
  · rw [w4_u16_and_8000_bne_iff u] at hSign
    have hGe : 32768 ≤ u.toNat := of_decide_eq_true hSign
    have hShr : (u >>> 15 == 1) = true := by
      rw [w4_u16_shr15_eq_one_iff u]; exact decide_eq_true hGe
    unfold F16Exact.ofBits
    simp only [hShr]
    split <;> exact Or.inr rfl

private theorem w4_u16_exp_frac_of_lt32768 {u : UInt16} (hu : u.toNat < 32768) :
    ((u >>> 10) &&& 0x1f).toNat = u.toNat / 1024 ∧ (u &&& 0x3ff).toNat = u.toNat % 1024 := by
  constructor
  · rw [UInt16.toNat_and, UInt16.toNat_shiftRight]
    have hLt32 : u.toNat / 1024 < 32 := by omega
    change (u.toNat >>> 10) &&& 31 = u.toNat / 1024
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 10 = 1024 from rfl]
    have hMod : (u.toNat / 1024) &&& (2 ^ 5 - 1) = (u.toNat / 1024) % 2 ^ 5 :=
      Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, hMod]
    exact Nat.mod_eq_of_lt hLt32
  · rw [UInt16.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod u.toNat 10

private theorem w4_ofBits_leOne {u : UInt16} (hu : f16InUnitInterval u = true) :
    W4LeOne (F16Exact.ofBits u) := by
  unfold f16InUnitInterval at hu
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  have hShr : (u >>> 15 == 1) = false := by
    rw [w4_u16_shr15_eq_one_iff u]; simp; omega
  obtain ⟨hExp, hFrac⟩ := w4_u16_exp_frac_of_lt32768 (by omega : u.toNat < 32768)
  unfold F16Exact.ofBits
  simp only [hShr, hExp, hFrac]
  by_cases hE0 : u.toNat / 1024 = 0
  · simp only [hE0, beq_self_eq_true, ↓reduceIte]
    by_cases hF0 : u.toNat % 1024 = 0
    · exact Or.inl hF0
    · right; refine ⟨rfl, Or.inl ?_⟩
      have hLogLt : Nat.log2 (u.toNat % 1024) < 10 :=
        (Nat.log2_lt (by omega)).mpr (by omega : u.toNat % 1024 < 2 ^ 10)
      dsimp only; omega
  · simp only [beq_iff_eq, hE0, ↓reduceIte]
    have hLog10 : Nat.log2 (1024 + u.toNat % 1024) = 10 := by
      have h1 := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 10 ≤ 1024 + u.toNat % 1024)
      have h2 := (Nat.log2_lt (by omega)).mpr (by omega : 1024 + u.toNat % 1024 < 2 ^ 11)
      omega
    right; refine ⟨rfl, ?_⟩
    dsimp only
    rw [hLog10]
    by_cases hE15 : u.toNat / 1024 = 15
    · right
      have hF0 : u.toNat % 1024 = 0 := by omega
      refine ⟨by omega, by simp [hF0]⟩
    · left; omega

private theorem w4_ofBits_geOne {u : UInt16} (hu : f16GeOneOrPosInf u = true) :
    W4GeOne (F16Exact.ofBits u) := by
  unfold f16GeOneOrPosInf at hu
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  have hShr : (u >>> 15 == 1) = false := by
    rw [w4_u16_shr15_eq_one_iff u]; simp; omega
  obtain ⟨hExp, hFrac⟩ := w4_u16_exp_frac_of_lt32768 (by omega : u.toNat < 32768)
  have hExpGe15 : 15 ≤ u.toNat / 1024 := by omega
  have hLog10 : Nat.log2 (1024 + u.toNat % 1024) = 10 := by
    have h1 := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 10 ≤ 1024 + u.toNat % 1024)
    have h2 := (Nat.log2_lt (by omega)).mpr (by omega : 1024 + u.toNat % 1024 < 2 ^ 11)
    omega
  unfold F16Exact.ofBits
  simp only [hShr, hExp, hFrac, show (u.toNat / 1024 == 0) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, by dsimp only; omega, ?_⟩
  dsimp only; rw [hLog10]; omega

private theorem w4_peRed_add_nonNeg {a b : F16Exact} (ha : W4NonNeg a) (hb : W4NonNeg b) :
    W4NonNeg (F16Exact.add a b) := by
  unfold F16Exact.add
  have hsa : 0 ≤ a.sigAt (min a.exp b.exp) := by
    unfold F16Exact.sigAt
    rcases ha with hm0 | hneg
    · simp [hm0]
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      exact Int.natCast_nonneg _
  have hsb : 0 ≤ b.sigAt (min a.exp b.exp) := by
    unfold F16Exact.sigAt
    rcases hb with hm0 | hneg
    · simp [hm0]
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      exact Int.natCast_nonneg _
  right
  dsimp only
  simp only [decide_eq_false_iff_not, Int.not_lt]
  omega

private theorem w4_geOne_sigAt_ge_pow {v : F16Exact} {e : Int} (hv : W4GeOne v) (he : e ≤ v.exp) :
    0 ≤ -e → (2 ^ (-e).toNat : Int) ≤ v.sigAt e := by
  intro hNegE
  obtain ⟨hNeg, hmPos, hGe0⟩ := hv
  unfold F16Exact.sigAt
  simp only [hNeg, Bool.false_eq_true, ↓reduceIte]
  have hLogLo : 2 ^ Nat.log2 v.mag ≤ v.mag := Nat.log2_self_le (by omega)
  have hExpLe : (-e).toNat ≤ Nat.log2 v.mag + (v.exp - e).toNat := by omega
  have h1 : 2 ^ (-e).toNat ≤ 2 ^ (Nat.log2 v.mag + (v.exp - e).toNat) :=
    Nat.pow_le_pow_right (by omega) hExpLe
  rw [Nat.pow_add] at h1
  have h2 : 2 ^ Nat.log2 v.mag * 2 ^ (v.exp - e).toNat ≤ v.mag * 2 ^ (v.exp - e).toNat :=
    Nat.mul_le_mul_right _ hLogLo
  exact Int.ofNat_le.mpr (Nat.le_trans h1 h2)

private theorem w4_peRed_add_geOne_left {a b : F16Exact} (ha : W4GeOne a) (hb : W4NonNeg b) :
    W4GeOne (F16Exact.add a b) := by
  unfold F16Exact.add
  let e := min a.exp b.exp
  have haSigEq : a.sigAt e = ((a.mag * 2 ^ (a.exp - e).toNat : Nat) : Int) := by
    unfold F16Exact.sigAt; simp [ha.1]
  have haSigPos : 0 < a.sigAt e := by
    rw [haSigEq]
    have h1 : 0 < a.mag * 2 ^ (a.exp - e).toNat := Nat.mul_pos ha.2.1 (Nat.two_pow_pos (a.exp - e).toNat)
    omega
  have hbSigNonNeg : 0 ≤ b.sigAt e := by
    unfold F16Exact.sigAt
    rcases hb with hm0 | hneg
    · simp [hm0]
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      exact Int.natCast_nonneg _
  have hNotLt : decide (a.sigAt e + b.sigAt e < 0) = false := by simp; omega
  have hNatAbsGe : a.mag * 2 ^ (a.exp - e).toNat ≤ (a.sigAt e + b.sigAt e).natAbs := by omega
  refine ⟨hNotLt, (show 0 < (a.sigAt e + b.sigAt e).natAbs by omega), ?_⟩
  dsimp only
  by_cases heNonNeg : 0 ≤ e
  · change (0 : Int) ≤ e + (Nat.log2 (a.sigAt e + b.sigAt e).natAbs : Int); omega
  · have hPowA : 2 ^ (-e).toNat ≤ a.mag * 2 ^ (a.exp - e).toNat := by
      have h1 := w4_geOne_sigAt_ge_pow ha (Int.min_le_left a.exp b.exp) (by omega)
      rw [haSigEq] at h1
      exact Int.ofNat_le.mp h1
    have hPowSum : 2 ^ (-e).toNat ≤ (a.sigAt e + b.sigAt e).natAbs := Nat.le_trans hPowA hNatAbsGe
    have hLogGe : (-e).toNat ≤ Nat.log2 (a.sigAt e + b.sigAt e).natAbs :=
      (Nat.le_log2 (by omega)).mpr hPowSum
    change (0 : Int) ≤ e + (Nat.log2 (a.sigAt e + b.sigAt e).natAbs : Int); omega

private theorem w4_peRed_add_geOne_right {a b : F16Exact} (ha : W4NonNeg a) (hb : W4GeOne b) :
    W4GeOne (F16Exact.add a b) := by
  have hComm : F16Exact.add a b = F16Exact.add b a := by
    unfold F16Exact.add
    dsimp only
    rw [Int.min_comm, Int.add_comm]
  rw [hComm]
  exact w4_peRed_add_geOne_left hb ha

private theorem w4_round11Unbounded_nonNeg {v : F16Exact} (hv : W4NonNeg v) :
    W4NonNeg (F16Exact.round11Unbounded v) := by
  unfold F16Exact.round11Unbounded
  by_cases hm0 : v.mag = 0
  · simp [hm0, W4NonNeg]
  · have hNeg : v.neg = false := by rcases hv with h | h; exact absurd h hm0; exact h
    simp only [beq_iff_eq, hm0, ↓reduceIte, hNeg]
    split <;> exact Or.inr rfl

private theorem w4_round11Unbounded_geOne {v : F16Exact} (hv : W4GeOne v) :
    W4GeOne (F16Exact.round11Unbounded v) := by
  obtain ⟨hNeg, hmPos, hGe0⟩ := hv
  unfold F16Exact.round11Unbounded
  simp only [beq_iff_eq, show v.mag ≠ 0 by omega, ↓reduceIte, hNeg]
  have hGe := w4_scaleRna_ge_1024 hmPos
  have hLe := w4_scaleRna_le_2048 hmPos
  let n := scaleRna v.mag (10 - (Nat.log2 v.mag : Int))
  by_cases hn : n = 2048
  · simp only [n, hn, ↓reduceIte]
    refine ⟨rfl, by dsimp only; omega, ?_⟩
    dsimp only
    have : Nat.log2 1024 = 10 := by decide
    rw [this]; omega
  · simp only [n, hn, ↓reduceIte]
    refine ⟨rfl, by dsimp only; omega, ?_⟩
    dsimp only
    have hLog10 : Nat.log2 n = 10 := by
      have h1 := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 10 ≤ n)
      have h2 := (Nat.log2_lt (by omega)).mpr (by omega : n < 2 ^ 11)
      omega
    rw [hLog10]; omega

private theorem w4_round24_nonNeg {v : F16Exact} (hv : W4NonNeg v) :
    W4NonNeg (F16Exact.round24 v) := by
  unfold F16Exact.round24
  by_cases hm0 : v.mag = 0
  · simp [hm0, W4NonNeg]
  · have hNeg : v.neg = false := by rcases hv with h | h; exact absurd h hm0; exact h
    simp only [beq_iff_eq, hm0, ↓reduceIte]
    by_cases hl : Nat.log2 v.mag < 24
    · simp only [hl, ↓reduceIte]; exact Or.inr hNeg
    · simp only [hl, ↓reduceIte]; split <;> exact Or.inr hNeg

private theorem w4_round24_geOne {v : F16Exact} (hv : W4GeOne v) :
    W4GeOne (F16Exact.round24 v) := by
  obtain ⟨hNeg, hmPos, hGe0⟩ := hv
  unfold F16Exact.round24
  simp only [beq_iff_eq, show v.mag ≠ 0 by omega, ↓reduceIte]
  by_cases hl : Nat.log2 v.mag < 24
  · simp only [hl, ↓reduceIte]; exact ⟨hNeg, hmPos, hGe0⟩
  · simp only [hl, ↓reduceIte]
    have hGe := w4_scaleRna_pos hmPos (s := 23 - (Nat.log2 v.mag : Int)) (by omega)
    have h23 : ((Nat.log2 v.mag : Int) + (23 - (Nat.log2 v.mag : Int))).toNat = 23 := by omega
    rw [h23] at hGe
    have hLogHi : v.mag < 2 ^ (Nat.log2 v.mag + 1) := Nat.lt_log2_self
    have hLe : scaleRna v.mag (23 - (Nat.log2 v.mag : Int)) ≤ 16777216 := by
      unfold scaleRna
      have hNegS : ¬((0 : Int) ≤ 23 - (Nat.log2 v.mag : Int)) := by omega
      simp only [hNegS, ↓reduceIte]
      let k := (-(23 - (Nat.log2 v.mag : Int))).toNat
      have hk : Nat.log2 v.mag + 1 = 24 + k := by omega
      rw [hk, Nat.pow_add] at hLogHi
      have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hHalf : 2 ^ k / 2 < 2 ^ k := by omega
      have hSum : v.mag + 2 ^ k / 2 < (16777216 + 1) * 2 ^ k := by
        have : 2 ^ 24 = 16777216 := rfl
        omega
      have hDiv : (v.mag + 2 ^ k / 2) / 2 ^ k < 16777217 :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      exact Nat.le_of_lt_succ hDiv
    let n := scaleRna v.mag (23 - (Nat.log2 v.mag : Int))
    by_cases hn : n = 16777216
    · simp only [n, hn, ↓reduceIte]
      refine ⟨hNeg, by dsimp only; omega, ?_⟩
      dsimp only
      have : Nat.log2 8388608 = 23 := by decide
      rw [this]; omega
    · simp only [n, hn, ↓reduceIte]
      refine ⟨hNeg, by dsimp only; omega, ?_⟩
      dsimp only
      have hLog23 : Nat.log2 n = 23 := by
        have h1 := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 23 ≤ n)
        have h2 := (Nat.log2_lt (by omega)).mpr (by omega : n < 2 ^ 24)
        omega
      rw [hLog23]; omega

private theorem w4_peRedAdd11_nonNeg {a b : F16Exact} (ha : W4NonNeg a) (hb : W4NonNeg b) :
    W4NonNeg (peRedAdd11 a b) :=
  w4_round11Unbounded_nonNeg (w4_peRed_add_nonNeg ha hb)

private theorem w4_peRedAdd11_geOne_left {a b : F16Exact} (ha : W4GeOne a) (hb : W4NonNeg b) :
    W4GeOne (peRedAdd11 a b) :=
  w4_round11Unbounded_geOne (w4_peRed_add_geOne_left ha hb)

private theorem w4_peRedAdd11_geOne_right {a b : F16Exact} (ha : W4NonNeg a) (hb : W4GeOne b) :
    W4GeOne (peRedAdd11 a b) :=
  w4_round11Unbounded_geOne (w4_peRed_add_geOne_right ha hb)

private theorem w4_peRedAdd24_nonNeg {a b : F16Exact} (ha : W4NonNeg a) (hb : W4NonNeg b) :
    W4NonNeg (peRedAdd24 a b) :=
  w4_round24_nonNeg (w4_peRed_add_nonNeg ha hb)

private theorem w4_peRedAdd24_geOne_left {a b : F16Exact} (ha : W4GeOne a) (hb : W4NonNeg b) :
    W4GeOne (peRedAdd24 a b) :=
  w4_round24_geOne (w4_peRed_add_geOne_left ha hb)

private theorem w4_peRedAdd24_geOne_right {a b : F16Exact} (ha : W4NonNeg a) (hb : W4GeOne b) :
    W4GeOne (peRedAdd24 a b) :=
  w4_round24_geOne (w4_peRed_add_geOne_right ha hb)

set_option maxRecDepth 4096 in
private theorem w4_peRedInvDeltaHex_size : peRedInvDeltaHex.toUTF8.size = 512 := by
  simp only [String.toUTF8_eq_toByteArray, String.size_toByteArray]
  unfold peRedInvDeltaHex; decide

set_option maxRecDepth 4096 in
private theorem w4_peRedInvDeltaHex_b0 :
    peRedInvDeltaHex.toUTF8[0]'(by rw [w4_peRedInvDeltaHex_size]; omega) = 48 := by
  simp only [String.toUTF8_eq_toByteArray]
  unfold peRedInvDeltaHex; decide

set_option maxRecDepth 4096 in
private theorem w4_peRedInvDeltaHex_b1 :
    peRedInvDeltaHex.toUTF8[1]'(by rw [w4_peRedInvDeltaHex_size]; omega) = 48 := by
  simp only [String.toUTF8_eq_toByteArray]
  unfold peRedInvDeltaHex; decide

/-- Algebraic proof (zero 1024-entry table reduction!) that every entry of `peRedInvTable`
    lies in `[0x0000, 0x3c00]`: at `f = 0` delta code is `0` (`0x3c00`), and for `1 ≤ f < 1024`
    `peRedExactInvBase f ≤ 0x3bfe` so `adj ≤ base + 1 ≤ 0x3bff < 0x3c00`. -/
private theorem w4_peRedInvTable_unit_at (f : Nat) (hf : f < 1024) :
    f16InUnitInterval (peRedInvTable.getD f 0x3c00) = true := by
  have hAt : peRedInvTable.getD f 0x3c00 =
      (let bs := peRedInvDeltaHex.toUTF8
       let byteIdx := f / 4
       let hi := if h : 2 * byteIdx < bs.size then peRedHexNibble bs[2 * byteIdx] else 0
       let lo := if h : 2 * byteIdx + 1 < bs.size then peRedHexNibble bs[2 * byteIdx + 1] else 0
       let byteVal := (hi <<< 4) ||| lo
       let code := (byteVal >>> ((f % 4) * 2)) &&& 3
       let base := (peRedExactInvBase f).toNat
       (if code == 1 then base + 1 else if code == 2 then base - 1 else base).toUInt16) := by
    unfold peRedInvTable peRedDecodeDeltaTable
    simp [Array.getD, hf]
  rw [hAt]
  by_cases hf0 : f = 0
  · subst hf0
    have hSz0 : 2 * (0 / 4) < peRedInvDeltaHex.toUTF8.size := by rw [w4_peRedInvDeltaHex_size]; omega
    have hSz1 : 2 * (0 / 4) + 1 < peRedInvDeltaHex.toUTF8.size := by rw [w4_peRedInvDeltaHex_size]; omega
    dsimp only
    simp only [hSz0, hSz1, ↓reduceDIte]
    have hb0 : peRedInvDeltaHex.toUTF8[2 * (0 / 4)] = 48 := w4_peRedInvDeltaHex_b0
    have hb1 : peRedInvDeltaHex.toUTF8[2 * (0 / 4) + 1] = 48 := w4_peRedInvDeltaHex_b1
    rw [hb0, hb1]
    decide
  · have hBaseLe : (peRedExactInvBase f).toNat ≤ 0x3bfe := by
      unfold peRedExactInvBase
      simp only [beq_iff_eq, hf0, ↓reduceIte]
      have hmLt : (4194304 + (1024 + f)) / (2 * (1024 + f)) < 2047 :=
        Nat.div_lt_of_lt_mul (by omega)
      have hNotGe : ¬((4194304 + (1024 + f)) / (2 * (1024 + f)) ≥ 2048) := by omega
      simp only [hNotGe, ↓reduceIte]
      rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega
    let bs := peRedInvDeltaHex.toUTF8
    let byteIdx := f / 4
    let hi := if h : 2 * byteIdx < bs.size then peRedHexNibble bs[2 * byteIdx] else 0
    let lo := if h : 2 * byteIdx + 1 < bs.size then peRedHexNibble bs[2 * byteIdx + 1] else 0
    let byteVal := (hi <<< 4) ||| lo
    let code := (byteVal >>> ((f % 4) * 2)) &&& 3
    let base := (peRedExactInvBase f).toNat
    let adj := if code == 1 then base + 1 else if code == 2 then base - 1 else base
    have hAdjLe : adj ≤ 0x3bff := by
      dsimp only [adj]
      split
      · omega
      · split <;> omega
    unfold f16InUnitInterval
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hToNat : adj.toUInt16.toNat = adj := by rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨w4_u16_and_8000_eq_zero_of_lt (n := adj) (by omega), by rw [hToNat]; omega⟩

private theorem w4_evalPeRedPostOp_inv_unit {acc : F16Exact} (hAcc : W4GeOne acc) :
    f16InUnitInterval (evalPeRedPostOp 1 acc) = true := by
  unfold evalPeRedPostOp peRedNorm11
  have hR := w4_round11Unbounded_geOne hAcc
  obtain ⟨hNeg, hmPos, hGe0⟩ := hR
  simp only [beq_iff_eq, show (F16Exact.round11Unbounded acc).mag ≠ 0 by omega, ↓reduceIte, hNeg]
  let r := F16Exact.round11Unbounded acc
  let l := Nat.log2 r.mag
  let m := if l < 10 then r.mag <<< (10 - l) else r.mag
  have hR11 : r.mag = 1024 ∨ (1024 ≤ r.mag ∧ r.mag < 2048) := by
    change (F16Exact.round11Unbounded acc).mag = 1024 ∨
      (1024 ≤ (F16Exact.round11Unbounded acc).mag ∧ (F16Exact.round11Unbounded acc).mag < 2048)
    have hGe := w4_scaleRna_ge_1024 hAcc.2.1
    have hLe := w4_scaleRna_le_2048 hAcc.2.1
    have hAccMagNe : acc.mag ≠ 0 := by have := hAcc.2.1; omega
    unfold F16Exact.round11Unbounded
    simp only [beq_iff_eq, hAccMagNe, ↓reduceIte]
    generalize hN : scaleRna acc.mag (10 - (Nat.log2 acc.mag : Int)) = n at hGe hLe ⊢
    by_cases hn : n = 2048
    · simp only [hn, ↓reduceIte]; exact Or.inl trivial
    · simp only [hn, ↓reduceIte]; exact Or.inr ⟨hGe, by omega⟩
  have hl10 : l = 10 := by
    have hLo : 2 ^ 10 ≤ r.mag := by rcases hR11 with h | ⟨h1, _⟩ <;> omega
    have hHi : r.mag < 2 ^ 11 := by rcases hR11 with h | ⟨_, h2⟩ <;> omega
    have h1 := (Nat.le_log2 (by omega)).mpr hLo
    have h2 := (Nat.log2_lt (by omega)).mpr hHi
    omega
  have hmEq : m = r.mag := by dsimp only [m]; rw [hl10]; simp
  have hfLt : m - 1024 < 1024 := by rw [hmEq]; rcases hR11 with h | ⟨h1, h2⟩ <;> omega
  have hBaseUnit := w4_peRedInvTable_unit_at (m - 1024) hfLt
  have hBaseLeOne := w4_ofBits_leOne hBaseUnit
  apply w4_round16_leOne
  rcases hBaseLeOne with hm0 | ⟨_, hBTop⟩
  · exact Or.inl hm0
  · right
    refine ⟨rfl, ?_⟩
    have hGe0' : (0 : Int) ≤ r.exp + (l : Int) := hGe0
    rcases hBTop with hLt | ⟨hEq, hPow⟩
    · left; change (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).exp - (r.exp + (l : Int)) +
        (Nat.log2 (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).mag : Int) < 0
      omega
    · by_cases he0 : r.exp + (l : Int) = 0
      · right
        change (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).exp - (r.exp + (l : Int)) +
            (Nat.log2 (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).mag : Int) = 0 ∧ _
        exact ⟨by omega, hPow⟩
      · left
        change (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).exp - (r.exp + (l : Int)) +
          (Nat.log2 (F16Exact.ofBits (peRedInvTable.getD (m - 1024) 0x3c00)).mag : Int) < 0
        omega

private theorem w4_stripFold_geOne (n : Nat) (base b0 : Nat) (blockVal : Nat → F16Exact)
    (hb0Lt : b0 < 4) (hOff0 : ¬(base + b0 * 8 ≥ n))
    (hNN : ∀ b, W4NonNeg (blockVal b)) (hGe0 : W4GeOne (blockVal b0)) :
    W4GeOne ((List.range 4).foldl (fun sv b =>
      let off := base + b * 8
      if off >= n then sv
      else
        let bv := blockVal b
        if b == 0 then bv else peRedAdd11 sv bv) ⟨false, 0, 0⟩) := by
  have hZeroNN : W4NonNeg ⟨false, 0, 0⟩ := Or.inl rfl
  have hBeforeNN : ∀ (bs : List Nat) (sv : F16Exact), W4NonNeg sv →
      W4NonNeg (bs.foldl (fun sv b =>
        let off := base + b * 8
        if off >= n then sv
        else if b == 0 then blockVal b else peRedAdd11 sv (blockVal b)) sv) := by
    intro bs
    induction bs with
    | nil => intro sv hsv; exact hsv
    | cons b rest ih =>
      intro sv hsv
      dsimp only [List.foldl_cons]
      apply ih
      split
      · exact hsv
      · split
        · exact hNN b
        · exact w4_peRedAdd11_nonNeg hsv (hNN b)
  have hAfterGe : ∀ (bs : List Nat) (sv : F16Exact), (∀ b ∈ bs, b ≠ 0) → W4GeOne sv →
      W4GeOne (bs.foldl (fun sv b =>
        let off := base + b * 8
        if off >= n then sv
        else if b == 0 then blockVal b else peRedAdd11 sv (blockVal b)) sv) := by
    intro bs
    induction bs with
    | nil => intro sv _ hsv; exact hsv
    | cons b rest ih =>
      intro sv hNe0 hsv
      dsimp only [List.foldl_cons]
      apply ih _ (fun b' hb' => hNe0 b' (List.mem_cons_of_mem b hb'))
      have hbNe0 : (b == 0) = false := by simp [hNe0 b List.mem_cons_self]
      split
      · exact hsv
      · simp only [hbNe0, Bool.false_eq_true, ↓reduceIte]
        exact w4_peRedAdd11_geOne_left hsv (hNN b)
  have hRange4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hRange4]
  have : b0 = 0 ∨ b0 = 1 ∨ b0 = 2 ∨ b0 = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [List.foldl_cons, hOff0, ↓reduceIte, beq_self_eq_true]
    exact hAfterGe [1, 2, 3] _ (by intro b hb; simp at hb; omega) hGe0
  · simp only [List.foldl_cons]
    have hnn0 := hBeforeNN [0] ⟨false, 0, 0⟩ hZeroNN
    simp only [List.foldl_cons, List.foldl_nil] at hnn0
    simp only [hOff0, ↓reduceIte, show (1 == 0) = false from rfl, Bool.false_eq_true]
    exact hAfterGe [2, 3] _ (by intro b hb; simp at hb; omega) (w4_peRedAdd11_geOne_right hnn0 hGe0)
  · simp only [List.foldl_cons]
    have hnn1 := hBeforeNN [0, 1] ⟨false, 0, 0⟩ hZeroNN
    simp only [List.foldl_cons, List.foldl_nil] at hnn1
    simp only [hOff0, ↓reduceIte, show (2 == 0) = false from rfl, Bool.false_eq_true]
    exact hAfterGe [3] _ (by intro b hb; simp at hb; omega) (w4_peRedAdd11_geOne_right hnn1 hGe0)
  · simp only [List.foldl_cons, List.foldl_nil]
    have hnn2 := hBeforeNN [0, 1, 2] ⟨false, 0, 0⟩ hZeroNN
    simp only [List.foldl_cons, List.foldl_nil] at hnn2
    simp only [hOff0, ↓reduceIte, show (3 == 0) = false from rfl, Bool.false_eq_true]
    exact w4_peRedAdd11_geOne_right hnn2 hGe0

private def w4PeReduce8 (f : Nat → F16Exact) : F16Exact :=
  let g0 := peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2)
  let g1 := peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5)
  let g2 := peRedAdd11 (f 6) (f 7)
  peRedAdd11 (peRedAdd11 g0 g1) g2

private def w4PeReduceStrip (ex : List UInt16) (s : Nat) : F16Exact :=
  let base := s * 32
  (List.range 4).foldl (fun sv b =>
    let off := base + b * 8
    if off >= ex.length then sv
    else
      let bv := w4PeReduce8 fun lane =>
        let x := off + lane
        if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩
      if b == 0 then bv else peRedAdd11 sv bv
  ) ⟨false, 0, 0⟩

private def w4PeSliceAcc (ex : List UInt16) : F16Exact :=
  let numStrips := (ex.length + 31) / 32
  let (evenAcc, oddAcc) := (List.range numStrips).foldl (fun (eAcc, oAcc) s =>
    let sv := w4PeReduceStrip ex s
    if s % 2 == 0 then (peRedAdd24 eAcc sv, oAcc)
    else (eAcc, peRedAdd24 oAcc sv)
  ) (⟨false, 0, 0⟩, ⟨false, 0, 0⟩)
  peRedAdd24 ⟨false, 0, 0⟩ (peRedAdd24 evenAcc oddAcc)

private theorem w4_peSliceSum_acc_geOne (ex : List UInt16)
    (hUnit : ∀ e ∈ ex, f16InUnitInterval e = true)
    (hHasOne : f16PosOne ∈ ex) :
    W4GeOne (w4PeSliceAcc ex) := by
  have hZeroNN : W4NonNeg ⟨false, 0, 0⟩ := Or.inl rfl
  have hElemNN : ∀ x : Nat, W4NonNeg (if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩) := by
    intro x
    split
    · next hx =>
      have hMem : ex.getD x 0x0000 ∈ ex := by
        rw [w4_list_getD_eq_getElem _ _ _ hx]; exact List.getElem_mem hx
      have hU := hUnit _ hMem
      apply w4_ofBits_nonNeg
      unfold f16InUnitInterval at hU; unfold f16IsNonNegOrPosInf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU ⊢
      exact ⟨hU.1, by omega⟩
    · exact hZeroNN
  have hRed8NN : ∀ f : Nat → F16Exact, (∀ l, W4NonNeg (f l)) → W4NonNeg (w4PeReduce8 f) := fun f hf =>
    w4_peRedAdd11_nonNeg
      (w4_peRedAdd11_nonNeg (w4_peRedAdd11_nonNeg (w4_peRedAdd11_nonNeg (hf 0) (hf 1)) (hf 2))
        (w4_peRedAdd11_nonNeg (w4_peRedAdd11_nonNeg (hf 3) (hf 4)) (hf 5)))
      (w4_peRedAdd11_nonNeg (hf 6) (hf 7))
  have hRed8Ge1 : ∀ (f : Nat → F16Exact) (l0 : Nat), l0 < 8 →
      (∀ l, W4NonNeg (f l)) → W4GeOne (f l0) → W4GeOne (w4PeReduce8 f) := by
    intro f l0 hl0 hf h1
    have h012 : W4NonNeg (peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2)) :=
      w4_peRedAdd11_nonNeg (w4_peRedAdd11_nonNeg (hf 0) (hf 1)) (hf 2)
    have h345 : W4NonNeg (peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5)) :=
      w4_peRedAdd11_nonNeg (w4_peRedAdd11_nonNeg (hf 3) (hf 4)) (hf 5)
    have h67 : W4NonNeg (peRedAdd11 (f 6) (f 7)) := w4_peRedAdd11_nonNeg (hf 6) (hf 7)
    have : l0 = 0 ∨ l0 = 1 ∨ l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 ∨ l0 = 6 ∨ l0 = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left h1 (hf 1)) (hf 2)) h345) h67
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right (hf 0) h1) (hf 2)) h345) h67
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right (w4_peRedAdd11_nonNeg (hf 0) (hf 1)) h1) h345) h67
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right h012 (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_left h1 (hf 4)) (hf 5))) h67
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right h012 (w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right (hf 3) h1) (hf 5))) h67
    · exact w4_peRedAdd11_geOne_left (w4_peRedAdd11_geOne_right h012 (w4_peRedAdd11_geOne_right (w4_peRedAdd11_nonNeg (hf 3) (hf 4)) h1)) h67
    · exact w4_peRedAdd11_geOne_right (w4_peRedAdd11_nonNeg h012 h345) (w4_peRedAdd11_geOne_left h1 (hf 7))
    · exact w4_peRedAdd11_geOne_right (w4_peRedAdd11_nonNeg h012 h345) (w4_peRedAdd11_geOne_right (hf 6) h1)
  have hStripNN : ∀ s : Nat, W4NonNeg (w4PeReduceStrip ex s) := by
    intro s
    unfold w4PeReduceStrip
    have hFold : ∀ (bs : List Nat) (sv : F16Exact), W4NonNeg sv →
        W4NonNeg (bs.foldl (fun sv b =>
          let off := s * 32 + b * 8
          if off >= ex.length then sv
          else
            let bv := w4PeReduce8 fun lane =>
              let x := off + lane
              if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩
            if b == 0 then bv else peRedAdd11 sv bv) sv) := by
      intro bs
      induction bs with
      | nil => intro sv hsv; exact hsv
      | cons b rest ih =>
        intro sv hsv
        dsimp only [List.foldl_cons]
        apply ih
        split
        · exact hsv
        · have hbv : W4NonNeg (w4PeReduce8 fun lane =>
              let x := s * 32 + b * 8 + lane
              if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩) :=
            hRed8NN _ (fun lane => hElemNN (s * 32 + b * 8 + lane))
          split
          · exact hbv
          · exact w4_peRedAdd11_nonNeg hsv hbv
    exact hFold (List.range 4) ⟨false, 0, 0⟩ hZeroNN
  obtain ⟨i0, hi0Lt, hi0Eq⟩ := List.mem_iff_getElem.mp hHasOne
  let s0 := i0 / 32
  let b0 := (i0 % 32) / 8
  let l0 := i0 % 8
  have hs0Lt : s0 < (ex.length + 31) / 32 := by omega
  have hl0Lt : l0 < 8 := by omega
  have hi0Decomp : s0 * 32 + b0 * 8 + l0 = i0 := by omega
  have hOneGe : W4GeOne (F16Exact.ofBits f16PosOne) := w4_ofBits_geOne (by decide)
  have hBv0Ge : W4GeOne (w4PeReduce8 fun lane =>
      let x := s0 * 32 + b0 * 8 + lane
      if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩) := by
    apply hRed8Ge1 _ l0 hl0Lt (fun _ => hElemNN _)
    simp only [hi0Decomp, hi0Lt, ↓reduceIte, w4_list_getD_eq_getElem _ _ _ hi0Lt, hi0Eq]
    exact hOneGe
  have hStrip0Ge : W4GeOne (w4PeReduceStrip ex s0) := by
    unfold w4PeReduceStrip
    exact w4_stripFold_geOne ex.length (s0 * 32) b0
      (fun b => w4PeReduce8 fun lane =>
        let x := s0 * 32 + b * 8 + lane
        if x < ex.length then F16Exact.ofBits (ex.getD x 0x0000) else ⟨false, 0, 0⟩)
      (by omega) (by omega) (fun _ => hRed8NN _ (fun _ => hElemNN _)) hBv0Ge
  have hFoldStrips : ∀ m : Nat,
      let p := (List.range m).foldl (fun (eAcc, oAcc) s =>
        let sv := w4PeReduceStrip ex s
        if s % 2 == 0 then (peRedAdd24 eAcc sv, oAcc)
        else (eAcc, peRedAdd24 oAcc sv)) (⟨false, 0, 0⟩, ⟨false, 0, 0⟩)
      W4NonNeg p.1 ∧ W4NonNeg p.2 ∧ (s0 < m → W4GeOne p.1 ∨ W4GeOne p.2) := by
    intro m
    induction m with
    | zero => exact ⟨hZeroNN, hZeroNN, fun h => by omega⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1NN, h2NN, hGe⟩ := ih
      by_cases hkEven : (k % 2 == 0) = true
      · simp only [hkEven, ↓reduceIte]
        refine ⟨w4_peRedAdd24_nonNeg h1NN (hStripNN k), h2NN, fun hLt => ?_⟩
        by_cases hks : k = s0
        · subst hks; exact Or.inl (w4_peRedAdd24_geOne_right h1NN hStrip0Ge)
        · rcases hGe (by omega) with h1 | h2
          · exact Or.inl (w4_peRedAdd24_geOne_left h1 (hStripNN k))
          · exact Or.inr h2
      · have hkOdd : (k % 2 == 0) = false := by
          cases hb : (k % 2 == 0) with | false => rfl | true => exact absurd hb hkEven
        simp only [hkOdd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h1NN, w4_peRedAdd24_nonNeg h2NN (hStripNN k), fun hLt => ?_⟩
        by_cases hks : k = s0
        · subst hks; exact Or.inr (w4_peRedAdd24_geOne_right h2NN hStrip0Ge)
        · rcases hGe (by omega) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (w4_peRedAdd24_geOne_left h2 (hStripNN k))
  unfold w4PeSliceAcc
  obtain ⟨hE, hO, hGe⟩ := hFoldStrips ((ex.length + 31) / 32)
  dsimp only
  rcases hGe hs0Lt with hE1 | hO1
  · exact w4_peRedAdd24_geOne_right hZeroNN (w4_peRedAdd24_geOne_left hE1 hO)
  · exact w4_peRedAdd24_geOne_right hZeroNN (w4_peRedAdd24_geOne_right hE hO1)

private theorem w4_evalWave4PeSliceSum_geOne (ex : List UInt16)
    (hUnit : ∀ e ∈ ex, f16InUnitInterval e = true) (hHasOne : f16PosOne ∈ ex) :
    f16GeOneOrPosInf (evalWave4PeSliceSum ex) = true := by
  have hAcc := w4_peSliceSum_acc_geOne ex hUnit hHasOne
  unfold evalWave4PeSliceSum evalPeReduceCell
  dsimp only [peReduceKindOf, ReduceOp.usesScale, ReduceOp.usesEps]
  simp only [show (0 == 2 || 0 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (0 == 0x1c) = false from rfl, show (0 == 0x01) = false from rfl,
    List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  exact w4_round16_geOne hAcc

private theorem w4_evalWave4PeSliceInvSum_unit (ex : List UInt16)
    (hUnit : ∀ e ∈ ex, f16InUnitInterval e = true) (hHasOne : f16PosOne ∈ ex) :
    f16InUnitInterval (evalWave4PeSliceInvSum ex) = true := by
  have hAcc := w4_peSliceSum_acc_geOne ex hUnit hHasOne
  unfold evalWave4PeSliceInvSum evalPeReduceCell
  dsimp only [peReduceKindOf, ReduceOp.usesScale, ReduceOp.usesEps]
  simp only [show (0 == 2 || 0 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (0 == 0x1c) = false from rfl, show (0 == 0x01) = false from rfl,
    List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  exact w4_evalPeRedPostOp_inv_unit hAcc

private def W4MacNonNeg (a : MacAcc) : Prop :=
  a.negInf = false ∧ (a.posInf = true ∨ 0 ≤ a.val)

private def W4MacGeOne (a : MacAcc) : Prop :=
  a.negInf = false ∧ (a.posInf = true ∨ 65536 ≤ a.val)

private theorem w4_macProd_tail_nonNeg (m : Nat) (expSum : Int) :
    W4MacNonNeg (
      if expSum < -16 then { val := 0, posInf := false, negInf := false }
      else
        let q : Nat :=
          if expSum ≥ 4 then m <<< (expSum - 4).toNat
          else
            let shift := (4 - expSum).toNat
            (m + ((1 : Nat) <<< (shift - 1))) >>> shift
        if q ≥ q15OverflowLimit then { val := 0, posInf := true, negInf := false }
        else { val := (q : Int), posInf := false, negInf := false }) := by
  by_cases hE : expSum < -16
  · simp only [hE, ↓reduceIte]; exact ⟨rfl, Or.inr (Int.le_refl 0)⟩
  · simp only [hE, ↓reduceIte]
    by_cases hOv : (if expSum ≥ 4 then m <<< (expSum - 4).toNat
        else (m + ((1 : Nat) <<< ((4 - expSum).toNat - 1))) >>> (4 - expSum).toNat) ≥ q15OverflowLimit
    · simp only [hOv, ↓reduceIte]; exact ⟨rfl, Or.inl rfl⟩
    · simp only [hOv, ↓reduceIte]; exact ⟨rfl, Or.inr (Int.natCast_nonneg _)⟩

private theorem w4_macProd_unit_nonNeg (u : UInt16) (hu : f16InUnitInterval u = true) :
    W4MacNonNeg (macProd u 0x3c00) := by
  unfold f16InUnitInterval at hu
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  have hShrU : u >>> 15 = 0 := by
    apply UInt16.toNat_inj.mp; rw [w4_u16_shr15_toNat]
    have hLe : u.toNat ≤ 0x3c00 := hu.2
    change u.toNat / 32768 = 0
    omega
  unfold macProd
  by_cases hz : ((u &&& 0x7fff) == 0 || ((0x3c00 : UInt16) &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]; exact ⟨rfl, Or.inr (Int.le_refl 0)⟩
  · simp only [hz, ↓reduceIte, hShrU, show ((0x3c00 : UInt16) >>> 15) = 0 from rfl, bne_self_eq_false,
      Bool.false_eq_true]
    exact w4_macProd_tail_nonNeg _ _

private theorem w4_macAdd_nonNeg {a b : MacAcc} (ha : W4MacNonNeg a) (hb : W4MacNonNeg b) :
    W4MacNonNeg (macAdd a b) := by
  unfold macAdd
  simp only [ha.1, hb.1, Bool.or_self, Bool.or_false]
  by_cases hPos : (a.posInf || b.posInf) = true
  · simp only [hPos, ↓reduceIte]; exact ⟨rfl, Or.inl rfl⟩
  · have hPosF : (a.posInf || b.posInf) = false := by
      cases hb : (a.posInf || b.posInf) with | false => rfl | true => exact absurd hb hPos
    simp only [hPosF, Bool.false_eq_true, ↓reduceIte]
    have ha0 : 0 ≤ a.val := by
      rcases ha.2 with h | h
      · exfalso; apply hPos; simp [h]
      · exact h
    have hb0 : 0 ≤ b.val := by
      rcases hb.2 with h | h
      · exfalso; apply hPos; simp [h]
      · exact h
    by_cases hOv : a.val + b.val > q15MaxVal
    · simp only [hOv, ↓reduceIte]; exact ⟨rfl, Or.inl rfl⟩
    · have hNotMin : ¬(a.val + b.val < q15MinVal) := by unfold q15MinVal; omega
      simp only [hOv, hNotMin, ↓reduceIte]
      exact ⟨rfl, Or.inr (show 0 ≤ a.val + b.val by omega)⟩

private theorem w4_macAdd_geOne_left {a b : MacAcc} (ha : W4MacGeOne a) (hb : W4MacNonNeg b) :
    W4MacGeOne (macAdd a b) := by
  unfold macAdd
  simp only [ha.1, hb.1, Bool.or_self, Bool.or_false]
  by_cases hPos : (a.posInf || b.posInf) = true
  · simp only [hPos, ↓reduceIte]; exact ⟨rfl, Or.inl rfl⟩
  · have hPosF : (a.posInf || b.posInf) = false := by
      cases hb : (a.posInf || b.posInf) with | false => rfl | true => exact absurd hb hPos
    simp only [hPosF, Bool.false_eq_true, ↓reduceIte]
    have ha1 : 65536 ≤ a.val := by
      rcases ha.2 with h | h
      · exfalso; apply hPos; simp [h]
      · exact h
    have hb0 : 0 ≤ b.val := by
      rcases hb.2 with h | h
      · exfalso; apply hPos; simp [h]
      · exact h
    by_cases hOv : a.val + b.val > q15MaxVal
    · simp only [hOv, ↓reduceIte]; exact ⟨rfl, Or.inl rfl⟩
    · have hNotMin : ¬(a.val + b.val < q15MinVal) := by unfold q15MinVal; omega
      simp only [hOv, hNotMin, ↓reduceIte]
      exact ⟨rfl, Or.inr (show 65536 ≤ a.val + b.val by omega)⟩

private theorem w4_macAdd_geOne_right {a b : MacAcc} (ha : W4MacNonNeg a) (hb : W4MacGeOne b) :
    W4MacGeOne (macAdd a b) := by
  have hComm : macAdd a b = macAdd b a := by
    unfold macAdd; dsimp only; rw [Bool.or_comm a.posInf, Bool.or_comm a.negInf, Int.add_comm]
  rw [hComm]
  exact w4_macAdd_geOne_left hb ha

private theorem w4_q15ToFp16_geOne {a : MacAcc} (ha : W4MacGeOne a) :
    f16GeOneOrPosInf (q15ToFp16 a) = true := by
  unfold q15ToFp16
  rw [ha.1]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rcases ha.2 with hPos | hGe
  · rw [hPos]; simp only [↓reduceIte]; decide
  · by_cases hP : a.posInf = true
    · rw [hP]; simp only [↓reduceIte]; decide
    · have hPF : a.posInf = false := by
        cases hb : a.posInf with | false => rfl | true => exact absurd hb hP
      simp only [hPF, Bool.false_eq_true, ↓reduceIte]
      have hNe0 : (a.val == 0) = false := by simp; omega
      have hNotNeg : ¬(a.val < 0) := by omega
      have hMAbs : 65536 ≤ a.val.natAbs := by omega
      have hNotLt4 : ¬(a.val.natAbs < 4) := by omega
      have hkGe16 : 16 ≤ Nat.log2 a.val.natAbs :=
        (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 16 ≤ a.val.natAbs)
      have hkGt10 : ¬(Nat.log2 a.val.natAbs ≤ 10) := by omega
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNotNeg, hNotLt4, hkGt10]
      let k := Nat.log2 a.val.natAbs
      let s := k - 10
      let rounded := (a.val.natAbs + 1 <<< (s - 1)) >>> s
      have hRndGe : 1024 ≤ rounded := by
        have hLogLo : 2 ^ k ≤ a.val.natAbs := Nat.log2_self_le (by omega)
        have hSplit : k = 10 + s := by omega
        rw [hSplit, Nat.pow_add] at hLogLo
        change 1024 ≤ (a.val.natAbs + 1 <<< (s - 1)) >>> s
        rw [Nat.shiftRight_eq_div_pow]
        have hLe : 1024 * 2 ^ s ≤ a.val.natAbs + 1 <<< (s - 1) := by
          exact Nat.le_trans hLogLo (Nat.le_add_right _ _)
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hLe
      have hRndLe : rounded ≤ 2048 := by
        have hLogHi : a.val.natAbs < 2 ^ (k + 1) := Nat.lt_log2_self
        have hSplit : k + 1 = 11 + s := by omega
        rw [hSplit, Nat.pow_add] at hLogHi
        have hHalf : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
        change (a.val.natAbs + 1 <<< (s - 1)) >>> s ≤ 2048
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
        have hSum : a.val.natAbs + 2 ^ (s - 1) < (2048 + 1) * 2 ^ s := by
          have : 2 ^ 11 = 2048 := rfl
          omega
        have hDiv : (a.val.natAbs + 2 ^ (s - 1)) / 2 ^ s < 2049 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        exact Nat.le_of_lt_succ hDiv
      dsimp only [rounded, s, k] at hRndGe hRndLe
      generalize hRDef : (a.val.natAbs + 1 <<< (Nat.log2 a.val.natAbs - 10 - 1)) >>> (Nat.log2 a.val.natAbs - 10) = rVal at hRndGe hRndLe ⊢
      by_cases hR2048 : rVal = 2048
      · simp only [hR2048, beq_self_eq_true, ↓reduceIte]
        by_cases hOv : k - 1 + 1 ≥ 31
        · simp only [k, hOv, ↓reduceIte]; decide
        · simp only [k, hOv, ↓reduceIte]
          unfold f16GeOneOrPosInf
          have hToNat : ((0x0000 : UInt16) ||| ((k - 1 + 1).toUInt16 <<< 10) ||| (1024 - 1024).toUInt16).toNat =
              (k - 1 + 1) * 1024 := by
            have hZero : (1024 - 1024 : Nat).toUInt16 = 0 := rfl
            rw [hZero, UInt16.zero_or, UInt16.or_zero, UInt16.toNat_shiftLeft, w4_toUInt16_toNat,
              show (10 : UInt16).toNat % 16 = 10 from rfl, Nat.shiftLeft_eq,
              show (2 : Nat) ^ 10 = 1024 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hSign := w4_u16_and_8000_eq_zero_of_lt (n := (k - 1 + 1) * 1024) (by omega)
          have hWordEq : ((0x0000 : UInt16) ||| ((k - 1 + 1).toUInt16 <<< 10) ||| (1024 - 1024).toUInt16) =
              ((k - 1 + 1) * 1024).toUInt16 := by
            apply UInt16.toNat_inj.mp; rw [hToNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [hWordEq]
          exact ⟨⟨hSign, by rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega⟩,
                 by rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
      · simp only [beq_iff_eq, hR2048, ↓reduceIte]
        by_cases hOv : k - 1 ≥ 31
        · simp only [k, hOv, ↓reduceIte]; decide
        · simp only [k, hOv, ↓reduceIte]
          unfold f16GeOneOrPosInf
          have hToNat : ((0x0000 : UInt16) ||| ((k - 1).toUInt16 <<< 10) ||| (rVal - 1024).toUInt16).toNat =
              (k - 1) * 1024 + (rVal - 1024) := by
            rw [UInt16.zero_or, UInt16.toNat_or, UInt16.toNat_shiftLeft, w4_toUInt16_toNat,
              w4_toUInt16_toNat, show (10 : UInt16).toNat % 16 = 10 from rfl, Nat.shiftLeft_eq,
              show (2 : Nat) ^ 10 = 1024 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hDisj := nat_shl_or_disjoint (a := k - 1) (b := rVal - 1024) (k := 10) (by omega)
            rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 10 = 1024 from rfl] at hDisj
            exact hDisj
          have hSign := w4_u16_and_8000_eq_zero_of_lt (n := (k - 1) * 1024 + (rVal - 1024)) (by omega)
          have hWordEq : ((0x0000 : UInt16) ||| ((k - 1).toUInt16 <<< 10) ||| (rVal - 1024).toUInt16) =
              ((k - 1) * 1024 + (rVal - 1024)).toUInt16 := by
            apply UInt16.toNat_inj.mp; rw [hToNat, w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [hWordEq]
          exact ⟨⟨hSign, by rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega⟩,
                 by rw [w4_toUInt16_toNat, Nat.mod_eq_of_lt (by omega)]; omega⟩

private theorem w4_evalWave4NeSliceSum_geOne (ex : List UInt16)
    (hUnit : ∀ e ∈ ex, f16InUnitInterval e = true) (hHasOne : f16PosOne ∈ ex) :
    f16GeOneOrPosInf (evalWave4NeSliceSum ex) = true := by
  unfold evalWave4NeSliceSum evalNeChannelReducePixel
  dsimp only
  obtain ⟨i0, hi0Lt, hi0Eq⟩ := List.mem_iff_getElem.mp hHasOne
  have hMacOne : W4MacGeOne (macProd f16PosOne 0x3c00) := ⟨rfl, Or.inr (by decide)⟩
  have hFold : ∀ m ≤ ex.length,
      let acc := (List.range m).foldl (fun accCh ch => macAdd accCh (macProd (ex.getD ch 0x0000) 0x3c00))
        { val := 0, posInf := false, negInf := false }
      W4MacNonNeg acc ∧ (i0 < m → W4MacGeOne acc) := by
    intro m hm
    induction m with
    | zero => exact ⟨⟨rfl, Or.inr (Int.le_refl 0)⟩, fun h => by omega⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hNN, hGe⟩ := ih (by omega)
      have hkMem : ex.getD k 0x0000 ∈ ex := by
        rw [w4_list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hkNN := w4_macProd_unit_nonNeg _ (hUnit _ hkMem)
      refine ⟨w4_macAdd_nonNeg hNN hkNN, fun hLt => ?_⟩
      by_cases hki : k = i0
      · subst hki
        rw [w4_list_getD_eq_getElem _ _ _ hi0Lt, hi0Eq]
        exact w4_macAdd_geOne_right hNN hMacOne
      · exact w4_macAdd_geOne_left (hGe (by omega)) hkNN
  have hAccGe : W4MacGeOne ((List.range ex.length).foldl
      (fun accCh ch => macAdd accCh (macProd (ex.getD ch 0x0000) 0x3c00))
      { val := 0, posInf := false, negInf := false }) :=
    (hFold ex.length (Nat.le_refl _)).2 hi0Lt
  have hQ15 := w4_q15ToFp16_geOne hAccGe
  generalize hS : q15ToFp16 ((List.range ex.length).foldl
      (fun accCh ch => macAdd accCh (macProd (ex.getD ch 0x0000) 0x3c00))
      { val := 0, posInf := false, negInf := false }) = s at hQ15 ⊢
  unfold nePoolScaleMul
  by_cases hInf : ((s &&& 0x7c00) == 0x7c00) = true
  · simp only [hInf, ↓reduceIte]
    unfold f16GeOneOrPosInf at hQ15
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hQ15
    have hSInf : s = 0x7c00 := by
      apply UInt16.toNat_inj.mp
      have h1 : (s &&& 0x7c00).toNat = 31744 := by
        have hEq := beq_iff_eq.mp hInf
        rw [hEq]; rfl
      have hLe : s.toNat ≤ 31744 := hQ15.2
      have hAndLe : (s &&& 0x7c00).toNat ≤ s.toNat := by
        rw [UInt16.toNat_and]; exact Nat.and_le_left
      change s.toNat = 31744
      omega
    rw [hSInf]; decide
  · have hInfF : ((s &&& 0x7c00) == 0x7c00) = false := by
      cases hb : ((s &&& 0x7c00) == 0x7c00) with | false => rfl | true => exact absurd hb hInf
    simp only [hInfF, Bool.false_eq_true, ↓reduceIte]
    have hsGe := w4_ofBits_geOne hQ15
    apply w4_round16_geOne
    obtain ⟨hsNeg, hsPos, hsExp⟩ := hsGe
    have hOneBits : F16Exact.ofBits 0x3c00 = ⟨false, 1024, -10⟩ := rfl
    change W4GeOne ⟨(F16Exact.ofBits s).neg != (F16Exact.ofBits 0x3c00).neg,
      (F16Exact.ofBits s).mag * (F16Exact.ofBits 0x3c00).mag,
      (F16Exact.ofBits s).exp + (F16Exact.ofBits 0x3c00).exp⟩
    rw [hOneBits]
    refine ⟨by simp [hsNeg], by dsimp only; omega, ?_⟩
    dsimp only
    have hLogMul : Nat.log2 ((F16Exact.ofBits s).mag * 1024) = Nat.log2 (F16Exact.ofBits s).mag + 10 := by
      have hLo : 2 ^ (Nat.log2 (F16Exact.ofBits s).mag + 10) ≤ (F16Exact.ofBits s).mag * 1024 := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right 1024 (Nat.log2_self_le (by omega))
      have hHi : (F16Exact.ofBits s).mag * 1024 < 2 ^ (Nat.log2 (F16Exact.ofBits s).mag + 10 + 1) := by
        have h1 : Nat.log2 (F16Exact.ofBits s).mag + 10 + 1 = (Nat.log2 (F16Exact.ofBits s).mag + 1) + 10 := by omega
        rw [h1, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by omega)
      have h1 := (Nat.le_log2 (by omega)).mpr hLo
      have h2 := (Nat.log2_lt (by omega)).mpr hHi
      omega
    rw [hLogMul]; omega

private theorem w4_peF16Binary_sub_le_zero (x m : UInt16)
    (_hx : f16IsFinite x = true) (_hm : f16IsFinite m = true)
    (hle : f16FiniteCmp x m ≠ .gt) :
    f16IsNonPosOrNegInf (peF16Binary .sub x m) = true ∧
    (f16FiniteCmp x m = .eq → peF16Binary .sub x m = f16PosZero) := by
  have hCmp := w4_f16FiniteCmp_eq_compare_val24 x m
  have hValLe : w4Val24 x ≤ w4Val24 m := by
    rw [hCmp] at hle
    exact Int.not_lt.mp fun hgt => hle (w4_cmp_int_gt hgt)
  have hInnerEq :
      F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits m with neg := !(F16Exact.ofBits m).neg }) =
      F16Exact.round16 ⟨decide (w4Val24 x - w4Val24 m < 0), (w4Val24 x - w4Val24 m).natAbs, -24⟩ := by
    have hNegExp : ({ F16Exact.ofBits m with neg := !(F16Exact.ofBits m).neg } : F16Exact).exp = (F16Exact.ofBits m).exp := rfl
    have hExpLe : (-24 : Int) ≤ min (F16Exact.ofBits x).exp ({ F16Exact.ofBits m with neg := !(F16Exact.ofBits m).neg } : F16Exact).exp := by
      rw [hNegExp]; exact Int.le_min.mpr ⟨w4_f16Exact_ofBits_exp_ge_neg24 x, w4_f16Exact_ofBits_exp_ge_neg24 m⟩
    rw [w4_round16_add_at _ _ hExpLe]
    have hNegSig : ({ F16Exact.ofBits m with neg := !(F16Exact.ofBits m).neg } : F16Exact).sigAt (-24) = -((F16Exact.ofBits m).sigAt (-24)) := by
      unfold F16Exact.sigAt; cases (F16Exact.ofBits m).neg <;> simp
    rw [hNegSig]
    change F16Exact.round16 ⟨decide (w4Val24 x + -w4Val24 m < 0), (w4Val24 x + -w4Val24 m).natAbs, -24⟩ = _
    congr 2 <;> omega
  have hSubExpand : peF16Binary .sub x m =
      F16Exact.round16 (F16Exact.ofBits
        (F16Exact.round16 ⟨decide (w4Val24 x - w4Val24 m < 0), (w4Val24 x - w4Val24 m).natAbs, -24⟩)) := by
    change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits m with neg := !(F16Exact.ofBits m).neg }))) = _
    rw [hInnerEq]
  rw [hSubExpand]
  refine ⟨?_, ?_⟩
  · apply w4_round16_nonPos
    apply w4_ofBits_nonPos
    apply w4_round16_nonPos
    by_cases heq : w4Val24 x = w4Val24 m
    · left; dsimp only; omega
    · right; dsimp only; simp; omega
  · intro hEq
    rw [hCmp] at hEq
    have hV : w4Val24 x = w4Val24 m := by
      rcases Int.lt_trichotomy (w4Val24 x) (w4Val24 m) with hlt | heq | hgt
      · rw [w4_cmp_int_lt hlt] at hEq; cases hEq
      · exact heq
      · rw [w4_cmp_int_gt hgt] at hEq; cases hEq
    rw [hV, Int.sub_self]; rfl

private theorem w4_peF16Binary_mul_unit (a b : UInt16)
    (ha : f16InUnitInterval a = true) (hb : f16InUnitInterval b = true) :
    f16InUnitInterval (peF16Binary .mul a b) = true := by
  have haL := w4_ofBits_leOne ha
  have hbL := w4_ofBits_leOne hb
  change f16InUnitInterval (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    ⟨(F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg,
     (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag,
     (F16Exact.ofBits a).exp + (F16Exact.ofBits b).exp⟩))) = true
  apply w4_round16_leOne
  apply w4_ofBits_leOne
  apply w4_round16_leOne
  by_cases ha0 : (F16Exact.ofBits a).mag = 0
  · exact Or.inl (by dsimp only; simp [ha0])
  · by_cases hb0 : (F16Exact.ofBits b).mag = 0
    · exact Or.inl (by dsimp only; simp [hb0])
    · have haP : (F16Exact.ofBits a).neg = false ∧
          ((F16Exact.ofBits a).exp + (Nat.log2 (F16Exact.ofBits a).mag : Int) < 0 ∨
           ((F16Exact.ofBits a).exp + (Nat.log2 (F16Exact.ofBits a).mag : Int) = 0 ∧
            (F16Exact.ofBits a).mag = 2 ^ Nat.log2 (F16Exact.ofBits a).mag)) := by
        rcases haL with h | h; exact absurd h ha0; exact h
      have hbP : (F16Exact.ofBits b).neg = false ∧
          ((F16Exact.ofBits b).exp + (Nat.log2 (F16Exact.ofBits b).mag : Int) < 0 ∨
           ((F16Exact.ofBits b).exp + (Nat.log2 (F16Exact.ofBits b).mag : Int) = 0 ∧
            (F16Exact.ofBits b).mag = 2 ^ Nat.log2 (F16Exact.ofBits b).mag)) := by
        rcases hbL with h | h; exact absurd h hb0; exact h
      obtain ⟨haNeg, haTop⟩ := haP
      obtain ⟨hbNeg, hbTop⟩ := hbP
      right
      refine ⟨by dsimp only; simp [haNeg, hbNeg], ?_⟩
      dsimp only
      have hProdNe0 : (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag ≠ 0 := Nat.mul_ne_zero ha0 hb0
      have hLaHi : (F16Exact.ofBits a).mag < 2 ^ (Nat.log2 (F16Exact.ofBits a).mag + 1) := Nat.lt_log2_self
      have hLbHi : (F16Exact.ofBits b).mag < 2 ^ (Nat.log2 (F16Exact.ofBits b).mag + 1) := Nat.lt_log2_self
      rcases haTop with haLt | ⟨haEq, haPow⟩
      · rcases hbTop with hbLt | ⟨hbEq, hbPow⟩
        · left
          have hProdHi : (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag <
              2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 2) := by
            have h1 := Nat.mul_lt_mul'' hLaHi hLbHi
            rw [← Nat.pow_add] at h1
            have h2 : Nat.log2 (F16Exact.ofBits a).mag + 1 + (Nat.log2 (F16Exact.ofBits b).mag + 1) =
                Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 2 := by omega
            rwa [h2] at h1
          have hLogLe : Nat.log2 ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) ≤
              Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 1 := by
            have := (Nat.log2_lt hProdNe0).mpr hProdHi
            omega
          omega
        · left
          have hProdHi : (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag <
              2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 1) := by
            calc (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag
                = (F16Exact.ofBits a).mag * 2 ^ Nat.log2 (F16Exact.ofBits b).mag :=
                  congrArg ((F16Exact.ofBits a).mag * ·) hbPow
              _ < 2 ^ (Nat.log2 (F16Exact.ofBits a).mag + 1) * 2 ^ Nat.log2 (F16Exact.ofBits b).mag :=
                  Nat.mul_lt_mul_of_pos_right hLaHi (Nat.two_pow_pos _)
              _ = 2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 1) := by
                  rw [← Nat.pow_add]; congr 1; omega
          have hLogLe : Nat.log2 ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) ≤
              Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag := by
            have := (Nat.log2_lt hProdNe0).mpr hProdHi
            omega
          omega
      · rcases hbTop with hbLt | ⟨hbEq, hbPow⟩
        · left
          have hProdHi : (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag <
              2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 1) := by
            calc (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag
                = 2 ^ Nat.log2 (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag :=
                  congrArg (· * (F16Exact.ofBits b).mag) haPow
              _ < 2 ^ Nat.log2 (F16Exact.ofBits a).mag * 2 ^ (Nat.log2 (F16Exact.ofBits b).mag + 1) :=
                  Nat.mul_lt_mul_of_pos_left hLbHi (Nat.two_pow_pos _)
              _ = 2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag + 1) := by
                  rw [← Nat.pow_add, Nat.add_assoc]
          have hLogLe : Nat.log2 ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) ≤
              Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag := by
            have := (Nat.log2_lt hProdNe0).mpr hProdHi
            omega
          omega
        · right
          have hProdEq : (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag =
              2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag) := by
            calc (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag
                = 2 ^ Nat.log2 (F16Exact.ofBits a).mag * 2 ^ Nat.log2 (F16Exact.ofBits b).mag :=
                  Eq.trans (congrArg (· * (F16Exact.ofBits b).mag) haPow)
                    (congrArg (2 ^ Nat.log2 (F16Exact.ofBits a).mag * ·) hbPow)
              _ = 2 ^ (Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag) := by
                  rw [← Nat.pow_add]
          have hLogEq : Nat.log2 ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) =
              Nat.log2 (F16Exact.ofBits a).mag + Nat.log2 (F16Exact.ofBits b).mag := by
            rw [hProdEq, Nat.log2_two_pow]
          rw [hLogEq]
          exact ⟨by omega, hProdEq⟩

private theorem w4_round11_nonNeg {v : F16Exact} (hv : W4NonNeg v) :
    W4NonNeg (F16Exact.round11 v) := by
  unfold F16Exact.round11
  by_cases hm0 : v.mag = 0
  · simp [hm0, W4NonNeg]
  · have hNeg : v.neg = false := by rcases hv with h | h; exact absurd h hm0; exact h
    simp only [beq_iff_eq, hm0, ↓reduceIte, hNeg]
    split <;> exact Or.inr rfl

private theorem w4_peChain_ln2_nonNeg (u : UInt16) (hu : f16IsNonNegOrPosInf u = true) :
    f16IsNonNegOrPosInf (evalDagUnaryOp (.peChain none none (some f16Ln2)) u) = true := by
  have hUNN := w4_ofBits_nonNeg hu
  have hLn2Reg : F16Exact.ofReg (f16ToF32Bits f16Ln2) = F16Exact.ofBits f16Ln2 := by decide
  change f16IsNonNegOrPosInf (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    (F16Exact.round11 ⟨(F16Exact.ofBits u).neg != (F16Exact.ofReg (f16ToF32Bits f16Ln2)).neg,
      (F16Exact.ofBits u).mag * (F16Exact.ofReg (f16ToF32Bits f16Ln2)).mag,
      (F16Exact.ofBits u).exp + (F16Exact.ofReg (f16ToF32Bits f16Ln2)).exp⟩)))) = true
  rw [hLn2Reg]
  apply w4_round16_nonNeg
  apply w4_ofBits_nonNeg
  apply w4_round16_nonNeg
  apply w4_round11_nonNeg
  have hLn2NN : W4NonNeg (F16Exact.ofBits f16Ln2) := w4_ofBits_nonNeg (by decide)
  rcases hUNN with hm0 | hNeg
  · exact Or.inl (by dsimp only; simp [hm0])
  · rcases hLn2NN with hm0 | hLNeg
    · exact Or.inl (by dsimp only; simp [hm0])
    · exact Or.inr (by dsimp only; simp [hNeg, hLNeg])

private theorem w4_peF16Binary_sub_nonPos_nonNeg (a b : UInt16)
    (ha : f16IsNonPosOrNegInf a = true) (hb : f16IsNonNegOrPosInf b = true) :
    f16IsNonPosOrNegInf (peF16Binary .sub a b) = true := by
  have haNP := w4_ofBits_nonPos ha
  have hbNN := w4_ofBits_nonNeg hb
  change f16IsNonPosOrNegInf (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    (F16Exact.add (F16Exact.ofBits a) { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg })))) = true
  apply w4_round16_nonPos
  apply w4_ofBits_nonPos
  apply w4_round16_nonPos
  unfold F16Exact.add
  let nb : F16Exact := { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }
  let e := min (F16Exact.ofBits a).exp nb.exp
  have hsa : (F16Exact.ofBits a).sigAt e ≤ 0 := by
    unfold F16Exact.sigAt
    rcases haNP with hm0 | hneg
    · simp [hm0]
    · simp only [hneg, ↓reduceIte]
      have : (0 : Int) ≤ ((F16Exact.ofBits a).mag : Int) * (2 : Int) ^ ((F16Exact.ofBits a).exp - e).toNat :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
      omega
  have hsb : nb.sigAt e ≤ 0 := by
    unfold F16Exact.sigAt
    rcases hbNN with hm0 | hneg
    · simp [nb, hm0]
    · simp only [nb, hneg, Bool.not_false, ↓reduceIte]
      have : (0 : Int) ≤ ((F16Exact.ofBits b).mag : Int) * (2 : Int) ^ ((F16Exact.ofBits b).exp - e).toNat :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega))
      omega
  dsimp only
  by_cases hs0 : (F16Exact.ofBits a).sigAt e + nb.sigAt e = 0
  · left; change ((F16Exact.ofBits a).sigAt e + nb.sigAt e).natAbs = 0; rw [hs0]; rfl
  · right; change decide ((F16Exact.ofBits a).sigAt e + nb.sigAt e < 0) = true; simp; omega

private theorem w4_maxShift_slice_props (xs : List UInt16) (m : UInt16)
    (hFin : ∀ v ∈ xs, f16IsFinite v = true)
    (hmFin : f16IsFinite m = true)
    (hk : ∃ k < xs.length, w4Val24 m = w4Val24 (xs.getD k 0x0000))
    (hDom : ∀ j < xs.length, w4Val24 (xs.getD j 0x0000) ≤ w4Val24 m) :
    let shifted := xs.map fun v => peF16Binary .sub v m
    (∀ s ∈ shifted, f16IsNonPosOrNegInf s = true) ∧ f16PosZero ∈ shifted := by
  intro shifted
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp hs
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hvMem
    have hdj := hDom j hjLt
    rw [w4_list_getD_eq_getElem _ _ _ hjLt] at hdj
    have hNotGt : f16FiniteCmp xs[j] m ≠ .gt := by
      rw [w4_f16FiniteCmp_eq_compare_val24]
      intro hgt
      rcases Int.lt_trichotomy (w4Val24 xs[j]) (w4Val24 m) with h1 | h2 | h3
      · rw [w4_cmp_int_lt h1] at hgt; cases hgt
      · rw [w4_cmp_int_eq h2] at hgt; cases hgt
      · omega
    exact (w4_peF16Binary_sub_le_zero xs[j] m (hFin _ (List.getElem_mem hjLt)) hmFin hNotGt).1
  · obtain ⟨k, hkLt, hkVal⟩ := hk
    rw [w4_list_getD_eq_getElem _ _ _ hkLt] at hkVal
    have hEq : f16FiniteCmp xs[k] m = .eq := by
      rw [w4_f16FiniteCmp_eq_compare_val24, hkVal, w4_cmp_int_eq rfl]
    have hSub0 := (w4_peF16Binary_sub_le_zero xs[k] m (hFin _ (List.getElem_mem hkLt)) hmFin (by rw [hEq]; decide)).2 hEq
    rw [← hSub0]
    exact List.mem_map.mpr ⟨xs[k], List.getElem_mem hkLt, rfl⟩

/-- Frozen Spec 15: Independent finite-FP16 mathematical properties of `Softmax`
    (unconditional max-shift, PE `invSum`, PE `mul` closure, and end-to-end `[0.0, 1.0]` range
    over both PE `invSum` and NE channel-sum + `inverse` LUT paths). -/
theorem wave4_softmax_math : Vane.Spec.S_wave4_softmax_math := by
  refine ⟨w4_peF16Binary_sub_le_zero, fun ex _ hU h1 => w4_evalWave4PeSliceInvSum_unit ex hU h1,
    w4_peF16Binary_mul_unit, ?_⟩
  intro expAct invAct xs ⟨hExp0, hExpBnd, hInvBnd⟩ hLen hFin
  constructor
  · obtain ⟨k, hkLt, hExtEq, hmFin, hDom⟩ := w4_peSliceExt_spec true xs hLen hFin
    have hkVal : w4Val24 (evalWave4PeSliceExt true xs) = w4Val24 (xs.getD k 0x0000) := by
      rw [hExtEq]
      have hkMem : xs.getD k 0x0000 ∈ xs := by
        rw [w4_list_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
      exact (w4_f16CanonZero_props _ (hFin _ hkMem)).2
    obtain ⟨hShNP, hSh0⟩ := w4_maxShift_slice_props xs (evalWave4PeSliceExt true xs) hFin hmFin ⟨k, hkLt, hkVal⟩ hDom
    have hExUnit : ∀ e ∈ (xs.map fun v => peF16Binary .sub v (evalWave4PeSliceExt true xs)).map expAct.eval,
        f16InUnitInterval e = true := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      exact hExpBnd s (hShNP s hs)
    have hExOne : f16PosOne ∈ (xs.map fun v => peF16Binary .sub v (evalWave4PeSliceExt true xs)).map expAct.eval :=
      List.mem_map.mpr ⟨f16PosZero, hSh0, hExp0⟩
    have hInvUnit := w4_evalWave4PeSliceInvSum_unit _ hExUnit hExOne
    refine ⟨hSh0, hExOne, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact w4_peF16Binary_mul_unit e _ (hExUnit e he) hInvUnit
  · obtain ⟨k, hkLt, hExtEq, hmFin, hDom⟩ := w4_neSliceExt_spec true xs hLen hFin
    have hkVal : w4Val24 (evalWave4NeSliceExt true xs) = w4Val24 (xs.getD k 0x0000) := by
      rw [hExtEq]
      have hkMem : xs.getD k 0x0000 ∈ xs := by
        rw [w4_list_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
      exact (w4_neNorm_props _ (hFin _ hkMem)).2
    obtain ⟨hShNP, hSh0⟩ := w4_maxShift_slice_props xs (evalWave4NeSliceExt true xs) hFin hmFin ⟨k, hkLt, hkVal⟩ hDom
    have hExUnit : ∀ e ∈ (xs.map fun v => peF16Binary .sub v (evalWave4NeSliceExt true xs)).map expAct.eval,
        f16InUnitInterval e = true := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      exact hExpBnd s (hShNP s hs)
    have hExOne : f16PosOne ∈ (xs.map fun v => peF16Binary .sub v (evalWave4NeSliceExt true xs)).map expAct.eval :=
      List.mem_map.mpr ⟨f16PosZero, hSh0, hExp0⟩
    have hSumGe1 := w4_evalWave4NeSliceSum_geOne _ hExUnit hExOne
    have hInvUnit := hInvBnd _ hSumGe1
    refine ⟨hSh0, hExOne, hSumGe1, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact w4_peF16Binary_mul_unit e _ (hExUnit e he) hInvUnit

/-- Frozen Spec 16: Independent finite-FP16 mathematical properties of `LogSoftmax`
    (unconditional PE & NE `sum ≥ 1`, `ln(2)` scaling, subtraction non-positivity, and end-to-end
    `≤ 0.0` upper bound over both PE and NE paths). -/
theorem wave4_logSoftmax_math : Vane.Spec.S_wave4_logSoftmax_math := by
  refine ⟨fun ex _ hU h1 => ⟨w4_evalWave4PeSliceSum_geOne ex hU h1, w4_evalWave4NeSliceSum_geOne ex hU h1⟩,
    ⟨by decide, w4_peChain_ln2_nonNeg, w4_peF16Binary_sub_nonPos_nonNeg⟩, ?_⟩
  intro expAct log2Act xs ⟨hExp0, hExpBnd, _, hLog2Bnd⟩ hLen hFin
  constructor
  · obtain ⟨k, hkLt, hExtEq, hmFin, hDom⟩ := w4_peSliceExt_spec true xs hLen hFin
    have hkVal : w4Val24 (evalWave4PeSliceExt true xs) = w4Val24 (xs.getD k 0x0000) := by
      rw [hExtEq]
      have hkMem : xs.getD k 0x0000 ∈ xs := by
        rw [w4_list_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
      exact (w4_f16CanonZero_props _ (hFin _ hkMem)).2
    obtain ⟨hShNP, hSh0⟩ := w4_maxShift_slice_props xs (evalWave4PeSliceExt true xs) hFin hmFin ⟨k, hkLt, hkVal⟩ hDom
    have hExUnit : ∀ e ∈ (xs.map fun v => peF16Binary .sub v (evalWave4PeSliceExt true xs)).map expAct.eval,
        f16InUnitInterval e = true := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      exact hExpBnd s (hShNP s hs)
    have hExOne : f16PosOne ∈ (xs.map fun v => peF16Binary .sub v (evalWave4PeSliceExt true xs)).map expAct.eval :=
      List.mem_map.mpr ⟨f16PosZero, hSh0, hExp0⟩
    have hSumGe1 := w4_evalWave4PeSliceSum_geOne _ hExUnit hExOne
    have hLsNN : f16IsNonNegOrPosInf (evalWave4LogScalarFp16 log2Act (evalWave4PeSliceSum _)) = true :=
      w4_peChain_ln2_nonNeg _ (hLog2Bnd _ hSumGe1)
    refine ⟨hSumGe1, hLsNN, fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact w4_peF16Binary_sub_nonPos_nonNeg s _ (hShNP s hs) hLsNN
  · obtain ⟨k, hkLt, hExtEq, hmFin, hDom⟩ := w4_neSliceExt_spec true xs hLen hFin
    have hkVal : w4Val24 (evalWave4NeSliceExt true xs) = w4Val24 (xs.getD k 0x0000) := by
      rw [hExtEq]
      have hkMem : xs.getD k 0x0000 ∈ xs := by
        rw [w4_list_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
      exact (w4_neNorm_props _ (hFin _ hkMem)).2
    obtain ⟨hShNP, hSh0⟩ := w4_maxShift_slice_props xs (evalWave4NeSliceExt true xs) hFin hmFin ⟨k, hkLt, hkVal⟩ hDom
    have hExUnit : ∀ e ∈ (xs.map fun v => peF16Binary .sub v (evalWave4NeSliceExt true xs)).map expAct.eval,
        f16InUnitInterval e = true := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      exact hExpBnd s (hShNP s hs)
    have hExOne : f16PosOne ∈ (xs.map fun v => peF16Binary .sub v (evalWave4NeSliceExt true xs)).map expAct.eval :=
      List.mem_map.mpr ⟨f16PosZero, hSh0, hExp0⟩
    have hSumGe1 := w4_evalWave4NeSliceSum_geOne _ hExUnit hExOne
    have hLsNN : f16IsNonNegOrPosInf (evalWave4LogScalarFp16 log2Act (evalWave4NeSliceSum _)) = true :=
      w4_peChain_ln2_nonNeg _ (hLog2Bnd _ hSumGe1)
    refine ⟨hSumGe1, hLsNN, fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact w4_peF16Binary_sub_nonPos_nonNeg s _ (hShNP s hs) hLsNN

/-- Bundle witnessing all 16 frozen specifications in `Vane.Spec.FrozenVerifiedOpWave4` (Specs 1–13)
    and `Vane.Spec.FrozenVerifiedOpWave4Math` (Specs 14–16). -/
theorem verifiedOpWave4_frozen_bundle :
    S_wave4_reduce_sound ∧
    S_wave4_softmax_sound ∧
    S_wave4_logSoftmax_sound ∧
    S_wave4_argMaxMin_sound ∧
    S_verifiedOnnxOpsWave4_nodup ∧
    S_verifiedOnnxOpsWave4_disjoint ∧
    S_verifiedOnnxOpsWave4_complete ∧
    S_wave4_nonvacuous ∧
    S_wave4_natToF16Exact_math ∧
    S_wave4_argMaxMin_math ∧
    S_wave4_size1_zero_math ∧
    S_wave4_softmax_decompose_eq ∧
    S_wave4_reduce_axes_shape_math ∧
    S_wave4_argMaxMin_tensor_bridge ∧
    S_wave4_softmax_math ∧
    S_wave4_logSoftmax_math :=
  ⟨wave4_reduce_sound,
   wave4_softmax_sound,
   wave4_logSoftmax_sound,
   wave4_argMaxMin_sound,
   verifiedOnnxOpsWave4_nodup,
   verifiedOnnxOpsWave4_disjoint,
   verifiedOnnxOpsWave4_complete,
   wave4_nonvacuous,
   wave4_natToF16Exact_math,
   wave4_argMaxMin_math,
   wave4_size1_zero_math,
   wave4_softmax_decompose_eq,
   wave4_reduce_axes_shape_math,
   wave4_argMaxMin_tensor_bridge,
   wave4_softmax_math,
   wave4_logSoftmax_math⟩

end Vane.Proofs
