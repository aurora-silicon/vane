module

public import Vane.Spec.FrozenVerifiedOpWave4
import Vane.Proofs.CoreToHwx.Common
import all Vane.Pool

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering — Wave 4 (`VerifiedOpWave4`)

Proves all 8 frozen Wave 4 specifications from `Vane/Spec/FrozenVerifiedOpWave4.lean`, typed
directly `: Vane.Spec.S_...`:
1. `wave4_reduce_sound : Vane.Spec.S_wave4_reduce_sound` (`ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`, `ReduceSumSquare`);
2. `wave4_softmax_sound : Vane.Spec.S_wave4_softmax_sound` (`Softmax`, both `wave4HighFp16Sem` and decomposed 5/6-step CoreIR);
3. `wave4_logSoftmax_sound : Vane.Spec.S_wave4_logSoftmax_sound` (`LogSoftmax`, size-1 exact-zero, 6-step direct, 8-step C↔H transpose-wrapped);
4. `wave4_argMaxMin_sound : Vane.Spec.S_wave4_argMaxMin_sound` (`ArgMax`, `ArgMin`, size-1 exact-zero, 10-step direct, 11/12-step C↔H transpose-wrapped);
5. `verifiedOnnxOpsWave4_nodup : Vane.Spec.S_verifiedOnnxOpsWave4_nodup`;
6. `verifiedOnnxOpsWave4_disjoint : Vane.Spec.S_verifiedOnnxOpsWave4_disjoint`;
7. `verifiedOnnxOpsWave4_complete : Vane.Spec.S_verifiedOnnxOpsWave4_complete`;
8. `wave4_nonvacuous : Vane.Spec.S_wave4_nonvacuous` (concrete tensor-level non-vacuity across all 11 Wave 4 ops).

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

/-- Bundle witnessing all 8 frozen specifications in `Vane.Spec.FrozenVerifiedOpWave4`. -/
theorem verifiedOpWave4_frozen_bundle :
    S_wave4_reduce_sound ∧
    S_wave4_softmax_sound ∧
    S_wave4_logSoftmax_sound ∧
    S_wave4_argMaxMin_sound ∧
    S_verifiedOnnxOpsWave4_nodup ∧
    S_verifiedOnnxOpsWave4_disjoint ∧
    S_verifiedOnnxOpsWave4_complete ∧
    S_wave4_nonvacuous :=
  ⟨wave4_reduce_sound,
   wave4_softmax_sound,
   wave4_logSoftmax_sound,
   wave4_argMaxMin_sound,
   verifiedOnnxOpsWave4_nodup,
   verifiedOnnxOpsWave4_disjoint,
   verifiedOnnxOpsWave4_complete,
   wave4_nonvacuous⟩

end Vane.Proofs
