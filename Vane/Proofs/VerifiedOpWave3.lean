module

public import Vane.Spec.FrozenVerifiedOpWave3
import Vane.Proofs.CoreToHwx.Common

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering — Wave 3 (`VerifiedOpWave3`)

Proves all 9 frozen Wave 3 specifications from `Vane/Spec/FrozenVerifiedOpWave3.lean`, typed
directly `: Vane.Spec.S_...`:
1. `wave3_compare_sound : Vane.Spec.S_wave3_compare_sound` (`Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`);
2. `wave3_logic_sound : Vane.Spec.S_wave3_logic_sound` (`Not`, `And`, `Or`, `Xor` + broadcast combine);
3. `wave3_where_sound : Vane.Spec.S_wave3_where_sound` (`Where`);
4. `wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound` (`PRelu` with unidirectional broadcast);
5. `wave3_cast_sound : Vane.Spec.S_wave3_cast_sound` (`Cast` `FLOAT`/`FLOAT16` passthrough, `BOOL` `isNonZero`, fail-closed runtime integers & invalid/missing `to`);
6. `verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup`;
7. `verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint`;
8. `verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete`;
9. `wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous` (unconditional concrete tensor-level non-vacuity across all 12 Wave 3 ops, zero `Float` / zero opaque assumptions).

Also provides explicit named per-op soundness witnesses `verifiedOpWave3Proof_<Op>` for every op
in `verifiedOnnxOpsWave3` (enforced 1-to-1 by `lean-guard legacy-ratchet`).
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3

-- ============================================================================
-- 1. Core Helper Lemmas (Unary, Same-Shape Binary, Broadcast Binary & DAG Steps)
-- ============================================================================

private theorem dtype_eq_fp16_of_not_bne {d : DType} (h : (d != .fp16) = false) : d = .fp16 := by
  cases d <;> first | rfl | cases h

private theorem dtype_bne_fp16_false {d : DType} (h : d = .fp16) : (d != .fp16) = false := by
  subst h; rfl

private theorem alignToLogical_self {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    alignToLogical? sh sh = some d := by
  unfold logicalToDims? at h
  unfold alignToLogical?
  split at h
  · rename_i c hh w
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hall : ([1, c, hh, w].all (· > 0)) = true := by
        simp [hc.1.1, hc.1.2, hc.2]
      simp [hall, hc.1.1, hc.1.2, hc.2]
    · cases h
  · rename_i hh m k
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hall : ([hh, m, k].all (· > 0)) = true := by
        simp [hc.1.1, hc.1.2, hc.2]
      simp [hall, hc.1.1, hc.1.2, hc.2]
    · cases h
  · rename_i c
    split at h
    · rename_i hc
      cases h
      have hall : ([1, c].all (· > 0)) = true := by
        simp [hc]
      simp [hall, hc]
    · cases h
  · cases h

private theorem bcastDims_self (d : TensorDims) : bcastDims d d = d := by
  unfold bcastDims
  cases d
  simp

private theorem bcastDims_comm (da db : TensorDims) : bcastDims da db = bcastDims db da := by
  unfold bcastDims
  cases da; cases db
  simp [Nat.max_comm]

private theorem bcastValid_self {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    BcastValid d d :=
  ⟨hp.1, hp.2.1, hp.2.2, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

private theorem bcastIdx_self {n : Nat} (i : Fin n) : Machine.bcastIdx n i.val = i.val := by
  unfold Machine.bcastIdx
  split
  · rename_i h1
    have hn : n = 1 := by simpa using h1
    have hi := i.isLt
    omega
  · rfl

private theorem tensor_bget_self {d : TensorDims} (t : Tensor UInt16 d) (hb : BcastValid d d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget
  congr 1
  · exact Fin.ext (bcastIdx_self ch)
  · exact Fin.ext (bcastIdx_self r)
  · exact Fin.ext (bcastIdx_self col)

private theorem tensorValToTensorAligned_eq_logical {outSh : List Nat} {d : TensorDims}
    {x : TensorVal UInt16} (hOut : logicalToDims? outSh = some d) (hx : x.shape = outSh)
    (hProd : shapeProd x.shape = d.c * (d.h * d.w)) :
    tensorValToTensorAligned d x hProd = tensorValToTensorLogical d x (hx ▸ hOut) := by
  funext ch r col
  rfl

private theorem mkLogical_shape (outSh : List Nat) (outD : TensorDims)
    (hOut : logicalToDims? outSh = some outD) (t : Tensor UInt16 outD) :
    (tensorToTensorValLogical outSh outD hOut t).shape = outSh := rfl

private theorem evalFp16UnaryTensorWith_unpack {fn : UInt16 → UInt16}
    {x y : TensorVal UInt16} {outTy : TensorType}
    (h : evalFp16UnaryTensorWith fn x outTy = some y) :
    outTy.dtype = .fp16 ∧
    ∃ (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
      (hsh : x.shape = outTy.shape.toList),
      y = tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => fn (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col)) := by
  unfold evalFp16UnaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hsh
        cases h
        exact ⟨hdtEq, outD, hOut, hsh, rfl⟩
      · cases h

private theorem evalFp16BinaryTensorWith_unpack {fn : UInt16 → UInt16 → UInt16}
    {a b y : TensorVal UInt16} {outTy : TensorType}
    (h : evalFp16BinaryTensorWith fn a b outTy = some y) :
    outTy.dtype = .fp16 ∧
    max a.shape.length b.shape.length = outTy.shape.toList.length ∧
    ∃ (outD da db : TensorDims)
      (hOut : logicalToDims? outTy.shape.toList = some outD)
      (_ : alignToLogical? a.shape outTy.shape.toList = some da)
      (_ : alignToLogical? b.shape outTy.shape.toList = some db)
      (hCond : shapeProd a.shape = da.c * (da.h * da.w) ∧
               shapeProd b.shape = db.c * (db.h * db.w) ∧
               outD = bcastDims da db)
      (hBv : BcastValid da outD ∧ BcastValid db outD),
      y = tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col =>
          fn ((tensorValToTensorAligned da a hCond.1).bget hBv.1 ch r col)
             ((tensorValToTensorAligned db b hCond.2.1).bget hBv.2 ch r col)) := by
  unfold evalFp16BinaryTensorWith at h
  dsimp only at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    split at h
    · cases h
    · rename_i hLenNot
      have hLenEq : max a.shape.length b.shape.length = outTy.shape.toList.length := by
        simpa [bne] using hLenNot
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
              exact ⟨hdtEq, hLenEq, outD, da, db, hOut, hAlA, hAlB, hCond, hBv, rfl⟩
            · cases h
          · cases h
        · cases h

private theorem evalFp16SameShapeBinaryTensorWith_unpack {fn : UInt16 → UInt16 → UInt16}
    {a b y : TensorVal UInt16} {outTy : TensorType}
    (h : evalFp16SameShapeBinaryTensorWith fn a b outTy = some y) :
    outTy.dtype = .fp16 ∧
    ∃ (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
      (ha : a.shape = outTy.shape.toList) (hb : b.shape = outTy.shape.toList),
      y = tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col =>
          fn (tensorValToTensorLogical outD a (ha ▸ hOut) ch r col)
             (tensorValToTensorLogical outD b (hb ▸ hOut) ch r col)) := by
  unfold evalFp16SameShapeBinaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i ha
        split at h
        · rename_i hb
          cases h
          exact ⟨hdtEq, outD, hOut, ha, hb, rfl⟩
        · cases h
      · cases h

private theorem evalFp16SameShapeTernaryTensorWith_unpack {fn : UInt16 → UInt16 → UInt16 → UInt16}
    {c x y outV : TensorVal UInt16} {outTy : TensorType}
    (h : evalFp16SameShapeTernaryTensorWith fn c x y outTy = some outV) :
    outTy.dtype = .fp16 ∧
    ∃ (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
      (hc : c.shape = outTy.shape.toList) (hx : x.shape = outTy.shape.toList)
      (hy : y.shape = outTy.shape.toList),
      outV = tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col =>
          fn (tensorValToTensorLogical outD c (hc ▸ hOut) ch r col)
             (tensorValToTensorLogical outD x (hx ▸ hOut) ch r col)
             (tensorValToTensorLogical outD y (hy ▸ hOut) ch r col)) := by
  unfold evalFp16SameShapeTernaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hc
        split at h
        · rename_i hx
          split at h
          · rename_i hy
            cases h
            exact ⟨hdtEq, outD, hOut, hc, hx, hy, rfl⟩
          · cases h
        · cases h
      · cases h

private theorem evalCoreUnary_dag_sameShape {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {x : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : x.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemUnary uop) [x] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => evalDagUnaryOp dagOp (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hsh, ↓reduceDIte, hDag]

private theorem evalCoreLut_sameShape {spec : NeActSpec} {actOp : NeActOpDesc}
    {x : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hAct : extractNeActOp? spec = some actOp)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : x.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.lut spec) [x] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => actOp.eval (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
    hdtF, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD' hAct' hOut'
    rw [hAct] at hAct'; cases hAct'
    rw [hOut] at hOut'; cases hOut'
    simp only [hsh, ↓reduceDIte]
  · rename_i hNone
    exact absurd hOut (hNone actOp outD hAct)

private theorem evalCoreBinary_pe_bcast {bop : ElemBinaryOp} {peBin : PeBinOp}
    {x1 x2 : TensorVal UInt16} {outTy : TensorType} {outD d1 d2 : TensorDims}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (hdt : outTy.dtype = .fp16)
    (hLen : max x1.shape.length x2.shape.length = outTy.shape.toList.length)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hAl1 : alignToLogical? x1.shape outTy.shape.toList = some d1)
    (hAl2 : alignToLogical? x2.shape outTy.shape.toList = some d2)
    (hCond : shapeProd x1.shape = d1.c * (d1.h * d1.w) ∧
             shapeProd x2.shape = d2.c * (d2.h * d2.w) ∧
             outD = bcastDims d1 d2)
    (hBv : BcastValid d1 outD ∧ BcastValid d2 outD) :
    coreFp16Sem.evalOp (.elemBinary bop) [x1, x2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary (peBinOpToMachine peBin)
          ((tensorValToTensorAligned d1 x1 hCond.1).bget hBv.1 ch r col)
          ((tensorValToTensorAligned d2 x2 hCond.2.1).bget hBv.2 ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  have hLenF : (max x1.shape.length x2.shape.length != outTy.shape.toList.length) = false := by
    rw [hLen]; exact bne_self_eq_false _
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte, hLenF]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAl1, hAl2]
    rw [dite_eq_left hCond, dite_eq_left hBv]
    simp only [hPe]

private theorem evalCoreBinary_pe_sameShape {bop : ElemBinaryOp} {peBin : PeBinOp}
    {x1 x2 : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hx1 : x1.shape = outTy.shape.toList)
    (hx2 : x2.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemBinary bop) [x1, x2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary (peBinOpToMachine peBin)
          (tensorValToTensorLogical outD x1 (hx1 ▸ hOut) ch r col)
          (tensorValToTensorLogical outD x2 (hx2 ▸ hOut) ch r col))] := by
  have hAl1 : alignToLogical? x1.shape outTy.shape.toList = some outD := by
    rw [hx1]; exact alignToLogical_self hOut
  have hAl2 : alignToLogical? x2.shape outTy.shape.toList = some outD := by
    rw [hx2]; exact alignToLogical_self hOut
  have hProd1 : shapeProd x1.shape = outD.c * (outD.h * outD.w) := by
    rw [hx1]; exact shapeProd_of_logicalToDims hOut
  have hProd2 : shapeProd x2.shape = outD.c * (outD.h * outD.w) := by
    rw [hx2]; exact shapeProd_of_logicalToDims hOut
  have hCond : shapeProd x1.shape = outD.c * (outD.h * outD.w) ∧
      shapeProd x2.shape = outD.c * (outD.h * outD.w) ∧
      outD = bcastDims outD outD := ⟨hProd1, hProd2, (bcastDims_self outD).symm⟩
  have hBv : BcastValid outD outD := bcastValid_self (logicalToDims_pos hOut)
  have hLen : max x1.shape.length x2.shape.length = outTy.shape.toList.length := by
    rw [hx1, hx2, Nat.max_self]
  have h := evalCoreBinary_pe_bcast hPe hdt hLen hOut hAl1 hAl2 hCond ⟨hBv, hBv⟩
  rw [h]
  congr 3
  funext ch r col
  rw [tensor_bget_self, tensor_bget_self,
    tensorValToTensorAligned_eq_logical hOut hx1 hProd1,
    tensorValToTensorAligned_eq_logical hOut hx2 hProd2]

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

private theorem mkWave3_inputShapesMatch_1 {ty0 : TensorType} {x0 : TensorVal UInt16}
    {env : Env UInt16} (hEnv0 : env 0 = some x0) (hSh0 : x0.shape = ty0.shape.toList) :
    inputShapesMatch env (Array.ofFn (n := (#[ty0] : Array TensorType).size) fun i => (i.val, s!"x{i.val}", (#[ty0] : Array TensorType)[i.val])).toList = true := by
  simp [inputShapesMatch, hEnv0, hSh0]

private theorem mkWave3_inputShapesMatch_2 {ty0 ty1 : TensorType} {x0 x1 : TensorVal UInt16}
    {env : Env UInt16} (hEnv0 : env 0 = some x0) (hEnv1 : env 1 = some x1)
    (hSh0 : x0.shape = ty0.shape.toList) (hSh1 : x1.shape = ty1.shape.toList) :
    inputShapesMatch env (Array.ofFn (n := (#[ty0, ty1] : Array TensorType).size) fun i => (i.val, s!"x{i.val}", (#[ty0, ty1] : Array TensorType)[i.val])).toList = true := by
  simp [inputShapesMatch, hEnv0, hEnv1, hSh0, hSh1]

private theorem mkWave3_inputShapesMatch_3 {ty0 ty1 ty2 : TensorType} {x0 x1 x2 : TensorVal UInt16}
    {env : Env UInt16} (hEnv0 : env 0 = some x0) (hEnv1 : env 1 = some x1) (hEnv2 : env 2 = some x2)
    (hSh0 : x0.shape = ty0.shape.toList) (hSh1 : x1.shape = ty1.shape.toList) (hSh2 : x2.shape = ty2.shape.toList) :
    inputShapesMatch env (Array.ofFn (n := (#[ty0, ty1, ty2] : Array TensorType).size) fun i => (i.val, s!"x{i.val}", (#[ty0, ty1, ty2] : Array TensorType)[i.val])).toList = true := by
  simp [inputShapesMatch, hEnv0, hEnv1, hEnv2, hSh0, hSh1, hSh2]

-- ============================================================================
-- 2. Frozen Spec 1: Comparisons (Equal, Greater, GreaterOrEqual, Less, LessOrEqual)
-- ============================================================================

private theorem evalCompare_sub_bcast {a b : TensorVal UInt16} {outTy : TensorType}
    {outD da db : TensorDims}
    (hdt : outTy.dtype = .fp16)
    (hLen : max a.shape.length b.shape.length = outTy.shape.toList.length)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hAlA : alignToLogical? a.shape outTy.shape.toList = some da)
    (hAlB : alignToLogical? b.shape outTy.shape.toList = some db)
    (hCond : shapeProd a.shape = da.c * (da.h * da.w) ∧
             shapeProd b.shape = db.c * (db.h * db.w) ∧
             outD = bcastDims da db)
    (hBv : BcastValid da outD ∧ BcastValid db outD) :
    coreFp16Sem.evalOp (.elemBinary .sub) [a, b] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary .sub
          ((tensorValToTensorAligned da a hCond.1).bget hBv.1 ch r col)
          ((tensorValToTensorAligned db b hCond.2.1).bget hBv.2 ch r col))] := by
  have h := evalCoreBinary_pe_bcast (bop := .sub) (peBin := .sub) rfl hdt hLen hOut hAlA hAlB hCond hBv
  simpa only [peBinOpToMachine] using h

private theorem evalCompare_rsub_bcast {a b : TensorVal UInt16} {outTy : TensorType}
    {outD da db : TensorDims}
    (hdt : outTy.dtype = .fp16)
    (hLen : max a.shape.length b.shape.length = outTy.shape.toList.length)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hAlA : alignToLogical? a.shape outTy.shape.toList = some da)
    (hAlB : alignToLogical? b.shape outTy.shape.toList = some db)
    (hCond : shapeProd a.shape = da.c * (da.h * da.w) ∧
             shapeProd b.shape = db.c * (db.h * db.w) ∧
             outD = bcastDims da db)
    (hBv : BcastValid da outD ∧ BcastValid db outD) :
    coreFp16Sem.evalOp (.elemBinary .sub) [b, a] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary .sub
          ((tensorValToTensorAligned db b hCond.2.1).bget hBv.2 ch r col)
          ((tensorValToTensorAligned da a hCond.1).bget hBv.1 ch r col))] := by
  have hLen' : max b.shape.length a.shape.length = outTy.shape.toList.length := by
    rw [Nat.max_comm]; exact hLen
  have hCond' : shapeProd b.shape = db.c * (db.h * db.w) ∧
      shapeProd a.shape = da.c * (da.h * da.w) ∧
      outD = bcastDims db da := ⟨hCond.2.1, hCond.1, by rw [bcastDims_comm]; exact hCond.2.2⟩
  have h := evalCoreBinary_pe_bcast (bop := .sub) (peBin := .sub) rfl hdt hLen' hOut hAlB hAlA hCond' ⟨hBv.2, hBv.1⟩
  simpa only [peBinOpToMachine] using h

private theorem evalCompare_graph_of_kind {target : Target} {k : CompareOpKind}
    {a b y : TensorVal UInt16} {aTy bTy outTy : TensorType} {env : Env UInt16}
    (haSh : a.shape = aTy.shape.toList) (hbSh : b.shape = bTy.shape.toList)
    (hEnv0 : env 0 = some a) (hEnv1 : env 1 = some b)
    (hEval : evalFp16BinaryTensorWith
      (match k with
       | .equal => fun u v => evalWave3OneMinusScalarFp16 (evalWave3IsNonZeroScalarFp16 (peF16Binary .sub u v))
       | .greater => fun u v => neRelu (NeActOpDesc.eval .sign (peF16Binary .sub u v))
       | .less => fun u v => neRelu (NeActOpDesc.eval .sign (peF16Binary .sub v u))
       | .greaterOrEqual => fun u v => evalWave3OneMinusScalarFp16 (neRelu (NeActOpDesc.eval .sign (peF16Binary .sub v u)))
       | .lessOrEqual => fun u v => evalWave3OneMinusScalarFp16 (neRelu (NeActOpDesc.eval .sign (peF16Binary .sub u v))))
      a b outTy = some y) :
    evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] (compareCoreTemplates k) outTy) env =
      some [y] := by
  obtain ⟨hdt, hLen, outD, da, db, hOut, hAlA, hAlB, hCond, hBv, rfl⟩ :=
    evalFp16BinaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk := mkWave3_inputShapesMatch_2 hEnv0 hEnv1 haSh hbSh
  let ta := tensorValToTensorAligned da a hCond.1
  let tb := tensorValToTensorAligned db b hCond.2.1
  cases k with
  | equal =>
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (ta.bget hBv.1 ch r col) (tb.bget hBv.2 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    let t4 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t3 ch r col)
    let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
    let t5 : Tensor UInt16 outD := fun ch r col => evalWave3OneMinusScalarFp16 (t4 ch r col)
    let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [a, b] [outTy] = some [y2] :=
      evalCompare_sub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y2] [outTy] = some [y3] := by
      have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS2 : coreFp16Sem.evalOp (.elemUnary .abs) [y3] [outTy] = some [y4] := by
      have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
      simpa only [y3, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
    have hS3 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [y4] [outTy] = some [y5] := by
      have h := evalCoreUnary_dag_sameShape (uop := .scalarRSub f16PosOne) rfl hdt hOut (mkLogical_shape _ _ hOut t4)
      simpa only [y4, y5, t5, tensorValToTensorLogical_tensorToTensorValLogical, evalWave3OneMinusScalarFp16] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [compareCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  | greater =>
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (ta.bget hBv.1 ch r col) (tb.bget hBv.2 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    let t4 : Tensor UInt16 outD := fun ch r col => neRelu (t3 ch r col)
    let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [a, b] [outTy] = some [y2] :=
      evalCompare_sub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y2] [outTy] = some [y3] := by
      have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS2 : coreFp16Sem.evalOp (.lut .relu) [y3] [outTy] = some [y4] := by
      have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
      simpa only [y3, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [compareCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  | less =>
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (tb.bget hBv.2 ch r col) (ta.bget hBv.1 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    let t4 : Tensor UInt16 outD := fun ch r col => neRelu (t3 ch r col)
    let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [b, a] [outTy] = some [y2] :=
      evalCompare_rsub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y2] [outTy] = some [y3] := by
      have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS2 : coreFp16Sem.evalOp (.lut .relu) [y3] [outTy] = some [y4] := by
      have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
      simpa only [y3, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [compareCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  | greaterOrEqual =>
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (tb.bget hBv.2 ch r col) (ta.bget hBv.1 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    let t4 : Tensor UInt16 outD := fun ch r col => neRelu (t3 ch r col)
    let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
    let t5 : Tensor UInt16 outD := fun ch r col => evalWave3OneMinusScalarFp16 (t4 ch r col)
    let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [b, a] [outTy] = some [y2] :=
      evalCompare_rsub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y2] [outTy] = some [y3] := by
      have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS2 : coreFp16Sem.evalOp (.lut .relu) [y3] [outTy] = some [y4] := by
      have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
      simpa only [y3, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS3 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [y4] [outTy] = some [y5] := by
      have h := evalCoreUnary_dag_sameShape (uop := .scalarRSub f16PosOne) rfl hdt hOut (mkLogical_shape _ _ hOut t4)
      simpa only [y4, y5, t5, tensorValToTensorLogical_tensorToTensorValLogical, evalWave3OneMinusScalarFp16] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [compareCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  | lessOrEqual =>
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (ta.bget hBv.1 ch r col) (tb.bget hBv.2 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    let t4 : Tensor UInt16 outD := fun ch r col => neRelu (t3 ch r col)
    let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
    let t5 : Tensor UInt16 outD := fun ch r col => evalWave3OneMinusScalarFp16 (t4 ch r col)
    let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [a, b] [outTy] = some [y2] :=
      evalCompare_sub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y2] [outTy] = some [y3] := by
      have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS2 : coreFp16Sem.evalOp (.lut .relu) [y3] [outTy] = some [y4] := by
      have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
      simpa only [y3, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS3 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [y4] [outTy] = some [y5] := by
      have h := evalCoreUnary_dag_sameShape (uop := .scalarRSub f16PosOne) rfl hdt hOut (mkLogical_shape _ _ hOut t4)
      simpa only [y4, y5, t5, tensorValToTensorLogical_tensorToTensorValLogical, evalWave3OneMinusScalarFp16] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [compareCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl

/-- Frozen Spec 1: Soundness of Wave 3 comparisons (`Equal`, `Greater`, `GreaterOrEqual`,
    `Less`, `LessOrEqual`) across arbitrary broadcast-compatible FP16 inputs. -/
theorem wave3_compare_sound : Vane.Spec.S_wave3_compare_sound := by
  intro opType steps hLow
  unfold lowerVerifiedCompareOp? at hLow
  cases hp : parseCompareOp? opType with
  | none => rw [hp] at hLow; cases hLow
  | some k =>
    rw [hp] at hLow; cases hLow
    refine ⟨?_, ?_, ?_⟩
    · cases k <;> simp [compareCoreTemplates]
    · intro idx hidx r hr
      cases k with
      | equal | greaterOrEqual | lessOrEqual =>
        match idx, hidx with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [compareCoreTemplates] at hr; omega
      | greater | less =>
        match idx, hidx with
        | 0, _ | 1, _ | 2, _ => simp [compareCoreTemplates] at hr; omega
    · intro target a b y aTy bTy outTy env hEval haSh hbSh hEnv0 hEnv1
      unfold evalWave3CompareFp16 evalWave3CompareScalarFp16? at hEval
      rw [hp] at hEval
      exact evalCompare_graph_of_kind haSh hbSh hEnv0 hEnv1 (by cases k <;> exact hEval)

-- ============================================================================
-- 3. Frozen Spec 2: Logical Ops (Not, And, Or, Xor + Broadcast Combine)
-- ============================================================================

private theorem evalLogic_not_graph {target : Target} {x y : TensorVal UInt16}
    {outTy : TensorType} {env : Env UInt16} (hEnv0 : env 0 = some x)
    (hEval : evalFp16UnaryTensorWith
      (fun u => evalWave3OneMinusScalarFp16 (evalWave3IsNonZeroScalarFp16 u)) x outTy = some y) :
    evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] (logicCoreTemplates .not) outTy) env =
      some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk := mkWave3_inputShapesMatch_1 hEnv0 hxSh
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t1 ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  let t3 : Tensor UInt16 outD := fun ch r col => evalWave3OneMinusScalarFp16 (t2 ch r col)
  let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
  have hS0 : coreFp16Sem.evalOp (.lut (.lut .sign)) [x] [outTy] = some [y1] :=
    evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut hxSh
  have hS1 : coreFp16Sem.evalOp (.elemUnary .abs) [y1] [outTy] = some [y2] := by
    have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
  have hS2 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [y2] [outTy] = some [y3] := by
    have h := evalCoreUnary_dag_sameShape (uop := .scalarRSub f16PosOne) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
    simpa only [y2, y3, t3, tensorValToTensorLogical_tensorToTensorValLogical, evalWave3OneMinusScalarFp16] using h
  simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
  simp only [hInOk, ↓reduceIte]
  simp only [logicCoreTemplates, Array.toList_ofFn, List.size_toArray,
    List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
  simp [evalNodes, lookupAll, Env.set]; rfl

private theorem evalLogic_binary_graph {target : Target} {k : LogicOpKind}
    {a b y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hBin : k = .and ∨ k = .or ∨ k = .xor)
    (hEnv0 : env 0 = some a) (hEnv1 : env 1 = some b)
    (hEval : evalFp16SameShapeBinaryTensorWith
      (match k with
       | .and => fun u v => peF16Binary .mul (evalWave3IsNonZeroScalarFp16 u) (evalWave3IsNonZeroScalarFp16 v)
       | .or  => fun u v => peF16Binary .max (evalWave3IsNonZeroScalarFp16 u) (evalWave3IsNonZeroScalarFp16 v)
       | .xor => fun u v => peF16Unary .abs (peF16Binary .sub (evalWave3IsNonZeroScalarFp16 u) (evalWave3IsNonZeroScalarFp16 v))
       | .not => fun u _ => u) a b outTy = some y) :
    evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, outTy] (logicCoreTemplates k) outTy) env =
      some [y] := by
  obtain ⟨hdt, outD, hOut, haSh, hbSh, rfl⟩ := evalFp16SameShapeBinaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk := mkWave3_inputShapesMatch_2 hEnv0 hEnv1 haSh hbSh
  let ta := tensorValToTensorLogical outD a (haSh ▸ hOut)
  let tb := tensorValToTensorLogical outD b (hbSh ▸ hOut)
  let t2 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (ta ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  let t3 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t2 ch r col)
  let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
  let t4 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (tb ch r col)
  let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
  let t5 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t4 ch r col)
  let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
  have hS0 : coreFp16Sem.evalOp (.lut (.lut .sign)) [a] [outTy] = some [y2] :=
    evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut haSh
  have hS1 : coreFp16Sem.evalOp (.elemUnary .abs) [y2] [outTy] = some [y3] := by
    have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
    simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
  have hS2 : coreFp16Sem.evalOp (.lut (.lut .sign)) [b] [outTy] = some [y4] :=
    evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut hbSh
  have hS3 : coreFp16Sem.evalOp (.elemUnary .abs) [y4] [outTy] = some [y5] := by
    have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t4)
    simpa only [y4, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
  rcases hBin with rfl | rfl | rfl
  · -- And
    let t6 : Tensor UInt16 outD := fun ch r col => peF16Binary .mul (t3 ch r col) (t5 ch r col)
    let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
    have hS4 : coreFp16Sem.evalOp (.elemBinary .mul) [y3, y5] [outTy] = some [y6] := by
      have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut
        (mkLogical_shape _ _ hOut t3) (mkLogical_shape _ _ hOut t5)
      simpa only [y3, y5, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [logicCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv1]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  · -- Or
    let t6 : Tensor UInt16 outD := fun ch r col => peF16Binary .max (t3 ch r col) (t5 ch r col)
    let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
    have hS4 : coreFp16Sem.evalOp (.elemBinary .max) [y3, y5] [outTy] = some [y6] := by
      have h := evalCoreBinary_pe_sameShape (bop := .max) (peBin := .max) rfl hdt hOut
        (mkLogical_shape _ _ hOut t3) (mkLogical_shape _ _ hOut t5)
      simpa only [y3, y5, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [logicCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv1]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl
  · -- Xor
    let t6 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (t3 ch r col) (t5 ch r col)
    let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
    let t7 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t6 ch r col)
    let y7 := tensorToTensorValLogical outTy.shape.toList outD hOut t7
    have hS4 : coreFp16Sem.evalOp (.elemBinary .sub) [y3, y5] [outTy] = some [y6] := by
      have h := evalCoreBinary_pe_sameShape (bop := .sub) (peBin := .sub) rfl hdt hOut
        (mkLogical_shape _ _ hOut t3) (mkLogical_shape _ _ hOut t5)
      simpa only [y3, y5, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
    have hS5 : coreFp16Sem.evalOp (.elemUnary .abs) [y6] [outTy] = some [y7] := by
      have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t6)
      simpa only [y6, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [logicCoreTemplates, Array.toList_ofFn, List.size_toArray,
      List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv1]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl

private theorem evalLogicCombine_bcast_graph {target : Target} {k : LogicOpKind}
    {cSteps : Array CoreOpTemplate} {a b y : TensorVal UInt16} {aTy bTy outTy : TensorType}
    {env : Env UInt16}
    (hComb : logicBinaryCombineTemplates k = some cSteps)
    (haSh : a.shape = aTy.shape.toList) (hbSh : b.shape = bTy.shape.toList)
    (hEnv0 : env 0 = some a) (hEnv1 : env 1 = some b)
    (hEval : evalWave3LogicCombineFp16 k a b outTy = some y) :
    evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] cSteps outTy) env = some [y] := by
  unfold evalWave3LogicCombineFp16 evalWave3LogicCombineScalarFp16? at hEval
  have hInOk := mkWave3_inputShapesMatch_2 hEnv0 hEnv1 haSh hbSh
  cases k with
  | not => cases hComb
  | and =>
    cases hComb
    obtain ⟨hdt, hLen, outD, da, db, hOut, hAlA, hAlB, hCond, hBv, rfl⟩ :=
      evalFp16BinaryTensorWith_unpack hEval
    apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    have hS0 := evalCoreBinary_pe_bcast (bop := .mul) (peBin := .mul) rfl hdt hLen hOut hAlA hAlB hCond hBv
    simp only [peBinOpToMachine] at hS0
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    simp [evalNodes, lookupAll, Env.set]
  | or =>
    cases hComb
    obtain ⟨hdt, hLen, outD, da, db, hOut, hAlA, hAlB, hCond, hBv, rfl⟩ :=
      evalFp16BinaryTensorWith_unpack hEval
    apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    have hS0 := evalCoreBinary_pe_bcast (bop := .max) (peBin := .max) rfl hdt hLen hOut hAlA hAlB hCond hBv
    simp only [peBinOpToMachine] at hS0
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    simp [evalNodes, lookupAll, Env.set]
  | xor =>
    cases hComb
    obtain ⟨hdt, hLen, outD, da, db, hOut, hAlA, hAlB, hCond, hBv, rfl⟩ :=
      evalFp16BinaryTensorWith_unpack hEval
    apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    let ta := tensorValToTensorAligned da a hCond.1
    let tb := tensorValToTensorAligned db b hCond.2.1
    let t2 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (ta.bget hBv.1 ch r col) (tb.bget hBv.2 ch r col)
    let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
    let t3 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t2 ch r col)
    let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
    have hS0 : coreFp16Sem.evalOp (.elemBinary .sub) [a, b] [outTy] = some [y2] :=
      evalCompare_sub_bcast hdt hLen hOut hAlA hAlB hCond hBv
    have hS1 : coreFp16Sem.evalOp (.elemUnary .abs) [y2] [outTy] = some [y3] := by
      have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t2)
      simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
    simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
    simp only [hInOk, ↓reduceIte]
    simp only [Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    simp [evalNodes, lookupAll, Env.set]; rfl

/-- Frozen Spec 2: Soundness of Wave 3 logical operators (`Not`, `And`, `Or`, `Xor`) and
    broadcast-capable `logicBinaryCombineTemplates`. -/
theorem wave3_logic_sound : Vane.Spec.S_wave3_logic_sound := by
  refine ⟨?_, ?_⟩
  · intro opType arity steps hLow
    unfold lowerVerifiedLogicOp? at hLow
    cases hp : parseLogicOp? opType with
    | none => rw [hp] at hLow; cases hLow
    | some k =>
      rw [hp] at hLow; cases hLow
      cases k with
      | not =>
        refine ⟨by simp [logicCoreTemplates], ?_, ?_, ?_⟩
        · intro idx hidx r hr
          match idx, hidx with
          | 0, _ | 1, _ | 2, _ => simp [logicCoreTemplates, logicOpArity] at hr ⊢; omega
        · intro _ target x y outTy env hEval hEnv0
          unfold evalWave3LogicUnaryFp16 evalWave3LogicUnaryScalarFp16? at hEval
          rw [hp] at hEval
          exact evalLogic_not_graph hEnv0 hEval
        · intro hAr; cases hAr
      | and =>
        refine ⟨by simp [logicCoreTemplates], ?_, ?_, ?_⟩
        · intro idx hidx r hr
          match idx, hidx with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [logicCoreTemplates, logicOpArity] at hr ⊢; omega
        · intro hAr; cases hAr
        · intro _ target a b y outTy env hEval hEnv0 hEnv1
          unfold evalWave3LogicBinaryFp16 evalWave3LogicBinaryScalarFp16? at hEval
          rw [hp] at hEval
          exact evalLogic_binary_graph (Or.inl rfl) hEnv0 hEnv1 hEval
      | or =>
        refine ⟨by simp [logicCoreTemplates], ?_, ?_, ?_⟩
        · intro idx hidx r hr
          match idx, hidx with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [logicCoreTemplates, logicOpArity] at hr ⊢; omega
        · intro hAr; cases hAr
        · intro _ target a b y outTy env hEval hEnv0 hEnv1
          unfold evalWave3LogicBinaryFp16 evalWave3LogicBinaryScalarFp16? at hEval
          rw [hp] at hEval
          exact evalLogic_binary_graph (Or.inr (Or.inl rfl)) hEnv0 hEnv1 hEval
      | xor =>
        refine ⟨by simp [logicCoreTemplates], ?_, ?_, ?_⟩
        · intro idx hidx r hr
          match idx, hidx with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [logicCoreTemplates, logicOpArity] at hr ⊢; omega
        · intro hAr; cases hAr
        · intro _ target a b y outTy env hEval hEnv0 hEnv1
          unfold evalWave3LogicBinaryFp16 evalWave3LogicBinaryScalarFp16? at hEval
          rw [hp] at hEval
          exact evalLogic_binary_graph (Or.inr (Or.inr rfl)) hEnv0 hEnv1 hEval
  · intro k cSteps hComb
    refine ⟨?_, ?_, ?_⟩
    · cases k with
      | not => cases hComb
      | and | or | xor => cases hComb; simp
    · intro idx hidx r hr
      cases k with
      | not => cases hComb
      | and | or =>
        cases hComb
        match idx, hidx with
        | 0, _ => simp at hr; omega
      | xor =>
        cases hComb
        match idx, hidx with
        | 0, _ | 1, _ => simp at hr; omega
    · intro target a b y aTy bTy outTy env hEval haSh hbSh hEnv0 hEnv1
      exact evalLogicCombine_bcast_graph hComb haSh hbSh hEnv0 hEnv1 hEval

-- ============================================================================
-- 4. Frozen Spec 3: Conditional Where(cond, x, y)
-- ============================================================================

/-- Frozen Spec 3: Soundness of 3-input runtime `Where(cond, x, y)` 6-node CoreIR DAG. -/
theorem wave3_where_sound : Vane.Spec.S_wave3_where_sound := by
  intro opType steps hLow
  unfold lowerVerifiedWhereOp? at hLow
  cases hIs : isVerifiedWhereOp opType with
  | false => simp [hIs] at hLow
  | true =>
    simp only [hIs, ↓reduceIte] at hLow
    cases hLow
    refine ⟨by simp [whereCoreTemplates], ?_, ?_⟩
    · intro idx hidx r hr
      match idx, hidx with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [whereCoreTemplates] at hr; omega
    · intro target c x y outV outTy env hEval hEnv0 hEnv1 hEnv2
      unfold evalWave3WhereFp16 at hEval
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
      obtain ⟨hdt, outD, hOut, hcSh, hxSh, hySh, rfl⟩ :=
        evalFp16SameShapeTernaryTensorWith_unpack hEval
      apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
      have hInOk := mkWave3_inputShapesMatch_3 hEnv0 hEnv1 hEnv2 hcSh hxSh hySh
      let tc := tensorValToTensorLogical outD c (hcSh ▸ hOut)
      let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
      let ty_ := tensorValToTensorLogical outD y (hySh ▸ hOut)
      let t3 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (tc ch r col)
      let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
      let t4 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t3 ch r col)
      let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
      let t5 : Tensor UInt16 outD := fun ch r col => evalWave3OneMinusScalarFp16 (t4 ch r col)
      let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
      let t6 : Tensor UInt16 outD := fun ch r col => peF16Binary .mul (t4 ch r col) (tx ch r col)
      let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
      let t7 : Tensor UInt16 outD := fun ch r col => peF16Binary .mul (t5 ch r col) (ty_ ch r col)
      let y7 := tensorToTensorValLogical outTy.shape.toList outD hOut t7
      let t8 : Tensor UInt16 outD := fun ch r col => peF16Binary .add (t6 ch r col) (t7 ch r col)
      let y8 := tensorToTensorValLogical outTy.shape.toList outD hOut t8
      have hS0 : coreFp16Sem.evalOp (.lut (.lut .sign)) [c] [outTy] = some [y3] :=
        evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut hcSh
      have hS1 : coreFp16Sem.evalOp (.elemUnary .abs) [y3] [outTy] = some [y4] := by
        have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
        simpa only [y3, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
      have hS2 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub f16PosOne)) [y4] [outTy] = some [y5] := by
        have h := evalCoreUnary_dag_sameShape (uop := .scalarRSub f16PosOne) rfl hdt hOut (mkLogical_shape _ _ hOut t4)
        simpa only [y4, y5, t5, tensorValToTensorLogical_tensorToTensorValLogical, evalWave3OneMinusScalarFp16] using h
      have hS3 : coreFp16Sem.evalOp (.elemBinary .mul) [y4, x] [outTy] = some [y6] := by
        have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut
          (mkLogical_shape _ _ hOut t4) hxSh
        simpa only [y4, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
      have hS4 : coreFp16Sem.evalOp (.elemBinary .mul) [y5, y] [outTy] = some [y7] := by
        have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut
          (mkLogical_shape _ _ hOut t5) hySh
        simpa only [y5, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
      have hS5 : coreFp16Sem.evalOp (.elemBinary .add) [y6, y7] [outTy] = some [y8] := by
        have h := evalCoreBinary_pe_sameShape (bop := .add) (peBin := .add) rfl hdt hOut
          (mkLogical_shape _ _ hOut t6) (mkLogical_shape _ _ hOut t7)
        simpa only [y6, y7, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
      simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
      simp only [hInOk, ↓reduceIte]
      simp only [whereCoreTemplates, Array.toList_ofFn, List.size_toArray,
        List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv1]) hS3 rfl]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv2]) hS4 rfl]
      rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
      simp [evalNodes, lookupAll, Env.set]; rfl

-- ============================================================================
-- 5. Frozen Spec 4: Parametric Pointwise PRelu(x, slope)
-- ============================================================================

/-- Frozen Spec 4: Soundness of 5-node `PRelu(x, slope)` CoreIR DAG across all unidirectionally
    broadcastable `slope` shapes. -/
theorem wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound := by
  intro opType steps hLow
  unfold lowerVerifiedPReluOp? at hLow
  cases hIs : isVerifiedPReluOp opType with
  | false => simp [hIs] at hLow
  | true =>
    simp only [hIs, ↓reduceIte] at hLow
    cases hLow
    refine ⟨by simp [preluCoreTemplates], ?_, ?_⟩
    · intro idx hidx r hr
      match idx, hidx with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [preluCoreTemplates] at hr; omega
    · intro target x slope y slopeTy outTy env hEval hsSh hEnv0 hEnv1
      unfold evalWave3PReluFp16 at hEval
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
      cases hxNe : (x.shape != outTy.shape.toList) with
      | true => simp [hxNe] at hEval
      | false =>
        simp only [hxNe, Bool.false_eq_true, ↓reduceIte] at hEval
        have hxSh : x.shape = outTy.shape.toList := by simpa [bne] using hxNe
        obtain ⟨hdt, hLen, outD, dx, ds, hOut, hAlX, hAlS, hCond, hBv, rfl⟩ :=
          evalFp16BinaryTensorWith_unpack hEval
        have hDxEq : dx = outD := by
          have hSelf : alignToLogical? x.shape outTy.shape.toList = some outD := by
            rw [hxSh]; exact alignToLogical_self hOut
          rw [hSelf] at hAlX; cases hAlX; rfl
        subst dx
        apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
        have hInOk := mkWave3_inputShapesMatch_2 hEnv0 hEnv1 hxSh hsSh
        let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
        let ts := tensorValToTensorAligned ds slope hCond.2.1
        let t2 : Tensor UInt16 outD := fun ch r col => neRelu (tx ch r col)
        let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
        let t3 : Tensor UInt16 outD := fun ch r col =>
          evalDagUnaryOp (.peChain none none (some f16NegOne)) (tx ch r col)
        let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
        let t4 : Tensor UInt16 outD := fun ch r col => neRelu (t3 ch r col)
        let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
        let t5 : Tensor UInt16 outD := fun ch r col =>
          peF16Binary .mul (t4 ch r col) (ts.bget hBv.2 ch r col)
        let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
        let t6 : Tensor UInt16 outD := fun ch r col =>
          peF16Binary .sub (t2 ch r col) (t5 ch r col)
        let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
        have hS0 : coreFp16Sem.evalOp (.lut .relu) [x] [outTy] = some [y2] := by
          have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut hxSh
          simpa only [NeActOpDesc.eval] using h
        have hS1 : coreFp16Sem.evalOp (.elemUnary .neg) [x] [outTy] = some [y3] :=
          evalCoreUnary_dag_sameShape (uop := .neg) rfl hdt hOut hxSh
        have hS2 : coreFp16Sem.evalOp (.lut .relu) [y3] [outTy] = some [y4] := by
          have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut (mkLogical_shape _ _ hOut t3)
          simpa only [y3, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
        have hS3 : coreFp16Sem.evalOp (.elemBinary .mul) [y4, slope] [outTy] = some [y5] := by
          have hLen4 : max y4.shape.length slope.shape.length = outTy.shape.toList.length := by
            rw [mkLogical_shape]; simpa only [hxSh] using hLen
          have hAl4 : alignToLogical? y4.shape outTy.shape.toList = some outD := by
            rw [mkLogical_shape]; exact alignToLogical_self hOut
          have hProd4 : shapeProd y4.shape = outD.c * (outD.h * outD.w) := by
            rw [mkLogical_shape]; exact shapeProd_of_logicalToDims hOut
          have hCond4 : shapeProd y4.shape = outD.c * (outD.h * outD.w) ∧
              shapeProd slope.shape = ds.c * (ds.h * ds.w) ∧
              outD = bcastDims outD ds := ⟨hProd4, hCond.2.1, hCond.2.2⟩
          have h := evalCoreBinary_pe_bcast (bop := .mul) (peBin := .mul) rfl hdt hLen4 hOut hAl4 hAlS hCond4 hBv
          rw [h]
          dsimp only [y5, t5, ts, peBinOpToMachine]
          apply congrArg Option.some
          apply congrArg (fun v => [v])
          apply congrArg (tensorToTensorValLogical outTy.shape.toList outD hOut)
          funext ch r col
          rw [tensor_bget_self,
            tensorValToTensorAligned_eq_logical hOut (mkLogical_shape _ _ hOut t4) hProd4]
          simp only [tensorValToTensorLogical_tensorToTensorValLogical]
        have hS4 : coreFp16Sem.evalOp (.elemBinary .sub) [y2, y5] [outTy] = some [y6] := by
          have h := evalCoreBinary_pe_sameShape (bop := .sub) (peBin := .sub) rfl hdt hOut
            (mkLogical_shape _ _ hOut t2) (mkLogical_shape _ _ hOut t5)
          simpa only [y2, y5, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
        have hEqGoal : y6 = tensorToTensorValLogical outTy.shape.toList outD hOut
            (fun ch r col =>
              evalWave3PReluScalarFp16
                ((tensorValToTensorAligned outD x hCond.1).bget hBv.1 ch r col)
                ((tensorValToTensorAligned ds slope hCond.2.1).bget hBv.2 ch r col)) := by
          dsimp only [y6, t6, t5, t4, t3, t2, ts, tx]
          congr 1
          funext ch r col
          rw [tensor_bget_self, tensorValToTensorAligned_eq_logical hOut hxSh hCond.1]
          rfl
        simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
        simp only [hInOk, ↓reduceIte]
        simp only [preluCoreTemplates, Array.toList_ofFn, List.size_toArray,
          List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
        rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
        rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 rfl]
        rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
        rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv1]) hS3 rfl]
        rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
        simp [evalNodes, lookupAll, Env.set, hEqGoal]

-- ============================================================================
-- 6. Frozen Spec 5: Cast (FLOAT/FLOAT16 passthrough, BOOL isNonZero, fail-closed)
-- ============================================================================

private theorem evalIsNonZero_graph {target : Target} {x y : TensorVal UInt16}
    {outTy : TensorType} {env : Env UInt16} (hEnv0 : env 0 = some x)
    (hEval : evalFp16UnaryTensorWith evalWave3IsNonZeroScalarFp16 x outTy = some y) :
    evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] isNonZeroCoreTemplates outTy) env =
      some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk := mkWave3_inputShapesMatch_1 hEnv0 hxSh
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (t1 ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  have hS0 : coreFp16Sem.evalOp (.lut (.lut .sign)) [x] [outTy] = some [y1] :=
    evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut hxSh
  have hS1 : coreFp16Sem.evalOp (.elemUnary .abs) [y1] [outTy] = some [y2] := by
    have h := evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical, evalDagUnaryOp] using h
  simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
  simp only [hInOk, ↓reduceIte]
  simp only [isNonZeroCoreTemplates, Array.toList_ofFn, List.size_toArray,
    List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
  simp [evalNodes, lookupAll, Env.set]; rfl

/-- Frozen Spec 5: Soundness of runtime `Cast` (`FLOAT`/`FLOAT16` 0-step passthrough, `BOOL`
    2-step `isNonZero`, and fail-closed rejection of runtime integers and invalid/missing `to`). -/
theorem wave3_cast_sound : Vane.Spec.S_wave3_cast_sound := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · intro opType attrs steps hLow
    unfold lowerVerifiedCastRuntime? at hLow
    cases hIs : isVerifiedCastOp opType with
    | false => simp [hIs] at hLow
    | true =>
      simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind] at hLow
      cases hCls : classifyCastTarget? attrs with
      | error e => rw [hCls] at hLow; cases hLow
      | ok tgt =>
        rw [hCls] at hLow
        cases tgt with
        | float32 | float16 =>
          cases hLow
          refine ⟨rfl, (fun k hk => by cases hk), fun target x y outTy env hEval hEnv0 => ?_⟩
          unfold evalWave3CastRuntimeFp16 at hEval
          simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCls] at hEval
          split at hEval
          · cases hEval
          · split at hEval
            · split at hEval
              · rename_i hshB
                cases hEval
                have hxSh : x.shape = outTy.shape.toList := beq_iff_eq.mp hshB
                have hInOk := mkWave3_inputShapesMatch_1 hEnv0 hxSh
                apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                simp only [evalGraphOutputs, evalGraph, mkWave3CoreGraph]
                simp only [hInOk, ↓reduceIte]
                simp [evalNodes, lookupAll, hEnv0]
              · cases hEval
            · cases hEval
        | bool =>
          cases hLow
          refine ⟨rfl, ?_, fun target x y outTy env hEval hEnv0 => ?_⟩
          · intro idx hidx r hr
            match idx, hidx with
            | 0, _ | 1, _ => simp [isNonZeroCoreTemplates] at hr; omega
          · unfold evalWave3CastRuntimeFp16 at hEval
            simp only [hIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCls] at hEval
            exact evalIsNonZero_graph hEnv0 hEval
        | uint8 | int8 | int16 | int32 | int64 =>
          cases hLow
  · intro code hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rfl

-- ============================================================================
-- 7. Per-Op Named Soundness Witnesses (12 Ops, 1-to-1 with `verifiedOnnxOpsWave3`)
-- ============================================================================

private theorem mkWave3CompareProof {opType : String} {k : CompareOpKind}
    (h : parseCompareOp? opType = some k) : VerifiedOpWave3Proof opType :=
  .compare k h fun steps hLow => wave3_compare_sound opType steps hLow

private theorem mkWave3LogicBinaryProof {opType : String} {k : LogicOpKind}
    (h : parseLogicOp? opType = some k) (hBin : k = .and ∨ k = .or ∨ k = .xor) :
    VerifiedOpWave3Proof opType :=
  .logicBinary k h hBin fun arity steps hLow => by
    have hAr : arity = 2 := by
      unfold lowerVerifiedLogicOp? at hLow
      rw [h] at hLow
      rcases hBin with rfl | rfl | rfl <;> cases hLow <;> rfl
    subst hAr
    obtain ⟨hPos, hScp, _, hBinSound⟩ := wave3_logic_sound.1 opType 2 steps hLow
    exact ⟨rfl, hPos, hScp, hBinSound rfl, fun cSteps hComb => wave3_logic_sound.2 k cSteps hComb⟩

-- Explicit named per-op Wave 3 soundness witnesses (1-to-1 with `verifiedOnnxOpsWave3`,
-- enforced structurally by `lean-guard legacy-ratchet`).
theorem verifiedOpWave3Proof_And            : VerifiedOpWave3Proof "And"            := mkWave3LogicBinaryProof rfl (Or.inl rfl)
theorem verifiedOpWave3Proof_Cast           : VerifiedOpWave3Proof "Cast"           :=
  .cast rfl fun attrs steps hLow =>
    let ⟨_, hScp, hSnd⟩ := wave3_cast_sound.1 "Cast" attrs steps hLow
    ⟨hScp, hSnd⟩
theorem verifiedOpWave3Proof_Equal          : VerifiedOpWave3Proof "Equal"          := mkWave3CompareProof rfl
theorem verifiedOpWave3Proof_Greater        : VerifiedOpWave3Proof "Greater"        := mkWave3CompareProof rfl
theorem verifiedOpWave3Proof_GreaterOrEqual : VerifiedOpWave3Proof "GreaterOrEqual" := mkWave3CompareProof rfl
theorem verifiedOpWave3Proof_Less           : VerifiedOpWave3Proof "Less"           := mkWave3CompareProof rfl
theorem verifiedOpWave3Proof_LessOrEqual    : VerifiedOpWave3Proof "LessOrEqual"    := mkWave3CompareProof rfl
theorem verifiedOpWave3Proof_Not            : VerifiedOpWave3Proof "Not"            :=
  .logicUnary rfl fun arity steps hLow => by
    have hAr : arity = 1 := by
      unfold lowerVerifiedLogicOp? at hLow; cases hLow; rfl
    subst hAr
    obtain ⟨hPos, hScp, hUnSound, _⟩ := wave3_logic_sound.1 "Not" 1 steps hLow
    exact ⟨rfl, hPos, hScp, hUnSound rfl⟩
theorem verifiedOpWave3Proof_Or             : VerifiedOpWave3Proof "Or"             := mkWave3LogicBinaryProof rfl (Or.inr (Or.inl rfl))
theorem verifiedOpWave3Proof_PRelu          : VerifiedOpWave3Proof "PRelu"          :=
  .prelu rfl fun steps hLow => wave3_prelu_sound "PRelu" steps hLow
theorem verifiedOpWave3Proof_Where          : VerifiedOpWave3Proof "Where"          :=
  .whereOp rfl fun steps hLow => wave3_where_sound "Where" steps hLow
theorem verifiedOpWave3Proof_Xor            : VerifiedOpWave3Proof "Xor"            := mkWave3LogicBinaryProof rfl (Or.inr (Or.inr rfl))

-- ============================================================================
-- 8. Frozen Specs 6, 7, 8, 9: Nodup, Disjointness, Completeness, Non-Vacuity
-- ============================================================================

/-- Frozen Spec 6: `verifiedOnnxOpsWave3` has no duplicate entries. -/
theorem verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup := by
  unfold S_verifiedOnnxOpsWave3_nodup
  decide

/-- Frozen Spec 7: `verifiedOnnxOpsWave3` is strictly disjoint from both Wave 1 (`verifiedOnnxOps`)
    and Wave 2 (`verifiedOnnxOpsWave2`). -/
theorem verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint := by
  intro opType hmem
  simp only [verifiedOnnxOpsWave3, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- Frozen Spec 8: Completeness, mutual family disjointness, and per-op soundness across all 12
    Wave 3 operators. -/
theorem verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete := by
  refine ⟨fun opType h => ?_, fun opType hmem => ?_⟩
  · rcases h with hC | hL | hW | hP | hCast
    · unfold parseCompareOp? at hC
      split at hC <;> simp_all [verifiedOnnxOpsWave3]
    · unfold parseLogicOp? at hL
      split at hL <;> simp_all [verifiedOnnxOpsWave3]
    · unfold isVerifiedWhereOp at hW
      have heq : opType = "Where" := beq_iff_eq.mp hW
      subst heq; decide
    · unfold isVerifiedPReluOp at hP
      have heq : opType = "PRelu" := beq_iff_eq.mp hP
      subst heq; decide
    · unfold isVerifiedCastOp at hCast
      have heq : opType = "Cast" := beq_iff_eq.mp hCast
      subst heq; decide
  · simp only [verifiedOnnxOpsWave3, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, verifiedOpWave3Proof_And⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Cast⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Equal⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Greater⟩
    · exact ⟨rfl, verifiedOpWave3Proof_GreaterOrEqual⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Less⟩
    · exact ⟨rfl, verifiedOpWave3Proof_LessOrEqual⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Not⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Or⟩
    · exact ⟨rfl, verifiedOpWave3Proof_PRelu⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Where⟩
    · exact ⟨rfl, verifiedOpWave3Proof_Xor⟩

/-- Frozen Spec 9: Unconditional (zero `GeneralLutOpsReady` / zero `Float` opaque assumption)
    tensor-level non-vacuity across ALL 12 Wave 3 ops on concrete `TensorVal UInt16` inputs. -/
theorem wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Bundle witnessing all 9 frozen specifications in `Vane.Spec.FrozenVerifiedOpWave3`. -/
theorem verifiedOpWave3_frozen_bundle :
    S_wave3_compare_sound ∧
    S_wave3_logic_sound ∧
    S_wave3_where_sound ∧
    S_wave3_prelu_sound ∧
    S_wave3_cast_sound ∧
    S_verifiedOnnxOpsWave3_nodup ∧
    S_verifiedOnnxOpsWave3_disjoint ∧
    S_verifiedOnnxOpsWave3_complete ∧
    S_wave3_nonvacuous :=
  ⟨wave3_compare_sound,
   wave3_logic_sound,
   wave3_where_sound,
   wave3_prelu_sound,
   wave3_cast_sound,
   verifiedOnnxOpsWave3_nodup,
   verifiedOnnxOpsWave3_disjoint,
   verifiedOnnxOpsWave3_complete,
   wave3_nonvacuous⟩

end Vane.Proofs
