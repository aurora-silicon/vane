module

public import Vane.Spec.FrozenVerifiedOpWave3
import Vane.Proofs.CoreToHwx.ConstBinary
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering — Wave 3 (`VerifiedOpWave3`)

Proves all 13 frozen Wave 3 specifications from `Vane/Spec/FrozenVerifiedOpWave3.lean`, typed
directly `: Vane.Spec.S_...`:
1. `wave3_compare_sound : Vane.Spec.S_wave3_compare_sound` (`Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`);
2. `wave3_logic_sound : Vane.Spec.S_wave3_logic_sound` (`Not`, `And`, `Or`, `Xor` + broadcast combine);
3. `wave3_where_sound : Vane.Spec.S_wave3_where_sound` (`Where`);
4. `wave3_prelu_sound : Vane.Spec.S_wave3_prelu_sound` (`PRelu` with unidirectional broadcast);
5. `wave3_cast_sound : Vane.Spec.S_wave3_cast_sound` (`Cast` `FLOAT`/`FLOAT16` passthrough, `BOOL` `isNonZero`, fail-closed runtime integers & invalid/missing `to`);
6. `verifiedOnnxOpsWave3_nodup : Vane.Spec.S_verifiedOnnxOpsWave3_nodup`;
7. `verifiedOnnxOpsWave3_disjoint : Vane.Spec.S_verifiedOnnxOpsWave3_disjoint`;
8. `verifiedOnnxOpsWave3_complete : Vane.Spec.S_verifiedOnnxOpsWave3_complete`;
9. `wave3_nonvacuous : Vane.Spec.S_wave3_nonvacuous` (unconditional concrete tensor-level non-vacuity across all 12 Wave 3 ops, zero `Float` / zero opaque assumptions);
10. `wave3_compare_math : Vane.Spec.S_wave3_compare_math` (independent finite-FP16 mathematical comparison correctness against `f16FiniteCmp`);
11. `wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math` (independent finite-FP16 boolean truth-table correctness for `isNonZero`/`Cast(BOOL)`/`Not`/`And`/`Or`/`Xor`);
12. `wave3_where_math : Vane.Spec.S_wave3_where_math` (independent finite-FP16 selection correctness for `Where`);
13. `wave3_prelu_math : Vane.Spec.S_wave3_prelu_math` (independent finite-FP16 piecewise correctness for `PRelu`).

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
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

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

-- ============================================================================
-- 9. Independent Mathematical Finite-FP16 Correctness (Frozen Specs 10–13)
-- ============================================================================

private theorem u16_toNat_lt_65536 (u : UInt16) : u.toNat < 65536 := u.toBitVec.isLt

private theorem u16_zero_toNat : (0 : UInt16).toNat = 0 := rfl

private theorem round16_mag_zero (n : Bool) (e : Int) :
    F16Exact.round16 ⟨n, 0, e⟩ = 0 := rfl

private theorem sigAt_mag_zero (n : Bool) (e e' : Int) :
    F16Exact.sigAt ⟨n, 0, e⟩ e' = 0 := by
  unfold F16Exact.sigAt; dsimp only; rw [Int.ofNat_zero, Int.zero_mul]; cases n <;> rfl

private theorem cmp_int_lt {a b : Int} (h : a < b) : compare a b = .lt := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .lt
  simp [h]

private theorem cmp_int_eq {a b : Int} (h : a = b) : compare a b = .eq := by
  subst h
  change (if a < a then Ordering.lt else if a = a then Ordering.eq else Ordering.gt) = .eq
  simp

private theorem cmp_int_gt {a b : Int} (h : b < a) : compare a b = .gt := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .gt
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [h1, h2]

private theorem cmp_u16_lt {a b : UInt16} (h : a.toNat < b.toNat) : compare a b = .lt := by
  have hlt : a < b := UInt16.lt_iff_toNat_lt.mpr h
  change compareOfLessAndEq a b = .lt
  unfold compareOfLessAndEq; simp [hlt]

private theorem cmp_u16_eq {a b : UInt16} (h : a = b) : compare a b = .eq := by
  subst h
  have hnl : ¬ a < a := by rw [UInt16.lt_iff_toNat_lt]; omega
  change compareOfLessAndEq a a = .eq
  unfold compareOfLessAndEq; simp [hnl]

private theorem cmp_u16_gt {a b : UInt16} (h : b.toNat < a.toNat) : compare a b = .gt := by
  have hnl : ¬ a < b := by rw [UInt16.lt_iff_toNat_lt]; omega
  have hne : a ≠ b := fun heq => by subst heq; omega
  change compareOfLessAndEq a b = .gt
  unfold compareOfLessAndEq; simp [hnl, hne]

private theorem u16_shr15_toNat (u : UInt16) : (u >>> 15).toNat = u.toNat / 32768 := by
  rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem u16_shr15_eq_one_iff (u : UInt16) :
    (u >>> 15 == 1) = decide (32768 ≤ u.toNat) := by
  have hlt := u16_toNat_lt_65536 u
  have hdiv := u16_shr15_toNat u
  have h1Nat : (1 : UInt16).toNat = 1 := rfl
  by_cases h : 32768 ≤ u.toNat
  · have h1 : (u >>> 15).toNat = 1 := by omega
    have hEq : u >>> 15 = 1 := u16_eq_of_toNat h1
    rw [beq_iff_eq.mpr hEq, decide_eq_true h]
  · have h0 : (u >>> 15).toNat = 0 := by omega
    have hNe : u >>> 15 ≠ 1 := fun heq => by have := congrArg UInt16.toNat heq; omega
    rw [beq_false_of_ne hNe, decide_eq_false h]

private theorem u16_and_8000_bne_iff (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  have h := u16_and_8000_toNat u
  have h0Nat := u16_zero_toNat
  by_cases hs : 32768 ≤ u.toNat
  · have hNotLt : ¬ u.toNat < 32768 := by omega
    simp only [hNotLt, ↓reduceIte] at h
    have hNe : (u &&& 0x8000) ≠ 0 := fun heq => by have := congrArg UInt16.toNat heq; omega
    rw [bne, beq_false_of_ne hNe, decide_eq_true hs]; rfl
  · have hLt : u.toNat < 32768 := by omega
    simp only [hLt, ↓reduceIte] at h
    have hEq : (u &&& 0x8000) = 0 := u16_eq_of_toNat h
    rw [bne, beq_iff_eq.mpr hEq, decide_eq_false hs]; rfl

private theorem f16IsFinite_iff_mod (u : UInt16) :
    f16IsFinite u = true ↔ u.toNat % 32768 < 31744 := by
  unfold f16IsFinite
  rw [bne, u16_and_7c00_eq_iff]
  by_cases h : 31744 ≤ u.toNat % 32768
  · rw [decide_eq_true h]; simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega
  · rw [decide_eq_false h]; simp only [Bool.not_false, true_iff]; omega

private theorem f16IsZero_iff_mod (u : UInt16) :
    f16IsZero u = true ↔ u.toNat % 32768 = 0 := by
  unfold f16IsZero
  rw [beq_iff_eq]
  constructor
  · intro h; have := congrArg UInt16.toNat h; rwa [u16_and_7fff_toNat] at this
  · intro h; apply u16_eq_of_toNat; rw [u16_and_7fff_toNat]; exact h

private theorem f16IsZero_false_iff_mod (u : UInt16) :
    f16IsZero u = false ↔ 0 < u.toNat % 32768 := by
  rw [Bool.eq_false_iff, ne_eq, f16IsZero_iff_mod]; omega

private theorem u16_xor_8000_and_7fff (u : UInt16) :
    (u ^^^ 0x8000) &&& 0x7fff = u &&& 0x7fff := by
  apply u16_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt16.toNat_and, UInt16.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
  by_cases hk : k < 15
  · have h0 : (0x8000 : UInt16).toNat.testBit k = false := by
      rw [show (0x8000 : UInt16).toNat = 2 ^ 15 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    rw [h0, Bool.xor_false]
  · have h0 : (0x7fff : UInt16).toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (0x7fff : UInt16).toNat < 2 ^ 15 by decide)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [h0, Bool.and_false, Bool.and_false]

private theorem u16_xor_8000_mod (u : UInt16) :
    (u ^^^ 0x8000).toNat % 32768 = u.toNat % 32768 := by
  have h1 := u16_and_7fff_toNat (u ^^^ 0x8000)
  have h2 := u16_and_7fff_toNat u
  have h3 := congrArg UInt16.toNat (u16_xor_8000_and_7fff u)
  omega

private theorem negF16CanonicalZero_mod_le {u : UInt16} (hLe : u.toNat % 32768 ≤ 31744) :
    (negF16CanonicalZero u).toNat % 32768 ≤ 31744 := by
  unfold negF16CanonicalZero
  cases ((u &&& 0x7fff) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, u16_xor_8000_mod]; exact hLe
  · simp [f16PosZero]

private theorem f16CanonZero_negF16CanonicalZero (u : UInt16) :
    f16CanonZero (negF16CanonicalZero u) = negF16CanonicalZero u := by
  unfold f16CanonZero f16IsZero negF16CanonicalZero
  cases hz : ((u &&& 0x7fff) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, u16_xor_8000_and_7fff, hz]
  · simp [f16PosZero]

private theorem u16_sign_add_xor (n : Bool) {body : Nat} (h1 : 1 ≤ body) (h2 : body ≤ 31744) :
    ((if !n then (0x8000 : Nat) else 0) + body).toUInt16 =
      negF16CanonicalZero (((if n then (0x8000 : Nat) else 0) + body).toUInt16) := by
  unfold negF16CanonicalZero
  have h0Nat := u16_zero_toNat
  have hMod : (((if n then (0x8000 : Nat) else 0) + body).toUInt16 &&& 0x7fff).toNat = body := by
    rw [u16_and_7fff_toNat, nat_toUInt16_toNat]
    cases n <;> simp <;> omega
  have hNe0 : (((if n then (0x8000 : Nat) else 0) + body).toUInt16 &&& 0x7fff) ≠ 0 := fun h => by
    have := congrArg UInt16.toNat h; omega
  simp only [beq_false_of_ne hNe0, Bool.false_eq_true, ↓reduceIte]
  apply u16_eq_of_toNat
  rw [UInt16.toNat_xor, nat_toUInt16_toNat, nat_toUInt16_toNat,
    show (0x8000 : UInt16).toNat = 2 ^ 15 from rfl]
  have hlt1 : (if !n then (0x8000 : Nat) else 0) + body < 65536 := by cases n <;> simp <;> omega
  have hlt2 : (if n then (0x8000 : Nat) else 0) + body < 65536 := by cases n <;> simp <;> omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have hAddBit : ∀ (b : Bool), ((if b then (0x8000 : Nat) else 0) + body).testBit k =
      if k < 15 then body.testBit k else if k = 15 then b else false := by
    intro b
    have hblt : body < 2 ^ 15 := by omega
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hk : k < 15
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hltPow : body < 2 ^ k := Nat.lt_of_lt_of_le hblt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        rw [Nat.testBit_lt_two_pow hltPow]; split <;> rfl
    | true =>
      simp only [↓reduceIte]
      have hEq : (0x8000 : Nat) + body = body + 2 ^ 15 * 1 := by omega
      rw [hEq, nat_testBit_add_two_pow_mul hblt]
      by_cases hk : k < 15
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        by_cases hk15 : k = 15
        · subst hk15; rfl
        · have hge : k - 15 ≥ 1 := by omega
          simp only [hk15, ↓reduceIte]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by omega)
            (Nat.pow_le_pow_right Nat.zero_lt_two hge))
  rw [hAddBit (!n), hAddBit n]
  by_cases hk : k < 15
  · have hne : 15 ≠ k := by omega
    simp [hk, hne]
  · by_cases hk15 : k = 15
    · subst hk15; cases n <;> simp
    · have hne : 15 ≠ k := by omega
      simp [hk, hk15, hne]

private theorem round16_neg (n : Bool) (m : Nat) (e : Int) :
    F16Exact.round16 ⟨!n, m, e⟩ = negF16CanonicalZero (F16Exact.round16 ⟨n, m, e⟩) := by
  unfold F16Exact.round16
  by_cases hm : m = 0
  · simp [hm, negF16CanonicalZero, f16PosZero]
  · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
    rcases scaleRna_norm_bounds hm with ⟨hnLo, hnHi⟩
    let l := Nat.log2 m
    let n1 := scaleRna m (10 - (l : Int))
    let ne_pair := if n1 == 2048 then (1024, (l : Int) + e + 1) else (n1, (l : Int) + e)
    have hNRange : 1024 ≤ ne_pair.1 ∧ ne_pair.1 < 2048 := by
      dsimp only [ne_pair]
      by_cases h2 : n1 = 2048
      · simp [h2]
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hnLo, Nat.lt_of_le_of_ne hnHi h2⟩
    change (if ne_pair.2 ≥ 16 then ((if !n then 0x8000 else 0) + 0x7c00).toUInt16
      else if ne_pair.2 ≥ -14 then ((if !n then 0x8000 else 0) + (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024)).toUInt16
      else
        let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
        if n2 == 0 then 0 else ((if !n then 0x8000 else 0) + n2).toUInt16) =
      negF16CanonicalZero
      (if ne_pair.2 ≥ 16 then ((if n then 0x8000 else 0) + 0x7c00).toUInt16
      else if ne_pair.2 ≥ -14 then ((if n then 0x8000 else 0) + (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024)).toUInt16
      else
        let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
        if n2 == 0 then 0 else ((if n then 0x8000 else 0) + n2).toUInt16)
    by_cases h16 : ne_pair.2 ≥ 16
    · simp only [h16, ↓reduceIte]; exact u16_sign_add_xor n (by omega) (by omega)
    · simp only [h16, ↓reduceIte]
      by_cases h14 : ne_pair.2 ≥ -14
      · simp only [h14, ↓reduceIte]
        have he1 : 1 ≤ (ne_pair.2 + 15).toNat ∧ (ne_pair.2 + 15).toNat ≤ 30 := by omega
        have hBodyLo : 1 ≤ (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024) := by omega
        have hBodyHi : (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024) ≤ 31744 := by omega
        simpa only [Nat.add_assoc] using u16_sign_add_xor n hBodyLo hBodyHi
      · simp only [h14, ↓reduceIte]
        let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
        by_cases hn2 : n2 = 0
        · simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = true from beq_iff_eq.mpr hn2, ↓reduceIte]; rfl
        · simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = false from beq_false_of_ne hn2, Bool.false_eq_true, ↓reduceIte]
          have hn2Hi : n2 ≤ 1024 := by
            dsimp only [n2]; unfold scaleRna
            have hNeg : ¬ (ne_pair.2 + 14 ≥ 0) := by omega
            simp only [hNeg, ↓reduceIte]
            let k := (-(ne_pair.2 + 14)).toNat
            have hk1 : 1 ≤ k := by omega
            have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv => lhs; rw [← Nat.sub_add_cancel hk1, Nat.pow_succ, Nat.mul_comm]
            have hHalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
              rw [h2k, Nat.mul_div_right _ Nat.zero_lt_two]
            have hNum : ne_pair.1 + 2 ^ k / 2 < 1025 * 2 ^ k := by
              rw [hHalf]; have hPowGe1 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
              have h2kEq : 2 ^ k = 2 * 2 ^ (k - 1) := h2k
              omega
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hNum)
          exact u16_sign_add_xor n (by omega) (by omega)

private theorem round16_form (n : Bool) (m : Nat) (e : Int) :
    F16Exact.round16 ⟨n, m, e⟩ = 0 ∨
    ∃ body : Nat, 1 ≤ body ∧ body ≤ 31744 ∧
      F16Exact.round16 ⟨n, m, e⟩ = ((if n then (0x8000 : Nat) else 0) + body).toUInt16 := by
  unfold F16Exact.round16
  by_cases hm : m = 0
  · left; simp [hm]
  · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
    rcases scaleRna_norm_bounds hm with ⟨hnLo, hnHi⟩
    let l := Nat.log2 m
    let n1 := scaleRna m (10 - (l : Int))
    let ne_pair := if n1 == 2048 then (1024, (l : Int) + e + 1) else (n1, (l : Int) + e)
    have hNRange : 1024 ≤ ne_pair.1 ∧ ne_pair.1 < 2048 := by
      dsimp only [ne_pair]
      by_cases h2 : n1 = 2048
      · simp [h2]
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hnLo, Nat.lt_of_le_of_ne hnHi h2⟩
    let res : UInt16 :=
      if ne_pair.2 ≥ 16 then ((if n then 0x8000 else 0) + 0x7c00).toUInt16
      else if ne_pair.2 ≥ -14 then ((if n then 0x8000 else 0) + (ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024)).toUInt16
      else
        let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
        if n2 == 0 then 0 else ((if n then 0x8000 else 0) + n2).toUInt16
    change res = 0 ∨ ∃ body, 1 ≤ body ∧ body ≤ 31744 ∧ res = ((if n then (0x8000 : Nat) else 0) + body).toUInt16
    dsimp only [res]
    by_cases h16 : ne_pair.2 ≥ 16
    · right; simp only [h16, ↓reduceIte]; exact ⟨0x7c00, by omega, by omega, rfl⟩
    · simp only [h16, ↓reduceIte]
      by_cases h14 : ne_pair.2 ≥ -14
      · right; simp only [h14, ↓reduceIte]
        have he1 : 1 ≤ (ne_pair.2 + 15).toNat ∧ (ne_pair.2 + 15).toNat ≤ 30 := by omega
        exact ⟨(ne_pair.2 + 15).toNat * 1024 + (ne_pair.1 - 1024), by omega, by omega, by rw [Nat.add_assoc]⟩
      · simp only [h14, ↓reduceIte]
        let n2 := scaleRna ne_pair.1 (ne_pair.2 + 14)
        by_cases hn2 : n2 = 0
        · left; simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = true from beq_iff_eq.mpr hn2, ↓reduceIte]
        · right; simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = false from beq_false_of_ne hn2, Bool.false_eq_true, ↓reduceIte]
          have hn2Hi : n2 ≤ 1024 := by
            dsimp only [n2]; unfold scaleRna
            have hNeg : ¬ (ne_pair.2 + 14 ≥ 0) := by omega
            simp only [hNeg, ↓reduceIte]
            let k := (-(ne_pair.2 + 14)).toNat
            have hk1 : 1 ≤ k := by omega
            have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv => lhs; rw [← Nat.sub_add_cancel hk1, Nat.pow_succ, Nat.mul_comm]
            have hHalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
              rw [h2k, Nat.mul_div_right _ Nat.zero_lt_two]
            have hNum : ne_pair.1 + 2 ^ k / 2 < 1025 * 2 ^ k := by
              rw [hHalf]; have hPowGe1 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
              have h2kEq : 2 ^ k = 2 * 2 ^ (k - 1) := h2k
              omega
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hNum)
          exact ⟨n2, by omega, by omega, rfl⟩

private theorem round16_neg24_form (n : Bool) {m : Nat} (hm : m ≠ 0) :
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
        have hHalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
          rw [h2k, Nat.mul_div_right _ Nat.zero_lt_two]
        have hHi : (ne_pair.1 + 2 ^ k / 2) / 2 ^ k ≤ 1024 := by
          have hNum : ne_pair.1 + 2 ^ k / 2 < 1025 * 2 ^ k := by
            rw [hHalf]; have hPowGe1 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
            have h2kEq : 2 ^ k = 2 * 2 ^ (k - 1) := h2k
            omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hNum)
        exact ⟨hLo, hHi⟩
      have hn2Ne : n2 ≠ 0 := by omega
      simp only [show (scaleRna ne_pair.1 (ne_pair.2 + 14) == 0) = false from beq_false_of_ne hn2Ne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨n2, hn2Range.1, by omega, rfl⟩

private theorem round16_mod_le (v : F16Exact) :
    (F16Exact.round16 v).toNat % 32768 ≤ 31744 ∧ F16Exact.round16 v ≠ 0x8000 := by
  cases v with | mk n m e =>
  rcases round16_form n m e with h0 | ⟨body, h1, h2, hEq⟩
  · rw [h0]; exact ⟨by decide, by decide⟩
  · rw [hEq]
    have hNat : (((if n then (0x8000 : Nat) else 0) + body).toUInt16).toNat =
        (if n then 0x8000 else 0) + body := by
      rw [nat_toUInt16_toNat]; cases n <;> simp <;> omega
    have h8000 : (0x8000 : UInt16).toNat = 32768 := rfl
    constructor
    · rw [hNat]; cases n <;> simp <;> omega
    · intro hEq8; have := congrArg UInt16.toNat hEq8; rw [hNat, h8000] at this; cases n <;> simp at this <;> omega

private theorem round16_ofBits_eq (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744) :
    F16Exact.round16 (F16Exact.ofBits u) = f16CanonZero u := by
  have hlt := u16_toNat_lt_65536 u
  have hExp := u16_expRaw_toNat u
  have hFrac := u16_and_3ff_toNat u
  have hSign := u16_shr15_eq_one_iff u
  let e := (u.toNat % 32768) / 1024
  let f := u.toNat % 1024
  have hDecomp : u.toNat % 32768 = e * 1024 + f := by omega
  have hFull : u.toNat = (if 32768 ≤ u.toNat then 32768 else 0) + e * 1024 + f := by
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs, e, f] <;> omega
  have heLe31 : e ≤ 31 := by omega
  unfold F16Exact.ofBits
  simp only [hExp, hFrac, hSign]
  change F16Exact.round16
    (if e == 0 then ⟨decide (32768 ≤ u.toNat), f, -24⟩
     else ⟨decide (32768 ≤ u.toNat), 1024 + f, (e : Int) - 25⟩) = f16CanonZero u
  by_cases he0 : e = 0
  · simp only [beq_iff_eq.mpr he0, ↓reduceIte]
    by_cases hf0 : f = 0
    · have hz : f16IsZero u = true := (f16IsZero_iff_mod u).mpr (by omega)
      simp [hf0, F16Exact.round16, f16CanonZero, hz, f16PosZero]
    · have hnz : f16IsZero u = false := (f16IsZero_false_iff_mod u).mpr (by omega)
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
      apply u16_eq_of_toNat
      rw [nat_toUInt16_toNat]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega
  · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
    have hnz : f16IsZero u = false := (f16IsZero_false_iff_mod u).mpr (by omega)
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
      apply u16_eq_of_toNat
      rw [nat_toUInt16_toNat]
      have hEToNat : (((10 : Nat) : Int) + ((e : Int) - 25) + 15).toNat = e := by omega
      rw [hEToNat]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega

private theorem f16Exact_ofBits_exp_ge_neg24 (u : UInt16) :
    (-24 : Int) ≤ (F16Exact.ofBits u).exp := by
  unfold F16Exact.ofBits
  dsimp only
  split
  · exact Int.le_refl _
  · next hne =>
    dsimp only
    have hPos : 0 < ((u >>> 10) &&& 0x1f).toNat := by
      have : ((u >>> 10) &&& 0x1f).toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr h)
      omega
    omega

private def f16Mag24 (u : UInt16) : Nat :=
  let e := (u.toNat % 32768) / 1024
  let f := u.toNat % 1024
  if e == 0 then f else (1024 + f) * 2 ^ (e - 1)

private def f16Val24 (u : UInt16) : Int :=
  (F16Exact.ofBits u).sigAt (-24)

private theorem f16Val24_eq (u : UInt16) :
    f16Val24 u = if 32768 ≤ u.toNat then -(f16Mag24 u : Int) else (f16Mag24 u : Int) := by
  unfold f16Val24 F16Exact.ofBits F16Exact.sigAt f16Mag24
  rw [u16_expRaw_toNat, u16_and_3ff_toNat, u16_shr15_eq_one_iff]
  by_cases he : (u.toNat % 32768) / 1024 = 0
  · simp only [beq_iff_eq.mpr he, ↓reduceIte]
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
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

private theorem f16Mag24_eq_zero_iff (u : UInt16) :
    f16Mag24 u = 0 ↔ u.toNat % 32768 = 0 := by
  unfold f16Mag24
  by_cases he : (u.toNat % 32768) / 1024 = 0
  · simp only [beq_iff_eq.mpr he, ↓reduceIte]; omega
  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
    have hPos : 0 < (1024 + u.toNat % 1024) * 2 ^ ((u.toNat % 32768) / 1024 - 1) :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    omega

private theorem f16Mag24_strictMono {a b : UInt16}
    (h : (a &&& 0x7fff).toNat < (b &&& 0x7fff).toNat) :
    f16Mag24 a < f16Mag24 b := by
  rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at h
  unfold f16Mag24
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

private theorem f16FiniteCmp_eq_compare_val24 (a b : UInt16) :
    f16FiniteCmp a b = compare (f16Val24 a) (f16Val24 b) := by
  have hva := f16Val24_eq a
  have hvb := f16Val24_eq b
  unfold f16FiniteCmp
  rw [u16_and_8000_bne_iff a, u16_and_8000_bne_iff b]
  cases hza : f16IsZero a <;> cases hzb : f16IsZero b
  · -- both non-zero
    have hmaPos : 0 < f16Mag24 a := by
      have h := (f16IsZero_false_iff_mod a).mp hza
      have hne := mt (f16Mag24_eq_zero_iff a).mp (by omega)
      omega
    have hmbPos : 0 < f16Mag24 b := by
      have h := (f16IsZero_false_iff_mod b).mp hzb
      have hne := mt (f16Mag24_eq_zero_iff b).mp (by omega)
      omega
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hsa : 32768 ≤ a.toNat <;> by_cases hsb : 32768 ≤ b.toNat
    · -- both negative
      simp only [hsa, hsb, decide_true, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]
      rcases Nat.lt_trichotomy (a &&& 0x7fff).toNat (b &&& 0x7fff).toNat with hlt | heq | hgt
      · have hm := f16Mag24_strictMono hlt
        rw [cmp_u16_gt hlt, cmp_int_gt (by omega)]
      · have hEqU : (b &&& 0x7fff) = (a &&& 0x7fff) := u16_eq_of_toNat heq.symm
        have hModEq : a.toNat % 32768 = b.toNat % 32768 := by
          rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at heq; exact heq
        have hMagEq : f16Mag24 a = f16Mag24 b := by
          unfold f16Mag24
          have h1 : a.toNat % 1024 = b.toNat % 1024 := by omega
          rw [hModEq, h1]
        rw [cmp_u16_eq hEqU, cmp_int_eq (by rw [hMagEq])]
      · have hm := f16Mag24_strictMono hgt
        rw [cmp_u16_lt hgt, cmp_int_lt (by omega)]
    · -- a < 0, b > 0
      simp only [hsa, hsb, decide_true, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]; exact (cmp_int_lt (by omega)).symm
    · -- a > 0, b < 0
      simp only [hsa, hsb, decide_true, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]; exact (cmp_int_gt (by omega)).symm
    · -- both positive
      simp only [hsa, hsb, decide_false, ↓reduceIte] at hva hvb ⊢
      rw [hva, hvb]
      rcases Nat.lt_trichotomy (a &&& 0x7fff).toNat (b &&& 0x7fff).toNat with hlt | heq | hgt
      · have hm := f16Mag24_strictMono hlt
        rw [cmp_u16_lt hlt, cmp_int_lt (by omega)]
      · have hEqU : (a &&& 0x7fff) = (b &&& 0x7fff) := u16_eq_of_toNat heq
        have hModEq : a.toNat % 32768 = b.toNat % 32768 := by
          rw [u16_and_7fff_toNat, u16_and_7fff_toNat] at heq; exact heq
        have hMagEq : f16Mag24 a = f16Mag24 b := by
          unfold f16Mag24
          have h1 : a.toNat % 1024 = b.toNat % 1024 := by omega
          rw [hModEq, h1]
        rw [cmp_u16_eq hEqU, cmp_int_eq (by rw [hMagEq])]
      · have hm := f16Mag24_strictMono hgt
        rw [cmp_u16_gt hgt, cmp_int_gt (by omega)]
  · -- a non-zero, b zero
    have hmaPos : 0 < f16Mag24 a := by
      have h := (f16IsZero_false_iff_mod a).mp hza
      have hne := mt (f16Mag24_eq_zero_iff a).mp (by omega)
      omega
    have hmb0 : f16Mag24 b = 0 := (f16Mag24_eq_zero_iff b).mpr ((f16IsZero_iff_mod b).mp hzb)
    have hvb0 : f16Val24 b = 0 := by rw [hvb, hmb0]; split <;> rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hvb0]
    by_cases hsa : 32768 ≤ a.toNat
    · simp only [hsa, decide_true, ↓reduceIte] at hva ⊢
      rw [hva]; exact (cmp_int_lt (by omega)).symm
    · simp only [hsa, decide_false, Bool.false_eq_true, ↓reduceIte] at hva ⊢
      rw [hva]; exact (cmp_int_gt (by omega)).symm
  · -- a zero, b non-zero
    have hma0 : f16Mag24 a = 0 := (f16Mag24_eq_zero_iff a).mpr ((f16IsZero_iff_mod a).mp hza)
    have hva0 : f16Val24 a = 0 := by rw [hva, hma0]; split <;> rfl
    have hmbPos : 0 < f16Mag24 b := by
      have h := (f16IsZero_false_iff_mod b).mp hzb
      have hne := mt (f16Mag24_eq_zero_iff b).mp (by omega)
      omega
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hva0]
    by_cases hsb : 32768 ≤ b.toNat
    · simp only [hsb, decide_true, ↓reduceIte] at hvb ⊢
      rw [hvb]; exact (cmp_int_gt (by omega)).symm
    · simp only [hsb, decide_false, Bool.false_eq_true, ↓reduceIte] at hvb ⊢
      rw [hvb]; exact (cmp_int_lt (by omega)).symm
  · -- both zero
    have hma0 : f16Mag24 a = 0 := (f16Mag24_eq_zero_iff a).mpr ((f16IsZero_iff_mod a).mp hza)
    have hmb0 : f16Mag24 b = 0 := (f16Mag24_eq_zero_iff b).mpr ((f16IsZero_iff_mod b).mp hzb)
    have hva0 : f16Val24 a = 0 := by rw [hva, hma0]; split <;> rfl
    have hvb0 : f16Val24 b = 0 := by rw [hvb, hmb0]; split <;> rfl
    simp [hva0, hvb0]

private theorem sigAt_shift' (v : F16Exact) {e1 e2 : Int} (hle : e2 ≤ e1) (h1 : e1 ≤ v.exp) :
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

private theorem round16_add_at' (a b : F16Exact) {e : Int} (he : e ≤ min a.exp b.exp) :
    let s := a.sigAt e + b.sigAt e
    F16Exact.round16 (F16Exact.add a b) = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩ := by
  let e1 := min a.exp b.exp; let s1 := a.sigAt e1 + b.sigAt e1
  let s := a.sigAt e + b.sigAt e; let k := (e1 - e).toNat
  have hScale : s = s1 * ((2 ^ k : Nat) : Int) := by
    dsimp only [s, s1, k]
    rw [sigAt_shift' a he (Int.min_le_left ..), sigAt_shift' b he (Int.min_le_right ..), Int.add_mul]
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  have hNeg : decide (s < 0) = decide (s1 < 0) := by
    rw [hScale]; by_cases h : s1 < 0
    · rw [decide_eq_true (Int.mul_neg_of_neg_of_pos h hp), decide_eq_true h]
    · rw [decide_eq_false (Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt hp))), decide_eq_false h]
  have hAbs : s.natAbs = s1.natAbs * 2 ^ k := by rw [hScale, Int.natAbs_mul, Int.natAbs_natCast]
  unfold F16Exact.add
  change F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩ = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩
  rw [← round16_scale2 _ _ _ k, ← hNeg, ← hAbs, Int.toNat_sub_of_le he, Int.sub_sub_self]

private theorem sign_round16_neg24 (n : Bool) (m : Nat) :
    NeActOpDesc.eval .sign (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 ⟨n, m, -24⟩))) =
      if m == 0 then f16PosZero else if n then f16NegOne else f16PosOne := by
  have hMod := round16_mod_le ⟨n, m, -24⟩
  rw [round16_ofBits_eq _ hMod.1]
  by_cases hm : m = 0
  · subst hm; rw [round16_mag_zero]; rfl
  · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨body, h1, h2, hEq⟩ := round16_neg24_form n hm
    rw [hEq]
    let w := ((if n then (0x8000 : Nat) else 0) + body).toUInt16
    have hNat : w.toNat = (if n then 32768 else 0) + body := by
      dsimp only [w]; rw [nat_toUInt16_toNat]; cases n <;> simp <;> omega
    have hnz : f16IsZero w = false := (f16IsZero_false_iff_mod w).mpr (by cases n <;> simp at hNat <;> omega)
    have hCan : f16CanonZero w = w := by simp [f16CanonZero, hnz]
    have hNorm : neNorm w = w :=
      (neNorm_iff_toNat w).mpr (by cases n <;> simp at hNat <;> omega)
    change NeActOpDesc.eval .sign (f16CanonZero w) = _
    rw [hCan]; simp only [NeActOpDesc.eval, hNorm]
    unfold f16Ord
    rw [u16_and_7fff_toNat, u16_and_8000_bne_iff]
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

private theorem sign_peF16Binary_sub_eq_f16FiniteCmp (a b : UInt16) :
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
    Int.le_min.mpr ⟨f16Exact_ofBits_exp_ge_neg24 a, f16Exact_ofBits_exp_ge_neg24 b⟩
  rw [round16_add_at' _ _ hMin]
  dsimp only
  have hNegSig : ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).sigAt (-24) =
      -(F16Exact.ofBits b).sigAt (-24) := by
    unfold F16Exact.sigAt; dsimp only; cases (F16Exact.ofBits b).neg <;> simp
  rw [hNegSig]
  change NeActOpDesc.eval .sign
    (F16Exact.round16 (F16Exact.ofBits
      (F16Exact.round16 ⟨decide (f16Val24 a + -f16Val24 b < 0), (f16Val24 a + -f16Val24 b).natAbs, -24⟩))) = _
  rw [sign_round16_neg24, f16FiniteCmp_eq_compare_val24]
  rcases Int.lt_trichotomy (f16Val24 a) (f16Val24 b) with hlt | heq | hgt
  · have hCmp : compare (f16Val24 a) (f16Val24 b) = .lt := cmp_int_lt hlt
    have hAbsNe : (f16Val24 a + -f16Val24 b).natAbs ≠ 0 := by omega
    have hNeg : f16Val24 a + -f16Val24 b < 0 := by omega
    rw [hCmp, beq_false_of_ne hAbsNe, decide_eq_true hNeg]; rfl
  · rw [heq, cmp_int_eq rfl]
    have h0 : f16Val24 b + -f16Val24 b = 0 := by omega
    rw [h0]; rfl
  · have hCmp : compare (f16Val24 a) (f16Val24 b) = .gt := cmp_int_gt hgt
    have hAbsNe : (f16Val24 a + -f16Val24 b).natAbs ≠ 0 := by omega
    have hNotNeg : ¬ (f16Val24 a + -f16Val24 b < 0) := by omega
    rw [hCmp, beq_false_of_ne hAbsNe, decide_eq_false hNotNeg]; rfl

private theorem f16FiniteCmp_swap (a b : UInt16) :
    f16FiniteCmp b a = (f16FiniteCmp a b).swap := by
  rw [f16FiniteCmp_eq_compare_val24, f16FiniteCmp_eq_compare_val24]
  rcases Int.lt_trichotomy (f16Val24 a) (f16Val24 b) with hlt | heq | hgt
  · rw [cmp_int_lt hlt, cmp_int_gt hlt]; rfl
  · rw [heq, cmp_int_eq rfl]; rfl
  · rw [cmp_int_gt hgt, cmp_int_lt hgt]; rfl

/-- Frozen Spec 10: Independent mathematical finite-FP16 comparison correctness across ALL 5
    comparison ops (`Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`) and ALL
    finite FP16 pairs (including `-0.0`/`+0.0`, subnormals, and opposite-sign overflow deltas). -/
theorem wave3_compare_math : Vane.Spec.S_wave3_compare_math := by
  intro opType k fn hParse hSc a b _ha _hb
  unfold evalWave3CompareScalarFp16? at hSc
  rw [hParse] at hSc
  cases k <;> cases hSc <;> unfold evalWave3CompareMathSpec
  · -- equal
    dsimp only [evalWave3IsNonZeroScalarFp16]
    rw [sign_peF16Binary_sub_eq_f16FiniteCmp]
    cases f16FiniteCmp a b <;> rfl
  · -- greater
    dsimp only
    rw [sign_peF16Binary_sub_eq_f16FiniteCmp]
    cases f16FiniteCmp a b <;> rfl
  · -- greaterOrEqual
    dsimp only
    rw [sign_peF16Binary_sub_eq_f16FiniteCmp, f16FiniteCmp_swap]
    cases f16FiniteCmp a b <;> rfl
  · -- less
    dsimp only
    rw [sign_peF16Binary_sub_eq_f16FiniteCmp, f16FiniteCmp_swap]
    cases f16FiniteCmp a b <;> rfl
  · -- lessOrEqual
    dsimp only
    rw [sign_peF16Binary_sub_eq_f16FiniteCmp]
    cases f16FiniteCmp a b <;> rfl

private theorem evalWave3IsNonZero_finite (a : UInt16) (ha : f16IsFinite a = true) :
    evalWave3IsNonZeroScalarFp16 a = if !f16IsZero a then f16PosOne else f16PosZero := by
  unfold evalWave3IsNonZeroScalarFp16
  cases hz : f16IsZero a with
  | true =>
    have h0 : (a &&& 0x7fff) = 0 := beq_iff_eq.mp hz
    rcases u16_and_7fff_eq_zero h0 with rfl | rfl <;> rfl
  | false =>
    have hModPos := (f16IsZero_false_iff_mod a).mp hz
    have hFinLt := (f16IsFinite_iff_mod a).mp ha
    have hNeNeg0 : a ≠ 0x8000 := fun h => by subst h; simp at hModPos
    have hFinNe : (a &&& 0x7c00) ≠ 0x7c00 := fun h => by
      have hiff := u16_and_7c00_eq_iff a
      rw [beq_iff_eq.mpr h] at hiff
      have := of_decide_eq_true hiff.symm
      omega
    have hNorm : neNorm a = a := neNorm_of_fin_ne_negZero hFinNe hNeNeg0
    simp only [NeActOpDesc.eval, hNorm]
    unfold f16Ord
    rw [u16_and_7fff_toNat, u16_and_8000_bne_iff]
    by_cases hs : 32768 ≤ a.toNat
    · simp only [hs, decide_true, ↓reduceIte]
      have hNeg : -((a.toNat % 32768 : Nat) : Int) < 0 := by omega
      simp only [hNeg, ↓reduceIte]; rfl
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hPos : (0 : Int) < ((a.toNat % 32768 : Nat) : Int) := by omega
      have hNotNeg : ¬ (((a.toNat % 32768 : Nat) : Int) < 0) := by omega
      simp only [hNotNeg, hPos, ↓reduceIte]; rfl

/-- Frozen Spec 11: Independent mathematical finite-FP16 boolean correctness for `isNonZero` /
    `Cast(BOOL)`, `Not`, `And`, `Or`, and `Xor`. -/
theorem wave3_logic_cast_math : Vane.Spec.S_wave3_logic_cast_math := by
  refine ⟨evalWave3IsNonZero_finite, ?_, ?_⟩
  · intro fn hSc a ha
    unfold evalWave3LogicUnaryScalarFp16? at hSc
    cases hSc
    dsimp only
    rw [evalWave3IsNonZero_finite a ha]
    cases f16IsZero a <;> rfl
  · intro opType k fn hParse hSc a b ha hb
    unfold evalWave3LogicBinaryScalarFp16? at hSc
    rw [hParse] at hSc
    cases k
    · cases hSc
    · cases hSc; dsimp only
      rw [evalWave3IsNonZero_finite a ha, evalWave3IsNonZero_finite b hb]
      cases f16IsZero a <;> cases f16IsZero b <;> rfl
    · cases hSc; dsimp only
      rw [evalWave3IsNonZero_finite a ha, evalWave3IsNonZero_finite b hb]
      cases f16IsZero a <;> cases f16IsZero b <;> rfl
    · cases hSc; dsimp only
      rw [evalWave3IsNonZero_finite a ha, evalWave3IsNonZero_finite b hb]
      cases f16IsZero a <;> cases f16IsZero b <;> rfl

private theorem peF16Binary_mul_zero_left (u : UInt16) :
    peF16Binary .mul f16PosZero u = f16PosZero := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    ⟨false != (F16Exact.ofBits u).neg, 0 * (F16Exact.ofBits u).mag, -24 + (F16Exact.ofBits u).exp⟩)) = 0
  rw [Nat.zero_mul, round16_mag_zero]; rfl

private theorem f16CanonZero_mod_le {u : UInt16} (hLe : u.toNat % 32768 ≤ 31744) :
    (f16CanonZero u).toNat % 32768 ≤ 31744 := by
  unfold f16CanonZero
  split
  · simp [f16PosZero]
  · exact hLe

private theorem f16CanonZero_idem (u : UInt16) :
    f16CanonZero (f16CanonZero u) = f16CanonZero u := by
  unfold f16CanonZero
  cases hz : f16IsZero u
  · simp only [Bool.false_eq_true, ↓reduceIte, hz]
  · simp only [↓reduceIte]; rfl

private theorem peF16Binary_mul_one_left (u : UInt16) (hu : f16IsFinite u = true) :
    peF16Binary .mul f16PosOne u = f16CanonZero u := by
  have hLe : u.toNat % 32768 ≤ 31744 := Nat.le_of_lt ((f16IsFinite_iff_mod u).mp hu)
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
  rw [hMul, round16_ofBits_eq u hLe, round16_ofBits_eq _ (f16CanonZero_mod_le hLe), f16CanonZero_idem]

private theorem round16_of_sigAt_neg24 (v : F16Exact) (hvExp : (-24 : Int) ≤ v.exp) :
    F16Exact.round16 ⟨decide (v.sigAt (-24) < 0), (v.sigAt (-24)).natAbs, -24⟩ =
      F16Exact.round16 v := by
  cases v with | mk vn vm ve =>
  dsimp only at hvExp
  by_cases hm : vm = 0
  · subst hm; rw [sigAt_mag_zero vn ve (-24), round16_mag_zero]; rfl
  · let k := (ve - (-24 : Int)).toNat
    have hExpEq : (-24 : Int) = ve - (k : Int) := by omega
    have hAbs : (F16Exact.sigAt ⟨vn, vm, ve⟩ (-24)).natAbs = vm * 2 ^ k := by
      unfold F16Exact.sigAt; dsimp only [k]
      cases vn <;> simp [Int.natAbs_mul]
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

private theorem peF16Binary_add_zero_right (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744) :
    peF16Binary .add u f16PosZero = f16CanonZero u := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits
    (F16Exact.round16 (F16Exact.add (F16Exact.ofBits u) ⟨false, 0, -24⟩))) = _
  have hMin : (-24 : Int) ≤ min (F16Exact.ofBits u).exp (-24) :=
    Int.le_min.mpr ⟨f16Exact_ofBits_exp_ge_neg24 u, Int.le_refl _⟩
  rw [round16_add_at' _ _ hMin]
  rw [sigAt_mag_zero false (-24) (-24), Int.add_zero,
    round16_of_sigAt_neg24 _ (f16Exact_ofBits_exp_ge_neg24 u),
    round16_ofBits_eq u hLe, round16_ofBits_eq _ (f16CanonZero_mod_le hLe), f16CanonZero_idem]

/-- Frozen Spec 12: Independent mathematical finite-FP16 selection correctness for `Where(c, x, y)`. -/
theorem wave3_where_math : Vane.Spec.S_wave3_where_math := by
  intro c x y hc hx hy
  unfold evalWave3WhereScalarFp16
  rw [evalWave3IsNonZero_finite c hc]
  have hxLe := f16CanonZero_mod_le (Nat.le_of_lt ((f16IsFinite_iff_mod x).mp hx))
  have hyLe := f16CanonZero_mod_le (Nat.le_of_lt ((f16IsFinite_iff_mod y).mp hy))
  cases hzc : f16IsZero c with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [show evalWave3OneMinusScalarFp16 f16PosOne = f16PosZero from rfl,
      peF16Binary_mul_one_left x hx, peF16Binary_mul_zero_left y,
      peF16Binary_add_zero_right _ hxLe, f16CanonZero_idem]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show evalWave3OneMinusScalarFp16 f16PosZero = f16PosOne from rfl,
      peF16Binary_mul_zero_left x, peF16Binary_mul_one_left y hy,
      peF16Binary_add_comm, peF16Binary_add_zero_right _ hyLe, f16CanonZero_idem]

private theorem peF16Binary_sub_zero_right (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744) :
    peF16Binary .sub u f16PosZero = f16CanonZero u := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits
    (F16Exact.round16 (F16Exact.add (F16Exact.ofBits u) ⟨true, 0, -24⟩))) = _
  have hMin : (-24 : Int) ≤ min (F16Exact.ofBits u).exp (-24) :=
    Int.le_min.mpr ⟨f16Exact_ofBits_exp_ge_neg24 u, Int.le_refl _⟩
  rw [round16_add_at' _ _ hMin]
  rw [sigAt_mag_zero true (-24) (-24), Int.add_zero,
    round16_of_sigAt_neg24 _ (f16Exact_ofBits_exp_ge_neg24 u),
    round16_ofBits_eq u hLe, round16_ofBits_eq _ (f16CanonZero_mod_le hLe), f16CanonZero_idem]

private theorem peF16Binary_sub_zero_left (u : UInt16) (hLe : u.toNat % 32768 ≤ 31744) :
    peF16Binary .sub f16PosZero u = negF16CanonicalZero u := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits
    (F16Exact.round16 (F16Exact.add ⟨false, 0, -24⟩ { F16Exact.ofBits u with neg := !(F16Exact.ofBits u).neg }))) = _
  let vu : F16Exact := { F16Exact.ofBits u with neg := !(F16Exact.ofBits u).neg }
  have hMin : (-24 : Int) ≤ min (-24) vu.exp :=
    Int.le_min.mpr ⟨Int.le_refl _, f16Exact_ofBits_exp_ge_neg24 u⟩
  rw [round16_add_at' ⟨false, 0, -24⟩ vu hMin]
  rw [sigAt_mag_zero false (-24) (-24), Int.zero_add,
    round16_of_sigAt_neg24 vu (f16Exact_ofBits_exp_ge_neg24 u)]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 ⟨!(F16Exact.ofBits u).neg, (F16Exact.ofBits u).mag, (F16Exact.ofBits u).exp⟩)) = _
  rw [round16_neg, round16_ofBits_eq u hLe]
  have hNegCan : negF16CanonicalZero (f16CanonZero u) = negF16CanonicalZero u := by
    unfold f16CanonZero negF16CanonicalZero f16IsZero
    cases hz : ((u &&& 0x7fff) == 0) <;> simp [hz, f16PosZero]
  rw [hNegCan, round16_ofBits_eq _ (negF16CanonicalZero_mod_le hLe), f16CanonZero_negF16CanonicalZero]

private theorem peF16Binary_mul_negOne_right (x : UInt16) (hx : f16IsFinite x = true) :
    peF16Binary .mul x f16NegOne = negF16CanonicalZero x := by
  have hLe : x.toNat % 32768 ≤ 31744 := Nat.le_of_lt ((f16IsFinite_iff_mod x).mp hx)
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
    ⟨(F16Exact.ofBits x).neg != true, (F16Exact.ofBits x).mag * 1024, (F16Exact.ofBits x).exp + (-10 : Int)⟩)) = _
  have hStep : F16Exact.round16
      ⟨(F16Exact.ofBits x).neg != true, (F16Exact.ofBits x).mag * 1024, (F16Exact.ofBits x).exp + (-10 : Int)⟩ =
      negF16CanonicalZero (f16CanonZero x) := by
    have hNeg : ((F16Exact.ofBits x).neg != true) = !(F16Exact.ofBits x).neg := by
      cases (F16Exact.ofBits x).neg <;> rfl
    have hExp : (F16Exact.ofBits x).exp + (-10 : Int) = (F16Exact.ofBits x).exp - ((10 : Nat) : Int) := by omega
    rw [hNeg, hExp, show (1024 : Nat) = 2 ^ 10 from rfl, round16_scale2, round16_neg, round16_ofBits_eq x hLe]
  rw [hStep]
  have hNegCan : negF16CanonicalZero (f16CanonZero x) = negF16CanonicalZero x := by
    unfold f16CanonZero negF16CanonicalZero f16IsZero
    cases hz : ((x &&& 0x7fff) == 0) <;> simp [hz, f16PosZero]
  rw [hNegCan, round16_ofBits_eq _ (negF16CanonicalZero_mod_le hLe), f16CanonZero_negF16CanonicalZero]

private theorem u16_xor_8000_sign (x : UInt16) :
    decide (32768 ≤ (x ^^^ 0x8000).toNat) = !decide (32768 ≤ x.toNat) := by
  have ht : (x ^^^ 0x8000).toNat.testBit 15 = !(x.toNat.testBit 15) := by
    rw [UInt16.toNat_xor, Nat.testBit_xor, show (0x8000 : UInt16).toNat = 2 ^ 15 from rfl,
      Nat.testBit_two_pow]; simp
  have htb : ∀ u : UInt16, u.toNat.testBit 15 = decide (32768 ≤ u.toNat) := fun u => by
    have hu := u16_toNat_lt_65536 u
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 15 : Nat) = 32768 from rfl]
    by_cases hs : 32768 ≤ u.toNat
    · have h1 : u.toNat / 32768 = 1 := by omega
      rw [h1, decide_eq_true hs]; rfl
    · have h0 : u.toNat / 32768 = 0 := by omega
      rw [h0, decide_eq_false hs]; rfl
  rwa [htb, htb] at ht

private theorem ofBits_xor_sign (x : UInt16) :
    F16Exact.ofBits (x ^^^ 0x8000) = { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg } := by
  have hMod := u16_xor_8000_mod x
  have h1024 : (x ^^^ 0x8000).toNat % 1024 = x.toNat % 1024 := by omega
  unfold F16Exact.ofBits
  rw [u16_expRaw_toNat, u16_expRaw_toNat, u16_and_3ff_toNat, u16_and_3ff_toNat,
    u16_shr15_eq_one_iff, u16_shr15_eq_one_iff, hMod, h1024, u16_xor_8000_sign]
  dsimp only
  split <;> rfl

/-- Frozen Spec 13: Independent mathematical finite-FP16 piecewise correctness for `PRelu(x, s)`. -/
theorem wave3_prelu_math : Vane.Spec.S_wave3_prelu_math := by
  intro x s hx _hs
  unfold evalWave3PReluScalarFp16
  dsimp only
  rw [peF16Chain_scalarMul_eq (scBits := f16NegOne) rfl rfl x,
    peF16Binary_mul_negOne_right x hx]
  have hxFinLt := (f16IsFinite_iff_mod x).mp hx
  have hxLe : x.toNat % 32768 ≤ 31744 := Nat.le_of_lt hxFinLt
  cases hz : f16IsZero x with
  | true =>
    have h0 : (x &&& 0x7fff) = 0 := beq_iff_eq.mp hz
    have hCmp : f16FiniteCmp x f16PosZero = .eq := by
      unfold f16FiniteCmp; rw [hz]; rfl
    rw [hCmp]
    rcases u16_and_7fff_eq_zero h0 with rfl | rfl
    · have h1 : neRelu 0x0000 = f16PosZero := rfl
      have h2 : neRelu (negF16CanonicalZero 0x0000) = f16PosZero := rfl
      rw [h1, h2, peF16Binary_mul_zero_left s]; rfl
    · have h1 : neRelu 0x8000 = f16PosZero := rfl
      have h2 : neRelu (negF16CanonicalZero 0x8000) = f16PosZero := rfl
      rw [h1, h2, peF16Binary_mul_zero_left s]; rfl
  | false =>
    have hModPos := (f16IsZero_false_iff_mod x).mp hz
    have hNeNeg0 : x ≠ 0x8000 := fun h => by subst h; simp at hModPos
    have hFinNe : (x &&& 0x7c00) ≠ 0x7c00 := fun h => by
      have hiff := u16_and_7c00_eq_iff x; rw [beq_iff_eq.mpr h] at hiff
      have := of_decide_eq_true hiff.symm; omega
    have hNormX : neNorm x = x := neNorm_of_fin_ne_negZero hFinNe hNeNeg0
    have hNegEq : negF16CanonicalZero x = x ^^^ 0x8000 := by
      unfold negF16CanonicalZero
      have hne : ((x &&& 0x7fff) == 0) = false := hz
      simp [hne]
    rw [hNegEq]
    have hXorMod := u16_xor_8000_mod x
    have hNormNeg : neNorm (x ^^^ 0x8000) = x ^^^ 0x8000 :=
      (neNorm_iff_toNat _).mpr ⟨fun h => by omega, by omega⟩
    have hSignFlip : (((x ^^^ 0x8000) &&& 0x8000) != 0) = !((x &&& 0x8000) != 0) := by
      rw [u16_and_8000_bne_iff, u16_and_8000_bne_iff, u16_xor_8000_sign]
    by_cases hsx : 32768 ≤ x.toNat
    · -- x < 0
      have hSignX : ((x &&& 0x8000) != 0) = true := by rw [u16_and_8000_bne_iff, decide_eq_true hsx]
      have hSignNeg : (((x ^^^ 0x8000) &&& 0x8000) != 0) = false := by rw [hSignFlip, hSignX]; rfl
      have hCmp : f16FiniteCmp x f16PosZero = .lt := by
        unfold f16FiniteCmp; rw [hz, hSignX]; rfl
      have hReluX : neRelu x = f16PosZero := by simp only [neRelu, hNormX, hSignX]; rfl
      have hReluNeg : neRelu (x ^^^ 0x8000) = x ^^^ 0x8000 := by
        simp only [neRelu, hNormNeg, hSignNeg]; rfl
      rw [hCmp, hReluX, hReluNeg]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hMulMod : (peF16Binary .mul (x ^^^ 0x8000) s).toNat % 32768 ≤ 31744 :=
        (round16_mod_le _).1
      rw [peF16Binary_sub_zero_left _ hMulMod]
      unfold peF16Binary BinaryOp.apply
      change negF16CanonicalZero (F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
        ⟨(F16Exact.ofBits (x ^^^ 0x8000)).neg != (F16Exact.ofBits s).neg,
         (F16Exact.ofBits (x ^^^ 0x8000)).mag * (F16Exact.ofBits s).mag,
         (F16Exact.ofBits (x ^^^ 0x8000)).exp + (F16Exact.ofBits s).exp⟩))) =
        F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
        ⟨(F16Exact.ofBits x).neg != (F16Exact.ofBits s).neg,
         (F16Exact.ofBits x).mag * (F16Exact.ofBits s).mag,
         (F16Exact.ofBits x).exp + (F16Exact.ofBits s).exp⟩))
      rw [ofBits_xor_sign x]; dsimp only
      have hBneNot : ((!(F16Exact.ofBits x).neg) != (F16Exact.ofBits s).neg) =
          !((F16Exact.ofBits x).neg != (F16Exact.ofBits s).neg) := by
        cases (F16Exact.ofBits x).neg <;> cases (F16Exact.ofBits s).neg <;> rfl
      rw [hBneNot, round16_neg]
      have hrMod := round16_mod_le
        ⟨(F16Exact.ofBits x).neg != (F16Exact.ofBits s).neg,
         (F16Exact.ofBits x).mag * (F16Exact.ofBits s).mag,
         (F16Exact.ofBits x).exp + (F16Exact.ofBits s).exp⟩
      generalize F16Exact.round16
        ⟨(F16Exact.ofBits x).neg != (F16Exact.ofBits s).neg,
         (F16Exact.ofBits x).mag * (F16Exact.ofBits s).mag,
         (F16Exact.ofBits x).exp + (F16Exact.ofBits s).exp⟩ = r at hrMod ⊢
      rw [round16_ofBits_eq _ (negF16CanonicalZero_mod_le hrMod.1),
        f16CanonZero_negF16CanonicalZero, round16_ofBits_eq _ hrMod.1]
      unfold f16CanonZero f16IsZero negF16CanonicalZero
      cases hzr : ((r &&& 0x7fff) == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, u16_xor_8000_and_7fff, hzr]
        apply u16_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro k
        simp only [UInt16.toNat_xor, Nat.testBit_xor]
        cases r.toNat.testBit k <;> cases (0x8000 : UInt16).toNat.testBit k <;> rfl
      · simp only [↓reduceIte]; rfl
    · -- x > 0
      have hSignX : ((x &&& 0x8000) != 0) = false := by rw [u16_and_8000_bne_iff, decide_eq_false hsx]
      have hSignNeg : (((x ^^^ 0x8000) &&& 0x8000) != 0) = true := by rw [hSignFlip, hSignX]; rfl
      have hCmp : f16FiniteCmp x f16PosZero = .gt := by
        unfold f16FiniteCmp; rw [hz, hSignX]; rfl
      have hReluX : neRelu x = x := by simp only [neRelu, hNormX, hSignX]; rfl
      have hReluNeg : neRelu (x ^^^ 0x8000) = f16PosZero := by
        simp only [neRelu, hNormNeg, hSignNeg]; rfl
      rw [hCmp, hReluX, hReluNeg, peF16Binary_mul_zero_left s, peF16Binary_sub_zero_right x hxLe]
      rfl

/-- Bundle witnessing all 13 frozen specifications in `Vane.Spec.FrozenVerifiedOpWave3`. -/
theorem verifiedOpWave3_frozen_bundle :
    S_wave3_compare_sound ∧
    S_wave3_logic_sound ∧
    S_wave3_where_sound ∧
    S_wave3_prelu_sound ∧
    S_wave3_cast_sound ∧
    S_verifiedOnnxOpsWave3_nodup ∧
    S_verifiedOnnxOpsWave3_disjoint ∧
    S_verifiedOnnxOpsWave3_complete ∧
    S_wave3_nonvacuous ∧
    S_wave3_compare_math ∧
    S_wave3_logic_cast_math ∧
    S_wave3_where_math ∧
    S_wave3_prelu_math :=
  ⟨wave3_compare_sound,
   wave3_logic_sound,
   wave3_where_sound,
   wave3_prelu_sound,
   wave3_cast_sound,
   verifiedOnnxOpsWave3_nodup,
   verifiedOnnxOpsWave3_disjoint,
   verifiedOnnxOpsWave3_complete,
   wave3_nonvacuous,
   wave3_compare_math,
   wave3_logic_cast_math,
   wave3_where_math,
   wave3_prelu_math⟩

end Vane.Proofs
