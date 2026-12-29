module

public import Vane.Proofs.E2E.SimHelpers.Lowering
import Vane.Proofs.Emit
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.E2E.Surface

public section

/-!
# ONNX → CoreIR Simulation Helpers — `EnvRel` (`Vane.Proofs.E2E.SimHelpers.EnvRel`)

Environment relations `LowerEnvRel`, `AllNonNaN`, and `DeqEnvRel`, plus CoreIR evaluation agreement lemmas for single nodes, LUT, binary, reduce, and slice; second submodule of `Vane.Proofs.E2E.SimHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-- Exact environment relation between ONNX values and `onnxCoreQuantSem` CoreIR values
    (modulo canonical 2D `[M, K] → [1, M, K]` activation lifting), valid on all inputs
    including NaNs. -/
@[expose] def LowerEnvRel (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupLowerMap mp name).isSome = (onnxValEnvLookup envOnnx name).isSome) ∧
  (∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    vid < nextVid ∧
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      (isC = false → (onnxShapeToDims? sh).isSome = true)) ∧
  (∀ v, nextVid ≤ v → envCore v = none)

/-- Whole-environment non-NaN closure on non-const activations
    (used when `InputsNonNaN` holds). -/
@[expose] def AllNonNaN (mp : OnnxLowerMap) (envOnnx : OnnxValEnv) : Prop :=
  ∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    isC = false →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      ∀ idx, isF16NaN (tv.data idx) = false

/-- Exact side-environment relation between lowered `DequantizeLinear` entries (`deqMp`),
    ONNX spec dequantized weight entries (`deqEnv`), and CoreIR dequantized weight tensors
    in `envCore`. -/
@[expose] def DeqEnvRel (nextVid : Nat) (deqMp : OnnxDeqLowerMap)
    (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupDeqLowerMap deqMp name).isSome = (onnxDeqWeightLookup deqEnv name).isSome) ∧
  (∀ name entry, lookupDeqLowerMap deqMp name = some entry →
    entry.vid < nextVid ∧
    onnxDeqWeightLookup deqEnv name =
      some { shape := entry.shape, qSpec := entry.qSpec, qWeights := entry.qWeights } ∧
    ∃ cout cin kh kw wDeq,
      ((entry.shape = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
       (entry.shape = [cout, cin, 1] ∧ kh = 1 ∧ kw = 1) ∨
       (entry.shape = [cout, cin] ∧ kh = 1 ∧ kw = 1)) ∧
      0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧
      entry.qWeights.Valid cout cin (kh * kw) ∧
      deqEntryToCoreTensorVal cout cin kh kw
        { shape := entry.shape, qSpec := entry.qSpec, qWeights := entry.qWeights } = some wDeq ∧
      envCore entry.vid = some wDeq ∧
      unliftFp16Tensor? wDeq = none)

theorem DeqEnvRel.mono {nextVid nextVid' : Nat} {deqMp : OnnxDeqLowerMap}
    {deqEnv : OnnxDeqWeightMap} {envCore envCore' : Env CoreQuantScalar}
    (hRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hLe : nextVid ≤ nextVid')
    (hPres : ∀ v, v < nextVid → envCore' v = envCore v) :
    DeqEnvRel nextVid' deqMp deqEnv envCore' := by
  refine ⟨hRel.1, fun name entry hLu => ?_⟩
  obtain ⟨hLt, hOnnx, cout, cin, kh, kw, wDeq, hSh, hco, hci, hkh, hkw, hVal, hDeq, hCore, hUnlift⟩ :=
    hRel.2 name entry hLu
  exact ⟨Nat.lt_of_lt_of_le hLt hLe, hOnnx, cout, cin, kh, kw, wDeq, hSh, hco, hci, hkh, hkw,
    hVal, hDeq, (hPres entry.vid hLt).trans hCore, hUnlift⟩

theorem evalNodes_append {Op Val : Type} (sem : OpSemantics Op Val)
    (env : Env Val) (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) = (evalNodes sem env ns1).bind (fun env' => evalNodes sem env' ns2) := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases h : evalNode sem env nd with
    | none => rfl
    | some env1 => exact ih env1

theorem evalNode_onnx_eq_core_of_ne_lut
    (env : Env CoreQuantScalar) (nd : IRNode CoreOp)
    (hNeLut : ∀ a, nd.op ≠ .lut a) :
    evalNode coreFp16QuantSem env nd = evalNode onnxCoreQuantSem env nd := by
  unfold evalNode
  cases lookupAll env nd.inputs.toList with
  | none => rfl
  | some inVals =>
    dsimp only
    rw [onnxCoreQuantSem_evalOp_ne_lut nd.op inVals _ hNeLut]

theorem evalNodes_onnx_eq_core_of_no_lut
    (env : Env CoreQuantScalar) (ns : List (IRNode CoreOp))
    (hNoLut : ∀ nd ∈ ns, ∀ a, nd.op ≠ .lut a) :
    evalNodes coreFp16QuantSem env ns = evalNodes onnxCoreQuantSem env ns := by
  induction ns generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    unfold evalNodes
    rw [evalNode_onnx_eq_core_of_ne_lut env nd (hNoLut nd List.mem_cons_self)]
    cases evalNode onnxCoreQuantSem env nd with
    | none => rfl
    | some env1 => exact ih env1 (fun x hx => hNoLut x (List.mem_cons_of_mem _ hx))

theorem unliftFp16Tensor_liftFp16Tensor (tv : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor tv) = some tv := by
  unfold unliftFp16Tensor? liftFp16Tensor
  have hAll : isAllFp16Tensor { shape := tv.shape, data := fun i => CoreQuantScalar.fp16 (tv.data i) } = true := by
    unfold isAllFp16Tensor
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    simp [hi]
  rw [hAll]; simp

theorem evalSingleOutputNode_sem
    (sem : OpSemantics CoreOp CoreQuantScalar)
    (envCore : Env CoreQuantScalar) (nd : IRNode CoreOp)
    (inVals : List (TensorVal CoreQuantScalar))
    (outVid : ValueId) (outTy : TensorType) (y : TensorVal UInt16)
    (hOut : nd.outputs = #[(outVid, outTy)])
    (hIns : lookupAll envCore nd.inputs.toList = some inVals)
    (hEval : sem.evalOp nd.op inVals [outTy] = some [liftFp16Tensor y])
    (hYSh : y.shape = outTy.shape.toList) :
    evalNode sem envCore nd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  unfold evalNode
  rw [hOut, hIns]
  dsimp only
  simp only [List.map_cons, List.map_nil, hEval]
  have hSm : shapesMatch [(outVid, outTy)] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == outTy.shape.toList) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  simp [hSm, bindOutputs]

theorem evalCoreLutVal_any
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (hAct : extractNeActOp? actSpec = some actOp)
    (sh : List Nat) (d : TensorDims) (hsh : logicalToDims? sh = some d)
    (tv : TensorVal UInt16) (hTvSh : tv.shape = sh) :
    let yCore : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => actOp.eval (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    coreFp16EvalCompute (.lut actSpec) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yCore] := by
  intro yCore
  dsimp only [coreFp16EvalCompute]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  rw [hFp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD hAct' hOut
    have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hAct)
    have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
    subst hActEq; subst hD
    simp only [hTvSh, ↓reduceDIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra actOp d hAct hsh)

theorem evalCoreLutVal_onnx
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (hAct : extractNeActOp? actSpec = some actOp)
    (sh : List Nat) (d : TensorDims) (hsh : logicalToDims? sh = some d)
    (tv : TensorVal UInt16) (hTvSh : tv.shape = sh) :
    let yOnnx : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => onnxNeActEval actOp (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    onnxCoreEvalCompute (.lut actSpec) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yOnnx] := by
  intro yOnnx
  dsimp only [onnxCoreEvalCompute]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  rw [hFp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD hAct' hOut
    have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hAct)
    have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
    subst hActEq; subst hD
    simp only [hTvSh, ↓reduceDIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra actOp d hAct hsh)

theorem evalCoreBinaryVal_pe_exists
    (bop : ElemBinaryOp) (hBop : IsSupportedPeBin bop)
    (hDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true)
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
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by
    simp [hRank]
  let peOp : BinaryOp := match bop with | .sub => .sub | .add => .add | _ => .mul
  rcases hBop with rfl | rfl | rfl | rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .sub
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .sub _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .add
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .add _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .mul
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .mul _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · obtain ⟨invAct, hInv⟩ := Option.isSome_iff_exists.mp (hDiv rfl)
    let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .mul
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        (invAct.eval ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col))
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .mul _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]
      simp [coreBinaryToPeBinOp?, hInv]; rfl

theorem evalCoreReduceVal_meanHW_eq
    (x : TensorVal UInt16) (c h w : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hInD : logicalToDims? x.shape = some { c := c, h := h, w := w })
    (hOutD : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 }) :
    evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } =
      some [tensorToTensorValLogical [1, c, 1, 1] { c := c, h := 1, w := 1 } hOutD
        (peReduceEvalTensor { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true
          (peReduceKindOf .mean (1 * h * w) 0)
          (tensorValToTensorLogical { c := c, h := h, w := w } x hInD))] := by
  unfold evalCoreReduceVal
  have hCond : (!true || DType.fp16 != DType.fp16) = false := rfl
  rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hLen : x.shape.length = 4 := by rw [hxSh]; rfl
  have hAx : parseCoreReduceAxesLogical? x.shape.length #[2, 3] = some (false, true, true) := by
    rw [hLen]; decide
  have hArr : (#[1, c, 1, 1] : Array Nat).toList = [1, c, 1, 1] := rfl
  split
  · rename_i inD' outD' rc rh rw' hIn' hOut' hAx'
    have hInEq : inD' = { c := c, h := h, w := w } := Option.some.inj (hIn'.symm.trans hInD)
    have hOutEq : outD' = { c := c, h := 1, w := 1 } := Option.some.inj (hOut'.symm.trans (hArr ▸ hOutD))
    have hAxEq := Option.some.inj (hAx'.symm.trans hAx)
    rcases Prod.mk.inj hAxEq with ⟨rfl, hAx2⟩
    rcases Prod.mk.inj hAx2 with ⟨rfl, rfl⟩
    subst hInEq; subst hOutEq
    have hExp : (expectedReduceLogicalShape? x.shape false true true == some [1, c, 1, 1]) = true := by
      rw [hxSh]; simp [expectedReduceLogicalShape?]
    simp only [hExp, ↓reduceIte]
    unfold evalCoreReduceTensor?
    have hNe : (c != c || 1 != 1 || 1 != 1) = false := by simp
    have hEps : (!Pool.ReduceOp.mean.usesEps ||
        (Float16.f16IsFinite 0 && !((0 : UInt16) &&& 0x8000 != 0 && (0 : UInt16) &&& 0x7fff != 0))) = true := by
      have h0 : Float16.f16IsFinite 0 = true := by decide
      simp [h0]
    simp only [hC.2, hH.2, hW.2, decide_true, Bool.true_and, Bool.true_or, hNe, hEps,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true true hInD (hArr ▸ hOutD) hAx)

theorem evalCoreReduceVal_meanHW_exists
    (x : TensorVal UInt16) (c h w : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535) :
    ∃ y : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [y] ∧
      y.shape = [1, c, 1, 1] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hInD : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutD : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  exact ⟨_, evalCoreReduceVal_meanHW_eq x c h w hxSh hC hH hW hInD hOutD,
    rfl, fun _ => isF16NaN_evalPeReduceCell _ _ _ _ _⟩

theorem foldl_add_shift {α : Type} (f : α → Nat) (ls : List α) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + ls.foldl (fun acc x => acc + f x) 0 := by
  induction ls generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem evalSlice_cSlice_liftFp16
    (x : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hHPos : 0 < h) (hWPos : 0 < w) (hLt : c0 < c1) (hLe : c1 ≤ c) :
    let dc := c1 - c0
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        x.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd x.shape = c * (h * w) := by
            rw [hxSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]; congr 1; omega
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
          omega⟩
    }
    evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor x) =
      some (liftFp16Tensor sVal) := by
  intro dc sVal
  have hCPos : 0 < c := by omega
  have hDcPos : 0 < dc := by omega
  have hTSh : (liftFp16Tensor x).shape = [1, c, h, w] := hxSh
  have hValid : validSliceParams (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = true := by
    rw [hTSh]
    unfold validSliceParams
    simp [List.range_succ, hLt, hLe, hHPos, hWPos]
  have hAllPos : (liftFp16Tensor x).shape.all (· > 0) = true := by
    rw [hTSh]; simp [hCPos, hHPos, hWPos]
  have hOutSh : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = [1, dc, h, w] := by
    rw [hTSh]
    unfold sliceShape sliceAxisDim
    simp [List.range_succ, dc, Nat.not_le.mpr hLt, Nat.not_le.mpr hHPos, Nat.not_le.mpr hWPos]
  have hNIn : shapeProd (liftFp16Tensor x).shape = c * (h * w) := by
    rw [hTSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hNInPos : 0 < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]; exact Nat.mul_pos hCPos (Nat.mul_pos hHPos hWPos)
  unfold evalSlice
  simp only [hValid, hAllPos, Bool.and_self, ↓reduceIte, hNInPos, ↓reduceDIte]
  apply congrArg some
  have hShEq : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] =
      (liftFp16Tensor sVal).shape := hOutSh
  have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
      (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
      (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
      (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
    intro sh1 sh2 d1 d2 hS hD
    subst hS
    congr 1
    funext idx
    exact hD idx.val idx.isLt idx.isLt
  apply hMk _ _ _ _ hShEq
  intro i h1 h2
  have hiLt : i < dc * (h * w) := by
    simpa [liftFp16Tensor, sVal, shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] using h2
  have hLen4 : (liftFp16Tensor x).shape.length = 4 := by rw [hTSh]; rfl
  have hUnf : unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i =
      [0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.div_one]
  have hFIdx :
      flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
      c0 * (h * w) + i := by
    rw [hLen4, hUnf, hTSh]
    have hCoords :
        ((List.range 4).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            ([0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] : List Nat).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
        [0, c0 + i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
      simp [List.range_succ]
    rw [hCoords]
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hDivMod1 : (i / (h * w)) * (h * w) + i % (h * w) = i := by
      have := Nat.div_add_mod i (h * w); rw [Nat.mul_comm] at this; exact this
    have hDivMod2 : ((i % (h * w)) / w) * w + (i % (h * w)) % w = i % (h * w) := by
      have := Nat.div_add_mod (i % (h * w)) w; rw [Nat.mul_comm] at this; exact this
    have hAddM : (c0 + i / (h * w)) * (h * w) = c0 * (h * w) + (i / (h * w)) * (h * w) := Nat.add_mul _ _ _
    omega
  have hFLt : c0 * (h * w) + i < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]
    have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
    omega
  dsimp only
  split
  · rename_i hlt
    have hIdxEq : (⟨flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0), hlt⟩ : Fin (shapeProd (liftFp16Tensor x).shape)) =
        ⟨c0 * (h * w) + i, hFLt⟩ := Fin.ext hFIdx
    rw [hIdxEq]
    rfl
  · rename_i hNlt
    exact absurd (hFIdx ▸ hFLt) hNlt

theorem peReduceEvalTensor_meanHW_cSlice
    (dc c h w c0 : Nat) (kind : PeReduceKind)
    (tC : Tensor UInt16 { c := dc, h := h, w := w })
    (tF : Tensor UInt16 { c := c, h := h, w := w })
    (hData : ∀ (i : Nat) (hiC : i < dc) (hiF : c0 + i < c) (hh : Fin h) (xx : Fin w),
      tC ⟨i, hiC⟩ hh xx = tF ⟨c0 + i, hiF⟩ hh xx)
    (i : Nat) (hiC : i < dc) (hiF : c0 + i < c)
    (rC : Fin 1) (wC : Fin 1) :
    peReduceEvalTensor { c := dc, h := h, w := w } { c := dc, h := 1, w := 1 } false true kind tC ⟨i, hiC⟩ rC wC =
    peReduceEvalTensor { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true kind tF ⟨c0 + i, hiF⟩ rC wC := by
  simp only [peReduceEvalTensor]
  rw [(Emit.peReduceAxes_false_true dc h).1, (Emit.peReduceAxes_false_true dc h).2,
      (Emit.peReduceAxes_false_true c h).1, (Emit.peReduceAxes_false_true c h).2]
  apply congrArg (evalPeReduceCell h 1 w kind)
  funext hh dd xx
  by_cases hHxx : hh < h ∧ xx < w
  · have hC1 : i < dc ∧ hh < h ∧ xx < w := ⟨hiC, hHxx.1, hHxx.2⟩
    have hC2 : c0 + i < c ∧ hh < h ∧ xx < w := ⟨hiF, hHxx.1, hHxx.2⟩
    simp only [hC1, hC2]
    exact hData i hiC hiF ⟨hh, hHxx.1⟩ ⟨xx, hHxx.2⟩
  · have hN1 : ¬(i < dc ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    have hN2 : ¬(c0 + i < c ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    simp only [hN1, hN2, ↓reduceDIte]

theorem evalCoreReduceVal_meanHW_cSlice
    (x sVal yFull : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hLt : c0 < c1) (hLe : c1 ≤ c)
    (hsSh : sVal.shape = [1, c1 - c0, h, w])
    (hsData : ∀ (i : Nat) (hi : i < shapeProd sVal.shape) (hiX : c0 * (h * w) + i < shapeProd x.shape),
      sVal.data ⟨i, hi⟩ = x.data ⟨c0 * (h * w) + i, hiX⟩)
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    ∃ yChunk : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 sVal { shape := #[1, c1 - c0, 1, 1], dtype := .fp16 } = some [yChunk] ∧
      yChunk.shape = [1, c1 - c0, 1, 1] ∧
      ∀ (i : Nat) (hi : i < shapeProd yChunk.shape) (hiF : c0 + i < shapeProd yFull.shape),
        yChunk.data ⟨i, hi⟩ = yFull.data ⟨c0 + i, hiF⟩ := by
  let dc := c1 - c0
  have hDcB : 0 < dc ∧ dc ≤ 65535 := ⟨by omega, by omega⟩
  have hInDFull : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutDFull : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  have hInDChunk : logicalToDims? sVal.shape = some { c := dc, h := h, w := w } := by
    rw [hsSh]; unfold logicalToDims?; dsimp only [dc] at hDcB ⊢; simp [hDcB.1, hH.1, hW.1]
  have hOutDChunk : logicalToDims? [1, dc, 1, 1] = some { c := dc, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hDcB.1]
  let inDF : TensorDims := { c := c, h := h, w := w }
  let outDF : TensorDims := { c := c, h := 1, w := 1 }
  let inDC : TensorDims := { c := dc, h := h, w := w }
  let outDC : TensorDims := { c := dc, h := 1, w := 1 }
  let rKind := peReduceKindOf .mean (1 * h * w) 0
  let tFull : Tensor UInt16 outDF :=
    peReduceEvalTensor inDF outDF false true rKind (tensorValToTensorLogical inDF x hInDFull)
  let tChunk : Tensor UInt16 outDC :=
    peReduceEvalTensor inDC outDC false true rKind (tensorValToTensorLogical inDC sVal hInDChunk)
  let yFullCanon : TensorVal UInt16 := tensorToTensorValLogical [1, c, 1, 1] outDF hOutDFull tFull
  let yChunk : TensorVal UInt16 := tensorToTensorValLogical [1, dc, 1, 1] outDC hOutDChunk tChunk
  have hYFullEq : yFull = yFullCanon := by
    have hE := evalCoreReduceVal_meanHW_eq x c h w hxSh hC hH hW hInDFull hOutDFull
    have hL := Option.some.inj (hEvalFull.symm.trans hE)
    exact (List.cons.inj hL).1
  refine ⟨yChunk, evalCoreReduceVal_meanHW_eq sVal dc h w hsSh hDcB hH hW hInDChunk hOutDChunk, rfl, ?_⟩
  subst hYFullEq
  intro i hi hiF
  have hiLt : i < dc := by
    simpa [yChunk, tensorToTensorValLogical, shapeProd] using hi
  have hiFLt : c0 + i < c := by omega
  have hAtC : yChunk.data ⟨i, hi⟩ = tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, dc, 1, 1] outDC hOutDChunk tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDC i 0 0 = i := by
      simp [flatIdx4D, outDC]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  have hAtF : yFullCanon.data ⟨c0 + i, hiF⟩ = tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, c, 1, 1] outDF hOutDFull tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDF (c0 + i) 0 0 = c0 + i := by
      simp [flatIdx4D, outDF]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  rw [hAtC, hAtF]
  refine peReduceEvalTensor_meanHW_cSlice dc c h w c0 rKind
    (tensorValToTensorLogical inDC sVal hInDChunk)
    (tensorValToTensorLogical inDF x hInDFull) ?_ i hiLt hiFLt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  intro j hjC hjF hh xx
  dsimp only [tensorValToTensorLogical, flatIdx4D, inDC, inDF]
  have hIdxEq : c0 * (h * w) + (j * (h * w) + hh.val * w + xx.val) = (c0 + j) * (h * w) + hh.val * w + xx.val := by
    rw [Nat.add_mul]; omega
  have h1 := hsData (j * (h * w) + hh.val * w + xx.val)
    (flatIdx4D_lt_of_logicalToDims hInDChunk ⟨j, hjC⟩ hh xx)
    (hIdxEq ▸ flatIdx4D_lt_of_logicalToDims hInDFull ⟨c0 + j, hjF⟩ hh xx)
  rw [h1]
  congr 1
  exact Fin.ext hIdxEq

end Vane.Proofs.E2E
