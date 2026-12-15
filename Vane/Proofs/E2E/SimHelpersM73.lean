module

public import Vane.Proofs.E2E.SimHelpersM72
import all Vane.Frontend.Lower
import all Vane.Pe
import all Vane.Pool
import all Vane.Spec.CoreFp16Sem
import Vane.Proofs.BackendDag.Core
import Vane.Proofs.E2E.Surface
import Vane.Proofs.ProofHelpers

public section

/-!
# M7.3 ONNX → CoreIR Multi-Step Macro & Primitive Simulation Helpers (`Vane.Proofs.E2E.SimHelpersM73`)

Provides:
1. `CoreMacroState`: a compositional multi-step macro chaining helper built on
   `evalNodes_append`, `lowerEnvRel_step_mid`, and `lowerOnnxNodes_sim_compose_ext`, allowing
   multi-op CoreIR macros (5-op `Softmax`, 8/9-op `LayerNormalization`, and `ReduceMean` +
   bridged reshape) to compose cleanly without repeating frame/NonNaN boilerplate.
2. Reusable per-primitive step simulation lemmas for `evalOnnxCoreLutTensor`,
   `evalOnnxCoreUnaryTensor`, `evalOnnxCoreReduceTensor`, `evalOnnxCoreBinaryTensor`, and
   `prepareLayerNormParam` (covering 4D `[1, C, H, W]`, 3D `[H, M, K]`, 2D `[1, C]`, and lifted
   2D `[M, K]` with `M ≥ 2`).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Lut
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Multi-Step Macro Chaining Helper (`CoreMacroState`)
-- ============================================================================

/-- Running state for composing a multi-node CoreIR lowering macro emitted from a single ONNX
    node, tracking SSA `nextVid` monotonicity, `onnxCoreQuantSem` evaluation, low/high frame
    preservation, and `coreFp16QuantSem` agreement under `AllNonNaN`. -/
structure CoreMacroState (baseNextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (curNextVid : Nat) (envCur : Env CoreQuantScalar)
    (emitted : List (IRNode CoreOp)) : Prop where
  hLe : baseNextVid ≤ curNextVid
  hOnnx : evalNodes onnxCoreQuantSem envCore emitted = some envCur
  hFrameLow : ∀ v, v < baseNextVid → envCur v = envCore v
  hFrameHigh : ∀ v, curNextVid ≤ v → envCur v = none
  hCoreNN : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCore emitted = some envCur

theorem CoreMacroState.init {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    CoreMacroState nextVid mp envOnnx envCore nextVid envCore [] where
  hLe := Nat.le_refl _
  hOnnx := rfl
  hFrameLow := fun _ _ => rfl
  hFrameHigh := fun v hv => hRel.2.2 v hv
  hCoreNN := fun _ => rfl

/-- Append an arbitrary sub-sequence of CoreIR nodes with explicit frame/evaluation witnesses. -/
theorem CoreMacroState.appendSub {baseNextVid curNextVid nvNext : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur envNext : Env CoreQuantScalar}
    {emitted subNds : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hLeSub : curNextVid ≤ nvNext)
    (hOnnxSub : evalNodes onnxCoreQuantSem envCur subNds = some envNext)
    (hCoreSub : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCur subNds = some envNext)
    (hLowSub : ∀ v, v < curNextVid → envNext v = envCur v)
    (hHighSub : ∀ v, nvNext ≤ v → envNext v = envCur v) :
    CoreMacroState baseNextVid mp envOnnx envCore nvNext envNext (emitted ++ subNds) where
  hLe := Nat.le_trans st.hLe hLeSub
  hOnnx := by rw [evalNodes_append, st.hOnnx]; exact hOnnxSub
  hFrameLow := fun v hv => (hLowSub v (Nat.lt_of_lt_of_le hv st.hLe)).trans (st.hFrameLow v hv)
  hFrameHigh := fun v hv => (hHighSub v hv).trans (st.hFrameHigh v (Nat.le_trans hLeSub hv))
  hCoreNN := fun hNN => by rw [evalNodes_append, st.hCoreNN hNN]; exact hCoreSub hNN

/-- Append a single-output CoreIR node writing fresh `ValueId` `curNextVid`. -/
theorem CoreMacroState.stepSingle {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal))
    (hCoreNd : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.appendSub (Nat.le_succ _)
    (by simp [evalNodes, hOnnxNd])
    (fun hNN => by simp [evalNodes, hCoreNd hNN])
    (fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)])
    (fun v hv => by simp [Env.set, beq_false_of_ne (by omega : v ≠ curNextVid)])

/-- Append a single-output non-`.lut` CoreIR node (where `onnxCoreQuantSem` and `coreFp16QuantSem`
    agree unconditionally). -/
theorem CoreMacroState.stepNoLut {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hNeLut : ∀ a, nd.op ≠ .lut a)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.stepSingle nd vVal hOnnxNd (fun _ => by
    rw [evalNode_onnx_eq_core_of_ne_lut _ _ hNeLut]; exact hOnnxNd)

/-- Close a multi-step macro whose final node writes `outVid = curNextVid` with
    `liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)`, combining `lowerEnvRel_step_mid` and
    `lowerOnnxNodes_sim_compose_ext` into a single terminal call. -/
theorem CoreMacroState.finishSingle
    {opset : Int} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {baseNextVid curNextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {acc coreNodes emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (lastNd : IRNode CoreOp)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hCoreLast : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur lastNd =
        some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (ih : LowerEnvRel (curNextVid + 1) ((outName, curNextVid, outShape, false) :: mp)
        ((outName, yOnnx) :: envOnnx)
        (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) →
      LowerNodesSimResult opset int64Inits rest nextVid'
        ((outName, curNextVid, outShape, false) :: mp) mp'
        ((emitted ++ [lastNd]).reverse ++ acc) coreNodes
        ((outName, yOnnx) :: envOnnx)
        (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  have hRel' := lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
    hRel st.hLe st.hFrameLow
    (fun v hv => (st.hFrameHigh v hv).trans (hRel.2.2 v (Nat.le_trans st.hLe hv)).symm)
    hYSh (fun _ => hOutDims)
  have hStepOnnx : evalNodes onnxCoreQuantSem envCore (emitted ++ [lastNd]) =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [evalNodes_append, st.hOnnx]; simp [evalNodes, hOnnxLast]
  have hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore (emitted ++ [lastNd]) =
        some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false := fun hNN =>
    ⟨by rw [evalNodes_append, st.hCoreNN hNN]; simp [evalNodes, hCoreLast hNN], hYNN hNN⟩
  exact lowerOnnxNodes_sim_compose_ext (emitted := emitted ++ [lastNd]) (envMid := envCur)
    hEvalNd hStepOnnx hStepNN (ih hRel')

-- ============================================================================
-- 2. 2D Lift / Unlift & Shape Helpers
-- ============================================================================

theorem liftOnnxToCoreTensorVal_eq_2DTo3D {x : TensorVal UInt16} {m k : Nat}
    (hSh : x.shape = [m, k]) (hm : m ≥ 2) (hk : k ≥ 1) :
    liftOnnxToCoreTensorVal x = liftOnnxTensorVal2DTo3D x := by
  have hL3Sh : (liftOnnxTensorVal2DTo3D x).shape = [1, m, k] := by
    unfold liftOnnxTensorVal2DTo3D
    cases x with | mk sh data => dsimp only at hSh; subst hSh; rfl
  apply tensorVal_ext_u16
  · rw [liftOnnxToCoreTensorVal_shape, hSh, hL3Sh]
    simp [onnxShapeToCoreShape, hm, hk]
  · intro i hi1 hi2
    have hi0 : i < shapeProd x.shape := by
      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi1; exact hi1
    rw [liftOnnxToCoreTensorVal_data x i hi1 hi0]
    exact (liftOnnxTensorVal2DTo3D_data x hSh i hi2 hi0).symm

theorem unliftOnnxTensorVal3DTo2D_some {m k : Nat} {y3 : TensorVal UInt16}
    (hSh : y3.shape = [1, m, k]) :
    ∃ y : TensorVal UInt16,
      unliftOnnxTensorVal3DTo2D m k y3 = some y ∧
      y.shape = [m, k] ∧
      ∀ (i : Nat) (h1 : i < shapeProd y.shape) (h2 : i < shapeProd y3.shape),
        y.data ⟨i, h1⟩ = y3.data ⟨i, h2⟩ := by
  unfold unliftOnnxTensorVal3DTo2D
  rw [dite_eq_left hSh]
  exact ⟨_, rfl, rfl, fun _ _ _ => rfl⟩

theorem liftOnnxToCoreTensorVal_unlift3DTo2D {m k : Nat} {y3 y : TensorVal UInt16}
    (hm : m ≥ 2) (hk : k ≥ 1) (hSh3 : y3.shape = [1, m, k])
    (hUn : unliftOnnxTensorVal3DTo2D m k y3 = some y) :
    liftOnnxToCoreTensorVal y = y3 := by
  unfold unliftOnnxTensorVal3DTo2D at hUn
  rw [dite_eq_left hSh3] at hUn
  cases hUn
  apply tensorVal_ext_u16
  · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, hm, hk, hSh3]
  · intro i hi1 hi2
    simp [liftOnnxToCoreTensorVal]

theorem onnxShapeToCoreShape_eq_self_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (hLog : logicalToDims? sh = some d) :
    onnxShapeToCoreShape sh = sh := by
  unfold logicalToDims? at hLog
  unfold onnxShapeToCoreShape
  split at hLog <;> simp_all

theorem validateCoreLutShape_coreShape {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    coreSh = onnxShapeToCoreShape inShape := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hVal
    obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hVal
    cases hPure
    exact (onnxShapeToCoreShape_eq_self_of_logicalToDims hLog).symm
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hL3 : logicalToDims? [1, m, k] with
        | none => rw [hL3] at hVal; cases hVal
        | some d3 =>
          rw [hL3] at hVal
          obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hVal
          cases hPure
          simp [onnxShapeToCoreShape, hCond.1, hCond.2]
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateCoreLutShape_dimsSome {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    (onnxShapeToDims? inShape).isSome = true := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [onnxShapeToDims?_of_logicalToDims? hLog]; rfl
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hL3 : logicalToDims? [1, m, k] with
        | none => rw [hL3] at hVal; cases hVal
        | some d3 =>
          rw [onnxShapeToDims?_eq_logicalToDims?_core]
          simp [onnxShapeToCoreShape, hCond.1, hCond.2, hL3]
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateCoreLutShape_all_pos {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    inShape.all (· > 0) = true := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    unfold logicalToDims? at hLog
    split at hLog
    · split at hLog <;> (try cases hLog)
      rename_i hPos; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · split at hLog <;> (try cases hLog)
      rename_i hPos; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · split at hLog <;> (try cases hLog)
      rename_i hPos
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    · cases hLog
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateTensorDims_bounds {d : TensorDims} {label : String}
    (h : validateTensorDims d label = .ok ()) :
    0 < d.c ∧ d.c ≤ 65535 ∧ 0 < d.h ∧ d.h ≤ 65535 ∧ 0 < d.w ∧ d.w ≤ 65535 := by
  unfold validateTensorDims at h
  obtain ⟨h1, h⟩ := except_ite_throw_ok h
  obtain ⟨h2, h⟩ := except_ite_throw_ok h
  obtain ⟨h3, _⟩ := except_ite_throw_ok h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1 h2 h3
  omega

-- ============================================================================
-- 3. Per-Primitive Step Lemmas (LUT, Unary, Reduce, Binary)
-- ============================================================================

/-- One-step simulation for any unshifted general NE LUT (`Gelu`, `Reciprocal`, `Sqrt`, `Exp`,
    `Rsqrt`), covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreLutTensor_step
    {opName nodeName : String} {lspec : Lut.LutSpec}
    {inShape coreSh : List Nat} {inVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hLut : checkUnshiftedGeneralLut opName lspec = .ok ())
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreLutTensor opName (.lut lspec) xOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let lutNd : IRNode CoreOp := {
        name := nodeName
        op := .lut (.lut lspec)
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur lutNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      evalNode coreFp16QuantSem envCur lutNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  unfold checkUnshiftedGeneralLut at hLut
  cases hExt : extractNeActOp? (.lut lspec) with
  | none => rw [hExt] at hLut; cases hLut
  | some actOp =>
    rw [hExt] at hLut
    cases actOp with
    | generalLut tbl preScale shift? =>
      cases shift? with
      | some _ => cases hLut
      | none =>
        have hCoreNode : ∀ (d : TensorDims) (hLog : logicalToDims? coreSh = some d)
            (xCore : TensorVal UInt16) (hXCoreSh : xCore.shape = coreSh)
            (hEnvC : envCur inVid = some (liftFp16Tensor xCore)),
            let yCore := tensorToTensorValLogical coreSh d hLog
              (fun ch r col => (NeActOpDesc.generalLut tbl preScale none).eval
                (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
            let lutNd : IRNode CoreOp := {
              name := nodeName
              op := .lut (.lut lspec)
              inputs := #[inVid]
              outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
            }
            evalCoreLutVal (.lut lspec) xCore { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
            evalNode onnxCoreQuantSem envCur lutNd = some (Env.set envCur outVid (liftFp16Tensor yCore)) ∧
            evalNode coreFp16QuantSem envCur lutNd = some (Env.set envCur outVid (liftFp16Tensor yCore)) ∧
            (∀ idx, isF16NaN (yCore.data idx) = false) := by
          intro d hLog xCore hXCoreSh hEnvC
          let yCore := tensorToTensorValLogical coreSh d hLog
            (fun ch r col => (NeActOpDesc.generalLut tbl preScale none).eval
              (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
          let lutNd : IRNode CoreOp := {
            name := nodeName
            op := .lut (.lut lspec)
            inputs := #[inVid]
            outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
          }
          have hCoreEval : coreFp16EvalCompute (.lut (.lut lspec)) [xCore]
              [{ shape := coreSh.toArray, dtype := .fp16 }] = some [yCore] :=
            evalCoreLutVal_any (.lut lspec) (.generalLut tbl preScale none) hExt coreSh d hLog xCore hXCoreSh
          have hOnnxEval : onnxCoreEvalCompute (.lut (.lut lspec)) [xCore]
              [{ shape := coreSh.toArray, dtype := .fp16 }] = some [yCore] := by
            have h := evalCoreLutVal_onnx (.lut lspec) (.generalLut tbl preScale none) hExt coreSh d hLog xCore hXCoreSh
            simpa [yCore, onnxNeActEval] using h
          refine ⟨hCoreEval, ?_, ?_, ?_⟩
          · exact evalSingleOutputNode_sem onnxCoreQuantSem envCur lutNd [liftFp16Tensor xCore]
              outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
              (by simp [lutNd, lookupAll, hEnvC])
              (by simp [lutNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hOnnxEval])
              (by simp [yCore, tensorToTensorValLogical])
          · exact evalSingleOutputNode_sem coreFp16QuantSem envCur lutNd [liftFp16Tensor xCore]
              outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
              (by simp [lutNd, lookupAll, hEnvC])
              (by simp [lutNd, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                    unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hCoreEval])
              (by simp [yCore, tensorToTensorValLogical])
          · intro idx
            dsimp only [yCore, tensorToTensorValLogical, NeActOpDesc.eval]
            exact isF16NaN_lutTable_eval tbl preScale none _ false
        unfold validateCoreLutShape at hVal
        cases hLog : logicalToDims? inShape with
        | some d =>
          rw [hLog] at hVal
          obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
          cases hPure
          have hCoreEq := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
            liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEq])
          rw [hLiftX] at hEnv
          obtain ⟨hCoreEval, hNdOnnx, hNdCore, hYNN⟩ := hCoreNode d hLog xOnnx hXSh hEnv
          let yOnnx := tensorToTensorValLogical inShape d hLog
            (fun ch r col => (NeActOpDesc.generalLut tbl preScale none).eval
              (tensorValToTensorLogical d xOnnx (hXSh ▸ hLog) ch r col))
          have hYSh : yOnnx.shape = inShape := rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh, hCoreEq])
          refine ⟨yOnnx, ?_, hYSh, hYNN, by rw [hLiftY]; exact hNdOnnx, by rw [hLiftY]; exact hNdCore⟩
          unfold evalOnnxCoreLutTensor
          rw [hXSh, hLog]
          simp only [bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
          rfl
        | none =>
          rw [hLog] at hVal
          match hSh : inShape with
          | [m, k] =>
            dsimp only at hVal
            split at hVal
            · rename_i hCond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
              cases hLog3 : logicalToDims? [1, m, k] with
              | none => rw [hLog3] at hVal; cases hVal
              | some d3 =>
                rw [hLog3] at hVal
                obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
                cases hPure
                have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
                  liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hCond.1 hCond.2
                rw [hLiftX] at hEnv
                have hX3Sh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
                  unfold liftOnnxTensorVal2DTo3D
                  cases xOnnx with | mk sh data => dsimp only at hXSh; subst hXSh; rfl
                obtain ⟨hCoreEval, hNdOnnx, hNdCore, hY3NN⟩ :=
                  hCoreNode d3 hLog3 (liftOnnxTensorVal2DTo3D xOnnx) hX3Sh hEnv
                let y3 := tensorToTensorValLogical [1, m, k] d3 hLog3
                  (fun ch r col => (NeActOpDesc.generalLut tbl preScale none).eval
                    (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh ▸ hLog3) ch r col))
                obtain ⟨yOnnx, hUn, hYSh, hYData⟩ := unliftOnnxTensorVal3DTo2D_some (m := m) (k := k) (y3 := y3) rfl
                have hLiftY : liftOnnxToCoreTensorVal yOnnx = y3 :=
                  liftOnnxToCoreTensorVal_unlift3DTo2D hCond.1 hCond.2 rfl hUn
                refine ⟨yOnnx, ?_, hYSh, fun idx => by
                    have hProdEq : shapeProd yOnnx.shape = shapeProd y3.shape := by
                      rw [hYSh]; simp [y3, tensorToTensorValLogical, shapeProd]
                    rw [hYData idx.val idx.isLt (Nat.lt_of_lt_of_eq idx.isLt hProdEq)]
                    exact hY3NN _,
                  by rw [hLiftY]; exact hNdOnnx, by rw [hLiftY]; exact hNdCore⟩
                unfold evalOnnxCoreLutTensor
                rw [hXSh, hLog]
                simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hX3Sh, hLog3,
                  bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
                change (match unliftOnnxTensorVal3DTo2D m k y3 with
                  | some y => Except.ok y
                  | none => _) = Except.ok yOnnx
                rw [hUn]
            · cases hVal
          | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
            dsimp only at hVal; cases hVal
    | copy | relu | relu6 | clip _ _ | abs | sign | threshold _
    | thresholdedRelu _ | clampMax _ | clampMin _ => cases hLut

/-- One-step simulation for single-node PE unary ops (`.square`, `.scalarAdd epsBits`) under
    `evalOnnxCoreUnaryTensor`, covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreUnaryTensor_step
    {opName nodeName : String} {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {inShape coreSh : List Nat} {inVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreUnaryTensor opName uop xOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      let uNd : IRNode CoreOp := {
        name := nodeName
        op := .elemUnary uop
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur uNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hCoreNode : ∀ (d : TensorDims) (hLog : logicalToDims? coreSh = some d)
      (xCore : TensorVal UInt16) (hXCoreSh : xCore.shape = coreSh)
      (hEnvC : envCur inVid = some (liftFp16Tensor xCore)),
      let yCore := tensorToTensorValLogical coreSh d hLog
        (fun ch r col => evalDagUnaryOp dagOp
          (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
      let uNd : IRNode CoreOp := {
        name := nodeName
        op := .elemUnary uop
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalCoreUnaryVal uop xCore { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      evalNode onnxCoreQuantSem envCur uNd = some (Env.set envCur outVid (liftFp16Tensor yCore)) := by
    intro d hLog xCore hXCoreSh hEnvC
    let yCore := tensorToTensorValLogical coreSh d hLog
      (fun ch r col => evalDagUnaryOp dagOp
        (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
    let uNd : IRNode CoreOp := {
      name := nodeName
      op := .elemUnary uop
      inputs := #[inVid]
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    }
    have hDtF : (DType.fp16 != DType.fp16) = false := rfl
    have hCoreEval : evalCoreUnaryVal uop xCore { shape := coreSh.toArray, dtype := .fp16 } =
        some [yCore] := by
      unfold evalCoreUnaryVal
      simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
      split
      · rename_i hN; rw [hLog] at hN; cases hN
      · rename_i d' hLog'
        have hEq : d' = d := Option.some.inj (hLog'.symm.trans hLog)
        subst hEq
        simp only [hXCoreSh, ↓reduceDIte, hDag]
        rfl
    refine ⟨hCoreEval, ?_⟩
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur uNd [liftFp16Tensor xCore]
      outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
      (by simp [uNd, lookupAll, hEnvC])
      (by simp [uNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hCoreEval])
      (by simp [yCore, tensorToTensorValLogical])
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hVal
    obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
    cases hPure
    have hCoreEq := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEq])
    rw [hLiftX] at hEnv
    obtain ⟨hCoreEval, hNdOnnx⟩ := hCoreNode d hLog xOnnx hXSh hEnv
    let yOnnx := tensorToTensorValLogical inShape d hLog
      (fun ch r col => evalDagUnaryOp dagOp (tensorValToTensorLogical d xOnnx (hXSh ▸ hLog) ch r col))
    have hYSh : yOnnx.shape = inShape := rfl
    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
      liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh, hCoreEq])
    refine ⟨yOnnx, ?_, hYSh, by rw [hLiftY]; exact hNdOnnx⟩
    unfold evalOnnxCoreUnaryTensor
    rw [hXSh, hLog]
    simp only [bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
    rfl
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hVal; cases hVal
        | some d3 =>
          rw [hLog3] at hVal
          obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
          cases hPure
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hCond.1 hCond.2
          rw [hLiftX] at hEnv
          have hX3Sh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases xOnnx with | mk sh data => dsimp only at hXSh; subst hXSh; rfl
          obtain ⟨hCoreEval, hNdOnnx⟩ := hCoreNode d3 hLog3 (liftOnnxTensorVal2DTo3D xOnnx) hX3Sh hEnv
          let y3 := tensorToTensorValLogical [1, m, k] d3 hLog3
            (fun ch r col => evalDagUnaryOp dagOp
              (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh ▸ hLog3) ch r col))
          obtain ⟨yOnnx, hUn, hYSh, _⟩ := unliftOnnxTensorVal3DTo2D_some (m := m) (k := k) (y3 := y3) rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = y3 :=
            liftOnnxToCoreTensorVal_unlift3DTo2D hCond.1 hCond.2 rfl hUn
          refine ⟨yOnnx, ?_, hYSh, by rw [hLiftY]; exact hNdOnnx⟩
          unfold evalOnnxCoreUnaryTensor
          rw [hXSh, hLog]
          simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hX3Sh, hLog3,
            bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
          change (match unliftOnnxTensorVal3DTo2D m k y3 with
            | some y => Except.ok y
            | none => _) = Except.ok yOnnx
          rw [hUn]
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

/-- One-step simulation for `evalOnnxCoreReduceTensor` with `op ∈ {.mean, .max, .invSum}` and
    `eps = 0`, covering PE reduce, NE channel reduce, NE channel `.invSum`, and 2D `[M, K]` lift. -/
theorem evalOnnxCoreReduceTensor_step
    {opName nodeName : String} {op : ReduceOp}
    {inShape redOnnxSh redCoreSh : List Nat} {axes emitAxes : Array Nat}
    {inVid outVid : ValueId} {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hOpAllowed : op = .mean ∨ op = .max ∨ op = .invSum)
    (hRes : resolveCoreReduceStep opName op inShape axes = .ok (redOnnxSh, redCoreSh, emitAxes))
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreReduceTensor opName op axes 0 xOnnx = .ok yOnnx ∧
      yOnnx.shape = redOnnxSh ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let redNd : IRNode CoreOp := {
        name := nodeName
        op := .reduce op emitAxes true 0
        inputs := #[inVid]
        outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur redNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hNoEps : op.usesEps = false := by
    rcases hOpAllowed with rfl | rfl | rfl <;> rfl
  have hMkNode : ∀ (xCore yCore : TensorVal UInt16),
      evalCoreReduceVal op emitAxes true 0 xCore { shape := redCoreSh.toArray, dtype := .fp16 } = some [yCore] →
      yCore.shape = redCoreSh →
      envCur inVid = some (liftFp16Tensor xCore) →
      evalNode onnxCoreQuantSem envCur {
        name := nodeName
        op := .reduce op emitAxes true 0
        inputs := #[inVid]
        outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCur outVid (liftFp16Tensor yCore)) := by
    intro xCore yCore hEval hYCoreSh hEC
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur {
      name := nodeName
      op := .reduce op emitAxes true 0
      inputs := #[inVid]
      outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xCore] outVid { shape := redCoreSh.toArray, dtype := .fp16 } yCore rfl
      (by simp [lookupAll, hEC])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEval])
      (by simpa using hYCoreSh)
  unfold resolveCoreReduceStep at hRes
  dsimp only at hRes
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hRes
    obtain ⟨⟨⟩, hVDims, hRes⟩ := except_bind_ok hRes
    have hBounds := validateTensorDims_bounds hVDims
    cases hLogOut : logicalToDims? (onnxReduceKeepDimsShape inShape axes) with
    | none => rw [hLogOut] at hRes; cases hRes
    | some outD =>
      rw [hLogOut] at hRes
      cases hParseAx : parseCoreReduceAxesLogical? inShape.length axes with
      | none => rw [hParseAx] at hRes; cases hRes
      | some rcRhRw =>
        rcases rcRhRw with ⟨rc, rh, rw_⟩
        rw [hParseAx] at hRes
        obtain ⟨hExpShNe, hRes⟩ := except_ite_throw_ok hRes
        have hExpSh : expectedReduceLogicalShape? inShape rc rh rw_ =
            some (onnxReduceKeepDimsShape inShape axes) := by
          simpa using hExpShNe
        obtain ⟨hDimsNe, hRes⟩ := except_ite_throw_ok hRes
        have hDimsOk : (outD.c != (if rc then 1 else d.c) || outD.h != (if rh then 1 else d.h) ||
            outD.w != (if rw_ then 1 else d.w)) = false := hDimsNe
        have hCoreEqIn := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
        have hCoreEqOut := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogOut
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
          liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEqIn])
        rw [hLiftX] at hEnv
        have hWrapVal : ∀ (t : Tensor UInt16 outD),
            evalCoreReduceTensor? op rc rh rw_ 0 d outD
              (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) = some t →
            (∀ ch r col, isF16NaN (t ch r col) = false) →
            redOnnxSh = onnxReduceKeepDimsShape inShape axes →
            redCoreSh = onnxReduceKeepDimsShape inShape axes →
            emitAxes = axes →
            ∃ yOnnx : TensorVal UInt16,
              evalOnnxCoreReduceTensor opName op axes 0 xOnnx = .ok yOnnx ∧
              yOnnx.shape = redOnnxSh ∧
              (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
              evalNode onnxCoreQuantSem envCur {
                name := nodeName
                op := .reduce op emitAxes true 0
                inputs := #[inVid]
                outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
              } = some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          intro t hT hTNN hRO hRC hEA
          subst hRO hRC hEA
          let yOnnx := tensorToTensorValLogical (onnxReduceKeepDimsShape inShape emitAxes) outD hLogOut t
          have hDtF : (DType.fp16 != DType.fp16) = false := rfl
          have hLogX : logicalToDims? xOnnx.shape = some d := by rw [hXSh]; exact hLog
          have hRedVal : evalCoreReduceVal op emitAxes true 0 xOnnx
              { shape := (onnxReduceKeepDimsShape inShape emitAxes).toArray, dtype := .fp16 } = some [yOnnx] := by
            unfold evalCoreReduceVal
            simp only [Bool.not_true, hDtF, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.toList_toArray]
            split
            · rename_i d' outD' rc' rh' rw' hIn' hOut' hPA'
              have hdEq : d' = d := Option.some.inj (hIn'.symm.trans hLogX)
              have hoEq : outD' = outD := Option.some.inj (hOut'.symm.trans hLogOut)
              rw [hXSh] at hPA'
              have hAxEq : (rc', rh', rw') = (rc, rh, rw_) := Option.some.inj (hPA'.symm.trans hParseAx)
              rcases Prod.mk.inj hAxEq with ⟨rfl, hAxEq2⟩
              rcases Prod.mk.inj hAxEq2 with ⟨rfl, rfl⟩
              rcases hdEq with rfl
              rcases hoEq with rfl
              simp only [hXSh, hExpSh, beq_self_eq_true, ↓reduceIte]
              rw [show tensorValToTensorLogical d' xOnnx hIn' =
                tensorValToTensorLogical d' xOnnx (hXSh.symm ▸ hLog) from rfl, hT]
              rfl
            · rename_i hContra
              exact False.elim (hContra d outD rc rh rw_ hLogX hLogOut (by rw [hXSh]; exact hParseAx))
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by simp [yOnnx, tensorToTensorValLogical, hCoreEqOut])
          refine ⟨yOnnx, ?_, rfl, fun idx => hTNN _ _ _, by rw [hLiftY]; exact hMkNode xOnnx yOnnx hRedVal rfl hEnv⟩
          unfold evalOnnxCoreReduceTensor
          rw [hXSh, hLog]
          simp only [bind, Except.bind, hVDims, hRedVal, pure, Except.pure]
        by_cases hPe : (rw_ || d.w == 1) = true
        · simp only [hPe, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRes
          rcases hRes with ⟨rfl, rfl, rfl⟩
          have hT : evalCoreReduceTensor? op rc rh rw_ 0 d outD
              (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
              some (peReduceEvalTensor d outD rc rh
                (peReduceKindOf op ((if rc then d.c else 1) * (if rh then d.h else 1) * d.w) 0)
                (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog))) := by
            unfold evalCoreReduceTensor?
            simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPe, hNoEps, Bool.not_false,
              Bool.true_or, hBounds.2.1, hBounds.2.2.2.1, hBounds.2.2.2.2.2, decide_true,
              Bool.and_self]
          exact hWrapVal _ hT (fun ch r col => isF16NaN_evalPeReduceCell _ _ _ _ _) rfl rfl rfl
        · have hPeF : (rw_ || d.w == 1) = false := Bool.eq_false_iff.mpr hPe
          simp only [hPeF, Bool.false_eq_true, ↓reduceIte] at hRes
          by_cases hCh : (rc && !rh && !rw_ && decide (d.w > 1)) = true
          · simp only [hCh, ↓reduceIte] at hRes
            rcases hOpAllowed with rfl | rfl | rfl
            · dsimp only at hRes
              split at hRes
              · rename_i hCLe
                cases hRes
                have hT : evalCoreReduceTensor? .mean rc rh rw_ 0 d outD
                    (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                    some (fun _ r col => evalNeChannelReducePixel d.c (.sum (invF16 d.c))
                      (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                        tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                        else 0x0000) r.val col.val) := by
                  unfold evalCoreReduceTensor?
                  simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                    ReduceOp.isNeChannelSupported, hCLe, hBounds.2.1]
                exact hWrapVal _ hT (fun _ r col =>
                  isF16NaN_false_of_neNorm (neNorm_evalNeChannelReducePixel _ _ _ _ _)) rfl rfl rfl
              · cases hRes
            · cases hRes
              have hT : evalCoreReduceTensor? .max rc rh rw_ 0 d outD
                  (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                  some (fun _ r col => evalNeChannelReducePixel d.c .max
                    (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                      tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                      else 0x0000) r.val col.val) := by
                unfold evalCoreReduceTensor?
                simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                  ReduceOp.isNeChannelSupported, hBounds.2.1]
              exact hWrapVal _ hT (fun _ r col =>
                isF16NaN_false_of_neNorm (neNorm_evalNeChannelReducePixel _ _ _ _ _)) rfl rfl rfl
            · dsimp only at hRes
              obtain ⟨⟨⟩, hInvLut, hPure⟩ := except_bind_ok hRes
              cases hPure
              unfold checkUnshiftedGeneralLut at hInvLut
              cases hExtInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hExtInv] at hInvLut; cases hInvLut
              | some actOp =>
                rw [hExtInv] at hInvLut
                cases actOp with
                | generalLut tbl preScale shift? =>
                  cases shift? with
                  | some _ => cases hInvLut
                  | none =>
                    have hT : evalCoreReduceTensor? .invSum rc rh rw_ 0 d outD
                        (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                        some (fun _ r col => evalDagUnaryOp (.neAct (.generalLut tbl preScale none))
                          (evalNeChannelReducePixel d.c (.sum 0x3c00)
                            (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                              tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                              else 0x0000) r.val col.val)) := by
                      unfold evalCoreReduceTensor?
                      simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                        ReduceOp.isNeChannelSupported, hBounds.2.1, hExtInv]
                    exact hWrapVal _ hT (fun _ r col => by
                      dsimp only [evalDagUnaryOp, NeActOpDesc.eval]
                      exact isF16NaN_lutTable_eval tbl preScale none _ false) rfl rfl rfl
                | copy | relu | relu6 | clip _ _ | abs | sign | threshold _
                | thresholdedRelu _ | clampMax _ | clampMin _ => cases hInvLut
          · have hChF : (rc && !rh && !rw_ && decide (d.w > 1)) = false := Bool.eq_false_iff.mpr hCh
            simp only [hChF, Bool.false_eq_true, ↓reduceIte] at hRes
            cases hRes
  | none =>
    rw [hLog] at hRes
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hRes
      split at hRes
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨hm, hk⟩, hNeEmpty⟩, hAll1⟩
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hRes; cases hRes
        | some d3 =>
          rw [hLog3] at hRes
          obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hRes
          cases hPure
          have hBounds := validateTensorDims_bounds hVDims
          have hD3Eq : d3 = { c := m, h := 1, w := k } := by
            unfold logicalToDims? at hLog3
            have hPos : (decide (1 > 0) && decide (m > 0) && decide (k > 0)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp only [hPos, ↓reduceIte, Nat.one_mul, Option.some.injEq] at hLog3
            exact hLog3.symm
          have hLogOut3 : logicalToDims? [1, m, 1] = some { c := m, h := 1, w := 1 } := by
            unfold logicalToDims?
            have hm0 : m ≠ 0 := by omega
            simp [hm0]
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hm hk
          rw [hLiftX] at hEnv
          have hX3Sh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases xOnnx with | mk sh data => dsimp only at hXSh; subst hXSh; rfl
          let outD3 : TensorDims := { c := m, h := 1, w := 1 }
          have hT3 : evalCoreReduceTensor? op false false true 0 d3 outD3
              (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3)) =
              some (peReduceEvalTensor d3 outD3 false false
                (peReduceKindOf op (1 * 1 * d3.w) 0)
                (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3))) := by
            unfold evalCoreReduceTensor?
            have hB : (decide (d3.c ≤ 65535) && decide (d3.h ≤ 65535) && decide (d3.w ≤ 65535)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            have hB2 : (decide (m ≤ 65535) && decide (1 ≤ 65535) && decide (k ≤ 65535)) = true := by
              simpa [hD3Eq] using hB
            simp only [hD3Eq, outD3, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
              Bool.or_false, Bool.true_or, hNoEps, Bool.not_false, hB2, Bool.and_true]
          let y3 := tensorToTensorValLogical [1, m, 1] outD3 hLogOut3
            (peReduceEvalTensor d3 outD3 false false (peReduceKindOf op (1 * 1 * d3.w) 0)
              (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3)))
          have hDtF : (DType.fp16 != DType.fp16) = false := rfl
          have hLogX3 : logicalToDims? (liftOnnxTensorVal2DTo3D xOnnx).shape = some d3 := by
            rw [hX3Sh]; exact hLog3
          have hPA : parseCoreReduceAxesLogical? 3 #[2] = some (false, false, true) := by
            simp [parseCoreReduceAxesLogical?]
          have hRedVal3 : evalCoreReduceVal op #[2] true 0 (liftOnnxTensorVal2DTo3D xOnnx)
              { shape := #[1, m, 1], dtype := .fp16 } = some [y3] := by
            unfold evalCoreReduceVal
            simp only [Bool.not_true, hDtF, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.toList_toArray]
            split
            · rename_i d' outD' rc' rh' rw' hIn' hOut' hPA'
              have hdEq : d' = d3 := Option.some.inj (hIn'.symm.trans hLogX3)
              have hoEq : outD' = outD3 := Option.some.inj (hOut'.symm.trans hLogOut3)
              rw [hX3Sh] at hPA'
              have hAxEq : (rc', rh', rw') = (false, false, true) := Option.some.inj (hPA'.symm.trans hPA)
              rcases Prod.mk.inj hAxEq with ⟨rfl, hAxEq2⟩
              rcases Prod.mk.inj hAxEq2 with ⟨rfl, rfl⟩
              rcases hdEq with rfl
              rcases hoEq with rfl
              simp only [hX3Sh, expectedReduceLogicalShape?, Bool.not_false, Bool.and_true,
                ↓reduceIte, beq_self_eq_true]
              rw [show tensorValToTensorLogical d' (liftOnnxTensorVal2DTo3D xOnnx) hIn' =
                tensorValToTensorLogical d' (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3) from rfl, hT3]
              rfl
            · rename_i hContra
              exact False.elim (hContra d3 outD3 false false true hLogX3 hLogOut3 (by rw [hX3Sh]; exact hPA))
          obtain ⟨yOnnx, hUn, hYSh, hYData⟩ := unliftOnnxTensorVal3DTo2D_some (m := m) (k := 1) (y3 := y3) rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = y3 :=
            liftOnnxToCoreTensorVal_unlift3DTo2D hm (by omega) rfl hUn
          refine ⟨yOnnx, ?_, hYSh, fun idx => by
              have hProdEq : shapeProd yOnnx.shape = shapeProd y3.shape := by
                rw [hYSh]; simp [y3, tensorToTensorValLogical, shapeProd]
              rw [hYData idx.val idx.isLt (Nat.lt_of_lt_of_eq idx.isLt hProdEq)]
              dsimp only [y3, tensorToTensorValLogical]
              exact isF16NaN_evalPeReduceCell _ _ _ _ _,
            by rw [hLiftY]; exact hMkNode _ y3 hRedVal3 rfl hEnv⟩
          unfold evalOnnxCoreReduceTensor
          rw [hXSh, hLog]
          simp only [hm, hk, hNeEmpty, hAll1, decide_true, Bool.and_self, ↓reduceIte,
            hX3Sh, hLog3, bind, Except.bind, hVDims, hRedVal3, pure, Except.pure]
          change (match unliftOnnxTensorVal3DTo2D m 1 y3 with
            | some y => Except.ok y
            | none => _) = Except.ok yOnnx
          rw [hUn]
      · cases hRes
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hRes; cases hRes

-- ============================================================================
-- 4. Binary Broadcast Helpers (Softmax / LayerNormalization)
-- ============================================================================

private theorem onnxBroadcastShapeAux_self :
    ∀ (xs ys : List Nat) (hLen : xs.length = ys.length),
      xs.all (· > 0) = true →
      (∀ i (hi : i < xs.length),
        ys[i]'(hLen ▸ hi) = xs[i] ∨ ys[i]'(hLen ▸ hi) = 1) →
      onnxBroadcastShapeAux xs ys = some xs
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hLen, hPos, hAt => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have h0 := hAt 0 (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at h0
    have hRec := onnxBroadcastShapeAux_self xs ys (by simpa using hLen) hPos.2
      (fun i hi => by simpa using hAt (i + 1) (Nat.succ_lt_succ hi))
    unfold onnxBroadcastShapeAux
    rcases h0 with hEq | hOne
    · rw [hEq]
      have hx0 : x ≠ 0 := by omega
      simp [hx0, hRec]
    · rw [hOne]
      have hx0 : x ≠ 0 := by omega
      by_cases hx1 : x = 1
      · subst hx1; simp [hRec]
      · simp [hx0, hx1, hRec]

private theorem replicate_add_list {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem onnxBroadcastShapeAux_prepend_ones :
    ∀ (pre xs ys : List Nat), pre.all (· > 0) = true →
      onnxBroadcastShapeAux xs ys = some xs →
      onnxBroadcastShapeAux (pre ++ xs) (List.replicate pre.length 1 ++ ys) = some (pre ++ xs)
  | [], xs, ys, _, h => by simpa using h
  | p :: pre, xs, ys, hPos, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have hRec := onnxBroadcastShapeAux_prepend_ones pre xs ys hPos.2 h
    simp only [List.cons_append, List.length_cons, List.replicate_succ]
    unfold onnxBroadcastShapeAux
    have hp0 : p ≠ 0 := by omega
    by_cases hp1 : p = 1
    · subst hp1; simp [hRec]
    · simp [hp0, hp1, hRec]

theorem onnxBroadcastShape?_of_validLayerNormParam {xShape paramShape : List Nat} {ax : Nat}
    (hPos : xShape.all (· > 0) = true)
    (hValid : validOnnxLayerNormParamShape xShape paramShape ax = true) :
    onnxBroadcastShape? xShape paramShape = some xShape := by
  unfold validOnnxLayerNormParamShape at hValid
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
  rcases hValid with ⟨hLen, hTail⟩ | ⟨⟨_, hFull⟩, _⟩
  · unfold onnxBroadcastShape? at hTail ⊢
    have hMaxTail : max (xShape.drop ax).length paramShape.length = (xShape.drop ax).length :=
      Nat.max_eq_left hLen
    have hSubTail : (xShape.drop ax).length - (xShape.drop ax).length = 0 := Nat.sub_self _
    simp only [hMaxTail, hSubTail, List.replicate_zero, List.nil_append] at hTail
    have hLeFull : paramShape.length ≤ xShape.length := by
      have : (xShape.drop ax).length ≤ xShape.length := by simp
      omega
    have hMaxFull : max xShape.length paramShape.length = xShape.length := Nat.max_eq_left hLeFull
    have hSubFull : xShape.length - xShape.length = 0 := Nat.sub_self _
    simp only [hMaxFull, hSubFull, List.replicate_zero, List.nil_append]
    have hTakePos : (xShape.take ax).all (· > 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      exact List.all_eq_true.mp hPos d (List.mem_of_mem_take hd)
    have hLenSum : xShape.length - paramShape.length =
        (xShape.take ax).length + ((xShape.drop ax).length - paramShape.length) := by
      have hT := congrArg List.length (List.take_append_drop ax xShape)
      rw [List.length_append] at hT
      omega
    rw [hLenSum, replicate_add_list, List.append_assoc]
    have hRes := onnxBroadcastShapeAux_prepend_ones (xShape.take ax) (xShape.drop ax)
      (List.replicate ((xShape.drop ax).length - paramShape.length) 1 ++ paramShape) hTakePos hTail
    rwa [List.take_append_drop] at hRes
  · exact hFull

private theorem reduceKeepDims_foldl_len (l cur : List Nat) :
    (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur).length = cur.length := by
  induction l generalizing cur with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [List.foldl]
    rw [ih]
    split <;> simp

theorem onnxBroadcastShape?_reduceKeepDims {xShape : List Nat} {axes : Array Nat}
    (hPos : xShape.all (· > 0) = true) :
    onnxBroadcastShape? xShape (onnxReduceKeepDimsShape xShape axes) = some xShape := by
  have hFold : ∀ (l : List Nat) (cur : List Nat) (hL : cur.length = xShape.length),
      (∀ i (hi : i < xShape.length), cur[i]'(by omega) = xShape[i] ∨ cur[i]'(by omega) = 1) →
      ∀ i (hi : i < xShape.length),
        (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur)[i]'(by
          rw [reduceKeepDims_foldl_len]; omega) = xShape[i] ∨
        (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur)[i]'(by
          rw [reduceKeepDims_foldl_len]; omega) = 1 := by
    intro l
    induction l with
    | nil => intro cur hL hA; exact hA
    | cons a tl ih =>
      intro cur hL hA
      dsimp only [List.foldl]
      exact ih (if a < cur.length then cur.set a 1 else cur)
        (by split <;> simp [hL])
        (fun i hi => by
          by_cases hlt : a < cur.length
          · simp only [hlt, ↓reduceIte]
            by_cases hEq : a = i
            · subst hEq; right; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne hEq]; exact hA i hi
          · simp only [hlt, ↓reduceIte]; exact hA i hi)
  have hRedEq : onnxReduceKeepDimsShape xShape axes =
      axes.toList.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) xShape := by
    unfold onnxReduceKeepDimsShape; rw [Array.foldl_toList]
  have hRedLen : (onnxReduceKeepDimsShape xShape axes).length = xShape.length := by
    rw [hRedEq, reduceKeepDims_foldl_len]
  unfold onnxBroadcastShape?
  dsimp only
  rw [hRedLen, Nat.max_self, Nat.sub_self]
  simp only [List.replicate_zero, List.nil_append]
  apply onnxBroadcastShapeAux_self _ _ hRedLen.symm hPos
  intro i hi
  have hAt := hFold axes.toList xShape rfl (fun j _ => Or.inl rfl) i hi
  simpa [hRedEq] using hAt

theorem evalCoreBinaryVal_rhs_same_align {bop : ElemBinaryOp}
    {a p1 p2 : TensorVal UInt16} {outTy : TensorType}
    (hLen1 : max a.shape.length p1.shape.length = outTy.shape.toList.length)
    (hLen2 : max a.shape.length p2.shape.length = outTy.shape.toList.length)
    (hAlign : alignToLogical? p1.shape outTy.shape.toList = alignToLogical? p2.shape outTy.shape.toList)
    (hProd : shapeProd p1.shape = shapeProd p2.shape)
    (hData : ∀ i (hi1 : i < shapeProd p1.shape) (hi2 : i < shapeProd p2.shape),
      p1.data ⟨i, hi1⟩ = p2.data ⟨i, hi2⟩) :
    evalCoreBinaryVal bop a p1 outTy = evalCoreBinaryVal bop a p2 outTy := by
  unfold evalCoreBinaryVal
  dsimp only
  split
  · rfl
  · simp only [hLen1, hLen2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i outD hOut
      cases hAx : alignToLogical? a.shape outTy.shape.toList with
      | none => rfl
      | some dx =>
        rw [hAlign]
        cases hAz : alignToLogical? p2.shape outTy.shape.toList with
        | none => rfl
        | some dz =>
          dsimp only
          have hIff : (shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p1.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) ↔
              (shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p2.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) := by
            rw [hProd]
          by_cases hc : shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p2.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz
          · have hc1 := hIff.mpr hc
            rw [dite_eq_left hc1, dite_eq_left hc]
            by_cases hb : BcastValid dx outD ∧ BcastValid dz outD
            · rw [dite_eq_left hb, dite_eq_left hb]
              have hTzEq : tensorValToTensorAligned dz p1 hc1.2.1 =
                  tensorValToTensorAligned dz p2 hc.2.1 := by
                funext ch r col
                dsimp only [tensorValToTensorAligned]
                exact hData _ _ _
              rw [hTzEq]
            · rw [dite_eq_right hb, dite_eq_right hb]
          · have hc1 : ¬(shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
                shapeProd p1.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) :=
              fun h => hc (hIff.mp h)
            rw [dite_eq_right hc1, dite_eq_right hc]

theorem evalCoreBinaryVal_of_check {bop : ElemBinaryOp}
    (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {opName : String} {xCore zCore : TensorVal UInt16} {outCoreSh : List Nat}
    (hCheck : checkCoreBinaryBroadcast opName xCore.shape zCore.shape outCoreSh = .ok ()) :
    ∃ yCore : TensorVal UInt16,
      evalCoreBinaryVal bop xCore zCore { shape := outCoreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      yCore.shape = outCoreSh ∧
      ∀ idx, isF16NaN (yCore.data idx) = false := by
  unfold checkCoreBinaryBroadcast at hCheck
  cases hOut : logicalToDims? outCoreSh with
  | none => rw [hOut] at hCheck; cases hCheck
  | some outD =>
    rw [hOut] at hCheck
    cases hL : alignToLogical? xCore.shape outCoreSh with
    | none => rw [hL] at hCheck; cases hCheck
    | some lhsD =>
      rw [hL] at hCheck
      cases hR : alignToLogical? zCore.shape outCoreSh with
      | none => rw [hR] at hCheck; cases hCheck
      | some rhsD =>
        rw [hR] at hCheck
        obtain ⟨hCondF, _⟩ := except_ite_throw_ok hCheck
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCondF
        rcases hCondF with ⟨hLenEq, hBcast⟩
        have hSupp : IsSupportedPeBin bop := by
          rcases hBop with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
        have hNoDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true := by
          intro h; rcases hBop with rfl | rfl | rfl <;> cases h
        exact evalCoreBinaryVal_pe_exists bop hSupp hNoDiv xCore zCore outCoreSh outD lhsD rhsD
          hOut hL hR hLenEq hBcast

/-- One-step simulation for `evalOnnxCoreBinaryTensor` when the RHS is a kept-dims reduced tensor
    (used in `Softmax` `x - maxVal`, `exp * invSum` and `LayerNormalization` `x - mean`,
    `diff * invStd`), covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreBinaryTensor_step_reduced
    {opName nodeName : String} {bop : ElemBinaryOp}
    (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {inShape coreSh redOnnxSh redCoreSh : List Nat}
    {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx rOnnx : TensorVal UInt16}
    (hBcast : onnxBroadcastShape? inShape redOnnxSh = some inShape)
    (hValIn : validateCoreLutShape opName inShape = .ok coreSh)
    (hRedCoreSh : redCoreSh = onnxShapeToCoreShape redOnnxSh)
    (hRedShapeCase : (logicalToDims? inShape).isSome → (logicalToDims? redOnnxSh).isSome)
    (hRed2DCase : ∀ m k, inShape = [m, k] → m ≥ 2 → redOnnxSh = [m, 1])
    (hCheck : checkCoreBinaryBroadcast opName coreSh redCoreSh coreSh = .ok ())
    (hXSh : xOnnx.shape = inShape)
    (hRSh : rOnnx.shape = redOnnxSh)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal rOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName bop xOnnx rOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hMkBin : ∀ (xC rC yC : TensorVal UInt16),
      evalCoreBinaryVal bop xC rC { shape := coreSh.toArray, dtype := .fp16 } = some [yC] →
      yC.shape = coreSh →
      envCur lhsVid = some (liftFp16Tensor xC) →
      envCur rhsVid = some (liftFp16Tensor rC) →
      evalNode onnxCoreQuantSem envCur {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCur outVid (liftFp16Tensor yC)) := by
    intro xC rC yC hEv hYCSh hEL hER
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur {
      name := nodeName
      op := .elemBinary bop
      inputs := #[lhsVid, rhsVid]
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xC, liftFp16Tensor rC] outVid { shape := coreSh.toArray, dtype := .fp16 } yC rfl
      (by simp [lookupAll, hEL, hER])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEv])
      (by simpa using hYCSh)
  have hXCoreSh : (liftOnnxToCoreTensorVal xOnnx).shape = coreSh := by
    rw [liftOnnxToCoreTensorVal_shape, hXSh, validateCoreLutShape_coreShape hValIn]
  have hRCoreSh : (liftOnnxToCoreTensorVal rOnnx).shape = redCoreSh := by
    rw [liftOnnxToCoreTensorVal_shape, hRSh, hRedCoreSh]
  obtain ⟨yCore, hEvalCore, hYCoreSh, hYCoreNN⟩ :=
    evalCoreBinaryVal_of_check hBop (xCore := liftOnnxToCoreTensorVal xOnnx)
      (zCore := liftOnnxToCoreTensorVal rOnnx) (by rwa [hXCoreSh, hRCoreSh])
  have hNdOk := hMkBin _ _ yCore hEvalCore hYCoreSh hEnvL hEnvR
  unfold validateCoreLutShape at hValIn
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hValIn
    obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hValIn
    cases hPure
    have hCoreEqIn := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEqIn])
    cases hLogR : logicalToDims? redOnnxSh with
    | none =>
      have := hRedShapeCase (by simp [hLog])
      simp [hLogR] at this
    | some dR =>
      have hCoreEqR := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogR
      have hLiftR : liftOnnxToCoreTensorVal rOnnx = rOnnx :=
        liftOnnxToCoreTensorVal_eq_self rOnnx (by rw [hRSh, hCoreEqR])
      rw [hLiftX, hLiftR] at hEvalCore
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
        liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYCoreSh, hCoreEqIn])
      refine ⟨yCore, ?_, hYCoreSh, hYCoreNN, by rw [hLiftY]; exact hNdOk⟩
      unfold evalOnnxCoreBinaryTensor
      simp only [hXSh, hRSh, hBcast, hEvalCore, pure, Except.pure]
  | none =>
    rw [hLog] at hValIn
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hValIn
      split at hValIn
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hValIn; cases hValIn
        | some d3 =>
          rw [hLog3] at hValIn
          obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hValIn
          cases hPure
          have hRedEq : redOnnxSh = [m, 1] := hRed2DCase m k rfl hCond.1
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hCond.1 hCond.2
          have hLiftR : liftOnnxToCoreTensorVal rOnnx = liftOnnxTensorVal2DTo3D rOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D (hRSh.trans hRedEq) hCond.1 (by omega)
          rw [hLiftX, hLiftR] at hEvalCore
          have hFail2D : evalCoreBinaryVal bop xOnnx rOnnx { shape := #[m, k], dtype := .fp16 } = none := by
            unfold evalCoreBinaryVal
            have hDtF : (DType.fp16 != DType.fp16) = false := rfl
            simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
            split
            · rfl
            · split
              · rfl
              · rename_i _ hOut; rw [hLog] at hOut; cases hOut
          have hProdY : shapeProd [m, k] = shapeProd yCore.shape := by
            rw [hYCoreSh]; simp [shapeProd]
          let yOnnx : TensorVal UInt16 := {
            shape := [m, k]
            data := fun idx => yCore.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
          }
          have hFallback : evalOnnxPeBinary2DFallback bop xOnnx rOnnx [m, k] = some yOnnx := by
            unfold evalOnnxPeBinary2DFallback
            simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hEvalCore,
              hYCoreSh, ↓reduceDIte, Option.some.injEq]
            apply tensorVal_ext_u16
            · rfl
            · intro i hi1 hi2; rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yCore := by
            apply tensorVal_ext_u16
            · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, yOnnx, hCond.1, hCond.2, hYCoreSh]
            · intro i hi1 hi2
              simp [liftOnnxToCoreTensorVal, yOnnx]
          refine ⟨yOnnx, ?_, rfl, fun idx => hYCoreNN _, by rw [hLiftY]; exact hNdOk⟩
          unfold evalOnnxCoreBinaryTensor
          simp only [hXSh, hRSh, hBcast, hFail2D, hFallback, pure, Except.pure]
      · cases hValIn
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hValIn; cases hValIn

/-- Simulation for `prepareLayerNormParam` (covering FP16 initializer parameters, same-rank
    runtime activations, bridged `[1, d]` runtime activations on 3D/4D `X`, and 2D `[M, K]`
    lifted parameters). Produces a CoreIR node sequence advancing `CoreMacroState` and a
    1-step binary evaluation theorem matching `evalOnnxCoreBinaryTensor` bit-for-bit. -/
theorem prepareLayerNormParam_sim
    {baseName paramName : String} {inits : List OnnxInitSpec}
    {baseNextVid curNextVid nv1 : Nat}
    {paramVid pUseVid : ValueId} {paramShape pUseSh xShape coreSh : List Nat}
    {paramIsConst : Bool} {pNds emitted : List (IRNode CoreOp)}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar} {pOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hPrep : prepareLayerNormParam baseName inits curNextVid paramName paramVid paramShape paramIsConst
      xShape coreSh = .ok (nv1, pUseVid, pUseSh, pNds))
    (hValX : validateCoreLutShape "LayerNormalization" xShape = .ok coreSh)
    (hParamLt : paramVid < baseNextVid)
    (hParamOnnx : onnxValEnvLookup envOnnx paramName = some pOnnx)
    (hParamCore : envCore paramVid = some (liftFp16Tensor (if paramIsConst then pOnnx else liftOnnxToCoreTensorVal pOnnx)))
    (hParamSh : pOnnx.shape = paramShape)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envNext : Env CoreQuantScalar) (pCoreVal : TensorVal UInt16),
      CoreMacroState baseNextVid mp envOnnx envCore nv1 envNext (emitted ++ pNds) ∧
      curNextVid ≤ nv1 ∧
      (∀ v, v < curNextVid → envNext v = envCur v) ∧
      pUseVid < nv1 ∧
      envNext pUseVid = some (liftFp16Tensor pCoreVal) ∧
      pCoreVal.shape = pUseSh ∧
      (∀ (bop : ElemBinaryOp), bop = .add ∨ bop = .sub ∨ bop = .mul →
         ∀ (nodeName : String) (lhsVid outVid : ValueId)
         (envBin : Env CoreQuantScalar) (lhsOnnx : TensorVal UInt16),
        onnxBroadcastShape? xShape paramShape = some xShape →
        lhsOnnx.shape = xShape →
        envBin lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal lhsOnnx)) →
        envBin pUseVid = some (liftFp16Tensor pCoreVal) →
        ∃ yOnnx : TensorVal UInt16,
          evalOnnxCoreBinaryTensor "LayerNormalization" bop lhsOnnx pOnnx = .ok yOnnx ∧
          yOnnx.shape = xShape ∧
          (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
          evalNode onnxCoreQuantSem envBin {
            name := nodeName
            op := .elemBinary bop
            inputs := #[lhsVid, pUseVid]
            outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
          } = some (Env.set envBin outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))) := by
  have hParamCur : envCur paramVid =
      some (liftFp16Tensor (if paramIsConst then pOnnx else liftOnnxToCoreTensorVal pOnnx)) := by
    rw [st.hFrameLow paramVid hParamLt, hParamCore]
  have hParamLtCur : paramVid < curNextVid := Nat.lt_of_lt_of_le hParamLt st.hLe
  have hMkBin : ∀ (bop : ElemBinaryOp) (nodeName : String) (lhsVid pV outVid : ValueId)
      (envBin : Env CoreQuantScalar) (xC pC yC : TensorVal UInt16),
      evalCoreBinaryVal bop xC pC { shape := coreSh.toArray, dtype := .fp16 } = some [yC] →
      yC.shape = coreSh →
      envBin lhsVid = some (liftFp16Tensor xC) →
      envBin pV = some (liftFp16Tensor pC) →
      evalNode onnxCoreQuantSem envBin {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, pV]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envBin outVid (liftFp16Tensor yC)) := by
    intro bop nodeName lhsVid pV outVid envBin xC pC yC hEv hYCSh hEL hER
    exact evalSingleOutputNode_sem onnxCoreQuantSem envBin {
      name := nodeName
      op := .elemBinary bop
      inputs := #[lhsVid, pV]
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xC, liftFp16Tensor pC] outVid { shape := coreSh.toArray, dtype := .fp16 } yC rfl
      (by simp [lookupAll, hEL, hER])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEv])
      (by simpa using hYCSh)
  unfold prepareLayerNormParam at hPrep
  cases hLogX : logicalToDims? xShape with
  | some dX =>
    rw [hLogX] at hPrep
    have hCoreSelfX := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogX
    have hCoreEqX : coreSh = xShape := by
      rw [validateCoreLutShape_coreShape hValX, hCoreSelfX]
    cases paramIsConst with
    | true =>
      simp only [↓reduceIte] at hPrep hParamCur
      obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
      cases hPure
      refine ⟨envCur, pOnnx, by simpa using st, Nat.le_refl _, fun _ _ => rfl, hParamLtCur, hParamCur, hParamSh, ?_⟩
      intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
      have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
        liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
      rw [hLiftLhs] at hEL
      obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
        evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := pOnnx)
          (by rw [hLhsSh, hParamSh, ← hCoreEqX]; exact hChk)
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
        liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
      refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
        by rw [hLiftY]; exact hMkBin bop nodeName lhsVid paramVid outVid envBin lhsOnnx pOnnx yCore hEv hYSh hEL hER⟩
      unfold evalOnnxCoreBinaryTensor
      rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
      simp only [hEv, pure, Except.pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPrep hParamCur
      by_cases hSameRank : ((onnxShapeToCoreShape paramShape).length == coreSh.length) = true
      · simp only [hSameRank, ↓reduceIte] at hPrep
        obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
        cases hPure
        have hPCoreSh : (liftOnnxToCoreTensorVal pOnnx).shape = onnxShapeToCoreShape paramShape := by
          rw [liftOnnxToCoreTensorVal_shape, hParamSh]
        refine ⟨envCur, liftOnnxToCoreTensorVal pOnnx, by simpa using st, Nat.le_refl _, fun _ _ => rfl, hParamLtCur, hParamCur, hPCoreSh, ?_⟩
        intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
        have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
          liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
        rw [hLiftLhs] at hEL
        obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
          evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := liftOnnxToCoreTensorVal pOnnx)
            (by rw [hLhsSh, hPCoreSh, ← hCoreEqX]; exact hChk)
        have hAlignEq : alignToLogical? pOnnx.shape coreSh =
            alignToLogical? (liftOnnxToCoreTensorVal pOnnx).shape coreSh := by
          rw [hParamSh, hPCoreSh]
          match hP : paramShape with
          | [r, c] =>
            have hSR : (onnxShapeToCoreShape [r, c]).length = coreSh.length := beq_iff_eq.mp hSameRank
            dsimp only [onnxShapeToCoreShape] at hSR ⊢
            by_cases hr : (decide (r ≥ 2) && decide (c ≥ 1)) = true
            · simp only [hr, ↓reduceIte] at hSR ⊢
              have hCoreLen3 : coreSh.length = 3 := hSR.symm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
              unfold alignToLogical?
              simp [hCoreLen3]
            · have hrF : (decide (r ≥ 2) && decide (c ≥ 1)) = false := Bool.eq_false_iff.mpr hr
              simp only [hrF, Bool.false_eq_true, ↓reduceIte]
          | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
        have hLenOnnx : max lhsOnnx.shape.length pOnnx.shape.length = coreSh.length := by
          have hPShLe : pOnnx.shape.length ≤ coreSh.length := by
            have h1 : (onnxShapeToCoreShape paramShape).length = coreSh.length :=
              beq_iff_eq.mp hSameRank
            rw [hParamSh]
            unfold onnxShapeToCoreShape at h1
            split at h1
            · split at h1 <;> simp at h1 ⊢ <;> omega
            · simp at h1 ⊢; omega
          rw [hLhsSh, ← hCoreEqX]; omega
        have hLenCore : max lhsOnnx.shape.length (liftOnnxToCoreTensorVal pOnnx).shape.length = coreSh.length := by
          rw [hLhsSh, hPCoreSh, ← hCoreEqX, beq_iff_eq.mp hSameRank, Nat.max_self]
        have hEvOnnx : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := coreSh.toArray, dtype := .fp16 } =
            some [yCore] := by
          rw [evalCoreBinaryVal_rhs_same_align (p2 := liftOnnxToCoreTensorVal pOnnx)
            (by simpa using hLenOnnx) (by simpa using hLenCore) (by simpa using hAlignEq)
            (by rw [hParamSh, hPCoreSh]; exact (shapeProd_onnxShapeToCoreShape paramShape).symm)
            (fun i hi1 hi2 => (liftOnnxToCoreTensorVal_data pOnnx i hi2 hi1).symm)]
          exact hEv
        have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
          liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
        refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
          by rw [hLiftY]; exact hMkBin bop nodeName lhsVid paramVid outVid envBin lhsOnnx _ yCore hEv hYSh hEL hER⟩
        unfold evalOnnxCoreBinaryTensor
        rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
        simp only [hEvOnnx, pure, Except.pure]
      · have hSameF : ((onnxShapeToCoreShape paramShape).length == coreSh.length) = false :=
          Bool.eq_false_iff.mpr hSameRank
        simp only [hSameF, Bool.false_eq_true, ↓reduceIte] at hPrep
        have hBridgeHelper : ∀ (d : Nat) (targetSh : List Nat),
            paramShape = [1, d] → d > 0 →
            (targetSh = [1, 1, d] ∧ coreSh.length = 3 ∨ targetSh = [1, 1, 1, d] ∧ coreSh.length = 4) →
            checkCoreBinaryBroadcast "LayerNormalization" coreSh targetSh coreSh = .ok () →
            emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] targetSh curNextVid = (nv1, pUseVid, pNds) →
            pUseSh = targetSh →
            ∃ (envNext : Env CoreQuantScalar) (pCoreVal : TensorVal UInt16),
              CoreMacroState baseNextVid mp envOnnx envCore nv1 envNext (emitted ++ pNds) ∧
              curNextVid ≤ nv1 ∧
              (∀ v, v < curNextVid → envNext v = envCur v) ∧
              pUseVid < nv1 ∧
              envNext pUseVid = some (liftFp16Tensor pCoreVal) ∧
              pCoreVal.shape = pUseSh ∧
              (∀ (bop : ElemBinaryOp) (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
                 (nodeName : String) (lhsVid outVid : ValueId)
                 (envBin : Env CoreQuantScalar) (lhsOnnx : TensorVal UInt16),
                onnxBroadcastShape? xShape paramShape = some xShape →
                lhsOnnx.shape = xShape →
                envBin lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal lhsOnnx)) →
                envBin pUseVid = some (liftFp16Tensor pCoreVal) →
                ∃ yOnnx : TensorVal UInt16,
                  evalOnnxCoreBinaryTensor "LayerNormalization" bop lhsOnnx pOnnx = .ok yOnnx ∧
                  yOnnx.shape = xShape ∧
                  (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
                  evalNode onnxCoreQuantSem envBin {
                    name := nodeName
                    op := .elemBinary bop
                    inputs := #[lhsVid, pUseVid]
                    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
                  } = some (Env.set envBin outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))) := by
          intro d targetSh hPSh hd hTgt hChk hEmit hUSh
          have hLiftP : liftOnnxToCoreTensorVal pOnnx = pOnnx :=
            liftOnnxToCoreTensorVal_eq_self pOnnx (by rw [hParamSh, hPSh]; rfl)
          rw [hLiftP] at hParamCur
          have hProdTgt : shapeProd targetSh = shapeProd pOnnx.shape := by
            rw [hParamSh, hPSh]
            rcases hTgt with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [shapeProd]
          have hPosArr : (targetSh.toArray.all (· > 0)) = true := by
            rcases hTgt with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hd]
          let pRsh : TensorVal UInt16 := {
            shape := targetSh
            data := fun idx => pOnnx.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdTgt⟩
          }
          have hRsh : evalReshape targetSh.toArray pOnnx = some pRsh := by
            unfold evalReshape
            simp only [List.toList_toArray, hProdTgt, ↓reduceDIte, hPosArr, ↓reduceIte]
            rfl
          obtain ⟨envMid, hNv1, hLeOut, hNoLut, hEvalOnnx, hLowM, hHighM⟩ :=
            emitReshapeBridged_sim hEmit hParamLtCur hParamCur (hParamSh.trans hPSh) hRsh
          have hEvalCore : evalNodes coreFp16QuantSem envCur pNds =
              some (Env.set envMid pUseVid (liftFp16Tensor pRsh)) := by
            rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnx
          have stNext : CoreMacroState baseNextVid mp envOnnx envCore nv1
              (Env.set envMid pUseVid (liftFp16Tensor pRsh)) (emitted ++ pNds) :=
            st.appendSub (by omega) hEvalOnnx (fun _ => hEvalCore)
              (fun v hv => by
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
                exact hLowM v hv)
              (fun v hv => by
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
                exact hHighM v (by omega))
          refine ⟨Env.set envMid pUseVid (liftFp16Tensor pRsh), pRsh, stNext, by omega,
            fun v hv => by
              simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
              exact hLowM v hv,
            hNv1 ▸ Nat.lt_succ_self _, by simp [Env.set], hUSh.symm, ?_⟩
          intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
          have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
            liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
          rw [hLiftLhs] at hEL
          obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
            evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := pRsh)
              (by rw [hLhsSh, ← hCoreEqX]; exact hChk)
          have hAlignEq : alignToLogical? pOnnx.shape coreSh = alignToLogical? pRsh.shape coreSh := by
            rw [hParamSh, hPSh]; dsimp only [pRsh]
            unfold alignToLogical?
            rcases hTgt with ⟨rfl, hCLen⟩ | ⟨rfl, hCLen⟩ <;> simp [hd, hCLen]
          have hLen1 : max lhsOnnx.shape.length pOnnx.shape.length = coreSh.length := by
            rw [hLhsSh, ← hCoreEqX, hParamSh, hPSh]
            rcases hTgt with ⟨_, hCLen⟩ | ⟨_, hCLen⟩ <;> (simp only [List.length_cons, List.length_nil]; omega)
          have hLen2 : max lhsOnnx.shape.length pRsh.shape.length = coreSh.length := by
            rw [hLhsSh, ← hCoreEqX]; dsimp only [pRsh]
            rcases hTgt with ⟨rfl, hCLen⟩ | ⟨rfl, hCLen⟩ <;> (simp only [List.length_cons, List.length_nil]; omega)
          have hEvOnnx : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := coreSh.toArray, dtype := .fp16 } =
              some [yCore] := by
            rw [evalCoreBinaryVal_rhs_same_align (p2 := pRsh)
              (by simpa using hLen1) (by simpa using hLen2) (by simpa using hAlignEq)
              hProdTgt.symm (fun i hi1 hi2 => rfl)]
            exact hEv
          have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
            liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
          refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
            by rw [hLiftY]; exact hMkBin bop nodeName lhsVid pUseVid outVid envBin lhsOnnx pRsh yCore hEv hYSh hEL hER⟩
          unfold evalOnnxCoreBinaryTensor
          rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
          simp only [hEvOnnx, pure, Except.pure]
        split at hPrep
        · rename_i d _ _ k
          split at hPrep
          · rename_i hCond
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
            cases hEmit : emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] [1, 1, d] curNextVid with
            | mk nvR pairR =>
              rcases pairR with ⟨vidR, ndsR⟩
              rw [hEmit] at hPure; cases hPure
              exact hBridgeHelper d [1, 1, d] rfl hCond.1 (Or.inl ⟨rfl, rfl⟩) hChk hEmit rfl
          · cases hPrep
        · rename_i d _ _ w
          split at hPrep
          · rename_i hCond
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
            cases hEmit : emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] [1, 1, 1, d] curNextVid with
            | mk nvR pairR =>
              rcases pairR with ⟨vidR, ndsR⟩
              rw [hEmit] at hPure; cases hPure
              exact hBridgeHelper d [1, 1, 1, d] rfl hCond.1 (Or.inr ⟨rfl, rfl⟩) hChk hEmit rfl
          · cases hPrep
        · cases hPrep
  | none =>
    rw [hLogX] at hPrep
    obtain ⟨⟨nvL, p3Vid, p3Sh, pNdsL⟩, hLift, hRest⟩ := except_bind_ok hPrep
    obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hRest
    cases hPure
    have hValUnf := hValX
    unfold validateCoreLutShape at hValUnf
    rw [hLogX] at hValUnf
    match hXEq : xShape with
    | [m, k] =>
      dsimp only at hValUnf
      split at hValUnf
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hValUnf; cases hValUnf
        | some d3 =>
          rw [hLog3] at hValUnf
          obtain ⟨⟨⟩, _, hPureC⟩ := except_bind_ok hValUnf
          cases hPureC
          have hPPos : paramShape.all (· > 0) = true := by
            unfold checkCoreBinaryBroadcast at hChk
            rw [hLog3] at hChk
            cases hA1 : alignToLogical? [1, m, k] [1, m, k] with
            | none => rw [hA1] at hChk; cases hChk
            | some _ =>
              rw [hA1] at hChk
              cases hA2 : alignToLogical? pUseSh [1, m, k] with
              | none => rw [hA2] at hChk; cases hChk
              | some _ =>
                have hP3Pos : pUseSh.all (· > 0) = true := by
                  unfold alignToLogical? at hA2
                  split at hA2
                  · cases hA2
                  · rename_i hc; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hc
                    cases hA : pUseSh.all (· > 0)
                    · exact absurd hA hc.1
                    · rfl
                unfold liftBinaryOperand2D at hLift
                match hP : paramShape with
                | [r, c] =>
                  dsimp only at hLift
                  split at hLift
                  · cases hIn : lookupOnnxInitSpec inits paramName with
                    | none => rw [hIn] at hLift; cases hLift
                    | some _ => rw [hIn] at hLift; cases hLift; simpa using hP3Pos
                  · split at hLift
                    · cases hLift; simpa using hP3Pos
                    · cases hEm : emitReshapeBridged s!"{baseName}_r3d" paramVid
                          (onnxShapeToCoreShape [r, c]) [1, r, c] curNextVid with
                      | mk a b => rcases b with ⟨b1, b2⟩; rw [hEm] at hLift; cases hLift; simpa using hP3Pos
                | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
                  dsimp only at hLift; cases hLift; exact hP3Pos
          obtain ⟨envMid, hLeL, hVidLtL, hSh3Eq, hNoLutL, hEvalOnnxL, hEnvMidP, hLowL, hHighL⟩ :=
            liftBinaryOperand2D_sim hLift hParamLtCur hParamOnnx hParamCur hParamSh hInit hPPos
          have hEvalCoreL : evalNodes coreFp16QuantSem envCur pNds = some envMid := by
            rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLutL]; exact hEvalOnnxL
          have stNext := st.appendSub hLeL hEvalOnnxL (fun _ => hEvalCoreL) hLowL hHighL
          refine ⟨envMid, liftOnnxTensorVal2DTo3D pOnnx, stNext, hLeL, hLowL, hVidLtL, hEnvMidP, hSh3Eq.symm, ?_⟩
          intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
          have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = liftOnnxTensorVal2DTo3D lhsOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hLhsSh hCond.1 hCond.2
          rw [hLiftLhs] at hEL
          have hLhs3Sh : (liftOnnxTensorVal2DTo3D lhsOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases lhsOnnx with | mk sh data => dsimp only at hLhsSh; subst hLhsSh; rfl
          obtain ⟨yCore, hEv, hYCoreSh, hYCoreNN⟩ :=
            evalCoreBinaryVal_of_check hBop (xCore := liftOnnxTensorVal2DTo3D lhsOnnx)
              (zCore := liftOnnxTensorVal2DTo3D pOnnx) (by rw [hLhs3Sh, ← hSh3Eq]; exact hChk)
          have hFail2D : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := #[m, k], dtype := .fp16 } = none := by
            unfold evalCoreBinaryVal
            have hDtF : (DType.fp16 != DType.fp16) = false := rfl
            simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
            split
            · rfl
            · split
              · rfl
              · rename_i _ hOut; rw [hLogX] at hOut; cases hOut
          have hProdY : shapeProd [m, k] = shapeProd yCore.shape := by
            rw [hYCoreSh]; simp [shapeProd]
          let yOnnx : TensorVal UInt16 := {
            shape := [m, k]
            data := fun idx => yCore.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
          }
          have hFallback : evalOnnxPeBinary2DFallback bop lhsOnnx pOnnx [m, k] = some yOnnx := by
            unfold evalOnnxPeBinary2DFallback
            simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hEv,
              hYCoreSh, ↓reduceDIte, Option.some.injEq]
            apply tensorVal_ext_u16
            · rfl
            · intro i hi1 hi2; rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yCore := by
            apply tensorVal_ext_u16
            · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, yOnnx, hCond.1, hCond.2, hYCoreSh]
            · intro i hi1 hi2
              simp [liftOnnxToCoreTensorVal, yOnnx]
          refine ⟨yOnnx, ?_, rfl, fun idx => hYCoreNN _,
            by rw [hLiftY]; exact hMkBin bop nodeName lhsVid pUseVid outVid envBin _ _ yCore hEv hYCoreSh hEL hER⟩
          unfold evalOnnxCoreBinaryTensor
          simp only [hLhsSh, hParamSh, hBcast, hFail2D, hFallback, pure, Except.pure]
      · cases hValUnf
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hValUnf; cases hValUnf

/-- Extract broadcast and shape-case invariants directly from `resolveCoreReduceStep`. -/
theorem resolveCoreReduceStep_props
    {opName : String} {op : ReduceOp} {inShape redOnnxSh redCoreSh : List Nat}
    {axes emitAxes : Array Nat}
    (hRes : resolveCoreReduceStep opName op inShape axes = .ok (redOnnxSh, redCoreSh, emitAxes))
    (hPos : inShape.all (· > 0) = true) :
    onnxBroadcastShape? inShape redOnnxSh = some inShape ∧
    redCoreSh = onnxShapeToCoreShape redOnnxSh ∧
    ((logicalToDims? inShape).isSome → (logicalToDims? redOnnxSh).isSome) ∧
    (∀ m k, inShape = [m, k] → m ≥ 2 → redOnnxSh = [m, 1]) := by
  unfold resolveCoreReduceStep at hRes
  dsimp only at hRes
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hRes
    obtain ⟨⟨⟩, _, hRes⟩ := except_bind_ok hRes
    cases hLogOut : logicalToDims? (onnxReduceKeepDimsShape inShape axes) with
    | none => rw [hLogOut] at hRes; cases hRes
    | some outD =>
      rw [hLogOut] at hRes
      cases hPA : parseCoreReduceAxesLogical? inShape.length axes with
      | none => rw [hPA] at hRes; cases hRes
      | some rcRhRw =>
        rcases rcRhRw with ⟨rc, rh, rw_⟩
        rw [hPA] at hRes
        obtain ⟨_, hRes⟩ := except_ite_throw_ok hRes
        obtain ⟨_, hRes⟩ := except_ite_throw_ok hRes
        have hEqs : redOnnxSh = onnxReduceKeepDimsShape inShape axes ∧
            redCoreSh = onnxReduceKeepDimsShape inShape axes := by
          split at hRes
          · cases hRes; exact ⟨rfl, rfl⟩
          · split at hRes
            · cases op with
              | mean => dsimp only at hRes; split at hRes <;> cases hRes; exact ⟨rfl, rfl⟩
              | max => cases hRes; exact ⟨rfl, rfl⟩
              | invSum =>
                dsimp only at hRes
                obtain ⟨⟨⟩, _, hP⟩ := except_bind_ok hRes
                cases hP; exact ⟨rfl, rfl⟩
              | sum | min | l1 | sumSquare | l2 | rsqrtSumSquare | rsqrtMeanSquare => cases hRes
            · cases hRes
        rcases hEqs with ⟨rfl, rfl⟩
        refine ⟨onnxBroadcastShape?_reduceKeepDims hPos,
          (onnxShapeToCoreShape_eq_self_of_logicalToDims hLogOut).symm,
          fun _ => by simp [hLogOut], ?_⟩
        intro m k hIn hm
        subst hIn
        unfold logicalToDims? at hLog
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => omega
          | succ _ => cases hLog
  | none =>
    rw [hLog] at hRes
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hRes
      split at hRes
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hRes; cases hRes
        | some d3 =>
          rw [hLog3] at hRes
          obtain ⟨⟨⟩, _, hP⟩ := except_bind_ok hRes
          cases hP
          refine ⟨?_, ?_, (fun h => by cases h), (fun m' k' hEq _ => by cases hEq; rfl)⟩
          · unfold onnxBroadcastShape?
            dsimp only
            simp only [List.length_cons, List.length_nil, Nat.max_self, Nat.sub_self,
              List.replicate_zero, List.nil_append]
            apply onnxBroadcastShapeAux_self [m, k] [m, 1] rfl hPos
            intro i hi
            match i with
            | 0 => left; rfl
            | 1 => right; rfl
            | _ + 2 => simp at hi; omega
          · dsimp only [onnxShapeToCoreShape]
            have hm2 : m ≥ 2 := hCond.1.1.1
            have hk1 : k ≥ 1 := hCond.1.1.2
            have _ := hk1
            simp [hm2]
      · cases hRes
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hRes; cases hRes

end Vane.Proofs.E2E
