module

public import Vane.Proofs.E2E.SimNormAct.Lut
public import Vane.Proofs.E2E.SimNormAct.ReduceMean
public import Vane.Proofs.E2E.SimNormAct.Norm
import all Vane.Frontend.Lower
import all Vane.Pe
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
# ONNX → CoreIR Normalization & Activation Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimNormAct`)

Per-op simulation lemmas for normalization, reduction, and activation operators. `GroupNormalization` and `BatchNormalization` (with their shared broadcast / reduce helpers) are kept here; LUT ops, `ReduceMean`, and `Softmax`/`LayerNormalization`/`Neg`/`RMSNormalization` live in the `SimNormAct.Lut`, `SimNormAct.ReduceMean`, and `SimNormAct.Norm` submodules, publicly re-exported above.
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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Lightweight root-only `Except` / `have` / `ite` peelers
-- ============================================================================

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β} {P : Prop}
    (hk : f a = r → P) : (have x := a; f x) = r → P := hk

private theorem except_throw_cps {ε α β : Type} {e : ε} {k : α → Except ε β} {r : β} {P : Prop} :
    (throw e >>= k) = .ok r → P :=
  fun h => nomatch h

private theorem except_ite_throw_jp {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : c = false → k () = .ok r → P) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  cases c with | true => exact except_throw_cps | false => exact hk rfl

private theorem except_ite_prop_throw_jp {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : ¬p → k () = .ok r → P) :
    (have __do_jp := k; if p then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  intro h
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact hk hp h

private theorem except_bind_cps {ε α β : Type} {m : Except ε α}
    {k : α → Except ε β} {r : β} {P : Prop}
    (hk : ∀ a, m = .ok a → k a = .ok r → P) :
    (m >>= k) = .ok r → P := by
  cases m with | error _ => exact fun h => nomatch h | ok a => exact hk a rfl

private theorem env_set_same {α : Type} (env : Env α) (k : Nat) (v : TensorVal α) :
    Env.set env k v k = some v := by
  simp [Env.set]

private theorem env_set_ne {α : Type} (env : Env α) (k k' : Nat) (v : TensorVal α) (hne : k' ≠ k) :
    Env.set env k v k' = env k' := by
  simp [Env.set, beq_false_of_ne hne]

private theorem logicalToDims?_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by
  change (if (decide (c > 0) && decide (h > 0) && decide (w > 0)) = true
    then some ({ c := c, h := h, w := w } : TensorDims) else none) = _
  rw [ite_eq_left (by simp [hc, hh, hw])]

private theorem logicalToDims?_3d {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    logicalToDims? [1, c, t] = some { c := c, h := 1, w := t } := by
  change (if (decide (1 > 0) && decide (c > 0) && decide (t > 0)) = true
    then some ({ c := 1 * c, h := 1, w := t } : TensorDims) else none) = _
  rw [ite_eq_left (by simp [hc, ht]), Nat.one_mul]

private theorem except_have_eq {α β : Type} {a : α} {f : α → β} {r : β}
    (h : f a = r) : (have x := a; f x) = r := h

private theorem except_bind_ok_eq {ε α β : Type} {m : Except ε α} {a : α}
    {k : α → Except ε β} {r : Except ε β} (hm : m = .ok a) (hk : k a = r) :
    (m >>= k) = r := by
  rw [hm]; exact hk

private theorem except_ite_throw_false_eq {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : Except ε β}
    (hc : c = false) (hk : k () = r) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = r := by
  rw [hc]; exact hk

private theorem except_ite_prop_throw_false_eq {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε β} {r : Except ε β}
    (hp : ¬p) (hk : k () = r) :
    (have __do_jp := k; if p then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = r := by
  show (if p then (throw e : Except ε Unit) >>= k else k ()) = r
  rw [ite_eq_right hp]; exact hk

-- ============================================================================
-- 8. GroupNormalization (opset ≥ 21)
-- ============================================================================

private theorem validateTensorDims_of_bounds {c h w : Nat} (label : String)
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    validateTensorDims { c := c, h := h, w := w } label = .ok () := by
  unfold validateTensorDims
  have h1 : (c == 0 || c > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h2 : (h == 0 || h > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h3 : (w == 0 || w > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

private theorem validateCoreLutShape_4d {c h w : Nat} (opName : String)
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    validateCoreLutShape opName [1, c, h, w] = .ok [1, c, h, w] := by
  unfold validateCoreLutShape
  rw [logicalToDims?_4d hc.1 hh.1 hw.1]
  simp only [bind, Except.bind, pure, Except.pure, validateTensorDims_of_bounds opName hc hh hw]

private theorem resolveCoreReduceStep_gn_all {c h w : Nat}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    resolveCoreReduceStep "GroupNormalization" .mean [1, c, h, w] #[1, 2, 3] =
      .ok ([1, 1, 1, 1], [1, 1, 1, 1], #[1, 2, 3]) := by
  unfold resolveCoreReduceStep
  have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[1, 2, 3] = [1, 1, 1, 1] := rfl
  have hLogOut : logicalToDims? [1, 1, 1, 1] = some { c := 1, h := 1, w := 1 } :=
    logicalToDims?_4d (by decide) (by decide) (by decide)
  have hParse : parseCoreReduceAxesLogical? 4 #[1, 2, 3] = some (true, true, true) := by decide
  rw [hRed, logicalToDims?_4d hc.1 hh.1 hw.1]
  simp only [bind, Except.bind, pure, Except.pure,
    validateTensorDims_of_bounds "GroupNormalization" hc hh hw, hLogOut,
    List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
    bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]

private theorem resolveCoreReduceStep_gn_hw {c h w : Nat}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    resolveCoreReduceStep "GroupNormalization" .mean [1, c, h, w] #[2, 3] =
      .ok ([1, c, 1, 1], [1, c, 1, 1], #[2, 3]) := by
  unfold resolveCoreReduceStep
  have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[2, 3] = [1, c, 1, 1] := rfl
  have hLogOut : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } :=
    logicalToDims?_4d hc.1 (by decide) (by decide)
  have hParse : parseCoreReduceAxesLogical? 4 #[2, 3] = some (false, true, true) := by decide
  rw [hRed, logicalToDims?_4d hc.1 hh.1 hw.1]
  simp only [bind, Except.bind, pure, Except.pure,
    validateTensorDims_of_bounds "GroupNormalization" hc hh hw, hLogOut,
    List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
    bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]

private theorem checkCoreBinaryBroadcast_4d_red {opName : String} {wc wh ww rc : Nat}
    (hc : 0 < wc) (hh : 0 < wh) (hw : 0 < ww) (hrc : rc = 1 ∨ rc = wc) :
    checkCoreBinaryBroadcast opName [1, wc, wh, ww] [1, rc, 1, 1] [1, wc, wh, ww] = .ok () := by
  unfold checkCoreBinaryBroadcast
  have hrcPos : 0 < rc := by rcases hrc with rfl | rfl <;> omega
  have hL : alignToLogical? [1, wc, wh, ww] [1, wc, wh, ww] = some { c := wc, h := wh, w := ww } := by
    change (if (![1, wc, wh, ww].all (· > 0) || false) = true then none
      else if (decide (wc > 0) && decide (wh > 0) && decide (ww > 0) &&
        (wc == wc || wc == 1) && (wh == wh || wh == 1) && (ww == ww || ww == 1)) = true
      then some ({ c := wc, h := wh, w := ww } : TensorDims) else none) = _
    simp [hc, hh, hw]
  have hR : alignToLogical? [1, rc, 1, 1] [1, wc, wh, ww] = some { c := rc, h := 1, w := 1 } := by
    change (if (![1, rc, 1, 1].all (· > 0) || false) = true then none
      else if (decide (wc > 0) && decide (wh > 0) && decide (ww > 0) &&
        (rc == wc || rc == 1) && (1 == wh || 1 == 1) && (1 == ww || 1 == 1)) = true
      then some ({ c := rc, h := 1, w := 1 } : TensorDims) else none) = _
    rcases hrc with rfl | rfl <;> simp [hc, hh, hw, hrcPos]
  have hBc : bcastCompatible { c := wc, h := wh, w := ww } { c := rc, h := 1, w := 1 }
      { c := wc, h := wh, w := ww } = true := by
    unfold bcastCompatible; rcases hrc with rfl | rfl <;> (simp; omega)
  rw [logicalToDims?_4d hc hh hw, hL, hR]; dsimp -zetaHave only; rw [hBc]; rfl

private theorem checkCoreBinaryBroadcast_3d_param {opName : String} {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    checkCoreBinaryBroadcast opName [1, c, t] [1, c, 1] [1, c, t] = .ok () := by
  unfold checkCoreBinaryBroadcast
  have hL : alignToLogical? [1, c, t] [1, c, t] = some { c := c, h := 1, w := t } := by
    change (if (![1, c, t].all (· > 0) || false) = true then none
      else if (decide (1 > 0) && decide (c > 0) && decide (t > 0) &&
        ((1 == 1 && c == c) || (1 == 1 && c == 1)) && (t == t || t == 1)) = true
      then some ({ c := 1 * c, h := 1, w := t } : TensorDims) else none) = _
    simp [hc, ht]
  have hR : alignToLogical? [1, c, 1] [1, c, t] = some { c := c, h := 1, w := 1 } := by
    change (if (![1, c, 1].all (· > 0) || false) = true then none
      else if (decide (1 > 0) && decide (c > 0) && decide (t > 0) &&
        ((1 == 1 && c == c) || (1 == 1 && c == 1)) && (1 == t || 1 == 1)) = true
      then some ({ c := 1 * c, h := 1, w := 1 } : TensorDims) else none) = _
    simp [hc, ht]
  have hBc : bcastCompatible { c := c, h := 1, w := t } { c := c, h := 1, w := 1 }
      { c := c, h := 1, w := t } = true := by
    unfold bcastCompatible; simp; omega
  rw [logicalToDims?_3d hc ht, hL, hR]; dsimp -zetaHave only; rw [hBc]; rfl

private theorem onnxBroadcastShape?_4d_red {wc wh ww rc : Nat}
    (hc : 0 < wc) (hh : 0 < wh) (hw : 0 < ww) (hrc : rc = 1 ∨ rc = wc) :
    onnxBroadcastShape? [1, wc, wh, ww] [1, rc, 1, 1] = some [1, wc, wh, ww] := by
  unfold onnxBroadcastShape?
  rcases hrc with rfl | rfl
  · simp [onnxBroadcastShapeAux, show wc ≠ 0 by omega, show wh ≠ 0 by omega, show ww ≠ 0 by omega]
    by_cases h1 : wc = 1 <;> by_cases h2 : wh = 1 <;> by_cases h3 : ww = 1 <;> simp [h1, h2, h3]
  · simp [onnxBroadcastShapeAux, show rc ≠ 0 by omega, show wh ≠ 0 by omega, show ww ≠ 0 by omega]
    by_cases h2 : wh = 1 <;> by_cases h3 : ww = 1 <;> simp [h2, h3]

private theorem onnxBroadcastShape?_3d_param {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    onnxBroadcastShape? [1, c, t] [1, c, 1] = some [1, c, t] := by
  unfold onnxBroadcastShape?
  simp [onnxBroadcastShapeAux, show c ≠ 0 by omega, show t ≠ 0 by omega]
  by_cases h2 : t = 1 <;> simp [h2]

private theorem evalOnnxCoreBinaryTensor_4d_or_3d_step
    {opName : String} {bop : ElemBinaryOp} (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {nodeName : String} {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xVal pVal : TensorVal UInt16}
    {outSh pSh : List Nat}
    (hBcast : onnxBroadcastShape? outSh pSh = some outSh)
    (hChk : checkCoreBinaryBroadcast opName outSh pSh outSh = .ok ())
    (hXSh : xVal.shape = outSh) (hPSh : pVal.shape = pSh)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor xVal))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor pVal)) :
    ∃ yVal : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName bop xVal pVal = .ok yVal ∧
      yVal.shape = outSh ∧
      (∀ idx, isF16NaN (yVal.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd = some (Env.set envCur outVid (liftFp16Tensor yVal)) := by
  have hChk' : checkCoreBinaryBroadcast opName xVal.shape pVal.shape outSh = .ok () := by
    rw [hXSh, hPSh]; exact hChk
  obtain ⟨yVal, hEv, hYSh, hYNN⟩ := evalCoreBinaryVal_of_check hBop hChk'
  refine ⟨yVal, ?_, hYSh, hYNN, ?_⟩
  · unfold evalOnnxCoreBinaryTensor
    rw [hXSh, hPSh, hBcast]
    simp only [pure, Except.pure, hEv]
  · exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor xVal, liftFp16Tensor pVal]
      outVid _ yVal rfl
      (by simp [lookupAll, hEnvL, hEnvR])
      (by
        dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          unliftFp16Tensors?, coreFp16EvalCompute]
        rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor]
        dsimp only; rw [hEv]; rfl)
      (by simpa using hYSh)

private theorem evalReshape_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {inVid outVid : ValueId} {target : Array Nat} {x y : TensorVal UInt16}
    (hIn : env inVid = some (liftFp16Tensor x))
    (hRsh : evalReshape target x = some y) (hYSh : y.shape = target.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .reshape target,
        inputs := #[inVid], outputs := #[(outVid, { shape := target, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hIn])
    (by
      dsimp only [onnxCoreQuantSem, mkCoreSemantics]
      rw [evalReshape_liftFp16Tensor target x y hRsh]; rfl)
    hYSh

private theorem emitGroupNormCore7_sim
    {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {baseName : String} {inVid : ValueId}
    {wc wh ww rc : Nat} {axes : Array Nat} {epsBits : UInt16}
    {xWork : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hc : 0 < wc ∧ wc ≤ 65535) (hh : 0 < wh ∧ wh ≤ 65535) (hw : 0 < ww ∧ ww ≤ 65535)
    (hAxesCase : (rc = 1 ∧ axes = #[1, 2, 3]) ∨ (rc = wc ∧ axes = #[2, 3]))
    (hRsqrtLut : checkUnshiftedGeneralLut "GroupNormalization" (.rsqrt 0.0) = .ok ())
    (hInLt : inVid < curNextVid)
    (hInEnv : envCur inVid = some (liftFp16Tensor xWork))
    (hXSh : xWork.shape = [1, wc, wh, ww]) :
    let res := emitGroupNormCore7 baseName inVid [1, wc, wh, ww] [1, rc, 1, 1] axes epsBits curNextVid
    ∃ (muVal diffVal sqVal varVal varEpsVal invStdVal normVal : TensorVal UInt16)
      (envOut : Env CoreQuantScalar),
      evalOnnxCoreReduceTensor "GroupNormalization" .mean axes 0 xWork = .ok muVal ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .sub xWork muVal = .ok diffVal ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" .square diffVal = .ok sqVal ∧
      evalOnnxCoreReduceTensor "GroupNormalization" .mean axes 0 sqVal = .ok varVal ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) varVal = .ok varEpsVal ∧
      evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEpsVal = .ok invStdVal ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .mul diffVal invStdVal = .ok normVal ∧
      normVal.shape = [1, wc, wh, ww] ∧
      res.1 = curNextVid + 7 ∧
      res.2.1 = curNextVid + 6 ∧
      envOut (curNextVid + 6) = some (liftFp16Tensor normVal) ∧
      CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 7) envOut (emitted ++ res.2.2) := by
  dsimp only [emitGroupNormCore7]
  have hrcBounds : 0 < rc ∧ rc ≤ 65535 := by
    rcases hAxesCase with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ⟨by decide, by decide⟩; exact hc
  have hrcDisj : rc = 1 ∨ rc = wc := by
    rcases hAxesCase with ⟨h1, _⟩ | ⟨h2, _⟩; exact Or.inl h1; exact Or.inr h2
  have hValWork := validateCoreLutShape_4d "GroupNormalization" hc hh hw
  have hValRed := validateCoreLutShape_4d "GroupNormalization" hrcBounds (h := 1) (w := 1) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have hResRed : resolveCoreReduceStep "GroupNormalization" .mean [1, wc, wh, ww] axes =
      .ok ([1, rc, 1, 1], [1, rc, 1, 1], axes) := by
    rcases hAxesCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact resolveCoreReduceStep_gn_all hc hh hw
    · exact resolveCoreReduceStep_gn_hw hc hh hw
  have hBcastRed := onnxBroadcastShape?_4d_red hc.1 hh.1 hw.1 hrcDisj
  have hBinChk := checkCoreBinaryBroadcast_4d_red (opName := "GroupNormalization") hc.1 hh.1 hw.1 hrcDisj
  have hLiftX : liftOnnxToCoreTensorVal xWork = xWork := liftOnnxToCoreTensorVal_eq_self xWork (by rw [hXSh]; rfl)
  obtain ⟨muVal, hEvalMean, hMuSh, _, hMeanNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean") (outVid := curNextVid)
      (Or.inl rfl) hResRed hXSh (by rw [hLiftX]; exact hInEnv)
  rw [liftOnnxToCoreTensorVal_eq_self muVal (by rw [hMuSh]; rfl)] at hMeanNd
  let env1 := Env.set envCur curNextVid (liftFp16Tensor muVal)
  let st1 := st.stepNoLut _ _ (fun _ h => by cases h) hMeanNd
  have hEnv1X : env1 inVid = some (liftFp16Tensor xWork) := by
    dsimp only [env1]; rw [env_set_ne _ _ _ _ (Nat.ne_of_lt hInLt)]; exact hInEnv
  obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inl rfl)) (nodeName := s!"{baseName}_sub")
      (outVid := curNextVid + 1) hBcastRed hBinChk hXSh hMuSh hEnv1X (env_set_same envCur curNextVid _)
  let env2 := Env.set env1 (curNextVid + 1) (liftFp16Tensor diffVal)
  let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hSubNd
  have hLiftDiff : liftOnnxToCoreTensorVal diffVal = diffVal := liftOnnxToCoreTensorVal_eq_self diffVal (by rw [hDiffSh]; rfl)
  obtain ⟨sqVal, hEvalSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq") (outVid := curNextVid + 2)
      (dagOp := .peSquare) rfl hValWork hDiffSh (by rw [hLiftDiff]; exact env_set_same env1 (curNextVid + 1) _)
  have hLiftSq : liftOnnxToCoreTensorVal sqVal = sqVal := liftOnnxToCoreTensorVal_eq_self sqVal (by rw [hSqSh]; rfl)
  rw [hLiftSq] at hSqNd
  let env3 := Env.set env2 (curNextVid + 2) (liftFp16Tensor sqVal)
  let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hSqNd
  obtain ⟨varVal, hEvalVar, hVarSh, _, hVarNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_var") (outVid := curNextVid + 3)
      (Or.inl rfl) hResRed hSqSh (by rw [hLiftSq]; exact env_set_same env2 (curNextVid + 2) _)
  have hLiftVar : liftOnnxToCoreTensorVal varVal = varVal := liftOnnxToCoreTensorVal_eq_self varVal (by rw [hVarSh]; rfl)
  rw [hLiftVar] at hVarNd
  let env4 := Env.set env3 (curNextVid + 3) (liftFp16Tensor varVal)
  let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hVarNd
  obtain ⟨varEpsVal, hEvalEps, hVarEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps") (outVid := curNextVid + 4)
      (dagOp := .peChain none (some epsBits) none) rfl hValRed hVarSh (by rw [hLiftVar]; exact env_set_same env3 (curNextVid + 3) _)
  have hLiftEps : liftOnnxToCoreTensorVal varEpsVal = varEpsVal := liftOnnxToCoreTensorVal_eq_self varEpsVal (by rw [hVarEpsSh]; rfl)
  rw [hLiftEps] at hEpsNd
  let env5 := Env.set env4 (curNextVid + 4) (liftFp16Tensor varEpsVal)
  let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hEpsNd
  obtain ⟨invStdVal, hEvalRsqrt, hInvStdSh, _, hRsqrtOnnx, hRsqrtCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt") (outVid := curNextVid + 5)
      hValRed hRsqrtLut hVarEpsSh (by rw [hLiftEps]; exact env_set_same env4 (curNextVid + 4) _)
  rw [liftOnnxToCoreTensorVal_eq_self invStdVal (by rw [hInvStdSh]; rfl)] at hRsqrtOnnx hRsqrtCore
  let env6 := Env.set env5 (curNextVid + 5) (liftFp16Tensor invStdVal)
  let st6 := st5.stepSingle _ _ hRsqrtOnnx (fun _ => hRsqrtCore)
  have hEnv6Diff : env6 (curNextVid + 1) = some (liftFp16Tensor diffVal) := by
    dsimp only [env6, env5, env4, env3, env2]
    rw [env_set_ne, env_set_ne, env_set_ne, env_set_ne, env_set_same] <;> omega
  obtain ⟨normVal, hEvalNorm, hNormSh, _, hNormNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_norm")
      (outVid := curNextVid + 6) hBcastRed hBinChk hDiffSh hInvStdSh hEnv6Diff (env_set_same env5 (curNextVid + 5) _)
  let env7 := Env.set env6 (curNextVid + 6) (liftFp16Tensor normVal)
  let st7 := st6.stepNoLut _ _ (fun _ h => by cases h) hNormNd
  refine ⟨muVal, diffVal, sqVal, varVal, varEpsVal, invStdVal, normVal, env7,
    hEvalMean, hEvalSub, hEvalSq, hEvalVar, hEvalEps, hEvalRsqrt, hEvalNorm,
    hNormSh, rfl, rfl, env_set_same _ _ _, ?_⟩
  simpa [List.append_assoc] using st7

private theorem evalReshape_const_param {spec : OnnxInitSpec} {c : Nat} {paramSh : List Nat}
    (hSpecSh : spec.shape = [c]) (hc : 0 < c)
    (hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1]) :
    let raw : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }
    let reshaped : TensorVal UInt16 := {
      shape := paramSh
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }
    evalReshape paramSh.toArray raw = some reshaped ∧
    paramSh.all (· > 0) = true ∧
    spec.fp16Bytes.size = 2 * shapeProd paramSh := by
  intro raw reshaped
  have hProd : shapeProd paramSh = shapeProd raw.shape := by
    rcases hParamCase with rfl | rfl <;> simp [raw, hSpecSh, shapeProd, Nat.one_mul, Nat.mul_one]
  have hPos : paramSh.all (· > 0) = true := by
    rcases hParamCase with rfl | rfl <;> simp [hc]
  have hPosArr : paramSh.toArray.all (· > 0) = true := by
    rw [← Array.all_toList]; simpa using hPos
  have hSz : spec.fp16Bytes.size = 2 * shapeProd paramSh := by
    rw [hProd]; exact spec.bytesSize
  refine ⟨?_, hPos, hSz⟩
  unfold evalReshape
  simp only [List.toList_toArray, hProd, ↓reduceDIte, hPosArr, ↓reduceIte, Option.some.injEq]
  apply tensorVal_ext_u16 rfl; intro _ _ _; rfl

private def GroupNormBranchSpec (epsBits : UInt16) (is3D : Bool) (c h w g : Nat)
    (xOnnx x4 normVal : TensorVal UInt16) : Prop :=
  (g = 1 ∧
    ∃ mu diff sq var varEps invStd norm4,
      evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 x4 = .ok mu ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .sub x4 mu = .ok diff ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" .square diff = .ok sq ∧
      evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 sq = .ok var ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var = .ok varEps ∧
      evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd = .ok norm4 ∧
      (is3D = false → norm4 = normVal) ∧
      (is3D = true → evalReshape #[1, c, w] norm4 = some normVal)) ∨
  (g ≠ 1 ∧
    let gH := (c / g) * h
    ¬ (gH > 65535) ∧
    (!(g <= 384 || (gH == 1 && w <= 512))) = false ∧
    ∃ xG mu diff sq var varEps invStd normG,
      evalReshape #[1, g, gH, w] x4 = some xG ∧
      evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 xG = .ok mu ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .sub xG mu = .ok diff ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" .square diff = .ok sq ∧
      evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 sq = .ok var ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var = .ok varEps ∧
      evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd = .ok normG ∧
      evalReshape xOnnx.shape.toArray normG = some normVal)

private theorem emitGroupNormBranch_sim
    {nextVid nvNorm : Nat} {mp : OnnxLowerMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {baseName : String} {xVid vNorm : ValueId} {xShape : List Nat}
    {is3D : Bool} {c h w g : Nat} {epsBits : UInt16} {normNds : List (IRNode CoreOp)}
    {xOnnx x4 : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xShape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xShape = [1, c, w]))
    (hMod : c % g = 0) (hGSizePos : 0 < c / g) (hGBounds : 0 < g ∧ g ≤ 65535)
    (hRsqrtLut : checkUnshiftedGeneralLut "GroupNormalization" (.rsqrt 0.0) = .ok ())
    (hXLt : xVid < nextVid) (hXCore : envCore xVid = some (liftFp16Tensor xOnnx))
    (hXSh : xOnnx.shape = xShape) (hX4Sh : x4.shape = [1, c, h, w])
    (hX4_4D : is3D = false → x4 = xOnnx)
    (hX4_3D : is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4)
    (hX4Dat : ∀ i (h1 : i < shapeProd x4.shape) (h2 : i < shapeProd xOnnx.shape), x4.data ⟨i, h1⟩ = xOnnx.data ⟨i, h2⟩)
    (hNormBranch : emitGroupNormBranch baseName xVid xShape is3D c h w g (c / g) epsBits nextVid =
      .ok (nvNorm, vNorm, normNds)) :
    ∃ (normVal : TensorVal UInt16) (envNorm : Env CoreQuantScalar),
      normVal.shape = xShape ∧ vNorm < nvNorm ∧
      envNorm vNorm = some (liftFp16Tensor normVal) ∧
      CoreMacroState nextVid mp envOnnx envCore nvNorm envNorm normNds ∧
      GroupNormBranchSpec epsBits is3D c h w g xOnnx x4 normVal := by
  let st0 := CoreMacroState.init hRel
  revert hNormBranch; unfold emitGroupNormBranch
  by_cases hG1 : g = 1
  · rw [beq_iff_eq.mpr hG1, ite_eq_left rfl]
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      intro hNB; cases hNB
      have hX4Eq : x4 = xOnnx := hX4_4D rfl; subst hX4Eq
      obtain ⟨mu, diff, sq, var, varEps, invStd, norm4, envOut,
        hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormSh, hRes1, hRes2, hEnvOut, stOut⟩ :=
        emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
          st0 hcB hhB hwB (Or.inl ⟨rfl, rfl⟩) hRsqrtLut hXLt hXCore hXSh
      refine ⟨norm4, envOut, hNormSh, by rw [hRes1, hRes2]; exact Nat.lt_succ_self _,
        by rw [hRes2]; exact hEnvOut, by rw [hRes1]; simpa using stOut,
        Or.inl ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4,
          hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, fun _ => rfl, fun hF => by cases hF⟩⟩
    · simp only [↓reduceIte]
      intro hNB; cases hNB
      have hLiftNd := evalReshape_node_sim (nodeName := s!"{baseName}_x4d") (outVid := nextVid)
        hXCore (hX4_3D rfl) hX4Sh
      let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hLiftNd
      obtain ⟨mu, diff, sq, var, varEps, invStd, norm4, envCore7,
        hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNorm4Sh, hRes1, hRes2, hEnvCore7, stCore7⟩ :=
        emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
          st1 hcB hhB hwB (Or.inl ⟨rfl, rfl⟩) hRsqrtLut
          (Nat.lt_succ_self nextVid) (env_set_same _ _ _) hX4Sh
      have hProd3 : shapeProd norm4.shape = shapeProd [1, c, w] := by
        rw [hNorm4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      obtain ⟨n3, hRsh3, hN3Sh, _, _⟩ := evalReshape_of_prod_pos hProd3 (by simp [hcB.1, hwB.1])
      have hUnliftNd := evalReshape_node_sim (nodeName := s!"{baseName}_unlift") (outVid := nextVid + 1 + 7)
        hEnvCore7 hRsh3 hN3Sh
      let envOut := Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor n3)
      let stOut := stCore7.stepNoLut _ _ (fun _ h => by cases h) hUnliftNd
      refine ⟨n3, envOut, hN3Sh, Nat.lt_succ_self _, by rw [hRes1]; exact env_set_same _ _ _, ?_,
        Or.inl ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4,
          hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, (fun hF => by cases hF), fun _ => hRsh3⟩⟩
      rw [hRes1, hRes2]; simpa [List.append_assoc] using stOut
  · rw [beq_false_of_ne hG1, ite_eq_right Bool.false_ne_true]
    refine have_elim (except_ite_prop_throw_jp fun hGHLe => except_ite_throw_jp fun hG384 => ?_)
    intro hNB; cases hNB
    let gH := (c / g) * h
    have hGHBounds : 0 < gH ∧ gH ≤ 65535 := ⟨Nat.mul_pos hGSizePos hhB.1, by dsimp only [gH]; omega⟩
    have hGProd : g * (c / g) = c := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod)
    have hProdG_x : shapeProd xOnnx.shape = shapeProd [1, g, gH, w] := by
      have hEq : shapeProd xOnnx.shape = c * h * w := by
        rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [hEq]; simp only [shapeProd, gH, Nat.one_mul, Nat.mul_one]
      calc c * h * w = (g * (c / g)) * h * w := by rw [hGProd]
        _ = g * (c / g * h * w) := by simp [Nat.mul_assoc]
    have hProdG_x4 : shapeProd x4.shape = shapeProd [1, g, gH, w] := by
      rw [hX4Sh]; simp only [shapeProd, gH, Nat.one_mul, Nat.mul_one]
      calc c * (h * w) = (g * (c / g)) * (h * w) := by rw [hGProd]
        _ = g * (c / g * h * w) := by simp [Nat.mul_assoc]
    obtain ⟨xG, hRshG, hXGSh, hXGDat, _⟩ :=
      evalReshape_of_prod_pos hProdG_x (by simp [hGBounds.1, hGHBounds.1, hwB.1])
    have hRshG_x4 : evalReshape #[1, g, gH, w] x4 = some xG := by
      obtain ⟨xG', hRshG', hXG'Sh, hXG'Dat, _⟩ :=
        evalReshape_of_prod_pos hProdG_x4 (by simp [hGBounds.1, hGHBounds.1, hwB.1])
      rw [hRshG']; congr 1
      apply tensorVal_ext_u16 (hXG'Sh.trans hXGSh.symm)
      intro i h1 h2
      have hi4 : i < shapeProd x4.shape := by rw [hXG'Sh] at h1; exact Nat.lt_of_lt_of_eq h1 hProdG_x4.symm
      have hiX : i < shapeProd xOnnx.shape := by rw [hXGSh] at h2; exact Nat.lt_of_lt_of_eq h2 hProdG_x.symm
      rw [hXG'Dat i h1 hi4, hX4Dat i hi4 hiX, ← hXGDat i h2 hiX]
    have hGrpNd := evalReshape_node_sim (nodeName := s!"{baseName}_grp") (outVid := nextVid) hXCore hRshG hXGSh
    let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hGrpNd
    obtain ⟨mu, diff, sq, var, varEps, invStd, normG, envCore7,
      hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormGSh, hRes1, hRes2, hEnvCore7, stCore7⟩ :=
      emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
        st1 hGBounds hGHBounds hwB (Or.inr ⟨rfl, rfl⟩) hRsqrtLut
        (Nat.lt_succ_self nextVid) (env_set_same _ _ _) hXGSh
    have hProdUnG : shapeProd normG.shape = shapeProd xShape := by
      rw [hNormGSh, ← hXSh]; exact hProdG_x.symm
    have hPosXSh : xShape.all (· > 0) = true := by
      rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [hcB.1, hhB.1, hwB.1]
    obtain ⟨normVal, hRshUnG, hNormValSh, _, _⟩ := evalReshape_of_prod_pos hProdUnG hPosXSh
    have hUnGrpNd := evalReshape_node_sim (nodeName := s!"{baseName}_ungrp") (outVid := nextVid + 1 + 7)
      hEnvCore7 hRshUnG (by simpa using hNormValSh)
    let envOut := Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor normVal)
    let stOut := stCore7.stepNoLut _ _ (fun _ h => by cases h) hUnGrpNd
    refine ⟨normVal, envOut, hNormValSh, Nat.lt_succ_self _, env_set_same _ _ _, ?_,
      Or.inr ⟨hG1, hGHLe, hG384, xG, mu, diff, sq, var, varEps, invStd, normG,
        hRshG_x4, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hXSh.symm ▸ hRshUnG⟩⟩
    simpa [emitGroupNormCore7, List.append_assoc] using stOut

private theorem evalOnnxGroupNorm_ok
    {opset : Int} {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv} {nd : OnnxNode}
    {attrs : OnnxGroupNormAttrs} {epsBits : UInt16} {is3D : Bool} {c h w : Nat}
    {scaleSpec biasSpec : OnnxInitSpec}
    {xOnnx x4 normVal scaleConst biasConst scaledVal yVal : TensorVal UInt16}
    (hOpset : ¬(opset < 21))
    (hArity : (nd.inputs.size != 3 || nd.outputs.size != 1) = false)
    (hAttrs : parseOnnxGroupNormAttrs nd.attributes.toList = .ok (attrs, epsBits))
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx)
    (hScInit : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec)
    (hBiInit : onnxFp16InitLookup inits nd.inputs[2]! = some biasSpec)
    (hScOnnx : onnxValEnvLookup envOnnx nd.inputs[1]! =
      some { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 })
    (hBiOnnx : onnxValEnvLookup envOnnx nd.inputs[2]! =
      some { shape := biasSpec.shape, data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000 })
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]))
    (hX4_4D : is3D = false → x4 = xOnnx)
    (hX4_3D : is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4)
    (hScSh : scaleSpec.shape = [c]) (hBiSh : biasSpec.shape = [c])
    (hModNe : (c % attrs.numGroups != 0) = false)
    (hGSizeZero : (c / attrs.numGroups == 0) = false)
    (hBranch : GroupNormBranchSpec epsBits is3D c h w attrs.numGroups xOnnx x4 normVal)
    (hScRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } = some scaleConst)
    (hBiRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := biasSpec.shape, data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000 } = some biasConst)
    (hEvalScaled : evalOnnxCoreBinaryTensor "GroupNormalization" .mul normVal scaleConst = .ok scaledVal)
    (hEvalY : evalOnnxCoreBinaryTensor "GroupNormalization" .add scaledVal biasConst = .ok yVal) :
    evalOnnxGroupNorm opset inits envOnnx nd = .ok ((nd.outputs[0]!, yVal) :: envOnnx) := by
  unfold evalOnnxGroupNorm
  refine except_ite_prop_throw_false_eq hOpset (except_ite_throw_false_eq hArity ?_)
  refine except_bind_eq_ok hAttrs (except_have_eq (except_have_eq (except_have_eq (except_have_eq ?_))))
  refine except_ite_throw_false_eq hOutNe (except_ite_throw_false_eq hNotDupOnnx ?_)
  rw [hXOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hScInit]; rfl) ?_
  rw [hScOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hBiInit]; rfl) ?_
  rw [hBiOnnx]; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpSh
  refine Eq.trans (b := jpSh (is3D, c, h, w, x4)) ?_ ?_
  · clear_value jpSh
    rcases hShCase with ⟨rfl, hSh4⟩ | ⟨rfl, rfl, hSh3⟩
    · rw [hSh4]
      have hB : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      change (have __do_jp := fun _ => pure (false, c, h, w, xOnnx) >>= jpSh;
        if (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = true then _ else __do_jp ()) = _
      exact except_ite_throw_false_eq hB (by rw [hX4_4D rfl]; rfl)
    · rw [hSh3]
      have hB : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      change (have __do_jp := fun _ => _;
        if (c == 0 || w == 0 || c > 65535 || w > 65535) = true then _ else __do_jp ()) = _
      exact except_ite_throw_false_eq hB (by rw [hX4_3D rfl]; rfl)
  dsimp -zetaHave only [jpSh]; clear jpSh
  refine except_ite_throw_false_eq (by rw [hScSh]; exact bne_self_eq_false [c]) ?_
  refine except_ite_throw_false_eq (by rw [hBiSh]; exact bne_self_eq_false [c]) ?_
  refine except_have_eq (except_ite_throw_false_eq hModNe (except_have_eq (except_ite_throw_false_eq hGSizeZero ?_)))
  dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpNorm
  refine Eq.trans (b := jpNorm normVal) ?_ ?_
  · clear_value jpNorm
    rcases hBranch with
      ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hEq4, hUn3⟩ |
      ⟨hGNe1, hGHLe, hG384, xG, mu, diff, sq, var, varEps, invStd, normG, hRshG, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hUnG⟩
    · rw [beq_iff_eq.mpr hG1, ite_eq_left rfl]
      refine except_bind_ok_eq hMu (except_bind_ok_eq hSub (except_bind_ok_eq hSq
        (except_bind_ok_eq hVar (except_bind_ok_eq hEps (except_bind_ok_eq hRsq (except_bind_ok_eq hNorm ?_))))))
      cases is3D with
      | false => rw [ite_eq_right Bool.false_ne_true, hEq4 rfl]; rfl
      | true => rw [ite_eq_left rfl, hUn3 rfl]; rfl
    · rw [beq_false_of_ne hGNe1, ite_eq_right Bool.false_ne_true]
      refine except_have_eq (except_ite_prop_throw_false_eq hGHLe (except_ite_throw_false_eq hG384 ?_))
      rw [hRshG]; dsimp -zetaHave only
      refine except_bind_ok_eq hMu (except_bind_ok_eq hSub (except_bind_ok_eq hSq
        (except_bind_ok_eq hVar (except_bind_ok_eq hEps (except_bind_ok_eq hRsq (except_bind_ok_eq hNorm ?_))))))
      rw [hUnG]; rfl
  dsimp -zetaHave only [jpNorm]; clear jpNorm
  refine except_have_eq ?_
  rw [hScRsh]; dsimp -zetaHave only
  rw [hBiRsh]; dsimp -zetaHave only
  exact except_bind_eq_ok hEvalScaled (except_bind_eq_ok hEvalY rfl)

private theorem evalOnnxNode_groupNorm_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv}
    {nd : OnnxNode} {yVal : TensorVal UInt16}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "GroupNormalization")
    (hGN : evalOnnxGroupNorm opset inits envOnnx nd = .ok ((nd.outputs[0]!, yVal) :: envOnnx)) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yVal) :: envOnnx), int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk (except_bind_eq_ok hDisjI64 (except_bind_eq_ok hDisjQ (except_bind_eq_ok hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_eq_ok hGN rfl

private theorem lowerGroupNorm_body_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {attrs : OnnxGroupNormAttrs} {epsBits : UInt16} {xVid nvNorm vNorm : ValueId}
    {xShape : List Nat} {scaleSpec biasSpec : OnnxInitSpec}
    {is3D : Bool} {c h w : Nat} {normNds : List (IRNode CoreOp)}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "GroupNormalization")
    (hOpset : ¬(opset < 21))
    (hArity : (nd.inputs.size != 3 || nd.outputs.size != 1) = false)
    (hAttrs : parseOnnxGroupNormAttrs nd.attributes.toList = .ok (attrs, epsBits))
    (hFresh : checkOutFresh "GroupNormalization" mp nd.outputs[0]! = .ok ())
    (hXIn : lookupActivation "GroupNormalization" mp nd.inputs[0]! = .ok (xVid, xShape))
    (hScSpec : lookupOnnxInitSpec inits nd.inputs[1]! = some scaleSpec)
    (hBiSpec : lookupOnnxInitSpec inits nd.inputs[2]! = some biasSpec)
    (hShapeRes : resolveGroupNormInputShape xShape = .ok (is3D, c, h, w))
    (hScShNe : (scaleSpec.shape != [c]) = false)
    (hBiShNe : (biasSpec.shape != [c]) = false)
    (hModNe : (c % attrs.numGroups != 0) = false)
    (hGSizeZero : (c / attrs.numGroups == 0) = false)
    (hRsqrtLut : checkUnshiftedGeneralLut "GroupNormalization" (.rsqrt 0.0) = .ok ())
    (hNormBranch : emitGroupNormBranch (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      xVid xShape is3D c h w attrs.numGroups (c / attrs.numGroups) epsBits nextVid = .ok (nvNorm, vNorm, normNds))
    (hNv1 : nv1 = nvNorm + 4)
    (hMp1 : mp1 = (nd.outputs[0]!, nvNorm + 3, xShape, false) :: mp)
    (hNds : coreNds =
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
      let outTy : TensorType := { shape := xShape.toArray, dtype := .fp16 }
      normNds ++ [
        { name := s!"{baseName}_scale_c", op := .const (.fp16 scaleSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm, { shape := paramShape, dtype := .fp16 })] },
        { name := s!"{baseName}_bias_c", op := .const (.fp16 biasSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm + 1, { shape := paramShape, dtype := .fp16 })] },
        { name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm, nvNorm], outputs := #[(nvNorm + 2, outTy)] },
        { name := baseName, op := .elemBinary .add, inputs := #[nvNorm + 2, nvNorm + 1], outputs := #[(nvNorm + 3, outTy)] }
      ])
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  subst hNv1; subst hMp1; subst hNds
  obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
    resolveShape1CHWOr1CT_ok (by unfold resolveGroupNormInputShape at hShapeRes; exact hShapeRes)
  have hScSh : scaleSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hScShNe
  have hBiSh : biasSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hBiShNe
  have hMod : c % attrs.numGroups = 0 := by simpa [bne_eq_false_iff_eq] using hModNe
  have hGSizePos : 0 < c / attrs.numGroups :=
    Nat.pos_of_ne_zero (by simpa [beq_eq_false_iff_ne] using hGSizeZero)
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hXLu := lookupActivation_ok hXIn
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by rw [← hRel.1]; exact hNotDup
  have hScInitFp16 : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hScSpec
  have hBiInitFp16 : onnxFp16InitLookup inits nd.inputs[2]! = some biasSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hBiSpec
  have hScOnnx := hInit nd.inputs[1]! scaleSpec hScSpec
  have hBiOnnx := hInit nd.inputs[2]! biasSpec hBiSpec
  have hGPos : 0 < attrs.numGroups := by
    cases hG : attrs.numGroups with
    | zero => rw [hG, Nat.mod_zero] at hMod; omega
    | succ _ => exact Nat.succ_pos _
  have hGBounds : 0 < attrs.numGroups ∧ attrs.numGroups ≤ 65535 := by
    have hMul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod)
    have h1 : attrs.numGroups * 1 ≤ attrs.numGroups * (c / attrs.numGroups) :=
      Nat.mul_le_mul_left attrs.numGroups hGSizePos
    exact ⟨hGPos, by omega⟩
  have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
    liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  rw [hLiftX] at hXCore
  have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
    rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
    · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
  have hX4Exists :
      ∃ x4 : TensorVal UInt16, x4.shape = [1, c, h, w] ∧ (is3D = false → x4 = xOnnx) ∧
        (is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4) ∧
        (∀ i (h1 : i < shapeProd x4.shape) (h2 : i < shapeProd xOnnx.shape), x4.data ⟨i, h1⟩ = xOnnx.data ⟨i, h2⟩) := by
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨xOnnx, hXSh, fun _ => rfl, (fun hF => by cases hF), fun _ _ _ => rfl⟩
    · have hProd4 : shapeProd xOnnx.shape = shapeProd [1, c, 1, w] := by
        rw [hXSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      obtain ⟨x4, hRsh4, hX4Sh, hX4Dat, _⟩ := evalReshape_of_prod_pos hProd4 (by simp [hcB.1, hwB.1])
      exact ⟨x4, hX4Sh, (fun hF => by cases hF), fun _ => hRsh4, hX4Dat⟩
  obtain ⟨x4, hX4Sh, hX4_4D, hX4_3D, hX4Dat⟩ := hX4Exists
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨normVal, envNorm, hNormSh, hVNormLt, hEnvNormV, stNorm, hEvalNormBranch⟩ :=
    emitGroupNormBranch_sim hRel hcB hhB hwB hShCase hMod hGSizePos hGBounds hRsqrtLut
      hXLt hXCore hXSh hX4Sh hX4_4D hX4_3D hX4Dat hNormBranch
  let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
  have hParamArr : (if is3D then #[1, c, 1] else #[1, c, 1, 1]) = paramSh.toArray := by cases is3D <;> rfl
  have hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1] := by cases is3D; exact Or.inr rfl; exact Or.inl rfl
  obtain ⟨hScRsh, hScPos, hScSz⟩ := evalReshape_const_param hScSh hcB.1 hParamCase
  obtain ⟨hBiRsh, hBiPos, hBiSz⟩ := evalReshape_const_param hBiSh hcB.1 hParamCase
  let scaleConst : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000
  }
  let biasConst : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000
  }
  have hScNd := evalCoreConstNode_sim envNorm s!"{baseName}_scale_c" scaleSpec.fp16Bytes paramSh nvNorm hScPos hScSz
  let envS1 := Env.set envNorm nvNorm (liftFp16Tensor scaleConst)
  let stS1 := stNorm.stepNoLut _ _ (fun _ h => by cases h) hScNd
  have hBiNd := evalCoreConstNode_sim envS1 s!"{baseName}_bias_c" biasSpec.fp16Bytes paramSh (nvNorm + 1) hBiPos hBiSz
  let envS2 := Env.set envS1 (nvNorm + 1) (liftFp16Tensor biasConst)
  let stS2 := stS1.stepNoLut _ _ (fun _ h => by cases h) hBiNd
  have hBcastParam : onnxBroadcastShape? xShape paramSh = some xShape := by
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact onnxBroadcastShape?_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
    · exact onnxBroadcastShape?_3d_param hcB.1 hwB.1
  have hChkParam : checkCoreBinaryBroadcast "GroupNormalization" xShape paramSh xShape = .ok () := by
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact checkCoreBinaryBroadcast_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
    · exact checkCoreBinaryBroadcast_3d_param hcB.1 hwB.1
  have hEnvS2Norm : envS2 vNorm = some (liftFp16Tensor normVal) := by
    dsimp only [envS2, envS1]
    rw [env_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hVNormLt (Nat.le_succ nvNorm))),
        env_set_ne _ _ _ _ (Nat.ne_of_lt hVNormLt)]; exact hEnvNormV
  have hEnvS2Scale : envS2 nvNorm = some (liftFp16Tensor scaleConst) := by
    dsimp only [envS2, envS1]; rw [env_set_ne, env_set_same]; omega
  obtain ⟨scaledVal, hEvalScaled, hScaledSh, _, hScaleNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_scale")
      (outVid := nvNorm + 2) hBcastParam hChkParam hNormSh rfl hEnvS2Norm hEnvS2Scale
  let envS3 := Env.set envS2 (nvNorm + 2) (liftFp16Tensor scaledVal)
  let stS3 := stS2.stepNoLut _ _ (fun _ h => by cases h) hScaleNd
  have hEnvS3Bias : envS3 (nvNorm + 1) = some (liftFp16Tensor biasConst) := by
    dsimp only [envS3, envS2]; rw [env_set_ne, env_set_same]; omega
  obtain ⟨yVal, hEvalY, hYSh, hYNN, hBiasNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inl rfl) (nodeName := baseName)
      (outVid := nvNorm + 3) hBcastParam hChkParam hScaledSh rfl (env_set_same envS2 (nvNorm + 2) _) hEnvS3Bias
  have hLiftY : liftOnnxToCoreTensorVal yVal = yVal :=
    liftOnnxToCoreTensorVal_eq_self yVal (by rw [hYSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  have hEvalGN := evalOnnxGroupNorm_ok hOpset hArity hAttrs hOutNe hNotDupOnnx hXOnnx
    hScInitFp16 hBiInitFp16 hScOnnx hBiOnnx hcB hhB hwB (hXSh.symm ▸ hShCase) hX4_4D hX4_3D
    hScSh hBiSh hModNe hGSizeZero hEvalNormBranch (hParamArr.symm ▸ hScRsh) (hParamArr.symm ▸ hBiRsh)
    hEvalScaled hEvalY
  have hEvalNd := evalOnnxNode_groupNorm_ok hDomOk hDisjI64 hDisjQ hDisjD hOp hEvalGN
  have hBiasNd' : evalNode onnxCoreQuantSem envS3 {
      name := baseName, op := .elemBinary .add,
      inputs := #[nvNorm + 2, nvNorm + 1],
      outputs := #[(nvNorm + 3, { shape := xShape.toArray, dtype := .fp16 })]
    } = some (Env.set envS3 (nvNorm + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal yVal))) := by
    rw [hLiftY]; exact hBiasNd
  have hFin := stS3.finishSingle hRel hYSh hOutDims hNotDupOnnx hEvalNd _ hBiasNd'
    (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hBiasNd')
    (fun _ => hYNN)
  have hNdsEq :
      normNds ++ [{ name := s!"{baseName}_scale_c", op := .const (.fp16 scaleSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm, { shape := paramSh.toArray, dtype := .fp16 })] }] ++
        [{ name := s!"{baseName}_bias_c", op := .const (.fp16 biasSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm + 1, { shape := paramSh.toArray, dtype := .fp16 })] }] ++
        [{ name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm, nvNorm], outputs := #[(nvNorm + 2, { shape := xShape.toArray, dtype := .fp16 })] }] ++
        [{ name := baseName, op := .elemBinary .add, inputs := #[nvNorm + 2, nvNorm + 1], outputs := #[(nvNorm + 3, { shape := xShape.toArray, dtype := .fp16 })] }] =
      normNds ++ [
        { name := s!"{baseName}_scale_c", op := .const (.fp16 scaleSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm, { shape := (if is3D then #[1, c, 1] else #[1, c, 1, 1]), dtype := .fp16 })] },
        { name := s!"{baseName}_bias_c", op := .const (.fp16 biasSpec.fp16Bytes), inputs := #[], outputs := #[(nvNorm + 1, { shape := (if is3D then #[1, c, 1] else #[1, c, 1, 1]), dtype := .fp16 })] },
        { name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm, nvNorm], outputs := #[(nvNorm + 2, { shape := xShape.toArray, dtype := .fp16 })] },
        { name := baseName, op := .elemBinary .add, inputs := #[nvNorm + 2, nvNorm + 1], outputs := #[(nvNorm + 3, { shape := xShape.toArray, dtype := .fp16 })] }
      ] := by
    rw [hParamArr]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [← hNdsEq]; exact hFin

/-- Simulation for ONNX `GroupNormalization` (opset ≥ 21, 3 inputs `[X, scale, bias]`, 1 output)
    over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs with static 1D `[C]` FP16 `scale`/`bias`
    initializers lowered to the exact 7-op normalization core followed by channel-affine
    `mul scale → add bias`. -/
theorem lowerGroupNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "GroupNormalization")
    (hStep : lowerGroupNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  revert hStep; unfold lowerGroupNorm
  refine except_ite_prop_throw_jp fun hOpset => except_ite_throw_jp fun hArity =>
    except_bind_cps fun pA hAttrs => ?_
  rcases pA with ⟨attrs, epsBits⟩; dsimp -zetaHave only
  refine have_elim (have_elim (have_elim (have_elim (except_bind_cps fun _ hFresh => ?_))))
  refine except_bind_cps fun pX hXIn => ?_
  rcases pX with ⟨xVid, xShape⟩; dsimp -zetaHave only
  generalize hSc : lookupOnnxInitSpec inits nd.inputs[1]! = sc?
  cases sc? with
  | none => exact fun h => nomatch h
  | some scaleSpec =>
    dsimp -zetaHave only
    generalize hBi : lookupOnnxInitSpec inits nd.inputs[2]! = bi?
    cases bi? with
    | none => exact fun h => nomatch h
    | some biasSpec =>
      dsimp -zetaHave only
      refine except_bind_cps fun pSh hShapeRes => ?_
      rcases pSh with ⟨is3D, c, h, w⟩; dsimp -zetaHave only
      refine except_ite_throw_jp fun hScShNe => except_ite_throw_jp fun hBiShNe =>
        have_elim (except_ite_throw_jp fun hModNe => have_elim (except_ite_throw_jp fun hGSizeZero =>
          except_bind_cps fun _ hRsqrtLut => ?_))
      refine have_elim (except_bind_cps fun pN hNormBranch => ?_)
      rcases pN with ⟨nvNorm, vNorm, normNds⟩; dsimp -zetaHave only
      intro hPure; cases hPure
      exact lowerGroupNorm_body_sim hDomOk hDisjI64 hDisjQ hDisjD hOp hOpset hArity hAttrs hFresh hXIn
        hSc hBi hShapeRes hScShNe hBiShNe hModNe hGSizeZero hRsqrtLut hNormBranch rfl rfl rfl hRel hInit

-- ============================================================================
-- 9. BatchNormalization (opset ≥ 9)
-- ============================================================================

private theorem evalOnnxBatchNorm_ok
    {opset : Int} {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv} {nd : OnnxNode}
    {bnAttrs : OnnxBatchNormAttrs} {epsBits : UInt16} {is3D : Bool} {c h w : Nat}
    {scaleSpec bSpec meanSpec varSpec : OnnxInitSpec}
    {xOnnx scaleT biasConst meanConst varT varEps invStd fusedScale diffVal scaledVal yVal : TensorVal UInt16}
    (hOpset : ¬(opset < 9))
    (hArity : (nd.inputs.size != 5 || nd.outputs.size != 1) = false)
    (hAttrs : parseOnnxBatchNormAttrs nd.attributes.toList = .ok (bnAttrs, epsBits))
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx)
    (hScInit : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec)
    (hBInit : onnxFp16InitLookup inits nd.inputs[2]! = some bSpec)
    (hMeanInit : onnxFp16InitLookup inits nd.inputs[3]! = some meanSpec)
    (hVarInit : onnxFp16InitLookup inits nd.inputs[4]! = some varSpec)
    (hScOnnx : onnxValEnvLookup envOnnx nd.inputs[1]! =
      some { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 })
    (hBOnnx : onnxValEnvLookup envOnnx nd.inputs[2]! =
      some { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 })
    (hMeanOnnx : onnxValEnvLookup envOnnx nd.inputs[3]! =
      some { shape := meanSpec.shape, data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000 })
    (hVarOnnx : onnxValEnvLookup envOnnx nd.inputs[4]! =
      some { shape := varSpec.shape, data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000 })
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]))
    (hScSh : scaleSpec.shape = [c]) (hBSh : bSpec.shape = [c])
    (hMeanSh : meanSpec.shape = [c]) (hVarSh : varSpec.shape = [c])
    (hScRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } = some scaleT)
    (hBRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } = some biasConst)
    (hMeanRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := meanSpec.shape, data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000 } = some meanConst)
    (hVarRsh : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1])
      { shape := varSpec.shape, data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000 } = some varT)
    (hVarEps : evalOnnxCoreUnaryTensor "BatchNormalization" (.scalarAdd epsBits) varT = .ok varEps)
    (hInvStd : evalOnnxCoreLutTensor "BatchNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd)
    (hFusedScale : evalOnnxCoreBinaryTensor "BatchNormalization" .mul scaleT invStd = .ok fusedScale)
    (hEvalSub : evalOnnxCoreBinaryTensor "BatchNormalization" .sub xOnnx meanConst = .ok diffVal)
    (hEvalMul : evalOnnxCoreBinaryTensor "BatchNormalization" .mul diffVal fusedScale = .ok scaledVal)
    (hEvalAdd : evalOnnxCoreBinaryTensor "BatchNormalization" .add scaledVal biasConst = .ok yVal) :
    evalOnnxBatchNorm opset inits envOnnx nd = .ok ((nd.outputs[0]!, yVal) :: envOnnx) := by
  unfold evalOnnxBatchNorm
  refine except_ite_prop_throw_false_eq hOpset (except_ite_throw_false_eq hArity ?_)
  refine except_bind_eq_ok hAttrs (except_have_eq (except_have_eq (except_have_eq (except_have_eq (except_have_eq (except_have_eq ?_))))))
  refine except_ite_throw_false_eq hOutNe (except_ite_throw_false_eq hNotDupOnnx ?_)
  rw [hXOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hScInit]; rfl) ?_
  rw [hScOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hBInit]; rfl) ?_
  rw [hBOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hMeanInit]; rfl) ?_
  rw [hMeanOnnx]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hVarInit]; rfl) ?_
  rw [hVarOnnx]; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpSh
  refine Eq.trans (b := jpSh (is3D, c)) ?_ ?_
  · clear_value jpSh
    rcases hShCase with ⟨rfl, hSh4⟩ | ⟨rfl, rfl, hSh3⟩
    · rw [hSh4]
      have hB : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      change (have __do_jp := fun _ => pure (false, c) >>= jpSh;
        if (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = true then _ else __do_jp ()) = _
      exact except_ite_throw_false_eq hB rfl
    · rw [hSh3]
      have hB : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      change (have __do_jp := fun _ => pure (true, c) >>= jpSh;
        if (c == 0 || w == 0 || c > 65535 || w > 65535) = true then _ else __do_jp ()) = _
      exact except_ite_throw_false_eq hB rfl
  dsimp -zetaHave only [jpSh]; clear jpSh
  refine except_ite_throw_false_eq (by rw [hScSh]; exact bne_self_eq_false [c]) ?_
  refine except_ite_throw_false_eq (by rw [hBSh]; exact bne_self_eq_false [c]) ?_
  refine except_ite_throw_false_eq (by rw [hMeanSh]; exact bne_self_eq_false [c]) ?_
  refine except_ite_throw_false_eq (by rw [hVarSh]; exact bne_self_eq_false [c]) ?_
  refine except_have_eq ?_
  rw [hScRsh]; dsimp -zetaHave only
  rw [hBRsh]; dsimp -zetaHave only
  rw [hMeanRsh]; dsimp -zetaHave only
  rw [hVarRsh]; dsimp -zetaHave only
  exact except_bind_eq_ok hVarEps (except_bind_eq_ok hInvStd (except_bind_eq_ok hFusedScale
    (except_bind_eq_ok hEvalSub (except_bind_eq_ok hEvalMul (except_bind_eq_ok hEvalAdd rfl)))))

private theorem evalOnnxNode_batchNorm_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv}
    {nd : OnnxNode} {yVal : TensorVal UInt16}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "BatchNormalization")
    (hBN : evalOnnxBatchNorm opset inits envOnnx nd = .ok ((nd.outputs[0]!, yVal) :: envOnnx)) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yVal) :: envOnnx), int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk (except_bind_eq_ok hDisjI64 (except_bind_eq_ok hDisjQ (except_bind_eq_ok hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_eq_ok hBN rfl

private theorem lowerBatchNorm_body_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {bnAttrs : OnnxBatchNormAttrs} {epsBits : UInt16} {xVid : ValueId}
    {xShape : List Nat} {scaleSpec bSpec meanSpec varSpec : OnnxInitSpec}
    {is3D : Bool} {c h w : Nat} {varEps invStd fusedScale : TensorVal UInt16}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "BatchNormalization")
    (hOpset : ¬(opset < 9))
    (hArity : (nd.inputs.size != 5 || nd.outputs.size != 1) = false)
    (hAttrs : parseOnnxBatchNormAttrs nd.attributes.toList = .ok (bnAttrs, epsBits))
    (hFresh : checkOutFresh "BatchNormalization" mp nd.outputs[0]! = .ok ())
    (hXIn : lookupActivation "BatchNormalization" mp nd.inputs[0]! = .ok (xVid, xShape))
    (hScSpec : lookupOnnxInitSpec inits nd.inputs[1]! = some scaleSpec)
    (hBSpec : lookupOnnxInitSpec inits nd.inputs[2]! = some bSpec)
    (hMeanSpec : lookupOnnxInitSpec inits nd.inputs[3]! = some meanSpec)
    (hVarSpec : lookupOnnxInitSpec inits nd.inputs[4]! = some varSpec)
    (hShapeRes : resolveBatchNormInputShape xShape = .ok (is3D, c, h, w))
    (hScShNe : (scaleSpec.shape != [c]) = false)
    (hBShNe : (bSpec.shape != [c]) = false)
    (hMeanShNe : (meanSpec.shape != [c]) = false)
    (hVarShNe : (varSpec.shape != [c]) = false)
    (hVarEps : evalOnnxCoreUnaryTensor "BatchNormalization" (.scalarAdd epsBits)
      { shape := if is3D then [1, c, 1] else [1, c, 1, 1],
        data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000 } = .ok varEps)
    (hInvStd : evalOnnxCoreLutTensor "BatchNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd)
    (hFusedScale : evalOnnxCoreBinaryTensor "BatchNormalization" .mul
      { shape := if is3D then [1, c, 1] else [1, c, 1, 1],
        data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } invStd = .ok fusedScale)
    (hFusedShNe : (fusedScale.shape != (if is3D then [1, c, 1] else [1, c, 1, 1])) = false)
    (hNv1 : nv1 = nextVid + 6)
    (hMp1 : mp1 = (nd.outputs[0]!, nextVid + 5, xShape, false) :: mp)
    (hNds : coreNds =
      let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
      let paramTy : TensorType := { shape := paramSh.toArray, dtype := .fp16 }
      let outTy : TensorType := { shape := xShape.toArray, dtype := .fp16 }
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let fusedScaleBytes := wordsToFp16Bytes (Array.ofFn (n := shapeProd fusedScale.shape) fun i => fusedScale.data i)
      [ { name := s!"{baseName}_mean_c", op := .const (.fp16 meanSpec.fp16Bytes), inputs := #[], outputs := #[(nextVid, paramTy)] },
        { name := s!"{baseName}_scale_c", op := .const (.fp16 fusedScaleBytes), inputs := #[], outputs := #[(nextVid + 1, paramTy)] },
        { name := s!"{baseName}_bias_c", op := .const (.fp16 bSpec.fp16Bytes), inputs := #[], outputs := #[(nextVid + 2, paramTy)] },
        { name := s!"{baseName}_sub", op := .elemBinary .sub, inputs := #[xVid, nextVid], outputs := #[(nextVid + 3, outTy)] },
        { name := s!"{baseName}_mul", op := .elemBinary .mul, inputs := #[nextVid + 3, nextVid + 1], outputs := #[(nextVid + 4, outTy)] },
        { name := baseName, op := .elemBinary .add, inputs := #[nextVid + 4, nextVid + 2], outputs := #[(nextVid + 5, outTy)] } ])
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  subst hNv1; subst hMp1; subst hNds
  let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
  have hParamArr : (if is3D then #[1, c, 1] else #[1, c, 1, 1]) = paramSh.toArray := by cases is3D <;> rfl
  obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
    resolveShape1CHWOr1CT_ok (by unfold resolveBatchNormInputShape at hShapeRes; exact hShapeRes)
  have hScSh : scaleSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hScShNe
  have hBSh : bSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hBShNe
  have hMeanSh : meanSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hMeanShNe
  have hVarSh : varSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hVarShNe
  have hFusedSh : fusedScale.shape = paramSh := by simpa [bne_eq_false_iff_eq] using hFusedShNe
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hXLu := lookupActivation_ok hXIn
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by rw [← hRel.1]; exact hNotDup
  have hScInitFp16 : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hScSpec
  have hBInitFp16 : onnxFp16InitLookup inits nd.inputs[2]! = some bSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hBSpec
  have hMeanInitFp16 : onnxFp16InitLookup inits nd.inputs[3]! = some meanSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hMeanSpec
  have hVarInitFp16 : onnxFp16InitLookup inits nd.inputs[4]! = some varSpec := by
    rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hVarSpec
  have hScOnnx := hInit nd.inputs[1]! scaleSpec hScSpec
  have hBOnnx := hInit nd.inputs[2]! bSpec hBSpec
  have hMeanOnnx := hInit nd.inputs[3]! meanSpec hMeanSpec
  have hVarOnnx := hInit nd.inputs[4]! varSpec hVarSpec
  have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
    liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  rw [hLiftX] at hXCore
  have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
    rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
    · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
  have hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1] := by cases is3D; exact Or.inr rfl; exact Or.inl rfl
  obtain ⟨hScRsh, hParamPos, _⟩ := evalReshape_const_param hScSh hcB.1 hParamCase
  obtain ⟨hBRsh, _, hBSz⟩ := evalReshape_const_param hBSh hcB.1 hParamCase
  obtain ⟨hMeanRsh, _, hMeanSz⟩ := evalReshape_const_param hMeanSh hcB.1 hParamCase
  obtain ⟨hVarRsh, _, _⟩ := evalReshape_const_param hVarSh hcB.1 hParamCase
  let meanConst : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000
  }
  let biasConst : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
  }
  let fusedScaleWords : Array UInt16 := Array.ofFn (n := shapeProd fusedScale.shape) fun i => fusedScale.data i
  let fusedScaleBytes : ByteArray := wordsToFp16Bytes fusedScaleWords
  have hFusedBytesSz : fusedScaleBytes.size = 2 * shapeProd paramSh := by
    simp [fusedScaleBytes, wordsToFp16Bytes_size, fusedScaleWords, hFusedSh]
  have hFusedConstEq :
      ({ shape := paramSh, data := fun idx => (f16BytesToWords fusedScaleBytes).getD idx.val 0x0000 } : TensorVal UInt16) =
        fusedScale := by
    apply tensorVal_ext_u16 hFusedSh.symm
    intro i h1 h2
    have hiW : i < fusedScaleWords.size := by simpa [fusedScaleWords] using h2
    dsimp only [fusedScaleBytes]
    rw [f16BytesToWords_wordsToFp16Bytes_getD fusedScaleWords i hiW]
    simp [fusedScaleWords]
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let st0 := CoreMacroState.init hRel
  have hMeanNd := evalCoreConstNode_sim envCore s!"{baseName}_mean_c" meanSpec.fp16Bytes paramSh nextVid hParamPos hMeanSz
  let env1 := Env.set envCore nextVid (liftFp16Tensor meanConst)
  let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hMeanNd
  have hScaleNd0 := evalCoreConstNode_sim env1 s!"{baseName}_scale_c" fusedScaleBytes paramSh (nextVid + 1) hParamPos hFusedBytesSz
  rw [hFusedConstEq] at hScaleNd0
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor fusedScale)
  let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hScaleNd0
  have hBiasConstNd := evalCoreConstNode_sim env2 s!"{baseName}_bias_c" bSpec.fp16Bytes paramSh (nextVid + 2) hParamPos hBSz
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor biasConst)
  let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hBiasConstNd
  have hBcastParam : onnxBroadcastShape? xShape paramSh = some xShape := by
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact onnxBroadcastShape?_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
    · exact onnxBroadcastShape?_3d_param hcB.1 hwB.1
  have hChkParam : checkCoreBinaryBroadcast "BatchNormalization" xShape paramSh xShape = .ok () := by
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact checkCoreBinaryBroadcast_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
    · exact checkCoreBinaryBroadcast_3d_param hcB.1 hwB.1
  have hEnv3X : env3 xVid = some (liftFp16Tensor xOnnx) := by
    dsimp only [env3, env2, env1]
    rw [env_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.le_add_right _ 2))),
        env_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.le_add_right _ 1))),
        env_set_ne _ _ _ _ (Nat.ne_of_lt hXLt)]; exact hXCore
  have hEnv3Mean : env3 nextVid = some (liftFp16Tensor meanConst) := by
    dsimp only [env3, env2, env1]
    rw [env_set_ne, env_set_ne, env_set_same] <;> omega
  obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
      (Or.inr (Or.inl rfl)) (nodeName := s!"{baseName}_sub") (outVid := nextVid + 3)
      hBcastParam hChkParam hXSh rfl hEnv3X hEnv3Mean
  let env4 := Env.set env3 (nextVid + 3) (liftFp16Tensor diffVal)
  let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hSubNd
  have hEnv4Scale : env4 (nextVid + 1) = some (liftFp16Tensor fusedScale) := by
    dsimp only [env4, env3, env2]
    rw [env_set_ne, env_set_ne, env_set_same] <;> omega
  obtain ⟨scaledVal, hEvalMul, hScaledSh, _, hMulNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
      (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_mul") (outVid := nextVid + 4)
      hBcastParam hChkParam hDiffSh hFusedSh (env_set_same env3 (nextVid + 3) _) hEnv4Scale
  let env5 := Env.set env4 (nextVid + 4) (liftFp16Tensor scaledVal)
  let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hMulNd
  have hEnv5Bias : env5 (nextVid + 2) = some (liftFp16Tensor biasConst) := by
    dsimp only [env5, env4, env3]
    rw [env_set_ne, env_set_ne, env_set_same] <;> omega
  obtain ⟨yVal, hEvalAdd, hYSh, hYNN, hAddNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
      (Or.inl rfl) (nodeName := baseName) (outVid := nextVid + 5)
      hBcastParam hChkParam hScaledSh rfl (env_set_same env4 (nextVid + 4) _) hEnv5Bias
  have hLiftY : liftOnnxToCoreTensorVal yVal = yVal :=
    liftOnnxToCoreTensorVal_eq_self yVal (by rw [hYSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  have hEvalBN := evalOnnxBatchNorm_ok hOpset hArity hAttrs hOutNe hNotDupOnnx hXOnnx
    hScInitFp16 hBInitFp16 hMeanInitFp16 hVarInitFp16 hScOnnx hBOnnx hMeanOnnx hVarOnnx
    hcB hhB hwB (hXSh.symm ▸ hShCase) hScSh hBSh hMeanSh hVarSh
    (hParamArr.symm ▸ hScRsh) (hParamArr.symm ▸ hBRsh) (hParamArr.symm ▸ hMeanRsh) (hParamArr.symm ▸ hVarRsh)
    hVarEps hInvStd hFusedScale hEvalSub hEvalMul hEvalAdd
  have hEvalNd := evalOnnxNode_batchNorm_ok hDomOk hDisjI64 hDisjQ hDisjD hOp hEvalBN
  have hAddNd' : evalNode onnxCoreQuantSem env5 {
      name := baseName, op := .elemBinary .add,
      inputs := #[nextVid + 4, nextVid + 2],
      outputs := #[(nextVid + 5, { shape := xShape.toArray, dtype := .fp16 })]
    } = some (Env.set env5 (nextVid + 5) (liftFp16Tensor (liftOnnxToCoreTensorVal yVal))) := by
    rw [hLiftY]; exact hAddNd
  exact st5.finishSingleNoLut hRel hYSh hOutDims hNotDupOnnx hEvalNd _ (fun _ h => by cases h) hAddNd' (fun _ => hYNN)

/-- Simulation for ONNX `BatchNormalization` (opset ≥ 9, inference mode, 5 inputs
    `[X, scale, B, input_mean, input_var]`, 1 output `[Y]`) over 4D `[1, C, H, W]` or 3D
    `[1, C, T]` inputs with static 1D `[C]` FP16 parameter initializers lowered to compile-time
    `fusedScale = scale * rsqrt(var + eps)` plus 3 PE ops `(X - mean) * fusedScale + B`. -/
theorem lowerBatchNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "BatchNormalization")
    (hStep : lowerBatchNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  revert hStep; unfold lowerBatchNorm
  refine except_ite_prop_throw_jp fun hOpset => except_ite_throw_jp fun hArity =>
    except_bind_cps fun pA hAttrs => ?_
  rcases pA with ⟨bnAttrs, epsBits⟩; dsimp -zetaHave only
  refine have_elim (have_elim (have_elim (have_elim (have_elim (have_elim (except_bind_cps fun _ hFresh => ?_))))))
  refine except_bind_cps fun pX hXIn => ?_
  rcases pX with ⟨xVid, xShape⟩; dsimp -zetaHave only
  generalize hSc : lookupOnnxInitSpec inits nd.inputs[1]! = sc?
  cases sc? with
  | none => exact fun h => nomatch h
  | some scaleSpec =>
    dsimp -zetaHave only
    generalize hB : lookupOnnxInitSpec inits nd.inputs[2]! = b?
    cases b? with
    | none => exact fun h => nomatch h
    | some bSpec =>
      dsimp -zetaHave only
      generalize hM : lookupOnnxInitSpec inits nd.inputs[3]! = m?
      cases m? with
      | none => exact fun h => nomatch h
      | some meanSpec =>
        dsimp -zetaHave only
        generalize hV : lookupOnnxInitSpec inits nd.inputs[4]! = v?
        cases v? with
        | none => exact fun h => nomatch h
        | some varSpec =>
          dsimp -zetaHave only
          refine except_bind_cps fun pSh hShapeRes => ?_
          rcases pSh with ⟨is3D, c, h, w⟩; dsimp -zetaHave only
          refine except_ite_throw_jp fun hScShNe => except_ite_throw_jp fun hBShNe =>
            except_ite_throw_jp fun hMeanShNe => except_ite_throw_jp fun hVarShNe =>
            have_elim (have_elim (have_elim (have_elim (have_elim (have_elim (
              except_bind_cps fun varEps hVarEps => except_bind_cps fun invStd hInvStd =>
              except_bind_cps fun fusedScale hFusedScale => except_ite_throw_jp fun hFusedShNe => ?_))))))
          intro hPure; cases hPure
          exact lowerBatchNorm_body_sim hDomOk hDisjI64 hDisjQ hDisjD hOp hOpset hArity hAttrs hFresh hXIn
            hSc hB hM hV hShapeRes hScShNe hBShNe hMeanShNe hVarShNe
            hVarEps hInvStd hFusedScale hFusedShNe rfl rfl rfl hRel hInit

end Vane.Proofs.E2E
