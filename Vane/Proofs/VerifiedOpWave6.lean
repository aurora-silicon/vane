module

public import Vane.Spec.FrozenVerifiedOpWave6
import all Vane.Pool
import all Vane.Pe
import all Vane.Frontend.Onnx
import all Vane.IR.Ops
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreToHwx.Common

public section

/-!
# Machine-Checked Soundness of Proof-Gated ONNX Lowering — Wave 6 (`VerifiedOpWave6`)

Proves all 12 frozen Wave 6 specifications from `Vane/Spec/FrozenVerifiedOpWave6.lean`, typed
directly `: Vane.Spec.S_...`:
1. `wave6_conv_sound : Vane.Spec.S_wave6_conv_sound` (`Conv`, `ConvTranspose`);
2. `wave6_pool_sound : Vane.Spec.S_wave6_pool_sound` (`MaxPool`, `AveragePool`, `GlobalAveragePool`, `GlobalMaxPool`);
3. `wave6_linear_sound : Vane.Spec.S_wave6_linear_sound` (`Gemm`, `MatMul`);
4. `wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound` (`BatchNormalization`);
5. `wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound` (`LayerNormalization`, `RMSNormalization`, `SimplifiedLayerNormalization`);
6. `wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound` (`InstanceNormalization`, `GroupNormalization`);
7. `wave6_gather_sound : Vane.Spec.S_wave6_gather_sound` (`Gather`);
8. `wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound` (`DequantizeLinear`);
9. `verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup`;
10. `verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint`;
11. `verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete`;
12. `wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous`.

Also provides explicit named per-op soundness witnesses `verifiedOpWave6Proof_<Op>` for every op
in `verifiedOnnxOpsWave6` (enforced 1-to-1 by `lean-guard legacy-ratchet`).
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.Quant
open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave6

-- ============================================================================
-- 1. Core Shared Helper Lemmas
-- ============================================================================

private theorem lookupAlias_empty (v : ValueId) : lookupAlias #[] v = v := by
  simp [lookupAlias, lookupAliasAux]

/-- Bridge lemma connecting Wave 2/6 pure attribute float lookup (`attrFloatWave2`) to
    `OnnxNode.attrFloat` (keeping `Vane.Frontend.Onnx.OnnxNode.attrFloat` reachable without a
    dummy binding in `Lower.lean`). -/
theorem wave6_attrFloat_eq_onnxNode_attrFloat (nd : OnnxNode) (name : String) (d : Float) :
    attrFloatWave2 nd.attributes name d = nd.attrFloat name d := by
  unfold attrFloatWave2 attrWave2? OnnxNode.attrFloat OnnxNode.attr?
  cases (nd.attributes.find? fun a => a.name == name) <;> rfl

private theorem dtype_eq_fp16_of_not_bne {d : DType} (h : (d != .fp16) = false) : d = .fp16 := by
  cases d <;> first | rfl | cases h

private theorem dtype_bne_fp16_false {d : DType} (h : d = .fp16) : (d != .fp16) = false := by
  subst h; rfl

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

private theorem evalCore_wave6Step_1 {target : Target} {cop : CoreOp} {suf : String}
    {x y : TensorVal UInt16} {xTy outTy : TensorType} {env : Env UInt16}
    (hxSh : x.shape = xTy.shape.toList) (hEnv0 : env 0 = some x)
    (hEval : coreFp16Sem.evalOp cop [x] [outTy] = some [y])
    (hySh : y.shape = outTy.shape.toList) :
    evalCoreFp16Outputs
      (mkWave6StepsGraph target #[(0, "x", xTy)]
        #[{ suffix := suf, op := .core cop, inputs := #[0], outputs := #[(1, outTy)] }] 1) env =
      some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk : inputShapesMatch env (#[(0, "x", xTy)] : Array (ValueId × String × TensorType)).toList = true := by
    simp [inputShapesMatch, hEnv0, hxSh]
  simp only [evalGraphOutputs, evalGraph, mkWave6StepsGraph, hInOk, ↓reduceIte]
  have hNodes : (#[{ suffix := suf, op := HighOp.core cop, inputs := #[0], outputs := #[(1, outTy)] }] : Array Wave6NodeStep).filterMap (wave6StepToCoreNode? "op") =
      #[{ name := (Wave6NodeStep.mk suf none (.core cop) #[0] #[(1, outTy)]).nodeName "op",
          op := cop, inputs := #[0], outputs := #[(1, outTy)] }] := rfl
  rw [hNodes]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hEval hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem evalCore_wave6Step_2 {target : Target} {cop : CoreOp} {nm0 nm1 suf : String}
    {a b y : TensorVal UInt16} {aTy bTy outTy : TensorType} {env : Env UInt16}
    (haSh : a.shape = aTy.shape.toList) (hbSh : b.shape = bTy.shape.toList)
    (hEnv0 : env 0 = some a) (hEnv1 : env 1 = some b)
    (hEval : coreFp16Sem.evalOp cop [a, b] [outTy] = some [y])
    (hySh : y.shape = outTy.shape.toList) :
    evalCoreFp16Outputs
      (mkWave6StepsGraph target #[(0, nm0, aTy), (1, nm1, bTy)]
        #[{ suffix := suf, op := .core cop, inputs := #[0, 1], outputs := #[(2, outTy)] }] 2) env =
      some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk : inputShapesMatch env (#[(0, nm0, aTy), (1, nm1, bTy)] : Array (ValueId × String × TensorType)).toList = true := by
    simp [inputShapesMatch, hEnv0, hEnv1, haSh, hbSh]
  simp only [evalGraphOutputs, evalGraph, mkWave6StepsGraph, hInOk, ↓reduceIte]
  have hNodes : (#[{ suffix := suf, op := HighOp.core cop, inputs := #[0, 1], outputs := #[(2, outTy)] }] : Array Wave6NodeStep).filterMap (wave6StepToCoreNode? "op") =
      #[{ name := (Wave6NodeStep.mk suf none (.core cop) #[0, 1] #[(2, outTy)]).nodeName "op",
          op := cop, inputs := #[0, 1], outputs := #[(2, outTy)] }] := rfl
  rw [hNodes]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1]) hEval hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem evalCore_wave6Step_3 {target : Target} {cop : CoreOp} {suf : String}
    {a b c y : TensorVal UInt16} {aTy bTy cTy outTy : TensorType} {env : Env UInt16}
    (haSh : a.shape = aTy.shape.toList) (hbSh : b.shape = bTy.shape.toList) (hcSh : c.shape = cTy.shape.toList)
    (hEnv0 : env 0 = some a) (hEnv1 : env 1 = some b) (hEnv2 : env 2 = some c)
    (hEval : coreFp16Sem.evalOp cop [a, b, c] [outTy] = some [y])
    (hySh : y.shape = outTy.shape.toList) :
    evalCoreFp16Outputs
      (mkWave6StepsGraph target #[(0, "x", aTy), (1, "w", bTy), (2, "b", cTy)]
        #[{ suffix := suf, op := .core cop, inputs := #[0, 1, 2], outputs := #[(3, outTy)] }] 3) env =
      some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hInOk : inputShapesMatch env (#[(0, "x", aTy), (1, "w", bTy), (2, "b", cTy)] : Array (ValueId × String × TensorType)).toList = true := by
    simp [inputShapesMatch, hEnv0, hEnv1, hEnv2, haSh, hbSh, hcSh]
  simp only [evalGraphOutputs, evalGraph, mkWave6StepsGraph, hInOk, ↓reduceIte]
  have hNodes : (#[{ suffix := suf, op := HighOp.core cop, inputs := #[0, 1, 2], outputs := #[(3, outTy)] }] : Array Wave6NodeStep).filterMap (wave6StepToCoreNode? "op") =
      #[{ name := (Wave6NodeStep.mk suf none (.core cop) #[0, 1, 2] #[(3, outTy)]).nodeName "op",
          op := cop, inputs := #[0, 1, 2], outputs := #[(3, outTy)] }] := rfl
  rw [hNodes]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0, hEnv1, hEnv2]) hEval hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem evalCoreConvVal_shape {kh kw sy sx : Nat} {pads : Array Nat} {groups : Nat}
    {act : Vane.Conv.ConvActivation} {x w y : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    {outTy : TensorType}
    (h : evalCoreConvVal kh kw sy sx pads groups act x w b? outTy = some [y]) :
    y.shape = outTy.shape.toList := by
  unfold evalCoreConvVal at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · dsimp only at h
          split at h
          · cases h
          · cases h; rfl
        · cases h
      · cases h
    · cases h

private theorem parseDims4D_shape {arr : Array Nat} {d : TensorDims}
    (h : parseDims4D? arr = some d) :
    arr.toList = [1, d.c, d.h, d.w] := by
  unfold parseDims4D? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

private theorem evalCorePoolVal_shape {kind : PoolKind} {kh kw sh sw : Nat} {pad : PoolPad}
    {excl : Bool} {x y : TensorVal UInt16} {outTy : TensorType}
    (h : evalCorePoolVal kind kh kw sh sw pad excl x outTy = some [y]) :
    y.shape = outTy.shape.toList := by
  unfold evalCorePoolVal at h
  dsimp +zetaHave only at h
  split at h
  · cases h
  · split at h
    · rename_i inD outD _ hOut
      have hOutSh : outTy.shape.toList = [1, outD.c, outD.h, outD.w] := parseDims4D_shape hOut
      split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · cases h; exact hOutSh.symm
              · cases h
            · cases kind
              · dsimp +zetaHave only at h
                split at h
                · cases h; exact hOutSh.symm
                · cases h
              · dsimp +zetaHave only at h
                split at h
                · cases h; exact hOutSh.symm
                · cases h
            · split at h
              · cases h; exact hOutSh.symm
              · cases h
          · cases h
        · cases h
      · cases h
    · cases h

private theorem evalCoreMatmulVal_shape {trA trB : Bool} {sc : UInt16}
    {a b y : TensorVal UInt16} {outTy : TensorType}
    (h : evalCoreMatmulVal trA trB sc a b outTy = some [y]) :
    y.shape = outTy.shape.toList := by
  unfold evalCoreMatmulVal at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

-- ============================================================================
-- 2. Frozen Spec 1: Convolution (`Conv` & `ConvTranspose`)
-- ============================================================================

private theorem computeConcreteConvPadsWave6_sound :
    ∀ h w kh kw sh sw autoPad rawPads pads ho wo,
      computeConcreteConvPadsWave6 h w kh kw sh sw autoPad rawPads = .ok (pads, ho, wo) →
      sh > 0 ∧ sw > 0 ∧ kh > 0 ∧ kw > 0 ∧ pads.size = 4 ∧
      (autoPad = "VALID" → pads = #[0, 0, 0, 0] ∧ h ≥ kh ∧ w ≥ kw ∧
        ho = (h - kh) / sh + 1 ∧ wo = (w - kw) / sw + 1) ∧
      (autoPad = "SAME_UPPER" → ho = ceilDiv h sh ∧ wo = ceilDiv w sw ∧
        pads[0]! ≤ pads[2]! ∧ pads[2]! ≤ pads[0]! + 1 ∧
        pads[1]! ≤ pads[3]! ∧ pads[3]! ≤ pads[1]! + 1) ∧
      (autoPad = "SAME_LOWER" → ho = ceilDiv h sh ∧ wo = ceilDiv w sw ∧
        pads[2]! ≤ pads[0]! ∧ pads[0]! ≤ pads[2]! + 1 ∧
        pads[3]! ≤ pads[1]! ∧ pads[1]! ≤ pads[3]! + 1) ∧
      ((autoPad = "" ∨ autoPad = "NOTSET") →
        h + pads[0]! + pads[2]! ≥ kh ∧ w + pads[1]! + pads[3]! ≥ kw ∧
        ho = (h + pads[0]! + pads[2]! - kh) / sh + 1 ∧
        wo = (w + pads[1]! + pads[3]! - kw) / sw + 1) := by
  intro h w kh kw sh sw autoPad rawPads pads ho wo hOk
  unfold computeConcreteConvPadsWave6 at hOk
  split at hOk; · cases hOk
  rename_i hs
  have hsh : sh > 0 := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs; omega
  have hsw : sw > 0 := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs; omega
  split at hOk; · cases hOk
  rename_i hk
  have hkh : kh > 0 := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hk; omega
  have hkw : kw > 0 := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hk; omega
  split at hOk
  · -- VALID
    split at hOk; · cases hOk
    rename_i hge
    cases hOk
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
    refine ⟨hsh, hsw, hkh, hkw, rfl, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, by omega, by omega, rfl, rfl⟩
    · intro hc; exact absurd hc (by decide)
    · intro hc; exact absurd hc (by decide)
    · intro hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
  · -- SAME_UPPER
    cases hOk
    refine ⟨hsh, hsw, hkh, hkw, rfl, ?_, ?_, ?_, ?_⟩
    · intro hc; exact absurd hc (by decide)
    · intro _; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · intro hc; exact absurd hc (by decide)
    · intro hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
  · -- SAME_LOWER
    cases hOk
    refine ⟨hsh, hsw, hkh, hkw, rfl, ?_, ?_, ?_, ?_⟩
    · intro hc; exact absurd hc (by decide)
    · intro hc; exact absurd hc (by decide)
    · intro _; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · intro hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
  · -- ""
    split at hOk
    · rename_i p0 p1 p2 p3 _
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      dsimp +zetaHave only at hOk
      split at hOk; · cases hOk
      rename_i hge
      cases hOk
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
      refine ⟨hsh, hsw, hkh, hkw, rfl, ?_, ?_, ?_, ?_⟩
      · intro hc; exact absurd hc (by decide)
      · intro hc; exact absurd hc (by decide)
      · intro hc; exact absurd hc (by decide)
      · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · cases hOk
  · -- "NOTSET"
    split at hOk
    · rename_i p0 p1 p2 p3 _
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      dsimp +zetaHave only at hOk
      split at hOk; · cases hOk
      rename_i hge
      cases hOk
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
      refine ⟨hsh, hsw, hkh, hkw, rfl, ?_, ?_, ?_, ?_⟩
      · intro hc; exact absurd hc (by decide)
      · intro hc; exact absurd hc (by decide)
      · intro hc; exact absurd hc (by decide)
      · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · cases hOk
  · cases hOk

private theorem parseConvDilationsWave6_pos {isConv1d : Bool} {attrs : Array OnnxAttribute}
    {dh dw : Nat} (hOk : parseConvDilationsWave6 isConv1d attrs = .ok (dh, dw)) :
    dh > 0 ∧ dw > 0 := by
  unfold parseConvDilationsWave6 at hOk
  split at hOk
  · split at hOk
    · split at hOk
      · split at hOk; · cases hOk
        rename_i hPos; cases hOk; omega
      · cases hOk
    · cases hOk; omega
  · split at hOk
    · split at hOk
      · split at hOk; · cases hOk
        rename_i hPos; cases hOk
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hPos
        omega
      · cases hOk
    · cases hOk; omega

private theorem planConvWave6_props {attrs : Array OnnxAttribute} {xShape wShape : Array Nat}
    {bShape? : Option (Array Nat)} {plan : ConvPlan}
    (hOk : planConvWave6 attrs xShape wShape bShape? = .ok plan) :
    plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cout % plan.group = 0 ∧
    plan.cin / plan.group = plan.cinPerG ∧
    plan.effKH = (plan.kh0 - 1) * plan.dh + 1 ∧
    plan.effKW = (plan.kw0 - 1) * plan.dw + 1 ∧
    plan.pads.size = 4 ∧
    plan.coreOp = .conv plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group plan.hasBias .none ∧
    plan.outShape = (if plan.isConv1d then #[1, plan.cout, plan.wo] else #[1, plan.cout, plan.ho, plan.wo]) ∧
    plan.isConv1d = (xShape.size == 3) ∧
    plan.hasBias = bShape?.isSome ∧
    plan.sh > 0 ∧ plan.sw > 0 ∧ plan.dh > 0 ∧ plan.dw > 0 ∧
    (plan.isConv1d = true → xShape = #[1, plan.cin, plan.w] ∧ wShape = #[plan.cout, plan.cinPerG, plan.kw0] ∧ plan.h = 1 ∧ plan.kh0 = 1) ∧
    (plan.isConv1d = false → xShape = #[1, plan.cin, plan.h, plan.w] ∧ wShape = #[plan.cout, plan.cinPerG, plan.kh0, plan.kw0]) ∧
    (∃ apRaw rawPads, attrStringCheckedWave2 attrs "auto_pad" "NOTSET" = .ok apRaw ∧
      computeConcreteConvPadsWave6 plan.h plan.w plan.effKH plan.effKW plan.sh plan.sw (normalizeAutoPadWave6 apRaw) rawPads = .ok (plan.pads, plan.ho, plan.wo)) := by
  unfold planConvWave6 at hOk
  split at hOk; · cases hOk
  rename_i hRank
  have hRankOr : xShape.size = 4 ∨ xShape.size = 3 := by
    simp only [Bool.and_eq_true, bne_iff_ne] at hRank
    by_cases h4 : xShape.size = 4
    · exact Or.inl h4
    · by_cases h3 : xShape.size = 3
      · exact Or.inr h3
      · exact absurd ⟨h4, h3⟩ hRank
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i hN1
  have hx0 : xShape[0]! = 1 := by simpa [bne_iff_ne] using hN1
  split at hOk; · cases hOk
  rename_i dh dw hDil
  have hDilPos := parseConvDilationsWave6_pos hDil
  split at hOk; · cases hOk
  rename_i apRaw hAp
  split at hOk; · cases hOk
  rename_i cin h w cout cinPerG kh0 kw0 sh sw rawPads hGeom
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hGrpPos
  split at hOk; · cases hOk
  rename_i hChOk
  split at hOk; · cases hOk
  rename_i pads ho wo hPads
  split at hOk; · cases hOk
  rename_i hasBias hBias
  cases hOk
  dsimp only
  have hP := computeConcreteConvPadsWave6_sound _ _ _ _ _ _ _ _ _ _ _ hPads
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hChOk
  have hBiasEq : hasBias = bShape?.isSome := by
    cases bShape? with
    | none => cases hBias; rfl
    | some bSh =>
      dsimp only at hBias
      split at hBias; · cases hBias
      cases hBias; rfl
  have h1d : (xShape.size == 3) = true →
      xShape = #[1, cin, w] ∧ wShape = #[cout, cinPerG, kw0] ∧ h = 1 ∧ kh0 = 1 := by
    intro h3
    have hxSz : xShape.size = 3 := by simpa using h3
    unfold parseConvGeomWave6 at hGeom
    simp only [h3, ↓reduceIte] at hGeom
    split at hGeom
    · rename_i co cpg kw1 hwList
      split at hGeom; · cases hGeom
      split at hGeom; · cases hGeom
      split at hGeom; · cases hGeom
      cases hGeom
      have hwArr : wShape = #[cout, cinPerG, kw0] := by apply Array.ext'; simpa using hwList
      have hxArr : xShape = #[1, xShape[1]!, xShape[2]!] := by
        match hL : xShape.toList with
        | [a0, a1, a2] =>
          have hA : xShape = #[a0, a1, a2] := by apply Array.ext'; simpa using hL
          rw [hA] at hx0 ⊢
          have ha0 : a0 = 1 := by simpa using hx0
          subst ha0; rfl
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
          have : xShape.toList.length = 3 := by simpa using hxSz
          simp [hL] at this
      exact ⟨hxArr, hwArr, rfl, rfl⟩
    · cases hGeom
  have h2d : (xShape.size == 3) = false →
      xShape = #[1, cin, h, w] ∧ wShape = #[cout, cinPerG, kh0, kw0] := by
    intro hNot3
    have hxSz : xShape.size = 4 := by
      rcases hRankOr with h4 | h3
      · exact h4
      · simp [h3] at hNot3
    unfold parseConvGeomWave6 at hGeom
    simp only [hNot3, Bool.false_eq_true, ↓reduceIte] at hGeom
    split at hGeom
    · rename_i co cpg kh2 kw2 hwList
      split at hGeom; · cases hGeom
      split at hGeom; · cases hGeom
      split at hGeom; · cases hGeom
      cases hGeom
      have hwArr : wShape = #[cout, cinPerG, kh0, kw0] := by apply Array.ext'; simpa using hwList
      have hxArr : xShape = #[1, xShape[1]!, xShape[2]!, xShape[3]!] := by
        match hL : xShape.toList with
        | [a0, a1, a2, a3] =>
          have hA : xShape = #[a0, a1, a2, a3] := by apply Array.ext'; simpa using hL
          rw [hA] at hx0 ⊢
          have ha0 : a0 = 1 := by simpa using hx0
          subst ha0; rfl
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          have : xShape.toList.length = 4 := by simpa using hxSz
          simp [hL] at this
      exact ⟨hxArr, hwArr⟩
    · cases hGeom
  exact ⟨by omega, hChOk.1.1, hChOk.1.2, hChOk.2, rfl, rfl, hP.2.2.2.2.1, rfl, rfl,
    rfl, hBiasEq, hP.1, hP.2.1, hDilPos.1, hDilPos.2, h1d, h2d, ⟨apRaw, rawPads, hAp, hPads⟩⟩

private theorem computeConvTransposePadsWave6_props :
    ∀ h w kh kw sh sw dh dw opH opW autoPad rawPads? outShape? pads ho wo,
      computeConvTransposePadsWave6 h w kh kw sh sw dh dw opH opW autoPad rawPads? outShape? = .ok (pads, ho, wo) →
      let ekH := (kh - 1) * dh + 1
      let ekW := (kw - 1) * dw + 1
      pads.size = 4 ∧ ho > 0 ∧ wo > 0 ∧
      (outShape? = none → autoPad = "VALID" →
        pads = #[0, 0, 0, 0] ∧ ho = sh * (h - 1) + ekH + opH ∧ wo = sw * (w - 1) + ekW + opW) ∧
      (outShape? = none → (autoPad = "SAME_UPPER" ∨ autoPad = "SAME_LOWER") →
        ho = h * sh ∧ wo = w * sw) ∧
      (outShape? = none → (autoPad = "" ∨ autoPad = "NOTSET") →
        ho = sh * (h - 1) + ekH + opH - pads[0]! - pads[2]! ∧
        wo = sw * (w - 1) + ekW + opW - pads[1]! - pads[3]!) ∧
      (∀ os, outShape? = some os →
        ho + pads[0]! + pads[2]! ≥ opH + ekH ∧ wo + pads[1]! + pads[3]! ≥ opW + ekW ∧
        (ho + pads[0]! + pads[2]! - opH - ekH) / sh + 1 = h ∧
        (wo + pads[1]! + pads[3]! - opW - ekW) / sw + 1 = w) := by
  intro h w kh kw sh sw dh dw opH opW autoPad rawPads? outShape? pads ho wo hOk
  unfold computeConvTransposePadsWave6 at hOk
  split at hOk; · cases hOk
  rename_i hPos
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  split at hOk
  · -- outShape? = some os
    rename_i os
    split at hOk
    · rename_i os0 os1 _
      split at hOk; · cases hOk
      rename_i hOsPos
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOsPos
      split at hOk
      · split at hOk; · cases hOk
        split at hOk; · cases hOk
        rename_i hCheck
        cases hOk
        have hD : os0.toNat + 0 + 0 ≥ opH + ((kh - 1) * dh + 1) ∧
            os1.toNat + 0 + 0 ≥ opW + ((kw - 1) * dw + 1) ∧
            (os0.toNat + 0 + 0 - opH - ((kh - 1) * dh + 1)) / sh + 1 = h ∧
            (os1.toNat + 0 + 0 - opW - ((kw - 1) * dw + 1)) / sw + 1 = w := by
          split at hCheck; · cases hCheck
          rename_i hGe
          split at hCheck; · cases hCheck
          rename_i hEq
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hGe
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hEq
          exact ⟨by omega, by omega, hEq.1, hEq.2⟩
        refine ⟨rfl, by omega, by omega, (fun hN => by cases hN), (fun hN => by cases hN), (fun hN => by cases hN), ?_⟩
        intro _ _; simpa using hD
      · split at hOk; · cases hOk
        rename_i hCheck
        cases hOk
        have hCheckOk : ∀ pt pl pb pr (e1 e2 e3 : String),
            (if (os0.toNat + pt + pb < opH + ((kh - 1) * dh + 1) || os1.toNat + pl + pr < opW + ((kw - 1) * dw + 1)) = true
              then Except.error e1
              else if ((os0.toNat + pt + pb - opH - ((kh - 1) * dh + 1)) / sh + 1 != h ||
                       (os1.toNat + pl + pr - opW - ((kw - 1) * dw + 1)) / sw + 1 != w) = true
                then Except.error e2
                else if (os0.toNat + pt + pb >= sh * (h - 1) + ((kh - 1) * dh + 1) + Nat.max sh dh ||
                         os1.toNat + pl + pr >= sw * (w - 1) + ((kw - 1) * dw + 1) + Nat.max sw dw) = true
                  then Except.error e3
                  else Except.ok ()) = (Except.ok () : Except String Unit) →
            os0.toNat + pt + pb ≥ opH + ((kh - 1) * dh + 1) ∧
            os1.toNat + pl + pr ≥ opW + ((kw - 1) * dw + 1) ∧
            (os0.toNat + pt + pb - opH - ((kh - 1) * dh + 1)) / sh + 1 = h ∧
            (os1.toNat + pl + pr - opW - ((kw - 1) * dw + 1)) / sw + 1 = w := by
          intro pt pl pb pr e1 e2 e3 hC
          split at hC; · cases hC
          rename_i hGe
          split at hC; · cases hC
          rename_i hEq
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hGe
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hEq
          exact ⟨by omega, by omega, hEq.1, hEq.2⟩
        have hRes := hCheckOk _ _ _ _ _ _ _ hCheck
        refine ⟨rfl, by omega, by omega, (fun hN => by cases hN), (fun hN => by cases hN), (fun hN => by cases hN), ?_⟩
        intro _ _; simpa using hRes
    · cases hOk
  · -- outShape? = none
    split at hOk
    · cases hOk
      refine ⟨rfl, by omega, by omega, ?_, ?_, ?_, (fun _ hS => by cases hS)⟩
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro _ hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
      · intro _ hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
    · split at hOk; · cases hOk
      cases hOk
      refine ⟨rfl, Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_, (fun _ hS => by cases hS)⟩
      · intro _ hc; exact absurd hc (by decide)
      · intro _ _; exact ⟨rfl, rfl⟩
      · intro _ hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
    · split at hOk; · cases hOk
      cases hOk
      refine ⟨rfl, Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_, (fun _ hS => by cases hS)⟩
      · intro _ hc; exact absurd hc (by decide)
      · intro _ _; exact ⟨rfl, rfl⟩
      · intro _ hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
    · rename_i hNotV hNotSU hNotSL
      split at hOk
      · split at hOk; · cases hOk
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        rename_i hRem
        cases hOk
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hRem
        refine ⟨rfl, by omega, by omega, ?_, ?_, ?_, (fun _ hS => by cases hS)⟩
        · intro _ hc; exact absurd hc hNotV
        · intro _ hc; rcases hc with hc | hc
          · exact absurd hc hNotSU
          · exact absurd hc hNotSL
        · intro _ _; simp
      · cases hOk

private theorem planConvTransposeWave6_props
    {attrs : Array OnnxAttribute} {xShape wShape : Array Nat}
    {bShape? : Option (Array Nat)} {allowViewOps : Bool} {plan : ConvTransposePlan}
    (hOk : planConvTransposeWave6 attrs xShape wShape bShape? allowViewOps = .ok plan) :
    plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cinPerG = plan.cin / plan.group ∧
    plan.cout = plan.coutPerG * plan.group ∧ plan.pads.size = 4 ∧
    plan.ho > 0 ∧ plan.wo > 0 ∧ plan.outShape = #[1, plan.cout, plan.ho, plan.wo] ∧
    plan.sh > 0 ∧ plan.sw > 0 ∧ plan.dh > 0 ∧ plan.dw > 0 ∧
    plan.opH < Nat.max plan.sh plan.dh ∧ plan.opW < Nat.max plan.sw plan.dw ∧
    (plan.sh > 1 ∨ plan.sw > 1 → allowViewOps = true) ∧
    xShape = #[1, plan.cin, plan.h, plan.w] ∧
    wShape = #[plan.cin, plan.coutPerG, plan.kh, plan.kw] ∧
    plan.hasBias = bShape?.isSome ∧
    (∃ apRaw, attrStringCheckedWave2 attrs "auto_pad" "NOTSET" = .ok apRaw ∧
      computeConvTransposePadsWave6 plan.h plan.w plan.kh plan.kw plan.sh plan.sw plan.dh plan.dw plan.opH plan.opW
        (normalizeAutoPadWave6 apRaw) (attrIntsWave6? attrs "pads") (attrIntsWave6? attrs "output_shape") = .ok (plan.pads, plan.ho, plan.wo)) := by
  unfold planConvTransposeWave6 at hOk
  split at hOk
  · rename_i n cin h w hxList
    split at hOk; · cases hOk
    rename_i hN1
    have hn1 : n = 1 := by simpa [bne_iff_ne] using hN1
    subst hn1
    split at hOk; · cases hOk
    split at hOk
    · rename_i wCin coutPerG kh kw hwList
      split at hOk; · cases hOk
      rename_i hWOk
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Decidable.not_not] at hWOk
      have hwCin : wCin = cin := hWOk.1.1.1
      rw [hwCin] at hwList
      dsimp +zetaHave only at hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i hGrpPos
      split at hOk; · cases hOk
      rename_i hDiv
      split at hOk; · cases hOk
      rename_i sh sw hSt
      have hStPos : sh > 0 ∧ sw > 0 := by
        split at hSt
        · split at hSt
          · split at hSt; · cases hSt
            rename_i hP; cases hSt
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hP; omega
          · cases hSt
        · cases hSt; omega
      split at hOk; · cases hOk
      rename_i dh dw hDil
      have hDilPos : dh > 0 ∧ dw > 0 := by
        split at hDil
        · split at hDil
          · split at hDil; · cases hDil
            rename_i hP; cases hDil
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hP; omega
          · cases hDil
        · cases hDil; omega
      split at hOk; · cases hOk
      rename_i opH opW hOp
      have hOpBounds : opH < Nat.max sh dh ∧ opW < Nat.max sw dw := by
        have hShPos := hStPos.1
        have hSwPos := hStPos.2
        split at hOp
        · split at hOp
          · split at hOp; · cases hOp
            rename_i hP; cases hOp
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hP; omega
          · cases hOp
        · cases hOp
          exact ⟨Nat.lt_of_lt_of_le hShPos (Nat.le_max_left sh dh),
                 Nat.lt_of_lt_of_le hSwPos (Nat.le_max_left sw dw)⟩
      split at hOk; · cases hOk
      rename_i apRaw hAp
      split at hOk; · cases hOk
      rename_i pads ho wo hPads
      split at hOk; · cases hOk
      rename_i hView
      split at hOk; · cases hOk
      rename_i hasBias hBias
      cases hOk
      dsimp only
      obtain ⟨hSz, hHo, hWo, _⟩ := computeConvTransposePadsWave6_props _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPads
      have hViewImp : sh > 1 ∨ sw > 1 → allowViewOps = true := by
        intro hGt
        cases hA : allowViewOps with
        | true => rfl
        | false =>
          rw [hA] at hView
          simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq] at hView
          exact absurd hGt hView
      have hxArr : xShape = #[1, cin, h, w] := by apply Array.ext'; simpa using hxList
      have hwArr : wShape = #[cin, coutPerG, kh, kw] := by apply Array.ext'; simpa using hwList
      have hBiasEq : hasBias = bShape?.isSome := by
        cases bShape? with
        | none => cases hBias; rfl
        | some bSh =>
          dsimp only at hBias
          split at hBias; · cases hBias
          cases hBias; rfl
      exact ⟨by omega, by simpa [bne_iff_ne] using hDiv, rfl, rfl, hSz, hHo, hWo, rfl,
        hStPos.1, hStPos.2, hDilPos.1, hDilPos.2, hOpBounds.1, hOpBounds.2, hViewImp,
        hxArr, hwArr, hBiasEq, ⟨apRaw, hAp, hPads⟩⟩
    · cases hOk
  · cases hOk

private theorem polyphase_geom_sound :
    ∀ dim gridDim minD maxD,
      dim ≥ 1 → gridDim ≥ 1 → minD ≤ maxD →
      let (pt, pb, pk, convDim) := computePolyphaseAxisGeometryWave6 dim gridDim minD maxD
      pk ≥ 1 ∧ pt < pk ∧ convDim ≥ gridDim ∧ convDim = dim + pt + pb - pk + 1 ∧
      ¬(pk = 2 ∧ pt = 0 ∧ pb > 0) ∧
      (∀ d : Int, minD ≤ d → d ≤ maxD → 0 ≤ d + (pt : Int) ∧ d + (pt : Int) < (pk : Int)) := by
  intro dim gridDim minD maxD hDim hGrid hMinMax
  unfold computePolyphaseAxisGeometryWave6
  dsimp only
  let pt0 : Nat := Nat.max (if minD < 0 then (-minD).toNat else 0) (if gridDim > dim then gridDim - dim else 0)
  let needKFromMax : Nat := if (pt0 : Int) + maxD + 1 > 0 then ((pt0 : Int) + maxD + 1).toNat else 1
  let pk0 : Nat := Nat.max 1 (Nat.max (pt0 + 1) needKFromMax)
  let pb0 : Nat := if gridDim + pk0 - 1 > dim + pt0 then gridDim + pk0 - 1 - (dim + pt0) else 0
  have hPt0Min : 0 ≤ minD + (pt0 : Int) := by
    have h1 : (if minD < 0 then (-minD).toNat else 0) ≤ pt0 := Nat.le_max_left ..
    split at h1 <;> omega
  have hPt0Grid : gridDim ≤ dim + pt0 := by
    have h2 : (if gridDim > dim then gridDim - dim else 0) ≤ pt0 := Nat.le_max_right ..
    split at h2 <;> omega
  have hNeedPos : (pt0 : Int) + maxD + 1 > 0 := by omega
  have hNeedEq : (needKFromMax : Int) = (pt0 : Int) + maxD + 1 := by
    change ((if (pt0 : Int) + maxD + 1 > 0 then ((pt0 : Int) + maxD + 1).toNat else 1 : Nat) : Int) = _
    simp only [hNeedPos, ↓reduceIte]; omega
  have hPk0Ge1 : pk0 ≥ 1 := Nat.le_max_left ..
  have hPk0GtPt0 : pt0 + 1 ≤ pk0 := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hPk0GeNeed : needKFromMax ≤ pk0 := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have hConv0 : dim + pt0 + pb0 ≥ gridDim + pk0 - 1 := by
    change dim + pt0 + (if gridDim + pk0 - 1 > dim + pt0 then gridDim + pk0 - 1 - (dim + pt0) else 0) ≥ _
    split <;> omega
  change let (pt, pk, pb) := if (pk0 == 2 && pt0 == 0 && pb0 > 0) = true then (1, 3, pb0) else (pt0, pk0, pb0)
    pk ≥ 1 ∧ pt < pk ∧ dim + pt + pb - pk + 1 ≥ gridDim ∧ dim + pt + pb - pk + 1 = dim + pt + pb - pk + 1 ∧
    ¬(pk = 2 ∧ pt = 0 ∧ pb > 0) ∧
    (∀ d : Int, minD ≤ d → d ≤ maxD → 0 ≤ d + (pt : Int) ∧ d + (pt : Int) < (pk : Int))
  cases hOv : (pk0 == 2 && pt0 == 0 && pb0 > 0) with
  | true =>
    simp only [↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOv
    rcases hOv with ⟨⟨hPk2, hPt0⟩, hPb0⟩
    refine ⟨by omega, by omega, by omega, trivial, by omega, ?_⟩
    intro d hd1 hd2; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotOv : ¬(pk0 = 2 ∧ pt0 = 0 ∧ pb0 > 0) := by
      intro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hOv
    refine ⟨hPk0Ge1, by omega, by omega, trivial, hNotOv, ?_⟩
    intro d hd1 hd2; omega

/-- Frozen Spec 1: Convolution (`Conv` & `ConvTranspose`). -/
theorem wave6_conv_sound : Vane.Spec.S_wave6_conv_sound := by
  refine ⟨computeConcreteConvPadsWave6_sound, ?_, computeConvTransposePadsWave6_props, ?_, polyphase_geom_sound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xShape wShape bShape? plan hOk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := planConvWave6_props hOk
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, ?_, ?_⟩
    · intro target x w y xTy wTy env hNoB
      dsimp only [buildConv2dCoreWave6Steps]
      intro hEv hxSh hwSh hEnv0 hEnv1
      unfold evalWave6Conv2dFp16 at hEv
      split at hEv; · cases hEv
      rename_i hNotBad
      have hNot1d : plan.isConv1d = false := by
        cases h1d : plan.isConv1d
        · rfl
        · simp [h1d] at hNotBad
      have hOutSh : plan.outShape = #[1, plan.cout, plan.ho, plan.wo] := by
        rw [h9, hNot1d]; rfl
      split at hEv
      · rename_i y' hConv
        cases hEv
        rw [hOutSh] at hConv
        rw [h8, hNoB]
        have hOp : coreFp16Sem.evalOp (.conv plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group false .none)
            [x, w] [{ shape := #[1, plan.cout, plan.ho, plan.wo], dtype := .fp16 }] = some [y] := hConv
        exact evalCore_wave6Step_2 hxSh hwSh hEnv0 hEnv1 hOp (evalCoreConvVal_shape hConv)
      · cases hEv
    · intro target x w b y xTy wTy bTy env hHasB
      dsimp only [buildConv2dCoreWave6Steps]
      intro hEv hxSh hwSh hbSh hEnv0 hEnv1 hEnv2
      unfold evalWave6Conv2dFp16 at hEv
      split at hEv; · cases hEv
      rename_i hNotBad
      have hNot1d : plan.isConv1d = false := by
        cases h1d : plan.isConv1d
        · rfl
        · simp [h1d] at hNotBad
      have hOutSh : plan.outShape = #[1, plan.cout, plan.ho, plan.wo] := by
        rw [h9, hNot1d]; rfl
      split at hEv
      · rename_i y' hConv
        cases hEv
        rw [hOutSh] at hConv
        rw [h8, hHasB]
        have hOp : coreFp16Sem.evalOp (.conv plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group true .none)
            [x, w, b] [{ shape := #[1, plan.cout, plan.ho, plan.wo], dtype := .fp16 }] = some [y] := hConv
        exact evalCore_wave6Step_3 hxSh hwSh hbSh hEnv0 hEnv1 hEnv2 hOp (evalCoreConvVal_shape hConv)
      · cases hEv
  · intro attrs xShape wShape bShape? allowViewOps plan hOk
    exact planConvTransposeWave6_props hOk
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 3. Frozen Spec 2: Spatial & Global Pooling
-- ============================================================================

private theorem planLocalPoolWave6_props {target : Target} {k : PoolKind}
    {attrs : Array OnnxAttribute} {xShape : Array Nat} {plan : LocalPoolPlan}
    (hOk : planLocalPoolWave6 target k attrs xShape = .ok plan) :
    plan.kind = k ∧ plan.outShape.size = 4 ∧ plan.kh > 0 ∧ plan.kw > 0 ∧ plan.sh > 0 ∧ plan.sw > 0 ∧
    plan.coreOp = .pool k plan.kh plan.kw plan.sh plan.sw plan.padMode plan.excludePad ∧
    (k = .max → plan.excludePad = true) ∧
    (k = .avg → plan.excludePad = (attrIntWave6 attrs "count_include_pad" 0 == 0)) ∧
    (∃ c h w be gh gw, xShape = #[1, c, h, w] ∧
      resolvePoolBackend ({
        target := target, op := k, dims := { c := c, h := h, w := w },
        kh := plan.kh, kw := plan.kw, sh := plan.sh, sw := plan.sw,
        pad := plan.padMode, excludePad := plan.excludePad
      } : PoolSpec) = .ok (be, gh, gw) ∧
      plan.outShape = #[1, c, gh.out, gw.out]) := by
  unfold planLocalPoolWave6 at hOk
  split at hOk
  · rename_i n c h w hxList
    split at hOk; · cases hOk
    rename_i hN1
    have hn1 : n = 1 := by simpa [bne_iff_ne] using hN1
    subst hn1
    split at hOk
    · cases hOk
    · dsimp +zetaHave only at hOk
      split at hOk; · cases hOk
      rename_i kh kw hK
      have hKhKw : kh > 0 ∧ kw > 0 := by
        split at hK
        · split at hK; · cases hK
          rename_i hPos
          cases hK
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hPos
          omega
        · cases hK
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i sh sw hS
      have hShSw : sh > 0 ∧ sw > 0 := by
        split at hS
        · split at hS
          · split at hS; · cases hS
            rename_i hPos
            cases hS
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hPos
            omega
          · cases hS
        · cases hS; omega
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i be gh gw hRes
      cases hOk
      have hxArr : xShape = #[1, c, h, w] := by apply Array.ext'; simpa using hxList
      refine ⟨rfl, rfl, hKhKw.1, hKhKw.2, hShSw.1, hShSw.2, rfl, ?_, ?_, ⟨c, h, w, be, gh, gw, hxArr, hRes, rfl⟩⟩
      · intro hk; subst hk; rfl
      · intro hk; subst hk; rfl
  · cases hOk

private theorem evalWave6GlobalPool_core {isMax : Bool} {x y : TensorVal UInt16} {outTy : TensorType}
    (h : evalWave6GlobalPoolFp16 isMax x outTy = some y) :
    coreFp16Sem.evalOp (.reduce (if isMax then .max else .mean) #[2, 3] true 0) [x] [outTy] = some [y] ∧
    y.shape = outTy.shape.toList := by
  unfold evalWave6GlobalPoolFp16 at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i inD outD hIn hOut
      split at h
      · rename_i hCond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨⟨⟨hx4, hout4⟩, hOC⟩, hOH⟩, hOW⟩, hCLe⟩, hHLe⟩, hWLe⟩
        have hxLen : x.shape.length = 4 := by rw [hx4]; rfl
        have hAxes : parseCoreReduceAxesLogical? x.shape.length #[2, 3] = some (false, true, true) := by
          rw [hxLen]; rfl
        have hExp : expectedReduceLogicalShape? x.shape false true true = some outTy.shape.toList := by
          rw [hx4, hout4]; rfl
        have hdtEq := dtype_eq_fp16_of_not_bne hdt
        have hdtF := dtype_bne_fp16_false hdtEq
        have hUsesEps : (if isMax then ReduceOp.max else ReduceOp.mean).usesEps = false := by
          cases isMax <;> decide
        have hOutMatch : (outD.c != inD.c || outD.h != 1 || outD.w != 1) = false := by
          simp [hOC, hOH, hOW]
        have hBounds : (inD.c ≤ 65535 && inD.h ≤ 65535 && inD.w ≤ 65535) = true := by
          simp [hCLe, hHLe, hWLe]
        refine ⟨?_, rfl⟩
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreReduceVal,
          Bool.not_true, Bool.false_or, hdtF, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
          rw [hIn] at hIn'; cases hIn'
          rw [hOut] at hOut'; cases hOut'
          rw [hAxes] at hAx'; cases hAx'
          simp only [hExp, beq_self_eq_true, ↓reduceIte]
          unfold evalCoreReduceTensor?
          simp only [hOutMatch, Bool.false_eq_true, ↓reduceIte, Bool.true_or, hUsesEps,
            Bool.not_false, Bool.and_true, hBounds, Nat.one_mul, Option.map_some]
        · rename_i hNone
          exact absurd hAxes (hNone inD outD false true true hIn hOut)
      · cases h
    · cases h

/-- Frozen Spec 2: Spatial & Global Pooling. -/
theorem wave6_pool_sound : Vane.Spec.S_wave6_pool_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro target k attrs xShape plan hOk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := planLocalPoolWave6_props hOk
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
    intro t x y xTy env
    dsimp only [buildLocalPoolWave6Steps]
    intro hEv hxSh hEnv0
    unfold evalWave6LocalPoolFp16 at hEv
    split at hEv
    · rename_i y' hPool
      cases hEv
      rw [h7, ← h1]
      exact evalCore_wave6Step_1 hxSh hEnv0 hPool (evalCorePoolVal_shape hPool)
    · cases hEv
  · intro isMax xShape plan hOk
    unfold planGlobalPoolWave6 at hOk
    split at hOk
    · rename_i c h w hxList
      split at hOk
      · cases hOk
      · cases hOk
        have hGet1 : xShape.getD 1 0 = c := by
          have h1Lt : 1 < xShape.size := by simp [← Array.length_toList, hxList]
          simp [Array.getD, h1Lt, ← Array.getElem_toList, hxList]
        refine ⟨rfl, by rw [hGet1], rfl, ?_⟩
        intro target x y xTy env
        dsimp only [buildGlobalPoolWave6Steps]
        intro hEv hxSh hEnv0
        obtain ⟨hOp, hySh⟩ := evalWave6GlobalPool_core hEv
        exact evalCore_wave6Step_1 hxSh hEnv0 hOp hySh
    · cases hOk
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 4. Frozen Spec 3: Linear Algebra (`Gemm`, `MatMul`)
-- ============================================================================

private theorem planGemmWave6_props {attrs : Array OnnxAttribute} {xShape wShape : Array Nat}
    {bElems? : Option Nat} {plan : GemmPlan}
    (hOk : planGemmWave6 attrs xShape wShape bElems? = .ok plan) :
    plan.cin > 0 ∧ plan.cout > 0 ∧
    plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
    plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 plan.hasBias .none ∧
    plan.outShape = (if xShape.size == 2 then #[1, plan.cout] else #[1, plan.cout, 1, 1]) ∧
    plan.hasBias = bElems?.isSome ∧
    (plan.transB = true → wShape = #[plan.cout, plan.cin]) ∧
    (plan.transB = false → wShape = #[plan.cin, plan.cout]) ∧
    (xShape = #[1, plan.cin] ∨ xShape = #[1, plan.cin, 1, 1]) := by
  unfold planGemmWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i is2D cin hIn
  have hInProps : cin > 0 ∧ is2D = (xShape.size == 2) ∧ (xShape = #[1, cin] ∨ xShape = #[1, cin, 1, 1]) := by
    split at hIn
    · rename_i c hx
      split at hIn; · cases hIn
      rename_i hc0
      cases hIn
      have hArr : xShape = #[1, cin] := by apply Array.ext'; simpa using hx
      have hSz : xShape.size = 2 := by rw [hArr]; rfl
      exact ⟨by simp only [beq_iff_eq] at hc0; omega, by simp [hSz], Or.inl hArr⟩
    · rename_i c hx
      split at hIn; · cases hIn
      rename_i hc0
      cases hIn
      have hArr : xShape = #[1, cin, 1, 1] := by apply Array.ext'; simpa using hx
      have hSz : xShape.size = 4 := by rw [hArr]; rfl
      exact ⟨by simp only [beq_iff_eq] at hc0; omega, by simp [hSz], Or.inr hArr⟩
    · cases hIn
    · cases hIn
  split at hOk
  · rename_i b0 b1 hwList
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    rename_i cout hCoutRes
    split at hOk; · cases hOk
    rename_i hCout0
    split at hOk; · cases hOk
    rename_i hasBias hBias
    cases hOk
    dsimp only
    have hwArr : wShape = #[b0, b1] := by apply Array.ext'; simpa using hwList
    have hBiasEq : hasBias = bElems?.isSome := by
      cases bElems? with
      | none => cases hBias; rfl
      | some n =>
        dsimp only at hBias
        split at hBias; · cases hBias
        cases hBias; rfl
    have hTB : ((attrIntWave6 attrs "transB" 0 != 0) = true → wShape = #[cout, cin]) ∧
               ((attrIntWave6 attrs "transB" 0 != 0) = false → wShape = #[cin, cout]) := by
      constructor
      · intro hT
        simp only [hT, ↓reduceIte] at hCoutRes
        split at hCoutRes; · cases hCoutRes
        rename_i hb1; cases hCoutRes
        have hb1Eq : b1 = cin := by simpa [bne_iff_ne] using hb1
        rw [hwArr, hb1Eq]
      · intro hF
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hCoutRes
        split at hCoutRes; · cases hCoutRes
        rename_i hb0; cases hCoutRes
        have hb0Eq : b0 = cin := by simpa [bne_iff_ne] using hb0
        rw [hwArr, hb0Eq]
    exact ⟨hInProps.1, by simp only [beq_iff_eq] at hCout0; omega, rfl, rfl, by simp [hInProps.2.1],
      hBiasEq, hTB.1, hTB.2, hInProps.2.2⟩
  · cases hOk

private theorem planStaticMatMulWave6_props {xShape wShape : Array Nat} {plan : StaticMatMulPlan}
    (hOk : planStaticMatMulWave6 xShape wShape = .ok plan) :
    plan.cin > 0 ∧ plan.cout > 0 ∧ plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
    plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none ∧
    wShape = #[plan.cin, plan.cout] ∧
    ((xShape = #[1, plan.cin] ∧ plan.outShape = #[1, plan.cout]) ∨
      (∃ h w, h > 0 ∧ w > 0 ∧ xShape = #[1, plan.cin, h, w] ∧ plan.outShape = #[1, plan.cout, h, w])) := by
  unfold planStaticMatMulWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i cin outDims? hIn
  have hInProps : cin > 0 ∧
      ((outDims? = none ∧ xShape = #[1, cin]) ∨
        (∃ h w, outDims? = some (h, w) ∧ h > 0 ∧ w > 0 ∧ xShape = #[1, cin, h, w])) := by
    split at hIn
    · rename_i c hx
      split at hIn; · cases hIn
      rename_i hc0
      cases hIn
      have hArr : xShape = #[1, cin] := by apply Array.ext'; simpa using hx
      exact ⟨by simp only [beq_iff_eq] at hc0; omega, Or.inl ⟨rfl, hArr⟩⟩
    · rename_i c h w hx
      split at hIn; · cases hIn
      rename_i hc0
      cases hIn
      have hArr : xShape = #[1, cin, h, w] := by apply Array.ext'; simpa using hx
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc0
      exact ⟨by omega, Or.inr ⟨h, w, rfl, by omega, by omega, hArr⟩⟩
    · cases hIn
  split at hOk
  · rename_i b0 cout hwList
    split at hOk; · cases hOk
    rename_i hb0
    split at hOk; · cases hOk
    rename_i hCout0
    cases hOk
    dsimp only
    have hb0Eq : b0 = cin := by simpa [bne_iff_ne] using hb0
    have hwArr : wShape = #[cin, cout] := by apply Array.ext'; simpa [hb0Eq] using hwList
    refine ⟨hInProps.1, by simp only [beq_iff_eq] at hCout0; omega, rfl, rfl, hwArr, ?_⟩
    rcases hInProps.2 with ⟨hNone, hx⟩ | ⟨h, w, hSome, hh, hw, hx⟩
    · subst hNone; exact Or.inl ⟨hx, rfl⟩
    · subst hSome; exact Or.inr ⟨h, w, hh, hw, hx, rfl⟩
  · cases hOk

private theorem planDynamicMatMulWave6_props {aShape bShape : Array Nat} {plan : DynamicMatMulPlan}
    (hOk : planDynamicMatMulWave6 aShape bShape = .ok plan) :
    plan.coreOp = .matmul false false f16PosOne ∧
    ((∃ ha ma ka nb, ha > 0 ∧ ma > 0 ∧ ka > 0 ∧ nb > 0 ∧
      aShape = #[ha, ma, ka] ∧ bShape = #[ha, ka, nb] ∧ plan.outShape = #[ha, ma, nb]) ∨
     (∃ ca ha wa wb, ca > 0 ∧ ha > 0 ∧ wa > 0 ∧ wb > 0 ∧ (ha > 1 ∨ wa > 1) ∧
      aShape = #[1, ca, ha, wa] ∧ bShape = #[1, ca, wa, wb] ∧ plan.outShape = #[1, ca, ha, wb]) ∨
     (∃ ca wa cb wb, ca > 0 ∧ wa > 0 ∧ cb > 0 ∧ wb > 0 ∧
      aShape = #[1, ca, 1, wa] ∧ bShape = #[1, cb, 1, wb] ∧ plan.outShape = #[1, ca, 1, wb])) := by
  unfold planDynamicMatMulWave6 at hOk
  split at hOk
  · rename_i ha ma ka hb kb nb haL hbL
    split at hOk; · cases hOk
    rename_i hPos
    split at hOk; · cases hOk
    rename_i hHEq
    split at hOk; · cases hOk
    rename_i hKEq
    cases hOk
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
    have hHb : ha = hb := by simpa [bne_iff_ne] using hHEq
    have hKb : ka = kb := by simpa [bne_iff_ne] using hKEq
    subst hHb; subst hKb
    have haA : aShape = #[ha, ma, ka] := by apply Array.ext'; simpa using haL
    have hbA : bShape = #[ha, ka, nb] := by apply Array.ext'; simpa using hbL
    exact ⟨rfl, Or.inl ⟨ha, ma, ka, nb, by omega, by omega, by omega, by omega, haA, hbA, rfl⟩⟩
  · rename_i ca ha wa cb hb wb haL hbL
    split at hOk; · cases hOk
    rename_i hPos
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
    split at hOk
    · rename_i hBatched
      split at hOk; · cases hOk
      rename_i hCEq
      split at hOk; · cases hOk
      rename_i hKEq
      cases hOk
      have hCb : ca = cb := by simpa [bne_iff_ne] using hCEq
      have hHb : wa = hb := by simpa [bne_iff_ne] using hKEq
      subst hCb; subst hHb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hBatched
      have haA : aShape = #[1, ca, ha, wa] := by apply Array.ext'; simpa using haL
      have hbA : bShape = #[1, ca, wa, wb] := by apply Array.ext'; simpa using hbL
      exact ⟨rfl, Or.inr (Or.inl ⟨ca, ha, wa, wb, by omega, by omega, by omega, by omega, hBatched, haA, hbA, rfl⟩)⟩
    · rename_i hNotBatched
      cases hOk
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotBatched
      have hHa1 : ha = 1 := by omega
      have hHb1 : hb = 1 := by omega
      subst hHa1; subst hHb1
      have haA : aShape = #[1, ca, 1, wa] := by apply Array.ext'; simpa using haL
      have hbA : bShape = #[1, cb, 1, wb] := by apply Array.ext'; simpa using hbL
      exact ⟨rfl, Or.inr (Or.inr ⟨ca, wa, cb, wb, by omega, by omega, by omega, by omega, haA, hbA, rfl⟩)⟩
  · cases hOk

/-- Frozen Spec 3: Linear Algebra (`Gemm`, `MatMul`). -/
theorem wave6_linear_sound : Vane.Spec.S_wave6_linear_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xShape wShape bElems? plan hOk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := planGemmWave6_props hOk
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_⟩
    · intro target x w y xTy wTy env hNoB
      dsimp only [buildGemmCoreWave6Steps]
      intro hEv hxSh hwSh hEnv0 hEnv1
      unfold evalWave6GemmCoreFp16 at hEv
      split at hEv; · cases hEv
      split at hEv
      · rename_i y' hConv; cases hEv
        rw [h4, hNoB]
        exact evalCore_wave6Step_2 hxSh hwSh hEnv0 hEnv1 hConv (evalCoreConvVal_shape hConv)
      · cases hEv
    · intro target x w b y xTy wTy bTy env hHasB
      dsimp only [buildGemmCoreWave6Steps]
      intro hEv hxSh hwSh hbSh hEnv0 hEnv1 hEnv2
      unfold evalWave6GemmCoreFp16 at hEv
      split at hEv; · cases hEv
      split at hEv
      · rename_i y' hConv; cases hEv
        rw [h4, hHasB]
        exact evalCore_wave6Step_3 hxSh hwSh hbSh hEnv0 hEnv1 hEnv2 hConv (evalCoreConvVal_shape hConv)
      · cases hEv
  · intro xShape wShape plan hOk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := planStaticMatMulWave6_props hOk
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    intro target x w y xTy wTy env
    dsimp only [buildStaticMatMulCoreWave6Steps]
    intro hEv hxSh hwSh hEnv0 hEnv1
    unfold evalWave6StaticMatMulCoreFp16 at hEv
    split at hEv
    · rename_i y' hConv; cases hEv
      rw [h4]
      exact evalCore_wave6Step_2 hxSh hwSh hEnv0 hEnv1 hConv (evalCoreConvVal_shape hConv)
    · cases hEv
  · intro aShape bShape plan hOk
    obtain ⟨hCore, hSh⟩ := planDynamicMatMulWave6_props hOk
    refine ⟨hCore, hSh, ?_⟩
    intro target a b y aTy bTy env
    dsimp only [buildDynamicMatMulWave6Steps]
    intro hEv haSh hbSh hEnv0 hEnv1
    unfold evalWave6DynamicMatMulFp16 at hEv
    split at hEv
    · rename_i y' hMM; cases hEv
      rw [hCore]
      exact evalCore_wave6Step_2 haSh hbSh hEnv0 hEnv1 hMM (evalCoreMatmulVal_shape hMM)
    · cases hEv
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 5. Frozen Spec 4: `BatchNormalization`
-- ============================================================================

private theorem planBatchNormWave6_props {attrs : Array OnnxAttribute} {xShape : Array Nat}
    {nInps : Nat} {plan : BatchNormPlan}
    (hOk : planBatchNormWave6 attrs xShape nInps = .ok plan) :
    nInps ≥ 5 ∧ plan.channels > 0 ∧ plan.highOp = .batchNorm plan.eps ∧ plan.outShape = xShape ∧
    (plan.is3D = true → xShape.size = 3 ∧ plan.x4Shape = #[1, plan.channels, 1, xShape.getD 2 0]) := by
  unfold planBatchNormWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i hN
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i is3D channels x4Shape hSh
  split at hOk; · cases hOk
  cases hOk
  have hShProps : channels > 0 ∧
      (is3D = true → xShape.size = 3 ∧ x4Shape = #[1, channels, 1, xShape.getD 2 0]) := by
    split at hSh
    · split at hSh; · cases hSh
      rename_i hPos
      cases hSh
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
      exact ⟨by omega, fun h3 => by cases h3⟩
    · rename_i n c l hx
      split at hSh; · cases hSh
      split at hSh; · cases hSh
      rename_i hPos
      cases hSh
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
      have hSz : xShape.size = 3 := by rw [← Array.length_toList, hx]; rfl
      have hGet2 : xShape.getD 2 0 = l := by
        have h2Lt : 2 < xShape.size := by omega
        simp [Array.getD, h2Lt, ← Array.getElem_toList, hx]
      exact ⟨by omega, fun _ => ⟨hSz, by rw [hGet2]⟩⟩
    · split at hSh; · cases hSh
      rename_i hc0
      cases hSh
      simp only [beq_iff_eq] at hc0
      exact ⟨by omega, fun h3 => by cases h3⟩
    · cases hSh
  exact ⟨by omega, hShProps.1, rfl, rfl, hShProps.2⟩

/-- Frozen Spec 4: `BatchNormalization`. -/
theorem wave6_batchNorm_sound : Vane.Spec.S_wave6_batchNorm_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xShape nInps plan hOk
    exact planBatchNormWave6_props hOk
  · intro c h w eps scale bVec mean variance factor biasF64
    dsimp only
    intro hBN
    have hMap : (#[0, 1, 2, 3, 4] : Array ValueId).map (lookupAlias #[]) = #[0, 1, 2, 3, 4] := by
      simp [lookupAlias_empty]
    have hStep :
        decomposeNode #[(0, "x", { shape := #[1, c, h, w], dtype := .fp16 })] true
          { outNodes := #[
              { name := "s", op := .const (.f32 scale),    inputs := #[], outputs := #[(1, { shape := #[c], dtype := .f32 })] },
              { name := "b", op := .const (.f32 bVec),     inputs := #[], outputs := #[(2, { shape := #[c], dtype := .f32 })] },
              { name := "m", op := .const (.f32 mean),     inputs := #[], outputs := #[(3, { shape := #[c], dtype := .f32 })] },
              { name := "v", op := .const (.f32 variance), inputs := #[], outputs := #[(4, { shape := #[c], dtype := .f32 })] }],
            aliases := #[], nextId := 6, elidedCount := 0 }
          { name := "bn", op := .batchNorm eps, inputs := #[0, 1, 2, 3, 4],
            outputs := #[(5, { shape := #[1, c, h, w], dtype := .fp16 })] } =
        (do
          let (factor', bias') ← computeBNAffineF64 scale bVec mean variance eps c "node 'bn'"
          pure {
            outNodes := #[
              { name := "s", op := .const (.f32 scale),    inputs := #[], outputs := #[(1, { shape := #[c], dtype := .f32 })] },
              { name := "b", op := .const (.f32 bVec),     inputs := #[], outputs := #[(2, { shape := #[c], dtype := .f32 })] },
              { name := "m", op := .const (.f32 mean),     inputs := #[], outputs := #[(3, { shape := #[c], dtype := .f32 })] },
              { name := "v", op := .const (.f32 variance), inputs := #[], outputs := #[(4, { shape := #[c], dtype := .f32 })] }]
              |>.push { name := "bn_w", op := .const (.f32 (buildDiagWeights c factor')), inputs := #[],
                        outputs := #[(6, { shape := #[c, c, 1, 1], dtype := .f32 })] }
              |>.push { name := "bn_b", op := .const (.f32 bias'), inputs := #[],
                        outputs := #[(7, { shape := #[c], dtype := .f32 })] }
              |>.push { name := "bn", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
                        inputs := #[0, 6, 7], outputs := #[(5, { shape := #[1, c, h, w], dtype := .fp16 })] }
            aliases := #[], nextId := 8, elidedCount := 0
          }) := by
      rw [decomposeNode.eq_def]
      dsimp only
      rw [hMap]
      rfl
    rw [hStep, hBN]
    rfl
  · decide
  · decide
  · intro eps hEps
    unfold planBatchNormWave6 attrIntWave6 attrFloatWave2 attrWave2?
    simp [hEps, Except.isOk, Except.toBool]
  · decide
  · decide

-- ============================================================================
-- 6. Frozen Spec 5: `LayerNormalization`, `RMSNormalization`, `SimplifiedLayerNormalization`
-- ============================================================================

private theorem planLayerNormWave6_props {attrs : Array OnnxAttribute} {xShape : Array Nat}
    {nInps : Nat} {hasBias : Bool} {plan : LayerNormPlan}
    (hOk : planLayerNormWave6 attrs xShape nInps hasBias = .ok plan) :
    nInps ≥ 2 ∧
    resolveLayerNormConfig xShape plan.axis "LayerNormalization" =
      .ok (plan.redAxes, plan.redShape, plan.normAxis, plan.normDim) ∧
    plan.highOp = .layerNorm plan.axis plan.eps true hasBias ∧
    plan.outShape = xShape := by
  unfold planLayerNormWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i hN
  split at hOk; · cases hOk
  rename_i redAxes redShape normAxis normDim hCfg
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hOk
  exact ⟨by omega, hCfg, rfl, rfl⟩

private theorem planRmsNormWave6_props {isSimp : Bool} {attrs : Array OnnxAttribute}
    {xShape scShape : Array Nat} {outs : Array Bool} {plan : RmsNormPlan}
    (hOk : planRmsNormWave6 isSimp attrs xShape scShape outs = .ok plan) :
    plan.isSimplified = isSimp ∧
    resolveRmsNormAxis xShape.size plan.axis
      (if isSimp then "SimplifiedLayerNormalization" else "RMSNormalization") = .ok plan.axNat ∧
    isValidRmsNormScaleShape scShape plan.axNat plan.normDim xShape.size = true ∧
    plan.redShape = xShape.set! plan.axNat 1 ∧
    plan.highOp = .rmsNorm plan.axis plan.eps true ∧
    (isSimp = false → plan.hasInvStdOut = false) := by
  unfold planRmsNormWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  rename_i axNat hAx
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hScOk
  split at hOk; · cases hOk
  rename_i hasInv hInv
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  cases hOk
  refine ⟨rfl, hAx, by simpa using hScOk, rfl, rfl, ?_⟩
  intro hF
  subst hF
  simp only [Bool.not_false, ↓reduceIte] at hInv
  split at hInv; · cases hInv
  cases hInv; rfl

/-- Frozen Spec 5: `LayerNormalization`, `RMSNormalization`, `SimplifiedLayerNormalization`. -/
theorem wave6_layerRmsNorm_sound : Vane.Spec.S_wave6_layerRmsNorm_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xShape nInps hasBias plan hOk
    exact planLayerNormWave6_props hOk
  · intro isSimp attrs xShape scShape outs plan hOk
    exact planRmsNormWave6_props hOk
  · intro c h w eps epsBits
    dsimp only
    intro hEps hEpsBits
    have hMap : (#[0, 1] : Array ValueId).map (lookupAlias #[]) = #[0, 1] := by
      simp [lookupAlias_empty]
    have hSc : isValidRmsNormScaleShape #[1, 1, 1, w] 3 w 4 = true := by
      unfold isValidRmsNormScaleShape isValidLayerNormParamShape
      simp
    have hStep1 :
        decomposeNode #[(0, "x", { shape := #[1, c, h, w], dtype := .fp16 }), (1, "g", { shape := #[1, 1, 1, w], dtype := .fp16 })] true
          { outNodes := #[], aliases := #[], nextId := 3, elidedCount := 0 }
          { name := "rn", op := .rmsNorm (-1) eps true, inputs := #[0, 1],
            outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] } =
        (do
          let epsBits' ← validateFiniteFp16ScalarIR eps "node 'rn'"
          let outNodes1 : Array (IRNode CoreOp) := #[
            { name := "rn_invrms", op := .reduce .rsqrtMeanSquare #[3] true epsBits', inputs := #[0],
              outputs := #[(3, { shape := #[1, c, h, 1], dtype := .fp16 })] }]
          pure {
            outNodes := outNodes1
              |>.push { name := "rn_norm", op := .elemBinary .mul, inputs := #[0, 3],
                        outputs := #[(4, { shape := #[1, c, h, w], dtype := .fp16 })] }
              |>.push { name := "rn",      op := .elemBinary .mul, inputs := #[4, 1],
                        outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] }
            aliases := #[], nextId := 5, elidedCount := 0
          }) := by
      rw [decomposeNode.eq_def]
      dsimp only
      rw [hMap, hEps]
      change (do
        let epsBits' ← validateFiniteFp16ScalarIR eps "node 'rn'"
        if (!isValidRmsNormScaleShape #[1, 1, 1, w] 3 w 4) = true then _ else _) = _
      rw [hSc]
      rfl
    rw [hStep1, hEpsBits]
    rfl
  · intro c h w eps epsBits
    dsimp only
    intro hEps hEpsBits
    have hMap : (#[0, 1] : Array ValueId).map (lookupAlias #[]) = #[0, 1] := by
      simp [lookupAlias_empty]
    have hSc : isValidLayerNormParamShape #[1, 1, 1, w] 3 w 4 = true := by
      unfold isValidLayerNormParamShape; simp
    let pre6 : Array (IRNode CoreOp) := #[
      { name := "ln_mean",   op := .reduce .mean #[3] true 0,       inputs := #[0],    outputs := #[(3, { shape := #[1, c, h, 1], dtype := .fp16 })] },
      { name := "ln_diff",   op := .elemBinary .sub,                inputs := #[0, 3], outputs := #[(4, { shape := #[1, c, h, w], dtype := .fp16 })] },
      { name := "ln_sq",     op := .elemBinary .mul,                inputs := #[4, 4], outputs := #[(5, { shape := #[1, c, h, w], dtype := .fp16 })] },
      { name := "ln_var",    op := .reduce .mean #[3] true 0,       inputs := #[5],    outputs := #[(6, { shape := #[1, c, h, 1], dtype := .fp16 })] },
      { name := "ln_vareps", op := .elemUnary (.scalarAdd epsBits), inputs := #[6],    outputs := #[(7, { shape := #[1, c, h, 1], dtype := .fp16 })] },
      { name := "ln_invstd", op := .lut (.lut (.rsqrt 0.0)),        inputs := #[7],    outputs := #[(8, { shape := #[1, c, h, 1], dtype := .fp16 })] }
    ]
    have hTail : decomposeLayerNormTail
        #[(0, "x", { shape := #[1, c, h, w], dtype := .fp16 }), (1, "g", { shape := #[1, 1, 1, w], dtype := .fp16 })]
        true "ln" "node 'ln'" { shape := #[1, c, h, w], dtype := .fp16 } 3 3 w true false #[0, 1]
        (2, { shape := #[1, c, h, w], dtype := .fp16 }) 4 8 pre6 9 =
        .ok (pre6
          |>.push { name := "ln_norm", op := .elemBinary .mul, inputs := #[4, 8], outputs := #[(9, { shape := #[1, c, h, w], dtype := .fp16 })] }
          |>.push { name := "ln",      op := .elemBinary .mul, inputs := #[9, 1], outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] }, 10) := by
      rw [decomposeLayerNormTail.eq_def]
      change (if (!isValidLayerNormParamShape #[1, 1, 1, w] 3 w 4) = true then _ else _) = _
      rw [hSc]
      rfl
    have hStep :
        decomposeNode #[(0, "x", { shape := #[1, c, h, w], dtype := .fp16 }), (1, "g", { shape := #[1, 1, 1, w], dtype := .fp16 })] true
          { outNodes := #[], aliases := #[], nextId := 3, elidedCount := 0 }
          { name := "ln", op := .layerNorm (-1) eps true false, inputs := #[0, 1],
            outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] } =
        (do
          let epsBits' ← validateFiniteFp16ScalarIR eps "node 'ln'"
          let pre6' : Array (IRNode CoreOp) := #[
            { name := "ln_mean",   op := .reduce .mean #[3] true 0,        inputs := #[0],    outputs := #[(3, { shape := #[1, c, h, 1], dtype := .fp16 })] },
            { name := "ln_diff",   op := .elemBinary .sub,                 inputs := #[0, 3], outputs := #[(4, { shape := #[1, c, h, w], dtype := .fp16 })] },
            { name := "ln_sq",     op := .elemBinary .mul,                 inputs := #[4, 4], outputs := #[(5, { shape := #[1, c, h, w], dtype := .fp16 })] },
            { name := "ln_var",    op := .reduce .mean #[3] true 0,        inputs := #[5],    outputs := #[(6, { shape := #[1, c, h, 1], dtype := .fp16 })] },
            { name := "ln_vareps", op := .elemUnary (.scalarAdd epsBits'), inputs := #[6],    outputs := #[(7, { shape := #[1, c, h, 1], dtype := .fp16 })] },
            { name := "ln_invstd", op := .lut (.lut (.rsqrt 0.0)),         inputs := #[7],    outputs := #[(8, { shape := #[1, c, h, 1], dtype := .fp16 })] }
          ]
          let (outNodes', nextId') ← decomposeLayerNormTail
            #[(0, "x", { shape := #[1, c, h, w], dtype := .fp16 }), (1, "g", { shape := #[1, 1, 1, w], dtype := .fp16 })]
            true "ln" "node 'ln'" { shape := #[1, c, h, w], dtype := .fp16 } 3 3 w true false #[0, 1]
            (2, { shape := #[1, c, h, w], dtype := .fp16 }) 4 8 pre6' 9
          pure { outNodes := outNodes', aliases := #[], nextId := nextId', elidedCount := 0 }) := by
      rw [decomposeNode.eq_def]
      dsimp only
      rw [hMap, hEps]
      rfl
    rw [hStep, hEpsBits]
    change (do let (outNodes', nextId') ← decomposeLayerNormTail _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre6 _; pure _) = _
    rw [hTail]
    rfl
  · decide
  · intro eps hEps
    unfold planLayerNormWave6 attrIntWave6 attrFloatWave2 attrWave2? resolveLayerNormConfig
    simp [hEps, Except.isOk, Except.toBool, pure, Except.pure]
  · decide
  · decide
  · unfold planRmsNormWave6 resolveRmsNormAxis isValidRmsNormScaleShape isValidLayerNormParamShape attrIntWave6 attrWave2?
    simp [Except.isOk, Except.toBool, pure, Except.pure]
  · unfold planRmsNormWave6 resolveRmsNormAxis isValidRmsNormScaleShape isValidLayerNormParamShape attrIntWave6 attrWave2?
    simp [Except.isOk, Except.toBool, pure, Except.pure]
  · unfold planRmsNormWave6 resolveRmsNormAxis isValidRmsNormScaleShape isValidLayerNormParamShape attrIntWave6 attrWave2?
    simp [Except.isOk, Except.toBool, pure, Except.pure]

-- ============================================================================
-- 7. Frozen Spec 6: `InstanceNormalization` & `GroupNormalization`
-- ============================================================================

private theorem alignToLogical_4d_self {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    alignToLogical? [1, c, h, w] [1, c, h, w] = some { c := c, h := h, w := w } := by
  unfold alignToLogical?
  have hall : ([1, c, h, w].all (· > 0)) = true := by simp [hc, hh, hw]
  simp [hall, hc, hh, hw]

private theorem alignToLogical_4d_red {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    alignToLogical? [1, c, 1, 1] [1, c, h, w] = some { c := c, h := 1, w := 1 } := by
  unfold alignToLogical?
  have hall : ([1, c, 1, 1].all (· > 0)) = true := by simp [hc]
  simp [hall, hc, hh, Nat.ne_of_gt hw]

private theorem bcastDims_4d_red (c h w : Nat) (hh : 0 < h) (hw : 0 < w) :
    bcastDims { c := c, h := h, w := w } { c := c, h := 1, w := 1 } = { c := c, h := h, w := w } := by
  unfold bcastDims
  simp [Nat.max_eq_left hh, Nat.max_eq_left hw]

private theorem bcastIdx_one (i : Nat) : Machine.bcastIdx 1 i = 0 := by
  unfold Machine.bcastIdx; rfl

private theorem bcastIdx_self_val {n : Nat} (i : Fin n) : Machine.bcastIdx n i.val = i.val := by
  unfold Machine.bcastIdx
  split
  · rename_i h1
    have hn : n = 1 := by simpa using h1
    have hi := i.isLt
    omega
  · rfl

private theorem evalCoreBinary_pe_bcast4d_red {bop : ElemBinaryOp} {peBin : PeBinOp}
    {c h w : Nat} {a b : TensorVal UInt16} {outTy : TensorType}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (hdt : outTy.dtype = .fp16)
    (hOutSh : outTy.shape.toList = [1, c, h, w])
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOut : logicalToDims? outTy.shape.toList = some { c := c, h := h, w := w })
    (hRed : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 })
    (ha : a.shape = [1, c, h, w]) (hb : b.shape = [1, c, 1, 1]) :
    coreFp16Sem.evalOp (.elemBinary bop) [a, b] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList { c := c, h := h, w := w } hOut
        (fun ch r col =>
          peF16Binary (peBinOpToMachine peBin)
            (tensorValToTensorLogical { c := c, h := h, w := w } a (ha.trans hOutSh.symm ▸ hOut) ch r col)
            (tensorValToTensorLogical { c := c, h := 1, w := 1 } b (hb ▸ hRed) ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩))] := by
  have hdtF := dtype_bne_fp16_false hdt
  have hLen : (max a.shape.length b.shape.length != outTy.shape.toList.length) = false := by
    rw [ha, hb, hOutSh]; rfl
  have hAlA : alignToLogical? a.shape outTy.shape.toList = some { c := c, h := h, w := w } := by
    rw [ha, hOutSh]; exact alignToLogical_4d_self hc hh hw
  have hAlB : alignToLogical? b.shape outTy.shape.toList = some { c := c, h := 1, w := 1 } := by
    rw [hb, hOutSh]; exact alignToLogical_4d_red hc hh hw
  have hProdA : shapeProd a.shape = c * (h * w) := by rw [ha]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hProdB : shapeProd b.shape = c * (1 * 1) := by rw [hb]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hCond : shapeProd a.shape = c * (h * w) ∧ shapeProd b.shape = c * (1 * 1) ∧
      ({ c := c, h := h, w := w } : TensorDims) = bcastDims { c := c, h := h, w := w } { c := c, h := 1, w := 1 } :=
    ⟨hProdA, hProdB, (bcastDims_4d_red c h w hh hw).symm⟩
  have hBvA : BcastValid { c := c, h := h, w := w } { c := c, h := h, w := w } :=
    ⟨hc, hh, hw, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  have hBvB : BcastValid { c := c, h := 1, w := 1 } { c := c, h := h, w := w } :=
    ⟨hc, Nat.zero_lt_one, Nat.zero_lt_one, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte, hLen]
  split
  · rename_i hN; rw [hOut] at hN; cases hN
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAlA, hAlB]
    rw [dite_eq_left hCond, dite_eq_left ⟨hBvA, hBvB⟩]
    simp only [hPe]
    congr 3
    funext ch r col
    unfold Tensor.bget tensorValToTensorAligned tensorValToTensorLogical
    congr 1
    · congr 1
      apply Fin.ext; dsimp only [flatIdx4D]; rw [bcastIdx_self_val ch, bcastIdx_self_val r, bcastIdx_self_val col]
    · congr 1
      apply Fin.ext; dsimp only [flatIdx4D]; rw [bcastIdx_self_val ch, bcastIdx_one r.val, bcastIdx_one col.val]

private theorem evalCoreBinary_pe_same4d {bop : ElemBinaryOp} {peBin : PeBinOp}
    {c h w : Nat} {a b : TensorVal UInt16} {outTy : TensorType}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (hdt : outTy.dtype = .fp16)
    (hOutSh : outTy.shape.toList = [1, c, h, w])
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOut : logicalToDims? outTy.shape.toList = some { c := c, h := h, w := w })
    (ha : a.shape = [1, c, h, w]) (hb : b.shape = [1, c, h, w]) :
    coreFp16Sem.evalOp (.elemBinary bop) [a, b] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList { c := c, h := h, w := w } hOut
        (fun ch r col =>
          peF16Binary (peBinOpToMachine peBin)
            (tensorValToTensorLogical { c := c, h := h, w := w } a (ha.trans hOutSh.symm ▸ hOut) ch r col)
            (tensorValToTensorLogical { c := c, h := h, w := w } b (hb.trans hOutSh.symm ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  have hLen : (max a.shape.length b.shape.length != outTy.shape.toList.length) = false := by
    rw [ha, hb, hOutSh]; rfl
  have hAlA : alignToLogical? a.shape outTy.shape.toList = some { c := c, h := h, w := w } := by
    rw [ha, hOutSh]; exact alignToLogical_4d_self hc hh hw
  have hAlB : alignToLogical? b.shape outTy.shape.toList = some { c := c, h := h, w := w } := by
    rw [hb, hOutSh]; exact alignToLogical_4d_self hc hh hw
  have hProdA : shapeProd a.shape = c * (h * w) := by rw [ha]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hProdB : shapeProd b.shape = c * (h * w) := by rw [hb]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hCond : shapeProd a.shape = c * (h * w) ∧ shapeProd b.shape = c * (h * w) ∧
      ({ c := c, h := h, w := w } : TensorDims) = bcastDims { c := c, h := h, w := w } { c := c, h := h, w := w } :=
    ⟨hProdA, hProdB, by simp [bcastDims]⟩
  have hBv : BcastValid { c := c, h := h, w := w } { c := c, h := h, w := w } :=
    ⟨hc, hh, hw, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte, hLen]
  split
  · rename_i hN; rw [hOut] at hN; cases hN
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAlA, hAlB]
    rw [dite_eq_left hCond, dite_eq_left ⟨hBv, hBv⟩]
    simp only [hPe]
    congr 3
    funext ch r col
    unfold Tensor.bget tensorValToTensorAligned tensorValToTensorLogical
    congr 1
    · congr 1; apply Fin.ext; dsimp only [flatIdx4D]; rw [bcastIdx_self_val ch, bcastIdx_self_val r, bcastIdx_self_val col]
    · congr 1; apply Fin.ext; dsimp only [flatIdx4D]; rw [bcastIdx_self_val ch, bcastIdx_self_val r, bcastIdx_self_val col]

private theorem mkWave6SpatialNormGraph_nodes_zero (target : Target) (outTy : TensorType)
    (epsBits : UInt16) (c h w : Nat)
    (hOutTy : outTy = { shape := #[1, c, h, w], dtype := .fp16 })
    (hEps0 : ((epsBits &&& 0x7fff) == 0) = true) :
    let redTy : TensorType := { shape := #[1, c, 1, 1], dtype := .fp16 }
    (mkWave6SpatialNormGraph target outTy epsBits).nodes.toList =
      [{ name := "op_mean", op := .reduce .mean #[2, 3] true 0, inputs := #[0], outputs := #[(1, redTy)] },
       { name := "op_diff", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(2, outTy)] },
       { name := "op_sq", op := .elemBinary .mul, inputs := #[2, 2], outputs := #[(3, outTy)] },
       { name := "op_var", op := .reduce .mean #[2, 3] true 0, inputs := #[3], outputs := #[(4, redTy)] },
       { name := "op_invstd", op := .lut (.lut (.rsqrt 0.0)), inputs := #[4], outputs := #[(5, redTy)] },
       { name := "op_norm", op := .elemBinary .mul, inputs := #[2, 5], outputs := #[(6, outTy)] }] ∧
    (mkWave6SpatialNormGraph target outTy epsBits).outputs = #[6] := by
  subst hOutTy
  have hTmpl : spatialNormCoreTemplates epsBits =
      #[({ suffix := "mean",   op := .reduce .mean #[2, 3] true 0,  inputRefs := #[0] }, true),
        ({ suffix := "diff",   op := .elemBinary .sub,              inputRefs := #[0, 1] }, false),
        ({ suffix := "sq",     op := .elemBinary .mul,              inputRefs := #[2, 2] }, false),
        ({ suffix := "var",    op := .reduce .mean #[2, 3] true 0,  inputRefs := #[3] }, true),
        ({ suffix := "invstd", op := .lut (.lut (.rsqrt 0.0)),      inputRefs := #[4] }, true),
        ({ suffix := "norm",   op := .elemBinary .mul,              inputRefs := #[2, 5] }, false)] := by
    unfold spatialNormCoreTemplates; simp [hEps0]
  have hGet1 : (#[1, c, h, w] : Array Nat).getD 1 1 = c := rfl
  have hGet2 : (#[1, c, h, w] : Array Nat).getD 2 1 = h := rfl
  have hGet3 : (#[1, c, h, w] : Array Nat).getD 3 1 = w := rfl
  have hSteps : buildSpatialNormCoreWave6Steps 0 c h w epsBits "" 1 =
      (6,
      #[{ suffix := "mean",   op := .core (.reduce .mean #[2, 3] true 0), inputs := #[0],    outputs := #[(1, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "diff",   op := .core (.elemBinary .sub),             inputs := #[0, 1], outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] },
        { suffix := "sq",     op := .core (.elemBinary .mul),             inputs := #[2, 2], outputs := #[(3, { shape := #[1, c, h, w], dtype := .fp16 })] },
        { suffix := "var",    op := .core (.reduce .mean #[2, 3] true 0), inputs := #[3],    outputs := #[(4, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "invstd", op := .core (.lut (.lut (.rsqrt 0.0))),     inputs := #[4],    outputs := #[(5, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "norm",   op := .core (.elemBinary .mul),             inputs := #[2, 5], outputs := #[(6, { shape := #[1, c, h, w], dtype := .fp16 })] }],
      7) := by
    unfold buildSpatialNormCoreWave6Steps
    simp only [hTmpl]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    apply Array.ext
    · simp [hTmpl]
    · intro i _ h2
      simp only [Array.getElem_ofFn]
      match i, h2 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [joinWave6Tag]
  dsimp only
  unfold mkWave6SpatialNormGraph
  simp only [hGet1, hGet2, hGet3]
  rw [hSteps]
  exact ⟨rfl, rfl⟩

private theorem mkWave6SpatialNormGraph_nodes_nonzero (target : Target) (outTy : TensorType)
    (epsBits : UInt16) (c h w : Nat)
    (hOutTy : outTy = { shape := #[1, c, h, w], dtype := .fp16 })
    (hEps0 : ((epsBits &&& 0x7fff) == 0) = false) :
    let redTy : TensorType := { shape := #[1, c, 1, 1], dtype := .fp16 }
    (mkWave6SpatialNormGraph target outTy epsBits).nodes.toList =
      [{ name := "op_mean", op := .reduce .mean #[2, 3] true 0, inputs := #[0], outputs := #[(1, redTy)] },
       { name := "op_diff", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(2, outTy)] },
       { name := "op_sq", op := .elemBinary .mul, inputs := #[2, 2], outputs := #[(3, outTy)] },
       { name := "op_var", op := .reduce .mean #[2, 3] true 0, inputs := #[3], outputs := #[(4, redTy)] },
       { name := "op_vareps", op := .elemUnary (.scalarAdd epsBits), inputs := #[4], outputs := #[(5, redTy)] },
       { name := "op_invstd", op := .lut (.lut (.rsqrt 0.0)), inputs := #[5], outputs := #[(6, redTy)] },
       { name := "op_norm", op := .elemBinary .mul, inputs := #[2, 6], outputs := #[(7, outTy)] }] ∧
    (mkWave6SpatialNormGraph target outTy epsBits).outputs = #[7] := by
  subst hOutTy
  have hTmpl : spatialNormCoreTemplates epsBits =
      #[({ suffix := "mean",   op := .reduce .mean #[2, 3] true 0,  inputRefs := #[0] }, true),
        ({ suffix := "diff",   op := .elemBinary .sub,              inputRefs := #[0, 1] }, false),
        ({ suffix := "sq",     op := .elemBinary .mul,              inputRefs := #[2, 2] }, false),
        ({ suffix := "var",    op := .reduce .mean #[2, 3] true 0,  inputRefs := #[3] }, true),
        ({ suffix := "vareps", op := .elemUnary (.scalarAdd epsBits), inputRefs := #[4] }, true),
        ({ suffix := "invstd", op := .lut (.lut (.rsqrt 0.0)),      inputRefs := #[5] }, true),
        ({ suffix := "norm",   op := .elemBinary .mul,              inputRefs := #[2, 6] }, false)] := by
    unfold spatialNormCoreTemplates; simp [hEps0]
  have hGet1 : (#[1, c, h, w] : Array Nat).getD 1 1 = c := rfl
  have hGet2 : (#[1, c, h, w] : Array Nat).getD 2 1 = h := rfl
  have hGet3 : (#[1, c, h, w] : Array Nat).getD 3 1 = w := rfl
  have hSteps : buildSpatialNormCoreWave6Steps 0 c h w epsBits "" 1 =
      (7,
      #[{ suffix := "mean",   op := .core (.reduce .mean #[2, 3] true 0),   inputs := #[0],    outputs := #[(1, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "diff",   op := .core (.elemBinary .sub),               inputs := #[0, 1], outputs := #[(2, { shape := #[1, c, h, w], dtype := .fp16 })] },
        { suffix := "sq",     op := .core (.elemBinary .mul),               inputs := #[2, 2], outputs := #[(3, { shape := #[1, c, h, w], dtype := .fp16 })] },
        { suffix := "var",    op := .core (.reduce .mean #[2, 3] true 0),   inputs := #[3],    outputs := #[(4, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "vareps", op := .core (.elemUnary (.scalarAdd epsBits)), inputs := #[4],   outputs := #[(5, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "invstd", op := .core (.lut (.lut (.rsqrt 0.0))),       inputs := #[5],    outputs := #[(6, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
        { suffix := "norm",   op := .core (.elemBinary .mul),               inputs := #[2, 6], outputs := #[(7, { shape := #[1, c, h, w], dtype := .fp16 })] }],
      8) := by
    unfold buildSpatialNormCoreWave6Steps
    simp only [hTmpl]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    apply Array.ext
    · simp [hTmpl]
    · intro i _ h2
      simp only [Array.getElem_ofFn]
      match i, h2 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [joinWave6Tag]
  dsimp only
  unfold mkWave6SpatialNormGraph
  simp only [hGet1, hGet2, hGet3]
  rw [hSteps]
  exact ⟨rfl, rfl⟩

private theorem evalCoreUnary_scalarAdd_logical {redD : TensorDims} {redTy : TensorType}
    (hdt : redTy.dtype = .fp16) (hRed : logicalToDims? redTy.shape.toList = some redD)
    (epsBits : UInt16) (t : Tensor UInt16 redD) :
    coreFp16Sem.evalOp (.elemUnary (.scalarAdd epsBits))
      [tensorToTensorValLogical redTy.shape.toList redD hRed t] [redTy] =
    some [tensorToTensorValLogical redTy.shape.toList redD hRed
      (fun ch r col => evalDagUnaryOp (.peChain none (some epsBits) none) (t ch r col))] := by
  have hFp16F : (redTy.dtype != .fp16) = false := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
    hFp16F, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hN; rw [hRed] at hN; cases hN
  · rename_i outD' hO'; rw [hRed] at hO'; cases hO'
    have hShV : (tensorToTensorValLogical redTy.shape.toList redD hRed t).shape = redTy.shape.toList := rfl
    rw [dite_eq_left hShV]
    simp only [coreUnaryToDagOp?]
    rw [tensorValToTensorLogical_tensorToTensorValLogical]

private theorem evalCoreLut_rsqrt_logical {redD : TensorDims} {redTy : TensorType} {rsqrtAct : NeActOpDesc}
    (hdt : redTy.dtype = .fp16) (hRed : logicalToDims? redTy.shape.toList = some redD)
    (hRsqrt : extractNeActOp? (.lut (.rsqrt 0.0)) = some rsqrtAct) (t : Tensor UInt16 redD) :
    coreFp16Sem.evalOp (.lut (.lut (.rsqrt 0.0)))
      [tensorToTensorValLogical redTy.shape.toList redD hRed t] [redTy] =
    some [tensorToTensorValLogical redTy.shape.toList redD hRed
      (fun ch r col => rsqrtAct.eval (t ch r col))] := by
  have hFp16F : (redTy.dtype != .fp16) = false := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, hFp16F, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i act' outD' hA' hO'
    rw [hRsqrt] at hA'; cases hA'; rw [hRed] at hO'; cases hO'
    have hShV : (tensorToTensorValLogical redTy.shape.toList redD hRed t).shape = redTy.shape.toList := rfl
    rw [dite_eq_left hShV]
    have hRT := tensorValToTensorLogical_tensorToTensorValLogical redTy.shape.toList redD hRed t
    exact congrArg (fun fn => some [tensorToTensorValLogical redTy.shape.toList redD hRed
      (fun ch r col => rsqrtAct.eval (fn ch r col))]) hRT
  · rename_i hNone; exact absurd hRed (hNone rsqrtAct redD hRsqrt)

private theorem evalWave6SpatialNorm_graph_sound :
    ∀ (target : Target) (epsBits : UInt16) (x y : TensorVal UInt16) (outTy : TensorType)
      (env : Env UInt16),
      evalWave6SpatialNormFp16 x epsBits outTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave6SpatialNormGraph target outTy epsBits) env = some [y] := by
  intro target epsBits x y outTy env hEv hEnv0
  unfold evalWave6SpatialNormFp16 at hEv
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at hEv
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at hEv
    have hdtEq := dtype_eq_fp16_of_not_bne hdt
    split at hEv; · cases hEv
    rename_i outD hOut
    split at hEv
    · rename_i h4
      split at hEv
      · rename_i hxSh
        split at hEv
        · rename_i hBnd
          split at hEv; · cases hEv
          rename_i rsqrtAct hRsqrt
          cases hEv
          obtain ⟨hc, hh, hw⟩ := logicalToDims_pos hOut
          have hOutTyEq : outTy = { shape := #[1, outD.c, outD.h, outD.w], dtype := .fp16 } := by
            cases outTy with
            | mk sh dt =>
              simp only at hdtEq h4
              subst hdtEq
              congr 1
              apply Array.ext'
              simpa using h4
          let redD : TensorDims := { c := outD.c, h := 1, w := 1 }
          let redTy : TensorType := { shape := #[1, outD.c, 1, 1], dtype := .fp16 }
          have hRed : logicalToDims? redTy.shape.toList = some redD :=
            logicalToDims_of_4D (d := redD) ⟨hc, Nat.zero_lt_one, Nat.zero_lt_one⟩
          have hRedList : logicalToDims? [1, outD.c, 1, 1] = some redD := hRed
          have hInOk : inputShapesMatch env (#[(0, "x", outTy)] : Array (ValueId × String × TensorType)).toList = true := by
            simp [inputShapesMatch, hEnv0, hxSh]
          let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
          let rKind := peReduceKindOf .mean (outD.h * outD.w) 0
          let tMean : Tensor UInt16 redD := peReduceEvalTensor outD redD false true rKind tx
          let yMean := tensorToTensorValLogical redTy.shape.toList redD hRed tMean
          let tDiff : Tensor UInt16 outD := fun ch r col =>
            peF16Binary .sub (tx ch r col) (tMean ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
          let yDiff := tensorToTensorValLogical outTy.shape.toList outD hOut tDiff
          let tSq : Tensor UInt16 outD := fun ch r col =>
            peF16Binary .mul (tDiff ch r col) (tDiff ch r col)
          let ySq := tensorToTensorValLogical outTy.shape.toList outD hOut tSq
          let tVar : Tensor UInt16 redD := peReduceEvalTensor outD redD false true rKind tSq
          let yVar := tensorToTensorValLogical redTy.shape.toList redD hRed tVar
          have hFp16F : (DType.fp16 != DType.fp16) = false := dtype_bne_fp16_false rfl
          have hMeanEps : ReduceOp.mean.usesEps = false := by decide
          have hRedStep : ∀ (inp : TensorVal UInt16) (hin : inp.shape = outTy.shape.toList),
              coreFp16Sem.evalOp (.reduce .mean #[2, 3] true 0) [inp] [redTy] =
                some [tensorToTensorValLogical redTy.shape.toList redD hRed
                  (peReduceEvalTensor outD redD false true rKind (tensorValToTensorLogical outD inp (hin ▸ hOut)))] := by
            intro inp hin
            have hin4 : inp.shape = [1, outD.c, outD.h, outD.w] := hin.trans h4
            have hInD : logicalToDims? inp.shape = some outD := hin ▸ hOut
            have hAxes : parseCoreReduceAxesLogical? inp.shape.length #[2, 3] = some (false, true, true) := by
              rw [hin4]; rfl
            have hExp : expectedReduceLogicalShape? inp.shape false true true = some redTy.shape.toList := by
              rw [hin4]; rfl
            simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreReduceVal,
              Bool.not_true, Bool.false_or, redTy, hFp16F, Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
              rw [hInD] at hIn'; cases hIn'
              rw [hRed] at hOut'; cases hOut'
              rw [hAxes] at hAx'; cases hAx'
              have hExpEq : (some redTy.shape.toList == some [1, outD.c, 1, 1]) = true := by simp [redTy]
              simp only [hExp, hExpEq, ↓reduceIte]
              unfold evalCoreReduceTensor?
              dsimp +zetaHave only
              have hRedNe : (redD.c != outD.c || redD.h != 1 || redD.w != 1) = false := by simp [redD]
              simp only [hRedNe, Bool.false_eq_true, ↓reduceIte, Bool.true_or, hMeanEps,
                Bool.not_false, Bool.and_true, hBnd, Nat.one_mul, Option.map_some]
              rfl
            · rename_i hNone
              exact absurd hAxes (hNone outD redD false true true hInD hRed)
          have hS0 : coreFp16Sem.evalOp (.reduce .mean #[2, 3] true 0) [x] [redTy] = some [yMean] :=
            hRedStep x hxSh
          have hS1 : coreFp16Sem.evalOp (.elemBinary .sub) [x, yMean] [outTy] = some [yDiff] := by
            have h := evalCoreBinary_pe_bcast4d_red (bop := .sub) (peBin := .sub) (a := x) (b := yMean)
              rfl hdtEq h4 hc hh hw hOut hRedList (hxSh.trans h4) rfl
            rw [tensorValToTensorLogical_tensorToTensorValLogical] at h
            exact h
          have hS2 : coreFp16Sem.evalOp (.elemBinary .mul) [yDiff, yDiff] [outTy] = some [ySq] := by
            have h := evalCoreBinary_pe_same4d (bop := .mul) (peBin := .mul) (a := yDiff) (b := yDiff)
              rfl hdtEq h4 hc hh hw hOut h4 h4
            rw [tensorValToTensorLogical_tensorToTensorValLogical] at h
            exact h
          have hS3 : coreFp16Sem.evalOp (.reduce .mean #[2, 3] true 0) [ySq] [redTy] = some [yVar] := by
            have h := hRedStep ySq rfl
            rw [tensorValToTensorLogical_tensorToTensorValLogical] at h
            exact h
          apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
          cases hEps0 : ((epsBits &&& 0x7fff) == 0) with
          | true =>
            let tInv : Tensor UInt16 redD := fun ch r col => rsqrtAct.eval (tVar ch r col)
            let yInv := tensorToTensorValLogical redTy.shape.toList redD hRed tInv
            let tNorm : Tensor UInt16 outD := fun ch r col =>
              peF16Binary .mul (tDiff ch r col) (tInv ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            let yNorm := tensorToTensorValLogical outTy.shape.toList outD hOut tNorm
            have hS4 : coreFp16Sem.evalOp (.lut (.lut (.rsqrt 0.0))) [yVar] [redTy] = some [yInv] :=
              evalCoreLut_rsqrt_logical rfl hRed hRsqrt tVar
            have hS5 : coreFp16Sem.evalOp (.elemBinary .mul) [yDiff, yInv] [outTy] = some [yNorm] := by
              have h := evalCoreBinary_pe_bcast4d_red (bop := .mul) (peBin := .mul) (a := yDiff) (b := yInv)
                rfl hdtEq h4 hc hh hw hOut hRedList h4 rfl
              rw [tensorValToTensorLogical_tensorToTensorValLogical,
                  tensorValToTensorLogical_tensorToTensorValLogical] at h
              exact h
            obtain ⟨hNodes6, hOuts6⟩ := mkWave6SpatialNormGraph_nodes_zero target outTy epsBits outD.c outD.h outD.w hOutTyEq hEps0
            have hIns6 : (mkWave6SpatialNormGraph target outTy epsBits).inputs = #[(0, "x", outTy)] := rfl
            simp only [evalGraphOutputs, evalGraph, hIns6, hOuts6, hNodes6, hInOk, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
            simp [evalNodes, lookupAll, Env.set]; rfl
          | false =>
            let tVarEps : Tensor UInt16 redD := fun ch r col =>
              evalDagUnaryOp (.peChain none (some epsBits) none) (tVar ch r col)
            let yVarEps := tensorToTensorValLogical redTy.shape.toList redD hRed tVarEps
            let tInv : Tensor UInt16 redD := fun ch r col => rsqrtAct.eval (tVarEps ch r col)
            let yInv := tensorToTensorValLogical redTy.shape.toList redD hRed tInv
            let tNorm : Tensor UInt16 outD := fun ch r col =>
              peF16Binary .mul (tDiff ch r col) (tInv ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            let yNorm := tensorToTensorValLogical outTy.shape.toList outD hOut tNorm
            have hS4 : coreFp16Sem.evalOp (.elemUnary (.scalarAdd epsBits)) [yVar] [redTy] = some [yVarEps] :=
              evalCoreUnary_scalarAdd_logical rfl hRed epsBits tVar
            have hS5 : coreFp16Sem.evalOp (.lut (.lut (.rsqrt 0.0))) [yVarEps] [redTy] = some [yInv] :=
              evalCoreLut_rsqrt_logical rfl hRed hRsqrt tVarEps
            have hS6 : coreFp16Sem.evalOp (.elemBinary .mul) [yDiff, yInv] [outTy] = some [yNorm] := by
              have h := evalCoreBinary_pe_bcast4d_red (bop := .mul) (peBin := .mul) (a := yDiff) (b := yInv)
                rfl hdtEq h4 hc hh hw hOut hRedList h4 rfl
              rw [tensorValToTensorLogical_tensorToTensorValLogical,
                  tensorValToTensorLogical_tensorToTensorValLogical] at h
              exact h
            obtain ⟨hNodes7, hOuts7⟩ := mkWave6SpatialNormGraph_nodes_nonzero target outTy epsBits outD.c outD.h outD.w hOutTyEq hEps0
            have hIns7 : (mkWave6SpatialNormGraph target outTy epsBits).inputs = #[(0, "x", outTy)] := rfl
            simp only [evalGraphOutputs, evalGraph, hIns7, hOuts7, hNodes7, hInOk, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hS0 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hS1 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS3 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS6 rfl]
            simp [evalNodes, lookupAll, Env.set]; rfl
        · cases hEv
      · cases hEv
    · cases hEv

private theorem planInstanceNormWave6_props {attrs : Array OnnxAttribute}
    {xShape scShape bShape : Array Nat} {plan : InstanceNormPlan}
    (hOk : planInstanceNormWave6 attrs xShape scShape bShape = .ok plan) :
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧
    isValidChannelParamShapeWave6 scShape plan.c = true ∧
    isValidChannelParamShapeWave6 bShape plan.c = true ∧
    plan.outShape = #[1, plan.c, plan.h, plan.w] := by
  unfold planInstanceNormWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk
  · rename_i c h w _
    split at hOk; · cases hOk
    rename_i hPos
    split at hOk; · cases hOk
    rename_i hSc
    split at hOk; · cases hOk
    rename_i hB
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases hOk
    dsimp only
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hPos
    exact ⟨by omega, by omega, by omega, by simpa using hSc, by simpa using hB, rfl⟩
  · cases hOk

private theorem planGroupNormWave6_props {attrs : Array OnnxAttribute}
    {xShape scShape bShape : Array Nat} {allowViewOps : Bool} {plan : GroupNormPlan}
    (hOk : planGroupNormWave6 attrs xShape scShape bShape allowViewOps = .ok plan) :
    plan.numGroups ≥ 1 ∧ plan.c % plan.numGroups = 0 ∧
    plan.cpg = plan.c / plan.numGroups ∧ plan.gh = plan.cpg * plan.h ∧
    shapeProd [1, plan.numGroups, plan.gh, plan.w] = shapeProd [1, plan.c, plan.h, plan.w] ∧
    (plan.degenerateToIN = false → allowViewOps = true ∧ plan.gh ≤ 65535) ∧
    plan.outShape = #[1, plan.c, plan.h, plan.w] := by
  unfold planGroupNormWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk
  · rename_i c h w _
    split at hOk; · cases hOk
    split at hOk
    · cases hOk
    · rename_i ngAttr _
      split at hOk; · cases hOk
      rename_i hNgPos
      split at hOk; · cases hOk
      rename_i hMod
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      rename_i hView
      split at hOk; · cases hOk
      rename_i hGh
      split at hOk; · cases hOk
      split at hOk; · cases hOk
      cases hOk
      dsimp only
      have hGGe : 1 ≤ ngAttr.i.toNat := by omega
      have hMod0 : c % ngAttr.i.toNat = 0 := by simpa [bne_iff_ne] using hMod
      have hMulDiv : ngAttr.i.toNat * (c / ngAttr.i.toNat) = c :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod0)
      have hProd : shapeProd [1, ngAttr.i.toNat, c / ngAttr.i.toNat * h, w] = shapeProd [1, c, h, w] := by
        simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        rw [← Nat.mul_assoc ngAttr.i.toNat, ← Nat.mul_assoc ngAttr.i.toNat, hMulDiv, Nat.mul_assoc]
      refine ⟨hGGe, hMod0, rfl, rfl, hProd, ?_, rfl⟩
      intro hDegF
      have hAv : allowViewOps = true := by
        cases hA : allowViewOps
        · simp [hDegF, hA] at hView
        · rfl
      have hGhLe : c / ngAttr.i.toNat * h ≤ 65535 := by
        by_cases hle : c / ngAttr.i.toNat * h ≤ 65535
        · exact hle
        · have hgt : 65535 < c / ngAttr.i.toNat * h := by omega
          simp [hDegF, hgt] at hGh
      exact ⟨hAv, hGhLe⟩
  · cases hOk

/-- Frozen Spec 6: `InstanceNormalization` & `GroupNormalization`. -/
theorem wave6_instanceGroupNorm_sound : Vane.Spec.S_wave6_instanceGroupNorm_sound := by
  refine ⟨evalWave6SpatialNorm_graph_sound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xShape scShape bShape plan hOk
    exact planInstanceNormWave6_props hOk
  · intro attrs xShape scShape bShape allowViewOps plan hOk
    exact planGroupNormWave6_props hOk
  · decide
  · decide
  · intro eps hEps
    unfold planInstanceNormWave6 isValidChannelParamShapeWave6 attrFloatWave2 attrWave2?
    simp [hEps, Except.isOk, Except.toBool]
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 8. Frozen Spec 7: `Gather` (Shape, Run-Coalescing Algebra, CoreIR Soundness)
-- ============================================================================

private theorem shapeProd_append (a b : List Nat) :
    shapeProd (a ++ b) = shapeProd a * shapeProd b := by
  induction a with
  | nil => simp [shapeProd]
  | cons x xs ih => simp [shapeProd, ih, Nat.mul_assoc]

private theorem gather_outShape_sound (dataShape idxShape : Array Nat) (axis : Nat)
    (hAx : axis < dataShape.size) :
    let outSh := computeGatherOutShapeWave6 dataShape idxShape axis
    outSh.size = dataShape.size - 1 + idxShape.size ∧
    shapeProd outSh.toList * dataShape[axis]! = shapeProd dataShape.toList * shapeProd idxShape.toList := by
  unfold computeGatherOutShapeWave6
  dsimp only
  have hExt1 : (dataShape.extract 0 axis).toList = dataShape.toList.take axis := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hExt2 : (dataShape.extract (axis + 1) dataShape.size).toList = dataShape.toList.drop (axis + 1) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [Nat.add_assoc]
  have hLen1 : (dataShape.extract 0 axis).size = axis := by
    rw [← Array.length_toList, hExt1, List.length_take, Array.length_toList]; omega
  have hLen2 : (dataShape.extract (axis + 1) dataShape.size).size = dataShape.size - (axis + 1) := by
    rw [← Array.length_toList, hExt2, List.length_drop, Array.length_toList]
  have hSize : ((dataShape.extract 0 axis) ++ idxShape ++ (dataShape.extract (axis + 1) dataShape.size)).size =
      dataShape.size - 1 + idxShape.size := by
    simp only [Array.size_append, hLen1, hLen2]; omega
  have hSplit : dataShape.toList =
      dataShape.toList.take axis ++ [dataShape[axis]!] ++ dataShape.toList.drop (axis + 1) := by
    have hAxL : axis < dataShape.toList.length := by simpa using hAx
    have hGet : dataShape.toList[axis]'hAxL = dataShape[axis]! := by
      simp [getElem!_pos dataShape axis hAx]
    have hDrop : dataShape.toList.drop axis = dataShape.toList[axis]'hAxL :: dataShape.toList.drop (axis + 1) :=
      List.drop_eq_getElem_cons hAxL
    have hTD := (List.take_append_drop axis dataShape.toList).symm
    rw [hDrop, hGet] at hTD
    simpa [List.append_assoc] using hTD
  have hProd : shapeProd ((dataShape.extract 0 axis) ++ idxShape ++ (dataShape.extract (axis + 1) dataShape.size)).toList *
      dataShape[axis]! = shapeProd dataShape.toList * shapeProd idxShape.toList := by
    simp only [Array.toList_append, hExt1, hExt2, shapeProd_append]
    have hRhs : shapeProd dataShape.toList =
        shapeProd (dataShape.toList.take axis) * dataShape[axis]! * shapeProd (dataShape.toList.drop (axis + 1)) := by
      have hEq := congrArg shapeProd hSplit
      simpa only [shapeProd_append, shapeProd, Nat.mul_one] using hEq
    rw [hRhs]
    have h1 : ∀ a b c d : Nat, a * b * c * d = a * d * c * b := by
      intro a b c d
      rw [Nat.mul_assoc a b c, Nat.mul_assoc a (b * c) d, Nat.mul_comm (b * c) d,
          ← Nat.mul_assoc a d (b * c), Nat.mul_comm b c, ← Nat.mul_assoc (a * d) c b]
    exact h1 _ _ _ _
  exact ⟨hSize, hProd⟩

private theorem expandRuns_coalesceAux (s len : Nat) (rest : List Nat) :
    expandRunsList (coalesceRunsAux s len rest) = List.range' s len ++ rest := by
  induction rest generalizing s len with
  | nil => simp [coalesceRunsAux, expandRunsList]
  | cons idx xs ih =>
    unfold coalesceRunsAux
    split
    · rename_i heq
      have hIdx : idx = s + len := by simpa using heq
      rw [ih s (len + 1), List.range'_concat, Nat.one_mul, List.append_assoc, List.singleton_append, hIdx]
    · simp only [expandRunsList, ih idx 1, List.range'_one, List.singleton_append]

private theorem coalesceAux_bounds (s len dim : Nat) (rest : List Nat)
    (hlen : 0 < len) (hBound : s + len ≤ dim) (hRest : ∀ k ∈ rest, k < dim) :
    ∀ p ∈ coalesceRunsAux s len rest, 0 < p.2 ∧ p.1 + p.2 ≤ dim := by
  induction rest generalizing s len with
  | nil =>
    intro p hp
    simp only [coalesceRunsAux, List.mem_singleton] at hp
    subst hp; exact ⟨hlen, hBound⟩
  | cons idx xs ih =>
    have hIdxLt : idx < dim := hRest idx (List.mem_cons_self ..)
    have hXsLt : ∀ k ∈ xs, k < dim := fun k hk => hRest k (List.mem_cons_of_mem _ hk)
    unfold coalesceRunsAux
    split
    · rename_i heq
      have hIdx : idx = s + len := by simpa using heq
      exact ih s (len + 1) (by omega) (by omega) hXsLt
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨hlen, hBound⟩
      · exact ih idx 1 (by omega) (by omega) hXsLt p hp'

private theorem coalesceRuns_sound (idxs : List Nat) (axisDim : Nat) :
    expandRunsList (coalesceContiguousRunsList idxs) = idxs ∧
    ((∀ k ∈ idxs, k < axisDim) →
      ∀ p ∈ coalesceContiguousRunsList idxs, 0 < p.2 ∧ p.1 + p.2 ≤ axisDim) := by
  cases idxs with
  | nil => simp [coalesceContiguousRunsList, expandRunsList]
  | cons idx rest =>
    refine ⟨?_, ?_⟩
    · simp [coalesceContiguousRunsList, expandRuns_coalesceAux]
    · intro hAll
      have h0 : idx < axisDim := hAll idx (List.mem_cons_self ..)
      have hR : ∀ k ∈ rest, k < axisDim := fun k hk => hAll k (List.mem_cons_of_mem _ hk)
      exact coalesceAux_bounds idx 1 axisDim rest (by omega) (by omega) hR

private theorem normalizeGatherIndicesList_bounds {axisDim axis : Nat} {raw : List Int} {out : List Nat}
    (h : normalizeGatherIndicesList axisDim axis raw = .ok out) :
    out.length = raw.length ∧ ∀ k ∈ out, k < axisDim := by
  induction raw generalizing out with
  | nil => cases h; exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons k rest ih =>
    unfold normalizeGatherIndicesList at h
    dsimp only at h
    let k' : Int := if k < 0 then k + (axisDim : Int) else k
    change (if (k' < 0 || k' ≥ (axisDim : Int)) = true then _ else _) = (Except.ok out : Except String (List Nat)) at h
    split at h
    · cases h
    · rename_i hIn
      cases hRec : normalizeGatherIndicesList axisDim axis rest with
      | error _ => simp [hRec, Except.map] at h
      | ok tail =>
        simp only [hRec, Except.map] at h
        cases h
        obtain ⟨hLen, hAll⟩ := ih hRec
        have hIn' : ¬(k' < 0) ∧ ¬(k' ≥ (axisDim : Int)) := by
          simpa [Bool.or_eq_true, not_or] using hIn
        refine ⟨by simp [hLen], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · omega
        · exact hAll x hx'

private theorem list_getD_range' (s len i : Nat) (hi : i < len) :
    (List.range' s len).getD i 0 = s + i := by
  simp [List.getD, List.getElem?_range' hi]

private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hSh : t1.shape = t2.shape)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd t1.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, hSh ▸ h1⟩) : t1 = t2 := by
  cases t1; cases t2
  simp only at hSh hData
  subst hSh
  congr 1
  funext ⟨i, hi⟩
  exact hData i hi

private theorem array_set_toList_4 {xTy : TensorType} {axis val : Nat}
    (hLen : xTy.shape.size = 4) (hAx : axis < 4) :
    (xTy.shape.set! axis val).toList =
      (List.range 4).map fun i => if i == axis then val else xTy.shape.toList.getD i 0 := by
  have hL : xTy.shape.toList.length = 4 := by simpa using hLen
  match hEq : xTy.shape.toList with
  | [d0, d1, d2, d3] =>
    have hArr : xTy.shape = #[d0, d1, d2, d3] := by apply Array.ext'; simpa using hEq
    rw [hArr]
    match axis, hAx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hEq] at hL

private theorem evalSlice_gather_run {x : TensorVal UInt16} {xTy : TensorType}
    {axis start len : Nat}
    (hAx : axis < 4) (hxSh : x.shape = xTy.shape.toList) (hxLen : x.shape.length = 4)
    (hxPos : x.shape.all (· > 0) = true)
    (hLenPos : 0 < len) (hEnd : start + len ≤ x.shape.getD axis 0) :
    let beg := (#[0, 0, 0, 0] : Array Nat).set! axis start
    let en := xTy.shape.set! axis (start + len)
    evalSlice beg en #[1, 1, 1, 1] x =
      evalWave6Gather4DFp16 axis (List.range' start len) x := by
  have hxTySz : xTy.shape.size = 4 := by rw [← Array.length_toList, ← hxSh]; exact hxLen
  have hPosForall : ∀ d ∈ x.shape, d > 0 := (list_all_pos_iff x.shape).mp hxPos
  have hEnEq : (xTy.shape.set! axis (start + len)).toList =
      (List.range 4).map fun i => if i == axis then start + len else x.shape.getD i 0 := by
    rw [array_set_toList_4 hxTySz hAx, ← hxSh]
  have hBegGet : ∀ i < 4, ((#[0, 0, 0, 0] : Array Nat).set! axis start).getD i 0 =
      if i == axis then start else 0 := by
    intro i hi
    match axis, hAx, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  have hEnGet : ∀ i < 4, (xTy.shape.set! axis (start + len)).getD i 0 =
      if i == axis then start + len else x.shape.getD i 0 := by
    intro i hi
    have hSz : (xTy.shape.set! axis (start + len)).size = 4 := by simp [hxTySz]
    have hiSz : i < (xTy.shape.set! axis (start + len)).size := hSz.symm ▸ hi
    have hiL : i < (xTy.shape.set! axis (start + len)).toList.length := by simpa using hiSz
    have h1 : (xTy.shape.set! axis (start + len)).getD i 0 =
        (xTy.shape.set! axis (start + len)).toList.getD i 0 := by
      simp only [Array.getD, List.getD, dite_eq_left hiSz, List.getElem?_eq_getElem hiL,
        Option.getD_some]
      rfl
    rw [h1, hEnEq]
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hValid : validSliceParams x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
      (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hSz1 : ((#[0, 0, 0, 0] : Array Nat).set! axis start).size = 4 := by simp
    have hSz2 : (xTy.shape.set! axis (start + len)).size = 4 := by simp [hxTySz]
    have hSz3 : (#[1, 1, 1, 1] : Array Nat).size = 4 := rfl
    rw [hxLen, hSz1, hSz2, hSz3]
    simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
    intro i hi
    rw [hBegGet i hi, hEnGet i hi]
    have hStep1 : (#[1, 1, 1, 1] : Array Nat).getD i 0 = 1 := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hStep1]
    by_cases hia : i = axis
    · subst hia; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
    · have hne : (i == axis) = false := beq_false_of_ne hia
      have hDi : x.shape.getD i 0 > 0 := by
        have hiL : i < x.shape.length := hxLen ▸ hi
        have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
        rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hOutShEq : sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
      (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1] =
      (List.range 4).map fun i => if i == axis then (List.range' start len).length else x.shape.getD i 0 := by
    unfold sliceShape
    rw [hxLen]
    apply List.map_congr_left
    intro i hi
    have hi4 : i < 4 := List.mem_range.mp hi
    rw [hBegGet i hi4, hEnGet i hi4, List.length_range']
    have hStep1 : (#[1, 1, 1, 1] : Array Nat).getD i 0 = 1 := by
      match i, hi4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hStep1]
    unfold sliceAxisDim
    by_cases hia : i = axis
    · subst hia
      simp only [beq_self_eq_true, ↓reduceIte]
      have hCond : ((1 == 0) || decide (start + len ≤ start)) = false := by
        simp [Nat.not_le.mpr (by omega : start < start + len)]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hne : (i == axis) = false := beq_false_of_ne hia
      have hDi : x.shape.getD i 0 > 0 := by
        have hiL : i < x.shape.length := hxLen ▸ hi4
        have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
        rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hCond : ((1 == 0) || decide (x.shape.getD i 0 ≤ 0)) = false := by
        unfold List.getD at hDi
        simp; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hSub : x.shape.getD i 0 - 0 + 1 - 1 = x.shape.getD i 0 := by omega
      rw [hSub, Nat.div_one]
  have hRngNotEmpty : (List.range' start len).isEmpty = false := by
    cases len with | zero => omega | succ _ => rfl
  have hRngAll : (List.range' start len).all (· < x.shape.getD axis 0) = true := by
    simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq]
    intro k ⟨j, hj, hk⟩; omega
  have hNInPos : 0 < shapeProd x.shape := shapeProd_pos x.shape hPosForall
  have hOutPos : ∀ d ∈ sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
      (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1], d > 0 := by
    rw [hOutShEq]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hi4 : i < 4 := List.mem_range.mp hi
    by_cases hia : i = axis
    · subst hia; simp [hLenPos]
    · have hne : (i == axis) = false := beq_false_of_ne hia
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hiL : i < x.shape.length := hxLen ▸ hi4
      have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
      rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
  unfold evalSlice evalWave6Gather4DFp16
  have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
  have hLenNeF : (x.shape.length != 4) = false := by rw [hxLen]; rfl
  simp only [hValid, hxPos, Bool.and_true, ↓reduceIte, hNInPos, ↓reduceDIte,
    hLenNeF, hAxLtF, hRngNotEmpty, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    hRngAll]
  congr 1
  apply tensorVal_ext hOutShEq
  intro i hi
  dsimp only
  have hCoordLt : (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
      (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i).getD axis 0 < len := by
    have hU := unflatten_lt _ hOutPos i hi
    have hULen : (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
        (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i).length = 4 := by
      rw [unflatten_length, hOutShEq]; rfl
    have hAxOut : axis < (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
        (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]).length := by
      rw [hOutShEq]; simp [hAx]
    have hLt := hU axis hAxOut
    have hShAt : (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
        (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1])[axis]'hAxOut = len := by
      revert hAxOut; rw [hOutShEq]; intro _; simp
    have hGet : (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
        (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i).getD axis 0 =
        (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
          (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i)[axis]'(by rw [unflatten_length]; exact hAxOut) := by
      rw [List.getD, List.getElem?_eq_getElem (by rw [unflatten_length]; exact hAxOut), Option.getD_some]
    calc (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
            (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i).getD axis 0
      _ = (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
            (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i)[axis]'(by rw [unflatten_length]; exact hAxOut) := hGet
      _ < (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
            (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1])[axis]'hAxOut := hLt
      _ = len := hShAt
  have hCoordsEq :
      (List.range x.shape.length).map (fun j =>
        ((#[0, 0, 0, 0] : Array Nat).set! axis start).getD j 0 +
          (unflatten (sliceShape x.shape ((#[0, 0, 0, 0] : Array Nat).set! axis start)
            (xTy.shape.set! axis (start + len)) #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
      (List.range 4).map (fun j =>
        if j == axis then
          (List.range' start len).getD
            ((unflatten ((List.range 4).map fun k => if k == axis then (List.range' start len).length else x.shape.getD k 0) i).getD axis 0) 0
        else
          (unflatten ((List.range 4).map fun k => if k == axis then (List.range' start len).length else x.shape.getD k 0) i).getD j 0) := by
    rw [hxLen]
    apply List.map_congr_left
    intro j hj
    have hj4 : j < 4 := List.mem_range.mp hj
    rw [hBegGet j hj4]
    have hStep1 : (#[1, 1, 1, 1] : Array Nat).getD j 0 = 1 := by
      match j, hj4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hStep1, Nat.mul_one]
    by_cases hja : j = axis
    · subst hja
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [← hOutShEq, list_getD_range' start len _ hCoordLt]
    · have hne : (j == axis) = false := beq_false_of_ne hja
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hOutShEq]
  simp only [hCoordsEq]

private theorem concatLookup_gather_runs {x : TensorVal UInt16} {xTy : TensorType} {axis : Nat}
    (hAx : axis < 4) (hxSh : x.shape = xTy.shape.toList) (hxLen : x.shape.length = 4)
    (hxPos : x.shape.all (· > 0) = true) :
    ∀ (runs : List (Nat × Nat)) (coord : Nat),
      (∀ p ∈ runs, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0) →
      coord < (expandRunsList runs).length →
      let slices := runs.filterMap fun (s, len) =>
        evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x
      ∃ (s len localAx : Nat) (sl : TensorVal UInt16),
        evalWave6Gather4DFp16 axis (List.range' s len) x = some sl ∧
        concatLookup axis slices coord = some (sl, localAx) ∧
        localAx < len ∧
        (expandRunsList runs).getD coord 0 = s + localAx := by
  intro runs
  induction runs with
  | nil => intro coord _ hLt; simp [expandRunsList] at hLt
  | cons p rest ih =>
    intro coord hBounds hLt
    rcases p with ⟨s, len⟩
    have hp := hBounds (s, len) (List.mem_cons_self ..)
    have hRestB : ∀ q ∈ rest, 0 < q.2 ∧ q.1 + q.2 ≤ x.shape.getD axis 0 :=
      fun q hq => hBounds q (List.mem_cons_of_mem _ hq)
    have hSlEq := evalSlice_gather_run hAx hxSh hxLen hxPos hp.1 hp.2
    have hGSome : ∃ sl, evalWave6Gather4DFp16 axis (List.range' s len) x = some sl ∧
        sl.shape.getD axis 0 = len := by
      unfold evalWave6Gather4DFp16
      have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
      have hLenNeF : (x.shape.length != 4) = false := by rw [hxLen]; rfl
      have hRngNE : (List.range' s len).isEmpty = false := by
        cases len with | zero => omega | succ _ => rfl
      have hRngAll : (List.range' s len).all (· < x.shape.getD axis 0) = true := by
        simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq]
        intro k ⟨j, hj, hk⟩; omega
      have hNPos : 0 < shapeProd x.shape := shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hxPos)
      simp only [hLenNeF, hAxLtF, hRngNE, hxPos, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, hRngAll, hNPos, ↓reduceDIte]
      refine ⟨_, rfl, ?_⟩
      match axis, hAx with | 0, _ | 1, _ | 2, _ | 3, _ => simp [List.getD]
    obtain ⟨sl, hSlG, hSlDim⟩ := hGSome
    have hSlS : evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x = some sl :=
      hSlEq.trans hSlG
    dsimp only [List.filterMap_cons]
    rw [hSlS]
    simp only [concatLookup, hSlDim]
    by_cases hc : coord < len
    · simp only [hc, ↓reduceIte]
      refine ⟨s, len, coord, sl, hSlG, rfl, hc, ?_⟩
      have hLtR : coord < (List.range' s len).length := by simp [hc]
      simp only [expandRunsList, List.getD, List.getElem?_append_left hLtR,
        List.getElem?_range' hc, Option.getD_some]
      omega
    · simp only [hc, ↓reduceIte]
      have hLtRest : coord - len < (expandRunsList rest).length := by
        simp only [expandRunsList, List.length_append, List.length_range'] at hLt; omega
      obtain ⟨s', len', localAx, sl', hG', hLu', hLocLt, hGet'⟩ := ih (coord - len) hRestB hLtRest
      refine ⟨s', len', localAx, sl', hG', hLu', hLocLt, ?_⟩
      have hGe : (List.range' s len).length ≤ coord := by simp; omega
      simp only [expandRunsList, List.getD, List.getElem?_append_right hGe, List.length_range']
      simpa [List.getD] using hGet'

private theorem evalNodes_append {Op α : Type} {sem : OpSemantics Op α}
    (l1 l2 : List (IRNode Op)) (e0 : Env α) :
    evalNodes sem e0 (l1 ++ l2) =
    match evalNodes sem e0 l1 with
    | none => none
    | some e1 => evalNodes sem e1 l2 := by
  induction l1 generalizing e0 with
  | nil => rfl
  | cons nd tl ih =>
    simp only [List.cons_append, evalNodes]
    cases evalNode sem e0 nd with
    | none => rfl
    | some e1 => exact ih e1

private theorem lookupAll_append {α : Type} (env : Env α) (xs ys : List ValueId) :
    lookupAll env (xs ++ ys) =
    match lookupAll env xs with
    | none => none
    | some a => (lookupAll env ys).map (a ++ ·) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, lookupAll]
    cases lookupAll env ys <;> rfl
  | cons x tl ih =>
    simp only [List.cons_append, lookupAll]
    cases env x with
    | none => rfl
    | some vx =>
      rw [ih]
      cases lookupAll env tl with
      | none => rfl
      | some a =>
        cases lookupAll env ys <;> rfl

private theorem lookupAll_env_set_of_lt {α : Type} {env : Env α} {nid : Nat} {val : TensorVal α}
    {vs : List Nat} (hLt : ∀ v ∈ vs, v < nid) :
    lookupAll (Env.set env nid val) vs = lookupAll env vs := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
    have hv : v < nid := hLt v (List.mem_cons_self ..)
    have htl : ∀ u ∈ tl, u < nid := fun u hu => hLt u (List.mem_cons_of_mem _ hu)
    have hNe : (v == nid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
    simp only [lookupAll, Env.set, hNe, Bool.false_eq_true, ↓reduceIte, ih htl]

private theorem array_filterMap_push_some {α β : Type} (arr : Array α) (a : α) (b : β)
    (f : α → Option β) (hf : f a = some b) :
    ((arr.push a).filterMap f).toList = (arr.filterMap f).toList ++ [b] := by
  rw [Array.toList_filterMap, Array.toList_push, List.filterMap_append,
      List.filterMap_cons, hf, List.filterMap_nil, Array.toList_filterMap]

private theorem evalWave6Gather4DFp16_fullAxis {x : TensorVal UInt16} {axis : Nat}
    (hAx : axis < 4) (hxLen : x.shape.length = 4) (hxPos : x.shape.all (· > 0) = true) :
    evalWave6Gather4DFp16 axis (List.range' 0 (x.shape.getD axis 0)) x = some x := by
  have hPosForall : ∀ d ∈ x.shape, d > 0 := (list_all_pos_iff x.shape).mp hxPos
  have hAxX : axis < x.shape.length := hxLen ▸ hAx
  have hDimPos : x.shape.getD axis 0 > 0 := by
    have hEq : x.shape.getD axis 0 = x.shape[axis]'hAxX := by simp [List.getD, hAxX]
    rw [hEq]; exact hPosForall _ (List.getElem_mem hAxX)
  have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
  have hLenNeF : (x.shape.length != 4) = false := by rw [hxLen]; rfl
  have hRngNE : (List.range' 0 (x.shape.getD axis 0)).isEmpty = false := by
    cases hd : x.shape.getD axis 0 with | zero => omega | succ _ => rfl
  have hRngAll : (List.range' 0 (x.shape.getD axis 0)).all (· < x.shape.getD axis 0) = true := by
    simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq]
    intro k ⟨j, hj, hk⟩; omega
  have hNPos : 0 < shapeProd x.shape := shapeProd_pos x.shape hPosForall
  have hShEq : ((List.range 4).map fun i =>
      if i == axis then (List.range' 0 (x.shape.getD axis 0)).length else x.shape.getD i 0) = x.shape := by
    simp only [List.length_range']
    apply List.ext_getElem (by simp [hxLen])
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hiX : i < x.shape.length := by omega
    by_cases hia : i = axis
    · subst hia; simp [List.getD, hiX]
    · simp [beq_false_of_ne hia, List.getD, hiX]
  unfold evalWave6Gather4DFp16
  simp only [hLenNeF, hAxLtF, hRngNE, hxPos, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hRngAll, hNPos, ↓reduceDIte]
  congr 1
  apply tensorVal_ext hShEq
  intro i hi
  dsimp only
  have hiX : i < shapeProd x.shape := hShEq ▸ hi
  have hU := unflatten_lt x.shape hPosForall i hiX
  have hULen : (unflatten x.shape i).length = 4 := by rw [unflatten_length, hxLen]
  have hAxLt : (unflatten x.shape i).getD axis 0 < x.shape.getD axis 0 := by
    have hLt := hU axis hAxX
    have hGet : (unflatten x.shape i).getD axis 0 = (unflatten x.shape i)[axis]'(by rw [hULen]; exact hAx) := by
      simp [List.getD, hULen, hAx]
    have hShAt : x.shape.getD axis 0 = x.shape[axis]'hAxX := by simp [List.getD, hAxX]
    rw [hGet, hShAt]; exact hLt
  have hCoords : ((List.range 4).map fun j =>
      if j == axis then (List.range' 0 (x.shape.getD axis 0)).getD ((unflatten x.shape i).getD axis 0) 0
      else (unflatten x.shape i).getD j 0) = unflatten x.shape i := by
    apply List.ext_getElem (by simp [hULen])
    intro j hj _
    have hj4 : j < 4 := by simpa using hj
    simp only [List.getElem_map, List.getElem_range]
    by_cases hja : j = axis
    · subst hja
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [list_getD_range' 0 (x.shape.getD j 0) _ hAxLt, Nat.zero_add]
      simp [List.getD, hULen, hAx]
    · simp only [beq_false_of_ne hja, Bool.false_eq_true, ↓reduceIte]
      simp [List.getD, hULen, hj4]
  simp only [hShEq, hCoords, flatIndex_unflatten x.shape hPosForall i hiX, dite_eq_left hiX]

private theorem evalSlice_fullAxis_eq_self {x : TensorVal UInt16} {xTy : TensorType} {axis : Nat}
    (hAx : axis < 4) (hxSh : x.shape = xTy.shape.toList) (hxLen : x.shape.length = 4)
    (hxPos : x.shape.all (· > 0) = true) :
    evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis 0)
      (xTy.shape.set! axis (0 + x.shape.getD axis 0)) #[1, 1, 1, 1] x = some x := by
  have hPosForall : ∀ d ∈ x.shape, d > 0 := (list_all_pos_iff x.shape).mp hxPos
  have hAxX : axis < x.shape.length := hxLen ▸ hAx
  have hDimPos : 0 < x.shape.getD axis 0 := by
    have hEq : x.shape.getD axis 0 = x.shape[axis]'hAxX := by simp [List.getD, hAxX]
    rw [hEq]; exact hPosForall _ (List.getElem_mem hAxX)
  have hSl := evalSlice_gather_run (start := 0) (len := x.shape.getD axis 0)
    hAx hxSh hxLen hxPos hDimPos (by omega)
  exact hSl.trans (evalWave6Gather4DFp16_fullAxis hAx hxLen hxPos)

private theorem evalAxisGatherRunsAux_sound {x : TensorVal UInt16} {xTy : TensorType} {axis : Nat}
    {singleRun : Bool} {tagPrefix : String} {env0 : Env UInt16}
    (hAx : axis < 4) (hxSh : x.shape = xTy.shape.toList) (hxLen : x.shape.length = 4)
    (hxPos : x.shape.all (· > 0) = true) :
    ∀ (remRuns : List (Nat × Nat)) (ri : Nat) (steps : Array Wave6NodeStep)
      (cache : List ((Nat × Nat) × Nat)) (catInps : Array Nat) (nextId : Nat)
      (prefRuns : List (Nat × Nat)) (env1 : Env UInt16),
      1 ≤ nextId →
      evalNodes coreFp16Sem env0 (steps.filterMap (wave6StepToCoreNode? "op")).toList = some env1 →
      env1 0 = some x →
      (∀ e ∈ cache, e.2 < nextId ∧
        ∃ sl, evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis e.1.1)
                (xTy.shape.set! axis (e.1.1 + e.1.2)) #[1, 1, 1, 1] x = some sl ∧
              env1 e.2 = some sl) →
      (∀ v ∈ catInps.toList, v < nextId) →
      lookupAll env1 catInps.toList =
        some (prefRuns.filterMap fun (s, l) =>
          evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + l)) #[1, 1, 1, 1] x) →
      (∀ p ∈ remRuns, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0) →
      let res := buildAxisGatherRunsAux 0 xTy.shape xTy.dtype axis singleRun tagPrefix
        ri remRuns steps cache catInps nextId
      ∃ env',
        evalNodes coreFp16Sem env0 (res.1.filterMap (wave6StepToCoreNode? "op")).toList = some env' ∧
        res.2.2.1.size = catInps.size + remRuns.length ∧
        lookupAll env' res.2.2.1.toList =
          some ((prefRuns ++ remRuns).filterMap fun (s, l) =>
            evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + l)) #[1, 1, 1, 1] x) := by
  have hxTySz : xTy.shape.size = 4 := by rw [← Array.length_toList, ← hxSh]; exact hxLen
  have hAxisDim : xTy.shape.getD axis 0 = x.shape.getD axis 0 := by
    have hAxSz : axis < xTy.shape.size := hxTySz.symm ▸ hAx
    have hAxL : axis < x.shape.length := hxLen.symm ▸ hAx
    rw [Array.getD, dite_eq_left hAxSz, List.getD, List.getElem?_eq_getElem hAxL, Option.getD_some]
    change xTy.shape.toList[axis]'(by simpa using hAxSz) = x.shape[axis]'hAxL
    revert hAxL; rw [hxSh]; intro _; rfl
  intro remRuns
  induction remRuns with
  | nil =>
    intro ri steps cache catInps nextId prefRuns env1 _ hEvSteps _ _ _ hCatLu _
    simp only [buildAxisGatherRunsAux, List.length_nil, Nat.add_zero, List.append_nil]
    exact ⟨env1, hEvSteps, trivial, hCatLu⟩
  | cons p rest ih =>
    intro ri steps cache catInps nextId prefRuns env1 hNextPos hEvSteps hEnv1_0 hCache hCatLt hCatLu hRemBounds
    rcases p with ⟨s, len⟩
    have hp := hRemBounds (s, len) (List.mem_cons_self ..)
    have hRestB : ∀ q ∈ rest, 0 < q.2 ∧ q.1 + q.2 ≤ x.shape.getD axis 0 :=
      fun q hq => hRemBounds q (List.mem_cons_of_mem _ hq)
    have hAssoc : (prefRuns ++ [(s, len)]) ++ rest = prefRuns ++ ((s, len) :: rest) := by
      simp [List.append_assoc]
    unfold buildAxisGatherRunsAux
    rw [hAxisDim]
    by_cases hFull : (s == 0 && len == x.shape.getD axis 0) = true
    · -- Branch 1: full-axis run `(0, axisDim)` passes through input SSA `0` directly without a slice
      simp only [hFull, ↓reduceIte]
      have ⟨hs0, hlenDim⟩ : s = 0 ∧ len = x.shape.getD axis 0 := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hFull
      have hSlSelf : evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s)
          (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x = some x := by
        rw [hs0, hlenDim]; exact evalSlice_fullAxis_eq_self hAx hxSh hxLen hxPos
      have hCatLt' : ∀ v ∈ (catInps.push 0).toList, v < nextId := by
        intro v hv
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hCatLt v hv
        · omega
      have hCatLu' : lookupAll env1 (catInps.push 0).toList =
          some ((prefRuns ++ [(s, len)]).filterMap fun (s', l') =>
            evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s') (xTy.shape.set! axis (s' + l')) #[1, 1, 1, 1] x) := by
        rw [Array.toList_push, lookupAll_append, hCatLu, List.filterMap_append,
            List.filterMap_cons, List.filterMap_nil]
        dsimp only
        rw [hSlSelf]
        simp [lookupAll, hEnv1_0]
      obtain ⟨env', hEv', hSz', hLu'⟩ :=
        ih (ri + 1) steps cache (catInps.push 0) nextId (prefRuns ++ [(s, len)]) env1
          hNextPos hEvSteps hEnv1_0 hCache hCatLt' hCatLu' hRestB
      rw [hAssoc] at hLu'
      refine ⟨env', hEv', ?_, hLu'⟩
      rw [hSz']; simp; omega
    · -- Non-full-axis run: either reuse cached slice SSA ID or emit one new slice step
      have hFullF : (s == 0 && len == x.shape.getD axis 0) = false := Bool.eq_false_iff.mpr hFull
      simp only [hFullF, Bool.false_eq_true, ↓reduceIte]
      cases hFind : cache.find? (fun e => e.1 == (s, len)) with
      | some entry =>
        -- Branch 2: repeated `(s, len)` run reuses cached slice SSA ID `entry.2`
        rcases entry with ⟨k, existingVid⟩
        dsimp only
        have hMem : (k, existingVid) ∈ cache := List.mem_of_find?_eq_some hFind
        have hKeyEq : k = (s, len) := by
          have hPred := List.find?_some hFind
          simpa [beq_iff_eq] using hPred
        subst hKeyEq
        obtain ⟨hVidLt, sl, hSlEq, hEnvVid⟩ := hCache ((s, len), existingVid) hMem
        have hCatLt' : ∀ v ∈ (catInps.push existingVid).toList, v < nextId := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hCatLt v hv
          · exact hVidLt
        have hCatLu' : lookupAll env1 (catInps.push existingVid).toList =
            some ((prefRuns ++ [(s, len)]).filterMap fun (s', l') =>
              evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s') (xTy.shape.set! axis (s' + l')) #[1, 1, 1, 1] x) := by
          rw [Array.toList_push, lookupAll_append, hCatLu, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil]
          dsimp only
          rw [hSlEq]
          simp [lookupAll, hEnvVid]
        obtain ⟨env', hEv', hSz', hLu'⟩ :=
          ih (ri + 1) steps cache (catInps.push existingVid) nextId (prefRuns ++ [(s, len)]) env1
            hNextPos hEvSteps hEnv1_0 hCache hCatLt' hCatLu' hRestB
        rw [hAssoc] at hLu'
        refine ⟨env', hEv', ?_, hLu'⟩
        rw [hSz']; simp; omega
      | none =>
        -- Branch 3: cache miss — emit new slice step with output SSA ID `nextId`
        dsimp only
        have hSlEq := evalSlice_gather_run hAx hxSh hxLen hxPos hp.1 hp.2
        have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
        have hLenNeF : (x.shape.length != 4) = false := by rw [hxLen]; rfl
        have hRngNE : (List.range' s len).isEmpty = false := by cases len with | zero => omega | succ _ => rfl
        have hRngAll : (List.range' s len).all (· < x.shape.getD axis 0) = true := by
          simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq]
          intro k ⟨j, hj, hk⟩; omega
        have hNPos : 0 < shapeProd x.shape := shapeProd_pos x.shape ((list_all_pos_iff x.shape).mp hxPos)
        have hGSome : ∃ sl, evalWave6Gather4DFp16 axis (List.range' s len) x = some sl ∧
            sl.shape = (xTy.shape.set! axis len).toList := by
          unfold evalWave6Gather4DFp16
          simp only [hLenNeF, hAxLtF, hRngNE, hxPos, Bool.not_true, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, hRngAll, hNPos, ↓reduceDIte]
          refine ⟨_, rfl, ?_⟩
          rw [array_set_toList_4 hxTySz hAx, ← hxSh]
          simp [List.length_range']
        obtain ⟨sl, hSlG, hSlSh⟩ := hGSome
        have hSlS : evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s)
            (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x = some sl := hSlEq.trans hSlG
        let newStep : Wave6NodeStep := {
          suffix := if singleRun then tagPrefix else joinWave6Tag tagPrefix s!"sl{ri}"
          op := .core (.slice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1])
          inputs := #[0]
          outputs := #[(nextId, { shape := xTy.shape.set! axis len, dtype := xTy.dtype })]
        }
        let newNode : IRNode CoreOp := {
          name := newStep.nodeName "op"
          op := .slice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1]
          inputs := #[0]
          outputs := #[(nextId, { shape := xTy.shape.set! axis len, dtype := xTy.dtype })]
        }
        let env2 := Env.set env1 nextId sl
        have hEvSteps' : evalNodes coreFp16Sem env0
            ((steps.push newStep).filterMap (wave6StepToCoreNode? "op")).toList = some env2 := by
          rw [array_filterMap_push_some steps newStep newNode (wave6StepToCoreNode? "op") rfl]
          rw [evalNodes_append, hEvSteps]
          dsimp only
          have hStepOp : coreFp16Sem.evalOp
              (.slice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1])
              [x] [{ shape := xTy.shape.set! axis len, dtype := xTy.dtype }] = some [sl] := by
            show (evalSlice _ _ _ x).map (fun r => [r]) = some [sl]
            rw [hSlS]; rfl
          have hLu0 : lookupAll env1 newNode.inputs.toList = some [x] := by
            show lookupAll env1 [0] = some [x]
            simp [lookupAll, hEnv1_0]
          rw [evalNodes_cons_step rfl hLu0 hStepOp hSlSh]
          rfl
        have hEnv2_0 : env2 0 = some x := by
          have h0Ne : ((0 : Nat) == nextId) = false := beq_false_of_ne (by omega)
          simp only [env2, Env.set, h0Ne, Bool.false_eq_true, ↓reduceIte, hEnv1_0]
        have hCache' : ∀ e ∈ (((s, len), nextId) :: cache), e.2 < nextId + 1 ∧
            ∃ sl', evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis e.1.1)
                     (xTy.shape.set! axis (e.1.1 + e.1.2)) #[1, 1, 1, 1] x = some sl' ∧
                   env2 e.2 = some sl' := by
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨by omega, sl, hSlS, by simp [env2, Env.set]⟩
          · obtain ⟨hLt, sl', hSl', hEnv'⟩ := hCache e he'
            have hNe : (e.2 == nextId) = false := beq_false_of_ne (by omega)
            exact ⟨by omega, sl', hSl', by simp [env2, Env.set, hNe, hEnv']⟩
        have hCatLt' : ∀ v ∈ (catInps.push nextId).toList, v < nextId + 1 := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · have := hCatLt v hv; omega
          · omega
        have hCatLu' : lookupAll env2 (catInps.push nextId).toList =
            some ((prefRuns ++ [(s, len)]).filterMap fun (s', l') =>
              evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s') (xTy.shape.set! axis (s' + l')) #[1, 1, 1, 1] x) := by
          rw [Array.toList_push, lookupAll_append, lookupAll_env_set_of_lt hCatLt, hCatLu,
              List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          dsimp only
          rw [hSlS]
          simp [lookupAll, env2, Env.set]
        obtain ⟨env', hEv', hSz', hLu'⟩ :=
          ih (ri + 1) (steps.push newStep) (((s, len), nextId) :: cache) (catInps.push nextId)
            (nextId + 1) (prefRuns ++ [(s, len)]) env2
            (by omega) hEvSteps' hEnv2_0 hCache' hCatLt' hCatLu' hRestB
        rw [hAssoc] at hLu'
        refine ⟨env', hEv', ?_, hLu'⟩
        rw [hSz']; simp; omega

private theorem evalConcat_gather_runs {x y : TensorVal UInt16} {xTy : TensorType} {axis : Nat}
    {runs : List (Nat × Nat)}
    (hAx : axis < 4) (hRunsNE : runs ≠ [])
    (hxSh : x.shape = xTy.shape.toList) (hxLen : x.shape.length = 4)
    (hxPos : x.shape.all (· > 0) = true)
    (hBounds : ∀ p ∈ runs, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0)
    (hEv : evalWave6Gather4DFp16 axis (expandRunsList runs) x = some y) :
    let slices := runs.filterMap fun (s, len) =>
      evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x
    evalConcat axis slices = some y := by
  intro slices
  have hPosForall : ∀ d ∈ x.shape, d > 0 := (list_all_pos_iff x.shape).mp hxPos
  have hNInPos : 0 < shapeProd x.shape := shapeProd_pos x.shape hPosForall
  have hSlicesInfo : ∀ (rs : List (Nat × Nat)),
      (∀ p ∈ rs, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0) →
      let sls := rs.filterMap fun (s, len) =>
        evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x
      sls.length = rs.length ∧
      (∀ t ∈ sls, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
        ∀ i < 4, i ≠ axis → t.shape.getD i 0 = x.shape.getD i 0) ∧
      sls.foldl (fun acc t => acc + t.shape.getD axis 0) 0 = (expandRunsList rs).length := by
    intro rs hB
    induction rs with
    | nil => simp [expandRunsList]
    | cons p rest ih =>
      rcases p with ⟨s, len⟩
      have hp := hB (s, len) (List.mem_cons_self ..)
      have hRB : ∀ q ∈ rest, 0 < q.2 ∧ q.1 + q.2 ≤ x.shape.getD axis 0 :=
        fun q hq => hB q (List.mem_cons_of_mem _ hq)
      obtain ⟨ihLen, ihAll, ihSum⟩ := ih hRB
      have hSlEq := evalSlice_gather_run hAx hxSh hxLen hxPos hp.1 hp.2
      have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
      have hLenNeF : (x.shape.length != 4) = false := by rw [hxLen]; rfl
      have hRngNE : (List.range' s len).isEmpty = false := by cases len with | zero => omega | succ _ => rfl
      have hRngAll : (List.range' s len).all (· < x.shape.getD axis 0) = true := by
        simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq]
        intro k ⟨j, hj, hk⟩; omega
      have hSlEx : ∃ sl, evalWave6Gather4DFp16 axis (List.range' s len) x = some sl ∧
          sl.shape = (List.range 4).map (fun i => if i == axis then len else x.shape.getD i 0) := by
        unfold evalWave6Gather4DFp16
        simp only [hLenNeF, hAxLtF, hRngNE, hxPos, Bool.not_true, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hRngAll, hNInPos, ↓reduceDIte]
        exact ⟨_, rfl, by simp [List.length_range']⟩
      obtain ⟨sl, hSlG, hSlSh⟩ := hSlEx
      have hSlS : evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x = some sl :=
        hSlEq.trans hSlG
      have hSlLen : sl.shape.length = 4 := by rw [hSlSh]; rfl
      have hSlPos : sl.shape.all (· > 0) = true := by
        rw [hSlSh, list_all_pos_iff]
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
        have hi4 : i < 4 := List.mem_range.mp hi
        by_cases hia : i = axis
        · subst hia; simp [hp.1]
        · simp only [beq_false_of_ne hia, Bool.false_eq_true, ↓reduceIte]
          have hiL : i < x.shape.length := hxLen ▸ hi4
          have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
          rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
      have hSlOther : ∀ i < 4, i ≠ axis → sl.shape.getD i 0 = x.shape.getD i 0 := by
        intro i hi hne
        rw [hSlSh]
        have hiL : i < ((List.range 4).map fun k => if k == axis then len else x.shape.getD k 0).length := by simp [hi]
        rw [List.getD, List.getElem?_eq_getElem hiL, Option.getD_some,
            List.getElem_map, List.getElem_range]
        simp [beq_false_of_ne hne]
      have hSlAx : sl.shape.getD axis 0 = len := by
        rw [hSlSh]
        match axis, hAx with | 0, _ | 1, _ | 2, _ | 3, _ => simp [List.getD]
      have hFoldAdd : ∀ (init : Nat) (l : List (TensorVal UInt16)),
          l.foldl (fun acc t => acc + t.shape.getD axis 0) init =
          init + l.foldl (fun acc t => acc + t.shape.getD axis 0) 0 := by
        intro init l
        induction l generalizing init with
        | nil => simp
        | cons t ts iht =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [iht (init + t.shape.getD axis 0), iht (t.shape.getD axis 0), Nat.add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.filterMap_cons, hSlS, List.length_cons, ihLen]
      · intro t ht
        simp only [List.filterMap_cons, hSlS, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ⟨hSlLen, hSlPos, hSlOther⟩
        · exact ihAll t ht'
      · simp only [List.filterMap_cons, hSlS, List.foldl_cons, Nat.zero_add, hSlAx,
          expandRunsList, List.length_append, List.length_range']
        rw [hFoldAdd len, ihSum]
  obtain ⟨hSlLen, hSlAll, hSlSum⟩ := hSlicesInfo runs hBounds
  cases hSls : slices with
  | nil =>
    have h0 : runs.length = 0 := by rw [← hSlLen]; exact congrArg List.length hSls
    cases runs with | nil => exact absurd rfl hRunsNE | cons _ _ => simp at h0
  | cons t0 ts =>
    have ht0Mem : t0 ∈ slices := by rw [hSls]; exact List.mem_cons_self ..
    have ht0 := hSlAll t0 ht0Mem
    have ht0Pos : 0 < shapeProd t0.shape := shapeProd_pos t0.shape ((list_all_pos_iff t0.shape).mp ht0.2.1)
    have hCompat : (t0 :: ts).all (fun t =>
        t.shape.length == t0.shape.length &&
        t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == axis || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      have htMem : t ∈ slices := by rw [hSls]; exact ht
      have htI := hSlAll t htMem
      simp only [ht0.1, htI.1, beq_self_eq_true, htI.2.1, Bool.and_true, Bool.true_and,
        List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
      intro i hi
      by_cases hia : i = axis
      · exact Or.inl hia
      · exact Or.inr ((htI.2.2 i hi hia).trans (ht0.2.2 i hi hia).symm)
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == axis then (t0 :: ts).foldl (fun acc t => acc + t.shape.getD axis 0) 0 else t0.shape.getD i 0) =
        (List.range 4).map fun i => if i == axis then (expandRunsList runs).length else x.shape.getD i 0 := by
      rw [ht0.1]
      apply List.map_congr_left
      intro i hi
      have hi4 : i < 4 := List.mem_range.mp hi
      by_cases hia : i = axis
      · subst hia; simp only [beq_self_eq_true, ↓reduceIte]; rw [← hSls]; exact hSlSum
      · simp only [beq_false_of_ne hia, Bool.false_eq_true, ↓reduceIte]
        exact ht0.2.2 i hi4 hia
    unfold evalWave6Gather4DFp16 at hEv
    dsimp +zetaHave only at hEv
    have hAxLtF : decide (axis ≥ 4) = false := decide_eq_false (by omega)
    split at hEv; · cases hEv
    split at hEv; · cases hEv
    cases hEv
    unfold evalConcat
    rw [ht0.1] at hCompat
    have hOutSh4 : ((List.range 4).map fun i =>
        if i == axis then (t0 :: ts).foldl (fun acc t => acc + t.shape.getD axis 0) 0 else t0.shape.getD i 0) =
        (List.range 4).map fun i => if i == axis then (expandRunsList runs).length else x.shape.getD i 0 :=
      ht0.1 ▸ hOutSh
    simp only [ht0.1, hAxLtF, ht0.2.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hCompat, ht0Pos, ↓reduceDIte]
    congr 1
    apply tensorVal_ext hOutSh
    intro idx hIdx
    dsimp only
    have hOutPos : ∀ d ∈ ((List.range 4).map fun i =>
        if i == axis then (expandRunsList runs).length else x.shape.getD i 0), d > 0 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      have hi4 : i < 4 := List.mem_range.mp hi
      by_cases hia : i = axis
      · subst hia
        cases runs with
        | nil => exact absurd rfl hRunsNE
        | cons p _ =>
          have hp := hBounds p (List.mem_cons_self ..)
          simp only [beq_self_eq_true, ↓reduceIte, expandRunsList, List.length_append, List.length_range']
          omega
      · simp only [beq_false_of_ne hia, Bool.false_eq_true, ↓reduceIte]
        have hiL : i < x.shape.length := hxLen ▸ hi4
        have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
        rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
    have hIdx' : idx < shapeProd ((List.range 4).map fun i =>
        if i == axis then (expandRunsList runs).length else x.shape.getD i 0) := hOutSh ▸ hIdx
    have hU := unflatten_lt _ hOutPos idx hIdx'
    have hAxOut : axis < ((List.range 4).map fun i =>
        if i == axis then (expandRunsList runs).length else x.shape.getD i 0).length := by simp [hAx]
    have hCoordLt : (unflatten ((List.range 4).map fun i =>
        if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx).getD axis 0 <
        (expandRunsList runs).length := by
      have hLt := hU axis hAxOut
      have hULen : (unflatten ((List.range 4).map fun i =>
          if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx).length = 4 := by
        rw [unflatten_length]; rfl
      have hGet : (unflatten ((List.range 4).map fun i =>
          if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx).getD axis 0 =
          (unflatten ((List.range 4).map fun i =>
            if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx)[axis]'(by rw [unflatten_length]; exact hAxOut) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hULen]; exact hAx), Option.getD_some]
      have hShAt : ((List.range 4).map fun i =>
          if i == axis then (expandRunsList runs).length else x.shape.getD i 0)[axis]'hAxOut =
          (expandRunsList runs).length := by simp
      calc (unflatten ((List.range 4).map fun i =>
              if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx).getD axis 0
        _ = (unflatten ((List.range 4).map fun i =>
              if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx)[axis]'(by rw [unflatten_length]; exact hAxOut) := hGet
        _ < ((List.range 4).map fun i =>
              if i == axis then (expandRunsList runs).length else x.shape.getD i 0)[axis]'hAxOut := hLt
        _ = (expandRunsList runs).length := hShAt
    obtain ⟨s, len, localAx, sl, hSlG, hLu, hLocLt, hExpGet⟩ :=
      concatLookup_gather_runs hAx hxSh hxLen hxPos runs
        ((unflatten ((List.range 4).map fun i =>
          if i == axis then (expandRunsList runs).length else x.shape.getD i 0) idx).getD axis 0)
        hBounds hCoordLt
    have hLu' : concatLookup axis (t0 :: ts)
        ((unflatten ((List.range 4).map fun i =>
          if i == axis then (t0 :: ts).foldl (fun acc t => acc + t.shape.getD axis 0) 0 else t0.shape.getD i 0) idx).getD axis 0) =
        some (sl, localAx) := by
      rw [hOutSh4, ← hSls]; exact hLu
    rw [hLu']
    unfold evalWave6Gather4DFp16 at hSlG
    dsimp +zetaHave only at hSlG
    split at hSlG; · cases hSlG
    split at hSlG; · cases hSlG
    cases hSlG
    dsimp only
    have hSlPos : ∀ d ∈ ((List.range 4).map fun i =>
        if i == axis then (List.range' s len).length else x.shape.getD i 0), d > 0 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      have hi4 : i < 4 := List.mem_range.mp hi
      by_cases hia : i = axis
      · subst hia; simp; omega
      · simp only [beq_false_of_ne hia, Bool.false_eq_true, ↓reduceIte]
        have hiL : i < x.shape.length := hxLen ▸ hi4
        have hEq : x.shape.getD i 0 = x.shape[i] := by simp [List.getD, hiL]
        rw [hEq]; exact hPosForall _ (List.getElem_mem hiL)
    let inC := (List.range 4).map fun i =>
      if i == axis then localAx
      else (unflatten ((List.range 4).map fun k =>
        if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0
    have hInCLen : inC.length = ((List.range 4).map fun i =>
        if i == axis then (List.range' s len).length else x.shape.getD i 0).length := rfl
    have hInCLt : ∀ i (hi : i < ((List.range 4).map fun k =>
        if k == axis then (List.range' s len).length else x.shape.getD k 0).length),
        inC[i]'(hInCLen ▸ hi) < ((List.range 4).map fun k =>
          if k == axis then (List.range' s len).length else x.shape.getD k 0)[i]'hi := by
      intro i hi
      have hi4 : i < 4 := by simpa using hi
      by_cases hia : i = axis
      · subst hia; simp [inC, hLocLt]
      · have hiOut : i < ((List.range 4).map fun k =>
            if k == axis then (expandRunsList runs).length else x.shape.getD k 0).length := by simp [hi4]
        have hUi := hU i hiOut
        have hULen : (unflatten ((List.range 4).map fun k =>
            if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).length = 4 := by
          rw [unflatten_length]; rfl
        have hInCi : inC[i]'(hInCLen ▸ hi) =
            (unflatten ((List.range 4).map fun k =>
              if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0 := by
          simp [inC, hia]
        have hGet : (unflatten ((List.range 4).map fun k =>
            if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0 =
            (unflatten ((List.range 4).map fun k =>
              if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx)[i]'(by rw [unflatten_length]; exact hiOut) := by
          rw [List.getD, List.getElem?_eq_getElem (by rw [hULen]; exact hi4), Option.getD_some]
        have hShOut : ((List.range 4).map fun k =>
            if k == axis then (expandRunsList runs).length else x.shape.getD k 0)[i]'hiOut = x.shape.getD i 0 := by
          simp [hia]
        have hRhsEq : ((List.range 4).map fun k =>
            if k == axis then (List.range' s len).length else x.shape.getD k 0)[i]'hi = x.shape.getD i 0 := by
          simp [hia]
        calc inC[i]'(hInCLen ▸ hi)
          _ = (unflatten ((List.range 4).map fun k =>
                if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0 := hInCi
          _ = (unflatten ((List.range 4).map fun k =>
                if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx)[i]'(by rw [unflatten_length]; exact hiOut) := hGet
          _ < ((List.range 4).map fun k =>
                if k == axis then (expandRunsList runs).length else x.shape.getD k 0)[i]'hiOut := hUi
          _ = x.shape.getD i 0 := hShOut
          _ = ((List.range 4).map fun k =>
                if k == axis then (List.range' s len).length else x.shape.getD k 0)[i]'hi := hRhsEq.symm
    have hFlatLt : flatIndex ((List.range 4).map fun i =>
        if i == axis then (List.range' s len).length else x.shape.getD i 0) inC <
        shapeProd ((List.range 4).map fun i =>
          if i == axis then (List.range' s len).length else x.shape.getD i 0) :=
      flatIndex_lt _ inC hInCLen hInCLt
    have hUnfFlat : unflatten ((List.range 4).map fun i =>
        if i == axis then (List.range' s len).length else x.shape.getD i 0)
        (flatIndex ((List.range 4).map fun i =>
          if i == axis then (List.range' s len).length else x.shape.getD i 0) inC) = inC :=
      unflatten_flatIndex _ inC hSlPos hInCLen hInCLt
    have hFlatEq : ((List.range 4).map fun i =>
        if i == axis then localAx
        else (unflatten ((List.range 4).map fun k =>
          if k == axis then (t0 :: ts).foldl (fun acc t => acc + t.shape.getD axis 0) 0 else t0.shape.getD k 0) idx).getD i 0) = inC := by
      rw [hOutSh4]
    simp only [hFlatEq, dite_eq_left hFlatLt, hUnfFlat]
    have hInCGetAx : inC.getD axis 0 = localAx := by
      change (List.map (fun i => if (i == axis) = true then localAx else
        (unflatten ((List.range 4).map fun k =>
          if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0)
        [0, 1, 2, 3]).getD axis 0 = localAx
      match axis, hAx with | 0, _ | 1, _ | 2, _ | 3, _ => simp [List.getD]
    have hFinalCoords :
        ((List.range 4).map fun i =>
          if i == axis then (List.range' s len).getD (inC.getD axis 0) 0 else inC.getD i 0) =
        ((List.range 4).map fun i =>
          if i == axis then (expandRunsList runs).getD
            ((unflatten ((List.range 4).map fun k =>
              if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD axis 0) 0
          else (unflatten ((List.range 4).map fun k =>
            if k == axis then (expandRunsList runs).length else x.shape.getD k 0) idx).getD i 0) := by
      apply List.map_congr_left
      intro i hi
      have hi4 : i < 4 := List.mem_range.mp hi
      by_cases hia : i = axis
      · subst hia
        simp only [beq_self_eq_true, ↓reduceIte, hInCGetAx, list_getD_range' s len localAx hLocLt, hExpGet]
      · simp only [beq_false_of_ne hia, Bool.false_eq_true, ↓reduceIte]
        match i, hi4 with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [inC, List.getD, hia]
    simp only [hFinalCoords]

private theorem evalWave6Gather_graph_sound :
    ∀ (target : Target) (x y : TensorVal UInt16) (xTy : TensorType) (axis : Nat)
      (runs : Array (Nat × Nat)) (env : Env UInt16),
      axis < 4 →
      runs.toList ≠ [] →
      x.shape = xTy.shape.toList →
      (∀ p ∈ runs.toList, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0) →
      evalWave6Gather4DFp16 axis (expandRunsList runs.toList) x = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave6GatherGraph target xTy axis runs (expandRunsList runs.toList).length) env = some [y] := by
  intro target x y xTy axis runs env hAx hRunsNE hxSh hBounds hEv hEnv0
  have hxInfo : x.shape.length = 4 ∧ x.shape.all (· > 0) = true := by
    unfold evalWave6Gather4DFp16 at hEv
    split at hEv
    · cases hEv
    · rename_i hNot
      simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not] at hNot
      have hAllPos : x.shape.all (· > 0) = true := by
        cases h : x.shape.all (· > 0)
        · exact absurd h hNot.2
        · rfl
      exact ⟨hNot.1.1.1, hAllPos⟩
  obtain ⟨hxLen, hxPos⟩ := hxInfo
  have hxTySz : xTy.shape.size = 4 := by rw [← Array.length_toList, ← hxSh]; exact hxLen
  have hInOk : inputShapesMatch env (#[(0, "x", xTy)] : Array (ValueId × String × TensorType)).toList = true := by
    simp [inputShapesMatch, hEnv0, hxSh]
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  unfold mkWave6GatherGraph buildAxisGatherRunsWave6Steps mkWave6StepsGraph
  have hAux := evalAxisGatherRunsAux_sound (x := x) (xTy := xTy) (axis := axis)
    (singleRun := runs.size == 1) (tagPrefix := "") (env0 := env)
    hAx hxSh hxLen hxPos runs.toList 0 #[] [] (Array.mkEmpty runs.size) 1 [] env
    (Nat.le_refl 1) rfl hEnv0 (fun _ h => by cases h)
    (fun _ h => by simp at h) (by simp [lookupAll]) hBounds
  rcases hRes : buildAxisGatherRunsAux 0 xTy.shape xTy.dtype axis (runs.size == 1) ""
      0 runs.toList #[] [] (Array.mkEmpty runs.size) 1 with ⟨steps, cache, catInps, nextId⟩
  rw [hRes] at hAux
  obtain ⟨env', hEvSteps, hCatSz, hCatLu⟩ := hAux
  have hCatSzEq : catInps.size = runs.toList.length := by
    have hEmpty : (Array.mkEmpty (α := ValueId) runs.size).size = 0 := by simp [Array.mkEmpty]
    rw [hEmpty, Nat.zero_add] at hCatSz
    exact hCatSz
  simp only [List.nil_append] at hCatLu
  dsimp only
  by_cases hOne : (catInps.size == 1) = true
  · -- Single run: either 0-node full-axis passthrough (`catInps = #[0]`) or 1-node slice (`catInps = #[1]`)
    simp only [hOne, ↓reduceIte, evalGraphOutputs, evalGraph, hInOk, hEvSteps]
    have hCatSz1 : catInps.size = 1 := by simpa using hOne
    have hRunsLen1 : runs.toList.length = 1 := hCatSzEq.symm.trans hCatSz1
    match hRL : runs.toList with
    | [(s, len)] =>
      have hp := hBounds (s, len) (by rw [hRL]; exact List.mem_cons_self ..)
      have hSlEq := evalSlice_gather_run hAx hxSh hxLen hxPos hp.1 hp.2
      rw [hRL] at hEv hCatLu
      simp only [expandRunsList, List.append_nil] at hEv
      have hSlY : evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x = some y :=
        hSlEq.trans hEv
      match hCL : catInps.toList with
      | [v0] =>
        have hCat0 : catInps[0]! = v0 := by
          have h0Lt : 0 < catInps.size := by omega
          simp [getElem!_pos catInps 0 h0Lt, ← Array.getElem_toList, hCL]
        rw [hCL, List.filterMap_cons, List.filterMap_nil, hSlY] at hCatLu
        have hEnv'v0 : env' v0 = some y := by
          unfold lookupAll at hCatLu
          cases hV : env' v0 with
          | none => simp [hV] at hCatLu
          | some w =>
            simp only [hV, lookupAll, Option.some.injEq, List.cons.injEq, and_true] at hCatLu
            rw [hCatLu]
        simp [lookupAll, hCat0, hEnv'v0]
      | [] | _ :: _ :: _ =>
        have : catInps.toList.length = 1 := by simpa using hCatSz1
        simp [hCL] at this
    | [] | _ :: _ :: _ => simp [hRL] at hRunsLen1
  · -- Multi-run (`runs.size >= 2`): emit `CoreOp.concat axis` consuming deduplicated/passthrough `catInps`
    have hOneF : (catInps.size == 1) = false := Bool.eq_false_iff.mpr hOne
    simp only [hOneF, Bool.false_eq_true, ↓reduceIte, evalGraphOutputs, evalGraph, hInOk]
    have hCat := evalConcat_gather_runs hAx hRunsNE hxSh hxLen hxPos hBounds hEv
    have hySh : y.shape = (xTy.shape.set! axis (expandRunsList runs.toList).length).toList := by
      unfold evalWave6Gather4DFp16 at hEv
      dsimp +zetaHave only at hEv
      split at hEv; · cases hEv
      split at hEv; · cases hEv
      split at hEv
      · cases hEv; rw [array_set_toList_4 hxTySz hAx, ← hxSh]
      · cases hEv
    let catStep : Wave6NodeStep := {
      suffix := ""
      op := .core (.concat axis)
      inputs := catInps
      outputs := #[(nextId, { shape := xTy.shape.set! axis (expandRunsList runs.toList).length, dtype := xTy.dtype })]
    }
    let catNode : IRNode CoreOp := {
      name := catStep.nodeName "op"
      op := .concat axis
      inputs := catInps
      outputs := #[(nextId, { shape := xTy.shape.set! axis (expandRunsList runs.toList).length, dtype := xTy.dtype })]
    }
    have hCatOp : coreFp16Sem.evalOp (.concat axis)
        (runs.toList.filterMap fun (s, len) =>
          evalSlice ((#[0, 0, 0, 0] : Array Nat).set! axis s) (xTy.shape.set! axis (s + len)) #[1, 1, 1, 1] x)
        [{ shape := xTy.shape.set! axis (expandRunsList runs.toList).length, dtype := xTy.dtype }] = some [y] := by
      show (evalConcat axis _).map (fun r => [r]) = some [y]
      rw [hCat]; rfl
    have hFMap := array_filterMap_push_some steps catStep catNode (wave6StepToCoreNode? "op") rfl
    dsimp only [catStep] at hFMap
    rw [hFMap, evalNodes_append, hEvSteps]
    dsimp only
    rw [evalNodes_cons_step rfl hCatLu hCatOp hySh]
    simp [evalNodes, lookupAll, Env.set]

private theorem planRuntimeGatherWave6_props {attrs : Array OnnxAttribute}
    {xShape idxShape : Array Nat} {rawIdx : Array Int} {allowViewOps : Bool}
    {plan : RuntimeGatherPlan}
    (hOk : planRuntimeGatherWave6 attrs xShape idxShape rawIdx allowViewOps = .ok plan) :
    plan.axis < 4 ∧
    plan.runs.toList ≠ [] ∧
    expandRunsList plan.runs.toList = plan.normIdx.toList ∧
    (∀ p ∈ plan.runs.toList, 0 < p.2 ∧ p.1 + p.2 ≤ plan.axisDim) ∧
    plan.outShape = xShape.set! plan.axis plan.normIdx.size := by
  unfold planRuntimeGatherWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk
  · rename_i c h w hxList
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    rename_i hRawNonEmpty
    have hRawPos : rawIdx.size > 0 := by
      simp only [Bool.or_eq_true, Array.isEmpty_iff, bne_iff_ne, not_or] at hRawNonEmpty
      have : rawIdx.size ≠ 0 := by intro h0; exact hRawNonEmpty.1 (Array.eq_empty_of_size_eq_zero h0)
      omega
    split at hOk; · cases hOk
    rename_i axis hAx
    have hAxLt : axis < 4 := by
      unfold normalizeGatherAxisWave6 at hAx
      dsimp +zetaHave only at hAx
      have h40 : ((4 : Nat) == 0) = false := rfl
      simp only [h40, Bool.false_eq_true, ↓reduceIte] at hAx
      let axI : Int := if attrIntWave6 attrs "axis" 0 < 0 then attrIntWave6 attrs "axis" 0 + 4 else attrIntWave6 attrs "axis" 0
      change (if (axI < 0 || axI ≥ 4) = true then _ else Except.ok axI.toNat) = (Except.ok axis : Except String Nat) at hAx
      split at hAx; · cases hAx
      rename_i hB; cases hAx
      have hB' : ¬(axI < 0) ∧ ¬(axI ≥ 4) := by simpa [Bool.or_eq_true, not_or] using hB
      omega
    split at hOk; · cases hOk
    rename_i normIdx hNorm
    unfold normalizeGatherIndicesWave6 at hNorm
    cases hNormL : normalizeGatherIndicesList xShape[axis]! axis rawIdx.toList with
    | error _ => simp [hNormL, Except.map] at hNorm
    | ok normList =>
      simp only [hNormL, Except.map, Except.ok.injEq] at hNorm
      subst hNorm
      obtain ⟨hNormLen, hNormBounds⟩ := normalizeGatherIndicesList_bounds hNormL
      split at hOk
      · rename_i hAx0
        have hAx0Eq : axis = 0 := by simpa using hAx0
        subst hAx0Eq
        split at hOk; · cases hOk
        rename_i hLen1
        cases hOk
        dsimp only
        have hLen1Eq : normList.length = 1 := by simpa [bne_iff_ne] using hLen1
        have hX0 : xShape[0]! = 1 := by
          have h0Lt : 0 < xShape.size := by simp [← Array.length_toList, hxList]
          simp [getElem!_pos xShape 0 h0Lt, ← Array.getElem_toList, hxList]
        match normList with
        | [k0] =>
          have hk0Lt : k0 < 1 := hX0 ▸ hNormBounds k0 (List.mem_cons_self ..)
          have hk0 : k0 = 0 := by omega
          subst hk0
          have hSetEq : xShape = xShape.set! 0 1 := by
            have hArr : xShape = #[1, c, h, w] := by apply Array.ext'; simpa using hxList
            rw [hArr]; rfl
          exact ⟨by omega, by simp, rfl, fun p hp => by simp at hp; subst hp; omega, hSetEq⟩
        | [] | _ :: _ :: _ => simp at hLen1Eq
      · split at hOk; · cases hOk
        split at hOk; · cases hOk
        cases hOk
        dsimp only
        have hCoal := coalesceRuns_sound normList xShape[axis]!
        have hRunsNonEmpty : (coalesceContiguousRunsWave6 normList.toArray).toList ≠ [] := by
          intro hNil
          have hExp : expandRunsList (coalesceContiguousRunsWave6 normList.toArray).toList = normList := by
            simpa [coalesceContiguousRunsWave6] using hCoal.1
          rw [hNil] at hExp
          have hLen0 : normList.length = 0 := by rw [← hExp]; rfl
          have : rawIdx.size = 0 := by simpa [Array.length_toList, hNormLen] using hLen0
          omega
        refine ⟨hAxLt, hRunsNonEmpty, ?_, ?_, rfl⟩
        · simpa [coalesceContiguousRunsWave6] using hCoal.1
        · simpa [coalesceContiguousRunsWave6] using hCoal.2 hNormBounds
  · cases hOk

/-- Frozen Spec 7: `Gather`. -/
theorem wave6_gather_sound : Vane.Spec.S_wave6_gather_sound := by
  refine ⟨gather_outShape_sound, coalesceRuns_sound,
    fun _ _ _ _ _ _ h => planRuntimeGatherWave6_props h,
    evalWave6Gather_graph_sound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 9. Frozen Spec 8: `DequantizeLinear`
-- ============================================================================

private theorem planDequantizeLinearWave6_props
    {attrs : Array OnnxAttribute} {xDims : Array Nat} {xDt : Nat}
    {sDims : Array Nat} {sLen : Nat} {zpInfo? : Option (Nat × Array Nat × Nat)}
    {plan : DequantizeLinearPlan}
    (hOk : planDequantizeLinearWave6 attrs xDims xDt sDims sLen zpInfo? = .ok plan) :
    (plan.fmt = .int8 ∨ plan.fmt = .uint8) ∧
    plan.qDType = DType.ofQuantFormat plan.fmt ∧
    plan.outShape = xDims ∧ plan.outShape.size ≥ 1 ∧
    (plan.isPerTensor = true → (sDims = #[] ∨ sDims = #[1]) ∧ sLen = 1) ∧
    (plan.isPerTensor = false → sDims = #[plan.cout] ∧ sLen = plan.cout) := by
  unfold planDequantizeLinearWave6 at hOk
  dsimp +zetaHave only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i hNotEmpty
  have hSzGe : xDims.size ≥ 1 := by
    have : xDims.size ≠ 0 := by simpa [Array.isEmpty] using hNotEmpty
    omega
  split at hOk; · cases hOk
  rename_i fmt hFmt
  have hFmtOr : fmt = .int8 ∨ fmt = .uint8 := by
    split at hFmt
    · cases hFmt; exact Or.inl rfl
    · split at hFmt
      · cases hFmt; exact Or.inr rfl
      · cases hFmt
  split at hOk; · cases hOk
  rename_i hSc
  split at hOk; · cases hOk
  cases hOk
  dsimp only
  refine ⟨hFmtOr, rfl, rfl, hSzGe, ?_, ?_⟩
  · intro hPT
    simp only [hPT, ↓reduceIte] at hSc
    split at hSc; · cases hSc
    rename_i hSLen
    simp only [Bool.or_eq_true, Array.isEmpty_iff, beq_iff_eq] at hPT
    have hEmptyOr : sDims = #[] ∨ sDims = #[1] := by
      rcases hPT with hE | h1
      · left; exact Array.eq_empty_of_size_eq_zero (by simpa using hE)
      · right; exact h1
    exact ⟨hEmptyOr, by simpa [bne_iff_ne] using hSLen⟩
  · intro hNotPT
    simp only [hNotPT, Bool.false_eq_true, ↓reduceIte] at hSc
    split at hSc; · cases hSc
    rename_i hSz1
    let axisAttr : Int := attrIntWave6 attrs "axis" 1
    let axisNorm : Int := if axisAttr < 0 then axisAttr + (xDims.size : Int) else axisAttr
    change (if (axisNorm < 0 || axisNorm >= (xDims.size : Int)) = true then _
            else if (axisNorm != 0) = true then _
            else if (sDims[0]! != xDims[0]! || sLen != xDims[0]!) = true then _
            else Except.ok ()) = (Except.ok () : Except String Unit) at hSc
    split at hSc; · cases hSc
    split at hSc; · cases hSc
    split at hSc; · cases hSc
    rename_i hEqC
    have hSz : sDims.size = 1 := by simpa [bne_iff_ne] using hSz1
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hEqC
    have hSDimsEq : sDims = #[xDims[0]!] := by
      match hL : sDims.toList with
      | [a] =>
        have hArr : sDims = #[a] := by apply Array.ext'; simpa using hL
        rw [hArr] at hEqC ⊢
        have hA0 : a = xDims[0]! := by simpa using hEqC.1
        rw [hA0]
      | [] | _ :: _ :: _ =>
        have : sDims.toList.length = 1 := by simpa using hSz
        simp [hL] at this
    exact ⟨hSDimsEq, hEqC.2⟩

/-- Frozen Spec 8: `DequantizeLinear`. -/
theorem wave6_dequantizeLinear_sound : Vane.Spec.S_wave6_dequantizeLinear_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs xDims xDt sDims sLen zpInfo? plan hOk
    exact planDequantizeLinearWave6_props hOk
  · intro fmt zb cout res hOk
    unfold expandZeroPointsWave6 at hOk
    dsimp +zetaHave only at hOk
    split at hOk
    · rename_i hSz1
      have hZbSz1 : zb.size = 1 := by simpa using hSz1
      split at hOk
      · rename_i hAll; cases hOk
        have ⟨hFmt, hRepAll⟩ := Bool.and_eq_true _ _ |>.mp hAll
        refine ⟨(fun _ h => by cases h), (fun _ => ⟨(by cases fmt <;> first | rfl | cases hFmt), ?_⟩)⟩
        intro hCoutPos
        have h0Lt : 0 < (Array.replicate cout zb[0]!).size := by simp [hCoutPos]
        have hElem0 : (Array.replicate cout zb[0]!)[0] == 0 :=
          (Array.all_eq_true.mp hRepAll) 0 h0Lt
        have hZb0 : (zb[0]! == 0) = true := by simpa using hElem0
        match hL : zb.toList with
        | [b0] =>
          have hArr : zb = #[b0] := by apply Array.ext'; simpa using hL
          rw [hArr] at hZb0 ⊢
          simpa using hZb0
        | [] | _ :: _ :: _ =>
          have : zb.toList.length = 1 := by simpa using hZbSz1
          simp [hL] at this
      · cases hOk
        exact ⟨fun _ h => by cases h; simp, fun h => (by cases h)⟩
    · split at hOk
      · rename_i hSz
        have hSzEq : zb.size = cout := by simpa using hSz
        split at hOk
        · rename_i hAll; cases hOk
          have ⟨hFmt, hZbAll⟩ := Bool.and_eq_true _ _ |>.mp hAll
          exact ⟨(fun _ h => by cases h), (fun _ => ⟨(by cases fmt <;> first | rfl | cases hFmt), fun _ => hZbAll⟩)⟩
        · cases hOk
          exact ⟨fun _ h => by cases h; exact hSzEq, fun h => (by cases h)⟩
      · cases hOk
  · intro plan qSpec baseId _
    simp [dequantizeLinearStepsWave6]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 10. Per-Op Certificates (16 Named Theorems) & Registry Completeness
-- ============================================================================

theorem verifiedOpWave6Proof_Conv : VerifiedOpWave6Proof "Conv" :=
  .conv rfl (fun _ _ _ _ _ h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := planConvWave6_props h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

theorem verifiedOpWave6Proof_ConvTranspose : VerifiedOpWave6Proof "ConvTranspose" :=
  .convTranspose rfl (fun _ _ _ _ _ _ h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := planConvTransposeWave6_props h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)

theorem verifiedOpWave6Proof_MaxPool : VerifiedOpWave6Proof "MaxPool" :=
  .localPool .max rfl (fun t a x p h => by
    obtain ⟨h1, h2, _, _, _, _, h7, _, _, _, hEv⟩ := wave6_pool_sound.1 t .max a x p h
    exact ⟨h1, h2, h7, hEv⟩)

theorem verifiedOpWave6Proof_AveragePool : VerifiedOpWave6Proof "AveragePool" :=
  .localPool .avg rfl (fun t a x p h => by
    obtain ⟨h1, h2, _, _, _, _, h7, _, _, _, hEv⟩ := wave6_pool_sound.1 t .avg a x p h
    exact ⟨h1, h2, h7, hEv⟩)

theorem verifiedOpWave6Proof_GlobalAveragePool : VerifiedOpWave6Proof "GlobalAveragePool" :=
  .globalPool false rfl (wave6_pool_sound.2.1 false)

theorem verifiedOpWave6Proof_GlobalMaxPool : VerifiedOpWave6Proof "GlobalMaxPool" :=
  .globalPool true rfl (wave6_pool_sound.2.1 true)

theorem verifiedOpWave6Proof_Gemm : VerifiedOpWave6Proof "Gemm" :=
  .gemm rfl (fun _ _ _ _ _ h => by
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := planGemmWave6_props h
    exact ⟨h1, h2, h3, h4, h5⟩)

theorem verifiedOpWave6Proof_MatMul : VerifiedOpWave6Proof "MatMul" :=
  .matMul rfl ⟨fun _ _ _ h => by
    obtain ⟨h1, h2, h3, h4, _⟩ := planStaticMatMulWave6_props h
    exact ⟨h1, h2, h3, h4⟩,
  fun a b p h => by
    obtain ⟨hCore, _, hEv⟩ := wave6_linear_sound.2.2.1 a b p h
    exact ⟨hCore, hEv⟩⟩

theorem verifiedOpWave6Proof_BatchNormalization : VerifiedOpWave6Proof "BatchNormalization" :=
  .batchNorm rfl (fun _ _ _ _ h => by
    have hP := planBatchNormWave6_props h
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩)

theorem verifiedOpWave6Proof_LayerNormalization : VerifiedOpWave6Proof "LayerNormalization" :=
  .layerNorm rfl (fun _ _ _ _ _ h => planLayerNormWave6_props h)

theorem verifiedOpWave6Proof_RMSNormalization : VerifiedOpWave6Proof "RMSNormalization" :=
  .rmsNorm false rfl (fun _ _ _ _ _ h => by
    have hP := planRmsNormWave6_props h
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1⟩)

theorem verifiedOpWave6Proof_SimplifiedLayerNormalization : VerifiedOpWave6Proof "SimplifiedLayerNormalization" :=
  .rmsNorm true rfl (fun _ _ _ _ _ h => by
    have hP := planRmsNormWave6_props h
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1⟩)

theorem verifiedOpWave6Proof_InstanceNormalization : VerifiedOpWave6Proof "InstanceNormalization" :=
  .instanceNorm rfl (fun _ _ _ _ _ h => by
    have hP := planInstanceNormWave6_props h
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun t x y outTy env hEv hEnv0 => evalWave6SpatialNorm_graph_sound t _ x y outTy env hEv hEnv0⟩)

theorem verifiedOpWave6Proof_GroupNormalization : VerifiedOpWave6Proof "GroupNormalization" :=
  .groupNorm rfl (fun _ _ _ _ _ _ h => planGroupNormWave6_props h)

theorem verifiedOpWave6Proof_Gather : VerifiedOpWave6Proof "Gather" :=
  .gather rfl (fun _ _ _ _ _ _ h => planRuntimeGatherWave6_props h)

theorem verifiedOpWave6Proof_DequantizeLinear : VerifiedOpWave6Proof "DequantizeLinear" :=
  .dequantizeLinear rfl (fun _ _ _ _ _ _ _ h => by
    have hP := planDequantizeLinearWave6_props h
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩)

/-- Frozen Spec 9: `verifiedOnnxOpsWave6` has no duplicates. -/
theorem verifiedOnnxOpsWave6_nodup : Vane.Spec.S_verifiedOnnxOpsWave6_nodup := by
  unfold S_verifiedOnnxOpsWave6_nodup; decide

/-- Frozen Spec 10: `verifiedOnnxOpsWave6` is strictly disjoint from Waves 1, 2, 3, and 4. -/
theorem verifiedOnnxOpsWave6_disjoint : Vane.Spec.S_verifiedOnnxOpsWave6_disjoint := by
  unfold S_verifiedOnnxOpsWave6_disjoint; decide

/-- Frozen Spec 11: Completeness, exact 1-family partition, and per-op soundness certificates. -/
theorem verifiedOnnxOpsWave6_complete : Vane.Spec.S_verifiedOnnxOpsWave6_complete := by
  constructor
  · intro opType h
    rcases h with h | h | h | h | h | h
    · unfold parseConvOp? at h
      split at h <;> first | (cases h; done) | decide
    · unfold parsePoolOp? at h
      split at h <;> first | (cases h; done) | decide
    · unfold parseLinearOp? at h
      split at h <;> first | (cases h; done) | decide
    · unfold parseNormOp? at h
      split at h <;> first | (cases h; done) | decide
    · unfold isVerifiedGatherOp at h
      have : opType = "Gather" := by simpa using h
      subst this; decide
    · unfold isVerifiedDequantizeLinearOp at h
      have : opType = "DequantizeLinear" := by simpa using h
      subst this; decide
  · intro opType hMem
    simp only [verifiedOnnxOpsWave6, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, verifiedOpWave6Proof_AveragePool⟩
    · exact ⟨by decide, verifiedOpWave6Proof_BatchNormalization⟩
    · exact ⟨by decide, verifiedOpWave6Proof_Conv⟩
    · exact ⟨by decide, verifiedOpWave6Proof_ConvTranspose⟩
    · exact ⟨by decide, verifiedOpWave6Proof_DequantizeLinear⟩
    · exact ⟨by decide, verifiedOpWave6Proof_Gather⟩
    · exact ⟨by decide, verifiedOpWave6Proof_Gemm⟩
    · exact ⟨by decide, verifiedOpWave6Proof_GlobalAveragePool⟩
    · exact ⟨by decide, verifiedOpWave6Proof_GlobalMaxPool⟩
    · exact ⟨by decide, verifiedOpWave6Proof_GroupNormalization⟩
    · exact ⟨by decide, verifiedOpWave6Proof_InstanceNormalization⟩
    · exact ⟨by decide, verifiedOpWave6Proof_LayerNormalization⟩
    · exact ⟨by decide, verifiedOpWave6Proof_MatMul⟩
    · exact ⟨by decide, verifiedOpWave6Proof_MaxPool⟩
    · exact ⟨by decide, verifiedOpWave6Proof_RMSNormalization⟩
    · exact ⟨by decide, verifiedOpWave6Proof_SimplifiedLayerNormalization⟩

-- ============================================================================
-- 11. Frozen Spec 12: Concrete Tensor-Level Non-Vacuity
-- ============================================================================

private theorem resolvePoolBackend_2x2 (t : Target) (k : PoolKind) :
    resolvePoolBackend { target := t, op := k, dims := { c := 2, h := 2, w := 2 }, kh := 2, kw := 2, sh := 1, sw := 1, pad := .valid, excludePad := true } =
    .ok (.pePool,
      { inp := 2, k := 2, s := 1, out := 1, padBefore := 0, padAfter := 0, used := 2, sEff := 1 },
      { inp := 2, k := 2, s := 1, out := 1, padBefore := 0, padAfter := 0, used := 2, sEff := 1 }) := by
  simp [resolvePoolBackend, poolAxisGeom, validateTensorDims, bind, Except.bind, pure, Except.pure]

/-- Frozen Spec 12: Concrete and conditional non-vacuity across all 16 Wave 6 ops, wiring each
    planner directly into its production `build*Wave6Steps` builder and `evalCoreFp16Outputs`
    where applicable (with explicit `Float`/`extractNeActOp?` kernel hypotheses on the 6
    normalization ops). -/
theorem wave6_nonvacuous : Vane.Spec.S_wave6_nonvacuous := by
  unfold S_wave6_nonvacuous
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Conv planner -> buildConv2dCoreWave6Steps
    refine ⟨({
      isConv1d := false, cin := 2, h := 2, w := 2, cout := 2, cinPerG := 2,
      kh0 := 1, kw0 := 1, dh := 1, dw := 1, effKH := 1, effKW := 1, sh := 1, sw := 1,
      group := 1, pads := #[0, 0, 0, 0], ho := 2, wo := 2, hasBias := false,
      outShape := #[1, 2, 2, 2], coreOp := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
    } : ConvPlan), rfl, ?_⟩
    dsimp only [buildConv2dCoreWave6Steps]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hConv : coreFp16Sem.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
        [{ shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 },
         { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 }]
        [{ shape := #[1, 2, 2, 2], dtype := .fp16 }] =
        some [tensorToTensorValLogical [1, 2, 2, 2] { c := 2, h := 2, w := 2 } (by decide) _] := rfl
    have hG := evalCore_wave6Step_2 (target := .h17) (nm0 := "x") (nm1 := "w") (suf := "")
      (aTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (bTy := { shape := #[2, 2, 1, 1], dtype := .fp16 })
      (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (env := Env.set (Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        1 { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 })
      rfl rfl (by simp [Env.set]) (by simp [Env.set]) hConv rfl
    rw [hG]; rfl
  · -- 2. ConvTranspose planner
    decide
  · -- 3. MaxPool planner -> buildLocalPoolWave6Steps
    refine ⟨({
      kind := .max, kh := 2, kw := 2, sh := 1, sw := 1, padMode := .valid,
      excludePad := true, outShape := #[1, 2, 1, 1], coreOp := .pool .max 2 2 1 1 .valid true
    } : LocalPoolPlan), ?_, ?_⟩
    · unfold planLocalPoolWave6 attrIntsWave6? attrIntWave6 attrStringCheckedWave2 attrWave2? normalizeAutoPadWave6
      simp [resolvePoolBackend_2x2, pure, Except.pure]
    · dsimp only [buildLocalPoolWave6Steps]
      have hPool : ∃ y, coreFp16Sem.evalOp (.pool .max 2 2 1 1 .valid true)
          [{ shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }]
          [{ shape := #[1, 2, 1, 1], dtype := .fp16 }] = some [y] ∧ y.shape = [1, 2, 1, 1] := by
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCorePoolVal,
          parseDims4DList?, parseDims4D?]
        exact ⟨_, rfl, rfl⟩
      obtain ⟨y, hPool, hYSh⟩ := hPool
      have hG := evalCore_wave6Step_1 (target := .h17) (suf := "")
        (xTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
        (outTy := { shape := #[1, 2, 1, 1], dtype := .fp16 })
        (env := Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        rfl (by simp [Env.set]) hPool hYSh
      rw [hG]; rfl
  · -- 4. AveragePool planner -> buildLocalPoolWave6Steps
    refine ⟨({
      kind := .avg, kh := 2, kw := 2, sh := 1, sw := 1, padMode := .valid,
      excludePad := true, outShape := #[1, 2, 1, 1], coreOp := .pool .avg 2 2 1 1 .valid true
    } : LocalPoolPlan), ?_, ?_⟩
    · unfold planLocalPoolWave6 attrIntsWave6? attrIntWave6 attrStringCheckedWave2 attrWave2? normalizeAutoPadWave6
      simp [resolvePoolBackend_2x2, pure, Except.pure]
    · dsimp only [buildLocalPoolWave6Steps]
      have hPool : ∃ y, coreFp16Sem.evalOp (.pool .avg 2 2 1 1 .valid true)
          [{ shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }]
          [{ shape := #[1, 2, 1, 1], dtype := .fp16 }] = some [y] ∧ y.shape = [1, 2, 1, 1] := by
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCorePoolVal,
          parseDims4DList?, parseDims4D?]
        exact ⟨_, rfl, rfl⟩
      obtain ⟨y, hPool, hYSh⟩ := hPool
      have hG := evalCore_wave6Step_1 (target := .h17) (suf := "")
        (xTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
        (outTy := { shape := #[1, 2, 1, 1], dtype := .fp16 })
        (env := Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        rfl (by simp [Env.set]) hPool hYSh
      rw [hG]; rfl
  · -- 5. GlobalAveragePool planner -> buildGlobalPoolWave6Steps
    refine ⟨{ redOp := .mean, outShape := #[1, 2, 1, 1], coreOp := .reduce .mean #[2, 3] true 0 }, rfl, ?_⟩
    dsimp only [buildGlobalPoolWave6Steps]
    have hEv : evalWave6GlobalPoolFp16 false
        { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }
        { shape := #[1, 2, 1, 1], dtype := .fp16 } =
        some (tensorToTensorValLogical [1, 2, 1, 1] { c := 2, h := 1, w := 1 } (by decide) _) := rfl
    obtain ⟨hOp, hSh⟩ := evalWave6GlobalPool_core hEv
    have hG := evalCore_wave6Step_1 (target := .h17) (suf := "")
      (xTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (outTy := { shape := #[1, 2, 1, 1], dtype := .fp16 })
      (env := Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
      rfl (by simp [Env.set]) hOp hSh
    simpa using congrArg Option.isSome hG
  · -- 6. GlobalMaxPool planner -> buildGlobalPoolWave6Steps
    refine ⟨{ redOp := .max, outShape := #[1, 2, 1, 1], coreOp := .reduce .max #[2, 3] true 0 }, rfl, ?_⟩
    dsimp only [buildGlobalPoolWave6Steps]
    have hEv : evalWave6GlobalPoolFp16 true
        { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }
        { shape := #[1, 2, 1, 1], dtype := .fp16 } =
        some (tensorToTensorValLogical [1, 2, 1, 1] { c := 2, h := 1, w := 1 } (by decide) _) := rfl
    obtain ⟨hOp, hSh⟩ := evalWave6GlobalPool_core hEv
    have hG := evalCore_wave6Step_1 (target := .h17) (suf := "")
      (xTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (outTy := { shape := #[1, 2, 1, 1], dtype := .fp16 })
      (env := Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
      rfl (by simp [Env.set]) hOp hSh
    simpa using congrArg Option.isSome hG
  · -- 7. Gemm planner -> buildGemmCoreWave6Steps
    refine ⟨({
      cin := 2, cout := 2, transB := false, alpha := 1.0, beta := 1.0, hasBias := false,
      wShape := #[2, 2, 1, 1], outShape := #[1, 2], coreOp := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
    } : GemmPlan), rfl, ?_⟩
    dsimp only [buildGemmCoreWave6Steps]
    have hConv : coreFp16Sem.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
        [{ shape := [1, 2], data := fun _ => 0x3c00 },
         { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 }]
        [{ shape := #[1, 2], dtype := .fp16 }] =
        some [tensorToTensorValLogical [1, 2] { c := 2, h := 1, w := 1 } (by decide) _] := rfl
    have hG := evalCore_wave6Step_2 (target := .h17) (nm0 := "x") (nm1 := "w") (suf := "")
      (aTy := { shape := #[1, 2], dtype := .fp16 })
      (bTy := { shape := #[2, 2, 1, 1], dtype := .fp16 })
      (outTy := { shape := #[1, 2], dtype := .fp16 })
      (env := Env.set (Env.set Env.empty 0 { shape := [1, 2], data := fun _ => 0x3c00 })
        1 { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 })
      rfl rfl (by simp [Env.set]) (by simp [Env.set]) hConv rfl
    rw [hG]; rfl
  · -- 8a. Static MatMul planner -> buildStaticMatMulCoreWave6Steps
    refine ⟨({
      cin := 2, cout := 2, wShape := #[2, 2, 1, 1], outShape := #[1, 2, 2, 2],
      coreOp := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
    } : StaticMatMulPlan), rfl, ?_⟩
    dsimp only [buildStaticMatMulCoreWave6Steps]
    have hConv : coreFp16Sem.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
        [{ shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 },
         { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 }]
        [{ shape := #[1, 2, 2, 2], dtype := .fp16 }] =
        some [tensorToTensorValLogical [1, 2, 2, 2] { c := 2, h := 2, w := 2 } (by decide) _] := rfl
    have hG := evalCore_wave6Step_2 (target := .h17) (nm0 := "x") (nm1 := "w") (suf := "")
      (aTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (bTy := { shape := #[2, 2, 1, 1], dtype := .fp16 })
      (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (env := Env.set (Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        1 { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 })
      rfl rfl (by simp [Env.set]) (by simp [Env.set]) hConv rfl
    rw [hG]; rfl
  · -- 8b. Dynamic MatMul planner -> buildDynamicMatMulWave6Steps
    refine ⟨{ outShape := #[1, 2, 2, 2], coreOp := .matmul false false f16PosOne }, rfl, ?_⟩
    dsimp only [buildDynamicMatMulWave6Steps]
    have hMM : coreFp16Sem.evalOp (.matmul false false f16PosOne)
        [{ shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 },
         { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }]
        [{ shape := #[1, 2, 2, 2], dtype := .fp16 }] =
        some [tensorToTensorValLogical [1, 2, 2, 2] { c := 2, h := 2, w := 2 } (by decide) _] := rfl
    have hG := evalCore_wave6Step_2 (target := .h17) (nm0 := "a") (nm1 := "b") (suf := "")
      (aTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (bTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (outTy := { shape := #[1, 2, 2, 2], dtype := .fp16 })
      (env := Env.set (Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        1 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
      rfl rfl (by simp [Env.set]) (by simp [Env.set]) hMM rfl
    rw [hG]; rfl
  · -- 9. BatchNormalization planner
    intro eps hEps
    unfold planBatchNormWave6 attrIntWave6 attrFloatWave2 attrWave2?
    simp [hEps, Except.isOk, Except.toBool]
  · -- 10. LayerNormalization planner
    intro eps epsBits hEps hBits
    unfold planLayerNormWave6 attrIntWave6 attrFloatWave2 attrWave2?
    have hCfg : resolveLayerNormConfig #[1, 2, 2, 2] (-1) "LayerNormalization" =
        .ok (#[3], #[1, 2, 2, 1], 3, 2) := rfl
    simp [hCfg, hEps, hBits, Except.isOk, Except.toBool]
  · -- 11. RMSNormalization planner
    intro eps epsBits hEps hBits
    unfold planRmsNormWave6 attrIntWave6 attrFloatWave2 attrWave2?
    have hAx : resolveRmsNormAxis 4 (-1) "RMSNormalization" = .ok 3 := rfl
    have hSc : isValidRmsNormScaleShape #[2] 3 2 4 = true := by
      unfold isValidRmsNormScaleShape isValidLayerNormParamShape; simp
    have hStr : toString "RMSNormalization" ++ toString " epsilon" = "RMSNormalization epsilon" := rfl
    simp [hAx, hSc, hEps, hStr, hBits, Except.isOk, Except.toBool]
  · -- 12. SimplifiedLayerNormalization planner
    intro eps epsBits hEps hBits
    unfold planRmsNormWave6 attrIntWave6 attrFloatWave2 attrWave2?
    have hAx : resolveRmsNormAxis 4 (-1) "SimplifiedLayerNormalization" = .ok 3 := rfl
    have hSc : isValidRmsNormScaleShape #[2] 3 2 4 = true := by
      unfold isValidRmsNormScaleShape isValidLayerNormParamShape; simp
    have hStr : toString "SimplifiedLayerNormalization" ++ toString " epsilon" =
        "SimplifiedLayerNormalization epsilon" := rfl
    simp [hAx, hSc, hEps, hStr, hBits, Except.isOk, Except.toBool]
  · -- 13. InstanceNormalization planner -> SpatialNorm CoreIR graph (using plan.epsBits & plan.outShape)
    intro eps epsBits rsqrtAct hEps hBits hR
    refine ⟨{ c := 2, h := 2, w := 2, epsBits := epsBits, outShape := #[1, 2, 2, 2] }, ?_, ?_⟩
    · unfold planInstanceNormWave6 isValidChannelParamShapeWave6 attrFloatWave2 attrWave2?
      simp [hEps, hBits]
    · have hSp : ∃ y, evalWave6SpatialNormFp16
          { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }
          epsBits { shape := #[1, 2, 2, 2], dtype := .fp16 } = some y := by
        unfold evalWave6SpatialNormFp16
        have hFp16F : (DType.fp16 != DType.fp16) = false := dtype_bne_fp16_false rfl
        simp only [hFp16F, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hN; simp [logicalToDims?] at hN
        · rename_i outD hO
          have hEq : outD = { c := 2, h := 2, w := 2 } := by
            have : some outD = some { c := 2, h := 2, w := 2 } := hO.symm.trans rfl
            cases this; rfl
          subst hEq
          simp only [hR]
          exact ⟨_, rfl⟩
      obtain ⟨y, hSp⟩ := hSp
      have hG := evalWave6SpatialNorm_graph_sound .h17 epsBits
        { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 } y
        { shape := #[1, 2, 2, 2], dtype := .fp16 }
        (Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
        hSp (by simp [Env.set])
      rw [hG]; rfl
  · -- 14. GroupNormalization planner
    intro eps epsBits hEps hBits
    unfold planGroupNormWave6 isValidChannelParamShapeWave6 attrFloatWave2 attrWave2?
    simp [hEps, hBits, Except.isOk, Except.toBool]
  · -- 15. Gather planner -> multi-run slice+concat CoreIR graph
    refine ⟨({
      axis := 1, axisDim := 2, normIdx := #[1, 0], runs := #[(1, 1), (0, 1)],
      isIdentityElide := false, directWAligned := false, outShape := #[1, 2, 2, 2]
    } : RuntimeGatherPlan), rfl, ?_⟩
    have hEv : evalWave6Gather4DFp16 1 (expandRunsList [(1, 1), (0, 1)])
        { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 } =
        some { shape := [1, 2, 2, 2], data := _ } := rfl
    have hG := evalWave6Gather_graph_sound .h17
      { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 } _
      { shape := #[1, 2, 2, 2], dtype := .fp16 }
      1 #[(1, 1), (0, 1)]
      (Env.set Env.empty 0 { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 })
      (by decide) (by decide) rfl
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
      hEv (by simp [Env.set])
    simpa [expandRunsList] using congrArg Option.isSome hG
  · -- 16. DequantizeLinear planner
    decide

end Vane.Proofs
