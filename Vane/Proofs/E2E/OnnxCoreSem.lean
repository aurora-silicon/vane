module

public import Vane.Spec.FrozenFusion
public import Vane.Frontend.Lower
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.Surface
import Vane.Proofs.Quant
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.ViewSimplify
import all Vane.Proofs.Fusion
import Vane.Proofs.ProofHelpers

public section

/-!
# ONNX-Exact CoreIR Semantics & Unconditional Pass Soundness (`Vane.Proofs.E2E.OnnxCoreSem`)

Defines `onnxCoreQuantSem : OpSemantics CoreOp CoreQuantScalar`, which agrees with
`coreFp16QuantSem` on all 12 non-`.lut` `CoreOp`s (and on all non-NaN inputs for `.lut`),
while preserving IEEE-754 NaN payload propagation on `.lut (.relu | .relu6 | .clip lo hi)`.

Because `onnxCoreQuantSem` is constructed via `mkCoreSemantics`, it immediately satisfies
`CoreViewLawful onnxCoreQuantSem`, giving unconditional soundness of `dce`, `viewSimplify`,
and `fuseConvActBitExactCore` for all 13 `CoreOp`s without any op-enumeration invariants.
-/

namespace Vane.Proofs.E2E

/-- Direct expansion agrees with materializing the original array, including
    the low final nibble of an odd-sized initializer. -/
theorem unpackOnnx4BitRaw_eq (raw : ByteArray) (n : Nat) :
    Vane.Spec.unpackOnnx4BitRaw raw n =
      ByteArray.mk (Array.ofFn (n := n) fun i =>
        let b := raw.get! (i.val / 2)
        ((b.toNat >>> (4 * (i.val % 2))) &&& 0x0f).toUInt8) := by
  unfold Vane.Spec.unpackOnnx4BitRaw
  rw [gatherBytes_eq]

open Vane.Pe
open Vane.IR
open Vane.Lut
open Vane.Conv
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. ONNX-Exact CoreIR Semantics (`onnxCoreQuantSem`)
-- ============================================================================

/-- Scalar activation semantics matching ONNX NaN propagation on `Relu`, `Relu6`, and `Clip`,
    and agreeing with `NeActOpDesc.eval` on all other activations and on all non-NaN inputs. -/
@[expose] def onnxNeActEval : NeActOpDesc → UInt16 → UInt16
  | .relu => onnxFp16Relu
  | .relu6 => onnxFp16Clip 0x0000 0x4600
  | .clip lo hi => onnxFp16Clip lo hi
  | op => op.eval

theorem onnxNeActEval_eq_eval_of_nonNaN (op : NeActOpDesc) (u : UInt16)
    (h : isF16NaN u = false) :
    onnxNeActEval op u = op.eval u := by
  cases op with
  | relu => exact onnxFp16Relu_eq_neRelu u h
  | relu6 =>
    simp [onnxNeActEval, onnxFp16Clip, NeActOpDesc.eval, h]
  | clip lo hi =>
    simp [onnxNeActEval, onnxFp16Clip, NeActOpDesc.eval, h]
  | copy | abs | sign | threshold _ | thresholdedRelu _
  | clampMax _ | clampMin _ | generalLut _ _ _ => rfl

/-- CoreIR fp16 compute oracle agreeing with `coreFp16EvalCompute` on every op except `.lut`,
    where it evaluates via `onnxNeActEval`. -/
@[expose] def onnxCoreEvalCompute :
    CoreOp → List (TensorVal UInt16) → List TensorType → Option (List (TensorVal UInt16))
  | .lut act, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
      | some actOp, some outD =>
        if hsh : x.shape = outTy.shape.toList then
          let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
          some [tensorToTensorValLogical outTy.shape.toList outD hOut
            (fun ch r col => onnxNeActEval actOp (tx ch r col))]
        else none
      | _, _ => none
  | op, ins, outTys => coreFp16EvalCompute op ins outTys

theorem onnxCoreEvalCompute_len :
    ∀ op ins outTys outs, onnxCoreEvalCompute op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  cases op with
  | lut act =>
    cases ins with
    | nil => dsimp only [onnxCoreEvalCompute] at h; exact coreFp16EvalCompute_len _ _ _ _ h
    | cons x xs =>
      cases xs with
      | cons _ _ => dsimp only [onnxCoreEvalCompute] at h; exact coreFp16EvalCompute_len _ _ _ _ h
      | nil =>
        cases outTys with
        | nil => dsimp only [onnxCoreEvalCompute] at h; exact coreFp16EvalCompute_len _ _ _ _ h
        | cons outTy rest =>
          cases rest with
          | cons _ _ => dsimp only [onnxCoreEvalCompute] at h; exact coreFp16EvalCompute_len _ _ _ _ h
          | nil =>
            dsimp only [onnxCoreEvalCompute] at h
            split at h
            · cases h
            · split at h
              · split at h
                · cases h; rfl
                · cases h
              · cases h
  | const _ | reshape _ | transpose _ | slice _ _ _ | concat _
  | conv _ _ _ _ _ _ _ _ | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _
  | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ | dequantize _ =>
    dsimp only [onnxCoreEvalCompute] at h
    exact coreFp16EvalCompute_len _ _ _ _ h

/-- CoreIR quantized/fp16 compute oracle agreeing with `coreFp16QuantEvalCompute` on every
    non-`.lut` op and delegating `.lut` to `onnxCoreEvalCompute`. -/
@[expose] def onnxCoreQuantEvalCompute :
    CoreOp → List (TensorVal CoreQuantScalar) → List TensorType →
    Option (List (TensorVal CoreQuantScalar))
  | .lut act, ins, outTys =>
    match unliftFp16Tensors? ins with
    | some insF16 => (onnxCoreEvalCompute (.lut act) insF16 outTys).map (·.map liftFp16Tensor)
    | none => none
  | op, ins, outTys => coreFp16QuantEvalCompute op ins outTys

theorem onnxCoreQuantEvalCompute_ne_lut (op : CoreOp)
    (ins : List (TensorVal CoreQuantScalar)) (outTys : List TensorType)
    (hNe : ∀ act, op ≠ .lut act) :
    onnxCoreQuantEvalCompute op ins outTys = coreFp16QuantEvalCompute op ins outTys := by
  cases op with
  | lut act => exact absurd rfl (hNe act)
  | const _ | reshape _ | transpose _ | slice _ _ _ | concat _
  | conv _ _ _ _ _ _ _ _ | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _
  | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ | dequantize _ => rfl

theorem onnxCoreQuantEvalCompute_len :
    ∀ op ins outTys outs, onnxCoreQuantEvalCompute op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  cases op with
  | lut act =>
    dsimp only [onnxCoreQuantEvalCompute] at h
    cases hu : unliftFp16Tensors? ins with
    | none => rw [hu] at h; cases h
    | some insF =>
      rw [hu] at h
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.length_map]
      exact onnxCoreEvalCompute_len _ _ _ _ hy
  | const _ | reshape _ | transpose _ | slice _ _ _ | concat _
  | conv _ _ _ _ _ _ _ _ | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _
  | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ | dequantize _ =>
    dsimp only [onnxCoreQuantEvalCompute] at h
    exact coreFp16QuantEvalCompute_len _ _ _ _ h

/-- ONNX-exact CoreIR `OpSemantics` over `CoreQuantScalar`. -/
@[expose] def onnxCoreQuantSem : OpSemantics CoreOp CoreQuantScalar :=
  mkCoreSemantics onnxCoreQuantEvalCompute onnxCoreQuantEvalCompute_len

theorem onnxCoreQuantSem_viewLaw : CoreViewLawful onnxCoreQuantSem :=
  mkCoreSemantics_lawful onnxCoreQuantEvalCompute onnxCoreQuantEvalCompute_len

theorem onnxCoreQuantSem_evalOp_ne_lut (op : CoreOp)
    (ins : List (TensorVal CoreQuantScalar)) (outTys : List TensorType)
    (hNe : ∀ act, op ≠ .lut act) :
    onnxCoreQuantSem.evalOp op ins outTys = coreFp16QuantSem.evalOp op ins outTys := by
  cases op with
  | lut act => exact absurd rfl (hNe act)
  | reshape _ | transpose _ | slice _ _ _ | concat _ => rfl
  | const _ | conv _ _ _ _ _ _ _ _ | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _
  | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ | dequantize _ =>
    unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
    dsimp only
    exact onnxCoreQuantEvalCompute_ne_lut _ _ _ hNe

theorem onnxCoreEvalCompute_lut_eq_of_nonNaN (act : NeActSpec) (x : TensorVal UInt16)
    (outTy : TensorType) (hNN : ∀ idx, isF16NaN (x.data idx) = false) :
    onnxCoreEvalCompute (.lut act) [x] [outTy] = coreFp16EvalCompute (.lut act) [x] [outTy] := by
  unfold onnxCoreEvalCompute coreFp16EvalCompute
  by_cases hdt : outTy.dtype != .fp16
  · simp [hdt]
  · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
    cases hExt : extractNeActOp? act with
    | none => rfl
    | some actOp =>
      split
      · rename_i a1 outD hA1 hOut
        have ha1 : a1 = actOp := (Option.some.inj hA1).symm
        subst a1
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i a2 outD' hA2 hOut'
            have ha2 : a2 = actOp := (Option.some.inj hA2).symm
            have hEq : outD' = outD := Option.some.inj (hOut'.symm.trans hOut)
            subst a2; subst outD'
            congr 2; congr 1; funext ch r col
            exact onnxNeActEval_eq_eval_of_nonNaN actOp _ (hNN _)
          · rename_i hN
            exact False.elim (hN actOp outD rfl hOut)
        · simp only [hsh, ↓reduceDIte]
          split
          · rfl
          · rfl
      · rename_i hN
        split
        · rename_i a2 outD' hA2 hOut'
          exact False.elim (hN a2 outD' hA2 hOut')
        · rfl

theorem onnxCoreQuantSem_evalOp_lut_eq_of_nonNaN (act : NeActSpec) (x : TensorVal UInt16)
    (outTy : TensorType) (hNN : ∀ idx, isF16NaN (x.data idx) = false) :
    onnxCoreQuantSem.evalOp (.lut act) [liftFp16Tensor x] [outTy] =
    coreFp16QuantSem.evalOp (.lut act) [liftFp16Tensor x] [outTy] := by
  unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
  dsimp only [onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
  have hu : unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
    simp [unliftFp16Tensors?, unliftFp16Tensor_lift]
  rw [hu]; dsimp only
  rw [onnxCoreEvalCompute_lut_eq_of_nonNaN act x outTy hNN]

-- ============================================================================
-- 2. `viewSimplify` Input Preservation
-- ============================================================================

private theorem viewSimplifyRule_preserves_inputs {Op : Type} [HasCoreOps Op]
    {r : RewriteRule Op} (hr : r ∈ viewSimplifyRules) {g g' : SSAGraph Op}
    (happ : r.apply g = some g') :
    g'.inputs = g.inputs := by
  simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · unfold ruleTransposeId at happ
    obtain ⟨idx, _, hmatch⟩ := findFirstNodeMatch_some happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleTransposeCompose at happ
    obtain ⟨idx, _, hmatch⟩ := findFirstNodeMatch_some happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · split at hmatch
          · cases hmatch; rfl
          · cases hmatch
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleReshapeId at happ
    obtain ⟨idx, _, hmatch⟩ := findFirstNodeMatch_some happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleReshapeCompose at happ
    obtain ⟨idx, _, hmatch⟩ := findFirstNodeMatch_some happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleSliceId at happ
    obtain ⟨idx, _, hmatch⟩ := findFirstNodeMatch_some happ
    split at hmatch
    · split at hmatch
      · dsimp only at hmatch
        split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch

private theorem applyFirstRule_inputs {Op : Type} {rules : List (RewriteRule Op)}
    (hPres : ∀ r ∈ rules, ∀ g g', r.apply g = some g' → g'.inputs = g.inputs)
    {g g' : SSAGraph Op} (h : applyFirstRule rules g = some g') :
    g'.inputs = g.inputs := by
  induction rules with
  | nil => cases h
  | cons r rs ih =>
    unfold applyFirstRule at h
    cases ha : r.apply g with
    | some g1 =>
      rw [ha] at h; cases h
      exact hPres r List.mem_cons_self g g' ha
    | none =>
      rw [ha] at h
      exact ih (fun r' hr' => hPres r' (List.mem_cons_of_mem _ hr')) h

private theorem applyRewrites_inputs {Op : Type} {rules : List (RewriteRule Op)}
    (hPres : ∀ r ∈ rules, ∀ g g', r.apply g = some g' → g'.inputs = g.inputs)
    (fuel : Nat) (g : SSAGraph Op) :
    (applyRewrites fuel rules g).inputs = g.inputs := by
  induction fuel generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold applyRewrites
    cases h : applyFirstRule rules g with
    | none => rfl
    | some g1 => exact (ih g1).trans (applyFirstRule_inputs hPres h)

theorem viewSimplify_inputs {Op : Type} [HasCoreOps Op] (g : SSAGraph Op) (fuel : Nat) :
    (viewSimplify g fuel).inputs = g.inputs := by
  unfold viewSimplify
  dsimp only [dce]
  exact applyRewrites_inputs (fun _ hr _ _ happ => viewSimplifyRule_preserves_inputs hr happ) _ g

-- ============================================================================
-- 3. `fuseConvActBitExactCore` Soundness under Both Semantics
-- ============================================================================

theorem ruleFuseConvActBitExact_apply_some {g g' : SSAGraph CoreOp} {P : Prop}
    (happ : ruleFuseConvActBitExact.apply g = some g')
    (k : ∀ (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (convOutTy : TensorType),
      (g.nodes[idx]'hidx).op = .lut neAct → (g.nodes[idx]'hidx).inputs.toList = [inId] →
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] →
      isBitExactConvAct neAct = true →
      neActToConvAct neAct = some convAct →
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none →
      (g.nodes[j]'hjSz).outputs.toList = [(inId, convOutTy)] → convOutTy = actOutTy →
      isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true →
      g' = rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) → P) : P := by
  unfold ruleFuseConvActBitExact at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  rw [Nat.zero_add, Array.getElem_toList] at hmatch; clear happ
  generalize hIOp : (g.nodes[idx]'hidx').op = opI at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = insI at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = outsI at hmatch
  cases opI with
  | lut neAct =>
    rcases insI with _ | ⟨inId, _ | _⟩ <;> try cases hmatch
    rcases outsI with _ | ⟨⟨actOutId, actOutTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp only at hmatch
    obtain ⟨hBitAct, hmatch⟩ := option_ite_some_none hmatch
    cases hna : neActToConvAct neAct with
    | none => rw [hna] at hmatch; cases hmatch
    | some convAct =>
      rw [hna] at hmatch; dsimp only at hmatch; obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
      cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
      | none => rw [hfp] at hmatch; cases hmatch
      | some convNd =>
        rw [hfp] at hmatch; dsimp only at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        rw [hJOut0] at hmatch; clear hfp hjLen hgetJ
        generalize hJOp : convNd.op = opJ at hmatch
        cases opJ with
        | conv kh kw sh sw pads groups hasBias act0 =>
          cases act0 with
          | none =>
            obtain ⟨hcond, heq⟩ := option_ite_some_none hmatch; simp only [Bool.and_eq_true] at hcond
            exact k idx hidx' j hjLt hjSz neAct convAct inId actOutId actOutTy
              kh kw sh sw pads groups hasBias midTy hIOp hIIn hIOut hBitAct hna
              (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJOut0) (tensorType_eq_of_beq hcond.1)
              (hgetJ'.symm ▸ hcond.2)
              (hgetJ'.symm ▸ (Option.some.inj heq).symm)
          | _ => cases hmatch
        | _ => cases hmatch
  | _ => cases hmatch

theorem ruleFuseConvActBitExact_preservesWF : ruleFuseConvActBitExact.PreservesWF := fun _ _ hwf happ =>
  ruleFuseConvActBitExact_apply_some happ fun _ hidx j hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg' =>
    hg'.symm ▸ rewriteNodeInPlace_preservesWF hwf hidx _ _ _ fun v hv =>
      allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) (hwf.defBeforeUse j hjSz v hv)

theorem fuseConvActBitExactCore_fst (g : SSAGraph CoreOp) :
    (fuseConvActBitExactCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvActBitExact] g) := by
  unfold fuseConvActBitExactCore; dsimp only; rw [applyRewritesCounted_fst]

theorem wellFormed_fuseConvActBitExactCore (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    WellFormed (fuseConvActBitExactCore g).1 := by
  rw [fuseConvActBitExactCore_fst]
  exact wellFormed_dce _ (applyRewrites_preservesWF (g.nodes.size + 1) [ruleFuseConvActBitExact]
    (fun _ h => List.mem_singleton.mp h ▸ ruleFuseConvActBitExact_preservesWF) g hwf)

theorem fuseConvActBitExactCore_inputs (g : SSAGraph CoreOp) :
    (fuseConvActBitExactCore g).1.inputs = g.inputs := by
  rw [fuseConvActBitExactCore_fst]
  dsimp only [dce]
  refine applyRewrites_inputs (fun r hr g0 g1 happ => ?_) _ g
  rcases List.mem_singleton.mp hr with rfl
  exact ruleFuseConvActBitExact_apply_some happ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg1 => by
    rw [hg1]; rfl

private theorem evalCoreConvVal_none_nonNaN
    {kh kw sy sx : Nat} {pads : Array Nat} {groups : Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    {c : TensorVal UInt16} {outTy : TensorType}
    (hConv : evalCoreConvVal kh kw sy sx pads groups .none x w b? outTy = some [c]) :
    ∀ idx, isF16NaN (c.data idx) = false := by
  unfold evalCoreConvVal at hConv
  obtain ⟨_, hConv⟩ := option_ite_none_some hConv
  obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
  simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
  cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
  | none => rw [hGeom] at hConv; cases hConv
  | some geom =>
    rcases geom with ⟨pt, pl, isDw⟩
    rw [hGeom] at hConv; dsimp only at hConv
    obtain ⟨_, hConv⟩ := option_ite_some_none hConv
    simp only [effectiveConvBias?, ConvActDesc.inputShift?, ConvActDesc.eval,
      Option.some.injEq, List.cons.injEq, and_true] at hConv
    subst hConv
    intro idx
    exact isF16NaN_false_of_neNorm (Fp16Helpers.neNorm_q15ToFp16 _)

private theorem evalCoreConvQuantVal_none_fp16_nonNaN
    {kh kw sy sx : Nat} {pads : Array Nat} {groups : Nat}
    {x : TensorVal UInt16} {w : TensorVal CoreQuantScalar} {b? : Option (TensorVal UInt16)}
    {c : TensorVal CoreQuantScalar} {outTy : TensorType}
    (hConv : evalCoreConvQuantVal kh kw sy sx pads groups .none x w b? outTy = some [c]) :
    ∃ cF : TensorVal UInt16, c = liftFp16Tensor cF ∧ ∀ idx, isF16NaN (cF.data idx) = false := by
  unfold evalCoreConvQuantVal at hConv
  obtain ⟨_, hConv⟩ := option_ite_none_some hConv
  obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
  simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
  cases hGeom : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
  | none => rw [hGeom] at hConv; cases hConv
  | some g3 =>
    rcases g3 with ⟨pt, pl, isDw⟩
    cases isDw with
    | true => rw [hGeom] at hConv; cases hConv
    | false =>
      rw [hGeom] at hConv; dsimp only at hConv
      obtain ⟨_, hConv⟩ := option_ite_some_none hConv
      obtain ⟨outT, hOutT, hCEq⟩ := Option.map_eq_some_iff.mp hConv
      have hC : c = liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outD hOut outT) :=
        (List.cons.inj hCEq).1.symm
      obtain ⟨_, hValidOut⟩ := evalCoreConvQuantOutTensor_act_and_valid (act := .none) hOutT
        (fun hPos => by cases w.data ⟨0, hPos⟩ <;> trivial)
      exact ⟨tensorToTensorValLogical outTy.shape.toList outD hOut outT, hC,
        fun idx => isF16NaN_false_of_neNorm (hValidOut _ _ _)⟩

private theorem onnxCoreQuant_fallback_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
    {outTys : List TensorType} {qv : TensorVal CoreQuantScalar}
    (hMem : qv ∈ outs)
    (h : (match unliftFp16Tensors? ins with
          | some insF16 => (onnxCoreEvalCompute op insF16 outTys).map (·.map liftFp16Tensor)
          | none => none) = some outs) :
    ∃ tF : TensorVal UInt16, qv = liftFp16Tensor tF := by
  cases hu : unliftFp16Tensors? ins with
  | none => rw [hu] at h; cases h
  | some insF =>
    rw [hu] at h
    obtain ⟨ys, _, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨tF, rfl⟩

private theorem evalNodes_nonQuantCarrier_fp16_onnx {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes onnxCoreQuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar) (fuel : Nat),
        idx + 1 ≤ fuel → v ∈ g.allDefinedIdsBefore idx → envIdx v = some qv →
        isQuantWeightCarrierCore fuel g v = false → ∃ tF16 : TensorVal UInt16, qv = liftFp16Tensor tF16 := by
  intro idx; induction idx with
  | zero =>
    intro _ envIdx hev v qv _ _ _ hEnv _
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev; unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => rw [h0] at hEnv; cases hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; exact ⟨tF, hEnv.symm⟩
  | succ k ih =>
    intro hkLe envNext hev v qv fuel hFuel hvDef hEnv hNotQ
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, hlu, hop, hSm, rfl⟩ := evalNodes_take_succ_elim onnxCoreQuantSem hkLt hev
    let nd := g.nodes[k]
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv fuel (Nat.le_trans (Nat.le_succ _) hFuel)
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hNotQ
    · have hProd : findProducerNode? g.nodes.toList v = some nd := findProducerNode?_at_k hwf hkLt hIsOut
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
      | succ fuel' =>
        unfold isQuantWeightCarrierCore at hNotQ; rw [hProd] at hNotQ
        have hInsFp16 : (nd.inputs.any (isQuantWeightCarrierCore fuel' g) = false) →
            ∀ t ∈ ins, ∃ tF, t = liftFp16Tensor tF := fun hAny t ht =>
          lookupAll_forall_mem hlu (fun u hu x hx => ih (Nat.le_of_lt hkLt) envPre hevPre u x fuel'
            (Nat.le_of_succ_le_succ hFuel) (hwf.defBeforeUse k hkLt u hu) hx (by
              cases hq : isQuantWeightCarrierCore fuel' g u with
              | false => rfl
              | true =>
                have hT : nd.inputs.any (isQuantWeightCarrierCore fuel' g) = true := by
                  rw [← Array.any_toList, List.any_eq_true]; exact ⟨u, hu, hq⟩
                rw [hT] at hAny; cases hAny)) t ht
        cases hOp : (g.nodes[k]'hkLt).op with
        | lut act =>
          rw [hOp] at hop
          exact onnxCoreQuant_fallback_fp16 hMemOut hop
        | const payload =>
          cases payload with
          | quant _ => dsimp only [nd] at hNotQ; rw [hOp] at hNotQ; cases hNotQ
          | f32 _ | fp16 _ =>
            rw [hOp, onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
            exact coreFp16Quant_fallback_fp16 hMemOut hop
        | dequantize _ => dsimp only [nd] at hNotQ; rw [hOp] at hNotQ; cases hNotQ
        | reshape targetShape =>
          simp only [nd, hOp] at hNotQ hop
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          exact coreFp16Quant_unary_fp16 (f := evalReshape targetShape) (fF := evalReshape targetShape)
            hMemOut (hInsFp16 hNotQ) (evalReshape_lift targetShape) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
        | transpose perm =>
          simp only [nd, hOp] at hNotQ hop
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          exact coreFp16Quant_unary_fp16 (f := evalTranspose perm) (fF := evalTranspose perm)
            hMemOut (hInsFp16 hNotQ) (evalTranspose_lift perm) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
        | slice b e s =>
          simp only [nd, hOp] at hNotQ hop
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          exact coreFp16Quant_unary_fp16 (f := evalSlice b e s) (fF := evalSlice b e s)
            hMemOut (hInsFp16 hNotQ) (evalSlice_lift b e s) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
        | concat axis =>
          simp only [nd, hOp] at hNotQ hop
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          unfold coreFp16QuantSem mkCoreSemantics at hop; dsimp only at hop
          rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨_, _ | _⟩ <;> rw [hOT] at hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
          · dsimp only at hop; obtain ⟨insF, rfl⟩ := exists_map_liftFp16 (hInsFp16 hNotQ); rw [evalConcat_lift] at hop
            obtain ⟨out, hC, rfl⟩ := Option.map_eq_some_iff.mp hop; obtain ⟨outF, _, rfl⟩ := Option.map_eq_some_iff.mp hC
            rcases List.mem_singleton.mp hMemOut with rfl; exact ⟨outF, rfl⟩
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
        | conv kh kw sh sw pads groups hasBias act =>
          rw [hOp, onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hop; dsimp only at hop
          rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨outTy, _ | _⟩ <;> rw [hOT] at hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
          · have hDisp : ∀ {xF : TensorVal UInt16} {w : TensorVal CoreQuantScalar} {b? : Option (TensorVal UInt16)},
                (match unliftFp16Tensor? w with
                 | some wF => (evalCoreConvVal kh kw sh sw pads groups act xF wF b? outTy).map (·.map liftFp16Tensor)
                 | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF w b? outTy) = some outs →
                ∃ tF, qv = liftFp16Tensor tF := by
              intro xF w b? hD; cases hw : unliftFp16Tensor? w with
              | some wF =>
                rw [hw] at hD; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hD
                obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMemOut; exact ⟨tF, rfl⟩
              | none => rw [hw] at hD; exact evalCoreConvQuantVal_all_fp16 hMemOut hD
            rcases ins with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hop
            · dsimp only at hop; cases hasBias with
              | true => simp only [↓reduceIte] at hop; cases hop
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hop
                cases hx : unliftFp16Tensor? x with
                | none => rw [hx] at hop; cases hop
                | some xF => rw [hx] at hop; exact hDisp hop
            · dsimp only at hop; cases hasBias with
              | false => simp only [Bool.not_false, ↓reduceIte] at hop; cases hop
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hop
                cases hx : unliftFp16Tensor? x with
                | none => rw [hx] at hop; cases hop
                | some xF =>
                  cases hb : unliftFp16Tensor? b with
                  | none => rw [hx, hb] at hop; cases hop
                  | some bF => rw [hx, hb] at hop; exact hDisp hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
        | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ =>
          rw [hOp, onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          exact coreFp16Quant_fallback_fp16 hMemOut hop

private theorem evalNodes_directPalWeight_notDeqInt_onnx {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes onnxCoreQuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar),
        v ∈ g.allDefinedIdsBefore idx →
        envIdx v = some qv →
        isDirectPalWeightCore g v = true →
        ∀ (hPos : 0 < shapeProd qv.shape),
          match qv.data ⟨0, hPos⟩ with
          | .deqInt _ _ _ _ _ _ => False
          | _ => True := by
  intro idx
  induction idx with
  | zero =>
    intro _ envIdx hev v qv _ hEnv _ hPos
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev
    unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => rw [h0] at hEnv; cases hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; subst hEnv; trivial
  | succ k ih =>
    intro hkLe envNext hev v qv hvDef hEnv hPal hPos
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, _, hop, hSm, rfl⟩ := evalNodes_take_succ_elim onnxCoreQuantSem hkLt hev
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hPal hPos
    · unfold isDirectPalWeightCore at hPal; rw [findProducerNode?_at_k hwf hkLt hIsOut] at hPal; dsimp only at hPal
      cases hOp : (g.nodes[k]'hkLt).op with
      | const payload =>
        cases payload with
        | quant q =>
          rw [hOp, onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
          exact coreFp16QuantEvalCompute_constQuant_notDeqInt q _ _ _ hop qv hMemOut hPos
        | f32 _ | fp16 _ => rw [hOp] at hPal; cases hPal
      | dequantize fmt =>
        simp only [hOp] at hPal
        rw [hOp, onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hop
        exact coreFp16QuantEvalCompute_deqPal_notDeqInt fmt _ _ _ hPal hop qv hMemOut hPos
      | _ => rw [hOp] at hPal; cases hPal

theorem convAct_rewriteInPlace_bitExact_onnxCoreQuantSem {g : SSAGraph CoreOp}
    (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {j : Nat} (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {neAct : NeActSpec} {convAct : ConvActivation} {inId actOutId : ValueId} {actOutTy : TensorType}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    (hIOp : (g.nodes[idx]'hidx).op = .lut neAct)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)])
    (hna : neActToConvAct neAct = some convAct)
    (hBitAct : isBitExactConvAct neAct = true)
    (hJOp : (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none)
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)])
    (hLegal : isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs onnxCoreQuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs onnxCoreQuantSem
        (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
          (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name))
        (liftFp16Env env) = some qOuts := by
  intro env qOuts hqOuts
  refine rewriteNodeInPlace_preservesSem_at onnxCoreQuantSem hwf hidx
    (.conv kh kw sh sw pads groups hasBias convAct)
    (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) (liftFp16Env env)
    (fun envIdx envAfter _ hevPre hevI => ?_) qOuts hqOuts
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j onnxCoreQuantSem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; rw [← hluI] at hopI
  have hWQuantSup : ∀ (w : TensorVal CoreQuantScalar) (wId : ValueId),
      (g.nodes[j]'hjSz).inputs[1]? = some wId → envIdx wId = some w → unliftFp16Tensor? w = none →
      ∀ actDesc, extractConvAct? convAct = some actDesc → ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with
        | .deqPal _ _ _ => actDesc.quantSupported true = true
        | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true
        | _ => True := by
    intro w wId hwId hEnvW hwNone actDesc hExtA hPos
    have hwDefIdx : wId ∈ g.allDefinedIdsBefore idx := by
      simp only [Array.getElem?_eq_some_iff] at hwId
      exact defBeforeUse_of_lt hwf hjLt hjSz
        (hwId.2 ▸ List.getElem_mem (l := (g.nodes[j]'hjSz).inputs.toList) (by rw [Array.length_toList]; exact hwId.1))
    unfold isConvActQuantLegalCore at hLegal
    cases hIsQ : isConvQuantWeightCore g (g.nodes[j]'hjSz) with
    | false =>
      unfold isConvQuantWeightCore at hIsQ; rw [hwId] at hIsQ
      obtain ⟨wF, hwLift⟩ := evalNodes_nonQuantCarrier_fp16_onnx hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w
        (g.nodes.size + 1) (Nat.succ_le_succ (Nat.le_of_lt hidx)) hwDefIdx hEnvW hIsQ
      rw [hwLift, unliftFp16Tensor_lift] at hwNone; cases hwNone
    | true =>
      simp only [hIsQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLegal
      cases convAct with
      | none | relu => cases hExtA; cases w.data ⟨0, hPos⟩ <;> trivial
      | lut lspec =>
        simp only [hwId] at hLegal
        cases hPal : isDirectPalWeightCore g wId with
        | true =>
          simp only [hPal, ↓reduceIte] at hLegal
          have hNotInt := evalNodes_directPalWeight_notDeqInt_onnx hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w hwDefIdx hEnvW hPal hPos
          cases hw0 : w.data ⟨0, hPos⟩ with
          | deqPal _ _ _ => exact quantSupported_of_quantFormatSupportsLut (isPal := true) hExtA hLegal
          | deqInt _ _ _ _ _ _ => rw [hw0] at hNotInt; exact False.elim hNotInt
          | _ => trivial
        | false =>
          simp only [hPal, Bool.false_eq_true, ↓reduceIte] at hLegal
          have hSupF := quantSupported_of_quantFormatSupportsLut (isPal := false) hExtA hLegal
          have hSupT : actDesc.quantSupported true = true := by
            cases actDesc with
            | none | relu => rfl
            | lut _ => simp only [ConvActDesc.quantSupported, Bool.and_eq_true] at hSupF ⊢; exact ⟨hSupF.1, rfl⟩
          cases w.data ⟨0, hPos⟩ <;> first | exact hSupT | exact hSupF | trivial
  have hDisp : ∀ (xF : TensorVal UInt16) (w : TensorVal CoreQuantScalar) (bF? : Option (TensorVal UInt16))
      (hW : ∃ wId, (g.nodes[j]'hjSz).inputs[1]? = some wId ∧ envIdx wId = some w),
      (match unliftFp16Tensor? w with
       | some wF => (evalCoreConvVal kh kw sh sw pads groups .none xF wF bF? actOutTy).map (·.map liftFp16Tensor)
       | none => evalCoreConvQuantVal kh kw sh sw pads groups .none xF w bF? actOutTy) = some [c] →
      (match unliftFp16Tensor? w with
       | some wF => (evalCoreConvVal kh kw sh sw pads groups convAct xF wF bF? actOutTy).map (·.map liftFp16Tensor)
       | none => evalCoreConvQuantVal kh kw sh sw pads groups convAct xF w bF? actOutTy) = some [y] := by
    intro xF w bF? ⟨wId, hwId, hEnvW⟩ hD
    cases hw : unliftFp16Tensor? w with
    | some wF =>
      simp only [hw] at hD ⊢; obtain ⟨csF, hcsF, hmap⟩ := Option.map_eq_some_iff.mp hD
      rcases csF with _ | ⟨cF, _ | _⟩
      · cases hmap
      · have hCEq : liftFp16Tensor cF = c := (List.cons.inj hmap).1
        have hLutCore : coreFp16QuantSem.evalOp (.lut neAct) [liftFp16Tensor cF] [actOutTy] = some [y] := by
          rw [← onnxCoreQuantSem_evalOp_lut_eq_of_nonNaN neAct cF actOutTy (evalCoreConvVal_none_nonNaN hcsF)]
          exact hCEq.symm ▸ hopI
        obtain ⟨yF, rfl, hActF⟩ := coreFp16Quant_lut_lift_elim hLutCore
        exact congrArg (Option.map (List.map liftFp16Tensor))
          (evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct xF wF bF? cF yF actOutTy hna hBitAct hcsF hActF)
      · cases hmap
    | none =>
      simp only [hw] at hD ⊢
      obtain ⟨cF, hCLift, hCNN⟩ := evalCoreConvQuantVal_none_fp16_nonNaN hD
      have hLutCore : coreFp16QuantSem.evalOp (.lut neAct) [c] [actOutTy] = some [y] := by
        rw [hCLift, ← onnxCoreQuantSem_evalOp_lut_eq_of_nonNaN neAct cF actOutTy hCNN, ← hCLift]
        exact hopI
      exact evalCoreConvQuantVal_bitExact_act kh kw sh sw pads groups neAct convAct xF w bF? c y actOutTy actOutTy
        hna hBitAct rfl hD hLutCore (hWQuantSup w wId hwId hEnvW hw)
  rw [hAfterEq]; refine evalNode_singleOut_intro hIOut hluJ ?_ hsmI
  rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ (fun _ h => by cases h)] at hopJ ⊢
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hopJ ⊢; dsimp only at hopJ ⊢
  rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hopJ
  · dsimp only at hopJ ⊢; cases hasBias with
    | true => simp only [↓reduceIte] at hopJ; cases hopJ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
      cases hx : unliftFp16Tensor? x with
      | none => rw [hx] at hopJ; cases hopJ
      | some xF =>
        simp only [hx] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
        exact hDisp xF w none ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ
  · dsimp only at hopJ ⊢; cases hasBias with
    | false => simp only [Bool.not_false, ↓reduceIte] at hopJ; cases hopJ
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
      cases hx : unliftFp16Tensor? x with
      | none => rw [hx] at hopJ; cases hopJ
      | some xF =>
        cases hb : unliftFp16Tensor? b with
        | none => rw [hx, hb] at hopJ; cases hopJ
        | some bF =>
          simp only [hx, hb] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
          exact hDisp xF w (some bF) ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ

private theorem applyRewrites_fuseConvActBitExact_sem
    (sem : OpSemantics CoreOp CoreQuantScalar)
    (hStepAll : ∀ (g : SSAGraph CoreOp), WellFormed g → ∀ (idx : Nat) (hidx : idx < g.nodes.size)
      (j : Nat), j < idx → ∀ (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool),
      (g.nodes[idx]'hidx).op = .lut neAct → (g.nodes[idx]'hidx).inputs.toList = [inId] →
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] →
      neActToConvAct neAct = some convAct → isBitExactConvAct neAct = true →
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none →
      (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)] →
      isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true →
      ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
        evalGraphOutputs sem g (liftFp16Env env) = some qOuts →
        evalGraphOutputs sem
          (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
            (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name))
          (liftFp16Env env) = some qOuts)
    (fuel : Nat) (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    WellFormed (applyRewrites fuel [ruleFuseConvActBitExact] g) ∧
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs sem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs sem (applyRewrites fuel [ruleFuseConvActBitExact] g)
        (liftFp16Env env) = some qOuts := by
  induction fuel generalizing g with
  | zero => exact ⟨hwf, fun _ _ h => h⟩
  | succ k ih =>
    unfold applyRewrites applyFirstRule
    cases hApp : ruleFuseConvActBitExact.apply g with
    | none => exact ⟨hwf, fun _ _ h => h⟩
    | some g1 =>
      have hwf1 : WellFormed g1 := ruleFuseConvActBitExact_preservesWF g g1 hwf hApp
      have hStep : ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
          evalGraphOutputs sem g (liftFp16Env env) = some qOuts →
          evalGraphOutputs sem g1 (liftFp16Env env) = some qOuts :=
        ruleFuseConvActBitExact_apply_some hApp fun _ hidx _ hjLt hjSz _ _ _ _ _
            _ _ _ _ _ _ _ _ hIOp hIIn hIOut hBitAct hna hJOp hJOut hTyEq hLegal hg1 => by
          rw [hg1]
          exact hStepAll g hwf _ hidx _ hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ hIOp hIIn hIOut hna hBitAct hJOp (hTyEq ▸ hJOut) hLegal
      obtain ⟨hwf2, hSem2⟩ := ih g1 hwf1
      exact ⟨hwf2, fun env outs hout => hSem2 env outs (hStep env outs hout)⟩

theorem fuseConvActBitExactCore_bitExact_onnxCoreQuantSem
    (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs onnxCoreQuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs onnxCoreQuantSem (fuseConvActBitExactCore g).1 (liftFp16Env env) = some qOuts := by
  rw [fuseConvActBitExactCore_fst]
  obtain ⟨hwf1, hSem1⟩ := applyRewrites_fuseConvActBitExact_sem onnxCoreQuantSem
    (fun _ hwf' _ hidx _ hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal =>
      convAct_rewriteInPlace_bitExact_onnxCoreQuantSem hwf' hidx hjLt hjSz hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal)
    (g.nodes.size + 1) g hwf
  exact fun env outs hout => evalGraph_dce onnxCoreQuantSem _ hwf1 (liftFp16Env env) outs (hSem1 env outs hout)

theorem fuseConvActBitExactCore_bitExact_coreFp16QuantSem
    (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (fuseConvActBitExactCore g).1 (liftFp16Env env) = some qOuts := by
  rw [fuseConvActBitExactCore_fst]
  obtain ⟨hwf1, hSem1⟩ := applyRewrites_fuseConvActBitExact_sem coreFp16QuantSem
    (fun _ hwf' _ hidx _ hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal =>
      Vane.Proofs.convAct_rewriteInPlace_bitExact_quant_sem hwf' hidx hjLt hjSz hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal)
    (g.nodes.size + 1) g hwf
  exact fun env outs hout => evalGraph_dce coreFp16QuantSem _ hwf1 (liftFp16Env env) outs (hSem1 env outs hout)

theorem fuseMatmulTransposeBitExactLoop_bitExact_onnxCoreQuantSem
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines onnxCoreQuantSem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 :=
  Vane.Proofs.fuseMatmulTransposeBitExactLoop_bitExact_of_quant onnxCoreQuantSem
    (fun hOp => by
      unfold onnxCoreQuantSem mkCoreSemantics at hOp; dsimp only at hOp
      obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp
      cases (List.cons.inj hEq).1; exact h1)
    (fun trA trB scaleBits a b outTy =>
      onnxCoreQuantSem_evalOp_ne_lut (.matmul trA trB scaleBits) [a, b] [outTy] (fun _ h => by cases h))
    fuel g acc hwf

end Vane.Proofs.E2E
