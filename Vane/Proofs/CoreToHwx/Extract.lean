module

import Vane.Proofs.CoreToHwx.Extract.Helpers
public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.CoreToHwx.Extract.Fp16Elem
import Vane.Proofs.CoreToHwx.Extract.Fp16Conv
import Vane.Proofs.CoreToHwx.Extract.Fp16Pool
import Vane.Proofs.CoreToHwx.Extract.Fp16SliceConcat
import Vane.Proofs.CoreToHwx.Extract.Fp16LayoutMatmul
import Vane.Proofs.CoreToHwx.Extract.Quant
import Vane.Proofs.CoreToHwx.Extract.QuantSteps
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.ProofHelpers

public section

/-!
# CoreIR Extraction Soundness (`extractCoreDagNode_step`, `evalCoreNodes_quant_satisfies`)

Proves that extracting `DagAneNode`s from a CoreIR `SSAGraph` preserves exact fp16 semantics
under `coreFp16Sem`.

The supporting lemmas live in the `Vane.Proofs.CoreToHwx.Extract.*` submodules; the public
theorems are kept here so downstream modules need no changes.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

theorem evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor {kh kw pt pl : Nat} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar} {qWeights : QuantConvWeights} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw) (hQW : qWeights.Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)), w.data i = deqWeightAt inD.c kh kw qWeights i.val)
    (hBiasOk : neConvQuantBiasOk qWeights outD.c bWords? = true) (hActSup : act.quantSupported qWeights.isPalette = true) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      evalNeConvQuantTensor inD outD kh kw pt pl qWeights bWords? act tx := by
  cases qWeights with
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? => exact evalCoreConvQuantOutTensor_int_eq hPos hQW hWSh hWData hBiasOk hActSup
  | pal wWidth pal codes =>
    have hNW : shapeProd w.shape = outD.c * inD.c * (kh * kw) := by rw [hWSh]; simp only [shapeProd, Nat.mul_one, Nat.mul_assoc]
    have hNWPos : 0 < shapeProd w.shape := by rw [hNW]; exact Nat.mul_pos (Nat.mul_pos hPos.1 hPos.2.1) (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
    have hSkipB : ∀ (x : Option (Tensor UInt16 outD)),
        (if !(match (generalizing := false) bWords? with | none => true | some bs => bs.all f16IsFinite) then none else x) = x := fun x => by
      cases hb : bWords? with
      | none => rfl | some bs => rw [hb] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; simp only [band_r (band_l hBiasOk), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold evalCoreConvQuantOutTensor? evalNeConvQuantTensor; dsimp only; refine (hSkipB _).trans ?_; rw [dite_t hNWPos]
    dsimp only [deqWeightAt] at hWData; rcases hQW with ⟨hWW, hPalSz, hPalFin, hCodesSz, hCodesLt⟩
    rw [hWData ⟨0, hNWPos⟩]; dsimp only
    have hFmtV : (Vane.Quant.QuantFormat.pal wWidth).isValid = true := by rcases hWW with rfl | rfl | rfl | rfl | rfl <;> rfl
    dsimp only [QuantConvWeights.isPalette] at hActSup
    refine (ite_f ?_).trans ?_
    · intro hBad; simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true', hFmtV, Bool.true_and, List.all_eq_false] at hBad
      rcases hBad with ⟨i, hi, hBadI⟩; rw [List.mem_range] at hi
      simp only [hi, ↓reduceDIte, hWData ⟨i, hi⟩, beq_self_eq_true, Bool.true_and] at hBadI
      have hiC : i < codes.size := hCodesSz.symm ▸ hNW ▸ hi; rw [Array.all_eq_true] at hCodesLt hPalFin
      have hLt : (codes[i]'hiC).toNat < pal.size := of_decide_eq_true (hCodesLt i hiC)
      rw [show codes.getD i 0 = codes[i]'hiC by simp only [Array.getD, hiC, ↓reduceDIte]; rfl] at hBadI
      rw [show pal.getD (codes[i]'hiC).toNat 0x0000 = pal[(codes[i]'hiC).toNat]'hLt by simp only [Array.getD, hLt, ↓reduceDIte]; rfl] at hBadI
      exact False.elim (hBadI (hPalFin _ hLt))
    apply congrArg some; funext ch r col; apply congrArg act.eval
    refine evalNeConvPixel_congr rfl (fun ci hci tp htp _ => ?_) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl)
    have hlt : (ch.val * inD.c + ci) * (kh * kw) + tp < shapeProd w.shape := by rw [hWSh]; exact conv_weight_idx_lt ch.isLt hci htp
    simp only [hlt, ↓reduceDIte, hWData ⟨_, hlt⟩]

theorem extractQuantConvWeights?_valid {q : Vane.Quant.QuantWeightSpec} {cout cin taps : Nat} {qw : QuantConvWeights}
    (h : extractQuantConvWeights? q cout cin taps = some qw) : qw.Valid cout cin taps := by
  unfold extractQuantConvWeights? at h; obtain ⟨hV, h⟩ := option_ite_none_some h
  have hFmtV : q.format.isValid = true := eq_true_of_not_eq_false (bor_l hV)
  have hSz : q.codes.size = cout * cin * taps := eq_of_bne_false (bor_r hV)
  by_cases hPal : q.format.isPalette = true
  · rw [ite_t hPal] at h; obtain ⟨hCond, h⟩ := option_ite_some_none h; cases Option.some.inj h
    obtain ⟨_, hPalSzSh, hPalFin, hCodesLt⟩ := band4 hCond; have hPalSzSh := beq_iff_eq.mp hPalSzSh
    have hWW : q.format.wWidth = 1 ∨ q.format.wWidth = 2 ∨ q.format.wWidth = 4 ∨ q.format.wWidth = 6 ∨ q.format.wWidth = 8 := by
      cases hf : q.format with
      | int8 | uint8 | int4 | uint4 => rw [hf] at hPal; cases hPal
      | pal b =>
        simp only [hf, Vane.Quant.QuantFormat.isValid, Bool.or_eq_true, beq_iff_eq] at hFmtV
        dsimp only [Vane.Quant.QuantFormat.wWidth]
        rcases hFmtV with (((h1 | h2) | h4) | h6) | h8
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
    refine ⟨hWW, hPalSzSh, hPalFin, hSz, ?_⟩; rw [Array.all_eq_true] at hCodesLt ⊢; intro i hi; rw [hPalSzSh]; exact hCodesLt i hi
  · rw [ite_f hPal] at h; obtain ⟨hInt, h⟩ := option_ite_some_none h
    obtain ⟨hCond, h⟩ := option_ite_some_none h; cases Option.some.inj h; unfold quantIntValidCond at hCond
    obtain ⟨h2, hScFin, hFbs, hZp⟩ := band4 (band_l hCond)
    have hScSz : q.storedScales.size = 1 ∨ q.storedScales.size = cout := by
      have hScSzB := band_r h2; simp only [Bool.or_eq_true, beq_iff_eq] at hScSzB; exact hScSzB
    have hWK : isIntegerWeightKind q.format.wKind = true := by
      cases hf : q.format with | int8 | uint8 | int4 | uint4 => rfl | pal _ => rw [hf] at hInt; cases hInt
    have hNormSz : (match q.format with | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f) | _ => q.codes.data).size = cout * cin * taps := by
      have hD : q.codes.data.size = cout * cin * taps := hSz; cases q.format <;> simp only [Array.size_map] <;> exact hD
    exact ⟨hWK, hNormSz, hScSz, hScFin, of_decide_eq_true (band_r (band_l h2)),
      (fun zps hz => by rw [hz] at hZp; exact beq_iff_eq.mp (band_l hZp)),
      (fun fbs hf => by rw [hf] at hFbs; exact of_decide_eq_true hFbs)⟩


section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


private theorem extractCoreQuantConst_step {ctx : StepCtx} {res : CoreExtractResult}
    {q : Vane.Quant.QuantWeightSpec}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv)
    (hOutLt : outId < ctx.synthBase)
    (hPre : StepPre ctx)
    (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    QuantStepPost ctx qEnv qEnv' res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hext1⟩ := fresh_guard_some ctx.sEnv ctx.constEnv ctx.mat outId hext; clear hext
  obtain ⟨hCond, hext2⟩ := option_ite_none_some hext1; clear hext1
  have hInNil : ins = [] := array_toList_nil_of_isEmpty (eq_true_of_not_eq_false (bor_l (bor_l hCond)))
  have hPosDims : outTy.hasPositiveDims = true := eq_true_of_not_eq_false (bor_r (bor_l hCond))
  have hDtF : (outTy.dtype != DType.ofQuantFormat q.format) = false := bor_r hCond
  clear hCond; subst hInNil
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext2
  rcases outShL with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;> try cases hext2
  dsimp only at hext2
  cases hQW : extractQuantConvWeights? q cout cin (kh * kw) with
  | none => rw [hQW] at hext2; cases hext2
  | some qWeights =>
    rw [hQW] at hext2; cases hext2
    unfold evalNode at hev
    simp only [lookupAll, List.map_cons, List.map_nil] at hev
    rw [show coreFp16QuantSem.evalOp (.const (.quant q)) [] [{ shape := ⟨[cout, cin, kh, kw]⟩, dtype := outDt }] =
        (if !TensorType.hasPositiveDims { shape := ⟨[cout, cin, kh, kw]⟩, dtype := outDt } ||
            outDt != DType.ofQuantFormat q.format then none
         else match extractQuantConvWeights? q cout cin (kh * kw) with
           | some qw => some [quantWeightsToTensorVal cout cin kh kw qw]
           | none => none) from rfl] at hev
    simp only [hPosDims, Bool.not_true, hDtF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hQW,
      shapesMatch, show (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] from rfl,
      beq_self_eq_true, Bool.and_self, bindOutputs, Option.some.injEq] at hev
    subst hev
    have hPos4 : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
      unfold TensorType.hasPositiveDims at hPosDims
      rw [Array.all_eq_true] at hPosDims
      exact ⟨of_decide_eq_true (hPosDims 0 (Nat.zero_lt_succ 3)),
        of_decide_eq_true (hPosDims 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2))),
        of_decide_eq_true (hPosDims 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))),
        of_decide_eq_true (hPosDims 3 (Nat.lt_succ_self 3))⟩
    exact finishQuantEnvOnly hcEnv hPre hqtyped hOutLt hfreshS hfreshC hfreshQ
      ⟨cout, cin, kh, kw, rfl, hPos4.1, hPos4.2.1, hPos4.2.2.1, hPos4.2.2.2,
        extractQuantConvWeights?_valid hQW, envSet_self ..⟩

private theorem extractCoreQuantConv_finish {ctx : StepCtx} {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc} {xId : ValueId} {qWeights : QuantConvWeights}
    {twVal : TensorVal CoreQuantScalar} {bWords? : Option (Array UInt16)} {tbVal? : Option (TensorVal UInt16)}
    {outVals : List (TensorVal CoreQuantScalar)} {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims} (hcEnv : ctx.cEnv = unliftFp16Env qEnv)
    (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hfreshQ : lookupCoreQuant ctx.mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hGrp1 : groups = 1) (hShEq1 : sh = 1) (hSwEq1 : sw = 1) (hKwKh : (!((kh == 1 && kw == 1) || (kh == 3 && kw == 3))) = false)
    (hActExt : extractConvAct? act = some actDesc) (hActSupT : actDesc.quantSupported qWeights.isPalette = true)
    (hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = some (pt, pl, false))
    (hPosW : 0 < outDims.c ∧ 0 < inDims.c ∧ 0 < kh ∧ 0 < kw) (hQWV : qWeights.Valid outDims.c inDims.c (kh * kw))
    (htwSh : twVal.shape = [outDims.c, inDims.c, kh, kw])
    (htwData : ∀ i : Fin (shapeProd twVal.shape), twVal.data i = deqWeightAt inDims.c kh kw qWeights i.val)
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hBRel : match bWords?, tbVal? with
      | none, none => True | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧ ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000 | _, _ => False)
    (hbOk : neConvQuantBiasOk qWeights outDims.c bWords? = true)
    (hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some outVals)
    (hBind : (if shapesMatch [(outId, outTy)] outVals then some (bindOutputs qEnv [(outId, outTy)] outVals) else none) = some qEnv') :
    QuantStepPost ctx qEnv qEnv'
      ([.neConvQuant (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc],
       (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hEvEq : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy =
      (evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc (tensorValToTensorLogical inDims txVal htxLog)).map
        fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)] := by
    unfold evalCoreConvQuantVal
    simp only [bne_fp16_false hFp16, hGrp1, hShEq1, hSwEq1, bne_self_eq_false, hKwKh, hPairTx, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have hRed := eq_of_opt3_dep htxLog hOutLog hActExt (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
        | some (pt', pl', false) =>
          if twVal.shape == [outD.c, inD.c, kh, kw] && (match (generalizing := false) tbVal? with | none => true | some b => b.shape == [outD.c]) then
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            (evalCoreConvQuantOutTensor? kh kw pt' pl' actD inD outD (tensorValToTensorLogical inD txVal (ho1.trans hIn)) twVal bW?).map
              fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) outT)]
          else none
        | _ => none
      | _, _, _ => none)
    refine hRed.trans ?_; dsimp only; rw [hGeom]; dsimp only
    cases bWords? <;> cases tbVal? <;> try exact False.elim hBRel
    · simp only [htwSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none]
      rw [evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
    · simp only [htwSh, beq_iff_eq.mpr hBRel.1, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_some]
      rw [bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2, evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
  rw [hEvEq] at hEvV
  cases hET : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc (tensorValToTensorLogical inDims txVal htxLog) with
  | none => rw [hET] at hEvV; cases hEvV
  | some outT =>
    rw [hET] at hEvV; dsimp only [Option.map_some] at hEvV; cases Option.some.inj hEvV
    simp only [shapesMatch, liftFp16Tensor, tensorToTensorValLogical, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, Option.some.injEq] at hBind
    let tyVal : TensorVal UInt16 := tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT
    have hUnl' : unliftFp16Env qEnv' = Env.set (unliftFp16Env qEnv) outId tyVal := by rw [← hBind]; exact unliftFp16Env_set_lift qEnv outId tyVal
    have hQTyped' : CoreQuantEnvTyped ctx.mat.qEnv qEnv' := coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => by
      rw [← hBind]; exact envSet_ne qEnv (fun hEq => by subst hEq; rw [hfreshQ] at hlu; cases hlu) _
    have hPost := finishSingle1In (.neConvQuant (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc)
      hPre hOutLt hfreshS hfreshC rfl houtPos hOutLog hRXSh rfl rfl
      ⟨rxVal, tyVal, hrxLog, hOutLog, by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., by rw [show tensorValToTensorLogical inDims rxVal hrxLog = tensorValToTensorLogical inDims txVal htxLog by funext ch r col; exact hRXPix ch r col, hET]
                           exact congrArg some (tensorValToTensorLogical_tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT).symm⟩
    have hCore := hPost.core; rw [hcEnv, ← hUnl'] at hCore; exact ⟨hQTyped', hCore⟩


private theorem evalNode_quantConv_step
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {act : Conv.ConvActivation}
    {xId wId : ValueId} {bId? : Option ValueId}
    {txVal : TensorVal UInt16} {twVal : TensorVal CoreQuantScalar} {tbVal? : Option (TensorVal UInt16)}
    (htxQ : qEnv xId = some (liftFp16Tensor txVal)) (htwEnv : qEnv wId = some twVal)
    (htwUnlNone : unliftFp16Tensor? twVal = none)
    (hbQ : match bId?, tbVal? with
      | none, none => True | some bId, some tbVal => qEnv bId = some (liftFp16Tensor tbVal) | _, _ => False)
    (hev : evalNode coreFp16QuantSem qEnv
      ⟨name, .conv kh kw sh sw pads groups bId?.isSome act,
        ⟨bId?.elim [xId, wId] (fun bId => [xId, wId, bId])⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    ∃ outVals,
      evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some outVals ∧
      (if shapesMatch [(outId, outTy)] outVals then some (bindOutputs qEnv [(outId, outTy)] outVals) else none) = some qEnv' := by
  unfold evalNode at hev
  cases bId? <;> cases tbVal? <;> try exact False.elim hbQ
  · simp only [Option.elim, lookupAll, htxQ, htwEnv, List.map_cons, List.map_nil, Option.isSome] at hev
    rw [show coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups false act) [liftFp16Tensor txVal, twVal] [outTy] =
        match unliftFp16Tensor? (liftFp16Tensor txVal) with
        | none => none
        | some xF16 => match unliftFp16Tensor? twVal with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 none outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 twVal none outTy from rfl,
      unliftFp16Tensor_lift, htwUnlNone] at hev
    dsimp only at hev
    cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal none outTy with
    | none => rw [hEvV] at hev; cases hev
    | some outVals => rw [hEvV] at hev; exact ⟨outVals, rfl, hev⟩
  · simp only [Option.elim, lookupAll, htxQ, htwEnv, hbQ, List.map_cons, List.map_nil, Option.isSome] at hev
    rw [show coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups true act) [liftFp16Tensor txVal, twVal, liftFp16Tensor _] [outTy] =
        match unliftFp16Tensor? (liftFp16Tensor txVal), unliftFp16Tensor? (liftFp16Tensor _) with
        | some xF16, some bF16 => match unliftFp16Tensor? twVal with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 (some bF16) outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 twVal (some bF16) outTy
        | _, _ => none from rfl,
      unliftFp16Tensor_lift, unliftFp16Tensor_lift, htwUnlNone] at hev
    dsimp only at hev
    cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal (some _) outTy with
    | none => rw [hEvV] at hev; cases hev
    | some outVals => rw [hEvV] at hev; exact ⟨outVals, rfl, hev⟩

private theorem extractCoreQuantConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation} {xId wId : ValueId} {rIn : List ValueId}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hwConstNone : lookupCoreConst ctx.constEnv wId = none)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    QuantStepPost ctx qEnv qEnv' res := by
  rcases extractCoreConv_unpack hext with ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, xId', wId', bId?, hInsEq, rfl, inLog, inDims, hxSh, actDesc, hActExt, arm⟩
  rcases arm with ⟨_, _, hwLu, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, wShape, qWeights, hQLu, hGrp1, hShEq1, hSwEq1, hKwKh, hActSupT, hPairOk, hWShEq, pt, pl, hGeom, bWords?, hBiasInfo, hbOk, rfl⟩
  · have hwEq : wId = wId' := by cases bId? <;> (dsimp only [Option.elim] at hInsEq; exact (List.cons.inj (List.cons.inj hInsEq).2).1)
    rw [← hwEq, hwConstNone] at hwLu; cases hwLu
  · have hEq : xId = xId' ∧ wId = wId' ∧ rIn = bId?.elim [] (fun b => [b]) := by
      cases bId? <;> (dsimp only [Option.elim] at hInsEq; injection hInsEq with hx ht; injection ht with hw hr; exact ⟨hx, hw, hr⟩)
    rcases hEq with ⟨rfl, rfl, rfl⟩
    obtain ⟨coutW, cinW, khW, kwW, hQShW, hcoW, hciW, hkhW, hkwW, hQWV, twVal, htwEnv, htwSh, htwData⟩ := hqtyped wId true wShape qWeights hQLu
    have hDimEq4 : [coutW, cinW, khW, kwW] = [outDims.c, inDims.c, kh, kw] := hQShW.symm.trans hWShEq
    injection hDimEq4 with hCeq hTail1; injection hTail1 with hCieq hTail2; injection hTail2 with hKheq hTail3; injection hTail3 with hKweq _
    subst coutW cinW khW kwW
    obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
    have htxQ : qEnv xId = some (liftFp16Tensor txVal) := unliftFp16Env_eq_some_inv (hcEnv ▸ htxEnv)
    have htwUnlNone : unliftFp16Tensor? twVal = none := by
      have hNWPos : 0 < shapeProd twVal.shape := by rw [htwSh]; simp only [shapeProd, Nat.mul_one]; exact Nat.mul_pos hcoW (Nat.mul_pos hciW (Nat.mul_pos hkhW hkwW))
      unfold unliftFp16Tensor?
      have hNotAll : isAllFp16Tensor twVal = false := by
        unfold isAllFp16Tensor; rw [List.all_eq_false]; refine ⟨0, List.mem_range.mpr hNWPos, ?_⟩
        simp only [hNWPos, ↓reduceDIte, htwData ⟨0, hNWPos⟩]; cases qWeights <;> exact Bool.false_ne_true
      rw [hNotAll]; rfl
    have hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false := htxSh.symm ▸ hPairOk
    cases bId? with
    | none =>
      cases bWords? with
      | some _ => exact False.elim hBiasInfo
      | none =>
        obtain ⟨outVals, hEvV, hBind⟩ := evalNode_quantConv_step (bId? := none) (tbVal? := none) htxQ htwEnv htwUnlNone trivial hev
        exact extractCoreQuantConv_finish (bWords? := none) (tbVal? := none) hcEnv hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
          hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix trivial rfl hEvV hBind
    | some bId =>
      cases bWords? with
      | none => exact False.elim hBiasInfo
      | some bWords =>
        obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c] bWords hBiasInfo
        have htbQ : qEnv bId = some (liftFp16Tensor tbVal) := unliftFp16Env_eq_some_inv (hcEnv ▸ htbEnv)
        obtain ⟨outVals, hEvV, hBind⟩ := evalNode_quantConv_step (bId? := some bId) (tbVal? := some tbVal) htxQ htwEnv htwUnlNone htbQ hev
        exact extractCoreQuantConv_finish (bWords? := some bWords) (tbVal? := some tbVal) hcEnv hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
          hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix
          ⟨htbSh, by rw [hbSz, shapeProd_1d_eq], htbData⟩ hbOk hEvV hBind

private theorem extractCoreDagNode_quant_step {ctx : StepCtx} {res : CoreExtractResult} {nd : IRNode CoreOp}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hNdLt : maxGraphNodeValueId nd < ctx.synthBase) (hPre : StepPre ctx)
    (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId nd = some res)
    (hev : evalNode coreFp16QuantSem qEnv nd = some qEnv') : QuantStepPost ctx qEnv qEnv' res := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hext
  have hOutLt : outId < ctx.synthBase := Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
  by_cases hQConst : ∃ q, op = .const (.quant q)
  · rcases hQConst with ⟨q, rfl⟩; exact extractCoreQuantConst_step hcEnv hOutLt hPre hqtyped hext hev
  by_cases hDeq : ∃ fmt, op = .dequantize fmt
  · rcases hDeq with ⟨fmt, rfl⟩; exact extractCoreDequantize_step hcEnv hOutLt hPre hqtyped hext hev
  by_cases hQConv : ∃ kh kw sh sw pads groups hasBias act xId wId r,
      op = .conv kh kw sh sw pads groups hasBias act ∧ ins = xId :: wId :: r ∧ lookupCoreConst ctx.constEnv wId = none
  · rcases hQConv with ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, rIn, rfl, rfl, hwNone⟩
    exact extractCoreQuantConv_step hcEnv hOutLt hPre hqtyped hwNone hext hev
  have hNotQConst : ∀ q, op ≠ .const (.quant q) := fun q h => hQConst ⟨q, h⟩
  have hNotDeq : ∀ fmt, op ≠ .dequantize fmt := fun fmt h => hDeq ⟨fmt, h⟩
  have hNotQConv : ∀ kh kw sh sw pads groups hasBias act, op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, ins = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true := by
    intro kh kw sh sw pads groups hasBias act hOp xId wId r hIn
    cases hw : lookupCoreConst ctx.constEnv wId with
    | some _ => rfl | none => exact absurd ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, r, hOp, hIn, hw⟩ hQConv
  obtain ⟨hfreshQ, hInsMem⟩ := extractCoreDagNode_inputs_fp16 hNotQConst hNotDeq hNotQConv hext
  have hInsFp16 : ∀ v ∈ ins, (unliftFp16Env qEnv v).isSome = true := fun v hv => by
    rcases hInsMem v hv with hS | hC
    · cases hl : lookupLogicalShape ctx.sEnv v with
      | none => rw [hl] at hS; cases hS | some p => obtain ⟨_, htv, _, _⟩ := hPre.envTyped v p.1 p.2 hl; exact isSome_of_eq_some (hcEnv ▸ htv)
    · cases hl : lookupCoreConst ctx.constEnv v with
      | none => rw [hl] at hC; cases hC | some p => obtain ⟨_, _, htv, _, _⟩ := hPre.constTyped v p.1 p.2 hl; exact isSome_of_eq_some (hcEnv ▸ htv)
  obtain ⟨hevF16, hPresQEnv⟩ := evalNode_quant_to_fp16 hNotQConst hNotDeq hInsFp16 hev
  obtain ⟨hQEnvEq, hRest⟩ := extractCoreDagNode_step hNdLt hPre hNotQConst hNotDeq hNotQConv hext (hcEnv.symm ▸ hevF16)
  have hQTyped' : CoreQuantEnvTyped res.2.2.2.2.1.qEnv qEnv' := by
    rw [hQEnvEq]
    exact coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => hPresQEnv v (by
      simp only [IRNode.outputIds, List.map_cons, List.map_nil, List.mem_singleton]
      intro hEq; subst hEq; rw [hfreshQ] at hlu; cases hlu)
  rw [hcEnv] at hRest; exact ⟨hQTyped', hRest⟩


end StepProofs

-- ============================================================================
-- 5. Multi-Node Quantized CoreIR Extraction Soundness (Public Theorem)
-- ============================================================================

theorem evalCoreNodes_quant_satisfies :
    ∀ {allowLogical : Bool} {synthBase nextSynthId nextSynthIdFinal : ValueId}
      {sEnv sEnvFinal : CoreShapeEnv} {constEnv constEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {qEnv qEnvFinal : Env CoreQuantScalar} {cEnvExt : Env UInt16},
      synthBase ≤ nextSynthId →
      (∀ nd ∈ rawNodes, maxGraphNodeValueId nd < synthBase) →
      (∀ p ∈ sEnv, p.1 < synthBase) →
      (∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) →
      CoreEnvTyped sEnv (unliftFp16Env qEnv) →
      CoreConstEnvTyped constEnv (unliftFp16Env qEnv) →
      CoreQuantEnvTyped mat.qEnv qEnv →
      CoreAliasEnvValid sEnv aEnv (unliftFp16Env qEnv) →
      CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = unliftFp16Env qEnv v) →
      extractCoreDagNodes allowLogical sEnv constEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, sEnvFinal, constEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      evalNodes coreFp16QuantSem qEnv rawNodes = some qEnvFinal →
      ∃ cEnvExtFinal : Env UInt16,
        nextSynthId ≤ nextSynthIdFinal ∧
        (∀ p ∈ sEnvFinal, p.1 < synthBase) ∧
        CoreEnvTyped sEnvFinal (unliftFp16Env qEnvFinal) ∧
        CoreAliasEnvValid sEnvFinal aEnvFinal (unliftFp16Env qEnvFinal) ∧
        (∀ v < synthBase, cEnvExtFinal v = unliftFp16Env qEnvFinal v) ∧
        (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
          unliftFp16Env qEnvFinal v = unliftFp16Env qEnv v) ∧
        (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v) ∧
        CoreMatStateValid synthBase nextSynthIdFinal sEnvFinal constEnvFinal cEnvExtFinal matFinal ∧
        (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvExtFinal cn ∧ cn.outId < nextSynthIdFinal ∧
          ∀ v ∈ cn.inIds, v < nextSynthIdFinal) := by
  intro allowLogical synthBase nextSynthId nextSynthIdFinal sEnv sEnvFinal
    constEnv constEnvFinal aEnv aEnvFinal mat matFinal rawNodes
  induction rawNodes generalizing nextSynthId sEnv constEnv aEnv mat with
  | nil =>
    intro cNodes qEnv qEnvFinal cEnvExt _ _ hShapeLt _ htyped _ _ hAliasValid hMatValid hExtAgree hext hev
    cases hext; cases hev
    exact ⟨cEnvExt, Nat.le_refl _, hShapeLt, htyped, hAliasValid, hExtAgree,
      (fun _ _ _ _ => rfl), (fun _ _ _ => rfl), hMatValid, (fun _ hm => by cases hm)⟩
  | cons nd rest ih =>
    intro cNodes qEnv qEnvFinal cEnvExt hBaseLe hNdsLt hShapeLt hall htyped hctyped hqtyped
      hAliasValid hMatValid hExtAgree hext hev
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd with
    | none => rw [h1] at hext; cases hext
    | some sext1 =>
      rcases sext1 with ⟨cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'⟩
      rw [h1] at hext; dsimp only at hext
      cases h2 : extractCoreDagNodes allowLogical sEnv' constEnv' aEnv' mat' nextSynthId' rest with
      | none => rw [h2] at hext; cases hext
      | some sext2 =>
        rcases sext2 with ⟨cRest, sEnvF, constEnvF, aEnvF, matF, nextSynthF⟩
        rw [h2] at hext
        rcases Prod.mk.inj (Option.some.inj hext) with ⟨rfl, hEq1⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
        rcases Prod.mk.inj hEq3 with ⟨rfl, hEq4⟩
        rcases Prod.mk.inj hEq4 with ⟨rfl, rfl⟩
        clear hext
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16QuantSem qEnv nd with
        | none => rw [hev1] at hev; cases hev
        | some qEnv' =>
          rw [hev1] at hev; dsimp only at hev
          obtain ⟨hqtyped', ⟨cEnvExt', hNextLe1, hShapeLt', hall', htyped', hctyped', hAliasValid',
            hMatValid', hAgree', hPresS1, hPresSynth1, hPresShape1, hSat1⟩⟩ :=
            extractCoreDagNode_quant_step (ctx := ⟨synthBase, nextSynthId, sEnv, constEnv, aEnv, mat, unliftFp16Env qEnv, cEnvExt⟩)
              rfl (hNdsLt nd (List.mem_cons_self ..))
              ⟨hBaseLe, hShapeLt, hall, htyped, hctyped, hAliasValid, hMatValid, hExtAgree⟩
              hqtyped h1 hev1
          obtain ⟨cEnvExtFinal, hNextLe2, hShapeLtF, htypedF, hAliasF, hAgreeFinal, hPresS2, hPresSynth2, hMatValidF, hSatRest⟩ :=
            ih (Nat.le_trans hBaseLe hNextLe1) (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hqtyped' hAliasValid' hMatValid' hAgree' h2 hev
          refine ⟨cEnvExtFinal, Nat.le_trans hNextLe1 hNextLe2, hShapeLtF, htypedF, hAliasF,
            hAgreeFinal,
            (fun v logSh d hlv => (hPresS2 v logSh d (hPresShape1 v logSh d hlv)).trans (hPresS1 v logSh d hlv)),
            (fun v hlo hhi => (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe1)).trans (hPresSynth1 v hlo hhi)),
            hMatValidF,
            ?_⟩
          intro cn0 hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨hsat0, houtLt, houtShape, hinProps⟩ := hSat1 cn0 hm1
            have hAgreeVal : ∀ v, v < nextSynthId' → (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true) →
                cEnvExtFinal v = cEnvExt' v := by
              intro v hvLt hvSh
              by_cases hlt : v < synthBase
              · rw [hAgreeFinal v hlt, hAgree' v hlt]
                have hs := hvSh hlt
                cases hlv : lookupLogicalShape sEnv' v with
                | none => rw [hlv] at hs; cases hs
                | some entry => exact hPresS2 v entry.1 entry.2 hlv
              · exact hPresSynth2 v (Nat.le_of_not_lt hlt) hvLt
            exact ⟨coreNodeSatisfied_of_agree hsat0
                (hAgreeVal cn0.outId houtLt houtShape)
                (fun v hv => have hP := hinProps v hv; hAgreeVal v hP.1 hP.2),
              Nat.lt_of_lt_of_le houtLt hNextLe2,
              fun v hv => Nat.lt_of_lt_of_le (hinProps v hv).1 hNextLe2⟩
          · exact hSatRest cn0 hm2


end Vane.Proofs