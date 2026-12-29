module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Helpers

public section

/-!
# Per-Op fp16 Extraction: Conv and PhaseConv (`Vane.Proofs.CoreToHwx.Extract.Fp16Conv`)

Split from `Vane.Proofs.CoreToHwx.Extract`.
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

section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


theorem extractCoreConv_finish {ctx : StepCtx} {res : CoreExtractResult}
    {xId : ValueId} {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat} {isDw : Bool}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc} {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {twVal : TensorVal UInt16} {tbVal? : Option (TensorVal UInt16)} {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims} (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hact : extractConvAct? act = some actDesc) (hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = some (pt, pl, isDw))
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hBRel : match bWords?, tbVal? with
      | none, none => True | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧ ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000 | _, _ => False)
    (hExtB : (if (effectiveConvBias? outDims.c bWords? actDesc).isSome then
        some ([DagAneNode.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc],
          (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) else none) = some res)
    (hConvEv : evalCoreConvVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some [tyVal]) : StepPost ctx outId tyVal res := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  cases hEff : effectiveConvBias? outDims.c bWords? actDesc with
  | none => rw [hEff] at hExtB; cases hExtB
  | some effBias? =>
    rw [hEff] at hExtB; dsimp only [Option.isSome_some] at hExtB; rw [ite_bt] at hExtB; cases hExtB
    unfold evalCoreConvVal at hConvEv; rw [bne_fp16_false hFp16, hPairTx, Bool.not_true, Bool.or_self, ite_bf] at hConvEv
    have hRed := eq_of_opt3_dep htxLog hOutLog hact (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCoreConvGeom? inD outD kh kw sh sw pads groups with
        | some (pt', pl', isDw') =>
          if coreConvWBShapeOk twVal tbVal? inD.c outD.c kh kw isDw' then
            let cinW := if isDw' then 1 else inD.c
            let tx := tensorValToTensorLogical inD txVal (ho1.trans hIn)
            let readIn (ch y x : Nat) : UInt16 := if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
            let weightAt (oc ci tp : Nat) : UInt16 := let idx := (oc * cinW + ci) * (kh * kw) + tp; if hi : idx < shapeProd twVal.shape then twVal.data ⟨idx, hi⟩ else 0x0000
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            match effectiveConvBias? outD.c bW? actD with
            | none => none
            | some eb? => some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col =>
                actD.eval (evalNeConvPixel inD.h inD.w cinW kh kw sh sw pt' pl' isDw' readIn weightAt (fun oc => match eb? with | none => 0x0000 | some b => b.getD oc 0x0000) ch.val r.val col.val))]
          else none
        | none => none
      | _, _, _ => none)
    have hConvEv' : _ = some [tyVal] := hRed.symm.trans hConvEv; dsimp only at hConvEv'
    have hBiasMap : (tbVal?.map fun b => Array.ofFn fun (i : Fin outDims.c) => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
      cases bWords? <;> cases tbVal? <;> first | rfl | exact False.elim hBRel | exact congrArg some (bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2)
    have hWbOk : coreConvWBShapeOk twVal tbVal? inDims.c outDims.c kh kw isDw = true := by
      dsimp only [coreConvWBShapeOk]
      cases bWords? <;> cases tbVal? <;> first | exact False.elim hBRel | (dsimp only; rw [htwSh', beq_self_eq_true]; rfl) | (dsimp only; rw [htwSh', hBRel.1, beq_self_eq_true, beq_self_eq_true]; rfl)
    rw [hGeom] at hConvEv'; dsimp only at hConvEv'; rw [hWbOk, ite_bt, hBiasMap, hEff] at hConvEv'; dsimp only at hConvEv'
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hConvEv')).1
    exact finishSingle1In (.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRXSh rfl rfl
      ⟨effBias?, by rw [Nat.mul_one]; exact hEff, rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by
          subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]
          simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
          exact conv_pixel_eq (bWords? := effBias?) htwSh' htwData hRXPix ch r col⟩

inductive ConvExtractArm
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (outId : ValueId) (outTy : TensorType) (outDims : TensorDims)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (actDesc : ConvActDesc)
    (xId wId : ValueId) (bId? : Option ValueId) (inLog : List Nat) (inDims : TensorDims)
    (res : CoreExtractResult) : Prop where
  | fp16 (wShape : List Nat) (wWords : Array UInt16) (hwLu : lookupCoreConst constEnv wId = some (wShape, wWords))
      (hPairOk : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups = true)
      (pt pl : Nat) (isDw : Bool) (hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = some (pt, pl, isDw))
      (hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c], bWords) | _, _ => False)
      (hExtB : (if (effectiveConvBias? outDims.c bWords? actDesc).isSome then
          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc],
            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else none) = some res)
  | quant (hwNone : lookupCoreConst constEnv wId = none)
      (wShape : List Nat) (qWeights : QuantConvWeights) (hQLu : lookupCoreQuant mat.qEnv wId = some (true, wShape, qWeights))
      (hGrp1 : groups = 1) (hSh1 : sh = 1) (hSw1 : sw = 1)
      (hKwKh : (!((kh == 1 && kw == 1) || (kh == 3 && kw == 3))) = false)
      (hActSup : actDesc.quantSupported qWeights.isPalette = true)
      (hPairOk : (!convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1) = false)
      (hwShEq : wShape = [outDims.c, inDims.c, kh, kw])
      (pt pl : Nat) (hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = some (pt, pl, false))
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c], bWords) | _, _ => False)
      (hbOk : neConvQuantBiasOk qWeights outDims.c bWords? = true)
      (hRes : res = ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc],
        (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId))

inductive ConvExtractCases
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (ins : List ValueId) (outId : ValueId) (outTy : TensorType)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (act : Conv.ConvActivation)
    (res : CoreExtractResult) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
      (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (xId wId : ValueId) (bId? : Option ValueId)
      (hIns : ins = bId?.elim [xId, wId] (fun b => [xId, wId, b])) (hBias : hasBias = bId?.isSome)
      (inLog : List Nat) (inDims : TensorDims) (hxSh : lookupLogicalShape sEnv xId = some (inLog, inDims))
      (actDesc : ConvActDesc) (hAct : extractConvAct? act = some actDesc)
      (arm : ConvExtractArm sEnv constEnv aEnv mat nextSynthId outId outTy outDims kh kw sh sw pads groups actDesc xId wId bId? inLog inDims res)

theorem extractCoreConv_unpack {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {kh kw sh sw : Nat} {pads : Array Nat}
    {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    ConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hasBias act res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
  have hBody : ∀ (xId wId : ValueId) (bId? : Option ValueId), ins = bId?.elim [xId, wId] (fun b => [xId, wId, b]) → hasBias = bId?.isSome →
      (match lookupLogicalShape sEnv xId with
        | none => none
        | some (inLog, inDims) => match lookupCoreConst constEnv wId with
          | some (wShape, wWords) => match extractConvAct? act with
            | none => none
            | some actDesc =>
              if !convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups then none
              else match checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                | none => none
                | some (pt, pl, isDw) =>
                  if wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw] then none
                  else match bId? with
                    | none => if (effectiveConvBias? outDims.c none actDesc).isSome then
                        some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | some bId => match lookupCoreConst constEnv bId with
                      | some (bShape, bWords) => if bShape != [outDims.c] then none
                        else if (effectiveConvBias? outDims.c (some bWords) actDesc).isSome then
                          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc],
                            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                      | none => none
          | none => match lookupCoreQuant mat.qEnv wId, extractConvAct? act with
            | some (true, wShape, qWeights), some actDesc =>
              if groups != 1 || sh != 1 || sw != 1 || !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
                 !actDesc.quantSupported qWeights.isPalette || !convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1 ||
                 wShape != [outDims.c, inDims.c, kh, kw] then none
              else match checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
                | some (pt, pl, false) => match bId? with
                  | none => some ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights none actDesc],
                      (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                  | some bId => match lookupCoreConst constEnv bId with
                    | some (bShape, bWords) => if bShape == [outDims.c] && neConvQuantBiasOk qWeights outDims.c (some bWords) then
                        some ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights (some bWords) actDesc],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | none => none
                | _ => none
            | _, _ => none) = some res →
      ConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hasBias act res := by
    intro xId wId bId? hIns hBias h; revert h
    cases hxSh : lookupLogicalShape sEnv xId with
    | none => intro h; cases h
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hwLu : lookupCoreConst constEnv wId with
      | some wPair =>
        rcases wPair with ⟨wShape, wWords⟩
        cases hAct : extractConvAct? act with
        | none => intro h; cases h
        | some actDesc =>
          intro h; obtain ⟨hPairF, h2⟩ := option_ite_none_some h; clear h; revert h2
          cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
          | none => intro h2; cases h2
          | some gT =>
            rcases gT with ⟨pt, pl, isDw⟩; intro h2; obtain ⟨hwShF, hB⟩ := option_ite_none_some h2; clear h2
            refine .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId bId? hIns hBias inLog inDims hxSh actDesc hAct ?_
            cases bId? with
            | none => exact .fp16 wShape wWords hwLu (eq_true_of_not_eq_false hPairF) pt pl isDw hGeom (eq_of_bne_false hwShF) none trivial hB
            | some bId =>
              dsimp only at hB; revert hB; cases hbLu : lookupCoreConst constEnv bId with
              | none => intro hB; cases hB
              | some bPair =>
                rcases bPair with ⟨bShape, bWords⟩; intro hB; obtain ⟨hbShF, hB'⟩ := option_ite_none_some hB; clear hB
                exact .fp16 wShape wWords hwLu (eq_true_of_not_eq_false hPairF) pt pl isDw hGeom (eq_of_bne_false hwShF) (some bWords) (eq_of_bne_false hbShF ▸ hbLu) hB'
      | none =>
        cases hQLu : lookupCoreQuant mat.qEnv wId with
        | none => intro h; cases h
        | some qEntry =>
          rcases qEntry with ⟨isDeqW, wShape, qWeights⟩
          cases isDeqW with
          | false => intro h; cases h
          | true =>
            cases hAct : extractConvAct? act with
            | none => intro h; cases h
            | some actDesc =>
              intro h; obtain ⟨hCond, h2⟩ := option_ite_none_some h; clear h
              obtain ⟨h3, hActSupF, hPairOk, hwShF⟩ := bor4 hCond; obtain ⟨hGrpF, hShF, hSwF, hKwKh⟩ := bor4 h3; clear hCond h3
              revert h2; cases hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
              | none => intro h2; cases h2
              | some gT =>
                rcases gT with ⟨pt, pl, isDw⟩; cases isDw with
                | true => intro h2; cases h2
                | false =>
                  intro h2; refine .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId bId? hIns hBias inLog inDims hxSh actDesc hAct ?_
                  cases bId? with
                  | none =>
                    exact .quant hwLu wShape qWeights hQLu (eq_of_bne_false hGrpF) (eq_of_bne_false hShF) (eq_of_bne_false hSwF) hKwKh
                      (eq_true_of_not_eq_false hActSupF) hPairOk (eq_of_bne_false hwShF) pt pl hGeom none trivial rfl (Option.some.inj h2).symm
                  | some bId =>
                    dsimp only at h2; revert h2; cases hbLu : lookupCoreConst constEnv bId with
                    | none => intro h2; cases h2
                    | some bPair =>
                      rcases bPair with ⟨bShape, bWords⟩; intro h2; obtain ⟨hbCond, h3⟩ := option_ite_some_none h2; clear h2
                      exact .quant hwLu wShape qWeights hQLu (eq_of_bne_false hGrpF) (eq_of_bne_false hShF) (eq_of_bne_false hSwF) hKwKh
                        (eq_true_of_not_eq_false hActSupF) hPairOk (eq_of_bne_false hwShF) pt pl hGeom (some bWords)
                        (beq_iff_eq.mp (band_l hbCond) ▸ hbLu) (band_r hbCond) (Option.some.inj h3).symm
  dsimp only at hext1
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId, _ | _⟩⟩⟩ <;> try cases hext1
  · cases hasBias with | true => cases hext1 | false => exact hBody xId wId none rfl rfl hext1
  · cases hasBias with | false => cases hext1 | true => exact hBody xId wId (some bId) rfl rfl hext1

theorem extractCoreConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hNotQConv : ∀ xId wId r, ins = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.conv kh kw sh sw pads groups hasBias act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  rcases extractCoreConv_unpack hext with
    ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, xId, wId, bId?, rfl, rfl,
      inLog, inDims, hxSh, actDesc, hact, arm⟩
  rcases arm with
    ⟨wShape, wWords, hwLu, hPairOk, pt, pl, isDw, hGeom, hwShEq, bWords?, hBiasInfo, hExtB⟩ |
    ⟨hwNone, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  · obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
    obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hPre.constTyped wId wShape wWords hwLu
    have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] := htwSh.trans hwShEq
    have hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true := htxSh.symm ▸ hPairOk
    cases bId? with
    | none =>
      cases bWords? with
      | some _ => exact False.elim hBiasInfo
      | none =>
        have hInEq := lookupAll_pair hlu htxEnv htwEnv; subst hInEq
        exact extractCoreConv_finish (bWords? := none) (tbVal? := none)
          hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
          hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData trivial hExtB hopEval
    | some bId =>
      cases bWords? with
      | none => exact False.elim hBiasInfo
      | some bWords =>
        obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c] bWords hBiasInfo
        have hInEq := lookupAll_triple hlu htxEnv htwEnv htbEnv; subst hInEq
        have hbSz' : bWords.size = outDims.c := by rw [hbSz, shapeProd_1d_eq]
        exact extractCoreConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
          hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
          hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData ⟨htbSh, hbSz', htbData⟩ hExtB hopEval
  · have hw := hNotQConv xId wId (bId?.elim [] (fun b => [b])) (by cases bId? <;> rfl)
    rw [hwNone] at hw; cases hw

theorem checkCorePhaseConvGeom_hvPos {inD outD : TensorDims}
    {kh kw sy sx : Nat} {pads : Array Nat} {groups hx vy pt pl : Nat} {isDw : Bool}
    (h : checkCorePhaseConvGeom? inD outD kh kw sy sx pads groups hx vy = some (pt, pl, isDw)) :
    0 < hx ∧ 0 < vy := by
  unfold checkCorePhaseConvGeom? at h
  cases hp : pads.toList with
  | nil => rw [hp] at h; cases h
  | cons p0 r0 =>
    cases r0 with
    | nil => rw [hp] at h; cases h
    | cons p1 r1 =>
      cases r1 with
      | nil => rw [hp] at h; cases h
      | cons p2 r2 =>
        cases r2 with
        | nil => rw [hp] at h; cases h
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => rw [hp] at h; cases h
          | nil =>
            rw [hp] at h; dsimp only at h
            obtain ⟨hOk, _⟩ := option_ite_some_none h
            have h1 := band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l hOk))))))))))))
            have hHx : (hx == 1 || hx == 2) = true := band_r (band_l h1)
            have hVy : (vy == 1 || vy == 2) = true := band_r h1
            simp only [Bool.or_eq_true, beq_iff_eq] at hHx hVy
            exact ⟨by rcases hHx with rfl | rfl <;> omega, by rcases hVy with rfl | rfl <;> omega⟩

theorem extractCorePhaseConv_finish {ctx : StepCtx} {res : CoreExtractResult}
    {xId : ValueId} {kh kw sh sw pt pl hx vy : Nat} {pads : Array Nat} {groups : Nat}
    {isDw edgePad : Bool} {act : Conv.ConvActivation} {actDesc : ConvActDesc}
    {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {twVal : TensorVal UInt16} {tbVal? : Option (TensorVal UInt16)}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hact : extractConvAct? act = some actDesc)
    (hPairTx : phaseConvShapePairOk txVal.shape outTy.shape.toList kh sh pads vy = true)
    (hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy = some (pt, pl, isDw))
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (htwSh' : twVal.shape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hBRel : match bWords?, tbVal? with
      | none, none => True
      | some bWords, some tbVal =>
        tbVal.shape = [outDims.c * (hx * vy)] ∧ bWords.size = outDims.c * (hx * vy) ∧
        ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000
      | _, _ => False)
    (hExtB : (if (effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc).isSome then
        some ([DagAneNode.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad],
          (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) else none) = some res)
    (hConvEv : evalCorePhaseConvVal kh kw sh sw pads groups hx vy edgePad act txVal twVal tbVal? outTy = some [tyVal]) :
    StepPost ctx outId tyVal res := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hinPos : 0 < inDims.h ∧ 0 < inDims.w :=
    let hp := logicalToDims_pos htxLog; ⟨hp.2.1, hp.2.2⟩
  have ⟨hhxPos, hvyPos⟩ := checkCorePhaseConvGeom_hvPos hGeom
  cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc with
  | none => rw [hEff] at hExtB; cases hExtB
  | some effBias? =>
    rw [hEff] at hExtB; dsimp only [Option.isSome_some] at hExtB; rw [ite_bt] at hExtB; cases hExtB
    unfold evalCorePhaseConvVal at hConvEv; rw [bne_fp16_false hFp16, hPairTx, Bool.not_true, Bool.or_self, ite_bf] at hConvEv
    have hRed := eq_of_opt3_dep htxLog hOutLog hact (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCorePhaseConvGeom? inD outD kh kw sh sw pads groups hx vy with
        | some (pt', pl', isDw') =>
          if corePhaseConvWBShapeOk twVal tbVal? inD.c outD.c kh kw hx vy isDw' then
            let cinW := if isDw' then 1 else inD.c
            let totalLanes := outD.c * (hx * vy)
            let tx := tensorValToTensorLogical inD txVal (ho1.trans hIn)
            let readIn (ch y x : Nat) : UInt16 := if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
            let weightAt (lane ci tp : Nat) : UInt16 := let idx := (lane * cinW + ci) * (kh * kw) + tp; if hi : idx < shapeProd twVal.shape then twVal.data ⟨idx, hi⟩ else 0x0000
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := totalLanes) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            match effectiveConvBias? totalLanes bW? actD with
            | none => none
            | some eb? => some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col =>
                let qy := r.val / vy
                let py := r.val % vy
                let qx := col.val / hx
                let px := col.val % hx
                let lane := (ch.val * vy + py) * hx + px
                actD.eval (evalNeConvPixel inD.h inD.w cinW kh kw sh sw pt' pl' isDw' readIn
                  (fun _ ci tp => weightAt lane ci tp)
                  (fun _ => match eb? with | none => 0x0000 | some b => b.getD lane 0x0000)
                  ch.val qy qx edgePad))]
          else none
        | none => none
      | _, _, _ => none)
    have hConvEv' : _ = some [tyVal] := hRed.symm.trans hConvEv; dsimp only at hConvEv'
    have hBiasMap : (tbVal?.map fun b => Array.ofFn fun (i : Fin (outDims.c * (hx * vy))) => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
      cases bWords? <;> cases tbVal? <;> first | rfl | exact False.elim hBRel | exact congrArg some (bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2)
    have hWbOk : corePhaseConvWBShapeOk twVal tbVal? inDims.c outDims.c kh kw hx vy isDw = true := by
      dsimp only [corePhaseConvWBShapeOk]
      cases bWords? <;> cases tbVal? <;> first | exact False.elim hBRel | (dsimp only; rw [htwSh', beq_self_eq_true]; rfl) | (dsimp only; rw [htwSh', hBRel.1, beq_self_eq_true, beq_self_eq_true]; rfl)
    rw [hGeom] at hConvEv'; dsimp only at hConvEv'; rw [hWbOk, ite_bt, hBiasMap, hEff] at hConvEv'; dsimp only at hConvEv'
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hConvEv')).1
    exact finishSingle1In (.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRXSh rfl rfl
      ⟨effBias?, hEff, rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by
          subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]
          exact phaseConv_pixel_eq (bWords? := effBias?) hinPos hhxPos hvyPos htwSh' htwData hRXPix ch r col⟩

inductive PhaseConvExtractCases
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (ins : List ValueId) (outId : ValueId) (outTy : TensorType)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups hx vy : Nat) (edgePad hasBias : Bool) (act : Conv.ConvActivation)
    (res : CoreExtractResult) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
      (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (xId wId : ValueId) (bId? : Option ValueId)
      (hIns : ins = bId?.elim [xId, wId] (fun b => [xId, wId, b])) (hBias : hasBias = bId?.isSome)
      (inLog : List Nat) (inDims : TensorDims) (hxSh : lookupLogicalShape sEnv xId = some (inLog, inDims))
      (wShape : List Nat) (wWords : Array UInt16) (hwLu : lookupCoreConst constEnv wId = some (wShape, wWords))
      (actDesc : ConvActDesc) (hAct : extractConvAct? act = some actDesc)
      (hPairOk : phaseConvShapePairOk inLog outTy.shape.toList kh sh pads vy = true)
      (pt pl : Nat) (isDw : Bool) (hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy = some (pt, pl, isDw))
      (hwShEq : wShape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw])
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True
        | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c * (hx * vy)], bWords)
        | _, _ => False)
      (hExtB : (if (effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc).isSome then
          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad],
            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else none) = some res)

theorem extractCorePhaseConv_unpack {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {kh kw sh sw : Nat} {pads : Array Nat}
    {groups hx vy : Nat} {edgePad hasBias : Bool} {act : Conv.ConvActivation}
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    PhaseConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hx vy edgePad hasBias act res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
  have hBody : ∀ (xId wId : ValueId) (bId? : Option ValueId), ins = bId?.elim [xId, wId] (fun b => [xId, wId, b]) → hasBias = bId?.isSome →
      (match lookupLogicalShape sEnv xId with
        | none => none
        | some (inLog, inDims) => match lookupCoreConst constEnv wId, extractConvAct? act with
          | some (wShape, wWords), some actDesc =>
            if !phaseConvShapePairOk inLog outTy.shape.toList kh sh pads vy then none
            else match checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with
              | none => none
              | some (pt, pl, isDw) =>
                if wShape != [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw] then none
                else match bId? with
                  | none => if (effectiveConvBias? (outDims.c * (hx * vy)) none actDesc).isSome then
                      some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc hx vy edgePad],
                        (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                  | some bId => match lookupCoreConst constEnv bId with
                    | some (bShape, bWords) => if bShape != [outDims.c * (hx * vy)] then none
                      else if (effectiveConvBias? (outDims.c * (hx * vy)) (some bWords) actDesc).isSome then
                        some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc hx vy edgePad],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | none => none
          | _, _ => none) = some res →
      PhaseConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hx vy edgePad hasBias act res := by
    intro xId wId bId? hIns hBias h; revert h
    cases hxSh : lookupLogicalShape sEnv xId with
    | none => intro h; cases h
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hwLu : lookupCoreConst constEnv wId with
      | none => intro h; cases h
      | some wPair =>
        rcases wPair with ⟨wShape, wWords⟩
        cases hAct : extractConvAct? act with
        | none => intro h; cases h
        | some actDesc =>
          intro h; obtain ⟨hPairF, h2⟩ := option_ite_none_some h; clear h; revert h2
          cases hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with
          | none => intro h2; cases h2
          | some gT =>
            rcases gT with ⟨pt, pl, isDw⟩; intro h2; obtain ⟨hwShF, hB⟩ := option_ite_none_some h2; clear h2
            cases bId? with
            | none =>
              exact .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId none hIns hBias
                inLog inDims hxSh wShape wWords hwLu actDesc hAct (eq_true_of_not_eq_false hPairF)
                pt pl isDw hGeom (eq_of_bne_false hwShF) none trivial hB
            | some bId =>
              dsimp only at hB; revert hB; cases hbLu : lookupCoreConst constEnv bId with
              | none => intro hB; cases hB
              | some bPair =>
                rcases bPair with ⟨bShape, bWords⟩; intro hB; obtain ⟨hbShF, hB'⟩ := option_ite_none_some hB; clear hB
                exact .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId (some bId) hIns hBias
                  inLog inDims hxSh wShape wWords hwLu actDesc hAct (eq_true_of_not_eq_false hPairF)
                  pt pl isDw hGeom (eq_of_bne_false hwShF) (some bWords) (eq_of_bne_false hbShF ▸ hbLu) hB'
  dsimp only at hext1
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId, _ | _⟩⟩⟩ <;> try cases hext1
  · cases hasBias with | true => cases hext1 | false => exact hBody xId wId none rfl rfl hext1
  · cases hasBias with | false => cases hext1 | true => exact hBody xId wId (some bId) rfl rfl hext1

theorem extractCorePhaseConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat} {edgePad hasBias : Bool} {act : Conv.ConvActivation}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  rcases extractCorePhaseConv_unpack hext with
    ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, xId, wId, bId?, rfl, rfl,
      inLog, inDims, hxSh, wShape, wWords, hwLu, actDesc, hact, hPairOk, pt, pl, isDw, hGeom, hwShEq, bWords?, hBiasInfo, hExtB⟩
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
  obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hPre.constTyped wId wShape wWords hwLu
  have htwSh' : twVal.shape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw] := htwSh.trans hwShEq
  have hPairTx : phaseConvShapePairOk txVal.shape outTy.shape.toList kh sh pads vy = true := htxSh.symm ▸ hPairOk
  cases bId? with
  | none =>
    cases bWords? with
    | some _ => exact False.elim hBiasInfo
    | none =>
      have hInEq := lookupAll_pair hlu htxEnv htwEnv; subst hInEq
      exact extractCorePhaseConv_finish (bWords? := none) (tbVal? := none)
        hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
        hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData trivial hExtB hopEval
  | some bId =>
    cases bWords? with
    | none => exact False.elim hBiasInfo
    | some bWords =>
      obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c * (hx * vy)] bWords hBiasInfo
      have hInEq := lookupAll_triple hlu htxEnv htwEnv htbEnv; subst hInEq
      have hbSz' : bWords.size = outDims.c * (hx * vy) := by rw [hbSz, shapeProd_1d_eq]
      exact extractCorePhaseConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
        hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
        hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData ⟨htbSh, hbSz', htbData⟩ hExtB hopEval


end StepProofs

end Vane.Proofs
