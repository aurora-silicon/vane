module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Helpers

public section

/-!
# Per-Op fp16 Extraction: Const, Unary, LUT, and Binary (`Vane.Proofs.CoreToHwx.Extract.Fp16Elem`)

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


-- ============================================================================
-- 3. Per-Op fp16 Extraction Step Soundness
-- ============================================================================

theorem extractCoreConst_step {ctx : StepCtx} {res : CoreExtractResult} {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q) (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals) (hopEval : coreFp16Sem.evalOp (.const payload) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  obtain ⟨hfreshS, hfreshC, _, hInNil, hPosDims, h2⟩ := extractCoreConst_nonQuant hNotQ hext
  subst hInNil; cases hlu
  cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
  | none => rw [hcw] at h2; cases h2
  | some words =>
    rw [hcw] at h2; cases h2
    change (if !outTy.hasPositiveDims then none
      else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
        | some ws => some [{ shape := outTy.shape.toList, data := fun idx => ws.getD idx.val 0x0000 }] | none => none) = some [tyVal] at hopEval
    rw [hPosDims, Bool.not_true, ite_bf, hcw] at hopEval
    have htyEq : { shape := outTy.shape.toList, data := fun idx => words.getD idx.val 0x0000 } = tyVal := (List.cons.inj (Option.some.inj hopEval)).1
    have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
    have hPresC := envSet_pres_const (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshC
    have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
    have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: ctx.constEnv) (Env.set ctx.cEnv outId tyVal) := by
      intro v sh ws hlv; dsimp only [lookupCoreConst] at hlv
      by_cases heq : outId = v
      · subst heq; rw [beq_self_eq_true, ite_bt] at hlv; rcases Prod.mk.inj (Option.some.inj hlv) with ⟨rfl, rfl⟩
        exact ⟨constPayloadToF16Words?_size hcw, tyVal, envSet_self .., htyShRaw, fun _ => by subst htyEq; rfl⟩
      · rw [beq_false_of_ne heq, ite_bf] at hlv; rw [hPresC v sh ws hlv]; exact hPre.constTyped v sh ws hlv
    have hPresConst : ∀ v sh ws, lookupCoreConst ctx.constEnv v = some (sh, ws) →
        lookupCoreConst ((outId, outTy.shape.toList, words) :: ctx.constEnv) v = some (sh, ws) := fun v _ _ hlv => by
      dsimp only [lookupCoreConst]; rw [beq_false_of_ne (fun h => by subst h; rw [hfreshC] at hlv; cases hlv)]; exact hlv
    exact ⟨rfl, ⟨Env.set ctx.cEnvExt outId tyVal, Nat.le_refl _, hPre.shapeLt, hPre.posDims,
      (fun v lsh d hlv => by rw [hPresS v lsh d hlv]; exact hPre.envTyped v lsh d hlv), hCTyped',
      coreAliasEnvValid_const hPre.aliasValid hPresS,
      coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) hPresConst hPresSyn1 hPre.matValid,
      envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree, hPresS, hPresSyn1, fun _ _ _ h => h, fun _ hm => by cases hm⟩⟩

def evalCoreUnaryBody (uop : ElemUnaryOp) (txVal : TensorVal UInt16)
    (outTy : TensorType) (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : txVal.shape = outTy.shape.toList) : Option (List (TensorVal UInt16)) :=
  have tx := tensorValToTensorLogical outD txVal (hsh ▸ hOut)
  match coreUnaryToDagOp? uop with
  | some dagOp =>
    some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => evalDagUnaryOp dagOp (tx ch r col))]
  | none => match uop with
    | .log => match extractNeActOp? (.lut .log2) with
      | some log2Act =>
        some [tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2))
            (evalDagUnaryOp (.neAct log2Act) (tx ch r col)))]
      | none => none
    | .softplus => match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2) with
      | some expAct, some log2Act =>
        some [tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2))
            (evalDagUnaryOp (.neAct log2Act)
              (evalDagUnaryOp (.peChain none (some f16PosOne) none)
                (evalDagUnaryOp (.neAct expAct) (tx ch r col)))))]
      | _, _ => none
    | _ => none

theorem evalCoreUnaryVal_eq {uop : ElemUnaryOp} {txVal : TensorVal UInt16}
    {outTy : TensorType} {inDims : TensorDims}
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some inDims)
    (hTxShOut : txVal.shape = outTy.shape.toList) :
    evalCoreUnaryVal uop txVal outTy = evalCoreUnaryBody uop txVal outTy inDims hOutLog hTxShOut := by
  unfold evalCoreUnaryVal
  rw [bne_fp16_false hFp16, ite_bf]
  have hRed := eq_of_opt_dep hOutLog (fun o ho =>
    match (generalizing := false) hOut : o with
    | none => none
    | some outD =>
      if hsh : txVal.shape = outTy.shape.toList then evalCoreUnaryBody uop txVal outTy outD (ho.trans hOut) hsh
      else none)
  refine hRed.trans ?_
  dsimp only; rw [dite_t hTxShOut]

theorem extractCoreElemUnary_step {ctx : StepCtx} {res : CoreExtractResult}
    {uop : ElemUnaryOp}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemUnary uop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .elemUnary uop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hinSh, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hdeq, hext⟩ := option_ite_none_some hext1; clear hext1
  have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false (bor_l hdeq)
  have hdeq' : inDims = outDims := tensorDims_eq_of_bne_false (bor_r hdeq)
  subst hdeq'
  have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, _, hrxLog, hRInSh, hrxEnv, hRPix, hRInLt⟩ := resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  have hEv := (evalCoreUnaryVal_eq hFp16 hOutLog (htxSh.trans hLogEq)).symm.trans hopEval
  dsimp only [evalCoreUnaryBody] at hEv
  clear hlu hopEval hFp16 hdeq htxEnv hinSh
  cases hdu : coreUnaryToDagOp? uop with
  | some dagOp =>
    rw [hdu] at hext hEv; cases hext
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
    exact finishSingle1In (.unary (resolveAlias ctx.aEnv inId) outId inDims dagOp)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
      ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix]⟩
  | none =>
    rw [hdu] at hext hEv; dsimp only at hext hEv
    cases uop with
    | log =>
      cases hLog2 : extractNeActOp? (.lut .log2) with
      | none => rw [hLog2] at hext; cases hext
      | some log2Act =>
        rw [hLog2] at hext hEv; cases hext
        have hTyEv : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
        let t0 : Tensor UInt16 inDims := fun ch r col =>
          evalDagUnaryOp (.neAct log2Act) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
        have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
            (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t0 ch r col)) :=
          hTyEv.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
            (by funext ch r col; dsimp only [t0]; rw [hRPix]))
        refine finishSynthChain (n := 1) [tensorToTensorVal inDims t0]
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
        · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos Nat.zero_lt_one rfl
        · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos (Nat.add_zero _).symm Nat.zero_lt_one
            (setSynth_at0 _ _ _ []) hTyEq
    | softplus =>
      cases hExp : extractNeActOp? (.lut .exp) with
      | none => rw [hExp] at hext; cases hext
      | some expAct =>
        cases hLog2 : extractNeActOp? (.lut .log2) with
        | none => rw [hExp, hLog2] at hext; cases hext
        | some log2Act =>
          rw [hExp, hLog2] at hext hEv; cases hext
          have hTyEv : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
          let t0 : Tensor UInt16 inDims := fun ch r col =>
            evalDagUnaryOp (.neAct expAct) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
          let t1 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.peChain none (some f16PosOne) none) (t0 ch r col)
          let t2 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.neAct log2Act) (t1 ch r col)
          have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
              (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t2 ch r col)) :=
            hTyEv.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
              (by funext ch r col; dsimp only [t2, t1, t0]; rw [hRPix]))
          refine finishSynthChain (n := 3)
            [tensorToTensorVal inDims t0, tensorToTensorVal inDims t1, tensorToTensorVal inDims t2]
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos (Nat.zero_lt_succ _) rfl
          · exact unary_synth_to_synth_ok hPre.baseLe houtPos (Nat.add_zero _).symm (Nat.zero_lt_succ _)
              (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (setSynth_at0 _ _ _ _) (setSynth_at1 _ _ _ _ _)
          · exact unary_synth_to_synth_ok hPre.baseLe houtPos rfl (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
          · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl
              (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at2 _ _ _ _ _ []) hTyEq
    | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
      cases hext

theorem extractCoreLut_step {ctx : StepCtx} {res : CoreExtractResult} {act : NeActSpec}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.lut act) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .lut act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hinSh : lookupLogicalShape ctx.sEnv inId with
  | none => intro hext1; cases hext1
  | some inEntry =>
    rcases inEntry with ⟨inLog, inDims⟩
    cases hact : extractNeActOp? act with
    | none => intro hext1; cases hext1
    | some actOp =>
      intro hext1; obtain ⟨hdeq, hext⟩ := option_ite_none_some hext1; clear hext1
      have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false (bor_l hdeq)
      have hdeq' : inDims = outDims := tensorDims_eq_of_bne_false (bor_r hdeq)
      subst hdeq'; cases hext
      have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
      obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, _, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ := resolve_in_val hPre hinSh
      have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
      change (if outTy.dtype != .fp16 then none
        else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
          | some actOp', some outD =>
            if hsh : txVal.shape = outTy.shape.toList then
              some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => actOp'.eval (tensorValToTensorLogical outD txVal (hsh ▸ hOut) ch r col))]
            else none
          | _, _ => none) = some [tyVal] at hopEval
      rw [bne_fp16_false hFp16, ite_bf] at hopEval
      have hRed := eq_of_opt2_dep hact hOutLog (fun o1 o2 ho2 =>
        match (generalizing := false) o1, hOut : o2 with
        | some actOp', some outD =>
          if hsh : txVal.shape = outTy.shape.toList then
            some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col => actOp'.eval (tensorValToTensorLogical outD txVal (hsh ▸ (ho2.trans hOut)) ch r col))]
          else none
        | _, _ => none)
      have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
      dsimp only at hopEval'; rw [dite_t (htxSh.trans hLogEq)] at hopEval'
      have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
      exact finishSingle1In (.unary (resolveAlias ctx.aEnv inId) outId inDims (.neAct actOp))
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rLogSh inDims hRInSh]; exact hrxEnv,
          envSet_self .., fun ch r col => by subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]; rfl⟩

theorem extractCoreConstBinary?_qEnv_eq {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat}
    {outDims xDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    mat'.qEnv = mat.qEnv := by
  unfold extractCoreConstBinary? at h
  have h1 := opt_guard_f (opt_guard_f h); clear h; revert h1
  cases alignToLogical? xLog outLog with
  | none => intro h1; cases h1
  | some _ =>
    cases alignToLogical? cSh outLog with
    | none => intro h1; cases h1
    | some cDims =>
      intro h1; have h2 := opt_guard_f (opt_guard_f h1); clear h1; revert h2
      cases (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then uniformFiniteF16? cWords else none) with
      | some _ =>
        intro h2; cases bop with
        | add | mul => exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | sub => cases constOnLeft <;> exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | div => revert h2; cases extractNeActOp? (.lut .inverse) with
          | none => intro h2; cases h2 | some _ => intro h2; cases constOnLeft <;> exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | max | min => cases h2
      | none =>
        intro h2; have h3 := opt_guard_f h2; clear h2; revert h3
        cases coreBinaryToPeBinOp? bop with
        | some _ => intro h3; rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj h3)).2).1]; exact bindStaticConst_qEnv mat cId cDims cWords nextSynthId
        | none => cases extractNeActOp? (.lut .inverse) with
          | none => intro h3; cases h3
          | some _ => intro h3; rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj h3)).2).1]; exact bindStaticConst_qEnv mat cId cDims cWords nextSynthId

theorem alignToLogical_of_bne_false {l outLog : List Nat} {d0 : TensorDims} (h : (alignToLogical? l outLog != some d0) = false) :
    alignToLogical? l outLog = some d0 := by
  cases ha : alignToLogical? l outLog with
  | none => rw [ha] at h; cases h
  | some d =>
    rw [ha] at h; cases hb : (d == d0) with
    | true => rw [tensorDims_eq_of_beq hb]
    | false => have hne : (some d != some d0) = true := by change (!(d == d0)) = true; rw [hb]; rfl
               rw [hne] at h; cases h

theorem extractCoreElemBinary_const_finish {ctx : StepCtx} {res : CoreExtractResult} {bop : ElemBinaryOp}
    {outId xId cId : ValueId} {xLog cSh : List Nat} {xDims outDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (hfp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyShRaw : tyVal.shape = outTy.shape.toList) (hxSh : lookupLogicalShape ctx.sEnv xId = some (xLog, xDims))
    (hCLu : lookupCoreConst ctx.constEnv cId = some (cSh, cWords))
    (hlu : lookupAll ctx.cEnv (if constOnLeft then [cId, xId] else [xId, cId]) = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (hext : (extractCoreConstBinary? bop outId outTy.shape.toList outDims
        (resolveAlias ctx.aEnv xId) xLog xDims cId cSh cWords constOnLeft ctx.mat ctx.nextSynthId).map
      (fun (nds, mat1, nid1) => (nds, (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat1, nid1)) = some res) :
    StepPost ctx outId tyVal res := by
  simp only [Option.map_eq_some_iff] at hext; rcases hext with ⟨⟨nodes, mat1, nid1⟩, hCb, rfl⟩
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
  obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hPre.constTyped cId cSh cWords hCLu
  have hInEq : inVals = if constOnLeft then [tcVal, txVal] else [txVal, tcVal] := by
    cases constOnLeft; exact lookupAll_pair hlu htxEnv htcEnv; exact lookupAll_pair hlu htcEnv htxEnv
  subst hInEq
  obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
    extractCoreConstBinary_step (constOnLeft := constOnLeft)
      hPre.baseLe hOutLt hfreshS hRXSh hCLu hPre.shapeLt hPre.posDims hPre.envTyped houtPos rfl hOutLog hfp16
      hrxEnv hrxLog htxSh htxLog hRXPix htcEnv htcSh htcData htyLog hPre.extAgree
      (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS)
      (lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS)
      hPre.matValid hCb (by cases constOnLeft <;> exact hopEval)
  exact finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
    (extractCoreConstBinary?_qEnv_eq hCb) hNextLe hAgree' hPresSyn' hMatValid'
    (fun cn hcn => have hS := hNodesSat cn hcn; ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩)

theorem extractCoreElemBinary_step {ctx : StepCtx} {res : CoreExtractResult}
    {bop : ElemBinaryOp}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .elemBinary bop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hfp16, outDims, hOutLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  let outLog := outTy.shape.toList
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hxSh : lookupLogicalShape ctx.sEnv xId with
  | some xEntry =>
    rcases xEntry with ⟨xLog, xDims⟩
    cases hzSh : lookupLogicalShape ctx.sEnv zId with
    | some zEntry =>
      rcases zEntry with ⟨zLog, zDims⟩; intro hext1
      obtain ⟨hCondF, hext⟩ := option_ite_none_some hext1; clear hext1
      obtain ⟨h2, hAlignX, hAlignZ, hbc⟩ := bor4 hCondF; clear hCondF
      have hMaxLen : max xLog.length zLog.length = outLog.length := eq_of_bne_false (bor_l (bor_l h2))
      have hAlignX : alignToLogical? xLog outLog = some xDims := alignToLogical_of_bne_false hAlignX
      have hAlignZ : alignToLogical? zLog outLog = some zDims := alignToLogical_of_bne_false hAlignZ
      have hbc : bcastCompatible xDims zDims outDims = true := eq_true_of_not_eq_false hbc
      clear h2
      obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, hXLt⟩ :=
        resolve_in_val hPre hxSh
      obtain ⟨tzVal, rzVal, rzLog, htzEnv, htzSh, htzLog, hrzLog, hRZSh, hrzEnv, hRZPix, hZLt⟩ :=
        resolve_in_val hPre hzSh
      have hInEq := lookupAll_pair hlu htxEnv htzEnv; subst hInEq
      have hxp := logicalToDims_pos htxLog; have hzp := logicalToDims_pos htzLog
      have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := shapeProd_of_logicalToDims htxLog
      have hZProd : shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) := shapeProd_of_logicalToDims htzLog
      obtain ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
      have hcond : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
          shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) ∧
          outDims = bcastDims xDims zDims := ⟨hXProd, hZProd, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      have hAlignX' : alignToLogical? txVal.shape outTy.shape.toList = some xDims := htxSh.symm ▸ hAlignX
      have hAlignZ' : alignToLogical? tzVal.shape outTy.shape.toList = some zDims := htzSh.symm ▸ hAlignZ
      have hMaxF : (max txVal.shape.length tzVal.shape.length != outTy.shape.toList.length) = false := by
        rw [htxSh, htzSh, hMaxLen]; exact bne_self_eq_false _
      change evalCoreBinaryVal bop txVal tzVal outTy = some [tyVal] at hopEval
      unfold evalCoreBinaryVal at hopEval; dsimp only at hopEval
      rw [bne_fp16_false hfp16, ite_bf, hMaxF, ite_bf] at hopEval
      have hRed := eq_of_opt_dep hOutLog (fun o ho =>
        match (generalizing := false) hOut : o with
        | none => none
        | some outD =>
          match (generalizing := false) alignToLogical? txVal.shape outTy.shape.toList,
                alignToLogical? tzVal.shape outTy.shape.toList with
          | some dx, some dz =>
            if h : shapeProd txVal.shape = dx.c * (dx.h * dx.w) ∧
                   shapeProd tzVal.shape = dz.c * (dz.h * dz.w) ∧
                   outD = bcastDims dx dz then
              if hb : BcastValid dx outD ∧ BcastValid dz outD then
                let tx := tensorValToTensorAligned dx txVal h.1
                let tz := tensorValToTensorAligned dz tzVal h.2.1
                match (generalizing := false) coreBinaryToPeBinOp? bop with
                | some peBin =>
                  some [tensorToTensorValLogical outTy.shape.toList outD (ho.trans hOut)
                    (fun ch r col => peF16Binary (peBinOpToMachine peBin) (tx.bget hb.1 ch r col) (tz.bget hb.2 ch r col))]
                | none =>
                  match (generalizing := false) extractNeActOp? (.lut .inverse) with
                  | some invAct =>
                    some [tensorToTensorValLogical outTy.shape.toList outD (ho.trans hOut)
                      (fun ch r col => peF16Binary .mul (tx.bget hb.1 ch r col) (invAct.eval (tz.bget hb.2 ch r col)))]
                  | none => none
              else none
            else none
          | _, _ => none)
      have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
      dsimp only at hopEval'; rw [hAlignX', hAlignZ'] at hopEval'; dsimp only at hopEval'
      rw [dite_t hcond, dite_t hb] at hopEval'
      have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd =
          tensorValToTensorLogical xDims rxVal hrxLog := by funext ch r col; exact (hRXPix ch r col).symm
      have hAlignedZEq : tensorValToTensorAligned zDims tzVal hZProd =
          tensorValToTensorLogical zDims rzVal hrzLog := by funext ch r col; exact (hRZPix ch r col).symm
      clear hopEval hRed hlu hfp16 hMaxLen hMaxF hAlignX hAlignZ hAlignX' hAlignZ' hbc hxp houtEq hxSh hzSh htxEnv htzEnv htxSh htzSh htxLog htzLog hRXPix hRZPix
      cases hbin : coreBinaryToPeBinOp? bop with
      | some peBin =>
        rw [hbin] at hext hopEval'; cases hext
        have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
        refine finishSingle (.binary (resolveAlias ctx.aEnv xId) (resolveAlias ctx.aEnv zId) outId xDims zDims outDims peBin false)
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_
          (forall_mem_pair (isSome_of_eq_some hRXSh) (isSome_of_eq_some hRZSh))
        exact ⟨rfl, rxVal, rzVal, tyVal, hrxLog, hrzLog, htyLog, hbx, hbz,
          by rw [hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
          by rw [hPresS _ rzLog zDims hRZSh]; exact hrzEnv,
          envSet_self .., fun ch r col => by
            subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]⟩
      | none =>
        rw [hbin] at hext hopEval'; dsimp only at hext hopEval'
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hext; cases hext
        | some invAct =>
          rw [hInv] at hext hopEval'; cases hext
          have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
          let tInv : TensorVal UInt16 := tensorToTensorVal zDims
            (fun ch r col => invAct.eval (tensorValToTensorLogical zDims rzVal hrzLog ch r col))
          have hTInvLog : logicalToDims? tInv.shape = some zDims := logicalToDims_of_4D hzp
          have hXLt0 : resolveAlias ctx.aEnv xId < ctx.nextSynthId := Nat.lt_of_lt_of_le hXLt hPre.baseLe
          have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
          refine finishSynthChain (n := 1) [tInv] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
          · exact unary_in_to_synth_ok hPre hfreshS hZLt hRZSh hrzEnv hzp Nat.zero_lt_one rfl
          · refine ⟨⟨rfl, rxVal, tInv, tyVal, hrxLog, hTInvLog, htyLog, hbx, hbz,
                by rw [setSynth_lt _ _ _ hXLt0, hAgree1 _ hXLt, hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
                setSynth_at0 _ _ tInv [],
                by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self ..,
                fun ch r col => by
                  subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]
                  have hInvBget : (tensorValToTensorLogical zDims tInv hTInvLog).bget hbz ch r col =
                      invAct.eval ((tensorValToTensorLogical zDims rzVal hrzLog).bget hbz ch r col) := by
                    unfold Tensor.bget; exact tensorToTensorVal_data_flatIdx4D zDims _ _ _ _
                  rw [hInvBget]; rfl⟩,
              Nat.lt_succ_of_lt hOutLt0, fun _ => lookupLogicalShape_head_isSome ..,
              forall_mem_pair
                ⟨Nat.lt_succ_of_lt hXLt0, fun _ => isSome_of_eq_some (hPresShape _ rxLog xDims hRXSh)⟩
                ⟨Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hPre.baseLe)⟩⟩
    | none =>
      cases hCLu : lookupCoreConst ctx.constEnv zId with
      | none => intro hext1; cases hext1
      | some cPair =>
        rcases cPair with ⟨cSh, cWords⟩; intro hext1
        exact extractCoreElemBinary_const_finish (constOnLeft := false) hPre hOutLt hfreshS hfreshC
          hfp16 hOutLog houtPos htyShRaw hxSh hCLu hlu hopEval hext1
  | none =>
    cases hzSh : lookupLogicalShape ctx.sEnv zId with
    | none => intro hext1; cases hext1
    | some zEntry =>
      rcases zEntry with ⟨zLog, zDims⟩
      cases hCLu : lookupCoreConst ctx.constEnv xId with
      | none => intro hext1; cases hext1
      | some cPair =>
        rcases cPair with ⟨cSh, cWords⟩; intro hext1
        exact extractCoreElemBinary_const_finish (constOnLeft := true) hPre hOutLt hfreshS hfreshC
          hfp16 hOutLog houtPos htyShRaw hzSh hCLu hlu hopEval hext1


end StepProofs

end Vane.Proofs
