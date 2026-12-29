module

import all Vane.Pool
public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Helpers

public section

/-!
# Per-Op fp16 Extraction: Pool and Reduce (`Vane.Proofs.CoreToHwx.Extract.Fp16Pool`)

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


theorem extractCorePool_step {ctx : StepCtx} {res : CoreExtractResult}
    {kind : Pool.PoolKind} {kh kw sh sw : Nat} {pad : Pool.PoolPad} {excl : Bool}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.pool kind kh kw sh sw pad excl) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .pool kind kh kw sh sw pad excl, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hOutLen4F, hext2⟩ := option_ite_none_some hext1; clear hext1
  obtain ⟨inId, inLog, inDims, rfl, hinSh, hext3⟩ := match_single_in_some hext2; clear hext2
  obtain ⟨hInLen4F, hext4⟩ := option_ite_none_some hext3; clear hext3
  dsimp only at hext4; revert hext4
  cases hRes : Vane.Pool.resolvePoolBackend
    { target := .h16, op := kind, dims := inDims,
      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
  | error _ => intro hext4; cases hext4
  | ok triple =>
    rcases triple with ⟨backend, gh, gw⟩; intro hext4
    obtain ⟨hOutOk, hext⟩ := option_ite_some_none hext4; clear hext4
    have hParseOut4D : parseDims4D? outTy.shape = some outDims :=
      parseDims4D?_of_len4 (eq_of_bne_false hOutLen4F) hOutLog
    have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
    have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
    obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
      resolve_in_val hPre hinSh
    have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
    have htxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] :=
      logicalToDims_of_len4 (htxSh.symm ▸ eq_of_bne_false hInLen4F) htxLog
    have hpX : parseDims4DList? txVal.shape = some inDims :=
      htxSh4D.symm ▸ parseDims4DList_of_pos (logicalToDims_pos htxLog)
    have hEqT : tensorValToTensorLogical inDims rxVal hrxLog =
        tensorValToTensor inDims txVal htxSh4D := by
      funext c0 r0 col0; exact hRPix c0 r0 col0
    change evalCorePoolVal kind kh kw sh sw pad excl txVal outTy = some [tyVal] at hopEval
    unfold evalCorePoolVal at hopEval
    rw [bne_fp16_false hFp16, ite_bf, hpX, hParseOut4D] at hopEval
    dsimp only at hopEval
    rw [dite_t htxSh4D, hRes] at hopEval; dsimp only at hopEval
    rw [hOutOk, ite_bt] at hopEval
    clear hlu hFp16 hOutLen4F hInLen4F hParseOut4D hRes hOutOk hinSh htxEnv htxSh htxLog hRPix
    cases backend <;> dsimp only at hext hopEval
    all_goals
      obtain ⟨hOk, hext'⟩ := option_ite_some_none hext; clear hext; cases hext'
      rw [hOk, ite_bt] at hopEval
      have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval)).1
      exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
          envSet_self .., fun ch r col => by subst hTyEq; rw [hEqT]; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col⟩

theorem neChanRed_synth_ok {synthBase nextSynthId : ValueId} {n : Nat}
    {sEnv' : CoreShapeEnv} {cEnvExt : Env UInt16} {inDims outDims : TensorDims} {tSq : Tensor UInt16 inDims}
    {rKind : NeChannelReduceKind} {rest : List (TensorVal UInt16)}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (h1n : 1 < n) :
    let tRd : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c rKind
        (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        r.val col.val
    DagNodeOk synthBase (nextSynthId + n) sEnv'
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId (tensorToTensorVal inDims tSq :: tensorToTensorVal outDims tRd :: rest))
      (.neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind) :=
  dagNodeOk_synth_to_synth hBaseLe (Nat.lt_trans Nat.zero_lt_one h1n) h1n rfl (Nat.add_zero _ ▸ rfl)
    ⟨_, _, logicalToDims_of_4D hinPos, logicalToDims_of_4D houtPos, setSynth_at0 _ _ _ _, setSynth_at1 _ _ _ _ _,
      fun ch r col => by
        rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
        dsimp only; congr 1; funext c' y' x'
        by_cases hc : c' < inDims.c ∧ y' < inDims.h ∧ x' < inDims.w
        · rw [dite_t hc, dite_t hc, tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
        · rw [dite_f hc, dite_f hc]⟩

theorem extractCoreReduce_sqAct3 {ctx : StepCtx}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal) (hInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp) (evalNeChannelReducePixel inDims.c rKind
        (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
          evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
        else 0x0000) r.val col.val))) :
    StepPost ctx outId tyVal
      ([.unary (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims .peSquare,
        .neChannelReduce ctx.nextSynthId (ctx.nextSynthId + 1) inDims outDims rKind,
        .unary (ctx.nextSynthId + 1) outId outDims (.neAct actOp)],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 2) := by
  let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c rKind
    (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
  refine finishSynthChain (n := 2) [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos (htyShRaw ▸ houtLog) (forall_mem_triple ?_ ?_ ?_)
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (Nat.zero_lt_succ _) rfl
  · exact neChanRed_synth_ok hPre.baseLe hinPos houtPos (Nat.succ_lt_succ Nat.zero_lt_one)
  · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl (Nat.succ_lt_succ Nat.zero_lt_one) (setSynth_at1 _ _ _ _ []) hTyEq

theorem extractCoreReduce_sqAddAct4 {ctx : StepCtx} {eps : UInt16}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal) (hInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp) (evalDagUnaryOp (.peChain none (some eps) none)
        (evalNeChannelReducePixel inDims.c rKind
          (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
          else 0x0000) r.val col.val)))) :
    StepPost ctx outId tyVal
      ([.unary (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims .peSquare,
        .neChannelReduce ctx.nextSynthId (ctx.nextSynthId + 1) inDims outDims rKind,
        .unary (ctx.nextSynthId + 1) (ctx.nextSynthId + 2) outDims (.peChain none (some eps) none),
        .unary (ctx.nextSynthId + 2) outId outDims (.neAct actOp)],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 3) := by
  let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c rKind
    (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
  let tPre : Tensor UInt16 outDims := fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
  refine finishSynthChain (n := 3)
    [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd, tensorToTensorVal outDims tPre]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos (htyShRaw ▸ houtLog) fun cn0 hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (Nat.zero_lt_succ _) rfl
  · exact neChanRed_synth_ok hPre.baseLe hinPos houtPos (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  · exact unary_synth_to_synth_ok hPre.baseLe houtPos rfl (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
  · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl
      (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at2 _ _ _ _ _ []) hTyEq

theorem extractCoreReduce_neChan {ctx : StepCtx} {res : CoreExtractResult} {nKind : NeChannelReduceKind}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hextN : (if inDims.c ≤ 65535 then
        some ([DagAneNode.neChannelReduce (resolveAlias ctx.aEnv inId) outId inDims outDims nKind],
          (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
       else none) = some res)
    (hopN : Option.map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT])
        (if inDims.c ≤ 65535 then some (fun _ r col => evalNeChannelReducePixel inDims.c nKind
          (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val) else none) = some [tyVal]) :
    StepPost ctx outId tyVal res := by
  obtain ⟨hcLim, hextN⟩ := ite_prop_some_none hextN; cases hextN
  rw [ite_t hcLim] at hopN; dsimp only [Option.map_some] at hopN
  have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopN)).1
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  exact finishSingle1In (.neChannelReduce (resolveAlias ctx.aEnv inId) outId inDims outDims nKind)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRInSh]; exact hrxEnv,
      envSet_self .., fun ch r col => by subst hTyEq; exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩

theorem extractCoreReduce_step {ctx : StepCtx} {res : CoreExtractResult} {op : Pool.ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reduce op axes keepDims eps) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .reduce op axes keepDims eps, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, houtLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  cases keepDims with
  | false => cases hext1
  | true =>
    obtain ⟨inId, inLog, inDims, rfl, hinSh, hext2⟩ := match_single_in_some hext1; clear hext1; revert hext2
    cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
    | none => intro hext2; cases hext2
    | some axTriple =>
      rcases axTriple with ⟨rc, rh, rw⟩; intro hext2
      obtain ⟨hExpShF, hext3⟩ := option_ite_none_some hext2; clear hext2
      obtain ⟨hBadOut, hext4⟩ := option_ite_none_some hext3; clear hext3
      have hExpEq : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) = true := by
        cases hb : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) with
        | true => rfl
        | false => have hne : (expectedReduceLogicalShape? inLog rc rh rw != some outTy.shape.toList) = true := by dsimp only [bne]; rw [hb]; rfl
                   rw [hne] at hExpShF; cases hExpShF
      let outLog := outTy.shape.toList
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
      obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, hInLt⟩ := resolve_in_val hPre hinSh
      have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
      have hinPos := logicalToDims_pos htxLog
      have hopEval0 : (evalCoreReduceTensor? op rc rh rw eps inDims outDims
          (tensorValToTensorLogical inDims rxVal hrxLog)).map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT]) = some [tyVal] := by
        change evalCoreReduceVal op axes true eps txVal outTy = some [tyVal] at hopEval
        unfold evalCoreReduceVal at hopEval; rw [bne_fp16_false hFp16, Bool.not_true, Bool.or_self, ite_bf] at hopEval
        have hRed := eq_of_opt3_dep htxLog houtLog (htxSh.symm ▸ hAx) (fun o1 ho1 o2 ho2 o3 =>
          match (generalizing := false) hIn : o1, hOut : o2, o3 with
          | some inD, some outD, some (rc', rh', rw') =>
            if expectedReduceLogicalShape? txVal.shape rc' rh' rw' == some outTy.shape.toList then
              (evalCoreReduceTensor? op rc' rh' rw' eps inD outD (tensorValToTensorLogical inD txVal (ho1.trans hIn))).map
                fun outT => [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) outT]
            else none
          | _, _, _ => none)
        have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
        have hExpTx : (expectedReduceLogicalShape? txVal.shape rc rh rw == some outTy.shape.toList) = true := htxSh.symm ▸ hExpEq
        dsimp only at hopEval'; rw [hExpTx, ite_bt] at hopEval'
        rwa [show tensorValToTensorLogical inDims txVal htxLog = tensorValToTensorLogical inDims rxVal hrxLog by funext ch r col; exact (hRPix ch r col).symm] at hopEval'
      clear hopEval hFp16 hExpShF hExpEq hAx hlu htxEnv htxSh htxLog hRPix hinSh
      rcases option_ite_elim hext4 with ⟨hPePath, hext5⟩ | ⟨hPePath, hext5⟩
      · clear hext4; obtain ⟨hPeOk, hE⟩ := option_ite_some_none hext5; clear hext5; cases hE
        unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0
        rw [hBadOut, ite_bf, hPePath, ite_bt, hPeOk, ite_bt] at hopEval0; dsimp only [Option.map_some] at hopEval0
        have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
        exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
            envSet_self .., fun ch r col => by subst hTyEq; exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩
      · clear hext4; obtain ⟨hNeC, hext6⟩ := option_ite_some_none hext5; clear hext5
        rcases option_ite_elim hext6 with ⟨hSup, hext7⟩ | ⟨hSup, hext7⟩
        · clear hext6; unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0
          rw [hBadOut, ite_bf, hPePath, ite_bf, hNeC, ite_bt, hSup, ite_bt] at hopEval0
          cases op with
          | max | min | sum => exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext7 hopEval0
          | mean =>
            by_cases hcMean : inDims.c ≤ 16384
            · rw [ite_t hcMean] at hext7 hopEval0; exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext7 hopEval0
            · rw [ite_f hcMean] at hext7; cases hext7
          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare => cases hSup
        · clear hext6; obtain ⟨hcLim, hextC⟩ := ite_prop_some_none hext7; clear hext7
          unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0 hextC
          rw [hBadOut, ite_bf, hPePath, ite_bf, hNeC, ite_bt, hSup, ite_bf, ite_t hcLim] at hopEval0
          clear hBadOut hPePath hNeC hSup hcLim
          have hInLt0 : resolveAlias ctx.aEnv inId < ctx.nextSynthId := Nat.lt_of_lt_of_le hInLt hPre.baseLe
          have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
          cases op with
          | rsqrtMeanSquare | rsqrtSumSquare =>
            obtain ⟨hBadR, hext1⟩ := option_ite_none_some hextC; clear hextC
            rw [hBadR, ite_bf] at hopEval0; revert hext1 hopEval0
            cases extractNeActOp? (.lut (.rsqrt 0.0)) with
            | none => intro _ hext1; cases hext1
            | some actOp =>
              intro hopEval0 hext1
              rcases option_ite_elim hext1 with ⟨hEps0, hE⟩ | ⟨hEps0, hE⟩
              · cases hE; rw [hEps0, ite_bt] at hopEval0; dsimp only [Option.map_some] at hopEval0
                exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt _ actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
              · cases hE; rw [hEps0, ite_bf] at hopEval0; dsimp only [Option.map_some] at hopEval0
                exact extractCoreReduce_sqAddAct4 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt _ actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
          | sumSquare =>
            cases hextC; dsimp only [Option.map_some] at hopEval0
            have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
            let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
            refine finishSynthChain (n := 1) [tensorToTensorVal inDims tSq] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
            · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos Nat.zero_lt_one rfl
            · exact dagNodeOk_synth_to_out hPre.baseLe hOutLt Nat.zero_lt_one rfl (Nat.add_zero _ ▸ rfl)
                ⟨_, tyVal, logicalToDims_of_4D hinPos, htyLog, setSynth_at0 _ _ _ [], by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self ..,
                  fun ch r col => by
                    subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]; dsimp only; congr 1; funext c' y' x'
                    by_cases hc : c' < inDims.c ∧ y' < inDims.h ∧ x' < inDims.w
                    · simp only [hc, tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos), tSq]
                    · simp only [hc, ↓reduceDIte]⟩
          | l2 =>
            revert hextC hopEval0; cases extractNeActOp? (.lut .sqrt) with
            | none => intro _ hextC; cases hextC
            | some actOp =>
              intro hopEval0 hextC; cases hextC; dsimp only [Option.map_some] at hopEval0
              exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt (.sum 0x3c00) actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
          | invSum =>
            revert hextC hopEval0; cases extractNeActOp? (.lut .inverse) with
            | none => intro _ hextC; cases hextC
            | some actOp =>
              intro hopEval0 hextC; cases hextC; dsimp only [Option.map_some] at hopEval0
              have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
              have hRxExt1 : Env.set ctx.cEnvExt outId tyVal (resolveAlias ctx.aEnv inId) = some rxVal := by
                rw [envSet_extAgree hPre.extAgree _ hInLt, hPresS _ rxLog inDims hRInSh]; exact hrxEnv
              let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c (.sum 0x3c00)
                (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                  tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
              refine finishSynthChain (n := 1) [tensorToTensorVal outDims tRd] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
              · exact dagNodeOk_in_to_synth hPre.baseLe hfreshS hInLt hRInSh Nat.zero_lt_one (Nat.add_zero _).symm rfl
                  ⟨rxVal, _, hrxLog, logicalToDims_of_4D houtPos, by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
                    setSynth_at0 _ _ _ [], fun ch r col => tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩
              · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos (Nat.add_zero _).symm Nat.zero_lt_one (setSynth_at0 _ _ _ []) hTyEq.symm
          | sum | mean | max | min | l1 => cases hextC


end StepProofs

end Vane.Proofs
