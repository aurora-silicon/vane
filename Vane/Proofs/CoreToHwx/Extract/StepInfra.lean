module

public import Vane.Proofs.CoreToHwx.ConstBinary
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Helpers
public import Vane.Proofs.CoreToHwx.Common

public section

/-!
# Shared Step Invariants, Postconditions, and Step-Closing Builders (`Vane.Proofs.CoreToHwx.Extract.StepInfra`)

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

-- ============================================================================
-- 2. Shared Step Invariants, Postconditions, and Step-Closing Builders
-- ============================================================================

abbrev CoreExtractResult :=
  List DagAneNode × CoreShapeEnv × CoreConstEnv × CoreAliasEnv × CoreMatState × ValueId

structure ExtractStepPre
    (synthBase nextSynthId : ValueId)
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState)
    (cEnv cEnvExt : Env UInt16) : Prop where
  baseLe : synthBase ≤ nextSynthId
  shapeLt : ∀ p ∈ sEnv, p.1 < synthBase
  posDims : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w
  envTyped : CoreEnvTyped sEnv cEnv
  constTyped : CoreConstEnvTyped constEnv cEnv
  aliasValid : CoreAliasEnvValid sEnv aEnv cEnv
  matValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat
  extAgree : ∀ v < synthBase, cEnvExt v = cEnv v

structure DagNodeOk (synthBase nextSynthId' : ValueId) (sEnv' : CoreShapeEnv)
    (cEnvExt' : Env UInt16) (cn : DagAneNode) : Prop where
  sat : CoreNodeSatisfied cEnvExt' cn
  outLt : cn.outId < nextSynthId'
  outShape : cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true
  inProps : ∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true)

inductive ExtractStepPostCore
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop where
  | mk (cEnvExt' : Env UInt16)
      (nextLe : nextSynthId ≤ nextSynthId')
      (shapeLt : ∀ p ∈ sEnv', p.1 < synthBase)
      (posDims : ∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
      (envTyped : CoreEnvTyped sEnv' cEnv')
      (constTyped : CoreConstEnvTyped constEnv' cEnv')
      (aliasValid : CoreAliasEnvValid sEnv' aEnv' cEnv')
      (matValid : CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat')
      (extAgree : ∀ v < synthBase, cEnvExt' v = cEnv' v)
      (presS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v)
      (presSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
      (presShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d))
      (nodesOk : ∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' sEnv' cEnvExt' cn)

structure ExtractStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop where
  qEnvEq : mat'.qEnv = mat.qEnv
  core : ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1 cEnv cEnv' cEnvExt

structure ExtractQuantStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (qEnv qEnv' : Env CoreQuantScalar) (cEnvExt : Env UInt16) : Prop where
  qTyped : CoreQuantEnvTyped mat'.qEnv qEnv'
  core : ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1
    (unliftFp16Env qEnv) (unliftFp16Env qEnv') cEnvExt

structure StepCtx where
  synthBase : ValueId
  nextSynthId : ValueId
  sEnv : CoreShapeEnv
  constEnv : CoreConstEnv
  aEnv : CoreAliasEnv
  mat : CoreMatState
  cEnv : Env UInt16
  cEnvExt : Env UInt16

@[expose]
def StepPre (ctx : StepCtx) : Prop :=
  ExtractStepPre ctx.synthBase ctx.nextSynthId ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.cEnv ctx.cEnvExt

@[expose]
def StepPost (ctx : StepCtx) (outId : ValueId) (tyVal : TensorVal UInt16) (res : CoreExtractResult) : Prop :=
  ExtractStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2
    ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 ctx.mat res.2.2.2.2.1 res.1
    ctx.cEnv (Env.set ctx.cEnv outId tyVal) ctx.cEnvExt

@[expose]
def QuantStepPost (ctx : StepCtx) (qEnv qEnv' : Env CoreQuantScalar) (res : CoreExtractResult) : Prop :=
  ExtractQuantStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2
    ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.1
    qEnv qEnv' ctx.cEnvExt


section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


theorem evalNode_coreFp16_single_out
    {cEnv cEnv' : Env UInt16} {op : CoreOp}
    (hev : evalNode coreFp16Sem cEnv ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some cEnv') :
    ∃ inVals tyVal,
      lookupAll cEnv ins = some inVals ∧
      coreFp16Sem.evalOp op inVals [outTy] = some [tyVal] ∧
      tyVal.shape = outTy.shape.toList ∧
      cEnv' = Env.set cEnv outId tyVal := by
  unfold evalNode at hev
  cases hlu : lookupAll cEnv ins with
  | none => rw [hlu] at hev; cases hev
  | some inVals =>
    rw [hlu] at hev; simp only [List.map_cons, List.map_nil] at hev
    cases hopEval : coreFp16Sem.evalOp op inVals [outTy] with
    | none => rw [hopEval] at hev; cases hev
    | some outVals =>
      rw [hopEval] at hev
      obtain ⟨hsm, hbind⟩ := option_ite_some_none hev
      have houtValsLen := coreFp16Sem.evalOp_len op inVals [outTy] outVals hopEval
      rcases outVals with _ | ⟨tyVal, _ | _⟩
      · cases houtValsLen
      · simp only [shapesMatch, Bool.and_true] at hsm
        exact ⟨inVals, tyVal, rfl, hopEval, list_eq_of_beq hsm, (Option.some.inj hbind).symm⟩
      · cases houtValsLen

theorem envSet_pres_shape {sEnv : CoreShapeEnv} {cEnv : Env UInt16} (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v := fun v _ _ hlv =>
  envSet_ne cEnv (fun h => by subst h; rw [hfreshS] at hlv; cases hlv) tyVal
theorem envSet_pres_const {constEnv : CoreConstEnv} {cEnv : Env UInt16} (hfreshC : lookupCoreConst constEnv outId = none) :
    ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → Env.set cEnv outId tyVal v = cEnv v := fun v _ _ hlv =>
  envSet_ne cEnv (fun h => by subst h; rw [hfreshC] at hlv; cases hlv) tyVal
theorem lookupLogicalShape_lt {synthBase : ValueId} {sEnv : CoreShapeEnv} (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    {v : ValueId} {logSh : List Nat} {d : TensorDims} (hlv : lookupLogicalShape sEnv v = some (logSh, d)) : v < synthBase := by
  obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv; exact hpid ▸ hShapeLt p hp
theorem lookupLogicalShape_cons_pres {sEnv : CoreShapeEnv} {outLog : List Nat} {outDims : TensorDims}
    (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
  intro v logSh d hlv; have hne : outId ≠ v := fun h => by subst h; rw [hfreshS] at hlv; cases hlv
  dsimp only [lookupLogicalShape]; rw [beq_false_of_ne hne]; exact hlv
theorem envSet_extAgree {synthBase : ValueId} {cEnv cEnvExt : Env UInt16} (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v) :
    ∀ v < synthBase, Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
  intro v hv; by_cases heq : v = outId
  · subst heq; rw [envSet_self, envSet_self]
  · rw [envSet_ne _ heq, envSet_ne _ heq, hExtAgree v hv]
theorem envSet_presSynth {synthBase nextSynthId : ValueId} {cEnvExt : Env UInt16} (hOutLt : outId < synthBase) :
    ∀ v, synthBase ≤ v → v < nextSynthId → Env.set cEnvExt outId tyVal v = cEnvExt v :=
  fun _ hlo _ => envSet_ne cEnvExt (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) tyVal

inductive ResolveInVal (ctx : StepCtx) (inId : ValueId) (inLog : List Nat) (inDims : TensorDims) : Prop where
  | mk (txVal rxVal : TensorVal UInt16) (rLogSh : List Nat)
      (txEnv : ctx.cEnv inId = some txVal) (txSh : txVal.shape = inLog)
      (txLog : logicalToDims? txVal.shape = some inDims) (rxLog : logicalToDims? rxVal.shape = some inDims)
      (rInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rLogSh, inDims))
      (rxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
      (rPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal rxLog ch r col = tensorValToTensorLogical inDims txVal txLog ch r col)
      (rInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)

theorem resolve_in_val {ctx : StepCtx} {inId : ValueId} {inLog : List Nat} {inDims : TensorDims}
    (hPre : StepPre ctx) (hinSh : lookupLogicalShape ctx.sEnv inId = some (inLog, inDims)) : ResolveInVal ctx inId inLog inDims := by
  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := hPre.envTyped inId inLog inDims hinSh
  obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hPre.aliasValid.2 inId inLog inDims hinSh
  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
  exact ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, lookupLogicalShape_lt hPre.shapeLt hRInSh⟩

theorem coreAliasEnvValid_of_agree {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv} {cEnv1 cEnv2 : Env UInt16}
    (hVal : CoreAliasEnvValid sEnv aEnv cEnv1) (hPres : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) → cEnv2 v = cEnv1 v) :
    CoreAliasEnvValid sEnv aEnv cEnv2 :=
  ⟨hVal.1, fun v lsh d hlu => by
    obtain ⟨rLog, hrLu, hrFn⟩ := hVal.2 v lsh d hlu
    exact ⟨rLog, hrLu, fun t hsh ht => by
      rw [hPres v lsh d hlu] at ht; obtain ⟨rt, hrtSh, hrtEnv, hPix⟩ := hrFn t hsh ht
      exact ⟨rt, hrtSh, by rw [hPres _ rLog d hrLu]; exact hrtEnv, hPix⟩⟩⟩

theorem coreQuantEnvTyped_of_agree {qEnvM : CoreQuantEnv} {qEnv1 qEnv2 : Env CoreQuantScalar}
    (hqtyped : CoreQuantEnvTyped qEnvM qEnv1) (hAgree : ∀ v isDeq qSh qW, lookupCoreQuant qEnvM v = some (isDeq, qSh, qW) → qEnv2 v = qEnv1 v) :
    CoreQuantEnvTyped qEnvM qEnv2 := by
  intro v isDeq qSh qW hlu; have hEqV := hAgree v isDeq qSh qW hlu
  obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW hlu
  refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
  cases isDeq with
  | false => dsimp only at h7 ⊢; rw [hEqV]; exact h7
  | true => rcases h7 with ⟨t, ht, hShT, hDataT⟩; exact ⟨t, by rw [hEqV]; exact ht, hShT, hDataT⟩

theorem forall_mem_singleton {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ [a], P x := by
  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ha
theorem forall_mem_pair {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) : ∀ x ∈ [a, b], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ha; exact hb
theorem forall_mem_triple {α : Type} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc

theorem extractCoreConst_nonQuant {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    lookupLogicalShape sEnv outId = none ∧ lookupCoreConst constEnv outId = none ∧
    lookupCoreQuant mat.qEnv outId = none ∧ ins = [] ∧ outTy.hasPositiveDims = true ∧
    (match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
      | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
      | none => none) = some res := by
  have hNonQ :
      (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome then none
       else if !(Array.mk ins).isEmpty || !outTy.hasPositiveDims then none
       else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
         | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
         | none => none) = some res := by
    cases payload with
    | quant q => exact absurd rfl (hNotQ q)
    | fp16 _ | f32 _ => exact hext
  obtain ⟨hfS, hfC, hfQ, h1⟩ := fresh_guard_some sEnv constEnv mat outId hNonQ
  obtain ⟨hCond, h2⟩ := option_ite_none_some h1
  exact ⟨hfS, hfC, hfQ,
    array_toList_nil_of_isEmpty (eq_true_of_not_eq_false (bor_l hCond)),
    eq_true_of_not_eq_false (bor_r hCond), h2⟩

theorem finishShapeExtBase {ctx : StepCtx} {cNodes1 : List DagAneNode} {aEnv' : CoreAliasEnv}
    {mat' : CoreMatState} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = ctx.mat.qEnv) (hNextLe : ctx.nextSynthId ≤ nextSynthId')
    (hAlias' : CoreAliasEnvValid ((outId, outLog, outDims) :: ctx.sEnv) aEnv' (Env.set ctx.cEnv outId tyVal))
    (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hMat' : CoreMatStateValid ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) ctx.constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, aEnv', mat', nextSynthId') := by
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hPresC := envSet_pres_const (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshC
  have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: ctx.sEnv) (Env.set ctx.cEnv outId tyVal) := by
    intro v lsh d hlv; dsimp only [lookupLogicalShape] at hlv
    by_cases heq : outId = v
    · subst heq; rw [beq_self_eq_true, ite_bt] at hlv; rcases Prod.mk.inj (Option.some.inj hlv) with ⟨rfl, rfl⟩
      exact ⟨tyVal, envSet_self .., htyShRaw, htyLog⟩
    · rw [beq_false_of_ne heq, ite_bf] at hlv; rw [hPresS v lsh d hlv]; exact hPre.envTyped v lsh d hlv
  exact ⟨hQEnvEq, ⟨cEnvExt', hNextLe,
    (fun p hm => (List.mem_cons.mp hm).elim (· ▸ hOutLt) (hPre.shapeLt p)),
    (fun p hm => (List.mem_cons.mp hm).elim (· ▸ houtPos) (hPre.posDims p)),
    hTyped', (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hPre.constTyped v sh ws hlv),
    hAlias', hMat', hAgree', hPresS, hPresSyn', lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS, hNodesOk⟩⟩

theorem finishShapeExt {ctx : StepCtx} {cNodes1 : List DagAneNode} {mat' : CoreMatState} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = ctx.mat.qEnv) (hNextLe : ctx.nextSynthId ≤ nextSynthId')
    (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hMat' : CoreMatStateValid ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) ctx.constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat', nextSynthId') :=
  finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hQEnvEq hNextLe
    (coreAliasEnvValid_step hPre.aliasValid hfreshS (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS)
      (lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS)) hAgree' hPresSyn' hMat' hNodesOk

theorem finishShapeExtSameMat {ctx : StepCtx} {cNodes1 : List DagAneNode} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNextLe : ctx.nextSynthId ≤ nextSynthId') (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, nextSynthId') :=
  finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl hNextLe hAgree' hPresSyn'
    (coreMatStateValid_mono hNextLe (lookupLogicalShape_cons_pres hfreshS) (fun _ _ _ h => h) hPresSyn' hPre.matValid) hNodesOk

theorem finishSingle {ctx : StepCtx} (cn : DagAneNode) (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims) (hCnOut : cn.outId = outId)
    (hSat : CoreNodeSatisfied (Env.set ctx.cEnv outId tyVal) cn) (hInSome : ∀ v ∈ cn.inIds, (lookupLogicalShape ctx.sEnv v).isSome = true) :
    StepPost ctx outId tyVal ([cn], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  refine finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (Nat.le_refl _) hAgree1 hPresSyn1 (forall_mem_singleton ?_)
  refine ⟨coreNodeSatisfied_of_agree hSat (hAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
      have hs := hInSome v hv; cases hlv : lookupLogicalShape ctx.sEnv v with
      | none => rw [hlv] at hs; cases hs | some _ => exact hAgree1 v (lookupLogicalShape_lt hPre.shapeLt hlv)),
    Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hPre.baseLe, fun _ => by rw [hCnOut]; exact lookupLogicalShape_head_isSome .., fun v hv => ?_⟩
  have hs := hInSome v hv; cases hlv : lookupLogicalShape ctx.sEnv v with
  | none => rw [hlv] at hs; cases hs
  | some entry => exact ⟨Nat.lt_of_lt_of_le (lookupLogicalShape_lt hPre.shapeLt hlv) hPre.baseLe, fun _ => isSome_of_eq_some (hPresShape v entry.1 entry.2 hlv)⟩

theorem finishSingle1In {ctx : StepCtx} {inV : ValueId} {inVLog : List Nat} {inVDims : TensorDims} (cn : DagAneNode)
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hInSh : lookupLogicalShape ctx.sEnv inV = some (inVLog, inVDims)) (hCnOut : cn.outId = outId) (hCnIn : cn.inIds = [inV])
    (hSat : CoreNodeSatisfied (Env.set ctx.cEnv outId tyVal) cn) :
    StepPost ctx outId tyVal ([cn], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle cn hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hCnOut hSat fun v hv => by
    rw [hCnIn, List.mem_singleton] at hv; subst hv; exact isSome_of_eq_some hInSh

theorem finishAlias {ctx : StepCtx} {inLog : List Nat} (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hInSh : lookupLogicalShape ctx.sEnv inId = some (inLog, outDims)) (hInEnv : ctx.cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal htyLog ch r col = tensorValToTensorLogical outDims txVal hInLog ch r col) :
    StepPost ctx outId tyVal ([], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
  exact finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl (Nat.le_refl _)
    (coreAliasEnvValid_alias hPre.aliasValid hInSh hInEnv hInLog htyLog hPix (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS) hPresShape)
    (envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree) hPresSyn1
    (coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSyn1 hPre.matValid) (fun _ hm => by cases hm)

def setSynth (base : Env UInt16) (startId : ValueId) : List (TensorVal UInt16) → Env UInt16
  | [] => base
  | tv :: rest => setSynth (Env.set base startId tv) (startId + 1) rest

theorem setSynth_lt (base : Env UInt16) : ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) {v : ValueId},
    v < startId → setSynth base startId tvs v = base v
  | _, [], _, _ => rfl
  | startId, tv :: rest, _, hv => by
    dsimp only [setSynth]; rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_of_lt hv)]
    exact envSet_ne base (Nat.ne_of_lt hv) tv
theorem setSynth_at (base : Env UInt16) : ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) (k : Nat) (hk : k < tvs.length),
    setSynth base startId tvs (startId + k) = some tvs[k]
  | startId, tv :: rest, 0, _ => by
    simp only [setSynth, Nat.add_zero, List.getElem_cons_zero]
    rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_self startId)]; exact envSet_self base startId tv
  | startId, tv :: rest, k + 1, hk => by
    dsimp only [setSynth, List.getElem_cons_succ]
    rw [show startId + (k + 1) = (startId + 1) + k from by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    exact setSynth_at (Env.set base startId tv) (startId + 1) rest k (Nat.lt_of_succ_lt_succ hk)
theorem setSynth_at0 (base : Env UInt16) (startId : ValueId) (tv0 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: rest) startId = some tv0 := by
  have h := setSynth_at base startId (tv0 :: rest) 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h; exact h
theorem setSynth_at1 (base : Env UInt16) (startId : ValueId) (tv0 tv1 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: rest) (startId + 1) = some tv1 :=
  setSynth_at base startId (tv0 :: tv1 :: rest) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
theorem setSynth_at2 (base : Env UInt16) (startId : ValueId) (tv0 tv1 tv2 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: tv2 :: rest) (startId + 2) = some tv2 :=
  setSynth_at base startId (tv0 :: tv1 :: tv2 :: rest) 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

theorem finishSynthChain {ctx : StepCtx} {cNodes1 : List DagAneNode} {n : Nat} (tvs : List (TensorVal UInt16))
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase (ctx.nextSynthId + n) ((outId, outLog, outDims) :: ctx.sEnv)
      (setSynth (Env.set ctx.cEnvExt outId tyVal) ctx.nextSynthId tvs) cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + n) :=
  finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (Nat.le_add_right _ _)
    (fun v hv => by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hv hPre.baseLe)]; exact envSet_extAgree hPre.extAgree v hv)
    (fun v hlo hhi => by rw [setSynth_lt _ _ _ hhi]; exact envSet_presSynth hOutLt v hlo hhi) hNodesOk

theorem dagNodeOk_in_to_synth {synthBase nextSynthId outId inV : ValueId} {k n : Nat}
    {sEnv : CoreShapeEnv} {outLog inLog : List Nat} {outDims inDims : TensorDims} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hfreshS : lookupLogicalShape sEnv outId = none)
    (hInLt : inV < synthBase) (hInSh : lookupLogicalShape sEnv inV = some (inLog, inDims))
    (hkn : k < n) (hOutId : cn.outId = nextSynthId + k) (hInIds : cn.inIds = [inV]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hInLt hBaseLe) (Nat.le_add_right _ _),
        fun _ => isSome_of_eq_some (lookupLogicalShape_cons_pres hfreshS _ inLog inDims hInSh)⟩⟩

theorem dagNodeOk_synth_to_synth {synthBase nextSynthId : ValueId} {j k n : Nat}
    {sEnv' : CoreShapeEnv} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hjn : j < n) (hkn : k < n) (hOutId : cn.outId = nextSynthId + k)
    (hInIds : cn.inIds = [nextSynthId + j]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) sEnv' cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

theorem dagNodeOk_synth_to_out {synthBase nextSynthId outId : ValueId} {j n : Nat}
    {sEnv : CoreShapeEnv} {outLog : List Nat} {outDims : TensorDims} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase) (hjn : j < n) (hOutId : cn.outId = outId)
    (hInIds : cn.inIds = [nextSynthId + j]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hOutLt hBaseLe) (Nat.le_add_right _ _),
    fun _ => by rw [hOutId]; exact lookupLogicalShape_head_isSome ..,
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

theorem unary_in_to_synth_ok {ctx : StepCtx} {inV : ValueId} {n : Nat} {outLog inLog : List Nat} {d outDims : TensorDims}
    {rxVal tv0 : TensorVal UInt16} {rest : List (TensorVal UInt16)} {op : DagNodeOp} {hrxLog : logicalToDims? rxVal.shape = some d}
    (hPre : StepPre ctx) (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hInLt : inV < ctx.synthBase)
    (hInSh : lookupLogicalShape ctx.sEnv inV = some (inLog, d)) (hrxEnv : ctx.cEnv inV = some rxVal)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hn : 0 < n)
    (htv0 : tv0 = tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tensorValToTensorLogical d rxVal hrxLog ch r col))) :
    DagNodeOk ctx.synthBase (ctx.nextSynthId + n) ((outId, outLog, outDims) :: ctx.sEnv)
      (setSynth (Env.set ctx.cEnvExt outId tyVal) ctx.nextSynthId (tv0 :: rest)) (.unary inV ctx.nextSynthId d op) := by
  subst htv0
  exact dagNodeOk_in_to_synth hPre.baseLe hfreshS hInLt hInSh hn (Nat.add_zero _).symm rfl
    ⟨rxVal, _, hrxLog, logicalToDims_of_4D hPos,
      by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hInLt hPre.baseLe), envSet_extAgree hPre.extAgree _ hInLt,
        envSet_pres_shape hfreshS _ inLog d hInSh]; exact hrxEnv,
      setSynth_at0 _ _ _ rest, fun ch r col => tensorToTensorVal_data_flatIdx4D d _ ch r col⟩

theorem unary_synth_to_synth_ok {synthBase nextSynthId inV : ValueId} {j k n : Nat} {d : TensorDims}
    {sEnv' : CoreShapeEnv} {cEnvExt : Env UInt16} {tvs : List (TensorVal UInt16)} {tJ : Tensor UInt16 d} {op : DagNodeOp}
    (hBaseLe : synthBase ≤ nextSynthId) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hIn : inV = nextSynthId + j) (hjn : j < n) (hkn : k < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hk : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + k) =
      some (tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tJ ch r col)))) :
    DagNodeOk synthBase (nextSynthId + n) sEnv' (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs) (.unary inV (nextSynthId + k) d op) := by
  subst hIn
  exact dagNodeOk_synth_to_synth hBaseLe hjn hkn rfl rfl
    ⟨_, _, logicalToDims_of_4D hPos, logicalToDims_of_4D hPos, hj, hk, fun ch r col => by
      rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPos), tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

theorem unary_synth_to_out_ok {synthBase nextSynthId inV : ValueId} {j n : Nat}
    {sEnv : CoreShapeEnv} {cEnvExt : Env UInt16} {outLog : List Nat} {d : TensorDims}
    {tvs : List (TensorVal UInt16)} {tJ : Tensor UInt16 d} {op : DagNodeOp} {houtLog : logicalToDims? outLog = some d}
    (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hIn : inV = nextSynthId + j) (hjn : j < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hTyEq : tyVal = tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col))) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, d) :: sEnv)
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs) (.unary inV outId d op) := by
  subst hIn hTyEq
  exact dagNodeOk_synth_to_out hBaseLe hOutLt hjn rfl rfl
    ⟨_, tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col)),
      logicalToDims_of_4D hPos, houtLog, hj, by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hOutLt hBaseLe)]; exact envSet_self ..,
      fun ch r col => by rw [tensorValToTensorLogical_tensorToTensorValLogical, tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

@[expose] def deqWeightAt (cin kh kw : Nat) (qWeights : QuantConvWeights) (i : Nat) : CoreQuantScalar :=
  match (generalizing := false) qWeights with
  | .pal wWidth pal codes => let code := codes.getD i 0; .deqPal wWidth code (pal.getD code.toNat 0x0000)
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    let stride := cin * kh * kw
    let oc := if stride == 0 then 0 else i / stride
    let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
    .deqInt wKind (Vane.Spec.Machine.intCodeAt codes i) (zeroPoints?.map fun zps => zps.getD oc 0) sc scalePexp forcedBiasShift?

theorem finishQuantEnvOnly {ctx : StepCtx} {isDeq : Bool} {qShape : List Nat} {qWeights : QuantConvWeights} {qVal : TensorVal CoreQuantScalar}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (hfreshQ : lookupCoreQuant ctx.mat.qEnv outId = none)
    (hEntry : ∃ cout cin kh kw, qShape = [cout, cin, kh, kw] ∧ 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧ qWeights.Valid cout cin (kh * kw) ∧
      (if isDeq then ∃ t : TensorVal CoreQuantScalar, Env.set qEnv outId qVal outId = some t ∧ t.shape = [cout, cin, kh, kw] ∧
          (∀ i : Fin (shapeProd t.shape), t.data i = deqWeightAt cin kh kw qWeights i.val)
       else Env.set qEnv outId qVal outId = some (quantWeightsToTensorVal cout cin kh kw qWeights))) :
    QuantStepPost ctx qEnv (Env.set qEnv outId qVal)
      ([], ctx.sEnv, ctx.constEnv, ctx.aEnv, { ctx.mat with qEnv := (outId, isDeq, qShape, qWeights) :: ctx.mat.qEnv }, ctx.nextSynthId) := by
  have hUnlEq : ∀ v, v ≠ outId → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v hne => by unfold unliftFp16Env; rw [envSet_ne qEnv hne qVal]
  have hPresS : ∀ v lsh d, lookupLogicalShape ctx.sEnv v = some (lsh, d) → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v _ _ hlv => hUnlEq v (fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv)
  have hPresC : ∀ v sh ws, lookupCoreConst ctx.constEnv v = some (sh, ws) → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v _ _ hlv => hUnlEq v (fun hEq => by subst hEq; rw [hfreshC] at hlv; cases hlv)
  let cEnvExt' : Env UInt16 := fun v => if v == outId then unliftFp16Env (Env.set qEnv outId qVal) outId else ctx.cEnvExt v
  have hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = unliftFp16Env (Env.set qEnv outId qVal) v := by
    intro v hv; dsimp only [cEnvExt']; by_cases hveq : v = outId
    · subst hveq; rw [beq_self_eq_true, ite_bt]
    · rw [beq_false_of_ne hveq, ite_bf, hPre.extAgree v hv, hcEnv, hUnlEq v hveq]
  have hPresSynth : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v := fun v hlo _ => by
    dsimp only [cEnvExt']; rw [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]; rfl
  have hQTyped' : CoreQuantEnvTyped ((outId, isDeq, qShape, qWeights) :: ctx.mat.qEnv) (Env.set qEnv outId qVal) := by
    intro v isDeq' qSh' qW' hlu; dsimp only [lookupCoreQuant] at hlu
    by_cases heq : outId = v
    · subst heq; rw [beq_self_eq_true, ite_bt] at hlu
      rcases Prod.mk.inj (Option.some.inj hlu) with ⟨rfl, hTail⟩; rcases Prod.mk.inj hTail with ⟨rfl, rfl⟩; exact hEntry
    · rw [beq_false_of_ne heq, ite_bf] at hlu
      exact coreQuantEnvTyped_of_agree hqtyped (fun u _ _ _ hluU => envSet_ne qEnv (fun hu => by subst hu; rw [hfreshQ] at hluU; cases hluU) qVal) v isDeq' qSh' qW' hlu
  exact ⟨hQTyped', ⟨cEnvExt', Nat.le_refl _, hPre.shapeLt, hPre.posDims,
    (fun v lsh d hlv => by rw [hPresS v lsh d hlv, ← hcEnv]; exact hPre.envTyped v lsh d hlv),
    (fun v sh ws hlv => by rw [hPresC v sh ws hlv, ← hcEnv]; exact hPre.constTyped v sh ws hlv),
    coreAliasEnvValid_of_agree (hcEnv ▸ hPre.aliasValid) hPresS,
    coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) hPresSynth hPre.matValid,
    hAgree', hPresS, hPresSynth, fun _ _ _ h => h, fun _ hm => by cases hm⟩⟩


end StepProofs

end Vane.Proofs
