module

public import Vane.Proofs.E2E.Supported
import all Vane.Proofs.CoreToHwx
import all Vane.Proofs.VerifyChain
import all Vane.UnifiedChain
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface

public section

/-!
# CoreIR → ANE Validator Bridge (`Vane.Proofs.E2E.ValidateBridge`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Proofs.ProofHelpers

def CEnvConstInv (isConstVid : ValueId → Prop) (cEnv : CoreConstEnv) : Prop :=
  ∀ v p, lookupCoreConst cEnv v = some p → isConstVid v

theorem lookupCoreConst_none_of_not_const {isConstVid : ValueId → Prop}
    {cEnv : CoreConstEnv} {v : ValueId}
    (hInv : CEnvConstInv isConstVid cEnv) (hNot : ¬ isConstVid v) :
    lookupCoreConst cEnv v = none := by
  cases h : lookupCoreConst cEnv v with
  | none => rfl
  | some p => exact absurd (hInv v p h) hNot

theorem parseCoreReduceAxesLogical_hw {rank : Nat} {rc rh rw : Bool}
    (h : parseCoreReduceAxesLogical? rank #[2, 3] = some (rc, rh, rw)) :
    rc = false ∧ rh = true ∧ rw = true := by
  unfold parseCoreReduceAxesLogical? at h
  have hNe : (#[2, 3] : Array Nat).isEmpty = false := rfl
  rw [hNe] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (rank == 4) = true
  · rw [h4] at h; simp only [↓reduceIte] at h
    have hP : parseCoreReduceAxes? #[2, 3] = some (false, true, true) := by decide
    rw [hP] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · have h4F : (rank == 4) = false := Bool.eq_false_iff.mpr h4
    rw [h4F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (rank == 3) = true
    · rw [h3] at h
      have hA3 : (#[2, 3] : Array Nat).all (· == 2) = false :=
        Bool.eq_false_iff.mpr fun hall => by
          have := (Array.all_eq_true.mp hall) 1 (by decide)
          simp at this
      simp only [↓reduceIte, hA3, Bool.false_eq_true] at h
      cases h
    · have h3F : (rank == 3) = false := Bool.eq_false_iff.mpr h3
      rw [h3F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (rank == 2) = true
      · rw [h2] at h
        have hA2 : (#[2, 3] : Array Nat).all (· == 1) = false :=
          Bool.eq_false_iff.mpr fun hall => by
            have := (Array.all_eq_true.mp hall) 0 (by decide)
            simp at this
        simp only [↓reduceIte, hA2, Bool.false_eq_true] at h
        cases h
      · have h2F : (rank == 2) = false := Bool.eq_false_iff.mpr h2
        rw [h2F] at h; cases h

theorem dagInputLogicalShapeEnv_matches
    {inps : List (ValueId × String × TensorType)}
    {dagInps : List DagAneInput} {shapes : List (List Nat)}
    (h : extractDagInputsLogical inps = some (dagInps, shapes)) :
    ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv dagInps shapes) v = some (logSh, d) →
      logicalToDims? logSh = some d ∧
      ∃ inp ∈ inps, inp.1 = v ∧ inp.2.2.shape.toList = logSh := by
  induction inps generalizing dagInps shapes with
  | nil =>
    unfold extractDagInputsLogical at h; cases h
    intro v logSh d hLu; cases hLu
  | cons inp rest ih =>
    rcases inp with ⟨vid, nm, ty⟩
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hL : logicalToDims? ty.shape.toList with
      | none => rw [hL] at h; cases h
      | some d0 =>
        rw [hL] at h
        cases hR : extractDagInputsLogical rest with
        | none => rw [hR] at h; cases h
        | some pr =>
          rcases pr with ⟨dRest, sRest⟩
          rw [hR] at h; dsimp only at h
          split at h
          · cases h
          · cases h
            intro v logSh d hLu
            unfold dagInputLogicalShapeEnv lookupLogicalShape at hLu
            by_cases hEq : (vid == v) = true
            · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
              rcases hLu with ⟨rfl, rfl⟩
              exact ⟨hL, (vid, nm, ty), List.mem_cons_self, beq_iff_eq.mp hEq, rfl⟩
            · have hF : (vid == v) = false := Bool.eq_false_iff.mpr hEq
              rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
              obtain ⟨hD, inp', hMem', hId', hSh'⟩ := ih hR v logSh d hLu
              exact ⟨hD, inp', List.mem_cons_of_mem _ hMem', hId', hSh'⟩

theorem aliasEnvInv_extend_env {env : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {outId : ValueId} {outLog : List Nat} {outD : TensorDims}
    (hInv : AliasEnvInv env aEnv)
    (hNone : (lookupLogicalShape env outId).isNone = true) :
    AliasEnvInv ((outId, outLog, outD) :: env) aEnv := by
  have hSomeExtend : ∀ v, (lookupLogicalShape env v).isSome = true →
      (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
    intro v hv
    unfold lookupLogicalShape
    by_cases hEq : (outId == v) = true
    · simp [hEq]
    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
      simp [hF, hv]
  refine ⟨fun v hNe => hSomeExtend v (hInv.1 v hNe), fun v hv => ?_, hInv.2.2⟩
  unfold lookupLogicalShape at hv
  by_cases hEq : (outId == v) = true
  · have hVEq : outId = v := beq_iff_eq.mp hEq
    subst hVEq
    have hFix : resolveAlias aEnv outId = outId := by
      cases hEq' : (resolveAlias aEnv outId == outId) with
      | true => exact beq_iff_eq.mp hEq'
      | false =>
        have hNe : resolveAlias aEnv outId ≠ outId := fun hE => by rw [hE] at hEq'; simp at hEq'
        have hSome := hInv.1 outId hNe
        cases hL : lookupLogicalShape env outId <;> simp [hL] at hNone hSome
    rw [hFix]; unfold lookupLogicalShape; simp
  · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
    rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    exact hSomeExtend _ (hInv.2.1 v hv)

-- ============================================================================
-- Shared helpers & per-constructor lemmas for `extractCoreDagNode_of_supported`
-- ============================================================================

abbrev ExtractCoreDagNodePost (isConstVid : ValueId → Prop)
    (g : SSAGraph CoreOp)
    (env env' : CoreShapeEnv) (cEnv' : CoreConstEnv)
    (aEnv aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes : List DagAneNode) : Prop :=
  EnvMatchesGraph g env' ∧
  AliasEnvInv env' aEnv' ∧
  AliasForwardOf g.nodes.toList aEnv' ∧
  CEnvConstInv isConstVid cEnv' ∧
  mat'.qEnv = [] ∧
  ((cNodes = [] ∧ env' = env ∧ aEnv' = aEnv) ∨
   (cNodes = [] ∧ ∃ outId outLog outD rIn,
      env' = (outId, outLog, outD) :: env ∧
      aEnv' = (outId, rIn) :: aEnv ∧
      (lookupLogicalShape env outId).isNone = true ∧
      rIn ≠ outId) ∨
   ∃ outId outLog outD,
     (∀ dNd ∈ cNodes, SupportedDagNode g.nodes.toList dNd) ∧
     (∃ dNd ∈ cNodes, dNd.outId = outId) ∧
     env' = (outId, outLog, outD) :: env ∧
     aEnv' = aEnv ∧
     (lookupLogicalShape env outId).isNone = true)

private theorem post_single {gNodes : List (IRNode CoreOp)} {env : CoreShapeEnv} {aEnv : CoreAliasEnv}
    (dNd : DagAneNode) (outId : ValueId) (outLog : List Nat) (outD : TensorDims)
    (hId : dNd.outId = outId) (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hSup : SupportedDagNode gNodes dNd) :
    ∃ outId' outLog' outD',
      (∀ d ∈ [dNd], SupportedDagNode gNodes d) ∧
      (∃ d ∈ [dNd], d.outId = outId') ∧
      (outId, outLog, outD) :: env = (outId', outLog', outD') :: env ∧
      aEnv = aEnv ∧
      (lookupLogicalShape env outId').isNone = true :=
  ⟨outId, outLog, outD, fun d hd => by simp only [List.mem_singleton] at hd; subst hd; exact hSup,
    ⟨dNd, List.mem_singleton_self _, hId⟩, rfl, rfl, hOutNone⟩

private theorem array_eq_singleton_of_toList {α : Type} {xs : Array α} {a : α}
    (h : xs.toList = [a]) : xs = #[a] := by
  have := congrArg List.toArray h
  simpa using this

private theorem array_eq_pair_of_toList {α : Type} {xs : Array α} {a b : α}
    (h : xs.toList = [a, b]) : xs = #[a, b] := by
  have := congrArg List.toArray h
  simpa using this

private theorem envMatchesGraph_extend {g : SSAGraph CoreOp} {env : CoreShapeEnv}
    {nd : IRNode CoreOp} {outId : ValueId} {outTy : TensorType} {outD : TensorDims}
    (hEnvG : EnvMatchesGraph g env)
    (hNdMem : nd ∈ g.nodes.toList)
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hD : logicalToDims? outTy.shape.toList = some outD) :
    EnvMatchesGraph g ((outId, outTy.shape.toList, outD) :: env) := by
  intro v logSh d hLu
  unfold lookupLogicalShape at hLu
  by_cases hEq : (outId == v) = true
  · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
    rcases hLu with ⟨rfl, rfl⟩
    have hVEq : outId = v := beq_iff_eq.mp hEq
    subst hVEq
    exact ⟨hD, Or.inr ⟨nd, hNdMem, outTy, by simp [hOutArr], rfl⟩⟩
  · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
    rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
    exact hEnvG v logSh d hLu

/-- List-pattern inversion helper for 4D unit-batch shapes `[1, c, h, w]`. -/
private theorem shape_eq_1_3_or_other (sh : List Nat) :
    (∃ c h w, sh = [1, c, h, w]) ∨
    (∀ c h w, sh ≠ [1, c, h, w]) := by
  match sh with
  | [1, c, h, w] => exact Or.inl ⟨c, h, w, rfl⟩
  | [] | [_] | [_, _] | [_, _, _]
  | [0, _, _, _] | [_ + 2, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ =>
    exact Or.inr fun _ _ _ h => by cases h

/-- List-pattern inversion helper for `.concat 1` output shapes (`[1, d1]`, `[1, d1, d2, d3]`,
    3D `[hO, mO, kO]`, or anything else). -/
private theorem shape_concat_cases (sh : List Nat) :
    (∃ d1, sh = [1, d1]) ∨
    (∃ d1 d2 d3, sh = [1, d1, d2, d3]) ∨
    (∃ hO mO kO, sh = [hO, mO, kO]) ∨
    ((∀ d1, sh ≠ [1, d1]) ∧ (∀ d1 d2 d3, sh ≠ [1, d1, d2, d3]) ∧ (∀ hO mO kO, sh ≠ [hO, mO, kO])) := by
  match sh with
  | [1, d1] => exact Or.inl ⟨d1, rfl⟩
  | [1, d1, d2, d3] => exact Or.inr (Or.inl ⟨d1, d2, d3, rfl⟩)
  | [hO, mO, kO] => exact Or.inr (Or.inr (Or.inl ⟨hO, mO, kO, rfl⟩))
  | [] | [_] | [0, _] | [_ + 2, _]
  | [0, _, _, _] | [_ + 2, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ =>
    exact Or.inr (Or.inr (Or.inr
      ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩))

private theorem extractCoreDagNode_lut {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType} {neAct : Lut.NeActSpec}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hLut : nd.op = CoreOp.lut neAct)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hLut] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => rw [hDt] at h; cases h
  | false =>
    rw [hDt] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims, Bool.false_eq_true, ↓reduceIte] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons inId ins =>
        cases ins with
        | cons _ _ => rw [hIn] at h; cases h
        | nil =>
          rw [hIn] at h; dsimp only at h
          cases hLu : lookupLogicalShape env inId with
          | none => rw [hLu] at h; cases h
          | some p =>
            rcases p with ⟨inLog, inD⟩
            rw [hLu] at h
            cases hExAct : extractNeActOp? neAct with
            | none => simp [hExAct] at h
            | some actOp =>
              simp only [hExAct] at h
              cases hEqSh : (inLog != outTy.shape.toList || inD != outD) with
              | true => rw [hEqSh] at h; cases h
              | false =>
                rw [hEqSh] at h; cases h
                exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                  aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                  Or.inr (Or.inr (post_single (DagAneNode.unary (resolveAlias aEnv inId) outId outD (.neAct actOp))
                    outId outTy.shape.toList outD rfl hOutNone
                    (.unaryNeAct (resolveAlias aEnv inId) outId outD actOp)))⟩

private theorem extractCoreDagNode_elemBinary {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType} {bop : ElemBinaryOp}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hBop : IsSupportedPeBin bop)
    (hBin : nd.op = CoreOp.elemBinary bop)
    (hBinNotC : ∀ x z, nd.inputs = #[x, z] → ¬ isConstVid x ∧ ¬ isConstVid z)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hBin] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => rw [hDt] at h; cases h
  | false =>
    rw [hDt] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims, Bool.false_eq_true, ↓reduceIte] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons xId ins1 =>
        cases ins1 with
        | nil => rw [hIn] at h; cases h
        | cons zId ins2 =>
          cases ins2 with
          | cons _ _ => rw [hIn] at h; cases h
          | nil =>
            rw [hIn] at h; dsimp only at h
            have hInArr := array_eq_pair_of_toList hIn
            obtain ⟨hXNotC, hZNotC⟩ := hBinNotC xId zId hInArr
            have hCX : lookupCoreConst cEnv xId = none := lookupCoreConst_none_of_not_const hCEnv hXNotC
            have hCZ : lookupCoreConst cEnv zId = none := lookupCoreConst_none_of_not_const hCEnv hZNotC
            cases hLuX : lookupLogicalShape env xId with
            | none =>
              cases hLuZ : lookupLogicalShape env zId with
              | none => simp [hLuX, hLuZ] at h
              | some _ => simp [hLuX, hLuZ, hCX] at h
            | some pX =>
              cases hLuZ : lookupLogicalShape env zId with
              | none => simp [hLuX, hLuZ, hCZ] at h
              | some pZ =>
                rcases pX with ⟨xLog, xD⟩
                rcases pZ with ⟨zLog, zD⟩
                simp only [hLuX, hLuZ] at h
                split at h
                · cases h
                · rcases hBop with rfl | rfl | rfl <;> (
                    simp only [coreBinaryToPeBinOp?] at h
                    cases h
                    exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                      aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                      Or.inr (Or.inr (post_single (DagAneNode.binary (resolveAlias aEnv xId) (resolveAlias aEnv zId) outId xD zD outD _ false)
                        outId outTy.shape.toList outD rfl hOutNone
                        (.binary (resolveAlias aEnv xId) (resolveAlias aEnv zId) xId zId outId xD zD outD _ _
                          (by simp [IsSupportedPeBin]) rfl
                          (fun P hP => ⟨hAliasFwd xId P hP, hAliasFwd zId P hP⟩)
                          nd hNdMem hBin hInArr outTy hOutArr)))⟩)

private theorem extractCoreDagNode_const {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType} {bytes : ByteArray}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hConst : nd.op = CoreOp.const (.fp16 bytes))
    (hConstOut : ∀ outId outTy, nd.outputs = #[(outId, outTy)] → isConstVid outId)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hConst] at h; dsimp only at h
  cases hChk : (!nd.inputs.isEmpty || !outTy.hasPositiveDims) with
  | true => simp [hChk] at h
  | false =>
    simp only [hChk, Bool.false_eq_true, ↓reduceIte] at h
    cases hW : constPayloadToF16Words? (.fp16 bytes) outTy.dtype (shapeProd outTy.shape.toList) with
    | none => rw [hW] at h; cases h
    | some words =>
      rw [hW] at h; cases h
      refine ⟨hEnvG, hAliasInv, hAliasFwd, fun v p hLu => ?_, hQNil, Or.inl ⟨rfl, rfl, rfl⟩⟩
      unfold lookupCoreConst at hLu
      by_cases hEq : (outId == v) = true
      · have hVEq : outId = v := beq_iff_eq.mp hEq
        exact hVEq ▸ hConstOut outId outTy hOutArr
      · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        exact hCEnv v p hLu

private theorem extractCoreDagNode_conv {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    {act : Conv.ConvActivation}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hAct : IsSupportedConvAct act)
    (hConv : nd.op = CoreOp.conv kh kw sh sw pads groups hasBias act)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hConv] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      split at h
      · cases h
      · rename_i xId wId bId? _hParsed
        cases hLuX : lookupLogicalShape env xId with
        | none => simp [hLuX] at h
        | some pX =>
          rcases pX with ⟨inLog, inD⟩
          simp only [hLuX] at h
          cases hLuW : lookupCoreConst cEnv wId with
          | none => simp [hLuW, hQNil, lookupCoreQuant] at h
          | some pW =>
            rcases pW with ⟨wShape, wWords⟩
            have hConvActShift : ∃ cAct, extractConvAct? act = some cAct ∧ cAct.inputShift? = none := by
              rcases hAct with rfl | rfl | ⟨lspec, desc, rfl, hEx, hDesc⟩
              · exact ⟨.none, rfl, rfl⟩
              · exact ⟨.relu, rfl, rfl⟩
              · rcases hDesc with rfl | ⟨lo, hi, rfl⟩ | ⟨tbl, preScale, rfl⟩
                · exact ⟨.lut .relu6, by simp [extractConvAct?, hEx], rfl⟩
                · exact ⟨.lut (.clip lo hi), by simp [extractConvAct?, hEx], rfl⟩
                · exact ⟨.lut (.generalLut tbl preScale none), by simp [extractConvAct?, hEx], rfl⟩
            obtain ⟨cAct, hCAct, hShiftNone⟩ := hConvActShift
            simp only [hLuW, hCAct] at h
            cases hPair : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups with
            | false => simp [hPair] at h
            | true =>
              simp only [hPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hGeom : checkCoreConvGeom? inD outD kh kw sh sw pads groups with
              | none => simp [hGeom] at h
              | some cg =>
                rcases cg with ⟨pt, pl, isDw⟩
                simp only [hGeom] at h
                cases hWSh : (wShape != [outD.c, if isDw then 1 else inD.c, kh, kw]) with
                | true => simp [hWSh] at h
                | false =>
                  simp only [hWSh, Bool.false_eq_true, ↓reduceIte] at h
                  cases bId? with
                  | none =>
                    simp only [effectiveConvBias?, hShiftNone, Option.isSome_some, ↓reduceIte] at h
                    cases h
                    exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                      aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                      Or.inr (Or.inr (post_single
                        (DagAneNode.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords none cAct)
                        outId outTy.shape.toList outD rfl hOutNone
                        (.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords none cAct 1 1 false)))⟩
                  | some bId =>
                    cases hLuB : lookupCoreConst cEnv bId with
                    | none => simp [hLuB] at h
                    | some pB =>
                      rcases pB with ⟨bShape, bWords⟩
                      simp only [hLuB] at h
                      cases hBSh : (bShape != [outD.c]) with
                      | true => simp [hBSh] at h
                      | false =>
                        simp only [hBSh, Bool.false_eq_true, ↓reduceIte,
                          effectiveConvBias?, hShiftNone, Option.isSome_some] at h
                        cases h
                        exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                          aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                          Or.inr (Or.inr (post_single
                            (DagAneNode.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords (some bWords) cAct)
                            outId outTy.shape.toList outD rfl hOutNone
                            (.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords (some bWords) cAct 1 1 false)))⟩

private theorem extractCoreDagNode_reduceMeanHW {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hRed : nd.op = CoreOp.reduce .mean #[2, 3] true 0)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hRed] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons inId ins =>
        cases ins with
        | cons _ _ => rw [hIn] at h; cases h
        | nil =>
          rw [hIn] at h; dsimp only at h
          have hInArr := array_eq_singleton_of_toList hIn
          cases hLu : lookupLogicalShape env inId with
          | none => simp [hLu] at h
          | some p =>
            rcases p with ⟨inLog, inD⟩
            simp only [hLu] at h
            cases hAx : parseCoreReduceAxesLogical? inLog.length #[2, 3] with
            | none => simp [hAx] at h
            | some ax =>
              rcases ax with ⟨rc, rh, rw'⟩
              obtain ⟨rfl, rfl, rfl⟩ := parseCoreReduceAxesLogical_hw hAx
              simp only [hAx, Bool.not_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                    exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                      aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                      Or.inr (Or.inr (post_single
                        (DagAneNode.peReduce (resolveAlias aEnv inId) outId inD outD false true _)
                        outId outTy.shape.toList outD rfl hOutNone
                        (.peReduce (resolveAlias aEnv inId) inId outId inD outD _
                          (fun P hP => hAliasFwd inId P hP)
                          nd hNdMem (Or.inl hRed) hInArr outTy hOutArr)))⟩
                  · cases h

private theorem extractCoreDagNode_pool {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType}
    {kind : PoolKind} {kh kw sh sw : Nat} {pad : PoolPad} {excl : Bool}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hPool : nd.op = CoreOp.pool kind kh kw sh sw pad excl)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hPool] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      split at h
      · cases h
      · cases hIn : nd.inputs.toList with
        | nil => rw [hIn] at h; cases h
        | cons inId ins =>
          cases ins with
          | cons _ _ => rw [hIn] at h; cases h
          | nil =>
            rw [hIn] at h; dsimp only at h
            have hInArr := array_eq_singleton_of_toList hIn
            cases hLu : lookupLogicalShape env inId with
            | none => simp [hLu] at h
            | some p =>
              rcases p with ⟨inLog, inDims⟩
              simp only [hLu] at h
              split at h
              · cases h
              · cases hRes : resolvePoolBackend {
                    target := .h16, op := kind, dims := inDims,
                    kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                | error _ => simp [hRes] at h
                | ok triple =>
                  rcases triple with ⟨backend, gh, gw⟩
                  simp only [hRes] at h
                  split at h
                  · have hOptIte : ∀ {α : Type} {b : Bool} {x y : α},
                        (if b = true then some x else none) = some y → x = y := by
                      intro α b x y hb
                      cases b with
                      | false => cases hb
                      | true => exact Option.some.inj hb
                    cases backend with
                    | pePool =>
                      have hEq := hOptIte h
                      cases hEq
                      exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                        aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                        Or.inr (Or.inr (post_single _ outId outTy.shape.toList outD rfl hOutNone
                          (.pePool (resolveAlias aEnv inId) inId outId inDims outD
                            kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore _
                            kind sh sw pad excl gh gw hRes
                            (fun P hP => hAliasFwd inId P hP)
                            nd hNdMem hPool hInArr outTy hOutArr)))⟩
                    | nePool =>
                      have hEq := hOptIte h
                      cases hEq
                      exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                        aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                        Or.inr (Or.inr (post_single _ outId outTy.shape.toList outD rfl hOutNone
                          (.nePool (resolveAlias aEnv inId) outId inDims outD
                            kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore _)))⟩
                    | peReduceGlobal =>
                      have hEq := hOptIte h
                      cases hEq
                      exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                        aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                        Or.inr (Or.inr (post_single _ outId outTy.shape.toList outD rfl hOutNone
                          (.peReduce (resolveAlias aEnv inId) inId outId inDims outD _
                            (fun P hP => hAliasFwd inId P hP)
                            nd hNdMem (Or.inr ⟨kind, kh, kw, sh, sw, pad, excl, gh, gw, hPool, hRes⟩)
                            hInArr outTy hOutArr)))⟩
                  · cases h

private theorem extractCoreDagNode_reshape1C {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType} {c : Nat}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hResh : nd.op = CoreOp.reshape #[1, c])
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hResh] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons inId ins =>
        cases ins with
        | cons _ _ => rw [hIn] at h; cases h
        | nil =>
          rw [hIn] at h; dsimp only at h
          have hInArr := array_eq_singleton_of_toList hIn
          cases hLu : lookupLogicalShape env inId with
          | none => simp [hLu] at h
          | some p =>
            rcases p with ⟨inLog, inDims⟩
            simp only [hLu] at h
            obtain ⟨hOutSh, hInProps⟩ := hReshape4D.1 nd hNdMem c hResh
            have hOut2 : outTy.shape.toList = [1, c] := hOutSh outId outTy hOutArr
            obtain ⟨hInLogD, hInSrc⟩ := hEnvG inId inLog inDims hLu
            have hInLog4 : inLog = [1, c, 1, 1] := by
              obtain ⟨hInInp, hInNd⟩ := hInProps inId hInArr
              rcases hInSrc with ⟨inp, hM, hId, hSh⟩ | ⟨pnd, hM, oTy, hOM, hSh⟩
              · rw [← hSh]; exact hInInp inp hM hId
              · rw [← hSh]; exact hInNd pnd hM oTy hOM
            have hDimsEq : outD = inDims := by
              rw [hOut2] at hDims
              rw [hInLog4] at hInLogD
              unfold logicalToDims? at hDims hInLogD
              by_cases hcPos : c > 0
              · simp [hcPos] at hDims hInLogD
                rw [← hDims, ← hInLogD]
              · simp [hcPos] at hDims
            split at h
            · split at h
              · cases h
                let rIn := resolveAlias aEnv inId
                have hInSome : (lookupLogicalShape env inId).isSome = true := by simp [hLu]
                have hRInSome : (lookupLogicalShape env rIn).isSome = true := hAliasInv.2.1 inId hInSome
                have hRInNe : rIn ≠ outId := by
                  intro hEq
                  rw [hEq] at hRInSome
                  cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hRInSome
                have hAliasInv' : AliasEnvInv ((outId, outTy.shape.toList, outD) :: env) ((outId, rIn) :: aEnv) := by
                  have hSomeExtend : ∀ v, (lookupLogicalShape env v).isSome = true →
                      (lookupLogicalShape ((outId, outTy.shape.toList, outD) :: env) v).isSome = true := by
                    intro v hv
                    unfold lookupLogicalShape
                    by_cases hEq : (outId == v) = true
                    · simp [hEq]
                    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                      simp [hF, hv]
                  refine ⟨fun v hNe => ?_, fun v hv => ?_, fun v => ?_⟩
                  · unfold resolveAlias at hNe
                    by_cases hEq : (outId == v) = true
                    · have hV : outId = v := beq_iff_eq.mp hEq
                      subst hV; unfold lookupLogicalShape; simp
                    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                      rw [hF] at hNe; simp only [Bool.false_eq_true, ↓reduceIte] at hNe
                      exact hSomeExtend v (hAliasInv.1 v hNe)
                  · unfold resolveAlias
                    by_cases hEq : (outId == v) = true
                    · simp only [hEq, ↓reduceIte]
                      exact hSomeExtend rIn hRInSome
                    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                      simp only [hF, Bool.false_eq_true, ↓reduceIte]
                      unfold lookupLogicalShape at hv
                      rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
                      exact hSomeExtend _ (hAliasInv.2.1 v hv)
                  · have hStep1 : ∀ x, resolveAlias ((outId, rIn) :: aEnv) x =
                        if (outId == x) = true then rIn else resolveAlias aEnv x := fun _ => rfl
                    rw [hStep1 v]
                    by_cases hEq : (outId == v) = true
                    · simp only [hEq, ↓reduceIte]
                      rw [hStep1 rIn]
                      have hNeR : (outId == rIn) = false := beq_false_of_ne hRInNe.symm
                      simp only [hNeR, Bool.false_eq_true, ↓reduceIte]
                      exact hAliasInv.2.2 inId
                    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                      simp only [hF, Bool.false_eq_true, ↓reduceIte]
                      rw [hStep1 (resolveAlias aEnv v)]
                      have hRAvNe : outId ≠ resolveAlias aEnv v := by
                        intro hEqRA
                        have hVNe : v ≠ outId := fun hV => by rw [hV] at hF; simp at hF
                        have hChanged : resolveAlias aEnv v ≠ v := by rw [← hEqRA]; exact hVNe.symm
                        have hSomeV := hAliasInv.1 v hChanged
                        have hSomeRA := hAliasInv.2.1 v hSomeV
                        rw [← hEqRA] at hSomeRA
                        cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hSomeRA
                      have hNeRA : (outId == resolveAlias aEnv v) = false := beq_false_of_ne hRAvNe
                      simp only [hNeRA, Bool.false_eq_true, ↓reduceIte]
                      exact hAliasInv.2.2 v
                have hAliasFwd' : AliasForwardOf g.nodes.toList ((outId, rIn) :: aEnv) := by
                  intro v P hP hPR
                  unfold resolveAlias at hPR
                  by_cases hEq : (outId == v) = true
                  · rw [hEq] at hPR; simp only [↓reduceIte] at hPR
                    have hV : outId = v := beq_iff_eq.mp hEq
                    subst hV
                    have hPIn : P inId := hAliasFwd inId P hP hPR
                    exact hP nd hNdMem c hResh inId outId outTy hInArr hOutArr hPIn
                  · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                    rw [hF] at hPR; simp only [Bool.false_eq_true, ↓reduceIte] at hPR
                    exact hAliasFwd v P hP hPR
                exact ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims, hAliasInv', hAliasFwd', hCEnv, hQNil,
                  Or.inr (Or.inl ⟨rfl, outId, outTy.shape.toList, outD, rIn, rfl, rfl, hOutNone, hRInNe⟩)⟩
              · rename_i hNe
                exfalso; apply hNe
                rw [hDimsEq]; rcases inDims with ⟨cc, hh, ww⟩; simp [BEq.beq, instBEqTensorDims.beq]
            · cases h

private theorem extractCoreDagNode_sliceC {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType} {c0 c1 hSl wSl : Nat}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hSlice : nd.op = CoreOp.slice #[0, c0, 0, 0] #[1, c1, hSl, wSl] #[1, 1, 1, 1])
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hSlice] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons inId ins =>
        cases ins with
        | cons _ _ => rw [hIn] at h; cases h
        | nil =>
          rw [hIn] at h; dsimp only at h
          have hInArr := array_eq_singleton_of_toList hIn
          cases hLu : lookupLogicalShape env inId with
          | none => simp [hLu] at h
          | some p =>
            rcases p with ⟨inLog, inDims⟩
            simp only [hLu] at h
            obtain ⟨hInLogD, hInSrc⟩ := hEnvG inId inLog inDims hLu
            obtain ⟨cIn, hInLog4, hStrict⟩ : ∃ cIn, inLog = [1, cIn, hSl, wSl] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn) := by
              obtain ⟨hInInp, hInNd⟩ := hReshape4D.2 nd hNdMem c0 c1 hSl wSl hSlice inId hInArr
              rcases hInSrc with ⟨inp, hM, hId, hSh⟩ | ⟨pnd, hM, oTy, hOM, hSh⟩
              · rw [← hSh]; exact hInInp inp hM hId
              · rw [← hSh]; exact hInNd pnd hM oTy hOM
            have hInDimsEq : inDims = { c := cIn, h := hSl, w := wSl } := by
              rw [hInLog4] at hInLogD
              unfold logicalToDims? at hInLogD
              by_cases hPos : (cIn > 0 && hSl > 0 && wSl > 0) = true
              · simp only [hPos, ↓reduceIte, Option.some.injEq] at hInLogD; exact hInLogD.symm
              · have hF : (cIn > 0 && hSl > 0 && wSl > 0) = false := Bool.eq_false_iff.mpr hPos
                simp [hF] at hInLogD
            rw [hInLog4] at h
            rcases shape_eq_1_3_or_other outTy.shape.toList with ⟨cO, hO, wO, hOL1⟩ | hNot13
            · simp only [hOL1] at h
              split at h
              · rename_i hCond1
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond1
                have hNotId : (c0 == 0 && 0 == 0 && 0 == 0 && c1 == inDims.c &&
                    hSl == inDims.h && wSl == inDims.w && 1 == 1 && 1 == 1) = false := by
                  cases hB : (c0 == 0 && 0 == 0 && 0 == 0 && c1 == inDims.c &&
                      hSl == inDims.h && wSl == inDims.w && 1 == 1 && 1 == 1) with
                  | false => rfl
                  | true =>
                    simp only [Bool.and_eq_true, beq_iff_eq, hInDimsEq] at hB
                    rcases hStrict with hC0 | hC1
                    · exact absurd hB.1.1.1.1.1.1.1 hC0
                    · exact absurd hB.1.1.1.1.2 hC1
                rw [hNotId] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                have hCeil1 : ∀ n, Tiling.ceilDiv n 1 = n := fun n => by
                  unfold Tiling.ceilDiv; simp
                have hOutH : outD.h = inDims.h := by
                  have h1 := hCond1.1.2; rw [hCeil1] at h1; rw [hInDimsEq]; simpa using h1
                have hOutW : outD.w = inDims.w := by
                  have h1 := hCond1.2; rw [hInDimsEq]; simpa using h1
                have hOutC : outD.c = c1 - c0 := by
                  have h1 := hCond1.1.1.2; rw [hCeil1] at h1; exact h1
                have hIsCSlice : (0 == 0 && 0 == 0 && outD.h == inDims.h && outD.w == inDims.w &&
                    (if (outD.c == 1) = true then 1 else 1) == 1 &&
                    (if (outD.h == 1) = true then 1 else 1) == 1) = true := by
                  simp [hOutH, hOutW]
                rw [hIsCSlice] at h; simp only [↓reduceIte] at h
                cases h
                have hStrictOut : c0 ≠ 0 ∨ outD ≠ inDims := by
                  by_cases hZ : c0 = 0
                  · right
                    intro hEqD
                    have hC1Ne : c1 ≠ cIn := hStrict.resolve_left (fun h => h hZ)
                    have hEqC : outD.c = inDims.c := congrArg TensorDims.c hEqD
                    rw [hOutC, hZ, Nat.sub_zero, hInDimsEq] at hEqC
                    exact hC1Ne hEqC
                  · exact Or.inl hZ
                exact ⟨hOL1 ▸ envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                  aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                  Or.inr (Or.inr (post_single (DagAneNode.cSlice (resolveAlias aEnv inId) outId inDims outD c0)
                    outId [1, cO, hO, wO] outD rfl hOutNone
                    (.cSlice (resolveAlias aEnv inId) outId inDims outD c0 hStrictOut)))⟩
              · cases h
            · split at h
              · exact False.elim (hNot13 _ _ _ (by assumption))
              · rename_i hEq; cases hEq
              · rename_i hEq; cases hEq
              · cases h

private theorem extractCoreDagNode_concatC {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hConcat : nd.op = CoreOp.concat 1)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hConcat] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      by_cases hSz : nd.inputs.size < 2
      · simp [hSz] at h
      · simp only [hSz, ↓reduceIte] at h
        cases hLuL : lookupLogicalShapeList env nd.inputs.toList with
        | none => simp [hLuL] at h
        | some inPairs =>
          simp only [hLuL] at h
          rcases shape_concat_cases outTy.shape.toList with
              ⟨d1, hOL1⟩ | ⟨d1, d2, d3, hOL1⟩ | ⟨hO, mO, kO, hOL1⟩ | ⟨hN2, hN4, hN3⟩
          · simp only [hOL1] at h
            split at h
            · cases h
              exact ⟨hOL1 ▸ envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                Or.inr (Or.inr (post_single (DagAneNode.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD)
                  outId [1, d1] outD rfl hOutNone
                  (.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD)))⟩
            · cases h
          · simp only [hOL1] at h
            split at h
            · cases h
            · simp only [beq_self_eq_true, ↓reduceIte] at h
              split at h
              · cases h
                exact ⟨hOL1 ▸ envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                  aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                  Or.inr (Or.inr (post_single (DagAneNode.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD)
                    outId [1, d1, d2, d3] outD rfl hOutNone
                    (.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD)))⟩
              · cases h
          · simp [hOL1] at h
          · split at h
            · rename_i d1 d2 d3 hEq; exact False.elim (hN4 d1 d2 d3 hEq)
            · rename_i hO mO kO hEq; exact False.elim (hN3 hO mO kO hEq)
            · rename_i d1 hEq; exact False.elim (hN2 d1 hEq)
            · cases h

private theorem parseCoreMatmulModeLogical_3d_is4D_false
    {trA trB : Bool} {scaleBits : UInt16} {aLog bLog : List Nat} {hO mO nO : Nat}
    {aDims bDims outDims : TensorDims} {is4D : Bool} {heads m k n : Nat}
    (h : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog [hO, mO, nO] aDims bDims outDims =
      some (is4D, heads, m, k, n)) :
    is4D = false := by
  have hIfSome : ∀ (c : Bool) {α : Type} (x y : α),
      (if c = true then some x else none) = some y → x = y := by
    intro c _ x y hEq; cases c <;> cases hEq <;> rfl
  unfold parseCoreMatmulModeLogical? at h
  split at h
  · cases h
  · dsimp only at h
    generalize hOut : ([hO, mO, nO] : List Nat) = outSh at h
    split at h
    · have hEq := hIfSome _ _ _ h
      cases hEq
      rfl
    · cases hOut
    · cases h

private theorem buildMatmulSliceNodes_supported
    {gNodes : List (IRNode CoreOp)} (curA curB : ValueId) (heads totalM k n : Nat)
    (scaleBits : UInt16) (si rem : Nat) (nextId : ValueId) :
    ∀ dNd ∈ (buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId).1,
      SupportedDagNode gNodes dNd := by
  induction rem generalizing si nextId with
  | zero => intro _ hm; cases hm
  | succ r ih =>
    intro dNd hMem
    unfold buildMatmulSliceNodes at hMem
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact .neMatmul curA curB nextId heads (min 16 (totalM - si * 16)) k n (si * 16) totalM scaleBits
    · exact ih (si + 1) (nextId + 1) dNd hRest

private theorem extractCoreDagNode_matmul {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    {outId : ValueId} {outTy : TensorType}
    {scaleBits : UInt16} {m0 n0 : Nat}
    (hNdMem : nd ∈ g.nodes.toList)
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hOutArr : nd.outputs = #[(outId, outTy)])
    (hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome) = false)
    (hOutNone : (lookupLogicalShape env outId).isNone = true)
    (hMatmul : nd.op = CoreOp.matmul false false scaleBits)
    (hOutSh : ∀ oId oTy, nd.outputs = #[(oId, oTy)] → oTy.shape = #[1, m0, n0])
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  have hOutTySh : outTy.shape.toList = [1, m0, n0] := by
    rw [hOutSh outId outTy hOutArr]
  unfold extractCoreDagNode at h
  rw [hOut] at h; dsimp only at h
  rw [hDup, hMatmul] at h; dsimp only at h
  cases hDt : (outTy.dtype != DType.fp16) with
  | true => simp [hDt] at h
  | false =>
    simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
    cases hDims : logicalToDims? outTy.shape.toList with
    | none => simp [hDims] at h
    | some outD =>
      simp only [hDims] at h
      cases hIn : nd.inputs.toList with
      | nil => rw [hIn] at h; cases h
      | cons aId ins1 =>
        cases ins1 with
        | nil => rw [hIn] at h; cases h
        | cons bId ins2 =>
          cases ins2 with
          | cons _ _ => rw [hIn] at h; cases h
          | nil =>
            rw [hIn] at h; dsimp only at h
            cases hLuA : lookupLogicalShape env aId with
            | none => simp [hLuA] at h
            | some pA =>
              cases hLuB : lookupLogicalShape env bId with
              | none => simp [hLuA, hLuB] at h
              | some pB =>
                rcases pA with ⟨aLog, aDims⟩
                rcases pB with ⟨bLog, bDims⟩
                simp only [hLuA, hLuB] at h
                cases hMode : parseCoreMatmulModeLogical? false false scaleBits aLog bLog outTy.shape.toList aDims bDims outD with
                | none => simp [hMode] at h
                | some mode =>
                  rcases mode with ⟨is4D, heads, m, k, n⟩
                  have hIs4D : is4D = false :=
                    parseCoreMatmulModeLogical_3d_is4D_false (hOutTySh ▸ hMode)
                  subst hIs4D
                  simp only [hMode] at h
                  cases h
                  refine ⟨envMatchesGraph_extend hEnvG hNdMem hOutArr hDims,
                    aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                    Or.inr (Or.inr ⟨outId, outTy.shape.toList, outD, ?_, ?_, rfl, rfl, hOutNone⟩)⟩
                  · unfold buildCoreMatmulDagNodes
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
                    by_cases hm : m ≤ 16
                    · simp only [hm, ↓reduceIte]
                      intro dNd hd
                      simp only [List.mem_singleton] at hd; subst hd
                      exact .neMatmul (resolveAlias aEnv aId) (resolveAlias aEnv bId) outId heads m k n 0 m scaleBits
                    · simp only [hm, ↓reduceIte]
                      intro dNd hd
                      rcases List.mem_append.mp hd with hSl | hJoin
                      · exact buildMatmulSliceNodes_supported (resolveAlias aEnv aId) (resolveAlias aEnv bId)
                          heads m k n scaleBits 0 _ ns dNd hSl
                      · simp only [List.mem_singleton] at hJoin; subst hJoin
                        exact .matmulJoin _ outId heads m n _
                  · unfold buildCoreMatmulDagNodes
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
                    by_cases hm : m ≤ 16
                    · simp only [hm, ↓reduceIte]
                      exact ⟨_, List.mem_singleton_self _, rfl⟩
                    · simp only [hm, ↓reduceIte]
                      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

theorem extractCoreDagNode_of_supported {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    (hNdMem : nd ∈ g.nodes.toList)
    (hSup : SupportedCoreNode isConstVid nd)
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    ExtractCoreDagNodePost isConstVid g env env' cEnv' aEnv aEnv' mat' cNodes := by
  have hUnf := h
  unfold extractCoreDagNode at hUnf
  cases hOut : nd.outputs.toList with
  | nil => rw [hOut] at hUnf; cases hUnf
  | cons o outs =>
    cases outs with
    | cons _ _ => rw [hOut] at hUnf; cases hUnf
    | nil =>
      rcases o with ⟨outId, outTy⟩
      rw [hOut] at hUnf; dsimp only at hUnf
      have hOutArr := array_eq_singleton_of_toList hOut
      cases hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) with
      | true => rw [hDup] at hUnf; cases hUnf
      | false =>
        have hOutNone : (lookupLogicalShape env outId).isNone = true := by
          simp only [Bool.or_eq_false_iff] at hDup
          cases hL : lookupLogicalShape env outId <;> simp [hL] at hDup ⊢
        cases hSup with
        | lut neAct _ hLut =>
          exact extractCoreDagNode_lut hNdMem hOut hOutArr hDup hOutNone hLut
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | elemBinary bop hBop hBin hBinNotC =>
          exact extractCoreDagNode_elemBinary hNdMem hOut hOutArr hDup hOutNone hBop hBin hBinNotC
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | const bytes hConst hConstOut =>
          exact extractCoreDagNode_const hOut hOutArr hDup hConst hConstOut
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | conv kh kw sh sw pads groups hasBias act hAct hConv =>
          exact extractCoreDagNode_conv hNdMem hOut hOutArr hDup hOutNone hAct hConv
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | reduceMeanHW hRed =>
          exact extractCoreDagNode_reduceMeanHW hNdMem hOut hOutArr hDup hOutNone hRed
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | pool kind kh kw sh sw pad excl hPool =>
          exact extractCoreDagNode_pool hNdMem hOut hOutArr hDup hOutNone hPool
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | reshape1C c hResh =>
          exact extractCoreDagNode_reshape1C hNdMem hOut hOutArr hDup hOutNone hResh hReshape4D
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | sliceC c0 c1 hSl wSl _ hSlice =>
          exact extractCoreDagNode_sliceC hNdMem hOut hOutArr hDup hOutNone hSlice hReshape4D
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | concatC hConcat =>
          exact extractCoreDagNode_concatC hNdMem hOut hOutArr hDup hOutNone hConcat
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h
        | matmul scaleBits m0 n0 hMatmul hOutSh =>
          exact extractCoreDagNode_matmul hNdMem hOut hOutArr hDup hOutNone hMatmul hOutSh
            hEnvG hAliasInv hAliasFwd hCEnv hQNil h

theorem extractCoreDagNodes_supported {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env envF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {ns nsF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    (hSub : ∀ nd ∈ nodes, nd ∈ g.nodes.toList)
    (hSup : SupportedCoreNodes isConstVid nodes)
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNodes true env cEnv aEnv mat ns nodes =
      some (cNodes, envF, cEnvF, aEnvF, matF, nsF)) :
    AliasEnvInv envF aEnvF ∧
    AliasForwardOf g.nodes.toList aEnvF ∧
    (∀ dNd ∈ cNodes, SupportedDagNode g.nodes.toList dNd) ∧
    (∀ v, (lookupLogicalShape env v).isSome = true →
      (lookupLogicalShape envF v).isSome = true ∧ resolveAlias aEnvF v = resolveAlias aEnv v) ∧
    (∀ w, resolveAlias aEnvF w = w →
      (lookupLogicalShape env w).isNone = true →
      (lookupLogicalShape envF w).isSome = true →
      ∃ dNd ∈ cNodes, dNd.outId = w) := by
  induction nodes generalizing env cEnv aEnv mat ns cNodes with
  | nil =>
    unfold extractCoreDagNodes at h
    cases h
    refine ⟨hAliasInv, hAliasFwd, (fun _ hm => by cases hm), (fun _ hv => ⟨hv, rfl⟩), fun w _ hNone hSome => ?_⟩
    cases hL : lookupLogicalShape envF w <;> simp [hL] at hNone hSome
  | cons nd rest ih =>
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode true env cEnv aEnv mat ns nd with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨c1, env1, cEnv1, aEnv1, mat1, ns1⟩
      simp only [h1] at h
      obtain ⟨hEnvG1, hAliasInv1, hAliasFwd1, hCEnv1, hQ1, hStep⟩ :=
        extractCoreDagNode_of_supported (hSub nd List.mem_cons_self) (hSup nd List.mem_cons_self)
          hReshape4D hEnvG hAliasInv hAliasFwd hCEnv hQNil h1
      cases h2 : extractCoreDagNodes true env1 cEnv1 aEnv1 mat1 ns1 rest with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨cRest, envF', cEnvF', aEnvF', matF', nsF'⟩
        simp only [h2] at h
        cases h
        obtain ⟨hAliasInvF, hAliasFwdF, hSupRest, hMonoRest, hOutRest⟩ :=
          ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
            (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
            hEnvG1 hAliasInv1 hAliasFwd1 hCEnv1 hQ1 h2
        rcases hStep with ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, outId, outLog, outD, rIn, rfl, rfl, hOutNone, hRInNe⟩ |
            ⟨outId, outLog, outD, hAllSup, hHasOut, rfl, rfl, hOutNone⟩
        · refine ⟨hAliasInvF, hAliasFwdF, by simpa using hSupRest, hMonoRest, fun w hFix hNone hSome => ?_⟩
          obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone hSome
          exact ⟨dNd', by simpa using hMem, hId⟩
        · refine ⟨hAliasInvF, hAliasFwdF, by simpa using hSupRest, fun v hv => ?_, fun w hFix hNone hSome => ?_⟩
          · have hVNe : outId ≠ v := by
              intro hEq; subst hEq
              cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hv
            have hNeB : (outId == v) = false := beq_false_of_ne hVNe
            have hv1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
              unfold lookupLogicalShape; simp [hNeB, hv]
            obtain ⟨hSomeF, hRAF⟩ := hMonoRest v hv1
            refine ⟨hSomeF, ?_⟩
            dsimp only [resolveAlias] at hRAF
            rw [hNeB] at hRAF
            simpa using hRAF
          · have hWNe : w ≠ outId := by
              intro hEq; subst w
              have hOutSome1 : (lookupLogicalShape ((outId, outLog, outD) :: env) outId).isSome = true := by
                unfold lookupLogicalShape; simp
              have hRAF := (hMonoRest outId hOutSome1).2
              dsimp only [resolveAlias] at hRAF; simp only [beq_self_eq_true, ↓reduceIte] at hRAF
              rw [hRAF] at hFix
              exact hRInNe hFix
            have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) w).isNone = true := by
              unfold lookupLogicalShape
              have hNeB : (outId == w) = false := beq_false_of_ne hWNe.symm
              rw [hNeB]; exact hNone
            obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone1 hSome
            exact ⟨dNd', by simpa using hMem, hId⟩
        · refine ⟨hAliasInvF, hAliasFwdF, fun x hx => ?_, fun v hv => ?_, fun w hFix hNone hSome => ?_⟩
          · rcases List.mem_append.mp hx with hL | hR
            · exact hAllSup x hL
            · exact hSupRest x hR
          · have hv1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
              unfold lookupLogicalShape
              by_cases hEq : (outId == v) = true
              · simp [hEq]
              · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                simp [hF, hv]
            exact hMonoRest v hv1
          · by_cases hEq : outId = w
            · subst hEq
              obtain ⟨dNd, hMem1, hDId⟩ := hHasOut
              exact ⟨dNd, List.mem_append_left _ hMem1, hDId⟩
            · have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) w).isNone = true := by
                unfold lookupLogicalShape
                have hNe : (outId == w) = false := beq_false_of_ne hEq
                rw [hNe]; exact hNone
              obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone1 hSome
              exact ⟨dNd', List.mem_append_right _ hMem, hId⟩

theorem resolveCoreOutputs_supported
    {gNodes : List (IRNode CoreOp)}
    {env0 envFinal : CoreShapeEnv} {aEnv : CoreAliasEnv} {cNodes : List DagAneNode}
    {nextId nextId' : ValueId} {outVids : List ValueId}
    {copyNodes : List DagAneNode} {outs : List DagAneOutput}
    (hSup : ∀ dNd ∈ cNodes, SupportedDagNode gNodes dNd)
    (h : resolveCoreOutputs env0 envFinal aEnv cNodes nextId outVids = some (copyNodes, outs, nextId')) :
    copyNodes = [] ∧
    outs.map (·.id) = outVids.map (resolveAlias aEnv) ∧
    ∀ o ∈ outs, (lookupLogicalShape env0 o.id).isNone = true ∧
      ∃ outId, o.id = resolveAlias aEnv outId ∧ (lookupLogicalShape envFinal outId).isSome = true := by
  have hNotOv : ∀ v, isOversizedTransposeProducer cNodes v = false := by
    intro v
    unfold isOversizedTransposeProducer
    rw [List.any_eq_false]
    intro nd hMem
    cases hSup nd hMem with
    | unaryNeAct | neConv | binary | peReduce | pePool | nePool | cSlice | cConcat | neMatmul | matmulJoin => simp
  induction outVids generalizing nextId copyNodes outs with
  | nil =>
    unfold resolveCoreOutputs at h; cases h
    exact ⟨rfl, rfl, fun _ hm => by cases hm⟩
  | cons outId rest ih =>
    unfold resolveCoreOutputs at h
    cases hLu : lookupLogicalShape envFinal outId with
    | none => rw [hLu] at h; cases h
    | some p =>
      rcases p with ⟨_, d⟩
      rw [hLu] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hNotIn0
        simp only [hNotOv, Bool.false_eq_true, ↓reduceIte] at h
        cases hTail : resolveCoreOutputs env0 envFinal aEnv cNodes nextId rest with
        | none => rw [hTail] at h; cases h
        | some r =>
          rcases r with ⟨cTail, oTail, nsTail⟩
          rw [hTail] at h; cases h
          obtain ⟨hCT, hMapT, hOT⟩ := ih hTail
          refine ⟨hCT, by simp [hMapT], fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | hMem
          · refine ⟨?_, outId, rfl, by simp [hLu]⟩
            cases h0 : lookupLogicalShape env0 (resolveAlias aEnv outId) with
            | none => rfl
            | some _ => rw [h0] at hNotIn0; simp at hNotIn0
          · exact hOT o hMem

def NotNeActOrConv (dNd : DagAneNode) : Prop :=
  (∀ inId outId d act, dNd ≠ DagAneNode.unary inId outId d (.neAct act)) ∧
  (∀ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
    dNd ≠ DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∧
  (∀ inId outId inD outD cStart,
    dNd ≠ DagAneNode.cSlice inId outId inD outD cStart) ∧
  (∀ inIds outId inDs outD,
    dNd ≠ DagAneNode.cConcat inIds outId inDs outD) ∧
  (∀ inId outId inD outD kh kw sy sx pt pl nKind,
    dNd ≠ DagAneNode.nePool inId outId inD outD kh kw sy sx pt pl nKind) ∧
  (∀ aId bId outId heads m k n m0 totalM scaleBits,
    dNd ≠ DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits) ∧
  (∀ inIds outId heads totalM n sliceMs,
    dNd ≠ DagAneNode.matmulJoin inIds outId heads totalM n sliceMs)

theorem extractDagNode_pe_not_ne
    {sEnv sEnv' : List (ValueId × TensorDims)} {nd : IRNode AneOp} {dNd : DagAneNode}
    {peOp} {tp}
    (hOp : nd.op = AneOp.pe peOp tp)
    (hEx : extractDagNode sEnv nd = some (dNd, sEnv')) :
    NotNeActOrConv dNd := by
  have hElim : ∀ (hBad : (∃ inId outId d act, dNd = DagAneNode.unary inId outId d (.neAct act)) ∨
      (∃ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
        dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∨
      (∃ inId outId inD outD cStart, dNd = DagAneNode.cSlice inId outId inD outD cStart) ∨
      (∃ inIds outId inDs outD, dNd = DagAneNode.cConcat inIds outId inDs outD) ∨
      (∃ inId outId inD outD kh kw sy sx pt pl nKind,
        dNd = DagAneNode.nePool inId outId inD outD kh kw sy sx pt pl nKind) ∨
      (∃ aId bId outId heads m k n m0 totalM scaleBits,
        dNd = DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits) ∨
      (∃ inIds outId heads totalM n sliceMs,
        dNd = DagAneNode.matmulJoin inIds outId heads totalM n sliceMs)), False := by
    intro hBad
    unfold extractDagNode at hEx
    cases hO : nd.outputs.toList with
    | nil => rw [hO] at hEx; cases hEx
    | cons o os =>
      cases os with
      | cons _ _ => rw [hO] at hEx; cases hEx
      | nil =>
        rcases o with ⟨outId', outTy⟩
        rw [hO] at hEx; dsimp only at hEx
        cases hDt : (outTy.dtype != DType.fp16) with
        | true => rw [hDt] at hEx; cases hEx
        | false =>
          rw [hDt] at hEx
          cases hSeen : (lookupShape sEnv outId').isSome with
          | true => rw [hSeen] at hEx; cases hEx
          | false =>
            rw [hSeen] at hEx
            cases hP4 : parseDims4D? outTy.shape with
            | none => rw [hP4] at hEx; cases hEx
            | some outDims =>
              rw [hP4, hOp] at hEx; dsimp only at hEx
              cases peOp with
              | unary uOp =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      cases hNe : (inDims != outDims) with
                      | true => rw [hNe] at hEx; cases hEx
                      | false =>
                        rw [hNe] at hEx
                        cases uOp with
                        | abs =>
                          cases hEx
                          rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
                        | square =>
                          cases hEx
                          rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
                        | chain inSc bi sc =>
                          by_cases hc : (inSc.isSome || bi.isSome || sc.isSome) = true
                          · simp only [hc, ↓reduceIte] at hEx
                            cases hEx
                            rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
                          · simp [hc] at hEx
                        | binary _ _ _ _ => cases hEx
              | binary bOp rev =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | nil => rw [hI] at hEx; cases hEx
                  | cons b bs =>
                    cases bs with
                    | cons _ _ => rw [hI] at hEx; cases hEx
                    | nil =>
                      rw [hI] at hEx; dsimp only at hEx
                      cases hLuA : lookupShape sEnv a with
                      | none => rw [hLuA] at hEx; cases hEx
                      | some xDims =>
                        cases hLuB : lookupShape sEnv b with
                        | none => rw [hLuA, hLuB] at hEx; cases hEx
                        | some zDims =>
                          rw [hLuA, hLuB] at hEx; dsimp only at hEx
                          cases hBc : bcastCompatible xDims zDims outDims with
                          | false => simp [hBc] at hEx
                          | true =>
                            simp only [hBc, ↓reduceIte] at hEx
                            cases hEx
                            rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
              | pool op kh kw sh sw pad excl =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      cases hGh : Pool.poolAxisGeom inDims.h kh sh pad true <;>
                      cases hGw : Pool.poolAxisGeom inDims.w kw sw pad false <;>
                      rw [hGh, hGw] at hEx <;> try cases hEx
                      rename_i gh gw
                      dsimp only at hEx
                      by_cases hCond :
                          (decide (1 ≤ kh) && decide (kh ≤ 5) && decide (1 ≤ kw) && decide (kw ≤ 5) &&
                            (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                            decide (gh.padBefore < kh) && decide (gw.padBefore < kw) &&
                            outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out) = true
                      · simp only [hCond, ↓reduceIte] at hEx
                        cases hEx
                        rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
                      · simp [hCond] at hEx
              | reduce op axes eps =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      by_cases hCond :
                          (((!axes.isEmpty && (axes.reduceW || inDims.w == 1) &&
                            (!op.usesEps ||
                              Float16.f16IsFinite eps && !(eps &&& 32768 != 0 && eps &&& 32767 != 0)) &&
                            decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                            decide (inDims.w ≤ 65535) &&
                            outDims.c == if axes.reduceC = true then 1 else inDims.c) &&
                            outDims.h == if axes.reduceH = true then 1 else inDims.h) &&
                            outDims.w == 1) = true
                      · rw [ite_eq_left hCond] at hEx
                        cases hEx
                        rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> cases hEq
                      · rw [ite_eq_right hCond] at hEx; cases hEx
  exact ⟨fun inId outId d act hEq => hElim (Or.inl ⟨inId, outId, d, act, hEq⟩),
    fun inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep hEq =>
      hElim (Or.inr (Or.inl ⟨inId, outId, inD, outD, kh, kw, sy, sx, pt, pl, isDw, w, b?, act, hx, vy, ep, hEq⟩)),
    fun inId outId inD outD cStart hEq =>
      hElim (Or.inr (Or.inr (Or.inl ⟨inId, outId, inD, outD, cStart, hEq⟩))),
    fun inIds outId inDs outD hEq =>
      hElim (Or.inr (Or.inr (Or.inr (Or.inl ⟨inIds, outId, inDs, outD, hEq⟩)))),
    fun inId outId inD outD kh kw sy sx pt pl nKind hEq =>
      hElim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨inId, outId, inD, outD, kh, kw, sy, sx, pt, pl, nKind, hEq⟩))))),
    fun aId bId outId heads m k n m0 totalM scaleBits hEq =>
      hElim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨aId, bId, outId, heads, m, k, n, m0, totalM, scaleBits, hEq⟩)))))),
    fun inIds outId heads totalM n sliceMs hEq =>
      hElim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨inIds, outId, heads, totalM, n, sliceMs, hEq⟩))))))⟩

theorem extractDagNodes_allPe_not_ne
    {sEnv sEnvF : List (ValueId × TensorDims)}
    {nodes : List (IRNode AneOp)} {dNodes : List DagAneNode}
    (hPe : ∀ nd ∈ nodes, ∃ peOp tp, nd.op = AneOp.pe peOp tp)
    (hEx : extractDagNodes sEnv nodes = some (dNodes, sEnvF)) :
    ∀ dNd ∈ dNodes, NotNeActOrConv dNd := by
  induction nodes generalizing sEnv dNodes with
  | nil =>
    unfold extractDagNodes at hEx; cases hEx
    intro _ hm; cases hm
  | cons nd rest ih =>
    unfold extractDagNodes at hEx
    cases h1 : extractDagNode sEnv nd with
    | none => rw [h1] at hEx; cases hEx
    | some p1 =>
      rcases p1 with ⟨d0, s1⟩
      rw [h1] at hEx; dsimp only at hEx
      cases h2 : extractDagNodes s1 rest with
      | none => rw [h2] at hEx; cases hEx
      | some p2 =>
        rcases p2 with ⟨dRest, sF⟩
        rw [h2] at hEx; cases hEx
        obtain ⟨peOp, tp, hOp⟩ := hPe nd List.mem_cons_self
        intro dNd hMem
        rcases List.mem_cons.mp hMem with rfl | hR
        · exact extractDagNode_pe_not_ne hOp h1
        · exact ih (fun x hx => hPe x (List.mem_cons_of_mem _ hx)) h2 dNd hR

theorem closeIdentitySlices_supported
    {gNodes : List (IRNode CoreOp)} (cnodes : List DagAneNode) (rel : List (ValueId × ValueId))
    (hSup : ∀ cNd ∈ cnodes, SupportedDagNode gNodes cNd) :
    closeIdentitySlices cnodes rel = rel := by
  induction cnodes generalizing rel with
  | nil => rfl
  | cons cNd rest ih =>
    cases hSup cNd List.mem_cons_self with
    | cSlice cIn cOut cInD cOutD cStart hStrict =>
      unfold closeIdentitySlices
      have hNotId : (cStart == 0 && cOutD == cInD) = false := by
        cases hB : (cStart == 0 && cOutD == cInD) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hB
          rcases hStrict with hC0 | hD
          · exact absurd (beq_iff_eq.mp hB.1) hC0
          · have h2 := hB.2
            cases cOutD; cases cInD
            simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true, decide_eq_true_eq] at h2
            rcases h2 with ⟨rfl, rfl, rfl⟩
            exact False.elim (hD rfl)
      simp only [hNotId, Bool.false_eq_true, ↓reduceIte]
      exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    | unaryNeAct | neConv | binary | peReduce | pePool | nePool | cConcat | neMatmul | matmulJoin =>
      exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))

theorem matchInputs_mem_right
    {aInps cInps : List DagAneInput} {rel : List (ValueId × ValueId)}
    (h : matchInputs aInps cInps = .ok rel) :
    ∀ p ∈ rel, p.2 ∈ cInps.map (·.id) := by
  induction aInps generalizing cInps rel with
  | nil =>
    cases cInps with
    | nil => unfold matchInputs at h; cases h; intro _ hm; cases hm
    | cons _ _ => unfold matchInputs at h; cases h
  | cons a as ih =>
    cases cInps with
    | nil => unfold matchInputs at h; cases h
    | cons c cs =>
      unfold matchInputs at h
      split at h
      · cases h
      · obtain ⟨rest, hRest, hOk⟩ := except_bind_ok h
        cases hOk
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hMem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hRest p hMem)

theorem extractDagInputsLogical_ids
    {inps : List (ValueId × String × TensorType)}
    {dagInps : List DagAneInput} {shapes : List (List Nat)}
    (h : extractDagInputsLogical inps = some (dagInps, shapes)) :
    dagInps.map (·.id) = inps.map (·.1) := by
  induction inps generalizing dagInps shapes with
  | nil => unfold extractDagInputsLogical at h; cases h; rfl
  | cons inp rest ih =>
    rcases inp with ⟨vid, nm, ty⟩
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hL : logicalToDims? ty.shape.toList with
      | none => rw [hL] at h; cases h
      | some d =>
        rw [hL] at h
        cases hR : extractDagInputsLogical rest with
        | none => rw [hR] at h; cases h
        | some pr =>
          rcases pr with ⟨dRest, sRest⟩
          rw [hR] at h; dsimp only at h
          split at h
          · cases h
          · cases h
            simp [ih hR]

theorem validateDagNodes_preserves_subP
    {g0Nodes : List (IRNode CoreOp)} {P : ValueId → Prop}
    (cnodes : List DagAneNode)
    (hCSup : ∀ cNd ∈ cnodes, SupportedDagNode g0Nodes cNd)
    (hSubP : ∀ nd ∈ g0Nodes, ∀ bop, IsSupportedPeBin bop → nd.op = .elemBinary bop →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out)
    (hRedP : ∀ nd ∈ g0Nodes, nd.op = .reduce .mean #[2, 3] true 0 →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hPoolP : ∀ nd ∈ g0Nodes, ∀ kind kh kw sh sw pad excl, nd.op = .pool kind kh kw sh sw pad excl →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hReshapeP : ReshapePreserves P g0Nodes)
    (aNodes : List DagAneNode)
    (hANotNe : ∀ aNd ∈ aNodes, NotNeActOrConv aNd)
    (rel relF : List (ValueId × ValueId))
    (hRelP : ∀ p ∈ rel, P p.2)
    (hVal : validateDagNodes cnodes rel aNodes = .ok relF) :
    ∀ p ∈ relF, P p.2 := by
  induction aNodes generalizing rel with
  | nil =>
    unfold validateDagNodes at hVal; cases hVal; exact hRelP
  | cons aNd rest ih =>
    unfold validateDagNodes at hVal
    obtain ⟨cOutIds, hFind, hRest⟩ := except_bind_ok hVal
    dsimp only at hRest
    rw [closeIdentitySlices_supported cnodes _ hCSup] at hRest
    have hNewP : ∀ cOut ∈ cOutIds, P cOut := by
      have hFilterEmpty : ∀ p : DagAneNode → Bool,
          (∀ cNd ∈ cnodes, p cNd = false) → cnodes.filter p = [] := fun p hp =>
        List.filter_eq_nil_iff.mpr fun cNd hc => by simp [hp cNd hc]
      unfold findMatchingCoreNodes at hFind
      cases aNd with
      | unary aIn aOut aD aOp =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · cases hFind
          intro cOut hcOut
          rw [List.mem_map] at hcOut
          rcases hcOut with ⟨cNd, hMemFilt, _⟩
          obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
          cases hCSup cNd hMemC with
          | unaryNeAct cIn cOut' cD cAct =>
            unfold matchesCoreUnary at hPred
            simp only [Bool.and_eq_true] at hPred
            have hB := hPred.2
            cases aOp with
            | neAct act => exact False.elim ((hANotNe _ List.mem_cons_self).1 aIn aOut aD act rfl)
            | _ => cases hB
          | neConv | binary | peReduce | pePool | nePool | cSlice | cConcat | neMatmul | matmulJoin =>
            simp [matchesCoreUnary] at hPred
      | neConv aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.1
          aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp rfl)
      | cSlice aIn aOut aInD aOutD aCStart =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.1 aIn aOut aInD aOutD aCStart rfl)
      | cConcat aInIds aOut aInDs aOutD =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.2.1 aInIds aOut aInDs aOutD rfl)
      | nePool aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aKind =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.2.2.1
          aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aKind rfl)
      | neMatmul aA aB aOut aH aM aK aN aM0 aTot aSc =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.2.2.2.1
          aA aB aOut aH aM aK aN aM0 aTot aSc rfl)
      | matmulJoin aIns aOut aH aTot aN aMs =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.2.2.2.2
          aIns aOut aH aTot aN aMs rfl)
      | binary aX aZ aOut aXD aZD aOutD aOp aRev =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · split at hFind
          · cases hFind
          · cases hFind
            intro cOut hcOut
            rw [List.mem_map] at hcOut
            rcases hcOut with ⟨cNd, hMemFilt, hOutEq⟩
            obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
            cases hCSup cNd hMemC with
            | binary cX cZ origX origZ cOut' cXD cZD cOutD bop peOp hBop _ hAliasFn nd hNdMem hNdOp hNdIn outTy hNdOut =>
              simp only [DagAneNode.outId] at hOutEq
              subst hOutEq
              unfold matchesCoreBinary at hPred
              simp only [Bool.and_eq_true] at hPred
              have hRelX : isRelated rel aX cX = true := hPred.1.1.1.1.1.2
              have hRelZ : isRelated rel aZ cZ = true := hPred.1.1.1.1.2
              obtain ⟨px, hPxMem, hPxEq⟩ := List.any_eq_true.mp hRelX
              obtain ⟨pz, hPzMem, hPzEq⟩ := List.any_eq_true.mp hRelZ
              simp only [Bool.and_eq_true, beq_iff_eq] at hPxEq hPzEq
              have hPX : P cX := hPxEq.2 ▸ hRelP px hPxMem
              have hPZ : P cZ := hPzEq.2 ▸ hRelP pz hPzMem
              obtain ⟨hFX, hFZ⟩ := hAliasFn P hReshapeP
              exact hSubP nd hNdMem bop hBop hNdOp origX origZ cOut' outTy hNdIn hNdOut (hFX hPX) (hFZ hPZ)
            | unaryNeAct | neConv | peReduce | pePool | nePool | cSlice | cConcat | neMatmul | matmulJoin =>
              simp [matchesCoreBinary] at hPred
      | peReduce aIn aOut aInD aOutD aRc aRh aKind =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · cases hFind
          intro cOut hcOut
          rw [List.mem_map] at hcOut
          rcases hcOut with ⟨cNd, hMemFilt, hOutEq⟩
          obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
          cases hCSup cNd hMemC with
          | peReduce cIn origIn cOut' cInD cOutD cKind hAliasFn nd hNdMem hNdOp hNdIn outTy hNdOut =>
            simp only [DagAneNode.outId] at hOutEq
            subst hOutEq
            unfold matchesCorePeReduce at hPred
            simp only [Bool.and_eq_true] at hPred
            have hRelIn : isRelated rel aIn cIn = true := hPred.1.1.1.1.1
            obtain ⟨px, hPxMem, hPxEq⟩ := List.any_eq_true.mp hRelIn
            simp only [Bool.and_eq_true, beq_iff_eq] at hPxEq
            have hPX : P cIn := hPxEq.2 ▸ hRelP px hPxMem
            rcases hNdOp with hOpRed | ⟨kind, kh, kw, sh, sw, pad, excl, _, _, hOpPool, _⟩
            · exact hRedP nd hNdMem hOpRed origIn cOut' outTy hNdIn hNdOut (hAliasFn P hReshapeP hPX)
            · exact hPoolP nd hNdMem kind kh kw sh sw pad excl hOpPool origIn cOut' outTy hNdIn hNdOut (hAliasFn P hReshapeP hPX)
          | unaryNeAct | neConv | binary | pePool | nePool | cSlice | cConcat | neMatmul | matmulJoin =>
            simp [matchesCorePeReduce] at hPred
      | pePool aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aKind =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · cases hFind
          intro cOut hcOut
          rw [List.mem_map] at hcOut
          rcases hcOut with ⟨cNd, hMemFilt, hOutEq⟩
          obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
          cases hCSup cNd hMemC with
          | pePool cIn origIn cOut' cInD cOutD cKh cKw cSy cSx cPt cPl cKind
              kind sh sw pad excl gh gw _ hAliasFn nd hNdMem hNdOp hNdIn outTy hNdOut =>
            simp only [DagAneNode.outId] at hOutEq
            subst hOutEq
            unfold matchesCorePePool at hPred
            simp only [Bool.and_eq_true] at hPred
            have hRelIn : isRelated rel aIn cIn = true := hPred.1.1.1.1.1.1.1.1.1
            obtain ⟨px, hPxMem, hPxEq⟩ := List.any_eq_true.mp hRelIn
            simp only [Bool.and_eq_true, beq_iff_eq] at hPxEq
            have hPX : P cIn := hPxEq.2 ▸ hRelP px hPxMem
            exact hPoolP nd hNdMem kind cKh cKw sh sw pad excl hNdOp origIn cOut' outTy hNdIn hNdOut (hAliasFn P hReshapeP hPX)
          | unaryNeAct | neConv | binary | peReduce | nePool | cSlice | cConcat | neMatmul | matmulJoin =>
            simp [matchesCorePePool] at hPred
      | _ =>
        dsimp only at hFind
        rw [hFilterEmpty _ (fun cNd hc => by
          cases hCSup cNd hc with
          | unaryNeAct | neConv | binary | peReduce | pePool | nePool | cSlice | cConcat | neMatmul | matmulJoin => rfl)] at hFind
        cases hFind
    apply ih (fun x hx => hANotNe x (List.mem_cons_of_mem _ hx)) _ _ hRest
    intro p hp
    rcases List.mem_append.mp hp with hNew | hOld
    · rw [List.mem_map] at hNew
      rcases hNew with ⟨cOut, hcMem, rfl⟩
      exact hNewP cOut hcMem
    · exact hRelP p hOld

theorem checkOutputsRelated_mem
    {rel : List (ValueId × ValueId)} {idx : Nat}
    {aOuts cOuts : List DagAneOutput}
    (h : checkOutputsRelated rel idx aOuts cOuts = .ok ()) :
    ∀ cOut ∈ cOuts, ∃ aId, (aId, cOut.id) ∈ rel := by
  induction aOuts generalizing idx cOuts with
  | nil =>
    cases cOuts with
    | nil => intro _ hm; cases hm
    | cons _ _ => unfold checkOutputsRelated at h; cases h
  | cons a as ih =>
    cases cOuts with
    | nil => unfold checkOutputsRelated at h; cases h
    | cons c cs =>
      unfold checkOutputsRelated at h
      split at h
      · cases h
      · rename_i hNotRel
        split at h
        · cases h
        · intro cOut hcOut
          rcases List.mem_cons.mp hcOut with rfl | hRest
          · have hRel : isRelated rel a.id cOut.id = true := by
              cases hr : isRelated rel a.id cOut.id
              · rw [hr] at hNotRel; exact absurd rfl hNotRel
              · rfl
            obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hRel
            simp only [Bool.and_eq_true, beq_iff_eq] at hpEq
            exact ⟨p.1, by rcases p with ⟨p1, p2⟩; dsimp only at hpEq; rw [← hpEq.2]; exact hpMem⟩
          · exact ih h cOut hRest

theorem validateCoreToAne_noNeNorm_outputs
    {isConstVid : ValueId → Prop}
    {g2 : SSAGraph CoreOp} {opts : LayoutSelectOptions} {aneProg : AneProgram}
    {g0Nodes : List (IRNode CoreOp)} {P : ValueId → Prop}
    (hSup : SupportedCoreNodes isConstVid g2.nodes.toList)
    (hReshape4D : ReshapeInputsExact4D g2)
    (hSubSublist : ∀ nd ∈ g2.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hNoNe : aneProgHasNeNormOp aneProg = false)
    (hInP : ∀ inp ∈ g2.inputs.toList, P inp.1)
    (hSubP : ∀ nd ∈ g0Nodes, ∀ bop, IsSupportedPeBin bop → nd.op = .elemBinary bop →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out)
    (hRedP : ∀ nd ∈ g0Nodes, nd.op = .reduce .mean #[2, 3] true 0 →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hPoolP : ∀ nd ∈ g0Nodes, ∀ kind kh kw sh sw pad excl, nd.op = .pool kind kh kw sh sw pad excl →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hReshapeP : ReshapePreserves P g0Nodes) :
    ∀ outVid ∈ g2.outputs.toList, P outVid := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  cases hCoreExt : extractMultiCoreDag? g2 with
  | none => rw [hCoreExt] at hVal; cases hVal
  | some cdesc =>
    rw [hCoreExt] at hVal
    cases hAneExt : extractMultiDagAne? aneProg with
    | none => rw [hAneExt] at hVal; cases hVal
    | some adesc =>
      rw [hAneExt] at hVal; dsimp only at hVal
      cases hNeed : (cdesc.needsInputNeNorm != adesc.needsInputNeNorm) with
      | true => rw [hNeed] at hVal; cases hVal
      | false =>
        rw [hNeed] at hVal; simp only [Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨rel0, hMatchIn, hVal2⟩ := except_bind_ok hVal
        obtain ⟨relF, hValNds, hChkOuts⟩ := except_bind_ok hVal2
        have hReshapeLift : ∀ Q : ValueId → Prop, ReshapePreserves Q g0Nodes → ReshapePreserves Q g2.nodes.toList := by
          intro Q hQ0 nd hMem c hOp x out outTy hIn hOut hQx
          exact hQ0 nd (hSubSublist nd hMem (Or.inr (Or.inr (Or.inl ⟨c, hOp⟩)))) c hOp x out outTy hIn hOut hQx
        have hCoreProps :
            (∀ cIn ∈ cdesc.inputs.toList, P cIn.id) ∧
            (∀ cNd ∈ cdesc.nodes.toList, SupportedDagNode g0Nodes cNd) ∧
            ∃ aEnvF : CoreAliasEnv,
              AliasForwardOf g2.nodes.toList aEnvF ∧
              cdesc.outputs.toList.map (·.id) = g2.outputs.toList.map (resolveAlias aEnvF) := by
          unfold extractMultiCoreDag? at hCoreExt
          split at hCoreExt
          · cases hCoreExt
          · cases hIn : extractDagInputsLogical g2.inputs.toList with
            | none => simp [hIn] at hCoreExt
            | some pIn =>
              rcases pIn with ⟨inps, inShapes⟩
              cases inps with
              | nil => simp [hIn] at hCoreExt
              | cons in0 restInps =>
                cases inShapes with
                | nil => simp [hIn] at hCoreExt
                | cons sh0 restShs =>
                  simp only [hIn] at hCoreExt
                  cases hNds : extractCoreDagNodes true
                      (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
                      { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g2 + 1)
                      g2.nodes.toList with
                  | none => simp [hNds] at hCoreExt
                  | some rNds =>
                    rcases rNds with ⟨cNodes, envF, cEnvF, aEnvF, _, nsF⟩
                    simp only [hNds] at hCoreExt
                    split at hCoreExt
                    · cases hCoreExt
                    · have hEnv0G : EnvMatchesGraph g2 (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) := by
                        intro v logSh d hLu
                        obtain ⟨hD, inp, hMem, hId, hSh⟩ := dagInputLogicalShapeEnv_matches hIn v logSh d hLu
                        exact ⟨hD, Or.inl ⟨inp, hMem, hId, hSh⟩⟩
                      have hAlias0Inv : AliasEnvInv (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] :=
                        ⟨fun _ h => absurd rfl h, fun _ h => h, fun _ => rfl⟩
                      have hAlias0Fwd : AliasForwardOf g2.nodes.toList [] := fun _ _ _ h => h
                      obtain ⟨_, hAliasFwdF, hCSup2, _, _⟩ :=
                        extractCoreDagNodes_supported (fun _ h => h) hSup hReshape4D
                          hEnv0G hAlias0Inv hAlias0Fwd (fun _ _ h => by cases h) rfl hNds
                      have hCSup0 : ∀ cNd ∈ cNodes, SupportedDagNode g0Nodes cNd := fun cNd hc => by
                        cases hCSup2 cNd hc with
                        | unaryNeAct inId outId d act => exact .unaryNeAct inId outId d act
                        | neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep =>
                          exact .neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep
                        | binary rX rZ origX origZ oId xD zD oD bop peOp hBop hPeOp hAFn nd hMem hOp hIns outTy hOuts =>
                          exact .binary rX rZ origX origZ oId xD zD oD bop peOp hBop hPeOp
                            (fun Q hQ => hAFn Q (hReshapeLift Q hQ))
                            nd (hSubSublist nd hMem (Or.inl ⟨bop, hBop, hOp⟩)) hOp hIns outTy hOuts
                        | peReduce rIn origIn oId inD oD rKind hAFn nd hMem hOp hIns outTy hOuts =>
                          have hMem0 : nd ∈ g0Nodes := by
                            rcases hOp with hRed | ⟨kind, kh, kw, sh, sw, pad, excl, gh, gw, hPool, hRes⟩
                            · exact hSubSublist nd hMem (Or.inr (Or.inl hRed))
                            · exact hSubSublist nd hMem (Or.inr (Or.inr (Or.inr ⟨kind, kh, kw, sh, sw, pad, excl, inD, gh, gw, hPool, Or.inr hRes⟩)))
                          exact .peReduce rIn origIn oId inD oD rKind
                            (fun Q hQ => hAFn Q (hReshapeLift Q hQ))
                            nd hMem0 hOp hIns outTy hOuts
                        | pePool rIn origIn oId inD oD kh kw sy sx pt pl pKind
                            kind sh sw pad excl gh gw hRes hAFn nd hMem hOp hIns outTy hOuts =>
                          exact .pePool rIn origIn oId inD oD kh kw sy sx pt pl pKind
                            kind sh sw pad excl gh gw hRes
                            (fun Q hQ => hAFn Q (hReshapeLift Q hQ))
                            nd (hSubSublist nd hMem (Or.inr (Or.inr (Or.inr ⟨kind, kh, kw, sh, sw, pad, excl, inD, gh, gw, hOp, Or.inl hRes⟩))))
                            hOp hIns outTy hOuts
                        | nePool inId outId inD outD kh kw sy sx pt pl nKind =>
                          exact .nePool inId outId inD outD kh kw sy sx pt pl nKind
                        | cSlice inId outId inD outD cStart hStrict =>
                          exact .cSlice inId outId inD outD cStart hStrict
                        | cConcat inIds outId inDs outD =>
                          exact .cConcat inIds outId inDs outD
                        | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
                          exact .neMatmul aId bId outId heads m k n m0 totalM scaleBits
                        | matmulJoin inIds outId heads totalM n sliceMs =>
                          exact .matmulJoin inIds outId heads totalM n sliceMs
                      cases hOuts : resolveCoreOutputs
                          (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) envF aEnvF
                          cNodes nsF g2.outputs.toList with
                      | none => simp [hOuts] at hCoreExt
                      | some rOuts =>
                        rcases rOuts with ⟨copyNodes, outs, _⟩
                        simp only [hOuts] at hCoreExt
                        cases hCoreExt
                        obtain ⟨hCopyNil, hOutMap, _⟩ := resolveCoreOutputs_supported hCSup0 hOuts
                        subst hCopyNil
                        have hInIds := extractDagInputsLogical_ids hIn
                        refine ⟨fun cIn hcIn => ?_, by simpa using hCSup0, aEnvF, hAliasFwdF, by simpa using hOutMap⟩
                        have hMemMap : cIn.id ∈ (in0 :: restInps).map (·.id) :=
                          List.mem_map.mpr ⟨cIn, by simpa using hcIn, rfl⟩
                        rw [hInIds, List.mem_map] at hMemMap
                        rcases hMemMap with ⟨inp, hInpMem, hIdEq⟩
                        exact hIdEq ▸ hInP inp hInpMem
        obtain ⟨hCInP, hCSup0, aEnvF, hAliasFwdF, hCOutsMap⟩ := hCoreProps
        have hAneAllPe : ∀ nd ∈ aneProg.graph.nodes.toList, ∃ peOp tp, nd.op = AneOp.pe peOp tp := by
          intro nd hMem
          have hAnyFalse : ∀ (i : Nat) (hi : i < aneProg.graph.nodes.size),
              (match (aneProg.graph.nodes[i]'hi).op with
               | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
               | .pe _ _ => false) = false := by
            intro i hi
            cases hM : (match (aneProg.graph.nodes[i]'hi).op with
                | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
                | .pe _ _ => false) with
            | false => rfl
            | true =>
              have hTrue : aneProgHasNeNormOp aneProg = true := by
                unfold aneProgHasNeNormOp
                exact Array.any_eq_true.mpr ⟨i, hi, hM⟩
              rw [hTrue] at hNoNe; cases hNoNe
          obtain ⟨i, hi, hEqNd⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
          have hF := hAnyFalse i hi
          rw [hEqNd] at hF
          cases hOp : nd.op with
          | pe peOp tp => exact ⟨peOp, tp, rfl⟩
          | neAct _ _ _ => rw [hOp] at hF; cases hF
          | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
          | neMatmul _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
          | dmaView _ _ => rw [hOp] at hF; cases hF
        obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
          extractMultiDagAne_components hAneExt
        have hANotNe : ∀ aNd ∈ adesc.nodes.toList, NotNeActOrConv aNd := by
          have hD := extractDagNodes_allPe_not_ne hAneAllPe hFullNds
          simpa [hFullNdsArr] using hD
        have hRel0P : ∀ p ∈ rel0, P p.2 := by
          intro p hp
          have hMem := matchInputs_mem_right hMatchIn p hp
          rw [List.mem_map] at hMem
          rcases hMem with ⟨cIn, hcIn, hId⟩
          exact hId ▸ hCInP cIn hcIn
        rw [closeIdentitySlices_supported cdesc.nodes.toList rel0 hCSup0] at hValNds
        have hRelFP : ∀ p ∈ relF, P p.2 :=
          validateDagNodes_preserves_subP cdesc.nodes.toList hCSup0 hSubP hRedP hPoolP hReshapeP
            adesc.nodes.toList hANotNe rel0 relF hRel0P hValNds
        intro outVid hOutMem
        have hMemRA : resolveAlias aEnvF outVid ∈ cdesc.outputs.toList.map (·.id) := by
          rw [hCOutsMap]
          exact List.mem_map.mpr ⟨outVid, hOutMem, rfl⟩
        rw [List.mem_map] at hMemRA
        rcases hMemRA with ⟨cOut, hcOutMem, hIdEq⟩
        obtain ⟨aId, hPairMem⟩ := checkOutputsRelated_mem hChkOuts cOut hcOutMem
        have hPRA : P (resolveAlias aEnvF outVid) := hIdEq ▸ hRelFP (aId, cOut.id) hPairMem
        exact hAliasFwdF outVid P (hReshapeLift P hReshapeP) hPRA

-- ============================================================================
-- 4. ONNX → CoreIR Simulation (`lowerOnnxToCore_sound`)
-- ============================================================================

theorem lowerCoreToAne_needsInputNeNorm_eq
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g2) (hDag : MultiDagAneProgram aneProg)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    (multiCoreDagDesc g2 hCore).needsInputNeNorm = (multiDagAneDesc aneProg hDag).needsInputNeNorm := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  rw [extractMultiCoreDag_eq_some_desc hCore, extractMultiDagAne_eq_some_desc hDag] at hVal
  dsimp only at hVal
  cases hNe : ((multiCoreDagDesc g2 hCore).needsInputNeNorm != (multiDagAneDesc aneProg hDag).needsInputNeNorm) with
  | true => rw [hNe] at hVal; cases hVal
  | false => exact bne_eq_false_iff_eq.mp hNe

end Vane.Proofs.E2E
