module

import Vane.Proofs.CoreToHwx.PhaseConv
import all Vane.Pe
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.Common.DagInvariants
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

/-!
# CoreIR ↔ `DagAneNode` Translation Validation Soundness (`validateDagNodes_sound`)

Proves identity-slice closure (`closeIdentitySlices_sound`) and step-by-step relational
soundness (`validateDagNodes_sound`) between CoreIR and `DagAneNode`s.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Option A Validator Soundness (`validateCoreToAne_sound`)
-- ============================================================================

theorem isRelated_iff {rel : List (ValueId × ValueId)} {a c : ValueId} :
    isRelated rel a c = true ↔ (a, c) ∈ rel := by
  simp only [isRelated, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, hm, rfl, rfl⟩ => hm, fun hm => ⟨(a, c), hm, rfl, rfl⟩⟩

@[expose] def RelMatchesCore (rel : List (ValueId × ValueId)) (vEnv : DagEnv) (cEnvFinal : Env UInt16) :
    Prop :=
  ∀ aVid cVid, isRelated rel aVid cVid = true →
    ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some d),
        cEnvFinal cVid = some cVal ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          t ch r col = tensorValToTensorLogical d cVal hsh ch r col

@[expose] def RelDomainIn (sEnv : List (ValueId × TensorDims)) (rel : List (ValueId × ValueId)) :
    Prop :=
  ∀ p ∈ rel, (lookupShape sEnv p.1).isSome = true

theorem matchInputs_props :
    ∀ {aInps cInps : List DagAneInput} {m0 : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok m0 →
      aInps.length = cInps.length ∧
      (∀ (i : Nat) (hi : i < aInps.length) (hc : i < cInps.length),
        aInps[i].dims = cInps[i].dims) ∧
      m0 = (aInps.zip cInps).map (fun p => (p.1.id, p.2.id)) := by
  intro aInps; induction aInps with
  | nil =>
    intro cInps m0 h
    cases cInps with
    | cons _ _ => cases h
    | nil => cases h; exact ⟨rfl, (fun _ hi _ => by cases hi), rfl⟩
  | cons a as ih =>
    intro cInps m0 h
    cases cInps with
    | nil => cases h
    | cons c cs =>
      dsimp only [matchInputs] at h
      have ⟨hdim, h⟩ := except_ite_error_ok h
      have hdimEq : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a (by rw [hdim]; exact Bool.false_ne_true)
      obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok h; cases hOk
      have ⟨hlen, hdims, hzip⟩ := ih hmRest
      refine ⟨congrArg Nat.succ hlen, fun i hi hc => ?_, by rw [List.zip_cons_cons, List.map_cons, hzip]⟩
      cases i with
      | zero => exact hdimEq
      | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

theorem matchStaticInputs_props {cStatics : List DagAneInput} :
    ∀ {aStatics : List DagAneInput} {rel : List (ValueId × ValueId)},
      matchStaticInputs cStatics aStatics = .ok rel →
      ∀ p ∈ rel, ∃ a ∈ aStatics, ∃ c ∈ cStatics,
        p = (a.id, c.id) ∧ a.dims = c.dims ∧ a.staticData? = c.staticData? := by
  intro aStatics; induction aStatics with
  | nil =>
    intro rel h p hp; cases h; cases hp
  | cons a rest ih =>
    intro rel h p hp
    dsimp only [matchStaticInputs] at h
    have ⟨_, h1⟩ := except_ite_error_ok h
    obtain ⟨tail, hTail, hOk⟩ := except_bind_ok h1; cases hOk
    rcases List.mem_append.mp hp with hHit | hInTail
    · obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hHit
      obtain ⟨hcIn, hcPred⟩ := List.mem_filter.mp hcMem
      simp only [Bool.and_eq_true] at hcPred
      have hDimEq : c.dims = a.dims := tensorDims_eq_of_beq hcPred.1
      have hSdEq : c.staticData? = a.staticData? := beq_iff_eq.mp hcPred.2
      exact ⟨a, List.mem_cons_self .., c, hcIn, hcEq.symm, hDimEq.symm, hSdEq.symm⟩
    · obtain ⟨a', ha', c, hc, hpEq, hDim, hSd⟩ := ih hTail p hInTail
      exact ⟨a', List.mem_cons_of_mem _ ha', c, hc, hpEq, hDim, hSd⟩

theorem surfaceOf_tensorValToTensor_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : t.shape = [1, d1.c, d1.h, d1.w])
    (h2 : t.shape = [1, d2.c, d2.h, d2.w]) :
    surfaceOf d1 (tensorValToTensor d1 t h1) = surfaceOf d2 (tensorValToTensor d2 t h2) := by
  subst hd; rfl

theorem surfaceOf_tensorValToTensorLogical_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : logicalToDims? t.shape = some d1)
    (h2 : logicalToDims? t.shape = some d2) :
    surfaceOf d1 (tensorValToTensorLogical d1 t h1) = surfaceOf d2 (tensorValToTensorLogical d2 t h2) := by
  subst hd; rfl

-- ============================================================================
-- 4a. Private BEq Lawfulness Instances
-- ============================================================================

private theorem beq_and2_self {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] (a : α) (b : β) :
    (a == a && b == b) = true := by rw [beq_self_eq_true, beq_self_eq_true]; rfl

private theorem beq_and3_self {α β γ : Type} [BEq α] [BEq β] [BEq γ]
    [LawfulBEq α] [LawfulBEq β] [LawfulBEq γ] (a : α) (b : β) (c : γ) :
    (a == a && (b == b && c == c)) = true := by rw [beq_self_eq_true, beq_and2_self]; rfl

private instance : LawfulBEq TensorDims where
  eq_of_beq := tensorDims_eq_of_beq
  rfl {a} := by cases a; exact beq_and3_self _ _ _

private instance : LawfulBEq PeBinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq PePoolKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | max => rfl | avg x => exact beq_self_eq_true x

private instance : LawfulBEq NePoolKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | max => rfl | avg x => exact beq_self_eq_true x

private instance : LawfulBEq NeChannelReduceKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | sum x => exact beq_self_eq_true x | _ => rfl

private instance : LawfulBEq PeReduceKind where
  eq_of_beq {a b} h := by
    cases a; cases b; change (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _)))) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  rfl {a} := by
    cases a; change (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _)))) = true
    rw [beq_self_eq_true, beq_self_eq_true, beq_and3_self]; rfl

private instance : LawfulBEq NeActOpDesc where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
      | (change (_ == _ && _ == _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  rfl {a} := by
    cases a with
    | clip x y => exact beq_and2_self x y
    | threshold x | thresholdedRelu x | clampMax x | clampMin x => exact beq_self_eq_true x
    | generalLut t p s => exact beq_and3_self t p s
    | _ => rfl

private instance : LawfulBEq DagNodeOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  rfl {a} := by cases a with | peChain x y z => exact beq_and3_self x y z | neAct x => exact beq_self_eq_true x | _ => rfl

private instance : LawfulBEq ConvActDesc where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | lut x => exact beq_self_eq_true x | _ => rfl

private instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := ByteArray.ext (beq_iff_eq.mp (show (a.data == b.data) = true from h))
  rfl {a} := show (a.data == a.data) = true from beq_self_eq_true _

private instance : LawfulBEq QuantConvWeights where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | cases h
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      | (change (_ == _ && (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _))))) = true at h
         simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
  rfl {a} := by
    cases a with
    | pal x y z => exact beq_and3_self x y z
    | int _ _ _ _ _ _ => change (_ == _ && (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _))))) = true; rw [beq_self_eq_true, beq_self_eq_true, beq_self_eq_true, beq_and3_self]; rfl

-- ============================================================================
-- 4b. Identity-Slice Closure & Relation-Step Helpers
-- ============================================================================

private theorem closeIdentitySlices_ite
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    {rel : List (ValueId × ValueId)} {cIn cOut : ValueId} {c : Bool}
    (hDom : RelDomainIn sEnv rel) (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hTrue : c = true →
      ∃ (d : TensorDims) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some d) (hySh : logicalToDims? tyVal.shape = some d),
        cEnvFinal cIn = some txVal ∧ cEnvFinal cOut = some tyVal ∧
        ∀ ch r col, tensorValToTensorLogical d txVal hxSh ch r col = tensorValToTensorLogical d tyVal hySh ch r col) :
    let rel' := if c then (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut)) ++ rel else rel
    RelDomainIn sEnv rel' ∧ RelMatchesCore rel' vEnv cEnvFinal := by
  cases c with
  | false => exact ⟨hDom, hRel⟩
  | true =>
    obtain ⟨d, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPixEq⟩ := hTrue rfl
    refine ⟨fun p hp => (List.mem_append.mp hp).elim
      (fun h => by obtain ⟨q, hq, _, rfl⟩ := mem_map_filter_iff.mp h; exact hDom q hq) (hDom p),
      fun aVid cVid hIsRel d' t hlv => ?_⟩
    rcases List.mem_append.mp (isRelated_iff.mp hIsRel) with hNew | hOld
    · obtain ⟨⟨qa, qc⟩, hqMem, hqEq, hPair⟩ := mem_map_filter_iff.mp hNew
      injection hPair with hA hC; subst hA; subst hC
      obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel qa cIn (isRelated_iff.mpr (beq_iff_eq.mp hqEq ▸ hqMem)) d' t hlv
      cases some_eq_of_eq_some hInEnv hTxEnv; cases some_eq_of_eq_some hInSh hxSh
      exact ⟨tyVal, hySh, hTyEnv, fun ch r col => (hInEq ch r col).trans (hPixEq ch r col)⟩
    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d' t hlv

theorem closeIdentitySlices_sound
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16} :
    ∀ {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      RelDomainIn sEnv (closeIdentitySlices cnodes rel) ∧
      RelMatchesCore (closeIdentitySlices cnodes rel) vEnv cEnvFinal := by
  intro cnodes; induction cnodes with
  | nil => intro _ _ hDom hRel; exact ⟨hDom, hRel⟩
  | cons cn rest ih =>
    intro rel hSat hDom hRel
    have hSatRest : ∀ x ∈ rest, CoreNodeSatisfied cEnvFinal x := fun x hx => hSat x (List.mem_cons_of_mem _ hx)
    cases cn with
    | cSlice cIn cOut cInD cOutD cStart =>
      have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := cStart == 0 && cOutD == cInD) hDom hRel fun hId => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hId; rcases hId with ⟨rfl, rfl⟩
        rcases hSat _ (List.mem_cons_self ..) with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        exact ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => by
          rw [hPix ch r col]; congr 1; exact Fin.ext (Nat.zero_add ch.val).symm⟩
      exact ih hSatRest hDom' hRel'
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with | true => exact ih hSatRest hDom hRel | false =>
      have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := cOutD == cInD) hDom hRel fun hId => by
        obtain rfl := beq_iff_eq.mp hId
        rcases hSat _ (List.mem_cons_self ..) with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        refine ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => ?_⟩
        rw [hPix ch r col]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hremLt : r.val * cOutD.w + col.val < cOutD.h * cOutD.w := mul_add_lt_mul r.isLt col.isLt
        have hflatEq : (ch.val * cOutD.h + r.val) * cOutD.w + col.val = ch.val * (cOutD.h * cOutD.w) + (r.val * cOutD.w + col.val) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
        simp only [flatIdx4D, hflatEq, mul_add_div hremLt, mul_add_mod hremLt, mul_add_div col.isLt, mul_add_mod col.isLt]
      exact ih hSatRest hDom' hRel'
    | transpose cIn cOut cInD cOutD perm =>
      have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := perm == #[0, 1, 2, 3] && cOutD == cInD) hDom hRel fun hId => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hId; rcases hId with ⟨rfl, rfl⟩
        rcases hSat _ (List.mem_cons_self ..) with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        exact ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => by
          rw [hPix ch r col]
          have hBnd : ch.val < cOutD.c ∧ r.val < cOutD.h ∧ col.val < cOutD.w := ⟨ch.isLt, r.isLt, col.isLt⟩
          simp only [show transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val from rfl,
            show transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val from rfl,
            show transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val from rfl, hBnd, and_self, ↓reduceDIte]⟩
      exact ih hSatRest hDom' hRel'
    | _ => exact ih hSatRest hDom hRel

section StepHelpers
variable {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)}
  {vEnv vEnv' : DagEnv} {cEnvFinal : Env UInt16}
  {aIn aX aZ aOut : ValueId} {dIn dX dZ dOut : TensorDims}
  {pred : DagAneNode → Bool} {cOutIds : List ValueId}

private theorem findIds_eq {errMsg : String}
    (h : (let ids := (cnodes.filter pred).map DagAneNode.outId
          if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds) :
    cOutIds = (cnodes.filter pred).map DagAneNode.outId :=
  (except_ite_err_ok h).2.symm

private theorem relMatchesCore_lookup_eq (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {cIn : ValueId} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    ∀ ch r col, tIn ch r col = tensorValToTensorLogical dIn txVal hxSh ch r col := by
  obtain ⟨_, _, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
  cases some_eq_of_eq_some hInEnv hTxEnv; exact hInEq

private theorem relMatchesCore_lookup_funext (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {cIn : ValueId} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    tIn = tensorValToTensorLogical dIn txVal hxSh :=
  funext fun ch => funext fun r => funext fun col => relMatchesCore_lookup_eq hRel hInRel hluV hTxEnv ch r col

private theorem relMatchesCore_step {tOut : Tensor UInt16 dOut}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hMatch : ∀ cn ∈ cnodes, pred cn = true →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some dOut),
        cEnvFinal cn.outId = some cVal ∧ ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut cVal hsh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  subst hIds; intro aVid cVid hIsRel d t hlv
  rw [isRelated_iff] at hIsRel; dsimp only [lookupDagVal] at hlv
  cases heq : (aOut == aVid) with
  | true =>
    rw [heq] at hlv; cases hlv; obtain rfl := (beq_iff_eq.mp heq).symm
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨cn, hcnMem, hcnPred, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with _ hCOutEq; subst hCOutEq; exact hMatch cn hcnMem hcnPred
    · exact absurd hOld (hNotInRel cVid)
  | false =>
    rw [heq] at hlv
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨_, _, _, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with hAOutEq _; subst hAOutEq; rw [beq_self_eq_true] at heq; cases heq
    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv

private theorem relMatchesCore_step_1in {tIn : Tensor UInt16 dIn} {tOut : Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn) (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        (tIn = tensorValToTensorLogical dIn txVal hxSh →
         ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut tyVal hySh ch r col)) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  refine relMatchesCore_step hRel hNotInRel hIds fun cn hcnMem hcnPred => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch cn hcnPred (hSat cn hcnMem)
  exact ⟨tyVal, hySh, hTyEnv, hPix (relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv)⟩

private theorem relMatchesCore_step_unary
    {f : (d : TensorDims) → Tensor UInt16 d → d = dIn → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hEv : (match lookupDagVal vEnv aIn with
            | some ⟨d, t⟩ => if h : d = dIn then some ((aOut, ⟨dOut, f d t h⟩) :: vEnv) else none
            | none => none) = some vEnv')
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn) (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        ∀ ch r col, f dIn (tensorValToTensorLogical dIn txVal hxSh) rfl ch r col =
          tensorValToTensorLogical dOut tyVal hySh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  cases hluV : lookupDagVal vEnv aIn with | none => rw [hluV] at hEv; cases hEv | some dv =>
  rcases dv with ⟨d, t⟩; rw [hluV] at hEv
  obtain ⟨rfl, hEv⟩ := option_dite_some hEv; cases hEv
  refine relMatchesCore_step_1in hSat hRel hNotInRel hIds hluV fun cn hcnPred hCnSat => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch cn hcnPred hCnSat
  exact ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, fun htEq ch r col => htEq ▸ hPix ch r col⟩

private theorem relMatchesCore_step_unary_cond {P : Prop} [Decidable P]
    {f : (d : TensorDims) → Tensor UInt16 d → d = dIn ∧ P → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hEv : (match lookupDagVal vEnv aIn with
            | some ⟨d, t⟩ => if h : d = dIn ∧ P then some ((aOut, ⟨dOut, f d t h⟩) :: vEnv) else none
            | none => none) = some vEnv')
    (hMatch : ∀ (hP : P) cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn) (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        ∀ ch r col, f dIn (tensorValToTensorLogical dIn txVal hxSh) ⟨rfl, hP⟩ ch r col =
          tensorValToTensorLogical dOut tyVal hySh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  cases hluV : lookupDagVal vEnv aIn with | none => rw [hluV] at hEv; cases hEv | some dv =>
  rcases dv with ⟨d, t⟩; rw [hluV] at hEv
  obtain ⟨⟨rfl, hP⟩, hEv⟩ := option_dite_some hEv; cases hEv
  refine relMatchesCore_step_1in hSat hRel hNotInRel hIds hluV fun cn hcnPred hCnSat => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch hP cn hcnPred hCnSat
  exact ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, fun htEq ch r col => htEq ▸ hPix ch r col⟩

private theorem relMatchesCore_step_binary {tx : Tensor UInt16 dX} {tz : Tensor UInt16 dZ} {tOut : Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hluX : lookupDagVal vEnv aX = some ⟨dX, tx⟩) (hluZ : lookupDagVal vEnv aZ = some ⟨dZ, tz⟩)
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cX cZ : ValueId) (txVal tzVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dX) (hzSh : logicalToDims? tzVal.shape = some dZ)
        (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
        cEnvFinal cX = some txVal ∧ cEnvFinal cZ = some tzVal ∧ cEnvFinal cn.outId = some tyVal ∧
        (tx = tensorValToTensorLogical dX txVal hxSh → tz = tensorValToTensorLogical dZ tzVal hzSh →
         ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut tyVal hySh ch r col)) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  refine relMatchesCore_step hRel hNotInRel hIds fun cn hcnMem hcnPred => ?_
  obtain ⟨cX, cZ, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hXRel, hZRel, hTxEnv, hTzEnv, hTyEnv, hPix⟩ :=
    hMatch cn hcnPred (hSat cn hcnMem)
  exact ⟨tyVal, hySh, hTyEnv, hPix
    (relMatchesCore_lookup_funext hRel (hxSh := hxSh) hXRel hluX hTxEnv)
    (relMatchesCore_lookup_funext hRel (hxSh := hzSh) hZRel hluZ hTzEnv)⟩

private theorem relMatchesCore_step_opt {opt : Option (List ((d : TensorDims) × Tensor UInt16 d))}
    {f : List ((d : TensorDims) × Tensor UInt16 d) → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hIds : cOutIds = (cnodes.filter pred).map DagAneNode.outId)
    (hEv : (match opt with | some x => some ((aOut, ⟨dOut, f x⟩) :: vEnv) | none => none) = some vEnv')
    (hMatch : ∀ x, opt = some x → ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some dOut),
        cEnvFinal cn.outId = some cVal ∧ ∀ ch r col, f x ch r col = tensorValToTensorLogical dOut cVal hsh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  cases hOpt : opt with | none => rw [hOpt] at hEv; cases hEv | some x =>
  rw [hOpt] at hEv; cases hEv
  exact relMatchesCore_step hRel hNotInRel hIds fun cn hcnMem hcnPred => hMatch x hOpt cn hcnPred (hSat cn hcnMem)

end StepHelpers

private theorem evalConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) :
    ∀ {hOut wOut : Nat} {aInIds cInIds : List ValueId} {inDims : List TensorDims}
      {tsA tsC : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel aInIds cInIds = true → lookupDagConcatInputs vEnv hOut wOut aInIds inDims = some tsA →
      CoreConcatInputs cEnvFinal cInIds inDims tsC →
      ∀ ch (r : Fin hOut) (col : Fin wOut), evalConcatPixel hOut wOut tsA ch r col = evalConcatPixel hOut wOut tsC ch r col := by
  intro hOut wOut aInIds; induction aInIds with
  | nil =>
    intro cInIds inDims _ tsC hAllR hLuA hCci _ _ _
    cases cInIds with | cons _ _ => cases hAllR | nil => cases inDims with | cons _ _ => cases hLuA | nil =>
    cases hLuA; cases tsC with | cons _ _ => exact False.elim hCci | nil => rfl
  | cons a _ ih =>
    intro cInIds inDims _ tsC hAllR hLuA hCci ch r col
    cases cInIds with | nil => cases hAllR | cons _ _ => cases inDims with | nil => cases hLuA | cons _ _ =>
    simp only [allRelated, Bool.and_eq_true] at hAllR; dsimp only [lookupDagConcatInputs] at hLuA
    cases hLu0 : lookupDagVal vEnv a with | none => rw [hLu0] at hLuA; cases hLuA | some dv0 =>
    cases hLuRest : lookupDagConcatInputs vEnv hOut wOut _ _ with | none => rw [hLu0, hLuRest] at hLuA; cases hLuA | some _ =>
    rcases dv0 with ⟨_, _⟩; rw [hLu0, hLuRest] at hLuA; obtain ⟨⟨rfl, _, _⟩, hLuA⟩ := option_dite_some hLuA; cases hLuA
    cases tsC with | nil => exact False.elim hCci | cons elemC tsCRest =>
    rcases elemC with ⟨dC0, _⟩
    rcases hCci with ⟨rfl, ⟨_, hsh0, hcEnv0, htC0Eq⟩, hCciRest⟩
    have htA0Eq := relMatchesCore_lookup_eq hRel (hxSh := hsh0) hAllR.1 hLu0 hcEnv0; dsimp only [evalConcatPixel]
    by_cases hc : ch < dC0.c ∧ dC0.h = hOut ∧ dC0.w = wOut
    · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc), htA0Eq _ _ _, htC0Eq _ _ _]
    · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]; exact ih hAllR.2 hLuRest hCciRest (ch - dC0.c) r col

private theorem evalHwConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (aAxis : Nat) (aOutDims : TensorDims) :
    ∀ {isA isC : List ValueId} {ds : List TensorDims} {ts1 ts2 : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel isA isC = true → lookupDagHwConcatInputs vEnv aAxis aOutDims isA ds = some ts1 →
      CoreConcatInputs cEnvFinal isC ds ts2 →
      ∀ (ch : Fin aOutDims.c) (r : Fin aOutDims.h) (col : Fin aOutDims.w) (coord : Nat),
        evalHwConcatPixel aAxis aOutDims ts1 ch r col coord = evalHwConcatPixel aAxis aOutDims ts2 ch r col coord := by
  intro isA; induction isA with
  | nil =>
    intro isC ds _ ts2 hAllR hLu1 hCci _ _ _ _
    cases isC with | cons _ _ => cases hAllR | nil => cases ds with | cons _ _ => cases hLu1 | nil =>
    cases hLu1; cases ts2 with | cons _ _ => exact False.elim hCci | nil => rfl
  | cons a _ ih =>
    intro isC ds _ ts2 hAllR hLu1 hCci ch r col coord
    cases isC with | nil => cases hAllR | cons _ _ => cases ds with | nil => cases hLu1 | cons _ _ =>
    simp only [allRelated, Bool.and_eq_true] at hAllR; dsimp only [lookupDagHwConcatInputs] at hLu1
    cases hLu0 : lookupDagVal vEnv a with | none => rw [hLu0] at hLu1; cases hLu1 | some dv0 =>
    cases hLuR : lookupDagHwConcatInputs vEnv aAxis aOutDims _ _ with | none => rw [hLu0, hLuR] at hLu1; cases hLu1 | some _ =>
    rcases dv0 with ⟨_, _⟩; rw [hLu0, hLuR] at hLu1; obtain ⟨⟨rfl, _, _⟩, hEq⟩ := option_dite_some hLu1; cases hEq
    cases ts2 with | nil => exact False.elim hCci | cons elem2 ts2R =>
    rcases elem2 with ⟨dC0, _⟩
    rcases hCci with ⟨rfl, ⟨_, hsh0, hcEnv0, htC0Eq⟩, hCciR⟩
    have htA0Eq := relMatchesCore_lookup_eq hRel (hxSh := hsh0) hAllR.1 hLu0 hcEnv0; dsimp only [evalHwConcatPixel]
    by_cases hAx : aAxis = 2
    · rw [ite_eq_left_of_eq_true (h := eq_true hAx), ite_eq_left_of_eq_true (h := eq_true hAx)]
      by_cases hc : coord < dC0.h ∧ dC0.c = aOutDims.c ∧ dC0.w = aOutDims.w
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc), htA0Eq _ _ _, htC0Eq _ _ _]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]; exact ih hAllR.2 hLuR hCciR ch r col (coord - dC0.h)
    · rw [ite_eq_right_of_eq_false (h := eq_false hAx), ite_eq_right_of_eq_false (h := eq_false hAx)]
      by_cases hc : coord < dC0.w ∧ dC0.c = aOutDims.c ∧ dC0.h = aOutDims.h
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc), htA0Eq _ _ _, htC0Eq _ _ _]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]; exact ih hAllR.2 hLuR hCciR ch r col (coord - dC0.w)

-- ============================================================================
-- 4c. Private `matchesCore*_spec` Inversion Lemmas (Zero `_sparseCasesOn`)
-- ============================================================================

private theorem matchesCoreUnary_spec {rel aIn aDims aOp cn} (h : matchesCoreUnary rel aIn aDims aOp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .unary cIn cn.outId aDims aOp := by
  cases cn with
  | unary cIn _ cDims cOp =>
    change (isRelated rel aIn cIn && cDims == aDims && cOp == aOp) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hIn, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreBinary_spec {rel aX aZ aXDims aZDims aOutDims aOp cn}
    (h : matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp cn = true) :
    ∃ cX cZ, isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
      cn = .binary cX cZ cn.outId aXDims aZDims aOutDims aOp false := by
  cases cn with
  | binary cX cZ _ cXDims cZDims cOutDims cOp cRev =>
    change (!cRev && isRelated rel aX cX && isRelated rel aZ cZ && cXDims == aXDims && cZDims == aZDims && cOutDims == aOutDims && cOp == aOp) = true at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨rfl, hX⟩, hZ⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cX, cZ, hX, hZ, rfl⟩
  | _ => cases h

private theorem matchesCoreNeConv_spec {rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aW aBias? aAct aHx aVy aEp cn}
    (h : matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aW aBias? aAct aHx aVy aEp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConv cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aW aBias? aAct aHx aVy aEp := by
  cases cn with
  | neConv cIn _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cW cBias? cAct cHx cVy cEp =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx && cPt == aPt && cPl == aPl && cIsDw == aIsDw && cW == aW && cBias? == aBias? && cAct == aAct && cHx == aHx && cVy == aVy && cEp == aEp) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreNeConvQuant_spec {rel aIn aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct cn}
    (h : matchesCoreNeConvQuant rel aIn aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .neConvQuant cIn cn.outId aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct := by
  cases cn with
  | neConvQuant cIn _ cInDims cOutDims cKh cKw cPt cPl cQW cBias? cAct =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cKh == aKh && cKw == aKw && cPt == aPt && cPl == aPl && cQW == aQW && cBias? == aBias? && cAct == aAct) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCorePePool_spec {rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn}
    (h : matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .pePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | pePool cIn _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx && cPt == aPt && cPl == aPl && cKind == aKind) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreNePool_spec {rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn}
    (h : matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .nePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | nePool cIn _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx && cPt == aPt && cPl == aPl && cKind == aKind) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreCSlice_spec {rel aIn aInDims aOutDims aCStart cn}
    (h : matchesCoreCSlice rel aIn aInDims aOutDims aCStart cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .cSlice cIn cn.outId aInDims aOutDims aCStart := by
  cases cn with
  | cSlice cIn _ cInDims cOutDims cCStart =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cCStart == aCStart) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreCConcat_spec {rel aInIds aInDims aOutDims cn}
    (h : matchesCoreCConcat rel aInIds aInDims aOutDims cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧ cn = .cConcat cInIds cn.outId aInDims aOutDims := by
  cases cn with
  | cConcat cInIds _ cInDims cOutDims =>
    change (allRelated rel aInIds cInIds && cInDims == aInDims && cOutDims == aOutDims) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hAllR, rfl⟩, rfl⟩; exact ⟨cInIds, hAllR, rfl⟩
  | _ => cases h

private theorem matchesCorePeReduce_spec {rel aIn aInDims aOutDims aRc aRh aKind cn}
    (h : matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .peReduce cIn cn.outId aInDims aOutDims aRc aRh aKind := by
  cases cn with
  | peReduce cIn _ cInDims cOutDims cRc cRh cKind =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cRc == aRc && cRh == aRh && cKind == aKind) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreNeChannelReduce_spec {rel aIn aInDims aOutDims aKind cn}
    (h : matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .neChannelReduce cIn cn.outId aInDims aOutDims aKind := by
  cases cn with
  | neChannelReduce cIn _ cInDims cOutDims cKind =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cKind == aKind) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreConstAnchor_spec {rel aIn aInDims cn} (h : matchesCoreConstAnchor rel aIn aInDims cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .constAnchor cIn cn.outId aInDims := by
  cases cn with
  | constAnchor cIn _ cInDims =>
    change (isRelated rel aIn cIn && cInDims == aInDims) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hIn, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreSlice4D_spec {rel aIn aInDims aOutDims aC0 aH0 aW0 aCStep aHStep cn}
    (h : matchesCoreSlice4D rel aIn aInDims aOutDims aC0 aH0 aW0 aCStep aHStep cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .slice4D cIn cn.outId aInDims aOutDims aC0 aH0 aW0 aCStep aHStep := by
  cases cn with
  | slice4D cIn _ cInDims cOutDims cC0 cH0 cW0 cCStep cHStep =>
    change (isRelated rel aIn cIn && cInDims == aInDims && cOutDims == aOutDims && cC0 == aC0 && cH0 == aH0 && cW0 == aW0 && cCStep == aCStep && cHStep == aHStep) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn, hIn, rfl⟩
  | _ => cases h

private theorem matchesCoreHwConcat_spec {rel aInIds aInDims aOutDims aAxis cn}
    (h : matchesCoreHwConcat rel aInIds aInDims aOutDims aAxis cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧ cn = .hwConcat cInIds cn.outId aInDims aOutDims aAxis := by
  cases cn with
  | hwConcat cInIds _ cInDims cOutDims cAxis =>
    change (allRelated rel aInIds cInIds && cInDims == aInDims && cOutDims == aOutDims && cAxis == aAxis) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨hAllRel, rfl⟩, rfl⟩, rfl⟩; exact ⟨cInIds, hAllRel, rfl⟩
  | _ => cases h

-- ============================================================================
-- 4d. Step-by-Step Relational Soundness (`validateDagNodes_sound`)
-- ============================================================================

private theorem validateDagNode_step
    {cnodes : List DagAneNode} {an : DagAneNode} {sEnv : List (ValueId × TensorDims)} {rel : List (ValueId × ValueId)}
    {vEnv vEnv' : DagEnv} {cEnvFinal : Env UInt16} {cOutIds : List ValueId}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) (hndV : DagAneNode.Valid sEnv an)
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel)
    (hFind : findMatchingCoreNodes cnodes an rel = .ok cOutIds) (hEv1 : evalDagNode vEnv an = some vEnv') :
    RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
  cases an with
  | unary _ _ _ _ =>
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreUnary_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | binary aX aZ _ _ _ _ _ rev =>
    dsimp only [findMatchingCoreNodes] at hFind; cases rev with | true => cases hFind | false =>
    have hIds := findIds_eq hFind; clear hFind; dsimp only [evalDagNode] at hEv1
    cases hluVX : lookupDagVal vEnv aX with | none => rw [hluVX] at hEv1; cases hEv1 | some dvx =>
    cases hluVZ : lookupDagVal vEnv aZ with | none => rw [hluVX, hluVZ] at hEv1; cases hEv1 | some dvz =>
    rcases dvx with ⟨_, _⟩; rcases dvz with ⟨_, _⟩; rw [hluVX, hluVZ] at hEv1
    obtain ⟨⟨rfl, rfl, _⟩, hEv1⟩ := option_dite_some hEv1; obtain ⟨_, hEv1⟩ := option_dite_some hEv1; cases hEv1
    exact relMatchesCore_step_binary hSat hRel hNotInRel hIds hluVX hluVZ fun _ hp hs => by
      obtain ⟨cX, cZ, hX, hZ, hEq⟩ := matchesCoreBinary_spec hp; rcases hEq ▸ hs with ⟨_, tx, tz, ty, hx, hz, hy, _, _, h1, h2, h3, hc⟩
      exact ⟨cX, cZ, tx, tz, ty, hx, hz, hy, hX, hZ, h1, h2, h3, fun htx htz ch r col => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [htx, htz, hc ch r col]⟩
  | neConv aIn _ _ aOutDims _ _ _ _ _ _ _ _ aBias? aAct aHx aVy _ =>
    have hIds := findIds_eq hFind; clear hFind; dsimp only [evalDagNode] at hEv1
    cases hluV : lookupDagVal vEnv aIn with | none => rw [hluV] at hEv1; cases hEv1 | some dv =>
    cases hEff : effectiveConvBias? (aOutDims.c * (aHx * aVy)) aBias? aAct with | none => rw [hluV, hEff] at hEv1; cases hEv1 | some _ =>
    rcases dv with ⟨_, _⟩; rw [hluV, hEff] at hEv1; obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
    exact relMatchesCore_step_1in hSat hRel hNotInRel hIds hluV fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreNeConv_spec hp
      rcases hEq ▸ hs with ⟨_, hEff', tx, ty, hx, hy, h1, h2, hc⟩
      have hEffEq := some_eq_of_eq_some hEff' hEff; subst hEffEq
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun htEq ch r col => by rw [htEq, hc ch r col]; rfl⟩
  | neConvQuant aIn _ _ aOutDims aKh aKw aPt aPl aQW aBias? aAct =>
    have hIds := findIds_eq hFind; clear hFind; dsimp only [evalDagNode] at hEv1
    cases hluV : lookupDagVal vEnv aIn with | none => rw [hluV] at hEv1; cases hEv1 | some dv =>
    rcases dv with ⟨dIn, tIn⟩; rw [hluV] at hEv1; obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1
    cases hEvalA : evalNeConvQuantTensor dIn aOutDims aKh aKw aPt aPl aQW aBias? aAct tIn with | none => rw [hEvalA] at hEv1; cases hEv1 | some _ =>
    rw [hEvalA] at hEv1; cases hEv1
    exact relMatchesCore_step_1in hSat hRel hNotInRel hIds hluV fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreNeConvQuant_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hce⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun htEq _ _ _ => by rw [htEq, hce] at hEvalA; cases hEvalA; rfl⟩
  | pePool _ _ _ _ _ _ _ _ _ _ _ =>
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCorePePool_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | nePool _ _ _ _ _ _ _ _ _ _ _ =>
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreNePool_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | cSlice _ _ _ _ _ =>
    exact relMatchesCore_step_unary_cond hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreCSlice_spec hp; rcases hEq ▸ hs with ⟨_, _, _, tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | cConcat _ _ _ _ =>
    exact relMatchesCore_step_opt hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hluC _ hp hs => by
      obtain ⟨cInIds, hAllR, hEq⟩ := matchesCoreCConcat_spec hp; rcases hEq ▸ hs with ⟨ty, hy, tsC, hTy, hCci, hc⟩
      exact ⟨ty, hy, hTy, fun ch r col => by rw [hc ch r col]; exact evalConcatPixel_of_allRelated hRel hAllR hluC hCci ch.val r col⟩
  | peReduce _ _ _ _ _ _ _ =>
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCorePeReduce_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | neChannelReduce _ _ _ _ _ =>
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreNeChannelReduce_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | reshape _ _ _ _ _ =>
    exact relMatchesCore_step_unary_cond hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreReshape_spec hp; rcases hEq ▸ hs with ⟨_, _, tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | transpose _ _ aInDims aOutDims aPerm =>
    have hAOutC : aOutDims.c = dimAt aInDims aPerm[1]! := hndV.2.2.2.2.2.2.2.2.2.2.2.1
    have hAOutH : aOutDims.h = dimAt aInDims aPerm[2]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAOutW : aOutDims.w = dimAt aInDims aPerm[3]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact relMatchesCore_step_unary hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hp hs => by
      obtain ⟨cIn, _, hIn, hPermEqv, hEq⟩ := matchesCoreTranspose_spec hp; rcases hEq ▸ hs with ⟨tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => by
        have ⟨hC1, hC2, hC3⟩ := permsEquivOnDims_transposeReadCoord hPermEqv hAOutC hAOutH hAOutW ch r col
        rw [hc ch r col]; dsimp only; simp only [hC1, hC2, hC3]⟩
  | matmulTr _ _ _ _ _ =>
    exact relMatchesCore_step_unary_cond hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreMatmulTr_spec hp; rcases hEq ▸ hs with ⟨_, tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | neMatmul aA aB _ _ _ _ _ _ _ _ =>
    have hIds := findIds_eq hFind; clear hFind; dsimp only [evalDagNode] at hEv1
    cases hluA : lookupDagVal vEnv aA with | none => rw [hluA] at hEv1; cases hEv1 | some dva =>
    cases hluB : lookupDagVal vEnv aB with | none => rw [hluA, hluB] at hEv1; cases hEv1 | some dvb =>
    rcases dva with ⟨_, _⟩; rcases dvb with ⟨_, _⟩; rw [hluA, hluB] at hEv1
    obtain ⟨⟨rfl, rfl, _, _, _⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
    exact relMatchesCore_step_binary hSat hRel hNotInRel hIds hluA hluB fun _ hp hs => by
      obtain ⟨cA, cB, hARel, hBRel, hEq⟩ := matchesCoreNeMatmul_spec hp; rcases hEq ▸ hs with ⟨_, ta, tb, ty, ha, hb, hy, h1, h2, h3, hc⟩
      exact ⟨cA, cB, ta, tb, ty, ha, hb, hy, hARel, hBRel, h1, h2, h3, fun hta htb ch r col => by rw [hta, htb, hc ch r col]⟩
  | matmulJoin aInIds _ aHeads aTotalM aN aSliceMs =>
    have hIds := findIds_eq hFind; clear hFind; dsimp only [evalDagNode] at hEv1
    cases hluJ : lookupDagMatmulJoinInputs vEnv aHeads aN aInIds aSliceMs with | none => rw [hluJ] at hEv1; cases hEv1 | some _ =>
    rw [hluJ] at hEv1; obtain ⟨_, hEv1⟩ := option_dite_some hEv1; cases hEv1
    exact relMatchesCore_step hRel hNotInRel hIds fun cn hcnMem hp => by
      obtain ⟨cInIds, hAllRel, hEq⟩ := matchesCoreMatmulJoin_spec hp; rcases hEq ▸ hSat cn hcnMem with ⟨_, ty, hy, tsC, hTy, hJoinC, hc⟩
      exact ⟨ty, hy, hTy, fun ch r col => by rw [hc ch r col]; exact evalMatmulJoinPixel_of_allRelated hRel hAllRel hluJ hJoinC (ch.val / aTotalM) (ch.val % aTotalM) col⟩
  | constAnchor _ _ _ =>
    exact relMatchesCore_step_unary_cond hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreConstAnchor_spec hp; rcases hEq ▸ hs with ⟨_, _, _, tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | slice4D _ _ _ _ _ _ _ _ _ =>
    exact relMatchesCore_step_unary_cond hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ _ hp hs => by
      obtain ⟨cIn, hIn, hEq⟩ := matchesCoreSlice4D_spec hp; rcases hEq ▸ hs with ⟨_, _, _, tx, ty, hx, hy, h1, h2, hc⟩
      exact ⟨cIn, tx, ty, hx, hy, hIn, h1, h2, fun ch r col => (hc ch r col).symm⟩
  | hwConcat _ _ _ _ _ =>
    exact relMatchesCore_step_opt hSat hRel hNotInRel (findIds_eq hFind) hEv1 fun _ hluC _ hp hs => by
      obtain ⟨cInIds, hAllRel, hEq⟩ := matchesCoreHwConcat_spec hp; rcases hEq ▸ hs with ⟨ty, hy, tsC, hTy, hCci, hc⟩
      exact ⟨ty, hy, hTy, fun ch r col => by rw [hc ch r col]; exact evalHwConcatPixel_of_allRelated hRel _ _ hAllRel hluC hCci ch r col _⟩

private theorem validateDagNodes_sound_fuel :
    ∀ (fuel : Nat) {cnodes : List DagAneNode} {anodes : List DagAneNode}
      {sEnv sEnvOut : List (ValueId × TensorDims)}
      {rel relFinal : List (ValueId × ValueId)} {vEnv vEnvFinal : DagEnv} {cEnvFinal : Env UInt16},
      anodes.length ≤ fuel →
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      DagNodesValid sEnv anodes sEnvOut →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      validateDagNodes cnodes rel anodes = .ok relFinal →
      evalDagNodes vEnv anodes = some vEnvFinal →
      RelMatchesCore relFinal vEnvFinal cEnvFinal := by
  intro fuel; induction fuel with
  | zero =>
    intro _ anodes _ _ _ _ _ _ _ hLen _ _ _ hRel hVal hEv
    cases anodes with
    | nil => unfold validateDagNodes at hVal; cases hVal; cases hEv; exact hRel
    | cons _ _ => exact absurd hLen (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro cnodes anodes sEnv sEnvOut rel relFinal vEnv vEnvFinal cEnvFinal hLen hSat hV hDom hRel hVal hEv
    cases anodes with
    | nil => unfold validateDagNodes at hVal; cases hVal; cases hEv; exact hRel
    | cons an rest =>
      unfold validateDagNodes at hVal
      cases hFind : findMatchingCoreNodes cnodes an rel with
      | ok cOutIds =>
        rw [hFind] at hVal; dsimp only at hVal
        rcases hV with ⟨hndV, hrestV⟩
        dsimp only [evalDagNodes] at hEv
        cases hEv1 : evalDagNode vEnv an with | none => rw [hEv1] at hEv; cases hEv | some _ =>
        rw [hEv1] at hEv
        have hFreshOut : lookupShape sEnv an.outId = none := by cases an <;> first | exact hndV.2.2.2.1 | exact hndV.2.2.2.2.2.2.2.1
        have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := fun cVid hm => by have hs := hDom (an.outId, cVid) hm; rw [hFreshOut] at hs; cases hs
        have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv) ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := fun p hp => by
          rcases List.mem_append.mp hp with hpNew | hpOld
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpNew; dsimp only [lookupShape]; rw [beq_self_eq_true]; rfl
          · have hne : an.outId ≠ p.1 := fun h => by have hs := hDom p hpOld; rw [← h, hFreshOut] at hs; cases hs
            dsimp only [lookupShape]; rw [beq_false_of_ne hne]; exact hDom p hpOld
        have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' (validateDagNode_step hSat hndV hRel hNotInRel hFind hEv1)
        exact ih (Nat.le_of_succ_le_succ hLen) hSat hrestV hDom'' hRel'' hVal hEv
      | error err =>
        rw [hFind] at hVal; dsimp only at hVal
        cases hSplit : splitSokNeConvGroup an rest with
        | none => rw [hSplit] at hVal; cases hVal
        | some grp =>
          rcases grp with ⟨aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem⟩
          rw [hSplit] at hVal; dsimp only at hVal
          have hRemLt : rem.length < (an :: rest).length := splitSokNeConvGroup_lt hSplit
          let pred := matchesCoreSokNeConv rel aIn aInDims fullOutDims kh kw sy sx pt pl act hx vy edgePad slices
          let cOutIds := (cnodes.filter pred).map DagAneNode.outId
          by_cases hEmp : cOutIds.isEmpty = true
          · simp only [pred, cOutIds, hEmp, ↓reduceIte] at hVal; cases hVal
          · simp only [pred, cOutIds, hEmp, Bool.false_eq_true, ↓reduceIte] at hVal
            obtain ⟨sEnvAfter, vEnvAfter, outT, hRemV, hEvRem, _, hJoinSAfter, hJoinVAfter, hPresAll, hMatchCore⟩ :=
              validateDagNodes_sokGroup_step hSplit hV hEv
            have hDom' : RelDomainIn sEnvAfter ((cOutIds.map fun cOut => (joinOutId, cOut)) ++ rel) := fun p hp => by
              rcases List.mem_append.mp hp with hpNew | hpOld
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpNew; rw [hJoinSAfter]; rfl
              · exact (hPresAll p.1 (hDom p hpOld)).1
            have hRel' : RelMatchesCore ((cOutIds.map fun cOut => (joinOutId, cOut)) ++ rel) vEnvAfter cEnvFinal := by
              intro aVid cVid hIsRel d t hlv
              rw [isRelated_iff] at hIsRel
              rcases List.mem_append.mp hIsRel with hNew | hOld
              · obtain ⟨cn, hcnMem, hcnPred, hPair⟩ := mem_map_map_filter_iff.mp hNew
                injection hPair with hAOutEq hCOutEq; subst hAOutEq; subst hCOutEq
                rw [hJoinVAfter] at hlv; cases hlv
                exact hMatchCore cn hcnPred (hSat cn hcnMem) hRel
              · have hOldPres := (hPresAll aVid (hDom (aVid, cVid) hOld)).2
                rw [hOldPres] at hlv
                exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
            have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' hRel'
            exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hRemLt hLen)) hSat hRemV hDom'' hRel'' hVal hEvRem

theorem validateDagNodes_sound :
    ∀ {cnodes : List DagAneNode} {anodes : List DagAneNode}
      {sEnv sEnvOut : List (ValueId × TensorDims)}
      {rel relFinal : List (ValueId × ValueId)} {vEnv vEnvFinal : DagEnv} {cEnvFinal : Env UInt16},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      DagNodesValid sEnv anodes sEnvOut →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      validateDagNodes cnodes rel anodes = .ok relFinal →
      evalDagNodes vEnv anodes = some vEnvFinal →
      RelMatchesCore relFinal vEnvFinal cEnvFinal :=
  fun hSat hV hDom hRel hVal hEv =>
    validateDagNodes_sound_fuel _ (Nat.le_refl _) hSat hV hDom hRel hVal hEv

end Vane.Proofs
