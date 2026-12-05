module

public import Vane.Proofs.V2.CoreToHwx.Common
import all Vane.Pe
import Vane.Proofs.V2.BackendDag.Conv
import Vane.Proofs.V2.BackendDag.Pool
import Vane.Proofs.V2.BackendNeAct

public section

/-!
# CoreIR ↔ `DagAneNode` Translation Validation Soundness (`validateDagNodes_sound`)

Proves matcher specs (`matchesCore*_spec`), identity-slice closure (`closeIdentitySlices_sound`),
and step-by-step relational soundness (`validateDagNodes_sound`) between CoreIR and `DagAneNode`s.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 4. Option A Validator Soundness (`validateCoreToAne_sound`)
-- ============================================================================

theorem isRelated_iff {rel : List (ValueId × ValueId)} {a c : ValueId} :
    isRelated rel a c = true ↔ (a, c) ∈ rel := by
  unfold isRelated
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a', c'⟩, hmem, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(a, c), hmem, by simp⟩

@[expose] def RelMatchesCore (rel : List (ValueId × ValueId)) (vEnv : DagEnv) (cEnvFinal : Env UInt16) :
    Prop :=
  ∀ aVid cVid, isRelated rel aVid cVid = true →
    ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
      ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, d.c, d.h, d.w]),
        cEnvFinal cVid = some cVal ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          t ch r col = tensorValToTensor d cVal hsh ch r col

@[expose] def RelDomainIn (sEnv : List (ValueId × TensorDims)) (rel : List (ValueId × ValueId)) :
    Prop :=
  ∀ p ∈ rel, (lookupShape sEnv p.1).isSome = true

theorem matchInputs_props :
    ∀ {aInps cInps : List DagAneInput} {m0 : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok m0 →
      aInps.length = cInps.length ∧
      (∀ (i : Nat) (hi : i < aInps.length) (hc : i < cInps.length),
        aInps[i].dims = cInps[i].dims) ∧
      m0 = (aInps.zip cInps).map (fun p => (p.1.id, p.2.id))
  | [], [], m0, h => by
    cases h
    exact ⟨rfl, (fun _ hi _ => by cases hi), rfl⟩
  | [], _ :: _, _, h => by simp [matchInputs] at h
  | _ :: _, [], _, h => by simp [matchInputs] at h
  | a :: as, c :: cs, m0, h => by
    unfold matchInputs at h
    split at h
    · cases h
    · rename_i hdim
      have hdimEq : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hdim
      obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok_c2a h
      cases hOk
      have ⟨hlen, hdims, hzip⟩ := matchInputs_props hmRest
      refine ⟨by simp [hlen], ?_, by simp [hzip]⟩
      intro i hi hc
      cases i with
      | zero => exact hdimEq
      | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

private theorem peBinOp_eq_of_beq {a b : PeBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem neActOpDesc_eq_of_beq {a b : NeActOpDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | generalLut t1 p1 s1 =>
    cases b with
    | generalLut t2 p2 s2 =>
      change (t1 == t2 && (p1 == p2 && s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    | _ => cases h
  | _ =>
    cases b <;>
      simp only [BEq.beq, instBEqNeActOpDesc.beq] at h <;>
      first
      | rfl
      | cases h
      | (split at h
         · rename_i hct
           first
           | (cases hct; done)
           | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              first | (rcases h with ⟨rfl, rfl⟩; rfl) | (subst h; rfl))
         · cases h)

private theorem dagNodeOp_eq_of_beq {a b : DagNodeOp} (h : (a == b) = true) : a = b := by
  cases a with
  | peAbs => cases b <;> first | rfl | cases h
  | peSquare => cases b <;> first | rfl | cases h
  | peChain i1 b1 s1 =>
    cases b with
    | peChain i2 b2 s2 =>
      simp only [BEq.beq, instBEqDagNodeOp.beq, Bool.and_eq_true] at h
      have hi : i1 = i2 := beq_iff_eq.mp (show (i1 == i2) = true from h.1)
      have hb : b1 = b2 := beq_iff_eq.mp (show (b1 == b2) = true from h.2.1)
      have hs : s1 = s2 := beq_iff_eq.mp (show (s1 == s2) = true from h.2.2)
      subst hi; subst hb; subst hs; rfl
    | _ => cases h
  | neAct op1 =>
    cases b with
    | neAct op2 =>
      exact congrArg DagNodeOp.neAct (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

theorem surfaceOf_tensorValToTensor_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : t.shape = [1, d1.c, d1.h, d1.w])
    (h2 : t.shape = [1, d2.c, d2.h, d2.w]) :
    surfaceOf d1 (tensorValToTensor d1 t h1) = surfaceOf d2 (tensorValToTensor d2 t h2) := by
  subst hd; rfl

private theorem convActDesc_eq_of_beq {a b : ConvActDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> first | rfl | cases h
  | relu => cases b <;> first | rfl | cases h
  | lut op1 =>
    cases b with
    | lut op2 => exact congrArg ConvActDesc.lut (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem pePoolKind_eq_of_beq_c2a {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 =>
    cases b with
    | avg e2 => simp only [BEq.beq, instBEqPePoolKind.beq] at h; rw [beq_iff_eq.mp (show (e1 == e2) = true from h)]
    | _ => cases h

private theorem nePoolKind_eq_of_beq_c2a {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 =>
    cases b with
    | avg s2 => simp only [BEq.beq, instBEqNePoolKind.beq] at h; rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem peReduceKind_eq_of_beq_c2a {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 p1 po1 sc1 ep1 =>
  cases b with | mk r2 p2 po2 sc2 ep2 =>
  change instBEqPeReduceKind.beq ⟨r1, p1, po1, sc1, ep1⟩ ⟨r2, p2, po2, sc2, ep2⟩ = true at h
  unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem neChannelReduceKind_eq_of_beq_c2a {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | min => cases b <;> first | rfl | cases h
  | sum s1 =>
    cases b with
    | sum s2 => simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h; rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem list_tensorDims_eq_of_beq : ∀ {a b : List TensorDims}, (a == b) = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h1 : (x == y) = true ∧ (xs == ys) = true := by
      simpa [BEq.beq, List.beq, Bool.and_eq_true] using h
    rw [tensorDims_eq_of_beq h1.1, list_tensorDims_eq_of_beq h1.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem matchesCoreUnary_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aDims : TensorDims} {aOp : DagNodeOp} {cn : DagAneNode}
    (h : matchesCoreUnary rel aIn aDims aOp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .unary cIn cn.outId aDims aOp := by
  cases cn with
  | unary cIn' cOut cDims cOp =>
    simp only [matchesCoreUnary, Bool.and_eq_true] at h
    have h2 : cDims = aDims := tensorDims_eq_of_beq h.1.2
    have h3 : cOp = aOp := dagNodeOp_eq_of_beq h.2
    subst h2; subst h3
    exact ⟨cIn', h.1.1, rfl⟩
  | _ => simp [matchesCoreUnary] at h

private theorem matchesCoreBinary_spec {rel : List (ValueId × ValueId)} {aX aZ : ValueId}
    {aXDims aZDims aOutDims : TensorDims} {aOp : PeBinOp} {cn : DagAneNode}
    (h : matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp cn = true) :
    ∃ cX cZ, isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
      cn = .binary cX cZ cn.outId aXDims aZDims aOutDims aOp false := by
  cases cn with
  | binary cX' cZ' cOut cXDims cZDims cOutDims cOp cRev =>
    simp only [matchesCoreBinary, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hrev, hx⟩, hz⟩, hxd⟩, hzd⟩, hod⟩, hop⟩
    have h3 : cXDims = aXDims := tensorDims_eq_of_beq hxd
    have h4 : cZDims = aZDims := tensorDims_eq_of_beq hzd
    have h5 : cOutDims = aOutDims := tensorDims_eq_of_beq hod
    have h6 : cOp = aOp := peBinOp_eq_of_beq hop
    subst hrev; subst h3; subst h4; subst h5; subst h6
    exact ⟨cX', cZ', hx, hz, rfl⟩
  | _ => simp [matchesCoreBinary] at h

private theorem matchesCoreNeConv_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aIsDw : Bool}
    {aWeights : Array UInt16} {aBias? : Option (Array UInt16)} {aAct : ConvActDesc}
    {cn : DagAneNode}
    (h : matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
      aWeights aBias? aAct cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConv cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct := by
  cases cn with
  | neConv cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cWeights cBias? cAct =>
    simp only [matchesCoreNeConv, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hdw⟩, hw⟩, hb⟩, hact⟩
    have h1 := tensorDims_eq_of_beq hid
    have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh
    have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy
    have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt
    have h8 := beq_iff_eq.mp hpl
    have h9 := beq_iff_eq.mp hdw
    have h10 := beq_iff_eq.mp hw
    have h11 := beq_iff_eq.mp hb
    have h12 := convActDesc_eq_of_beq hact
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeConv] at h

private theorem matchesCorePePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : PePoolKind}
    {cn : DagAneNode}
    (h : matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .pePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | pePool cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    simp only [matchesCorePePool, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh; have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy; have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt; have h8 := beq_iff_eq.mp hpl
    have h9 := pePoolKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePePool] at h

private theorem matchesCoreNePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : NePoolKind}
    {cn : DagAneNode}
    (h : matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .nePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | nePool cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    simp only [matchesCoreNePool, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh; have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy; have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt; have h8 := beq_iff_eq.mp hpl
    have h9 := nePoolKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNePool] at h

private theorem matchesCoreCSlice_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aCStart : Nat} {cn : DagAneNode}
    (h : matchesCoreCSlice rel aIn aInDims aOutDims aCStart cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .cSlice cIn cn.outId aInDims aOutDims aCStart := by
  cases cn with
  | cSlice cIn' cOut cInDims cOutDims cCStart =>
    simp only [matchesCoreCSlice, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hcs⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hcs
    subst h1 h2 h3
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreCSlice] at h

private theorem matchesCoreCConcat_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aInDims : List TensorDims} {aOutDims : TensorDims} {cn : DagAneNode}
    (h : matchesCoreCConcat rel aInIds aInDims aOutDims cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .cConcat cInIds cn.outId aInDims aOutDims := by
  cases cn with
  | cConcat cInIds cOut cInDims cOutDims =>
    simp only [matchesCoreCConcat, Bool.and_eq_true] at h
    rcases h with ⟨⟨hRel, hds⟩, hod⟩
    have h1 := list_tensorDims_eq_of_beq hds
    have h2 := tensorDims_eq_of_beq hod
    subst h1 h2
    exact ⟨cInIds, hRel, rfl⟩
  | _ => simp [matchesCoreCConcat] at h

private theorem matchesCorePeReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aRc aRh : Bool} {aKind : PeReduceKind} {cn : DagAneNode}
    (h : matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .peReduce cIn cn.outId aInDims aOutDims aRc aRh aKind := by
  cases cn with
  | peReduce cIn' cOut cInDims cOutDims cRc cRh cKind =>
    simp only [matchesCorePeReduce, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hrc⟩, hrh⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hrc; have h4 := beq_iff_eq.mp hrh
    have h5 := peReduceKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePeReduce] at h

private theorem matchesCoreNeChannelReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKind : NeChannelReduceKind} {cn : DagAneNode}
    (h : matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neChannelReduce cIn cn.outId aInDims aOutDims aKind := by
  cases cn with
  | neChannelReduce cIn' cOut cInDims cOutDims cKind =>
    simp only [matchesCoreNeChannelReduce, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := neChannelReduceKind_eq_of_beq_c2a hk
    subst h1 h2 h3
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeChannelReduce] at h

private theorem matchesCoreConstAnchor_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims : TensorDims} {cn : DagAneNode}
    (h : matchesCoreConstAnchor rel aIn aInDims cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .constAnchor cIn cn.outId aInDims := by
  cases cn with
  | constAnchor cIn' cOut cInDims =>
    simp only [matchesCoreConstAnchor, Bool.and_eq_true] at h
    have h1 := tensorDims_eq_of_beq h.2
    subst h1
    exact ⟨cIn', h.1, rfl⟩
  | _ => simp [matchesCoreConstAnchor] at h

private theorem matchesCoreSlice4D_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aC0 aH0 aW0 aCStep aHStep : Nat} {cn : DagAneNode}
    (h : matchesCoreSlice4D rel aIn aInDims aOutDims aC0 aH0 aW0 aCStep aHStep cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .slice4D cIn cn.outId aInDims aOutDims aC0 aH0 aW0 aCStep aHStep := by
  cases cn with
  | slice4D cIn' cOut cInDims cOutDims cC0 cH0 cW0 cCStep cHStep =>
    simp only [matchesCoreSlice4D, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hc0⟩, hh0⟩, hw0⟩, hcs⟩, hhs⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hc0; have h4 := beq_iff_eq.mp hh0; have h5 := beq_iff_eq.mp hw0
    have h6 := beq_iff_eq.mp hcs; have h7 := beq_iff_eq.mp hhs
    subst h1 h2 h3 h4 h5 h6 h7
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreSlice4D] at h

private theorem matchesCoreHwConcat_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aInDims : List TensorDims} {aOutDims : TensorDims} {aAxis : Nat} {cn : DagAneNode}
    (h : matchesCoreHwConcat rel aInIds aInDims aOutDims aAxis cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .hwConcat cInIds cn.outId aInDims aOutDims aAxis := by
  cases cn with
  | hwConcat cInIds cOut cInDims cOutDims cAxis =>
    simp only [matchesCoreHwConcat, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hRel, hds⟩, hod⟩, hax⟩
    have h1 := list_tensorDims_eq_of_beq hds
    have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hax
    subst h1 h2 h3
    exact ⟨cInIds, hRel, rfl⟩
  | _ => simp [matchesCoreHwConcat] at h

theorem closeIdentitySlices_sound
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16} :
    ∀ {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      RelDomainIn sEnv (closeIdentitySlices cnodes rel) ∧
      RelMatchesCore (closeIdentitySlices cnodes rel) vEnv cEnvFinal
  | [], rel, _, hDom, hRel => ⟨hDom, hRel⟩
  | cn :: rest, rel, hSat, hDom, hRel => by
    have hSatRest : ∀ x ∈ rest, CoreNodeSatisfied cEnvFinal x := fun x hx => hSat x (List.mem_cons_of_mem _ hx)
    cases cn with
    | cSlice cIn cOut cInD cOutD cStart =>
      unfold closeIdentitySlices
      dsimp only
      by_cases hId : (cStart == 0 && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hc0 : cStart = 0 := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        have hCnSat := hSat (.cSlice cIn cOut cInD cOutD cStart) (List.mem_cons_self ..)
        rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        apply closeIdentitySlices_sound hSatRest
        · intro p hp
          rcases List.mem_append.mp hp with hpNew | hpOld
          · rw [List.mem_map] at hpNew
            rcases hpNew with ⟨q, hqFilt, rfl⟩
            exact hDom q (List.mem_filter.mp hqFilt).1
          · exact hDom p hpOld
        · intro aVid cVid hIsRel d t hlv
          rw [isRelated_iff] at hIsRel
          rcases List.mem_append.mp hIsRel with hNew | hOld
          · rw [List.mem_map] at hNew
            rcases hNew with ⟨q, hqFilt, hPair⟩
            rcases q with ⟨qa, qc⟩
            dsimp only at hPair
            injection hPair with hA hC
            subst hA; subst hC
            have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
            have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
            have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
            rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
            have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
            subst hTxEq
            have hDInEq : d = cInD := by
              have hShEq := hInSh.symm.trans hxSh
              cases d; cases cInD; simp only [List.cons.injEq] at hShEq
              rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
            subst hDInEq; subst hdEq; subst hc0
            refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
            rw [hInEq ch r col, hPix ch r col]
            congr 1; apply Fin.ext; simp
          · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | unary _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | binary _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | pePool _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | nePool _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | cConcat _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | peReduce _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neChannelReduce _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
      | false =>
        unfold closeIdentitySlices
        dsimp only
        by_cases hId : (cOutD == cInD) = true
        · simp only [hId, ↓reduceIte]
          have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId
          have hCnSat := hSat (.reshape cIn cOut cInD cOutD false) (List.mem_cons_self ..)
          rcases hCnSat with ⟨hinPos, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
          apply closeIdentitySlices_sound hSatRest
          · intro p hp
            rcases List.mem_append.mp hp with hpNew | hpOld
            · rw [List.mem_map] at hpNew
              rcases hpNew with ⟨q, hqFilt, rfl⟩
              exact hDom q (List.mem_filter.mp hqFilt).1
            · exact hDom p hpOld
          · intro aVid cVid hIsRel d t hlv
            rw [isRelated_iff] at hIsRel
            rcases List.mem_append.mp hIsRel with hNew | hOld
            · rw [List.mem_map] at hNew
              rcases hNew with ⟨q, hqFilt, hPair⟩
              rcases q with ⟨qa, qc⟩
              dsimp only at hPair
              injection hPair with hA hC
              subst hA; subst hC
              have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
              have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
              have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
              rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
              have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
              subst hTxEq
              have hDInEq : d = cInD := by
                have hShEq := hInSh.symm.trans hxSh
                cases d; cases cInD; simp only [List.cons.injEq] at hShEq
                rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
              subst hDInEq; subst hdEq
              refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
              rw [hInEq ch r col, hPix ch r col]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hhwPos : 0 < cOutD.h * cOutD.w := Nat.mul_pos hinPos.2.1 hinPos.2.2
              have hremLt : r.val * cOutD.w + col.val < cOutD.h * cOutD.w := by
                have h2 : (r.val + 1) * cOutD.w ≤ cOutD.h * cOutD.w := Nat.mul_le_mul_right _ r.isLt
                rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) h2
              have hflatEq : (ch.val * cOutD.h + r.val) * cOutD.w + col.val = (r.val * cOutD.w + col.val) + ch.val * (cOutD.h * cOutD.w) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
              have hDiv1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) / (cOutD.h * cOutD.w) = ch.val := by
                rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
              have hMod1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) % (cOutD.h * cOutD.w) = r.val * cOutD.w + col.val := by
                rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
              have hDiv2 : (r.val * cOutD.w + col.val) / cOutD.w = r.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hinPos.2.2, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
              have hMod2 : (r.val * cOutD.w + col.val) % cOutD.w = col.val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
              dsimp only [tensorValToTensor]; congr 1; apply Fin.ext
              simp only [flatIdx4D, hDiv1, hMod1, hDiv2, hMod2]
            · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
        · simp only [hId, Bool.false_eq_true, ↓reduceIte]
          exact closeIdentitySlices_sound hSatRest hDom hRel
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices
      dsimp only
      by_cases hId : (perm == #[0, 1, 2, 3] && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        have hCnSat := hSat (.transpose cIn cOut cInD cOutD perm) (List.mem_cons_self ..)
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        apply closeIdentitySlices_sound hSatRest
        · intro p hp
          rcases List.mem_append.mp hp with hpNew | hpOld
          · rw [List.mem_map] at hpNew
            rcases hpNew with ⟨q, hqFilt, rfl⟩
            exact hDom q (List.mem_filter.mp hqFilt).1
          · exact hDom p hpOld
        · intro aVid cVid hIsRel d t hlv
          rw [isRelated_iff] at hIsRel
          rcases List.mem_append.mp hIsRel with hNew | hOld
          · rw [List.mem_map] at hNew
            rcases hNew with ⟨q, hqFilt, hPair⟩
            rcases q with ⟨qa, qc⟩
            dsimp only at hPair
            injection hPair with hA hC
            subst hA; subst hC
            have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
            have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
            have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
            rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
            have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
            subst hTxEq
            have hDInEq : d = cInD := by
              have hShEq := hInSh.symm.trans hxSh
              cases d; cases cInD; simp only [List.cons.injEq] at hShEq
              rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
            subst hDInEq; subst hdEq; subst hPermEq
            refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
            rw [hInEq ch r col, hPix ch r col]
            have hBnd : ch.val < cOutD.c ∧ r.val < cOutD.h ∧ col.val < cOutD.w := ⟨ch.isLt, r.isLt, col.isLt⟩
            have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
            have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
            have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
            simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
          · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | matmulTr _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neMatmul _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | matmulJoin _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | constAnchor _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | slice4D _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | hwConcat _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel

private theorem evalConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) :
    ∀ {hOut wOut : Nat} {aInIds cInIds : List ValueId} {inDims : List TensorDims}
      {tsA tsC : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel aInIds cInIds = true →
      lookupDagConcatInputs vEnv hOut wOut aInIds inDims = some tsA →
      CoreConcatInputs cEnvFinal cInIds inDims tsC →
      ∀ ch (r : Fin hOut) (col : Fin wOut),
        evalConcatPixel hOut wOut tsA ch r col = evalConcatPixel hOut wOut tsC ch r col
  | _, _, [], [], [], [], [], _, _, _, _, _, _ => rfl
  | hOut, wOut, a :: as, c :: cs, d :: ds, tsA, tsC, hAllR, hLuA, hCci, ch, r, col => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagConcatInputs at hLuA
    cases hLu0 : lookupDagVal vEnv a with
    | none => simp [hLu0] at hLuA
    | some val0 =>
      rcases val0 with ⟨dA0, tA0⟩
      cases hLuRest : lookupDagConcatInputs vEnv hOut wOut as ds with
      | none => simp [hLu0, hLuRest] at hLuA
      | some tsARest =>
        simp only [hLu0, hLuRest] at hLuA
        split at hLuA
        · rename_i hCond0
          rcases hCond0 with ⟨rfl, hh0, hw0⟩
          cases hLuA
          cases tsC with
          | nil => exact False.elim hCci
          | cons elemC tsCRest =>
            rcases elemC with ⟨dC0, tC0⟩
            rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciRest⟩
            obtain ⟨cVal0', hsh0', hcEnv0', htA0Eq⟩ := hRel a c hAllR.1 dC0 tA0 hLu0
            have hValEq : cVal0' = cVal0 := Option.some.inj (hcEnv0'.symm.trans hcEnv0)
            subst hValEq
            unfold evalConcatPixel
            by_cases hc : ch < dC0.c ∧ dC0.h = hOut ∧ dC0.w = wOut
            · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
              dsimp only
              rw [htA0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩,
                htC0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩]
            · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
              exact evalConcatPixel_of_allRelated hRel hAllR.2 hLuRest hCciRest (ch - dC0.c) r col
        · cases hLuA
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by
    cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], _ :: _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], [], _ :: _, _, _, hCci, _, _, _ => False.elim hCci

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
      RelMatchesCore relFinal vEnvFinal cEnvFinal
  | _, [], _, _, rel, relFinal, vEnv, vEnvFinal, _, _, _, _, hRel, hVal, hEv => by
    cases hVal; cases hEv; exact hRel
  | cnodes, an :: rest, sEnv, sEnvOut, rel, relFinal, vEnv, vEnvFinal, cEnvFinal,
    hSat, ⟨hndV, hrestV⟩, hDom, hRel, hVal, hEv => by
    unfold validateDagNodes at hVal
    obtain ⟨cOutIds, hFind, hValRest⟩ := except_bind_ok_c2a hVal
    unfold evalDagNodes at hEv
    cases hEv1 : evalDagNode vEnv an with
    | none => simp [hEv1] at hEv
    | some vEnv' =>
      simp only [hEv1] at hEv
      have hFreshOut : lookupShape sEnv an.outId = none := by
        cases an with
        | unary _ _ _ _ => exact hndV.2.2.2.1
        | binary _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | pePool _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | nePool _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | cSlice _ _ _ _ _ => exact hndV.2.2.2.1
        | cConcat _ _ _ _ => exact hndV.2.2.2.1
        | peReduce _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | neChannelReduce _ _ _ _ _ => exact hndV.2.2.2.1
        | reshape _ _ _ _ _ => exact hndV.2.2.2.1
        | transpose _ _ _ _ _ => exact hndV.2.2.2.1
        | matmulTr _ _ _ _ _ => exact hndV.2.2.2.1
        | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.2.2.2.2.1
        | matmulJoin _ _ _ _ _ _ => exact hndV.2.2.2.1
        | constAnchor _ _ _ => exact hndV.2.2.2.1
        | slice4D _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | hwConcat _ _ _ _ _ => exact hndV.2.2.2.1
      have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := by
        intro cVid hmem
        have hsome := hDom (an.outId, cVid) hmem
        simp [hFreshOut] at hsome
      have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv)
          ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := by
        intro p hp
        rcases List.mem_append.mp hp with hpNew | hpOld
        · rw [List.mem_map] at hpNew
          rcases hpNew with ⟨cOut, _, rfl⟩
          simp [lookupShape]
        · have hne : (an.outId == p.1) = false := by
            cases hb : (an.outId == p.1)
            · rfl
            · exfalso
              have heq : an.outId = p.1 := beq_iff_eq.mp hb
              have hsome := hDom p hpOld
              rw [← heq, hFreshOut] at hsome
              simp at hsome
          unfold lookupShape
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact hDom p hpOld
      have hRel' : RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
        cases an with
        | unary aIn aOut aDims aOp =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq
                subst hdEq
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreUnary_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col, ← hInEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
          unfold findMatchingCoreNodes at hFind
          cases rev with
          | true => simp at hFind
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hFind
            split at hFind
            · cases hFind
            · cases hFind
              unfold evalDagNode at hEv1
              cases hluVX : lookupDagVal vEnv aX with
              | none => simp [hluVX] at hEv1
              | some valX =>
                cases hluVZ : lookupDagVal vEnv aZ with
                | none => simp [hluVX, hluVZ] at hEv1
                | some valZ =>
                  rcases valX with ⟨dx, tx⟩
                  rcases valZ with ⟨dz, tz⟩
                  simp only [hluVX, hluVZ] at hEv1
                  split at hEv1
                  · rename_i hdEqs
                    rcases hdEqs with ⟨rfl, rfl, houtEq⟩
                    split at hEv1
                    · rename_i hbA
                      cases hEv1
                      intro aVid cVid hIsRel d t hlv
                      rw [isRelated_iff] at hIsRel
                      unfold lookupDagVal at hlv
                      by_cases heq : aOut == aVid
                      · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                        subst hAVidEq
                        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                        cases hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                          injection hPair with _ hCOutEq
                          subst hCOutEq
                          rw [List.mem_map] at hcOutMem
                          rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                          rw [List.mem_filter] at hcnFilt
                          rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                          obtain ⟨cX, cZ, hXRel, hZRel, hCnEq⟩ := matchesCoreBinary_spec hcnPred
                          have hCnSat := hSat cn hcnMem
                          rw [hCnEq] at hCnSat
                          rcases hCnSat with ⟨_, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hbxC, hbzC,
                            hTxEnv, hTzEnv, hTyEnv, hCoreEq⟩
                          obtain ⟨cValX, hxSh', hXEnv, hXEq⟩ := hRel aX cX hXRel dx tx hluVX
                          obtain ⟨cValZ, hzSh', hZEnv, hZEq⟩ := hRel aZ cZ hZRel dz tz hluVZ
                          have hTxEq : cValX = txVal := Option.some.inj (hXEnv.symm.trans hTxEnv)
                          have hTzEq : cValZ = tzVal := Option.some.inj (hZEnv.symm.trans hTzEnv)
                          subst hTxEq; subst hTzEq
                          refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hCoreEq ch r col]
                          have hEqX : tx.bget hbA.1 ch r col =
                              (tensorValToTensor dx cValX hxSh).bget hbxC ch r col := by
                            unfold Tensor.bget; exact hXEq _ _ _
                          have hEqZ : tz.bget hbA.2 ch r col =
                              (tensorValToTensor dz cValZ hzSh).bget hbzC ch r col := by
                            unfold Tensor.bget; exact hZEq _ _ _
                          rw [hEqX, hEqZ]
                        · exact absurd hOld (hNotInRel cVid)
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨_, _, hPair⟩
                          injection hPair with hAOutEq _
                          dsimp only [DagAneNode.outId] at hAOutEq
                          subst hAOutEq; simp at heq
                        · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                    · cases hEv1
                  · cases hEv1
        | neConv aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              cases hEff : effectiveConvBias? aOutDims.c aBias? aAct with
              | none => simp [hEff] at hEv1
              | some effBias? =>
                simp only [hEff] at hEv1
                split at hEv1
                · rename_i hdEq
                  subst hdEq
                  cases hEv1
                  intro aVid cVid hIsRel d t hlv
                  rw [isRelated_iff] at hIsRel
                  unfold lookupDagVal at hlv
                  by_cases heq : aOut == aVid
                  · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                    subst hAVidEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                    cases hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew
                      rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                      injection hPair with _ hCOutEq
                      subst hCOutEq
                      rw [List.mem_map] at hcOutMem
                      rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                      rw [List.mem_filter] at hcnFilt
                      rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                      obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeConv_spec hcnPred
                      have hCnSat := hSat cn hcnMem
                      rw [hCnEq] at hCnSat
                      rcases hCnSat with ⟨effBias?', hEff', txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                      have hEffEq : effBias?' = effBias? := Option.some.inj (hEff'.symm.trans hEff)
                      subst hEffEq
                      obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                      have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                      subst hTxEq
                      refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                      rw [hCoreEq ch r col]
                      exact congrArg aAct.eval (evalNeConvPixel_congr rfl (fun _ _ _ _ _ => rfl)
                        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun ci _ y hy x hx => by
                          by_cases hch : (if aIsDw then ch.val else ci) < dIn.c
                          · simp only [hch, hy, hx, and_self, ↓reduceDIte]
                            exact hInEq ⟨_, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                          · simp [hch])
                    · exact absurd hOld (hNotInRel cVid)
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew
                      rcases hNew with ⟨_, _, hPair⟩
                      injection hPair with hAOutEq _
                      dsimp only [DagAneNode.outId] at hAOutEq
                      subst hAOutEq; simp at heq
                    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                · cases hEv1
        | pePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePePool_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalPePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
                      by_cases hch : ch.val < dIn.c
                      · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                      · simp [hch]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | nePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNePool_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalNePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
                      by_cases hch : ch.val < dIn.c
                      · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                      · simp [hch]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | cSlice aIn aOut aInDims aOutDims aCStart =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond; rcases hCond with ⟨rfl, hh, hw, hcb⟩; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreCSlice_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact hInEq ⟨aCStart + ch.val, by omega⟩ ⟨r.val, by omega⟩ ⟨col.val, by omega⟩
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | cConcat aInIds aOut aInDims aOutDims =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluC : lookupDagConcatInputs vEnv aOutDims.h aOutDims.w aInIds aInDims with
            | none => simp [hluC] at hEv1
            | some tsA =>
              simp only [hluC, Option.some.injEq] at hEv1
              subst hEv1
              intro aVid cVid hIsRel d t hlv
              rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
              by_cases heq : aOut == aVid
              · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                  injection hPair with _ hCOutEq; subst hCOutEq
                  rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                  rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                  obtain ⟨cInIds, hAllR, hCnEq⟩ := matchesCoreCConcat_spec hcnPred
                  have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                  rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
                  refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                  rw [hCoreEq ch r col]
                  exact evalConcatPixel_of_allRelated hRel hAllR hluC hCci ch.val r col
                · exact absurd hOld (hNotInRel cVid)
              · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                  injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                  subst hAOutEq; simp at heq
                · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
        | peReduce aIn aOut aInDims aOutDims aRc aRh aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePeReduce_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | neChannelReduce aIn aOut aInDims aOutDims aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeChannelReduce_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | reshape aIn aOut aInDims aOutDims aApplyNorm =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, hinC, hinH, hinW, hCnt⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreReshape_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | transpose aIn aOut aInDims aOutDims aPerm =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                have hAOutC : aOutDims.c = dimAt dIn aPerm[1]! := hndV.2.2.2.2.2.2.2.2.2.2.2.1
                have hAOutH : aOutDims.h = dimAt dIn aPerm[2]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hAOutW : aOutDims.w = dimAt dIn aPerm[3]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.2
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, cPerm, hInRel, hPermEqv, hCnEq⟩ := matchesCoreTranspose_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    have ⟨hC1, hC2, hC3⟩ := permsEquivOnDims_transposeReadCoord hPermEqv hAOutC hAOutH hAOutW ch r col
                    rw [htEq, hCoreEq ch r col]
                    dsimp only
                    by_cases hB1 : transposeReadCoord aPerm ch.val r.val col.val 1 < dIn.c ∧
                        transposeReadCoord aPerm ch.val r.val col.val 2 < dIn.h ∧
                        transposeReadCoord aPerm ch.val r.val col.val 3 < dIn.w
                    · have hB2 : transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
                          transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
                          transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w := by
                        rw [← hC1, ← hC2, ← hC3]; exact hB1
                      rw [dite_eq_left hB1, dite_eq_left hB2]
                      congr 1 <;> (apply Fin.ext; first | exact hC1 | exact hC2 | exact hC3)
                    · have hB2 : ¬(transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
                          transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
                          transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w) := by
                        intro h; apply hB1; rw [hC1, hC2, hC3]; exact h
                      rw [dite_eq_right hB1, dite_eq_right hB2]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | matmulTr aIn aOut aHeads aRows aCols =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, _, _, _⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreMatmulTr_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel _ tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor _ cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | neMatmul aA aB aOut aHeads aM aK aN aM0 aTotalM aScaleBits =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluA : lookupDagVal vEnv aA with
            | none => simp [hluA] at hEv1
            | some valA =>
              cases hluB : lookupDagVal vEnv aB with
              | none => simp [hluA, hluB] at hEv1
              | some valB =>
                rcases valA with ⟨da, ta⟩
                rcases valB with ⟨db, tb⟩
                simp only [hluA, hluB] at hEv1
                split at hEv1
                · rename_i hCond
                  rcases hCond with ⟨rfl, rfl, _, _, _⟩
                  cases hEv1
                  intro aVid cVid hIsRel d t hlv
                  rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                  by_cases heq : aOut == aVid
                  · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                      injection hPair with _ hCOutEq; subst hCOutEq
                      rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                      rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                      obtain ⟨cA, cB, hARel, hBRel, hCnEq⟩ := matchesCoreNeMatmul_spec hcnPred
                      have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                      rcases hCnSat with ⟨_, taVal, tbVal, tyVal, haSh, hbSh, hySh, hAEnv, hBEnv, hTyEnv, hCoreEq⟩
                      obtain ⟨cValA, hASh', hAEnv', hAEq⟩ := hRel aA cA hARel _ ta hluA
                      obtain ⟨cValB, hBSh', hBEnv', hBEq⟩ := hRel aB cB hBRel _ tb hluB
                      have hTaEq : cValA = taVal := Option.some.inj (hAEnv'.symm.trans hAEnv); subst hTaEq
                      have hTbEq : cValB = tbVal := Option.some.inj (hBEnv'.symm.trans hBEnv); subst hTbEq
                      refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                      have htaEq : ta = tensorValToTensor _ cValA haSh := by funext c0 r0 col0; exact hAEq c0 r0 col0
                      have htbEq : tb = tensorValToTensor _ cValB hbSh := by funext c0 r0 col0; exact hBEq c0 r0 col0
                      rw [htaEq, htbEq, hCoreEq ch r col]
                    · exact absurd hOld (hNotInRel cVid)
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                      injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                      subst hAOutEq; simp at heq
                    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                · cases hEv1
        | matmulJoin aInIds aOut aHeads aTotalM aN aSliceMs =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluJ : lookupDagMatmulJoinInputs vEnv aHeads aN aInIds aSliceMs with
            | none => simp [hluJ] at hEv1
            | some tsA =>
              simp only [hluJ] at hEv1
              split at hEv1
              · rename_i hTotPos
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreMatmulJoin_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, tyVal, hySh, tsC, hTyEnv, hJoinC, hCoreEq⟩
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalMatmulJoinPixel_of_allRelated hRel hAllRel hluJ hJoinC
                      (ch.val / aTotalM) (ch.val % aTotalM) col
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | constAnchor aIn aOut aInDims =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, hc, hh, hw⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreConstAnchor_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col, ← hInEq ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | slice4D aIn aOut aInDims aOutDims aC0 aH0 aW0 aCStep aHStep =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, hCB, hHB, hWB⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreSlice4D_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col, ← hInEq _ _ _]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | hwConcat aInIds aOut aInDims aOutDims aAxis =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluC : lookupDagHwConcatInputs vEnv aAxis aOutDims aInIds aInDims with
            | none => simp [hluC] at hEv1
            | some tsA =>
              simp only [hluC, Option.some.injEq] at hEv1
              subst hEv1
              have evalHw_allRel :
                  ∀ {isA isC : List ValueId} {ds : List TensorDims}
                    {ts1 ts2 : List ((d : TensorDims) × Tensor UInt16 d)},
                    allRelated rel isA isC = true →
                    lookupDagHwConcatInputs vEnv aAxis aOutDims isA ds = some ts1 →
                    CoreConcatInputs cEnvFinal isC ds ts2 →
                    ∀ (ch : Fin aOutDims.c) (r : Fin aOutDims.h) (col : Fin aOutDims.w) (coord : Nat),
                      evalHwConcatPixel aAxis aOutDims ts1 ch r col coord =
                        evalHwConcatPixel aAxis aOutDims ts2 ch r col coord := by
                intro isA
                induction isA with
                | nil =>
                  intro isC ds ts1 ts2 hAllR hLu1 hCci ch r col coord
                  cases isC with
                  | cons _ _ => cases hAllR
                  | nil =>
                    cases ds with
                    | cons _ _ => cases hLu1
                    | nil =>
                      cases hLu1
                      cases ts2 with
                      | nil => rfl
                      | cons _ _ => exact False.elim hCci
                | cons a as ih =>
                  intro isC ds ts1 ts2 hAllR hLu1 hCci ch r col coord
                  cases isC with
                  | nil => cases hAllR
                  | cons c cs =>
                    cases ds with
                    | nil => cases hLu1
                    | cons d0 ds' =>
                      simp only [allRelated, Bool.and_eq_true] at hAllR
                      unfold lookupDagHwConcatInputs at hLu1
                      cases hLu0 : lookupDagVal vEnv a with
                      | none => simp [hLu0] at hLu1
                      | some val0 =>
                        rcases val0 with ⟨dA0, tA0⟩
                        cases hLuR : lookupDagHwConcatInputs vEnv aAxis aOutDims as ds' with
                        | none => simp [hLu0, hLuR] at hLu1
                        | some ts1R =>
                          simp only [hLu0, hLuR] at hLu1
                          have hD0 : dA0 = d0 := by
                            split at hLu1
                            · split at hLu1
                              · rename_i hCond0; exact hCond0.1
                              · cases hLu1
                            · split at hLu1
                              · rename_i hCond0; exact hCond0.1
                              · cases hLu1
                          subst hD0
                          have hTs1 : ts1 = ⟨dA0, tA0⟩ :: ts1R := by
                            split at hLu1
                            · split at hLu1
                              · cases hLu1; rfl
                              · cases hLu1
                            · split at hLu1
                              · cases hLu1; rfl
                              · cases hLu1
                          subst hTs1
                          cases ts2 with
                          | nil => exact False.elim hCci
                          | cons elem2 ts2R =>
                            rcases elem2 with ⟨dC0, tC0⟩
                            rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciR⟩
                            obtain ⟨cVal0', _, hcEnv0', htA0Eq⟩ := hRel a c hAllR.1 dC0 tA0 hLu0
                            have hValEq : cVal0' = cVal0 := Option.some.inj (hcEnv0'.symm.trans hcEnv0)
                            subst hValEq
                            unfold evalHwConcatPixel
                            split
                            · split
                              · rw [htA0Eq _ _ _, htC0Eq _ _ _]
                              · exact ih hAllR.2 hLuR hCciR ch r col (coord - dC0.h)
                            · split
                              · rw [htA0Eq _ _ _, htC0Eq _ _ _]
                              · exact ih hAllR.2 hLuR hCciR ch r col (coord - dC0.w)
              intro aVid cVid hIsRel d t hlv
              rw [isRelated_iff] at hIsRel
              unfold lookupDagVal at hlv
              by_cases heq : aOut == aVid
              · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                subst hAVidEq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                cases hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew
                  rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                  injection hPair with _ hCOutEq
                  subst hCOutEq
                  rw [List.mem_map] at hcOutMem
                  rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                  rw [List.mem_filter] at hcnFilt
                  rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                  obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreHwConcat_spec hcnPred
                  have hCnSat := hSat cn hcnMem
                  rw [hCnEq] at hCnSat
                  rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
                  refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                  rw [hCoreEq ch r col]
                  exact evalHw_allRel hAllRel hluC hCci ch r col _
                · exact absurd hOld (hNotInRel cVid)
              · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew
                  rcases hNew with ⟨_, _, hPair⟩
                  injection hPair with hAOutEq _
                  dsimp only [DagAneNode.outId] at hAOutEq
                  subst hAOutEq; simp at heq
                · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
      have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' hRel'
      exact validateDagNodes_sound hSat hrestV hDom'' hRel'' hValRest hEv


end Vane.Proofs.V2
