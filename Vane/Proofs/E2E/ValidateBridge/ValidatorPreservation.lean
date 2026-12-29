module

import all Vane.UnifiedChain
import Vane.Proofs.E2E.ValidateBridge.ShapePreservation
public import Vane.Proofs.E2E.ValidateBridge.SsaPeInvariants
import Vane.Proofs.E2E.ValidateBridge.CoreStepInvariants

public section

/-!
# Validator preservation and pure-PE propagation for DAG validation. (`Vane.Proofs.E2E.ValidateBridge.ValidatorPreservation`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Lut
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Float16
open Vane.Tiling

-- 5. Validator Preservation & Top-Level Bridge Theorems
-- ============================================================================

@[expose]
def GlobalPeOk (g : SSAGraph CoreOp) (allCNodes : List DagAneNode)
    (staticIds : List ValueId) (nextSynthF : ValueId)
    (envOF envCF : Env CoreQuantScalar) (cNd : DagAneNode) : Prop :=
  (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
    (cNd.outId ≤ maxGraphValueId g ∧
      ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g → envOF u = envCF u) →
        envOF cNd.outId = envCF cNd.outId)) ∨
    (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u ∧ u ∉ staticIds) ∨
    (maxGraphValueId g < cNd.outId ∧ cNd.outId < nextSynthF ∧
      ∀ cNd2 ∈ allCNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
        cNd.outId ∉ dagNodeInIds cNd2)

private theorem globalPeOk_step_valid {g : SSAGraph CoreOp} {allCNodes : List DagAneNode}
    {staticIds : List ValueId} {nextSynthF : ValueId}
    {envOF envCF : Env CoreQuantScalar} {cNd : DagAneNode}
    (hStaticAbove : ∀ v ∈ staticIds, maxGraphValueId g < v)
    (hMem : cNd ∈ allCNodes)
    (hOk : GlobalPeOk g allCNodes staticIds nextSynthF envOF envCF cNd)
    (hPe : IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd)
    (hInsValid : ∀ u ∈ dagNodeInIds cNd, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF u) :
    ValidRelVid g allCNodes staticIds nextSynthF envOF envCF cNd.outId := by
  have hInsGraphEq : ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g → envOF u = envCF u := by
    intro u hu hULe
    rcases hInsValid u hu with ⟨_, hEq⟩ | hSt | ⟨hGt, _, _⟩
    · exact hEq
    · have := hStaticAbove u hSt; (try dsimp only [ValueId] at *; omega)
    · (try dsimp only [ValueId] at *; omega)
  rcases hOk hPe with ⟨hLe, hEq⟩ | ⟨u, hu, hGt, hNotSt⟩ | ⟨hGt, hLt, hNotIn⟩
  · exact Or.inl ⟨hLe, hEq hInsGraphEq⟩
  · rcases hInsValid u hu with ⟨hULe, _⟩ | hSt | ⟨_, _, hNotIn⟩
    · (try dsimp only [ValueId] at *; omega)
    · exact absurd hSt hNotSt
    · exact absurd hu (hNotIn cNd hMem hPe)
  · exact Or.inr (Or.inr ⟨hGt, hLt, hNotIn⟩)

theorem extractDagInputsLogical_ids :
    ∀ {ins : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical ins = some (inps, shs) →
      inps.map (·.id) = ins.map Prod.fst
  | [], _, _, h => by unfold extractDagInputsLogical at h; cases h; rfl
  | (vid, nm, ty) :: rest, inps, shs, h => by
    unfold extractDagInputsLogical at h
    split at h; · cases h
    cases hD : logicalToDims? ty.shape.toList with
    | none => rw [hD] at h; cases h
    | some dims =>
      cases hR : extractDagInputsLogical rest with
      | none => rw [hD, hR] at h; cases h
      | some p =>
        rw [hD, hR] at h; dsimp only at h
        split at h; · cases h
        cases h
        simp only [List.map_cons, extractDagInputsLogical_ids hR]

theorem resolveCoreOutputs_pe_invariants
    {env0 envFinal : CoreShapeEnv} {aEnv : CoreAliasEnv} {cNodes : List DagAneNode} :
    ∀ {nextId : ValueId} {outIds : List ValueId} {copyNodes : List DagAneNode}
      {outs : List DagAneOutput} {nextIdF : ValueId},
      resolveCoreOutputs env0 envFinal aEnv cNodes nextId outIds = some (copyNodes, outs, nextIdF) →
      (∀ cNd ∈ copyNodes, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) ∧
      (∀ outId ∈ outIds, ∃ outSpec ∈ outs, outSpec.id = resolveAlias aEnv outId ∨ nextId ≤ outSpec.id)
  | _, [], _, _, _, h => by
    unfold resolveCoreOutputs at h; cases h
    exact ⟨(fun _ hc => by cases hc), (fun _ hm => by cases hm)⟩
  | nextId, outId :: rest, copyNodes, outs, nextIdF, h => by
    unfold resolveCoreOutputs at h
    cases hL : lookupLogicalShape envFinal outId with
    | none => rw [hL] at h; cases h
    | some p =>
      rw [hL] at h; dsimp only at h
      split at h; · cases h
      cases hNC : isOversizedTransposeProducer cNodes (resolveAlias aEnv outId) with
      | true =>
        simp only [hNC, ↓reduceIte] at h
        cases hR : resolveCoreOutputs env0 envFinal aEnv cNodes (nextId + 1) rest with
        | none => rw [hR] at h; cases h
        | some r =>
          rcases r with ⟨copyRest, outsRest, nextIdF'⟩
          rw [hR] at h; cases h
          obtain ⟨hCopyR, hOutsR⟩ := resolveCoreOutputs_pe_invariants hR
          refine ⟨?_, ?_⟩
          · intro cNd hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨id, id⟩
            · exact hCopyR cNd hc'
          · intro oid hoid
            rcases List.mem_cons.mp hoid with rfl | hoid'
            · exact ⟨{ id := nextId, dims := p.2 }, List.mem_cons_self, Or.inr (Nat.le_refl _)⟩
            · obtain ⟨os, hos, hCond⟩ := hOutsR oid hoid'
              refine ⟨os, List.mem_cons_of_mem _ hos, ?_⟩
              rcases hCond with hEq | hGe
              · exact Or.inl hEq
              · exact Or.inr (Nat.le_trans (Nat.le_succ _) hGe)
      | false =>
        simp only [hNC, Bool.false_eq_true, ↓reduceIte] at h
        cases hR : resolveCoreOutputs env0 envFinal aEnv cNodes nextId rest with
        | none => rw [hR] at h; cases h
        | some r =>
          rcases r with ⟨copyRest, outsRest, nextIdF'⟩
          rw [hR] at h; cases h
          obtain ⟨hCopyR, hOutsR⟩ := resolveCoreOutputs_pe_invariants hR
          refine ⟨hCopyR, ?_⟩
          intro oid hoid
          rcases List.mem_cons.mp hoid with rfl | hoid'
          · exact ⟨{ id := resolveAlias aEnv oid, dims := p.2 }, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨os, hos, hCond⟩ := hOutsR oid hoid'
            exact ⟨os, List.mem_cons_of_mem _ hos, hCond⟩

private theorem extractDagNode_pe_isPurePe
    {env env' : List (ValueId × TensorDims)} {nd : IRNode AneOp} {dNd : DagAneNode}
    (hPe : ∃ peOp tp, nd.op = .pe peOp tp)
    (hExt : extractDagNode env nd = some (dNd, env')) :
    IsPurePeDagNode dNd := by
  rcases hPe with ⟨peOp, tp, hOp⟩
  unfold extractDagNode at hExt
  cases hOut : nd.outputs.toList with
  | nil => rw [hOut] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => rw [hOut] at hExt; cases hExt
    | nil =>
      rw [hOut] at hExt; dsimp only at hExt
      split at hExt; · cases hExt
      split at hExt; · cases hExt
      cases hPD : parseDims4D? o.2.shape with
      | none => rw [hPD] at hExt; cases hExt
      | some outDims =>
        rw [hPD, hOp] at hExt; dsimp only at hExt
        cases peOp with
        | unary uop =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inDims =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt; · cases hExt
                cases uop with
                | abs => cases hExt; trivial
                | square => cases hExt; trivial
                | chain _ _ _ =>
                  dsimp only at hExt
                  split at hExt
                  · cases hExt; trivial
                  · cases hExt
                | binary _ _ _ _ => cases hExt
        | binary _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons xId r1 =>
            cases r1 with
            | nil => rw [hIL] at hExt; cases hExt
            | cons zId r2 =>
              cases r2 with
              | cons _ _ => rw [hIL] at hExt; cases hExt
              | nil =>
                rw [hIL] at hExt; dsimp only at hExt
                cases hXS : lookupShape env xId with
                | none => rw [hXS] at hExt; cases hExt
                | some xD =>
                  cases hZS : lookupShape env zId with
                  | none => rw [hXS, hZS] at hExt; cases hExt
                  | some zD =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    split at hExt
                    · cases hExt; trivial
                    · cases hExt
        | pool _ _ _ _ _ _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inD =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt
                · split at hExt
                  · cases hExt; trivial
                  · cases hExt
                · cases hExt
        | reduce _ _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inD =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt
                · split at hExt
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                · split at hExt
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial

theorem extractDagNodes_allPe_isPurePe :
    ∀ {env envF : List (ValueId × TensorDims)} {nds : List (IRNode AneOp)} {dNds : List DagAneNode},
      (∀ nd ∈ nds, ∃ peOp tp, nd.op = .pe peOp tp) →
      extractDagNodes env nds = some (dNds, envF) →
      ∀ dNd ∈ dNds, IsPurePeDagNode dNd
  | _, _, [], _, _, hExt => by
    unfold extractDagNodes at hExt; cases hExt; intro _ hc; cases hc
  | env, envF, nd :: rest, dNds, hAll, hExt => by
    unfold extractDagNodes at hExt
    cases h1 : extractDagNode env nd with
    | none => rw [h1] at hExt; cases hExt
    | some p1 =>
      rcases p1 with ⟨d1, env1⟩
      rw [h1] at hExt; dsimp only at hExt
      cases h2 : extractDagNodes env1 rest with
      | none => rw [h2] at hExt; cases hExt
      | some p2 =>
        rcases p2 with ⟨dRest, envF'⟩
        rw [h2] at hExt; cases hExt
        intro dNd hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact extractDagNode_pe_isPurePe (hAll nd List.mem_cons_self) h1
        · exact extractDagNodes_allPe_isPurePe (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) h2 dNd hd'

theorem aneProgHasNeNormOp_false_allPe {aneProg : AneProgram}
    (hNoNe : aneProgHasNeNormOp aneProg = false) :
    ∀ nd ∈ aneProg.graph.nodes.toList, ∃ peOp tp, nd.op = .pe peOp tp := by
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

private theorem isRelated_mem {rel : List (ValueId × ValueId)} {a c : ValueId}
    (h : isRelated rel a c = true) : (a, c) ∈ rel := by
  unfold isRelated at h
  obtain ⟨p, hp, hEq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
  rcases p with ⟨pa, pc⟩
  dsimp only at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact hp

theorem matchInputs_mem_right :
    ∀ {aInps cInps : List DagAneInput} {rel : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok rel →
      ∀ p ∈ rel, p.2 ∈ cInps.map (·.id)
  | [], [], _, h => by unfold matchInputs at h; cases h; intro _ hp; cases hp
  | _ :: _, [], _, h => by unfold matchInputs at h; cases h
  | [], _ :: _, _, h => by unfold matchInputs at h; cases h
  | a :: as, c :: cs, rel, h => by
    unfold matchInputs at h
    split at h; · cases h
    cases hR : matchInputs as cs with
    | error _ => rw [hR] at h; cases h
    | ok rest =>
      rw [hR] at h; dsimp only [Bind.bind, Except.bind] at h; cases h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (matchInputs_mem_right hR p hp')

theorem matchStaticInputs_mem_right {cStatics : List DagAneInput} :
    ∀ {aStatics : List DagAneInput} {rel : List (ValueId × ValueId)},
      matchStaticInputs cStatics aStatics = .ok rel →
      ∀ p ∈ rel, p.2 ∈ cStatics.map (·.id)
  | [], _, h => by unfold matchStaticInputs at h; cases h; intro _ hp; cases hp
  | a :: rest, rel, h => by
    unfold matchStaticInputs at h; dsimp only at h
    split at h; · cases h
    cases hR : matchStaticInputs cStatics rest with
    | error _ => rw [hR] at h; cases h
    | ok tail =>
      rw [hR] at h; dsimp only [Bind.bind, Except.bind] at h; cases h
      intro p hp
      rcases List.mem_append.mp hp with hpH | hpT
      · obtain ⟨c, hcF, rfl⟩ := List.mem_map.mp hpH
        exact List.mem_map.mpr ⟨c, (List.mem_filter.mp hcF).1, rfl⟩
      · exact matchStaticInputs_mem_right hR p hpT

private theorem tensorDims_beq_eq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a; cases b; simp_all [BEq.beq, instBEqTensorDims.beq]

theorem closeIdentitySlices_preserves_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {staticIds : List ValueId}
    {nextSynthF : ValueId} {envOF envCF : Env CoreQuantScalar}
    (hStaticAbove : ∀ v ∈ staticIds, maxGraphValueId g < v)
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes staticIds nextSynthF envOF envCF cNd) :
    ∀ (ns : List DagAneNode) (rel : List (ValueId × ValueId)),
      (∀ cNd ∈ ns, cNd ∈ allCNodes) →
      (∀ p ∈ rel, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2) →
      ∀ p ∈ closeIdentitySlices ns rel, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2
  | [], rel, _, hRel => hRel
  | cNd :: rest, rel, hSub, hRel => by
    have hSubR : ∀ c ∈ rest, c ∈ allCNodes := fun c hc => hSub c (List.mem_cons_of_mem _ hc)
    have hMem0 : cNd ∈ allCNodes := hSub cNd List.mem_cons_self
    cases cNd with
    | cSlice cIn cOut cInD cOutD cStart =>
      unfold closeIdentitySlices
      apply closeIdentitySlices_preserves_valid hStaticAbove hAllOk rest _ hSubR
      intro p hp
      by_cases hId : (cStart == 0 && cOutD == cInD) = true
      · rw [ite_eq_then hId] at hp
        rcases List.mem_append.mp hp with hpAdd | hpOld
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
          obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
          have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
          have ⟨hS0, hDEq⟩ := Bool.and_eq_true _ _ |>.mp hId
          exact globalPeOk_step_valid hStaticAbove hMem0 (hAllOk _ hMem0)
            (Or.inr ⟨beq_iff_eq.mp hS0, tensorDims_beq_eq hDEq⟩)
            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
        · exact hRel p hpOld
      · rw [ite_eq_else hId] at hp; exact hRel p hp
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true =>
        unfold closeIdentitySlices
        exact closeIdentitySlices_preserves_valid hStaticAbove hAllOk rest rel hSubR hRel
      | false =>
        unfold closeIdentitySlices
        apply closeIdentitySlices_preserves_valid hStaticAbove hAllOk rest _ hSubR
        intro p hp
        by_cases hId : (cOutD == cInD) = true
        · rw [ite_eq_then hId] at hp
          rcases List.mem_append.mp hp with hpAdd | hpOld
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
            obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
            have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
            exact globalPeOk_step_valid hStaticAbove hMem0 (hAllOk _ hMem0) (Or.inr (tensorDims_beq_eq hId))
              (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
          · exact hRel p hpOld
        · rw [ite_eq_else hId] at hp; exact hRel p hp
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices
      apply closeIdentitySlices_preserves_valid hStaticAbove hAllOk rest _ hSubR
      intro p hp
      by_cases hId : (perm == #[0, 1, 2, 3] && cOutD == cInD) = true
      · rw [ite_eq_then hId] at hp
        rcases List.mem_append.mp hp with hpAdd | hpOld
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
          obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
          have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
          have ⟨hP, hDEq⟩ := Bool.and_eq_true _ _ |>.mp hId
          exact globalPeOk_step_valid hStaticAbove hMem0 (hAllOk _ hMem0)
            (Or.inr ⟨beq_iff_eq.mp hP, tensorDims_beq_eq hDEq⟩)
            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
        · exact hRel p hpOld
      · rw [ite_eq_else hId] at hp; exact hRel p hp
    | _ =>
      unfold closeIdentitySlices
      exact closeIdentitySlices_preserves_valid hStaticAbove hAllOk rest rel hSubR hRel

private theorem isPurePe_of_dagNodeOp_beq {cIn cOut aIn aOut : ValueId} {cDims aDims : TensorDims}
    {cOp aOp : DagNodeOp} (hEq : (cOp == aOp) = true)
    (hPe : IsPurePeDagNode (.unary aIn aOut aDims aOp)) :
    IsPurePeDagNode (.unary cIn cOut cDims cOp) := by
  cases cOp <;> cases aOp <;> first | trivial | exact absurd hPe id | (simp [BEq.beq, instBEqDagNodeOp.beq] at hEq)

private theorem findMatchingCoreNodes_purePe_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {staticIds : List ValueId}
    {nextSynthF : ValueId} {envOF envCF : Env CoreQuantScalar}
    (hStaticAbove : ∀ v ∈ staticIds, maxGraphValueId g < v)
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes staticIds nextSynthF envOF envCF cNd)
    {an : DagAneNode} (hAnPe : IsPurePeDagNode an)
    {rel : List (ValueId × ValueId)}
    (hRel : ∀ p ∈ rel, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2)
    {cOutIds : List ValueId}
    (hFind : findMatchingCoreNodes allCNodes an rel = .ok cOutIds) :
    ∀ cOut ∈ cOutIds, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF cOut := by
  cases an with
  | unary aIn aOut aDims aOp =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | unary cIn' cOut' cDims cOp =>
      unfold matchesCoreUnary at hMatch
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨hRelIn, _⟩, hOpEq⟩
      exact globalPeOk_step_valid hStaticAbove hcNdMem (hAllOk _ hcNdMem)
        (Or.inl (isPurePe_of_dagNodeOp_beq hOpEq hAnPe))
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hRelIn))
    | _ => unfold matchesCoreUnary at hMatch; cases hMatch
  | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | binary cX' cZ' cOut' cXDims cZDims cOutDims cOp cRev =>
      unfold matchesCoreBinary at hMatch
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨⟨⟨⟨⟨_, hRelX⟩, hRelZ⟩, _⟩, _⟩, _⟩, _⟩
      exact globalPeOk_step_valid hStaticAbove hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRel (aX, u) (isRelated_mem hRelX)
          · exact hRel (aZ, u) (isRelated_mem hRelZ))
    | _ => unfold matchesCoreBinary at hMatch; cases hMatch
  | pePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | pePool cIn' cOut' _ _ _ _ _ _ _ _ _ =>
      unfold matchesCorePePool at hMatch
      simp only [Bool.and_eq_true] at hMatch
      exact globalPeOk_step_valid hStaticAbove hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hMatch.1.1.1.1.1.1.1.1.1))
    | _ => unfold matchesCorePePool at hMatch; cases hMatch
  | peReduce aIn aOut aInDims aOutDims aRc aRh aKind =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | peReduce cIn' cOut' _ _ _ _ _ =>
      unfold matchesCorePeReduce at hMatch
      simp only [Bool.and_eq_true] at hMatch
      exact globalPeOk_step_valid hStaticAbove hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hMatch.1.1.1.1.1))
    | _ => unfold matchesCorePeReduce at hMatch; cases hMatch
  | _ => exact absurd hAnPe id

theorem validateDagNodes_preserves_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {staticIds : List ValueId}
    {nextSynthF : ValueId} {envOF envCF : Env CoreQuantScalar}
    (hStaticAbove : ∀ v ∈ staticIds, maxGraphValueId g < v)
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes staticIds nextSynthF envOF envCF cNd) :
    ∀ (aNodes : List DagAneNode) (rel relF : List (ValueId × ValueId)),
      (∀ aNd ∈ aNodes, IsPurePeDagNode aNd) →
      (∀ p ∈ rel, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2) →
      validateDagNodes allCNodes rel aNodes = .ok relF →
      ∀ p ∈ relF, ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2
  | [], rel, relF, _, hRel, hVal => by
    unfold validateDagNodes at hVal; cases hVal; exact hRel
  | an :: rest, rel, relF, hAnAll, hRel, hVal => by
    unfold validateDagNodes at hVal
    cases hF : findMatchingCoreNodes allCNodes an rel with
    | error _ =>
      rw [hF] at hVal; dsimp only at hVal
      have hPe := hAnAll an List.mem_cons_self
      have hNoSplit : splitSokNeConvGroup an rest = none := by
        cases an <;> first | rfl | exact absurd hPe id
      cases hSplit : splitSokNeConvGroup an rest with
      | none => rw [hSplit] at hVal; cases hVal
      | some _ => rw [hNoSplit] at hSplit; cases hSplit
    | ok cOutIds =>
      rw [hF] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
      have hNewValid := findMatchingCoreNodes_purePe_valid hStaticAbove hAllOk
        (hAnAll an List.mem_cons_self) hRel hF
      have hStepRel : ∀ p ∈ cOutIds.map (fun cOut => (an.outId, cOut)) ++ rel,
          ValidRelVid g allCNodes staticIds nextSynthF envOF envCF p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hpN | hpO
        · obtain ⟨cOut, hcOut, rfl⟩ := List.mem_map.mp hpN
          exact hNewValid cOut hcOut
        · exact hRel p hpO
      have hClosed := closeIdentitySlices_preserves_valid hStaticAbove hAllOk allCNodes _ (fun _ h => h) hStepRel
      exact validateDagNodes_preserves_valid hStaticAbove hAllOk rest _ relF
        (fun a ha => hAnAll a (List.mem_cons_of_mem _ ha)) hClosed hVal

theorem checkOutputsRelated_mem :
    ∀ {rel : List (ValueId × ValueId)} {idx : Nat} {aOuts cOuts : List DagAneOutput},
      checkOutputsRelated rel idx aOuts cOuts = .ok () →
      ∀ cOut ∈ cOuts, ∃ aId, (aId, cOut.id) ∈ rel
  | _, _, [], [], _, _, hc => by cases hc
  | _, _, _ :: _, [], h, _, hc => by cases hc
  | _, _, [], _ :: _, h, _, _ => by unfold checkOutputsRelated at h; cases h
  | rel, idx, a :: as, c :: cs, h, cOut, hc => by
    unfold checkOutputsRelated at h
    cases hR : isRelated rel a.id c.id with
    | false => rw [hR] at h; cases h
    | true =>
      rw [hR] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h; · cases h
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨a.id, isRelated_mem hR⟩
      · exact checkOutputsRelated_mem h cOut hc'


end Vane.Proofs.E2E
