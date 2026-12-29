module

import Vane.Proofs.E2E.ValidateBridge.ShapePreservation
public import Vane.Proofs.E2E.ValidateBridge.SsaPeInvariants

public section

/-!
# Matmul builders, `CoreStepInv`, and PE invariants for constant/binary extraction steps. (`Vane.Proofs.E2E.ValidateBridge.CoreStepInvariants`)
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

-- 4. Helper Bounds for Static Const & Matmul Builders, and All-13-CoreOp Step Theorem
-- ============================================================================

@[expose]
def MatOnlyAddsGe (nid : ValueId) (mat mat' : CoreMatState) : Prop :=
  (∀ inp ∈ mat'.staticInputs, inp ∈ mat.staticInputs ∨ nid ≤ inp.id) ∧
  (∀ p ∈ mat'.staticCache, p ∈ mat.staticCache ∨ nid ≤ p.2.2)

theorem matOnlyAddsGe_refl (nid : ValueId) (mat : CoreMatState) :
    MatOnlyAddsGe nid mat mat :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem matOnlyAddsGe_trans {n1 n2 : ValueId} {m1 m2 m3 : CoreMatState}
    (hLe : n1 ≤ n2) (h12 : MatOnlyAddsGe n1 m1 m2) (h23 : MatOnlyAddsGe n2 m2 m3) :
    MatOnlyAddsGe n1 m1 m3 := by
  refine ⟨fun inp h => ?_, fun p h => ?_⟩
  · rcases h23.1 inp h with hIn2 | hGe2
    · exact h12.1 inp hIn2
    · exact Or.inr (Nat.le_trans hLe hGe2)
  · rcases h23.2 p h with hIn2 | hGe2
    · exact h12.2 p hIn2
    · exact Or.inr (Nat.le_trans hLe hGe2)

private theorem bindStaticConst_props
    {g : SSAGraph CoreOp} {mat : CoreMatState} {cId nid : ValueId}
    {cDims : TensorDims} {cWords : Array UInt16}
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat) :
    let r := bindStaticConst mat cId cDims cWords nid
    nid ≤ r.2.2 ∧
    maxGraphValueId g < r.1 ∧ r.1 < r.2.2 ∧
    ((∃ cId' d', (cId', d', r.1) ∈ mat.staticCache) ∨ nid ≤ r.1) ∧
    MatStateAbove g r.2.2 r.2.1 ∧
    MatOnlyAddsGe nid mat r.2.1 := by
  dsimp only
  unfold bindStaticConst
  cases hL : lookupMatConst mat.staticCache cId cDims with
  | some ev =>
    dsimp only
    have hMem := lookupMatConst_mem hL
    have hB := hMatAbove.2 _ hMem
    exact ⟨Nat.le_refl _, hB.1, hB.2, Or.inl ⟨cId, cDims, hMem⟩, hMatAbove, matOnlyAddsGe_refl nid mat⟩
  | none =>
    dsimp only
    refine ⟨Nat.le_succ _, hNidGt, Nat.lt_succ_self _, Or.inr (Nat.le_refl _), ?_, ?_⟩
    · refine ⟨fun inp hinp => ?_, fun p hp => ?_⟩
      · rcases List.mem_append.mp hinp with hinp1 | hinp2
        · exact ⟨(hMatAbove.1 inp hinp1).1, Nat.lt_succ_of_lt (hMatAbove.1 inp hinp1).2⟩
        · simp only [List.mem_singleton] at hinp2; subst hinp2
          exact ⟨hNidGt, Nat.lt_succ_self _⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hNidGt, Nat.lt_succ_self _⟩
        · exact ⟨(hMatAbove.2 p hp').1, Nat.lt_succ_of_lt (hMatAbove.2 p hp').2⟩
    · refine ⟨fun inp hinp => ?_, fun p hp => ?_⟩
      · rcases List.mem_append.mp hinp with hinp1 | hinp2
        · exact Or.inl hinp1
        · simp only [List.mem_singleton] at hinp2; subst hinp2; exact Or.inr (Nat.le_refl _)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inl hp'

theorem resolveCoreConcatInputs_pe_props
    {g : SSAGraph CoreOp} {allowLogical : Bool} {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} (hAliasB : AliasBound g aEnv) :
    ∀ {mat mat' : CoreMatState} {nid nid' : ValueId} {ids rIns : List ValueId}
      {ps : List (List Nat × TensorDims)},
      resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid ids = some (rIns, ps, mat', nid') →
      (∀ v ∈ ids, v ≤ maxGraphValueId g) →
      maxGraphValueId g < nid →
      MatStateAbove g nid mat →
      nid ≤ nid' ∧
      MatStateAbove g nid' mat' ∧
      MatOnlyAddsGe nid mat mat' ∧
      (∀ u ∈ rIns, u < nid') ∧
      (∀ u ∈ rIns, u ≤ maxGraphValueId g ∨ (∃ inp ∈ mat.staticInputs, inp.id = u) ∨
        (∃ cId d, (cId, d, u) ∈ mat.staticCache) ∨ nid ≤ u)
  | _, _, _, _, [], _, _, h, _, _, hMA => by
    unfold resolveCoreConcatInputs at h; cases h
    exact ⟨Nat.le_refl _, hMA, matOnlyAddsGe_refl _ _, (fun _ hu => by cases hu), (fun _ hu => by cases hu)⟩
  | mat, mat', nid, nid', iv :: rest, rIns, ps, h, hIdsLe, hNidGt, hMA => by
    unfold resolveCoreConcatInputs at h
    have hRestLe : ∀ v ∈ rest, v ≤ maxGraphValueId g :=
      fun v hv => hIdsLe v (List.mem_cons_of_mem _ hv)
    cases hS : lookupLogicalShape envS iv with
    | some p =>
      rw [hS] at h; dsimp only at h
      cases hR : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid rest with
      | none => rw [hR] at h; cases h
      | some r =>
        rcases r with ⟨rRest, pRest, matR, nidR⟩
        rw [hR] at h; cases h
        obtain ⟨hLeR, hMAR, hGeR, hLtR, hAllR⟩ :=
          resolveCoreConcatInputs_pe_props hAliasB hR hRestLe hNidGt hMA
        have hRLe : resolveAlias aEnv iv ≤ maxGraphValueId g :=
          hAliasB iv (hIdsLe iv List.mem_cons_self)
        refine ⟨hLeR, hMAR, hGeR, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.lt_of_le_of_lt hRLe (Nat.lt_of_lt_of_le hNidGt hLeR)
          · exact hLtR u hu'
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl hRLe
          · exact hAllR u hu'
    | none =>
      rw [hS] at h; dsimp only at h
      cases hC : lookupCoreConst cEnv iv with
      | none => rw [hC] at h; cases h
      | some cEnt =>
        rw [hC] at h; dsimp only at h
        cases hD : (if allowLogical then logicalToDims? cEnt.1 else parseDims4DList? cEnt.1) with
        | none => rw [hD] at h; cases h
        | some cDims =>
          rw [hD] at h; dsimp only at h
          split at h
          · cases hR : resolveCoreConcatInputs allowLogical envS cEnv aEnv
                (bindStaticConst mat iv cDims cEnt.2 nid).2.1
                (bindStaticConst mat iv cDims cEnt.2 nid).2.2 rest with
            | none => rw [hR] at h; cases h
            | some r =>
              rcases r with ⟨rRest, pRest, matR, nidR⟩
              rw [hR] at h; cases h
              obtain ⟨hLe1, _, hCvLt1, hCvAll1, hMA1, hGe1⟩ :=
                bindStaticConst_props (cId := iv) (cDims := cDims) (cWords := cEnt.2) hNidGt hMA
              obtain ⟨hLeR, hMAR, hGeR, hLtR, hAllR⟩ :=
                resolveCoreConcatInputs_pe_props hAliasB hR hRestLe
                  (Nat.lt_of_lt_of_le hNidGt hLe1) hMA1
              refine ⟨Nat.le_trans hLe1 hLeR, hMAR, matOnlyAddsGe_trans hLe1 hGe1 hGeR, ?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact Nat.lt_of_lt_of_le hCvLt1 hLeR
                · exact hLtR u hu'
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · rcases hCvAll1 with hCache | hGe
                  · exact Or.inr (Or.inr (Or.inl hCache))
                  · exact Or.inr (Or.inr (Or.inr hGe))
                · rcases hAllR u hu' with h1 | ⟨inp, hinp, rfl⟩ | ⟨cId', d', hc⟩ | hGe
                  · exact Or.inl h1
                  · rcases hGe1.1 inp hinp with hOld | hGeN
                    · exact Or.inr (Or.inl ⟨inp, hOld, rfl⟩)
                    · exact Or.inr (Or.inr (Or.inr hGeN))
                  · rcases hGe1.2 (cId', d', u) hc with hOld | hGeN
                    · exact Or.inr (Or.inr (Or.inl ⟨cId', d', hOld⟩))
                    · exact Or.inr (Or.inr (Or.inr hGeN))
                  · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hLe1 hGe)))
          · cases h

private theorem buildMatmulSliceNodes_props
    (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16)
    (si rem : Nat) (nid : ValueId) (hALt : curA < nid) (hBLt : curB < nid) :
    let r := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nid
    nid ≤ r.2.2.2 ∧
    (∀ id ∈ r.2.1, nid ≤ id ∧ id < r.2.2.2) ∧
    NodesIdsLt r.2.2.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u = curA ∨ u = curB) ∧
    (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
  induction rem generalizing si nid with
  | zero =>
    unfold buildMatmulSliceNodes
    exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ rem ih =>
    unfold buildMatmulSliceNodes; dsimp only
    have hR := ih (si + 1) (nid + 1) (Nat.lt_succ_of_lt hALt) (Nat.lt_succ_of_lt hBLt)
    rcases hR with ⟨hLe, hIds, hLt, hIn, hNoPe⟩
    refine ⟨Nat.le_trans (Nat.le_succ _) hLe, ?_, ?_, ?_, ?_⟩
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid'
      · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLe⟩
      · exact ⟨Nat.le_trans (Nat.le_succ _) (hIds id hid').1, (hIds id hid').2⟩
    · intro cNd hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · refine ⟨fun u hu => ?_, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLe⟩
        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hALt) hLe
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hBLt) hLe
      · exact hLt cNd hc'
    · intro cNd hc u hu
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu; exact hu
      · exact hIn cNd hc' u hu
    · intro cNd hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨id, id⟩
      · exact hNoPe cNd hc'

theorem buildCoreMatmulDagNodes_props
    (g : SSAGraph CoreOp) (aId bId outId : ValueId) (aDims bDims outDims : TensorDims)
    (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nid : ValueId)
    (hALe : aId ≤ maxGraphValueId g) (hBLe : bId ≤ maxGraphValueId g)
    (hOutLe : outId ≤ maxGraphValueId g) (hNidGt : maxGraphValueId g < nid) :
    let r := buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nid
    nid ≤ r.2 ∧
    NodesIdsLt r.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
    (∀ cNd ∈ r.1, (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
      ∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u ∧ nid ≤ u ∧ u < r.2) := by
  unfold buildCoreMatmulDagNodes
  dsimp only
  let rA := if trA then k else m
  let cA := if trA then m else k
  let rB := if trB then n else k
  let cB := if trB then k else n
  let pA := if (is4D && rA != 1) = true then
      ([DagAneNode.reshape aId nid aDims { c := heads * rA, h := 1, w := cA } true], nid, nid + 1)
    else ([], aId, nid)
  have hpA : nid ≤ pA.2.2 ∧ (pA.2.1 ≤ maxGraphValueId g ∨ nid ≤ pA.2.1) ∧ pA.2.1 < pA.2.2 ∧
      NodesIdsLt pA.2.2 pA.1 ∧
      (∀ cNd ∈ pA.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ pA.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases h : (is4D && rA != 1) = true
    · dsimp only [pA]; rw [ite_eq_then h]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_refl _), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hALe
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [pA]; rw [ite_eq_else h]
      exact ⟨Nat.le_refl _, Or.inl hALe, by (try dsimp only [ValueId] at *; omega),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  rcases hpA with ⟨hLe1, hCurA1All, hCurA1Lt, hLtA, hInA, hNoPeA⟩
  let pB := if (is4D && rB != 1) = true then
      ([DagAneNode.reshape bId pA.2.2 bDims { c := heads * rB, h := 1, w := cB } true], pA.2.2, pA.2.2 + 1)
    else ([], bId, pA.2.2)
  have hpB : pA.2.2 ≤ pB.2.2 ∧ (pB.2.1 ≤ maxGraphValueId g ∨ nid ≤ pB.2.1) ∧ pB.2.1 < pB.2.2 ∧
      NodesIdsLt pB.2.2 pB.1 ∧
      (∀ cNd ∈ pB.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ pB.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases h : (is4D && rB != 1) = true
    · dsimp only [pB]; rw [ite_eq_then h]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr hLe1, Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hBLe
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [pB]; rw [ite_eq_else h]
      exact ⟨Nat.le_refl _, Or.inl hBLe, by (try dsimp only [ValueId] at *; omega),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  rcases hpB with ⟨hLe2, hCurB1All, hCurB1Lt, hLtB, hInB, hNoPeB⟩
  let tA := if trA = true then
      ([DagAneNode.matmulTr pA.2.1 pB.2.2 heads k m], pB.2.2, pB.2.2 + 1)
    else ([], pA.2.1, pB.2.2)
  have htA : pB.2.2 ≤ tA.2.2 ∧ (tA.2.1 ≤ maxGraphValueId g ∨ nid ≤ tA.2.1) ∧ tA.2.1 < tA.2.2 ∧
      NodesIdsLt tA.2.2 tA.1 ∧
      (∀ cNd ∈ tA.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ tA.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    cases trA
    · simp only [tA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hCurA1All, Nat.lt_of_lt_of_le hCurA1Lt hLe2,
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    · simp only [tA, ↓reduceIte]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_trans hLe1 hLe2), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCurA1All
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
  rcases htA with ⟨hLe3, hCurA2All, hCurA2Lt, hLtTA, hInTA, hNoPeTA⟩
  let tB := if trB = true then
      ([DagAneNode.matmulTr pB.2.1 tA.2.2 heads n k], tA.2.2, tA.2.2 + 1)
    else ([], pB.2.1, tA.2.2)
  have htB : tA.2.2 ≤ tB.2.2 ∧ (tB.2.1 ≤ maxGraphValueId g ∨ nid ≤ tB.2.1) ∧ tB.2.1 < tB.2.2 ∧
      NodesIdsLt tB.2.2 tB.1 ∧
      (∀ cNd ∈ tB.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ tB.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    cases trB
    · simp only [tB, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hCurB1All, Nat.lt_of_lt_of_le hCurB1Lt hLe3,
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    · simp only [tB, ↓reduceIte]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCurB1All
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
  rcases htB with ⟨hLe4, hCurB2All, hCurB2Lt, hLtTB, hInTB, hNoPeTB⟩
  let needUnpack := is4D && m != 1
  let mm := if m ≤ 16 then
      let mmId := if needUnpack = true then tB.2.2 else outId
      let nidNext := if needUnpack = true then tB.2.2 + 1 else tB.2.2
      ([DagAneNode.neMatmul tA.2.1 tB.2.1 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let sl := buildMatmulSliceNodes tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16) tB.2.2
      let mmId := if needUnpack = true then sl.2.2.2 else outId
      let nidNext := if needUnpack = true then sl.2.2.2 + 1 else sl.2.2.2
      (sl.1 ++ [DagAneNode.matmulJoin sl.2.1 mmId heads m n sl.2.2.1], mmId, nidNext)
  have hMm : tB.2.2 ≤ mm.2.2 ∧
      (needUnpack = true → nid ≤ mm.2.1 ∧ mm.2.1 < mm.2.2) ∧
      NodesIdsLt mm.2.2 mm.1 ∧
      (∀ cNd ∈ mm.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ mm.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases hM : m ≤ 16
    · dsimp only [mm]; rw [ite_eq_then hM]
      by_cases hU : needUnpack = true
      · rw [ite_eq_then hU, ite_eq_then hU]
        refine ⟨by (try dsimp only [ValueId] at *; omega), fun _ => ⟨by (try dsimp only [ValueId] at *; omega), Nat.lt_succ_self _⟩, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          refine ⟨fun u hu => ?_, Nat.lt_succ_self _⟩
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact hCurA2All; exact hCurB2All
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
      · rw [ite_eq_else hU, ite_eq_else hU]
        refine ⟨Nat.le_refl _, fun hc => absurd hc hU, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact hCurA2All; exact hCurB2All
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [mm]; rw [ite_eq_else hM]
      have hSl := buildMatmulSliceNodes_props tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16)
        tB.2.2 (Nat.lt_of_lt_of_le hCurA2Lt hLe4) hCurB2Lt
      rcases hSl with ⟨hSlLe, hSlIds, hSlLt, hSlIn, hSlNoPe⟩
      let sl := buildMatmulSliceNodes tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16) tB.2.2
      by_cases hU : needUnpack = true
      · rw [ite_eq_then hU, ite_eq_then hU]
        refine ⟨by (try dsimp only [ValueId] at *; omega), fun _ => ⟨by (try dsimp only [ValueId] at *; omega), Nat.lt_succ_self _⟩, ?_, ?_, ?_⟩
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact nodesIdsLt_mono hSlLt (Nat.le_succ _) cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact ⟨fun u hu => Nat.lt_succ_of_lt (hSlIds u hu).2, Nat.lt_succ_self _⟩
        · intro cNd hc u hu
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases hSlIn cNd hc1 u hu with rfl | rfl; exact hCurA2All; exact hCurB2All
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact Or.inr (by have := (hSlIds u hu).1; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlNoPe cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨id, id⟩
      · rw [ite_eq_else hU, ite_eq_else hU]
        refine ⟨hSlLe, fun hc => absurd hc hU, ?_, ?_, ?_⟩
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlLt cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact ⟨fun u hu => (hSlIds u hu).2, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
        · intro cNd hc u hu
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases hSlIn cNd hc1 u hu with rfl | rfl; exact hCurA2All; exact hCurB2All
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact Or.inr (by have := (hSlIds u hu).1; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlNoPe cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨id, id⟩
  rcases hMm with ⟨hLe5, hMmUnp, hLtMm, hInMm, hNoPeMm⟩
  have hLeTB_end : tB.2.2 ≤ mm.2.2 := hLe5
  have hLeTA_end : tA.2.2 ≤ mm.2.2 := Nat.le_trans hLe4 hLeTB_end
  have hLeB_end : pB.2.2 ≤ mm.2.2 := Nat.le_trans hLe3 hLeTA_end
  have hLeA_end : pA.2.2 ≤ mm.2.2 := Nat.le_trans hLe2 hLeB_end
  have hLeTot : nid ≤ mm.2.2 := Nat.le_trans hLe1 hLeA_end
  refine ⟨hLeTot, ?_, ?_, ?_⟩
  · intro cNd hc
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact nodesIdsLt_mono hLtA hLeA_end cNd hc
    · exact nodesIdsLt_mono hLtB hLeB_end cNd hc
    · exact nodesIdsLt_mono hLtTA hLeTA_end cNd hc
    · exact nodesIdsLt_mono hLtTB hLeTB_end cNd hc
    · exact hLtMm cNd hc
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact (hMmUnp hU).2,
          Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLeTot)⟩
      · rw [ite_eq_else hU] at hc; cases hc
  · intro cNd hc u hu
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact hInA cNd hc u hu
    · exact hInB cNd hc u hu
    · exact hInTA cNd hc u hu
    · exact hInTB cNd hc u hu
    · exact hInMm cNd hc u hu
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
        exact Or.inr (hMmUnp hU).1
      · rw [ite_eq_else hU] at hc; cases hc
  · intro cNd hc hPe
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeA cNd hc).1 h1; exact (hNoPeA cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeB cNd hc).1 h1; exact (hNoPeB cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeTA cNd hc).1 h1; exact (hNoPeTA cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeTB cNd hc).1 h1; exact (hNoPeTB cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeMm cNd hc).1 h1; exact (hNoPeMm cNd hc).2 h2)
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨mm.2.1, List.mem_singleton.mpr rfl, Nat.lt_of_lt_of_le hNidGt (hMmUnp hU).1, (hMmUnp hU).1, (hMmUnp hU).2⟩
      · rw [ite_eq_else hU] at hc; cases hc

theorem extractCoreConstBinary_pe_invariants
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {bop : ElemBinaryOp} {outId rX cId : ValueId} {outLog xLog cSh : List Nat}
    {outDims xDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat' : CoreMatState} {nid nid' : ValueId} {cNodes1 : List DagAneNode}
    (hCB : extractCoreConstBinary? bop outId outLog outDims rX xLog xDims cId cSh cWords
      constOnLeft mat nid = some (cNodes1, mat', nid'))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hRXLe : rX ≤ maxGraphValueId g)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hOutEqOfX : envOF rX = envCF rX → envOF outId = envCF outId) :
    nid ≤ nid' ∧
    MatStateAbove g nid' mat' ∧
    MatOnlyAddsGe nid mat mat' ∧
    NodesIdsLt nid' cNodes1 ∧
    InIdsAllowed g nid mat cNodes1 ∧
    ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd := by
  unfold extractCoreConstBinary? at hCB
  split at hCB; · cases hCB
  split at hCB; · cases hCB
  split at hCB
  · rename_i xAlDims cDims hAlX hAlC
    split at hCB; · cases hCB
    replace hCB := ite_none_else_eq hCB
    cases hU : (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true
        then uniformFiniteF16? cWords else none) with
    | some scBits =>
      rw [hU] at hCB; dsimp only at hCB
      have hSinglePe : ∀ op, cNodes1 = [.unary rX outId outDims op] → mat' = mat → nid' = nid →
          nid ≤ nid' ∧ MatStateAbove g nid' mat' ∧
          MatOnlyAddsGe nid mat mat' ∧
          NodesIdsLt nid' cNodes1 ∧ InIdsAllowed g nid mat cNodes1 ∧
          ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd := by
        intro op hN hM hId; subst hN; subst hM; subst hId
        refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRXLe
        · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
          exact Or.inl ⟨hOutLe, fun hIn => hOutEqOfX (hIn rX List.mem_cons_self hRXLe)⟩
      cases bop with
      | add | mul =>
        dsimp only at hCB
        split at hCB
        · cases hCB; exact hSinglePe _ rfl rfl rfl
        · cases hCB
      | sub =>
        dsimp only at hCB
        cases constOnLeft with
        | true =>
          by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
          · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
          · rw [ite_eq_else hC1] at hCB; cases hCB
        | false =>
          by_cases hC1 : (Vane.Float16.f16IsFinite (Vane.Float16.negF16CanonicalZero scBits) &&
              Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (Vane.Float16.negF16CanonicalZero scBits)) ==
              Vane.Float16.negF16CanonicalZero scBits) = true
          · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
          · rw [ite_eq_else hC1] at hCB; cases hCB
      | div =>
        dsimp only at hCB
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hCB; cases hCB
        | some invAct =>
          rw [hInv] at hCB; dsimp only at hCB
          cases constOnLeft with
          | false =>
            by_cases hC1 : ((scBits &&& 0x7fff) != 0 && Vane.Float16.f16IsFinite (invAct.eval scBits) &&
                Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (invAct.eval scBits)) == invAct.eval scBits) = true
            · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
            · rw [ite_eq_else hC1] at hCB; cases hCB
          | true =>
            by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
            · rw [ite_eq_then hC1] at hCB; cases hCB
              refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _),
                matOnlyAddsGe_refl nid mat, ?_, ?_, ?_⟩
              · intro cNd hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                    Nat.lt_succ_self _⟩
                · simp only [List.mem_singleton] at hc'; subst hc'
                  exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                    by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
              · intro cNd hc u hu
                rcases List.mem_cons.mp hc with rfl | hc'
                · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRXLe
                · simp only [List.mem_singleton] at hc'; subst hc'
                  simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
              · intro cNd hc hPe
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact absurd hPe (by rintro (h | h) <;> cases h)
                · simp only [List.mem_singleton] at hc'; subst hc'
                  exact Or.inr (Or.inl ⟨nid, List.mem_singleton.mpr rfl, hNidGt, Nat.lt_succ_self _,
                    fun inp hinp => Nat.ne_of_lt (hMatAbove.1 inp hinp).2⟩)
            · rw [ite_eq_else hC1] at hCB; cases hCB
      | min | max => dsimp only at hCB; cases hCB
    | none =>
      rw [hU] at hCB; dsimp only at hCB
      split at hCB; · cases hCB
      obtain ⟨hLe1, hCvGt, hCvLt, hCvAll, hMat1, hMatGe1⟩ :=
        bindStaticConst_props (cId := cId) (cDims := cDims) (cWords := cWords) hNidGt hMatAbove
      let rm := bindStaticConst mat cId cDims cWords nid
      have hCvAllowed : rm.1 ≤ maxGraphValueId g ∨ (∃ inp ∈ mat.staticInputs, inp.id = rm.1) ∨
          (∃ cId' d', (cId', d', rm.1) ∈ mat.staticCache) ∨ nid ≤ rm.1 := by
        rcases hCvAll with hCache | hGe
        · exact Or.inr (Or.inr (Or.inl hCache))
        · exact Or.inr (Or.inr (Or.inr hGe))
      have hRX_lt_rm : rX < rm.2.2 := Nat.lt_of_le_of_lt hRXLe (Nat.lt_of_lt_of_le hNidGt hLe1)
      have hOut_lt_rm : outId < rm.2.2 := Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLe1)
      cases hBop : coreBinaryToPeBinOp? bop with
      | some peBin =>
        rw [hBop] at hCB; cases hCB
        refine ⟨hLe1, hMat1, hMatGe1, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          refine ⟨fun u hu => ?_, hOut_lt_rm⟩
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          cases constOnLeft
          · rcases hu with rfl | rfl; exact hRX_lt_rm; exact hCvLt
          · rcases hu with rfl | rfl; exact hCvLt; exact hRX_lt_rm
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          cases constOnLeft
          · rcases hu with rfl | rfl; exact Or.inl hRXLe; exact hCvAllowed
          · rcases hu with rfl | rfl; exact hCvAllowed; exact Or.inl hRXLe
        · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
          refine Or.inl ⟨hOutLe, fun hIn => hOutEqOfX (hIn rX ?_ hRXLe)⟩
          cases constOnLeft <;> simp [dagNodeInIds]
      | none =>
        rw [hBop] at hCB; dsimp only at hCB
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hCB; cases hCB
        | some invAct =>
          rw [hInv] at hCB; cases hCB
          refine ⟨Nat.le_trans hLe1 (Nat.le_succ _), matStateAbove_mono hMat1 (Nat.le_succ _), hMatGe1, ?_, ?_, ?_⟩
          · intro cNd hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · refine ⟨fun u hu => ?_, Nat.lt_succ_self _⟩
              simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
              cases constOnLeft
              · exact Nat.lt_succ_of_lt hCvLt
              · exact Nat.lt_succ_of_lt hRX_lt_rm
            · simp only [List.mem_singleton] at hc'; subst hc'
              refine ⟨fun u hu => ?_, Nat.lt_succ_of_lt hOut_lt_rm⟩
              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
              cases constOnLeft
              · rcases hu with rfl | rfl; exact Nat.lt_succ_of_lt hRX_lt_rm; exact Nat.lt_succ_self _
              · rcases hu with rfl | rfl; exact Nat.lt_succ_of_lt hCvLt; exact Nat.lt_succ_self _
          · intro cNd hc u hu
            rcases List.mem_cons.mp hc with rfl | hc'
            · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
              cases constOnLeft; exact hCvAllowed; exact Or.inl hRXLe
            · simp only [List.mem_singleton] at hc'; subst hc'
              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
              cases constOnLeft
              · rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inr (Or.inr (Or.inr hLe1))
              · rcases hu with rfl | rfl; exact hCvAllowed; exact Or.inr (Or.inr (Or.inr hLe1))
          · intro cNd hc hPe
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact absurd hPe (by rintro (h | h) <;> cases h)
            · simp only [List.mem_singleton] at hc'; subst hc'
              have hVInvNotSt : ∀ inp ∈ rm.2.1.staticInputs, inp.id ≠ rm.2.2 :=
                fun inp hinp => Nat.ne_of_lt (hMat1.1 inp hinp).2
              cases constOnLeft
              · exact Or.inr (Or.inl ⟨rm.2.2, List.mem_cons_of_mem _ List.mem_cons_self,
                  Nat.lt_of_lt_of_le hNidGt hLe1, Nat.lt_succ_self _, hVInvNotSt⟩)
              · exact Or.inr (Or.inl ⟨rm.2.2, List.mem_cons_of_mem _ List.mem_cons_self,
                  Nat.lt_of_lt_of_le hNidGt hLe1, Nat.lt_succ_self _, hVInvNotSt⟩)
  · cases hCB

@[expose]
def CoreStepInv (g : SSAGraph CoreOp) (envOF envCF : Env CoreQuantScalar)
    (mat mat' : CoreMatState) (aEnv' : CoreAliasEnv) (cEnv' : CoreConstEnv)
    (nid nid' : ValueId) (cNodes1 : List DagAneNode) : Prop :=
  nid ≤ nid' ∧
  MatStateAbove g nid' mat' ∧
  MatOnlyAddsGe nid mat mat' ∧
  AliasBound g aEnv' ∧
  AliasImpliesEq aEnv' envOF envCF ∧
  ConstEqFinal cEnv' envOF envCF ∧
  NodesIdsLt nid' cNodes1 ∧
  InIdsAllowed g nid mat cNodes1 ∧
  ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd

inductive FreshUnaryTail (outId : ValueId) : ValueId → ValueId → List DagAneNode → Prop
  | last (n : DagAneNode) (cur : ValueId) :
      dagNodeInIds n = [cur] → n.outId = outId →
      FreshUnaryTail outId cur (cur + 1) [n]
  | step (n : DagAneNode) (cur endId : ValueId) (rest : List DagAneNode) :
      dagNodeInIds n = [cur] → n.outId = cur + 1 →
      FreshUnaryTail outId (cur + 1) endId rest →
      FreshUnaryTail outId cur endId (n :: rest)

private theorem freshUnaryTail_props {outId cur endId : ValueId} {tail : List DagAneNode}
    (h : FreshUnaryTail outId cur endId tail) :
    cur < endId ∧
    ∀ cNd ∈ tail,
      (∃ u, dagNodeInIds cNd = [u] ∧ cur ≤ u ∧ u < endId) ∧
      (cNd.outId = outId ∨ (cur < cNd.outId ∧ cNd.outId < endId)) := by
  induction h with
  | last n cur hIn hOut =>
    refine ⟨Nat.lt_succ_self cur, fun cNd hc => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨⟨cur, hIn, Nat.le_refl cur, Nat.lt_succ_self cur⟩, Or.inl hOut⟩
  | step n cur endId rest hIn hOut hRest ih =>
    rcases ih with ⟨hLt, hAll⟩
    have hCurLt : cur < endId := Nat.lt_trans (Nat.lt_succ_self cur) hLt
    refine ⟨hCurLt, fun cNd hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨⟨cur, hIn, Nat.le_refl cur, hCurLt⟩,
        Or.inr ⟨hOut ▸ Nat.lt_succ_self cur, hOut ▸ hLt⟩⟩
    · rcases hAll cNd hc' with ⟨⟨u, huIn, huGe, huLt⟩, hOut'⟩
      refine ⟨⟨u, huIn, Nat.le_trans (Nat.le_succ cur) huGe, huLt⟩, ?_⟩
      rcases hOut' with hO | ⟨hO1, hO2⟩
      · exact Or.inl hO
      · exact Or.inr ⟨Nat.lt_trans (Nat.lt_succ_self cur) hO1, hO2⟩

theorem coreStepInv_unary_fresh_chain
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid nid' rIn outId : ValueId} {n0 n1 : DagAneNode} {rest : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv)
    (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hRLe : rIn ≤ maxGraphValueId g)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hN0In : dagNodeInIds n0 = [rIn])
    (hN0Out : n0.outId = nid)
    (hTail : FreshUnaryTail outId nid nid' (n1 :: rest))
    (hNotBothPe : ¬(IsPurePeDagNode n0 ∨ IsIdentityViewDagNode n0) ∨
                  ¬(IsPurePeDagNode n1 ∨ IsIdentityViewDagNode n1)) :
    CoreStepInv g envOF envCF mat mat aEnv cEnv nid nid' (n0 :: n1 :: rest) := by
  obtain ⟨hNidLt, hTailAll⟩ := freshUnaryTail_props hTail
  have hNidLe : nid ≤ nid' := Nat.le_of_lt hNidLt
  have hOutLt : outId < nid' := Nat.lt_of_le_of_lt hOutLe (Nat.lt_trans hNidGt hNidLt)
  refine ⟨hNidLe, matStateAbove_mono hMatAbove hNidLe, matOnlyAddsGe_refl nid mat,
    hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
  · intro cNd hc
    rcases List.mem_cons.mp hc with rfl | hcTail
    · exact ⟨fun u hu => by
        rw [hN0In, List.mem_singleton] at hu; subst hu
        exact Nat.lt_of_le_of_lt hRLe (Nat.lt_trans hNidGt hNidLt), hN0Out ▸ hNidLt⟩
    · rcases hTailAll cNd hcTail with ⟨⟨u, huIn, _, huLt⟩, hOutC⟩
      refine ⟨fun v hv => by rw [huIn, List.mem_singleton] at hv; subst hv; exact huLt, ?_⟩
      rcases hOutC with hO | ⟨_, hO⟩
      · exact hO ▸ hOutLt
      · exact hO
  · intro cNd hc u hu
    rcases List.mem_cons.mp hc with rfl | hcTail
    · rw [hN0In, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
    · rcases hTailAll cNd hcTail with ⟨⟨v, hvIn, hvGe, _⟩, _⟩
      rw [hvIn, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr hvGe))
  · intro cNd hc hPe
    rcases List.mem_cons.mp hc with rfl | hcTail
    · rcases hNotBothPe with hN0NotPe | hN1NotPe
      · exact absurd hPe hN0NotPe
      · refine Or.inr (Or.inr ⟨hN0Out ▸ Nat.le_refl nid, hN0Out ▸ hNidLt, rfl, fun cNd2 hc2 hPe2 => ?_⟩)
        rw [hN0Out]
        rcases List.mem_cons.mp hc2 with rfl | hc2Tail
        · rw [hN0In, List.mem_singleton]
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hRLe hNidGt)
        · rcases List.mem_cons.mp hc2Tail with rfl | hc2Rest
          · exact absurd hPe2 hN1NotPe
          · cases hTail with
            | last _ _ _ _ => cases hc2Rest
            | step _ _ _ _ _ _ hRestTail =>
              obtain ⟨_, hRestAll⟩ := freshUnaryTail_props hRestTail
              rcases (hRestAll cNd2 hc2Rest).1 with ⟨v, hvIn, hvGe, _⟩
              rw [hvIn, List.mem_singleton]
              exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nid) hvGe)
    · rcases (hTailAll cNd hcTail).1 with ⟨u, huIn, huGe, huLt⟩
      exact Or.inr (Or.inl ⟨u, by rw [huIn]; exact List.mem_singleton.mpr rfl,
        Nat.lt_of_lt_of_le hNidGt huGe, huLt,
        fun inp hinp => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hMatAbove.1 inp hinp).2 huGe)⟩)

theorem slice_match_elim
    {rIn outId : ValueId} {inD outD : TensorDims} {outLog : List Nat}
    {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {cNodes1 : List DagAneNode} {P : Prop}
    (hAlias : cNodes1 = [] → aEnv' = (outId, rIn) :: aEnv → cEnv' = cEnv → mat' = mat → nid' = nid → P)
    (hSingle : ∀ cNd, cNodes1 = [cNd] → dagNodeInIds cNd = [rIn] → cNd.outId = outId →
      aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid → P) :
    ∀ (inL outL bL eL sL : List Nat),
      (match inL, outL, bL, eL, sL with
        | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] =>
          if sC >= 1 && sH >= 1 && w0 % 32 == 0 &&
             c0 < c1 && c1 <= inD.c &&
             h0 < h1 && h1 <= inD.h &&
             w0 < w1 && w1 <= inD.w &&
             outD.c == ceilDiv (c1 - c0) sC &&
             outD.h == ceilDiv (h1 - h0) sH &&
             outD.w == w1 - w0 then
            if c0 == 0 && h0 == 0 && w0 == 0 &&
               c1 == inD.c && h1 == inD.h && w1 == inD.w &&
               sC == 1 && sH == 1 then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else
              let cStep := if outD.c == 1 then 1 else sC
              let hStep := if outD.h == 1 then 1 else sH
              if h0 == 0 && w0 == 0 && outD.h == inD.h && outD.w == inD.w &&
                 cStep == 1 && hStep == 1 then
                some ([DagAneNode.cSlice rIn outId inD outD c0], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
              else
                some ([DagAneNode.slice4D rIn outId inD outD c0 h0 w0 cStep hStep], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
          else none
        | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] =>
          if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn &&
             hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
            if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
              some ([DagAneNode.slice4D rIn outId inD outD 0 0 b2 1 1], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
            else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
              some ([DagAneNode.cSlice rIn outId inD outD (b0 * mIn)], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
            else if hIn == 1 && hOut == 1 && b0 == 0 && e0 == 1 && b2 == 0 && e2 == kIn then
              some ([DagAneNode.cSlice rIn outId inD outD b1], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
            else none
          else none
        | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] =>
          if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
            if c0 == 0 && c1 == cIn && sC == 1 then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else
              let cStep := if cOut == 1 then 1 else sC
              if cStep == 1 then
                some ([DagAneNode.cSlice rIn outId inD outD c0], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
              else
                some ([DagAneNode.slice4D rIn outId inD outD c0 0 0 cStep 1], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
          else none
        | _, _, _, _, _ => none) = some (cNodes1, envS', cEnv', aEnv', mat', nid') → P := by
  intro inL outL bL eL sL hM
  split at hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · dsimp only at hM; split at hM <;> split at hM <;> split at hM <;>
          (cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl)
    · cases hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · split at hM
        · cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl
        · split at hM
          · cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl
          · split at hM
            · cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl
            · cases hM
    · cases hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · dsimp only at hM; split at hM <;> split at hM <;>
          (cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl)
    · cases hM
  · cases hM

theorem if_none_eq_some {α : Type} {c : Bool} {e : Option α} {v : α}
    (h : (if c = true then none else e) = some v) : c = false ∧ e = some v := by
  cases c <;> simp at h ⊢; exact h

theorem if_some_none_eq_some {α : Type} {c : Bool} {e : Option α} {v : α}
    (h : (if c = true then e else none) = some v) : c = true ∧ e = some v := by
  cases c <;> simp at h ⊢; exact h


end Vane.Proofs.E2E
