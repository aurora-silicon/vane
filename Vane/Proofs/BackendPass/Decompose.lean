module

import Vane.Proofs.BackendPass.Ssa
public import Vane.IR.Validate
public import Vane.IR.Passes.Decompose
import Vane.Proofs.ProofHelpers

public section

/-! # Backend Pass — `Decompose` (`Vane.Proofs.BackendPass.Decompose`)

End-to-end `decomposeGraph` SSA `WellFormed` preservation (all 8 HighOps) via `DecompStepInv`; second submodule of `Vane.Proofs.BackendPass`. -/

namespace Vane.Proofs.BackendPass

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.IR
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1A-full. End-to-End `decomposeGraph` SSA `WellFormed` Preservation (All 8 HighOps)
-- ============================================================================

private abbrev decompGraph (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp)) : SSAGraph CoreOp :=
  { target := g.target, inputs := g.inputs, nodes := nodes, outputs := #[] }

private structure DecompStepInv
    (g : SSAGraph HighOp) (k : Nat) (usedOrig : List ValueId)
    (nodes : Array (IRNode CoreOp)) (aliases : Array (ValueId × ValueId)) (nextId : Nat) : Prop where
  nextGe : g.nextValueId ≤ nextId
  wf : WellFormed (decompGraph g nodes)
  defBound : ∀ v ∈ (decompGraph g nodes).allDefinedIds,
    v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig ∨ (g.nextValueId ≤ v ∧ v < nextId)
  aliasTargetDef : ∀ p ∈ aliases.toList, p.2 ∈ (decompGraph g nodes).allDefinedIds
  aliasKeyPrior : ∀ p ∈ aliases.toList, p.1 ∈ g.allDefinedIdsBefore k ∧ p.1 ∉ (decompGraph g nodes).allDefinedIds
  priorCovered : ∀ v ∈ g.allDefinedIdsBefore k, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds

private theorem array_toList_of_size_one {α : Type} {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]'(h ▸ Nat.zero_lt_one)] :=
  congrArg Array.toList (array_eq_singleton_of_size_one h (Array.getElem?_eq_getElem (h ▸ Nat.zero_lt_one)))

private theorem mem_allDefinedIds_of_before {Op : Type} {g : SSAGraph Op} {k : Nat} {v : ValueId}
    (h : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  unfold SSAGraph.allDefinedIdsBefore at h; unfold SSAGraph.allDefinedIds
  rcases List.mem_append.mp h with hIn | hNd
  · exact List.mem_append_left _ hIn
  · obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hNd
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_of_mem_take hx, hv⟩)

private theorem allDefinedIdsBefore_succ {Op : Type} {g : SSAGraph Op} {k : Nat} (hk : k < g.nodes.size) :
    g.allDefinedIdsBefore (k + 1) = g.allDefinedIdsBefore k ++ g.nodes[k].outputIds := by
  unfold SSAGraph.allDefinedIdsBefore
  have hTake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]] := by
    rw [List.take_succ_eq_append_getElem (Array.length_toList.symm ▸ hk)]; rfl
  rw [hTake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem decompGraph_allDefinedIds_push (g : SSAGraph HighOp)
    (nodes : Array (IRNode CoreOp)) (nd : IRNode CoreOp) :
    (decompGraph g (nodes.push nd)).allDefinedIds = (decompGraph g nodes).allDefinedIds ++ nd.outputIds := by
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds
  simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem lookupTypeInCore_pos (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp))
    (hwf : WellFormed (decompGraph g nodes)) (v : ValueId) (ty : TensorType)
    (hFind : lookupTypeInCore g.inputs nodes v = some ty) :
    ∀ d ∈ ty.shape.toList, d > 0 := by
  unfold lookupTypeInCore at hFind
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    rw [hIn] at hFind; cases Option.some.inj hFind
    obtain ⟨idx, hIdx, hEq⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hIn))
    have hPos := hwf.inputsPositive idx (Array.length_toList ▸ hIdx)
    exact hEq ▸ hPos
  | none =>
    rw [hIn] at hFind; dsimp only at hFind
    obtain ⟨_, nd, _, hEqList, hNd, _⟩ := List.findSome?_eq_some_iff.mp (Array.findSome?_toList ▸ hFind)
    obtain ⟨idx, hIdx, hNdEq⟩ := List.mem_iff_getElem.mp (hEqList ▸ List.mem_append_right _ List.mem_cons_self)
    cases hOut : nd.outputs.find? (fun o => o.1 == v) with
    | none => rw [hOut] at hNd; cases hNd
    | some o =>
      rw [hOut] at hNd; cases Option.some.inj hNd
      have hNdAt : (decompGraph g nodes).nodes[idx]'(Array.length_toList ▸ hIdx) = nd := hNdEq
      exact hwf.nodeOutputsPositive idx (Array.length_toList ▸ hIdx) o (hNdAt ▸ Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hOut))

private theorem softmaxRedShape_pos (sh redAxes : Array Nat) (hPos : ∀ d ∈ sh.toList, d > 0) :
    ∀ d ∈ (softmaxRedShape sh redAxes).toList, d > 0 := by
  unfold softmaxRedShape; rw [← Array.foldl_toList]
  suffices ∀ (axs : List Nat) (cur : Array Nat), (∀ d ∈ cur.toList, d > 0) →
      ∀ d ∈ (axs.foldl (fun s a => if a < s.size then s.set! a 1 else s) cur).toList, d > 0 from
    this redAxes.toList sh hPos
  intro axs; induction axs with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro cur hCur; simp only [List.foldl_cons]; apply ih
    by_cases hlt : a < cur.size
    · simp only [hlt, ↓reduceIte]; exact forall_mem_array_set! cur a 1 hCur Nat.zero_lt_one
    · simp only [hlt, ↓reduceIte]; exact hCur

private theorem array_getElem!_pos_of_all_pos (arr : Array Nat) (idx : Nat)
    (hArr : ∀ d ∈ arr.toList, d > 0) (hlt : idx < arr.size) : arr[idx]! > 0 :=
  getElem!_pos arr idx hlt ▸ hArr arr[idx] (Array.getElem_mem_toList hlt)

private theorem resolveLayerNormConfig_pos (shape : Array Nat) (axis : Int) (ctx : String)
    (hPos : ∀ d ∈ shape.toList, d > 0) {redAxes redShape : Array Nat} {normAxis normDim : Nat}
    (hCfg : resolveLayerNormConfig shape axis ctx = .ok (redAxes, redShape, normAxis, normDim)) :
    (∀ d ∈ redShape.toList, d > 0) ∧ normDim > 0 := by
  have hUnpack : ∀ {a1 a2 : Array Nat} {n1 n2 : Nat},
      (pure (a1, a2, n1, n2) : Except String _) = .ok (redAxes, redShape, normAxis, normDim) →
      redShape = a2 ∧ normDim = n2 := fun h =>
    have h2 := Prod.mk.inj (Prod.mk.inj (except_pure_ok h)).2
    ⟨h2.1.symm, (Prod.mk.inj h2.2).2.symm⟩
  have hAt := array_getElem!_pos_of_all_pos shape (hArr := hPos)
  dsimp only [resolveLayerNormConfig] at hCfg
  rcases ite_bool_cases hCfg with ⟨h3, h1⟩ | ⟨_, h1⟩
  · clear hCfg; have hSz : shape.size = 3 := beq_iff_eq.mp h3
    obtain ⟨rfl, rfl⟩ := hUnpack (except_ite_fail_ok h1).2
    exact ⟨forall_mem_3 (hAt 0 (hSz ▸ Nat.zero_lt_succ 2)) (hAt 1 (hSz ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1))) Nat.zero_lt_one,
           hAt 2 (hSz ▸ Nat.lt_succ_self 2)⟩
  · clear hCfg; rcases ite_bool_cases h1 with ⟨h2, h2'⟩ | ⟨_, h2'⟩
    · clear h1; obtain ⟨rfl, rfl⟩ := hUnpack (except_ite_fail_ok h2').2
      exact ⟨forall_mem_2 Nat.zero_lt_one Nat.zero_lt_one, hAt 1 ((beq_iff_eq.mp h2) ▸ Nat.lt_succ_self 1)⟩
    · clear h1; obtain ⟨h4, h3⟩ := except_ite_fail_ok h2'; clear h2'
      have hSz : shape.size = 4 := beq_iff_eq.mp h4
      have h1Lt : 1 < shape.size := hSz ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2)
      rcases match_int_1_3_ok h3 with hAx1 | hAx3
      · clear h3; obtain ⟨rfl, rfl⟩ := hUnpack (except_ite_throw_ok hAx1).2
        exact ⟨forall_mem_4 Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one, hAt 1 h1Lt⟩
      · clear h3; obtain ⟨rfl, rfl⟩ := hUnpack hAx3
        exact ⟨forall_mem_4 Nat.zero_lt_one (hAt 1 h1Lt)
          (hAt 2 (hSz ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))) Nat.zero_lt_one,
          hAt 3 (hSz ▸ Nat.lt_succ_self 3)⟩

private theorem resolveRmsNormAxis_lt (rank : Nat) (axis : Int) (ctx : String) {axNat : Nat}
    (hAx : resolveRmsNormAxis rank axis ctx = .ok axNat) : axNat < rank := by
  unfold resolveRmsNormAxis at hAx
  generalize (if axis < 0 then axis + ↑rank else axis) = ax at hAx
  obtain ⟨hOk, hPure⟩ := except_ite_throw_ok hAx
  obtain ⟨hNeg, hGe⟩ := Bool.or_eq_false_iff.mp hOk
  rw [← except_pure_ok hPure]
  exact (Int.toNat_lt (Int.not_lt.mp (decide_eq_false_iff_not.mp hNeg))).mpr
    (Int.not_le.mp (decide_eq_false_iff_not.mp hGe))

private theorem stepInv_pushNode
    {g : SSAGraph HighOp} {k : Nat} {usedOrig usedOrig' : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId nextId' : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hNextLe : nextId ≤ nextId') (hUsedSub : ∀ v ∈ usedOrig, v ∈ usedOrig')
    (nd' : IRNode CoreOp) (hOutNodup : nd'.outputIds.Nodup)
    (hOutFresh : ∀ v ∈ nd'.outputIds, v ∉ (decompGraph g nodes).allDefinedIds)
    (hInDef : ∀ v ∈ nd'.inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutPos : ∀ o ∈ nd'.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewBound : ∀ v ∈ nd'.outputIds, v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig' ∨ (g.nextValueId ≤ v ∧ v < nextId'))
    (hNewNotPrior : ∀ v ∈ nd'.outputIds, v ∉ g.allDefinedIdsBefore k) :
    DecompStepInv g k usedOrig' (nodes.push nd') aliases nextId' ∧
    (∀ o ∈ nd'.outputs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hWf' := pushNode_preservesWF (decompGraph g nodes) nd' hInv.wf hOutNodup hOutFresh hInDef hOutPos
  have hDefEq := decompGraph_allDefinedIds_push g nodes nd'
  have hMono : ∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds :=
    fun v hv => hDefEq ▸ List.mem_append_left _ hv
  exact ⟨⟨Nat.le_trans hInv.nextGe hNextLe, hWf',
    fun v hv => (List.mem_append.mp (hDefEq ▸ hv)).elim
      (fun hOld => (hInv.defBound v hOld).elim Or.inl fun h23 =>
        h23.elim (fun h2 => Or.inr (Or.inl (hUsedSub v h2))) fun ⟨h3, h4⟩ => Or.inr (Or.inr ⟨h3, Nat.lt_of_lt_of_le h4 hNextLe⟩))
      (hNewBound v),
    fun p hp => hMono _ (hInv.aliasTargetDef p hp),
    fun p hp => ⟨(hInv.aliasKeyPrior p hp).1, fun hMem =>
      (List.mem_append.mp (hDefEq ▸ hMem)).elim (hInv.aliasKeyPrior p hp).2 (fun hNew => hNewNotPrior p.1 hNew (hInv.aliasKeyPrior p hp).1)⟩,
    fun v hv => hMono _ (hInv.priorCovered v hv)⟩,
    fun o ho => hDefEq ▸ List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩), hMono⟩

private theorem stepInv_pushFresh
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedOrig : ∀ v ∈ usedOrig, v < g.nextValueId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(nextId, ty)] }
    DecompStepInv g k usedOrig (nodes.push nd') aliases (nextId + 1) ∧
    nextId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  have hNotPrior : nextId ∉ g.allDefinedIdsBefore k := fun h =>
    Nat.not_lt_of_ge hInv.nextGe (nextValueId_gt_allDefinedIds g nextId (mem_allDefinedIds_of_before h))
  have hFresh : nextId ∉ (decompGraph g nodes).allDefinedIds := fun hmem =>
    (hInv.defBound nextId hmem).elim hNotPrior fun h23 =>
      h23.elim (fun h2 => Nat.not_lt_of_ge hInv.nextGe (hUsedOrig nextId h2))
        (fun h3 => Nat.lt_irrefl nextId h3.2)
  have hP := stepInv_pushNode hInv (Nat.le_succ _) (fun _ h => h) nd' (List.pairwise_singleton _ nextId)
    (fun _ hv => (List.mem_singleton.mp hv) ▸ hFresh) hInDef (fun _ hx => List.mem_singleton.mp hx ▸ hPos)
    (fun _ hv => (List.mem_singleton.mp hv) ▸ Or.inr (Or.inr ⟨hInv.nextGe, Nat.lt_succ_self _⟩))
    (fun _ hv => (List.mem_singleton.mp hv) ▸ hNotPrior)
  exact ⟨hP.1, hP.2.1 (nextId, ty) List.mem_cons_self, hP.2.2⟩

private theorem stepInv_pushOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (outs : Array (ValueId × TensorType))
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutNodup : (outs.toList.map Prod.fst).Nodup)
    (hOutLt : ∀ o ∈ outs.toList, o.1 < g.nextValueId)
    (hOutNotPrior : ∀ o ∈ outs.toList, o.1 ∉ g.allDefinedIdsBefore k)
    (hOutNotUsed : ∀ o ∈ outs.toList, o.1 ∉ usedOrig)
    (hOutPos : ∀ o ∈ outs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := outs }
    DecompStepInv g k (usedOrig ++ outs.toList.map Prod.fst) (nodes.push nd') aliases nextId ∧
    (∀ o ∈ outs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  refine stepInv_pushNode hInv (Nat.le_refl _) (fun _ h => List.mem_append_left _ h) nd' hOutNodup
    (fun v hv hmem => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
      rcases hInv.defBound o.1 hmem with h1 | h2 | ⟨h3, _⟩
      · exact hOutNotPrior o ho h1
      · exact hOutNotUsed o ho h2
      · exact Nat.not_lt_of_ge h3 (hOutLt o ho))
    hInDef hOutPos (fun _ hv => Or.inr (Or.inl (List.mem_append_right _ hv)))
    (fun v hv => by obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv; exact hOutNotPrior o ho)

private theorem stepInv_pushSingleOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes0 nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hLift : ∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g nodes).allDefinedIds)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (yOut : ValueId × TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[yOut] }
    DecompStepInv g k (usedOrig ++ [yOut.1]) (nodes.push nd') aliases nextId ∧
    yOut.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hP := stepInv_pushOrig hInv name op inputs #[yOut] hInDef (List.pairwise_singleton _ yOut.1)
    (forall_mem_1 hyLt) (forall_mem_1 hyNotPrior) (forall_mem_1 hyNotUsed) (forall_mem_1 hyPos)
  exact ⟨hP.1, hP.2.1 yOut List.mem_cons_self, fun v hv => hP.2.2 v (hLift v hv)⟩

private theorem lookupAlias_of_not_key (aliases : Array (ValueId × ValueId)) (v : ValueId)
    (hNotKey : ∀ p ∈ aliases.toList, p.1 ≠ v) : lookupAlias aliases v = v := by
  unfold lookupAlias lookupAliasAux
  rw [Array.find?_eq_none.mpr fun p hp => mt beq_iff_eq.mp (hNotKey p (Array.mem_toList_iff.mpr hp))]

private theorem lookupAlias_push_fresh
    (aliases : Array (ValueId × ValueId)) (outId xId : ValueId)
    (hOutNotKey : ∀ p ∈ aliases.toList, p.1 ≠ outId)
    (hXNotKey : ∀ p ∈ aliases.toList, p.1 ≠ xId) (hNe : outId ≠ xId) :
    lookupAlias (aliases.push (outId, xId)) outId = xId ∧
    ∀ v, v ≠ outId → (∀ p ∈ aliases.toList, p.2 ≠ outId) →
      lookupAlias (aliases.push (outId, xId)) v = lookupAlias aliases v := by
  have hFindOut : (aliases.push (outId, xId)).find? (fun p => p.1 == outId) = some (outId, xId) := by
    rw [← Array.find?_toList, Array.toList_push, List.find?_append,
        List.find?_eq_none.mpr fun p hp => mt beq_iff_eq.mp (hOutNotKey p hp),
        Option.none_or, List.find?_cons_of_pos (p := fun p : ValueId × ValueId => p.1 == outId) (beq_self_eq_true outId)]
  have hFindX : (aliases.push (outId, xId)).find? (fun p => p.1 == xId) = none :=
    Array.find?_eq_none.mpr fun p hp =>
      (List.mem_append.mp (Array.toList_push ▸ Array.mem_toList_iff.mpr hp)).elim
        (fun h => mt beq_iff_eq.mp (hXNotKey p h))
        (fun h => by rw [List.mem_singleton.mp h]; exact mt beq_iff_eq.mp hNe)
  refine ⟨by unfold lookupAlias lookupAliasAux; rw [hFindOut]
             simp only [beq_eq_false_iff_ne.mpr (Ne.symm hNe), Bool.false_eq_true, ↓reduceIte]
             unfold lookupAliasAux; rw [hFindX],
          fun v hVne hTgtNe => ?_⟩
  suffices ∀ fuel u, u ≠ outId →
      lookupAliasAux (aliases.push (outId, xId)) fuel u = lookupAliasAux aliases fuel u from this 256 v hVne
  intro fuel; induction fuel with
  | zero => exact fun _ _ => rfl
  | succ _ ih =>
    intro u hUne; unfold lookupAliasAux
    have hFindEq : (aliases.push (outId, xId)).find? (fun p => p.1 == u) = aliases.find? (fun p => p.1 == u) := by
      rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_push, List.find?_append]
      cases aliases.toList.find? (fun p => p.1 == u) with
      | some _ => rfl
      | none => rw [Option.none_or, List.find?_cons_of_neg (p := fun p : ValueId × ValueId => p.1 == u) (mt beq_iff_eq.mp (Ne.symm hUne)), List.find?_nil]
    rw [hFindEq]
    cases hF : aliases.find? (fun p => p.1 == u) with
    | none => rfl
    | some p =>
      dsimp only
      cases hEq : (p.2 == u)
      · exact ih p.2 (hTgtNe p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hF)))
      · rfl

private theorem stepInv_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (hNewCov : ∀ v ∈ g.nodes[k].outputIds, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes aliases nextId := by
  have hBefSucc := allDefinedIdsBefore_succ hk
  exact ⟨hInv.nextGe, hInv.wf,
    fun v hv => (hInv.defBound v hv).elim (fun h1 => Or.inl (hBefSucc ▸ List.mem_append_left _ h1))
      (fun h23 => h23.elim (fun h2 => Or.inl (hBefSucc ▸ List.mem_append_right _ (hUsedSub v h2))) (Or.inr ∘ Or.inr)),
    hInv.aliasTargetDef,
    fun p hp => ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hp).1, (hInv.aliasKeyPrior p hp).2⟩,
    fun v hv => (List.mem_append.mp (hBefSucc ▸ hv)).elim (hInv.priorCovered v) (hNewCov v)⟩

private theorem wellFormed_node_outputs_fresh
    {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g) {k : Nat} (hk : k < g.nodes.size) :
    g.nodes[k].outputIds.Nodup ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 < g.nextValueId) ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 ∉ g.allDefinedIdsBefore k) := by
  have hSplit : g.nodes.toList = g.nodes.toList.take k ++ [g.nodes[k]] ++ g.nodes.toList.drop (k + 1) :=
    list_split_at (Array.length_toList.symm ▸ hk)
  have hDefSplit : g.allDefinedIds =
      g.allDefinedIdsBefore k ++ (g.nodes[k].outputIds ++ (g.nodes.toList.drop (k + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    conv => lhs; rw [hSplit]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, List.append_assoc]
  have hNd := hwf.uniqueIds; rw [hDefSplit, List.nodup_append] at hNd
  exact ⟨(List.nodup_append.mp hNd.2.1).1,
    fun o ho => nextValueId_gt_allDefinedIds g o.1 <|
      hDefSplit ▸ List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)),
    fun o ho hmem => hNd.2.2 o.1 hmem o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)) rfl⟩

private theorem wellFormed_node_output_ne
    {Op : Type} {nd : IRNode Op} {i j : Nat}
    (hNd : nd.outputIds.Nodup) (hi : i < nd.outputs.size)
    (hj : j < nd.outputs.size) (hne : i ≠ j) :
    nd.outputs[i].1 ≠ nd.outputs[j].1 := fun hEq =>
  hne (list_nodup_getElem_inj hNd
    (by rw [IRNode.outputIds, List.length_map, Array.length_toList]; exact hi)
    (by rw [IRNode.outputIds, List.length_map, Array.length_toList]; exact hj)
    (by simp only [IRNode.outputIds, List.getElem_map, Array.getElem_toList]; exact hEq))

private theorem stepInv_finish_by_idx
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (hCovIdx : ∀ idx (h : idx < g.nodes[k].outputs.size),
      g.nodes[k].outputs[idx].1 ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes aliases nextId := by
  obtain ⟨_, _, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  refine stepInv_finish hk hInv hUsedSub fun v hv => ?_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
  rw [lookupAlias_of_not_key aliases o.1 fun p hp hEq => hOutNotPrior o ho (hEq ▸ (hInv.aliasKeyPrior p hp).1)]
  obtain ⟨idx, hIdx, hEqO⟩ := List.mem_iff_getElem.mp ho
  exact hEqO ▸ hCovIdx idx (Array.length_toList ▸ hIdx)

private theorem stepInv_pushOrigAll_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := g.nodes[k].outputs })
      aliases nextId := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hP := stepInv_pushOrig hInv g.nodes[k].name op inputs g.nodes[k].outputs
    hInDef hOutNd hOutLt hOutNotPrior (fun _ _ => List.not_mem_nil) (hwf.nodeOutputsPositive k hk)
  exact stepInv_finish_by_idx hk hwf hP.1 (fun _ hv => hv)
    fun idx hIdx => hP.2.1 _ (Array.getElem_mem_toList hIdx)

private theorem stepInv_pushSingleOut_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1) (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := #[g.nodes[k].outputs[0]!] })
      aliases nextId := by
  have hEq : #[g.nodes[k].outputs[0]!] = g.nodes[k].outputs :=
    Array.ext' (by rw [getElem!_pos g.nodes[k].outputs 0 (hOut1 ▸ Nat.zero_lt_one), array_toList_of_size_one hOut1])
  rw [hEq]
  exact stepInv_pushOrigAll_finish hk hwf hInv op inputs hInDef

private theorem stepInv_finish_alias
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1) {xId : ValueId}
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes (aliases.push (g.nodes[k].outputs[0]!.1, xId)) nextId := by
  obtain ⟨_, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have h0 : 0 < g.nodes[k].outputs.size := hOut1 ▸ Nat.zero_lt_one
  rw [getElem!_pos g.nodes[k].outputs 0 h0]
  have hO0Mem := Array.getElem_mem_toList h0
  let outId := g.nodes[k].outputs[0].1
  have hOutNotDef : outId ∉ (decompGraph g nodes).allDefinedIds := fun hmem =>
    (hInv.defBound outId hmem).elim (hOutNotPrior _ hO0Mem) fun h23 =>
      h23.elim List.not_mem_nil (fun h3 => Nat.not_lt_of_ge h3.1 (hOutLt _ hO0Mem))
  have hAliasRes := lookupAlias_push_fresh aliases outId xId
    (fun p hp hEq => hOutNotPrior _ hO0Mem (by change outId ∈ _; rw [← hEq]; exact (hInv.aliasKeyPrior p hp).1))
    (fun p hp hEq => (hInv.aliasKeyPrior p hp).2 (hEq ▸ hxDef))
    (fun hEq => hOutNotDef (hEq ▸ hxDef))
  have hBefSucc := allDefinedIdsBefore_succ hk
  have hOutList := array_toList_of_size_one hOut1
  refine ⟨hInv.nextGe, hInv.wf,
    fun v hv => (hInv.defBound v hv).elim (fun h1 => Or.inl (hBefSucc ▸ List.mem_append_left _ h1))
      (fun h23 => h23.elim (False.elim ∘ List.not_mem_nil) (fun h3 => Or.inr (Or.inr h3))),
    fun p hp => (List.mem_append.mp (Array.toList_push ▸ hp)).elim (hInv.aliasTargetDef p) (fun h => (List.mem_singleton.mp h) ▸ hxDef),
    fun p hp => (List.mem_append.mp (Array.toList_push ▸ hp)).elim
      (fun hOld => ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hOld).1, (hInv.aliasKeyPrior p hOld).2⟩)
      (fun hEq => (List.mem_singleton.mp hEq) ▸ ⟨hBefSucc ▸ List.mem_append_right _ (by rw [IRNode.outputIds, hOutList]; exact List.mem_cons_self), hOutNotDef⟩),
    fun v hv => (List.mem_append.mp (hBefSucc ▸ hv)).elim
      (fun hOld => by
        rw [hAliasRes.2 v (fun hEq => hOutNotPrior _ hO0Mem (by change outId ∈ _; rw [← hEq]; exact hOld))
              (fun p hp hEq => hOutNotDef (hEq ▸ hInv.aliasTargetDef p hp))]
        exact hInv.priorCovered v hOld)
      (fun hCur => by
        simp only [IRNode.outputIds, hOutList, List.map_cons, List.map_nil, List.mem_singleton] at hCur
        rw [hCur, hAliasRes.1]; exact hxDef)⟩

private theorem stepInv_pushOptOrig
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (idx : Nat) (hIdxPos : idx > 0)
    (hNotUsed : ∀ (h : idx < g.nodes[k].outputs.size), g.nodes[k].outputs[idx].1 ∉ usedOrig)
    (h0NotUsed : ∀ (h0 : 0 < g.nodes[k].outputs.size), g.nodes[k].outputs[0].1 ∉ usedOrig)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd := g.nodes[k]
    let outId := if nd.outputs.size ≥ idx + 1 then nd.outputs[idx]!.1 else nextId
    let next' := if nd.outputs.size < idx + 1 then nextId + 1 else nextId
    let used' := usedOrig ++ (if nd.outputs.size ≥ idx + 1 then [nd.outputs[idx]!.1] else [])
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(outId, ty)] }
    DecompStepInv g k used' (nodes.push nd') aliases next' ∧
    outId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ used', v < g.nextValueId) ∧ (∀ v ∈ used', v ∈ nd.outputIds) ∧
    (∀ (h0 : 0 < nd.outputs.size), nd.outputs[0].1 ∉ used') := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  by_cases hge : g.nodes[k].outputs.size ≥ idx + 1
  · have hMem := Array.getElem_mem_toList hge
    dsimp only; simp only [hge, Nat.not_lt_of_ge hge, ↓reduceIte, getElem!_pos g.nodes[k].outputs idx hge]
    have hP := stepInv_pushSingleOrig hInv (fun _ h => h) name op inputs (g.nodes[k].outputs[idx].1, ty)
      hInDef (hOutLt g.nodes[k].outputs[idx] hMem) (hOutNotPrior g.nodes[k].outputs[idx] hMem) (hNotUsed hge) hPos
    exact ⟨hP.1, hP.2.1, hP.2.2,
      fun v hv => (List.mem_append.mp hv).elim (hUsedLt v) (fun h => (List.mem_singleton.mp h) ▸ hOutLt _ hMem),
      fun v hv => (List.mem_append.mp hv).elim (hUsedSub v) (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨_, hMem, rfl⟩),
      fun h0 hmem => (List.mem_append.mp hmem).elim (h0NotUsed h0)
        (fun h => wellFormed_node_output_ne hOutNd h0 hge (Nat.ne_of_lt hIdxPos) (List.mem_singleton.mp h))⟩
  · dsimp only; simp only [hge, Nat.lt_of_not_ge hge, ↓reduceIte, List.append_nil]
    have hP := stepInv_pushFresh hInv hUsedLt name op inputs ty hInDef hPos
    exact ⟨hP.1, hP.2.1, hP.2.2, hUsedLt, hUsedSub, h0NotUsed⟩

private theorem decomposeSplitSlicesAux_preserves
    (g : SSAGraph HighOp) (k : Nat) (hk : k < g.nodes.size) (hwf : WellFormed g)
    (nodeName : String) (xId : ValueId) (xShape : Array Nat) (axis : Nat)
    (sizes : Array Nat) (hSzEq : sizes.size = g.nodes[k].outputs.size) :
    ∀ rem i curStart nodes aliases nextId,
      rem = sizes.size - i → i ≤ sizes.size →
      DecompStepInv g k ((g.nodes[k].outputs.toList.take i).map Prod.fst) nodes aliases nextId →
      xId ∈ (decompGraph g nodes).allDefinedIds →
      let outN := decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs i curStart nodes
      DecompStepInv g k ((g.nodes[k].outputs.toList.take sizes.size).map Prod.fst) outN aliases nextId ∧
      (∀ o ∈ g.nodes[k].outputs.toList.drop i, o.1 ∈ (decompGraph g outN).allDefinedIds) ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outN).allDefinedIds) := by
  intro rem; induction rem with
  | zero =>
    intro i curStart nodes _ _ hrem hi hInv _
    obtain rfl := eq_of_le_of_sub_eq_zero hi hrem
    have hEq : decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs sizes.size curStart nodes = nodes := by
      rw [decomposeSplitSlicesAux, dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
    rw [hEq]
    exact ⟨hInv, (fun _ ho => by rw [List.drop_eq_nil_of_le (by rw [Array.length_toList, ← hSzEq]; exact Nat.le_refl _)] at ho; cases ho), fun _ h => h⟩
  | succ r ih =>
    intro i curStart nodes aliases nextId hrem _ hInv hxDef
    have hiLt : i < sizes.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
    have hiOut : i < g.nodes[k].outputs.size := hSzEq ▸ hiLt
    let nd' : IRNode CoreOp := {
      name := s!"{nodeName}_p{i}",
      op := .slice ((Array.replicate xShape.size 0).set! axis curStart)
                   (xShape.set! axis (curStart + sizes[i])) (Array.replicate xShape.size 1),
      inputs := #[xId], outputs := #[g.nodes[k].outputs[i]] }
    have hEq : decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs i curStart nodes =
        decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs (i + 1) (curStart + sizes[i]) (nodes.push nd') := by
      rw [decomposeSplitSlicesAux, dite_eq_left_of_eq_true (eq_true hiLt), getElem!_pos g.nodes[k].outputs i hiOut]
    rw [hEq]
    obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
    have hOMem := Array.getElem_mem_toList hiOut
    have hNotUsed : g.nodes[k].outputs[i].1 ∉ (g.nodes[k].outputs.toList.take i).map Prod.fst := fun hmem => by
      obtain ⟨o', ho', hEqId⟩ := List.mem_map.mp hmem
      obtain ⟨j, hj, hEqO⟩ := List.mem_iff_getElem.mp ho'
      have hjLtI : j < i := Nat.lt_of_lt_of_le (List.length_take ▸ hj) (Nat.min_le_left _ _)
      have hGet : g.nodes[k].outputs[j]'(Nat.lt_trans hjLtI hiOut) = o' := by rw [List.getElem_take] at hEqO; exact hEqO
      exact wellFormed_node_output_ne hOutNd (Nat.lt_trans hjLtI hiOut) hiOut (Nat.ne_of_lt hjLtI) (hGet ▸ hEqId)
    have hPush := stepInv_pushSingleOrig hInv (fun _ h => h) nd'.name nd'.op #[xId] g.nodes[k].outputs[i]
      (forall_mem_1 hxDef) (hOutLt _ hOMem) (hOutNotPrior _ hOMem) hNotUsed (hwf.nodeOutputsPositive k hk _ hOMem)
    have hTakeSucc : (g.nodes[k].outputs.toList.take (i + 1)).map Prod.fst =
        (g.nodes[k].outputs.toList.take i).map Prod.fst ++ [g.nodes[k].outputs[i].1] := by
      rw [List.take_succ_eq_append_getElem (Array.length_toList.symm ▸ hiOut), List.map_append]; rfl
    have hRec := ih (i + 1) (curStart + sizes[i]) _ aliases nextId
      (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) hiLt (hTakeSucc ▸ hPush.1) (hPush.2.2 _ hxDef)
    have hDropCons : g.nodes[k].outputs.toList.drop i = g.nodes[k].outputs[i] :: g.nodes[k].outputs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hiOut)]; rfl
    exact ⟨hRec.1, fun o ho => (List.mem_cons.mp (hDropCons ▸ ho)).elim (fun h => by rw [h]; exact hRec.2.2 _ hPush.2.1) (hRec.2.1 o),
      fun v hv => hRec.2.2 v (hPush.2.2 v hv)⟩

/-- Standard ONNX output-arity precondition on `HighOp.batchNorm` (1 output) and
    `HighOp.layerNorm` (`≤ 3` outputs: `[Y, Mean?, InvStdDev?]`). -/
def ValidHighOpOutputArity (g : SSAGraph HighOp) : Prop :=
  ∀ nd ∈ g.nodes.toList, match nd.op with
    | .batchNorm _ => nd.outputs.size = 1
    | .layerNorm .. => nd.outputs.size ≤ 3
    | _ => True

private theorem decomposeLayerNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId) (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType) (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (normAxis normDim : Nat) (hNormPos : normDim > 0) (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds) (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (scVals : Array Float) (biasVals? : Option (Array Float)) (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormNonUniformConst allowViewOps ndName ctx xTy normAxis normDim
      yOut diffId invStdId scVals biasVals? nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeLayerNormNonUniformConst at hOk
  let fullSc := if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy
    (forall_mem_2 hDiffDef hInvDef) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    forall_mem_nil (forall_mem_4 hNormPos hNormPos Nat.zero_lt_one Nat.zero_lt_one)
  have hTail : ∀ {ns : Array (IRNode CoreOp)} {nid : Nat} {convInps : Array ValueId} {hasB : Bool} {e1 e2 : String},
      DecompStepInv g k usedOrig ns aliases nid →
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g ns).allDefinedIds) →
      nextId ∈ (decompGraph g ns).allDefinedIds → (∀ v ∈ convInps.toList, v ∈ (decompGraph g ns).allDefinedIds) →
      (if (normAxis == 1) = true then
        pure (ns.push { name := ndName, op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps, outputs := #[yOut] }, nid)
       else do
        if !allowViewOps then throw e1
        if xTy.shape.size != 4 || xTy.shape[2]! != 1 || xTy.shape[1]! != xTy.shape[3]! || normDim > 128 then throw e2
        let ns1 := ns.push { name := s!"{ndName}_tr1", op := .transpose #[0, 3, 2, 1], inputs := #[nextId], outputs := #[(nid, xTy)] }
        let ns2 := ns1.push { name := s!"{ndName}_aff", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps.set! 0 nid, outputs := #[(nid + 1, xTy)] }
        pure (ns2.push { name := ndName, op := .transpose #[0, 3, 2, 1], inputs := #[nid + 1], outputs := #[yOut] }, nid + 2)) = Except.ok (outNodes', nextId') →
      DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
      yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
    intro ns nid convInps hasB e1 e2 hI hL hNormIn hConvIn hRest
    rcases ite_bool_cases hRest with ⟨_, hR⟩ | ⟨_, hR⟩
    · clear hRest; rcases Prod.mk.inj (except_pure_ok hR) with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hI hL ndName _ convInps yOut hConvIn hyLt hyNotPrior hyNotUsed hyPos
    · clear hRest; rcases Prod.mk.inj (except_pure_ok (except_ite_throw_2 hR).2.2) with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hI hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy (forall_mem_1 hNormIn) hxPos
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff" (.conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none)
        (convInps.set! 0 nid) xTy (forall_mem_array_set! convInps 0 nid (fun v hv => hPTr1.2.2 _ (hConvIn v hv)) hPTr1.2.1) hxPos
      exact stepInv_pushSingleOrig hPAff.1 (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hL v hv)))
        ndName _ #[nid + 1] yOut (forall_mem_1 hPAff.2.1) hyLt hyNotPrior hyNotUsed hyPos
  generalize biasVals?.map (fun bv => if bv.size == 1 then Array.replicate normDim bv[0]! else bv) = fb? at hOk
  cases fb? with
  | some fb =>
    have hPB := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_b" (.const (.f32 fb)) #[] { shape := #[normDim], dtype := .f32 } forall_mem_nil (forall_mem_1 hNormPos)
    exact hTail hPB.1 (fun v hv => hPB.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv))) (hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1))
      (forall_mem_3 (hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1)) (hPB.2.2 _ hPW.2.1) hPB.2.1) hOk
  | none =>
    exact hTail hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv)) (hPW.2.2 _ hPNorm.2.1) (forall_mem_2 (hPW.2.2 _ hPNorm.2.1) hPW.2.1) hOk

private theorem decomposeRmsNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId) (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName : String) (xTy : TensorType) (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (axNat normDim : Nat) (hNormPos : normDim > 0) (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) (xId invRmsId scaleId : ValueId)
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds) (hInvDef : invRmsId ∈ (decompGraph g nodes).allDefinedIds)
    (hScDef : scaleId ∈ (decompGraph g nodes).allDefinedIds) (scVals : Array Float)
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeRmsNormNonUniformConst allowViewOps ndName xTy axNat normDim
      yOut xId invRmsId scaleId scVals nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  dsimp only [decomposeRmsNormNonUniformConst] at hOk
  generalize (if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals) = fullSc at hOk
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[xId, invRmsId] xTy (forall_mem_2 hxDef hInvDef) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    forall_mem_nil (forall_mem_4 hNormPos hNormPos Nat.zero_lt_one Nat.zero_lt_one)
  rcases ite_bool_cases hOk with ⟨_, hOk1⟩ | ⟨_, hOk1⟩
  · clear hOk; rcases Prod.mk.inj (except_pure_ok hOk1) with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv)) ndName _ #[nextId, nextId + 1] yOut
      (forall_mem_2 (hPW.2.2 _ hPNorm.2.1) hPW.2.1) hyLt hyNotPrior hyNotUsed hyPos
  · clear hOk; rcases ite_bool_cases hOk1 with ⟨_, hOk2⟩ | ⟨_, hOk2⟩
    · clear hOk1; rcases Prod.mk.inj (except_pure_ok hOk2) with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy (forall_mem_1 (hPW.2.2 _ hPNorm.2.1)) hxPos
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff" (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
        #[nextId + 2, nextId + 1] xTy (forall_mem_2 hPTr1.2.1 (hPTr1.2.2 _ hPW.2.1)) hxPos
      exact stepInv_pushSingleOrig hPAff.1 (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv))))
        ndName _ #[nextId + 3] yOut (forall_mem_1 hPAff.2.1) hyLt hyNotPrior hyNotUsed hyPos
    · clear hOk1; rcases Prod.mk.inj (except_pure_ok hOk2) with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName _ #[nextId, scaleId] yOut
        (forall_mem_2 hPNorm.2.1 (hPNorm.2.2 _ hScDef)) hyLt hyNotPrior hyNotUsed hyPos

private theorem decomposeLayerNormTail_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId) (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType) (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (ax : Int) (normAxis normDim : Nat) (hNormPos : normDim > 0) (hasScale hasBias : Bool) (inps : Array ValueId)
    (hInpAt : ∀ idx, idx < inps.size → inps[idx]! ∈ (decompGraph g nodes).allDefinedIds)
    (yOut : ValueId × TensorType) (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds) (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormTail g.inputs allowViewOps ndName ctx xTy ax normAxis normDim
      hasScale hasBias inps yOut diffId invStdId nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  have hDiffInvDef := forall_mem_2 hDiffDef hInvDef
  unfold decomposeLayerNormTail at hOk
  rcases ite_bool_cases (have_elim (have_elim hOk)) with ⟨_, hOk1⟩ | ⟨_, hOk0⟩
  · clear hOk; rcases Prod.mk.inj (except_pure_ok hOk1) with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName _ #[diffId, invStdId] yOut hDiffInvDef hyLt hyNotPrior hyNotUsed hyPos
  · clear hOk
    have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy hDiffInvDef hxPos
    obtain ⟨hInGe2, hOk1⟩ := except_ite_prop_throw_ok hOk0; clear hOk0
    have hScaleDef := hInpAt 1 (Nat.le_of_not_lt hInGe2); dsimp -zeta only at hOk1
    generalize hB : (if hasBias && decide (inps.size ≥ 3) then some inps[2]! else none) = biasId? at hOk1
    have hOk2 := have_elim (have_elim hOk1); clear hOk1
    generalize lookupConstInCore nodes inps[1]! = sc? at hOk2
    cases sc? with
    | some sc =>
      dsimp -zeta only at hOk2; have hOk3 := (except_ite_throw_ok hOk2).2; clear hOk2; dsimp -zeta only at hOk3
      generalize sc.2.toFloat64? = scVals? at hOk3
      cases scVals? with
      | none => cases hOk3
      | some scVals =>
        dsimp -zeta only at hOk3; have hOk4 := (except_ite_throw_ok hOk3).2; clear hOk3; dsimp -zeta only at hOk4
        extract_lets scUnif? normId outNodes1 jp at hOk4
        obtain ⟨biasVals?, hJpOk⟩ : ∃ bv?, jp bv? = .ok (outNodes', nextId') := by
          cases biasId? with
          | none => exact ⟨none, except_bind_pure_ok hOk4⟩
          | some bId =>
            dsimp -zeta only at hOk4; generalize lookupConstInCore nodes bId = bPair? at hOk4
            cases bPair? with
            | none => cases hOk4
            | some bPair =>
              dsimp -zeta only at hOk4; have hM1 := (except_ite_throw_ok hOk4).2; clear hOk4; dsimp -zeta only at hM1
              generalize bPair.2.toFloat64? = bv? at hM1
              cases bv? with
              | none => cases hM1
              | some bv => dsimp -zeta only at hM1; exact ⟨some bv, except_bind_pure_ok (except_ite_throw_ok hM1).2⟩
        clear hOk4; dsimp -zeta only [jp] at hJpOk; clear jp; extract_lets bUnif? at hJpOk
        have hNU := decomposeLayerNormNonUniformConst_preserves_inv hInv hUsedLt allowViewOps
          ndName ctx xTy hxPos normAxis normDim hNormPos yOut hyLt hyNotPrior hyNotUsed hyPos
          diffId invStdId hDiffDef hInvDef scVals biasVals? outNodes' nextId'
        generalize scUnif? = scU? at hJpOk
        cases scU? with
        | none => exact hNU hJpOk
        | some sVal =>
          generalize bUnif? = bU? at hJpOk
          cases bU? with
          | none => exact hNU hJpOk
          | some bVal =>
            rcases ite_bool_cases hJpOk with ⟨_, hA2⟩ | ⟨_, hA2⟩
            · clear hJpOk; rcases Prod.mk.inj (except_pure_ok hA2) with ⟨rfl, rfl⟩
              exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName _ #[diffId, invStdId] yOut hDiffInvDef hyLt hyNotPrior hyNotUsed hyPos
            · clear hJpOk; obtain ⟨_, _, _, _, hA3⟩ := except_bind_2 hA2; clear hA2
              rcases Prod.mk.inj (except_pure_ok (have_elim hA3)) with ⟨rfl, rfl⟩
              exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName _ #[nextId] yOut (forall_mem_1 hPNorm.2.1) hyLt hyNotPrior hyNotUsed hyPos
    | none =>
      dsimp -zeta only at hOk2; obtain ⟨_, _, hOk3⟩ := except_bind_ok hOk2; clear hOk2
      have hOk4 := have_elim (have_elim (except_ite_throw_ok hOk3).2); clear hOk3
      cases biasId? with
      | none =>
        rcases Prod.mk.inj (except_pure_ok hOk4) with ⟨rfl, rfl⟩
        exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName _ #[nextId, inps[1]!] yOut
          (forall_mem_2 hPNorm.2.1 (hPNorm.2.2 _ hScaleDef)) hyLt hyNotPrior hyNotUsed hyPos
      | some bId =>
        dsimp -zeta only at hOk4
        obtain ⟨hCond, hBIdEq⟩ := option_ite_some_none hB
        have hBDef := (Option.some.inj hBIdEq) ▸ hInpAt 2 (of_decide_eq_true (Bool.and_eq_true_iff.mp hCond).2)
        obtain ⟨_, _, hOk5⟩ := except_bind_ok hOk4; clear hOk4
        have hOk6 := (except_ite_throw_ok hOk5).2; clear hOk5; dsimp -zeta only at hOk6
        rcases Prod.mk.inj (except_pure_ok (have_elim (have_elim hOk6))) with ⟨rfl, rfl⟩
        have hPScaled := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_scaled" (.elemBinary .mul) #[nextId, inps[1]!] xTy
          (forall_mem_2 hPNorm.2.1 (hPNorm.2.2 _ hScaleDef)) hxPos
        exact stepInv_pushSingleOrig hPScaled.1 (fun v hv => hPScaled.2.2 _ (hPNorm.2.2 _ hv))
          ndName _ #[nextId + 1, bId] yOut (forall_mem_2 hPScaled.2.1 (hPScaled.2.2 _ (hPNorm.2.2 _ hBDef)))
          hyLt hyNotPrior hyNotUsed hyPos

private theorem decomp_inps_def {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId) :
    ∀ v ∈ (g.nodes[k].inputs.map (lookupAlias aliases)).toList, v ∈ (decompGraph g nodes).allDefinedIds := fun v hv => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
  exact hInv.priorCovered u (hwf.defBeforeUse k hk u hu)

private theorem decomp_inpAt {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId) (idx : Nat)
    (h : idx < (g.nodes[k].inputs.map (lookupAlias aliases)).size) :
    (g.nodes[k].inputs.map (lookupAlias aliases))[idx]! ∈ (decompGraph g nodes).allDefinedIds :=
  getElem!_pos (g.nodes[k].inputs.map (lookupAlias aliases)) idx h ▸
    decomp_inps_def hk hwf hInv _ (Array.getElem_mem_toList h)

private theorem decomposeLayerNormNode_preserves_inv
    (g : SSAGraph HighOp) (allowViewOps : Bool) (hwf : WellFormed g) {k : Nat} (hk : k < g.nodes.size)
    {st st' : DecomposeState} (hInv : DecompStepInv g k [] st.outNodes st.aliases st.nextId)
    {axis : Int} {eps : Float} {hasScale hasBias : Bool}
    (hOp : g.nodes[k].op = .layerNorm axis eps hasScale hasBias) (hAr : g.nodes[k].outputs.size ≤ 3)
    (hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] = .ok st') :
    DecompStepInv g (k + 1) [] st'.outNodes st'.aliases st'.nextId := by
  let nd := g.nodes[k]; let inps := nd.inputs.map (lookupAlias st.aliases)
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hInpAt := decomp_inpAt hk hwf hInv
  change decomposeNode g.inputs allowViewOps st nd = .ok st' at hStep
  dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
  obtain ⟨hInOut, hStep1⟩ := except_ite_throw_ok hStep; clear hStep
  obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
  have h0 : 0 < nd.outputs.size := ge_of_not_lt_bool hOut1B
  obtain ⟨xTy, ⟨redAxes, redShape, normAxis, normDim⟩, hGetTy, hLnCfg, hStep2⟩ := except_bind_2 hStep1; clear hStep1
  obtain ⟨epsBits, ⟨outNodes', nextId'⟩, _, hTail, hStep3⟩ := except_bind_2 (except_ite_throw_ok hStep2).2; clear hStep2
  cases except_pure_ok hStep3
  have hxDef := hInpAt 0 (ge_of_not_lt_bool hIn1B)
  have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
  obtain ⟨hRedPos, hNormPos⟩ := resolveLayerNormConfig_pos xTy.shape axis _ hxPos hLnCfg
  have hOut0Mem := Array.getElem_mem_toList h0
  let meanId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
  let nextAfterMean := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
  let invStdId := if nd.outputs.size ≥ 3 then nd.outputs[2]!.1 else nextAfterMean + 4
  let redTy : TensorType := { shape := redShape, dtype := xTy.dtype }
  have hPMean := stepInv_pushOptOrig hk hwf hInv nil_void nil_void 1 Nat.zero_lt_one (fun _ => List.not_mem_nil) (fun _ => List.not_mem_nil)
    s!"{nd.name}_mean" (.reduce .mean redAxes true 0) #[inps[0]!] redTy (forall_mem_1 hxDef) hRedPos
  have hPDiff := stepInv_pushFresh hPMean.1 hPMean.2.2.2.1 s!"{nd.name}_diff" (.elemBinary .sub) #[inps[0]!, meanId] xTy (forall_mem_2 (hPMean.2.2.1 _ hxDef) hPMean.2.1) hxPos
  have hPSq := stepInv_pushFresh hPDiff.1 hPMean.2.2.2.1 s!"{nd.name}_sq" (.elemBinary .mul) #[nextAfterMean, nextAfterMean] xTy (forall_mem_2 hPDiff.2.1 hPDiff.2.1) hxPos
  have hPVar := stepInv_pushFresh hPSq.1 hPMean.2.2.2.1 s!"{nd.name}_var" (.reduce .mean redAxes true 0) #[nextAfterMean + 1] redTy (forall_mem_1 hPSq.2.1) hRedPos
  have hPVarEps := stepInv_pushFresh hPVar.1 hPMean.2.2.2.1 s!"{nd.name}_vareps" (.elemUnary (.scalarAdd epsBits)) #[nextAfterMean + 2] redTy (forall_mem_1 hPVar.2.1) hRedPos
  have hPInvStd := stepInv_pushOptOrig hk hwf hPVarEps.1 hPMean.2.2.2.1 hPMean.2.2.2.2.1 2 (Nat.zero_lt_succ 1)
    (fun h2 hmem => by
      have h1 : 1 < nd.outputs.size := Nat.lt_trans (Nat.lt_succ_self 1) h2
      simp only [List.nil_append, Nat.le_of_lt h2, ↓reduceIte, getElem!_pos g.nodes[k].outputs 1 h1, List.mem_singleton] at hmem
      exact wellFormed_node_output_ne hOutNd h2 h1 (by intro h; cases h) hmem)
    hPMean.2.2.2.2.2 s!"{nd.name}_invstd" (.lut (.lut (.rsqrt 0.0))) #[nextAfterMean + 3] redTy (forall_mem_1 hPVarEps.2.1) hRedPos
  have hLiftMid : ∀ v, v ∈ (decompGraph g _).allDefinedIds → v ∈ (decompGraph g _).allDefinedIds :=
    fun _ hv => hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ hv)))
  rw [getElem!_pos _ 0 h0] at hTail
  have hT := decomposeLayerNormTail_preserves_inv hPInvStd.1 hPInvStd.2.2.2.1 allowViewOps nd.name _
    xTy hxPos _ normAxis normDim hNormPos hasScale hasBias inps
    (fun idx hidx => hLiftMid _ (hPDiff.2.2 _ (hPMean.2.2.1 _ (hInpAt idx hidx))))
    nd.outputs[0] (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hPInvStd.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
    nextAfterMean invStdId (hLiftMid _ hPDiff.2.1) hPInvStd.2.1 outNodes' nextId' hTail
  exact stepInv_finish_by_idx hk hwf hT.1
    (fun v hv => (List.mem_append.mp hv).elim (hPInvStd.2.2.2.2.1 v)
      (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨nd.outputs[0], hOut0Mem, rfl⟩))
    (fin_cases_3 hAr (fun _ => hT.2.1)
      (fun hIdxSz => optOutId_eq hIdxSz ▸ hT.2.2 _ (hLiftMid _ (hPDiff.2.2 _ hPMean.2.1)))
      (fun hIdxSz => optOutId_eq hIdxSz ▸ hT.2.2 _ hPInvStd.2.1))

private theorem decomposeRmsNormNode_preserves_inv
    (g : SSAGraph HighOp) (allowViewOps : Bool) (hwf : WellFormed g) {k : Nat} (hk : k < g.nodes.size)
    {st st' : DecomposeState} (hInv : DecompStepInv g k [] st.outNodes st.aliases st.nextId)
    {axis : Int} {eps : Float} {hasScale : Bool} (hOp : g.nodes[k].op = .rmsNorm axis eps hasScale)
    (hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] = .ok st') :
    DecompStepInv g (k + 1) [] st'.outNodes st'.aliases st'.nextId := by
  let nd := g.nodes[k]; let inps := nd.inputs.map (lookupAlias st.aliases)
  obtain ⟨_, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hInpAt := decomp_inpAt hk hwf hInv
  change decomposeNode g.inputs allowViewOps st nd = .ok st' at hStep
  dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
  obtain ⟨hInOut, hStep1⟩ := except_ite_throw_ok hStep; clear hStep
  obtain ⟨hInOut1, hOutLe2B⟩ := Bool.or_eq_false_iff.mp hInOut
  obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut1
  have h0 : 0 < nd.outputs.size := ge_of_not_lt_bool hOut1B
  have hOutLe2 : nd.outputs.size ≤ 2 := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hOutLe2B)
  obtain ⟨xTy, axNat, hGetTy, hAx, hStep2⟩ := except_bind_2 hStep1; clear hStep1
  obtain ⟨epsBits, _, hStep3⟩ := except_bind_ok (except_ite_throw_ok hStep2).2; clear hStep2
  have hxDef := hInpAt 0 (ge_of_not_lt_bool hIn1B)
  have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
  have hNormPos := array_getElem!_pos_of_all_pos xTy.shape axNat hxPos (resolveRmsNormAxis_lt xTy.shape.size axis _ hAx)
  let invRmsId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
  let nextAfterInv := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
  have hOut0Mem := Array.getElem_mem_toList h0
  have hP1 := stepInv_pushOptOrig hk hwf hInv nil_void nil_void 1 Nat.zero_lt_one (fun _ => List.not_mem_nil) (fun _ => List.not_mem_nil)
    s!"{nd.name}_invrms" (.reduce .rsqrtMeanSquare #[axNat] true epsBits)
    #[inps[0]!] { shape := xTy.shape.set! axNat 1, dtype := xTy.dtype } (forall_mem_1 hxDef)
    (forall_mem_array_set! xTy.shape axNat 1 hxPos Nat.zero_lt_one)
  have hFinishInv := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
      (hInvF : DecompStepInv g k (([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) ++ [nd.outputs[0].1]) nodesF st.aliases nextF)
      (hYDef : nd.outputs[0].1 ∈ (decompGraph g nodesF).allDefinedIds)
      (hLift1 : ∀ v ∈ (decompGraph g _).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds) =>
    stepInv_finish_by_idx hk hwf hInvF
      (fun v hv => (List.mem_append.mp hv).elim (hP1.2.2.2.2.1 v)
        (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨nd.outputs[0], hOut0Mem, rfl⟩))
      (fin_cases_2 hOutLe2 (fun _ => hYDef) fun hIdxSz => optOutId_eq hIdxSz ▸ hLift1 _ hP1.2.1)
  have hFinishRMS := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
      (hInvF : DecompStepInv g k ([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) nodesF st.aliases nextF)
      (hLiftF : ∀ v ∈ (decompGraph g _).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds)
      (opF : CoreOp) (inpsF : Array ValueId) (hInF : ∀ v ∈ inpsF.toList, v ∈ (decompGraph g nodesF).allDefinedIds) =>
    let hPF := stepInv_pushSingleOrig hInvF hLiftF nd.name opF inpsF nd.outputs[0] hInF
      (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
    hFinishInv hPF.1 hPF.2.1 hPF.2.2
  have hPNorm := stepInv_pushFresh hP1.1 hP1.2.2.2.1 s!"{nd.name}_norm" (.elemBinary .mul)
    #[inps[0]!, invRmsId] xTy (forall_mem_2 (hP1.2.2.1 _ hxDef) hP1.2.1) hxPos
  dsimp -zeta only at hStep3
  rcases ite_bool_cases hStep3 with ⟨_, hStep4⟩ | ⟨hHasSc, hStep4⟩
  · clear hStep3; cases except_pure_ok hStep4; rw [getElem!_pos nd.outputs 0 h0]
    exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _ (forall_mem_2 (hP1.2.2.1 _ hxDef) hP1.2.1)
  · clear hStep3
    have hScDef := hP1.2.2.1 _ (hInpAt 1 (ge_of_not_lt_bool (Bool.or_eq_false_iff.mp hHasSc).2))
    obtain ⟨_, _, hStep5⟩ := except_bind_ok hStep4; clear hStep4
    have hStep6 := (except_ite_throw_ok hStep5).2; clear hStep5
    generalize lookupConstInCore _ inps[1]! = sc? at hStep6
    cases sc? with
    | none =>
      cases except_pure_ok hStep6; rw [getElem!_pos nd.outputs 0 h0]
      exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemBinary .mul) #[nextAfterInv, inps[1]!] (forall_mem_2 hPNorm.2.1 (hPNorm.2.2 _ hScDef))
    | some scPair =>
      dsimp -zeta only at hStep6; generalize scPair.2.toFloat64? = scVals? at hStep6
      cases scVals? with
      | none => cases hStep6
      | some scVals =>
        dsimp -zeta only at hStep6; have hStep7 := (except_ite_throw_ok hStep6).2; clear hStep6
        generalize arrayUniformFloat scVals = scU? at hStep7
        cases scU? with
        | none =>
          obtain ⟨⟨outNodes', nextId'⟩, hNU, hStep8⟩ := except_bind_ok hStep7; clear hStep7
          cases except_pure_ok hStep8; rw [getElem!_pos nd.outputs 0 h0] at hNU
          have hT := decomposeRmsNormNonUniformConst_preserves_inv hP1.1 hP1.2.2.2.1 allowViewOps nd.name
            xTy hxPos axNat xTy.shape[axNat]! hNormPos nd.outputs[0]
            (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
            _ invRmsId _ (hP1.2.2.1 _ hxDef) hP1.2.1 hScDef scVals outNodes' nextId' hNU
          exact hFinishInv hT.1 hT.2.1 hT.2.2
        | some sVal =>
          dsimp -zeta only at hStep7
          rcases ite_bool_cases hStep7 with ⟨_, hStep8⟩ | ⟨_, hStep8⟩
          · clear hStep7; cases except_pure_ok hStep8; rw [getElem!_pos nd.outputs 0 h0]
            exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _ (forall_mem_2 (hP1.2.2.1 _ hxDef) hP1.2.1)
          · clear hStep7; obtain ⟨sBits, _, hStep9⟩ := except_bind_ok hStep8; clear hStep8
            cases except_pure_ok hStep9; rw [getElem!_pos nd.outputs 0 h0]
            exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemUnary (.scalarMul sBits)) #[nextAfterInv] (forall_mem_1 hPNorm.2.1)

private theorem decomposeNode_preserves_inv
    (g : SSAGraph HighOp) (allowViewOps : Bool) (hwf : WellFormed g) (hArity : ValidHighOpOutputArity g)
    (k : Nat) (hk : k < g.nodes.size) (st st' : DecomposeState)
    (hInv : DecompStepInv g k [] st.outNodes st.aliases st.nextId)
    (hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] = .ok st') :
    DecompStepInv g (k + 1) [] st'.outNodes st'.aliases st'.nextId := by
  let nd := g.nodes[k]; let inps := nd.inputs.map (lookupAlias st.aliases)
  have hAr := hArity nd (Array.getElem_mem_toList hk)
  have hInpsDef := decomp_inps_def hk hwf hInv
  have hInpAt := decomp_inpAt hk hwf hInv
  change decomposeNode g.inputs allowViewOps st nd = .ok st' at hStep
  cases hOp : nd.op with
  | core c =>
    dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
    cases except_pure_ok hStep; exact stepInv_pushOrigAll_finish hk hwf hInv c _ hInpsDef
  | gelu mode =>
    dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp; cases mode
    cases except_pure_ok (except_ite_throw_ok hStep).2; exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .gelu)) _ hInpsDef
  | pow kind =>
    dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
    obtain ⟨hInOut, hStep1⟩ := except_ite_throw_ok hStep; clear hStep
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    cases kind with
    | identity => cases except_pure_ok hStep1; exact stepInv_finish_alias hk hwf hInv (bne_eq_false_iff_eq.mp hOut1B) hxDef
    | square => cases except_pure_ok hStep1; exact stepInv_pushOrigAll_finish hk hwf hInv _ _ (forall_mem_2 hxDef hxDef)
    | sqrt | rsqrt | reciprocal => cases except_pure_ok hStep1; exact stepInv_pushOrigAll_finish hk hwf hInv _ _ (forall_mem_1 hxDef)
  | batchNorm eps =>
    rw [hOp] at hAr; dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
    obtain ⟨hInOut, hStep1⟩ := except_ite_throw_ok hStep; clear hStep
    have hIn5 : 5 ≤ inps.size := ge_of_not_lt_bool (Bool.or_eq_false_iff.mp hInOut).1
    obtain ⟨xTy, hGetTy, hStep2⟩ := except_bind_elim_with hStep1 (fun _ => getType_ok); clear hStep1
    obtain ⟨hRank, hStep3⟩ := except_ite_throw_ok hStep2; clear hStep2
    have hRankLt : 1 < xTy.shape.size := (Bool.and_eq_false_iff.mp hRank).elim
      (fun h4 => (bne_eq_false_iff_eq.mp h4) ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))
      (fun h2 => (bne_eq_false_iff_eq.mp h2) ▸ Nat.lt_succ_self 1)
    have hcPos := array_getElem!_pos_of_all_pos xTy.shape 1 (lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hGetTy) hRankLt
    obtain ⟨_, _, _, _, ⟨factor, biasF64⟩, _, _, _, _, _, hStep4⟩ := except_bind_5 hStep3; clear hStep3
    cases except_pure_ok hStep4
    have hP1 := stepInv_pushFresh hInv nil_void s!"{nd.name}_w" (.const (.f32 (buildDiagWeights xTy.shape[1]! factor))) #[]
      { shape := #[xTy.shape[1]!, xTy.shape[1]!, 1, 1], dtype := .f32 } forall_mem_nil (forall_mem_4 hcPos hcPos Nat.zero_lt_one Nat.zero_lt_one)
    have hP2 := stepInv_pushFresh hP1.1 nil_void s!"{nd.name}_b" (.const (.f32 biasF64)) #[]
      { shape := #[xTy.shape[1]!], dtype := .f32 } forall_mem_nil (forall_mem_1 hcPos)
    exact stepInv_pushSingleOut_finish hk hwf hP2.1 hAr (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none) _
      (forall_mem_3 (hP2.2.2 _ (hP1.2.2 _ (hInpAt 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) hIn5)))) (hP2.2.2 _ hP1.2.1) hP2.2.1)
  | softmax axis legacyOpset =>
    dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
    obtain ⟨hInOut, hStep1⟩ := except_ite_throw_ok hStep; clear hStep
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
    have hOut1 : nd.outputs.size = 1 := bne_eq_false_iff_eq.mp hOut1B
    obtain ⟨xTy, redAxes, hGetTy, _, hStep2⟩ := except_bind_2 hStep1; clear hStep1
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
    have hRedPos := softmaxRedShape_pos xTy.shape redAxes hxPos
    let redTy : TensorType := { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype }
    have hP1 := stepInv_pushFresh hInv nil_void s!"{nd.name}_max" (.reduce .max redAxes true 0) #[inps[0]!] redTy (forall_mem_1 hxDef) hRedPos
    have hP2 := stepInv_pushFresh hP1.1 nil_void s!"{nd.name}_sub" (.elemBinary .sub) #[inps[0]!, st.nextId] xTy (forall_mem_2 (hP1.2.2 _ hxDef) hP1.2.1) hxPos
    have hP3 := stepInv_pushFresh hP2.1 nil_void s!"{nd.name}_exp" (.lut (.lut .exp)) #[st.nextId + 1] xTy (forall_mem_1 hP2.2.1) hxPos
    dsimp only at hStep2
    rcases ite_bool_cases hStep2 with ⟨_, hStep3⟩ | ⟨_, hStep3⟩
    · clear hStep2; cases except_pure_ok hStep3
      have hP4 := stepInv_pushFresh hP3.1 nil_void s!"{nd.name}_sum" (.reduce .sum redAxes true 0) #[st.nextId + 2] redTy (forall_mem_1 hP3.2.1) hRedPos
      have hP5 := stepInv_pushFresh hP4.1 nil_void s!"{nd.name}_invsum" (.lut (.lut .inverse)) #[st.nextId + 3] redTy (forall_mem_1 hP4.2.1) hRedPos
      exact stepInv_pushSingleOut_finish hk hwf hP5.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 4]
        (forall_mem_2 (hP5.2.2 _ (hP4.2.2 _ hP3.2.1)) hP5.2.1)
    · clear hStep2; cases except_pure_ok hStep3
      have hP4 := stepInv_pushFresh hP3.1 nil_void s!"{nd.name}_invsum" (.reduce .invSum redAxes true 0) #[st.nextId + 2] redTy (forall_mem_1 hP3.2.1) hRedPos
      exact stepInv_pushSingleOut_finish hk hwf hP4.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 3]
        (forall_mem_2 (hP4.2.2 _ hP3.2.1) hP4.2.1)
  | layerNorm _ _ _ _ => rw [hOp] at hAr; exact decomposeLayerNormNode_preserves_inv g allowViewOps hwf hk hInv hOp hAr hStep
  | rmsNorm _ _ _ => exact decomposeRmsNormNode_preserves_inv g allowViewOps hwf hk hInv hOp hStep
  | split axis sizes =>
    dsimp -zeta only [decomposeNode] at hStep; rw [hOp] at hStep; clear hOp
    obtain ⟨hIn1B, hSzNeB, hStep1⟩ := except_ite_throw_2 hStep; clear hStep
    have hSzEq : sizes.size = nd.outputs.size := bne_eq_false_iff_eq.mp hSzNeB
    obtain ⟨xTy, _, hStep2⟩ := except_bind_ok hStep1; clear hStep1
    have hStep3 := (except_ite_throw_ok (except_ite_prop_throw_ok hStep2).2).2; clear hStep2
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    rcases ite_bool_cases hStep3 with ⟨hSz1, hStep4⟩ | ⟨_, hStep4⟩
    · clear hStep3; dsimp -zeta only at hStep4; cases except_pure_ok hStep4
      exact stepInv_finish_alias hk hwf hInv (hSzEq.symm.trans (beq_iff_eq.mp hSz1)) hxDef
    · clear hStep3; dsimp -zeta only at hStep4; cases except_pure_ok (except_ite_throw_ok hStep4).2
      have hSpl := decomposeSplitSlicesAux_preserves g k hk hwf nd.name inps[0]! xTy.shape axis sizes hSzEq
        sizes.size 0 0 st.outNodes st.aliases st.nextId rfl (Nat.zero_le _) hInv hxDef
      exact stepInv_finish_by_idx hk hwf hSpl.1
        (fun _ hv => by rwa [List.take_of_length_le (by rw [Array.length_toList, ← hSzEq]; exact Nat.le_refl _)] at hv)
        (fun idx hIdx => hSpl.2.1 _ (Array.getElem_mem_toList hIdx))

/-- End-to-end `HighOp → CoreOp` `decomposeGraph` SSA `WellFormed`ness preservation theorem!
    Directly proves that for ANY `WellFormed` `HighOp` graph `g` with standard BN/LN output arity,
    if `decomposeGraph g allowViewOps = .ok (g', elided)`, then `g'` is `WellFormed` —
    with ZERO `validateGraph` assumption! -/
theorem decomposeGraph_preserves_wellFormed
    (g : SSAGraph HighOp) (allowViewOps : Bool) (g' : SSAGraph CoreOp) (elided : Nat)
    (hwf : WellFormed g)
    (hArity : ValidHighOpOutputArity g)
    (hok : decomposeGraph g allowViewOps = .ok (g', elided)) :
    WellFormed g' := by
  unfold decomposeGraph at hok
  obtain ⟨finalSt, hF, hok⟩ := except_bind_ok hok
  rcases Prod.mk.inj (except_pure_ok hok) with ⟨rfl, _⟩
  let initSt : DecomposeState :=
    { outNodes := Array.mkEmpty g.nodes.size, aliases := #[], nextId := g.nextValueId, elidedCount := 0 }
  have hInitDef : (decompGraph g initSt.outNodes).allDefinedIds = g.allDefinedIdsBefore 0 := rfl
  have hInitInv : DecompStepInv g 0 [] initSt.outNodes initSt.aliases initSt.nextId :=
    ⟨Nat.le_refl _,
      ⟨hwf.inputsDense, hwf.inputsPositive,
        by have hNd := hwf.uniqueIds; unfold SSAGraph.allDefinedIds at hNd ⊢
           change (g.inputIds ++ [].flatMap IRNode.outputIds).Nodup
           rw [List.flatMap_nil, List.append_nil]; exact (List.nodup_append.mp hNd).1,
        fun _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ hi => False.elim (Nat.not_lt_zero _ hi), nil_void⟩,
      fun _ hv => Or.inl (hInitDef ▸ hv), nil_void, nil_void,
      fun v hv => by rw [lookupAlias_of_not_key initSt.aliases v nil_void, hInitDef]; exact hv⟩
  have hFoldInv : ∀ rem k, k ≤ g.nodes.size → rem = g.nodes.size - k →
      ∀ st finalSt : DecomposeState, DecompStepInv g k [] st.outNodes st.aliases st.nextId →
        (g.nodes.toList.drop k).foldlM (decomposeNode g.inputs allowViewOps) st = .ok finalSt →
        DecompStepInv g g.nodes.size [] finalSt.outNodes finalSt.aliases finalSt.nextId := by
    intro rem; induction rem with
    | zero =>
      intro k hk hrem _ _ hI hF
      obtain rfl := eq_of_le_of_sub_eq_zero hk hrem
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq Array.length_toList)] at hF
      exact (except_pure_ok hF) ▸ hI
    | succ r ih =>
      intro k _ hrem st finalSt hI hF
      have hkLt : k < g.nodes.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hkLt)]; rfl
      rw [hDrop, List.foldlM_cons] at hF
      obtain ⟨stMid, hStep, hF⟩ := except_bind_ok hF
      exact ih (k + 1) hkLt (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) stMid finalSt
        (decomposeNode_preserves_inv g allowViewOps hwf hArity k hkLt st stMid hI hStep) hF
  have hEnd := hFoldInv g.nodes.size 0 (Nat.zero_le _) rfl initSt finalSt hInitInv
    (by rw [List.drop_zero, Array.foldlM_toList]; exact hF)
  refine redirectOutputs_preservesWF (decompGraph g finalSt.outNodes)
    (g.outputs.map (lookupAlias finalSt.aliases)) hEnd.wf fun v hv => ?_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
  exact hEnd.priorCovered o (by unfold SSAGraph.allDefinedIdsBefore; rw [List.take_of_length_le (Nat.le_of_eq Array.length_toList)]; exact hwf.outputsValid o ho)


end Vane.Proofs.BackendPass
