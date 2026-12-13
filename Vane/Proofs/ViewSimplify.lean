module

public import Vane.IR.Passes.ViewSimplify
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.IR
open Vane.Proofs.ProofHelpers

-- 23.6 Functional Equivalence of `ViewSimplify` Rules & Full `viewSimplify` Pass

theorem evalNodes_append {Op α : Type} (sem : OpSemantics Op α)
    (env : Env α) (l1 l2 : List (IRNode Op)) :
    evalNodes sem env (l1 ++ l2) =
    match evalNodes sem env l1 with
    | none => none
    | some env1 => evalNodes sem env1 l2 := by
  induction l1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases evalNode sem env nd with
    | none => rfl
    | some env' => exact ih env'

private theorem evalNode_unary_some {Op α : Type} {sem : OpSemantics Op α} {env env' : Env α}
    {nd : IRNode Op} {inId outId : ValueId} {outTy : TensorType}
    (hIn : nd.inputs.toList = [inId]) (hOut : nd.outputs.toList = [(outId, outTy)])
    (h : evalNode sem env nd = some env') :
    ∃ t res,
      env inId = some t ∧
      sem.evalOp nd.op [t] [outTy] = some [res] ∧
      shapesMatch [(outId, outTy)] [res] = true ∧
      env' = bindOutputs env [(outId, outTy)] [res] := by
  obtain ⟨inVals, res, hlu, hop, hsm, rfl⟩ := evalNode_single_some hOut h
  rw [hIn] at hlu
  cases hx : env inId <;> simp only [lookupAll, hx, Option.some.injEq] at hlu
  · cases hlu
  · subst hlu; exact ⟨_, res, rfl, hop, hsm, rfl⟩

theorem evalNodes_not_mem_preserved {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (env final : Env α) (v : ValueId)
    (hnot : v ∉ nodes.flatMap IRNode.outputIds)
    (hev : evalNodes sem env nodes = some final) :
    final v = env v := by
  induction nodes generalizing env with
  | nil => cases hev; rfl
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
    simp only [evalNodes] at hev
    cases hnd : evalNode sem env nd <;> simp only [hnd] at hev
    · cases hev
    · rename_i env'
      rw [ih env' hnot.2 hev]
      obtain ⟨_, _, _, _, _, rfl⟩ := evalNode_some hnd
      exact bindOutputs_not_mem env nd.outputs.toList _ v fun o ho heq =>
        hnot.1 (List.mem_map.mpr ⟨o, ho, heq⟩)

theorem findFirstNodeMatch_some {Op β : Type} {f : Nat → IRNode Op → Option β}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatch f base xs = some y) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = some y := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    unfold findFirstNodeMatch at h
    cases hf : f base nd <;> simp only [hf] at h
    · obtain ⟨k, hk, hfk⟩ := ih h
      exact ⟨k + 1, Nat.succ_lt_succ hk, by simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.getElem_cons_succ] using hfk⟩
    · cases h; exact ⟨0, Nat.zero_lt_succ _, by simpa only [Nat.add_zero, List.getElem_cons_zero] using hf⟩

theorem findSoleProducerBefore_some {Op : Type} {nodes : List (IRNode Op)}
    {limit : Nat} {targetId : ValueId} {pnd : IRNode Op}
    (h : findSoleProducerBefore nodes limit targetId = some pnd) :
    ∃ j, ∃ (_ : j < limit), ∃ (hjLen : j < nodes.length), ∃ ty : TensorType,
      nodes[j] = pnd ∧ pnd.outputs.toList = [(targetId, ty)] := by
  unfold findSoleProducerBefore at h
  obtain ⟨j, hjTake, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some h)
  have hpred := List.find?_some h
  rcases Nat.lt_min.mp (List.length_take ▸ hjTake) with ⟨hjLim, hjLen⟩
  match hout : pnd.outputs.toList with
  | [(vid, ty)] =>
    simp only [hout, beq_iff_eq] at hpred
    subst hpred
    exact ⟨j, hjLim, hjLen, ty, by simpa only [List.getElem_take] using hget, rfl⟩
  | [] | _ :: _ :: _ => simp only [hout] at hpred; cases hpred

theorem evalNodes_split_at {Op α : Type} {sem : OpSemantics Op α} {env final : Env α}
    {l : List (IRNode Op)} {j : Nat} (hj : j < l.length)
    (h : evalNodes sem env l = some final) :
    ∃ envJ envAfter,
      evalNodes sem env (l.take j) = some envJ ∧
      evalNode sem envJ l[j] = some envAfter ∧
      evalNodes sem envAfter (l.drop (j + 1)) = some final := by
  rw [list_split_at hj, evalNodes_append, evalNodes_append] at h
  cases h1 : evalNodes sem env (l.take j) <;> simp only [h1] at h
  · cases h
  · rename_i envJ
    cases h2 : evalNode sem envJ l[j] <;> simp only [evalNodes, h2] at h
    · cases h
    · exact ⟨envJ, _, rfl, h2, h⟩

theorem evalNodes_producer_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {midId : ValueId} {midTy : TensorType}
    (hJOut : (g.nodes[j]'(Nat.lt_trans hj hidx)).outputs.toList = [(midId, midTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ inVals tmid,
      lookupAll envIdx (g.nodes[j]'(Nat.lt_trans hj hidx)).inputs.toList = some inVals ∧
      envIdx midId = some tmid ∧
      sem.evalOp (g.nodes[j]'(Nat.lt_trans hj hidx)).op inVals [midTy] = some [tmid] := by
  have hjSz : j < g.nodes.size := Nat.lt_trans hj hidx
  have hjTake : j < (g.nodes.toList.take idx).length := by
    rw [List.length_take, Array.length_toList]; exact Nat.lt_min.mpr ⟨hj, hjSz⟩
  obtain ⟨envJ, _, _, hevJNd, hevMid⟩ := evalNodes_split_at hjTake hevPre
  rw [List.getElem_take] at hevJNd
  obtain ⟨inVals, tmid, hlu, hopJ, _, rfl⟩ := evalNode_single_some hJOut hevJNd
  have hmidDefJ : midId ∈ (g.nodes[j]'hjSz).outputIds := by
    unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..
  have hEnvMid : envIdx midId = some tmid := by
    rw [evalNodes_not_mem_preserved sem _ _ _ midId
      (wellFormed_not_in_take_drop hwf (mem_allDefinedIdsBefore_of_output (Nat.lt_succ_self j) hjSz hmidDefJ)) hevMid]
    simp only [bindOutputs, Env.set, beq_self_eq_true, ↓reduceIte]
  have hAgreeIns : ∀ v ∈ (g.nodes[j]'hjSz).inputs.toList, envIdx v = envJ v := fun v hv => by
    have hvBeforeJ := hwf.defBeforeUse j hjSz v hv
    have hvNeMid := wellFormed_before_ne_output hwf (Nat.le_refl j) hjSz hvBeforeJ hmidDefJ
    rw [evalNodes_not_mem_preserved sem _ _ _ v
      (wellFormed_not_in_take_drop hwf (allDefinedIdsBefore_mono (Nat.le_succ j) hvBeforeJ)) hevMid]
    simp only [bindOutputs, Env.set, beq_eq_false_iff_ne.mpr hvNeMid, Bool.false_eq_true, ↓reduceIte]
  exact ⟨inVals, tmid, (lookupAll_congr hAgreeIns).trans hlu, hEnvMid, hopJ⟩

-- Shared list, environment & SSA well-formedness helpers

private theorem lookupAll_map {α : Type} {env1 env2 : Env α} {f : ValueId → ValueId}
    (hrel : ∀ v, env2 (f v) = env1 v) (ids : List ValueId) :
    lookupAll env2 (ids.map f) = lookupAll env1 ids := by
  induction ids with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lookupAll, hrel, ih]

private theorem wellFormed_output_node_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j j' : Nat} (hj : j < g.nodes.size) (hj' : j' < g.nodes.size) {v : ValueId}
    (hv : v ∈ g.nodes[j].outputIds) (hv' : v ∈ g.nodes[j'].outputIds) : j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (mem_drop_outputIds (Nat.le_refl j') hj' hv')
      (wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output hlt hj hv))
  · exact heq
  · exact absurd (mem_drop_outputIds (Nat.le_refl j) hj hv)
      (wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output hgt hj' hv'))

private theorem inputShapesMatch_get {α : Type} {env : Env α}
    {inps : List (ValueId × String × TensorType)}
    (hm : inputShapesMatch env inps = true) :
    ∀ e ∈ inps, ∃ t, env e.1 = some t ∧ t.shape = e.2.2.shape.toList := by
  induction inps with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    unfold inputShapesMatch at hm
    cases henv : env hd.1 <;> simp only [henv, Bool.and_eq_true, beq_iff_eq] at hm
    · cases hm
    · rename_i t
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨t, henv, hm.1⟩
      · exact ih hm.2 e htl

private theorem shapesMatch_bind_spec {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (hsm : shapesMatch os ts = true) (hnd : (os.map Prod.fst).Nodup) :
    ∀ o ∈ os, ∃ t, bindOutputs env os ts o.1 = some t ∧ t.shape = o.2.shape.toList := by
  induction os generalizing env ts with
  | nil => intro o ho; cases ho
  | cons hd tl ih =>
    cases ts with
    | nil => cases hsm
    | cons t rest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro o ho
      rcases List.mem_cons.mp ho with rfl | htl
      · refine ⟨t, ?_, hsm.1⟩
        simp only [bindOutputs]
        rw [bindOutputs_not_mem (Env.set env o.1 t) tl rest o.1
          (fun x hx heq => hnd.1 (List.mem_map.mpr ⟨x, hx, heq⟩))]
        simp only [Env.set, beq_self_eq_true, ↓reduceIte]
      · exact ih (Env.set env hd.1 t) rest hsm.2 hnd.2 o htl

private theorem valueType_unique_inputs {Op : Type} {g : SSAGraph Op}
    {v : ValueId} {ty : TensorType}
    (h : g.valueType? v = some ty) :
    (∃ e ∈ g.inputs.toList, e.1 = v ∧ e.2.2 = ty) ∨
    (∃ nd ∈ g.nodes.toList, ∃ o ∈ nd.outputs.toList, o.1 = v ∧ o.2 = ty) := by
  unfold SSAGraph.valueType? at h
  cases hfind : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    simp only [hfind, Option.some.injEq] at h
    exact Or.inl ⟨e, Array.mem_def.mp (Array.mem_of_find?_eq_some hfind),
      beq_iff_eq.mp (Array.find?_some (p := fun e : ValueId × String × TensorType => e.1 == v) hfind), h⟩
  | none =>
    simp only [hfind] at h
    rw [← Array.findSome?_toList] at h
    obtain ⟨nd, hnd, hmap⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨o, hofind, rfl⟩ := Option.map_eq_some_iff.mp hmap
    exact Or.inr ⟨nd, hnd, o, Array.mem_def.mp (Array.mem_of_find?_eq_some hofind),
      beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hofind), rfl⟩

private theorem evalNodes_value_shape {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envK : Env α} {k : Nat} (_hk : k ≤ g.nodes.size)
    (hInMatch : inputShapesMatch env g.inputs.toList = true)
    (hev : evalNodes sem env (g.nodes.toList.take k) = some envK)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hvDef : v ∈ g.allDefinedIdsBefore k)
    (hvTy : g.valueType? v = some ty)
    (hvVal : envK v = some t) :
    t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0 := by
  have hnodupBefore : (g.allDefinedIdsBefore k).Nodup :=
    (List.nodup_append.mp (allDefinedIds_split g k ▸ hwf.uniqueIds)).1
  unfold SSAGraph.allDefinedIdsBefore at hvDef hnodupBefore
  rcases List.mem_append.mp hvDef with hvIn | hvNode
  · obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hvIn
    have hnotNodes : e.1 ∉ (g.nodes.toList.take k).flatMap IRNode.outputIds :=
      nodup_append_disjoint hnodupBefore e.1 hvIn
    rw [evalNodes_not_mem_preserved sem _ env envK e.1 hnotNodes hev] at hvVal
    obtain ⟨t0, ht0, ht0Sh⟩ := inputShapesMatch_get hInMatch e heMem
    obtain rfl := some_eq_of_eq_some ht0 hvVal
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp heMem
    have h1 : i1 < g.inputs.size := Array.length_toList ▸ hi1
    have htyEq : ty = e.2.2 := by
      rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, rfl⟩ | ⟨nd, hndMem, o, hoMem, hoId, _⟩
      · obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp he'Mem
        have h2 : i2 < g.inputs.size := Array.length_toList ▸ hi2
        have hEqIdx : i1 = i2 := by
          have he1 : g.inputs[i1].1 = e.1 := congrArg Prod.fst hi1Eq
          have he2 : g.inputs[i2].1 = e'.1 := congrArg Prod.fst hi2Eq
          exact ((hwf.inputsDense i1 h1).symm.trans he1).trans
            (((hwf.inputsDense i2 h2).symm.trans he2).trans he'Id).symm
        subst hEqIdx
        exact congrArg (fun x => x.2.2) (hi2Eq.symm.trans hi1Eq)
      · exact absurd (List.mem_flatMap.mpr ⟨nd, hndMem, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩)
          (nodup_append_disjoint hwf.uniqueIds e.1 hvIn)
    subst htyEq
    refine ⟨ht0Sh, ht0Sh ▸ ((Array.getElem_toList (xs := g.inputs) (i := i1) hi1).symm.trans hi1Eq) ▸ hwf.inputsPositive i1 h1⟩
  · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNode
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndMem
    rcases Nat.lt_min.mp (List.length_take ▸ hjTake) with ⟨_, hjSz'⟩
    have hjSz : j < g.nodes.size := Array.length_toList ▸ hjSz'
    have hjNode : g.nodes[j] = nd := by simpa only [List.getElem_take, Array.getElem_toList] using hjEq
    obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
    obtain ⟨envJ, envAfterJ, _, hevNd, hevPost⟩ := evalNodes_split_at hjTake hev
    rw [hjEq] at hevNd
    have hndFlat : ((g.nodes.toList.take k).flatMap IRNode.outputIds).Nodup :=
      (List.nodup_append.mp hnodupBefore).2.1
    rw [list_split_at hjTake, hjEq, List.flatMap_append, List.flatMap_append] at hndFlat
    have hnotPost : v ∉ ((g.nodes.toList.take k).drop (j + 1)).flatMap IRNode.outputIds :=
      nodup_append_disjoint hndFlat v (List.mem_append_right _ (by simpa only [List.flatMap_singleton] using hvOut))
    have hndOut : (nd.outputs.toList.map Prod.fst).Nodup := by
      simpa only [IRNode.outputIds, List.flatMap_singleton] using (List.nodup_append.mp (List.nodup_append.mp hndFlat).1).2.1
    rw [evalNodes_not_mem_preserved sem _ envAfterJ envK v hnotPost hevPost] at hvVal
    obtain ⟨_, outVals, _, _, hsm, rfl⟩ := evalNode_some hevNd
    obtain ⟨t0, ht0, ht0Sh⟩ := shapesMatch_bind_spec envJ nd.outputs.toList outVals hsm hndOut o hoMem
    rw [hoId] at ht0
    obtain rfl := some_eq_of_eq_some ht0 hvVal
    have htyEq : ty = o.2 := by
      rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, _⟩ | ⟨nd', hnd'Mem, o', ho'Mem, ho'Id, rfl⟩
      · exact absurd hvNode (nodup_append_disjoint hnodupBefore v (List.mem_map.mpr ⟨e', he'Mem, he'Id⟩))
      · obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
        have hj'Sz : j' < g.nodes.size := Array.length_toList ▸ hj'
        have hj'Node : g.nodes[j'] = nd' := (Array.getElem_toList (xs := g.nodes) (i := j') hj').symm.trans hj'Eq
        have hjEqJ' : j = j' := wellFormed_output_node_unique hwf hjSz hj'Sz
          (hjNode.symm ▸ hvOut) (hj'Node.symm ▸ List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩)
        subst hjEqJ'
        have hndEq : nd' = nd := hj'Node.symm.trans hjNode
        subst hndEq
        obtain ⟨m1, hm1, hm1Eq⟩ := List.mem_iff_getElem.mp hoMem
        obtain ⟨m2, hm2, hm2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
        have hmEq : m1 = m2 := list_nodup_getElem_inj hndOut
          (by rw [List.length_map]; exact hm1) (by rw [List.length_map]; exact hm2)
          (by simp only [List.getElem_map]; rw [hm1Eq, hm2Eq, hoId, ho'Id])
        subst hmEq
        exact congrArg Prod.snd (hm2Eq.symm.trans hm1Eq)
    subst htyEq
    exact ⟨ht0Sh, ht0Sh ▸ hwf.nodeOutputsPositive j hjSz o (hjNode.symm ▸ hoMem)⟩

-- General well-formedness & semantic preservation for `eliminateUnaryIdentityNode`

private theorem eliminateUnaryIdentityNode_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId]) (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)]) :
    WellFormed (eliminateUnaryIdentityNode g idx inId outId) := by
  let g' := eliminateUnaryIdentityNode g idx inId outId
  let subst : ValueId → ValueId := fun v => if v == outId then inId else v
  have hinDef : inId ∈ g.allDefinedIdsBefore idx :=
    hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
  have houtDefIdx : g.nodes[idx].outputIds = [outId] := by unfold IRNode.outputIds; rw [hOut]; rfl
  have hsubErase : (g.nodes.toList.eraseIdx idx).Sublist g.nodes.toList := List.eraseIdx_sublist _ idx
  have houtIdsMap : ∀ (f : ValueId → ValueId) (l : List (IRNode Op)),
      (l.map fun nd => { nd with inputs := nd.inputs.map f }).flatMap IRNode.outputIds =
      l.flatMap IRNode.outputIds := fun _ _ => List.flatMap_map ..
  have hidxLe : idx ≤ g.nodes.toList.length := Array.length_toList.symm ▸ Nat.le_of_lt hidx
  have htakeErase : ∀ k ≤ idx, (g.nodes.toList.eraseIdx idx).take k = g.nodes.toList.take k := fun k hk => by
    rw [List.eraseIdx_eq_take_drop_succ,
        List.take_append_of_le_length (by rw [List.length_take, Nat.min_eq_left hidxLe]; exact hk),
        List.take_take, Nat.min_eq_left hk]
  have htakeEraseGe : ∀ k, idx ≤ k →
      ((g.nodes.toList.eraseIdx idx).take k).flatMap IRNode.outputIds =
      (g.nodes.toList.take idx).flatMap IRNode.outputIds ++
      ((g.nodes.toList.drop (idx + 1)).take (k - idx)).flatMap IRNode.outputIds := fun k hk => by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append, List.length_take,
        Nat.min_eq_left hidxLe, List.take_take, Nat.min_eq_right hk, List.flatMap_append]
  have hbeforeG' : ∀ k, g'.allDefinedIdsBefore k =
      g.inputIds ++ ((g.nodes.toList.eraseIdx idx).take k).flatMap IRNode.outputIds := fun k => by
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds; dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, ← List.map_take, houtIdsMap]
  have hinDefGe : ∀ k, idx ≤ k → inId ∈ g'.allDefinedIdsBefore k := fun k hk => by
    rw [hbeforeG', htakeEraseGe k hk]
    exact (List.mem_append.mp hinDef).elim (List.mem_append_left _) (fun h2 => List.mem_append_right _ (List.mem_append_left _ h2))
  have hAllIdsBeforeGe : ∀ k, idx ≤ k → ∀ v, v ∈ g.allDefinedIdsBefore (k + 1) → v ≠ outId → v ∈ g'.allDefinedIdsBefore k := by
    intro k hk v hv hne; rw [hbeforeG', htakeEraseGe k hk]
    have hsplitK : g.nodes.toList.take (k + 1) =
        g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k - idx) := by
      have hlt : idx < (g.nodes.toList.take (k + 1)).length := by
        rw [List.length_take, Array.length_toList]; exact Nat.lt_min.mpr ⟨Nat.lt_succ_of_le hk, hidx⟩
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ_of_le hk), List.getElem_take,
             Array.getElem_toList, List.drop_take, Nat.succ_sub_succ] using list_split_at hlt
    unfold SSAGraph.allDefinedIdsBefore at hv
    rw [hsplitK, List.flatMap_append, List.flatMap_append] at hv
    simp only [List.mem_append, List.flatMap_singleton, houtDefIdx, List.mem_singleton] at hv ⊢
    rcases hv with hvIn | ((hvPre | hvMid) | hvPost)
    · exact Or.inl hvIn
    · exact Or.inr (Or.inl hvPre)
    · exact absurd hvMid hne
    · exact Or.inr (Or.inr hvPost)
  have hlenE : (g.nodes.toList.eraseIdx idx).length = g.nodes.size - 1 := by
    rw [List.length_eraseIdx_of_lt (Array.length_toList.symm ▸ hidx), Array.length_toList]
  have hszG' : g'.nodes.size = g.nodes.size - 1 := by
    dsimp only [g', eliminateUnaryIdentityNode]; rw [List.size_toArray, List.length_map, hlenE]
  have hndAt : ∀ k (hk : k < g'.nodes.size),
      g'.nodes[k] = { (g.nodes.toList.eraseIdx idx)[k]'(by rw [hlenE, ← hszG']; exact hk) with
        inputs := ((g.nodes.toList.eraseIdx idx)[k]'(by rw [hlenE, ← hszG']; exact hk)).inputs.map subst } := fun k hk => by
    simp only [g', eliminateUnaryIdentityNode, subst, List.getElem_toArray, List.getElem_map]
  have hposSz : 0 < g.nodes.size := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_, ?_⟩
  · unfold SSAGraph.allDefinedIds SSAGraph.inputIds; dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, houtIdsMap]
    exact List.Nodup.sublist (List.Sublist.append (List.Sublist.refl _) (sublist_flatMap IRNode.outputIds hsubErase)) hwf.uniqueIds
  · intro k hk v hv; rw [hndAt k hk] at hv; simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwIn, rfl⟩ := hv
    by_cases hlt : k < idx
    · rw [List.getElem_eraseIdx_of_lt _ hlt] at hwIn
      have hwBefore := hwf.defBeforeUse k (Nat.lt_trans hlt hidx) w hwIn
      have hwNe := wellFormed_before_ne_output hwf (Nat.le_of_lt hlt) hidx hwBefore (by rw [houtDefIdx]; exact List.mem_cons_self ..)
      simp only [subst, beq_iff_eq, hwNe, ↓reduceIte]
      change w ∈ g'.allDefinedIdsBefore k; rw [hbeforeG', htakeErase k (Nat.le_of_lt hlt)]; exact hwBefore
    · have hge := Nat.le_of_not_lt hlt; rw [List.getElem_eraseIdx_of_ge _ hge] at hwIn
      have hwBefore := hwf.defBeforeUse (k + 1) (Nat.add_lt_of_lt_sub (hszG' ▸ hk)) w hwIn
      by_cases hwEq : w = outId
      · simp only [subst, hwEq, beq_self_eq_true, ↓reduceIte]; exact hinDefGe k hge
      · simp only [subst, beq_iff_eq, hwEq, ↓reduceIte]; exact hAllIdsBeforeGe k hge w hwBefore hwEq
  · intro k hk o ho d hd
    have hkLen : k < (g.nodes.toList.eraseIdx idx).length := by rw [hlenE, ← hszG']; exact hk
    rw [hndAt k hk] at ho
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (hsubErase.subset (List.getElem_mem hkLen))
    exact hwf.nodeOutputsPositive j (Array.length_toList ▸ hj) o (((Array.getElem_toList (xs := g.nodes) (i := j) hj).symm.trans hjEq) ▸ ho) d hd
  · intro v hv; dsimp only [g', eliminateUnaryIdentityNode] at hv; simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwOut, rfl⟩ := hv
    change (if (w == outId) = true then inId else w) ∈ g'.allDefinedIds; rw [allDefinedIds_eq_before_size g']
    by_cases hwEq : w = outId
    · simp only [hwEq, beq_self_eq_true, ↓reduceIte, hszG']; exact hinDefGe (g.nodes.size - 1) (Nat.le_sub_one_of_lt hidx)
    · simp only [beq_iff_eq, hwEq, ↓reduceIte]
      exact hAllIdsBeforeGe g'.nodes.size (hszG'.symm ▸ Nat.le_sub_one_of_lt hidx) w
        (by rw [hszG', Nat.sub_add_cancel hposSz, ← allDefinedIds_eq_before_size]; exact hwf.outputsValid w hwOut) hwEq

private theorem evalNodes_subst_equiv {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (inId outId : ValueId) (env1 env2 final1 : Env α)
    (hnotIn : inId ∉ nodes.flatMap IRNode.outputIds) (hnotOut : outId ∉ nodes.flatMap IRNode.outputIds)
    (hrel : ∀ v, env2 (if v == outId then inId else v) = env1 v) (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2,
      evalNodes sem env2 (nodes.map fun nd =>
        { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) = some final2 ∧
      ∀ v, final2 (if v == outId then inId else v) = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil => cases hev; exact ⟨env2, rfl, hrel⟩
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnotIn hnotOut
    simp only [evalNodes, List.map_cons] at hev ⊢
    cases hnd : evalNode sem env1 nd <;> simp only [hnd] at hev
    · cases hev
    · obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_some hnd
      have hnd2 : evalNode sem env2 { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) } =
          some (bindOutputs env2 nd.outputs.toList outVals) := by
        unfold evalNode; dsimp only; rw [Array.toList_map, lookupAll_map hrel, hlu]; simp only [hop, hsm, ↓reduceIte]
      rw [hnd2]; dsimp only
      refine ih _ _ hnotIn.2 hnotOut.2 (fun v => ?_) hev
      by_cases hvOut : v = outId
      · simp only [hvOut, beq_self_eq_true, ↓reduceIte]
        rw [bindOutputs_not_mem env2 nd.outputs.toList outVals inId (fun o ho heq => hnotIn.1 (List.mem_map.mpr ⟨o, ho, heq⟩)),
            bindOutputs_not_mem env1 nd.outputs.toList outVals outId (fun o ho heq => hnotOut.1 (List.mem_map.mpr ⟨o, ho, heq⟩))]
        simpa only [beq_self_eq_true, ↓reduceIte] using hrel outId
      · simp only [beq_iff_eq, hvOut, ↓reduceIte]
        exact bindOutputs_agree env1 env2 nd.outputs.toList outVals v (by simpa only [beq_iff_eq, hvOut, ↓reduceIte] using hrel v)

private theorem eliminateUnaryIdentityNode_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId]) (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (hid : ∀ (envIdx : Env α) (t res : TensorVal α),
      (∀ (ty : TensorType), g.valueType? inId = some ty → t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0) →
      envIdx inId = some t → sem.evalOp g.nodes[idx].op [t] [outTy] = some [res] → res = t) :
    SemRefines sem g (eliminateUnaryIdentityNode g idx inId outId) := by
  refine semRefines_of_same_inputs rfl fun env final1 hInMatch hev => ?_
  obtain ⟨envIdx, envAfter, hevPre, hevNd, hevPost⟩ := evalNodes_split_at (Array.length_toList.symm ▸ hidx) hev
  obtain ⟨t, res, hlu, hop, _, rfl⟩ := evalNode_unary_some hIn hOut hevNd
  have hinDef := hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
  have houtDef : outId ∈ g.nodes[idx].outputIds := by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..
  have hresEq : res = t := hid envIdx t res
    (fun ty hty => evalNodes_value_shape sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hinDef hty hlu) hlu hop
  subst hresEq
  have hrel : ∀ v, envIdx (if v == outId then inId else v) = bindOutputs envIdx [(outId, outTy)] [res] v := fun v => by
    simp only [bindOutputs, Env.set]
    cases (v == outId) <;> simp only [Bool.false_eq_true, ↓reduceIte, hlu]
  have hpreEq : (g.nodes.toList.take idx).map (fun nd =>
      { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) = g.nodes.toList.take idx := by
    refine List.ext_getElem (List.length_map ..) fun k _ hk2 => ?_
    have hkIdx : k < idx := (Nat.lt_min.mp (List.length_take ▸ hk2)).1
    simp only [List.getElem_map, List.getElem_take, Array.getElem_toList]
    cases hndK : g.nodes[k] with
    | mk nm op inps outs =>
      simp only [IRNode.mk.injEq, true_and, and_true]
      refine Array.ext Array.size_map fun m _ hm2 => ?_
      simp only [Array.getElem_map]
      have hneOut := wellFormed_before_ne_output hwf (Nat.le_of_lt hkIdx) hidx
        (hwf.defBeforeUse k (Nat.lt_trans hkIdx hidx) inps[m] (by rw [hndK]; exact Array.getElem_mem_toList hm2)) houtDef
      simp only [beq_eq_false_iff_ne.mpr hneOut, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨final2, hevPost2, hfinalRel⟩ :=
    evalNodes_subst_equiv sem (g.nodes.toList.drop (idx + 1)) inId outId
      (bindOutputs envIdx [(outId, outTy)] [res]) envIdx final1
      (wellFormed_not_in_drop hwf (allDefinedIdsBefore_mono (Nat.le_succ idx) hinDef))
      (wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output (Nat.lt_succ_self idx) hidx houtDef)) hrel hevPost
  refine ⟨final2, ?_, by dsimp only [eliminateUnaryIdentityNode]; rw [Array.toList_map, lookupAll_map hfinalRel]⟩
  dsimp only [eliminateUnaryIdentityNode]
  rw [List.toList_toArray, List.eraseIdx_eq_take_drop_succ, List.map_append, hpreEq, evalNodes_append, hevPre]; exact hevPost2

-- General well-formedness & semantic preservation for `rewriteUnaryNodeInPlace`

private theorem rewriteUnaryNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInId : ValueId)
    (hnewDef : newInId ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteUnaryNodeInPlace g idx newOp newInId) :=
  modifyNode_preservesWF hwf (fun nd => { nd with op := newOp, inputs := #[newInId] }) (fun _ => rfl)
    fun _ _ hv => (List.mem_singleton.mp hv) ▸ hnewDef

private theorem rewriteUnaryNodeInPlace_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g)
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {xId midId outId : ValueId} {midTy outTy : TensorType}
    (hJIn : g.nodes[j].inputs.toList = [xId])
    (hJOut : g.nodes[j].outputs.toList = [(midId, midTy)])
    (hIIn : g.nodes[idx].inputs.toList = [midId])
    (hIOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (newOp : Op)
    (hcomp : ∀ (tx tmid tout : TensorVal α),
      sem.evalOp g.nodes[j].op [tx] [midTy] = some [tmid] →
      sem.evalOp g.nodes[idx].op [tmid] [outTy] = some [tout] →
      sem.evalOp newOp [tx] [outTy] = some [tout]) :
    SemRefines sem g (rewriteUnaryNodeInPlace g idx newOp xId) := by
  refine semRefines_of_same_inputs rfl fun env final1 _ hev => ?_
  obtain ⟨envIdx, envAfter, hevPre, hevI, hevPost⟩ := evalNodes_split_at (Array.length_toList.symm ▸ hidx) hev
  obtain ⟨inVals, tmid, hluJ, hEnvMid, hopJ⟩ := evalNodes_producer_at_j sem hwf hj hidx hJOut hevPre
  rw [hJIn] at hluJ
  cases hEnvX : envIdx xId <;> simp only [lookupAll, hEnvX, Option.some.injEq] at hluJ
  · cases hluJ
  · rename_i tx; subst hluJ
    obtain ⟨tmid', tout, hluMid, hopI, hsmI, rfl⟩ := evalNode_unary_some hIIn hIOut hevI
    obtain rfl := some_eq_of_eq_some hEnvMid hluMid
    have hopNew := hcomp tx tmid tout hopJ hopI
    have hevNew : evalNode sem envIdx { g.nodes[idx] with op := newOp, inputs := #[xId] } =
        some (bindOutputs envIdx [(outId, outTy)] [tout]) := by
      unfold evalNode
      rw [hIOut]
      simp only [lookupAll, hEnvX, List.map_cons, List.map_nil, hopNew, hsmI, ↓reduceIte]
    refine ⟨final1, ?_, rfl⟩
    dsimp only [rewriteUnaryNodeInPlace]
    rw [array_toList_modify_split hidx, evalNodes_append, evalNodes_append, hevPre]
    simp only [evalNodes, hevNew, hevPost]

-- Combined soundness combinators for individual `ViewSimplify` rules

private theorem rule_sound_of_both {Op α : Type} {sem : OpSemantics Op α} {r : RewriteRule Op}
    (h : ∀ g g', WellFormed g → r.apply g = some g' → WellFormed g' ∧ SemRefines sem g g') :
    r.PreservesWF ∧ r.PreservesSem sem :=
  ⟨fun g g' hwf ha => (h g g' hwf ha).1, fun g g' hwf ha => (h g g' hwf ha).2⟩

private theorem eliminateUnaryIdentityNode_sound {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (hid : ∀ (envIdx : Env α) (t res : TensorVal α),
      (∀ (ty : TensorType), g.valueType? inId = some ty → t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0) →
      envIdx inId = some t →
      sem.evalOp g.nodes[idx].op [t] [outTy] = some [res] →
      res = t) :
    WellFormed (eliminateUnaryIdentityNode g idx inId outId) ∧
    SemRefines sem g (eliminateUnaryIdentityNode g idx inId outId) :=
  ⟨eliminateUnaryIdentityNode_preservesWF hwf hidx hIn hOut,
   eliminateUnaryIdentityNode_preservesSem sem hwf hidx hIn hOut hid⟩

private theorem rewriteUnaryChain_sound {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {pnd : IRNode Op} {xId midId outId : ValueId} {outTy : TensorType}
    (hfp : findSoleProducerBefore g.nodes.toList idx midId = some pnd)
    (hJIn : pnd.inputs.toList = [xId])
    (hIIn : g.nodes[idx].inputs.toList = [midId])
    (hIOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (newOp : Op)
    (hcomp : ∀ (midTy : TensorType) (tx tmid tout : TensorVal α),
      sem.evalOp pnd.op [tx] [midTy] = some [tmid] →
      sem.evalOp g.nodes[idx].op [tmid] [outTy] = some [tout] →
      sem.evalOp newOp [tx] [outTy] = some [tout]) :
    WellFormed (rewriteUnaryNodeInPlace g idx newOp xId) ∧
    SemRefines sem g (rewriteUnaryNodeInPlace g idx newOp xId) := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
  have hgetJ' : g.nodes[j]'hjSz = pnd := hgetJ
  have hJIn' : (g.nodes[j]'hjSz).inputs.toList = [xId] := hgetJ'.symm ▸ hJIn
  have hxDef : xId ∈ g.allDefinedIdsBefore idx :=
    allDefinedIdsBefore_mono (Nat.le_of_lt hjLt)
      (hwf.defBeforeUse j hjSz xId (by rw [hJIn']; exact List.mem_cons_self ..))
  exact ⟨rewriteUnaryNodeInPlace_preservesWF hwf hidx newOp xId hxDef,
    rewriteUnaryNodeInPlace_preservesSem sem hwf hjLt hidx hJIn' (hgetJ'.symm ▸ hJOut) hIIn hIOut newOp
      (fun tx tmid tout hopJ hopI => hcomp midTy tx tmid tout (hgetJ' ▸ hopJ) hopI)⟩

private theorem findFirstNodeMatch_zero_arr {Op β : Type} {f : Nat → IRNode Op → Option β}
    {nodes : Array (IRNode Op)} {y : β}
    (h : findFirstNodeMatch f 0 nodes.toList = some y) :
    ∃ idx, ∃ (hidx : idx < nodes.size), f idx (nodes[idx]'hidx) = some y := by
  obtain ⟨idx, hidx, hf⟩ := findFirstNodeMatch_some h
  exact ⟨idx, Array.length_toList ▸ hidx, by rwa [Nat.zero_add, Array.getElem_toList] at hf⟩

private theorem option_map_singleton_some {α : Type} {o : Option α} {x : α}
    (h : Option.map (fun r => [r]) o = some [x]) : o = some x := by
  cases o with
  | none => cases h
  | some r => cases h; rfl

private theorem none_ne_some {α : Type} {a : α} (h : (none : Option α) = some a) : False := by
  cases h

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeId`
    (`Transpose(x, idPerm)` with rank matching `inTy` → `x`). -/
theorem evalGraph_viewSimplify_transpose_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeId (Op := Op)).PreservesWF ∧ (ruleTransposeId (Op := Op)).PreservesSem sem :=
  rule_sound_of_both fun g g' hwf happ => by
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_zero_arr happ
    clear happ
    generalize hCore : HasCoreOps.asCore? (g.nodes[idx]'hidx).op = c at hmatch
    generalize hIn : (g.nodes[idx]'hidx).inputs.toList = ins at hmatch
    generalize hOut : (g.nodes[idx]'hidx).outputs.toList = outs at hmatch
    cases c with
    | none => exact (none_ne_some hmatch).elim
    | some cop =>
      cases cop with
      | transpose perm =>
        rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        dsimp only at hmatch
        cases hty : g.valueType? inId with
        | none => rw [hty] at hmatch; exact (none_ne_some hmatch).elim
        | some inTy =>
          rw [hty] at hmatch; dsimp only at hmatch
          obtain ⟨hCond, hEq⟩ := option_ite_some_none hmatch
          cases hEq
          refine eliminateUnaryIdentityNode_sound sem hwf hidx hIn hOut fun _ t res _ _ hop => ?_
          rw [hlaw.transpose_law g.nodes[idx].op perm t outTy hCore] at hop
          have hr := option_map_singleton_some hop
          have hlen : perm.size = t.shape.length ∧ ∀ d ∈ t.shape, d > 0 := by
            unfold evalTranspose at hr; obtain ⟨hc, _⟩ := option_ite_some_none hr
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨hc.1.2, (list_all_pos_iff t.shape).mp hc.2⟩
          have hpEq : perm = idPerm t.shape.length :=
            hlen.1 ▸ (isIdentityPerm_iff perm).mp (Bool.and_eq_true _ _ ▸ hCond).1
          rw [hpEq, evalTranspose_id t hlen.2, Option.some.injEq] at hr; exact hr.symm
      | _ => exact (none_ne_some hmatch).elim

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeCompose`
    (`Transpose(Transpose(x, p1), p2) → Transpose(x, composePerm p1 p2)`). -/
theorem evalGraph_viewSimplify_transpose_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeCompose (Op := Op)).PreservesWF ∧ (ruleTransposeCompose (Op := Op)).PreservesSem sem :=
  rule_sound_of_both fun g g' hwf happ => by
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_zero_arr happ
    clear happ
    generalize hCore2 : HasCoreOps.asCore? (g.nodes[idx]'hidx).op = c2 at hmatch
    generalize hIIn : (g.nodes[idx]'hidx).inputs.toList = ins2 at hmatch
    generalize hIOut : (g.nodes[idx]'hidx).outputs.toList = outs2 at hmatch
    cases c2 with
    | none => exact (none_ne_some hmatch).elim
    | some cop2 =>
      cases cop2 with
      | transpose p2 =>
        rcases ins2 with _ | ⟨midId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        rcases outs2 with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        dsimp only at hmatch
        cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
        | none => rw [hfp] at hmatch; exact (none_ne_some hmatch).elim
        | some pnd =>
          rw [hfp] at hmatch; dsimp only at hmatch
          generalize hCore1 : HasCoreOps.asCore? pnd.op = c1 at hmatch
          generalize hJIn : pnd.inputs.toList = ins1 at hmatch
          cases c1 with
          | none => exact (none_ne_some hmatch).elim
          | some cop1 =>
            cases cop1 with
            | transpose p1 =>
              rcases ins1 with _ | ⟨xId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
              obtain ⟨hcond, hEq⟩ := option_ite_some_none hmatch
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond; cases hEq
              refine rewriteUnaryChain_sound sem hwf hidx hfp hJIn hIIn hIOut _ fun midTy tx tmid tout hopJ hopI => ?_
              rw [hlaw.transpose_law pnd.op p1 tx midTy hCore1] at hopJ
              rw [hlaw.transpose_law g.nodes[idx].op p2 tmid outTy hCore2] at hopI
              rw [hlaw.transpose_law _ (composePerm p1 p2) tx outTy (HasCoreOps.asCore_ofCore _)]
              have hr1 := option_map_singleton_some hopJ
              have hr2 := option_map_singleton_some hopI
              rw [← evalTranspose_compose p1 p2 tx tmid
                ((isValidPerm_iff p1).mp hcond.1.1) ((isValidPerm_iff p2).mp hcond.1.2) hcond.2 hr1, hr2]; rfl
            | _ => exact (none_ne_some hmatch).elim
      | _ => exact (none_ne_some hmatch).elim

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeId` (`Reshape(x, inShape) → x`). -/
theorem evalGraph_viewSimplify_reshape_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeId (Op := Op)).PreservesWF ∧ (ruleReshapeId (Op := Op)).PreservesSem sem :=
  rule_sound_of_both fun g g' hwf happ => by
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_zero_arr happ
    clear happ
    generalize hCore : HasCoreOps.asCore? (g.nodes[idx]'hidx).op = c at hmatch
    generalize hIn : (g.nodes[idx]'hidx).inputs.toList = ins at hmatch
    generalize hOut : (g.nodes[idx]'hidx).outputs.toList = outs at hmatch
    cases c with
    | none => exact (none_ne_some hmatch).elim
    | some cop =>
      cases cop with
      | reshape targetShape =>
        rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        dsimp only at hmatch
        cases hty : g.valueType? inId with
        | none => rw [hty] at hmatch; exact (none_ne_some hmatch).elim
        | some inTy =>
          rw [hty] at hmatch; dsimp only at hmatch
          obtain ⟨hshEq, hEq⟩ := option_ite_some_none hmatch
          cases hEq
          refine eliminateUnaryIdentityNode_sound sem hwf hidx hIn hOut fun _ t res hshape _ hop => ?_
          obtain ⟨htSh, htPos⟩ := hshape inTy hty
          rw [hlaw.reshape_law g.nodes[idx].op targetShape t outTy hCore] at hop
          have hr := option_map_singleton_some hop
          have htarArr : targetShape = t.shape.toArray := by rw [beq_iff_eq.mp hshEq, htSh, Array.toArray_toList]
          rw [htarArr, evalReshape_id t htPos, Option.some.injEq] at hr; exact hr.symm
      | _ => exact (none_ne_some hmatch).elim

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeCompose`
    (`Reshape(Reshape(x, s1), s2) → Reshape(x, s2)`). -/
theorem evalGraph_viewSimplify_reshape_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeCompose (Op := Op)).PreservesWF ∧ (ruleReshapeCompose (Op := Op)).PreservesSem sem :=
  rule_sound_of_both fun g g' hwf happ => by
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_zero_arr happ
    clear happ
    generalize hCore2 : HasCoreOps.asCore? (g.nodes[idx]'hidx).op = c2 at hmatch
    generalize hIIn : (g.nodes[idx]'hidx).inputs.toList = ins2 at hmatch
    generalize hIOut : (g.nodes[idx]'hidx).outputs.toList = outs2 at hmatch
    cases c2 with
    | none => exact (none_ne_some hmatch).elim
    | some cop2 =>
      cases cop2 with
      | reshape s2 =>
        rcases ins2 with _ | ⟨midId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        rcases outs2 with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        dsimp only at hmatch
        cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
        | none => rw [hfp] at hmatch; exact (none_ne_some hmatch).elim
        | some pnd =>
          rw [hfp] at hmatch; dsimp only at hmatch
          generalize hCore1 : HasCoreOps.asCore? pnd.op = c1 at hmatch
          generalize hJIn : pnd.inputs.toList = ins1 at hmatch
          cases c1 with
          | none => exact (none_ne_some hmatch).elim
          | some cop1 =>
            cases cop1 with
            | reshape s1 =>
              rcases ins1 with _ | ⟨xId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
              cases hmatch
              refine rewriteUnaryChain_sound sem hwf hidx hfp hJIn hIIn hIOut _ fun midTy tx tmid tout hopJ hopI => ?_
              rw [hlaw.reshape_law pnd.op s1 tx midTy hCore1] at hopJ
              rw [hlaw.reshape_law g.nodes[idx].op s2 tmid outTy hCore2] at hopI
              rw [hlaw.reshape_law _ s2 tx outTy (HasCoreOps.asCore_ofCore _)]
              rw [← evalReshape_compose s1 s2 tx tmid (option_map_singleton_some hopJ),
                option_map_singleton_some hopI]; rfl
            | _ => exact (none_ne_some hmatch).elim
      | _ => exact (none_ne_some hmatch).elim

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleSliceId`
    (`Slice(x, [0..0], inShape, [1..1]) → x`). -/
theorem evalGraph_viewSimplify_slice_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleSliceId (Op := Op)).PreservesWF ∧ (ruleSliceId (Op := Op)).PreservesSem sem :=
  rule_sound_of_both fun g g' hwf happ => by
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_zero_arr happ
    clear happ
    generalize hCore : HasCoreOps.asCore? (g.nodes[idx]'hidx).op = c at hmatch
    generalize hIn : (g.nodes[idx]'hidx).inputs.toList = ins at hmatch
    generalize hOut : (g.nodes[idx]'hidx).outputs.toList = outs at hmatch
    cases c with
    | none => exact (none_ne_some hmatch).elim
    | some cop =>
      cases cop with
      | slice beg en st =>
        rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
        dsimp only at hmatch
        cases hty : g.valueType? inId with
        | none => rw [hty] at hmatch; exact (none_ne_some hmatch).elim
        | some inTy =>
          rw [hty] at hmatch; dsimp only at hmatch
          obtain ⟨hcond, hEq⟩ := option_ite_some_none hmatch
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; cases hEq
          refine eliminateUnaryIdentityNode_sound sem hwf hidx hIn hOut fun _ t res hshape _ hop => ?_
          obtain ⟨htSh, htPos⟩ := hshape inTy hty
          rw [hlaw.slice_law g.nodes[idx].op beg en st t outTy hCore] at hop
          have hr := option_map_singleton_some hop
          have hrLen : inTy.shape.size = t.shape.length := by rw [htSh, Array.length_toList]
          have henArr : en = t.shape.toArray := by rw [hcond.1.2, htSh, Array.toArray_toList]
          rw [hcond.1.1, hcond.2, hrLen, henArr, evalSlice_id t htPos, Option.some.injEq] at hr; exact hr.symm
      | _ => exact (none_ne_some hmatch).elim

/-- Full end-to-end soundness & functional equivalence of the polymorphic `viewSimplify` pass
    (composing `evalGraph_applyRewrites` over all 5 `viewSimplifyRules` + `wellFormed_dce` + `evalGraph_dce`). -/
theorem evalGraph_viewSimplify {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) (fuel : Nat) :
    PreservesWF (fun g => viewSimplify (Op := Op) g fuel) ∧
    PreservesSem sem (fun g => viewSimplify (Op := Op) g fuel) := by
  have hrules : ∀ r ∈ viewSimplifyRules (Op := Op), r.PreservesWF ∧ r.PreservesSem sem := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact evalGraph_viewSimplify_transpose_id sem hlaw
    · exact evalGraph_viewSimplify_transpose_compose sem hlaw
    · exact evalGraph_viewSimplify_reshape_id sem hlaw
    · exact evalGraph_viewSimplify_reshape_compose sem hlaw
    · exact evalGraph_viewSimplify_slice_id sem hlaw
  refine ⟨fun g hwf => wellFormed_dce _ (applyRewrites_preservesWF _ viewSimplifyRules (fun r hr => (hrules r hr).1) g hwf),
    fun g hwf env outs hout => ?_⟩
  have hrew := evalGraph_applyRewrites sem (if fuel == 0 then 4 * g.nodes.size + 16 else fuel)
    viewSimplifyRules hrules
  exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

/-- `mkCoreSemantics` satisfies `CoreViewLawful` for any compute oracle. -/
theorem mkCoreSemantics_lawful {α : Type}
    (evalCompute : CoreOp → List (TensorVal α) → List TensorType → Option (List (TensorVal α)))
    (hComputeLen : ∀ op ins outTys outs, evalCompute op ins outTys = some outs → outs.length = outTys.length) :
    CoreViewLawful (mkCoreSemantics evalCompute hComputeLen) :=
  ⟨fun _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ h => by cases Option.some.inj h; rfl⟩

end Vane.Proofs
