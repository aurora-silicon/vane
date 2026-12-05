module

public import Vane.IR.Ops
public import Vane.IR.Graph
public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Rewrite
public import Vane.IR.Passes.ViewSimplify
public import Vane.IR.Pipeline
public import Vane.Proofs.CoreIR

@[expose] public section

namespace Vane.Proofs

open Vane.IR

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

theorem evalNodes_not_mem_preserved {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (env final : Env α) (v : ValueId)
    (hnot : v ∉ nodes.flatMap IRNode.outputIds)
    (hev : evalNodes sem env nodes = some final) :
    final v = env v := by
  induction nodes generalizing env with
  | nil =>
    simp only [evalNodes, Option.some.injEq] at hev
    rw [hev]
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
    simp only [evalNodes] at hev
    cases hnd : evalNode sem env nd with
    | none => simp [hnd] at hev
    | some env' =>
      simp only [hnd] at hev
      rw [ih env' hnot.2 hev]
      unfold evalNode at hnd
      cases hlu : lookupAll env nd.inputs.toList with
      | none => simp [hlu] at hnd
      | some inVals =>
        simp only [hlu] at hnd
        cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hop] at hnd
        | some outVals =>
          simp only [hop] at hnd
          split at hnd
          · simp only [Option.some.injEq] at hnd
            subst hnd
            apply bindOutputs_not_mem
            intro o ho heq
            exact hnot.1 (List.mem_map.mpr ⟨o, ho, heq⟩)
          · cases hnd

theorem findFirstNodeMatch_some {Op β : Type} {f : Nat → IRNode Op → Option β}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatch f base xs = some y) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = some y := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    unfold findFirstNodeMatch at h
    cases hf : f base nd with
    | some z =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, by simpa using hf⟩
    | none =>
      simp only [hf] at h
      obtain ⟨k, hk, hfk⟩ := ih h
      exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩

theorem findSoleProducerBefore_some {Op : Type} {nodes : List (IRNode Op)}
    {limit : Nat} {targetId : ValueId} {pnd : IRNode Op}
    (h : findSoleProducerBefore nodes limit targetId = some pnd) :
    ∃ j, ∃ (_ : j < limit), ∃ (hjLen : j < nodes.length), ∃ ty : TensorType,
      nodes[j] = pnd ∧ pnd.outputs.toList = [(targetId, ty)] := by
  unfold findSoleProducerBefore at h
  have hmem : pnd ∈ nodes.take limit := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  obtain ⟨j, hjTake, hget⟩ := List.mem_iff_getElem.mp hmem
  have hjLim : j < limit := by simp at hjTake; omega
  have hjLen : j < nodes.length := by simp at hjTake; omega
  have hgetN : nodes[j] = pnd := by simpa [List.getElem_take] using hget
  cases hout : pnd.outputs.toList with
  | nil => simp [hout] at hpred
  | cons o rest =>
    cases rest with
    | nil =>
      simp only [hout, beq_iff_eq] at hpred
      cases o with
      | mk vid ty =>
        dsimp only at hpred
        subst hpred
        exact ⟨j, hjLim, hjLen, ty, hgetN, rfl⟩
    | cons _ _ => simp [hout] at hpred

private theorem inputShapesMatch_get {α : Type} {env : Env α}
    {inps : List (ValueId × String × TensorType)}
    (hm : inputShapesMatch env inps = true) :
    ∀ e ∈ inps, ∃ t, env e.1 = some t ∧ t.shape = e.2.2.shape.toList := by
  induction inps with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    unfold inputShapesMatch at hm
    cases henv : env hd.1 with
    | none => simp [henv] at hm
    | some t =>
      simp only [henv, Bool.and_eq_true, beq_iff_eq] at hm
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
    | nil => simp [shapesMatch] at hsm
    | cons t rest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro o ho
      rcases List.mem_cons.mp ho with rfl | htl
      · refine ⟨t, ?_, hsm.1⟩
        simp only [bindOutputs]
        rw [bindOutputs_not_mem (Env.set env o.1 t) tl rest o.1 (fun x hx heq => hnd.1 (List.mem_map.mpr ⟨x, hx, heq⟩))]
        simp [Env.set]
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
    have hmem : e ∈ g.inputs.toList := by
      have := Array.mem_of_find?_eq_some hfind
      exact Array.mem_def.mp this
    have hp := Array.find?_some hfind
    exact Or.inl ⟨e, hmem, beq_iff_eq.mp hp, h⟩
  | none =>
    simp only [hfind] at h
    have hfs : ∃ nd ∈ g.nodes.toList, ((nd.outputs.find? fun o => o.1 == v).map Prod.snd) = some ty := by
      have : ∃ nd ∈ g.nodes, ((nd.outputs.find? fun o => o.1 == v).map Prod.snd) = some ty := by
        rw [← Array.findSome?_toList] at h
        obtain ⟨nd, hnd, hval⟩ := List.exists_of_findSome?_eq_some h
        exact ⟨nd, Array.mem_def.mpr hnd, hval⟩
      obtain ⟨nd, hnd, hval⟩ := this
      exact ⟨nd, Array.mem_def.mp hnd, hval⟩
    obtain ⟨nd, hnd, hmap⟩ := hfs
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o, hofind, rfl⟩ := hmap
    have hom := Array.mem_def.mp (Array.mem_of_find?_eq_some hofind)
    have hop0 : (o.1 == v) = true := Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hofind
    have hop := beq_iff_eq.mp hop0
    exact Or.inr ⟨nd, hnd, o, hom, hop, rfl⟩

private theorem evalNodes_value_shape {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envK : Env α} {k : Nat} (hk : k ≤ g.nodes.size)
    (hInMatch : inputShapesMatch env g.inputs.toList = true)
    (hev : evalNodes sem env (g.nodes.toList.take k) = some envK)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hvDef : v ∈ g.allDefinedIdsBefore k)
    (hvTy : g.valueType? v = some ty)
    (hvVal : envK v = some t) :
    t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0 := by
  -- Extract the unique defining site of `v` inside `g.inputs` or `g.nodes.take k`
  have hnodup := hwf.uniqueIds
  rw [allDefinedIds_split g k] at hnodup
  have hnodupBefore : (g.allDefinedIdsBefore k).Nodup := (List.nodup_append.mp hnodup).1
  unfold SSAGraph.allDefinedIdsBefore at hvDef hnodupBefore
  rcases List.mem_append.mp hvDef with hvIn | hvNode
  · -- `v` is a graph input
    obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hvIn
    have hnotNodes : e.1 ∉ (g.nodes.toList.take k).flatMap IRNode.outputIds :=
      nodup_append_disjoint hnodupBefore e.1 hvIn
    have hpres := evalNodes_not_mem_preserved sem (g.nodes.toList.take k) env envK e.1 hnotNodes hev
    rw [hpres] at hvVal
    obtain ⟨t0, ht0, ht0Sh⟩ := inputShapesMatch_get hInMatch e heMem
    rw [ht0, Option.some.injEq] at hvVal
    subst hvVal
    -- Show `ty = e.2.2` using `valueType_unique_inputs` and `uniqueIds`
    have htyEq : ty = e.2.2 := by
      rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, rfl⟩ | ⟨nd, hndMem, o, hoMem, hoId, _⟩
      · obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp heMem
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp he'Mem
        have h1 : i1 < g.inputs.size := by simpa using hi1
        have h2 : i2 < g.inputs.size := by simpa using hi2
        have hd1 := hwf.inputsDense i1 h1
        have hd2 := hwf.inputsDense i2 h2
        have hEqIdx : i1 = i2 := by
          have he1 : g.inputs[i1].1 = e.1 := by simpa using congrArg Prod.fst hi1Eq
          have he2 : g.inputs[i2].1 = e'.1 := by simpa using congrArg Prod.fst hi2Eq
          have : i1 = e.1 := hd1.symm.trans he1
          have : i2 = e.1 := (hd2.symm.trans he2).trans he'Id
          omega
        subst hEqIdx
        have : e = e' := by rw [← hi1Eq, ← hi2Eq]
        rw [this]
      · have hvNodes : e.1 ∈ g.nodes.toList.flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd, hndMem, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩
        exact absurd hvNodes (nodup_append_disjoint hwf.uniqueIds e.1 hvIn)
    subst htyEq
    refine ⟨ht0Sh, ?_⟩
    rw [ht0Sh]
    obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp heMem
    have hi' : i < g.inputs.size := by simpa using hi
    have hposI := hwf.inputsPositive i hi'
    have heqI : g.inputs[i] = e := by simpa using hiEq
    rw [← heqI]
    exact hposI
  · -- `v` is produced by some node `j < k`
    obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNode
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndMem
    have hjK : j < k := by simp at hjTake; omega
    have hjSz : j < g.nodes.size := by omega
    have hjNode : g.nodes.toList[j]'(by simpa using hjSz) = nd := by
      simpa [List.getElem_take] using hjEq
    obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
    -- Split `g.nodes.toList.take k` at `j`
    have hsplitTake : g.nodes.toList.take k =
        g.nodes.toList.take j ++ [nd] ++ (g.nodes.toList.take k).drop (j + 1) := by
      have h2 : (g.nodes.toList.take k).drop j = nd :: (g.nodes.toList.take k).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hjTake, hjEq]
      calc g.nodes.toList.take k
          = (g.nodes.toList.take k).take j ++ (g.nodes.toList.take k).drop j := (List.take_append_drop j _).symm
        _ = g.nodes.toList.take j ++ (nd :: (g.nodes.toList.take k).drop (j + 1)) := by
            rw [List.take_take, Nat.min_eq_left (by omega), h2]
        _ = g.nodes.toList.take j ++ [nd] ++ (g.nodes.toList.take k).drop (j + 1) := by
            simp [List.append_assoc]
    rw [hsplitTake, evalNodes_append, evalNodes_append] at hev
    cases hevPre : evalNodes sem env (g.nodes.toList.take j) with
    | none => simp [hevPre] at hev
    | some envJ =>
      simp only [hevPre] at hev
      cases hevNd : evalNode sem envJ nd with
      | none => simp [evalNodes, hevNd] at hev
      | some envAfterJ =>
        simp only [evalNodes, hevNd] at hev
        -- `v` is not overwritten by `(g.nodes.toList.take k).drop (j + 1)`
        have hnotPost : v ∉ ((g.nodes.toList.take k).drop (j + 1)).flatMap IRNode.outputIds := by
          have hndFlat : ((g.nodes.toList.take k).flatMap IRNode.outputIds).Nodup :=
            (List.nodup_append.mp hnodupBefore).2.1
          rw [hsplitTake, List.flatMap_append, List.flatMap_append] at hndFlat
          have hmemMid : v ∈ (g.nodes.toList.take j).flatMap IRNode.outputIds ++ [nd].flatMap IRNode.outputIds :=
            List.mem_append_right _ (by simpa using hvOut)
          exact nodup_append_disjoint hndFlat v hmemMid
        have hpres := evalNodes_not_mem_preserved sem ((g.nodes.toList.take k).drop (j + 1)) envAfterJ envK v hnotPost hev
        rw [hpres] at hvVal
        -- Extract output shape from `evalNode sem envJ nd = some envAfterJ`
        unfold evalNode at hevNd
        cases hlu : lookupAll envJ nd.inputs.toList with
        | none => simp [hlu] at hevNd
        | some inVals =>
          simp only [hlu] at hevNd
          cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
          | none => simp [hop] at hevNd
          | some outVals =>
            simp only [hop] at hevNd
            split at hevNd
            · rename_i hsm
              simp only [Option.some.injEq] at hevNd
              subst hevNd
              have hndOut : (nd.outputs.toList.map Prod.fst).Nodup := by
                have hndFlat : ((g.nodes.toList.take k).flatMap IRNode.outputIds).Nodup :=
                  (List.nodup_append.mp hnodupBefore).2.1
                rw [hsplitTake, List.flatMap_append, List.flatMap_append] at hndFlat
                have h1 := (List.nodup_append.mp hndFlat).1
                have h2 := (List.nodup_append.mp h1).2.1
                simpa [IRNode.outputIds] using h2
              obtain ⟨t0, ht0, ht0Sh⟩ := shapesMatch_bind_spec envJ nd.outputs.toList outVals hsm hndOut o hoMem
              rw [hoId] at ht0
              rw [ht0, Option.some.injEq] at hvVal
              subst hvVal
              -- Show `ty = o.2` by uniqueness of `v` in `g.allDefinedIds`
              have htyEq : ty = o.2 := by
                rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, _⟩ | ⟨nd', hnd'Mem, o', ho'Mem, ho'Id, rfl⟩
                · have hvIn' : v ∈ g.inputIds := List.mem_map.mpr ⟨e', he'Mem, he'Id⟩
                  exact absurd hvNode (nodup_append_disjoint hnodupBefore v hvIn')
                · -- Both `(nd, o)` and `(nd', o')` define `v`, so by `uniqueIds` they are the same node & output!
                  obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
                  have hjEqJ' : j = j' := by
                    have hndAllNodes : (g.nodes.toList.flatMap IRNode.outputIds).Nodup :=
                      (List.nodup_append.mp hwf.uniqueIds).2.1
                    rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
                    · exfalso
                      have hsplit := (List.take_append_drop j' g.nodes.toList).symm
                      rw [hsplit, List.flatMap_append] at hndAllNodes
                      have hInL : v ∈ (g.nodes.toList.take j').flatMap IRNode.outputIds :=
                        List.mem_flatMap.mpr ⟨nd, by
                          have : (g.nodes.toList.take j')[j]'(by simp [Array.length_toList]; omega) = nd := by
                            simpa [List.getElem_take] using hjNode
                          rw [← this]; exact List.getElem_mem _, hvOut⟩
                      have hInR : v ∈ (g.nodes.toList.drop j').flatMap IRNode.outputIds :=
                        List.mem_flatMap.mpr ⟨nd', by
                          have : (g.nodes.toList.drop j')[0]'(by simp only [List.length_drop]; omega) = nd' := by
                            simpa [List.getElem_drop] using hj'Eq
                          rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
                      exact nodup_append_disjoint hndAllNodes v hInL hInR
                    · exact heq
                    · exfalso
                      have hsplit := (List.take_append_drop j g.nodes.toList).symm
                      rw [hsplit, List.flatMap_append] at hndAllNodes
                      have hInL : v ∈ (g.nodes.toList.take j).flatMap IRNode.outputIds :=
                        List.mem_flatMap.mpr ⟨nd', by
                          have : (g.nodes.toList.take j)[j']'(by simp only [List.length_take]; omega) = nd' := by
                            simpa [List.getElem_take] using hj'Eq
                          rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
                      have hInR : v ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
                        List.mem_flatMap.mpr ⟨nd, by
                          have : (g.nodes.toList.drop j)[0]'(by simp only [List.length_drop, Array.length_toList]; omega) = nd := by
                            simpa [List.getElem_drop] using hjNode
                          rw [← this]; exact List.getElem_mem _, hvOut⟩
                      exact nodup_append_disjoint hndAllNodes v hInL hInR
                  subst hjEqJ'
                  have hndEq : nd' = nd := by rw [← hj'Eq, hjNode]
                  subst hndEq
                  obtain ⟨m1, hm1, hm1Eq⟩ := List.mem_iff_getElem.mp hoMem
                  obtain ⟨m2, hm2, hm2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
                  have hmEq : m1 = m2 := by
                    apply list_nodup_getElem_inj hndOut (by simpa using hm1) (by simpa using hm2)
                    simp only [List.getElem_map]
                    rw [hm1Eq, hm2Eq, hoId, ho'Id]
                  subst hmEq
                  have : o' = o := by rw [← hm2Eq, ← hm1Eq]
                  rw [this]
              subst htyEq
              refine ⟨ht0Sh, ?_⟩
              rw [ht0Sh]
              have hoNode : o ∈ g.nodes[j].outputs.toList := by
                have : g.nodes[j] = nd := by simpa using hjNode
                rw [this]; exact hoMem
              exact hwf.nodeOutputsPositive j hjSz o hoNode
            · cases hevNd

-- General well-formedness & semantic preservation for `eliminateUnaryIdentityNode`

private theorem eliminateUnaryIdentityNode_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)]) :
    WellFormed (eliminateUnaryIdentityNode g idx inId outId) := by
  let g' := eliminateUnaryIdentityNode g idx inId outId
  let subst : ValueId → ValueId := fun v => if v == outId then inId else v
  have hinDef : inId ∈ g.allDefinedIdsBefore idx :=
    hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
  have houtDefIdx : g.nodes[idx].outputIds = [outId] := by
    unfold IRNode.outputIds; rw [hOut]; rfl
  have hsubErase : (g.nodes.toList.eraseIdx idx).Sublist g.nodes.toList :=
    List.eraseIdx_sublist g.nodes.toList idx
  have houtIdsMap : ∀ (f : ValueId → ValueId) (l : List (IRNode Op)),
      (l.map fun nd => { nd with inputs := nd.inputs.map f }).flatMap IRNode.outputIds =
      l.flatMap IRNode.outputIds := by
    intro f l
    induction l with
    | nil => rfl
    | cons a tl ih => simp [IRNode.outputIds, ih]
  have htakeErase : ∀ k : Nat, k ≤ idx →
      (g.nodes.toList.eraseIdx idx).take k = g.nodes.toList.take k := by
    intro k hk
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by simp; omega),
        List.take_take, Nat.min_eq_left hk]
  have htakeEraseGe : ∀ k : Nat, idx ≤ k →
      ((g.nodes.toList.eraseIdx idx).take k).flatMap IRNode.outputIds =
      (g.nodes.toList.take idx).flatMap IRNode.outputIds ++
      ((g.nodes.toList.drop (idx + 1)).take (k - idx)).flatMap IRNode.outputIds := by
    intro k hk
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append, List.length_take]
    have hmin : min idx g.nodes.toList.length = idx := Nat.min_eq_left (by simp; omega)
    rw [hmin, List.take_take, Nat.min_eq_right hk, List.flatMap_append]
  have hAllIdsBeforeGe : ∀ k : Nat, idx ≤ k → ∀ v,
      v ∈ g.allDefinedIdsBefore (k + 1) → v ≠ outId → v ∈ g'.allDefinedIdsBefore k := by
    intro k hk v hv hne
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds at hv ⊢
    dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, ← List.map_take, houtIdsMap]
    rw [htakeEraseGe k hk]
    have hsplitK : g.nodes.toList.take (k + 1) =
        g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k - idx) := by
      have h1 : g.nodes.toList.take (k + 1) =
          g.nodes.toList.take idx ++ (g.nodes.toList.drop idx).take (k + 1 - idx) := by
        rw [← List.take_append_drop idx (g.nodes.toList.take (k + 1)), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take]
      rw [h1]
      have hdrop : g.nodes.toList.drop idx = g.nodes[idx] :: g.nodes.toList.drop (idx + 1) := by
        have hidxL : idx < g.nodes.toList.length := by simpa using hidx
        rw [List.drop_eq_getElem_cons hidxL]; rfl
      rw [hdrop]
      have hsub : k + 1 - idx = (k - idx) + 1 := by omega
      rw [hsub, List.take_succ_cons]
      simp [List.append_assoc]
    rw [hsplitK, List.flatMap_append, List.flatMap_append] at hv
    simp only [List.mem_append, List.flatMap_singleton, houtDefIdx, List.mem_singleton] at hv ⊢
    rcases hv with hvIn | ((hvPre | hvMid) | hvPost)
    · exact Or.inl hvIn
    · exact Or.inr (Or.inl hvPre)
    · exact absurd hvMid hne
    · exact Or.inr (Or.inr hvPost)

  constructor
  · exact hwf.inputsDense
  · exact hwf.inputsPositive
  · -- uniqueIds
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, houtIdsMap]
    have hsubAll : (g.inputIds ++ (g.nodes.toList.eraseIdx idx).flatMap IRNode.outputIds).Sublist g.allDefinedIds :=
      List.Sublist.append (List.Sublist.refl _) (sublist_flatMap IRNode.outputIds hsubErase)
    exact List.Nodup.sublist hsubAll hwf.uniqueIds
  · -- defBeforeUse
    intro k hk v hv
    have hkLen : k < (g.nodes.toList.eraseIdx idx).length := by
      simpa [g', eliminateUnaryIdentityNode] using hk
    have hndEq : g'.nodes[k] = { (g.nodes.toList.eraseIdx idx)[k] with
        inputs := (g.nodes.toList.eraseIdx idx)[k].inputs.map subst } := by
      simp [g', eliminateUnaryIdentityNode, subst]
    rw [hndEq] at hv
    simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwIn, rfl⟩ := hv
    by_cases hlt : k < idx
    · have heraseGet : (g.nodes.toList.eraseIdx idx)[k] = g.nodes[k]'(by omega) := by
        rw [List.getElem_eraseIdx_of_lt _ hlt]; rfl
      rw [heraseGet] at hwIn
      have hwBefore : w ∈ g.allDefinedIdsBefore k := hwf.defBeforeUse k (by omega) w hwIn
      -- `w ≠ outId` because `outId` is defined at `idx ≥ k` and `uniqueIds` holds!
      have hwNe : w ≠ outId := by
        intro heq
        have hnodup := hwf.uniqueIds
        rw [allDefinedIds_split g idx] at hnodup
        have houtBefore : outId ∈ g.allDefinedIdsBefore idx := by
          rw [← heq]
          unfold SSAGraph.allDefinedIdsBefore at hwBefore ⊢
          rcases List.mem_append.mp hwBefore with h1 | h2
          · exact List.mem_append_left _ h1
          · refine List.mem_append_right _ ?_
            have hsubT : (g.nodes.toList.take k).Sublist (g.nodes.toList.take idx) := by
              have : g.nodes.toList.take k = (g.nodes.toList.take idx).take k := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [this]; exact List.take_sublist _ _
            exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
        have houtDrop : outId ∈ (g.nodes.toList.drop idx).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[idx], by
            have : (g.nodes.toList.drop idx)[0]'(by simp; omega) = g.nodes[idx] := by
              simp [List.getElem_drop]
            rw [← this]; exact List.getElem_mem _, by rw [houtDefIdx]; exact List.mem_cons_self ..⟩
        exact nodup_append_disjoint hnodup outId houtBefore houtDrop
      have hsubId : subst w = w := by simp [subst, hwNe]
      rw [hsubId]
      unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
      dsimp only [g', eliminateUnaryIdentityNode]
      rw [List.toList_toArray, ← List.map_take, houtIdsMap, htakeErase k (by omega)]
      exact hwBefore
    · have hge : idx ≤ k := by omega
      have hk1 : k + 1 < g.nodes.size := by
        have hlenE : (g.nodes.toList.eraseIdx idx).length = g.nodes.size - 1 := by
          rw [List.length_eraseIdx_of_lt (by simpa using hidx)]; simp
        omega
      have heraseGet : (g.nodes.toList.eraseIdx idx)[k] = g.nodes[k + 1]'hk1 := by
        rw [List.getElem_eraseIdx_of_ge _ hge]; rfl
      rw [heraseGet] at hwIn
      have hwBefore : w ∈ g.allDefinedIdsBefore (k + 1) := hwf.defBeforeUse (k + 1) hk1 w hwIn
      by_cases hwEq : w = outId
      · have hsubOut : subst w = inId := by simp [subst, hwEq]
        rw [hsubOut]
        unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds at hinDef ⊢
        dsimp only [g', eliminateUnaryIdentityNode]
        rw [List.toList_toArray, ← List.map_take, houtIdsMap, htakeEraseGe k hge]
        rcases List.mem_append.mp hinDef with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_left _ h2)
      · have hsubW : subst w = w := by simp [subst, hwEq]
        rw [hsubW]
        exact hAllIdsBeforeGe k hge w hwBefore hwEq
  · -- nodeOutputsPositive
    intro k hk o ho d hd
    have hkLen : k < (g.nodes.toList.eraseIdx idx).length := by
      simpa [g', eliminateUnaryIdentityNode] using hk
    have hndEq : g'.nodes[k] = { (g.nodes.toList.eraseIdx idx)[k] with
        inputs := (g.nodes.toList.eraseIdx idx)[k].inputs.map subst } := by
      simp [g', eliminateUnaryIdentityNode, subst]
    rw [hndEq] at ho
    have hmem : (g.nodes.toList.eraseIdx idx)[k] ∈ g.nodes.toList :=
      hsubErase.subset (List.getElem_mem hkLen)
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < g.nodes.size := by simpa using hj
    have ho' : o ∈ g.nodes[j].outputs.toList := by
      have : g.nodes[j] = (g.nodes.toList.eraseIdx idx)[k] := by simpa using hjEq
      rw [this]; exact ho
    exact hwf.nodeOutputsPositive j hj' o ho' d hd
  · -- outputsValid
    intro v hv
    dsimp only [g', eliminateUnaryIdentityNode] at hv
    simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwOut, rfl⟩ := hv
    have hwAll := hwf.outputsValid w hwOut
    have hAllBeforeSize : g.allDefinedIds = g.allDefinedIdsBefore g.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp)]
    have hAllBeforeG' : g'.allDefinedIds = g'.allDefinedIdsBefore g'.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp)]
    have hszG' : g'.nodes.size = g.nodes.size - 1 := by
      dsimp only [g', eliminateUnaryIdentityNode]
      simp only [List.size_toArray, List.length_map]
      rw [List.length_eraseIdx_of_lt (by rw [Array.length_toList]; exact hidx), Array.length_toList]
    by_cases hwEq : w = outId
    · have hsubOut : (if (w == outId) = true then inId else w) = inId := by simp [hwEq]
      rw [hsubOut]
      change inId ∈ g'.allDefinedIds
      rw [hAllBeforeG', hszG']
      unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds at hinDef ⊢
      dsimp only [g', eliminateUnaryIdentityNode]
      rw [List.toList_toArray, ← List.map_take, houtIdsMap, htakeEraseGe (g.nodes.size - 1) (by omega)]
      rcases List.mem_append.mp hinDef with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
    · have hsubW : (if (w == outId) = true then inId else w) = w := by simp [hwEq]
      rw [hsubW]
      change w ∈ g'.allDefinedIds
      rw [hAllBeforeG']
      have hwB : w ∈ g.allDefinedIdsBefore (g'.nodes.size + 1) := by
        rw [show g'.nodes.size + 1 = g.nodes.size by omega, ← hAllBeforeSize]
        exact hwAll
      exact hAllIdsBeforeGe g'.nodes.size (by omega) w hwB hwEq

private theorem evalNodes_subst_equiv {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (inId outId : ValueId)
    (env1 env2 final1 : Env α)
    (hnotIn : inId ∉ nodes.flatMap IRNode.outputIds)
    (hnotOut : outId ∉ nodes.flatMap IRNode.outputIds)
    (hrel : ∀ v, env2 (if v == outId then inId else v) = env1 v)
    (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2,
      evalNodes sem env2 (nodes.map fun nd =>
        { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) = some final2 ∧
      ∀ v, final2 (if v == outId then inId else v) = final1 v := by
  let subst : ValueId → ValueId := fun v => if v == outId then inId else v
  induction nodes generalizing env1 env2 with
  | nil =>
    simp only [evalNodes, List.map_nil, Option.some.injEq] at hev ⊢
    subst hev
    exact ⟨env2, rfl, hrel⟩
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnotIn hnotOut
    simp only [evalNodes, List.map_cons] at hev ⊢
    cases hnd : evalNode sem env1 nd with
    | none => simp [hnd] at hev
    | some env1' =>
      simp only [hnd] at hev
      unfold evalNode at hnd
      cases hlu : lookupAll env1 nd.inputs.toList with
      | none => simp [hlu] at hnd
      | some inVals =>
        simp only [hlu] at hnd
        cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hop] at hnd
        | some outVals =>
          simp only [hop] at hnd
          split at hnd
          · rename_i hsm
            simp only [Option.some.injEq] at hnd
            subst hnd
            -- Show `lookupAll env2 (nd.inputs.map subst).toList = lookupAll env1 nd.inputs.toList`
            have hlu2 : lookupAll env2 (nd.inputs.map subst).toList = lookupAll env1 nd.inputs.toList := by
              rw [Array.toList_map]
              induction nd.inputs.toList with
              | nil => rfl
              | cons x xs ihx =>
                simp only [List.map_cons, lookupAll, ihx]
                have hx := hrel x
                dsimp only [subst]
                rw [hx]
            have hnd2 : evalNode sem env2 { nd with inputs := nd.inputs.map subst } =
                some (bindOutputs env2 nd.outputs.toList outVals) := by
              unfold evalNode
              dsimp only
              rw [hlu2, hlu]
              dsimp only
              rw [hop]
              dsimp only
              rw [hsm]
              rfl
            dsimp only [subst] at hnd2
            rw [hnd2]
            dsimp only
            apply ih (bindOutputs env1 nd.outputs.toList outVals)
              (bindOutputs env2 nd.outputs.toList outVals) hnotIn.2 hnotOut.2 _ hev
            intro v
            by_cases hvOut : v = outId
            · have hs : subst v = inId := by dsimp only [subst]; simp [hvOut]
              change bindOutputs env2 nd.outputs.toList outVals (subst v) =
                     bindOutputs env1 nd.outputs.toList outVals v
              rw [hs, hvOut]
              rw [bindOutputs_not_mem env2 nd.outputs.toList outVals inId
                    (fun o ho heq => hnotIn.1 (List.mem_map.mpr ⟨o, ho, heq⟩)),
                  bindOutputs_not_mem env1 nd.outputs.toList outVals outId
                    (fun o ho heq => hnotOut.1 (List.mem_map.mpr ⟨o, ho, heq⟩))]
              simpa using hrel outId
            · have hs : subst v = v := by dsimp only [subst]; simp [hvOut]
              change bindOutputs env2 nd.outputs.toList outVals (subst v) =
                     bindOutputs env1 nd.outputs.toList outVals v
              rw [hs]
              exact bindOutputs_agree env1 env2 nd.outputs.toList outVals v (by simpa [hvOut] using hrel v)
          · cases hnd

private theorem eliminateUnaryIdentityNode_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (hid : ∀ (envIdx : Env α) (t res : TensorVal α),
      (∀ (ty : TensorType), g.valueType? inId = some ty → t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0) →
      envIdx inId = some t →
      sem.evalOp g.nodes[idx].op [t] [outTy] = some [res] →
      res = t) :
    SemRefines sem g (eliminateUnaryIdentityNode g idx inId outId) := by
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout
    simp only [eliminateUnaryIdentityNode, hInMatch, ↓reduceIte]
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      -- Split `g.nodes.toList` into `pre ++ [nd] ++ post`
      have hsplit : g.nodes.toList =
          g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by
        have hdrop : g.nodes.toList.drop idx = g.nodes[idx] :: g.nodes.toList.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hidx)]; rfl
        calc g.nodes.toList
            = g.nodes.toList.take idx ++ g.nodes.toList.drop idx := (List.take_append_drop idx _).symm
          _ = g.nodes.toList.take idx ++ (g.nodes[idx] :: g.nodes.toList.drop (idx + 1)) := by rw [hdrop]
          _ = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by
              simp [List.append_assoc]
      rw [hsplit, evalNodes_append, evalNodes_append] at hev
      cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with
      | none => simp [hevPre] at hev
      | some envIdx =>
        simp only [hevPre] at hev
        cases hevNd : evalNode sem envIdx g.nodes[idx] with
        | none => simp [evalNodes, hevNd] at hev
        | some envAfter =>
          simp only [evalNodes, hevNd] at hev
          -- Show `envAfter = Env.set envIdx outId t` where `envIdx inId = some t`
          unfold evalNode at hevNd
          rw [hIn, hOut] at hevNd
          simp only [List.map_cons, List.map_nil] at hevNd
          cases hlu : envIdx inId with
          | none => simp [lookupAll, hlu] at hevNd
          | some t =>
            simp only [lookupAll, hlu] at hevNd
            cases hop : sem.evalOp g.nodes[idx].op [t] [outTy] with
            | none => simp [hop] at hevNd
            | some outVals =>
              simp only [hop] at hevNd
              cases outVals with
              | nil => simp [shapesMatch] at hevNd
              | cons res restVals =>
                cases restVals with
                | cons _ _ => simp [shapesMatch] at hevNd
                | nil =>
                  split at hevNd
                  · simp only [Option.some.injEq] at hevNd
                    subst hevNd
                    have hinDef : inId ∈ g.allDefinedIdsBefore idx :=
                      hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
                    have hresEq : res = t := hid envIdx t res
                      (fun ty hty => evalNodes_value_shape sem hwf (by omega) hInMatch hevPre hinDef hty hlu)
                      hlu hop
                    subst hresEq
                    -- Check relation `∀ v, envIdx (subst v) = (Env.set envIdx outId res) v`!
                    have hrel : ∀ v, envIdx (if v == outId then inId else v) =
                        bindOutputs envIdx [(outId, outTy)] [res] v := by
                      intro v
                      simp only [bindOutputs, Env.set]
                      split
                      · rename_i heq
                        exact hlu
                      · rfl
                    -- In `g'`, nodes = `(pre.map subst) ++ (post.map subst)`.
                    -- Notice `pre.map subst = pre` because no node `< idx` uses `outId`!
                    have hpreEq : (g.nodes.toList.take idx).map (fun nd =>
                        { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) =
                        g.nodes.toList.take idx := by
                      apply List.ext_getElem
                      · simp
                      · intro k hk1 hk2
                        have hkIdx : k < idx := by simp at hk2; omega
                        have hkSz : k < g.nodes.size := by omega
                        simp only [List.getElem_map, List.getElem_take]
                        have hgetN : g.nodes.toList[k]'(by simpa using hkSz) = g.nodes[k] := rfl
                        rw [hgetN]
                        cases hndK : g.nodes[k] with
                        | mk nm op inps outs =>
                          simp only [IRNode.mk.injEq, true_and, and_true]
                          apply Array.ext
                          · simp
                          · intro m hm1 hm2
                            simp only [Array.getElem_map]
                            have hmemIn : inps[m] ∈ g.nodes[k].inputs.toList := by
                              rw [hndK]; exact Array.getElem_mem_toList hm2
                            have hbef := hwf.defBeforeUse k hkSz inps[m] hmemIn
                            have hneOut : inps[m] ≠ outId := by
                              intro heq
                              have hnodup := hwf.uniqueIds
                              rw [allDefinedIds_split g idx] at hnodup
                              have hInBefore : outId ∈ g.allDefinedIdsBefore idx := by
                                rw [← heq]
                                unfold SSAGraph.allDefinedIdsBefore at hbef ⊢
                                rcases List.mem_append.mp hbef with h1 | h2
                                · exact List.mem_append_left _ h1
                                · refine List.mem_append_right _ ?_
                                  have hsubT : (g.nodes.toList.take k).Sublist (g.nodes.toList.take idx) := by
                                    have : g.nodes.toList.take k = (g.nodes.toList.take idx).take k := by
                                      rw [List.take_take, Nat.min_eq_left (by omega)]
                                    rw [this]; exact List.take_sublist _ _
                                  exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
                              have hInDrop : outId ∈ (g.nodes.toList.drop idx).flatMap IRNode.outputIds :=
                                List.mem_flatMap.mpr ⟨g.nodes[idx], by
                                  have : (g.nodes.toList.drop idx)[0]'(by simp; omega) = g.nodes[idx] := by
                                    simp [List.getElem_drop]
                                  rw [← this]; exact List.getElem_mem _, by
                                    unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
                              exact nodup_append_disjoint hnodup outId hInBefore hInDrop
                            simp [hneOut]
                    -- Show `inId` and `outId` are not redefined in `post`
                    have hnodupPost : (g.allDefinedIdsBefore (idx + 1) ++
                        (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds).Nodup := by
                      rw [← allDefinedIds_split g (idx + 1)]
                      exact hwf.uniqueIds
                    have hnotInPost : inId ∉ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds := by
                      apply nodup_append_disjoint hnodupPost inId
                      unfold SSAGraph.allDefinedIdsBefore at hinDef ⊢
                      rcases List.mem_append.mp hinDef with h1 | h2
                      · exact List.mem_append_left _ h1
                      · refine List.mem_append_right _ ?_
                        have hsubT : (g.nodes.toList.take idx).Sublist (g.nodes.toList.take (idx + 1)) := by
                          have : g.nodes.toList.take idx = (g.nodes.toList.take (idx + 1)).take idx := by
                            rw [List.take_take, Nat.min_eq_left (by omega)]
                          rw [this]; exact List.take_sublist _ _
                        exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
                    have hnotOutPost : outId ∉ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds := by
                      apply nodup_append_disjoint hnodupPost outId
                      unfold SSAGraph.allDefinedIdsBefore
                      refine List.mem_append_right _ ?_
                      exact List.mem_flatMap.mpr ⟨g.nodes[idx], by
                        have : (g.nodes.toList.take (idx + 1))[idx]'(by simp; omega) = g.nodes[idx] := by
                          simp [List.getElem_take]
                        rw [← this]; exact List.getElem_mem _, by
                          unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
                    -- Evaluate `g'`!
                    obtain ⟨final2, hevPost2, hfinalRel⟩ :=
                      evalNodes_subst_equiv sem (g.nodes.toList.drop (idx + 1)) inId outId
                        (bindOutputs envIdx [(outId, outTy)] [res]) envIdx final1 hnotInPost hnotOutPost hrel hev
                    rw [List.toList_toArray, List.eraseIdx_eq_take_drop_succ,
                        List.map_append, hpreEq, evalNodes_append, hevPre]
                    dsimp only
                    rw [hevPost2]
                    dsimp only
                    rw [Array.toList_map]
                    have hluOut : lookupAll final2 (g.outputs.toList.map fun v => if v == outId then inId else v) =
                        lookupAll final1 g.outputs.toList := by
                      induction g.outputs.toList with
                      | nil => rfl
                      | cons x xs ihx =>
                        simp only [List.map_cons, lookupAll, ihx]
                        rw [hfinalRel x]
                    rw [hluOut]
                    exact hout
                  · cases hevNd

-- General well-formedness & semantic preservation for `rewriteUnaryNodeInPlace`

private theorem rewriteUnaryNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInId : ValueId)
    (hnewDef : newInId ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteUnaryNodeInPlace g idx newOp newInId) := by
  let g' := rewriteUnaryNodeInPlace g idx newOp newInId
  have hsz : g'.nodes.size = g.nodes.size := by simp [g', rewriteUnaryNodeInPlace]
  have houtSame : ∀ k (hk : k < g.nodes.size), (g'.nodes[k]'(by omega)).outputs = g.nodes[k].outputs := by
    intro k hk
    have hkMod : k < (g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] }).size := by
      simp [hk]
    change ((g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] })[k]'hkMod).outputs = g.nodes[k].outputs
    rw [Array.getElem_modify]
    split <;> rfl
  have hallBeforeEq : ∀ k, g'.allDefinedIdsBefore k = g.allDefinedIdsBefore k := by
    intro k
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
    congr 1
    have hlen : (g'.nodes.toList.take k).length = (g.nodes.toList.take k).length := by simp [hsz]
    have hmap : ∀ (l1 l2 : List (IRNode Op)), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) →
        l1.flatMap IRNode.outputIds = l2.flatMap IRNode.outputIds := by
      intro l1 l2 hl hall
      induction l1 generalizing l2 with
      | nil => cases l2 with | nil => rfl | cons _ _ => simp at hl
      | cons a1 r1 ih =>
        cases l2 with
        | nil => simp at hl
        | cons a2 r2 =>
          simp only [List.flatMap_cons]
          have hhd : a1.outputs = a2.outputs := hall 0 (by simp) (by simp)
          rw [show a1.outputIds = a2.outputIds by unfold IRNode.outputIds; rw [hhd]]
          congr 1
          exact ih r2 (by simpa using hl) (fun i h1 h2 => hall (i + 1) (by simp; omega) (by simp; omega))
    apply hmap _ _ hlen
    intro i h1 h2
    simp only [List.getElem_take]
    have hiSz : i < g.nodes.size := by simp at h2; omega
    exact houtSame i hiSz
  have hallEq : g'.allDefinedIds = g.allDefinedIds := by
    have h1 : g'.allDefinedIds = g'.allDefinedIdsBefore g.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp [hsz])]
    have h2 : g.allDefinedIds = g.allDefinedIdsBefore g.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp)]
    rw [h1, h2, hallBeforeEq]
  constructor
  · exact hwf.inputsDense
  · exact hwf.inputsPositive
  · rw [hallEq]; exact hwf.uniqueIds
  · intro k hk v hv
    have hkSz : k < g.nodes.size := by simpa [rewriteUnaryNodeInPlace] using hk
    change v ∈ g'.allDefinedIdsBefore k
    rw [hallBeforeEq]
    have hkMod : k < (g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] }).size := by
      simp [hkSz]
    have hget : (rewriteUnaryNodeInPlace g idx newOp newInId).nodes[k]'hk =
        if idx = k then { g.nodes[k]'hkSz with op := newOp, inputs := #[newInId] } else g.nodes[k]'hkSz := by
      change (g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] })[k]'hkMod = _
      rw [Array.getElem_modify]
    rw [hget] at hv
    by_cases hke : idx = k
    · subst hke
      simp only [↓reduceIte] at hv
      have hvEq : v = newInId := by simpa using hv
      subst hvEq
      exact hnewDef
    · simp only [hke, ↓reduceIte] at hv
      exact hwf.defBeforeUse k hkSz v hv
  · intro k hk o ho d hd
    have hkSz : k < g.nodes.size := by simpa [rewriteUnaryNodeInPlace] using hk
    have ho' : o ∈ (g.nodes[k]'hkSz).outputs.toList := by
      rw [← houtSame k hkSz]; exact ho
    exact hwf.nodeOutputsPositive k hkSz o ho' d hd
  · intro v hv
    change v ∈ g'.allDefinedIds
    rw [hallEq]
    exact hwf.outputsValid v hv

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
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout
    simp only [rewriteUnaryNodeInPlace, hInMatch, ↓reduceIte]
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      -- Split `g.nodes.toList` into `pre ++ [nd] ++ post` around `idx`
      have hsplit : g.nodes.toList =
          g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by
        have hdrop : g.nodes.toList.drop idx = g.nodes[idx] :: g.nodes.toList.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hidx)]; rfl
        calc g.nodes.toList
            = g.nodes.toList.take idx ++ g.nodes.toList.drop idx := (List.take_append_drop idx _).symm
          _ = g.nodes.toList.take idx ++ (g.nodes[idx] :: g.nodes.toList.drop (idx + 1)) := by rw [hdrop]
          _ = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by
              simp [List.append_assoc]
      have hsplit' : (g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[xId] }).toList =
          g.nodes.toList.take idx ++ [{ g.nodes[idx] with op := newOp, inputs := #[xId] }] ++ g.nodes.toList.drop (idx + 1) := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega
        · intro k hk1 hk2
          have hkSz : k < g.nodes.size := by simpa using hk1
          simp only [Array.getElem_toList, Array.getElem_modify]
          by_cases hlt : k < idx
          · have hne : idx ≠ k := by omega
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega),
                List.getElem_append_left (by simp; omega), List.getElem_take]
            rfl
          · by_cases heq : idx = k
            · subst heq
              simp only [↓reduceIte]
              rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]),
                  List.getElem_append_right (by simp; omega)]
              simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
            · have hgt : idx < k := by omega
              simp only [heq, ↓reduceIte]
              rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega)]
              have hlenPre : (g.nodes.toList.take idx ++ [{ g.nodes[idx] with op := newOp, inputs := #[xId] }]).length = idx + 1 := by
                simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
              simp only [hlenPre, List.getElem_drop, Nat.add_sub_cancel' (by omega : idx + 1 ≤ k)]
              rfl
      rw [hsplit, evalNodes_append, evalNodes_append] at hev
      rw [hsplit', evalNodes_append, evalNodes_append]
      cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with
      | none => simp [hevPre] at hev
      | some envIdx =>
        simp only [hevPre] at hev
        -- Extract `tx` and `tmid` by splitting `g.nodes.toList.take idx` at `j < idx`!
        have hsplitPre : g.nodes.toList.take idx =
            g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
          have hjTake : j < (g.nodes.toList.take idx).length := by simp; omega
          have hdrop : (g.nodes.toList.take idx).drop j = g.nodes[j] :: (g.nodes.toList.take idx).drop (j + 1) := by
            rw [List.drop_eq_getElem_cons hjTake]; simp [List.getElem_take]
          calc g.nodes.toList.take idx
              = (g.nodes.toList.take idx).take j ++ (g.nodes.toList.take idx).drop j := (List.take_append_drop j _).symm
            _ = g.nodes.toList.take j ++ (g.nodes[j] :: (g.nodes.toList.take idx).drop (j + 1)) := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj), hdrop]
            _ = g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
                simp [List.append_assoc]
        have hevPre2 := hevPre
        rw [hsplitPre, evalNodes_append, evalNodes_append] at hevPre2
        cases hevJPre : evalNodes sem env (g.nodes.toList.take j) with
        | none => simp [hevJPre] at hevPre2
        | some envJ =>
          simp only [hevJPre] at hevPre2
          cases hevJNd : evalNode sem envJ g.nodes[j] with
          | none => simp [evalNodes, hevJNd] at hevPre2
          | some envAfterJ =>
            simp only [evalNodes, hevJNd] at hevPre2
            unfold evalNode at hevJNd
            rw [hJIn, hJOut] at hevJNd
            simp only [List.map_cons, List.map_nil] at hevJNd
            cases hluX : envJ xId with
            | none => simp [lookupAll, hluX] at hevJNd
            | some tx =>
              simp only [lookupAll, hluX] at hevJNd
              cases hopJ : sem.evalOp g.nodes[j].op [tx] [midTy] with
              | none => simp [hopJ] at hevJNd
              | some outJ =>
                simp only [hopJ] at hevJNd
                cases outJ with
                | nil => simp [shapesMatch] at hevJNd
                | cons tmid restJ =>
                  cases restJ with
                  | cons _ _ => simp [shapesMatch] at hevJNd
                  | nil =>
                    split at hevJNd
                    · simp only [Option.some.injEq] at hevJNd
                      subst hevJNd
                      -- Neither `xId` nor `midId` is overwritten between `j` and `idx`!
                      have hnodupJ : (g.allDefinedIdsBefore (j + 1) ++
                          (g.nodes.toList.drop (j + 1)).flatMap IRNode.outputIds).Nodup := by
                        rw [← allDefinedIds_split g (j + 1)]; exact hwf.uniqueIds
                      have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
                        rw [List.drop_take]; exact List.take_sublist _ _
                      have hxBeforeJ : xId ∈ g.allDefinedIdsBefore j :=
                        hwf.defBeforeUse j (by omega) xId (by rw [hJIn]; exact List.mem_cons_self ..)
                      have hnotXMid : xId ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := by
                        intro hmem
                        have hmemD := (sublist_flatMap IRNode.outputIds hsubMid).subset hmem
                        apply nodup_append_disjoint hnodupJ xId _ hmemD
                        unfold SSAGraph.allDefinedIdsBefore at hxBeforeJ ⊢
                        rcases List.mem_append.mp hxBeforeJ with h1 | h2
                        · exact List.mem_append_left _ h1
                        · refine List.mem_append_right _ ?_
                          have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take (j + 1)) := by
                            have : g.nodes.toList.take j = (g.nodes.toList.take (j + 1)).take j := by
                              rw [List.take_take, Nat.min_eq_left (by omega)]
                            rw [this]; exact List.take_sublist _ _
                          exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
                      have hnotMidMid : midId ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := by
                        intro hmem
                        have hmemD := (sublist_flatMap IRNode.outputIds hsubMid).subset hmem
                        apply nodup_append_disjoint hnodupJ midId _ hmemD
                        unfold SSAGraph.allDefinedIdsBefore
                        refine List.mem_append_right _ ?_
                        exact List.mem_flatMap.mpr ⟨g.nodes[j], by
                          have : (g.nodes.toList.take (j + 1))[j]'(by simp; omega) = g.nodes[j] := by
                            simp [List.getElem_take]
                          rw [← this]; exact List.getElem_mem _, by
                            unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..⟩
                      have hxNeMid : xId ≠ midId := by
                        intro heq
                        have hnodupJ0 := hwf.uniqueIds
                        rw [allDefinedIds_split g j] at hnodupJ0
                        have hInDrop : midId ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
                          List.mem_flatMap.mpr ⟨g.nodes[j], by
                            have : (g.nodes.toList.drop j)[0]'(by simp; omega) = g.nodes[j] := by
                              simp [List.getElem_drop]
                            rw [← this]; exact List.getElem_mem _, by
                              unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..⟩
                        exact nodup_append_disjoint hnodupJ0 xId hxBeforeJ (heq ▸ hInDrop)
                      have hEnvX : envIdx xId = some tx := by
                        rw [evalNodes_not_mem_preserved sem _ _ _ xId hnotXMid hevPre2]
                        simp [bindOutputs, Env.set, hxNeMid, hluX]
                      have hEnvMid : envIdx midId = some tmid := by
                        rw [evalNodes_not_mem_preserved sem _ _ _ midId hnotMidMid hevPre2]
                        simp [bindOutputs, Env.set]
                      -- Now show node `idx` in `g'` produces the EXACT SAME `envAfter` as node `idx` in `g`!
                      cases hevI : evalNode sem envIdx g.nodes[idx] with
                      | none => simp [evalNodes, hevI] at hev
                      | some envAfter =>
                        simp only [evalNodes, hevI] at hev
                        unfold evalNode at hevI
                        rw [hIIn, hIOut] at hevI
                        simp only [lookupAll, hEnvMid, List.map_cons, List.map_nil] at hevI
                        cases hopI : sem.evalOp g.nodes[idx].op [tmid] [outTy] with
                        | none => simp [hopI] at hevI
                        | some outI =>
                          simp only [hopI] at hevI
                          cases outI with
                          | nil => simp [shapesMatch] at hevI
                          | cons tout restI =>
                            cases restI with
                            | cons _ _ => simp [shapesMatch] at hevI
                            | nil =>
                              split at hevI
                              · rename_i hsmI
                                simp only [Option.some.injEq] at hevI
                                subst hevI
                                have hopNew := hcomp tx tmid tout hopJ hopI
                                have hevNew : evalNode sem envIdx { g.nodes[idx] with op := newOp, inputs := #[xId] } =
                                    some (bindOutputs envIdx [(outId, outTy)] [tout]) := by
                                  unfold evalNode
                                  rw [hIOut]
                                  simp only [lookupAll, hEnvX, List.map_cons, List.map_nil, hopNew, hsmI, ↓reduceIte]
                                simp only [evalNodes, hevNew, hev]
                                exact hout
                              · cases hevI
                    · cases hevJNd

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeId`
    (`Transpose(x, idPerm)` with rank matching `inTy` → `x`). -/
theorem evalGraph_viewSimplify_transpose_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeId (Op := Op)).PreservesWF ∧ (ruleTransposeId (Op := Op)).PreservesSem sem := by
  constructor
  · intro g g' hwf happ
    unfold ruleTransposeId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i perm inId outId outTy hCore hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · simp only [Option.some.injEq] at hmatch
          subst hmatch
          exact eliminateUnaryIdentityNode_preservesWF hwf hidx' hIn hOut
        · cases hmatch
    · cases hmatch
  · intro g g' hwf happ
    unfold ruleTransposeId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i perm inId outId outTy hCore hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          obtain ⟨hIdPerm, _⟩ := hCond
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          apply eliminateUnaryIdentityNode_preservesSem sem hwf hidx' hIn hOut
          intro _ t res _ _ hop
          rw [hlaw.transpose_law g.nodes[idx].op perm t outTy hCore] at hop
          simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
          obtain ⟨r, hr, rfl⟩ := hop
          have hlen : perm.size = t.shape.length ∧ ∀ d ∈ t.shape, d > 0 := by
            unfold evalTranspose at hr
            split at hr
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exact ⟨hc.1.2, (list_all_pos_iff t.shape).mp hc.2⟩
            · cases hr
          have hpEq : perm = idPerm t.shape.length := by
            rw [← hlen.1]
            exact (isIdentityPerm_iff perm).mp hIdPerm
          rw [hpEq, evalTranspose_id t hlen.2, Option.some.injEq] at hr
          exact hr.symm
        · cases hmatch
    · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeCompose`
    (`Transpose(Transpose(x, p1), p2) → Transpose(x, composePerm p1 p2)`). -/
theorem evalGraph_viewSimplify_transpose_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeCompose (Op := Op)).PreservesWF ∧ (ruleTransposeCompose (Op := Op)).PreservesSem sem := by
  constructor
  · intro g g' hwf happ
    unfold ruleTransposeCompose at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i p2 midId outId outTy _ _ _
      cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
      | none => simp [hfp] at hmatch
      | some pnd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
        split at hmatch
        · rename_i p1 xId _ hJIn
          split at hmatch
          · simp only [Option.some.injEq] at hmatch
            subst hmatch
            have hxDefJ : xId ∈ g.allDefinedIdsBefore j := by
              have hJIn' : (g.nodes[j]'(by simpa using hjLen)).inputs.toList = [xId] := by
                have : g.nodes[j]'(by simpa using hjLen) = pnd := hgetJ
                rw [this]; exact hJIn
              exact hwf.defBeforeUse j (by simpa using hjLen) xId (by rw [hJIn']; exact List.mem_cons_self ..)
            have hxDefIdx : xId ∈ g.allDefinedIdsBefore idx := by
              unfold SSAGraph.allDefinedIdsBefore at hxDefJ ⊢
              rcases List.mem_append.mp hxDefJ with h1 | h2
              · exact List.mem_append_left _ h1
              · refine List.mem_append_right _ ?_
                have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take idx) := by
                  have : g.nodes.toList.take j = (g.nodes.toList.take idx).take j := by
                    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjLt)]
                  rw [this]; exact List.take_sublist _ _
                exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
            exact rewriteUnaryNodeInPlace_preservesWF hwf hidx' _ xId hxDefIdx
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · intro g g' hwf happ
    unfold ruleTransposeCompose at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i p2 midId outId outTy hCore2 hIIn hIOut
      cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
      | none => simp [hfp] at hmatch
      | some pnd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
        have hgetJ' : g.nodes[j]'(by simpa using hjLen) = pnd := hgetJ
        split at hmatch
        · rename_i p1 xId hCore1 hJIn
          split at hmatch
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨hv1, hv2⟩, hsz⟩ := hcond
            have hp1 : ValidPerm p1 := (isValidPerm_iff p1).mp hv1
            have hp2 : ValidPerm p2 := (isValidPerm_iff p2).mp hv2
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            apply rewriteUnaryNodeInPlace_preservesSem sem hwf hjLt hidx'
              (hgetJ'.symm ▸ hJIn) (hgetJ'.symm ▸ hJOut) hIIn hIOut
            intro tx tmid tout hopJ hopI
            rw [hgetJ'] at hopJ
            rw [hlaw.transpose_law pnd.op p1 tx midTy hCore1] at hopJ
            rw [hlaw.transpose_law g.nodes[idx].op p2 tmid outTy hCore2] at hopI
            rw [hlaw.transpose_law _ (composePerm p1 p2) tx outTy (HasCoreOps.asCore_ofCore _)]
            simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopJ hopI ⊢
            obtain ⟨r1, hr1, rfl⟩ := hopJ
            obtain ⟨r2, hr2, rfl⟩ := hopI
            refine ⟨r2, ?_, rfl⟩
            rw [← evalTranspose_compose p1 p2 tx r1 hp1 hp2 hsz hr1]
            exact hr2
          · cases hmatch
        · cases hmatch
    · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeId` (`Reshape(x, inShape) → x`). -/
theorem evalGraph_viewSimplify_reshape_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeId (Op := Op)).PreservesWF ∧ (ruleReshapeId (Op := Op)).PreservesSem sem := by
  constructor
  · intro g g' hwf happ
    unfold ruleReshapeId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i targetShape inId outId outTy _ hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · simp only [Option.some.injEq] at hmatch
          subst hmatch
          exact eliminateUnaryIdentityNode_preservesWF hwf hidx' hIn hOut
        · cases hmatch
    · cases hmatch
  · intro g g' hwf happ
    unfold ruleReshapeId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i targetShape inId outId outTy hCore hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · rename_i hshEq
          have htsEq : targetShape = inTy.shape := beq_iff_eq.mp hshEq
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          apply eliminateUnaryIdentityNode_preservesSem sem hwf hidx' hIn hOut
          intro _ t res hshape _ hop
          obtain ⟨htSh, htPos⟩ := hshape inTy hty
          rw [hlaw.reshape_law g.nodes[idx].op targetShape t outTy hCore] at hop
          simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
          obtain ⟨r, hr, rfl⟩ := hop
          have htarArr : targetShape = t.shape.toArray := by
            rw [htsEq, htSh, Array.toArray_toList]
          rw [htarArr, evalReshape_id t htPos, Option.some.injEq] at hr
          exact hr.symm
        · cases hmatch
    · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeCompose`
    (`Reshape(Reshape(x, s1), s2) → Reshape(x, s2)`). -/
theorem evalGraph_viewSimplify_reshape_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeCompose (Op := Op)).PreservesWF ∧ (ruleReshapeCompose (Op := Op)).PreservesSem sem := by
  constructor
  · intro g g' hwf happ
    unfold ruleReshapeCompose at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i s2 midId outId outTy _ _ _
      cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
      | none => simp [hfp] at hmatch
      | some pnd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
        split at hmatch
        · rename_i s1 xId _ hJIn
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          have hxDefJ : xId ∈ g.allDefinedIdsBefore j := by
            have hJIn' : (g.nodes[j]'(by simpa using hjLen)).inputs.toList = [xId] := by
              have : g.nodes[j]'(by simpa using hjLen) = pnd := hgetJ
              rw [this]; exact hJIn
            exact hwf.defBeforeUse j (by simpa using hjLen) xId (by rw [hJIn']; exact List.mem_cons_self ..)
          have hxDefIdx : xId ∈ g.allDefinedIdsBefore idx := by
            unfold SSAGraph.allDefinedIdsBefore at hxDefJ ⊢
            rcases List.mem_append.mp hxDefJ with h1 | h2
            · exact List.mem_append_left _ h1
            · refine List.mem_append_right _ ?_
              have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take idx) := by
                have : g.nodes.toList.take j = (g.nodes.toList.take idx).take j := by
                  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjLt)]
                rw [this]; exact List.take_sublist _ _
              exact (sublist_flatMap IRNode.outputIds hsubT).subset h2
          exact rewriteUnaryNodeInPlace_preservesWF hwf hidx' _ xId hxDefIdx
        · cases hmatch
    · cases hmatch
  · intro g g' hwf happ
    unfold ruleReshapeCompose at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i s2 midId outId outTy hCore2 hIIn hIOut
      cases hfp : findSoleProducerBefore g.nodes.toList idx midId with
      | none => simp [hfp] at hmatch
      | some pnd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
        have hgetJ' : g.nodes[j]'(by simpa using hjLen) = pnd := hgetJ
        split at hmatch
        · rename_i s1 xId hCore1 hJIn
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          apply rewriteUnaryNodeInPlace_preservesSem sem hwf hjLt hidx'
            (hgetJ'.symm ▸ hJIn) (hgetJ'.symm ▸ hJOut) hIIn hIOut
          intro tx tmid tout hopJ hopI
          rw [hgetJ'] at hopJ
          rw [hlaw.reshape_law pnd.op s1 tx midTy hCore1] at hopJ
          rw [hlaw.reshape_law g.nodes[idx].op s2 tmid outTy hCore2] at hopI
          rw [hlaw.reshape_law _ s2 tx outTy (HasCoreOps.asCore_ofCore _)]
          simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopJ hopI ⊢
          obtain ⟨r1, hr1, rfl⟩ := hopJ
          obtain ⟨r2, hr2, rfl⟩ := hopI
          refine ⟨r2, ?_, rfl⟩
          rw [← evalReshape_compose s1 s2 tx r1 hr1]
          exact hr2
        · cases hmatch
    · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleSliceId`
    (`Slice(x, [0..0], inShape, [1..1]) → x`). -/
theorem evalGraph_viewSimplify_slice_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleSliceId (Op := Op)).PreservesWF ∧ (ruleSliceId (Op := Op)).PreservesSem sem := by
  constructor
  · intro g g' hwf happ
    unfold ruleSliceId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i beg en st inId outId outTy _ hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · simp only [Option.some.injEq] at hmatch
          subst hmatch
          exact eliminateUnaryIdentityNode_preservesWF hwf hidx' hIn hOut
        · cases hmatch
    · cases hmatch
  · intro g g' hwf happ
    unfold ruleSliceId at happ
    obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
    have hidx' : idx < g.nodes.size := by simpa using hidx
    simp only [Nat.zero_add] at hmatch
    have hnd : g.nodes.toList[idx] = g.nodes[idx] := rfl
    rw [hnd] at hmatch
    split at hmatch
    · rename_i beg en st inId outId outTy hCore hIn hOut
      cases hty : g.valueType? inId with
      | none => simp [hty] at hmatch
      | some inTy =>
        simp only [hty] at hmatch
        split at hmatch
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hbeg, hen⟩, hst⟩ := hcond
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          apply eliminateUnaryIdentityNode_preservesSem sem hwf hidx' hIn hOut
          intro _ t res hshape _ hop
          obtain ⟨htSh, htPos⟩ := hshape inTy hty
          rw [hlaw.slice_law g.nodes[idx].op beg en st t outTy hCore] at hop
          simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
          obtain ⟨r, hr, rfl⟩ := hop
          have hrLen : inTy.shape.size = t.shape.length := by rw [htSh, Array.length_toList]
          have henArr : en = t.shape.toArray := by rw [hen, htSh, Array.toArray_toList]
          rw [hbeg, hst, hrLen, henArr, evalSlice_id t htPos, Option.some.injEq] at hr
          exact hr.symm
        · cases hmatch
    · cases hmatch

/-- Full end-to-end soundness & functional equivalence of the polymorphic `viewSimplify` pass
    (composing `evalGraph_applyRewrites` over all 5 `viewSimplifyRules` + `wellFormed_dce` + `evalGraph_dce`). -/
theorem evalGraph_viewSimplify {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) (fuel : Nat) :
    PreservesWF (fun g => viewSimplify (Op := Op) g fuel) ∧
    PreservesSem sem (fun g => viewSimplify (Op := Op) g fuel) := by
  have hrules : ∀ r ∈ viewSimplifyRules (Op := Op), r.PreservesWF ∧ r.PreservesSem sem := by
    intro r hr
    unfold viewSimplifyRules at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact evalGraph_viewSimplify_transpose_id sem hlaw
    · exact evalGraph_viewSimplify_transpose_compose sem hlaw
    · exact evalGraph_viewSimplify_reshape_id sem hlaw
    · exact evalGraph_viewSimplify_reshape_compose sem hlaw
    · exact evalGraph_viewSimplify_slice_id sem hlaw
  constructor
  · intro g hwf
    unfold viewSimplify
    have hwf1 := (evalGraph_applyRewrites sem (if fuel == 0 then 4 * g.nodes.size + 16 else fuel)
      viewSimplifyRules hrules).1 g hwf
    exact wellFormed_dce _ hwf1
  · intro g hwf env outs hout
    unfold viewSimplify
    have hrew := evalGraph_applyRewrites sem (if fuel == 0 then 4 * g.nodes.size + 16 else fuel)
      viewSimplifyRules hrules
    have hwf1 := hrew.1 g hwf
    have hout1 := hrew.2 g hwf env outs hout
    exact evalGraph_dce sem _ hwf1 env outs hout1

/-- `mkCoreSemantics` satisfies `CoreViewLawful` for any compute oracle. -/
theorem mkCoreSemantics_lawful {α : Type}
    (evalCompute : CoreOp → List (TensorVal α) → List TensorType → Option (List (TensorVal α)))
    (hComputeLen : ∀ op ins outTys outs, evalCompute op ins outTys = some outs → outs.length = outTys.length) :
    CoreViewLawful (mkCoreSemantics evalCompute hComputeLen) := by
  constructor
  · intro op perm t outTy h
    have heq : op = .transpose perm := Option.some.inj h
    subst heq; rfl
  · intro op sh t outTy h
    have heq : op = .reshape sh := Option.some.inj h
    subst heq; rfl
  · intro op beg en st t outTy h
    have heq : op = .slice beg en st := Option.some.inj h
    subst heq; rfl
  · intro op ax ts outTy h
    have heq : op = .concat ax := Option.some.inj h
    subst heq; rfl

end Vane.Proofs
