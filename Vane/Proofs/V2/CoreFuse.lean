module

public import Vane.Spec.FrozenCoreFuse
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify

public section

namespace Vane.Proofs.V2

open Vane.IR
open Vane.Conv
open Vane.Lut
open Vane.Spec
open Vane.Proofs

-- ============================================================================
-- 1. Shared In-Place Multi-Input Node Rewrite & Producer Evaluation Lemmas
-- ============================================================================

private theorem allDefinedIdsBefore_mono {Op : Type} {g : SSAGraph Op} {j k : Nat}
    (hjk : j ≤ k) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore j) :
    v ∈ g.allDefinedIdsBefore k := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take k) := by
      have : g.nodes.toList.take j = (g.nodes.toList.take k).take j := by
        rw [List.take_take, Nat.min_eq_left hjk]
      rw [this]; exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsubT).subset h2

private theorem flatMap_outputIds_eq_of_outputs_eq {Op : Type} (l1 l2 : List (IRNode Op))
    (hl : l1.length = l2.length)
    (hall : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) :
    l1.flatMap IRNode.outputIds = l2.flatMap IRNode.outputIds := by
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

theorem rewriteNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hnewDef : ∀ v ∈ newInputs.toList, v ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteNodeInPlace g idx newOp newInputs newName?) := by
  let modFn : IRNode Op → IRNode Op := fun nd =>
    { nd with name := newName?.getD nd.name, op := newOp, inputs := newInputs }
  let g' := rewriteNodeInPlace g idx newOp newInputs newName?
  have hsz : g'.nodes.size = g.nodes.size := by simp [g', rewriteNodeInPlace]
  have houtSame : ∀ k (hk : k < g.nodes.size), (g'.nodes[k]'(by omega)).outputs = g.nodes[k].outputs := by
    intro k hk
    change ((g.nodes.modify idx modFn)[k]'(by simp [hk])).outputs = g.nodes[k].outputs
    rw [Array.getElem_modify]; split <;> rfl
  have hallBeforeEq : ∀ k, g'.allDefinedIdsBefore k = g.allDefinedIdsBefore k := by
    intro k
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
    congr 1
    apply flatMap_outputIds_eq_of_outputs_eq _ _ (by simp [hsz])
    intro i _ h2
    simp only [List.getElem_take]
    exact houtSame i (by simp at h2; omega)
  have hallEq : g'.allDefinedIds = g.allDefinedIds := by
    have h1 : g'.allDefinedIds = g'.allDefinedIdsBefore g.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp [hsz])]
    have h2 : g.allDefinedIds = g.allDefinedIdsBefore g.nodes.size := by
      unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp)]
    rw [h1, h2, hallBeforeEq]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, by rw [hallEq]; exact hwf.uniqueIds, ?_, ?_, ?_⟩
  · intro k hk v hv
    have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
    change v ∈ g'.allDefinedIdsBefore k; rw [hallBeforeEq]
    have hget : (rewriteNodeInPlace g idx newOp newInputs newName?).nodes[k]'hk =
        if idx = k then modFn (g.nodes[k]'hkSz) else g.nodes[k]'hkSz := by
      change (g.nodes.modify idx modFn)[k]'(by simp [hkSz]) = _; rw [Array.getElem_modify]
    rw [hget] at hv
    by_cases hke : idx = k
    · subst hke; simp only [↓reduceIte, modFn] at hv; exact hnewDef v hv
    · simp only [hke, ↓reduceIte] at hv; exact hwf.defBeforeUse k hkSz v hv
  · intro k hk o ho d hd
    have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
    exact hwf.nodeOutputsPositive k hkSz o (by rw [← houtSame k hkSz]; exact ho) d hd
  · intro v hv; change v ∈ g'.allDefinedIds; rw [hallEq]; exact hwf.outputsValid v hv

theorem rewriteNodeInPlace_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name
        op := newOp
        inputs := newInputs } = some envAfter) :
    SemRefines sem g (rewriteNodeInPlace g idx newOp newInputs newName?) := by
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout
    simp only [rewriteNodeInPlace, hInMatch, ↓reduceIte]
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      have hsplit : g.nodes.toList =
          g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by
        have hdrop : g.nodes.toList.drop idx = g.nodes[idx] :: g.nodes.toList.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hidx)]; rfl
        calc g.nodes.toList
            = g.nodes.toList.take idx ++ g.nodes.toList.drop idx := (List.take_append_drop idx _).symm
          _ = g.nodes.toList.take idx ++ (g.nodes[idx] :: g.nodes.toList.drop (idx + 1)) := by rw [hdrop]
          _ = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) := by simp [List.append_assoc]
      let newNd : IRNode Op := { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs }
      have hsplit' : (g.nodes.modify idx fun nd =>
            { nd with name := newName?.getD nd.name, op := newOp, inputs := newInputs }).toList =
          g.nodes.toList.take idx ++ [newNd] ++ g.nodes.toList.drop (idx + 1) := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega
        · intro k hk1 _
          have hkSz : k < g.nodes.size := by simpa using hk1
          simp only [Array.getElem_toList, Array.getElem_modify]
          by_cases hlt : k < idx
          · have hne : idx ≠ k := by omega
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega),
                List.getElem_append_left (by simp; omega), List.getElem_take]; rfl
          · by_cases heq : idx = k
            · subst heq; simp only [↓reduceIte]
              rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]),
                  List.getElem_append_right (by simp; omega)]
              simp [Nat.min_eq_left (Nat.le_of_lt hidx), newNd]
            · simp only [heq, ↓reduceIte]
              rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]; omega)]
              have hlenPre : (g.nodes.toList.take idx ++ [newNd]).length = idx + 1 := by
                simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
              simp only [hlenPre, List.getElem_drop, Nat.add_sub_cancel' (by omega : idx + 1 ≤ k)]; rfl
      rw [hsplit, evalNodes_append, evalNodes_append] at hev
      rw [hsplit', evalNodes_append, evalNodes_append]
      cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with
      | none => simp [hevPre] at hev
      | some envIdx =>
        simp only [hevPre] at hev
        cases hevI : evalNode sem envIdx g.nodes[idx] with
        | none => simp [evalNodes, hevI] at hev
        | some envAfter =>
          simp only [evalNodes, hevI] at hev
          have hevNew := hstep env envIdx envAfter hInMatch hevPre hevI
          simp only [evalNodes, newNd, hevNew, hev]
          exact hout

theorem evalNodes_take_node_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {midId : ValueId} {midTy : TensorType}
    (hJOut : (g.nodes[j]'(by omega)).outputs.toList = [(midId, midTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ inVals tmid,
      lookupAll envIdx (g.nodes[j]'(by omega)).inputs.toList = some inVals ∧
      envIdx midId = some tmid ∧
      sem.evalOp (g.nodes[j]'(by omega)).op inVals [midTy] = some [tmid] := by
  have hjSz : j < g.nodes.size := by omega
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
  rw [hsplitPre, evalNodes_append, evalNodes_append] at hevPre
  cases hevJPre : evalNodes sem env (g.nodes.toList.take j) with
  | none => simp [hevJPre] at hevPre
  | some envJ =>
    simp only [hevJPre] at hevPre
    cases hevJNd : evalNode sem envJ g.nodes[j] with
    | none => simp [evalNodes, hevJNd] at hevPre
    | some envAfterJ =>
      simp only [evalNodes, hevJNd] at hevPre
      unfold evalNode at hevJNd
      rw [hJOut] at hevJNd
      simp only [List.map_cons, List.map_nil] at hevJNd
      cases hlu : lookupAll envJ g.nodes[j].inputs.toList with
      | none => simp [hlu] at hevJNd
      | some inVals =>
        simp only [hlu] at hevJNd
        cases hopJ : sem.evalOp g.nodes[j].op inVals [midTy] with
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
                have hnodupJ : (g.allDefinedIdsBefore (j + 1) ++
                    (g.nodes.toList.drop (j + 1)).flatMap IRNode.outputIds).Nodup := by
                  rw [← allDefinedIds_split g (j + 1)]; exact hwf.uniqueIds
                have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
                  rw [List.drop_take]; exact List.take_sublist _ _
                have hnotMidMid : midId ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := by
                  intro hmem
                  apply nodup_append_disjoint hnodupJ midId _ ((sublist_flatMap IRNode.outputIds hsubMid).subset hmem)
                  unfold SSAGraph.allDefinedIdsBefore
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j], ?_, ?_⟩)
                  · have : (g.nodes.toList.take (j + 1))[j]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_take]
                    rw [← this]; exact List.getElem_mem _
                  · unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..
                have hEnvMid : envIdx midId = some tmid := by
                  rw [evalNodes_not_mem_preserved sem _ _ _ midId hnotMidMid hevPre]
                  simp [bindOutputs, Env.set]
                have hAgreeIns : ∀ v ∈ g.nodes[j].inputs.toList, envIdx v = envJ v := by
                  intro v hv
                  have hvBeforeJ : v ∈ g.allDefinedIdsBefore j := hwf.defBeforeUse j hjSz v hv
                  have hvNeMid : v ≠ midId := by
                    intro heq
                    have hnodupJ0 := hwf.uniqueIds
                    rw [allDefinedIds_split g j] at hnodupJ0
                    have hInDrop : midId ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
                      List.mem_flatMap.mpr ⟨g.nodes[j], by
                        have : (g.nodes.toList.drop j)[0]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_drop]
                        rw [← this]; exact List.getElem_mem _, by
                          unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..⟩
                    exact nodup_append_disjoint hnodupJ0 v hvBeforeJ (heq ▸ hInDrop)
                  have hnotVMid : v ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := by
                    intro hmem
                    exact nodup_append_disjoint hnodupJ v (allDefinedIdsBefore_mono (by omega) hvBeforeJ)
                      ((sublist_flatMap IRNode.outputIds hsubMid).subset hmem)
                  rw [evalNodes_not_mem_preserved sem _ _ _ v hnotVMid hevPre]
                  simp [bindOutputs, Env.set, hvNeMid]
                exact ⟨inVals, tmid, by rw [lookupAll_congr hAgreeIns]; exact hlu, hEnvMid, hopJ⟩
              · cases hevJNd

-- ============================================================================
-- 2. Non-Vacuity Witness (`CoreFuseLawsInhabited`) over `Rat`
-- ============================================================================

private def ratMapTensor (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

private def ratSig (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFn : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSig
  | .lut .silu => fun q => q * ratSig q
  | .lut _ => id

private def ratNeActFn : NeActSpec → Rat → Rat
  | .relu => ratActFn .relu
  | .copy => id
  | .lut s => ratActFn (.lut s)

private def ratConstTensor (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

private def ratCoreEvalOp : CoreOp → List (TensorVal Rat) → List TensorType → Option (List (TensorVal Rat))
  | .lut neAct, [t], [outTy] =>
    if t.shape == outTy.shape.toList then some [ratMapTensor (ratNeActFn neAct) t] else none
  | .elemBinary .mul, [a, b], [outTy] =>
    if h : a.shape = b.shape then
      if a.shape == outTy.shape.toList then
        some [{ shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }]
      else none
    else none
  | .conv _ _ _ _ _ _ _ act, x :: _, [outTy] =>
    if x.shape == outTy.shape.toList then some [ratMapTensor (ratActFn act) x] else none
  | _, _, _ => none

private def ratCoreSemantics : OpSemantics CoreOp Rat where
  evalOp := ratCoreEvalOp
  evalOp_len op ins outTys outs h := by
    unfold ratCoreEvalOp at h
    split at h
    · split at h <;> cases h; rfl
    · split at h
      · split at h <;> cases h; rfl
      · cases h
    · split at h <;> cases h; rfl
    · cases h

theorem coreFuseLawsInhabited : CoreFuseLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let x1 := ratConstTensor [1, 1, 1, 1] 1
  refine ⟨ratCoreSemantics, ?_, ?_, ?_, ?_, ?_⟩
  · -- SiluFusionLaw
    intro x s y sigTy outTy _ hsig hmul
    dsimp only [ratCoreSemantics, ratCoreEvalOp] at hsig
    split at hsig
    · simp only [Option.some.injEq, List.cons.injEq, and_true] at hsig; subst hsig
      have hsh : (ratMapTensor (ratNeActFn (.lut .sigmoid)) x).shape = x.shape := rfl
      rcases hmul with hmul | hmul <;>
        (dsimp only [ratCoreSemantics, ratCoreEvalOp] at hmul; simp only [hsh, ↓reduceDIte] at hmul)
      · split at hmul
        · rename_i hEqTy; simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
          simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte]; rfl
        · cases hmul
      · split at hmul
        · rename_i hEqTy; simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
          simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte,
            Option.some.injEq, List.cons.injEq, and_true, ratMapTensor, ratNeActFn, ratActFn]
          congr 1; funext i; exact Rat.mul_comm (x.data i) (ratSig (x.data i))
        · cases hmul
    · cases hsig
  · -- ConvActFusionLaw
    intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq
    cases convIns with
    | nil => simp [ratCoreSemantics, ratCoreEvalOp] at hConv
    | cons x rest =>
      dsimp only [ratCoreSemantics, ratCoreEvalOp] at hConv
      split at hConv
      · rename_i hShapeEq
        simp only [Option.some.injEq, List.cons.injEq, and_true] at hConv; subst hConv
        dsimp only [ratCoreSemantics, ratCoreEvalOp] at hLut
        have hsh : (ratMapTensor (ratActFn .none) x).shape == convTy.shape.toList := hShapeEq
        simp only [hsh, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hLut; subst hLut
        have hfn : ratNeActFn neAct = ratActFn convAct := by
          cases neAct <;> simp [neActToConvAct] at hAct <;> subst hAct <;> rfl
        simp only [ratCoreSemantics, ratCoreEvalOp, hShapeEq, ↓reduceIte, hfn]; rfl
      · cases hConv
  · -- Non-vacuity 1: SiluFusionLaw hypotheses fire on concrete tensors
    let s := ratMapTensor (ratNeActFn (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · -- Non-vacuity 2: ConvActFusionLaw hypotheses fire on concrete tensors
    let c := ratMapTensor (ratActFn .none) x1
    exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], c, ratMapTensor (ratNeActFn .relu) c, ty1, rfl, rfl⟩
  · -- Non-vacuity 3: conv genuinely depends on its input (two distinct outputs)
    let x2 := ratConstTensor [1, 1, 1, 1] 2
    let c1 := ratMapTensor (ratActFn .none) x1
    let c2 := ratMapTensor (ratActFn .none) x2
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], [x2, x1], c1, c2, ty1, rfl, rfl, ?_⟩
    intro heq
    have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
    simp [c1, c2, x1, x2, ratMapTensor, ratActFn, ratConstTensor, shapeProd] at h0

private theorem dtype_eq_of_beq {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

private theorem tensorType_eq_of_beq {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a with
  | mk sa da =>
    cases b with
    | mk sb db =>
      change ((sa == sb) && (da == db)) = true at h
      rw [Bool.and_eq_true] at h
      rw [beq_iff_eq.mp h.1, dtype_eq_of_beq h.2]

-- ============================================================================
-- 3. `ruleFuseSilu` & `fuseSiluCore` Soundness + WF Preservation
-- ============================================================================

private theorem siluCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (h : siluCheckSide g idx outTy sigId xId = some g') :
    WellFormed g' := by
  unfold siluCheckSide at h
  split at h
  · cases hfp : findSoleProducerBefore g.nodes.toList idx sigId with
    | none => simp [hfp] at h
    | some pnd =>
      simp only [hfp] at h
      obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
      split at h
      · rename_i inId outIdJ sigTy _ hJIn _
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hInEq : inId = xId := beq_iff_eq.mp hcond.1
          subst hInEq
          simp only [Option.some.injEq] at h
          subst h
          have hjSz : j < g.nodes.size := by simpa using hjLen
          have hxDefJ : inId ∈ g.allDefinedIdsBefore j := by
            have hJIn' : (g.nodes[j]'hjSz).inputs.toList = [inId] := by rw [show g.nodes[j]'hjSz = pnd from hgetJ]; exact hJIn
            exact hwf.defBeforeUse j hjSz inId (by rw [hJIn']; exact List.mem_cons_self ..)
          apply rewriteNodeInPlace_preservesWF hwf hidx (.lut (.lut .silu)) #[inId]
          intro v hv
          have hvEq : v = inId := by simpa using hv
          subst hvEq; exact allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) hxDefJ
        · cases h
      · cases h
  · cases h

private theorem siluCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId outId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [xId, sigId] ∨ g.nodes[idx].inputs.toList = [sigId, xId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (h : siluCheckSide g idx outTy sigId xId = some g') :
    SemRefines sem g g' := by
  unfold siluCheckSide at h
  split at h
  · cases hfp : findSoleProducerBefore g.nodes.toList idx sigId with
    | none => simp [hfp] at h
    | some pnd =>
      simp only [hfp] at h
      obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
      have hjSz : j < g.nodes.size := by simpa using hjLen
      have hgetJ' : g.nodes[j]'hjSz = pnd := hgetJ
      split at h
      · rename_i inId outIdJ sigTy hJOp hJIn hJOut1
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hInEq : inId = xId := beq_iff_eq.mp hcond.1
          have hSigOutEq : sigTy = outTy := tensorType_eq_of_beq hcond.2
          have hMidEq : midTy = sigTy := by
            rw [hJOut0] at hJOut1
            exact congrArg Prod.snd (List.cons.inj hJOut1).1
          have hMidOutEq : midTy = outTy := hMidEq.trans hSigOutEq
          subst hInEq
          simp only [Option.some.injEq] at h
          subst h
          apply rewriteNodeInPlace_preservesSem sem hidx (.lut (.lut .silu)) #[inId]
          intro env envIdx envAfter _ hevPre hevI
          obtain ⟨inVals, ts, hluJ, hEnvSig, hopJ⟩ :=
            evalNodes_take_node_at_j sem hwf hjLt hidx (hgetJ'.symm ▸ hJOut0) hevPre
          rw [hgetJ', hJIn] at hluJ
          rw [hgetJ', hJOp] at hopJ
          cases hEnvX : envIdx inId with
          | none => simp [lookupAll, hEnvX] at hluJ
          | some tx =>
            simp only [lookupAll, hEnvX, Option.some.injEq] at hluJ
            subst hluJ
            unfold evalNode at hevI ⊢
            rw [hOp, hOut] at hevI
            rw [hOut]
            simp only [List.map_cons, List.map_nil] at hevI ⊢
            have hmulIn : ∃ mulIns, lookupAll envIdx g.nodes[idx].inputs.toList = some mulIns ∧
                (mulIns = [tx, ts] ∨ mulIns = [ts, tx]) := by
              rcases hIn with hIn1 | hIn2
              · exact ⟨[tx, ts], by simp [hIn1, lookupAll, hEnvX, hEnvSig], Or.inl rfl⟩
              · exact ⟨[ts, tx], by simp [hIn2, lookupAll, hEnvX, hEnvSig], Or.inr rfl⟩
            obtain ⟨mulIns, hluI, hmulIns⟩ := hmulIn
            rw [hluI] at hevI
            cases hopI : sem.evalOp (.elemBinary .mul) mulIns [outTy] with
            | none => simp [hopI] at hevI
            | some outI =>
              simp only [hopI] at hevI
              match outI, hevI with
              | [ty], hevI =>
                split at hevI
                · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                  have hmulOp : sem.evalOp (.elemBinary .mul) [tx, ts] [outTy] = some [ty] ∨
                      sem.evalOp (.elemBinary .mul) [ts, tx] [outTy] = some [ty] := by
                    rcases hmulIns with rfl | rfl <;> simp [hopI]
                  have hsilu := hlaw tx ts ty midTy outTy hMidOutEq hopJ hmulOp
                  simp only [lookupAll, hEnvX, hsilu, hsmI, ↓reduceIte]
                · cases hevI
              | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
        · cases h
      · cases h
  · cases h

theorem ruleFuseSilu_preservesWF : ruleFuseSilu.PreservesWF := by
  intro g g' hwf happ
  unfold ruleFuseSilu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i a b outId outTy _ _ _
    cases h1 : siluCheckSide g idx outTy b a with
    | some g1 => rw [h1] at hmatch; cases hmatch; exact siluCheckSide_wf hwf hidx' h1
    | none => rw [h1] at hmatch; exact siluCheckSide_wf hwf hidx' hmatch
  · cases hmatch

theorem ruleFuseSilu_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem) : ruleFuseSilu.PreservesSem sem := by
  intro g g' hwf happ
  unfold ruleFuseSilu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i a b outId outTy hOp hIn hOut
    cases h1 : siluCheckSide g idx outTy b a with
    | some g1 =>
      rw [h1] at hmatch; cases hmatch
      exact siluCheckSide_sem sem hlaw hwf hidx' hOp (Or.inl hIn) hOut h1
    | none =>
      rw [h1] at hmatch
      exact siluCheckSide_sem sem hlaw hwf hidx' hOp (Or.inr hIn) hOut hmatch
  · cases hmatch

-- ============================================================================
-- 4. `ruleFuseConvAct` & `fuseConvActCore` Soundness + WF Preservation
-- ============================================================================

theorem ruleFuseConvAct_preservesWF : ruleFuseConvAct.PreservesWF := by
  intro g g' hwf happ
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i neAct inId actOutId actOutTy _ _ _
    cases hna : neActToConvAct neAct with
    | none => simp [hna] at hmatch
    | some convAct =>
      simp only [hna] at hmatch
      split at hmatch
      · cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
        | none => simp [hfp] at hmatch
        | some convNd =>
          simp only [hfp] at hmatch
          obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
          have hjSz : j < g.nodes.size := by simpa using hjLen
          have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
          split at hmatch
          · rename_i kh kw sh sw pads groups hasBias convOutId convOutTy _ _
            split at hmatch
            · simp only [Option.some.injEq] at hmatch
              subst hmatch
              apply rewriteNodeInPlace_preservesWF hwf hidx'
                (.conv kh kw sh sw pads groups hasBias convAct) convNd.inputs (some convNd.name)
              intro v hv
              exact allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) (hwf.defBeforeUse j hjSz v (by rw [hgetJ']; exact hv))
            · cases hmatch
          · cases hmatch
      · cases hmatch
  · cases hmatch

theorem ruleFuseConvAct_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvActFusionLaw sem) : ruleFuseConvAct.PreservesSem sem := by
  intro g g' hwf happ
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i neAct inId actOutId actOutTy hIOp hIIn hIOut
    cases hna : neActToConvAct neAct with
    | none => simp [hna] at hmatch
    | some convAct =>
      simp only [hna] at hmatch
      split at hmatch
      · cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
        | none => simp [hfp] at hmatch
        | some convNd =>
          simp only [hfp] at hmatch
          obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
          have hjSz : j < g.nodes.size := by simpa using hjLen
          have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
          split at hmatch
          · rename_i kh kw sh sw pads groups hasBias convOutId convOutTy hJOp hJOut1
            split at hmatch
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              have hTyEq : convOutTy = actOutTy := tensorType_eq_of_beq hcond.1
              have hMidEq : midTy = convOutTy := by
                rw [hJOut0] at hJOut1
                exact congrArg Prod.snd (List.cons.inj hJOut1).1
              simp only [Option.some.injEq] at hmatch
              subst hmatch
              apply rewriteNodeInPlace_preservesSem sem hidx'
                (.conv kh kw sh sw pads groups hasBias convAct) convNd.inputs (some convNd.name)
              intro env envIdx envAfter _ hevPre hevI
              obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
                evalNodes_take_node_at_j sem hwf hjLt hidx (hgetJ'.symm ▸ hJOut0) hevPre
              rw [hgetJ'] at hluJ hopJ
              rw [hJOp, hMidEq] at hopJ
              unfold evalNode at hevI ⊢
              rw [hIOp, hIIn, hIOut] at hevI
              rw [hIOut]
              simp only [lookupAll, hEnvIn, List.map_cons, List.map_nil] at hevI
              cases hopI : sem.evalOp (.lut neAct) [c] [actOutTy] with
              | none => simp [hopI] at hevI
              | some outI =>
                simp only [hopI] at hevI
                cases outI with
                | nil => simp [shapesMatch] at hevI
                | cons y restI =>
                  cases restI with
                  | cons _ _ => simp [shapesMatch] at hevI
                  | nil =>
                    split at hevI
                    · rename_i hsmI
                      simp only [Option.some.injEq] at hevI
                      subst hevI
                      have hfused := hlaw kh kw sh sw pads groups hasBias neAct convAct
                        convIns c y convOutTy actOutTy hna hTyEq hopJ hopI
                      simp only [hluJ, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]
                    · cases hevI
            · cases hmatch
          · cases hmatch
      · cases hmatch
  · cases hmatch

-- ============================================================================
-- 5. Whole-Graph Soundness, WF Preservation & Spike Export Bundle
-- ============================================================================

theorem wellFormed_fuseSiluCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseSiluCore g) := by
  intro g hwf; unfold fuseSiluCore
  obtain ⟨sem, hsilu, _⟩ := coreFuseLawsInhabited
  have hrules : ∀ r ∈ [ruleFuseSilu], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseSilu_preservesWF, ruleFuseSilu_preservesSem sem hsilu⟩
  exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseSilu] hrules).1 g hwf)

theorem wellFormed_fuseConvActCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseConvActCore g).1 := by
  intro g hwf
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  obtain ⟨sem, _, hconv, _⟩ := coreFuseLawsInhabited
  have hrules : ∀ r ∈ [ruleFuseConvAct], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAct_preservesWF, ruleFuseConvAct_preservesSem sem hconv⟩
  exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAct] hrules).1 g hwf)

theorem s_fuseSiluCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      SiluFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseSiluCore g) := by
  intro α sem hlaw g hwf; unfold fuseSiluCore
  have hrules : ∀ r ∈ [ruleFuseSilu], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseSilu_preservesWF, ruleFuseSilu_preservesSem sem hlaw⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseSilu] hrules
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem s_fuseConvActCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      ConvActFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseConvActCore g).1 := by
  intro α sem hlaw g hwf
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have hrules : ∀ r ∈ [ruleFuseConvAct], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAct_preservesWF, ruleFuseConvAct_preservesSem sem hlaw⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAct] hrules
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem coreFuse_spike :
    CoreFuseLawsInhabited ∧ S_fuseSiluCore ∧ S_fuseConvActCore ∧ WF_fuseSiluCore ∧ WF_fuseConvActCore :=
  ⟨coreFuseLawsInhabited, s_fuseSiluCore_unfolded, s_fuseConvActCore_unfolded,
   wellFormed_fuseSiluCore, wellFormed_fuseConvActCore⟩

end Vane.Proofs.V2
