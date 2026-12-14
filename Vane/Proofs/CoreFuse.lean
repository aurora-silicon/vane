module

public import Vane.Spec.FrozenCoreFuse
public import Vane.IR.Passes.DCE
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify

public section

namespace Vane.Proofs

open Vane.IR Vane.Conv Vane.Lut Vane.Spec Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared In-Place Multi-Input Node Rewrite & Producer Evaluation Lemmas
-- ============================================================================

theorem rewriteNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hnewDef : ∀ v ∈ newInputs.toList, v ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteNodeInPlace g idx newOp newInputs newName?) :=
  modifyNode_preservesWF hwf
    (fun nd => { nd with name := newName?.getD nd.name, op := newOp, inputs := newInputs })
    (fun _ => rfl) (fun _ => hnewDef)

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
    SemRefines sem g (rewriteNodeInPlace g idx newOp newInputs newName?) :=
  semRefines_of_same_inputs rfl fun env final1 hInMatch hev => by
    obtain ⟨envIdx, envAfter, hevPre, hevI, hevPost⟩ := evalNodes_split_at (Array.length_toList.symm ▸ hidx) hev
    have hevNew := hstep env envIdx envAfter hInMatch hevPre hevI
    refine ⟨final1, ?_, rfl⟩
    dsimp only [rewriteNodeInPlace]
    rw [array_toList_modify_split hidx, evalNodes_append, evalNodes_append, hevPre]
    simp only [evalNodes, hevNew, hevPost]

theorem evalNodes_take_node_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {midId : ValueId} {midTy : TensorType}
    (hJOut : (g.nodes[j]'(Nat.lt_trans hj hidx)).outputs.toList = [(midId, midTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ inVals tmid,
      lookupAll envIdx (g.nodes[j]'(Nat.lt_trans hj hidx)).inputs.toList = some inVals ∧
      envIdx midId = some tmid ∧
      sem.evalOp (g.nodes[j]'(Nat.lt_trans hj hidx)).op inVals [midTy] = some [tmid] :=
  evalNodes_producer_at_j sem hwf hj hidx hJOut hevPre

-- ============================================================================
-- 2. Non-Vacuity Witness (`CoreFuseLawsInhabited`) over `Rat`
-- ============================================================================

private theorem none_ne_some {α : Type} {a : α} (h : (none : Option α) = some a) : False := by
  cases h

private def ratMapTensor (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat :=
  { shape := t.shape, data := fun i => f (t.data i) }

private def ratSig (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFn : ConvActivation → Rat → Rat
  | .none => id | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSig | .lut .silu => fun q => q * ratSig q | .lut _ => id

private def ratNeActFn : NeActSpec → Rat → Rat
  | .relu => ratActFn .relu | .copy => id | .lut s => ratActFn (.lut s)

private def ratConstTensor (sh : List Nat) (q : Rat) : TensorVal Rat :=
  { shape := sh, data := fun _ => q }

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
    cases op with
    | lut _ =>
      rcases ins with _ | ⟨_, _ | _⟩ <;> try exact (none_ne_some h).elim
      rcases outTys with _ | ⟨_, _ | _⟩ <;> try exact (none_ne_some h).elim
      obtain ⟨_, heq⟩ := option_ite_some_none h; cases heq; rfl
    | elemBinary b =>
      cases b with
      | mul =>
        rcases ins with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact (none_ne_some h).elim
        rcases outTys with _ | ⟨_, _ | _⟩ <;> try exact (none_ne_some h).elim
        obtain ⟨_, h'⟩ := option_dite_some h; obtain ⟨_, heq⟩ := option_ite_some_none h'; cases heq; rfl
      | _ => exact (none_ne_some h).elim
    | conv _ _ _ _ _ _ _ _ =>
      rcases ins with _ | ⟨_, _⟩ <;> try exact (none_ne_some h).elim
      rcases outTys with _ | ⟨_, _ | _⟩ <;> try exact (none_ne_some h).elim
      obtain ⟨_, heq⟩ := option_ite_some_none h; cases heq; rfl
    | _ => exact (none_ne_some h).elim

theorem coreFuseLawsInhabited : CoreFuseLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let x1 := ratConstTensor [1, 1, 1, 1] 1
  refine ⟨ratCoreSemantics, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s y sigTy outTy _ hsig hmul
    obtain ⟨_, hsig⟩ := option_ite_some_none hsig
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hsig; subst hsig
    have hsh : (ratMapTensor (ratNeActFn (.lut .sigmoid)) x).shape = x.shape := rfl
    rcases hmul with hmul | hmul <;>
      (dsimp only [ratCoreSemantics, ratCoreEvalOp] at hmul; simp only [hsh, ↓reduceDIte] at hmul
       obtain ⟨hEqTy, hmul⟩ := option_ite_some_none hmul
       simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul)
    · simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte]; rfl
    · simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte,
        Option.some.injEq, List.cons.injEq, and_true, ratMapTensor, ratNeActFn, ratActFn]
      congr 1; funext i; exact Rat.mul_comm (x.data i) (ratSig (x.data i))
  · intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq
    cases convIns with
    | nil => cases hConv
    | cons x rest =>
      obtain ⟨hShapeEq, hConv⟩ := option_ite_some_none hConv
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hConv; subst hConv
      dsimp only [ratCoreSemantics, ratCoreEvalOp] at hLut
      have hsh : (ratMapTensor (ratActFn .none) x).shape == convTy.shape.toList := hShapeEq
      simp only [hsh, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hLut; subst hLut
      have hfn : ratNeActFn neAct = ratActFn convAct := by
        cases neAct <;> simp only [neActToConvAct, Option.some.injEq] at hAct <;> (try cases hAct) <;> rfl
      simp only [ratCoreSemantics, ratCoreEvalOp, hShapeEq, ↓reduceIte, hfn]; rfl
  · let s := ratMapTensor (ratNeActFn (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · let c := ratMapTensor (ratActFn .none) x1
    exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], c, ratMapTensor (ratNeActFn .relu) c, ty1, rfl, rfl⟩
  · let x2 := ratConstTensor [1, 1, 1, 1] 2
    let c1 := ratMapTensor (ratActFn .none) x1; let c2 := ratMapTensor (ratActFn .none) x2
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], [x2, x1], c1, c2, ty1, rfl, rfl, fun heq => ?_⟩
    have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
    have h12 : (1 : Rat) = 2 := by
      simpa only [c1, c2, x1, x2, ratMapTensor, ratActFn, ratConstTensor, shapeProd, id,
        Nat.mul_one, Nat.zero_lt_one, ↓reduceDIte] using h0
    cases congrArg Rat.num h12

-- ============================================================================
-- 3. `ruleFuseSilu` & `fuseSiluCore` Soundness + WF Preservation
-- ============================================================================

private theorem siluCheckSide_some {g : SSAGraph CoreOp} {idx : Nat}
    {sigId xId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp} {P : Prop}
    (h : siluCheckSide g idx outTy sigId xId = some g')
    (k : ∀ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (sigTy : TensorType),
      (g.nodes[j]'hjSz).op = .lut (.lut .sigmoid) → (g.nodes[j]'hjSz).inputs.toList = [xId] →
      (g.nodes[j]'hjSz).outputs.toList = [(sigId, sigTy)] → sigTy = outTy →
      g' = rewriteNodeInPlace g idx (.lut (.lut .silu)) #[xId] → P) : P := by
  unfold siluCheckSide at h
  obtain ⟨_, h⟩ := option_ite_some_none h
  cases hfp : findSoleProducerBefore g.nodes.toList idx sigId with
  | none => rw [hfp] at h; exact (none_ne_some h).elim
  | some pnd =>
    rw [hfp] at h; dsimp only at h
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
    have hgetJ' : g.nodes[j]'hjSz = pnd := hgetJ
    rw [hJOut0] at h; clear hfp hjLen hgetJ
    generalize hJOp : pnd.op = op at h; generalize hJIn : pnd.inputs.toList = ins at h
    cases op with
    | lut na =>
      cases na with
      | lut ls =>
        cases ls with
        | sigmoid =>
          rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some h).elim
          obtain ⟨hcond, heq⟩ := option_ite_some_none h; simp only [Bool.and_eq_true] at hcond
          obtain rfl : inId = xId := beq_iff_eq.mp hcond.1
          exact k j hjLt hjSz midTy (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJIn)
            (hgetJ'.symm ▸ hJOut0) (tensorType_eq_of_beq hcond.2) (Option.some.inj heq).symm
        | _ => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | _ => exact (none_ne_some h).elim

private theorem ruleFuseSilu_apply_some {g g' : SSAGraph CoreOp} {P : Prop}
    (happ : ruleFuseSilu.apply g = some g')
    (k : ∀ (idx : Nat) (hidx : idx < g.nodes.size) (a b outId : ValueId) (outTy : TensorType),
      (g.nodes[idx]'hidx).op = .elemBinary .mul → (g.nodes[idx]'hidx).inputs.toList = [a, b] →
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
      (siluCheckSide g idx outTy b a = some g' ∨ siluCheckSide g idx outTy a b = some g') → P) : P := by
  unfold ruleFuseSilu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  rw [Nat.zero_add, Array.getElem_toList] at hmatch; clear happ
  generalize hOp : (g.nodes[idx]'hidx').op = op at hmatch
  generalize hIn : (g.nodes[idx]'hidx').inputs.toList = ins at hmatch
  generalize hOut : (g.nodes[idx]'hidx').outputs.toList = outs at hmatch
  cases op with
  | elemBinary bin =>
    cases bin with
    | mul =>
      rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact (none_ne_some hmatch).elim
      rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
      dsimp only at hmatch
      cases h1 : siluCheckSide g idx outTy b a with
      | some g1 => rw [h1] at hmatch; cases hmatch; exact k idx hidx' a b outId outTy hOp hIn hOut (Or.inl h1)
      | none => rw [h1] at hmatch; exact k idx hidx' a b outId outTy hOp hIn hOut (Or.inr hmatch)
    | _ => exact (none_ne_some hmatch).elim
  | _ => exact (none_ne_some hmatch).elim

private theorem siluCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (h : siluCheckSide g idx outTy sigId xId = some g') : WellFormed g' :=
  siluCheckSide_some h fun j hjLt hjSz _ _ hJIn _ _ hg' => by
    subst hg'
    refine rewriteNodeInPlace_preservesWF hwf hidx (.lut (.lut .silu)) #[xId] none fun v hv => ?_
    rw [List.mem_singleton.mp hv]
    exact allDefinedIdsBefore_mono (Nat.le_of_lt hjLt)
      (hwf.defBeforeUse j hjSz xId (by rw [hJIn]; exact List.mem_cons_self ..))

private theorem siluCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem) {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId outId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [xId, sigId] ∨ g.nodes[idx].inputs.toList = [sigId, xId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (h : siluCheckSide g idx outTy sigId xId = some g') : SemRefines sem g g' :=
  siluCheckSide_some h fun j hjLt hjSz midTy hJOp hJIn hJOut hMidOutEq hg' => by
    subst hg'
    refine rewriteNodeInPlace_preservesSem sem hidx (.lut (.lut .silu)) #[xId] none fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨inVals, ts, hluJ, hEnvSig, hopJ⟩ := evalNodes_producer_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ
    cases hEnvX : envIdx xId <;> simp only [lookupAll, hEnvX, Option.some.injEq] at hluJ
    · cases hluJ
    · rename_i tx; subst hluJ
      obtain ⟨mulIns, ty, hluI, hopI, hsmI, rfl⟩ := evalNode_single_some hOut hevI
      rw [hOp] at hopI
      have hmulOp : sem.evalOp (.elemBinary .mul) [tx, ts] [outTy] = some [ty] ∨
          sem.evalOp (.elemBinary .mul) [ts, tx] [outTy] = some [ty] := by
        rcases hIn with hIn1 | hIn2 <;>
          (first | rw [hIn1] at hluI | rw [hIn2] at hluI
           simp only [lookupAll, hEnvX, hEnvSig, Option.some.injEq] at hluI; subst hluI)
        · exact Or.inl hopI
        · exact Or.inr hopI
      have hsilu := hlaw tx ts ty midTy outTy hMidOutEq hopJ hmulOp
      unfold evalNode; rw [hOut]
      simp only [lookupAll, hEnvX, List.map_cons, List.map_nil, hsilu, hsmI, ↓reduceIte]

theorem ruleFuseSilu_preservesWF : ruleFuseSilu.PreservesWF := fun _ _ hwf happ =>
  ruleFuseSilu_apply_some happ fun _ hidx _ _ _ _ _ _ _ hside =>
    hside.elim (siluCheckSide_wf hwf hidx) (siluCheckSide_wf hwf hidx)

theorem ruleFuseSilu_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem) : ruleFuseSilu.PreservesSem sem := fun _ _ hwf happ =>
  ruleFuseSilu_apply_some happ fun _ hidx _ _ _ _ hOp hIn hOut hside =>
    hside.elim (siluCheckSide_sem sem hlaw hwf hidx hOp (Or.inl hIn) hOut)
      (siluCheckSide_sem sem hlaw hwf hidx hOp (Or.inr hIn) hOut)

-- ============================================================================
-- 4. `ruleFuseConvAct` & `fuseConvActCore` Soundness + WF Preservation
-- ============================================================================

theorem neActToConvAct_relu : neActToConvAct .relu = some .relu := by rfl

theorem neActToConvAct_lut (lspec : LutSpec) : neActToConvAct (.lut lspec) = some (.lut lspec) := by rfl

theorem ruleFuseConvAct_apply_some {g g' : SSAGraph CoreOp} {P : Prop}
    (happ : ruleFuseConvAct.apply g = some g')
    (k : ∀ (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (convOutTy : TensorType),
      (g.nodes[idx]'hidx).op = .lut neAct → (g.nodes[idx]'hidx).inputs.toList = [inId] →
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] → neActToConvAct neAct = some convAct →
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none →
      (g.nodes[j]'hjSz).outputs.toList = [(inId, convOutTy)] → convOutTy = actOutTy →
      g' = rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) → P) : P := by
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  rw [Nat.zero_add, Array.getElem_toList] at hmatch; clear happ
  generalize hIOp : (g.nodes[idx]'hidx').op = opI at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = insI at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = outsI at hmatch
  cases opI with
  | lut neAct =>
    rcases insI with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
    rcases outsI with _ | ⟨⟨actOutId, actOutTy⟩, _ | _⟩ <;> try exact (none_ne_some hmatch).elim
    dsimp only at hmatch
    cases hna : neActToConvAct neAct with
    | none => rw [hna] at hmatch; exact (none_ne_some hmatch).elim
    | some convAct =>
      rw [hna] at hmatch; dsimp only at hmatch; obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
      cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
      | none => rw [hfp] at hmatch; exact (none_ne_some hmatch).elim
      | some convNd =>
        rw [hfp] at hmatch; dsimp only at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        rw [hJOut0] at hmatch; clear hfp hjLen hgetJ
        generalize hJOp : convNd.op = opJ at hmatch
        cases opJ with
        | conv kh kw sh sw pads groups hasBias act0 =>
          cases act0 with
          | none =>
            obtain ⟨hcond, heq⟩ := option_ite_some_none hmatch; simp only [Bool.and_eq_true] at hcond
            exact k idx hidx' j hjLt hjSz neAct convAct inId actOutId actOutTy
              kh kw sh sw pads groups hasBias midTy hIOp hIIn hIOut hna
              (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJOut0) (tensorType_eq_of_beq hcond.1)
              (hgetJ'.symm ▸ (Option.some.inj heq).symm)
          | _ => exact (none_ne_some hmatch).elim
        | _ => exact (none_ne_some hmatch).elim
  | _ => exact (none_ne_some hmatch).elim

theorem ruleFuseConvAct_preservesWF : ruleFuseConvAct.PreservesWF := fun _ _ hwf happ =>
  ruleFuseConvAct_apply_some happ fun _ hidx j hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg' =>
    hg'.symm ▸ rewriteNodeInPlace_preservesWF hwf hidx _ _ _ fun v hv =>
      allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) (hwf.defBeforeUse j hjSz v hv)

theorem ruleFuseConvAct_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvActFusionLaw sem) : ruleFuseConvAct.PreservesSem sem := fun _ _ hwf happ =>
  ruleFuseConvAct_apply_some happ fun _ hidx j hjLt _ neAct convAct _ _ actOutTy
      kh kw sh sw pads groups hasBias convOutTy hIOp hIIn hIOut hna hJOp hJOut hTyEq hg' => by
    subst hg'
    refine rewriteNodeInPlace_preservesSem sem hidx _ _ _ fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_producer_at_j sem hwf hjLt hidx hJOut hevPre
    obtain ⟨inVals, y, hluI, hopI, hsmI, rfl⟩ := evalNode_single_some hIOut hevI
    rw [hJOp] at hopJ; rw [hIOp] at hopI; rw [hIIn] at hluI
    simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
    have hfused := hlaw kh kw sh sw pads groups hasBias neAct convAct
      convIns c y convOutTy actOutTy hna hTyEq hopJ hopI
    unfold evalNode; rw [hIOut]
    simp only [hluJ, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]

-- ============================================================================
-- 5. Whole-Graph Soundness, WF Preservation & Spike Export Bundle
-- ============================================================================

private theorem dce_applyRewrites_single_wf (r : RewriteRule CoreOp) (hr : r.PreservesWF)
    (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    WellFormed (dce (applyRewrites (g.nodes.size + 1) [r] g)) :=
  wellFormed_dce _ (applyRewrites_preservesWF (g.nodes.size + 1) [r]
    (fun _ h => List.mem_singleton.mp h ▸ hr) g hwf)

private theorem dce_applyRewrites_single_sem {α : Type} (sem : OpSemantics CoreOp α)
    (r : RewriteRule CoreOp) (hw : r.PreservesWF) (hs : r.PreservesSem sem)
    (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    SemRefines sem g (dce (applyRewrites (g.nodes.size + 1) [r] g)) :=
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [r] (fun _ h => List.mem_singleton.mp h ▸ ⟨hw, hs⟩)
  fun env outs hout => evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem fuseConvActCore_fst (g : SSAGraph CoreOp) :
    (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) := by
  unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]

theorem wellFormed_fuseSiluCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseSiluCore g) :=
  dce_applyRewrites_single_wf ruleFuseSilu ruleFuseSilu_preservesWF

theorem wellFormed_fuseConvActCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseConvActCore g).1 := fun g hwf =>
  fuseConvActCore_fst g ▸ dce_applyRewrites_single_wf ruleFuseConvAct ruleFuseConvAct_preservesWF g hwf

theorem s_fuseSiluCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      SiluFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseSiluCore g) := fun sem hlaw =>
  dce_applyRewrites_single_sem sem ruleFuseSilu ruleFuseSilu_preservesWF (ruleFuseSilu_preservesSem sem hlaw)

theorem s_fuseConvActCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      ConvActFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseConvActCore g).1 := fun sem hlaw g hwf =>
  fuseConvActCore_fst g ▸
    dce_applyRewrites_single_sem sem ruleFuseConvAct ruleFuseConvAct_preservesWF (ruleFuseConvAct_preservesSem sem hlaw) g hwf

theorem coreFuse_spike :
    CoreFuseLawsInhabited ∧ S_fuseSiluCore ∧ S_fuseConvActCore ∧ WF_fuseSiluCore ∧ WF_fuseConvActCore :=
  ⟨coreFuseLawsInhabited, s_fuseSiluCore_unfolded, s_fuseConvActCore_unfolded,
   wellFormed_fuseSiluCore, wellFormed_fuseConvActCore⟩

end Vane.Proofs
