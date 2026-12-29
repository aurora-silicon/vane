module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion.Helpers

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3. `fuseConvAddBiasCore` WF Preservation & Soundness
-- ============================================================================

inductive ConvAddBiasMatch1 {β : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Option β)
    (op1 : CoreOp) (in1 : List ValueId) (out1 : List (ValueId × TensorType))
    (op2 : CoreOp) (in2 : List ValueId) (out2 : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (xId wId o1 : ValueId) (convOutTy : TensorType)
      (bPay : ConstPayload) (o2 : ValueId) (bTy : TensorType)
      (h1 : op1 = .conv kh kw sh sw pads groups false .none) (h2 : in1 = [xId, wId]) (h3 : out1 = [(o1, convOutTy)])
      (h4 : op2 = .const bPay) (h5 : in2 = []) (h6 : out2 = [(o2, bTy)])
      (hk : k kh kw sh sw pads groups xId wId o1 convOutTy bPay o2 bTy = some r) :
      ConvAddBiasMatch1 k op1 in1 out1 op2 in2 out2 r

private theorem convAddBiasCheckSide_match1_some {β : Type} {op1 : CoreOp} {in1 : List ValueId} {out1 : List (ValueId × TensorType)}
    {op2 : CoreOp} {in2 : List ValueId} {out2 : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.convAddBiasCheckSide.match_1 (fun _ _ _ _ _ _ => Option β) op1 in1 out1 op2 in2 out2 k (fun _ _ _ _ _ _ => none) = some r) :
    ConvAddBiasMatch1 k op1 in1 out1 op2 in2 out2 r := by
  cases op1 with
  | conv kh kw sh sw pads groups hasBias act =>
    cases hasBias with | true => exact (none_ne_some h).elim | false =>
    cases act with
    | none =>
      rcases in1 with _ | ⟨xId, _ | ⟨wId, _ | _⟩⟩ <;> try exact (none_ne_some h).elim
      rcases out1 with _ | ⟨⟨o1, convOutTy⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      cases op2 with
      | const bPay =>
        rcases in2 with _ | _ <;> try exact (none_ne_some h).elim
        rcases out2 with _ | ⟨⟨o2, bTy⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
        exact .mk kh kw sh sw pads groups xId wId o1 convOutTy bPay o2 bTy rfl rfl rfl rfl rfl rfl h
      | _ => exact (none_ne_some h).elim
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

private theorem ruleFuseConvAddBias_match1_some {β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ValueId → ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAddBias.match_1 (fun _ _ _ => Option β) op ins outs k (fun _ _ _ => none) = some r) :
    ∃ a b o ty, op = .elemBinary .add ∧ ins = [a, b] ∧ outs = [(o, ty)] ∧ k a b o ty = some r := by
  cases op with
  | elemBinary bop =>
    cases bop with
    | add =>
      rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact (none_ne_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      exact ⟨a, b, o, ty, rfl, rfl, rfl, h⟩
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

inductive ConvAddBiasSideData (g : SSAGraph CoreOp) (idx : Nat) (addOutTy : TensorType)
    (convOutId biasId : ValueId) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj2Lt : j2 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Sz : j2 < g.nodes.size)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (xId wId : ValueId) (bPay : ConstPayload) (bTy : TensorType)
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .conv kh kw sh sw pads groups false .none)
      (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [xId, wId]) (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(convOutId, addOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const bPay) (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = []) (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(biasId, bTy)])
      (hShOk : isChannelBiasShapeCore bTy.shape addOutTy.shape = true) (hF64 : bPay.toFloat64?.isSome = true)
      (hgEq : g' = (if bTy.shape == #[addOutTy.shape[1]!] then
          rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
        else
          insertBeforeAndRewriteNode g idx
            [{ name := s!"{(g.nodes[j1]'hj1Sz).name}_bias_1d", op := .const bPay, inputs := #[],
               outputs := #[(g.nextValueId, { shape := #[addOutTy.shape[1]!], dtype := bTy.dtype })] }]
            (.conv kh kw sh sw pads groups true .none) #[xId, wId, g.nextValueId] (some (g.nodes[j1]'hj1Sz).name))) :
      ConvAddBiasSideData g idx addOutTy convOutId biasId g'

theorem convAddBiasCheckSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    ConvAddBiasSideData g idx addOutTy convOutId biasId g' := by
  unfold convAddBiasCheckSide at h
  obtain ⟨_, h⟩ := option_ite_some_none h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx convOutId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx biasId = o2 at h
  rcases o1 with _ | convNd; · cases h
  rcases o2 with _ | biasNd; · cases h
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Sz, midTy1, hgetJ1', hJ1Out0⟩ := findSoleProducerBefore_some_idx hfp1
  obtain ⟨j2, hj2Lt, hj2Sz, midTy2, hgetJ2', hJ2Out0⟩ := findSoleProducerBefore_some_idx hfp2
  obtain ⟨kh, kw, sh, sw, pads, groups, xId, wId, _, midTy1', bPay, _, midTy2',
    hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, h⟩ := convAddBiasCheckSide_match1_some h
  obtain ⟨hcond, hBody⟩ := option_ite_some_none h
  simp only [Bool.and_eq_true] at hcond
  have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
  have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
  subst midTy1'; subst midTy2'
  have hTyEq : midTy1 = addOutTy := tensorType_eq_of_beq_f hcond.1.1
  subst addOutTy
  have hgEq : g' = (if midTy2.shape == #[midTy1.shape[1]!] then
      rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
    else
      insertBeforeAndRewriteNode g idx
        [{ name := s!"{(g.nodes[j1]'hj1Sz).name}_bias_1d", op := .const bPay, inputs := #[],
           outputs := #[(g.nextValueId, { shape := #[midTy1.shape[1]!], dtype := midTy2.dtype })] }]
        (.conv kh kw sh sw pads groups true .none) #[xId, wId, g.nextValueId] (some (g.nodes[j1]'hj1Sz).name)) := by
    cases hShape : (midTy2.shape == #[midTy1.shape[1]!]) <;>
      (simp only [hShape, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBody ⊢; rw [← hBody, hgetJ1'])
  exact .mk j1 j2 hj1Lt hj2Lt hj1Sz hj2Sz kh kw sh sw pads groups xId wId bPay midTy2
    (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In) (hgetJ1'.symm ▸ hJ1Out0)
    (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
    hcond.1.2 hcond.2 hgEq

theorem convAddBiasCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    WellFormed g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    _, hJ1In, _, _, _, hJ2Out, hShOk, _, rfl⟩ := convAddBiasCheckSide_elim h
  have hxDef : xId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (hJ1In.symm ▸ List.mem_cons_self ..)
  have hwDef : wId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (hJ1In.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases h1D : (bTy.shape == #[addOutTy.shape[1]!]) with
  | true =>
    simp only [↓reduceIte]
    have hbDef : biasId ∈ g.allDefinedIdsBefore idx :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j2]'hj2Sz,
        getElem_mem_take_of_lt hj2Lt hj2Sz, by unfold IRNode.outputIds; rw [hJ2Out]; exact List.mem_cons_self ..⟩)
    apply rewriteNodeInPlace_preservesWF hwf hidx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId]
      (some (g.nodes[j1]'hj1Sz).name)
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
      (by intro p hp; rcases List.mem_singleton.mp hp with rfl; rfl)
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
            List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self])
      (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
            List.map_cons, List.map_nil, List.mem_singleton] at hv; subst hv
          exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _))
      (by intro p hp o ho d hd
          rcases List.mem_singleton.mp hp with rfl
          rcases List.mem_singleton.mp ho with rfl
          rcases List.mem_singleton.mp hd with rfl
          exact (isChannelBiasShapeCore_elim hShOk).1)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact List.mem_append_left _ hxDef
          · exact List.mem_append_left _ hwDef
          · exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              IRNode.outputIds, List.map_cons, List.map_nil, List.mem_singleton]))

theorem convAddBiasCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) {g : SSAGraph CoreOp} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId addOutId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .add)
    (hIn : g.nodes[idx].inputs.toList = [convOutId, biasId] ∨ g.nodes[idx].inputs.toList = [biasId, convOutId])
    (hOut : g.nodes[idx].outputs.toList = [(addOutId, addOutTy)])
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') : SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, hShOk, hF64, hgEq⟩ := convAddBiasCheckSide_elim h
  have hStepData : ∀ {env envIdx envAfter : Env α},
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx → evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ tx tw tb y, envIdx xId = some tx ∧ envIdx wId = some tw ∧ envIdx biasId = some tb ∧
        shapesMatch [(addOutId, addOutTy)] [y] = true ∧ envAfter = bindOutputs envIdx [(addOutId, addOutTy)] [y] ∧
        (if bTy.shape == #[addOutTy.shape[1]!] then
          sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, tb] [addOutTy] = some [y]
        else ∃ b1D : TensorVal α, b1D.shape = [addOutTy.shape[1]!] ∧
          sem.evalOp (.const bPay) [] [{ shape := #[addOutTy.shape[1]!], dtype := bTy.dtype }] = some [b1D] ∧
          sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, b1D] [addOutTy] = some [y]) := by
    intro env envIdx envAfter hevPre hevI
    obtain ⟨cIns, tc, hlu1, hEnvC, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tb, hEnvB, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨tx, tw, hEnvX, hEnvW, hCInsEq⟩ := lookupAll_two_elim hlu1; rw [hCInsEq] at hop1
    obtain ⟨addIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hOut hevI; rw [hOp] at hopI
    have haddOp : sem.evalOp (.elemBinary .add) [tc, tb] [addOutTy] = some [y] ∨ sem.evalOp (.elemBinary .add) [tb, tc] [addOutTy] = some [y] := by
      rcases hIn with hIn1 | hIn2
      · rw [hIn1] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; rw [← hluI] at hopI; exact Or.inl hopI
      · rw [hIn2] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; rw [← hluI] at hopI; exact Or.inr hopI
    exact ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq, hlaw kh kw sh sw pads groups bPay bTy addOutTy tx tw tb tc y hShOk hF64 hop2 hop1 haddOp⟩
  rw [hgEq]; cases hShape1D : (bTy.shape == #[addOutTy.shape[1]!]) with
  | true =>
    simp only [↓reduceIte]
    refine rewriteNodeInPlace_preservesSem sem hidx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name) fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShape1D, ↓reduceIte] at hlawApp; rw [hAfterEq]
    exact evalNode_singleOut_intro hOut (by simp only [lookupAll, hEnvX, hEnvW, hEnvB]) hlawApp hsmI
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    refine insertBeforeAndRewrite_preservesSem sem hwf hidx _ _ fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, _, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShape1D, Bool.false_eq_true, ↓reduceIte] at hlawApp
    obtain ⟨b1D, hb1DSh, hb1DConst, hFusedConv⟩ := hlawApp
    have hNeN : ∀ {v}, v ∈ g.allDefinedIds → (v == g.nextValueId) = false := fun hv => beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv))
    have hxNe := hNeN (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz xId (hJ1In.symm ▸ List.mem_cons_self ..)))
    have hwNe := hNeN (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz wId (hJ1In.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    let envPre' := Env.set envIdx g.nextValueId b1D
    exact ⟨envPre', bindOutputs envPre' [(addOutId, addOutTy)] [y],
      by simp only [evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil, hb1DConst, shapesMatch, hb1DSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre'],
      evalNode_singleOut_intro hOut (by simp only [lookupAll, envPre', Env.set, hxNe, hwNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hEnvX, hEnvW]) hFusedConv hsmI,
      fun v hv => by rw [hAfterEq]; exact bindOutputs_agree envIdx envPre' [(addOutId, addOutTy)] [y] v (by simp only [envPre', Env.set, hNeN hv, Bool.false_eq_true, ↓reduceIte])⟩

theorem ruleFuseConvAddBias_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAddBias.apply g = some g') :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (convOutId biasId outId : ValueId) (outTy : TensorType),
      (g.nodes[idx]'hidx).op = .elemBinary .add ∧
      ((g.nodes[idx]'hidx).inputs.toList = [convOutId, biasId] ∨
       (g.nodes[idx]'hidx).inputs.toList = [biasId, convOutId]) ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      convAddBiasCheckSide g idx outTy convOutId biasId = some g' := by
  unfold ruleFuseConvAddBias at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨a, b, outId, outTy, hOp, hIn, hOut, hmatch⟩ := ruleFuseConvAddBias_match1_some hmatch
  cases h1 : convAddBiasCheckSide g idx outTy a b with
  | some g1 =>
    rw [h1] at hmatch; cases hmatch
    exact ⟨idx, hidx', a, b, outId, outTy, hOp, Or.inl hIn, hOut, h1⟩
  | none =>
    rw [h1] at hmatch
    exact ⟨idx, hidx', b, a, outId, outTy, hOp, Or.inr hIn, hOut, hmatch⟩

theorem ruleFuseConvAddBias_preservesWF : ruleFuseConvAddBias.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_wf hwf hidx hside

theorem ruleFuseConvAddBias_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) : ruleFuseConvAddBias.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, hOp, hIn, hOut, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_sem sem hlaw hwf hidx hOp hIn hOut hside

theorem fuseConvAddBiasCore_wf : WF_fuseConvAddBiasCore :=
  fun g hwf => dce_applyRewrites_single_wf ruleFuseConvAddBias ruleFuseConvAddBias_preservesWF _ g hwf

theorem fuseConvAddBiasCore_sound : S_fuseConvAddBiasCore :=
  fun sem hlaw g hwf => dce_applyRewrites_single_sem sem ruleFuseConvAddBias
    ruleFuseConvAddBias_preservesWF (ruleFuseConvAddBias_preservesSem sem hlaw) _ g hwf

end Vane.Proofs
