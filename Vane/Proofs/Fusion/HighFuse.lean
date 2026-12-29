module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import all Vane.IR.Passes.HighFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.Rational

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
-- 5. `highFuse` (`Conv + BatchNorm` & `Conv + Gelu`) WF Preservation & Soundness
-- ============================================================================

inductive HighOpConstMatch {γ : Type}
    (k : ConstPayload → ValueId → TensorType → γ)
    (op : HighOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (res : γ) : Prop where
  | mk (p : ConstPayload) (o : ValueId) (ty : TensorType)
      (h1 : op = .core (.const p)) (h2 : ins = []) (h3 : outs = [(o, ty)]) (hk : k p o ty = res) :
      HighOpConstMatch k op ins outs res

inductive HighOpBatchNormMatch {ε β : Type}
    (k : Float → ValueId → ValueId → ValueId → ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : HighOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (eps : Float) (xId scaleId bId meanId varId o : ValueId) (ty : TensorType)
      (h1 : op = .batchNorm eps) (h2 : ins = [xId, scaleId, bId, meanId, varId]) (h3 : outs = [(o, ty)])
      (hk : k eps xId scaleId bId meanId varId o ty = .ok (some r)) :
      HighOpBatchNormMatch k op ins outs r

inductive HighOpConvMatch {γ : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → γ)
    (op : HighOp) (outs : List (ValueId × TensorType)) (res : γ) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (o : ValueId) (ty : TensorType)
      (h1 : op = .core (.conv kh kw sh sw pads groups hasBias .none)) (h2 : outs = [(o, ty)])
      (hk : k kh kw sh sw pads groups hasBias o ty = res) :
      HighOpConvMatch k op outs res

private theorem highOp_const_match_ne {γ : Type} {d r : γ}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ConstPayload → ValueId → TensorType → γ}
    (hNe : d ≠ r)
    (h : Vane.IR.readBnConstBefore.match_4 (fun _ _ _ => γ) op ins outs k (fun _ _ _ => d) = r) :
    HighOpConstMatch k op ins outs r := by
  cases op with
  | core cop =>
    cases cop with
    | const p =>
      rcases ins with _ | _ <;> try exact (hNe h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (hNe h).elim
      exact .mk p o ty rfl rfl rfl h
    | _ => exact (hNe h).elim
  | _ => exact (hNe h).elim

private theorem highOp_batchNorm_match_ok_some {ε β : Type}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Float → ValueId → ValueId → ValueId → ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseConvBatchNormStep.match_15 (fun _ _ _ => Except ε (Option β))
      op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    HighOpBatchNormMatch k op ins outs r := by
  cases op with
  | batchNorm eps =>
    rcases ins with _ | ⟨xId, _ | ⟨scaleId, _ | ⟨bId, _ | ⟨meanId, _ | ⟨varId, _ | _⟩⟩⟩⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact .mk eps xId scaleId bId meanId varId o ty rfl rfl rfl h
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem highOp_conv_match_ne {γ : Type} {d r : γ}
    {op : HighOp} {outs : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → γ}
    (hNe : d ≠ r)
    (h : Vane.IR.fuseConvBatchNormStep.match_11 (fun _ _ => γ) op outs k (fun _ _ => d) = r) :
    HighOpConvMatch k op outs r := by
  cases op with
  | core cop =>
    cases cop with
    | conv kh kw sh sw pads groups hasBias act =>
      cases act with
      | none =>
        rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (hNe h).elim
        exact .mk kh kw sh sw pads groups hasBias o ty rfl rfl h
      | _ => exact (hNe h).elim
    | _ => exact (hNe h).elim
  | _ => exact (hNe h).elim

private theorem highOp_gelu_match_some {β : Type}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvGelu.match_1 (fun _ _ _ => Option β)
      op ins outs k (fun _ _ _ => none) = some r) :
    ∃ inId o ty, op = .gelu .exact ∧ ins = [inId] ∧ outs = [(o, ty)] ∧ k inId o ty = some r := by
  cases op with
  | gelu m =>
    cases m
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
    exact ⟨inId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (none_ne_some h).elim

private theorem findFirstNodeMatchExceptHigh_eq {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β)) (base : Nat) (xs : List (IRNode HighOp)) :
    findFirstNodeMatchExceptHigh f base xs = findFirstNodeMatchExcept f base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons nd rest ih =>
    unfold findFirstNodeMatchExceptHigh findFirstNodeMatchExcept
    cases f base nd with
    | error _ => rfl | ok opt => cases opt with | some _ => rfl | none => exact ih (base + 1)

private theorem fuseConvGeluPass_fst_eq (g : SSAGraph HighOp) :
    (fuseConvGeluPass g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvGelu] g) := by
  unfold fuseConvGeluPass; dsimp only; rw [applyRewritesCounted_fst]

private theorem readBnConstBefore_elim {g : SSAGraph HighOp} {idx : Nat} {vid : ValueId}
    {ctx label : String} {p : ConstPayload} {vs : Array Float}
    (h : readBnConstBefore g idx vid ctx label = .ok (p, vs)) :
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (cTy : TensorType),
      (g.nodes[j]'hjSz).op = .core (.const p) ∧
      (g.nodes[j]'hjSz).inputs.toList = [] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(vid, cTy)] ∧
      p.toFloat64? = some vs := by
  unfold readBnConstBefore at h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx vid = oc at h
  rcases oc with _ | cNd; · cases h
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨p', _, _, hJOp, hJIn, _, h⟩ := highOp_const_match_ne error_ne_ok h
  generalize hF64 : p'.toFloat64? = ovs at h
  rcases ovs with _ | vs'; · cases h
  cases h
  exact ⟨j, hjLt, hjSz, midTy, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hF64⟩

private theorem readConvBiasBefore_elim {g : SSAGraph HighOp} {idx : Nat}
    {biasId? : Option ValueId} {cout : Nat} {ctx : String} {convBiasOrig : Array Float}
    (h : readConvBiasBefore g idx biasId? cout ctx = .ok convBiasOrig) :
    (biasId? = none ∧ convBiasOrig = Array.replicate cout 0.0) ∨
    ∃ (bid : ValueId) (jBi : Nat) (_ : jBi < idx) (hjBiSz : jBi < g.nodes.size)
      (bPay : ConstPayload) (bTy : TensorType),
      biasId? = some bid ∧
      findSoleProducerBefore g.nodes.toList idx bid = some (g.nodes[jBi]'hjBiSz) ∧
      (g.nodes[jBi]'hjBiSz).op = .core (.const bPay) ∧
      (g.nodes[jBi]'hjBiSz).inputs.toList = [] ∧
      (g.nodes[jBi]'hjBiSz).outputs.toList = [(bid, bTy)] ∧
      bPay.toFloat64? = some convBiasOrig ∧
      convBiasOrig.size = cout := by
  unfold readConvBiasBefore at h
  cases biasId? with
  | none => cases h; exact Or.inl ⟨rfl, rfl⟩
  | some bid =>
    dsimp only at h
    generalize hfpBi : findSoleProducerBefore g.nodes.toList idx bid = ob at h
    rcases ob with _ | biasNd; · cases h
    dsimp only at h
    obtain ⟨jBi, hjBiLt, hjBiSz, midTyBi, hgetJBi', hJBiOut0⟩ := findSoleProducerBefore_some_idx hfpBi
    obtain ⟨bPay, _, _, hBiOp, hBiIn, _, h⟩ := highOp_const_match_ne error_ne_ok h
    generalize hBiF : bPay.toFloat64? = obv at h
    rcases obv with _ | bv; · cases h
    dsimp only at h
    cases hNe : (bv.size != cout) with
    | true => simp only [hNe, ↓reduceIte] at h; cases h
    | false =>
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
      exact Or.inr ⟨bid, jBi, hjBiLt, hjBiSz, bPay, midTyBi, rfl, hgetJBi'.symm ▸ hfpBi,
        hgetJBi'.symm ▸ hBiOp, hgetJBi'.symm ▸ hBiIn, hgetJBi'.symm ▸ hJBiOut0,
        hBiF, bne_eq_false_iff_eq.mp hNe⟩

private theorem convBn_insert_wf {g : SSAGraph HighOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {inXId : ValueId}
    {wTy : TensorType} {wF64 bF64 : Array Float} {convName : String}
    (hinXDef : inXId ∈ g.allDefinedIdsBefore idx)
    (hWPos : ∀ d ∈ wTy.shape.toList, d > 0)
    (hCoutPos : wTy.shape[0]! > 0) :
    WellFormed (insertBeforeAndRewriteHigh g idx
      [{ name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[],
         outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
       { name := s!"{convName}_bn_b", op := .core (.const (.f32 bF64)), inputs := #[],
         outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some convName)) := by
  unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
  exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        exact Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))
    (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _)
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_succ _))
    (by intro p hp o ho d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · cases List.mem_singleton.mp ho; exact hWPos d hd
        · cases List.mem_singleton.mp ho; cases List.mem_singleton.mp hd; exact hCoutPos)
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact List.mem_append_left _ hinXDef
        · exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            IRNode.outputIds, List.map_cons, List.map_nil, List.cons_append, List.mem_cons, true_or])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private inductive FuseConvBnStepData (g g' : SSAGraph HighOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (eps : Float) (xId scaleId bId meanId varId bnOutId : ValueId) (outTy : TensorType)
      (jC : Nat) (hjCLt : jC < idx) (hjCSz : jC < g.nodes.size) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (inXId wId : ValueId) (biasId? : Option ValueId) (jW : Nat) (hjWLt : jW < idx) (hjWSz : jW < g.nodes.size)
      (wPay : ConstPayload) (wTy : TensorType) (wF64Orig convBiasOrig : Array Float) (scalePay bnBPay meanPay varPay : ConstPayload)
      (scale bVec mean variance factor bnBiasShift : Array Float)
      (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)]) (hccEq : g.consumerCount xId = 1)
      (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
      (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
      (hConvInsForm : (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
      (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
      (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay)) (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = []) (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
      (hWShape4 : wTy.shape.size = 4) (hCoutPos : wTy.shape[0]! > 0) (hWF64 : wPay.toFloat64? = some wF64Orig) (hWSizePos : wF64Orig.size > 0) (hMod0 : wF64Orig.size % wTy.shape[0]! = 0)
      (hBiasRead : readConvBiasBefore g idx biasId? wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok convBiasOrig)
      (hScR : readBnConstBefore g idx scaleId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "scale" = .ok (scalePay, scale))
      (hBR : readBnConstBefore g idx bId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "B" = .ok (bnBPay, bVec))
      (hMR : readBnConstBefore g idx meanId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "mean" = .ok (meanPay, mean))
      (hVR : readBnConstBefore g idx varId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "var" = .ok (varPay, variance))
      (hAff : computeBNAffineF64 scale bVec mean variance eps wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok (factor, bnBiasShift))
      (hgEq : let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
        g' = dce (insertBeforeAndRewriteHigh g idx
          [{ name := s!"{(g.nodes[jC]'hjCSz).name}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[], outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
           { name := s!"{(g.nodes[jC]'hjCSz).name}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[], outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
          (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, g.nextValueId, g.nextValueId + 1] (some (g.nodes[jC]'hjCSz).name))) :
      FuseConvBnStepData g g'

def mkConvBnFusedGraph (g : SSAGraph HighOp) (idx : Nat) (convName : String)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (inXId : ValueId) (wTy : TensorType)
    (wF64Orig convBiasOrig factor bnBiasShift : Array Float) : SSAGraph HighOp :=
  let cout := wTy.shape[0]!
  let (wF64, convBias) := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift cout
  let newWId := g.nextValueId; let newBId := newWId + 1
  dce (insertBeforeAndRewriteHigh g idx
    [{ name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[], outputs := #[(newWId, { shape := wTy.shape, dtype := .f32 })] },
     { name := s!"{convName}_bn_b", op := .core (.const (.f32 convBias)), inputs := #[], outputs := #[(newBId, { shape := #[cout], dtype := .f32 })] }]
    (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, newWId, newBId] (some convName))

def fuseConvBnTail (g : SSAGraph HighOp) (idx : Nat) (bnName convName : String)
    (eps : Float) (scaleId bId meanId varId : ValueId) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (inXId : ValueId) (biasId? : Option ValueId) (wPay : ConstPayload) (wTy : TensorType) : Except String (Option (SSAGraph HighOp)) := do
  let ctx := s!"node '{bnName}' (Conv+BatchNormalization)"
  if wTy.shape.size != 4 then throw s!"{ctx}: Conv weight must be 4D, got {wTy.shape.toList}"
  let cout := wTy.shape[0]!
  let some wF64Orig := wPay.toFloat64? | throw s!"{ctx}: Conv weight must be float"
  if cout == 0 || wF64Orig.isEmpty || wF64Orig.size % cout != 0 then throw s!"{ctx}: invalid Conv weight length {wF64Orig.size} for Cout={cout}"
  let convBiasOrig ← readConvBiasBefore g idx biasId? cout ctx
  let (_, scale) ← readBnConstBefore g idx scaleId ctx "scale"
  let (_, bVec) ← readBnConstBefore g idx bId ctx "B"
  let (_, mean) ← readBnConstBefore g idx meanId ctx "mean"
  let (_, variance) ← readBnConstBefore g idx varId ctx "var"
  let (factor, bnBiasShift) ← computeBNAffineF64 scale bVec mean variance eps cout ctx
  pure (some (mkConvBnFusedGraph g idx convName kh kw sh sw pads groups inXId wTy wF64Orig convBiasOrig factor bnBiasShift))

private theorem fuseConvBn_tail_elim {g g' : SSAGraph HighOp} {idx : Nat} {hidx : idx < g.nodes.size} {eps : Float}
    {xId scaleId bId meanId varId bnOutId : ValueId} {outTy : TensorType} {jC : Nat} {hjCLt : jC < idx} {hjCSz : jC < g.nodes.size}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {inXId wId : ValueId} {biasId? : Option ValueId}
    {jW : Nat} {hjWLt : jW < idx} {hjWSz : jW < g.nodes.size} {wPay : ConstPayload} {wTy : TensorType}
    (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)]) (hccEq : g.consumerCount xId = 1)
    (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
    (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
    (hConvInsForm : (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
    (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
    (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay)) (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = []) (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
    (hmatch : fuseConvBnTail g idx (g.nodes[idx]'hidx).name (g.nodes[jC]'hjCSz).name eps scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay wTy = .ok (some g')) :
    FuseConvBnStepData g g' := by
  unfold fuseConvBnTail at hmatch
  obtain ⟨hSh4, hmatch⟩ := except_ite_throw_ok hmatch
  generalize hWF64 : wPay.toFloat64? = owf at hmatch
  rcases owf with _ | wF64Orig; · exact (error_ne_ok hmatch).elim
  dsimp only at hmatch
  obtain ⟨hBad, hmatch⟩ := except_ite_throw_ok hmatch
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBad
  have hWSizePos : wF64Orig.size > 0 := by cases hsz : wF64Orig.size with | zero => rw [Array.isEmpty_iff_size_eq_zero.mpr hsz] at hBad; cases hBad.1.2 | succ _ => exact Nat.zero_lt_succ _
  obtain ⟨convBiasOrig, ⟨scalePay, scale⟩, ⟨bnBPay, bVec⟩, ⟨meanPay, mean⟩, ⟨varPay, variance⟩, ⟨factor, bnBiasShift⟩, hBiasR, hScR, hBR, hMR, hVR, hAff, hEnd⟩ := except_bind_6 hmatch
  cases hEnd
  exact .mk idx hidx eps xId scaleId bId meanId varId bnOutId outTy jC hjCLt hjCSz kh kw sh sw pads groups hasBias inXId wId biasId?
    jW hjWLt hjWSz wPay wTy wF64Orig convBiasOrig scalePay bnBPay meanPay varPay scale bVec mean variance factor bnBiasShift
    hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut hConvInsForm hfpW hJWOp hJWIn hJWOut (bne_eq_false_iff_eq.mp hSh4) (Nat.pos_of_ne_zero hBad.1.1) hWF64 hWSizePos hBad.2 hBiasR hScR hBR hMR hVR hAff rfl

theorem parseConvInputs_ok_some {α : Type} {xs : List ValueId}
    {k : ValueId → ValueId → Option ValueId → Except String (Option α)} {r : α}
    (h : (match (match xs with
      | [a, b] => some (a, b, none)
      | [a, b, c] => some (a, b, some c)
      | _ => none) with
    | none => Except.ok none
    | some (a, b, c) => k a b c) = .ok (some r)) :
    ∃ inXId wId biasId?,
      ((biasId? = none ∧ xs = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ xs = [inXId, wId, bid])) ∧
      k inXId wId biasId? = .ok (some r) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact (ok_none_ne_ok_some h).elim
  · exact (ok_none_ne_ok_some h).elim
  · exact ⟨a, b, none, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨a, b, some c, Or.inr ⟨c, rfl, rfl⟩, h⟩
  · exact (ok_none_ne_ok_some h).elim

private theorem fuseConvBatchNormStep_elim {g g' : SSAGraph HighOp}
    (h : fuseConvBatchNormStep g = .ok (some g')) : FuseConvBnStepData g g' := by
  unfold fuseConvBatchNormStep at h; rw [findFirstNodeMatchExceptHigh_eq] at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  obtain ⟨eps, xId, scaleId, bId, meanId, varId, bnOutId, bnOutTy, hIOp, hIIn, hIOut, hmatch⟩ := highOp_batchNorm_match_ok_some hmatch
  obtain ⟨hcc, hmatch⟩ := ite_eq_ok_some hmatch
  generalize hfpC : findSoleProducerBefore g.nodes.toList idx xId = oc at hmatch
  rcases oc with _ | convNd; · exact (ok_none_ne_ok_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨jC, hjCLt, hjCSz, midTyC, hgetJC', hJCOut0⟩ := findSoleProducerBefore_some_idx hfpC
  cases hgetJC'
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTyC', hJCOp, hJCOut, hmatch⟩ := highOp_conv_match_ne ok_none_ne_ok_some hmatch
  obtain ⟨hTyBeq, hBodyC⟩ := ite_eq_ok_some hmatch
  obtain ⟨inXId, wId, biasId?, hCI, hBodyC⟩ := parseConvInputs_ok_some hBodyC
  generalize hfpW : findSoleProducerBefore g.nodes.toList idx wId = ow at hBodyC
  rcases ow with _ | wNd; · exact (ok_none_ne_ok_some hBodyC).elim
  dsimp only at hBodyC
  obtain ⟨jW, hjWLt, hjWSz, midTyW, hgetJW', hJWOut0⟩ := findSoleProducerBefore_some_idx hfpW
  cases hgetJW'
  obtain ⟨wPay, _, midTyW', hJWOp, hJWIn, hJWOut, hBodyC⟩ := highOp_const_match_ne ok_none_ne_ok_some hBodyC
  have hTail : fuseConvBnTail g idx (g.nodes[idx]'hidx').name (g.nodes[jC]'hjCSz).name eps
      scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay midTyW' = .ok (some g') := by
    cases wPay with | quant _ => exact (ok_none_ne_ok_some hBodyC).elim | f32 _ | fp16 _ => exact hBodyC
  have hmC : midTyC' = midTyC := by rw [hJCOut0] at hJCOut; cases hJCOut; rfl
  have hTyEq : midTyC = bnOutTy := hmC ▸ tensorType_eq_of_beq_f hTyBeq
  have hmW : midTyW' = midTyW := by rw [hJWOut0] at hJWOut; cases hJWOut; rfl
  exact fuseConvBn_tail_elim (hidx := hidx') (hjCLt := hjCLt) (hjCSz := hjCSz) (hjWLt := hjWLt) (hjWSz := hjWSz)
    hIOp hIIn hIOut (beq_iff_eq.mp hcc) hfpC hJCOp (hTyEq ▸ hJCOut0) hCI hfpW hJWOp hJWIn hJWOut0 (hmW ▸ hTail)

theorem fuseConvBatchNormStep_wf {g g' : SSAGraph HighOp} (hwf : WellFormed g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : WellFormed g' := by
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, _, jC, hjCLt, hjCSz, _, _, _, _, _, _, _, inXId, wId, _,
    jW, _, hjWSz, _, wTy, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hConvInsForm, _, _, _, hJWOut, _, hCoutPos, _, _, _, _, _, _, _, _, _, hgEq⟩ :=
    fuseConvBatchNormStep_elim h
  have hinXDef : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> exact hCI.symm ▸ List.mem_cons_self ..)
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 := hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (hJWOut.symm ▸ List.mem_cons_self ..)
  rw [hgEq]; exact wellFormed_dce _ (convBn_insert_wf hwf hidx hinXDef hWPos hCoutPos)

private theorem bnConst_of_read {α : Type} {sem : OpSemantics HighOp α} {g : SSAGraph HighOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size) {vid : ValueId} {ctx lbl : String} {p : ConstPayload} {vs : Array Float}
    (hR : readBnConstBefore g idx vid ctx lbl = .ok (p, vs)) :
    ∃ (ty : TensorType), p.toFloat64? = some vs ∧
      (∃ nd oId oTy, findSoleProducerBefore g.nodes.toList idx vid = some nd ∧
        nd.op = .core (.const p) ∧ nd.inputs.toList = [] ∧ nd.outputs.toList = [(oId, oTy)] ∧ p.toFloat64? = some vs) ∧
      (∀ {env envIdx : Env α}, evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
        ∃ t, envIdx vid = some t ∧ sem.evalOp (.core (.const p)) [] [ty] = some [t]) := by
  obtain ⟨j, hjLt, hjSz, ty, hOp, hIn, hOut, hF64⟩ := readBnConstBefore_elim hR
  exact ⟨ty, hF64, ⟨g.nodes[j]'hjSz, vid, ty, findSoleProducerBefore_of_unique hwf hjLt hjSz hOut, hOp, hIn, hOut, hF64⟩,
    fun hevPre => by obtain ⟨t, hE, hEv⟩ := evalNodes_take_const_at_j sem hwf hjLt hidx hIn hOut hevPre; exact ⟨t, hE, hOp ▸ hEv⟩⟩

theorem fuseConvBatchNormStep_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    {g g' : SSAGraph HighOp} (hwf : WellFormed g) (hExact : GraphStepExactBnFold g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : SemRefines sem g g' := by
  obtain ⟨idx, hidx, eps, xId, scaleId, bId, meanId, varId, bnOutId, outTy,
    jC, hjCLt, hjCSz, kh, kw, sh, sw, pads, groups, hasBias, inXId, wId, biasId?,
    jW, hjWLt, hjWSz, wPay, wTy, wF64Orig, convBiasOrig,
    scalePay, bnBPay, meanPay, varPay, scale, bVec, mean, variance, factor, bnBiasShift,
    hIOp, hIIn, hIOut, hccEq, hfpC, hJCOp, hJCOut, hConvInsForm,
    hfpW, hJWOp, hJWIn, hJWOut, hWShape4, hCoutPos, hWF64, hWSizePos, hMod0,
    hBiasRead, hScR, hBR, hMR, hVR, hAff, hgEq⟩ := fuseConvBatchNormStep_elim h
  have hinXDefIdx : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> exact hCI.symm ▸ List.mem_cons_self ..)
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 := hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (hJWOut.symm ▸ List.mem_cons_self ..)
  obtain ⟨scTy, hScF64, hScEx, hScEval⟩ := bnConst_of_read (sem := sem) hwf hidx hScR
  obtain ⟨bnBTy, hBF64, hBEx, hBEval⟩ := bnConst_of_read (sem := sem) hwf hidx hBR
  obtain ⟨mTy, hMF64, hMEx, hMEval⟩ := bnConst_of_read (sem := sem) hwf hidx hMR
  obtain ⟨vTy, hVF64, hVEx, hVEval⟩ := bnConst_of_read (sem := sem) hwf hidx hVR
  have hBiasE := readConvBiasBefore_elim hBiasRead
  clear hScR hBR hMR hVR hBiasRead h
  obtain ⟨qEps, wOrig, bOrig, scaleR, bnBR, meanR, varR, invStdR, factorR, bnShiftR, wNewR, bNewR,
    hEpsR, hWOrigR, hBOrigR, hScR', hBR', hMR', hVR', hWNewR, hBNewR, hAffRat⟩ :=
    hExact idx hidx eps xId scaleId bId meanId varId bnOutId outTy (g.nodes[jC]'hjCSz) (g.nodes[jW]'hjWSz)
      kh kw sh sw pads groups hasBias xId outTy inXId wId biasId?
      wPay wId wTy wF64Orig convBiasOrig scale bVec mean variance factor bnBiasShift
      scalePay bnBPay meanPay varPay
      hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut rfl
      (by rcases hConvInsForm with ⟨rfl, hCI⟩ | ⟨bid, rfl, hCI⟩ <;> simp only [hCI])
      hfpW hJWOp hJWIn hJWOut hWShape4 hCoutPos hWF64 hWSizePos hMod0
      (hBiasE.imp id fun hBi => by
        obtain ⟨bid, jBi, _, hjBiSz, bPay, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩ := hBi
        exact ⟨bid, g.nodes[jBi]'hjBiSz, bPay, bid, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩)
      hScEx hBEx hMEx hVEx hAff
  clear hExact hccEq hfpC hfpW hWSizePos hMod0 hScEx hBEx hMEx hVEx hAff
  let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
  let cName := (g.nodes[jC]'hjCSz).name
  let preNds : List (IRNode HighOp) :=
    [{ name := s!"{cName}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[], outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
     { name := s!"{cName}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[], outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
  rw [hgEq]
  refine fun env outs hout => evalGraph_dce sem _ (convBn_insert_wf hwf hidx (kh := kh) (kw := kw) (sh := sh) (sw := sw) (pads := pads)
      (groups := groups) (wF64 := folded.1) (bF64 := folded.2) (convName := cName) hinXDefIdx hWPos hCoutPos) env outs ?_
  unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
  refine insertBeforeAndRewrite_preservesSem sem hwf hidx preNds _ (fun env envIdx envAfter _ hevPre hevI => ?_) env outs hout
  obtain ⟨cIns, tc, hluC, hEnvC, hopC⟩ := evalNodes_take_node_at_j sem hwf hjCLt hidx hJCOut hevPre
  obtain ⟨tw, hEnvW, hopW⟩ := evalNodes_take_const_at_j sem hwf hjWLt hidx hJWIn hJWOut hevPre
  obtain ⟨tS, hEnvS, hopS⟩ := hScEval hevPre; obtain ⟨tB, hEnvB, hopB⟩ := hBEval hevPre
  obtain ⟨tM, hEnvM, hopM⟩ := hMEval hevPre; obtain ⟨tV, hEnvV, hopV⟩ := hVEval hevPre
  rw [hJCOp] at hopC; rw [hJWOp] at hopW
  have hxAndIns : ∃ tx, envIdx inXId = some tx ∧
      (cIns = [tx, tw] ∧ (∀ oc, oc < wTy.shape[0]! → bOrig.getD oc 0 = 0) ∨
        ∃ (bPay : ConstPayload) (bTy : TensorType) (bVal : TensorVal α),
          bPay.toFloat64? = some convBiasOrig ∧ convBiasOrig.size = wTy.shape[0]! ∧
          sem.evalOp (.core (.const bPay)) [] [bTy] = some [bVal] ∧ cIns = [tx, tw, bVal]) := by
    rcases hConvInsForm with ⟨hbiN, hCI⟩ | ⟨bid, hbiS, hCI⟩
    · rcases hBiasE with ⟨_, hZero⟩ | ⟨_, _, _, _, _, _, hEq, _⟩
      · rw [hCI] at hluC; obtain ⟨tx, tw', hEnvX, hEnvW', hCEq⟩ := lookupAll_two_elim hluC
        obtain rfl := some_eq_of_eq_some hEnvW hEnvW'
        have hB0 : bOrig = Array.replicate wTy.shape[0]! (0 : Rat) := by
          rw [hZero, f64ArrayToRat?_replicate_zero] at hBOrigR; exact (Option.some.inj hBOrigR).symm
        exact ⟨tx, hEnvX, Or.inl ⟨hCEq, fun oc _ => by rw [hB0]; exact array_replicate_getD _ _ _⟩⟩
      · rw [hbiN] at hEq; cases hEq
    · rcases hBiasE with ⟨hEq, _⟩ | ⟨bid', jBi, hjBiLt, hjBiSz, bPay, bTy, hEq, _, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩
      · rw [hbiS] at hEq; cases hEq
      · rw [hbiS] at hEq; cases hEq
        obtain ⟨tBi, hEnvBi, hopBi⟩ := evalNodes_take_const_at_j sem hwf hjBiLt hidx hBiIn hBiOut hevPre
        rw [hBiOp] at hopBi; rw [hCI] at hluC
        obtain ⟨tx, rest, hEnvX, hluR, hCEq⟩ := lookupAll_cons_elim hluC
        simp only [lookupAll, hEnvW, hEnvBi, Option.some.injEq] at hluR
        exact ⟨tx, hEnvX, Or.inr ⟨bPay, bTy, tBi, hBiF, hBvEq, hopBi, hCEq.trans (congrArg (tx :: ·) hluR.symm)⟩⟩
  obtain ⟨tx, hEnvX, hInsSpec⟩ := hxAndIns
  obtain ⟨bnIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvC, hEnvS, hEnvB, hEnvM, hEnvV, Option.some.injEq] at hluI; rw [← hluI] at hopI
  obtain ⟨wNew, bNew, hwNewSh, hbNewSh, hwNewEv, hbNewEv, hFusedConv⟩ :=
    hlaw kh kw sh sw pads groups hasBias eps wPay scalePay bnBPay meanPay varPay wTy scTy bnBTy mTy vTy outTy
      wF64Orig convBiasOrig scale bVec mean variance folded.1 folded.2
      qEps wOrig bOrig scaleR bnBR meanR varR invStdR factorR bnShiftR wNewR bNewR
      tx tw tS tB tM tV tc y cIns
      hWShape4 hEpsR hWF64 hWOrigR hBOrigR hopW hInsSpec
      hScF64 hBF64 hMF64 hVF64 hScR' hBR' hMR' hVR' hWNewR hBNewR hAffRat hopS hopB hopM hopV hopC hopI
  let envPre1 := Env.set envIdx g.nextValueId wNew
  let envPre2 := Env.set envPre1 (g.nextValueId + 1) bNew
  have hNe : ∀ {v}, v ∈ g.allDefinedIds → (v == g.nextValueId) = false ∧ (v == g.nextValueId + 1) = false := fun hv =>
    ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv)),
     beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt (nextValueId_gt_allDefinedIds g hv)))⟩
  have hNextNe : (g.nextValueId == g.nextValueId + 1) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))
  have hxNe := hNe (allDefinedIdsBefore_sub_all hinXDefIdx)
  exact ⟨envPre2, bindOutputs envPre2 [(bnOutId, outTy)] [y],
    by simp only [preNds, evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil, hwNewEv, hbNewEv, shapesMatch, hwNewSh, hbNewSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre2, envPre1],
    evalNode_singleOut_intro hIOut (by simp only [lookupAll, envPre2, envPre1, Env.set, hxNe.1, hxNe.2, hNextNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hEnvX]) hFusedConv hsmI,
    fun v hv => by rw [hAfterEq]; exact bindOutputs_agree envIdx envPre2 [(bnOutId, outTy)] [y] v (by simp only [envPre2, envPre1, Env.set, (hNe hv).1, (hNe hv).2, Bool.false_eq_true, ↓reduceIte])⟩

theorem fuseConvBatchNormLoop_succ (f : Nat) (g : SSAGraph HighOp) (acc : Nat) :
    fuseConvBatchNormLoop (f + 1) g acc = (fuseConvBatchNormStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseConvBatchNormLoop f g' (acc + 1))) := by
  rw [fuseConvBatchNormLoop]; cases fuseConvBatchNormStep g with
  | error _ => rfl | ok o => cases o <;> rfl

theorem fuseConvBatchNormLoop_wf (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseConvBatchNormStep fuseConvBatchNormLoop
    (fun _ _ => rfl) fuseConvBatchNormLoop_succ WellFormed (fun _ _ => fuseConvBatchNormStep_wf)
    fuel g g' acc cnt hwf h

theorem fuseConvBatchNormLoop_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactBnFoldsAux fuel g)
    (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseConvBatchNormStep fuseConvBatchNormLoop
    (fun _ _ => rfl) fuseConvBatchNormLoop_succ WellFormed GraphExactBnFoldsAux (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseConvBatchNormStep_wf) (fun _ _ g1 hE hstep => hE.2 g1 hstep)
    (fun _ _ _ hwf hE hstep => fuseConvBatchNormStep_sem sem hlaw hwf hE.1 hstep)
    fuel g g' acc cnt hwf hExact h).2

inductive RuleFuseConvGeluData (g g' : SSAGraph HighOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (inId outId : ValueId) (outTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (hIOp : (g.nodes[idx]'hidx).op = .gelu .exact) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (hJOp : (g.nodes[j]'hjSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, outTy)])
      (hgEq : g' = rewriteNodeInPlace g idx (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)) :
      RuleFuseConvGeluData g g'

private theorem ruleFuseConvGelu_elim {g g' : SSAGraph HighOp} (happ : ruleFuseConvGelu.apply g = some g') :
    RuleFuseConvGeluData g g' := by
  unfold ruleFuseConvGelu at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨inId, outId, geluOutTy, hIOp, hIIn, hIOut, hmatch⟩ := highOp_gelu_match_some hmatch
  obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
  rcases oc with _ | convNd; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTy', hJOp, hJOut, hmatch⟩ := highOp_conv_match_ne none_ne_some hmatch
  obtain ⟨hcond, hmatch⟩ := option_ite_some_none hmatch
  cases hmatch
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  simp only [Bool.and_eq_true] at hcond
  have hTyEq : midTy = geluOutTy := hm ▸ tensorType_eq_of_beq_f hcond.1
  exact .mk idx hidx' inId outId geluOutTy j hjLt hjSz kh kw sh sw pads groups hasBias
    hIOp hIIn hIOut (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hTyEq ▸ hJOut0) (by rw [hgetJ'])

private theorem ruleFuseConvGelu_preservesWF : ruleFuseConvGelu.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, j, hjLt, hjSz, _, _, _, _, _, _, _, _, _, _, _, _, hgEq⟩ := ruleFuseConvGelu_elim happ
  rw [hgEq]; exact rewriteNodeInPlace_preservesWF hwf hidx _ _ _ (fun v hv => defBeforeUse_of_lt hwf hjLt hjSz hv)

private theorem ruleFuseConvGelu_preservesSem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvGeluFusionLaw sem) : ruleFuseConvGelu.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, inId, outId, outTy, j, hjLt, hjSz, kh, kw, sh, sw, pads, groups, hasBias,
    hIOp, hIIn, hIOut, hJOp, hJOut, hgEq⟩ := ruleFuseConvGelu_elim happ
  rw [hgEq]
  apply rewriteNodeInPlace_preservesSem sem hidx _ _ (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨gIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro hIOut hluJ
    (hlaw kh kw sh sw pads groups hasBias convIns c y outTy outTy rfl hopJ hopI) hsmI

theorem fuseConvGeluPass_sound : S_fuseConvGeluPass := by
  intro α sem hGelu g hwf
  rw [fuseConvGeluPass_fst_eq]
  exact dce_applyRewrites_single_sem sem ruleFuseConvGelu
    ruleFuseConvGelu_preservesWF (ruleFuseConvGelu_preservesSem sem hGelu) _ g hwf

theorem highFuse_wf : WF_highFuse := by
  intro g g' bnCnt geluCnt hwf h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hg2 : g2 = dce (applyRewrites (g1.nodes.size + 1) [ruleFuseConvGelu] g1) :=
      (congrArg Prod.fst h2.symm).trans (fuseConvGeluPass_fst_eq g1)
    rw [hg2]
    exact dce_applyRewrites_single_wf ruleFuseConvGelu ruleFuseConvGelu_preservesWF _ g1 hwf1

theorem highFuse_sound : S_highFuse := by
  intro α sem hBn hGelu g g' bnCnt geluCnt hwf hExact h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hsem1 := fuseConvBatchNormLoop_sem sem hBn _ g g1 0 bnCnt hwf hExact h1
    have hsem2 : SemRefines sem g1 g2 := by
      rw [show g2 = (fuseConvGeluPass g1).1 from congrArg Prod.fst h2.symm]
      exact fuseConvGeluPass_sound sem hGelu g1 hwf1
    exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

end Vane.Proofs
