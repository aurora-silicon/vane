module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.ConvAddBias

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
-- 4. `fuseMatmulCore` & Full `coreFuse` WF Preservation & Soundness
-- ============================================================================

inductive CoreOpMatmulMatch {ε β : Type}
    (k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : CoreOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (trA trB : Bool) (sb : UInt16) (aId bId o : ValueId) (ty : TensorType)
      (h1 : op = .matmul trA trB sb) (h2 : ins = [aId, bId]) (h3 : outs = [(o, ty)]) (hk : k trA trB sb aId bId o ty = .ok (some r)) :
      CoreOpMatmulMatch k op ins outs r

inductive MatmulScaleConstBinMatch {ε β : Type}
    (k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Except ε (Option β))
    (op1 : CoreOp) (in1 : List ValueId) (out1 : List (ValueId × TensorType))
    (op2 : CoreOp) (in2 : List ValueId) (out2 : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (trA trB : Bool) (oldBits : UInt16) (aId bId o1 : ValueId) (mmOutTy : TensorType) (cPay : ConstPayload) (o2 : ValueId) (cTy : TensorType)
      (h1 : op1 = .matmul trA trB oldBits) (h2 : in1 = [aId, bId]) (h3 : out1 = [(o1, mmOutTy)])
      (h4 : op2 = .const cPay) (h5 : in2 = []) (h6 : out2 = [(o2, cTy)]) (hk : k trA trB oldBits aId bId o1 mmOutTy cPay o2 cTy = .ok (some r)) :
      MatmulScaleConstBinMatch k op1 in1 out1 op2 in2 out2 r

inductive FuseMatmulScaleMatch1 {ε β : Type}
    (k1 k2 : UInt16 → ValueId → ValueId → TensorType → Except ε (Option β))
    (k3 k4 : ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : CoreOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | scalarMul (scBits : UInt16) (mmId o : ValueId) (ty : TensorType) (h1 : op = .elemUnary (.scalarMul scBits)) (h2 : ins = [mmId]) (h3 : outs = [(o, ty)]) (hk : k1 scBits mmId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | scalarDiv (scBits : UInt16) (mmId o : ValueId) (ty : TensorType) (h1 : op = .elemUnary (.scalarDiv scBits)) (h2 : ins = [mmId]) (h3 : outs = [(o, ty)]) (hk : k2 scBits mmId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | binDiv (mmId cId o : ValueId) (ty : TensorType) (h1 : op = .elemBinary .div) (h2 : ins = [mmId, cId]) (h3 : outs = [(o, ty)]) (hk : k3 mmId cId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | binMul (aId bId o : ValueId) (ty : TensorType) (h1 : op = .elemBinary .mul) (h2 : ins = [aId, bId]) (h3 : outs = [(o, ty)]) (hk : k4 aId bId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r

private theorem matmulCheckTransposeSide_match1_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Array Nat → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.matmulCheckTransposeSide.match_1 (fun _ _ _ => Except ε (Option β)) op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    ∃ perm origInId o ty, op = .transpose perm ∧ ins = [origInId] ∧ outs = [(o, ty)] ∧ k perm origInId o ty = .ok (some r) := by
  cases op with
  | transpose perm =>
    rcases ins with _ | ⟨origInId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact ⟨perm, origInId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem coreOp_matmul_match_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseMatmulTransposeStep.match_3 (fun _ _ _ => Except ε (Option β)) op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    CoreOpMatmulMatch k op ins outs r := by
  cases op with
  | matmul trA trB sb =>
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact .mk trA trB sb aId bId o ty rfl rfl rfl h
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem matmulScale_constBin_match_ok {ε β : Type} {op1 : CoreOp} {in1 : List ValueId} {out1 : List (ValueId × TensorType)}
    {op2 : CoreOp} {in2 : List ValueId} {out2 : List (ValueId × TensorType)}
    {k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.matmulScaleMulCheckSide.match_5 (fun _ _ _ _ _ _ => Except ε (Option β)) op1 in1 out1 op2 in2 out2 k (fun _ _ _ _ _ _ => pure none) = .ok (some r)) :
    MatmulScaleConstBinMatch k op1 in1 out1 op2 in2 out2 r := by
  cases op1 with
  | matmul trA trB oldBits =>
    rcases in1 with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases out1 with _ | ⟨⟨o1, mmOutTy⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    cases op2 with
    | const cPay =>
      rcases in2 with _ | _ <;> try exact (ok_none_ne_ok_some h).elim
      rcases out2 with _ | ⟨⟨o2, cTy⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .mk trA trB oldBits aId bId o1 mmOutTy cPay o2 cTy rfl rfl rfl rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem fuseMatmulScaleStep_match1_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k1 k2 : UInt16 → ValueId → ValueId → TensorType → Except ε (Option β)}
    {k3 k4 : ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseMatmulScaleStep.match_1 (fun _ _ _ => Except ε (Option β)) op ins outs k1 k2 k3 k4 (fun _ _ _ => pure none) = .ok (some r)) :
    FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r := by
  cases op with
  | elemUnary uop =>
    cases uop with
    | scalarMul scBits =>
      rcases ins with _ | ⟨mmId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .scalarMul scBits mmId o ty rfl rfl rfl h
    | scalarDiv scBits =>
      rcases ins with _ | ⟨mmId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .scalarDiv scBits mmId o ty rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | elemBinary bop =>
    cases bop with
    | div =>
      rcases ins with _ | ⟨mmId, _ | ⟨cId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .binDiv mmId cId o ty rfl rfl rfl h
    | mul =>
      rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .binMul aId bId o ty rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | _ => exact (ok_none_ne_ok_some h).elim

theorem matmulCheckTransposeSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {ndName : String} {trA trB isLHS : Bool} {aTy bTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeSide g idx ndName trA trB aTy bTy isLHS inpId = .ok (some origInId)) :
    (if isLHS then trA else trB) = false ∧
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (perm : Array Nat) (trOutTy : TensorType),
      (g.nodes[j]'hjSz).op = .transpose perm ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true := by
  unfold matmulCheckTransposeSide at h
  obtain ⟨hCond0, h⟩ := ite_false_ok_some h
  obtain ⟨hAlreadyFalse, _⟩ := Bool.or_eq_false_iff.mp hCond0
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
  rcases otr with _ | trNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨perm, origId', _, _, hJOp, hJIn, _, h⟩ := matmulCheckTransposeSide_match1_ok h
  cases hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB with
  | true =>
    simp only [hValid, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨hAlreadyFalse, j, hjLt, hjSz, perm, midTy,
      hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hValid⟩
  | false =>
    simp only [hValid, Bool.false_eq_true, ↓reduceIte] at h
    cases h4 : (aTy.shape.size == 4 && bTy.shape.size == 4 &&
        (decide (aTy.shape[2]! > 1) || decide (bTy.shape[2]! > 1)) && perm == #[0, 3, 2, 1]) with
    | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; exact (ok_none_ne_ok_some h).elim
    | true =>
      simp only [h4, ↓reduceIte] at h
      cases isLHS <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at h
         cases hkm : (aTy.shape[3]! != bTy.shape[2]!) <;> rw [hkm] at h
         · exact (ok_none_ne_ok_some h).elim
         · exact (error_ne_ok h).elim)

inductive FuseMatmulTrStepData (g g' : SSAGraph CoreOp) : Prop where
  | lhs (idx : Nat) (hidx : idx < g.nodes.size) (trB : Bool) (scaleBits : UInt16) (aId bId outId : ValueId) (outTy aTy bTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newA : ValueId)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul false trB scaleBits) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose perm) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newA]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)])
      (hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true) (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])) :
      FuseMatmulTrStepData g g'
  | rhs (idx : Nat) (hidx : idx < g.nodes.size) (trA : Bool) (scaleBits : UInt16) (aId bId outId : ValueId) (outTy aTy bTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newB : ValueId)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul trA false scaleBits) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose perm) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newB]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)])
      (hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true) (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB])) :
      FuseMatmulTrStepData g g'

theorem fuseMatmulTransposeStep_elim {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : FuseMatmulTrStepData g g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  obtain ⟨trA, trB, scaleBits, aId, bId, outId, outTy, hIOp, hIIn, hIOut, hmatch⟩ := coreOp_matmul_match_ok hmatch
  generalize haTy : g.valueType? aId = oa at hmatch
  generalize hbTy : g.valueType? bId = ob at hmatch
  rcases oa with _ | aTy; · exact (ok_none_ne_ok_some hmatch).elim
  rcases ob with _ | bTy; · exact (ok_none_ne_ok_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok hmatch
  cases optA with
  | some newA =>
    cases hrestA
    obtain ⟨hTrAF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkA
    subst hTrAF
    have hTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
    subst hTyEq
    exact .lhs idx hidx' trB scaleBits aId bId outId outTy trOutTy bTy j hjLt hjSz perm newA
      hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid rfl
  | none =>
    obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok hrestA
    cases optB with
    | none => exact (ok_none_ne_ok_some hrestB).elim
    | some newB =>
      cases hrestB
      obtain ⟨hTrBF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkB
      subst hTrBF
      have hTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
      subst hTyEq
      exact .rhs idx hidx' trA scaleBits aId bId outId outTy aTy trOutTy j hjLt hjSz perm newB
        hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid rfl

theorem matmulTranspose_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    (newOp : CoreOp) (in1 in2 : ValueId)
    (h1 : in1 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in1 ∈ (g.nodes[j]'hjSz).inputs.toList)
    (h2 : in2 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in2 ∈ (g.nodes[j]'hjSz).inputs.toList) :
    WellFormed (rewriteNodeInPlace g idx newOp #[in1, in2]) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx newOp #[in1, in2]
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hdef : ∀ u, u ∈ (g.nodes[idx]'hidx).inputs.toList ∨ u ∈ (g.nodes[j]'hjSz).inputs.toList →
      u ∈ g.allDefinedIdsBefore idx := fun u hu => hu.elim (hwf.defBeforeUse idx hidx u) (defBeforeUse_of_lt hwf hjLt hjSz)
  rcases hv with rfl | rfl
  · exact hdef _ h1
  · exact hdef _ h2

theorem fuseMatmulTransposeStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : WellFormed g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId _ _ _ _ j hjLt hjSz _ newA _ hIIn _ _ _ _ hJIn _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
      (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | rhs idx hidx trA scaleBits aId bId _ _ _ _ j hjLt hjSz _ newB _ hIIn _ _ _ _ hJIn _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
      (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))

theorem fuseMatmulTransposeStep_sem_gen {α : Type} (sem : OpSemantics CoreOp α)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (h : fuseMatmulTransposeStep g = .ok (some g'))
    (hL : ∀ {idx j : Nat} {trB : Bool} {scaleBits : UInt16} {aId bId outId newA : ValueId}
        {perm : Array Nat} {outTy aTy bTy origATy : TensorType} {origA aT bVal y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul false trB scaleBits → (g.nodes[idx]'hidx).inputs.toList = [aId, bId] → (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newA = some origATy →
        (g.nodes[j]'hjSz).op = .transpose perm → (g.nodes[j]'hjSz).inputs.toList = [newA] → (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true →
        origA.shape = origATy.shape.toList → aT.shape = aTy.shape.toList → bVal.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origA] [aTy] = some [aT] → sem.evalOp (.matmul false trB scaleBits) [aT, bVal] [outTy] = some [y] →
        sem.evalOp (.matmul true trB scaleBits) [origA, bVal] [outTy] = some [y])
    (hR : ∀ {idx j : Nat} {trA : Bool} {scaleBits : UInt16} {aId bId outId newB : ValueId}
        {perm : Array Nat} {outTy aTy bTy origBTy : TensorType} {aVal origB bT y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul trA false scaleBits → (g.nodes[idx]'hidx).inputs.toList = [aId, bId] → (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newB = some origBTy →
        (g.nodes[j]'hjSz).op = .transpose perm → (g.nodes[j]'hjSz).inputs.toList = [newB] → (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true →
        aVal.shape = aTy.shape.toList → origB.shape = origBTy.shape.toList → bT.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origB] [bTy] = some [bT] → sem.evalOp (.matmul trA false scaleBits) [aVal, bT] [outTy] = some [y] →
        sem.evalOp (.matmul trA true scaleBits) [aVal, origB] [outTy] = some [y]) :
    SemRefines sem g g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId outId outTy aTy bTy j hjLt hjSz perm newA hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    obtain ⟨origATy, hOrigTy⟩ := valueType?_some_of_mem_before hNewDef
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul true trB scaleBits) #[newA, bId] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ newA bId (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, aT, hluJ, hEnvA, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origA, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aT', bVal, hEnvA', hEnvB, rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvA hEnvA'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvOrig, hEnvB])
      (hL hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI
  | rhs idx hidx trA scaleBits aId bId outId outTy aTy bTy j hjLt hjSz perm newB hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    obtain ⟨origBTy, hOrigTy⟩ := valueType?_some_of_mem_before hNewDef
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul trA true scaleBits) #[aId, newB] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ aId newB (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, bT, hluJ, hEnvB, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origB, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aVal, bT', hEnvA, hEnvB', rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvB hEnvB'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvA, hEnvOrig])
      (hR hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI

theorem fuseMatmulTransposeStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid _ haT hb hTr hMm => hlaw.1 _ _ _ _ _ _ _ _ _ _ haT hb hValid hTr hMm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid ha _ hbT hTr hMm => hlaw.2 _ _ _ _ _ _ _ _ _ _ ha hbT hValid hTr hMm)

theorem fuseMatmulTransposeLoop_succ (f : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    fuseMatmulTransposeLoop (f + 1) g acc = (fuseMatmulTransposeStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseMatmulTransposeLoop f g' (acc + 1))) := by
  rw [fuseMatmulTransposeLoop]; cases fuseMatmulTransposeStep g with
  | error _ => rfl | ok o => cases o <;> rfl

theorem fuseMatmulTransposeLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ WellFormed (fun _ _ => fuseMatmulTransposeStep_wf)
    fuel g g' acc cnt hwf h

theorem fuseMatmulTransposeLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ WellFormed (fun _ _ => True) (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseMatmulTransposeStep_wf) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ hwf _ h => fuseMatmulTransposeStep_sem sem hlaw hwf h)
    fuel g g' acc cnt hwf trivial h).2

theorem fuseMatmulTransposeLoop_sound : S_fuseMatmulTransposeLoop :=
  fun sem hlaw fuel g g' acc cnt hwf h => fuseMatmulTransposeLoop_sem sem hlaw fuel g g' acc cnt hwf h

theorem matmulScale_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {newBits : UInt16} {aId bId : ValueId} {nm : String}
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId]) :
    WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some nm)) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx (.matmul trA trB newBits) #[aId, bId] (some nm)
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
  · exact defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem matmulScale_unary_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {oldBits newBits : UInt16} {aId bId mmId outId : ValueId} {mmOutTy : TensorType}
    {unOp : CoreOp}
    (hIOp : (g.nodes[idx]'hidx).op = unOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits)
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId])
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, mmOutTy)])
    (hFuse : ∀ ta tb tm y,
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp unOp [tm] [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) :=
  dce_rewriteNodeInPlace_sem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name)
    (matmulScale_rewrite_wf hwf hidx hjLt hjSz (trA := trA) (trB := trB) (newBits := newBits)
      (nm := (g.nodes[j]'hjSz).name) hJIn) fun env envIdx envAfter _ hevPre hevI => by
    obtain ⟨mmIns, tm, hluJ, hEnvM, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hluJ
    obtain ⟨unIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI
    simp only [lookupAll, hEnvM, Option.some.injEq] at hluI; subst hluI
    exact evalNode_singleOut_intro hIOut
      (by simp only [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm y hopJ hopI) hsmI

theorem matmulScale_constBin_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j1 j2 : Nat} (hidx : idx < g.nodes.size)
    (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
    {trA trB rev : Bool} {oldBits newBits : UInt16} {aId bId mmId cId outId : ValueId}
    {mmOutTy cTy : TensorType} {binOp : CoreOp} {cPay : ConstPayload}
    (hIOp : (g.nodes[idx]'hidx).op = binOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = if rev then [cId, mmId] else [mmId, cId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits)
    (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId])
    (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, mmOutTy)])
    (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay)
    (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = [])
    (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
    (hFuse : ∀ ta tb tm tc y,
      sem.evalOp (.const cPay) [] [cTy] = some [tc] →
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :=
  dce_rewriteNodeInPlace_sem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name)
    (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz (trA := trA) (trB := trB) (newBits := newBits)
      (nm := (g.nodes[j1]'hj1Sz).name) hJ1In) fun env envIdx envAfter _ hevPre hevI => by
    obtain ⟨mmIns, tm, hlu1, hEnvM, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tc, hEnvC, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hlu1
    obtain ⟨binIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIOp] at hopI; rw [hIIn] at hluI
    have hbinOp : sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] := by
      cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte, lookupAll, hEnvM, hEnvC, Option.some.injEq] at hluI; subst hluI; exact hopI)
    exact evalNode_singleOut_intro hIOut
      (by simp only [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm tc y hop2 hop1 hbinOp) hsmI

inductive MatmulScaleUnaryData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scBits : UInt16) (mmId : ValueId) (scOutTy : TensorType) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId)
      (hfp : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j]'hjSz))
      (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, scOutTy)])
      (hSc : computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) :
      MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g'

private theorem matmulScale_unary_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scBits : UInt16} {mmId : ValueId} {scOutTy : TensorType} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId with
            | some mmNd =>
              Vane.IR.fuseMatmulTransposeStep.match_3 (fun _ _ _ => Except String (Option (SSAGraph CoreOp)))
                mmNd.op mmNd.inputs.toList mmNd.outputs.toList
                (fun trA trB oldBits aId bId _ mmOutTy =>
                  if mmOutTy == scOutTy then do
                    match ← computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv with
                    | some newBits => pure (some (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                    | none => pure none
                  else pure none) (fun _ _ _ => pure none)
            | none => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx mmId = omm at h
  rcases omm with _ | mmNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨trA, trB, oldBits, aId, bId, _, midTy', hJOp, hJIn, hJOut, h⟩ := coreOp_matmul_match_ok h
  obtain ⟨hTyBeq, hBody⟩ := ite_eq_ok_some h
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  have hTyEq : midTy = scOutTy := hm ▸ tensorType_eq_of_beq_f hTyBeq
  obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
  cases opt with
  | none => exact (ok_none_ne_ok_some hrest).elim
  | some newBits =>
    cases hrest
    exact .mk j hjLt hjSz trA trB oldBits newBits aId bId
      (hgetJ'.symm ▸ hfp) (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJIn) (hgetJ'.symm ▸ hTyEq ▸ hJOut0) hSc (by rw [hgetJ'])

inductive MatmulScaleConstBinData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scOutTy : TensorType) (mmId cId : ValueId) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
      (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId) (cTy : TensorType) (cPay : ConstPayload) (vs : Array Float)
      (hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j1]'hj1Sz)) (hfp2 : findSoleProducerBefore g.nodes.toList idx cId = some (g.nodes[j2]'hj2Sz))
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits) (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId]) (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, scOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay) (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = []) (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
      (hNum1 : cTy.numElems = 1) (hF64 : cPay.toFloat64? = some vs) (hVs1 : vs.size = 1) (hSc : computeFoldedScale scName oldBits vs[0]! isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :
      MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g'

private theorem matmulScale_constBin_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scOutTy : TensorType} {mmId cId : ValueId} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId, findSoleProducerBefore g.nodes.toList idx cId with
            | some mmNd, some cNd =>
              Vane.IR.matmulScaleMulCheckSide.match_5 (fun _ _ _ _ _ _ => Except String (Option (SSAGraph CoreOp)))
                mmNd.op mmNd.inputs.toList mmNd.outputs.toList cNd.op cNd.inputs.toList cNd.outputs.toList
                (fun trA trB oldBits aId bId _ mmOutTy cPay _ cTy =>
                  if cTy.numElems == 1 then
                    match cPay.toFloat64? with
                    | some vs =>
                      if mmOutTy == scOutTy && vs.size == 1 then do
                        match ← computeFoldedScale scName oldBits vs[0]! isDiv with
                        | some newBits => pure (some (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                        | none => pure none
                      else pure none
                    | none => pure none
                  else pure none) (fun _ _ _ _ _ _ => pure none)
            | _, _ => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx cId = o2 at h
  rcases o1 with _ | mmNd; · exact (ok_none_ne_ok_some h).elim
  rcases o2 with _ | cNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Sz, midTy1, hgetJ1', hJ1Out0⟩ := findSoleProducerBefore_some_idx hfp1
  obtain ⟨j2, hj2Lt, hj2Sz, midTy2, hgetJ2', hJ2Out0⟩ := findSoleProducerBefore_some_idx hfp2
  obtain ⟨trA, trB, oldBits, aId, bId, _, midTy1', cPay, _, midTy2', hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, h⟩ := matmulScale_constBin_match_ok h
  obtain ⟨hNum1, h⟩ := ite_eq_ok_some h
  generalize hF64 : cPay.toFloat64? = ovs at h
  rcases ovs with _ | vs; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨hcond, hBody⟩ := ite_eq_ok_some h
  simp only [Bool.and_eq_true] at hcond
  have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
  have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
  have hTyEq : midTy1 = scOutTy := h1 ▸ tensorType_eq_of_beq_f hcond.1
  obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
  cases opt with
  | none => exact (ok_none_ne_ok_some hrest).elim
  | some newBits =>
    cases hrest
    exact .mk j1 j2 hj1Lt hj1Sz hj2Lt hj2Sz trA trB oldBits newBits aId bId midTy2 cPay vs
      (hgetJ1'.symm ▸ hfp1) (hgetJ2'.symm ▸ hfp2) (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In)
      (hgetJ1'.symm ▸ hTyEq ▸ hJ1Out0) (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
      (h2 ▸ beq_iff_eq.mp hNum1) hF64 (beq_iff_eq.mp hcond.2) hSc (by rw [hgetJ1'])

theorem matmulScaleMulCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {scName : String} {scOutTy : TensorType} {mmId cId : ValueId} {g' : SSAGraph CoreOp}
    (h : matmulScaleMulCheckSide g idx scName scOutTy mmId cId = .ok (some g')) :
    WellFormed g' := by
  obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
    _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := matmulScale_constBin_elim h
  exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
    (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)

theorem matmulScaleMulCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {mmId cId outId : ValueId} {scOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [mmId, cId] ∨ g.nodes[idx].inputs.toList = [cId, mmId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, scOutTy)])
    (h : matmulScaleMulCheckSide g idx g.nodes[idx].name scOutTy mmId cId = .ok (some g')) :
    SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
    cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
    hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := matmulScale_constBin_elim h
  obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
    (hExact idx hidx).2.2.2 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
      trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
      hOp hIn hOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
  have hStep : ∀ (rev : Bool), (g.nodes[idx]'hidx).inputs.toList = (if rev then [cId, mmId] else [mmId, cId]) →
      SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :=
    fun rev hInR => matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := rev)
      hOp hInR hOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out fun ta tb tm tc y hop2 hop1 hmulOp =>
        hlaw.2.2.2 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqEq hop2 hop1 (by cases rev with | false => exact Or.inl hmulOp | true => exact Or.inr hmulOp)
  exact hIn.elim (hStep false) (hStep true)

inductive FuseMatmulScaleStepKind (g g' : SSAGraph CoreOp) : Prop where
  | scalarMul (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarMul scBits)) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy false g') : FuseMatmulScaleStepKind g g'
  | scalarDiv (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarDiv scBits)) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy true g') : FuseMatmulScaleStepKind g g'
  | constDiv (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .div) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleConstBinData g idx (g.nodes[idx]'hidx).name scOutTy mmId cId true g') : FuseMatmulScaleStepKind g g'
  | constMul (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .mul) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId] ∨ (g.nodes[idx]'hidx).inputs.toList = [cId, mmId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)]) (hSide : matmulScaleMulCheckSide g idx (g.nodes[idx]'hidx).name scOutTy mmId cId = .ok (some g')) : FuseMatmulScaleStepKind g g'

theorem fuseMatmulScaleStep_elim {g g' : SSAGraph CoreOp}
    (h : fuseMatmulScaleStep g = .ok (some g')) : FuseMatmulScaleStepKind g g' := by
  unfold fuseMatmulScaleStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  cases fuseMatmulScaleStep_match1_ok hmatch with
  | scalarMul scBits mmId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .scalarMul idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
  | scalarDiv scBits mmId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .scalarDiv idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
  | binDiv mmId cId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .constDiv idx hidx' mmId cId outId scOutTy hIOp hIIn hIOut (matmulScale_constBin_elim hmatch)
  | binMul aId bId outId scOutTy hIOp hIIn hIOut hmatch =>
    obtain ⟨opt, hchk1, hrest⟩ := except_bind_ok hmatch
    cases opt with
    | some _ => cases hrest; exact .constMul idx hidx' aId bId outId scOutTy hIOp (Or.inl hIIn) hIOut hchk1
    | none => exact .constMul idx hidx' bId aId outId scOutTy hIOp (Or.inr hIIn) hIOut hrest

theorem fuseMatmulScaleStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : WellFormed g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx _ _ _ _ _ _ _ hData | scalarDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, _, newBits, aId, bId, _, _, hJIn, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hjLt hjSz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j]'hjSz).name) hJIn)
  | constDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
      _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)
  | constMul idx hidx _ _ _ _ _ _ _ hSide => exact matmulScaleMulCheckSide_wf hwf hidx hSide

theorem fuseMatmulScaleStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : SemRefines sem g g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
      (hExact idx hidx).1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqEq hopJ hopI)
  | scalarDiv idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.2.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqNe hqEq hopJ hopI)
  | constDiv idx hidx mmId cId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
      cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
      hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.2.1 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
        trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
        hIOp hIIn hIOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
    exact matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := false)
      hIOp hIIn hIOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out
      (fun ta tb tm tc y hop2 hop1 hopI =>
        hlaw.2.2.1 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqNe hqEq hop2 hop1 hopI)
  | constMul idx hidx _ _ _ _ hIOp hIIn hIOut hSide =>
    exact matmulScaleMulCheckSide_sem sem hlaw hwf hExact hidx hIOp hIIn hIOut hSide

theorem fuseMatmulScaleLoop_succ (f : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    fuseMatmulScaleLoop (f + 1) g acc = (fuseMatmulScaleStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseMatmulScaleLoop f g' (acc + 1))) := by
  rw [fuseMatmulScaleLoop]; cases fuseMatmulScaleStep g with
  | error _ => rfl | ok o => cases o <;> rfl

theorem fuseMatmulScaleLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseMatmulScaleStep fuseMatmulScaleLoop
    (fun _ _ => rfl) fuseMatmulScaleLoop_succ WellFormed (fun _ _ => fuseMatmulScaleStep_wf)
    fuel g g' acc cnt hwf h

theorem fuseMatmulScaleLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactMatmulScalesAux fuel g)
    (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulScaleStep fuseMatmulScaleLoop
    (fun _ _ => rfl) fuseMatmulScaleLoop_succ WellFormed GraphExactMatmulScalesAux (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseMatmulScaleStep_wf) (fun _ _ g1 hE hstep => hE.2 g1 hstep)
    (fun _ _ _ hwf hE hstep => fuseMatmulScaleStep_sem sem hlaw hwf hE.1 hstep)
    fuel g g' acc cnt hwf hExact h).2

theorem fuseMatmulCore_wf : WF_fuseMatmulCore := by
  intro g g' cnt hwf h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  exact fuseMatmulScaleLoop_wf _ g1 g' cnt1 cnt (fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1) h2

theorem fuseMatmulCore_sound : S_fuseMatmulCore := by
  intro α sem hTr hSc g g' cnt hwf hExact h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  have hwf1 := fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1
  have hsem1 := fuseMatmulTransposeLoop_sem sem hTr _ g g1 0 cnt1 hwf h1
  have hsem2 := fuseMatmulScaleLoop_sem sem hSc _ g1 g' cnt1 cnt hwf1 (hExact g1 cnt1 h1) h2
  exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

theorem coreFuse_wf : WF_coreFuse := by
  intro g g' actCnt mmCnt hwf h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  exact fuseMatmulCore_wf _ g' mmCnt (wellFormed_fuseConvActCore _ (fuseConvAddBiasCore_wf _ (wellFormed_fuseSiluCore g hwf))) h4

theorem coreFuse_sound : S_coreFuse := by
  intro α sem hSilu hBias hAct hTr hSc g g' actCnt mmCnt hwf hExact h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  have hwf1 := wellFormed_fuseSiluCore g hwf
  have hwf2 := fuseConvAddBiasCore_wf _ hwf1
  have hwf3 := wellFormed_fuseConvActCore _ hwf2
  have h1 := s_fuseSiluCore_unfolded sem hSilu g hwf
  have h2 := fuseConvAddBiasCore_sound sem hBias _ hwf1
  have h3 := s_fuseConvActCore_unfolded sem hAct _ hwf2
  have h4s := fuseMatmulCore_sound sem hTr hSc _ g' mmCnt hwf3 hExact h4
  exact fun env outs hout => h4s env outs (h3 env outs (h2 env outs (h1 env outs hout)))

end Vane.Proofs
