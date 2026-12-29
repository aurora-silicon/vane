module

import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.MatmulCore
public import Vane.IR.Passes.CoreFuse
public import Vane.IR.Passes.DCE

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
-- 9. Per-Node Bit-Exact Guarded `fuseMatmulTransposeBitExactLoop` Proofs
-- ============================================================================

theorem matmulCheckTransposeBitExactSide_lhs_elim
    {g : SSAGraph CoreOp} {idx : Nat} {trA trB : Bool}
    {aTy bTy outTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy true inpId = some origInId) :
    trA = false ∧
    ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (trOutTy origTy : TensorType)
      (hH m k n : Nat),
      (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2] ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      g.valueType? origInId = some origTy ∧
      m > 1 ∧ k ≤ 128 ∧
      origTy.shape.toList = [1, hH, k, m] ∧
      bTy.shape.toList = (if trB then [1, hH, n, k] else [1, hH, k, n]) ∧
      outTy.shape = #[1, hH, m, n] := by
  unfold matmulCheckTransposeBitExactSide at h
  simp only [↓reduceIte] at h
  cases hCond0 : (trA || g.consumerCount inpId != 1) with
  | true => simp [hCond0] at h
  | false =>
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte] at h
    have hTrAF : trA = false := (Bool.or_eq_false_iff.mp hCond0).1
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
    rcases otr with _ | trNd
    · cases h
    · dsimp only at h
      obtain ⟨j, hjLt, hjSz, trOutTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some_idx hfp
      generalize hTrOp : trNd.op = op at h
      generalize hTrIn : trNd.inputs.toList = ins at h
      generalize hTrOut : trNd.outputs.toList = outs at h
      cases op <;> try cases h
      rename_i perm
      rcases ins with _ | ⟨origId', _ | _⟩ <;> try cases h
      rcases outs with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      cases hPerm : (perm == #[0, 1, 3, 2]) with
      | false => simp [hPerm] at h
      | true =>
        simp only [hPerm, ↓reduceIte] at h
        have hPermEq : perm = #[0, 1, 3, 2] := by simpa [beq_iff_eq] using hPerm
        subst hPermEq
        generalize hOrigTy : g.valueType? origId' = oTy at h
        rcases oTy with _ | origTy
        · cases h
        · dsimp only at h
          split at h
          · rename_i hO kO mO hA mA kA hB b2 b3 hY mY nY hOSh hASh hBSh hYSh
            cases hAll : (hO == hA && hB == hA && hY == hA && mO == mA && kO == kA && mY == mA &&
                (if trB then b2 == nY && b3 == kA else b2 == kA && b3 == nY) &&
                decide (mA > 1) && decide (kA ≤ 128)) with
            | false => simp [hAll] at h
            | true =>
              simp only [hAll, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAll
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hBMatch⟩, hmGt⟩, hkLe⟩ := hAll
              subst hO hB hY mO kO mY
              have hBList : bTy.shape.toList =
                  (if trB then [1, hA, nY, kA] else [1, hA, kA, nY]) := by
                cases trB <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hBMatch ⊢ <;>
                  obtain ⟨rfl, rfl⟩ := hBMatch <;> exact hBSh
              have hOutArr : outTy.shape = #[1, hA, mA, nY] := by
                cases outTy with
                | mk sh dt =>
                  cases sh with
                  | mk l =>
                    dsimp only at hYSh
                    subst hYSh; rfl
              exact ⟨hTrAF, j, hjLt, hjSz, trOutTy, origTy, hA, mA, kA, nY,
                hgetJ.symm ▸ hTrOp, hgetJ.symm ▸ hTrIn, hgetJ.symm ▸ hJOut0,
                hOrigTy, hmGt, hkLe, hOSh, hBList, hOutArr⟩
          · cases h

theorem matmulCheckTransposeBitExactSide_rhs_elim
    {g : SSAGraph CoreOp} {idx : Nat} {trA trB : Bool}
    {aTy bTy outTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy false inpId = some origInId) :
    trB = false ∧
    ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (trOutTy origTy : TensorType)
      (hH m k n : Nat),
      (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2] ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      g.valueType? origInId = some origTy ∧
      k > 1 ∧ n ≤ 128 ∧
      aTy.shape.toList = (if trA then [1, hH, k, m] else [1, hH, m, k]) ∧
      origTy.shape.toList = [1, hH, n, k] ∧
      outTy.shape = #[1, hH, m, n] := by
  unfold matmulCheckTransposeBitExactSide at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hCond0 : (trB || g.consumerCount inpId != 1) with
  | true => simp [hCond0] at h
  | false =>
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte] at h
    have hTrBF : trB = false := (Bool.or_eq_false_iff.mp hCond0).1
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
    rcases otr with _ | trNd
    · cases h
    · dsimp only at h
      obtain ⟨j, hjLt, hjSz, trOutTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some_idx hfp
      generalize hTrOp : trNd.op = op at h
      generalize hTrIn : trNd.inputs.toList = ins at h
      generalize hTrOut : trNd.outputs.toList = outs at h
      cases op <;> try cases h
      rename_i perm
      rcases ins with _ | ⟨origId', _ | _⟩ <;> try cases h
      rcases outs with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      cases hPerm : (perm == #[0, 1, 3, 2]) with
      | false => simp [hPerm] at h
      | true =>
        simp only [hPerm, ↓reduceIte] at h
        have hPermEq : perm = #[0, 1, 3, 2] := by simpa [beq_iff_eq] using hPerm
        subst hPermEq
        generalize hOrigTy : g.valueType? origId' = oTy at h
        rcases oTy with _ | origTy
        · cases h
        · dsimp only at h
          split at h
          · rename_i hA a2 a3 hO nO kO hB kB nB hY mY nY hASh hOSh hBSh hYSh
            cases hAll : (hA == hB && hO == hB && hY == hB && nO == nB && kO == kB && nY == nB &&
                (if trA then a2 == kB && a3 == mY else a2 == mY && a3 == kB) &&
                decide (kB > 1) && decide (nB ≤ 128)) with
            | false => simp [hAll] at h
            | true =>
              simp only [hAll, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAll
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hAMatch⟩, hkGt⟩, hnLe⟩ := hAll
              subst hA hO hY nO kO nY
              have hAList : aTy.shape.toList =
                  (if trA then [1, hB, kB, mY] else [1, hB, mY, kB]) := by
                cases trA <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hAMatch ⊢ <;>
                  obtain ⟨rfl, rfl⟩ := hAMatch <;> exact hASh
              have hOutArr : outTy.shape = #[1, hB, mY, nB] := by
                cases outTy with
                | mk sh dt =>
                  cases sh with
                  | mk l =>
                    dsimp only at hYSh
                    subst hYSh; rfl
              exact ⟨hTrBF, j, hjLt, hjSz, trOutTy, origTy, hB, mY, kB, nB,
                hgetJ.symm ▸ hTrOp, hgetJ.symm ▸ hTrIn, hgetJ.symm ▸ hJOut0,
                hOrigTy, hkGt, hnLe, hAList, hOSh, hOutArr⟩
          · cases h

inductive FuseMatmulTrBitExactStepData (g g' : SSAGraph CoreOp) : Prop where
  | lhs (idx : Nat) (hidx : idx < g.nodes.size) (trB : Bool) (scaleBits : UInt16)
      (aId bId outId : ValueId) (outTy aTy bTy origTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (newA : ValueId)
      (hH m k n : Nat)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul false trB scaleBits)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hOrigTy : g.valueType? newA = some origTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2])
      (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newA])
      (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)])
      (hmGt : m > 1) (hkLe : k ≤ 128)
      (hOrigSh : origTy.shape.toList = [1, hH, k, m])
      (hBSh : bTy.shape.toList = (if trB then [1, hH, n, k] else [1, hH, k, n]))
      (hOutSh : outTy.shape = #[1, hH, m, n])
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])) :
      FuseMatmulTrBitExactStepData g g'
  | rhs (idx : Nat) (hidx : idx < g.nodes.size) (trA : Bool) (scaleBits : UInt16)
      (aId bId outId : ValueId) (outTy aTy bTy origTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (newB : ValueId)
      (hH m k n : Nat)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul trA false scaleBits)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hOrigTy : g.valueType? newB = some origTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2])
      (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newB])
      (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)])
      (hkGt : k > 1) (hnLe : n ≤ 128)
      (hASh : aTy.shape.toList = (if trA then [1, hH, k, m] else [1, hH, m, k]))
      (hOrigSh : origTy.shape.toList = [1, hH, n, k])
      (hOutSh : outTy.shape = #[1, hH, m, n])
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB])) :
      FuseMatmulTrBitExactStepData g g'

theorem fuseMatmulTransposeBitExactStep_elim {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : FuseMatmulTrBitExactStepData g g' := by
  unfold fuseMatmulTransposeBitExactStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some h
  generalize hIOp : (g.nodes[idx]'hidx').op = iOp at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iIns at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iOuts at hmatch
  cases iOp <;> try cases hmatch
  rename_i trA trB scaleBits
  rcases iIns with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hmatch
  rcases iOuts with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hmatch
  dsimp only at hmatch
  generalize haTy : g.valueType? aId = oa at hmatch
  generalize hbTy : g.valueType? bId = ob at hmatch
  rcases oa with _ | aTy; · cases hmatch
  rcases ob with _ | bTy; · cases hmatch
  dsimp only at hmatch
  cases hChkA : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy true aId with
  | some newA =>
    rw [hChkA] at hmatch; cases hmatch
    obtain ⟨rfl, j, hjLt, hjSz, trOutTy, origTy, hH, m, k, n,
      hJOp, hJIn, hJOut, hOrigTy, hmGt, hkLe, hOrigSh, hBSh, hOutSh⟩ :=
      matmulCheckTransposeBitExactSide_lhs_elim hChkA
    have hTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
    subst hTyEq
    exact .lhs idx hidx' trB scaleBits aId bId outId outTy trOutTy bTy origTy j hjLt hjSz newA
      hH m k n hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hmGt hkLe hOrigSh hBSh hOutSh rfl
  | none =>
    rw [hChkA] at hmatch; dsimp only at hmatch
    cases hChkB : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy false bId with
    | none => rw [hChkB] at hmatch; cases hmatch
    | some newB =>
      rw [hChkB] at hmatch; cases hmatch
      obtain ⟨rfl, j, hjLt, hjSz, trOutTy, origTy, hH, m, k, n,
        hJOp, hJIn, hJOut, hOrigTy, hkGt, hnLe, hASh, hOrigSh, hOutSh⟩ :=
        matmulCheckTransposeBitExactSide_rhs_elim hChkB
      have hTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
      subst hTyEq
      exact .rhs idx hidx' trA scaleBits aId bId outId outTy aTy trOutTy origTy j hjLt hjSz newB
        hH m k n hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hkGt hnLe hASh hOrigSh hOutSh rfl

theorem fuseMatmulTransposeBitExactStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : WellFormed g' := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId _ _ _ _ _ j hjLt hjSz newA _ _ _ _ _ hIIn _ _ _ _ _ hJIn _ _ _ _ _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
      (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | rhs idx hidx trA scaleBits aId bId _ _ _ _ _ j hjLt hjSz newB _ _ _ _ _ hIIn _ _ _ _ _ hJIn _ _ _ _ _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
      (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))

theorem fuseMatmulTransposeBitExactStep_inputs {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : g'.inputs = g.inputs := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgEq =>
    rw [hgEq]; rfl
  | rhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgEq =>
    rw [hgEq]; rfl

theorem fuseMatmulTransposeBitExactStep_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : SemRefines sem g g' := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId outId outTy aTy bTy origTy j hjLt hjSz newA hH m k n
      hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hmGt hkLe hOrigSh hBSh hOutSh hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul true trB scaleBits) #[newA, bId] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ newA bId
        (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, aT, hluJ, hEnvA, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origA, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aT', bVal, hEnvA', hEnvB, rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvA hEnvA'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvOrig, hEnvB])
      (hLHS trB scaleBits hH m k n origA aT bVal y aTy outTy hmGt hkLe
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig).trans hOrigSh)
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB).trans hBSh)
        hOutSh hopJ hopI) hsmI
  | rhs idx hidx trA scaleBits aId bId outId outTy aTy bTy origTy j hjLt hjSz newB hH m k n
      hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hkGt hnLe hASh hOrigSh hOutSh hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul trA true scaleBits) #[aId, newB] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ aId newB
        (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, bT, hluJ, hEnvB, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origB, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aVal, bT', hEnvA, hEnvB', rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvB hEnvB'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvA, hEnvOrig])
      (hRHS trA scaleBits hH m k n aVal origB bT y bTy outTy hkGt hnLe
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA).trans hASh)
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig).trans hOrigSh)
        hOutSh hopJ hopI) hsmI

theorem fuseMatmulTransposeBitExactLoop_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines sem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  induction fuel generalizing g acc with
  | zero => exact semRefines_refl sem g
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => exact semRefines_refl sem g
    | some g' =>
      exact semRefines_trans sem
        (fuseMatmulTransposeBitExactStep_bitExact_of_laws sem hLHS hRHS hwf hs)
        (ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs))

end Vane.Proofs
