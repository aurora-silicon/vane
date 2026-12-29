module

public import Vane.Proofs.LayoutLift.Emitter
import Vane.Proofs.ProofHelpers
import Vane.Proofs.LayoutLift.Compute
import Vane.Proofs.LayoutLift.Helpers

public section

/-!
# Well-Formedness Invariant (`Vane.Proofs.LayoutLift.WellFormed`)

`LiftWFInv` invariant, its extension lemmas, and `matchLiftableMatmul_spec`.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem classifyBinaryConstCF_pos {s d : Nat} {cInfo : StaticFp16Info}
    {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes)) :
    0 < s ∧ 0 < d ∧ ∀ dim ∈ cSh.toList, dim > 0 := by
  obtain ⟨hs, hd, hCases⟩ := classifyBinaryConstCF_cases hCls
  refine ⟨hs, hd, ?_⟩
  rcases hCases with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
    (intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)

structure LiftWFInv (inIds : List Nat) (maxId : Nat) (origAvail : List Nat)
    (st : LayoutLiftState) : Prop where
  nextGe : maxId ≤ st.nextVid
  valid : NodesValid inIds st.revNodes.reverse
  allLt : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds → v < st.nextVid
  ltMaxInOrig : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds → v < maxId → v ∈ origAvail
  origInAll : ∀ v : Nat, v ∈ origAvail → v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  cfMem : ∀ k vCF s d, vidMapGet st.cfTwin k = some (vCF, s, d) →
    vCF ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  tr0321Mem : ∀ k v4 s d, vidMapGet st.tr0321Map k = some (v4, s, d) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  sliceMem : ∀ k v4 off endOff d s, vidMapGet st.sliceC1Map k = some (v4, off, endOff, d, s) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  trChunkMem : ∀ k v4 off endOff d s, vidMapGet st.trChunkMap k = some (v4, off, endOff, d, s) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  qkvViewMem : ∀ k vCF s f off a b, vidMapGet st.qkvViewMap k = some (vCF, s, f, off, a, b) →
    vCF ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  tr0132Mem : ∀ k vSrc c w s, vidMapGet st.tr0132Map k = some (vSrc, c, w, s) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  sliceH2Mem : ∀ k vSrc c w s off endOff, vidMapGet st.sliceH2Map k = some (vSrc, c, w, s, off, endOff) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  trHWChunkMem : ∀ k vSrc c w s off endOff, vidMapGet st.trHWChunkMap k = some (vSrc, c, w, s, off, endOff) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds

theorem liftWFInv_extend {inIds : List Nat} {maxId : Nat} {origAvail origOut : List Nat}
    {st st' : LayoutLiftState} {newNds : List (IRNode CoreOp)}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hRev : st'.revNodes.reverse = st.revNodes.reverse ++ newNds)
    (hNextLe : st.nextVid ≤ st'.nextVid)
    (hNewValid : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) newNds)
    (hOrigCov : ∀ v : Nat, v ∈ origOut → v ∈ newNds.flatMap IRNode.outputIds)
    (hNewRange : ∀ v : Nat, v ∈ newNds.flatMap IRNode.outputIds → v ∈ origOut ∨ (st.nextVid ≤ v ∧ v < st'.nextVid))
    (hOrigLt : ∀ v : Nat, v ∈ origOut → v < maxId)
    (hCf : ∀ k vCF s d, vidMapGet st'.cfTwin k = some (vCF, s, d) →
      vCF ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTr : ∀ k v4 s d, vidMapGet st'.tr0321Map k = some (v4, s, d) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hSl : ∀ k v4 off endOff d s, vidMapGet st'.sliceC1Map k = some (v4, off, endOff, d, s) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTc : ∀ k v4 off endOff d s, vidMapGet st'.trChunkMap k = some (v4, off, endOff, d, s) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hQv : ∀ k vCF s f off a b, vidMapGet st'.qkvViewMap k = some (vCF, s, f, off, a, b) →
      vCF ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTr0132 : ∀ k vSrc c w s, vidMapGet st'.tr0132Map k = some (vSrc, c, w, s) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hSlH2 : ∀ k vSrc c w s off endOff, vidMapGet st'.sliceH2Map k = some (vSrc, c, w, s, off, endOff) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTrHW : ∀ k vSrc c w s off endOff, vidMapGet st'.trHWChunkMap k = some (vSrc, c, w, s, off, endOff) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds) :
    LiftWFInv inIds maxId (origAvail ++ origOut) st' := by
  have hAllEq : inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds =
      (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) ++ newNds.flatMap IRNode.outputIds := by
    rw [hRev, List.flatMap_append, List.append_assoc]
  refine {
    nextGe := Nat.le_trans hInv.nextGe hNextLe
    valid := hRev ▸ nodesValid_append hInv.valid hNewValid
    allLt := fun v hv => by
      rw [hAllEq, List.mem_append] at hv
      rcases hv with hOld | hNew
      · exact Nat.lt_of_lt_of_le (hInv.allLt v hOld) hNextLe
      · rcases hNewRange v hNew with hO | hF
        · exact Nat.lt_of_lt_of_le (hOrigLt v hO) (Nat.le_trans hInv.nextGe hNextLe)
        · exact hF.2
    ltMaxInOrig := fun v hv hlt => by
      rw [hAllEq, List.mem_append] at hv
      rcases hv with hOld | hNew
      · exact List.mem_append_left _ (hInv.ltMaxInOrig v hOld hlt)
      · rcases hNewRange v hNew with hO | hF
        · exact List.mem_append_right _ hO
        · have := hInv.nextGe; omega
    origInAll := fun v hv => by
      rw [hAllEq, List.mem_append]
      rcases List.mem_append.mp hv with hO | hN
      · exact Or.inl (hInv.origInAll v hO)
      · exact Or.inr (hOrigCov v hN)
    cfMem := hCf
    tr0321Mem := hTr
    sliceMem := hSl
    trChunkMem := hTc
    qkvViewMem := hQv
    tr0132Mem := hTr0132
    sliceH2Mem := hSlH2
    trHWChunkMem := hTrHW
  }

theorem vidMapSet_mem_range {α : Type} {m : Array (Option α)} {k v : ValueId} {x y : α}
    (h : vidMapGet (vidMapSet m k x) v = some y) :
    y = x ∨ vidMapGet m v = some y := by
  by_cases heq : v = k
  · subst heq
    by_cases hlt : v < m.size
    · rw [vidMapGet_set_eq m v x hlt] at h
      exact Or.inl (Option.some.inj h).symm
    · unfold vidMapGet vidMapSet at h
      simp [hlt] at h
  · rw [vidMapGet_set_ne m k v x heq] at h
    exact Or.inr h

theorem liftWFInv_keep_node {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    let stBase : LayoutLiftState := {
      st with
      tyMap := recordNodeTypes st.tyMap nd.outputs.toList
      staticMap := updateStaticMap st.staticMap nd
      revNodes := nd :: st.revNodes
    }
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds) stBase := by
  dsimp only
  have hRev : (nd :: st.revNodes).reverse = st.revNodes.reverse ++ [nd] := by simp
  have hDisjAll : ∀ v : Nat, v ∈ nd.outputIds → v ∉ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds :=
    fun v hv hmem => hNdDisj v hv (hInv.ltMaxInOrig v hmem (hNdLt v hv))
  have hNewV : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) [nd] :=
    nodesValid_single hNdNodup hDisjAll (fun v hv => hInv.origInAll v (hNdIn v hv)) hNdPos
  have hSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ (nd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    intro v hv
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  exact liftWFInv_extend hInv hRev (Nat.le_refl _) hNewV
    (fun v hv => by simpa using hv)
    (fun v hv => Or.inl (by simpa using hv))
    hNdLt
    (fun k vCF s d h => hSub _ (hInv.cfMem k vCF s d h))
    (fun k v4 s d h => hSub _ (hInv.tr0321Mem k v4 s d h))
    (fun k v4 off endOff d s h => hSub _ (hInv.sliceMem k v4 off endOff d s h))
    (fun k v4 off endOff d s h => hSub _ (hInv.trChunkMem k v4 off endOff d s h))
    (fun k vCF s f off a b h => hSub _ (hInv.qkvViewMem k vCF s f off a b h))
    (fun k vSrc c w s h => hSub _ (hInv.tr0132Mem k vSrc c w s h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.sliceH2Mem k vSrc c w s off endOff h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.trHWChunkMem k vSrc c w s off endOff h))

theorem liftWFInv_add_fresh_node {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {fnd : IRNode CoreOp} {fVid : Nat} {fTy : TensorType}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hFOut : fnd.outputs.toList = [(fVid, fTy)])
    (hFVid : fVid = st.nextVid)
    (hFIn : ∀ v : Nat, v ∈ fnd.inputs.toList → v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds)
    (hFPos : ∀ d ∈ fTy.shape.toList, d > 0)
    {cfTwin' : Array (Option (ValueId × Nat × Nat))}
    (hCf : ∀ k vCF s d, vidMapGet cfTwin' k = some (vCF, s, d) →
      vCF = fVid ∨ vidMapGet st.cfTwin k = some (vCF, s, d)) :
    LiftWFInv inIds maxId origAvail {
      st with
      nextVid := st.nextVid + 1
      cfTwin := cfTwin'
      revNodes := fnd :: st.revNodes
    } := by
  have hRev : (fnd :: st.revNodes).reverse = st.revNodes.reverse ++ [fnd] := by simp
  have hOutIds : fnd.outputIds = [fVid] := by simp [IRNode.outputIds, hFOut]
  have hNewV : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) [fnd] :=
    nodesValid_single (by rw [hOutIds]; simp)
      (fun v hv hav => by
        rw [hOutIds, List.mem_singleton] at hv; subst hv
        have := hInv.allLt st.nextVid (hFVid ▸ hav); omega)
      hFIn
      (fun o ho d hd => by rw [hFOut, List.mem_singleton] at ho; subst ho; exact hFPos d hd)
  have hSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ (fnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    intro v hv
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  have hFMem : fVid ∈ inIds ++ (fnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_right _ (by simp [hOutIds])
  have hExt := liftWFInv_extend (origOut := [])
    (st' := { st with nextVid := st.nextVid + 1, cfTwin := cfTwin', revNodes := fnd :: st.revNodes })
    hInv hRev (Nat.le_succ _) hNewV
    (fun _ h => by cases h)
    (fun v hv => by simp [hOutIds] at hv; subst hv; dsimp only; exact Or.inr ⟨by omega, by omega⟩)
    (fun _ h => by cases h)
    (fun k vCF s d h => by
      rcases hCf k vCF s d h with rfl | hOld
      · exact hFMem
      · exact hSub _ (hInv.cfMem k vCF s d hOld))
    (fun k v4 s d h => hSub _ (hInv.tr0321Mem k v4 s d h))
    (fun k v4 off endOff d s h => hSub _ (hInv.sliceMem k v4 off endOff d s h))
    (fun k v4 off endOff d s h => hSub _ (hInv.trChunkMem k v4 off endOff d s h))
    (fun k vCF s f off a b h => hSub _ (hInv.qkvViewMem k vCF s f off a b h))
    (fun k vSrc c w s h => hSub _ (hInv.tr0132Mem k vSrc c w s h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.sliceH2Mem k vSrc c w s off endOff h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.trHWChunkMem k vSrc c w s off endOff h))
  simpa using hExt

theorem liftWFInv_add_two_fresh_nodes {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {cnd fnd : IRNode CoreOp} {cVid fVid : Nat} {cTy fTy : TensorType}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hCOut : cnd.outputs.toList = [(cVid, cTy)])
    (hFOut : fnd.outputs.toList = [(fVid, fTy)])
    (hCVid : cVid = st.nextVid)
    (hFVid : fVid = st.nextVid + 1)
    (hCIn : cnd.inputs.toList = [])
    (hFIn : ∀ v : Nat, v ∈ fnd.inputs.toList →
      v = cVid ∨ v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds)
    (hCPos : ∀ d ∈ cTy.shape.toList, d > 0)
    (hFPos : ∀ d ∈ fTy.shape.toList, d > 0)
    {cfTwin' : Array (Option (ValueId × Nat × Nat))}
    (hCf : ∀ k vCF s d, vidMapGet cfTwin' k = some (vCF, s, d) →
      vCF = fVid ∨ vidMapGet st.cfTwin k = some (vCF, s, d)) :
    LiftWFInv inIds maxId origAvail {
      st with
      nextVid := st.nextVid + 2
      cfTwin := cfTwin'
      revNodes := fnd :: cnd :: st.revNodes
    } := by
  have hSt1 := liftWFInv_add_fresh_node hInv hCOut hCVid (fun v hv => by rw [hCIn] at hv; cases hv) hCPos
    (cfTwin' := st.cfTwin) (fun _ _ _ _ h => Or.inr h)
  have hCMem1 : cVid ∈ inIds ++ (cnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    simp [IRNode.outputIds, hCOut]
  have hSt2 := liftWFInv_add_fresh_node hSt1 hFOut hFVid
    (fun v hv => by
      rcases hFIn v hv with rfl | hOld
      · exact hCMem1
      · simp only [List.reverse_cons, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ hOld)
    hFPos hCf
  simpa [Nat.add_assoc] using hSt2

theorem matchLiftableMatmul_spec {tyMap : Array (Option TensorType)}
    {staticMap : Array (Option StaticFp16Info)} {nd : IRNode CoreOp}
    {aId outId s d f : Nat} {bBytes : ByteArray}
    (hM : matchLiftableMatmul tyMap staticMap nd = some (aId, outId, s, d, f, bBytes)) :
    ∃ bId aTy bInfo outTy,
      nd.op = .matmul false false 0x3c00 ∧
      nd.inputs.toList = [aId, bId] ∧
      nd.outputs.toList = [(outId, outTy)] ∧
      outTy.dtype = .fp16 ∧
      outTy.shape.toList = [1, s, f] ∧
      vidMapGet tyMap aId = some aTy ∧
      aTy.dtype = .fp16 ∧
      aTy.shape.toList = [1, s, d] ∧
      vidMapGet staticMap bId = some bInfo ∧
      bInfo.shape.toList = [1, d, f] ∧
      bInfo.bytes = bBytes ∧
      0 < s ∧ 0 < d ∧ 0 < f ∧
      bBytes.size = 2 * (d * f) := by
  unfold matchLiftableMatmul at hM
  split at hM
  · rename_i aId0 bId0 outId0 outTy hOp hIn hOut
    by_cases hODt : (outTy.dtype != .fp16) = true
    · simp [hODt] at hM
    · simp only [hODt, Bool.false_eq_true, ↓reduceIte] at hM
      have hOutDt : outTy.dtype = .fp16 := by
        cases hd0 : outTy.dtype with | fp16 => rfl | _ => exact absurd (by rw [hd0]; rfl) hODt
      split at hM
      · cases hM
      · cases hATy : vidMapGet tyMap aId0 with
        | none => rw [hATy] at hM; cases hM
        | some aTy =>
          rw [hATy] at hM
          cases hBSt : vidMapGet staticMap bId0 with
          | none => rw [hBSt] at hM; cases hM
          | some bInfo =>
            rw [hBSt] at hM; dsimp only at hM
            by_cases hADtB : (aTy.dtype != .fp16) = true
            · simp [hADtB] at hM
            · simp only [hADtB, Bool.false_eq_true, ↓reduceIte] at hM
              have hADt : aTy.dtype = .fp16 := by
                cases hd0 : aTy.dtype with | fp16 => rfl | _ => exact absurd (by rw [hd0]; rfl) hADtB
              split at hM
              · rename_i s0 d0 dB f0 sO fO hASh hBSh hOSh
                obtain ⟨hCond, hEq⟩ := option_ite_some_none hM
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨⟨hs0, hd0⟩, hf0⟩, hdB⟩, hsO⟩, hfO⟩, hBSz⟩
                have hTup := Option.some.inj hEq
                rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
                rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                subst hdB; subst hsO; subst hfO
                exact ⟨bId0, aTy, bInfo, outTy, hOp, hIn, hOut, hOutDt, hOSh, hATy, hADt, hASh, hBSt, hBSh, rfl, hs0, hd0, hf0, hBSz⟩
              · cases hM
  · cases hM

end Vane.Proofs
