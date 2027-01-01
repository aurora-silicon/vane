module

public import Vane.Proofs.LayoutLift.WellFormed
public import Vane.IR.Validate
import Vane.Proofs.LayoutLift.Helpers

public section

/-!
# Step Well-Formedness (`Vane.Proofs.LayoutLift.StepWF`)

`layoutLiftStep_wf`, `layoutLiftNodes_wf`, and `wellFormed_layoutLiftRawWith`.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

private theorem nodup_singleton (x : Nat) : ([x] : List Nat).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem matmul_afterIn_wf {inIds : List Nat} {maxId : Nat}
    {origAvail : List Nat} {st : LayoutLiftState} {nd : IRNode CoreOp}
    {outId : ValueId} {s d f : Nat} {bBytes : ByteArray}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hNdOutIds : nd.outputIds = [outId])
    (hOutLt : (outId : Nat) < maxId)
    (hOutNotOrig : outId ∉ origAvail)
    (hs : 0 < s) (hd : 0 < d) (hf : 0 < f)
    (nv1 : Nat) (aCFUse : ValueId) (inNds : List (IRNode CoreOp))
    (hNv1Le : st.nextVid ≤ nv1)
    (hACFMem : aCFUse ∈ (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) ++ inNds.flatMap IRNode.outputIds)
    (hInRange : ∀ v : Nat, v ∈ inNds.flatMap IRNode.outputIds → st.nextVid ≤ v ∧ v < nv1)
    (hInValid : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) inNds) :
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
      (let wVid := nv1
       let y4Vid := nv1 + 1
       let wNode : IRNode CoreOp := {
         name := s!"{nd.name}_w"
         op := .const (.fp16 (transposeFp162D bBytes d f))
         inputs := #[]
         outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
       }
       let convNode : IRNode CoreOp := {
         name := s!"{nd.name}_conv"
         op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
         inputs := #[aCFUse, wVid]
         outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
       }
       let (nv2, outNds) := emitCFTo3D nd.name y4Vid f s outId (nv1 + 2)
       let emitted := inNds ++ [wNode, convNode] ++ outNds
       { st with
         nextVid := nv2
         tyMap := recordNodeTypes st.tyMap nd.outputs.toList
         staticMap := updateStaticMap st.staticMap nd
         cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
         revNodes := emitted.reverse ++ st.revNodes }) := by
  let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  let avail1 := avail0 ++ inNds.flatMap IRNode.outputIds
  have hAvail1Lt : ∀ u : Nat, u ∈ avail1 → u < nv1 := by
    intro u hu
    rcases List.mem_append.mp hu with h0 | h1
    · exact Nat.lt_of_lt_of_le (hInv.allLt u h0) hNv1Le
    · exact (hInRange u h1).2
  let wNode : IRNode CoreOp := {
    name := s!"{nd.name}_w"
    op := .const (.fp16 (transposeFp162D bBytes d f))
    inputs := #[]
    outputs := #[(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })]
  }
  let convNode : IRNode CoreOp := {
    name := s!"{nd.name}_conv"
    op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
    inputs := #[aCFUse, nv1]
    outputs := #[(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })]
  }
  have hWOut : wNode.outputIds = [nv1] := rfl
  have hCOut : convNode.outputIds = [nv1 + 1] := rfl
  have hWCO : ([wNode, convNode] : List (IRNode CoreOp)).flatMap IRNode.outputIds = [nv1, nv1 + 1] := rfl
  have hWValid : NodesValid avail1 [wNode] := by
    refine nodesValid_single (nodup_singleton nv1) (fun v hv hav => ?_)
      (fun _ hv => by cases hv) (fun o ho dim hdim => ?_)
    · rw [hWOut, List.mem_singleton] at hv; subst hv
      exact absurd (hAvail1Lt _ hav) (Nat.lt_irrefl _)
    · dsimp only [wNode] at ho; rw [List.mem_singleton] at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
      rcases hdim with rfl | rfl | rfl | rfl <;> omega
  have hCValid : NodesValid (avail1 ++ [wNode].flatMap IRNode.outputIds) [convNode] := by
    refine nodesValid_single (nodup_singleton (nv1 + 1)) (fun v hv hav => ?_)
      (fun v hv => ?_) (fun o ho dim hdim => ?_)
    · rw [hCOut, List.mem_singleton] at hv; subst hv
      rcases List.mem_append.mp hav with h1 | hW
      · have := hAvail1Lt _ h1; omega
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hWOut, List.mem_singleton] at hW
        exact Nat.succ_ne_self _ hW
    · simp only [convNode, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact List.mem_append_left _ hACFMem
      · exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hWOut, List.mem_singleton])
    · dsimp only [convNode] at ho; rw [List.mem_singleton] at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
      rcases hdim with rfl | rfl | rfl | rfl <;> omega
  have hPreValid : NodesValid avail0 (inNds ++ [wNode, convNode]) :=
    nodesValid_append hInValid (nodesValid_append hWValid hCValid)
  let avail2 := avail0 ++ (inNds ++ [wNode, convNode]).flatMap IRNode.outputIds
  have hAvail2Lt : ∀ u : Nat, u ∈ avail2 → u < nv1 + 2 := by
    intro u hu
    dsimp only [avail2] at hu
    rw [List.flatMap_append, ← List.append_assoc, List.mem_append] at hu
    rcases hu with h1 | hWC
    · exact Nat.lt_trans (hAvail1Lt u h1) (by omega)
    · rw [hWCO] at hWC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hWC
      rcases hWC with rfl | rfl <;> omega
  have hY4Mem2 : nv1 + 1 ∈ avail2 := by
    dsimp only [avail2]; rw [List.flatMap_append, ← List.append_assoc, hWCO]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hOutNotAvail2 : outId ∉ avail2 := by
    intro hav
    dsimp only [avail2] at hav
    rw [List.flatMap_append, ← List.append_assoc, List.mem_append] at hav
    rcases hav with h1 | hWC
    · rcases List.mem_append.mp h1 with h0 | hIn
      · exact hOutNotOrig (hInv.ltMaxInOrig outId h0 hOutLt)
      · have h1' : st.nextVid ≤ (outId : Nat) := (hInRange outId hIn).1
        exact absurd (Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hInv.nextGe h1')) (Nat.lt_irrefl _)
    · rw [hWCO] at hWC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hWC
      rcases hWC with hEq | hEq
      · exact absurd (Nat.lt_of_lt_of_le (hEq ▸ hOutLt) (Nat.le_trans hInv.nextGe hNv1Le)) (Nat.lt_irrefl _)
      · have hLt' : nv1 + 1 < maxId := hEq ▸ hOutLt
        exact absurd (Nat.lt_of_lt_of_le hLt' (Nat.le_trans hInv.nextGe (Nat.le_trans hNv1Le (Nat.le_succ _)))) (Nat.lt_irrefl _)
  have hOutLtNv : (outId : Nat) < nv1 + 2 :=
    Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hInv.nextGe (by omega))
  have hOutWF := emitCFTo3D_wf nd.name (nv1 + 1) f s outId (nv1 + 2) avail2 hf hs hAvail2Lt hY4Mem2
    hOutNotAvail2 hOutLtNv
  dsimp only
  cases hOutEq : emitCFTo3D nd.name (nv1 + 1) f s outId (nv1 + 2) with
  | mk nv2 outNds =>
  rw [hOutEq] at hOutWF; dsimp only at hOutWF ⊢
  rcases hOutWF with ⟨hNv2Le, hOutInOutNds, hOutRange, hOutValid⟩
  let emitted := inNds ++ [wNode, convNode] ++ outNds
  have hEmitValid : NodesValid avail0 emitted := nodesValid_append hPreValid hOutValid
  have hRevEq : (emitted.reverse ++ st.revNodes).reverse = st.revNodes.reverse ++ emitted := by
    simp only [List.reverse_append, List.reverse_reverse]
  have hSub : ∀ v : Nat, v ∈ avail0 →
      v ∈ inIds ++ (emitted.reverse ++ st.revNodes).reverse.flatMap IRNode.outputIds := fun v hv => by
    rw [hRevEq, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  have hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId := fun v hv => by
    rw [hNdOutIds, List.mem_singleton] at hv; exact hv ▸ hOutLt
  refine liftWFInv_extend hInv hRevEq (by dsimp only; omega) hEmitValid ?_ ?_ hNdLt ?_
    (fun k v4 s' d' hG => hSub _ (hInv.tr0321Mem k v4 s' d' hG))
    (fun k v4 off endOff d' s' hG => hSub _ (hInv.sliceMem k v4 off endOff d' s' hG))
    (fun k v4 off endOff d' s' hG => hSub _ (hInv.trChunkMem k v4 off endOff d' s' hG))
    (fun k vCF s' f' off' a' b' hG => hSub _ (hInv.qkvViewMem k vCF s' f' off' a' b' hG))
    (fun k vSrc c w s' hG => hSub _ (hInv.tr0132Mem k vSrc c w s' hG))
    (fun k vSrc c w s' off endOff hG => hSub _ (hInv.sliceH2Mem k vSrc c w s' off endOff hG))
    (fun k vSrc c w s' off endOff hG => hSub _ (hInv.trHWChunkMem k vSrc c w s' off endOff hG))
  · intro v hv
    rw [hNdOutIds, List.mem_singleton] at hv; subst hv
    dsimp only [emitted]; rw [List.flatMap_append]
    exact List.mem_append_right _ hOutInOutNds
  · intro v hv
    dsimp only [emitted] at hv
    rw [List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append] at hv
    rcases hv with (h1 | hWC) | hO
    · have := hInRange v h1; dsimp only; exact Or.inr ⟨this.1, by omega⟩
    · rw [hWCO] at hWC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hWC
      dsimp only; rcases hWC with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
    · rcases hOutRange v hO with rfl | hR
      · exact Or.inl (by rw [hNdOutIds]; exact List.mem_cons_self ..)
      · exact Or.inr ⟨by omega, hR.2⟩
  · intro k vCF s' d' hGet
    rw [hRevEq, List.flatMap_append, ← List.append_assoc]
    rcases vidMapSet_mem_range hGet with hEq | hOld
    · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      refine List.mem_append_right _ ?_
      dsimp only [emitted]; rw [List.flatMap_append, List.flatMap_append, hWCO]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact List.mem_append_left _ (hInv.cfMem k vCF s' d' hOld)

private theorem transpose_0213_wf {inIds : List Nat} {maxId : Nat}
    {origAvail : List Nat} {st : LayoutLiftState} {nd : IRNode CoreOp}
    {outId vCF : ValueId} {outTy : TensorType} {s off h dh : Nat}
    {tyM : Array (Option TensorType)} {stM : Array (Option StaticFp16Info)}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hOutL : nd.outputs.toList = [(outId, outTy)])
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hs : 0 < s) (hh : 0 < h) (hdh : 0 < dh)
    (hVCFMem : vCF ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) :
    let slNode : IRNode CoreOp := {
      name := s!"{nd.name}_cfsl"
      op := .slice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]
      inputs := #[vCF]
      outputs := #[(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })]
    }
    let rshNode : IRNode CoreOp := {
      name := s!"{nd.name}_cfrsh"
      op := .reshape #[1, h, dh, s]
      inputs := #[st.nextVid]
      outputs := #[(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })]
    }
    let trNode : IRNode CoreOp := {
      name := nd.name
      op := .transpose #[0, 1, 3, 2]
      inputs := #[st.nextVid + 1]
      outputs := #[(outId, outTy)]
    }
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
      { st with
        nextVid := st.nextVid + 2
        tyMap := tyM
        staticMap := stM
        tr0132Map := vidMapSet st.tr0132Map outId (st.nextVid + 1, h, dh, s)
        revNodes := trNode :: rshNode :: slNode :: st.revNodes } := by
  intro slNode rshNode trNode
  have hdKPos : 0 < h * dh := Nat.mul_pos hh hdh
  have hNdOutIds : nd.outputIds = [outId] := by
    simp only [IRNode.outputIds, hOutL, List.map_cons, List.map_nil]
  let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
  have hOutLt : outId < maxId := hNdLt outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
  have hOutNotAvail0 : outId ∉ avail0 := fun hav => hOutNotOrig (hInv.ltMaxInOrig outId hav hOutLt)
  have hSlOut : slNode.outputIds = [st.nextVid] := rfl
  have hRshOut : rshNode.outputIds = [st.nextVid + 1] := rfl
  have hTrOut : trNode.outputIds = [outId] := rfl
  have hOut3 : ([slNode, rshNode, trNode] : List (IRNode CoreOp)).flatMap IRNode.outputIds =
      [st.nextVid, st.nextVid + 1, outId] := rfl
  have hSlValid : NodesValid avail0 [slNode] :=
    nodesValid_single (nodup_singleton st.nextVid)
      (fun v hv hav => by rw [hSlOut, List.mem_singleton] at hv; subst hv; exact absurd (hInv.allLt _ hav) (Nat.lt_irrefl _))
      (fun v hv => by dsimp only [slNode] at hv; rw [List.mem_singleton] at hv; subst hv; exact hVCFMem)
      (fun o ho d hd => by
        dsimp only [slNode] at ho; rw [List.mem_singleton] at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega)
  have hRshValid : NodesValid (avail0 ++ [slNode].flatMap IRNode.outputIds) [rshNode] :=
    nodesValid_single (nodup_singleton (st.nextVid + 1))
      (fun v hv hav => by
        rw [hRshOut, List.mem_singleton] at hv; subst hv
        rcases List.mem_append.mp hav with h0 | h1
        · have := hInv.allLt _ h0; omega
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hSlOut, List.mem_singleton] at h1
          exact Nat.succ_ne_self _ h1)
      (fun v hv => by
        dsimp only [rshNode] at hv; rw [List.mem_singleton] at hv; subst hv
        exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hSlOut, List.mem_singleton]))
      (fun o ho d hd => by
        dsimp only [rshNode] at ho; rw [List.mem_singleton] at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega)
  have hTrValid : NodesValid ((avail0 ++ [slNode].flatMap IRNode.outputIds) ++ [rshNode].flatMap IRNode.outputIds) [trNode] :=
    nodesValid_single (nodup_singleton outId)
      (fun v hv hav => by
        rw [hTrOut, List.mem_singleton] at hv; subst hv
        have hGe := hInv.nextGe
        rcases List.mem_append.mp hav with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact hOutNotAvail0 h0
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hSlOut, List.mem_singleton] at h1
            exact absurd (Nat.lt_of_lt_of_le (h1 ▸ hOutLt) hGe) (Nat.lt_irrefl _)
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hRshOut, List.mem_singleton] at h2
          have hLt2 : st.nextVid + 1 < maxId := h2 ▸ hOutLt
          exact absurd (Nat.lt_of_lt_of_le hLt2 (Nat.le_trans hGe (Nat.le_succ _))) (Nat.lt_irrefl _))
      (fun v hv => by
        dsimp only [trNode] at hv; rw [List.mem_singleton] at hv; subst hv
        exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hRshOut, List.mem_singleton]))
      (fun o ho d hd => by
        dsimp only [trNode] at ho; rw [List.mem_singleton] at ho; subst ho
        exact hNdPos (outId, outTy) (by rw [hOutL]; exact List.mem_cons_self ..) d hd)
  have hNewValid : NodesValid avail0 [slNode, rshNode, trNode] :=
    nodesValid_append (nodesValid_append hSlValid hRshValid)
      (by rw [List.flatMap_append, ← List.append_assoc]; exact hTrValid)
  have hRevEq : (trNode :: rshNode :: slNode :: st.revNodes).reverse =
      st.revNodes.reverse ++ [slNode, rshNode, trNode] := by
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  have hSub3 : ∀ v : Nat, v ∈ avail0 →
      v ∈ inIds ++ (trNode :: rshNode :: slNode :: st.revNodes).reverse.flatMap IRNode.outputIds := fun v hv => by
    rw [hRevEq, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  refine liftWFInv_extend hInv hRevEq (by dsimp only; omega) hNewValid ?_ ?_ hNdLt
    (fun k vCF' s' d' hG => hSub3 _ (hInv.cfMem k vCF' s' d' hG))
    (fun k v4 s' d' hG => hSub3 _ (hInv.tr0321Mem k v4 s' d' hG))
    (fun k v4 off' endOff' d' s' hG => hSub3 _ (hInv.sliceMem k v4 off' endOff' d' s' hG))
    (fun k v4 off' endOff' d' s' hG => hSub3 _ (hInv.trChunkMem k v4 off' endOff' d' s' hG))
    (fun k vCF' s' f' off' a' b' hG => hSub3 _ (hInv.qkvViewMem k vCF' s' f' off' a' b' hG))
    (fun k vSrc' c' w' s' hG => by
      rcases vidMapSet_mem_range hG with hEq | hOld
      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        rw [hRevEq, List.flatMap_append, ← List.append_assoc, hOut3]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact hSub3 _ (hInv.tr0132Mem k vSrc' c' w' s' hOld))
    (fun k vSrc' c' w' s' off' endOff' hG => hSub3 _ (hInv.sliceH2Mem k vSrc' c' w' s' off' endOff' hG))
    (fun k vSrc' c' w' s' off' endOff' hG => hSub3 _ (hInv.trHWChunkMem k vSrc' c' w' s' off' endOff' hG))
  · intro v hv
    rw [hNdOutIds, List.mem_singleton] at hv; subst hv
    rw [hOut3]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro v hv
    rw [hOut3] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨by omega, by dsimp only; omega⟩
    · exact Or.inr ⟨by omega, by dsimp only; omega⟩
    · exact Or.inl (by rw [hNdOutIds]; exact List.mem_cons_self ..)

private theorem concat_id_wf {inIds : List Nat} {maxId : Nat}
    {origAvail : List Nat} {st : LayoutLiftState} {nd : IRNode CoreOp}
    {outId vSrc : ValueId} {outTy : TensorType} {c w s : Nat}
    {tyM : Array (Option TensorType)} {stM : Array (Option StaticFp16Info)}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hOutL : nd.outputs.toList = [(outId, outTy)])
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hVSrcMem : vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) :
    let idNode : IRNode CoreOp := {
      name := s!"{nd.name}_id"
      op := .reshape #[1, c, w, s]
      inputs := #[vSrc]
      outputs := #[(outId, outTy)]
    }
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
      { st with tyMap := tyM, staticMap := stM, revNodes := idNode :: st.revNodes } := by
  intro idNode
  have hNdOutIds : nd.outputIds = [outId] := by
    simp only [IRNode.outputIds, hOutL, List.map_cons, List.map_nil]
  let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
  have hOutLt : outId < maxId := hNdLt outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
  have hOutNotAvail0 : outId ∉ avail0 := fun hav => hOutNotOrig (hInv.ltMaxInOrig outId hav hOutLt)
  have hIdOut : idNode.outputIds = [outId] := rfl
  have hIdValid : NodesValid avail0 [idNode] :=
    nodesValid_single (nodup_singleton outId)
      (fun v hv hav => by rw [hIdOut, List.mem_singleton] at hv; subst hv; exact hOutNotAvail0 hav)
      (fun v hv => by dsimp only [idNode] at hv; rw [List.mem_singleton] at hv; subst hv; exact hVSrcMem)
      (fun o ho d hd => by
        dsimp only [idNode] at ho; rw [List.mem_singleton] at ho; subst ho
        exact hNdPos (outId, outTy) (by rw [hOutL]; exact List.mem_cons_self ..) d hd)
  have hRevEq : (idNode :: st.revNodes).reverse = st.revNodes.reverse ++ [idNode] := List.reverse_cons
  have hSub1 : ∀ v : Nat, v ∈ avail0 →
      v ∈ inIds ++ (idNode :: st.revNodes).reverse.flatMap IRNode.outputIds := fun v hv => by
    rw [hRevEq, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  refine liftWFInv_extend hInv hRevEq (Nat.le_refl _) hIdValid ?_ ?_ hNdLt
    (fun k vCF' s' d' hG => hSub1 _ (hInv.cfMem k vCF' s' d' hG))
    (fun k v4 s' d' hG => hSub1 _ (hInv.tr0321Mem k v4 s' d' hG))
    (fun k v4 off' endOff' d' s' hG => hSub1 _ (hInv.sliceMem k v4 off' endOff' d' s' hG))
    (fun k v4 off' endOff' d' s' hG => hSub1 _ (hInv.trChunkMem k v4 off' endOff' d' s' hG))
    (fun k vCF' s' f' off' a' b' hG => hSub1 _ (hInv.qkvViewMem k vCF' s' f' off' a' b' hG))
    (fun k vSrc' c' w' s' hG => hSub1 _ (hInv.tr0132Mem k vSrc' c' w' s' hG))
    (fun k vSrc' c' w' s' off' endOff' hG => hSub1 _ (hInv.sliceH2Mem k vSrc' c' w' s' off' endOff' hG))
    (fun k vSrc' c' w' s' off' endOff' hG => hSub1 _ (hInv.trHWChunkMem k vSrc' c' w' s' off' endOff' hG))
  · intro v hv
    rw [hNdOutIds, List.mem_singleton] at hv; subst hv
    exact List.mem_cons_self ..
  · intro v hv
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hIdOut, List.mem_singleton] at hv
    subst hv; exact Or.inl (by rw [hNdOutIds]; exact List.mem_cons_self ..)

private theorem unary_cf_branch_wf {inIds : List Nat} {maxId : Nat}
    {origAvail origAvail' : List Nat} {st stBase : LayoutLiftState} {name : String}
    {op : CoreOp} {inId outId : ValueId} {outTy : TensorType}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hBase : LiftWFInv inIds maxId origAvail' stBase)
    (hAllSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ stBase.revNodes.reverse.flatMap IRNode.outputIds)
    (hFlag : Bool) :
    LiftWFInv inIds maxId origAvail'
      (if hFlag then
        match outTy.shape.toList, vidMapGet st.cfTwin inId with
        | [1, s, d], some (inCF, s', d') =>
          if s > 0 && d > 0 && s' == s && d' == d then
            let cfVid := stBase.nextVid
            let cfNd : IRNode CoreOp := {
              name := s!"{name}_cf"
              op := op
              inputs := #[inCF]
              outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
            }
            { stBase with
              nextVid := cfVid + 1
              cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
              revNodes := cfNd :: stBase.revNodes }
          else stBase
        | _, _ => stBase
      else stBase) := by
  split
  · split
    · rename_i s d inCF s' d' _ hCf
      by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
      · simp only [hCond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        have hs : 0 < s := hCond.1.1.1
        have hd : 0 < d := hCond.1.1.2
        exact liftWFInv_add_fresh_node hBase rfl rfl
          (fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
            exact hAllSub _ (hInv.cfMem inId v s' d' hCf))
          (fun dim hdim => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
            rcases hdim with rfl | rfl | rfl | rfl <;> omega)
          (fun _ _ _ _ hGet => (vidMapSet_mem_range hGet).elim (fun hEq => Or.inl (Prod.mk.inj hEq).1) Or.inr)
      · rw [ite_eq_right (fun h => absurd h hCond)]; exact hBase
    · exact hBase
  · exact hBase

private theorem binary_const_cf_wf {inIds : List Nat} {maxId : Nat}
    {origAvail origAvail' : List Nat} {st stBase : LayoutLiftState} {name cName : String}
    {bop : ElemBinaryOp} {cfId aCF' cId outId : ValueId} {s d sX dX : Nat}
    {inArr : Array ValueId}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hBase : LiftWFInv inIds maxId origAvail' stBase)
    (hAllSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ stBase.revNodes.reverse.flatMap IRNode.outputIds)
    (hs : 0 < s) (hd : 0 < d)
    (hCfX : vidMapGet st.cfTwin cfId = some (aCF', sX, dX))
    (hInMem : ∀ v, v ∈ inArr.toList → v = stBase.nextVid ∨ v = aCF') :
    LiftWFInv inIds maxId origAvail'
      (match vidMapGet st.staticMap cId with
       | some info =>
         match classifyBinaryConstCF s d info with
         | some (_, cSh, cBytes) =>
           let cVid := stBase.nextVid
           let cfVid := stBase.nextVid + 1
           let cNd : IRNode CoreOp := { name := cName, op := .const (.fp16 cBytes), inputs := #[], outputs := #[(cVid, { shape := cSh, dtype := .fp16 })] }
           let cfNd : IRNode CoreOp := { name := s!"{name}_cf", op := .elemBinary bop, inputs := inArr, outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })] }
           { stBase with nextVid := cfVid + 1, cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d), revNodes := cfNd :: cNd :: stBase.revNodes }
         | none => stBase
       | none => stBase) := by
  cases hSt : vidMapGet st.staticMap cId with
  | none => exact hBase
  | some info =>
    dsimp only
    cases hCls : classifyBinaryConstCF s d info with
    | none => exact hBase
    | some clsRes =>
      rcases clsRes with ⟨kind, cSh, cBytes⟩; dsimp only
      have ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
      exact liftWFInv_add_two_fresh_nodes hBase rfl rfl rfl rfl rfl
        (fun v hv => (hInMem v hv).elim Or.inl (fun hEq => Or.inr (hEq ▸ hAllSub _ (hInv.cfMem cfId aCF' sX dX hCfX))))
        hCPos
        (fun dim hdim => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
        (fun _ _ _ _ hGet => (vidMapSet_mem_range hGet).elim (fun hEq => Or.inl (Prod.mk.inj hEq).1) Or.inr)

theorem layoutLiftStep_wf (wantsCF : Array Bool) {inIds : List Nat} {maxId : Nat}
    {origAvail : List Nat} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds) (layoutLiftStep wantsCF st nd) := by
  dsimp only [layoutLiftStep]
  cases hMm : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some mm =>
    rcases mm with ⟨aId, outId, s, d, f, bBytes⟩
    dsimp only
    obtain ⟨bId, _, _, outTy, _, hInL, hOutL, _, _, _, _, _, _, _, _, hs, hd, hf, _⟩ :=
      matchLiftableMatmul_spec hMm
    have hNdOutIds : nd.outputIds = [outId] := by
      simp only [IRNode.outputIds, hOutL, List.map_cons, List.map_nil]
    have hOutLt : (outId : Nat) < maxId := hNdLt outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
    have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by rw [hNdOutIds]; exact List.mem_cons_self ..)
    have hAInAll : aId ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds :=
      hInv.origInAll aId (hNdIn aId (by rw [hInL]; exact List.mem_cons_self ..))
    have hAfter := matmul_afterIn_wf hInv hNdOutIds hOutLt hOutNotOrig hs hd hf (bBytes := bBytes)
    have hEmit := emit3DToCF_wf nd.name aId s d st.nextVid
      (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) hs hd hInv.allLt hAInAll
    cases hCf : vidMapGet st.cfTwin aId with
    | none =>
      dsimp only
      cases hEmEq : emit3DToCF nd.name aId s d st.nextVid with
      | mk nv1 rest =>
      cases rest with | mk aCFUse inNds =>
      rw [hEmEq] at hEmit; dsimp only at hEmit ⊢
      exact hAfter nv1 aCFUse inNds hEmit.1 (List.mem_append_right _ hEmit.2.2.2.1) hEmit.2.2.2.2.1 hEmit.2.2.2.2.2
    | some entry =>
      rcases entry with ⟨aCF, s', d'⟩
      dsimp only
      by_cases hCond : (s' == s && d' == d) = true
      · simp only [hCond, ↓reduceIte]
        exact hAfter st.nextVid aCF [] (Nat.le_refl _) (List.mem_append_left _ (hInv.cfMem aId aCF s' d' hCf))
          (fun _ h => by cases h) (nodesValid_nil _)
      · rw [ite_eq_right (fun h => absurd h hCond)]
        cases hEmEq : emit3DToCF nd.name aId s d st.nextVid with
        | mk nv1 rest =>
        cases rest with | mk aCFUse inNds =>
        rw [hEmEq] at hEmit; dsimp only at hEmit ⊢
        exact hAfter nv1 aCFUse inNds hEmit.1 (List.mem_append_right _ hEmit.2.2.2.1) hEmit.2.2.2.2.1 hEmit.2.2.2.2.2
  | none =>
    dsimp only
    have hBase0 := liftWFInv_keep_node hInv hNdNodup hNdDisj hNdLt hNdIn hNdPos
    dsimp only at hBase0
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase0 ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase0 ⊢
    let stBase : LayoutLiftState := { st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes }
    have hBase : LiftWFInv inIds maxId (origAvail ++ nd.outputIds) stBase := hBase0
    have hAllSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
        v ∈ inIds ++ stBase.revNodes.reverse.flatMap IRNode.outputIds := fun v hv => by
      simp only [stBase, List.reverse_cons, List.flatMap_append, ← List.append_assoc]
      exact List.mem_append_left _ hv
    cases hOp : nd.op with
    | slice beg en step =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons inId rI => cases rI with | cons _ _ => exact hBase | nil =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩; dsimp only
      have hAfterSlSt2 : ∀ (st2 : LayoutLiftState),
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st2 → st2.revNodes = stBase.revNodes →
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
            (match vidMapGet st.tr0132Map inId with
             | some (vSrc, c, w, s) =>
               match beg.toList, en.toList, step.toList, outTy.shape.toList with
               | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                 if outTy.dtype == DType.fp16 && c > 0 && w > 0 && s > 0 &&
                    cE == c && cO == c && wE == w && wO == w &&
                    off < endOff && endOff <= s && chunk == endOff - off then
                   { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                 else st2
               | _, _, _, _ => st2
             | none => st2) := by
        intro st2 hSt2Wf hSt2Rev
        cases hTr : vidMapGet st.tr0132Map inId with
        | none => exact hSt2Wf
        | some tEntry =>
          rcases tEntry with ⟨vSrc, c, w, s⟩; dsimp only; split
          · split
            · refine { hSt2Wf with sliceH2Mem := fun k vSrc' c' w' s' off' endOff' hGet => ?_ }
              rcases vidMapSet_mem_range hGet with hEq | hOld
              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt2Rev]; exact hAllSub _ (hInv.tr0132Mem inId vSrc' c w s hTr)
              · exact hSt2Wf.sliceH2Mem k vSrc' c' w' s' off' endOff' hOld
            · exact hSt2Wf
          · exact hSt2Wf
      have hAfterSlSt1 : ∀ (st1 : LayoutLiftState),
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 → st1.revNodes = stBase.revNodes →
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
            (let st2 :=
              match vidMapGet st.qkvViewMap inId with
              | some (vCF, s, f, off, a, b) =>
                match beg.toList, en.toList, step.toList, outTy.shape.toList with
                | [0, 0, idx, 0], [1, sE, endIdx, bE], [1, 1, 1, 1], [1, sO, 1, bO] =>
                  if outTy.dtype == DType.fp16 && sE == s && sO == s && bE == b && bO == b &&
                     idx < a && endIdx == idx + 1 then
                    { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off + idx * b, 1, b) }
                  else st1
                | _, _, _, _ => st1
              | none => st1
            match vidMapGet st.tr0132Map inId with
            | some (vSrc, c, w, s) =>
              match beg.toList, en.toList, step.toList, outTy.shape.toList with
              | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                if outTy.dtype == DType.fp16 && c > 0 && w > 0 && s > 0 &&
                   cE == c && cO == c && wE == w && wO == w &&
                   off < endOff && endOff <= s && chunk == endOff - off then
                  { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                else st2
              | _, _, _, _ => st2
            | none => st2) := by
        intro st1 hSt1Wf hSt1Rev; dsimp only; apply hAfterSlSt2
        · cases hQv : vidMapGet st.qkvViewMap inId with
          | none => exact hSt1Wf
          | some qEntry =>
            rcases qEntry with ⟨vCF, s, f, off, a, b⟩; dsimp only; split
            · split
              · refine { hSt1Wf with qkvViewMem := fun k vCF' s' f' off' a' b' hGet => ?_ }
                rcases vidMapSet_mem_range hGet with hEq | hOld
                · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt1Rev]; exact hAllSub _ (hInv.qkvViewMem inId vCF' s f off a b hQv)
                · exact hSt1Wf.qkvViewMem k vCF' s' f' off' a' b' hOld
              · exact hSt1Wf
            · exact hSt1Wf
        · cases vidMapGet st.qkvViewMap inId with
          | none => exact hSt1Rev
          | some qEntry =>
            rcases qEntry with ⟨_, _, _, _, _, _⟩; dsimp only
            split
            · split <;> exact hSt1Rev
            · exact hSt1Rev
      apply hAfterSlSt1
      · cases vidMapGet st.tyMap inId with
        | none => exact hBase
        | some inTy =>
          dsimp only; split
          · split
            · refine { hBase with sliceMem := fun k v4 off endOff d s hGet => ?_ }
              rcases vidMapSet_mem_range hGet with hEq | hOld
              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact hAllSub _ (hInv.origInAll v4 (hNdIn v4 (by rw [hInL]; exact List.mem_cons_self ..)))
              · exact hBase.sliceMem k v4 off endOff d s hOld
            · exact hBase
          · exact hBase
      · cases vidMapGet st.tyMap inId with
        | none => rfl
        | some _ =>
          dsimp only
          split
          · split <;> rfl
          · rfl
    | transpose perm =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons inId rI => cases rI with | cons _ _ => exact hBase | nil =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩; dsimp only
      by_cases hP1 : (perm == #[0, 3, 2, 1]) = true
      · simp only [hP1, ↓reduceIte]
        have hAfterSt1 : ∀ (st1 : LayoutLiftState),
            LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 → st1.revNodes = stBase.revNodes →
            LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
              (match vidMapGet st.sliceC1Map inId with
               | some (v4d, off, endOff, d, s) =>
                 match outTy.shape.toList with
                 | [1, sO, 1, chunk] =>
                   if outTy.dtype == DType.fp16 && sO == s && chunk == endOff - off then
                     { st1 with trChunkMap := vidMapSet st1.trChunkMap outId (v4d, off, endOff, d, s) }
                   else st1
                 | _ => st1
               | none => st1) := by
          intro st1 hSt1Wf hSt1Rev
          cases hSl : vidMapGet st.sliceC1Map inId with
          | none => exact hSt1Wf
          | some slEntry =>
            rcases slEntry with ⟨v4d, off, endOff, d, s⟩; dsimp only; split
            · split
              · refine { hSt1Wf with trChunkMem := fun k v4 off' endOff' d' s' hGet => ?_ }
                rcases vidMapSet_mem_range hGet with hEq | hOld
                · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt1Rev]; exact hAllSub _ (hInv.sliceMem inId v4 off endOff d s hSl)
                · exact hSt1Wf.trChunkMem k v4 off' endOff' d' s' hOld
              · exact hSt1Wf
            · exact hSt1Wf
        apply hAfterSt1
        · cases vidMapGet st.tyMap inId with
          | none => exact hBase
          | some inTy =>
            dsimp only; split
            · split
              · refine { hBase with tr0321Mem := fun k v4 s d hGet => ?_ }
                rcases vidMapSet_mem_range hGet with hEq | hOld
                · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact hAllSub _ (hInv.origInAll v4 (hNdIn v4 (by rw [hInL]; exact List.mem_cons_self ..)))
                · exact hBase.tr0321Mem k v4 s d hOld
              · exact hBase
            · exact hBase
        · cases vidMapGet st.tyMap inId with
          | none => rfl
          | some _ =>
            dsimp only
            split
            · split <;> rfl
            · rfl
      · rw [ite_eq_right (fun h => absurd h hP1)]
        by_cases hP2 : (perm == #[0, 2, 1] && vidFlagGet wantsCF outId) = true
        · simp only [hP2, ↓reduceIte]
          cases vidMapGet st.tyMap inId with
          | none => exact hBase
          | some inTy =>
            dsimp only; split
            · split
              · rename_i hCond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                have hs := hCond.1.1.1.2; have hd := hCond.1.1.2
                exact liftWFInv_add_fresh_node hBase rfl rfl
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv; exact hAllSub _ (hInv.origInAll v (hNdIn v (by rw [hInL]; exact List.mem_cons_self ..))))
                  (fun dim hdim => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                  (fun _ _ _ _ hGet => (vidMapSet_mem_range hGet).elim (fun hEq => Or.inl (Prod.mk.inj hEq).1) Or.inr)
              · exact hBase
            · exact hBase
        · rw [ite_eq_right (fun h => absurd h hP2)]
          by_cases hP3 : (perm == #[0, 2, 1, 3]) = true
          · simp only [hP3, ↓reduceIte]
            cases hQv : vidMapGet st.qkvViewMap inId with
            | none => exact hBase
            | some qEntry =>
              rcases qEntry with ⟨vCF, s, f, off, h, dh⟩; dsimp only; split
              · split
                · rename_i hCond
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                  rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hs⟩, _⟩, hh⟩, hdh⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                  exact transpose_0213_wf hInv hOutL hNdDisj hNdLt hNdPos hs hh hdh (hInv.qkvViewMem inId vCF s f off h dh hQv)
                · exact hBase
              · exact hBase
          · rw [ite_eq_right (fun h => absurd h hP3)]
            by_cases hP4 : (perm == #[0, 1, 3, 2]) = true
            · simp only [hP4, ↓reduceIte]
              have hAfterTr4 : ∀ (st1 : LayoutLiftState),
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 → st1.revNodes = stBase.revNodes →
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                    (match vidMapGet st.sliceH2Map inId with
                     | some (vSrc, c, w, s, off, endOff) =>
                       match outTy.shape.toList with
                       | [1, cO, wO, chunk] =>
                         if outTy.dtype == DType.fp16 && cO == c && wO == w && chunk == endOff - off then
                           { st1 with trHWChunkMap := vidMapSet st1.trHWChunkMap outId (vSrc, c, w, s, off, endOff) }
                         else st1
                       | _ => st1
                     | none => st1) := by
                intro st1 hSt1Wf hSt1Rev
                cases hSl : vidMapGet st.sliceH2Map inId with
                | none => exact hSt1Wf
                | some slEntry =>
                  rcases slEntry with ⟨vSrc, c, w, s, off, endOff⟩; dsimp only; split
                  · split
                    · refine { hSt1Wf with trHWChunkMem := fun k vSrc' c' w' s' off' endOff' hGet => ?_ }
                      rcases vidMapSet_mem_range hGet with hEq | hOld
                      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt1Rev]; exact hAllSub _ (hInv.sliceH2Mem inId vSrc' c w s off endOff hSl)
                      · exact hSt1Wf.trHWChunkMem k vSrc' c' w' s' off' endOff' hOld
                    · exact hSt1Wf
                  · exact hSt1Wf
              apply hAfterTr4
              · cases vidMapGet st.tyMap inId with
                | none => exact hBase
                | some inTy =>
                  dsimp only; split
                  · split
                    · refine { hBase with tr0132Mem := fun k vSrc c w s hGet => ?_ }
                      rcases vidMapSet_mem_range hGet with hEq | hOld
                      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact hAllSub _ (hInv.origInAll vSrc (hNdIn vSrc (by rw [hInL]; exact List.mem_cons_self ..)))
                      · exact hBase.tr0132Mem k vSrc c w s hOld
                    · exact hBase
                  · exact hBase
              · cases vidMapGet st.tyMap inId with
                | none => rfl
                | some _ =>
                  dsimp only
                  split
                  · split <;> rfl
                  · rfl
            · rw [ite_eq_right (fun h => absurd h hP4)]; exact hBase
    | concat axis =>
      cases axis with | zero => exact hBase | succ a1 => cases a1 with | zero => exact hBase | succ a2 => cases a2 with | zero => exact hBase | succ a3 => cases a3 with | succ _ => exact hBase | zero =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons firstId restIds =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [Nat.zero_add, Nat.reduceAdd]
      split
      · rename_i v4d endOff0 d s hTc
        split
        · split
          · refine { hBase with tr0321Mem := fun k v4 s' d' hGet => ?_ }
            rcases vidMapSet_mem_range hGet with hEq | hOld
            · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact hAllSub _ (hInv.trChunkMem firstId v4 0 endOff0 d s hTc)
            · exact hBase.tr0321Mem k v4 s' d' hOld
          · exact hBase
        · exact hBase
      · split
        · rename_i vSrc c w s endOff0 hHw
          split
          · split
            · exact concat_id_wf hInv hOutL hNdDisj hNdLt hNdPos (hInv.trHWChunkMem firstId vSrc c w s 0 endOff0 hHw)
            · exact hBase
          · exact hBase
        · exact hBase
    | reshape targetSh =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons inId rI => cases rI with | cons _ _ => exact hBase | nil =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩; dsimp only
      have hAfterRshSt1 : ∀ (st1 : LayoutLiftState),
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 → st1.revNodes = stBase.revNodes →
          LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
            (match targetSh.toList, outTy.shape.toList with
             | [1, s, a, b], [1, sO, aO, bO] =>
               if outTy.dtype == DType.fp16 && s > 0 && a > 0 && b > 0 && sO == s && aO == a && bO == b then
                 match vidMapGet st.cfTwin inId with
                 | some (vCF, s', f) =>
                   if s' == s && f == a * b then
                     { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, 0, a, b) }
                   else st1
                 | none =>
                   match vidMapGet st.qkvViewMap inId with
                   | some (vCF, s', f, off, a', b') =>
                     if s' == s && a' * b' == a * b then
                       { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off, a, b) }
                     else st1
                   | none => st1
               else st1
             | _, _ => st1) := by
        intro st1 hSt1Wf hSt1Rev; split
        · split
          · cases hCf : vidMapGet st.cfTwin inId with
            | some cEntry =>
              rcases cEntry with ⟨vCF, s', f⟩; dsimp only; split
              · refine { hSt1Wf with qkvViewMem := fun k vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                rcases vidMapSet_mem_range hGet with hEq | hOld
                · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt1Rev]; exact hAllSub _ (hInv.cfMem inId vCF' s' f hCf)
                · exact hSt1Wf.qkvViewMem k vCF' s'' f'' off'' a'' b'' hOld
              · exact hSt1Wf
            | none =>
              dsimp only
              cases hQv : vidMapGet st.qkvViewMap inId with
              | none => exact hSt1Wf
              | some qEntry =>
                rcases qEntry with ⟨vCF, s', f, off, a', b'⟩; dsimp only; split
                · refine { hSt1Wf with qkvViewMem := fun k vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                  rcases vidMapSet_mem_range hGet with hEq | hOld
                  · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rw [hSt1Rev]; exact hAllSub _ (hInv.qkvViewMem inId vCF' s' f off a' b' hQv)
                  · exact hSt1Wf.qkvViewMem k vCF' s'' f'' off'' a'' b'' hOld
                · exact hSt1Wf
          · exact hSt1Wf
        · exact hSt1Wf
      apply hAfterRshSt1
      · cases hTr : vidMapGet st.tr0321Map inId with
        | none => exact hBase
        | some entry =>
          rcases entry with ⟨v4, s, d⟩; dsimp only; split
          · refine { hBase with cfMem := fun k vCF s' d' hGet => ?_ }
            rcases vidMapSet_mem_range hGet with hEq | hOld
            · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact hAllSub _ (hInv.tr0321Mem inId vCF s d hTr)
            · exact hBase.cfMem k vCF s' d' hOld
          · exact hBase
      · cases vidMapGet st.tr0321Map inId with | none => rfl | some entry => rcases entry with ⟨_, _, _⟩; dsimp only; split <;> rfl
    | elemUnary _ | lut _ =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons inId rI => cases rI with | cons _ _ => exact hBase | nil =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩; dsimp only
      exact unary_cf_branch_wf hInv hBase hAllSub _
    | elemBinary bop =>
      cases hInL : nd.inputs.toList with | nil => exact hBase | cons aId rI => cases rI with | nil => exact hBase | cons bId rI2 => cases rI2 with | cons _ _ => exact hBase | nil =>
      cases hOutL : nd.outputs.toList with | nil => exact hBase | cons o0 rO => cases rO with | cons _ _ => exact hBase | nil =>
      rcases o0 with ⟨outId, outTy⟩; dsimp only; split
      · split
        · rename_i s d _
          by_cases hPosSD : (s > 0 && d > 0) = true
          · simp only [hPosSD, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPosSD
            rcases hPosSD with ⟨hs, hd⟩
            cases hCfA : vidMapGet st.cfTwin aId with
            | some eA =>
              rcases eA with ⟨aCF, sA, dA⟩
              cases hCfB : vidMapGet st.cfTwin bId with
              | some eB =>
                rcases eB with ⟨bCF, sB, dB⟩; dsimp only; split
                · exact liftWFInv_add_fresh_node hBase rfl rfl
                    (fun v hv => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      exact hv.elim (fun h => h ▸ hAllSub _ (hInv.cfMem aId aCF sA dA hCfA))
                        (fun h => h ▸ hAllSub _ (hInv.cfMem bId bCF sB dB hCfB)))
                    (fun dim hdim => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                    (fun _ _ _ _ hGet => (vidMapSet_mem_range hGet).elim (fun hEq => Or.inl (Prod.mk.inj hEq).1) Or.inr)
                · exact hBase
              | none =>
                dsimp only; split
                · exact binary_const_cf_wf (cName := s!"{nd.name}_cfb") (inArr := #[aCF, stBase.nextVid]) hInv hBase hAllSub hs hd hCfA
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv.symm)
                · exact hBase
            | none =>
              cases hCfB : vidMapGet st.cfTwin bId with
              | none => exact hBase
              | some eB =>
                rcases eB with ⟨bCF, sB, dB⟩; dsimp only; split
                · exact binary_const_cf_wf (cName := s!"{nd.name}_cfa") (inArr := #[stBase.nextVid, bCF]) hInv hBase hAllSub hs hd hCfB
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv)
                · exact hBase
          · rw [ite_eq_right (fun h => absurd h hPosSD)]; exact hBase
        · exact hBase
      · exact hBase
    | _ => exact hBase

theorem layoutLiftNodes_wf (wantsCF : Array Bool) {inIds : List Nat} {maxId : Nat} :
    ∀ (nodes : List (IRNode CoreOp)) (origAvail : List Nat) (st : LayoutLiftState),
      LiftWFInv inIds maxId origAvail st →
      (origAvail ++ nodes.flatMap IRNode.outputIds).Nodup →
      (∀ v : Nat, v ∈ nodes.flatMap IRNode.outputIds → v < maxId) →
      (∀ i (hi : i < nodes.length), ∀ v : Nat, v ∈ nodes[i].inputs.toList →
        v ∈ origAvail ++ (nodes.take i).flatMap IRNode.outputIds) →
      (∀ nd ∈ nodes, ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) →
      LiftWFInv inIds maxId (origAvail ++ nodes.flatMap IRNode.outputIds) (layoutLiftNodes wantsCF st nodes) := by
  intro nodes
  induction nodes with
  | nil =>
    intro origAvail st hInv _ _ _ _
    simp only [layoutLiftNodes, List.flatMap_nil, List.append_nil]
    exact hInv
  | cons nd rest ih =>
    intro origAvail st hInv hNodup hLt hDef hPos
    rw [List.flatMap_cons, ← List.append_assoc] at hNodup
    have hNdSplit := List.nodup_append.mp hNodup
    have hPreSplit := List.nodup_append.mp hNdSplit.1
    have hNdNodup : nd.outputIds.Nodup := hPreSplit.2.1
    have hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail :=
      fun v hv hO => hPreSplit.2.2 v hO v hv rfl
    have hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId :=
      fun v hv => hLt v (List.mem_append_left _ hv)
    have hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail := fun v hv => by
      have h0 := hDef 0 (Nat.zero_lt_succ _) v hv
      simp only [List.take_zero, List.flatMap_nil, List.append_nil] at h0
      exact h0
    have hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0 :=
      hPos nd (List.mem_cons_self ..)
    have hInv1 := layoutLiftStep_wf wantsCF hInv hNdNodup hNdDisj hNdLt hNdIn hNdPos
    have hRec := ih (origAvail ++ nd.outputIds) (layoutLiftStep wantsCF st nd) hInv1 hNodup
      (fun v hv => hLt v (List.mem_append_right _ hv))
      (fun i hi v hv => by
        have h1 := hDef (i + 1) (Nat.succ_lt_succ hi) v hv
        simp only [List.take_succ_cons, List.flatMap_cons] at h1
        rw [List.append_assoc]; exact h1)
      (fun nd' hnd' => hPos nd' (List.mem_cons_of_mem _ hnd'))
    simp only [layoutLiftNodes, List.flatMap_cons, ← List.append_assoc]
    exact hRec

theorem wellFormed_layoutLiftRawWith (g : SSAGraph CoreOp) (wantsCF : Array Bool)
    (hwf : WellFormed g) : WellFormed (layoutLiftRawWith g wantsCF) := by
  let maxId := maxVidInGraph g
  have hInNodup : g.inputIds.Nodup := (List.nodup_append.mp hwf.uniqueIds).1
  have hAllLtMax : ∀ v : Nat, v ∈ g.allDefinedIds → v < maxId :=
    fun _ hv => maxVidInGraph_gt_of_mem_allDefinedIds g hv
  have hInit : LiftWFInv g.inputIds maxId g.inputIds {
      nextVid := maxId
      tyMap := initInputTypes maxId g.inputs.toList
      staticMap := Array.replicate maxId none
      cfTwin := Array.replicate maxId none
      tr0321Map := Array.replicate maxId none
      sliceC1Map := Array.replicate maxId none
      trChunkMap := Array.replicate maxId none
      qkvViewMap := Array.replicate maxId none
      tr0132Map := Array.replicate maxId none
      sliceH2Map := Array.replicate maxId none
      trHWChunkMap := Array.replicate maxId none
      revNodes := []
    } := {
      nextGe := Nat.le_refl _
      valid := nodesValid_nil _
      allLt := fun v hv => hAllLtMax v (List.mem_append_left _ (by simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at hv; exact hv))
      ltMaxInOrig := fun v hv _ => by simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at hv; exact hv
      origInAll := fun v hv => by simp only [List.reverse_nil, List.flatMap_nil, List.append_nil]; exact hv
      cfMem := fun k _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      tr0321Mem := fun k _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      sliceMem := fun k _ _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      trChunkMem := fun k _ _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      qkvViewMem := fun k _ _ _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      tr0132Mem := fun k _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      sliceH2Mem := fun k _ _ _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
      trHWChunkMem := fun k _ _ _ _ _ _ h => by rw [vidMapGet_replicate_none] at h; cases h
    }
  have hFinal := layoutLiftNodes_wf wantsCF g.nodes.toList g.inputIds _ hInit
    hwf.uniqueIds
    (fun v hv => hAllLtMax v (List.mem_append_right _ hv))
    (fun i hi v hv => hwf.defBeforeUse i (Array.length_toList ▸ hi) v hv)
    (fun nd hnd o ho d hd => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
      have hi' : i < g.nodes.size := Array.length_toList ▸ hi
      exact hwf.nodeOutputsPositive i hi' o (by rw [← Array.getElem_toList]; exact ho) d hd)
  obtain ⟨hOutNodup, hOutDisj, hDef, hPos⟩ := hFinal.valid
  dsimp only [layoutLiftRawWith]
  refine {
    inputsDense := hwf.inputsDense
    inputsPositive := hwf.inputsPositive
    uniqueIds := ?_
    defBeforeUse := fun i hi v hv => ?_
    nodeOutputsPositive := fun i hi o ho d hd => ?_
    outputsValid := fun v hv => ?_
  }
  · dsimp only [SSAGraph.allDefinedIds]
    rw [List.nodup_append]
    exact ⟨hInNodup, hOutNodup, fun a ha b hb hab => hOutDisj b hb (hab ▸ ha)⟩
  · dsimp only [SSAGraph.allDefinedIdsBefore]
    simp only [List.size_toArray] at hi
    dsimp only [SSAGraph.inputIds, maxId] at hDef ⊢
    exact hDef i hi v (by rw [List.getElem_toArray] at hv; exact hv)
  · simp only [List.size_toArray] at hi
    have hMem : (layoutLiftNodes wantsCF _ g.nodes.toList).revNodes.reverse[i] ∈
        (layoutLiftNodes wantsCF _ g.nodes.toList).revNodes.reverse := List.getElem_mem hi
    exact hPos _ hMem o (by rw [List.getElem_toArray] at ho; exact ho) d hd
  · dsimp only [SSAGraph.allDefinedIds]
    exact hFinal.origInAll v (hwf.outputsValid v hv)

end Vane.Proofs
