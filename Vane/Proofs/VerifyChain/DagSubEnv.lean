module

import all Vane.Backend.Partition
public import Vane.Backend.Partition
public import Vane.Spec.DagAneDesc

public section

/-!
# DAG Sub-Environment and Input Extraction Lemmas (`Vane.Proofs.VerifyChain.DagSubEnv`)
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Spec
open Vane.Spec.Machine

/-- Sub-environment inclusion for pure DAG value environments. -/
@[expose]
def SubValEnv (vEnv1 vEnv2 : DagEnv) : Prop :=
  ∀ v dv, lookupDagVal vEnv1 v = some dv → lookupDagVal vEnv2 v = some dv

private theorem lookupDagConcatInputs_subenv {vEnv1 vEnv2 : DagEnv} {hOut wOut : Nat}
    (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      lookupDagConcatInputs vEnv1 hOut wOut inIds inDims = some ts →
      lookupDagConcatInputs vEnv2 hOut wOut inIds inDims = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, d :: ds, ts, h => by
    unfold lookupDagConcatInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagConcatInputs vEnv1 hOut wOut vs ds with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagConcatInputs_subenv hSub hr]; exact h

private theorem lookupDagHwConcatInputs_subenv {vEnv1 vEnv2 : DagEnv}
    {axis : Nat} {outDims : TensorDims} (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      lookupDagHwConcatInputs vEnv1 axis outDims inIds inDims = some ts →
      lookupDagHwConcatInputs vEnv2 axis outDims inIds inDims = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, d :: ds, ts, h => by
    unfold lookupDagHwConcatInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagHwConcatInputs vEnv1 axis outDims vs ds with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagHwConcatInputs_subenv hSub hr]; exact h

private theorem lookupDagMatmulJoinInputs_subenv {vEnv1 vEnv2 : DagEnv} {heads n : Nat}
    (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {sliceMs : List Nat}
      {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      lookupDagMatmulJoinInputs vEnv1 heads n inIds sliceMs = some ts →
      lookupDagMatmulJoinInputs vEnv2 heads n inIds sliceMs = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, mi :: ms, ts, h => by
    unfold lookupDagMatmulJoinInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagMatmulJoinInputs vEnv1 heads n vs ms with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagMatmulJoinInputs_subenv hSub hr]; exact h

private theorem evalDagNode_subenv {vEnv1 vEnv2 vEnv1' : DagEnv} {nd : DagAneNode}
    (hSub : SubValEnv vEnv1 vEnv2)
    (hEv : evalDagNode vEnv1 nd = some vEnv1') :
    ∃ val : DagVal,
      vEnv1' = (nd.outId, val) :: vEnv1 ∧
      evalDagNode vEnv2 nd = some ((nd.outId, val) :: vEnv2) := by
  cases nd with
  | unary inId outId dims op =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | binary xId zId outId xDims zDims outDims op rev =>
    simp only [evalDagNode] at hEv ⊢
    cases hx : lookupDagVal vEnv1 xId with
    | none => rw [hx] at hEv; cases hEv
    | some dvx =>
      cases hz : lookupDagVal vEnv1 zId with
      | none => rw [hx, hz] at hEv; cases hEv
      | some dvz =>
        rw [hx, hz] at hEv; rw [hSub xId dvx hx, hSub zId dvz hz]; dsimp only at hEv ⊢
        split at hEv
        · rename_i h1
          split at hEv
          · rename_i h2; cases hEv
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            exact ⟨_, rfl, rfl⟩
          · cases hEv
        · cases hEv
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
      | none => rw [hv, heff] at hEv; cases hEv
      | some effB =>
        rw [hv, heff] at hEv; dsimp only at hEv
        split at hEv
        · rename_i hd; cases hEv
          refine ⟨_, rfl, ?_⟩
          rw [hSub inId dv hv]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          rfl
        · cases hEv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; rw [dite_eq_left_of_eq_true (eq_true hd)]
        cases hq : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act (hd ▸ dv.2) with
        | none => rw [hq] at hEv; cases hEv
        | some outT => rw [hq] at hEv; cases hEv; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | cSlice inId outId inDims outDims cStart =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | cConcat inIds outId inDims outDims =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagConcatInputs vEnv1 outDims.h outDims.w inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts => rw [hl] at hEv; cases hEv; rw [lookupDagConcatInputs_subenv hSub hl]; exact ⟨_, rfl, rfl⟩
  | peReduce inId outId inDims outDims rc rh kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | neChannelReduce inId outId inDims outDims kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | reshape inId outId inDims outDims applyNorm =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | transpose inId outId inDims outDims perm =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | matmulTr inId outId heads rows cols =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    simp only [evalDagNode] at hEv ⊢
    cases ha : lookupDagVal vEnv1 aId with
    | none => rw [ha] at hEv; cases hEv
    | some dva =>
      cases hb : lookupDagVal vEnv1 bId with
      | none => rw [ha, hb] at hEv; cases hEv
      | some dvb =>
        rw [ha, hb] at hEv; rw [hSub aId dva ha, hSub bId dvb hb]; dsimp only at hEv ⊢
        split at hEv
        · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
        · cases hEv
  | matmulJoin inIds outId heads totalM n sliceMs =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagMatmulJoinInputs vEnv1 heads n inIds sliceMs with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; rw [lookupDagMatmulJoinInputs_subenv hSub hl]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | constAnchor inId outId inDims =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | hwConcat inIds outId inDims outDims axis =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagHwConcatInputs vEnv1 axis outDims inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts => rw [hl] at hEv; cases hEv; rw [lookupDagHwConcatInputs_subenv hSub hl]; exact ⟨_, rfl, rfl⟩

theorem evalDagNodes_subenv {vEnv1 vEnv2 vEnv1' : DagEnv} {dNodes : List DagAneNode}
    (hSub : SubValEnv vEnv1 vEnv2)
    (hEv : evalDagNodes vEnv1 dNodes = some vEnv1') :
    ∃ vEnv2', evalDagNodes vEnv2 dNodes = some vEnv2' ∧ SubValEnv vEnv1' vEnv2' := by
  induction dNodes generalizing vEnv1 vEnv2 with
  | nil => cases hEv; exact ⟨vEnv2, rfl, hSub⟩
  | cons nd rest ih =>
    unfold evalDagNodes at hEv ⊢
    cases hStep : evalDagNode vEnv1 nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid1 =>
      rw [hStep] at hEv
      obtain ⟨val, rfl, hStep2⟩ := evalDagNode_subenv hSub hStep
      rw [hStep2]
      have hSub' : SubValEnv ((nd.outId, val) :: vEnv1) ((nd.outId, val) :: vEnv2) := by
        intro v dv hl
        unfold lookupDagVal at hl ⊢
        by_cases hEq : nd.outId == v
        · simp only [hEq, ↓reduceIte] at hl ⊢; exact hl
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact hSub v dv hl
      exact ih hSub' hEv

theorem dagNodesValid_append_split
    {sEnv0 sEnvFinal : List (ValueId × TensorDims)} {l1 l2 : List DagAneNode}
    (h : DagNodesValid sEnv0 (l1 ++ l2) sEnvFinal) :
    ∃ sEnvMid, DagNodesValid sEnv0 l1 sEnvMid ∧ DagNodesValid sEnvMid l2 sEnvFinal := by
  induction l1 generalizing sEnv0 with
  | nil => exact ⟨sEnv0, rfl, h⟩
  | cons nd rest ih =>
    rcases h with ⟨hNd, hRest⟩
    obtain ⟨sEnvMid, h1, h2⟩ := ih hRest
    exact ⟨sEnvMid, ⟨hNd, h1⟩, h2⟩

theorem dagNodesValid_preserves_shape
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    {v : ValueId} {d : TensorDims} (hl : lookupShape sEnv0 v = some d) :
    lookupShape sEnvOut v = some d := by
  induction nodes generalizing sEnv0 with
  | nil => subst hV; exact hl
  | cons nd rest ih =>
    rcases hV with ⟨hNd, hRest⟩
    have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hNd.fresh] at hl; cases hl
    refine ih hRest ?_
    unfold lookupShape
    simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl]

theorem dagNodesValid_lookup_at
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    {k : Nat} (hk : k < nodes.length) :
    lookupShape sEnvOut nodes[k].outId = some nodes[k].outDims := by
  induction nodes generalizing sEnv0 k with
  | nil => cases hk
  | cons nd rest ih =>
    rcases hV with ⟨_, hRest⟩
    cases k with
    | zero =>
      exact dagNodesValid_preserves_shape hRest (by simp [lookupShape])
    | succ k' =>
      exact ih hRest (Nat.lt_of_succ_lt_succ hk)

theorem evalDagNodes_preserves_lookup_vc
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {vEnv0 vEnvOut : DagEnv} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    (hEv : evalDagNodes vEnv0 nodes = some vEnvOut)
    {v : ValueId} {d : TensorDims} (hl : lookupShape sEnv0 v = some d) :
    lookupDagVal vEnvOut v = lookupDagVal vEnv0 v := by
  induction nodes generalizing sEnv0 vEnv0 with
  | nil => cases hEv; rfl
  | cons nd rest ih =>
    rcases hV with ⟨hNd, hRest⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv0 nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv; dsimp only at hEv
      obtain ⟨val, hMidEq⟩ := evalDagNode_eq_cons hStep
      subst hMidEq
      have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hNd.fresh] at hl; cases hl
      have hl' : lookupShape ((nd.outId, nd.outDims) :: sEnv0) v = some d := by
        unfold lookupShape
        simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl]
      rw [ih hRest hEv hl']
      rw [lookupDagVal]
      simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]

private theorem lookupStaticConstWords_isSome_iff_any
    (sc : List (ValueId × Array UInt16)) (v : ValueId) :
    (lookupStaticConstWords sc v).isSome = sc.any (fun p => p.1 == v) := by
  induction sc with
  | nil => rfl
  | cons hd tl ih =>
    unfold lookupStaticConstWords
    simp only [List.any_cons]
    cases hEq : (hd.1 == v) with
    | true => simp
    | false => simp [ih]

theorem extractDagInputsWithStatic_runtime_getElem
    {sc : List (ValueId × Array UInt16)}
    {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput}
    (h : extractDagInputsWithStatic sc raw = some inps) :
    let rtInps := inps.filter (!·.isStatic)
    let rtRaw := raw.filter (fun e => !sc.any (fun p => p.1 == e.1))
    ∃ hLen : rtInps.length = rtRaw.length,
      ∀ (j : Nat) (hj : j < rtRaw.length),
        (rtInps[j]'(hLen.symm ▸ hj)).id = rtRaw[j].1 ∧
        parseDims4D? rtRaw[j].2.2.shape = some (rtInps[j]'(hLen.symm ▸ hj)).dims := by
  induction raw generalizing inps with
  | nil =>
    cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons hd tl ih =>
    rcases hd with ⟨id, nm, ty⟩
    unfold extractDagInputsWithStatic at h
    split at h
    · cases h
    · cases hp : parseDims4D? ty.shape with
      | none => rw [hp] at h; cases h
      | some d =>
        cases hr : extractDagInputsWithStatic sc tl with
        | none => rw [hp, hr] at h; cases h
        | some rest =>
          rw [hp, hr] at h; dsimp only at h
          split at h
          · cases h
          · obtain ⟨hLen, hAll⟩ := ih hr
            cases hLu : lookupStaticConstWords sc id with
            | none =>
              rw [hLu] at h; cases h
              have hAnyF : sc.any (fun p => p.1 == id) = false := by
                rw [← lookupStaticConstWords_isSome_iff_any, hLu]; rfl
              dsimp only
              have hHdNotSt : (!({ id := id, dims := d, staticData? := none } : DagAneInput).isStatic) = true := rfl
              rw [List.filter_cons, List.filter_cons, hHdNotSt, hAnyF]
              simp only [Bool.not_false, ↓reduceIte]
              refine ⟨by simp [hLen], fun j hj => ?_⟩
              cases j with
              | zero => exact ⟨rfl, hp⟩
              | succ j' => exact hAll j' (Nat.lt_of_succ_lt_succ hj)
            | some ws =>
              rw [hLu] at h; dsimp only at h
              split at h
              · cases h
                have hAnyT : sc.any (fun p => p.1 == id) = true := by
                  rw [← lookupStaticConstWords_isSome_iff_any, hLu]; rfl
                dsimp only
                simp only [List.filter_cons, DagAneInput.isStatic, Bool.not_true, hAnyT,
                  Bool.false_eq_true, ↓reduceIte]
                exact ⟨hLen, hAll⟩
              · cases h

theorem runtimeGraphInputs_toList_eq (prog : AneProgram) :
    (runtimeGraphInputs prog).toList =
      prog.graph.inputs.toList.filter (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1)) := by
  unfold runtimeGraphInputs
  rw [Array.toList_filter]
  congr 1; funext e
  unfold isStaticInputVid
  rw [← Array.any_toList]

theorem tensorDims_beq_eq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a with | mk c1 h1 w1 =>
  cases b with | mk c2 h2 w2 =>
  by_cases hc : c1 = c2 <;> by_cases hh : h1 = h2 <;> by_cases hw : w1 = w2 <;>
    simp_all [BEq.beq, instBEqTensorDims.beq]

theorem opt_ite_some {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then a else none) = some x) : c = true ∧ a = some x := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

theorem opt_ite_none {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then none else a) = some x) : c = false ∧ a = some x := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

end Vane.Proofs
