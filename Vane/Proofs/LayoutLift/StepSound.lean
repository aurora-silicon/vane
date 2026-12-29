module

public import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.LayoutLift.StepSoundMatmul
import Vane.Proofs.LayoutLift.StepSoundOther
import Vane.Proofs.LayoutLift.StepSoundRest
import Vane.Proofs.LayoutLift.StepSoundViews

public section

/-!
# Step Soundness (`Vane.Proofs.LayoutLift.StepSound`)

`layoutLiftStep_sound` dispatch and `layoutLiftNodes_sound`.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

theorem layoutLiftStep_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup =>
    rcases tup with ⟨aId, outId, s, d, f, bBytes⟩
    exact layoutLiftStep_sound_matmul hsem wantsCF aId outId s d f bBytes hMatch hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
  | none =>
    cases hOp : nd.op with
    | slice beg en step => exact layoutLiftStep_sound_none_slice hsem wantsCF hMatch beg en step hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | transpose perm => exact layoutLiftStep_sound_none_transpose hsem wantsCF hMatch perm hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | concat axis => exact layoutLiftStep_sound_none_concat hsem wantsCF hMatch axis hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | reshape targetSh => exact layoutLiftStep_sound_none_reshape hsem wantsCF hMatch targetSh hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | elemUnary uop => exact layoutLiftStep_sound_none_elemUnary hsem wantsCF hMatch uop hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | lut act => exact layoutLiftStep_sound_none_lut hsem wantsCF hMatch act hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | elemBinary bop => exact layoutLiftStep_sound_none_elemBinary hsem wantsCF hMatch bop hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | _ => exact layoutLiftStep_sound_none_other hsem wantsCF hMatch hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig

theorem layoutLiftNodes_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) (maxId : Nat) :
    ∀ (nds : List (IRNode CoreOp)) (origAvail : List Nat)
      (envOrig envOrigFinal envLift : Env CoreQuantScalar) (st : LayoutLiftState),
      LiftSemInv maxId origAvail envOrig envLift st →
      (origAvail ++ nds.flatMap IRNode.outputIds).Nodup →
      (∀ v : Nat, v ∈ nds.flatMap IRNode.outputIds → v < maxId) →
      (∀ i (hi : i < nds.length), ∀ v : Nat, v ∈ nds[i].inputs.toList →
        v ∈ origAvail ++ (nds.take i).flatMap IRNode.outputIds) →
      evalNodes sem envOrig nds = some envOrigFinal →
      let stFinal := layoutLiftNodes wantsCF st nds
      ∃ newNds envLiftFinal,
        stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
        evalNodes sem envLift newNds = some envLiftFinal ∧
        LiftSemInv maxId (origAvail ++ nds.flatMap IRNode.outputIds) envOrigFinal envLiftFinal stFinal := by
  intro nds
  induction nds with
  | nil =>
    intro origAvail envOrig envOrigFinal envLift st hInv _ _ _ hEv
    simp only [evalNodes, Option.some.injEq] at hEv
    rcases hEv with rfl
    exact ⟨[], envLift, by simp [layoutLiftNodes], rfl, by simpa [layoutLiftNodes] using hInv⟩
  | cons nd rest ih =>
    intro origAvail envOrig envOrigFinal envLift st hInv hNodup hLt hDef hEv
    unfold evalNodes at hEv
    cases hEvNd : evalNode sem envOrig nd with
    | none => rw [hEvNd] at hEv; cases hEv
    | some envOrig1 =>
      rw [hEvNd] at hEv
      have hNodup' : ((origAvail ++ nd.outputIds) ++ rest.flatMap IRNode.outputIds).Nodup := by
        simpa [List.flatMap_cons, List.append_assoc] using hNodup
      have hNdNodup : nd.outputIds.Nodup :=
        ((List.nodup_append.mp (List.nodup_append.mp hNodup').1).2.1)
      have hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail := fun v hv hAv =>
        (List.nodup_append.mp (List.nodup_append.mp hNodup').1).2.2 v hAv v hv rfl
      have hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId := fun v hv =>
        hLt v (List.mem_append_left _ hv)
      have hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail := fun v hv => by
        have h0 := hDef 0 (Nat.zero_lt_succ _) v hv
        simpa using h0
      obtain ⟨new1, envLift1, hRev1, hEv1, hInv1⟩ :=
        layoutLiftStep_sound hsem wantsCF hInv hNdNodup hNdDisj hNdLt hNdIn hEvNd
      have hLtRest : ∀ v : Nat, v ∈ rest.flatMap IRNode.outputIds → v < maxId := fun v hv =>
        hLt v (List.mem_append_right _ hv)
      have hDefRest : ∀ i (hi : i < rest.length), ∀ v : Nat, v ∈ rest[i].inputs.toList →
          v ∈ (origAvail ++ nd.outputIds) ++ (rest.take i).flatMap IRNode.outputIds := by
        intro i hi v hv
        have h := hDef (i + 1) (Nat.succ_lt_succ hi) v hv
        simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using h
      obtain ⟨new2, envLiftFinal, hRev2, hEv2, hInvFinal⟩ :=
        ih (origAvail ++ nd.outputIds) envOrig1 envOrigFinal envLift1
          (layoutLiftStep wantsCF st nd) hInv1 hNodup' hLtRest hDefRest hEv
      refine ⟨new1 ++ new2, envLiftFinal, ?_, ?_, ?_⟩
      · rw [layoutLiftNodes, hRev2, hRev1, List.append_assoc]
      · rw [evalNodes_append, hEv1]; exact hEv2
      · simpa [layoutLiftNodes, List.flatMap_cons, List.append_assoc] using hInvFinal

end Vane.Proofs
