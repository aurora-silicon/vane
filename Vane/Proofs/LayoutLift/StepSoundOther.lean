module

public import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.CoreIR
import Vane.Proofs.LayoutLift.StepSoundRest
import Vane.Proofs.LayoutLift.StepSoundViews

public section

/-!
# Step Soundness — Other Ops (`Vane.Proofs.LayoutLift.StepSoundOther`)

Dispatches the non-matmul `layoutLiftStep` soundness proof by op: handled ops
delegate to their per-op helpers; remaining ops keep the node unchanged.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

theorem layoutLiftStep_sound_none_other {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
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
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    cases hOp : nd.op with
    | slice beg en step => exact layoutLiftStep_sound_none_slice hsem wantsCF hMatch beg en step hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | transpose perm => exact layoutLiftStep_sound_none_transpose hsem wantsCF hMatch perm hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | concat axis => exact layoutLiftStep_sound_none_concat hsem wantsCF hMatch axis hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | reshape targetSh => exact layoutLiftStep_sound_none_reshape hsem wantsCF hMatch targetSh hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | elemUnary uop => exact layoutLiftStep_sound_none_elemUnary hsem wantsCF hMatch uop hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | lut act => exact layoutLiftStep_sound_none_lut hsem wantsCF hMatch act hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | elemBinary bop => exact layoutLiftStep_sound_none_elemBinary hsem wantsCF hMatch bop hOp hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    | _ =>
      dsimp only
      unfold layoutLiftStep
      rw [hOp]
      cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
      | some tup => rw [hMatch] at hNone; simp at hNone
      | none =>
        obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
        have hKeepOnly : ∀ (stFinal : LayoutLiftState),
            stFinal.revNodes = nd :: st.revNodes →
            LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
            ∃ newNds envLift',
              stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
              evalNodes sem envLift newNds = some envLift' ∧
              LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
          fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
        have hBaseDone := hKeepOnly _ rfl hBase
        generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
        generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
        let stBase : LayoutLiftState := {
          st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
        }
        have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
        have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
          intro v hv
          obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
          exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
            validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
              (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
        have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
          fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
        exact hBaseDone

end Vane.Proofs
