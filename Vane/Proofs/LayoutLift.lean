module

public import Vane.IR.Passes.LayoutLift
public import Vane.IR.Rewrite
public import Vane.Proofs.LayoutLift.Scalar
public import Vane.Proofs.LayoutLift.Sem
import Vane.Proofs.LayoutLift.Helpers
import Vane.Proofs.LayoutLift.Rels
import Vane.Proofs.LayoutLift.Views
import Vane.Proofs.LayoutLift.Compute
import Vane.Proofs.LayoutLift.Emitter
import Vane.Proofs.LayoutLift.WellFormed
import Vane.Proofs.LayoutLift.StepWF
import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.LayoutLift.StepSoundMatmul
import Vane.Proofs.LayoutLift.StepSoundViews
import Vane.Proofs.LayoutLift.StepSoundRest
import Vane.Proofs.LayoutLift.StepSoundOther
import Vane.Proofs.LayoutLift.StepSound
import Vane.Proofs.CoreIR

public section

/-!
# Formal 0-ULP Soundness of Selective Channels-First Layout Lifting (`Vane.Proofs.LayoutLift`)

Proves:
1. Unconditional scalar identity `nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc` and
   exact `1×1` Conv ↔ `MatMul` cell equality `evalNeConvPixel_1x1_eq_evalNeMatmulCell`;
2. `WellFormed` preservation (`wellFormed_layoutLiftCore`) and input preservation
   (`layoutLiftCore_inputs`);
3. Exact 0-ULP forward semantic refinement (`layoutLiftCore_sound`) for any `OpSemantics`
   satisfying `LayoutLiftSem` (covering both `coreFp16QuantSem` and `onnxCoreQuantSem`).

The supporting lemmas live in the `Vane.Proofs.LayoutLift.*` submodules.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

/-- `layoutLiftCore` preserves graph well-formedness (`WellFormed`). -/
theorem wellFormed_layoutLiftCore : PreservesWF layoutLiftCore := fun g hwf =>
  wellFormed_dce _ (wellFormed_layoutLiftRawWith g _ hwf)

/-- `layoutLiftCore` preserves the graph's input signature verbatim. -/
theorem layoutLiftCore_inputs (g : SSAGraph CoreOp) : (layoutLiftCore g).inputs = g.inputs := rfl

/-- Raw `layoutLiftRawWith` forward semantic refinement (`SemRefines`) for any semantics
    satisfying `LayoutLiftSem`. -/
theorem layoutLiftRawWith_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (g : SSAGraph CoreOp) (wantsCF : Array Bool) (hwf : WellFormed g) :
    SemRefines sem g (layoutLiftRawWith g wantsCF) := by
  refine semRefines_of_same_inputs rfl fun env finalOrig hInMatch hEvOrig => ?_
  let maxId := maxVidInGraph g
  let initSt : LayoutLiftState := {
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
  }
  have hInNodup : g.inputIds.Nodup := (List.nodup_append.mp hwf.uniqueIds).1
  have hInitInv : LiftSemInv maxId g.inputIds env env initSt := {
    nextGe := Nat.le_refl _
    origLt := fun v hv => maxVidInGraph_gt_of_mem_allDefinedIds g (List.mem_append_left _ hv)
    agreeOrig := fun _ _ => rfl
    tySound := initInputTypes_sound g.inputs.toList hInMatch hInNodup
    staticSound := fun _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    cfSound := fun _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    tr0321Sound := fun _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    sliceSound := fun _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    trChunkSound := fun _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    qkvViewSound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    tr0132Sound := fun _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    sliceH2Sound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    trHWChunkSound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
  }
  have hLtNodes : ∀ v : Nat, v ∈ g.nodes.toList.flatMap IRNode.outputIds → v < maxId := fun v hv =>
    maxVidInGraph_gt_of_mem_allDefinedIds g (List.mem_append_right _ hv)
  have hDefNodes : ∀ i (hi : i < g.nodes.toList.length), ∀ v : Nat, v ∈ g.nodes.toList[i].inputs.toList →
      v ∈ g.inputIds ++ (g.nodes.toList.take i).flatMap IRNode.outputIds := by
    intro i hi v hv
    have hi' : i < g.nodes.size := Array.length_toList ▸ hi
    have hv' : v ∈ g.nodes[i].inputs.toList := by simpa [Array.getElem_toList] using hv
    have h := hwf.defBeforeUse i hi' v hv'
    simpa [SSAGraph.allDefinedIdsBefore, SSAGraph.inputIds] using h
  obtain ⟨newNds, envLiftFinal, hRev, hEvLift, hInvFinal⟩ :=
    layoutLiftNodes_sound hsem wantsCF maxId g.nodes.toList g.inputIds env finalOrig env initSt
      hInitInv hwf.uniqueIds hLtNodes hDefNodes hEvOrig
  have hNodesEq : (layoutLiftRawWith g wantsCF).nodes.toList = newNds := by
    dsimp only [layoutLiftRawWith]
    rw [List.toList_toArray]
    have hRev' : (layoutLiftNodes wantsCF initSt g.nodes.toList).revNodes.reverse = newNds := by
      simpa [initSt] using hRev
    exact hRev'
  refine ⟨envLiftFinal, hNodesEq ▸ hEvLift, ?_⟩
  exact lookupAll_congr_mem fun v hv =>
    hInvFinal.agreeOrig v (hwf.outputsValid v hv)

/-- Exact 0-ULP forward semantic preservation (`PreservesSem`) of `layoutLiftCore`
    for any CoreIR semantics satisfying `LayoutLiftSem` (covering both `coreFp16QuantSem`
    and `onnxCoreQuantSem`). -/
theorem layoutLiftCore_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) :
    PreservesSem sem layoutLiftCore := by
  intro g hwf env outs hEv
  have hRaw := layoutLiftRawWith_sound hsem g (buildWantsCF g (maxVidInGraph g)) hwf env outs hEv
  have hWfRaw := wellFormed_layoutLiftRawWith g (buildWantsCF g (maxVidInGraph g)) hwf
  exact evalGraph_dce sem _ hWfRaw env outs hRaw

/-- Exact 0-ULP forward semantic preservation of `layoutLiftCore` under `coreFp16QuantSem`. -/
theorem layoutLiftCore_sound_coreFp16QuantSem :
    PreservesSem coreFp16QuantSem layoutLiftCore :=
  layoutLiftCore_sound coreFp16QuantSem_layoutLiftSem

end Vane.Proofs
