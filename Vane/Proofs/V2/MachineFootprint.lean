module

public import Vane.Proofs.V2.MachineFootprint.Refinement
public import Vane.Proofs.V2.ConcurrentSync

@[expose] public section

/-!
# Machine ↔ Verify Footprint Soundness & End-to-End Concrete Concurrent Refinement

Re-exports `Vane.Proofs.V2.MachineFootprint.Refinement` (`runProgramConcurrent_eq_runProgram`,
`verifyHwxTasksWithFootprints_ops_footprint`) and proves
`e2e_core_to_hwx_machine_concurrent_sound` and `s_e2e_core_to_hwx_machine_concurrent_unfolded`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

/-- Unbroken end-to-end CoreIR → HWX Concrete Concurrent Machine Soundness:
    directly connects `evalGraphOutputs coreFp16Sem g0 env = some [yCore]` to
    `runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]` over every complete
    concurrent hardware trace permitted by `verifyHwxTasksWithFootprints`. -/
theorem e2e_core_to_hwx_machine_concurrent_sound : S_e2e_core_to_hwx_machine_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot
  have ⟨hFunc, summary, fps, hFp, hSz, _, _, _⟩ :=
    e2e_core_to_hwx_concurrent_sound g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 hCore hLower hComp hTot
  refine ⟨summary, fps, hFp, hSz, ?_⟩
  intro env yCore hEval
  obtain ⟨inSurfs, yHwx, hIn, hRun, hMatch⟩ := hFunc env yCore hEval
  refine ⟨inSurfs, yHwx, hIn, ?_, hMatch⟩
  intro tr stEnd hTr hDone
  exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps inSurfs #[yHwx] hFp hRun tr stEnd hTr hDone

/-- Unfolded monomorphic form of `e2e_core_to_hwx_machine_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_machine_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            coreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
              ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
                (r : Fin (coreDagOutDims g2 hCore).h)
                (col : Fin (coreDagOutDims g2 hCore).w),
                elem (coreDagOutDims g2 hCore) yHwx ch r col =
                  some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_machine_concurrent_sound

end Vane.Proofs.V2
