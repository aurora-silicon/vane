module

public import Vane.Proofs.V2.ConcurrentSync.Core
public import Vane.Proofs.V2.CoreToHwx

@[expose] public section

/-!
# Phase 4 Formalization: Concurrent ANE Multi-Task Synchronization & End-to-End Composition

Re-exports the concurrency core (`Vane.Proofs.V2.ConcurrentSync.Core`) and proves the
unbroken end-to-end CoreIR → HWX functional + concurrent safety & serializability theorem
(`e2e_core_to_hwx_concurrent_sound` and `s_e2e_core_to_hwx_concurrent_unfolded`).
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Proofs

-- ============================================================================
-- 9. Deliverable 3.6: End-to-End CoreIR → Concurrent HWX Soundness Composition
-- ============================================================================

/-- Unbroken end-to-end CoreIR → HWX soundness combining exact fp16 functional semantics
    (`e2e_core_to_hwx_sound`) with independent S1–S5 footprint verification, concurrent
    deadlock-freedom, L2/DRAM race-freedom, BAR 3 scratch coherence, and Mazurkiewicz
    trace serializability to `seqTrace fps.size`. -/
theorem e2e_core_to_hwx_concurrent_sound : S_e2e_core_to_hwx_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot
  refine ⟨?_, ?_⟩
  · exact e2e_core_to_hwx_sound g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 hCore hLower hComp hTot
  · obtain ⟨summary, fps, hFp, hSz, hExt, _, hHaz⟩ :=
      compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm false hComp
    have hNoStale : NoStaleScratchRead fps :=
      (concurrent_race_free fps hHaz hExt [] initConcState (ConcTrace.nil initConcState)).2.2
    refine ⟨summary, fps, hFp, hSz, hNoStale, ?_, ?_⟩
    · intro tr st hTr
      have hDf := concurrent_deadlock_free fps hExt tr st hTr
      have hRf := concurrent_race_free fps hHaz hExt tr st hTr
      exact ⟨hDf, hRf.1, hRf.2.1⟩
    · intro tr stEnd hTr hDone
      exact concurrent_trace_serializable fps (Or.inr hHaz) hExt tr stEnd hTr hDone

/-- Unfolded form of `e2e_core_to_hwx_concurrent_sound` (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      (∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          coreInputSurfaces g2 hCore env = some inSurfs ∧
          Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
          ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
            ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
              (r : Fin (coreDagOutDims g2 hCore).h)
              (col : Fin (coreDagOutDims g2 hCore).w),
              elem (coreDagOutDims g2 hCore) yHwx ch r col =
                some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)) ∧
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        NoStaleScratchRead fps ∧
        (∀ (tr : List MicroOp) (st : ConcState),
          ConcTrace fps initConcState tr st →
          DeadlockFree fps st ∧ NoL2DataRace fps st ∧ NoDramDataRace fps st) ∧
        (∀ (tr : List MicroOp) (stEnd : ConcState),
          ConcTrace fps initConcState tr stEnd →
          allDone fps.size stEnd →
          TraceEquiv fps tr (seqTrace fps.size) ∧
          ∀ {σ : Type} (sem : MicroOp → σ → Except String σ),
            FootprintRespecting fps sem →
            ∀ (s0 : σ),
              evalMicroTrace sem tr s0 = evalMicroTrace sem (seqTrace fps.size) s0) :=
  e2e_core_to_hwx_concurrent_sound

end Vane.Proofs.V2
