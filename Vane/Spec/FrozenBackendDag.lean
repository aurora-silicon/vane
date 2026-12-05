module

public import Vane.Spec.DagAneDesc
public import Vane.Backend.SyncAndEmit

@[expose] public section

/-!
# Frozen specification for multi-task PE + NE Act DAG compilation on C2 (`compileAneProgram`)

States the frozen end-to-end soundness specification `S_c2_dag` relating
`Vane.Backend.SyncAndEmit.compileAneProgram` on a caller-supplied unstripped multi-task (`N ≥ 1`)
PE + standalone NE activation DAG `aneIn` (`cm.verifySummary.total = aneIn.graph.nodes.size`) to
`Vane.Spec.Machine.runProgram` over Input/Output Surfaces, L2 SRAM, and BAR 3 DRAM Scratch.

### Machine-Model Assumptions
- `Machine.runProgram` steps tasks sequentially in task-stream order without modelling wait/handoff
  bits, `depKind`, `liveL2Mask`, or task headers (which remain checked independently by `Vane.Verify`).
- `Machine.runProgram` models DMA L2 staging footprints (`src1Stage`, `src2Stage`, `resStage`) by
  checking intra-task L2 write disjointness and poisoning those ranges in `ProgState.l2`, and
  accepts `.neView` alongside `.neAct` for multi-task standalone `neAct .copy` tasks whose
  standard task header word 4 classifies as `.neView` (with `neCommonLayout` rejecting transpose bits).
-/

namespace Vane.Spec

open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine

/-- Frozen end-to-end C2 multi-task PE + NE Act DAG backend soundness statement over `aneIn`. -/
def S_c2_dag : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = aneIn.graph.nodes.size →
    (h : DagAneProgram aneIn) →
    ∀ (xs : DagAneInputs aneIn h),
      ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
        ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
          (col : Fin (dagAneOutDims aneIn h).w),
          elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col)

end Vane.Spec