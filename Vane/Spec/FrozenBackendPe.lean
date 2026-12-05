module

public import Vane.Spec.PeAneDesc
public import Vane.Backend.SyncAndEmit

@[expose] public section

/-!
# Frozen specification for single-task Planar Engine compilation on C2 (`compileAneProgram`)

States the frozen end-to-end soundness specification `S_c2_pe` relating
`Vane.Backend.SyncAndEmit.compileAneProgram` on a caller-supplied single-node PE input program
`aneIn` (producing a single-task HWX with `cm.verifySummary.total = 1`) to `Vane.Spec.Machine.run`.
-/

namespace Vane.Spec

open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine

/-- Frozen end-to-end C2 single-task PE backend soundness statement over the caller's input `aneIn`. -/
def S_c2_pe : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = 1 →
    (h : SinglePeAneProgram aneIn) →
    ∀ {α : Type} [PeScalar α] (xs : PeAneInputs α aneIn h),
      ∃ y, Machine.run cm.hwx cm.info (peAneInputSurfaces aneIn h xs) = .ok #[y] ∧
        ∀ (ch : Fin (peAneOutDims aneIn h).c) (r : Fin (peAneOutDims aneIn h).h)
          (col : Fin (peAneOutDims aneIn h).w),
          elem (peAneOutDims aneIn h) y ch r col = peAneSem aneIn h xs ch r col

end Vane.Spec
