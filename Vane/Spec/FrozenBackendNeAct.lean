module

public import Vane.Spec.NeActAneDesc
public import Vane.Backend.SyncAndEmit

@[expose] public section

/-!
# Frozen specification for single-task standalone NE activation compilation on C2 (`compileAneProgram`)

States the frozen end-to-end soundness specification `S_c2_neAct` relating
`Vane.Backend.SyncAndEmit.compileAneProgram` on a caller-supplied single-node standalone NE
activation input program `aneIn` (producing a single-task HWX with `cm.verifySummary.total = 1`)
to `Vane.Spec.Machine.runNeAct`.
-/

namespace Vane.Spec

open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine

/-- Frozen end-to-end C2 single-task standalone NE activation backend soundness statement
    over the caller's input `aneIn`. -/
def S_c2_neAct : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = 1 →
    (h : SingleNeActAneProgram aneIn) →
    ∀ (x : Tensor UInt16 (neActAneDims aneIn h)),
      ∃ y, Machine.runNeAct cm.hwx cm.info #[surfaceOf (neActAneDims aneIn h) x] = .ok #[y] ∧
        ∀ (ch : Fin (neActAneDims aneIn h).c) (r : Fin (neActAneDims aneIn h).h)
          (col : Fin (neActAneDims aneIn h).w),
          elem (neActAneDims aneIn h) y ch r col = some (neActAneSem aneIn h x ch r col)

end Vane.Spec
