module

public import Vane.IR.Passes.DCE
public import Vane.IR.Passes.ViewSimplify
public import Vane.IR.Passes.CoreFuse
public import Vane.Backend.LayoutSelect
public import Vane.Backend.SyncAndEmit
public import Vane.Spec.CoreFp16Sem
public import Vane.Spec.DagAneDesc

@[expose] public section

/-!
# Frozen End-to-End CoreIR → LayoutSelect → compileAneProgram → HWX Specification

States:
1. `S_lowerCoreToAne`: single-stage soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`
   against `coreFp16Sem` and `dagAneSem`;
2. `S_e2e_core_to_hwx`: unbroken end-to-end compilation soundness from `WellFormed` L1b
   `SSAGraph CoreOp`, through `dce → viewSimplify → lowerCoreToAne → compileAneProgram`,
   to decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`.
-/

namespace Vane.Spec

open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine

/-- Single-stage lowering soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne` on
    modelled fp16 PE + NE Act CoreIR DAGs. -/
def S_lowerCoreToAne : Prop :=
  ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram),
    (hCore : CoreDagGraph g) →
    lowerCoreToAne g opts = .ok aneProg →
    aneProg.donations.isEmpty = true →
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g env = some [yCore] →
        ∃ (xs : DagAneInputs aneProg hDag)
          (hsh : yCore.shape = [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w]),
          coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) ∧
          ∀ (ch : Fin (dagAneOutDims aneProg hDag).c)
            (r : Fin (dagAneOutDims aneProg hDag).h)
            (col : Fin (dagAneOutDims aneProg hDag).w),
            dagAneSem aneProg hDag xs ch r col =
              yCore.data ⟨flatIdx4D (coreDagOutDims g hCore) ch.val r.val col.val,
                hsh ▸ hDim ▸ flatIdx4D_lt (dagAneOutDims aneProg hDag) ch r col⟩

/-- Frozen end-to-end soundness statement from L1b `SSAGraph CoreOp` through
    `dce → viewSimplify → lowerCoreToAne → compileAneProgram` to
    decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`. -/
def S_e2e_core_to_hwx : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    (hCore : CoreDagGraph g2) →
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = aneProg.graph.nodes.size →
    ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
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
                hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)

end Vane.Spec
