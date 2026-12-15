module

public import Vane.Spec.MachineMicroOp

@[expose] public section

/-!
# Frozen End-to-End Spatial H-Strip Splitting Specification

States:
1. `S_c2_strip_dag`: C2 backend soundness for `compileAneProgram` with Spatial H-Strip Splitting
   (`StripMode.off`, `StripMode.fixed hOut`, `StripMode.auto`), lifting
   `cm.verifySummary.total = aneIn.graph.nodes.size` to
   `cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size`
   (`aneOut.stripAxis = 2`, `aneOut.stripCount ≥ 1`).
2. `S_e2e_core_to_hwx_strip_concurrent`: unbroken end-to-end CoreIR → dce → viewSimplify →
   LayoutSelect → compileAneProgram (with Spatial H-Strip Splitting) → concrete 4-micro-op
   concurrent HWX execution soundness under `runProgramConcurrent` over every complete concurrent
   hardware trace permitted by `verifyHwxTasksWithFootprints`.
-/

namespace Vane.Spec

open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- Frozen end-to-end C2 multi-task PE + NE Act + NE Conv DAG backend soundness statement with
    Spatial H-Strip Splitting (`stripAxis = 2`, `stripCount ≥ 1`). -/
def S_c2_strip_dag : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    aneOut.stripAxis = 2 →
    aneOut.stripCount ≥ 1 →
    cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size →
    (h : DagAneProgram aneIn) →
    ∀ (xs : DagAneInputs aneIn h),
      ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
        ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
          (col : Fin (dagAneOutDims aneIn h).w),
          elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col)

/-- Frozen end-to-end CoreIR → dce → viewSimplify → LayoutSelect → compileAneProgram (with Spatial
    H-Strip Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
def S_e2e_core_to_hwx_strip_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    (hCore : CoreDagGraph g2) →
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    aneOut.stripAxis = 2 →
    aneOut.stripCount ≥ 1 →
    cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size →
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalCoreFp16Outputs g0 env = some [yCore] →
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
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)

/-- Fail-closed end-to-end CoreIR → dce → viewSimplify → LayoutSelect → compileAneProgram →
    concrete 4-micro-op concurrent HWX execution soundness.
    Supports multi-output packed surfaces (`outputs.size ≥ 1`), SOK channel-split (`Cout > 512`),
    spatial H-strips (`stripAxis = 2`), sequence W-strips (`stripAxis = 3`, guarded by
    `aneOut.stripAxis = 3 → EnvNonNaN env`), and aliased-BO buffer donations
    (`runProgramConcurrentDonated` agrees with `runProgramConcurrent` and `coreFp16Sem` on every
    packed output `oi` at `packedOutOffset`). Requires NO `MultiCoreDagGraph`, NO `MultiDagAneProgram`,
    NO `stripAxis` hypothesis, and NO task-count hypothesis. -/
def S_e2e_strict_verified_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreHwxInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

/-- Precondition asserting no runtime input tensor in `xs` contains an IEEE fp16 NaN bit pattern
    (required for W-strip `w_slice` `neNorm` input copies). -/
def MultiDagInputsNonNaN (aneIn : AneProgram) (h : MultiDagAneProgram aneIn)
    (xs : MultiDagAneInputs aneIn h) : Prop :=
  ∀ (i : Fin (multiDagAneDesc aneIn h).runtimeInputs.size)
    (ch : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.c)
    (r : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.h)
    (col : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.w),
    isF16NaN (xs i ch r col) = false

/-- Precondition asserting every element of every runtime input tensor in `xs` is a fixed point of
    `neNorm` (holds for every IEEE fp16 value except `-0.0` (`0x8000`) and NaNs; required ONLY
    when `(multiDagAneDesc aneIn h).needsInputNeNorm = true`). -/
def MultiDagInputsNeNorm (aneIn : AneProgram) (h : MultiDagAneProgram aneIn)
    (xs : MultiDagAneInputs aneIn h) : Prop :=
  ∀ (i : Fin (multiDagAneDesc aneIn h).runtimeInputs.size)
    (ch : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.c)
    (r : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.h)
    (col : Fin (multiDagAneDesc aneIn h).runtimeInputs[i].dims.w),
    neNorm (xs i ch r col) = xs i ch r col

/-- Fail-closed end-to-end AneIR → `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution soundness, covering `compile-graph` and all single-op CLI commands directly on
    arbitrary `AneProgram` inputs (multi-output packed surfaces, SOK channel-split, unstripped,
    spatial H-strips, sequence W-strips under `MultiDagInputsNonNaN`, raw-input views/slices/concats
    under `MultiDagInputsNeNorm`, and aliased-BO buffer donations). -/
def S_e2e_strict_verified_ane_concurrent : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    ∃ (hAne : MultiDagAneProgram aneIn) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
      ∀ (xs : MultiDagAneInputs aneIn hAne),
        (aneOut.stripAxis = 3 → MultiDagInputsNonNaN aneIn hAne xs) →
        ((multiDagAneDesc aneIn hAne).needsInputNeNorm = true → MultiDagInputsNeNorm aneIn hAne xs) →
        ∃ (yHwx : Machine.Surface UInt16),
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info (multiDagAneHwxInputSurfaces aneIn hAne xs) tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneIn.donations.toList
              (multiDagAneHwxInputSurfaces aneIn hAne xs) tr = .ok #[yHwx]) ∧
          ∀ (oi : Fin (multiDagAneOuts aneIn hAne).size)
            (ch : Fin (multiDagAneOuts aneIn hAne)[oi].dims.c)
            (r : Fin (multiDagAneOuts aneIn hAne)[oi].dims.h)
            (col : Fin (multiDagAneOuts aneIn hAne)[oi].dims.w),
            elemAt (multiDagAneOuts aneIn hAne)[oi].dims
              (packedOutOffset (multiDagAneOuts aneIn hAne) oi.val) yHwx ch r col =
              some (multiDagAneSem aneIn hAne xs oi ch r col)

/-- Fail-closed end-to-end CoreIR → LayoutSelect → `compileAneProgram` → concrete 4-micro-op
    concurrent HWX execution soundness for ANY `WellFormed g` passed directly to
    `lowerCoreToAne g opts` (covering the `coreGraph` produced by `runStandardPipeline` in
    `compile-onnx`). -/
def S_e2e_strict_verified_core_direct_concurrent : Prop :=
  ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g →
    lowerCoreToAne g opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreHwxInputSurfaces g hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

end Vane.Spec
