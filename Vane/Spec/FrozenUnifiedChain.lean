module

public import Vane.UnifiedChain
public import Vane.Spec.FrozenVerifyChain
public import Vane.Spec.FrozenVerifyTile

@[expose] public section

/-!
# Frozen Unified Single-Chain Concurrent Execution Semantics & E2E Soundness Spec

Unifies `Vane.Spec.runChainConcurrent` (covering BOTH 1-stage single-HWX AND K-stage
`--partition` DAG chains) and `Vane.Spec.runTiledConcurrent` (covering T-step 2D
`--spatial-tile` chains including all 6 spatial view macros) under a single frozen
concurrent execution function `runUnifiedChainConcurrent` and a single frozen monomorphic
end-to-end soundness proposition `S_unifiedChain_e2e_concurrent`.
-/

namespace Vane.Spec

open Vane.Hwx
open Vane.Verify
open Vane.Ane
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- Source `AneProgram` witnessed by a sealed `VerifiedUnifiedChain`. -/
def unifiedChainProg (uc : VerifiedUnifiedChain) : AneProgram :=
  match uc.kind with
  | .dag vc => vc.prog
  | .spatialTile vt => vt.prog

/-- Total number of HWX execution steps in `uc`:
    `K` stages for `.dag` (including `K = 1` for single-HWX) or `T` tiles for `.spatialTile`. -/
def unifiedChainStepCount (uc : VerifiedUnifiedChain) : Nat :=
  match uc.kind with
  | .dag vc => vc.part.stages.size
  | .spatialTile vt => vt.tiled.tiles.size

/-- `true` iff any HWX program executed by `uc` uses sequence W-stripping (`stripAxis = 3`),
    requiring non-NaN whole-graph inputs. -/
def unifiedChainHasWStrip (uc : VerifiedUnifiedChain) : Bool :=
  match uc.kind with
  | .dag vc => chainHasWStrip vc.part
  | .spatialTile vt =>
    vt.tiled.programs.any fun p => p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1

/-- `true` iff `uc` requires `neNorm`-normalized whole-graph inputs. -/
def unifiedChainNeedsInputNeNorm (uc : VerifiedUnifiedChain) (desc : MultiDagAneDesc) : Bool :=
  match uc.kind with
  | .dag vc => chainNeedsInputNeNorm vc.part
  | .spatialTile _ => desc.needsInputNeNorm

/-- HWX binary and validated `HwxInfo` executed at step `s` of `uc` (if in bounds). -/
def unifiedChainStepHwx? (uc : VerifiedUnifiedChain) (s : Nat) : Option (ByteArray × HwxInfo) :=
  match uc.kind with
  | .dag vc =>
    (vc.part.stages[s]?).map fun st => (st.compiled.hwx, st.compiled.info)
  | .spatialTile vt =>
    (vt.tiled.tiles[s]?).bind fun t =>
      (vt.tiled.programs[t.programIdx]?).map fun p => (p.compiled.hwx, p.compiled.info)

/-- Unified formal concurrent execution semantics mirroring `vane-runner run-chain` on
    unified `chain.json` v2:
    - For `.dag vc` (1-stage single-HWX or K-stage `--partition`): dispatches directly to
      `runChainConcurrent vc.part graphInputs stepTraces`.
    - For `.spatialTile vt` (T-step `--spatial-tile`): dispatches directly to
      `runTiledConcurrent` on the full-frame input surface `graphInputs[0]` and per-tile
      concurrent traces `stepTraces`. -/
def runUnifiedChainConcurrent
    (uc : VerifiedUnifiedChain)
    (desc : MultiDagAneDesc)
    (graphInputs : Array (Machine.Surface UInt16))
    (stepTraces : Array (List MicroOp)) : Except String (Array (Machine.Surface UInt16)) :=
  match uc.kind with
  | .dag vc =>
    runChainConcurrent vc.part graphInputs stepTraces
  | .spatialTile vt =>
    if hIn : desc.inputs.size = 1 then
      if hTr : stepTraces.size = vt.tiled.tiles.size then
        match graphInputs[0]? with
        | some fullInSurf =>
          let fullInD := (desc.inputs[0]'(hIn.symm ▸ Nat.zero_lt_one)).dims
          runTiledConcurrent fullInD desc.outputs vt.tiled fullInSurf
            (fun ti => stepTraces[ti.val]'(hTr.symm ▸ ti.isLt))
        | none => .error "runUnifiedChain: missing full-frame input surface"
      else
        .error s!"runUnifiedChain: expected {vt.tiled.tiles.size} tile traces, got {stepTraces.size}"
    else
      .error s!"runUnifiedChain: spatial_tile requires 1 input, got {desc.inputs.size}"

/-- Frozen monomorphic End-to-End Unified Single-Chain Concurrent Soundness specification:
    for ANY sealed `uc : VerifiedUnifiedChain` (1-stage single-HWX, K-stage `--partition` DAG,
    or T-step 2D `--spatial-tile` including all 6 spatial view macros) and any
    `hProg : MultiDagAneProgram (unifiedChainProg uc)`:
    1. Every step `s : Fin (unifiedChainStepCount uc)` resolves to a validated HWX binary and
       `HwxInfo` passing `validateHwx` and `verifyHwxTasksWithFootprints ... true` with verified
       footprint array `stepFps s`.
    2. For every valid whole-graph input `xs` satisfying the W-strip non-NaN and `neNorm`
       preconditions (when required), and ANY array `stepTraces` of complete per-step concurrent
       hardware traces permitted by `stepFps`, `runUnifiedChainConcurrent` succeeds and agrees
       bit-for-bit with `multiDagAneSem (unifiedChainProg uc) hProg xs` on every output tensor
       and every coordinate `(ch, r, col)`. -/
def S_unifiedChain_e2e_concurrent : Prop :=
  ∀ (uc : VerifiedUnifiedChain)
    (hProg : MultiDagAneProgram (unifiedChainProg uc)),
    ∃ (stepFps : Fin (unifiedChainStepCount uc) → Array VerifiedTaskFootprint),
      (∀ s : Fin (unifiedChainStepCount uc),
        ∃ (hwx : ByteArray) (info : HwxInfo) (summary : TaskVerifySummary),
          unifiedChainStepHwx? uc s.val = some (hwx, info) ∧
          validateHwx hwx = .ok info ∧
          verifyHwxTasksWithFootprints hwx info true = .ok (summary, stepFps s)) ∧
      ∀ (xs : MultiDagAneInputs (unifiedChainProg uc) hProg),
        (unifiedChainHasWStrip uc = true → MultiDagInputsNonNaN (unifiedChainProg uc) hProg xs) →
        (unifiedChainNeedsInputNeNorm uc (multiDagAneDesc (unifiedChainProg uc) hProg) = true →
          MultiDagInputsNeNorm (unifiedChainProg uc) hProg xs) →
        ∀ (stepTraces : Array (List MicroOp)) (hTrSz : stepTraces.size = unifiedChainStepCount uc),
          (∀ s : Fin (unifiedChainStepCount uc),
            ∃ stEnd : ConcState,
              ConcTrace (stepFps s) initConcState (stepTraces[s.val]'(hTrSz.symm ▸ s.isLt)) stEnd ∧
              allDone (stepFps s).size stEnd) →
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts (unifiedChainProg uc) hProg).size),
            runUnifiedChainConcurrent uc (multiDagAneDesc (unifiedChainProg uc) hProg)
              (multiDagAneInputSurfaces (unifiedChainProg uc) hProg xs) stepTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts (unifiedChainProg uc) hProg).size)
              (ch : Fin ((multiDagAneOuts (unifiedChainProg uc) hProg)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts (unifiedChainProg uc) hProg)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts (unifiedChainProg uc) hProg)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts (unifiedChainProg uc) hProg)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem (unifiedChainProg uc) hProg xs oi ch r col)

end Vane.Spec
