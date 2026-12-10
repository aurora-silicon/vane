module

public import Vane.Spec.FrozenUnifiedChain
public import Vane.Frontend.Lower

@[expose] public section

/-!
# Frozen Top-Level End-to-End ONNX → HWX Soundness Specification (`Vane.Spec.FrozenE2E`)

States the single unbroken top-level end-to-end soundness proposition
`S_compileOnnxBytes_e2e_sound` over the exact entrypoint `Vane.Frontend.Lower.compileOnnxBytes`
invoked by `Main.lean`:
1. `SafeUnifiedChain chain`: every stage/program HWX slot in `chain.stageHwx` matches
   `chain.kind` byte-for-byte, seals via `sealHwxWithTarget`, and every execution step
   `s < unifiedChainStepCount chain` passes `validateHwx` and strict
   `verifyHwxTasksWithFootprints ... true`.
2. Progress + bit-exact correctness: for every valid runtime input `inputs` satisfying
   `ValidOnnxInputs rawOnnx opts inputs` and the manifest's `requires_non_nan_inputs` /
   `requires_ne_norm_inputs` preconditions, and every complete concurrent hardware schedule
   `ValidCompleteSchedule chain stepTraces`, executing `runUnifiedChainConcurrentOnnx` succeeds
   (`∃ outSurfs, runUnifiedChainConcurrentOnnx ... = .ok outSurfs`) AND agrees identically
   with `evalOnnxBytes rawOnnx opts inputs = .ok outSurfs`.
-/

namespace Vane.Spec

open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- Safety certificate for a sealed `VerifiedUnifiedChain`:
    1. Every stage/program HWX slot `i` in `uc.stageHwx` matches `uc.kind` byte-for-byte
       (`unifiedChainKindSlotHwx? uc.kind i = some uc.stageHwx[i].hwx`) and passes
       `sealHwxWithTarget` for the program's target.
    2. Every execution step `s : Fin (unifiedChainStepCount uc)` resolves to `(hwx, info)`
       matching a sealed `uc.stageHwx` entry, passing `validateHwx` and strict
       `verifyHwxTasksWithFootprints ... true`. -/
def SafeUnifiedChain (uc : VerifiedUnifiedChain) : Prop :=
  (∀ (i : Nat) (hi : i < uc.stageHwx.size),
    unifiedChainKindSlotHwx? uc.kind i = some uc.stageHwx[i].hwx ∧
    sealHwxWithTarget (unifiedChainProg uc).graph.target
      uc.stageHwx[i].hwx uc.stageHwx[i].sections = .ok uc.stageHwx[i]) ∧
  (∀ s : Fin (unifiedChainStepCount uc),
    ∃ (hwx : ByteArray) (info : HwxInfo) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      unifiedChainStepHwx? uc s.val = some (hwx, info) ∧
      (∃ (i : Nat) (hi : i < uc.stageHwx.size), uc.stageHwx[i].hwx = hwx) ∧
      validateHwx hwx = .ok info ∧
      verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))

/-- `stepTraces` is a complete concurrent hardware schedule permitted by the verified task
    footprints of every execution step of `uc`. -/
def ValidCompleteSchedule (uc : VerifiedUnifiedChain) (stepTraces : Array (List MicroOp)) : Prop :=
  ∃ (hTrSz : stepTraces.size = unifiedChainStepCount uc),
    ∀ s : Fin (unifiedChainStepCount uc),
      ∃ (hwx : ByteArray) (info : HwxInfo) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint) (stEnd : ConcState),
        unifiedChainStepHwx? uc s.val = some (hwx, info) ∧
        validateHwx hwx = .ok info ∧
        verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps) ∧
        ConcTrace fps initConcState (stepTraces[s.val]'(hTrSz.symm ▸ s.isLt)) stEnd ∧
        allDone fps.size stEnd

/-- Top-level concurrent execution of a sealed `VerifiedUnifiedChain` on runtime input surfaces,
    dispatching directly to `Vane.Spec.runUnifiedChainConcurrent`. -/
def runUnifiedChainConcurrentOnnx
    (uc : VerifiedUnifiedChain)
    (graphInputs : Array (Machine.Surface UInt16))
    (stepTraces : Array (List MicroOp)) : Except String (Array (Machine.Surface UInt16)) :=
  match extractMultiDagAne? (unifiedChainProg uc) with
  | some desc => runUnifiedChainConcurrent uc desc graphInputs stepTraces
  | none => .error "runUnifiedChainConcurrentOnnx: program outside MultiDagAneDesc fragment"

/-- Single unbroken top-level end-to-end ONNX → HWX soundness specification.
    Pinned by a single transitive closure SHA-256 digest in `Test/Audit.lean`
    (stopping recursion only at `Vane.Frontend.Lower.compileOnnxBytes`). -/
def S_compileOnnxBytes_e2e_sound : Prop :=
  ∀ (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (chain : VerifiedUnifiedChain),
    compileOnnxBytes rawOnnx opts = .ok chain →
      SafeUnifiedChain chain ∧
      ∀ (inputs : Array (Machine.Surface UInt16)) (stepTraces : Array (List MicroOp)),
        ValidOnnxInputs rawOnnx opts inputs →
        (unifiedChainRequiresNonNaNInputs chain = true → InputsNonNaN inputs) →
        (unifiedChainRequiresNeNormInputs chain = true → InputsNeNorm inputs) →
        ValidCompleteSchedule chain stepTraces →
        ∃ outSurfs,
          runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs ∧
          evalOnnxBytes rawOnnx opts inputs = .ok outSurfs

end Vane.Spec
