module

import Test.Core
import Test.PeLut
import Test.TensorIR
import Test.AneBackend
import Test.SoundnessWitnesses
import Test.FusionRegressions
import Test.ConvNM
import Test.AllocReach
import Test.StripCascade
import Test.PoolReduce
import Test.ViewsAndSplits
import Test.MatmulTransformer
import Test.QuantWeights
import Test.Matrix
import Test.BackendDag
import Test.BackendStripDag
import Test.CoreFuse
import Test.CoreToHwx
import Test.Verified
import Test.DirectResStageFootprint
import Test.PhaseConv
import Test.PhaseConvEdgePad
import Test.VerifyHardening
import Test.VerifyOrderingHardening
import Test.VerifyLutQuantHardening
import Test.MultiBatchL2Sync
import Test.VerifyBoundaryHardening
import Test.VerifyPeReduceViewHardening
import Test.VerifyParityHardening
import Test.VerifyRelaxations
import Test.Partition
import Test.VerifyChain
import Test.SpatialTile
import Test.VerifyTile
import Test.VerifyTileView
import Test.VerifiedHwx
import Test.UnifiedChain
import Test.E2E
import Test.OnnxTensorOps
import Test.OnnxNormAct
import Test.OnnxQuant
import Test.OnnxRmsNormNeg
import Test.OnnxConv1DSplit
import Test.OnnxExtended
import Test.OnnxDense
import Test.OnnxAudio
import Test.Arm64Smoke
import Test.ServerEmit
import Test.LlmServerSpec
import Test.LlmServerEmit
import Test.VerifyHangZoo
import Test.CompareSurface

public def main (args : List String) : IO UInt32 := do
  let mut parallel := true
  let mut timings := false
  for arg in args do
    match arg with
    | "--sequential" => parallel := false
    | "--parallel" => parallel := true
    | "--timings" => timings := true
    | "-h" | "--help" =>
      IO.println "Usage: vane-test [--parallel | --sequential] [--timings]"
      return 0
    | other =>
      IO.eprintln s!"unknown option: {other}"
      IO.eprintln "Usage: vane-test [--parallel | --sequential] [--timings]"
      return 2
  let timedSuite (label : String) (f : Unit → IO (Array TestResult)) : Unit → IO (Array TestResult) :=
    if !timings then f
    else fun () => do
      let t0 ← IO.monoMsNow
      let rs ← f ()
      let t1 ← IO.monoMsNow
      IO.eprintln s!"[TIME] {label}: {t1 - t0}ms ({rs.size} tests)"
      return rs
  let suites : Array (Unit → IO (Array TestResult)) := #[
    timedSuite "runCoreTests" (fun () => runCoreTests parallel),
    timedSuite "runPeLutTests" (fun () => runPeLutTests parallel),
    timedSuite "runAllocReachTests" (fun () => runAllocReachTests parallel),
    timedSuite "runStripCascadeTests" (fun () => runStripCascadeTests parallel),
    timedSuite "runPoolReduceTests" (fun () => runPoolReduceTests parallel),
    timedSuite "runViewsAndSplitsTests" (fun () => runViewsAndSplitsTests parallel),
    timedSuite "runMatmulTransformerTests" (fun () => runMatmulTransformerTests parallel),
    timedSuite "runQuantWeightsTests" (fun () => runQuantWeightsTests parallel),
    timedSuite "TensorIRTests.runTensorIRTests" (fun () => TensorIRTests.runTensorIRTests parallel),
    timedSuite "AneBackendTests.runAneBackendTests" (fun () => AneBackendTests.runAneBackendTests parallel),
    timedSuite "SoundnessWitnessesTests.runSoundnessWitnessesTests" (fun () => SoundnessWitnessesTests.runSoundnessWitnessesTests parallel),
    timedSuite "FusionRegressionsTests.runFusionRegressionsTests" (fun () => FusionRegressionsTests.runFusionRegressionsTests parallel),
    timedSuite "CoreFuseTests.runCoreFuseTests" (fun () => CoreFuseTests.runCoreFuseTests parallel),
    timedSuite "BackendDagTests.runBackendDagTests" (fun () => BackendDagTests.runBackendDagTests parallel),
    timedSuite "BackendStripDagTests.runBackendStripDagTests" (fun () => BackendStripDagTests.runBackendStripDagTests parallel),
    timedSuite "CoreToHwxTests.runCoreToHwxTests" (fun () => CoreToHwxTests.runCoreToHwxTests parallel),
    timedSuite "VerifiedTests.runVerifiedTests" (fun () => VerifiedTests.runVerifiedTests parallel),
    timedSuite "DirectResStageFootprintTests.runDirectResStageFootprintTests" (fun () => DirectResStageFootprintTests.runDirectResStageFootprintTests parallel),
    timedSuite "VerifyHardeningTests.runVerifyHardeningTests" (fun () => VerifyHardeningTests.runVerifyHardeningTests parallel),
    timedSuite "VerifyOrderingHardeningTests.runVerifyOrderingHardeningTests"
      (fun () => VerifyOrderingHardeningTests.runVerifyOrderingHardeningTests parallel),
    timedSuite "VerifyLutQuantHardeningTests.runVerifyLutQuantHardeningTests" (fun () => VerifyLutQuantHardeningTests.runVerifyLutQuantHardeningTests parallel),
    timedSuite "VerifyBoundaryHardeningTests.runVerifyBoundaryHardeningTests" (fun () => VerifyBoundaryHardeningTests.runVerifyBoundaryHardeningTests parallel),
    timedSuite "ConvNMTests.runConvNMTests" (fun () => ConvNMTests.runConvNMTests parallel),
    timedSuite "PhaseConvTests.runPhaseConvTests" (fun () => PhaseConvTests.runPhaseConvTests parallel),
    timedSuite "PhaseConvEdgePadTests.runPhaseConvEdgePadTests" (fun () => PhaseConvEdgePadTests.runPhaseConvEdgePadTests parallel),
    timedSuite "MultiBatchL2SyncTests.runMultiBatchL2SyncTests" (fun () => MultiBatchL2SyncTests.runMultiBatchL2SyncTests parallel),
    timedSuite "VerifyPeReduceViewHardeningTests.runVerifyPeReduceViewHardeningTests"
      (fun () => VerifyPeReduceViewHardeningTests.runVerifyPeReduceViewHardeningTests parallel),
    timedSuite "VerifyParityHardeningTests.runVerifyParityHardeningTests"
      (fun () => VerifyParityHardeningTests.runVerifyParityHardeningTests parallel),
    timedSuite "VerifyRelaxationsTests.runVerifyRelaxationsTests"
      (fun () => VerifyRelaxationsTests.runVerifyRelaxationsTests parallel),
    timedSuite "PartitionTests.runPartitionTests"
      (fun () => PartitionTests.runPartitionTests parallel),
    timedSuite "VerifyChainTests.runVerifyChainTests"
      (fun () => VerifyChainTests.runVerifyChainTests parallel),
    timedSuite "SpatialTileTests.runSpatialTileTests"
      (fun () => SpatialTileTests.runSpatialTileTests parallel),
    timedSuite "VerifyTileTests.runVerifyTileTests"
      (fun () => VerifyTileTests.runVerifyTileTests parallel),
    timedSuite "VerifyTileViewTests.runVerifyTileViewTests"
      (fun () => VerifyTileViewTests.runVerifyTileViewTests parallel),
    timedSuite "VerifiedHwxTests.runVerifiedHwxTests"
      (fun () => VerifiedHwxTests.runVerifiedHwxTests parallel),
    timedSuite "UnifiedChainTests.runUnifiedChainTests"
      (fun () => UnifiedChainTests.runUnifiedChainTests parallel),
    timedSuite "E2ETests.runE2ETests"
      (fun () => E2ETests.runE2ETests parallel),
    timedSuite "OnnxTensorOpsTests.runOnnxTensorOpsTests"
      (fun () => OnnxTensorOpsTests.runOnnxTensorOpsTests parallel),
    timedSuite "OnnxNormActTests.runOnnxNormActTests"
      (fun () => OnnxNormActTests.runOnnxNormActTests parallel),
    timedSuite "OnnxQuantTests.runOnnxQuantTests"
      (fun () => OnnxQuantTests.runOnnxQuantTests parallel),
    timedSuite "OnnxRmsNormNegTests.runOnnxRmsNormNegTests"
      (fun () => OnnxRmsNormNegTests.runOnnxRmsNormNegTests parallel),
    timedSuite "OnnxConv1DSplitTests.runOnnxConv1DSplitTests"
      (fun () => OnnxConv1DSplitTests.runOnnxConv1DSplitTests parallel),
    timedSuite "OnnxExtendedTests.runOnnxExtendedTests"
      (fun () => OnnxExtendedTests.runOnnxExtendedTests parallel),
    timedSuite "OnnxDenseTests.runOnnxDenseTests"
      (fun () => OnnxDenseTests.runOnnxDenseTests parallel),
    timedSuite "OnnxAudioTests.runOnnxAudioTests"
      (fun () => OnnxAudioTests.runOnnxAudioTests parallel),
    timedSuite "VerifyHangZooTests.runVerifyHangZooTests"
      (fun () => VerifyHangZooTests.runVerifyHangZooTests parallel),
    timedSuite "Arm64SmokeTests.runArm64SmokeTests"
      (fun () => Arm64SmokeTests.runArm64SmokeTests parallel),
    timedSuite "ServerEmitTests.runServerEmitTests"
      (fun () => ServerEmitTests.runServerEmitTests parallel),
    timedSuite "LlmServerSpecTests.runLlmServerSpecTests"
      (fun () => LlmServerSpecTests.runLlmServerSpecTests parallel),
    timedSuite "LlmServerEmitTests.runLlmServerEmitTests"
      (fun () => LlmServerEmitTests.runLlmServerEmitTests parallel),
    timedSuite "CompareSurfaceTests.runCompareSurfaceTests"
      (fun () => CompareSurfaceTests.runCompareSurfaceTests parallel),
    timedSuite "runTargetMatrixTests" (fun () => runTargetMatrixTests parallel)
  ]
  let results ← runSuites parallel suites
  let mut passed := 0
  let mut failed := 0
  for r in results do
    if r.passed then
      passed := passed + 1
      IO.println s!"[PASS] {r.name}"
    else
      failed := failed + 1
      IO.eprintln s!"[FAIL] {r.name}: {r.detail}"
  IO.println s!"\nLean tests: {passed} passed, {failed} failed (total {results.size})"
  return if failed == 0 then 0 else 1
