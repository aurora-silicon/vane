module

import Test.Core
import Test.PeLut
import Test.TensorIR
import Test.AneBackend
import Test.SoundnessWitnesses
import Test.ModelsE2E
import Test.FusionRegressions
import Test.ConvNM
import Test.AllocReach
import Test.StripCascade
import Test.PoolReduce
import Test.ViewsAndSplits
import Test.MatmulTransformer
import Test.OnnxFrontend
import Test.QuantWeights
import Test.Matrix
import Test.BackendDag
import Test.BackendNeAct
import Test.BackendPe
import Test.BackendStripDag
import Test.CoreFuse
import Test.CoreToHwx
import Test.Verified
import Test.DirectResStageFootprint
import Test.PhaseConvEdgePad
import Test.VerifyHardening
import Test.VerifyOrderingHardening
import Test.VerifyLutQuantHardening
import Test.MultiBatchL2Sync
import Test.VerifyS5Hardening
import Test.VerifyPeReduceViewHardening
import Test.VerifyS8ParityHardening
import Test.VerifyRelaxations
import Test.PadResizeE2E
import Test.Partition
import Test.VerifyChain
import Test.CompareWhereE2E
import Test.SpatialTile
import Test.VerifyTile
import Test.VerifyTileView
import Test.NormActGatherE2E
import Test.VerifiedHwx
import Test.VerifiedOp
import Test.VerifiedOpWave2
import Test.UnifiedChain
import Test.VerifiedOpWave3
import Test.VerifiedOpWave4
import Test.VerifiedOpWave5
import Test.VerifiedOpWave6
import Test.VerifyHangZoo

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
    timedSuite "runOnnxFrontendTests" (fun () => runOnnxFrontendTests parallel),
    timedSuite "runQuantWeightsTests" (fun () => runQuantWeightsTests parallel),
    timedSuite "TensorIRTests.runTensorIRTests" (fun () => TensorIRTests.runTensorIRTests parallel),
    timedSuite "AneBackendTests.runAneBackendTests" (fun () => AneBackendTests.runAneBackendTests parallel),
    timedSuite "SoundnessWitnessesTests.runSoundnessWitnessesTests" (fun () => SoundnessWitnessesTests.runSoundnessWitnessesTests parallel),
    timedSuite "ModelsE2ETests.runModelsE2ETests" (fun () => ModelsE2ETests.runModelsE2ETests parallel),
    timedSuite "FusionRegressionsTests.runFusionRegressionsTests" (fun () => FusionRegressionsTests.runFusionRegressionsTests parallel),
    timedSuite "CoreFuseTests.runCoreFuseTests" (fun () => CoreFuseTests.runCoreFuseTests parallel),
    timedSuite "BackendPeTests.runBackendPeTests" (fun () => BackendPeTests.runBackendPeTests parallel),
    timedSuite "BackendNeActTests.runBackendNeActTests" (fun () => BackendNeActTests.runBackendNeActTests parallel),
    timedSuite "BackendDagTests.runBackendDagTests" (fun () => BackendDagTests.runBackendDagTests parallel),
    timedSuite "BackendStripDagTests.runBackendStripDagTests" (fun () => BackendStripDagTests.runBackendStripDagTests parallel),
    timedSuite "CoreToHwxTests.runCoreToHwxTests" (fun () => CoreToHwxTests.runCoreToHwxTests parallel),
    timedSuite "VerifiedTests.runVerifiedTests" (fun () => VerifiedTests.runVerifiedTests parallel),
    timedSuite "DirectResStageFootprintTests.runDirectResStageFootprintTests" (fun () => DirectResStageFootprintTests.runDirectResStageFootprintTests parallel),
    timedSuite "VerifyHardeningTests.runVerifyHardeningTests" (fun () => VerifyHardeningTests.runVerifyHardeningTests parallel),
    timedSuite "VerifyOrderingHardeningTests.runVerifyOrderingHardeningTests"
      (fun () => VerifyOrderingHardeningTests.runVerifyOrderingHardeningTests parallel),
    timedSuite "VerifyLutQuantHardeningTests.runVerifyLutQuantHardeningTests" (fun () => VerifyLutQuantHardeningTests.runVerifyLutQuantHardeningTests parallel),
    timedSuite "VerifyS5HardeningTests.runVerifyS5HardeningTests" (fun () => VerifyS5HardeningTests.runVerifyS5HardeningTests parallel),
    timedSuite "ConvNMTests.runConvNMTests" (fun () => ConvNMTests.runConvNMTests parallel),
    timedSuite "PhaseConvEdgePadTests.runPhaseConvEdgePadTests" (fun () => PhaseConvEdgePadTests.runPhaseConvEdgePadTests parallel),
    timedSuite "MultiBatchL2SyncTests.runMultiBatchL2SyncTests" (fun () => MultiBatchL2SyncTests.runMultiBatchL2SyncTests parallel),
    timedSuite "VerifyPeReduceViewHardeningTests.runVerifyPeReduceViewHardeningTests"
      (fun () => VerifyPeReduceViewHardeningTests.runVerifyPeReduceViewHardeningTests parallel),
    timedSuite "VerifyS8ParityHardeningTests.runVerifyS8ParityHardeningTests"
      (fun () => VerifyS8ParityHardeningTests.runVerifyS8ParityHardeningTests parallel),
    timedSuite "VerifyRelaxationsTests.runVerifyRelaxationsTests"
      (fun () => VerifyRelaxationsTests.runVerifyRelaxationsTests parallel),
    timedSuite "PadResizeE2ETests.runPadResizeE2ETests"
      (fun () => PadResizeE2ETests.runPadResizeE2ETests parallel),
    timedSuite "PartitionTests.runPartitionTests"
      (fun () => PartitionTests.runPartitionTests parallel),
    timedSuite "VerifyChainTests.runVerifyChainTests"
      (fun () => VerifyChainTests.runVerifyChainTests parallel),
    timedSuite "CompareWhereE2ETests.runCompareWhereE2ETests"
      (fun () => CompareWhereE2ETests.runCompareWhereE2ETests parallel),
    timedSuite "SpatialTileTests.runSpatialTileTests"
      (fun () => SpatialTileTests.runSpatialTileTests parallel),
    timedSuite "VerifyTileTests.runVerifyTileTests"
      (fun () => VerifyTileTests.runVerifyTileTests parallel),
    timedSuite "VerifyTileViewTests.runVerifyTileViewTests"
      (fun () => VerifyTileViewTests.runVerifyTileViewTests parallel),
    timedSuite "NormActGatherE2ETests.runNormActGatherE2ETests"
      (fun () => NormActGatherE2ETests.runNormActGatherE2ETests parallel),
    timedSuite "VerifiedHwxTests.runVerifiedHwxTests"
      (fun () => VerifiedHwxTests.runVerifiedHwxTests parallel),
    timedSuite "VerifiedOpTests.runVerifiedOpTests"
      (fun () => VerifiedOpTests.runVerifiedOpTests parallel),
    timedSuite "VerifiedOpWave2Tests.runVerifiedOpWave2Tests"
      (fun () => VerifiedOpWave2Tests.runVerifiedOpWave2Tests parallel),
    timedSuite "UnifiedChainTests.runUnifiedChainTests"
      (fun () => UnifiedChainTests.runUnifiedChainTests parallel),
    timedSuite "VerifiedOpWave3Tests.runVerifiedOpWave3Tests"
      (fun () => VerifiedOpWave3Tests.runVerifiedOpWave3Tests parallel),
    timedSuite "VerifiedOpWave4Tests.runVerifiedOpWave4Tests"
      (fun () => VerifiedOpWave4Tests.runVerifiedOpWave4Tests parallel),
    timedSuite "VerifiedOpWave5Tests.runVerifiedOpWave5Tests"
      (fun () => VerifiedOpWave5Tests.runVerifiedOpWave5Tests parallel),
    timedSuite "VerifiedOpWave6Tests.runVerifiedOpWave6Tests"
      (fun () => VerifiedOpWave6Tests.runVerifiedOpWave6Tests parallel),
    timedSuite "VerifyHangZooTests.runVerifyHangZooTests"
      (fun () => VerifyHangZooTests.runVerifyHangZooTests parallel),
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
