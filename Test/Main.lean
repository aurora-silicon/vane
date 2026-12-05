module

public import Test.Harness
public import Test.Core
public import Test.M3
public import Test.M4
public import Test.M5a
public import Test.M5b
public import Test.M5c
public import Test.M5d
public import Test.M7b
public import Test.M8a
public import Test.C1
public import Test.C2
public import Test.C3
public import Test.C4
public import Test.C5a
public import Test.V2CoreFuse
public import Test.Matrix
public import Test.V2BackendPe
public import Test.V2BackendNeAct
public import Test.V2BackendDag
public import Test.V2BackendStripDag
public import Test.V2CoreToHwx
public import Test.V2StrictVerified
public import Test.ConvNM

@[expose] public section

private def runAllTests (parallel : Bool := true) : IO (Array TestResult) :=
  runSuites parallel #[
    fun () => runCoreM0M2Tests parallel,
    fun () => runM3Tests parallel
  ]

def main (args : List String) : IO UInt32 := do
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
    timedSuite "runAllTests" (fun () => runAllTests parallel),
    timedSuite "runM4Tests" (fun () => runM4Tests parallel),
    timedSuite "runM5aTests" (fun () => runM5aTests parallel),
    timedSuite "runM5bTests" (fun () => runM5bTests parallel),
    timedSuite "runM5cTests" (fun () => runM5cTests parallel),
    timedSuite "runM5dTests" (fun () => runM5dTests parallel),
    timedSuite "runM7bTests" (fun () => runM7bTests parallel),
    timedSuite "runM8aTests" (fun () => runM8aTests parallel),
    timedSuite "C1Tests.runC1Tests" (fun () => C1Tests.runC1Tests parallel),
    timedSuite "C2Tests.runC2Tests" (fun () => C2Tests.runC2Tests parallel),
    timedSuite "C3Tests.runC3Tests" (fun () => C3Tests.runC3Tests parallel),
    timedSuite "C4Tests.runC4Tests" (fun () => C4Tests.runC4Tests parallel),
    timedSuite "C5aTests.runC5aTests" (fun () => C5aTests.runC5aTests parallel),
    timedSuite "V2CoreFuseTests.runV2CoreFuseTests" (fun () => V2CoreFuseTests.runV2CoreFuseTests parallel),
    timedSuite "V2BackendPeTests.runV2BackendPeTests" (fun () => V2BackendPeTests.runV2BackendPeTests parallel),
    timedSuite "V2BackendNeActTests.runV2BackendNeActTests" (fun () => V2BackendNeActTests.runV2BackendNeActTests parallel),
    timedSuite "V2BackendDagTests.runV2BackendDagTests" (fun () => V2BackendDagTests.runV2BackendDagTests parallel),
    timedSuite "V2BackendStripDagTests.runV2BackendStripDagTests" (fun () => V2BackendStripDagTests.runV2BackendStripDagTests parallel),
    timedSuite "V2CoreToHwxTests.runV2CoreToHwxTests" (fun () => V2CoreToHwxTests.runV2CoreToHwxTests parallel),
    timedSuite "V2StrictVerifiedTests.runV2StrictVerifiedTests" (fun () => V2StrictVerifiedTests.runV2StrictVerifiedTests parallel),
    timedSuite "ConvNMTests.runConvNMTests" (fun () => ConvNMTests.runConvNMTests parallel),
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
