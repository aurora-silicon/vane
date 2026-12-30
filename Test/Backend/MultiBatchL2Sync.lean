module

public import Test.Harness
import Vane.Backend.SyncAndEmit

public section

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.Pool
open Vane.View
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit

namespace MultiBatchL2SyncTests

private def expectErrContains {α : Type} (label : String) (needles : List String)
    (res : Except String α) : Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needles}, but succeeded"
  | .error msg => do
    for needle in needles do
      if (msg.splitOn needle).length <= 1 then
        throw s!"{label}: expected error containing {repr needle}, got {repr msg}"
    pure ()

private def mkTwoTaskL2Program (target : Target) (inSh midSh outSh : Shape4D)
    (op0 op1 : AneOp) : AneProgram := {
  graph := {
    target := target
    inputs := #[(0, "x", shape4DToTensorType inSh)]
    nodes := #[
      { name := "t0", op := op0, inputs := #[0], outputs := #[(1, shape4DToTensorType midSh)] },
      { name := "t1", op := op1, inputs := #[1], outputs := #[(2, shape4DToTensorType outSh)] }
    ]
    outputs := #[2]
  }
  inputShortNames := #["x"]
  outputNames := #["y"]
  defaultPlacement := .auto
  nodeMeta := #[
    { logicalId := "mid", outPlacement := some .l2 },
    { logicalId := "y", outPlacement := some .auto }
  ]
}

private def checkPositiveMultiBatchL2 (target : Target) (label : String)
    (inSh midSh outSh : Shape4D) (op0 op1 : AneOp) : Except String Unit := do
  let prog := mkTwoTaskL2Program target inSh midSh outSh op0 op1
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != 2 || fps.size != 2 then
    throw s!"{label} ({target.name}): expected 2 tasks, got summary={repr summary}, fps={fps.size}"
  if !fps[0]!.isMultiBatch then
    throw s!"{label} ({target.name}): expected task 0 isMultiBatch = true"
  let hasResL2 := fps[0]!.l2Accesses.any (fun a => a.role == .resL2 && a.isWrite)
  if !hasResL2 then
    throw s!"{label} ({target.name}): expected task 0 to write resL2"
  let hasSrc1L2 := fps[1]!.l2Accesses.any (fun a => a.role == .src1L2 && !a.isWrite)
  if !hasSrc1L2 then
    throw s!"{label} ({target.name}): expected task 1 to read src1L2"
  if !fps[1]!.sync.src1WaitPe22 then
    throw s!"{label} ({target.name}): expected task 1 sync.src1WaitPe22 = true"
  if fps[1]!.sync.src1HandoffPe then
    throw s!"{label} ({target.name}): expected redundant src1HandoffPe = false when src1WaitPe22 = true"
  let off ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Cfg
  let cfg ← readU32LE cm.hwx off
  if (cfg &&& (0x00400000 : UInt32)) == 0 then
    throw s!"{label} ({target.name}): expected bit 22 (0x00400000) set in task 1 0x4104, got {toHex cfg.toNat}"
  pure ()

private def checkNegativeMultiBatchL2Tamper (target : Target) : Except String Unit := do
  let inSh : Shape4D := { n := 1, c := 8, h := 4, w := 16 }
  let midSh : Shape4D := { n := 1, c := 8, h := 4, w := 1 }
  let op0 : AneOp := .pe (.reduce .sum { reduceW := true }) none
  let op1 : AneOp := .pe (.unary (PeOp.scalarAdd 0x3c00)) none
  let prog := mkTwoTaskL2Program target inSh midSh midSh op0 op1
  let (_, cm) ← compileAneProgram prog .off false
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if !fps[0]!.isMultiBatch || !fps[1]!.sync.src1WaitPe22 then
    throw s!"neg tamper ({target.name}): precondition failed (isMultiBatch={fps[0]!.isMultiBatch}, waitPe22={fps[1]!.sync.src1WaitPe22})"
  let off ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Cfg
  let origCfg ← readU32LE cm.hwx off
  -- Clear bit 22 (src1WaitPe22) and set bit 3 (src1HandoffPe), reproducing the failing 0x4104=0x108 pattern
  let badCfgWithHandoff : UInt32 := (origCfg &&& (~~~(0x00400000 : UInt32))) ||| (0x00000008 : UInt32)
  let hwxBad1 ← putU32LE cm.hwx off badCfgWithHandoff
  let infoBad1 ← validateHwx hwxBad1
  expectErrContains s!"neg tamper handoff-only ({target.name})"
    ["S5 L2 hazard", "[multiBatchL2]"]
    (verifyHwxTasksWithFootprints hwxBad1 infoBad1 (requireKnownTask := true))
  -- Also clear both bit 22 and bit 3 (relying on same-engine poPe / hbl alone)
  let badCfgBare : UInt32 := origCfg &&& (~~~((0x00400000 : UInt32) ||| (0x00000008 : UInt32)))
  let hwxBad2 ← putU32LE cm.hwx off badCfgBare
  let infoBad2 ← validateHwx hwxBad2
  expectErrContains s!"neg tamper bare poPe ({target.name})"
    ["S5 L2 hazard", "[multiBatchL2]"]
    (verifyHwxTasksWithFootprints hwxBad2 infoBad2 (requireKnownTask := true))
  pure ()

private def checkSingleBatchControl (target : Target) : Except String Unit := do
  -- sN = 1 (H = 1): peReduce(w, H=1) -> L2 -> peOp(sadd) should NOT require waitPe22
  let inSh : Shape4D := { n := 1, c := 8, h := 1, w := 16 }
  let midSh : Shape4D := { n := 1, c := 8, h := 1, w := 1 }
  let op0 : AneOp := .pe (.reduce .sum { reduceW := true }) none
  let op1 : AneOp := .pe (.unary (PeOp.scalarAdd 0x3c00)) none
  let prog := mkTwoTaskL2Program target inSh midSh midSh op0 op1
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != 2 || fps.size != 2 then
    throw s!"single-batch control ({target.name}): expected 2 tasks, got {fps.size}"
  if fps[0]!.isMultiBatch then
    throw s!"single-batch control ({target.name}): expected task 0 isMultiBatch = false for H=1 (sN=1)"
  if fps[1]!.sync.src1WaitPe22 then
    throw s!"single-batch control ({target.name}): unexpected waitPe22 = true for sN = 1 control"
  pure ()

private def checkTransitivePeWaitNoSpuriousNe5 (target : Target) : Except String Unit := do
  -- Regression test for stale `hbTbl` in `syncStep`:
  -- `t0` (NE conv 1x1 -> DRAM scratch) -> `t1` (PE -> L2) -> `t2` (NE conv 1x1 -> output).
  -- `t1` acquires `src1WaitNe5 = true` during `syncStep` (not Phase 1, since its input is DRAM).
  -- `t2` waits on `t1` via `src1WaitPe22 = true`, which transitively establishes `HB(0, 1) -> HB(1, 2)`,
  -- so `t2` must NOT receive a spurious `src1WaitNe5 = true` when its `resStage` reuses `t0`'s L2 bank.
  let wBytes := u16ArrayToBytes (Array.replicate (16 * 16) (0x3400 : UInt16))
  let convOp : AneOp :=
    .neConv 1 1 1 1 .same .dense 16 16 (.fp16 wBytes) none .none none 0 "c"
  -- Case A: multi-batch PE (`t2` has `src1WaitPe22 = true` seeded in Phase 1).
  let shA : Shape4D := { n := 1, c := 16, h := 4, w := 32 }
  let midA : Shape4D := { n := 1, c := 16, h := 4, w := 1 }
  let progA : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", shape4DToTensorType shA)]
      nodes := #[
        { name := "t0", op := convOp, inputs := #[0], outputs := #[(1, shape4DToTensorType shA)] },
        { name := "t1", op := .pe (.reduce .sum { reduceW := true }) none, inputs := #[1], outputs := #[(2, shape4DToTensorType midA)] },
        { name := "t2", op := convOp, inputs := #[2], outputs := #[(3, shape4DToTensorType midA)] }
      ]
      outputs := #[3]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[
      { logicalId := "n0", outPlacement := some .dram },
      { logicalId := "n1", outPlacement := some .l2 },
      { logicalId := "y", outPlacement := some .auto }
    ]
  }
  let (_, cmA) ← compileAneProgram progA .off false
  let (sumA, fpsA) ← verifyHwxTasksWithFootprints cmA.hwx cmA.info (requireKnownTask := true)
  if sumA.total != 3 || fpsA.size != 3 then
    throw s!"transitive HB case A ({target.name}): expected 3 tasks, got {fpsA.size}"
  if !fpsA[1]!.sync.src1WaitNe5 then
    throw s!"transitive HB case A ({target.name}): expected t1 src1WaitNe5 = true"
  if !fpsA[2]!.sync.src1WaitPe22 then
    throw s!"transitive HB case A ({target.name}): expected t2 src1WaitPe22 = true"
  if fpsA[2]!.sync.src1WaitNe5 then
    throw s!"transitive HB case A ({target.name}): spurious src1WaitNe5 = true on t2 despite transitive HB(0,1)->HB(1,2)"
  -- Case B: single-batch PE (`t2` acquires `src1WaitPe22` in `syncStep` via L2 staging reuse with `t1` and `t0`).
  let shB : Shape4D := { n := 1, c := 16, h := 2, w := 32 }
  let progB : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", shape4DToTensorType shB)]
      nodes := #[
        { name := "t0", op := convOp, inputs := #[0], outputs := #[(1, shape4DToTensorType shB)] },
        { name := "t1", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, shape4DToTensorType shB)] },
        { name := "t2", op := convOp, inputs := #[2], outputs := #[(3, shape4DToTensorType shB)] }
      ]
      outputs := #[3]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[
      { logicalId := "n0", outPlacement := some .dram },
      { logicalId := "n1", outPlacement := some .l2 },
      { logicalId := "y", outPlacement := some .auto }
    ]
  }
  let (_, cmB) ← compileAneProgram progB .off false
  let (sumB, fpsB) ← verifyHwxTasksWithFootprints cmB.hwx cmB.info (requireKnownTask := true)
  if sumB.total != 3 || fpsB.size != 3 then
    throw s!"transitive HB case B ({target.name}): expected 3 tasks, got {fpsB.size}"
  if !fpsB[1]!.sync.src1WaitNe5 then
    throw s!"transitive HB case B ({target.name}): expected t1 src1WaitNe5 = true"
  if !fpsB[2]!.sync.src1WaitPe22 then
    throw s!"transitive HB case B ({target.name}): expected t2 src1WaitPe22 = true"
  if fpsB[2]!.sync.src1WaitNe5 then
    throw s!"transitive HB case B ({target.name}): spurious src1WaitNe5 = true on t2 despite transitive HB(0,1)->HB(1,2)"
  pure ()

public def runMultiBatchL2SyncTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  for target in allTargets do
    tasks := tasks.push (fun () => checkOk s!"multiBatchL2 ({target.name}): peReduce(w, sN=4) -> L2 -> peReduce(h) emits waitPe22"
      (checkPositiveMultiBatchL2 target "peReduce(w,sN=4)->peReduce(h)"
        { n := 1, c := 8, h := 4, w := 16 }
        { n := 1, c := 8, h := 4, w := 1 }
        { n := 1, c := 8, h := 1, w := 1 }
        (.pe (.reduce .sum { reduceW := true }) none)
        (.pe (.reduce .sum { reduceH := true }) none)))
    tasks := tasks.push (fun () => checkOk s!"multiBatchL2 ({target.name}): peReduce(w, sN=4) -> L2 -> peOp(sadd) emits waitPe22"
      (checkPositiveMultiBatchL2 target "peReduce(w,sN=4)->peOp(sadd)"
        { n := 1, c := 8, h := 4, w := 16 }
        { n := 1, c := 8, h := 4, w := 1 }
        { n := 1, c := 8, h := 4, w := 1 }
        (.pe (.reduce .sum { reduceW := true }) none)
        (.pe (.unary (PeOp.scalarAdd 0x3c00)) none)))
    tasks := tasks.push (fun () => checkOk s!"multiBatchL2 ({target.name}): peReduce(w, sN=2) -> L2 -> peOp(sadd) emits waitPe22"
      (checkPositiveMultiBatchL2 target "peReduce(w,sN=2)->peOp(sadd)"
        { n := 1, c := 8, h := 2, w := 16 }
        { n := 1, c := 8, h := 2, w := 1 }
        { n := 1, c := 8, h := 2, w := 1 }
        (.pe (.reduce .sum { reduceW := true }) none)
        (.pe (.unary (PeOp.scalarAdd 0x3c00)) none)))
    tasks := tasks.push (fun () => checkOk s!"multiBatchL2 neg tamper ({target.name}): clearing bit 22 rejected with S5 L2 hazard [multiBatchL2]"
      (checkNegativeMultiBatchL2Tamper target))
    tasks := tasks.push (fun () => checkOk s!"multiBatchL2 control ({target.name}): single-batch sN=1 peReduce(w, H=1) -> L2 -> peOp(sadd)"
      (checkSingleBatchControl target))
    tasks := tasks.push (fun () => checkOk s!"syncStep transitive HB ({target.name}): downstream task via waitPe22 gets no spurious waitNe5"
      (checkTransitivePeWaitNoSpuriousNe5 target))
  runTasks parallel tasks

end MultiBatchL2SyncTests
