module

public import Test.Harness
import Vane.IR.Validate
import Vane.Backend.LayoutSelect

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit

/-!
# Audit PR 2 (S-03): Standalone TCB Verifier (`Vane.Verify`) S5 Hardening Tests

Directly exercises `Vane.Verify.verifyHwxTasksWithFootprints` (without `Vane.Backend.ValidateDag`)
to confirm the 5-module TCB verifier enforces:
1. `ScratchDepDistFresh` on BAR 3 scratch `src1Dma` reads (`p > i - 1 - depDist` and `depDist >= i`),
2. `ScratchDepDistFresh` on BAR 3 scratch `src2Dma` reads (`p > i - 1 - depDist` and `depDist >= i`),
3. Tightened `vDecodeSrcDep` (`depDist == 0` when `isFirst` or `depKind == 0`, and `depDist < taskId` when `depKind != 0`),
4. `neMatmul keepLive` on overlapping BAR 3 scratch-kernel reads (including mixed enabled slots),
5. `neMatmul keepLive` on disjoint multi-slice BAR 3 scratch-kernel reads sharing `extProducerTask`,
6. Positive acceptance when `keepLive = 0` has a full dense intervening BAR 3 scratch overwrite or no later reader,
7. Rejection of partial 64-byte overwrite + shifted `extProducerTask` bypass with `keepLive = 0`,
8. Rejection of disjoint-slice `sameProd` with intervening 128-byte write overlapping slice 0 and `keepLive = 0`,
9. Rejection of disjoint-slice shared-producer + shifted `extProducerTask` bypass with `keepLive = 0`,
10. Rejection of multi-access BAR 3 scratch producer (multi-batch strided `neMatmul`) + shifted `extProducerTask` bypass with `keepLive = 0`,
11. Periodic `WriteCoverage` precision in Phase 5 (`writeSuppliesLiveBytes`): hole counterexample, symmetric hole, shared live stripes rejection, and overwritten periodic stripe acceptance.
-/

namespace VerifyS5HardeningTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkTy3D (h m k : Nat) : TensorType :=
  { shape := #[h, m, k], dtype := .fp16 }

private def expectErrContains {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needle}, but succeeded"
  | .error msg =>
    if (msg.splitOn needle).length > 1 then pure ()
    else throw s!"{label}: expected error containing {repr needle}, got {repr msg}"

private def compileDram (g : SSAGraph CoreOp) : Except String CompiledMachineProgram := do
  validateGraph g
  let aneProg ← lowerCoreToAne g { placement := .dram }
  let (_, cm) ← compileAneProgram aneProg .off true
  pure cm

private def findRegOffset (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx} (size={tasks.size})"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

private def patchSrcDep (hwx : ByteArray) (info : HwxInfo)
    (taskIdx regAddr : Nat) (depName : String) (newKind newDist : Nat) :
    Except String (ByteArray × HwxInfo) := do
  let off ← findRegOffset hwx info taskIdx regAddr
  let orig ← readU32LE hwx off
  let layout := srcDepMultiLayout depName
  let code ← decodeFieldChecked layout orig "code"
  let task ← decodeFieldChecked layout orig "task"
  let patched ← encodeWord layout #[
    ("code", code), ("task", task), ("depDist", newDist.toUInt32), ("depKind", newKind.toUInt32)
  ]
  let badHwx ← putU32LE hwx off patched
  let badInfo ← validateHwx badHwx
  pure (badHwx, badInfo)

private def patchSrcDepDist (hwx : ByteArray) (info : HwxInfo)
    (taskIdx regAddr : Nat) (depName : String) (newDist : Nat) :
    Except String (ByteArray × HwxInfo) := do
  let off ← findRegOffset hwx info taskIdx regAddr
  let orig ← readU32LE hwx off
  let layout := srcDepMultiLayout depName
  let depKind ← decodeFieldChecked layout orig "depKind"
  patchSrcDep hwx info taskIdx regAddr depName depKind.toNat newDist

private def patchRegU32 (hwx : ByteArray) (info : HwxInfo)
    (taskIdx regAddr : Nat) (f : UInt32 → UInt32) :
    Except String (ByteArray × HwxInfo) := do
  let off ← findRegOffset hwx info taskIdx regAddr
  let orig ← readU32LE hwx off
  let patched ← putU32LE hwx off (f orig)
  let newInfo ← validateHwx patched
  pure (patched, newInfo)

private def patchExtProducerTask (hwx : ByteArray) (info : HwxInfo)
    (taskIdx newProd : Nat) : Except String (ByteArray × HwxInfo) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx} (size={tasks.size})"
  if t.header.size != 10 then
    throw s!"task {taskIdx}: expected 10-word extended header, got {t.header.size}"
  let off := info.textSection.offset.toNat + t.startOffset + 36
  let patched ← putU32LE hwx off newProd.toUInt32
  let newInfo ← validateHwx patched
  pure (patched, newInfo)

private def clearChunkSlotKeepLive (hwx : ByteArray) (info : HwxInfo)
    (taskIdx slotIdx : Nat) : Except String (ByteArray × HwxInfo) := do
  let off ← findRegOffset hwx info taskIdx (regChunkSlot slotIdx)
  let orig ← readU32LE hwx off
  let kl ← decodeFieldChecked chunkSlotDynLayout orig "keepLive"
  if kl != 1 then
    throw s!"task {taskIdx} chunkSlot[{slotIdx}] expected keepLive=1 before tamper, got {toHex orig.toNat}"
  let badHwx ← putU32LE hwx off (orig &&& (~~~((1 : UInt32) <<< 7)))
  let badInfo ← validateHwx badHwx
  pure (badHwx, badInfo)

/-- Graph whose `.dram` lowering reuses BAR 3 scratch slot 0 across `a0` (task 0) and `a2` (task 2),
    then consumes `a2` on `src2Dma` of `out = add(a3, a2)` (task 4) and `a3` on `src1Dma` (task 4). -/
private def mkScratchReuseGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", mkTy 4 4 8)]
  nodes := #[
    { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
    { name := "a1", op := .elemUnary .square, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
    { name := "a2", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] },
    { name := "a3", op := .elemUnary .abs, inputs := #[2], outputs := #[(4, mkTy 4 4 8)] },
    { name := "out", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, mkTy 4 4 8)] }
  ]
  outputs := #[5]
}

/-- Graph whose `.dram` lowering reuses BAR 3 scratch slot 0 across `a0` (task 0) and `a2` (task 2),
    then consumes `a2` on `src1Dma` of `a3 = abs(a2)` (task 3). -/
private def mkSrc1ScratchReuseGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", mkTy 4 4 8)]
  nodes := #[
    { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
    { name := "a1", op := .elemUnary .square, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
    { name := "a2", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] },
    { name := "a3", op := .elemUnary .abs, inputs := #[3], outputs := #[(4, mkTy 4 4 8)] }
  ]
  outputs := #[4]
}

/-- Test 1: Stale `src1DepDist` on BAR 3 scratch `src1Dma` read (`p > i - 1 - depDist` AND `depDist >= i`),
    checked directly via `Vane.Verify.verifyHwxTasksWithFootprints`. -/
private def testStaleSrc1DepDist : Except String Unit := do
  let cm ← compileDram mkSrc1ScratchReuseGraph
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  -- Find a BAR 3 scratch src1Dma reader with >= 2 overlapping prior writers (for p > i - 1 - depDist)
  let mut reused? : Option (Nat × Nat) := none
  let mut anyReader? : Option Nat := none
  for i in [:fps.size] do
    for b in fps[i]!.dramAccesses do
      if b.resource == .scratch && !b.isWrite && b.port == .src1Dma then
        if anyReader?.isNone && i > 0 && i <= 15 then
          anyReader? := some i
        if reused?.isNone then
          let mut ws : Array Nat := #[]
          for p in [:i] do
            if fps[p]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite &&
                vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push p
          if ws.size >= 2 then
            let latestW := ws.back!
            if i - latestW <= 15 then
              reused? := some (i, i - latestW)
  let some (rTid, staleDist) := reused?
    | throw "testStaleSrc1DepDist: expected reused BAR 3 scratch src1Dma reader with >= 2 writers"
  -- 1a. p > i - 1 - depDist (depDist points to an earlier writer, missing latestW)
  let (badHwx1, badInfo1) ← patchSrcDepDist cm.hwx cm.info rTid regSrc1Dep "src1Dep" staleDist
  expectErrContains "s5-verify-stale-src1DepDist-past-latest" "stale src1DepDist"
    (verifyHwxTasksWithFootprints badHwx1 badInfo1 true)
  -- 1b. depDist >= i (Nat underflow guard): caught both by `vDecodeSrcDep` and directly by `verifyProgramHazards`
  let some uTid := anyReader?
    | throw "testStaleSrc1DepDist: could not locate BAR 3 scratch src1Dma reader with 0 < i <= 15"
  let (badHwx2, badInfo2) ← patchSrcDepDist cm.hwx cm.info uTid regSrc1Dep "src1Dep" uTid
  expectErrContains "s5-verify-stale-src1DepDist-ge-i-decode" "out-of-range depDist"
    (verifyHwxTasksWithFootprints badHwx2 badInfo2 true)
  let badFps1 := fps.modify uTid fun fp => { fp with sync := { fp.sync with src1DepDist := uTid } }
  expectErrContains "s5-verify-stale-src1DepDist-ge-i-s5" "stale src1DepDist"
    (verifyProgramHazards badFps1)

/-- Test 2: Stale `src2DepDist` on BAR 3 scratch `src2Dma` read (`p > i - 1 - depDist` AND `depDist >= i`),
    checked directly via `Vane.Verify.verifyHwxTasksWithFootprints`. -/
private def testStaleSrc2DepDist : Except String Unit := do
  let cm ← compileDram mkScratchReuseGraph
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut reused? : Option (Nat × Nat) := none
  for i in [:fps.size] do
    if reused?.isNone then
      for b in fps[i]!.dramAccesses do
        if reused?.isNone && b.resource == .scratch && !b.isWrite && b.port == .src2Dma then
          let mut ws : Array Nat := #[]
          for p in [:i] do
            if fps[p]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite &&
                vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push p
          if ws.size >= 2 then
            let latestW := ws.back!
            if i <= 15 && i - latestW <= 15 then
              reused? := some (i, i - latestW)
  let some (tid, staleDist) := reused?
    | throw "testStaleSrc2DepDist: could not locate reused BAR 3 scratch src2Dma reader"
  -- 2a. p > i - 1 - depDist
  let (badHwx1, badInfo1) ← patchSrcDepDist cm.hwx cm.info tid regSrc2Dep "src2Dep" staleDist
  expectErrContains "s5-verify-stale-src2DepDist-past-latest" "stale src2DepDist"
    (verifyHwxTasksWithFootprints badHwx1 badInfo1 true)
  -- 2b. depDist >= i: caught both by `vDecodeSrcDep` and directly by `verifyProgramHazards`
  let (badHwx2, badInfo2) ← patchSrcDepDist cm.hwx cm.info tid regSrc2Dep "src2Dep" tid
  expectErrContains "s5-verify-stale-src2DepDist-ge-i-decode" "out-of-range depDist"
    (verifyHwxTasksWithFootprints badHwx2 badInfo2 true)
  let badFps2 := fps.modify tid fun fp => { fp with sync := { fp.sync with src2DepDist := tid } }
  expectErrContains "s5-verify-stale-src2DepDist-ge-i-s5" "stale src2DepDist"
    (verifyProgramHazards badFps2)

/-- Test 3: Tightened `vDecodeSrcDep` rejects non-zero `depDist` when `taskId == 0` (`isFirst`)
    OR when `depKind == 0` on a later task (`taskId > 0`). -/
private def testVDecodeSrcDepNonZeroDist : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x0", mkTy 4 4 8), (1, "x1", mkTy 4 4 8)]
    nodes := #[
      { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
      { name := "out", op := .elemBinary .add, inputs := #[2, 1], outputs := #[(3, mkTy 4 4 8)] }
    ]
    outputs := #[3]
  }
  let cm ← compileDram g
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  if fps.size != 2 then
    throw s!"testVDecodeSrcDepNonZeroDist: expected 2 tasks, got {fps.size}"
  -- 3a. Task 0 (`isFirst == true`, `depKind == 0`): patching `src1Dep.depDist = 1` must be rejected
  if fps[0]!.sync.src1DepKind != 0 || fps[0]!.sync.src1DepDist != 0 then
    throw s!"testVDecodeSrcDepNonZeroDist: expected task 0 src1Dep=(0,0), got ({fps[0]!.sync.src1DepKind}, {fps[0]!.sync.src1DepDist})"
  let (badFirstHwx, badFirstInfo) ← patchSrcDepDist cm.hwx cm.info 0 regSrc1Dep "src1Dep" 1
  expectErrContains "s5-verify-first-task-nonzero-depDist" "first task must have depDist=0"
    (verifyHwxTasksWithFootprints badFirstHwx badFirstInfo true)
  -- 3b. Task 1 (`isFirst == false`, `src2Dma` reads external input surface `x1` with `depKind == 0`):
  --     patching `src2Dep.depDist = 1` must be rejected
  if fps[1]!.sync.src2DepKind != 0 || fps[1]!.sync.src2DepDist != 0 then
    throw s!"testVDecodeSrcDepNonZeroDist: expected task 1 src2Dep=(0,0), got ({fps[1]!.sync.src2DepKind}, {fps[1]!.sync.src2DepDist})"
  let (badKind0Hwx, badKind0Info) ← patchSrcDepDist cm.hwx cm.info 1 regSrc2Dep "src2Dep" 1
  expectErrContains "s5-verify-depKind0-nonzero-depDist" "with depKind=0 must have depDist=0"
    (verifyHwxTasksWithFootprints badKind0Hwx badKind0Info true)
  -- 3c. Task 1 (`taskId == 1`, `src2Dma` reads non-scratch external input `x1`):
  --     patching `src2Dep` to `(depKind=2, depDist=1 >= taskId)` must be rejected by `vDecodeSrcDep`
  let (badNonScratchHwx, badNonScratchInfo) ← patchSrcDep cm.hwx cm.info 1 regSrc2Dep "src2Dep" 2 1
  expectErrContains "s5-verify-nonscratch-depDist-ge-taskId" "out-of-range depDist"
    (verifyHwxTasksWithFootprints badNonScratchHwx badNonScratchInfo true)

/-- Test 4: Cleared `keepLive = 0` on a BAR 3 scratch-kernel `neMatmul` when a later `neMatmul`
    reads an OVERLAPPING scratch kernel range (including mixed keepLive on multi-slot task). -/
private def testClearedKeepLiveOverlapping : Except String Unit := do
  -- `pa` produces a 3D BAR 3 scratch buffer with M=4 rows (4 active chunk slots, no per-matmul pack view).
  -- Both `mm1` and `mm2` consume `pa` directly as their BAR 3 scratch kernel (identical overlapping range).
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy3D 2 4 6), (1, "b1", mkTy3D 2 6 5), (2, "b2", mkTy3D 2 6 5)]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy3D 2 4 6)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[3, 1], outputs := #[(4, mkTy3D 2 4 5)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[3, 2], outputs := #[(5, mkTy3D 2 4 5)] }
    ]
    outputs := #[4, 5]
  }
  let cm ← compileDram g
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:fps.size] do
    if fps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testClearedKeepLiveOverlapping: expected 2 neMatmul tasks, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  let k0 := fps[i0]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let k1 := fps[i1]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let overlaps := k0.any fun a => k1.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
  if !overlaps || !fps[i0]!.scratchKernelKeepLive then
    throw s!"testClearedKeepLiveOverlapping: expected overlapping scratch kernel reads and keepLive=true on task {i0}"
  -- 4a. Clear keepLive on slot 0 of task i0
  let (badHwx0, badInfo0) ← clearChunkSlotKeepLive cm.hwx cm.info i0 0
  expectErrContains "s5-verify-cleared-keepLive-overlap-slot0" "clears keepLive"
    (verifyHwxTasksWithFootprints badHwx0 badInfo0 true)
  -- 4b. Clear keepLive ONLY on slot 2 (mixed keepLive: slots 0,1,3 remain 1, slot 2 is 0)
  let (badHwx2, badInfo2) ← clearChunkSlotKeepLive cm.hwx cm.info i0 2
  expectErrContains "s5-verify-cleared-keepLive-overlap-mixed-slot2" "clears keepLive"
    (verifyHwxTasksWithFootprints badHwx2 badInfo2 true)

/-- Test 5: Cleared `keepLive = 0` on a BAR 3 scratch-kernel `neMatmul` when a later `neMatmul`
    shares the same `extProducerTask` over a DISJOINT sub-range (2-slice M=20 matmul). -/
private def testClearedKeepLiveSameProducerDisjoint : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 20 6), (1, "b", mkTy 2 6 5)]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 20 6)] },
      { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
      { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 20 5)] }
    ]
    outputs := #[4]
  }
  let cm ← compileDram g
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:fps.size] do
    if fps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testClearedKeepLiveSameProducerDisjoint: expected 2 neMatmul slices, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  let k0 := fps[i0]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let k1 := fps[i1]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let overlaps := k0.any fun a => k1.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
  if overlaps then
    throw "testClearedKeepLiveSameProducerDisjoint: expected disjoint kernel sub-ranges across the 2 slices"
  if fps[i0]!.extProducerTask.isNone || fps[i0]!.extProducerTask != fps[i1]!.extProducerTask then
    throw s!"testClearedKeepLiveSameProducerDisjoint: expected matching extProducerTask, got {repr fps[i0]!.extProducerTask} vs {repr fps[i1]!.extProducerTask}"
  if !fps[i0]!.scratchKernelKeepLive then
    throw s!"testClearedKeepLiveSameProducerDisjoint: expected keepLive=true on slice 0 (task {i0})"
  let (badHwx, badInfo) ← clearChunkSlotKeepLive cm.hwx cm.info i0 0
  expectErrContains "s5-verify-cleared-keepLive-same-producer-disjoint" "clears keepLive"
    (verifyHwxTasksWithFootprints badHwx badInfo true)

/-- Test 6: Positive cases where `keepLive = 0` IS accepted by `verifyHwxTasksWithFootprints`:
    (6a) No later scratch-kernel reader (non-final `neMatmul` followed by post-op),
    (6b) Intervening task overwrites the BAR 3 scratch kernel range before a later `neMatmul`
         reuses that exact scratch range. -/
private def testKeepLiveZeroAccepted : Except String Unit := do
  -- 6a. Non-final scratch-kernel neMatmul with NO later scratch-kernel reader
  let gNoLater : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 4 6), (1, "b", mkTy 2 6 5)]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 4 6)] },
      { name := "mm", op := .matmul false false 0x3c00, inputs := #[2, 1], outputs := #[(3, mkTy 2 4 5)] },
      { name := "post", op := .elemUnary .abs, inputs := #[3], outputs := #[(4, mkTy 2 4 5)] }
    ]
    outputs := #[4]
  }
  let cmNoLater ← compileDram gNoLater
  let (_, fpsNoLater) ← verifyHwxTasksWithFootprints cmNoLater.hwx cmNoLater.info true
  let mut checked6a := false
  for i in [:fpsNoLater.size] do
    if fpsNoLater[i]!.kind == .neMatmul then
      if i + 1 == fpsNoLater.size then
        throw "testKeepLiveZeroAccepted (6a): expected non-final neMatmul"
      if fpsNoLater[i]!.scratchKernelKeepLive then
        throw s!"testKeepLiveZeroAccepted (6a): expected scratchKernelKeepLive=false on task {i}"
      checked6a := true
  if !checked6a then
    throw "testKeepLiveZeroAccepted (6a): no neMatmul task found"

  -- 6b. Two sequential scratch-kernel neMatmuls where an intervening writer overwrites
  --     the exact BAR 3 scratch kernel range between `mm1` (keepLive=0) and `mm2`:
  --     `pa1 = abs(a1)` -> scratch S0
  --     `mm1 = matmul(pa1, b1)` (reads S0 with keepLive=0; pa1 is now dead!) -> scratch S1
  --     `pa2 = abs(mm1)` (overwrites S0, same shape [1, 2, 4, 6]!) -> scratch S0
  --     `mm2 = matmul(pa2, b2)` (reads S0, overlapping mm1's kernel range!) -> output
  let gClobber : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a1", mkTy 2 4 6), (1, "b1", mkTy 2 6 6), (2, "b2", mkTy 2 6 5)]
    nodes := #[
      { name := "pa1", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy 2 4 6)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[3, 1], outputs := #[(4, mkTy 2 4 6)] },
      { name := "pa2", op := .elemUnary .abs, inputs := #[4], outputs := #[(5, mkTy 2 4 6)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[5, 2], outputs := #[(6, mkTy 2 4 5)] }
    ]
    outputs := #[6]
  }
  let cmClobber ← compileDram gClobber
  let (_, fpsClobber) ← verifyHwxTasksWithFootprints cmClobber.hwx cmClobber.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:fpsClobber.size] do
    if fpsClobber[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testKeepLiveZeroAccepted (6b): expected 2 neMatmul tasks, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  if fpsClobber[i0]!.scratchKernelKeepLive then
    throw s!"testKeepLiveZeroAccepted (6b): expected keepLive=false on first neMatmul (task {i0})"
  let k0 := fpsClobber[i0]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let k1 := fpsClobber[i1]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let overlaps := k0.any fun a => k1.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
  let mut hasInterveningWrite := false
  for w in [i0 + 1 : i1] do
    if fpsClobber[w]!.dramAccesses.any (fun c =>
        c.resource == .scratch && c.isWrite &&
        k0.any fun a => vIntervalsOverlap c.lo c.hi a.lo a.hi) then
      hasInterveningWrite := true
  if !overlaps || !hasInterveningWrite then
    throw s!"testKeepLiveZeroAccepted (6b): expected overlapping kernel reuse ({overlaps}) with intervening scratch overwrite ({hasInterveningWrite})"

/-- Test 7 (P1 bypass #3): Partial 64-byte intervening overwrite + shifted `extProducerTask`
    with `keepLive = 0`.
    Task 0 (`pa`) writes BAR 3 scratch `[0, 512)`.
    Task 1 (`mm1`, `extProducerTask = some 0`) reads kernel `[0, 512)`.
    Task 2 (`tiny`) overwrites ONLY `[0, 64)` (`hb 0 2`, `hb 1 2`).
    Task 3 (`mm2`, shifted `extProducerTask = some 2`) reads kernel `[0, 512)` (so `[64, 512)`
    still comes from Task 0!).
    Must PASS with `mm1.keepLive = 1` (positive control) and FAIL with `"clears keepLive"`
    when `mm1.keepLive` is cleared to `0`. -/
private def testPartialOverwriteShiftedExtProdKeepLive : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[
      (0, "a", mkTy3D 2 4 6),
      (1, "b", mkTy3D 2 6 5),
      (2, "tIn", mkTy 1 1 6)
    ]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy3D 2 4 6)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[3, 1], outputs := #[(4, mkTy3D 2 4 5)] },
      { name := "tiny", op := .elemUnary .abs, inputs := #[2], outputs := #[(5, mkTy 1 1 6)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[3, 1], outputs := #[(6, mkTy3D 2 4 5)] },
      { name := "useTiny", op := .elemUnary .abs, inputs := #[5], outputs := #[(7, mkTy 1 1 6)] },
      { name := "usePa", op := .elemUnary .abs, inputs := #[3], outputs := #[(8, mkTy3D 2 4 6)] }
    ]
    outputs := #[4, 6, 7, 8]
  }
  let cm ← compileDram g
  let (_, baseFps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:baseFps.size] do
    if baseFps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testPartialOverwriteShiftedExtProdKeepLive: expected 2 neMatmul tasks, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  let some prod0 := baseFps[i0]!.extProducerTask
    | throw "testPartialOverwriteShiftedExtProdKeepLive: expected extProducerTask on mm1"
  let some k0 := baseFps[i0]!.dramAccesses.find? (fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite)
    | throw "testPartialOverwriteShiftedExtProdKeepLive: missing scratch kernel read on mm1"
  let paLo := k0.lo
  let paHi := k0.hi
  let paOff := paLo.toUInt32
  -- Locate the intervening 64-byte `tiny` PE scratch writer `wIdx` in `(i0, i1)` (reads external `tIn`, writes 64B scratch)
  let mut tinyW? : Option (Nat × Nat × Nat) := none
  for w in [i0 + 1 : i1] do
    if tinyW?.isNone && baseFps[w]!.kind == .peOp &&
       !(baseFps[w]!.dramAccesses.any fun a => a.resource == .scratch && !a.isWrite) then
      if let some a := baseFps[w]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 64) then
        tinyW? := some (w, a.lo, a.hi)
  let some (wIdx, tinyLo, tinyHi) := tinyW?
    | throw s!"testPartialOverwriteShiftedExtProdKeepLive: missing 64-byte scratch writer between tasks {i0} and {i1}"
  -- Retarget `wIdx` (`tiny`) to write only `[paOff, paOff + 64)` with `waitPe22 | waitNe5`
  let mut curHwx := cm.hwx
  let mut curInfo := cm.info
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regResBaseLo (fun _ => paOff)
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22 ||| cfgBitWaitNe5)
  -- Retarget any later reader of `tiny` (`[tinyLo, tinyHi)`) to `paOff`, and refresh any later reader of `pa` (`[paLo, paHi)`)
  for u in [wIdx + 1 : baseFps.size] do
    if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == tinyLo && a.hi == tinyHi) then
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1BaseLo (fun _ => paOff)
    else if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == paLo && a.hi == paHi) then
      let newDist := u - 1 - wIdx
      (curHwx, curInfo) ← patchSrcDepDist curHwx curInfo u regSrc1Dep "src1Dep" newDist
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22)
  -- Shift `mm2` (`i1`) `extProducerTask` from `prod0` to `wIdx` (so `sameProd = false`)
  let (posHwx, posInfo) ← patchExtProducerTask curHwx curInfo i1 wIdx
  -- Positive control: with `mm1.keepLive = 1`, all verifier phases must accept
  let (_, posFps) ← verifyHwxTasksWithFootprints posHwx posInfo true
  if !posFps[i0]!.scratchKernelKeepLive then
    throw s!"testPartialOverwriteShiftedExtProdKeepLive: positive control expected keepLive=true on task {i0}"
  if posFps[i0]!.extProducerTask != some prod0 || posFps[i1]!.extProducerTask != some wIdx then
    throw s!"testPartialOverwriteShiftedExtProdKeepLive: expected extProd ({prod0}, {wIdx}), got ({repr posFps[i0]!.extProducerTask}, {repr posFps[i1]!.extProducerTask})"
  -- Negative tamper: clearing `mm1.keepLive` to 0 MUST be rejected despite the 64-byte partial overwrite
  let (badHwx, badInfo) ← clearChunkSlotKeepLive posHwx posInfo i0 0
  expectErrContains "s5-verify-partial-overwrite-shifted-extProd-keepLive" "clears keepLive"
    (verifyHwxTasksWithFootprints badHwx badInfo true)

/-- Test 8 (P1 bypass #1): Disjoint-slice `sameProd` with intervening write overlapping
    slice 0 (`mm1`) and `keepLive = 0`.
    Task 0 (`pa`) writes BAR 3 scratch `[0, 256)`.
    Task 2 (`mm1`, `extProducerTask = some 0`) reads kernel `[0, 128)`.
    Task 3 (`tiny`) overwrites `[0, 128)` (overlaps `mm1`, disjoint from `mm2`; `hb 0 3`, `hb 2 3`).
    Task 4 (`mm2`, `extProducerTask = some 0`) reads kernel `[128, 256)` (disjoint from `mm1` & `tiny`).
    Must PASS with `mm1.keepLive = 1` (positive control) and FAIL with `"clears keepLive"`
    when `mm1.keepLive` is cleared to `0`. -/
private def testDisjointSameProdInterveningWriteKeepLive : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[
      (0, "a", mkTy3D 1 4 6),
      (1, "a1", mkTy3D 1 2 6),
      (2, "b", mkTy3D 1 6 5)
    ]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy3D 1 4 6)] },
      { name := "p1", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy3D 1 2 6)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[4, 2], outputs := #[(5, mkTy3D 1 2 5)] },
      { name := "tiny", op := .elemUnary .abs, inputs := #[1], outputs := #[(6, mkTy3D 1 2 6)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[4, 2], outputs := #[(7, mkTy3D 1 2 5)] },
      { name := "useTiny", op := .elemUnary .abs, inputs := #[6], outputs := #[(8, mkTy3D 1 2 6)] },
      { name := "usePa", op := .elemUnary .abs, inputs := #[3], outputs := #[(9, mkTy3D 1 4 6)] }
    ]
    outputs := #[5, 7, 8, 9]
  }
  let cm ← compileDram g
  let (_, baseFps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:baseFps.size] do
    if baseFps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testDisjointSameProdInterveningWriteKeepLive: expected 2 neMatmul tasks, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  -- Locate `pa` (256-byte scratch writer before `i0`)
  let mut paInfo? : Option (Nat × Nat × Nat) := none
  for t in [:i0] do
    if paInfo?.isNone then
      if let some a := baseFps[t]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 256) then
        paInfo? := some (t, a.lo, a.hi)
  let some (paIdx, paLo, paHi) := paInfo?
    | throw s!"testDisjointSameProdInterveningWriteKeepLive: missing 256-byte scratch writer before task {i0}"
  let paOff := paLo.toUInt32
  -- Locate `tiny` (128-byte scratch writer in `(i0, i1)`)
  let mut tinyW? : Option (Nat × Nat × Nat) := none
  for w in [i0 + 1 : i1] do
    if tinyW?.isNone then
      if let some a := baseFps[w]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 128) then
        tinyW? := some (w, a.lo, a.hi)
  let some (wIdx, tinyLo, tinyHi) := tinyW?
    | throw s!"testDisjointSameProdInterveningWriteKeepLive: missing 128-byte scratch writer between tasks {i0} and {i1}"
  -- Retarget `mm1` (`i0`) to read `[paOff, paOff + 128)` with `extProducerTask = paIdx`
  let mut curHwx := cm.hwx
  let mut curInfo := cm.info
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i0 regKernelBaseLo (fun _ => paOff)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i0 paIdx
  -- Retarget `mm2` (`i1`) to read `[paOff + 128, paOff + 256)` with `extProducerTask = paIdx`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i1 regKernelBaseLo (fun _ => paOff + 128)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i1 paIdx
  -- Retarget `tiny` (`wIdx`) to write `[paOff, paOff + 128)` with `waitPe22 | waitNe5`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regResBaseLo (fun _ => paOff)
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22 ||| cfgBitWaitNe5)
  -- Retarget any later reader of `tiny` (`[tinyLo, tinyHi)`) to `paOff`, and refresh any later reader of `pa` (`[paLo, paHi)`)
  for u in [wIdx + 1 : baseFps.size] do
    if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == tinyLo && a.hi == tinyHi) then
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1BaseLo (fun _ => paOff)
    else if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == paLo && a.hi == paHi) then
      let newDist := u - 1 - wIdx
      (curHwx, curInfo) ← patchSrcDepDist curHwx curInfo u regSrc1Dep "src1Dep" newDist
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22)
  let (posHwx, posInfo) := (curHwx, curInfo)
  -- Positive control: with `mm1.keepLive = 1`, all verifier phases must accept
  let (_, posFps) ← verifyHwxTasksWithFootprints posHwx posInfo true
  let k0 := posFps[i0]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let k1 := posFps[i1]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let overlaps := k0.any fun a => k1.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
  if overlaps then
    throw s!"testDisjointSameProdInterveningWriteKeepLive: expected disjoint kernel ranges between task {i0} and task {i1}"
  if posFps[i0]!.extProducerTask != some paIdx || posFps[i1]!.extProducerTask != some paIdx then
    throw s!"testDisjointSameProdInterveningWriteKeepLive: expected matching extProducerTask=some {paIdx}"
  if !posFps[i0]!.scratchKernelKeepLive then
    throw s!"testDisjointSameProdInterveningWriteKeepLive: positive control expected keepLive=true on task {i0}"
  -- Negative tamper: clearing `mm1.keepLive` to 0 MUST be rejected despite `tiny` overlapping `mm1`
  let (badHwx, badInfo) ← clearChunkSlotKeepLive posHwx posInfo i0 0
  expectErrContains "s5-verify-disjoint-sameProd-intervening-write-keepLive" "clears keepLive"
    (verifyHwxTasksWithFootprints badHwx badInfo true)

/-- Test 9 (P1 disjoint-slice shared-producer + shifted `extProducerTask` bypass):
    Same disjoint-slice program as Test 8 (`paIdx` writes `[paOff, paOff+256)`, `mm1` reads
    `[paOff, paOff+128)` with `extProducerTask = some paIdx`, `tiny` writes `[paOff, paOff+128)`
    with `waitPe22 | waitNe5`), EXCEPT `mm2` reads `[paOff+128, paOff+256)` with
    `extProducerTask` shifted to `some wIdx` (so `sameProd = false` AND `overlaps = false`,
    yet `mm1` and `mm2` both read live bytes from shared scratch writer `paIdx`).
    Must PASS with `mm1.keepLive = 1` (positive control) and FAIL with `"keepLive"`
    when `mm1.keepLive` is cleared to `0`. -/
private def testDisjointSharedProducerShiftedExtProdKeepLive : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[
      (0, "a", mkTy3D 1 4 6),
      (1, "a1", mkTy3D 1 2 6),
      (2, "b", mkTy3D 1 6 5)
    ]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy3D 1 4 6)] },
      { name := "p1", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy3D 1 2 6)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[4, 2], outputs := #[(5, mkTy3D 1 2 5)] },
      { name := "tiny", op := .elemUnary .abs, inputs := #[1], outputs := #[(6, mkTy3D 1 2 6)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[4, 2], outputs := #[(7, mkTy3D 1 2 5)] },
      { name := "useTiny", op := .elemUnary .abs, inputs := #[6], outputs := #[(8, mkTy3D 1 2 6)] },
      { name := "usePa", op := .elemUnary .abs, inputs := #[3], outputs := #[(9, mkTy3D 1 4 6)] }
    ]
    outputs := #[5, 7, 8, 9]
  }
  let cm ← compileDram g
  let (_, baseFps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:baseFps.size] do
    if baseFps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 2 then
    throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: expected 2 neMatmul tasks, got {mmIdxs.size}"
  let i0 := mmIdxs[0]!
  let i1 := mmIdxs[1]!
  let mut paInfo? : Option (Nat × Nat × Nat) := none
  for t in [:i0] do
    if paInfo?.isNone then
      if let some a := baseFps[t]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 256) then
        paInfo? := some (t, a.lo, a.hi)
  let some (paIdx, paLo, paHi) := paInfo?
    | throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: missing 256-byte scratch writer before task {i0}"
  let paOff := paLo.toUInt32
  let mut tinyW? : Option (Nat × Nat × Nat) := none
  for w in [i0 + 1 : i1] do
    if tinyW?.isNone then
      if let some a := baseFps[w]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 128) then
        tinyW? := some (w, a.lo, a.hi)
  let some (wIdx, tinyLo, tinyHi) := tinyW?
    | throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: missing 128-byte scratch writer between tasks {i0} and {i1}"
  let mut curHwx := cm.hwx
  let mut curInfo := cm.info
  -- Retarget `mm1` (`i0`) to read `[paOff, paOff + 128)` with `extProducerTask = paIdx`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i0 regKernelBaseLo (fun _ => paOff)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i0 paIdx
  -- Retarget `mm2` (`i1`) to read `[paOff + 128, paOff + 256)` with SHIFTED `extProducerTask = wIdx`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i1 regKernelBaseLo (fun _ => paOff + 128)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i1 wIdx
  -- Retarget `tiny` (`wIdx`) to write `[paOff, paOff + 128)` with `waitPe22 | waitNe5`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regResBaseLo (fun _ => paOff)
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22 ||| cfgBitWaitNe5)
  -- Retarget later readers of `tiny` and refresh later readers of `pa`
  for u in [wIdx + 1 : baseFps.size] do
    if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == tinyLo && a.hi == tinyHi) then
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1BaseLo (fun _ => paOff)
    else if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == paLo && a.hi == paHi) then
      let newDist := u - 1 - wIdx
      (curHwx, curInfo) ← patchSrcDepDist curHwx curInfo u regSrc1Dep "src1Dep" newDist
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22)
  let (posHwx, posInfo) := (curHwx, curInfo)
  -- Positive control: with `mm1.keepLive = 1`, all verifier phases must accept
  let (_, posFps) ← verifyHwxTasksWithFootprints posHwx posInfo true
  let k0 := posFps[i0]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let k1 := posFps[i1]!.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
  let overlaps := k0.any fun a => k1.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
  if overlaps then
    throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: expected disjoint kernel ranges between task {i0} and task {i1}"
  if posFps[i0]!.extProducerTask != some paIdx || posFps[i1]!.extProducerTask != some wIdx then
    throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: expected shifted extProducerTask ({paIdx}, {wIdx}), got ({repr posFps[i0]!.extProducerTask}, {repr posFps[i1]!.extProducerTask})"
  if !posFps[i0]!.scratchKernelKeepLive then
    throw s!"testDisjointSharedProducerShiftedExtProdKeepLive: positive control expected keepLive=true on task {i0}"
  -- Negative tamper: clearing `mm1.keepLive` to 0 MUST be rejected via shared live scratch writer `paIdx`
  let (badHwx, badInfo) ← clearChunkSlotKeepLive posHwx posInfo i0 0
  expectErrContains "s5-verify-disjoint-shared-producer-shifted-extProd-keepLive"
    "reading live bytes from shared scratch writer"
    (verifyHwxTasksWithFootprints badHwx badInfo true)

/-- Test 10 (P1 multi-access BAR 3 scratch producer + shifted `extProducerTask` bypass):
    Task `pIdx` is a multi-batch strided `neMatmul` (`B = 2, M = 2, N = 2, outNSt = 256 > 128`)
    that emits TWO SEPARATE disjoint `resDma` scratch write entries:
    `c0 = [padLo, padLo + 128)` and `c1 = [padLo + 256, padLo + 384)`.
    - `mm1` (`i0`, `extProducerTask = some pIdx`) reads `c0`.
    - `tiny` (`wIdx`, `i0 < wIdx < i1`) sets `waitNe5` (establishing `hb pIdx wIdx` and `hb i0 wIdx`).
    - `mm2` (`i1`, shifted `extProducerTask = some wIdx`) reads `c1` (disjoint from `c0`!).
    Must PASS with `mm1.keepLive = 1` (positive control, and confirms `pIdx` emitted 2 separate
    disjoint BAR 3 scratch `resDma` entries) and FAIL with `"reading live bytes from shared scratch writer"`
    when `mm1.keepLive` is cleared to `0`. -/
private def testMultiAccessSharedProducerShiftedExtProdKeepLive : Except String Unit := do
  let g : SSAGraph CoreOp := {
    target := .h16
    inputs := #[
      (0, "a", mkTy3D 2 2 2),
      (1, "x1", mkTy3D 1 2 2),
      (2, "big", mkTy3D 2 4 2)
    ]
    nodes := #[
      { name := "pad", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy3D 2 4 2)] },
      { name := "mmP", op := .matmul false false 0x3c00, inputs := #[0, 0], outputs := #[(4, mkTy3D 2 2 2)] },
      { name := "p1", op := .elemUnary .abs, inputs := #[1], outputs := #[(5, mkTy3D 1 2 2)] },
      { name := "mm1", op := .matmul false false 0x3c00, inputs := #[5, 1], outputs := #[(6, mkTy3D 1 2 2)] },
      { name := "tiny", op := .elemUnary .abs, inputs := #[1], outputs := #[(7, mkTy3D 1 2 2)] },
      { name := "mm2", op := .matmul false false 0x3c00, inputs := #[5, 1], outputs := #[(8, mkTy3D 1 2 2)] },
      { name := "useTiny", op := .elemUnary .abs, inputs := #[7], outputs := #[(9, mkTy3D 1 2 2)] },
      { name := "useP", op := .elemUnary .abs, inputs := #[4], outputs := #[(10, mkTy3D 2 2 2)] },
      { name := "usePad", op := .elemUnary .abs, inputs := #[3], outputs := #[(11, mkTy3D 2 4 2)] }
    ]
    outputs := #[6, 8, 9, 10, 11]
  }
  let cm ← compileDram g
  let (_, baseFps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let mut mmIdxs : Array Nat := #[]
  for i in [:baseFps.size] do
    if baseFps[i]!.kind == .neMatmul then
      mmIdxs := mmIdxs.push i
  if mmIdxs.size != 3 then
    throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: expected 3 neMatmul tasks, got {mmIdxs.size}"
  let pIdx := mmIdxs[0]!
  let i0 := mmIdxs[1]!
  let i1 := mmIdxs[2]!
  -- Locate `pad` (512-byte scratch writer before `pIdx`)
  let mut padInfo? : Option (Nat × Nat × Nat) := none
  for t in [:pIdx] do
    if padInfo?.isNone && baseFps[t]!.kind == .peOp then
      if let some a := baseFps[t]!.dramAccesses.find? (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 512) then
        padInfo? := some (t, a.lo, a.hi)
  let some (_, padLo, padHi) := padInfo?
    | throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: missing 512-byte scratch writer before task {pIdx}"
  let padOff := padLo.toUInt32
  -- Locate `mmP`'s original BAR 3 scratch write `[origPLo, origPHi)`
  let some origPW := baseFps[pIdx]!.dramAccesses.find? (fun a =>
      a.resource == .scratch && a.port == .resDma && a.isWrite)
    | throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: missing scratch resDma write on task {pIdx}"
  let origPLo := origPW.lo
  let origPHi := origPW.hi
  -- Locate `tiny` (PE scratch writer in `(i0, i1)` reading external `x1`)
  let mut tinyIdx? : Option Nat := none
  for w in [i0 + 1 : i1] do
    if tinyIdx?.isNone && baseFps[w]!.kind == .peOp &&
       !(baseFps[w]!.dramAccesses.any fun a => a.resource == .scratch && !a.isWrite) then
      if baseFps[w]!.dramAccesses.any (fun a =>
          a.resource == .scratch && a.port == .resDma && a.isWrite && a.hi - a.lo == 128) then
        tinyIdx? := some w
  let some wIdx := tinyIdx?
    | throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: missing 128-byte PE scratch writer between tasks {i0} and {i1}"
  let mut curHwx := cm.hwx
  let mut curInfo := cm.info
  -- Retarget `mmP` (`pIdx`) to write two separate disjoint scratch intervals `[padOff, padOff+128)` and `[padOff+256, padOff+384)`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo pIdx regResBaseLo (fun _ => padOff)
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo pIdx regResDmaNStride (fun _ => 256)
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo pIdx regSrc1Cfg (fun orig => orig ||| cfgBitWaitPe22)
  -- Retarget `mm1` (`i0`) to read `c0 = [padOff, padOff+128)` with `extProducerTask = pIdx` and `waitNe5`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i0 regKernelBaseLo (fun _ => padOff)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i0 pIdx
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i0 regSrc1Cfg (fun orig => orig ||| cfgBitWaitNe5)
  -- Give `tiny` (`wIdx`) `waitNe5` so `hb pIdx i0` + `hb i0 wIdx` => `hb pIdx wIdx`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo wIdx regSrc1Cfg (fun orig => orig ||| cfgBitWaitNe5)
  -- Retarget `mm2` (`i1`) to read `c1 = [padOff+256, padOff+384)` with SHIFTED `extProducerTask = wIdx`
  (curHwx, curInfo) ← patchRegU32 curHwx curInfo i1 regKernelBaseLo (fun _ => padOff + 256)
  (curHwx, curInfo) ← patchExtProducerTask curHwx curInfo i1 wIdx
  -- Retarget later `useP` (`[origPLo, origPHi)`) to `padOff`, and refresh `usePad` (`[padLo, padHi)`) for multi-batch writer `pIdx`
  for u in [pIdx + 1 : baseFps.size] do
    if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == origPLo && a.hi == origPHi) then
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1BaseLo (fun _ => padOff)
    else if baseFps[u]!.dramAccesses.any (fun a =>
        a.resource == .scratch && !a.isWrite && a.port == .src1Dma && a.lo == padLo && a.hi == padHi) then
      let newDist := u - 1 - pIdx
      (curHwx, curInfo) ← patchSrcDep curHwx curInfo u regSrc1Dep "src1Dep" 1 newDist
      (curHwx, curInfo) ← patchRegU32 curHwx curInfo u regSrc1Cfg (fun orig => orig ||| cfgBitWaitNe5 ||| cfgBitWaitPe22)
  let (posHwx, posInfo) := (curHwx, curInfo)
  -- Positive control: with `mm1.keepLive = 1`, all verifier phases must accept
  let (_, posFps) ← verifyHwxTasksWithFootprints posHwx posInfo true
  let pWrites := posFps[pIdx]!.dramAccesses.filter fun c =>
    c.resource == .scratch && c.port == .resDma && c.isWrite
  if pWrites.size != 2 then
    throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: expected 2 disjoint scratch resDma writes on task {pIdx}, got {pWrites.size}"
  if vIntervalsOverlap pWrites[0]!.lo pWrites[0]!.hi pWrites[1]!.lo pWrites[1]!.hi then
    throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: expected disjoint writes on task {pIdx}"
  if posFps[i0]!.extProducerTask != some pIdx || posFps[i1]!.extProducerTask != some wIdx then
    throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: expected shifted extProducerTask ({pIdx}, {wIdx})"
  if !posFps[i0]!.scratchKernelKeepLive then
    throw s!"testMultiAccessSharedProducerShiftedExtProdKeepLive: positive control expected keepLive=true on task {i0}"
  -- Negative tamper: clearing `mm1.keepLive` to 0 MUST be rejected by per-task Clause 3
  let (badHwx, badInfo) ← clearChunkSlotKeepLive posHwx posInfo i0 0
  expectErrContains "s5-verify-multi-access-shared-producer-shifted-extProd-keepLive"
    "reading live bytes from shared scratch writer"
    (verifyHwxTasksWithFootprints badHwx badInfo true)

private def mkScratchWriteFp (idx lo hi : Nat) (cov : WriteCoverage) : VerifiedTaskFootprint :=
  {
    taskIndex := idx
    kind := .peOp
    engine := .pe
    isNeCompute := false
    l2Accesses := #[]
    dramAccesses := #[{
      resource := .scratch
      lo := lo
      hi := hi
      isWrite := true
      port := .resDma
      coverage := cov
    }]
    sync := { src1WaitNe5 := idx > 0, src1WaitPe22 := idx > 0 }
  }

private def mkScratchKernelMatmulFp (idx lo hi : Nat) (keepLive : Bool) (extProd : Nat) :
    VerifiedTaskFootprint :=
  {
    taskIndex := idx
    kind := .neMatmul
    engine := .ne
    isNeCompute := true
    extProducerTask := some extProd
    scratchKernelKeepLive := keepLive
    l2Accesses := #[]
    dramAccesses := #[{
      resource := .scratch
      lo := lo
      hi := hi
      isWrite := false
      port := .kernel
      coverage := .sparse
    }]
    sync := { src1WaitNe5 := idx > 0, src1WaitPe22 := idx > 0 }
  }

/-- Test 11: Periodic write hole counterexample (distinct producers -> accepted),
    plus direct edge-case checks on `writeSuppliesLiveBytes`.
    - Task 0: dense write `[128, 192)`
    - Task 1: dense write `[0, 64)`
    - Task 2: periodic write covering `[0, 64)` and `[256, 320)` (`lo = 0, hi = 320`)
    - Task 3 (`i`, `keepLive = false`, `extProducerTask = some 2`): reads `[0, 64)`
    - Task 4: dense write `[192, 256)`
    - Task 5 (`j`, `extProducerTask = some 4`): reads `[128, 256)`
    Task 2 never wrote `[128, 256)`, so Task 3 clearing `keepLive` must be accepted. -/
private def testPeriodicKeepLiveHoleCounterexample : Except String Unit := do
  let fps : Array VerifiedTaskFootprint := #[
    mkScratchWriteFp 0 128 192 (.dense 128 192),
    mkScratchWriteFp 1 0 64 (.dense 0 64),
    mkScratchWriteFp 2 0 320 (.periodic 0 64 2 256),
    mkScratchKernelMatmulFp 3 0 64 false 2,
    mkScratchWriteFp 4 192 256 (.dense 192 256),
    mkScratchKernelMatmulFp 5 128 256 false 4
  ]
  verifyProgramHazards fps
  -- Direct boundary checks on `writeSuppliesLiveBytes`
  let mkWr (lo hi : Nat) (cov : WriteCoverage) : VerifiedDramAccess :=
    { resource := .scratch, lo := lo, hi := hi, isWrite := true, port := .resDma, coverage := cov }
  if writeSuppliesLiveBytes (mkWr 0 320 (.periodic 0 0 2 256)) 0 64 [] then
    throw "writeSuppliesLiveBytes: innerLen=0 must return false"
  if writeSuppliesLiveBytes (mkWr 0 320 (.periodic 0 64 0 256)) 0 64 [] then
    throw "writeSuppliesLiveBytes: outerCount=0 must return false"
  if !writeSuppliesLiveBytes (mkWr 64 128 (.periodic 64 64 3 0)) 64 128 [] then
    throw "writeSuppliesLiveBytes: outerStride=0 should match [start, start+innerLen)"
  if writeSuppliesLiveBytes (mkWr 64 128 (.periodic 64 64 3 0)) 128 192 [] then
    throw "writeSuppliesLiveBytes: outerStride=0 must not match past start+innerLen"
  if !writeSuppliesLiveBytes (mkWr 0 192 (.periodic 0 128 2 64)) 64 128 [] then
    throw "writeSuppliesLiveBytes: innerLen >= outerStride should treat union as contiguous"
  if writeSuppliesLiveBytes (mkWr 128 448 (.periodic 128 64 2 256)) 0 128 [] then
    throw "writeSuppliesLiveBytes: readHi <= start must return false"
  if !writeSuppliesLiveBytes (mkWr 0 320 .sparse) 128 192 [] then
    throw "writeSuppliesLiveBytes: sparse must fall back conservatively to [c.lo, c.hi)"

/-- Test 12: Symmetric periodic write hole case (reader `i` reads a hole of a periodic write
    while reader `j` reads a live stripe -> accepted). -/
private def testPeriodicKeepLiveSymmetricHole : Except String Unit := do
  let fps : Array VerifiedTaskFootprint := #[
    mkScratchWriteFp 0 128 192 (.dense 128 192),
    mkScratchWriteFp 1 256 320 (.dense 256 320),
    mkScratchWriteFp 2 0 320 (.periodic 0 64 2 256),
    mkScratchWriteFp 3 192 256 (.dense 192 256),
    mkScratchKernelMatmulFp 4 128 256 false 3,
    mkScratchKernelMatmulFp 5 256 320 false 2
  ]
  verifyProgramHazards fps

/-- Test 13: True positive with periodic write: reader `i` reads stripe 0 `[0, 64)` and
    reader `j` reads stripe 1 `[256, 320)` with no intervening overwrite of `[256, 320)`
    (and shifted `extProducerTask`) -> accepted when `keepLive = true`, rejected when `false`. -/
private def testPeriodicKeepLiveSharedLiveStripesRejected : Except String Unit := do
  let mkProg (keepLive : Bool) : Array VerifiedTaskFootprint := #[
    mkScratchWriteFp 0 0 64 (.dense 0 64),
    mkScratchWriteFp 1 256 320 (.dense 256 320),
    mkScratchWriteFp 2 0 320 (.periodic 0 64 2 256),
    mkScratchKernelMatmulFp 3 0 64 keepLive 2,
    mkScratchWriteFp 4 128 192 (.dense 128 192),
    mkScratchKernelMatmulFp 5 256 320 false 4
  ]
  verifyProgramHazards (mkProg true)
  expectErrContains "s5-verify-periodic-shared-live-stripes-keepLive"
    "reading live bytes from shared scratch writer"
    (verifyProgramHazards (mkProg false))

/-- Test 14: Overwritten periodic stripe case: reader `j` reads `[128, 320)` overlapping
    stripe 1 `[256, 320)` and hole `[128, 192)`, while an intervening dense write `[192, 320)`
    covers stripe 1 `[256, 320)` and leaves the hole `[128, 192)` uncovered -> accepted. -/
private def testPeriodicKeepLiveOverwrittenStripeAccepted : Except String Unit := do
  let fps : Array VerifiedTaskFootprint := #[
    mkScratchWriteFp 0 128 192 (.dense 128 192),
    mkScratchWriteFp 1 0 64 (.dense 0 64),
    mkScratchWriteFp 2 0 320 (.periodic 0 64 2 256),
    mkScratchKernelMatmulFp 3 0 64 false 2,
    mkScratchWriteFp 4 192 320 (.dense 192 320),
    mkScratchKernelMatmulFp 5 128 320 false 4
  ]
  verifyProgramHazards fps

public def runVerifyS5HardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  let tasks : Array (Unit → TestResult) := #[
    fun () => checkOk "s5-tcb-verify: stale src1DepDist (p > i-1-d and d >= i) rejected directly by verifyHwxTasksWithFootprints"
      testStaleSrc1DepDist,
    fun () => checkOk "s5-tcb-verify: stale src2DepDist (p > i-1-d and d >= i) rejected directly by verifyHwxTasksWithFootprints"
      testStaleSrc2DepDist,
    fun () => checkOk "s5-tcb-verify: vDecodeSrcDep rejects non-zero depDist on taskId=0/depKind=0 and depDist >= taskId on non-scratch depKind!=0"
      testVDecodeSrcDepNonZeroDist,
    fun () => checkOk "s5-tcb-verify: cleared keepLive=0 (slot 0 and mixed slot 2) rejected on overlapping BAR 3 scratch-kernel neMatmul"
      testClearedKeepLiveOverlapping,
    fun () => checkOk "s5-tcb-verify: cleared keepLive=0 rejected on multi-slice disjoint BAR 3 scratch-kernel neMatmul sharing extProducerTask"
      testClearedKeepLiveSameProducerDisjoint,
    fun () => checkOk "s5-tcb-verify: positive keepLive=0 accepted with no later reader or with full dense intervening BAR 3 scratch overwrite"
      testKeepLiveZeroAccepted,
    fun () => checkOk "s5-tcb-verify: P1 partial 64-byte overwrite + shifted extProducerTask bypass with keepLive=0 rejected"
      testPartialOverwriteShiftedExtProdKeepLive,
    fun () => checkOk "s5-tcb-verify: P1 disjoint-slice sameProd with intervening 128-byte write overlapping slice 0 and keepLive=0 rejected"
      testDisjointSameProdInterveningWriteKeepLive,
    fun () => checkOk "s5-tcb-verify: P1 disjoint-slice shared-producer + shifted extProducerTask bypass with keepLive=0 rejected"
      testDisjointSharedProducerShiftedExtProdKeepLive,
    fun () => checkOk "s5-tcb-verify: P1 multi-access BAR 3 scratch producer (multi-batch strided neMatmul) + shifted extProducerTask bypass with keepLive=0 rejected"
      testMultiAccessSharedProducerShiftedExtProdKeepLive,
    fun () => checkOk "s5-tcb-verify: periodic write hole counterexample (reader j in [128,256) hole with distinct producers) accepted"
      testPeriodicKeepLiveHoleCounterexample,
    fun () => checkOk "s5-tcb-verify: periodic write symmetric hole (reader i in [128,256) hole, reader j on live stripe) accepted"
      testPeriodicKeepLiveSymmetricHole,
    fun () => checkOk "s5-tcb-verify: periodic write shared live stripes (reader i on [0,64), reader j on [256,320)) rejected when keepLive=0"
      testPeriodicKeepLiveSharedLiveStripesRejected,
    fun () => checkOk "s5-tcb-verify: periodic write overwritten stripe (intervening [192,320) covers stripe 1 while leaving [128,192) hole uncovered) accepted"
      testPeriodicKeepLiveOverwrittenStripeAccepted
  ]
  runTasks parallel tasks

end VerifyS5HardeningTests
