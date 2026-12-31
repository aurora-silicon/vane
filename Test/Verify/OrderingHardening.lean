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
open Vane.Tiling
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit

namespace VerifyOrderingHardeningTests

private def expectErrContains {α : Type} (label : String) (needles : List String)
    (res : Except String α) : Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needles}, but succeeded"
  | .error msg => do
    for needle in needles do
      if (msg.splitOn needle).length <= 1 then
        throw s!"{label}: expected error containing {repr needle}, got {repr msg}"
    pure ()

private def mkF16Bytes (count : Nat) (word : UInt16) : ByteArray := Id.run do
  let lo : UInt8 := (word &&& 0xff).toUInt8
  let hi : UInt8 := (word >>> 8).toUInt8
  let mut out := ByteArray.emptyWithCapacity (count * 2)
  for _ in [:count] do
    out := out.push lo |>.push hi
  return out

private def mkSrcDepWord (name : String) (code taskId depDist depKind : UInt32) : Except String UInt32 :=
  encodeWord (srcDepMultiLayout name) #[
    ("code", code), ("task", taskId), ("depDist", depDist), ("depKind", depKind)
  ]

private def mkConv1x1Op (cin cout : Nat) : AneOp :=
  .neConv 1 1 1 1 .same .dense cin cout (.fp16 (mkF16Bytes (cout * cin) 0x3800)) none .none

private def mkConv3x3Op (cin cout : Nat) : AneOp :=
  .neConv 3 3 1 1 .same .dense cin cout (.fp16 (mkF16Bytes (cout * cin * 9) 0x3400)) none .none

private def mkReluCopyOp : AneOp :=
  .neAct (.act .relu) none 0

private def mkDmaViewHSliceOp (c hIn hStart hOut w : Nat) : AneOp :=
  let inSh : Shape4D := { n := 1, c := c, h := hIn, w := w }
  let outSh : Shape4D := { n := 1, c := c, h := hOut, w := w }
  let rowBytes := alignUp (2 * w) 64
  let inPlaneBytes := hIn * rowBytes
  let outPlaneBytes := hOut * rowBytes
  let desc : DmaViewSpec := {
    inShape := inSh
    outShape := outSh
    srcBaseOff := hStart * rowBytes
    srcStrides := #[0, inPlaneBytes, rowBytes, 2]
    dstStrides := #[0, outPlaneBytes, rowBytes, 2]
    aliasable := false
  }
  .dmaView desc "slice"

/-- Exact 3-task non-adjacent `NE(0, conv1x1) -> PE(1, abs) -> NE compute(2, neMatmul)` DRAM graph:
    Task 2's `src1Dma` reads Task 0 (`c0`) across intervening PE Task 1 (`p1`, which feeds `kernel`). -/
private def mkNePeNeMatmul3TaskProg (target : Target) : AneProgram :=
  let sh : Shape4D := { n := 1, c := 16, h := 1, w := 16 }
  let ty := shape4DToTensorType sh
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "c0", op := mkConv1x1Op 16 16, inputs := #[0], outputs := #[(1, ty)] },
        { name := "p1", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
        { name := "mm2", op := .neMatmul 1 16 16 16 false false 0x3c00, inputs := #[2, 1], outputs := #[(3, ty)] }
      ]
      outputs := #[3]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .dram
    nodeMeta := #[
      { logicalId := "c0", outPlacement := some .dram },
      { logicalId := "p1", outPlacement := some .dram },
      { logicalId := "mm2", outPlacement := some .dram }
    ]
  }

/-- 4-task non-adjacent `NE(0, conv1x1) -> PE(1, abs) -> NE compute(2, conv1x1) -> PE(3, add)` DRAM graph
    where Task 2's `src1Dma` reads Task 0's DRAM scratch output across independent PE Task 1. -/
private def mkNePeNeConvProg (target : Target) : AneProgram :=
  let sh : Shape4D := { n := 1, c := 16, h := 8, w := 16 }
  let ty := shape4DToTensorType sh
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "c0", op := mkConv1x1Op 16 16, inputs := #[0], outputs := #[(1, ty)] },
        { name := "p1", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
        { name := "c2", op := mkConv1x1Op 16 16, inputs := #[1], outputs := #[(3, ty)] },
        { name := "add3", op := .pe (.binary .add false) none, inputs := #[3, 2], outputs := #[(4, ty)] }
      ]
      outputs := #[4]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .dram
    nodeMeta := #[
      { logicalId := "c0", outPlacement := some .dram },
      { logicalId := "p1", outPlacement := some .dram },
      { logicalId := "c2", outPlacement := some .dram },
      { logicalId := "add3", outPlacement := some .dram }
    ]
  }

/-- 2-task adjacent `NE(0, conv3x3) -> NE compute(1, conv1x1)` DRAM graph (M4 `dk=2/d=0` tail-tear shape). -/
private def mkAdjNeComputeProg (target : Target) : AneProgram :=
  let sh : Shape4D := { n := 1, c := 16, h := 8, w := 16 }
  let ty := shape4DToTensorType sh
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "c0", op := mkConv3x3Op 16 16, inputs := #[0], outputs := #[(1, ty)] },
        { name := "c1", op := mkConv1x1Op 16 16, inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .dram
    nodeMeta := #[
      { logicalId := "c0", outPlacement := some .dram },
      { logicalId := "c1", outPlacement := some .dram }
    ]
  }

/-- 2-task adjacent `NE(0, dmaView multi-tile) -> NE(1, dmaView slice)` DRAM graph. -/
private def mkAdjNeDmaViewProg (target : Target) : AneProgram :=
  let inSh : Shape4D := { n := 1, c := 16, h := 300, w := 32 }
  let outSh : Shape4D := { n := 1, c := 16, h := 96, w := 32 }
  let inTy := shape4DToTensorType inSh
  let outTy := shape4DToTensorType outSh
  {
    graph := {
      target := target
      inputs := #[(0, "x", inTy)]
      nodes := #[
        { name := "v0", op := mkDmaViewHSliceOp 16 300 0 300 32, inputs := #[0], outputs := #[(1, inTy)] },
        { name := "v1", op := mkDmaViewHSliceOp 16 300 204 96 32, inputs := #[1], outputs := #[(2, outTy)] }
      ]
      outputs := #[2]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .dram
    nodeMeta := #[
      { logicalId := "v0", outPlacement := some .dram },
      { logicalId := "v1", outPlacement := some .dram }
    ]
  }

/-- 4-task non-adjacent `NE(0, dmaView) -> PE(1, abs) -> NE(2, dmaView) -> PE(3, add)` DRAM graph
    where Task 2 (`NE dmaView`) reads Task 0's DRAM scratch output across independent PE Task 1. -/
private def mkNePeNeDmaViewProg (target : Target) : AneProgram :=
  let sh : Shape4D := { n := 1, c := 16, h := 8, w := 16 }
  let ty := shape4DToTensorType sh
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "v0", op := mkDmaViewHSliceOp 16 8 0 8 16, inputs := #[0], outputs := #[(1, ty)] },
        { name := "p1", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
        { name := "v2", op := mkDmaViewHSliceOp 16 8 0 8 16, inputs := #[1], outputs := #[(3, ty)] },
        { name := "add3", op := .pe (.binary .add false) none, inputs := #[3, 2], outputs := #[(4, ty)] }
      ]
      outputs := #[4]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .dram
    nodeMeta := #[
      { logicalId := "v0", outPlacement := some .dram },
      { logicalId := "p1", outPlacement := some .dram },
      { logicalId := "v2", outPlacement := some .dram },
      { logicalId := "add3", outPlacement := some .dram }
    ]
  }

/-- 2-task NE -> NE L2 RAW graph (Task 0 writes `resL2`, Task 1 reads `src1L2`). -/
private def mkNeNeL2Prog (target : Target) (op0 op1 : AneOp) : AneProgram :=
  let sh : Shape4D := { n := 1, c := 16, h := 8, w := 16 }
  let ty := shape4DToTensorType sh
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "t0", op := op0, inputs := #[0], outputs := #[(1, ty)] },
        { name := "t1", op := op1, inputs := #[1], outputs := #[(2, ty)] }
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

/-- Bug #1a: Compile non-adjacent `NE -> PE -> NE` (`src1Dma`), verify emitted safe sync words
    (`T1` chains `w5`, `T2` sets `depKind=1, depDist=0`), and reject all 4 unsafe tamper patterns:
    - `w5 + depKind=2/depDist=1` with non-waiting intervening PE,
    - `w5 + depKind=1/depDist=1` with non-waiting intervening PE,
    - `w5 + depKind=1/depDist=0` with non-waiting intervening PE (broken `hbEq 0 1`),
    - `w5 + depKind=2/depDist=0` even WITH intervening PE `w5` intact. -/
private def checkNonAdjNePeNe (target : Target) (label : String)
    (prog : AneProgram) (expectedTasks : Nat) : Except String Unit := do
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != expectedTasks || fps.size != expectedTasks then
    throw s!"{label} ({target.name}): expected {expectedTasks} tasks, got {fps.size}"
  if fps[0]!.engine != .ne || fps[1]!.engine != .pe || fps[2]!.engine != .ne then
    throw s!"{label} ({target.name}): unexpected engines"
  -- Verify safe sync words emitted by compileAneProgram
  if !fps[1]!.sync.src1WaitNe5 then
    throw s!"{label} ({target.name}): expected intervening PE task 1 to chain src1WaitNe5"
  if fps[2]!.sync.src1DepKind != 1 || fps[2]!.sync.src1DepDist != 0 then
    throw s!"{label} ({target.name}): expected NE task 2 src1Dep=(1,0), got ({fps[2]!.sync.src1DepKind},{fps[2]!.sync.src1DepDist})"
  let fP1Cfg ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Cfg
  let fP1S1 ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Base
  let fP1Res ← findTaskRegOffset cm.hwx cm.info 1 regResBase
  let fC2Cfg ← findTaskRegOffset cm.hwx cm.info 2 regSrc1Cfg
  let fC2S1 ← findTaskRegOffset cm.hwx cm.info 2 regSrc1Base
  let fC2Dep ← findTaskRegOffset cm.hwx cm.info 2 regSrc1Dep
  let wP1Cfg ← readU32LE cm.hwx fP1Cfg
  let wP1S1 ← readU32LE cm.hwx fP1S1
  let wP1Res ← readU32LE cm.hwx fP1Res
  let wC2Cfg ← readU32LE cm.hwx fC2Cfg
  let wC2S1 ← readU32LE cm.hwx fC2S1
  let wC2Dep ← readU32LE cm.hwx fC2Dep
  let c2Code := wC2Dep &&& 0xff
  if (wP1Cfg &&& cfgBitWaitNe5) == 0 then
    throw s!"{label} ({target.name}): task 1 0x4104 missing bit 5: {toHex wP1Cfg.toNat}"
  let dk2 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wC2Dep "depKind"
  let dd2 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wC2Dep "depDist"
  if dk2 != 1 || dd2 != 0 then
    throw s!"{label} ({target.name}): task 2 0x4d00 expected (1,0), got ({dk2},{dd2})"
  -- Helper: isolate DRAM RAW (0 -> 2) by shifting Task 1 & Task 2 L2 staging disjoint,
  -- optionally clearing Task 1's w5, setting w5 on Task 2, and patching Task 2's 0x4d00.
  let mkBad (dk dd : UInt32) (clearT1Wait : Bool := true) : Except String (ByteArray × HwxInfo) := do
    let wBadDep ← mkSrcDepWord "src1Dep" c2Code 2 dd dk
    let h1 ← if clearT1Wait then putU32LE cm.hwx fP1Cfg (wP1Cfg &&& (~~~cfgBitWaitNe5)) else pure cm.hwx
    let h2 ← putU32LE h1 fP1S1 (wP1S1 + 0x40000)
    let h3 ← putU32LE h2 fP1Res (wP1Res + 0x60000)
    let h4 ← putU32LE h3 fC2Cfg (wC2Cfg ||| cfgBitWaitNe5)
    let h5 ← putU32LE h4 fC2S1 (wC2S1 + 0x80000)
    let h6 ← putU32LE h5 fC2Dep wBadDep
    let badInfo ← validateHwx h6
    pure (h6, badInfo)
  -- Neg 1a: w5 + depKind=2, depDist=1 (exact old buggy compiler output) MUST be rejected
  let (badHwx1, badInfo1) ← mkBad 2 1
  expectErrContains s!"{label} neg dk=2/d=1 ({target.name})"
    ["S5 DRAM hazard", "[srcReadNE]"]
    (verifyHwxTasks badHwx1 badInfo1 (requireKnownTask := true))
  -- Neg 1b: w5 + depKind=1, depDist=1 (measured 14/60 H16, 0/60 H17 failure) MUST be rejected
  let (badHwx2, badInfo2) ← mkBad 1 1
  expectErrContains s!"{label} neg dk=1/d=1 ({target.name})"
    ["S5 DRAM hazard", "[srcReadNE]"]
    (verifyHwxTasks badHwx2 badInfo2 (requireKnownTask := true))
  -- Neg 1c: w5 + depKind=1, depDist=0 WITHOUT T1 waiting on T0 (broken hbEq 0 1) MUST be rejected
  let (badHwx3, badInfo3) ← mkBad 1 0
  expectErrContains s!"{label} neg dk=1/d=0 no-T1-wait ({target.name})"
    ["S5 DRAM hazard", "[srcReadNE]"]
    (verifyHwxTasks badHwx3 badInfo3 (requireKnownTask := true))
  -- Neg 1d: w5 + depKind=2, depDist=0 EVEN WITH T1 waiting on T0 MUST be rejected
  let (badHwx4, badInfo4) ← mkBad 2 0 (clearT1Wait := false)
  expectErrContains s!"{label} neg dk=2/d=0 with-T1-wait ({target.name})"
    ["S5 DRAM hazard", "[srcReadNE]"]
    (verifyHwxTasks badHwx4 badInfo4 (requireKnownTask := true))
  pure ()

/-- Bug #1b: Adjacent `NE -> NE` `src1Dma` (both NE compute and NE dmaView):
    - compiler emits `depKind=1, depDist=0` + `w5` and passes `verifyHwxTasks`;
    - tampering to `depKind=2, depDist=0` with `w5` intact is REJECTED
      both with isolated DRAM (`[srcReadNE]`) and in-place (`S5`);
    - restoring `depKind=1, depDist=0` on the isolated-L2 binary is ACCEPTED. -/
private def checkAdjNeSrc1Barrier (target : Target) (label : String) (prog : AneProgram) :
    Except String Unit := do
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != 2 || fps.size != 2 then
    throw s!"{label} ({target.name}): expected 2 tasks, got {fps.size}"
  if fps[0]!.engine != .ne || fps[1]!.engine != .ne then
    throw s!"{label} ({target.name}): expected NE->NE tasks"
  if fps[1]!.sync.src1DepKind != 1 || fps[1]!.sync.src1DepDist != 0 then
    throw s!"{label} ({target.name}): expected NE task 1 depKind=1, depDist=0, got ({fps[1]!.sync.src1DepKind},{fps[1]!.sync.src1DepDist})"
  if !fps[1]!.sync.src1WaitNe5 then
    throw s!"{label} ({target.name}): expected task 1 src1WaitNe5 = true"
  let fC1S1 ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Base
  let fC1Dep ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Dep
  let wC1S1 ← readU32LE cm.hwx fC1S1
  let wC1Dep ← readU32LE cm.hwx fC1Dep
  let c1Code := wC1Dep &&& 0xff
  let wBadDep ← mkSrcDepWord "src1Dep" c1Code 1 0 2
  -- Neg 2a: In-place tamper to depKind=2, depDist=0 (keeping w5) rejected
  let hBadInPlace ← putU32LE cm.hwx fC1Dep wBadDep
  let infoBadInPlace ← validateHwx hBadInPlace
  expectErrContains s!"{label} neg in-place dk=2/d=0 ({target.name})"
    ["S5"]
    (verifyHwxTasks hBadInPlace infoBadInPlace (requireKnownTask := true))
  -- Neg 2b: Shift Task 1 L2 src1Base disjoint to isolate DRAM [srcReadNE] check on depKind=2, depDist=0
  let t0L2Hi := fps[0]!.l2Accesses.foldl (fun m a => max m a.hi) 0
  let l2Shift : UInt32 := (max 0x40000 (alignUp t0L2Hi 0x10000)).toUInt32
  let hBadDram ← putU32LE hBadInPlace fC1S1 (wC1S1 + l2Shift)
  let infoBadDram ← validateHwx hBadDram
  expectErrContains s!"{label} neg isolated DRAM dk=2/d=0 ({target.name})"
    ["S5 DRAM hazard", "[srcReadNE]"]
    (verifyHwxTasks hBadDram infoBadDram (requireKnownTask := true))
  -- Pos 2c: Restoring depKind=1, depDist=0 on the isolated-L2 binary is ACCEPTED
  let wGoodDep ← mkSrcDepWord "src1Dep" c1Code 1 0 1
  let hGoodDram ← putU32LE hBadDram fC1Dep wGoodDep
  let infoGoodDram ← validateHwx hGoodDram
  let _ ← verifyHwxTasks hGoodDram infoGoodDram (requireKnownTask := true)
  pure ()

/-- Bug #2: NE -> NE L2 RAW across all 4 op pairs (`comp->comp`, `comp->copy`, `copy->comp`, `copy->copy`):
    - compiler emits `0x4104` bit 5 (`0x120`, `src1WaitNe5 = true`) and passes `verifyHwxTasks`;
    - tampering `0x4104` to `0x100` (bare `poNe`) is REJECTED with `S5 L2 hazard`;
    - tampering `0x4104` to `0x104` (`handoffNe` bit 2) is REJECTED with `S5 L2 hazard`;
    - patching `0x4104` to `0x120` (`wNe5`) is ACCEPTED. -/
private def checkNeNeL2Ordering (target : Target) (pairLabel : String) (op0 op1 : AneOp) :
    Except String Unit := do
  let prog := mkNeNeL2Prog target op0 op1
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != 2 || fps.size != 2 then
    throw s!"ne-ne L2 {pairLabel} ({target.name}): expected 2 tasks, got {fps.size}"
  if fps[0]!.engine != .ne || fps[1]!.engine != .ne then
    throw s!"ne-ne L2 {pairLabel} ({target.name}): expected NE->NE tasks"
  if !fps[0]!.l2Accesses.any (fun a => a.role == .resL2 && a.isWrite) ||
     !fps[1]!.l2Accesses.any (fun b => b.role == .src1L2 && !b.isWrite) then
    throw s!"ne-ne L2 {pairLabel} ({target.name}): expected resL2 -> src1L2 handoff"
  if !fps[1]!.sync.src1WaitNe5 || fps[1]!.sync.src1HandoffNe then
    throw s!"ne-ne L2 {pairLabel} ({target.name}): expected src1WaitNe5=true, src1HandoffNe=false, got ({fps[1]!.sync.src1WaitNe5},{fps[1]!.sync.src1HandoffNe})"
  let fCfg1 ← findTaskRegOffset cm.hwx cm.info 1 regSrc1Cfg
  let wCfg1 ← readU32LE cm.hwx fCfg1
  if (wCfg1 &&& cfgBitWaitNe5) == 0 then
    throw s!"ne-ne L2 {pairLabel} ({target.name}): expected task 1 0x4104 bit 5 set, got {toHex wCfg1.toNat}"
  -- Neg 3a: 0x4104 = 0x100 (bare poNe only) MUST be rejected
  let wBarePoNe : UInt32 := (wCfg1 &&& (~~~(cfgBitWaitNe5 ||| cfgBitHandoffNe)))
  let hBadPoNe ← putU32LE cm.hwx fCfg1 wBarePoNe
  let infoBadPoNe ← validateHwx hBadPoNe
  expectErrContains s!"ne-ne L2 {pairLabel} bare poNe 0x100 ({target.name})"
    ["S5 L2 hazard"]
    (verifyHwxTasks hBadPoNe infoBadPoNe (requireKnownTask := true))
  -- Neg 3b: 0x4104 = 0x104 (handoffNe bit 2 only, no wNe5) MUST be rejected
  let wHandoffOnly : UInt32 := wBarePoNe ||| cfgBitHandoffNe
  let hBadHo ← putU32LE cm.hwx fCfg1 wHandoffOnly
  let infoBadHo ← validateHwx hBadHo
  expectErrContains s!"ne-ne L2 {pairLabel} handoffNe 0x104 ({target.name})"
    ["S5 L2 hazard"]
    (verifyHwxTasks hBadHo infoBadHo (requireKnownTask := true))
  -- Pos 3c: 0x4104 = 0x120 (wNe5 bit 5) MUST be accepted
  let wWait5 : UInt32 := wBarePoNe ||| cfgBitWaitNe5
  let hGood ← putU32LE cm.hwx fCfg1 wWait5
  let infoGood ← validateHwx hGood
  let _ ← verifyHwxTasks hGood infoGood (requireKnownTask := true)
  pure ()

/-- Control: single-batch PE -> PE L2 (`poPe` / `handoffPe`) remains intact and accepted. -/
private def checkPePeL2Control (target : Target) : Except String Unit := do
  let sh : Shape4D := { n := 1, c := 16, h := 8, w := 16 }
  let ty := shape4DToTensorType sh
  let prog : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "p0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
        { name := "p1", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] }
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
  let (_, cm) ← compileAneProgram prog .off false
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info (requireKnownTask := true)
  if summary.total != 2 || fps.size != 2 then
    throw s!"pe-pe L2 control ({target.name}): expected 2 tasks, got {fps.size}"
  if fps[1]!.sync.src1WaitPe22 then
    throw s!"pe-pe L2 control ({target.name}): unexpected waitPe22=true on single-batch PE->PE L2"
  pure ()

public def runVerifyOrderingHardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push fun () =>
      checkOk s!"phase-a2 bug1 3-task NE->PE->NE matmul ({tgt.name}): safe sync emitted & dk=2/d=1, dk=1/d=1, no-T1-wait, dk=2/d=0 rejected"
        (checkNonAdjNePeNe tgt "3-task NE->PE->NE matmul" (mkNePeNeMatmul3TaskProg tgt) 3)
    tasks := tasks.push fun () =>
      checkOk s!"phase-a2 bug1 non-adj NE->PE->NE conv ({tgt.name}): safe sync emitted & dk=2/d=1, dk=1/d=1, no-T1-wait, dk=2/d=0 rejected"
        (checkNonAdjNePeNe tgt "non-adj NE->PE->NE conv" (mkNePeNeConvProg tgt) 4)
    tasks := tasks.push fun () =>
      checkOk s!"ne-dmaview non-adj NE->PE->NE dmaView ({tgt.name}): safe sync emitted & dk=2/d=1, dk=1/d=1, no-T1-wait, dk=2/d=0 rejected"
        (checkNonAdjNePeNe tgt "non-adj NE->PE->NE dmaView" (mkNePeNeDmaViewProg tgt) 4)
    tasks := tasks.push fun () =>
      checkOk s!"phase-a2 bug1 adj NE->NE compute ({tgt.name}): dk=1/d=0 accepted & M4 tail-tear dk=2/d=0 rejected"
        (checkAdjNeSrc1Barrier tgt "adj NE->NE compute" (mkAdjNeComputeProg tgt))
    tasks := tasks.push fun () =>
      checkOk s!"ne-dmaview adj NE dmaView->NE dmaView ({tgt.name}): dk=1/d=0 accepted & dk=2/d=0 with w5 rejected"
        (checkAdjNeSrc1Barrier tgt "adj NE->NE dmaView" (mkAdjNeDmaViewProg tgt))
    for (lbl, op0, op1) in #[
      ("comp->comp", mkConv1x1Op 16 16, mkConv1x1Op 16 16),
      ("comp->copy", mkConv1x1Op 16 16, mkReluCopyOp),
      ("copy->comp", mkReluCopyOp, mkConv1x1Op 16 16),
      ("copy->copy", mkReluCopyOp, mkReluCopyOp)
    ] do
      tasks := tasks.push fun () =>
        checkOk s!"phase-a2 bug2 NE->NE L2 {lbl} ({tgt.name}): 0x100/0x104 rejected & 0x120 emitted/accepted"
          (checkNeNeL2Ordering tgt lbl op0 op1)
    tasks := tasks.push fun () =>
      checkOk s!"phase-a2 control PE->PE L2 ({tgt.name}): single-batch poPe/handoffPe intact"
        (checkPePeL2Control tgt)
  runTasks parallel tasks

end VerifyOrderingHardeningTests
