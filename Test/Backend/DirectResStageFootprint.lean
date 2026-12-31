module

public import Test.Harness
import Vane.Backend.MemoryPlan.TilePlan
import Vane.Backend.SyncAndEmit

public section

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Lut
open Vane.Pool
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.MemoryPlan
open Vane.Backend.SyncAndEmit
open Vane.Spec

namespace DirectResStageFootprintTests

private def expectErrMsg {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needle}, but succeeded"
  | .error msg =>
    if (msg.splitOn needle).length > 1 then pure ()
    else throw s!"{label}: expected error containing {repr needle}, got {repr msg}"

private def patchTaskReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) (val : UInt32) :
    Except String ByteArray := do
  let off ← findTaskRegOffset hwx info taskIdx regAddr
  putU32LE hwx off val

private def patchTaskHeader8Ene (hwx : ByteArray) (info : HwxInfo) (taskIdx : Nat) (newEne : UInt32) :
    Except String ByteArray := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"patchTaskHeader8Ene: missing task {taskIdx}"
  let h8 := t.header[8]!
  let active ← decodeFieldChecked taskHeader8MultiLayout h8 "active"
  let isLast ← decodeFieldChecked taskHeader8MultiLayout h8 "isLast"
  let newH8 ← encodeWord taskHeader8MultiLayout #[("active", active), ("isLast", isLast), ("ene", newEne)]
  let fileOff := info.textSection.offset.toNat + t.startOffset + 8 * 4
  putU32LE hwx fileOff newH8

private def readTaskReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String UInt32 := do
  let off ← findTaskRegOffset hwx info taskIdx regAddr
  readU32LE hwx off

private def mkZeroInputBytes (info : HwxInfo) : Array ByteArray :=
  (info.surfaces.filter (·.direction == .input)).map fun s =>
    ByteArray.mk (Array.replicate s.span.toNat 0)

private def verifyOnly (hwx : ByteArray) : Except String Nat := do
  let info ← validateHwx hwx
  verifyHwxTasks hwx info (requireKnownTask := true)

private def mkConstF16Bytes (count : Nat) (word : UInt16 := 0x3800) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * count)
  for _ in [:count] do
    bs := pushU16LE bs word
  return bs

/-- (a) Hardware-measured dense `neConv` (`1x1`, `32->16`, `W=488, H=27`, `f=1, fat=1, wu=2, ocg=3`):
    old formula gave 16 KiB; true silicon footprint is 64 KiB.
    Both `Vane.Verify` and `Vane.Spec.Machine` must reject `2 MiB - 48 KiB` and `2 MiB - 16 KiB`
    and accept `2 MiB - 64 KiB`. -/
private def checkDenseConvBoundary (target : Target) : Except String Unit := do
  let sh : ConvSpec := {
    kernelSize := 1, mode := .dense, h := 27, w := 488, cin := 32, cout := 16, stride := 1, pad := .same
  }
  let t : Tiling := {
    logNE := 4, f := 1, fat := 1, ocg := 3, shPref := 1, shMax := 2, tileHeight := 1
  }
  if t.wu != 2 then throw s!"expected wu=2, got {t.wu}"
  if !isDirectConv target sh t then throw s!"{target.name} dense probe must be direct mode"
  if resL2BytesConv target sh t != 65536 then
    throw s!"{target.name} resL2BytesConv={resL2BytesConv target sh t} != 65536"
  let weights := mkConstF16Bytes (sh.cout * sh.cin)
  let c ← compileConvSingleWithTiling target sh weights none .none t
  let _ ← verifyOnly c.hwx
  let inBytes := mkZeroInputBytes c.info
  let _ ← Machine.runBytes c.hwx inBytes

  -- 2 MiB - 48 KiB: old 16 KiB end = 2 MiB - 32 KiB <= 2 MiB; true 64 KiB end = 2 MiB + 16 KiB > 2 MiB
  let hwx48 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 49152).toUInt32
  expectErrMsg s!"{target.name} dense neConv 2MiB-48KiB verify" "exceeds 2 MiB" (verifyOnly hwx48)
  expectErrMsg s!"{target.name} dense neConv 2MiB-48KiB machine" "exceeds L2" (Machine.runBytes hwx48 inBytes)

  -- 2 MiB - 16 KiB: old 16 KiB end = 2 MiB; true 64 KiB end = 2 MiB + 48 KiB > 2 MiB
  let hwx16 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 16384).toUInt32
  expectErrMsg s!"{target.name} dense neConv 2MiB-16KiB verify" "exceeds 2 MiB" (verifyOnly hwx16)
  expectErrMsg s!"{target.name} dense neConv 2MiB-16KiB machine" "exceeds L2" (Machine.runBytes hwx16 inBytes)

  -- 2 MiB - 64 KiB: exact fit for true 64 KiB ring buffer
  let hwx64 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 65536).toUInt32
  let _ ← verifyOnly hwx64
  let _ ← Machine.runBytes hwx64 inBytes

  -- (c) Intra-task overlap in `[resBase + oldSize, resBase + trueSize)`:
  -- resStage = [0, 64 KiB), src1Stage at 32 KiB (or 64 KiB - 64 B) must be rejected; at 64 KiB accepted.
  let hwxOv32 ← patchTaskReg c.hwx c.info 0 regResBase 0
  let hwxOv32 ← patchTaskReg hwxOv32 c.info 0 regSrc1Base 32768
  expectErrMsg s!"{target.name} dense neConv overlap@32KiB verify" "overlap" (verifyOnly hwxOv32)
  expectErrMsg s!"{target.name} dense neConv overlap@32KiB machine" "overlap" (Machine.runBytes hwxOv32 inBytes)

  let hwxOvEdge ← patchTaskReg c.hwx c.info 0 regResBase 0
  let hwxOvEdge ← patchTaskReg hwxOvEdge c.info 0 regSrc1Base (65536 - 64).toUInt32
  expectErrMsg s!"{target.name} dense neConv overlap@64KiB-64B verify" "overlap" (verifyOnly hwxOvEdge)
  expectErrMsg s!"{target.name} dense neConv overlap@64KiB-64B machine" "overlap" (Machine.runBytes hwxOvEdge inBytes)

  let hwxNoOv ← patchTaskReg c.hwx c.info 0 regResBase 0
  let hwxNoOv ← patchTaskReg hwxNoOv c.info 0 regSrc1Base 65536
  let _ ← verifyOnly hwxNoOv
  let _ ← Machine.runBytes hwxNoOv inBytes
  pure ()

/-- (b) Hardware-measured depthwise `neConv` (`3x3`, `32->32`, `W=488, H=27`, `f=1, fat=0, wu=3, ocg=0`):
    old formula gave 1 KiB; true silicon footprint is 8 KiB.
    Both `Vane.Verify` and `Vane.Spec.Machine` must reject `2 MiB - 6 KiB` and `2 MiB - 1 KiB`
    and accept `2 MiB - 8 KiB`, plus reject intra-task overlap in `[1 KiB, 8 KiB)`. -/
private def checkDepthwiseConvBoundary (target : Target) : Except String Unit := do
  let sh : ConvSpec := {
    kernelSize := 3, mode := .depthwise, h := 27, w := 488, cin := 32, cout := 32, stride := 1, pad := .same
  }
  let t : Tiling := {
    logNE := 4, f := 1, fat := 0, ocg := 0, shPref := 0, shMax := 2, tileHeight := 1
  }
  if t.wu != 3 then throw s!"expected wu=3, got {t.wu}"
  if !isDirectConv target sh t then throw s!"{target.name} depthwise probe must be direct mode"
  if resL2BytesConv target sh t != 8192 then
    throw s!"{target.name} dw resL2BytesConv={resL2BytesConv target sh t} != 8192"
  let weights := mkConstF16Bytes (sh.cout * 9)
  let c ← compileConvSingleWithTiling target sh weights none .none t
  let _ ← verifyOnly c.hwx
  let inBytes := mkZeroInputBytes c.info
  let _ ← Machine.runBytes c.hwx inBytes

  -- 2 MiB - 6 KiB: old 1 KiB fits; true 8 KiB overflows
  let hwx6 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 6144).toUInt32
  expectErrMsg s!"{target.name} dw neConv 2MiB-6KiB verify" "exceeds 2 MiB" (verifyOnly hwx6)
  expectErrMsg s!"{target.name} dw neConv 2MiB-6KiB machine" "exceeds L2" (Machine.runBytes hwx6 inBytes)

  -- 2 MiB - 1 KiB: old 1 KiB fits; true 8 KiB overflows
  let hwx1 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 1024).toUInt32
  expectErrMsg s!"{target.name} dw neConv 2MiB-1KiB verify" "exceeds 2 MiB" (verifyOnly hwx1)
  expectErrMsg s!"{target.name} dw neConv 2MiB-1KiB machine" "exceeds L2" (Machine.runBytes hwx1 inBytes)

  -- 2 MiB - 8 KiB: exact fit for true 8 KiB ring buffer
  let hwx8 ← patchTaskReg c.hwx c.info 0 regResBase (l2CapacityBytes - 8192).toUInt32
  let _ ← verifyOnly hwx8
  let _ ← Machine.runBytes hwx8 inBytes

  -- Intra-task overlap in `[resBase + 1 KiB, resBase + 8 KiB)`
  let hwxOv ← patchTaskReg c.hwx c.info 0 regResBase 0
  let hwxOv ← patchTaskReg hwxOv c.info 0 regSrc1Base 4096
  expectErrMsg s!"{target.name} dw neConv overlap@4KiB verify" "overlap" (verifyOnly hwxOv)
  expectErrMsg s!"{target.name} dw neConv overlap@4KiB machine" "overlap" (Machine.runBytes hwxOv inBytes)

  let hwxNoOv ← patchTaskReg c.hwx c.info 0 regResBase 0
  let hwxNoOv ← patchTaskReg hwxNoOv c.info 0 regSrc1Base 8192
  let _ ← verifyOnly hwxNoOv
  let _ ← Machine.runBytes hwxNoOv inBytes
  pure ()

/-- (d)+(e) Under-sized direct-mode `neAct`, `nePool`, `neChannelReduce`, and `neView` with `wu > 0`:
    both `Vane.Verify` and `Vane.Spec.Machine` must reject `resBase + trueSize > 2 MiB` even when
    `resBase + oldSize <= 2 MiB`, and accept `resBase = 2 MiB - trueSize`. -/
private def checkOtherNeOpsWuBoundary (target : Target) : Except String Unit := do
  -- 1. neAct (`relu`, c=8, h=4, w=32): patch logNE=2 (ene=3), wu=2 (f=0, fat=0) -> old 512 B, true 2048 B
  let inSh : Shape4D := { n := 1, c := 8, h := 4, w := 32 }
  let mkSingleAne (op : AneOp) (outSh : Shape4D) : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", shape4DToTensorType inSh)]
      nodes := #[{ name := "op0", op := op, inputs := #[0], outputs := #[(1, shape4DToTensorType outSh)] }]
      outputs := #[1]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[{ logicalId := "y", outPlacement := some .auto }]
  }

  -- 1. neAct
  let (_, cmAct) ← compileAneProgram (mkSingleAne (.neAct (.act .relu) none 0) inSh) .off false
  let actIn := mkZeroInputBytes cmAct.info
  let actNt ← encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 2)]
  let actWu ← patchTaskHeader8Ene cmAct.hwx cmAct.info 0 3
  let actWu ← patchTaskReg actWu cmAct.info 0 regNeTile actNt
  let actBad ← patchTaskReg actWu cmAct.info 0 regResBase (l2CapacityBytes - 1024).toUInt32
  expectErrMsg s!"{target.name} neAct wu=2 2MiB-1KiB verify" "exceeds 2 MiB" (verifyOnly actBad)
  expectErrMsg s!"{target.name} neAct wu=2 2MiB-1KiB machine" "exceeds L2" (Machine.runBytes actBad actIn)
  let actOk ← patchTaskReg actWu cmAct.info 0 regResBase (l2CapacityBytes - 2048).toUInt32
  let _ ← verifyOnly actOk
  let _ ← Machine.runBytes actOk actIn

  -- 2. nePool (`max_pool2d 3x3 s=1 same`, c=8, h=4, w=32): baseline logNE=4, f=4, fat=0, ocg=0, wu=0.
  --    Patch F=2, wu=2 -> old 2048 B, true 8192 B.
  let (_, cmPool) ← compileAneProgram (mkSingleAne (.neAct (.nePool .max 3 3 1 1 .same true) none 0) inSh) .off false
  let poolIn := mkZeroInputBytes cmPool.info
  let origPoolCom ← readTaskReg cmPool.hwx cmPool.info 0 regNeCommon
  let pShPref ← decodeFieldChecked neCommonLayout origPoolCom "shPref"
  let pShMin ← decodeFieldChecked neCommonLayout origPoolCom "shMin"
  let pShMax ← decodeFieldChecked neCommonLayout origPoolCom "shMax"
  let newPoolCom ← encodeWord neCommonLayout #[
    ("kind", 0), ("shPref", pShPref), ("shMin", pShMin), ("shMax", pShMax), ("F", 2), ("wide3x3", 0)
  ]
  let newPoolTile ← encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 2)]
  let poolWu ← patchTaskReg cmPool.hwx cmPool.info 0 regNeCommon newPoolCom
  let poolWu ← patchTaskReg poolWu cmPool.info 0 regNeTile newPoolTile
  let poolBad ← patchTaskReg poolWu cmPool.info 0 regResBase (l2CapacityBytes - 4096).toUInt32
  expectErrMsg s!"{target.name} nePool wu=2 2MiB-4KiB verify" "exceeds 2 MiB" (verifyOnly poolBad)
  expectErrMsg s!"{target.name} nePool wu=2 2MiB-4KiB machine" "exceeds L2" (Machine.runBytes poolBad poolIn)
  let poolOk ← patchTaskReg poolWu cmPool.info 0 regResBase (l2CapacityBytes - 8192).toUInt32
  let _ ← verifyOnly poolOk
  let _ ← Machine.runBytes poolOk poolIn

  -- 3. neChannelReduce (`max` over C, c=8, h=4, w=32 -> 1x4x32): patch F=2, wu=2 -> old 2048 B, true 8192 B.
  let crOutSh : Shape4D := { n := 1, c := 1, h := 4, w := 32 }
  let (_, cmCr) ← compileAneProgram (mkSingleAne (.neAct (.channelReduce .max) none 0) crOutSh) .off false
  let crIn := mkZeroInputBytes cmCr.info
  let origCrCom ← readTaskReg cmCr.hwx cmCr.info 0 regNeCommon
  let cShPref ← decodeFieldChecked neCommonLayout origCrCom "shPref"
  let cShMin ← decodeFieldChecked neCommonLayout origCrCom "shMin"
  let cShMax ← decodeFieldChecked neCommonLayout origCrCom "shMax"
  let newCrCom ← encodeWord neCommonLayout #[
    ("kind", 0), ("shPref", cShPref), ("shMin", cShMin), ("shMax", cShMax), ("F", 2), ("wide3x3", 0)
  ]
  let newCrTile ← encodeWord neTileLayout #[("ocg", 3), ("fat", 0), ("WU", 2)]
  let crWu ← patchTaskReg cmCr.hwx cmCr.info 0 regNeCommon newCrCom
  let crWu ← patchTaskReg crWu cmCr.info 0 regNeTile newCrTile
  let crBad ← patchTaskReg crWu cmCr.info 0 regResBase (l2CapacityBytes - 4096).toUInt32
  expectErrMsg s!"{target.name} neChannelReduce wu=2 2MiB-4KiB verify" "exceeds 2 MiB" (verifyOnly crBad)
  expectErrMsg s!"{target.name} neChannelReduce wu=2 2MiB-4KiB machine" "exceeds L2" (Machine.runBytes crBad crIn)
  let crOk ← patchTaskReg crWu cmCr.info 0 regResBase (l2CapacityBytes - 8192).toUInt32
  let _ ← verifyOnly crOk
  let _ ← Machine.runBytes crOk crIn

  -- 4. neView (plain copy, c=8, h=4, w=32): baseline logNE=0, f=0, fat=0, ocg=0, wu=0.
  --    Patch logNE=2 (ene=3), wu=2 -> old 512 B, true 2048 B.
  let rowBytes := alignUp (2 * inSh.w) dmaLineBytes
  let planeBytes := inSh.h * rowBytes
  let viewDesc : DmaViewSpec := {
    inShape := inSh, outShape := inSh
    srcStrides := #[0, planeBytes, rowBytes, 2]
    dstStrides := #[0, planeBytes, rowBytes, 2]
  }
  let (_, cmView) ← compileAneProgram (mkSingleAne (.dmaView viewDesc "reshape") inSh) .off false
  let viewIn := mkZeroInputBytes cmView.info
  let viewTile ← encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 2)]
  let viewWu ← patchTaskHeader8Ene cmView.hwx cmView.info 0 3
  let viewWu ← patchTaskReg viewWu cmView.info 0 regNeTile viewTile
  let viewBad ← patchTaskReg viewWu cmView.info 0 regResBase (l2CapacityBytes - 1024).toUInt32
  expectErrMsg s!"{target.name} neView wu=2 2MiB-1KiB verify" "exceeds 2 MiB" (verifyOnly viewBad)
  expectErrMsg s!"{target.name} neView wu=2 2MiB-1KiB machine" "exceeds L2" (Machine.runBytes viewBad viewIn)
  let viewOk ← patchTaskReg viewWu cmView.info 0 regResBase (l2CapacityBytes - 2048).toUInt32
  let _ ← verifyOnly viewOk
  let _ ← Machine.runBytes viewOk viewIn
  pure ()

/-- (f) Compiler (`MemoryPlan` + `SyncAndEmit`) compiles `WU > 0` dense and depthwise convs cleanly
    and passes `Vane.Verify` even under tight L2 occupancy near `2 MiB`. -/
private def checkCompilerTightL2Wu (target : Target) : Except String Unit := do
  -- 1. Direct `MemoryPlan.chooseConvTaskPlan` on `WU > 0` dense 1x1 (`cout=4 -> maxF=2, logNE=4, wu=2`)
  let shDense : ConvSpec := {
    kernelSize := 1, mode := .dense, h := 8, w := 64, cin := 8, cout := 4, stride := 1, pad := .same
  }
  -- Leave 12 KiB free: srcStage(th=1) = 8*128 = 1024 B, true direct resStage(f=2,fat=0,wu=2,ocg=0) = 8192 B -> 9216 <= 12288 fits!
  let occ12 : List Vane.Alloc.Range := [{ base := 0, bytes := l2CapacityBytes - 12288 }]
  let planD ← chooseConvTaskPlan target shDense 0 false false false occ12
  if planD.tiling.wu == 0 then
    throw s!"{target.name} dense tight-12KiB expected wu > 0, got {repr planD.tiling}"
  let trueResD := neDirectResBytes planD.tiling.f planD.tiling.fat planD.tiling.wu (effOcgConv shDense planD.tiling)
  if planD.resStageBase + trueResD > l2CapacityBytes then
    throw s!"{target.name} dense tight-12KiB resStage [{planD.resStageBase}, {planD.resStageBase + trueResD}) exceeds 2 MiB"

  -- Leave only 6 KiB free: `logNE=4, f=2, wu=2` direct mode needs 8 KiB resStage (does NOT fit!),
  -- so chooser must either fall back to staged mode (`direct = false`) or smaller `logNE` where true resStage fits!
  let occ6 : List Vane.Alloc.Range := [{ base := 0, bytes := l2CapacityBytes - 6144 }]
  let planD6 ← chooseConvTaskPlan target shDense 0 false false false occ6
  let trueResD6 :=
    if planD6.direct then neDirectResBytes planD6.tiling.f planD6.tiling.fat planD6.tiling.wu (effOcgConv shDense planD6.tiling)
    else planD6.tiling.tileHeight * resRowStrideConv shDense planD6.tiling
  if planD6.resStageBase + trueResD6 > l2CapacityBytes then
    throw s!"{target.name} dense tight-6KiB resStage [{planD6.resStageBase}, {planD6.resStageBase + trueResD6}) exceeds 2 MiB"
  if planD6.direct && planD6.tiling.logNE == 4 && planD6.tiling.wu == 2 then
    throw s!"{target.name} dense tight-6KiB should not choose direct logNE=4 wu=2 (needs 8 KiB > 6 KiB free)"

  -- 2. Direct `MemoryPlan.chooseConvTaskPlan` on `WU > 0` depthwise 3x3 (`cin=cout=4 -> maxF=2, logNE=4, wu=2`)
  let shDw : ConvSpec := {
    kernelSize := 3, mode := .depthwise, h := 8, w := 64, cin := 4, cout := 4, stride := 1, pad := .same
  }
  let occ16 : List Vane.Alloc.Range := [{ base := 0, bytes := l2CapacityBytes - 16384 }]
  let planDw ← chooseConvTaskPlan target shDw 0 false false false occ16
  if planDw.tiling.wu == 0 then
    throw s!"{target.name} dw tight-16KiB expected wu > 0, got {repr planDw.tiling}"
  let trueResDw := neDirectResBytes planDw.tiling.f planDw.tiling.fat planDw.tiling.wu (effOcgConv shDw planDw.tiling)
  if planDw.resStageBase + trueResDw > l2CapacityBytes then
    throw s!"{target.name} dw tight-16KiB resStage [{planDw.resStageBase}, {planDw.resStageBase + trueResDw}) exceeds 2 MiB"

  -- 3. End-to-end multi-task DAG (`compileAneProgram` + `verifyHwxTasks` + `Machine.runBytes`)
  --    with a live L2-resident residual skip occupying `1984 KiB` (`2 MiB - 64 KiB` free!) while a `WU > 0`
  --    direct dense conv (and a `WU > 0` direct depthwise conv) runs and writes to DRAM scratch/surface!
  --    Shape: `c=4, h=1984, w=128` -> L2 resident size = `1984 * 4 * 256 = 2,031,616 B = 2 MiB - 16 KiB`!
  --    (With `h=1984, w=128, c=4`, L2 resident = `1984 * 1024 = 2,031,616 B`, leaving EXACTLY `16 KiB` free in L2!)
  let tightSh : Shape4D := { n := 1, c := 4, h := 1984, w := 128 }
  let ty := shape4DToTensorType tightSh
  let wDense := mkConstF16Bytes (4 * 4)
  let wDw := mkConstF16Bytes (4 * 9)
  let mkTightDag (convOp : AneOp) : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "skip", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
        { name := "conv_wu", op := convOp, inputs := #[0], outputs := #[(2, ty)] },
        { name := "merge", op := .pe (.binary .add) none, inputs := #[1, 2], outputs := #[(3, ty)] }
      ]
      outputs := #[3]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[
      { logicalId := "skip", outPlacement := some .l2 },
      { logicalId := "conv_wu", outPlacement := some .dram },
      { logicalId := "merge", outPlacement := some .auto }
    ]
  }
  let (_, cmTightDense) ← compileAneProgram (mkTightDag (.neConv 1 1 1 1 .same .dense 4 4 (.fp16 wDense) none .none none 1 "dense_wu")) .off false
  let _ ← verifyOnly cmTightDense.hwx
  let (_, cmTightDw) ← compileAneProgram (mkTightDag (.neConv 3 3 1 1 .same .depthwise 4 4 (.fp16 wDw) none .none none 1 "dw_wu")) .off false
  let _ ← verifyOnly cmTightDw.hwx
  -- Confirm the compiled conv task actually ran in direct mode with `WU > 0`
  let checkHasWuConv (label : String) (cm : CompiledMachineProgram) : Except String Unit := do
    match cm.machine.tasks[1]? with
    | some mt =>
      match mt.tilePlan with
      | .neConv cp _ _ =>
        if !cp.direct then throw s!"{label}: expected direct mode"
        if cp.tiling.wu == 0 then throw s!"{label}: expected wu > 0, got {repr cp.tiling}"
      | _ => throw s!"{label}: task 1 is not neConv"
    | none => throw s!"{label}: missing task 1"
  checkHasWuConv s!"{target.name} tight-L2 dense DAG" cmTightDense
  checkHasWuConv s!"{target.name} tight-L2 dw DAG" cmTightDw
  pure ()

public def runDirectResStageFootprintTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  for target in allTargets do
    tasks := tasks.push (fun () => checkOk s!"direct resStage ({target.name}): dense neConv (f=1,fat=1,wu=2,ocg=3) 64 KiB boundary & intra-task overlap"
      (checkDenseConvBoundary target))
    tasks := tasks.push (fun () => checkOk s!"direct resStage ({target.name}): depthwise neConv (f=1,fat=0,wu=3,ocg=0) 8 KiB boundary & intra-task overlap"
      (checkDepthwiseConvBoundary target))
    tasks := tasks.push (fun () => checkOk s!"direct resStage ({target.name}): neAct, nePool, neChannelReduce, neView wu > 0 Verify & Machine rejection/acceptance"
      (checkOtherNeOpsWuBoundary target))
    tasks := tasks.push (fun () => checkOk s!"direct resStage ({target.name}): compiler MemoryPlan + SyncAndEmit WU > 0 dense & depthwise under tight 2 MiB L2"
      (checkCompilerTightL2Wu target))
  runTasks parallel tasks

end DirectResStageFootprintTests
