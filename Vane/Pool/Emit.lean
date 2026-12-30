module

public import Vane.Pool
public import Vane.Program
public import Vane.Verify
import Vane.Float16
import Vane.Tiling

public section

namespace Vane.Pool

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe

-- ============================================================================
-- Multi-Task Builders (shared by single-task compilers & Vane/Graph.lean)
-- ============================================================================

/-- Endpoint storage location passed to multi-task pool/reduce task builders. -/
inductive PoolPortLoc where
  | surface (barSlot : UInt8)
  | dram (offset : Nat)
  | l2 (base : Nat)
  deriving Repr, BEq, Inhabited

private def encodePortSrcCfg
    (isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe : Bool) : Except String UInt32 :=
  encodeWord (portCfgMultiLayout "src1Cfg") #[
    ("mode", if isL2 then portModeL2 else portModeDma),
    ("handoffNe", if !isFirst && isL2 && handoffNe then 1 else 0),
    ("handoffPe", if !isFirst && isL2 && handoffPe then 1 else 0),
    ("waitNe4", if isFirst then 1 else 0),
    ("waitNe5", if isFirst || waitNe5 then 1 else 0),
    ("dmaFlag", if isL2 then 0 else 1),
    ("P", 1),
    ("waitPe20", if isFirst then 1 else 0),
    ("waitPe22", if isFirst || waitPe22 then 1 else 0)
  ]

private def encodePortResCfg (isFirst isL2 direct : Bool) : Except String UInt32 :=
  encodeWord resCfgMultiLayout #[
    ("mode", if isL2 then portModeL2 else portModeDma),
    ("direct", if !isL2 && direct then 1 else 0),
    ("waitNe4", if isFirst then 1 else 0),
    ("waitNe5", if isFirst then 1 else 0),
    ("dmaFlag", 1),
    ("P", 1),
    ("waitPe20", if isFirst then 1 else 0),
    ("waitPe22", if isFirst then 1 else 0)
  ]

private def encodePoolSrcDep (taskId depKind depDist : Nat) : Except String UInt32 := do
  encodeWord (srcDepMultiLayout "src1Dep") #[
    ("code", srcDepCodeDma),
    ("task", ← natToU32Checked taskId "src1Dep.task"),
    ("depDist", ← natToU32Checked depDist "src1Dep.depDist"),
    ("depKind", ← natToU32Checked depKind "src1Dep.depKind")
  ]

private def poolOutputStageWrites (taskId : Nat) : Except String (Array RegWrite) := do
  let wOut2 ← encodeWord out2Layout #[("form", out2FormValue), ("task", ← natToU32Checked taskId "out2.task")]
  pure #[
    { byteAddr := regOut0, value := out0Value },
    { byteAddr := regOut1, value := out1Value },
    { byteAddr := regOut2, value := wOut2 },
    { byteAddr := regOut3, value := out3Value },
    { byteAddr := regOut4, value := out4Value },
    { byteAddr := regOut5, value := out5Value }
  ]

/-- Build a multi-task `TaskDesc` for PE Window Pooling (`0x003c = 0x10`, `ene = 0`). -/
def buildPePoolTaskMulti
    (target : Target) (op : PoolKind) (excludePad : Bool)
    (dims : TensorDims) (gh gw : PoolAxisGeom) (plan : PePoolPlan)
    (taskId totalTasks : Nat) (srcLoc resLoc : PoolPortLoc)
    (sync : TaskSyncInfo) (liveL2Mask : UInt32 := 0) : Except String TaskDesc := do
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let srcIsL2 := match srcLoc with | .l2 _ => true | _ => false
  let resIsL2 := match resLoc with | .l2 _ => true | _ => false
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let stripW := (1 : Nat) <<< plan.k
  let m := min (9 - plan.k) (ceilLog2 plan.tileHeight)

  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked gw.used "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked gh.used "Hin")]
  let cU32 ← natToU32Checked dims.c "Cin"
  let wWout ← encodeWord (dim16Layout "Wout") #[("val", ← natToU32Checked gw.out "Wout")]
  let wHout ← encodeWord (dim16Layout "Hout") #[("val", ← natToU32Checked gh.out "Hout")]
  let wConvCfg ← encodeWord convCfgLayout #[
    ("kw", ← natToU32Checked gw.k "kw"), ("kh", ← natToU32Checked gh.k "kh"),
    ("sx", ← natToU32Checked gw.sEff "sx"), ("sy", ← natToU32Checked gh.sEff "sy"),
    ("pl", ← natToU32Checked gw.padBefore "pl"), ("pt", ← natToU32Checked gh.padBefore "pt"),
    ("hx", 1), ("vy", 1)
  ]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked plan.tileHeight "TH")]
  let wPeCommon ← encodeWord peCommonLayout #[("mode", peCommonPoolValue)]
  let wPeTile ← encodeWord peTileLayout #[
    ("k", ← natToU32Checked plan.k "k"), ("m", ← natToU32Checked m "m")
  ]
  let wSrc1Cfg ← encodePortSrcCfg isFirst srcIsL2 sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe
  let wResCfg ← encodePortResCfg isFirst resIsL2 plan.direct

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin },
    { byteAddr := regHin, value := wHin },
    { byteAddr := regCin, value := cU32 },
    { byteAddr := regWout, value := wWout },
    { byteAddr := regHout, value := wHout },
    { byteAddr := regCout, value := cU32 },
    { byteAddr := regBatchN, value := 1 },
    { byteAddr := regConvCfg, value := wConvCfg },
    { byteAddr := regTH, value := wTH },
    { byteAddr := regPeCommon, value := wPeCommon },
    { byteAddr := regPeTile, value := wPeTile },
    { byteAddr := regTargetCfg, value := 0 },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
    { byteAddr := regResCfg, value := wResCfg }
  ]
  if isFirst then
    plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }

  match op with
  | .max =>
    plain := plain ++ #[
      { byteAddr := regCmpFlags, value := cmpFlagMaxValue },
      { byteAddr := regPeOp, value := 0x00000002 }
    ]
  | .avg =>
    plain := plain.push { byteAddr := regPeOp, value := if excludePad then 0x00000000 else 0x00000001 }

  let mut barRecs : Array BarRegWrite := #[]
  match srcLoc with
  | .l2 base =>
    let l2Chs := 2 * alignUp dims.w 8
    let l2Row := dims.c * l2Chs
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked base "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
    ]
  | loc =>
    let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
    let row := 2 * px
    let u := dims.c * row
    let dmaRow := alignUp (2 * dims.w) dmaLineBytes
    let dmaPlane := dims.h * dmaRow
    let (slot, off) := match loc with | .surface s => (s, 0) | .dram o => (barSlotScratch, o) | .l2 _ => (0, 0)
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked plan.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked row "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked u "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked u "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked dmaRow "src1DmaRowStride" },
      { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked dmaPlane "src1DmaPlaneStride" },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    let wSrcDep ← encodePoolSrcDep taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrcDep] }
    ]

  match resLoc with
  | .l2 base =>
    let drow := 2 * alignUp gw.out 8
    let du := dims.c * drow
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
      { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
      { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" }
    ]
  | loc =>
    let dmaRow := alignUp (2 * gw.out) dmaLineBytes
    let dmaPlane := gh.out * dmaRow
    let (slot, off, depCode) := match loc with
      | .surface s => (s, 0, resDepCode target)
      | .dram o => (barSlotScratch, o, resDepCode target ||| resDepScratchFlags)
      | .l2 _ => (0, 0, resDepCode target)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked plan.resStageBase "resBase" },
      { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" },
      { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked dmaPlane "resDmaPlaneStride" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if !plan.direct then
      let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
      let du := dims.c * drow
      plain := plain ++ #[
        { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" },
        { byteAddr := regResRowBytesA, value := ← natToU32Checked du "resRowBytesA" },
        { byteAddr := regResRowBytesB, value := ← natToU32Checked du "resRowBytesB" }
      ]
    let wResDep ← encodeWord resDepLayout #[
      ("code", depCode), ("task", taskIdU32), ("direct", if plan.direct then 1 else 0)
    ]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  if isLast then
    plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
    plain := plain ++ (← poolOutputStageWrites taskId)

  pure {
    taskId := taskId, logNE := 0, eneOverride := some 0,
    isFirst := isFirst, isLast := isLast, liveL2Mask := liveL2Mask,
    plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
  }

/-- Build a multi-task `TaskDesc` for PE Tensor Reduction (`0x003c = 0x50`, `ene = 0`). -/
def buildPeReduceTaskMulti
    (target : Target) (op : ReduceOp) (axes : ReduceAxes) (eps : UInt16)
    (dims : TensorDims) (plan : PeReducePlan)
    (taskId totalTasks : Nat) (srcLoc resLoc : PoolPortLoc)
    (sync : TaskSyncInfo) (liveL2Mask : UInt32 := 0) : Except String TaskDesc := do
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let srcIsL2 := match srcLoc with | .l2 _ => true | _ => false
  let resIsL2 := match resLoc with | .l2 _ => true | _ => false
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let ax := peReduceAxes dims.c dims.h axes.reduceC axes.reduceH
  let stripW := (1 : Nat) <<< plan.k
  let m := min (9 - plan.k) (ceilLog2 plan.tileHeight)
  let count := (if axes.reduceC then dims.c else 1) * (if axes.reduceH then dims.h else 1) * dims.w

  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked dims.w "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked ax.sH "Hin")]
  let sCU32 ← natToU32Checked ax.sC "Cin"
  let wDin ← encodeWord (dim16Layout "Din") #[("val", ← natToU32Checked ax.sD "Din")]
  let wBatchN ← encodeWord (dim16Layout "BatchN") #[("val", ← natToU32Checked ax.sN "BatchN")]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked plan.tileHeight "TH")]
  let wPeCommon ← encodeWord peCommonLayout #[("mode", peCommonReduceValue)]
  let wPeTile ← encodeWord peTileLayout #[
    ("k", ← natToU32Checked plan.k "k"), ("m", ← natToU32Checked m "m")
  ]
  let wSrc1Cfg ← encodePortSrcCfg isFirst srcIsL2 sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe
  let wResCfg ← encodePortResCfg isFirst resIsL2 (!resIsL2)
  let wPeOp ← op.peOpWord

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin },
    { byteAddr := regHin, value := wHin },
    { byteAddr := regCin, value := sCU32 },
    { byteAddr := regDin, value := wDin },
    { byteAddr := regWout, value := wWin },
    { byteAddr := regHout, value := wHin },
    { byteAddr := regCout, value := sCU32 },
    { byteAddr := regDout, value := wDin },
    { byteAddr := regBatchN, value := wBatchN },
    { byteAddr := regTH, value := wTH },
    { byteAddr := regPeCommon, value := wPeCommon },
    { byteAddr := regPeTile, value := wPeTile },
    { byteAddr := regTargetCfg, value := 0 },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
    { byteAddr := regResCfg, value := wResCfg },
    { byteAddr := regPeOp, value := wPeOp }
  ]
  if isFirst then
    plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }
  if let some cf := op.cmpFlag? then
    plain := plain.push { byteAddr := regCmpFlags, value := cf }
  if op.usesEps && (eps &&& 0x7fff) != 0 then
    plain := plain.push { byteAddr := regPeEps, value := f16ToF32Bits eps }
  if op.usesScale then
    let invCount := floatToF32Bits (1.0 / Float.ofNat count)
    plain := plain.push { byteAddr := regPeRedScale, value := invCount }

  let mut barRecs : Array BarRegWrite := #[]
  match srcLoc with
  | .l2 base =>
    let inCh := 2 * alignUp dims.w 8
    let inRow := dims.c * inCh
    let l2StrideOf := fun
      | PeRedLogAxis.logC => inCh
      | PeRedLogAxis.logH => inRow
      | PeRedLogAxis.none => 0
    plain := plain.push { byteAddr := regSrc1Base, value := ← natToU32Checked base "src1Base" }
    if ax.sC > 1 then
      plain := plain.push { byteAddr := regSrc1ChanStride, value := ← natToU32Checked (l2StrideOf ax.axC) "src1ChanStride" }
    if ax.sH > 1 then
      plain := plain.push { byteAddr := regSrc1RowStride, value := ← natToU32Checked (l2StrideOf ax.axH) "src1RowStride" }
    if ax.sD > 1 then
      plain := plain.push { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked (l2StrideOf ax.axD) "src1RowBytesA" }
    if ax.sN > 1 then
      plain := plain.push { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked (l2StrideOf ax.axN) "src1RowBytesB" }
  | loc =>
    let px := min (alignUp dims.w 8) (max stripW 32)
    let row := 2 * px
    let u := ax.sC * ax.sD * row
    let dStrideL2 := if ax.sD > 1 then ax.sC * row else u
    let rs := alignUp (2 * dims.w) dmaLineBytes
    let dmaStrideOf := fun
      | PeRedLogAxis.logC => dims.h * rs
      | PeRedLogAxis.logH => rs
      | PeRedLogAxis.none => 0
    let (slot, off) := match loc with | .surface s => (s, 0) | .dram o => (barSlotScratch, o) | .l2 _ => (0, 0)
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked plan.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked row "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked u "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked dStrideL2 "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    if ax.sH > 1 then
      plain := plain.push { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked (dmaStrideOf ax.axH) "src1DmaRowStride" }
    if ax.sC > 1 then
      plain := plain.push { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked (dmaStrideOf ax.axC) "src1DmaPlaneStride" }
    if ax.sD > 1 then
      plain := plain.push { byteAddr := regSrc1DmaDStride, value := ← natToU32Checked (dmaStrideOf ax.axD) "src1DmaDStride" }
    if ax.sN > 1 then
      plain := plain.push { byteAddr := regSrc1DmaNStride, value := ← natToU32Checked (dmaStrideOf ax.axN) "src1DmaNStride" }
    let wSrcDep ← encodePoolSrcDep taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrcDep] }
    ]

  match resLoc with
  | .l2 base =>
    plain := plain.push { byteAddr := regResBase, value := ← natToU32Checked base "resBase" }
    if ax.sC > 1 then
      plain := plain.push { byteAddr := regResChanStride, value := 16 }
    if ax.sN > 1 then
      plain := plain.push { byteAddr := regResRowBytesB, value := ← natToU32Checked (ax.sC * 16) "resRowBytesB" }
  | loc =>
    let outDmaStrideOf := fun
      | PeRedLogAxis.logC => ax.outH * dmaLineBytes
      | PeRedLogAxis.logH => dmaLineBytes
      | PeRedLogAxis.none => 0
    let (slot, off, depCode) := match loc with
      | .surface s => (s, 0, resDepCode target)
      | .dram o => (barSlotScratch, o, resDepCode target ||| resDepScratchFlags)
      | .l2 _ => (0, 0, resDepCode target)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked plan.resStageBase "resBase" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if ax.sC > 1 then
      plain := plain.push { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked (outDmaStrideOf ax.axC) "resDmaPlaneStride" }
    if ax.sN > 1 then
      plain := plain.push { byteAddr := regResDmaNStride, value := ← natToU32Checked (outDmaStrideOf ax.axN) "resDmaNStride" }
    let wResDep ← encodeWord resDepLayout #[
      ("code", depCode), ("task", taskIdU32), ("direct", 1)
    ]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  if isLast then
    plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
    plain := plain ++ (← poolOutputStageWrites taskId)

  pure {
    taskId := taskId, logNE := 0, eneOverride := some 0,
    isFirst := isFirst, isLast := isLast, liveL2Mask := liveL2Mask,
    plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
  }

/-- Build a multi-task `TaskDesc` for Weightless NE Window Pooling (`ene = logNE + 1`, no `__KERN_0`). -/
def buildNePoolTaskMulti
    (target : Target) (op : PoolKind)
    (dims : TensorDims) (gh gw : PoolAxisGeom) (plan : NeWeightlessPlan)
    (taskId totalTasks : Nat) (srcLoc resLoc : PoolPortLoc)
    (sync : TaskSyncInfo) (liveL2Mask : UInt32 := 0) : Except String TaskDesc := do
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let srcIsL2 := match srcLoc with | .l2 _ => true | _ => false
  let resIsL2 := match resLoc with | .l2 _ => true | _ => false
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let stripW := plan.stripWidth

  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked gw.used "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked gh.used "Hin")]
  let cU32 ← natToU32Checked dims.c "Cin"
  let wWout ← encodeWord (dim16Layout "Wout") #[("val", ← natToU32Checked gw.out "Wout")]
  let wHout ← encodeWord (dim16Layout "Hout") #[("val", ← natToU32Checked gh.out "Hout")]
  let wConvCfg ← encodeWord convCfgLayout #[
    ("kw", ← natToU32Checked gw.k "kw"), ("kh", ← natToU32Checked gh.k "kh"),
    ("sx", ← natToU32Checked gw.sEff "sx"), ("sy", ← natToU32Checked gh.sEff "sy"),
    ("pl", ← natToU32Checked gw.padBefore "pl"), ("pt", ← natToU32Checked gh.padBefore "pt"),
    ("hx", 1), ("vy", 1)
  ]
  let wDwGroups ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked plan.tileHeight "TH")]
  let wNeCommon ← encodeWord neCommonLayout #[
    ("kind", 0),
    ("shPref", ← natToU32Checked plan.shPref "shPref"),
    ("shMin", ← natToU32Checked plan.shPref "shMin"),
    ("shMax", ← natToU32Checked plan.shMax "shMax"),
    ("F", ← natToU32Checked plan.f "F"),
    ("wide3x3", 0)
  ]
  let wNeTile ← encodeWord neTileLayout #[
    ("ocg", 0), ("fat", ← natToU32Checked plan.fat "fat"), ("WU", ← natToU32Checked plan.wu "WU")
  ]
  let wSrc1Cfg ← encodePortSrcCfg isFirst srcIsL2 sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe
  let wResCfg ← encodePortResCfg isFirst resIsL2 plan.direct

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin },
    { byteAddr := regHin, value := wHin },
    { byteAddr := regCin, value := cU32 },
    { byteAddr := regWout, value := wWout },
    { byteAddr := regHout, value := wHout },
    { byteAddr := regCout, value := cU32 },
    { byteAddr := regBatchN, value := 1 },
    { byteAddr := regConvCfg, value := wConvCfg },
    { byteAddr := regDwGroups, value := wDwGroups },
    { byteAddr := regTH, value := wTH },
    { byteAddr := regNeCommon, value := wNeCommon },
    { byteAddr := regNeTile, value := wNeTile },
    { byteAddr := regTargetCfg, value := targetCfgValue target },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
    { byteAddr := regResCfg, value := wResCfg }
  ]
  if isFirst then
    plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }

  match op with
  | .max =>
    plain := plain ++ #[
      { byteAddr := regCmpFlags, value := cmpFlagMaxValue },
      { byteAddr := regNeOp, value := nePoolMaxOpValue },
      { byteAddr := regNeScale, value := fp16OneBits }
    ]
  | .avg =>
    let invArea := floatToF16CanonicalZero (1.0 / Float.ofNat (gh.k * gw.k))
    plain := plain ++ #[
      { byteAddr := regNeActShiftEn, value := 1 },
      { byteAddr := regNeOp, value := nePoolSumOpValue },
      { byteAddr := regNeScale, value := invArea.toUInt32 }
    ]

  let mut barRecs : Array BarRegWrite := #[]
  match srcLoc with
  | .l2 base =>
    let l2Chs := 2 * alignUp dims.w 8
    let l2Row := dims.c * l2Chs
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked base "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
    ]
  | loc =>
    let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
    let row := 2 * px
    let u := dims.c * row
    let dmaRow := alignUp (2 * dims.w) dmaLineBytes
    let dmaPlane := dims.h * dmaRow
    let (slot, off) := match loc with | .surface s => (s, 0) | .dram o => (barSlotScratch, o) | .l2 _ => (0, 0)
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked plan.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked row "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked u "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked u "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked dmaRow "src1DmaRowStride" },
      { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked dmaPlane "src1DmaPlaneStride" },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    let wSrcDep ← encodePoolSrcDep taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrcDep] }
    ]

  match resLoc with
  | .l2 base =>
    let drow := 2 * alignUp gw.out 8
    let du := dims.c * drow
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
      { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
      { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" }
    ]
  | loc =>
    let dmaRow := alignUp (2 * gw.out) dmaLineBytes
    let dmaPlane := gh.out * dmaRow
    let (slot, off, depCode) := match loc with
      | .surface s => (s, 0, resDepCode target)
      | .dram o => (barSlotScratch, o, resDepCode target ||| resDepScratchFlags)
      | .l2 _ => (0, 0, resDepCode target)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked plan.resStageBase "resBase" },
      { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" },
      { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked dmaPlane "resDmaPlaneStride" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if !plan.direct then
      let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
      let du := dims.c * drow
      plain := plain ++ #[
        { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" },
        { byteAddr := regResRowBytesA, value := ← natToU32Checked du "resRowBytesA" },
        { byteAddr := regResRowBytesB, value := ← natToU32Checked du "resRowBytesB" }
      ]
    let wResDep ← encodeWord resDepLayout #[
      ("code", depCode), ("task", taskIdU32), ("direct", if plan.direct then 1 else 0)
    ]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  if isLast then
    plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
    plain := plain ++ (← poolOutputStageWrites taskId)

  pure {
    taskId := taskId, logNE := plan.logNE, eneOverride := some (plan.logNE + 1),
    isFirst := isFirst, isLast := isLast, liveL2Mask := liveL2Mask,
    plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
  }

/-- Build a multi-task `TaskDesc` for Weightless NE Channel Reduction (`Cout = 1`, no `__KERN_0`). -/
def buildNeChannelReduceTaskMulti
    (target : Target) (op : ReduceOp) (dims : TensorDims) (plan : NeWeightlessPlan)
    (taskId totalTasks : Nat) (srcLoc resLoc : PoolPortLoc)
    (sync : TaskSyncInfo) (liveL2Mask : UInt32 := 0) : Except String TaskDesc := do
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let srcIsL2 := match srcLoc with | .l2 _ => true | _ => false
  let resIsL2 := match resLoc with | .l2 _ => true | _ => false
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let stripW := plan.stripWidth

  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked dims.w "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked dims.h "Hin")]
  let cU32 ← natToU32Checked dims.c "Cin"
  let wDwGroups ← encodeWord neChanReduceGroupsLayout #[("chanCount", cU32)]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked plan.tileHeight "TH")]
  let wNeCommon ← encodeWord neCommonLayout #[
    ("kind", 0),
    ("shPref", ← natToU32Checked plan.shPref "shPref"),
    ("shMin", ← natToU32Checked plan.shPref "shMin"),
    ("shMax", ← natToU32Checked plan.shMax "shMax"),
    ("F", ← natToU32Checked plan.f "F"),
    ("wide3x3", 0)
  ]
  let wNeTile ← encodeWord neTileLayout #[
    ("ocg", 3), ("fat", ← natToU32Checked plan.fat "fat"), ("WU", ← natToU32Checked plan.wu "WU")
  ]
  let wSrc1Cfg ← encodePortSrcCfg isFirst srcIsL2 sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe
  let wResCfg ← encodePortResCfg isFirst resIsL2 plan.direct

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin },
    { byteAddr := regHin, value := wHin },
    { byteAddr := regCin, value := cU32 },
    { byteAddr := regWout, value := wWin },
    { byteAddr := regHout, value := wHin },
    { byteAddr := regCout, value := 1 },
    { byteAddr := regBatchN, value := 1 },
    { byteAddr := regDwGroups, value := wDwGroups },
    { byteAddr := regTH, value := wTH },
    { byteAddr := regNeCommon, value := wNeCommon },
    { byteAddr := regNeTile, value := wNeTile },
    { byteAddr := regTargetCfg, value := targetCfgValue target },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
    { byteAddr := regResCfg, value := wResCfg }
  ]
  if isFirst then
    plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }

  match op with
  | .max =>
    plain := plain ++ #[
      { byteAddr := regCmpFlags, value := cmpFlagMaxValue },
      { byteAddr := regNeOp, value := nePoolMaxOpValue },
      { byteAddr := regNeScale, value := fp16OneBits }
    ]
  | .min =>
    plain := plain ++ #[
      { byteAddr := regCmpFlags, value := cmpFlagMinValue },
      { byteAddr := regNeOp, value := nePoolMinOpValue },
      { byteAddr := regNeScale, value := fp16OneBits }
    ]
  | .sum =>
    plain := plain ++ #[
      { byteAddr := regNeActShiftEn, value := 1 },
      { byteAddr := regNeOp, value := nePoolSumOpValue },
      { byteAddr := regNeScale, value := fp16OneBits }
    ]
  | .mean =>
    let invC := floatToF16CanonicalZero (1.0 / Float.ofNat dims.c)
    plain := plain ++ #[
      { byteAddr := regNeActShiftEn, value := 1 },
      { byteAddr := regNeOp, value := nePoolSumOpValue },
      { byteAddr := regNeScale, value := invC.toUInt32 }
    ]
  | other =>
    throw s!"weightless NE channel reduce does not support op '{other.name}'"

  let mut barRecs : Array BarRegWrite := #[]
  match srcLoc with
  | .l2 base =>
    let l2Chs := 2 * alignUp dims.w 8
    let l2Row := dims.c * l2Chs
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked base "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
    ]
  | loc =>
    let px := min (alignUp dims.w 8) stripW
    let row := 2 * px
    let u := dims.c * row
    let dmaRow := alignUp (2 * dims.w) dmaLineBytes
    let dmaPlane := dims.h * dmaRow
    let (slot, off) := match loc with | .surface s => (s, 0) | .dram o => (barSlotScratch, o) | .l2 _ => (0, 0)
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked plan.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked row "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked u "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked u "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    if dims.h > 1 then
      plain := plain.push { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked dmaRow "src1DmaRowStride" }
    if dims.c > 1 then
      plain := plain.push { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked dmaPlane "src1DmaPlaneStride" }
    let wSrcDep ← encodePoolSrcDep taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrcDep] }
    ]

  match resLoc with
  | .l2 base =>
    let drow := 2 * alignUp dims.w 8
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
      { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
      { byteAddr := regResRowStride, value := ← natToU32Checked drow "resRowStride" }
    ]
  | loc =>
    let dmaRow := alignUp (2 * dims.w) dmaLineBytes
    let (slot, off, depCode) := match loc with
      | .surface s => (s, 0, resDepCode target)
      | .dram o => (barSlotScratch, o, resDepCode target ||| resDepScratchFlags)
      | .l2 _ => (0, 0, resDepCode target)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked plan.resStageBase "resBase" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if dims.h > 1 then
      plain := plain.push { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" }
    if !plan.direct then
      let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
      plain := plain ++ #[
        { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked drow "resRowStride" },
        { byteAddr := regResRowBytesA, value := ← natToU32Checked drow "resRowBytesA" },
        { byteAddr := regResRowBytesB, value := ← natToU32Checked drow "resRowBytesB" }
      ]
    let wResDep ← encodeWord resDepLayout #[
      ("code", depCode), ("task", taskIdU32), ("direct", if plan.direct then 1 else 0)
    ]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  if isLast then
    plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
    plain := plain ++ (← poolOutputStageWrites taskId)

  pure {
    taskId := taskId, logNE := plan.logNE, eneOverride := some (plan.logNE + 1),
    isFirst := isFirst, isLast := isLast, liveL2Mask := liveL2Mask,
    plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
  }

-- ============================================================================
-- Single-Task Compilers (verified by Vane.Verify.verifyHwxTasksSummary)
-- ============================================================================

/-- Complete compilation artifact for a single-task 2D pooling operation. -/
structure CompiledPool where
  spec : PoolSpec
  backend : PoolBackend
  outDims : TensorDims
  direct : Bool
  l2UseBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

/-- Complete compilation artifact for a single-task tensor reduction operation. -/
structure CompiledReduce where
  spec : ReduceSpec
  backend : ReduceBackend
  outDims : TensorDims
  direct : Bool
  l2UseBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

end Vane.Pool
