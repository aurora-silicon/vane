module

public import Vane.Backend.SyncAndEmit.Types
import Vane.Pool.Emit

public section

namespace Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Ane
open Vane.Machine


-- ============================================================================
-- Pure Per-Engine Register-Word Encoders (Called by Emitters & Formal Proofs)
-- ============================================================================

/-- Encode `neCfg` (`0x4900`) for quantized `AneOp.neConv`. -/
@[expose] def encodeNeConvQuantCfgWord (target : Target) (wKind : UInt32) (wWidth : Nat) (hasZeroPoint : Bool) :
    Except String UInt32 := do
  encodeWord neCfgQuantLayout #[
    ("wKind", wKind), ("wWidth", ← natToU32Checked wWidth "wWidth"),
    ("sparse", 0), ("dynKern", 0), ("hasZP", if hasZeroPoint then 1 else 0),
    ("h17Flag", if target == .h17 && !hasZeroPoint then 1 else 0)
  ]

/-- Encode `neOp` (`0x4904`) for quantized `AneOp.neConv`. -/
@[expose] def encodeNeConvQuantOpWord (biasInKernel isPalette perLaneScale isRelu : Bool)
    (isLut : Bool := false) : Except String UInt32 :=
  encodeWord neOpQuantLayout #[
    ("biasInKernel", if biasInKernel then 1 else 0),
    ("unscaled", if isPalette then neOpUnscaledBits else 0),
    ("perLaneScale", if perLaneScale then 1 else 0),
    ("relu", if isRelu && !isLut then 1 else 0),
    ("lut", if isLut then 1 else 0),
    ("edgePad", 0),
    ("base20", 1)
  ]

/-- Encode `neCommon` (`0x003c`) for `AneOp.neConv`. -/
@[expose] def encodeNeConvCommonWord (shPref shMax f : Nat) (bit27Val : UInt32) : Except String UInt32 := do
  encodeWord neCommonLayout #[
    ("kind", 0), ("shPref", ← natToU32Checked shPref "shPref"),
    ("shMin", ← natToU32Checked shPref "shMin"), ("shMax", ← natToU32Checked shMax "shMax"),
    ("F", ← natToU32Checked f "F"), ("wide3x3", bit27Val)
  ]

/-- Encode `neTile` (`0x0040`) for `AneOp.neConv`. -/
@[expose] def encodeNeConvTileWord (ocg fat wu : Nat) : Except String UInt32 := do
  encodeWord neTileLayout #[
    ("ocg", ← natToU32Checked ocg "ocg"),
    ("fat", ← natToU32Checked fat "fat"),
    ("WU", ← natToU32Checked wu "WU")
  ]

/-- Encode `neOp` (`0x4904`) for standalone `AneOp.neAct`. -/
@[expose] def encodeNeActOpWord (hasShift isRelu isLut : Bool) : Except String UInt32 :=
  encodeWord neActOpLayout #[
    ("noShift", if hasShift then 0 else 1),
    ("relu", if isRelu then 1 else 0),
    ("lut", if isLut then 1 else 0)
  ]

/-- Encode `lutCfg` (`0x5580`) for `AneOp.neAct` LUT tasks. -/
@[expose] def encodeNeActLutCfgWord (taskId : Nat) : Except String UInt32 := do
  encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", ← natToU32Checked taskId "taskId")]

/-- Encode `neCommon` (`0x003c`) for `AneOp.dmaView`. -/
@[expose] def encodeDmaViewCommonWord (shPref shMax f : Nat) (transposeOut transposeWideGroup : Bool) :
    Except String UInt32 := do
  encodeWord neViewCommonLayout #[
    ("kind", 0), ("shPref", ← natToU32Checked shPref "shPref"),
    ("shMin", ← natToU32Checked shPref "shMin"), ("shMax", ← natToU32Checked shMax "shMax"),
    ("F", ← natToU32Checked f "F"),
    ("transposeOut", if transposeOut then 1 else 0),
    ("transposeWideGroup", if transposeWideGroup then 1 else 0)
  ]

/-- Encode `peTile` (`0x0040`) for `AneOp.pe` unary/binary tasks. -/
@[expose] def encodePeTileWord (twoSource : Bool) (k th : Nat) : Except String UInt32 := do
  let m := peTileM twoSource k th
  encodeWord peTileLayout #[("k", ← natToU32Checked k "k"), ("m", ← natToU32Checked m "m")]

/-- Encode `peBcast` (`0x0044`) for two-source `AneOp.pe` binary tasks. -/
@[expose] def encodePeBcastWord (hw1 hw2 outDims : TensorDims) : Except String UInt32 :=
  encodeWord peBcastLayout #[
    ("src1W", if hw1.w != outDims.w then 1 else 0),
    ("src1H", if hw1.h != outDims.h then 1 else 0),
    ("src1C", if hw1.c != outDims.c then 1 else 0),
    ("src2W", if hw2.w != outDims.w then 1 else 0),
    ("src2H", if hw2.h != outDims.h then 1 else 0),
    ("src2C", if hw2.c != outDims.c then 1 else 0)
  ]

-- ============================================================================
-- Phase 3: Unified Emitters — One Clean Emitter per `AneOp` Family
-- ============================================================================

private def resolvedToPoolPortLoc (ctx : String) : ResolvedStorage → Except String PoolPortLoc
  | .surface _ _ slot bOff win _ =>
    if bOff != 0 || win.fullH > 0 || win.fullW > 0 then
      .error s!"{ctx}: pool/reduce does not support non-zero surface offset ({bOff}) or spatial window (fullH={win.fullH}, fullW={win.fullW})"
    else
      .ok (.surface slot)
  | .dramScratch off _ => .ok (.dram off)
  | .l2 base _ => .ok (.l2 base)

/-- Emitter 1: `AneOp.neConv` (fp16 1x1, 3x3 dense/depthwise, stride-1/2, quantized/palettized, fused ReLU/LUT). -/
def emitNeConvTask
    (target : Target) (totalTasks : Nat) (kernelBarSlot : UInt8)
    (pt : PreparedEmitTask) (sync : TaskSyncInfo) (act : ConvActivation) (cp : ConvTaskPlan) :
    Except String TaskDesc := do
  let taskId := pt.task.id
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let src1IsL2 := match pt.src1Storage with | .l2 _ _ => true | _ => false
  let resIsL2 := match pt.resStorage with | .l2 _ _ => true | _ => false
  let wSrc1Cfg ← encodeSrcPortCfgMulti "src1Cfg" isFirst src1IsL2
    sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe

  let sh := cp.shape
  let sparse := sh.isSparse
  let hq := sh.outHq; let wq := sh.outWq
  let ho := sh.outH; let wo := sh.outW
  let chs := chsBytesConv sh cp.tiling
  let dchs := dchsBytesConv sh cp.tiling
  let srcRow := srcRowStrideConv sh cp.tiling
  let resRow := resRowStrideConv sh cp.tiling

  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked sh.winReg "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked sh.hinReg "Hin")]
  let cinU32 ← natToU32Checked sh.cin "Cin"
  let wWout ← encodeWord (dim16Layout "Wout") #[("val", ← natToU32Checked wq "Wout")]
  let wHout ← encodeWord (dim16Layout "Hout") #[("val", ← natToU32Checked hq "Hout")]
  let coutU32 ← natToU32Checked sh.cout "Cout"
  let wConvCfg ← encodeWord convCfgLayout #[
    ("kw", ← natToU32Checked sh.kw "kw"), ("kh", ← natToU32Checked sh.kh "kh"),
    ("sx", ← natToU32Checked sh.sx "sx"), ("sy", ← natToU32Checked sh.sy "sy"),
    ("pl", ← natToU32Checked sh.padLeft "pl"), ("pt", ← natToU32Checked sh.padTop "pt"),
    ("hx", ← natToU32Checked sh.hx "hx"), ("vy", ← natToU32Checked sh.vy "vy")
  ]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked cp.tiling.tileHeight "TH")]

  let (bit27Val, wNeCfg, wNeOp, wNeScale, scalarBiasReg?, chunkSlots) ←
    match pt.packedQuantKernel? with
    | some pq =>
      let wide3x3 := false
      let hasLut := pq.lutPayload.isSome
      if hasLut && act.isRelu then
        throw s!"emitNeConvTask: cannot enable both relu and fused LUT on '{pt.task.name}'"
      let b27 := neCommonQuantBit27 wide3x3 pq.hasZeroPoint pq.format.wKind
      let wCfg ← encodeNeConvQuantCfgWord target pq.format.wKind pq.format.wWidth pq.hasZeroPoint
      let wOp ← encodeNeConvQuantOpWord pq.biasInKernel pq.format.isPalette pq.perLaneScale act.isRelu hasLut
      let wSc ← encodeWord neScaleExtLayout #[
        ("val", pq.tensorScaleFp16.toUInt32), ("pexp", ← natToU32Checked pq.scalePexp "scalePexp")
      ]
      let sb? ← some <$> encodeWord scalarBiasExtLayout #[
        ("val", 0), ("biasShift", ← natToU32Checked pq.biasShift "biasShift")
      ]
      pure (b27, wCfg, wOp, wSc, sb?, pq.slots)
    | none =>
      let some packed := pt.packedKernel? | throw s!"internal error: missing packed kernel on '{pt.task.name}'"
      let wide3x3 := false
      let hasLut := packed.lutPayload.isSome
      let neScaleVal : UInt32 := match packed.lutPayload with | some lp => lp.preScaleBits.toUInt32 | none => fp16OneBits
      let wCfg ← encodeWord (neCfgLayout target) #[("sparse", if sparse then 1 else 0)]
      let wOp ← encodeWord neOpLayout #[
        ("biasInKernel", if packed.biasInKernel then 1 else 0),
        ("relu", if act.isRelu && !hasLut then 1 else 0),
        ("lut", if hasLut then 1 else 0),
        ("edgePad", if sh.edgePad then 1 else 0)
      ]
      let wSc ← encodeWord neScaleLayout #[("val", neScaleVal)]
      let sb? ← if sh.effMode == .dense && sh.cout == 1 && !packed.biasInKernel then
          some <$> encodeWord scalarBiasLayout #[("val", packed.scalarBiasBits.toUInt32)]
        else pure none
      pure (if wide3x3 then 1 else 0, wCfg, wOp, wSc, sb?, packed.slots)

  let wNeCommon ← encodeNeConvCommonWord cp.tiling.shPref cp.tiling.shMax cp.tiling.f bit27Val
  let wNeTile ← encodeNeConvTileWord (effOcgConv sh cp.tiling) cp.tiling.fat cp.tiling.wu
  let wResCfg ← encodeResPortCfgMulti isFirst resIsL2 cp.direct
  let wKernStage ← encodeKernelStageMulti taskId isLast sparse

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin }, { byteAddr := regCin, value := cinU32 },
    { byteAddr := regWout, value := wWout }, { byteAddr := regHout, value := wHout }, { byteAddr := regCout, value := coutU32 },
    { byteAddr := regBatchN, value := 1 }, { byteAddr := regConvCfg, value := wConvCfg },
    { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCommon },
    { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
    { byteAddr := regNeCfg, value := wNeCfg }, { byteAddr := regNeOp, value := wNeOp },
    { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKernStage }
  ]
  if sh.edgePad then
    plain := plain.push { byteAddr := regCmpFlags, value := cmpFlagsEdgePad }
  if sh.effMode == .depthwise then
    plain := plain.push { byteAddr := regDwGroups, value := ← encodeWord dwGroupsLayout #[("perGroupIn", 1)] }
  if isFirst then
    plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }
  if let some sb := scalarBiasReg? then
    plain := plain.push { byteAddr := regScalarBias, value := sb }

  let mut barRecs : Array BarRegWrite := #[
    { baseByteAddr := regKernelBaseLo, barSlot := kernelBarSlot, values := #[← natToU32Checked pt.kernelBaseOff "kernelBaseLo", 0] }
  ]

  match pt.src1Storage with
  | .l2 base _ =>
    let (effBase, l2Chs, l2Row, _, _) :=
      croppedL2SrcGeometry base pt.task.src1L2Win sh.cin sh.hinReg sh.winReg
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked effBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
    ]
  | st =>
    let (slot, off, inRowSt, inPlaneSt) := match st with
      | .surface _ _ s bOff win _ =>
        let (wOff, rSt, pSt, _) := surfaceDmaWindow win sh.cin sh.h sh.w
        (s, bOff + wOff, rSt, pSt)
      | .dramScratch o _ =>
        let rSt := alignUp (2 * sh.w) dmaLineBytes
        (barSlotScratch, o, rSt, sh.h * rSt)
      | .l2 _ _ => (0, 0, 0, 0)
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked cp.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked srcRow "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked (sh.cin * chs) "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked (sh.cin * chs) "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked inRowSt "src1DmaRowStride" },
      { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked inPlaneSt "src1DmaPlaneStride" },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    let wSrc1Dep ← encodeSrcDepMulti "src1Dep" taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] }
    ]

  match pt.resStorage with
  | .l2 base _ =>
    let l2Chs := 2 * alignUp wo 8
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
      { byteAddr := regResChanStride, value := ← natToU32Checked l2Chs "resChanStride" },
      { byteAddr := regResRowStride, value := ← natToU32Checked (sh.cout * l2Chs) "resRowStride" }
    ]
  | st =>
    let (slot, off, depCode, outRowSt, outPlaneSt) := match st with
      | .surface _ _ s bOff win _ =>
        let (wOff, rSt, pSt, _) := surfaceDmaWindow win sh.cout ho wo
        (s, bOff + wOff, resDepCode target, rSt, pSt)
      | .dramScratch o _ =>
        let rSt := alignUp (2 * wo) dmaLineBytes
        (barSlotScratch, o, resDepCode target ||| resDepScratchFlags, rSt, ho * rSt)
      | .l2 _ _ => (0, 0, resDepCode target, 0, 0)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked cp.resStageBase "resBase" },
      { byteAddr := regResDmaRowStride, value := ← natToU32Checked outRowSt "resDmaRowStride" },
      { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked outPlaneSt "resDmaPlaneStride" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if !cp.direct then
      let resRowBytesU32 ← natToU32Checked (sh.cout * dchs) "resRowBytes"
      plain := plain ++ #[
        { byteAddr := regResChanStride, value := ← natToU32Checked dchs "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked resRow "resRowStride" },
        { byteAddr := regResRowBytesA, value := resRowBytesU32 },
        { byteAddr := regResRowBytesB, value := resRowBytesU32 }
      ]
    let wResDep ← encodeWord resDepLayout #[("code", depCode), ("task", taskIdU32), ("direct", if cp.direct then 1 else 0)]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  let wSlotOn ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", taskIdU32)]
  let wSlotOff ← encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", taskIdU32)]
  for s in [:16] do
    match chunkSlots.find? (fun cs => cs.slot == s) with
    | some cs =>
      plain := plain ++ #[
        { byteAddr := regChunkSlot s, value := wSlotOn },
        { byteAddr := regChunkOffset s, value := ← natToU32Checked cs.offset s!"chunkOffset[{s}]" },
        { byteAddr := regChunkSize s, value := ← natToU32Checked cs.size s!"chunkSize[{s}]" }
      ]
    | none =>
      if !isFirst then plain := plain.push { byteAddr := regChunkSlot s, value := wSlotOff }

  if isLast then plain := plain ++ (← outputStageWrites taskId)
  pure {
    taskId := taskId, logNE := cp.tiling.logNE, eneOverride := some (cp.tiling.logNE + 1),
    isFirst := isFirst, isLast := isLast, liveL2Mask := pt.task.liveL2Mask,
    plainWrites := plain, barWrites := barRecs,
    kernelRelocs := #[{ barRecIndex := 0, payloadWordIndex := 0 }]
  }

/-- Emitter 2: `AneOp.neAct` (`relu`, `copy`, LUT activations, NE pool, NE channel reduce). -/
def emitNeActTask
    (target : Target) (totalTasks : Nat) (kernelBarSlot : UInt8) (buffers : Array BufferStorage)
    (pt : PreparedEmitTask) (sync : TaskSyncInfo) (kind : NeActKind) : Except String TaskDesc := do
  let taskId := pt.task.id
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let src1IsL2 := match pt.src1Storage with | .l2 _ _ => true | _ => false
  let resIsL2 := match pt.resStorage with | .l2 _ _ => true | _ => false
  let wSrc1Cfg ← encodeSrcPortCfgMulti "src1Cfg" isFirst src1IsL2
    sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe

  match kind, pt.task.tilePlan with
  | .act actSpec, .neAct lp lutPayload? =>
    let dims := shape4DToDims pt.task.outShape
    let (isLut, isRelu, preScaleBits, shiftBits?) ← match actSpec with
      | .relu => pure (false, true, f16PosOne, none)
      | .copy => pure (false, false, f16PosOne, none)
      | .lut _ =>
        let some payload := lutPayload? | throw "internal error: missing LutPayload"
        pure (true, false, payload.preScaleBits, payload.inputShiftBits)
    let t := lp.tiling
    let stripW := t.stripWidth
    let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked dims.w "W")]
    let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked dims.h "H")]
    let cU32 ← natToU32Checked dims.c "C"
    let wDwGroups ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
    let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked t.tileHeight "TH")]
    let wNeCommon ← encodeNeConvCommonWord t.shPref t.shMax t.f 0
    let wNeTile ← encodeNeConvTileWord 0 t.fat t.wu
    let wResCfg ← encodeResPortCfgMulti isFirst resIsL2 lp.direct
    let wNeActOp ← encodeNeActOpWord shiftBits?.isSome isRelu isLut
    let wNeScale ← encodeWord neScaleLayout #[("val", preScaleBits.toUInt32)]

    let mut plain : Array RegWrite := #[
      { byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin }, { byteAddr := regCin, value := cU32 },
      { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin }, { byteAddr := regCout, value := cU32 },
      { byteAddr := regBatchN, value := 1 }, { byteAddr := regDwGroups, value := wDwGroups },
      { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCommon },
      { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
      { byteAddr := regNeOp, value := wNeActOp }, { byteAddr := regNeScale, value := wNeScale }
    ]
    if isFirst then plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }
    if let some shiftBits := shiftBits? then
      plain := plain ++ #[
        { byteAddr := regNeActShiftEn, value := ← encodeWord neActShiftEnLayout #[("enable", 1)] },
        { byteAddr := regScalarBias, value := ← encodeWord scalarBiasLayout #[("val", shiftBits.toUInt32)] }
      ]

    let mut barRecs : Array BarRegWrite := #[]
    let mut relocs : Array TaskReloc := #[]
    if isLut then
      let wKernStage ← encodeKernelStageMulti taskId isLast false
      let wLutCfg ← encodeNeActLutCfgWord taskId
      plain := plain ++ #[
        { byteAddr := regNeCfg, value := neActCfgValue }, { byteAddr := regKernelStage, value := wKernStage },
        { byteAddr := regLutCfg, value := wLutCfg }, { byteAddr := regLutSize, value := lutTableBytes.toUInt32 }
      ]
      barRecs := barRecs.push { baseByteAddr := regLutBaseLo, barSlot := kernelBarSlot, values := #[← natToU32Checked pt.kernelBaseOff "lutBaseLo", 0] }
      relocs := #[{ barRecIndex := 0, payloadWordIndex := 0 }]
    else if isLast then
      plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }

    match pt.src1Storage with
    | .l2 base _ =>
      let (effBase, l2Chs, l2Row, _, _) :=
        croppedL2SrcGeometry base pt.task.src1L2Win dims.c dims.h dims.w
      plain := plain ++ #[
        { byteAddr := regSrc1Base, value := ← natToU32Checked effBase "src1Base" },
        { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
        { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
      ]
    | st =>
      let effSrcStrip := max stripW 32
      let row := 2 * min (alignUp dims.w 8) effSrcStrip
      let u := dims.c * row
      let (slot, off, dmaRow, dmaPlane) := match st with
        | .surface _ _ s bOff win _ =>
          let (wOff, rSt, pSt, _) := surfaceDmaWindow win dims.c dims.h dims.w
          (s, bOff + wOff, rSt, pSt)
        | .dramScratch o _ =>
          let rSt := alignUp (2 * dims.w) dmaLineBytes
          (barSlotScratch, o, rSt, dims.h * rSt)
        | .l2 _ _ => (0, 0, 0, 0)
      plain := plain ++ #[
        { byteAddr := regSrc1Base, value := ← natToU32Checked lp.srcStageBase "src1Base" },
        { byteAddr := regSrc1ChanStride, value := ← natToU32Checked row "src1ChanStride" },
        { byteAddr := regSrc1RowStride, value := ← natToU32Checked u "src1RowStride" },
        { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked u "src1RowBytesA" },
        { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked dmaRow "src1DmaRowStride" },
        { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked dmaPlane "src1DmaPlaneStride" },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
      ]
      let wSrc1Dep ← encodeSrcDepMulti "src1Dep" taskId sync.src1DepKind sync.src1DepDist
      barRecs := barRecs ++ #[
        { baseByteAddr := regSrc1BaseLo, barSlot := slot, values := #[← natToU32Checked off "src1BaseLo", 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] }
      ]

    match pt.resStorage with
    | .l2 base _ =>
      let l2Chs := 2 * alignUp dims.w 8
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
        { byteAddr := regResChanStride, value := ← natToU32Checked l2Chs "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked (dims.c * l2Chs) "resRowStride" }
      ]
    | st =>
      let (slot, off, depCode, dmaRow, dmaPlane) := match st with
        | .surface _ _ s bOff win _ =>
          let (wOff, rSt, pSt, _) := surfaceDmaWindow win dims.c dims.h dims.w
          (s, bOff + wOff, resDepCode target, rSt, pSt)
        | .dramScratch o _ =>
          let rSt := alignUp (2 * dims.w) dmaLineBytes
          (barSlotScratch, o, resDepCode target ||| resDepScratchFlags, rSt, dims.h * rSt)
        | .l2 _ _ => (0, 0, resDepCode target, 0, 0)
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked lp.resStageBase "resBase" },
        { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" },
        { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked dmaPlane "resDmaPlaneStride" },
        { byteAddr := regResFmt, value := resFmtWordP1 }
      ]
      if !lp.direct then
        let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
        let du := dims.c * drow
        plain := plain ++ #[
          { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
          { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" },
          { byteAddr := regResRowBytesA, value := ← natToU32Checked du "resRowBytesA" },
          { byteAddr := regResRowBytesB, value := ← natToU32Checked du "resRowBytesB" }
        ]
      let wResDep ← encodeWord resDepLayout #[("code", depCode), ("task", taskIdU32), ("direct", if lp.direct then 1 else 0)]
      barRecs := barRecs ++ #[
        { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ]

    if isLast then plain := plain ++ (← outputStageWrites taskId)
    let h4Override : Option UInt32 :=
      if isFirst && isLast && actSpec == .copy then some taskHeaderWord4CopyConst else none
    pure {
      taskId := taskId, logNE := t.logNE, eneOverride := some (t.logNE + 1),
      header4Override := h4Override, isFirst := isFirst, isLast := isLast,
      liveL2Mask := pt.task.liveL2Mask, plainWrites := plain, barWrites := barRecs, kernelRelocs := relocs
    }

  | .nePool op .., .nePool np gh gw =>
    let dims := shape4DToDims buffers[pt.task.inputs[0]!]!.shape
    let srcLoc ← resolvedToPoolPortLoc s!"nePool '{pt.task.name}' src1" pt.src1Storage
    let resLoc ← resolvedToPoolPortLoc s!"nePool '{pt.task.name}' res" pt.resStorage
    buildNePoolTaskMulti target op dims gh gw np taskId totalTasks
      srcLoc resLoc sync pt.task.liveL2Mask

  | .channelReduce op, .neChannelReduce nc =>
    let dims := shape4DToDims buffers[pt.task.inputs[0]!]!.shape
    let srcLoc ← resolvedToPoolPortLoc s!"channelReduce '{pt.task.name}' src1" pt.src1Storage
    let resLoc ← resolvedToPoolPortLoc s!"channelReduce '{pt.task.name}' res" pt.resStorage
    buildNeChannelReduceTaskMulti target op dims nc taskId totalTasks
      srcLoc resLoc sync pt.task.liveL2Mask

  | _, _ => throw s!"internal error: neAct op/plan mismatch on '{pt.task.name}'"

/-- Emitter 3: `AneOp.neMatmul` (batched dynamic runtime-kernel NE matmul). -/
def emitNeMatmulTask
    (target : Target) (totalTasks : Nat) (pt : PreparedEmitTask) (sync : TaskSyncInfo)
    (heads m k nCols : Nat) (scaleBits : UInt16) (m0 totalM : Nat) (mmPlan : MatmulTaskPlan)
    (kernKeepLive : Bool) : Except String TaskDesc := do
  let effTotalM := if totalM == 0 then m else totalM
  let some aSt := pt.kernStorage? | throw s!"internal error: matmul '{pt.task.name}' missing kernel storage"
  let chunkSize := matmulChunkSize k
  let (kernSlot, kernOff, kernIsScratch) ← match aSt with
    | .surface _ _ slot bOff _ _ => pure (slot, bOff + m0 * chunkSize, false)
    | .dramScratch off _ => pure (barSlotScratch, off + m0 * chunkSize, true)
    | .l2 _ _ => throw s!"internal error: matmul '{pt.task.name}' kernel cannot be L2-resident"
  let toMmSrcLoc := fun
    | ResolvedStorage.surface _ _ slot bOff _ _ => MatmulPortLoc.surface slot bOff
    | ResolvedStorage.dramScratch off _ => MatmulPortLoc.dram off
    | ResolvedStorage.l2 base _ => MatmulPortLoc.l2 base
  let toMmResLoc := fun
    | ResolvedStorage.surface _ _ slot bOff _ _ => MatmulPortLoc.surface slot bOff
    | ResolvedStorage.dramScratch off _ => MatmulPortLoc.dram off
    | ResolvedStorage.l2 base _ => MatmulPortLoc.l2 base
  buildMatmulTaskMulti target heads m k nCols scaleBits mmPlan pt.task.id totalTasks
    kernSlot kernOff kernIsScratch pt.extProducerTask?
    (toMmSrcLoc pt.src1Storage) (toMmResLoc pt.resStorage) sync pt.task.liveL2Mask kernKeepLive effTotalM

/-- Emitter 4: `AneOp.dmaView` (general strided 4D/batched DMA view — supports DMA↔DMA, Surface→L2, L2→Surface). -/
def emitDmaViewTask
    (target : Target) (totalTasks : Nat) (pt : PreparedEmitTask) (sync : TaskSyncInfo)
    (vp : ViewTaskPlan) (cp : ViewCopy) : Except String TaskDesc := do
  let taskId := pt.task.id
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let srcIsL2 := match pt.src1Storage with | .l2 _ _ => true | _ => false
  let resIsL2 := match pt.resStorage with | .l2 _ _ => true | _ => false

  if !srcIsL2 && !resIsL2 then
    let (inSlot, inBase) ← match pt.src1Storage with
      | .surface _ _ slot bOff _ _ => pure (slot, bOff)
      | .dramScratch off _ => pure (barSlotScratch, off)
      | .l2 _ _ => throw "unreachable"
    let (outSlot, outBase, outIsScratch) ← match pt.resStorage with
      | .surface _ _ slot bOff _ _ => pure (slot, bOff, false)
      | .dramScratch off _ => pure (barSlotScratch, off, true)
      | .l2 _ _ => throw "unreachable"
    let effOutOff := outBase + cp.outOff
    let cp' : ViewCopy := { cp with inOff := inBase + cp.inOff, outOff := effOutOff }
    return ← buildViewTaskMulti target cp' vp taskId totalTasks inSlot outSlot outIsScratch sync pt.task.liveL2Mask

  -- L2-assisted `dmaView` (Surface->L2 `w_slice` or L2->Surface `w_stitch`, N=1, D=1, !transposeCW)
  let t := vp.tiling
  let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked cp.w "Win")]
  let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked cp.h "Hin")]
  let cU32 ← natToU32Checked cp.c "Cin"
  let wBatchN ← encodeWord (dim16Layout "BatchN") #[("val", 1)]
  let wDw ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
  let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked t.tileHeight "TH")]
  let wNeCommon ← encodeDmaViewCommonWord t.shPref t.shMax t.f false false
  let wNeTile ← encodeNeConvTileWord t.ocg t.fat t.wu
  let wSrc1Cfg ← encodeSrcPortCfgMulti "src1Cfg" isFirst srcIsL2
    sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe
  let wResCfg ← encodeResPortCfgMulti isFirst resIsL2 vp.direct

  let mut plain : Array RegWrite := #[
    { byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin }, { byteAddr := regCin, value := cU32 },
    { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin }, { byteAddr := regCout, value := cU32 },
    { byteAddr := regBatchN, value := wBatchN }, { byteAddr := regDwGroups, value := wDw },
    { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCommon },
    { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
    { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
    { byteAddr := regNeOp, value := neOpViewCopy }, { byteAddr := regNeScale, value := neScaleOne }
  ]
  if isFirst then plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }

  let mut barRecs : Array BarRegWrite := #[]
  let taskIdU32 ← natToU32Checked taskId "taskId"

  match pt.src1Storage with
  | .l2 base _ =>
    let l2Chs := 2 * alignUp cp.w 8
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked base "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked (cp.c * l2Chs) "src1RowStride" }
    ]
  | st =>
    let (inSlot, inBase) := match st with
      | .surface _ _ s bOff _ _ => (s, bOff)
      | .dramScratch o _ => (barSlotScratch, o)
      | .l2 _ _ => (0, 0)
    let srcChs := viewSrcChanStride cp t
    let u := cp.c * srcChs
    let srcRow := viewSrcRowStride cp t
    plain := plain ++ #[
      { byteAddr := regSrc1Base, value := ← natToU32Checked vp.srcStageBase "src1Base" },
      { byteAddr := regSrc1ChanStride, value := ← natToU32Checked srcChs "src1ChanStride" },
      { byteAddr := regSrc1RowStride, value := ← natToU32Checked srcRow "src1RowStride" },
      { byteAddr := regSrc1RowBytesA, value := ← natToU32Checked u "src1RowBytesA" },
      { byteAddr := regSrc1RowBytesB, value := ← natToU32Checked u "src1RowBytesB" },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }
    ]
    if cp.h > 1 then plain := plain.push { byteAddr := regSrc1DmaRowStride, value := ← natToU32Checked cp.inRowStride "src1DmaRowStride" }
    if cp.c > 1 then plain := plain.push { byteAddr := regSrc1DmaPlaneStride, value := ← natToU32Checked cp.inPlaneStride "src1DmaPlaneStride" }
    let wSrc1Dep ← encodeSrcDepMulti "src1Dep" taskId sync.src1DepKind sync.src1DepDist
    barRecs := barRecs ++ #[
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[← natToU32Checked (inBase + cp.inOff) "src1BaseLo", 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] }
    ]

  match pt.resStorage with
  | .l2 base _ =>
    let l2Chs := 2 * alignUp cp.w 8
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
      { byteAddr := regResChanStride, value := ← natToU32Checked l2Chs "resChanStride" },
      { byteAddr := regResRowStride, value := ← natToU32Checked (cp.c * l2Chs) "resRowStride" }
    ]
  | st =>
    let (outSlot, outOff, outIsScratch) := match st with
      | .surface _ _ s bOff _ _ => (s, bOff + cp.outOff, false)
      | .dramScratch o _ => (barSlotScratch, o + cp.outOff, true)
      | .l2 _ _ => (0, 0, false)
    plain := plain ++ #[
      { byteAddr := regResBase, value := ← natToU32Checked vp.resStageBase "resBase" },
      { byteAddr := regResFmt, value := resFmtWordP1 }
    ]
    if !vp.direct then
      let resChs := viewResChanStride cp t
      let resRowBytes := cp.c * resChs
      let resRow := viewResRowStride cp t
      plain := plain ++ #[
        { byteAddr := regResChanStride, value := ← natToU32Checked resChs "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked resRow "resRowStride" },
        { byteAddr := regResRowBytesA, value := ← natToU32Checked resRowBytes "resRowBytesA" },
        { byteAddr := regResRowBytesB, value := ← natToU32Checked resRowBytes "resRowBytesB" }
      ]
    if cp.h > 1 then plain := plain.push { byteAddr := regResDmaRowStride, value := ← natToU32Checked cp.outRowStride "resDmaRowStride" }
    if cp.c > 1 then plain := plain.push { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked cp.outPlaneStride "resDmaPlaneStride" }
    let resDepC := if outIsScratch then resDepCode target ||| resDepScratchFlags else resDepCode target
    let wResDep ← encodeWord resDepLayout #[("code", resDepC), ("task", taskIdU32), ("direct", if vp.direct then 1 else 0)]
    barRecs := barRecs ++ #[
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[← natToU32Checked outOff "resBaseLo", 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
    ]

  if isLast then
    plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
    plain := plain ++ (← outputStageWrites taskId)

  pure {
    taskId := taskId, logNE := t.logNE, eneOverride := some (t.logNE + 1),
    isFirst := isFirst, isLast := isLast, liveL2Mask := pt.task.liveL2Mask,
    plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
  }

/-- Emit DRAM-backed source DMA and L2 staging registers for a PE task's `src1` or `src2` port. -/
private def emitPeDramSrcRegs
    (isSrc2 whole : Bool) (dims : TensorDims) (stageBase stripW totalTasks taskId depKind depDist : Nat)
    (st : ResolvedStorage) : Except String (Array RegWrite × Array BarRegWrite) := do
  let row := 2 * (if whole then alignUp dims.w 8 else min (alignUp dims.w 8) (max stripW 32))
  let u := dims.c * row
  let (slot, off, dmaRow, dmaPlane) := match st with
    | .surface _ _ s bOff win _ =>
      let (wOff, rSt, pSt, _) := surfaceDmaWindow win dims.c dims.h dims.w
      (s, bOff + wOff, rSt, pSt)
    | .dramScratch o _ =>
      let rSt := alignUp (2 * dims.w) dmaLineBytes
      (barSlotScratch, o, rSt, dims.h * rSt)
    | .l2 _ _ => (0, 0, 0, 0)
  let pfx := if isSrc2 then "src2" else "src1"
  let mut plain : Array RegWrite := #[
    { byteAddr := if isSrc2 then regSrc2Base else regSrc1Base, value := ← natToU32Checked stageBase s!"{pfx}Base" },
    { byteAddr := if isSrc2 then regSrc2ChanStride else regSrc1ChanStride, value := ← natToU32Checked row s!"{pfx}ChanStride" },
    { byteAddr := if isSrc2 then regSrc2RowStride else regSrc1RowStride, value := ← natToU32Checked u s!"{pfx}RowStride" },
    { byteAddr := if isSrc2 then regSrc2RowBytesA else regSrc1RowBytesA, value := ← natToU32Checked u s!"{pfx}RowBytesA" },
    { byteAddr := if isSrc2 then regSrc2RowBytesB else regSrc1RowBytesB, value := ← natToU32Checked u s!"{pfx}RowBytesB" },
    { byteAddr := if isSrc2 then regSrc2DmaCfg else regSrc1DmaCfg, value := src1DmaCfgValue }
  ]
  if dims.h > 1 || totalTasks == 1 then
    plain := plain.push {
      byteAddr := if isSrc2 then regSrc2DmaRowStride else regSrc1DmaRowStride
      value := ← natToU32Checked dmaRow s!"{pfx}DmaRowStride"
    }
  if dims.c > 1 || totalTasks == 1 then
    plain := plain.push {
      byteAddr := if isSrc2 then regSrc2DmaPlaneStride else regSrc1DmaPlaneStride
      value := ← natToU32Checked dmaPlane s!"{pfx}DmaPlaneStride"
    }
  plain := plain.push { byteAddr := if isSrc2 then regSrc2Fmt else regSrc1Fmt, value := srcFmtWordP1 }
  let wDep ← encodeSrcDepMulti s!"{pfx}Dep" taskId depKind depDist
  let barRecs : Array BarRegWrite := #[
    {
      baseByteAddr := if isSrc2 then regSrc2BaseLo else regSrc1BaseLo
      barSlot := slot
      values := #[← natToU32Checked off s!"{pfx}BaseLo", 0]
    },
    { baseByteAddr := if isSrc2 then regSrc2Dep else regSrc1Dep, barSlot := barSlotConfigZero, values := #[wDep] }
  ]
  pure (plain, barRecs)

/-- Emitter 5: `AneOp.pe` (unary, binary broadcast, PE pool, PE reduce). -/
def emitPeTask
    (target : Target) (totalTasks : Nat) (buffers : Array BufferStorage)
    (pt : PreparedEmitTask) (sync : TaskSyncInfo) (peOp : PeMachineOp) : Except String TaskDesc := do
  let taskId := pt.task.id
  let isFirst := taskId == 0
  let isLast := taskId + 1 == totalTasks
  let taskIdU32 ← natToU32Checked taskId "taskId"
  let src1IsL2 := match pt.src1Storage with | .l2 _ _ => true | _ => false
  let resIsL2 := match pt.resStorage with | .l2 _ _ => true | _ => false
  let wSrc1Cfg ← encodeSrcPortCfgMulti "src1Cfg" isFirst src1IsL2
    sync.src1WaitNe5 sync.src1WaitPe22 sync.src1HandoffNe sync.src1HandoffPe

  match peOp, pt.task.tilePlan with
  | .unary op, .pe pp =>
    let dims := pp.outDims
    let stripW := peStripWidth pp.tiling.k
    let th := pp.tiling.tileHeight
    let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked dims.w "W")]
    let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked dims.h "H")]
    let cU32 ← natToU32Checked dims.c "C"
    let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked th "TH")]
    let wPeCommon ← encodeWord peCommonLayout #[("mode", peCommonOneSrcValue)]
    let wPeTile ← encodePeTileWord false pp.tiling.k th
    let wResCfg ← encodeResPortCfgMulti isFirst resIsL2 pp.direct

    let mut plain : Array RegWrite := #[
      { byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin }, { byteAddr := regCin, value := cU32 },
      { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin }, { byteAddr := regCout, value := cU32 },
      { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
      { byteAddr := regPeCommon, value := wPeCommon }, { byteAddr := regPeTile, value := wPeTile },
      { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg }
    ]
    if isFirst then plain := plain.push { byteAddr := regSrc2Cfg, value := src2CfgValue }
    match op with
    | .abs => plain := plain.push { byteAddr := regPeOp, value := peOpAbsValue }
    | .square => plain := plain.push { byteAddr := regPeOp, value := peOpSquareValue }
    | .chain inScale bias scale =>
      if let some b := bias then plain := plain.push { byteAddr := regPeBias, value := f16ToF32Bits b }
      if let some s := scale then plain := plain.push { byteAddr := regPeScale, value := f16ToF32Bits s }
      if let some ins := inScale then plain := plain.push { byteAddr := regPeInScale, value := f16ToF32Bits ins }
    | .binary .. => throw "internal error: binary op in pe unary emitter"

    let mut barRecs : Array BarRegWrite := #[]
    match pt.src1Storage with
    | .l2 base _ =>
      let (effBase, l2Chs, l2Row, _, _) :=
        croppedL2SrcGeometry base pt.task.src1L2Win dims.c dims.h dims.w
      plain := plain ++ #[
        { byteAddr := regSrc1Base, value := ← natToU32Checked effBase "src1Base" },
        { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
        { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
      ]
    | st =>
      let (dp, db) ← emitPeDramSrcRegs false false dims pp.src1StageBase stripW totalTasks taskId
        sync.src1DepKind sync.src1DepDist st
      plain := plain ++ dp
      barRecs := barRecs ++ db

    match pt.resStorage with
    | .l2 base _ =>
      let l2Chs := 2 * alignUp dims.w 8
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
        { byteAddr := regResChanStride, value := ← natToU32Checked l2Chs "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked (dims.c * l2Chs) "resRowStride" }
      ]
    | st =>
      let (slot, off, depCode, dmaRow, dmaPlane) := match st with
        | .surface _ _ s bOff win _ =>
          let (wOff, rSt, pSt, _) := surfaceDmaWindow win dims.c dims.h dims.w
          (s, bOff + wOff, resDepCode target, rSt, pSt)
        | .dramScratch o _ =>
          let rSt := alignUp (2 * dims.w) dmaLineBytes
          (barSlotScratch, o, resDepCode target ||| resDepScratchFlags, rSt, dims.h * rSt)
        | .l2 _ _ => (0, 0, resDepCode target, 0, 0)
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked pp.resStageBase "resBase" },
        { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" },
        { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked dmaPlane "resDmaPlaneStride" },
        { byteAddr := regResFmt, value := resFmtWordP1 }
      ]
      if !pp.direct then
        let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
        let du := dims.c * drow
        plain := plain ++ #[
          { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
          { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" },
          { byteAddr := regResRowBytesA, value := ← natToU32Checked du "resRowBytesA" },
          { byteAddr := regResRowBytesB, value := ← natToU32Checked du "resRowBytesB" }
        ]
      let wResDep ← encodeWord resDepLayout #[("code", depCode), ("task", taskIdU32), ("direct", if pp.direct then 1 else 0)]
      barRecs := barRecs ++ #[
        { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ]

    if isLast then
      plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
      plain := plain ++ (← outputStageWrites taskId)
    pure {
      taskId := taskId, logNE := 0, eneOverride := some 0,
      isFirst := isFirst, isLast := isLast, liveL2Mask := pt.task.liveL2Mask,
      plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
    }

  | .binary binOp _, .pe pp =>
    let outDims := pp.outDims
    let hw1 := pp.hwSrc1
    let hw2 := pp.hwSrc2?.getD outDims
    let stripW := peStripWidth pp.tiling.k
    let th := pp.tiling.tileHeight
    let s2St := pt.src2Storage?.get!
    let src2IsL2 := match s2St with | .l2 _ _ => true | _ => false
    let wSrc2Cfg ← encodeSrcPortCfgMulti "src2Cfg" isFirst src2IsL2
      sync.src2WaitNe5 sync.src2WaitPe22 sync.src2HandoffNe sync.src2HandoffPe
    let wWin ← encodeWord (dim16Layout "Win") #[("val", ← natToU32Checked outDims.w "W")]
    let wHin ← encodeWord (dim16Layout "Hin") #[("val", ← natToU32Checked outDims.h "H")]
    let cU32 ← natToU32Checked outDims.c "C"
    let wTH ← encodeWord (dim16Layout "TH") #[("val", ← natToU32Checked th "TH")]
    let wPeCommon ← encodeWord peCommonLayout #[("mode", peCommonTwoSrcValue)]
    let wPeTile ← encodePeTileWord true pp.tiling.k th
    let wPeBcast ← encodePeBcastWord hw1 hw2 outDims
    let wResCfg ← encodeResPortCfgMulti isFirst resIsL2 pp.direct

    let mut plain : Array RegWrite := #[
      { byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin }, { byteAddr := regCin, value := cU32 },
      { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin }, { byteAddr := regCout, value := cU32 },
      { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
      { byteAddr := regPeCommon, value := wPeCommon }, { byteAddr := regPeTile, value := wPeTile },
      { byteAddr := regPeBcast, value := wPeBcast }, { byteAddr := regTargetCfg, value := 0 },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regSrc2Cfg, value := wSrc2Cfg },
      { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regPeOp, value := binOp.regValue }
    ]

    let mut barRecs : Array BarRegWrite := #[]
    match pt.src1Storage with
    | .l2 base _ =>
      let (effBase, l2Chs, l2Row, _, _) :=
        croppedL2SrcGeometry base pt.task.src1L2Win hw1.c hw1.h hw1.w
      plain := plain ++ #[
        { byteAddr := regSrc1Base, value := ← natToU32Checked effBase "src1Base" },
        { byteAddr := regSrc1ChanStride, value := ← natToU32Checked l2Chs "src1ChanStride" },
        { byteAddr := regSrc1RowStride, value := ← natToU32Checked l2Row "src1RowStride" }
      ]
    | st =>
      let whole1 := hw1.c == 1 && hw1.h == 1 && hw1.w > 1 && outDims.h > 1 && th < outDims.h
      let (dp, db) ← emitPeDramSrcRegs false whole1 hw1 pp.src1StageBase stripW totalTasks taskId
        sync.src1DepKind sync.src1DepDist st
      plain := plain ++ dp
      barRecs := barRecs ++ db

    match s2St with
    | .l2 base _ =>
      let (effBase, l2Chs, l2Row, _, _) :=
        croppedL2SrcGeometry base pt.task.src2L2Win hw2.c hw2.h hw2.w
      plain := plain ++ #[
        { byteAddr := regSrc2Base, value := ← natToU32Checked effBase "src2Base" },
        { byteAddr := regSrc2ChanStride, value := ← natToU32Checked l2Chs "src2ChanStride" },
        { byteAddr := regSrc2RowStride, value := ← natToU32Checked l2Row "src2RowStride" }
      ]
    | st =>
      let whole2 := hw2.c == 1 && hw2.h == 1 && hw2.w > 1 && outDims.h > 1 && th < outDims.h
      let (dp, db) ← emitPeDramSrcRegs true whole2 hw2 pp.src2StageBase stripW totalTasks taskId
        sync.src2DepKind sync.src2DepDist st
      plain := plain ++ dp
      barRecs := barRecs ++ db

    match pt.resStorage with
    | .l2 base _ =>
      let l2Chs := 2 * alignUp outDims.w 8
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked base "resBase" },
        { byteAddr := regResChanStride, value := ← natToU32Checked l2Chs "resChanStride" },
        { byteAddr := regResRowStride, value := ← natToU32Checked (outDims.c * l2Chs) "resRowStride" }
      ]
    | st =>
      let (slot, off, depCode, dmaRow, dmaPlane) := match st with
        | .surface _ _ s bOff win _ =>
          let (wOff, rSt, pSt, _) := surfaceDmaWindow win outDims.c outDims.h outDims.w
          (s, bOff + wOff, resDepCode target, rSt, pSt)
        | .dramScratch o _ =>
          let rSt := alignUp (2 * outDims.w) dmaLineBytes
          (barSlotScratch, o, resDepCode target ||| resDepScratchFlags, rSt, outDims.h * rSt)
        | .l2 _ _ => (0, 0, resDepCode target, 0, 0)
      plain := plain ++ #[
        { byteAddr := regResBase, value := ← natToU32Checked pp.resStageBase "resBase" },
        { byteAddr := regResDmaRowStride, value := ← natToU32Checked dmaRow "resDmaRowStride" },
        { byteAddr := regResDmaPlaneStride, value := ← natToU32Checked dmaPlane "resDmaPlaneStride" },
        { byteAddr := regResFmt, value := resFmtWordP1 }
      ]
      if !pp.direct then
        let drow := 2 * min (alignUp outDims.w 8) (max stripW 32)
        let du := outDims.c * drow
        plain := plain ++ #[
          { byteAddr := regResChanStride, value := ← natToU32Checked drow "resChanStride" },
          { byteAddr := regResRowStride, value := ← natToU32Checked du "resRowStride" },
          { byteAddr := regResRowBytesA, value := ← natToU32Checked du "resRowBytesA" },
          { byteAddr := regResRowBytesB, value := ← natToU32Checked du "resRowBytesB" }
        ]
      let wResDep ← encodeWord resDepLayout #[("code", depCode), ("task", taskIdU32), ("direct", if pp.direct then 1 else 0)]
      barRecs := barRecs ++ #[
        { baseByteAddr := regResBaseLo, barSlot := slot, values := #[← natToU32Checked off "resBaseLo", 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ]

    if isLast then
      plain := plain.push { byteAddr := regKernelStage, value := kernelStageNoKernValue }
      plain := plain ++ (← outputStageWrites taskId)
    pure {
      taskId := taskId, logNE := 0, eneOverride := some 0,
      isFirst := isFirst, isLast := isLast, liveL2Mask := pt.task.liveL2Mask,
      plainWrites := plain, barWrites := barRecs, kernelRelocs := #[]
    }

  | .pool op _ _ _ _ _ excl, .pePool pp gh gw =>
    let dims := shape4DToDims buffers[pt.task.inputs[0]!]!.shape
    let srcLoc ← resolvedToPoolPortLoc s!"pePool '{pt.task.name}' src1" pt.src1Storage
    let resLoc ← resolvedToPoolPortLoc s!"pePool '{pt.task.name}' res" pt.resStorage
    buildPePoolTaskMulti target op excl dims gh gw pp taskId totalTasks
      srcLoc resLoc sync pt.task.liveL2Mask

  | .reduce op axes eps, .peReduce pr =>
    let dims := shape4DToDims buffers[pt.task.inputs[0]!]!.shape
    let srcLoc ← resolvedToPoolPortLoc s!"peReduce '{pt.task.name}' src1" pt.src1Storage
    let resLoc ← resolvedToPoolPortLoc s!"peReduce '{pt.task.name}' res" pt.resStorage
    buildPeReduceTaskMulti target op axes eps dims pr taskId totalTasks
      srcLoc resLoc sync pt.task.liveL2Mask

  | _, _ => throw s!"internal error: pe op/plan mismatch on '{pt.task.name}'"


end Vane.Backend.SyncAndEmit
