module

public import Vane.Machine.Types

@[expose] public section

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
-- Compiled Machine Artifact
-- ============================================================================

/-- Complete verified compilation artifact emitted from L3 `MachineProgram`. -/
structure CompiledMachineProgram where
  machine : MachineProgram
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections
  verifySummary : TaskVerifySummary

-- ============================================================================
-- Register & Sync Bit Encoders (Single Source of Truth)
-- ============================================================================

def encodeSrcPortCfgMulti
    (name : String) (isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe : Bool) : Except String UInt32 :=
  encodeWord (portCfgMultiLayout name) #[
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

def encodeResPortCfgMulti (isFirst isL2 direct : Bool) : Except String UInt32 :=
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

def encodeSrcDepMulti (name : String) (taskId depKind depDist : Nat) : Except String UInt32 := do
  let tU32 ← natToU32Checked taskId s!"{name} task"
  let kU32 ← natToU32Checked depKind s!"{name} depKind"
  let dU32 ← natToU32Checked depDist s!"{name} depDist"
  encodeWord (srcDepMultiLayout name) #[
    ("code", srcDepCodeDma), ("task", tU32), ("depDist", dU32), ("depKind", kU32)
  ]

def encodeKernelStageMulti (taskId : Nat) (isLast isSparse : Bool) : Except String UInt32 := do
  let stageU32 ← natToU32Checked (taskId + 1) "kernelStage.stage"
  encodeWord kernelStageMultiLayout #[
    ("sparse", if isSparse then 1 else 0), ("kernEn", 1),
    ("isLast", if isLast then 1 else 0), ("kernCfg", 1), ("stage", stageU32)
  ]

def outputStageWrites (taskId : Nat) : Except String (Array RegWrite) := do
  let taskIdU32 ← natToU32Checked taskId "out2 taskId"
  let wOut2 ← encodeWord out2Layout #[("form", out2FormValue), ("task", taskIdU32)]
  pure #[
    { byteAddr := regOut0, value := out0Value },
    { byteAddr := regOut1, value := out1Value },
    { byteAddr := regOut2, value := wOut2 },
    { byteAddr := regOut3, value := out3Value },
    { byteAddr := regOut4, value := out4Value },
    { byteAddr := regOut5, value := out5Value }
  ]

def dramSpanDims (c h w : Nat) : Nat :=
  let row := alignUp (2 * w) dmaLineBytes
  c * h * row

-- ============================================================================
-- Phase 1: Kernel Packing & Exact L2/DRAM Access Footprint Extraction
-- ============================================================================

structure ConvKernCacheKey where
  weightGroupId : Nat
  kernelSize : Nat
  mode : Conv3x3Mode
  cin : Nat
  cout : Nat
  stride : Nat
  act : ConvActivation
  hasBias : Bool
  quantFmt? : Option QuantFormat := none
  logNE : Nat
  f : Nat
  fat : Nat
  ocg : Nat
  hx : Nat := 1
  vy : Nat := 1
  deriving BEq

structure PreparedEmitTask where
  task : MachineTask
  src1Storage : ResolvedStorage
  src2Storage? : Option ResolvedStorage
  resStorage : ResolvedStorage
  l2Accesses : Array VerifiedL2Access
  dramAccesses : Array VerifiedDramAccess
  hasSrc1Dma : Bool
  hasSrc2Dma : Bool
  packedKernel? : Option PackedKernel := none
  packedQuantKernel? : Option PackedQuantKernel := none
  kernelBaseOff : Nat := 0
  src1L2Producer? : Option Nat := none
  kernStorage? : Option ResolvedStorage := none
  extProducerTask? : Option Nat := none
  deriving Inhabited

end Vane.Backend.SyncAndEmit

end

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

private def surfNameAt (allSurfs : Array SurfaceSpec) (idx : Nat) : String :=
  match allSurfs[idx]? with
  | some s => s.shortName
  | none => s!"s{idx}"

/-- Compute `(effBase, l2Chs, l2Row, fullL2Bytes, exactL2Bytes)` for an L2-resident source port
    optionally cropped via `SurfaceWindow` (`rowOffset` and/or `colOffset`/`fullW`). -/
def croppedL2SrcGeometry (base : Nat) (win : SurfaceWindow) (c h w : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let effW := if win.fullW > 0 then win.fullW else w
  let l2Chs := 2 * alignUp effW 8
  let l2Row := c * l2Chs
  let effBase := base + win.rowOffset * l2Row + 2 * win.colOffset
  let fullL2Bytes := alignUp (h * l2Row) dmaLineBytes
  let exactL2Bytes :=
    if c == 0 || h == 0 then 0
    else alignUp ((h - 1) * l2Row + (c - 1) * l2Chs + 2 * w) dmaLineBytes
  (effBase, l2Chs, l2Row, fullL2Bytes, exactL2Bytes)

def buildPreparedEmitTasks (mp : MachineProgram) :
    Except String (Array PreparedEmitTask × ByteArray) := do
  let allSurfs := mp.allSurfaces
  let n := mp.tasks.size
  let mut kernBuf := ByteArray.empty
  let mut convKernCache : Array (ConvKernCacheKey × ByteArray × Option ByteArray × Option ByteArray × Nat × PackedKernel) := #[]
  let mut quantKernCache : Array (ConvKernCacheKey × QuantWeightSpec × Option ByteArray × Option ByteArray × Nat × PackedQuantKernel) := #[]
  let mut lutKernCache : Array (Nat × ByteArray × Nat) := #[]
  let mut out : Array PreparedEmitTask := Array.mkEmpty n

  -- Track latest L2 writer task index for each L2 base range `(base, bytes)`
  let mut l2Writers : Array (Nat × Nat × Nat) := #[] -- (base, bytes, taskIdx)
  let findL2Prod := fun (ws : Array (Nat × Nat × Nat)) (base bytes : Nat) => Id.run do
    let mut best : Option Nat := none
    for (b, sz, tid) in ws do
      if b == base && sz == bytes then best := some tid
    return best

  for i in [:n] do
    let mt := mp.tasks[i]!
    let resSt ← resolveBufferStorage mp.buffers mt.output
    let mut src1St ← resolveBufferStorage mp.buffers mt.inputs[0]!
    let mut src2St? : Option ResolvedStorage := none
    let mut l2Accs : Array VerifiedL2Access := #[]
    let mut dramAccs : Array VerifiedDramAccess := #[]
    let mut packedKern? : Option PackedKernel := none
    let mut packedQuantKern? : Option PackedQuantKernel := none
    let mut kernBaseOff : Nat := 0
    let mut kernSt? : Option ResolvedStorage := none
    let mut extProd? : Option Nat := none

    match mt.op, mt.tilePlan with
    | .neConv _ _ _ _ _ _ _ _ weight bias act _ wgId _ _ _ _, .neConv cp lp? _ =>
      let qFmt? : Option QuantFormat := match weight with | .quant q => some q.format | .fp16 _ => none
      let cKey : ConvKernCacheKey := {
        weightGroupId := wgId
        kernelSize := if cp.shape.kh == cp.shape.kw then cp.shape.kh else cp.shape.kh * 64 + cp.shape.kw
        mode := cp.shape.effMode
        cin := cp.shape.cin
        cout := cp.shape.cout
        stride := if cp.shape.sy == cp.shape.sx then cp.shape.sy else cp.shape.sy * 8 + cp.shape.sx
        act := act
        hasBias := bias.isSome
        quantFmt? := qFmt?
        logNE := cp.tiling.logNE
        f := cp.tiling.f
        fat := cp.tiling.fat
        ocg := cp.tiling.ocg
        hx := cp.shape.hx
        vy := cp.shape.vy
      }
      match weight with
      | .quant q =>
        let lutBytes? := lp?.map (·.bytes)
        let cached? :=
          if wgId == 0 then none
          else quantKernCache.find? fun (k, cq, cb, cl, _, _) =>
            k == cKey && cq == q && cb == bias && cl == lutBytes?
        let (kOff, packed) ← match cached? with
          | some (_, _, _, _, off, p) => pure (off, p)
          | none =>
            kernBuf := padToAlign kernBuf dmaLineBytes
            let newOff := kernBuf.size
            let p ← packQuantKernel mp.target cp.shape cp.tiling q bias lp?
            kernBuf := kernBuf ++ p.bytes
            if wgId != 0 then
              quantKernCache := quantKernCache.push (cKey, q, bias, lutBytes?, newOff, p)
            pure (newOff, p)
        kernBaseOff := kOff
        packedQuantKern? := some packed
        for cs in packed.slots do
          dramAccs := dramAccs.push { resource := .kernel, lo := kOff + cs.offset, hi := kOff + cs.offset + cs.size, isWrite := false, port := .kernel }
      | .fp16 wBytes =>
        let lutBytes? := lp?.map (·.bytes)
        let cached? :=
          if wgId == 0 then none
          else convKernCache.find? fun (k, cw, cb, cl, _, _) =>
            k == cKey && cw == wBytes && cb == bias && cl == lutBytes?
        let (kOff, packed) ← match cached? with
          | some (_, _, _, _, off, p) => pure (off, p)
          | none =>
            kernBuf := padToAlign kernBuf dmaLineBytes
            let newOff := kernBuf.size
            let p ← packConvKernelChunks mp.target cp.shape cp.tiling wBytes bias lp?
            kernBuf := kernBuf ++ p.bytes
            if wgId != 0 then
              convKernCache := convKernCache.push (cKey, wBytes, bias, lutBytes?, newOff, p)
            pure (newOff, p)
        kernBaseOff := kOff
        packedKern? := some packed
        for cs in packed.slots do
          dramAccs := dramAccs.push { resource := .kernel, lo := kOff + cs.offset, hi := kOff + cs.offset + cs.size, isWrite := false, port := .kernel }

      let sh := cp.shape
      match src1St with
      | .l2 base bytes =>
        if mt.src1L2Win.rowOffset > 0 || mt.src1L2Win.fullH > 0 || mt.src1L2Win.colOffset > 0 || mt.src1L2Win.fullW > 0 then
          let (effBase, _, _, fullL2Bytes, exactL2Bytes) :=
            croppedL2SrcGeometry base mt.src1L2Win sh.cin sh.hinReg sh.winReg
          l2Accs := l2Accs.push {
            lo := effBase
            hi := effBase + fullL2Bytes
            isWrite := false
            role := .src1L2
            readEnd := effBase + exactL2Bytes
          }
        else
          l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        let sz := srcL2BytesConv sh cp.tiling
        l2Accs := l2Accs.push { lo := cp.srcStageBase, hi := cp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        let span := dramSpanDims sh.cin sh.h sh.w
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + span, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff win _ =>
        let sz := srcL2BytesConv sh cp.tiling
        l2Accs := l2Accs.push { lo := cp.srcStageBase, hi := cp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        let (wOff, _, _, ext) := surfaceDmaWindow win sh.cin sh.h sh.w
        let actOff := bOff + wOff
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := actOff, hi := actOff + ext, isWrite := false, port := .src1Dma }

      match resSt with
      | .l2 base bytes =>
        l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        let sz := if cp.direct then neDirectResBytes cp.tiling.f cp.tiling.fat cp.tiling.wu (effOcgConv sh cp.tiling) * sh.phases
                  else cp.tiling.tileHeight * sh.vy * resRowStrideConv sh cp.tiling
        l2Accs := l2Accs.push { lo := cp.resStageBase, hi := cp.resStageBase + sz, isWrite := true, role := .resStage }
        let span := dramSpanDims sh.cout sh.outH sh.outW
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + span, isWrite := true, port := .resDma, coverage := .dense off (off + span) }
      | .surface idx _ _ bOff win _ =>
        let sz := if cp.direct then neDirectResBytes cp.tiling.f cp.tiling.fat cp.tiling.wu (effOcgConv sh cp.tiling) * sh.phases
                  else cp.tiling.tileHeight * sh.vy * resRowStrideConv sh cp.tiling
        l2Accs := l2Accs.push { lo := cp.resStageBase, hi := cp.resStageBase + sz, isWrite := true, role := .resStage }
        let (wOff, _, _, ext) := surfaceDmaWindow win sh.cout sh.outH sh.outW
        let actOff := bOff + wOff
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := actOff, hi := actOff + ext, isWrite := true, port := .resDma }

    | .pe (.unary _) _, .pe pp =>
      let dims := pp.outDims
      let effStripW := max (peStripWidth pp.tiling.k) 32
      let row1 := 2 * min (alignUp dims.w 8) effStripW
      let sz1 := (if dims.h > 1 then pp.tiling.tileHeight else 1) * (dims.c * row1)
      match src1St with
      | .l2 base bytes =>
        if mt.src1L2Win.rowOffset > 0 || mt.src1L2Win.fullH > 0 || mt.src1L2Win.colOffset > 0 || mt.src1L2Win.fullW > 0 then
          let (effBase, _, _, fullL2Bytes, exactL2Bytes) :=
            croppedL2SrcGeometry base mt.src1L2Win dims.c dims.h dims.w
          l2Accs := l2Accs.push {
            lo := effBase, hi := effBase + fullL2Bytes, isWrite := false, role := .src1L2,
            readEnd := effBase + exactL2Bytes
          }
        else
          l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.src1StageBase, hi := pp.src1StageBase + sz1, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := pp.src1StageBase, hi := pp.src1StageBase + sz1, isWrite := true, role := .src1Stage }
        let (wOff, _, _, ext) := surfaceDmaWindow win dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := false, port := .src1Dma }

      let szRes := if pp.direct then peDirectResBytes dims.c row1 pp.tiling.tileHeight else pp.tiling.tileHeight * (dims.c * row1)
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + szRes, isWrite := true, role := .resStage }
        let span := dramSpanDims dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + span, isWrite := true, port := .resDma, coverage := .dense off (off + span) }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + szRes, isWrite := true, role := .resStage }
        let (wOff, _, _, ext) := surfaceDmaWindow win dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := true, port := .resDma }

    | .pe (.binary _ rev) _, .pe pp =>
      let b1 := if rev then mt.inputs[1]! else mt.inputs[0]!
      let b2 := if rev then mt.inputs[0]! else mt.inputs[1]!
      src1St ← resolveBufferStorage mp.buffers b1
      let s2St ← resolveBufferStorage mp.buffers b2
      src2St? := some s2St
      let outDims := pp.outDims
      let hw1 := pp.hwSrc1
      let hw2 := pp.hwSrc2?.getD outDims
      let effStripW := max (peStripWidth pp.tiling.k) 32
      let th := pp.tiling.tileHeight
      let whole1 := hw1.c == 1 && hw1.h == 1 && hw1.w > 1 && outDims.h > 1 && th < outDims.h
      let row1 := 2 * (if whole1 then alignUp hw1.w 8 else min (alignUp hw1.w 8) effStripW)
      let sz1 := (if hw1.h > 1 then th else 1) * (hw1.c * row1)
      match src1St with
      | .l2 base bytes =>
        if mt.src1L2Win.rowOffset > 0 || mt.src1L2Win.fullH > 0 || mt.src1L2Win.colOffset > 0 || mt.src1L2Win.fullW > 0 then
          let (effBase, _, _, fullL2Bytes, exactL2Bytes) :=
            croppedL2SrcGeometry base mt.src1L2Win hw1.c hw1.h hw1.w
          l2Accs := l2Accs.push {
            lo := effBase, hi := effBase + fullL2Bytes, isWrite := false, role := .src1L2,
            readEnd := effBase + exactL2Bytes
          }
        else
          l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.src1StageBase, hi := pp.src1StageBase + sz1, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims hw1.c hw1.h hw1.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := pp.src1StageBase, hi := pp.src1StageBase + sz1, isWrite := true, role := .src1Stage }
        let (wOff, _, _, ext) := surfaceDmaWindow win hw1.c hw1.h hw1.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := false, port := .src1Dma }

      let whole2 := hw2.c == 1 && hw2.h == 1 && hw2.w > 1 && outDims.h > 1 && th < outDims.h
      let row2 := 2 * (if whole2 then alignUp hw2.w 8 else min (alignUp hw2.w 8) effStripW)
      let sz2 := (if hw2.h > 1 then th else 1) * (hw2.c * row2)
      match s2St with
      | .l2 base bytes =>
        if mt.src2L2Win.rowOffset > 0 || mt.src2L2Win.fullH > 0 || mt.src2L2Win.colOffset > 0 || mt.src2L2Win.fullW > 0 then
          let (effBase, _, _, fullL2Bytes, exactL2Bytes) :=
            croppedL2SrcGeometry base mt.src2L2Win hw2.c hw2.h hw2.w
          l2Accs := l2Accs.push {
            lo := effBase, hi := effBase + fullL2Bytes, isWrite := false, role := .src2L2,
            readEnd := effBase + exactL2Bytes
          }
        else
          l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src2L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.src2StageBase, hi := pp.src2StageBase + sz2, isWrite := true, role := .src2Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims hw2.c hw2.h hw2.w, isWrite := false, port := .src2Dma }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := pp.src2StageBase, hi := pp.src2StageBase + sz2, isWrite := true, role := .src2Stage }
        let (wOff, _, _, ext) := surfaceDmaWindow win hw2.c hw2.h hw2.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := false, port := .src2Dma }

      let drow := 2 * min (alignUp outDims.w 8) effStripW
      let szRes := if pp.direct then peDirectResBytes outDims.c drow th else th * (outDims.c * drow)
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + szRes, isWrite := true, role := .resStage }
        let span := dramSpanDims outDims.c outDims.h outDims.w
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + span, isWrite := true, port := .resDma, coverage := .dense off (off + span) }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + szRes, isWrite := true, role := .resStage }
        let (wOff, _, _, ext) := surfaceDmaWindow win outDims.c outDims.h outDims.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := true, port := .resDma }

    | .neAct (.act _) _ wgId, .neAct lp lutPayload? =>
      let dims := shape4DToDims mt.outShape
      if let some payload := lutPayload? then
        let cachedLut? :=
          if wgId == 0 then none
          else lutKernCache.find? fun (wid, cBytes, _) => wid == wgId && cBytes == payload.bytes
        let lutOff ← match cachedLut? with
          | some (_, _, off) => pure off
          | none =>
            kernBuf := padToAlign kernBuf dmaLineBytes
            let newOff := kernBuf.size
            kernBuf := kernBuf ++ payload.bytes
            if wgId != 0 then
              lutKernCache := lutKernCache.push (wgId, payload.bytes, newOff)
            pure newOff
        kernBaseOff := lutOff
        dramAccs := dramAccs.push { resource := .kernel, lo := lutOff, hi := lutOff + lutTableBytes, isWrite := false, port := .lut }
      let stripW := lp.tiling.stripWidth
      let effSrcStrip := max stripW 32
      let row := 2 * min (alignUp dims.w 8) effSrcStrip
      let sz := lp.tiling.tileHeight * (dims.c * row)
      match src1St with
      | .l2 base bytes =>
        if mt.src1L2Win.rowOffset > 0 || mt.src1L2Win.fullH > 0 || mt.src1L2Win.colOffset > 0 || mt.src1L2Win.fullW > 0 then
          let (effBase, _, _, fullL2Bytes, exactL2Bytes) :=
            croppedL2SrcGeometry base mt.src1L2Win dims.c dims.h dims.w
          l2Accs := l2Accs.push {
            lo := effBase, hi := effBase + fullL2Bytes, isWrite := false, role := .src1L2,
            readEnd := effBase + exactL2Bytes
          }
        else
          l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := lp.srcStageBase, hi := lp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := lp.srcStageBase, hi := lp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        let (wOff, _, _, ext) := surfaceDmaWindow win dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := false, port := .src1Dma }

      let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
      let szRes := if lp.direct then neActDirectResBytes lp.tiling.f lp.tiling.fat lp.tiling.wu else lp.tiling.tileHeight * (dims.c * drow)
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := lp.resStageBase, hi := lp.resStageBase + szRes, isWrite := true, role := .resStage }
        let span := dramSpanDims dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + span, isWrite := true, port := .resDma, coverage := .dense off (off + span) }
      | .surface idx _ _ bOff win _ =>
        l2Accs := l2Accs.push { lo := lp.resStageBase, hi := lp.resStageBase + szRes, isWrite := true, role := .resStage }
        let (wOff, _, _, ext) := surfaceDmaWindow win dims.c dims.h dims.w
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + wOff, hi := bOff + wOff + ext, isWrite := true, port := .resDma }

    | .pe (.pool ..) _, .pePool pp gh gw =>
      let inSh := mp.buffers[mt.inputs[0]!]!.shape
      let dims := shape4DToDims inSh
      let stripW := (1 : Nat) <<< pp.k
      let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
      let sz := alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out pp.tileHeight false * (dims.c * 2 * px)) dmaLineBytes
      match src1St with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.srcStageBase, hi := pp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := pp.srcStageBase, hi := pp.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
      let resSz := if pp.direct then peDirectResBytes dims.c drow pp.tileHeight else alignUp (pp.tileHeight * dims.c * drow) dmaLineBytes
      let outSpan := dramSpanDims mt.outShape.c mt.outShape.h mt.outShape.w
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + outSpan, isWrite := true, port := .resDma, coverage := .dense off (off + outSpan) }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := pp.resStageBase, hi := pp.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := outSpan, isWrite := true, port := .resDma }

    | .pe (.reduce _ axes _) _, .peReduce pr =>
      let inSh := mp.buffers[mt.inputs[0]!]!.shape
      let dims := shape4DToDims inSh
      let ax := peReduceAxes dims.c dims.h axes.reduceC axes.reduceH
      let stripW := (1 : Nat) <<< pr.k
      let px := min (alignUp dims.w 8) (max stripW 32)
      let sz := alignUp (pr.tileHeight * ax.sC * ax.sD * 2 * px) dmaLineBytes
      match src1St with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pr.srcStageBase, hi := pr.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := pr.srcStageBase, hi := pr.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      let outSpan := dramSpanDims mt.outShape.c mt.outShape.h mt.outShape.w
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := pr.resStageBase, hi := pr.resStageBase + 2048, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + outSpan, isWrite := true, port := .resDma, coverage := .dense off (off + outSpan) }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := pr.resStageBase, hi := pr.resStageBase + 2048, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := outSpan, isWrite := true, port := .resDma }

    | .neAct (.nePool ..) _ _, .nePool np gh gw =>
      let inSh := mp.buffers[mt.inputs[0]!]!.shape
      let dims := shape4DToDims inSh
      let stripW := np.stripWidth
      let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
      let sz := alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out np.tileHeight true * (dims.c * 2 * px)) dmaLineBytes
      match src1St with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := np.srcStageBase, hi := np.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := np.srcStageBase, hi := np.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
      let resSz := if np.direct then neActDirectResBytes np.f np.fat np.wu else alignUp (np.tileHeight * dims.c * drow) dmaLineBytes
      let outSpan := dramSpanDims mt.outShape.c mt.outShape.h mt.outShape.w
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := np.resStageBase, hi := np.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + outSpan, isWrite := true, port := .resDma, coverage := .dense off (off + outSpan) }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := np.resStageBase, hi := np.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := outSpan, isWrite := true, port := .resDma }

    | .neAct (.channelReduce _) _ _, .neChannelReduce nc =>
      let inSh := mp.buffers[mt.inputs[0]!]!.shape
      let dims := shape4DToDims inSh
      let stripW := nc.stripWidth
      let px := min (alignUp dims.w 8) stripW
      let sz := alignUp (nc.tileHeight * dims.c * 2 * px) dmaLineBytes
      match src1St with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := nc.srcStageBase, hi := nc.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := nc.srcStageBase, hi := nc.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := dramSpanDims dims.c dims.h dims.w, isWrite := false, port := .src1Dma }
      let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
      let resSz := if nc.direct then neActDirectResBytes nc.f nc.fat nc.wu else alignUp (nc.tileHeight * drow) dmaLineBytes
      let outSpan := dramSpanDims mt.outShape.c mt.outShape.h mt.outShape.w
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := nc.resStageBase, hi := nc.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + outSpan, isWrite := true, port := .resDma, coverage := .dense off (off + outSpan) }
      | .surface idx _ _ _ _ _ =>
        l2Accs := l2Accs.push { lo := nc.resStageBase, hi := nc.resStageBase + resSz, isWrite := true, role := .resStage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := 0, hi := outSpan, isWrite := true, port := .resDma }

    | .dmaView _ _, .dmaView vp cp _ _ =>
      let rawInExt := 2 * cp.w + (cp.h - 1) * cp.inRowStride + (cp.c - 1) * cp.inPlaneStride +
        (cp.d - 1) * cp.inDStride + (cp.n - 1) * cp.inNStride
      match src1St with
      | .l2 base bytes =>
        l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        let srcSz := viewSrcL2Bytes cp vp.tiling
        l2Accs := l2Accs.push { lo := vp.srcStageBase, hi := vp.srcStageBase + srcSz, isWrite := true, role := .src1Stage }
        let actInOff := off + cp.inOff
        dramAccs := dramAccs.push { resource := .scratch, lo := actInOff, hi := alignUp (actInOff + rawInExt) dmaLineBytes, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff _ _ =>
        let srcSz := viewSrcL2Bytes cp vp.tiling
        l2Accs := l2Accs.push { lo := vp.srcStageBase, hi := vp.srcStageBase + srcSz, isWrite := true, role := .src1Stage }
        let actInOff := bOff + cp.inOff
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := actInOff, hi := alignUp (actInOff + rawInExt) dmaLineBytes, isWrite := false, port := .src1Dma }

      let (rw, rch) := if cp.transposeCW then (cp.c, cp.w) else (cp.w, cp.c)
      let rawOutExt := 2 * rw + (cp.h - 1) * cp.outRowStride + (rch - 1) * cp.outPlaneStride +
        (cp.d - 1) * cp.outDStride + (cp.n - 1) * cp.outNStride
      match resSt with
      | .l2 base bytes =>
        l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        let resSz := viewResL2Bytes mp.target cp vp.tiling
        l2Accs := l2Accs.push { lo := vp.resStageBase, hi := vp.resStageBase + resSz, isWrite := true, role := .resStage }
        let actOutOff := off + cp.outOff
        let cov := classifyStridedWriteCoverage cp.n cp.d rch cp.h rw actOutOff cp.outNStride cp.outDStride cp.outPlaneStride cp.outRowStride
        dramAccs := dramAccs.push { resource := .scratch, lo := actOutOff, hi := alignUp (actOutOff + rawOutExt) dmaLineBytes, isWrite := true, port := .resDma, coverage := cov }
      | .surface idx _ _ bOff _ _ =>
        let resSz := viewResL2Bytes mp.target cp vp.tiling
        l2Accs := l2Accs.push { lo := vp.resStageBase, hi := vp.resStageBase + resSz, isWrite := true, role := .resStage }
        let actOutOff := bOff + cp.outOff
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := actOutOff, hi := alignUp (actOutOff + rawOutExt) dmaLineBytes, isWrite := true, port := .resDma }

    | .neMatmul heads m k nCols _ _ _ m0 totalM, .neMatmul mmPlan =>
      let effTotalM := if totalM == 0 then m else totalM
      let aSt ← resolveBufferStorage mp.buffers mt.inputs[0]!
      let bSt ← resolveBufferStorage mp.buffers mt.inputs[1]!
      src1St := bSt
      kernSt? := some aSt
      let chunkSize := matmulChunkSize k
      let kBaseOff := m0 * chunkSize
      let kBatchSt := effTotalM * chunkSize
      match aSt with
      | .surface idx _ _ bOff _ _ =>
        if heads > 1 && effTotalM > m then
          for bIdx in [:heads] do
            let lo := bOff + kBaseOff + bIdx * kBatchSt
            dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := lo, hi := lo + m * chunkSize, isWrite := false, port := .kernel }
        else
          dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff + kBaseOff, hi := bOff + kBaseOff + heads * m * chunkSize, isWrite := false, port := .kernel }
      | .dramScratch off _ =>
        let actKOff := off + kBaseOff
        if heads > 1 && effTotalM > m then
          for bIdx in [:heads] do
            let lo := actKOff + bIdx * kBatchSt
            dramAccs := dramAccs.push { resource := .scratch, lo := lo, hi := lo + m * chunkSize, isWrite := false, port := .kernel }
        else
          dramAccs := dramAccs.push { resource := .scratch, lo := actKOff, hi := actKOff + heads * m * chunkSize, isWrite := false, port := .kernel }
        let mut latestW? : Option Nat := none
        for j in [:out.size] do
          for a in out[j]!.dramAccesses do
            if a.resource == .scratch && a.isWrite then
              if dramAccs.any (fun kb => kb.port == .kernel && a.lo < kb.hi && kb.lo < a.hi) then
                latestW? := some j
        match latestW? with
        | some p => extProd? := some p
        | none => throw s!"internal error: matmul task '{mt.name}' scratch kernel at {toHex actKOff} has no prior writer"
      | .l2 _ _ => throw s!"internal error: matmul task '{mt.name}' kernel operand A cannot be L2-resident"

      let stripW := (128 : Nat) >>> mmPlan.tiling.shPref
      let rowBN := alignUp (2 * nCols) dmaLineBytes
      match bSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := false, role := .src1L2 }
      | .dramScratch off _ =>
        let sz := k * (2 * min (alignUp nCols 8) (max stripW 32))
        l2Accs := l2Accs.push { lo := mmPlan.srcStageBase, hi := mmPlan.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + heads * k * rowBN, isWrite := false, port := .src1Dma }
      | .surface idx _ _ bOff _ _ =>
        let sz := k * (2 * min (alignUp nCols 8) (max stripW 32))
        l2Accs := l2Accs.push { lo := mmPlan.srcStageBase, hi := mmPlan.srcStageBase + sz, isWrite := true, role := .src1Stage }
        dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff, hi := bOff + heads * k * rowBN, isWrite := false, port := .src1Dma }

      let yBatchSt := effTotalM * rowBN
      let dchs := 2 * min (alignUp nCols 8) (max stripW 32)
      let szRes := if mmPlan.direct then neDirectResBytes mmPlan.tiling.f mmPlan.tiling.fat mmPlan.tiling.wu 0 else m * dchs
      match resSt with
      | .l2 base bytes => l2Accs := l2Accs.push { lo := base, hi := base + bytes, isWrite := true, role := .resL2 }
      | .dramScratch off _ =>
        l2Accs := l2Accs.push { lo := mmPlan.resStageBase, hi := mmPlan.resStageBase + szRes, isWrite := true, role := .resStage }
        if heads > 1 && effTotalM > m then
          for bIdx in [:heads] do
            let lo := off + bIdx * yBatchSt
            dramAccs := dramAccs.push { resource := .scratch, lo := lo, hi := lo + m * rowBN, isWrite := true, port := .resDma, coverage := .dense lo (lo + m * rowBN) }
        else
          dramAccs := dramAccs.push { resource := .scratch, lo := off, hi := off + heads * m * rowBN, isWrite := true, port := .resDma, coverage := .dense off (off + heads * m * rowBN) }
      | .surface idx _ _ bOff _ _ =>
        l2Accs := l2Accs.push { lo := mmPlan.resStageBase, hi := mmPlan.resStageBase + szRes, isWrite := true, role := .resStage }
        if heads > 1 && effTotalM > m then
          for bIdx in [:heads] do
            let lo := bOff + bIdx * yBatchSt
            dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := lo, hi := lo + m * rowBN, isWrite := true, port := .resDma, coverage := .dense lo (lo + m * rowBN) }
        else
          dramAccs := dramAccs.push { resource := .surface idx (surfNameAt allSurfs idx), lo := bOff, hi := bOff + heads * m * rowBN, isWrite := true, port := .resDma, coverage := .dense bOff (bOff + heads * m * rowBN) }

    | _, _ =>
      throw s!"internal error: op/tilePlan mismatch on task '{mt.name}'"

    let src1L2Prod? :=
      if mt.src1L2Win.rowOffset > 0 || mt.src1L2Win.fullH > 0 ||
         mt.src1L2Win.colOffset > 0 || mt.src1L2Win.fullW > 0 then none
      else match src1St with
        | .l2 base bytes => findL2Prod l2Writers base bytes
        | _ => none
    if let .l2 base bytes := resSt then
      l2Writers := l2Writers.push (base, bytes, i)

    let hasSrc1Dma := match src1St with | .l2 _ _ => false | _ => true
    let hasSrc2Dma := match src2St? with | some (.l2 _ _) => false | some _ => true | none => false

    out := out.push {
      task := mt
      src1Storage := src1St
      src2Storage? := src2St?
      resStorage := resSt
      l2Accesses := l2Accs
      dramAccesses := dramAccs
      hasSrc1Dma := hasSrc1Dma
      hasSrc2Dma := hasSrc2Dma
      packedKernel? := packedKern?
      packedQuantKernel? := packedQuantKern?
      kernelBaseOff := kernBaseOff
      src1L2Producer? := src1L2Prod?
      kernStorage? := kernSt?
      extProducerTask? := extProd?
    }
  pure (out, kernBuf)


end Vane.Backend.SyncAndEmit
