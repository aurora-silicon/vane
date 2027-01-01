module

public import Vane.Backend.SyncAndEmit.Types
public import Vane.Backend.SyncAndEmit.Sync
public import Vane.Backend.SyncAndEmit.Emit
import Vane.Backend.ChannelSplit
import Vane.Backend.MemoryPlan
import Vane.Backend.ValidateStripDag
import Vane.Backend.ValidateWStripDag

public section

namespace Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Reach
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
-- Top-Level L4 Entry Point (`MachineProgram → CompiledMachineProgram`)
-- ============================================================================

/-- Run unified S1–S5 synchronization, emit `ProgramSpec` via one clean emitter per `AneOp`
    constructor, invoke `Vane.Program.emitProgram`, and independently verify the resulting HWX
    with `Vane.Verify.verifyHwxTasksSummary`. -/
def syncAndEmit (mp : MachineProgram) : Except String CompiledMachineProgram := do
  let n := mp.tasks.size
  let allSurfs := mp.allSurfaces
  let kernelBarSlot : UInt8 := barSlotFirstSurface + allSurfs.size.toUInt8

  let (preTasks, kernBuf) ← buildPreparedEmitTasks mp
  let syncs := computeSynchronization preTasks mp.donations

  let mut taskDescs : Array TaskDesc := Array.mkEmpty n
  let mut syncedTasks : Array MachineTask := Array.mkEmpty n
  for i in [:n] do
    let pt := preTasks[i]!
    let sync := syncs[i]!
    let kernKeepLive : Bool := match pt.kernStorage? with
      | some (.dramScratch _ _) => Id.run do
          let iKern := pt.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
          if iKern.isEmpty then return false
          for j in [i + 1 : n] do
            let tj := preTasks[j]!
            let jKern := tj.dramAccesses.filter fun b => b.resource == .scratch && b.port == .kernel && !b.isWrite
            if !jKern.isEmpty then
              -- Rule 1 (`sameProd`): unconditionally keep live when sharing `extProducerTask`
              if pt.extProducerTask?.isSome && tj.extProducerTask? == pt.extProducerTask? then
                return true
              -- Rule 2 (`overlaps`): keep live unless intervening scratch `resDma` writes cover every overlap
              let overlaps := iKern.any fun a =>
                jKern.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
              if overlaps then
                let mut laterCovs : List WriteCoverage := []
                for w in [i + 1 : j] do
                  for c in preTasks[w]!.dramAccesses do
                    if c.resource == .scratch && c.port == .resDma && c.isWrite then
                      laterCovs := c.coverage :: laterCovs
                let laterIvs := effectiveCoveredIntervals laterCovs
                for a in iKern do
                  for b in jKern do
                    if vIntervalsOverlap a.lo a.hi b.lo b.hi then
                      if !intervalsCover laterIvs (max a.lo b.lo) (min a.hi b.hi) then
                        return true
              -- Rule 3 (shared prior scratch writer `p < i`): keep live when any prior scratch writer
              -- supplies live bytes to both `i` and `j`
              for p in [:i] do
                let pWrites := preTasks[p]!.dramAccesses.filter fun c =>
                  c.resource == .scratch && c.port == .resDma && c.isWrite
                if !pWrites.isEmpty then
                  let ovI := pWrites.any fun c => iKern.any fun a => writeSuppliesLiveBytes c a.lo a.hi []
                  let ovJ := pWrites.any fun c => jKern.any fun b => writeSuppliesLiveBytes c b.lo b.hi []
                  if ovI && ovJ then
                    let mut covsBeforeI : List WriteCoverage := []
                    for k in [p + 1 : i] do
                      for w in preTasks[k]!.dramAccesses do
                        if w.resource == .scratch && w.port == .resDma && w.isWrite then
                          covsBeforeI := w.coverage :: covsBeforeI
                    let ivsBeforeI := effectiveCoveredIntervals covsBeforeI
                    let liveForI := pWrites.any fun c => iKern.any fun a =>
                      writeSuppliesLiveBytes c a.lo a.hi ivsBeforeI
                    if liveForI then
                      let mut covsBeforeJ : List WriteCoverage := covsBeforeI
                      for k in [i : j] do
                        for w in preTasks[k]!.dramAccesses do
                          if w.resource == .scratch && w.port == .resDma && w.isWrite then
                            covsBeforeJ := w.coverage :: covsBeforeJ
                      let ivsBeforeJ := effectiveCoveredIntervals covsBeforeJ
                      let liveForJ := pWrites.any fun c => jKern.any fun b =>
                        writeSuppliesLiveBytes c b.lo b.hi ivsBeforeJ
                      if liveForJ then
                        return true
          return false
      | _ => false

    let td ← match pt.task.op, pt.task.tilePlan with
      | .neConv _ _ _ _ _ _ _ _ _ _ act _ _ _ _ _ _, .neConv cp _ _ =>
        emitNeConvTask mp.target n kernelBarSlot pt sync act cp
      | .neAct kind _ _, _ =>
        emitNeActTask mp.target n kernelBarSlot mp.buffers pt sync kind
      | .neMatmul heads m k nCols _ _ scaleBits m0 totalM, .neMatmul mmPlan =>
        emitNeMatmulTask mp.target n pt sync heads m k nCols scaleBits m0 totalM mmPlan kernKeepLive
      | .dmaView _ _, .dmaView vp cp _ _ =>
        emitDmaViewTask mp.target n pt sync vp cp
      | .pe peOp _, _ =>
        emitPeTask mp.target n mp.buffers pt sync peOp
      | _, _ =>
        throw s!"internal error: op/tilePlan mismatch on task '{pt.task.name}'"

    taskDescs := taskDescs.push td
    syncedTasks := syncedTasks.push {
      pt.task with
      sync := sync
      extProducerTask := pt.extProducerTask?
    }

  let scratchSpec? : Option ScratchSpec ←
    if mp.scratchBytes == 0 then pure none
    else
      let szU64 ← natToU64Checked mp.scratchBytes "scratch size"
      let usU32 ← natToU32Checked mp.scratchBytes "scratch usable"
      pure (some { size := szU64, usable := usU32 })

  let kernelOpt? : Option ByteArray := if kernBuf.isEmpty then none else some kernBuf

  let emitted ← emitProgram {
    target := mp.target
    surfaces := allSurfs
    tasks := taskDescs
    kernel := kernelOpt?
    scratch := scratchSpec?
    constants := zeroBytes textConstBytes
    ident := some "vane"
  }

  let summary ← verifyHwxTasksSummary emitted.hwx emitted.info (requireKnownTask := true)
  if summary.total != n then
    throw s!"internal error: verifier checked {summary.total} tasks != {n}"

  let finalMachine : MachineProgram := {
    mp with
    tasks := syncedTasks
    kernelBytes := kernBuf.size
  }

  pure {
    machine := finalMachine
    hwx := emitted.hwx
    info := emitted.info
    sections := emitted.sections
    verifySummary := summary
  }

-- ============================================================================
-- Unified End-to-End L2 -> L3 -> L4 Backend Pipeline Driver
-- ============================================================================

private def isTextSizeExceededError (msg : String) : Bool :=
  (msg.splitOn "task stream size").length > 1

private def evalInteriorStripPlan
    (prog : AneProgram) (hFull : Nat) (radii : Array Nat) (h : Nat) (outAlign : Nat := 1) : Option (Nat × Nat) :=
  let step := max 1 outAlign
  if h == 0 || h > hFull || h % step != 0 then none
  else
    let y0 := (((hFull - h) / 2) / step) * step
    let y1 := y0 + h
    if y1 > hFull then none
    else
      match Vane.Backend.Cascade.buildSingleInteriorStripAne prog hFull radii y0 y1 with
      | .error _ => none
      | .ok stripProg =>
        match Vane.Backend.MemoryPlan.planMemory stripProg with
        | .error _ => none
        | .ok mp =>
          some (mp.witness.scratchPlaced.length, mp.scratchBytes)

private def chooseAutoStripHeightExact
    (prog : AneProgram) (hFull : Nat) (radii : Array Nat) (minH : Nat) (outAlign : Nat := 1) : Option Nat := Id.run do
  let step := max 1 outAlign
  let minHA := alignUp minH step
  if minHA == 0 || minHA >= hFull then
    return none
  if evalInteriorStripPlan prog hFull radii minHA step == some (0, 0) then
    let mut lo := minHA / step
    let mut hi := (hFull - step) / step
    let mut best := lo
    for _ in [:20] do
      if lo > hi then break
      let mid := (lo + hi) / 2
      if evalInteriorStripPlan prog hFull radii (mid * step) step == some (0, 0) then
        best := mid
        lo := mid + 1
      else
        if mid == 0 then break
        hi := mid - 1
    return some (best * step)

  let mut best? : Option (Nat × Nat × Nat) := none
  let mut worseStreak : Nat := 0
  let loK := minHA / step
  let hiK := hFull / step
  for k in [loK : hiK] do
    let h := k * step
    if h == 0 || h >= hFull then continue
    match evalInteriorStripPlan prog hFull radii h step with
    | none =>
      worseStreak := worseStreak + 1
      if best?.isSome && worseStreak >= 4 then break
    | some (edges, bytes) =>
      let isBetter := match best? with
        | none => true
        | some (bh, bEdges, bBytes) =>
          if edges != bEdges then edges < bEdges
          else if bytes != bBytes then bytes < bBytes
          else h > bh
      if isBetter then
        best? := some (h, edges, bytes)
        worseStreak := 0
      else
        worseStreak := worseStreak + 1
        if worseStreak >= 4 then break
  return best?.map fun (h, _, _) => h

private def evalInterior2DStripPlan
    (prog : AneProgram) (hFull wFull : Nat) (radii : Array Nat)
    (h x0 x1 inX0 workW : Nat) : Option (Nat × Nat) :=
  if h == 0 || h > hFull then none
  else
    let y0 := (hFull - h) / 2
    let y1 := y0 + h
    match Vane.Backend.Cascade.buildSingleInterior2DStripAne prog hFull wFull radii y0 y1 x0 x1 inX0 workW with
    | .error _ => none
    | .ok stripProg =>
      match Vane.Backend.MemoryPlan.planMemory stripProg with
      | .error _ => none
      | .ok mp =>
        some (mp.witness.scratchPlaced.length, mp.scratchBytes)

private def chooseAuto2DStripPlan
    (prog : AneProgram) (hFull wFull : Nat) (radii : Array Nat) (maxTasks : Nat) :
    Option (Nat × Nat) := Id.run do
  let m := prog.graph.nodes.size
  if m == 0 || prog.graph.outputs.size != 1 then
    return none
  let totalRad := radii.foldl (· + ·) 0
  for wCols in (#[2, 3, 4] : Array Nat) do
    let wStep := alignUp (ceilDiv wFull wCols) 32
    if wStep >= wFull then continue
    let actualCols := ceilDiv wFull wStep
    let maxHStrips := maxTasks / (actualCols * m)
    if maxHStrips == 0 then continue
    let minH := ceilDiv hFull maxHStrips
    if minH == 0 || minH > hFull then continue
    let mut worst := (0, min wFull wStep, 0, min wFull wStep)
    let mut worstWorkW := 0
    let mut worstLeftCrop := 0
    for c in [:actualCols] do
      let (x0, x1) := Vane.Backend.Cascade.stripOutBand wFull wStep c
      let inX0Raw := if x0 >= totalRad then x0 - totalRad else 0
      let inX0 := (inX0Raw / 32) * 32
      let leftCrop := x0 - inX0
      let inX1 := min wFull (x1 + totalRad)
      let workW := inX1 - inX0
      if workW > worstWorkW || (workW == worstWorkW && leftCrop > worstLeftCrop) then
        worst := (x0, x1, inX0, workW)
        worstWorkW := workW
        worstLeftCrop := leftCrop
    let (wx0, wx1, winX0, wWorkW) := worst
    if evalInterior2DStripPlan prog hFull wFull radii minH wx0 wx1 winX0 wWorkW == some (0, 0) then
      let mut lo := minH
      let mut hi := hFull
      let mut best := minH
      for _ in [:20] do
        if lo > hi then break
        let mid := (lo + hi) / 2
        if evalInterior2DStripPlan prog hFull wFull radii mid wx0 wx1 winX0 wWorkW == some (0, 0) then
          best := mid
          lo := mid + 1
        else
          if mid == 0 then break
          hi := mid - 1
      return some (wStep, best)
  return none

def tryAuto2DStripLoop
    (aneSplit : AneProgram) (hFull wFull : Nat) (radii : Array Nat) (maxTasks wStep : Nat) :
    Nat → Nat → Option (AneProgram × MachineProgram × CompiledMachineProgram)
  | 0, _ => none
  | fuel + 1, curH =>
    if curH > hFull then none
    else
      let attempt : Except String (AneProgram × MachineProgram × CompiledMachineProgram) := do
        let aneCasc ← Vane.Backend.Cascade.unroll2DStripCascade aneSplit hFull wFull radii maxTasks wStep curH
        let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
        if mp.scratchBytes != 0 then
          throw s!"2D strip cascade still requires {mp.scratchBytes} B DRAM scratch"
        let cm ← syncAndEmit mp
        pure (aneCasc, mp, cm)
      match attempt with
      | .ok res => some res
      | .error msg =>
        if isTextSizeExceededError msg then
          let curS := ceilDiv hFull curH
          if curS <= 1 then none
          else tryAuto2DStripLoop aneSplit hFull wFull radii maxTasks wStep fuel (ceilDiv hFull (curS - 1))
        else
          none

def tryAuto2DStripPlan
    (aneSplit : AneProgram) (hFull wFull : Nat) (radii : Array Nat) (maxTasks : Nat) :
    Option (AneProgram × MachineProgram × CompiledMachineProgram) :=
  match chooseAuto2DStripPlan aneSplit hFull wFull radii maxTasks with
  | none => none
  | some (wStep, startH) => tryAuto2DStripLoop aneSplit hFull wFull radii maxTasks wStep 16 startH

def tryAutoWStripLoop
    (aneSplit : AneProgram) (wFull minW : Nat) :
    Nat → Nat → Option (AneProgram × MachineProgram × CompiledMachineProgram)
  | 0, _ => none
  | fuel + 1, curW =>
    if curW < minW || curW >= wFull || curW % 32 != 0 then none
    else
      let attempt : Except String (AneProgram × MachineProgram × CompiledMachineProgram) := do
        let wCasc ← Vane.Backend.Cascade.unrollWStripCascade aneSplit curW
        if wCasc.stripCount <= 1 then
          throw s!"W-strip cascade at stripW={curW} produced stripCount={wCasc.stripCount}"
        let mp ← Vane.Backend.MemoryPlan.planMemory wCasc
        if mp.scratchBytes != 0 then
          throw s!"W-strip cascade at stripW={curW} still requires {mp.scratchBytes} B DRAM scratch"
        let cm ← syncAndEmit mp
        pure (wCasc, mp, cm)
      match attempt with
      | .ok res => some res
      | .error msg =>
        if isTextSizeExceededError msg then
          let curS := ceilDiv wFull curW
          if curS <= 2 then none
          else
            let nextW := alignUp (ceilDiv wFull (curS - 1)) 32
            if nextW <= curW || nextW >= wFull then none
            else tryAutoWStripLoop aneSplit wFull minW fuel nextW
        else if curW > minW then
          let scaled := ((curW * 3 / 4) / 32) * 32
          let nextW := max minW (if scaled < curW then scaled else curW - 32)
          if nextW >= curW then none
          else tryAutoWStripLoop aneSplit wFull minW fuel nextW
        else
          none

def tryAutoWStripPlan
    (aneSplit : AneProgram) :
    Option (AneProgram × MachineProgram × CompiledMachineProgram) :=
  match Vane.Backend.Cascade.checkWStripEligible aneSplit with
  | .error _ => none
  | .ok (wFull, maxTasks) =>
    match Vane.Backend.Cascade.chooseAutoWStripBounds aneSplit wFull maxTasks with
    | none => none
    | some (minW, startW) => tryAutoWStripLoop aneSplit wFull minW 16 startW

/-- Validate buffer donation liveness and all-pairs happens-before safety against the
    independently verified HWX task footprints. -/
def validateDonationsHwx (aneIn : AneProgram) (cm : CompiledMachineProgram) : Except String Unit :=
  Vane.Backend.ValidateDag.validateDonationsHwxRaw aneIn cm.hwx cm.info
    (cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx))

/-- Finalize `compileAneProgram` by running donation safety, BAR 3 scratch `depDist` freshness,
    `neMatmul` `keepLive` checks, and the strip-appropriate strict multi-output DAG validator
    against the caller's input program `aneIn` (`validateMultiDagHwx` for `stripCount == 1`,
    `validateMultiStripDagHwx` for H-strips, `validateWStripDagHwx` for W-strips).
    Always fails closed on any unsupported or unverified configuration. -/
def finalizeAneCompile (aneIn aneOut : AneProgram) (cm : CompiledMachineProgram) :
    Except String (AneProgram × CompiledMachineProgram) := do
  validateDonationsHwx aneIn cm
  Vane.Backend.ValidateDag.validateScratchDepDistFresh cm.hwx cm.info
  Vane.Backend.ValidateDag.validateNeMatmulKeepLive cm.hwx cm.info
  if aneOut.stripCount == 1 then
    Vane.Backend.ValidateDag.validateMultiDagHwx aneIn cm.hwx cm.info true
  -- Strip-eligibility invariant: `checkHStripEligible` and `checkWStripEligible` reject
  -- `.dmaView` nodes (so zero-copy view elision cannot occur in stripped cascades), and every
  -- stripped program has `stripCount >= 2` with at least 1 task per node per strip, guaranteeing
  -- `cm.verifySummary.total >= 2 * aneIn.graph.nodes.size > aneIn.graph.nodes.size`.
  else if aneOut.stripAxis == 2 && aneOut.stripCount > 1 &&
          cm.verifySummary.total > aneIn.graph.nodes.size then
    Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true
  else if aneOut.stripAxis == 3 && aneOut.stripCount > 1 &&
          cm.verifySummary.total > aneIn.graph.nodes.size then
    Vane.Backend.ValidateWStripDag.validateWStripDagHwx aneIn aneOut cm.hwx cm.info true
  else
    throw s!"verified compile: unsupported strip/task configuration (stripAxis={aneOut.stripAxis}, stripCount={aneOut.stripCount}, total={cm.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
  pure (aneOut, cm)

/-- Run the complete L2 → L3 → L4 backend pipeline:
    `channelSplitPass` → `cascadePass` (rolling L2 H-strip / W-strip cascades) →
    `planMemory` (L2 live-interval packing + selective BAR 3 DRAM spilling + zero-copy subviews) →
    `syncAndEmit` (unified S1–S5 fixpoint sync + HWX emission + independent `Vane.Verify`) →
    unconditional fail-closed translation validation (`finalizeAneCompile`). -/
def compileAneProgram
    (aneIn : AneProgram)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String (AneProgram × CompiledMachineProgram) := do
  let aneSplit ← Vane.Backend.ChannelSplit.channelSplitPass aneIn

  match stripMode with
  | .off =>
    let mp ← Vane.Backend.MemoryPlan.planMemory aneSplit
    let cm ← syncAndEmit mp
    finalizeAneCompile aneIn aneSplit cm

  | .fixed hOut =>
    let aneCasc ← Vane.Backend.Cascade.cascadePass aneSplit {
      stripMode := .fixed hOut
      allowSequenceWStrip := false
    }
    let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
    let cm ← syncAndEmit mp
    finalizeAneCompile aneIn aneCasc cm

  | .auto =>
    -- 1. If unstripped already fits 100% in L2 (0 B DRAM scratch), keep it unstripped.
    let unstrippedMpRes := Vane.Backend.MemoryPlan.planMemory aneSplit
    if let .ok mp := unstrippedMpRes then
      if mp.scratchBytes == 0 then
        let cm ← syncAndEmit mp
        return ← finalizeAneCompile aneIn aneSplit cm

    -- 2. Try automatic spatial H-strip rolling L2 cascade if eligible; if 1D H-strip still
    --    spills to DRAM scratch (`scratchBytes > 0`), try a 0-scratch 2D `(W × H)` strip cascade.
    match Vane.Backend.Cascade.checkHStripEligible aneSplit with
    | .ok (hFull, wFull, radii, maxTasks) =>
      let m := aneSplit.graph.nodes.size
      let maxStrips := maxTasks / m
      let mut h1dResult? : Option (AneProgram × CompiledMachineProgram) := none
      if maxStrips > 1 then
        let outAlign := Vane.Backend.Cascade.hStripOutputAlign aneSplit
        let minH := alignUp (ceilDiv hFull maxStrips) outAlign
        if let some startH := chooseAutoStripHeightExact aneSplit hFull radii minH outAlign then
          let mut curH := startH
          for _ in [:256] do
            if h1dResult?.isSome || curH >= hFull then break
            let attempt : Except String (AneProgram × CompiledMachineProgram) := do
              let aneCasc ← Vane.Backend.Cascade.unrollHStripCascade aneSplit hFull radii maxTasks curH
              let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
              let cm ← syncAndEmit mp
              pure (aneCasc, cm)
            match attempt with
            | .ok res => h1dResult? := some res
            | .error msg =>
              if isTextSizeExceededError msg then
                let curS := ceilDiv hFull curH
                if curS <= 2 then break
                curH := alignUp (ceilDiv hFull (curS - 1)) outAlign
              else
                break
      if let some res := h1dResult? then
        if res.2.machine.scratchBytes == 0 then
          if let .ok final := finalizeAneCompile aneIn res.1 res.2 then
            return final
      if let some (ane2d, _, cm2d) := tryAuto2DStripPlan aneSplit hFull wFull radii maxTasks then
        if let .ok final := finalizeAneCompile aneIn ane2d cm2d then
          return final
      if let some res := h1dResult? then
        if let .ok final := finalizeAneCompile aneIn res.1 res.2 then
          return final
    | .error _ =>
      -- 3. Try W/sequence stripping for `H = 1, W = seq_len` blocks when enabled.
      if allowSequenceWStrip then
        if let some (wCasc, _, cmW) := tryAutoWStripPlan aneSplit then
          if let .ok final := finalizeAneCompile aneIn wCasc cmW then
            return final

    -- 4. Fallback: emit unstripped with selective L2 <-> DRAM BAR 3 spilling!
    let mp ← unstrippedMpRes
    let cm ← syncAndEmit mp
    finalizeAneCompile aneIn aneSplit cm

end Vane.Backend.SyncAndEmit
