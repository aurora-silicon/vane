module

public import Vane.Machine.Types
public import Vane.Spec.DagAneDesc

public section

namespace Vane.Backend.MemoryPlan

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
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
open Vane.IR
open Vane.Ane
open Vane.Machine

-- ============================================================================
-- Budget-Aware Per-Task Tile & L2 Staging Choosers (5 Unified AneOp Families)
-- ============================================================================

@[expose] def placeTempBuffers (occupied : List Range) : List Nat → Option (List Nat)
  | [] => some []
  | sz :: rest =>
    let alignedSz := alignUp sz dmaLineBytes
    match findFreeOffset occupied alignedSz l2CapacityBytes with
    | none => none
    | some off =>
      let nextOcc := { base := off, bytes := alignedSz } :: occupied
      match placeTempBuffers nextOcc rest with
      | none => none
      | some restOffs => some (off :: restOffs)

@[expose] def maxEndOfRanges (rs : List Range) : Nat :=
  rs.foldl (fun acc r => max acc r.hi) 0

def convStageBasesForTh
    (target : Target) (sh : ConvSpec) (probe : Tiling)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) (th : Nat) : Option (Nat × Nat × Nat) :=
  let cand : Tiling := { probe with tileHeight := th }
  let direct := if resIsL2 then false else isDirectConv target sh cand
  let srcSz := if srcIsL2 then 0 else srcL2BytesConv sh cand
  let resSz :=
    if resIsL2 then 0
    else if direct then neDirectResBytes cand.f cand.fat cand.wu (effOcgConv sh cand) * sh.phases
    else th * sh.vy * resRowStrideConv sh cand
  if srcIsL2 && resIsL2 then
    some (0, 0, maxEndOfRanges occupied)
  else if !srcIsL2 && resIsL2 then
    match placeTempBuffers occupied [srcSz] with
    | some [sBase] => some (sBase, 0, max (maxEndOfRanges occupied) (sBase + alignUp srcSz dmaLineBytes))
    | _ => none
  else if srcIsL2 && !resIsL2 then
    match placeTempBuffers occupied [resSz] with
    | some [rBase] => some (0, rBase, max (maxEndOfRanges occupied) (rBase + alignUp resSz dmaLineBytes))
    | _ => none
  else
    match placeTempBuffers occupied [srcSz, resSz] with
    | some [sBase, rBase] =>
      some (sBase, rBase, max (maxEndOfRanges occupied) (max (sBase + alignUp srcSz dmaLineBytes) (rBase + alignUp resSz dmaLineBytes)))
    | _ => none

private def maxConvThForOccupied
    (target : Target) (sh : ConvSpec) (probe : Tiling)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) : Option (Nat × Nat × Nat × Nat) := Id.run do
  let ho := sh.outHq
  if ho == 0 then return none
  if let some (sb, rb, pk) := convStageBasesForTh target sh probe srcIsL2 resIsL2 occupied ho then
    return some (ho, sb, rb, pk)
  if ho <= 1 then return none
  let mut lo : Nat := 1
  let mut hi : Nat := ho - 1
  let mut best : Option (Nat × Nat × Nat × Nat) := none
  for _ in [:20] do
    if lo > hi then break
    let mid := (lo + hi) / 2
    match convStageBasesForTh target sh probe srcIsL2 resIsL2 occupied mid with
    | some (sb, rb, pk) =>
      best := some (mid, sb, rb, pk)
      lo := mid + 1
    | none =>
      if mid == 0 then break
      hi := mid - 1
  if sh.is1x1 then
    if let some (maxTh, _, _, _) := best then
      if maxTh > 0 && maxTh < ho then
        let balTh := ceilDiv ho (ceilDiv ho maxTh)
        if balTh >= 1 && balTh < maxTh then
          if let some (sb, rb, pk) := convStageBasesForTh target sh probe srcIsL2 resIsL2 occupied balTh then
            return some (balTh, sb, rb, pk)
  return best

def chooseConvTaskPlan
    (target : Target) (sh : ConvSpec)
    (extraLutBytes : Nat) (hasBiasInKernel : Bool)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range)
    (quantParams? : Option QuantChunkParams := none)
    (sparseNzPrefix? : Option (Array Nat) := none) : Except String ConvTaskPlan := do
  validateConvShape sh
  let eff := sh.effMode
  let wo := sh.outWq
  let maxF := min 4 (ceilLog2 sh.cout)
  let fCandidates : Array Nat :=
    if eff == .depthwise && sh.cout >= 16 then #[4]
    else Array.ofFn (n := maxF + 1) fun step => maxF - step.val

  -- Prefer fat=1 (256-pixel strips when shPref=0, reducing horizontal strip count)
  -- and, on H16 DRAM-backed 3x3 convolutions, prefer stripW=64 (matching H16 DMA/L2
  -- tiling and closing the gap with mil-hwxc; H17 DRAM 3x3 prefers wider strips).
  let shPrefsFor (fat : Nat) : Array Nat :=
    if target == .h16 && !srcIsL2 && sh.kh == 3 && sh.kw == 3 then
      if fat == 1 then #[2, 1, 0, 3, 4] else #[1, 0, 2, 3, 4]
    else
      #[0, 1, 2, 3, 4]

  for logNE in #[4, 3, 2, 1, 0] do
    for fat in #[1, 0] do
      for f in fCandidates do
        if f + fat <= logNE && (logNE - f - fat) <= 3 then
          if let some ocg := chooseConvOcg? target sh f then
            for shPref in shPrefsFor fat do
              let stripW := (128 <<< fat) >>> shPref
              if stripW >= 8 && stripW <= 256 then
                let cMin := coverMin wo stripW fat
                let shMaxStart := max shPref cMin
                if shMaxStart <= 4 then
                  for shMax in [shMaxStart : 5] do
                    let probe : Tiling := {
                      logNE := logNE, f := f, fat := fat, ocg := ocg,
                      shPref := shPref, shMax := shMax, tileHeight := 1
                    }
                    let chunkOk := match quantParams? with
                      | some qp => (checkConvQuantChunks64K sh probe qp).isOk
                      | none =>
                        if sh.isSparse then
                          match sparseNzPrefix? with
                          | some nzPfx => (checkConvSparseChunks64K sh probe nzPfx 0 extraLutBytes hasBiasInKernel).isOk
                          | none =>
                            (checkConvSparseChunks64KWith sh probe (fun _ n => n * (sh.cinW * sh.taps)) extraLutBytes hasBiasInKernel).isOk
                        else
                          (checkConvDenseChunks64K sh probe extraLutBytes hasBiasInKernel).isOk
                    let ocgOk := (validateConvOcgSafety target sh probe).isOk
                    let covOk := (validateConvCoverageSafety target sh probe).isOk
                    if chunkOk && ocgOk && covOk then
                      if let some (maxTh, sb, rb, pk) := maxConvThForOccupied target sh probe srcIsL2 resIsL2 occupied then
                        let cand : Tiling := { probe with tileHeight := maxTh }
                        if (validateConvChooserPolicy sh cand).isOk then
                          let direct := if resIsL2 then false else isDirectConv target sh cand
                          return {
                            shape := sh, tiling := cand, direct := direct,
                            srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
                          }
  throw s!"no legal {target.name} conv tiling fits available L2 budget for ({sh.h}x{sh.w}, {sh.cin}->{sh.cout})"

/-- Place all live L2-resident buffers via `Vane.Alloc.allocate` (first-fit interval reuse). -/
@[expose] def allocateL2Buffers (liveBufs : List LiveBuf) : List PlacedBuf :=
  allocate true liveBufs

/-- Place all spilled BAR 3 DRAM scratch buffers via `Vane.Alloc.allocate` and return `(placed, totalBytes)`. -/
@[expose] def allocateScratchBuffers (dramLiveBufs : List LiveBuf) : List PlacedBuf × Nat :=
  let placed := allocate true dramLiveBufs
  (placed, topOf placed)

private def peStageBasesForTh
    (target : Target) (outDims hwSrc1 : TensorDims) (hwSrc2? : Option TensorDims)
    (src1IsL2 src2IsL2 resIsL2 : Bool) (occupied : List Range) (k th : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let twoSource := hwSrc2?.isSome
  let stripW := peStripWidth k
  let effStripW := max stripW 32
  let direct := if resIsL2 then false else peIsDirect target outDims.w k
  let whole1 := twoSource && hwSrc1.c == 1 && hwSrc1.h == 1 && hwSrc1.w > 1 && outDims.h > 1 && th < outDims.h
  let row1 := 2 * (if whole1 then alignUp hwSrc1.w 8 else min (alignUp hwSrc1.w 8) effStripW)
  let size1 := if src1IsL2 then 0 else (if hwSrc1.h > 1 then th else 1) * (hwSrc1.c * row1)
  let size2 := match hwSrc2? with
    | none => 0
    | some hwSrc2 =>
      if src2IsL2 then 0
      else
        let whole2 := hwSrc2.c == 1 && hwSrc2.h == 1 && hwSrc2.w > 1 && outDims.h > 1 && th < outDims.h
        let row2 := 2 * (if whole2 then alignUp hwSrc2.w 8 else min (alignUp hwSrc2.w 8) effStripW)
        (if hwSrc2.h > 1 then th else 1) * (hwSrc2.c * row2)
  let drow := 2 * min (alignUp outDims.w 8) effStripW
  let du := outDims.c * drow
  let sizeRes :=
    if resIsL2 then 0
    else if direct then peDirectResBytes outDims.c drow th
    else th * du

  let need1 := !src1IsL2
  let need2 := hwSrc2?.isSome && !src2IsL2
  let needR := !resIsL2
  let reqSizes : List Nat :=
    (if need1 then [size1] else []) ++
    (if need2 then [size2] else []) ++
    (if needR then [sizeRes] else [])
  match placeTempBuffers occupied reqSizes with
  | none => none
  | some offs =>
    let basePeak := maxEndOfRanges occupied
    let (b1, rest1, pk1) :=
      if need1 then
        match offs with
        | o :: r => (o, r, max basePeak (o + alignUp size1 dmaLineBytes))
        | [] => (0, [], basePeak)
      else (0, offs, basePeak)
    let (b2, rest2, pk2) :=
      if need2 then
        match rest1 with
        | o :: r => (o, r, max pk1 (o + alignUp size2 dmaLineBytes))
        | [] => (0, [], pk1)
      else (0, rest1, pk1)
    let (bRes, pk3) :=
      if needR then
        match rest2 with
        | o :: _ => (o, max pk2 (o + alignUp sizeRes dmaLineBytes))
        | [] => (0, pk2)
      else (0, pk2)
    some (b1, b2, bRes, pk3)

private def maxPeThForOccupied
    (target : Target) (outDims hwSrc1 : TensorDims) (hwSrc2? : Option TensorDims)
    (src1IsL2 src2IsL2 resIsL2 : Bool) (occupied : List Range) (k : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat) := Id.run do
  if outDims.h == 0 then return none
  if let some (b1, b2, br, pk) := peStageBasesForTh target outDims hwSrc1 hwSrc2? src1IsL2 src2IsL2 resIsL2 occupied k outDims.h then
    return some (outDims.h, b1, b2, br, pk)
  let hasL2Bcast :=
    (src1IsL2 && hwSrc1 != outDims) ||
    (match hwSrc2? with | some hw2 => src2IsL2 && hw2 != outDims | none => false)
  if hasL2Bcast || outDims.h <= 1 then return none
  let mut lo : Nat := 1
  let mut hi : Nat := outDims.h - 1
  let mut best : Option (Nat × Nat × Nat × Nat × Nat) := none
  for _ in [:20] do
    if lo > hi then break
    let mid := (lo + hi) / 2
    match peStageBasesForTh target outDims hwSrc1 hwSrc2? src1IsL2 src2IsL2 resIsL2 occupied k mid with
    | some (b1, b2, br, pk) =>
      best := some (mid, b1, b2, br, pk)
      lo := mid + 1
    | none =>
      if mid == 0 then break
      hi := mid - 1
  return best

def choosePeTaskPlan
    (target : Target) (outDims hwSrc1 : TensorDims) (hwSrc2? : Option TensorDims)
    (src1IsL2 src2IsL2 resIsL2 : Bool) (occupied : List Range) : Except String PeTaskPlan := do
  let twoSource := hwSrc2?.isSome
  let maxK := peMaxK twoSource
  let outWAligned := alignUp outDims.w 8
  let mut best? : Option (PeTaskPlan × Nat × Nat × Nat) := none
  for step in [:maxK - 4] do
    let k := maxK - step
    if let some (th, b1, b2, br, pk) := maxPeThForOccupied target outDims hwSrc1 hwSrc2? src1IsL2 src2IsL2 resIsL2 occupied k then
      let stripW := peStripWidth k
      let direct := if resIsL2 then false else peIsDirect target outDims.w k
      let strips := ceilDiv outWAligned stripW * ceilDiv outDims.h th
      let area := stripW * th
      let plan : PeTaskPlan := {
        outDims := outDims, hwSrc1 := hwSrc1, hwSrc2? := hwSrc2?,
        tiling := { k := k, tileHeight := th }, direct := direct,
        src1StageBase := b1, src2StageBase := b2, resStageBase := br, l2TaskPeak := pk
      }
      let isBetter := match best? with
        | none => true
        | some (bPlan, bStrips, bArea, bStripW) =>
          if plan.direct != bPlan.direct then plan.direct
          else if strips != bStrips then strips < bStrips
          else if area != bArea then area > bArea
          else stripW < bStripW
      if isBetter then best? := some (plan, strips, area, stripW)
  match best? with
  | some (winner, _, _, _) => pure winner
  | none => throw s!"no legal {target.name} PE tiling fits available L2 budget for out={repr outDims}"

private def neActStageBasesForTh
    (target : Target) (c _h w : Nat) (probe : NeActTiling)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) (th : Nat) :
    Option (Nat × Nat × Nat) :=
  let stripW := probe.stripWidth
  let direct := if resIsL2 then false else neActIsDirect target w probe
  let row := 2 * min (alignUp w 8) (max stripW 32)
  let u := c * row
  let srcSz := if srcIsL2 then 0 else th * u
  let drow := 2 * min (alignUp w 8) (max stripW 32)
  let du := c * drow
  let resSz :=
    if resIsL2 then 0
    else if direct then neActDirectResBytes probe.f probe.fat probe.wu
    else th * du
  if srcIsL2 && resIsL2 then
    some (0, 0, maxEndOfRanges occupied)
  else if !srcIsL2 && resIsL2 then
    match placeTempBuffers occupied [srcSz] with
    | some [sb] => some (sb, 0, max (maxEndOfRanges occupied) (sb + alignUp srcSz dmaLineBytes))
    | _ => none
  else if srcIsL2 && !resIsL2 then
    match placeTempBuffers occupied [resSz] with
    | some [rb] => some (0, rb, max (maxEndOfRanges occupied) (rb + alignUp resSz dmaLineBytes))
    | _ => none
  else
    match placeTempBuffers occupied [srcSz, resSz] with
    | some [sb, rb] => some (sb, rb, max (maxEndOfRanges occupied) (max (sb + alignUp srcSz dmaLineBytes) (rb + alignUp resSz dmaLineBytes)))
    | _ => none

def chooseNeActTaskPlan
    (target : Target) (c h w : Nat)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) :
    Except String NeActTaskPlan := do
  for shPref in [:5] do
    let probe : NeActTiling := {
      logNE := 0, f := 0, fat := 0, shPref := shPref, shMax := shPref, tileHeight := 1
    }
    if let some (sb, rb, pk) := neActStageBasesForTh target c h w probe srcIsL2 resIsL2 occupied h then
      let direct := if resIsL2 then false else neActIsDirect target w probe
      return {
        tiling := { probe with tileHeight := h }
        direct := direct, srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
      }
    if h > 1 then
      let mut lo : Nat := 1
      let mut hi : Nat := h - 1
      let mut best : Option (Nat × Nat × Nat × Nat) := none
      for _ in [:20] do
        if lo > hi then break
        let mid := (lo + hi) / 2
        match neActStageBasesForTh target c h w probe srcIsL2 resIsL2 occupied mid with
        | some (sb, rb, pk) =>
          best := some (mid, sb, rb, pk)
          lo := mid + 1
        | none =>
          if mid == 0 then break
          hi := mid - 1
      if let some (th, sb, rb, pk) := best then
        let direct := if resIsL2 then false else neActIsDirect target w probe
        return {
          tiling := { probe with tileHeight := th }
          direct := direct, srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
        }
  throw s!"no legal {target.name} NE activation tiling fits available L2 budget for ({c}x{h}x{w})"

/-- Budget-aware tiling chooser for `dmaView` supporting DMA↔DMA, Surface→L2, L2→Surface, and L2→L2. -/
def chooseDmaViewTaskPlan
    (target : Target) (cp : ViewCopy) (srcIsL2 resIsL2 : Bool) (occupied : List Range) :
    Except String ViewTaskPlan := do
  if !srcIsL2 && !resIsL2 then
    return ← chooseViewTaskPlan target cp occupied
  if cp.n == 0 || cp.c == 0 || cp.h == 0 || cp.w == 0 || cp.d == 0 then
    throw s!"dmaView: invalid dims ({cp.n}x{cp.c}x{cp.h}x{cp.w})"
  if (srcIsL2 || resIsL2) && (cp.n != 1 || cp.d != 1) then
    throw "dmaView: L2-resident view requires BatchN=1 and D=1"
  if resIsL2 && cp.transposeCW then
    throw "dmaView: L2-resident view output requires !transposeCW"
  let tryProbe := fun (probe : Tiling) =>
    let cand : Tiling := { probe with tileHeight := cp.h }
    let direct := if resIsL2 then false else viewIsDirect target cp cand
    let srcSz := if srcIsL2 then 0 else viewSrcL2Bytes cp cand
    let resSz := if resIsL2 then 0 else viewResL2Bytes target cp cand
    if srcIsL2 && resIsL2 then
      some ({ tiling := cand, direct := false, srcStageBase := 0, resStageBase := 0, l2TaskPeak := maxEndOfRanges occupied } : ViewTaskPlan)
    else if !srcIsL2 && resIsL2 then
      match placeTempBuffers occupied [srcSz] with
      | some [sb] => some { tiling := cand, direct := false, srcStageBase := sb, resStageBase := 0, l2TaskPeak := max (maxEndOfRanges occupied) (sb + alignUp srcSz dmaLineBytes) }
      | _ => none
    else
      match placeTempBuffers occupied [resSz] with
      | some [rb] => some { tiling := cand, direct := direct, srcStageBase := 0, resStageBase := rb, l2TaskPeak := max (maxEndOfRanges occupied) (rb + alignUp resSz dmaLineBytes) }
      | _ => none
  for fat in #[0, 1] do
    for shPref in [:5] do
      let stripW := (128 <<< fat) >>> shPref
      if stripW >= 8 && stripW <= 256 then
        let shMax := max shPref (coverMin cp.w stripW fat)
        if shMax <= 4 then
          let probe : Tiling := { logNE := fat, f := 0, fat := fat, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := cp.h }
          if let some plan := tryProbe probe then
            return plan
  throw s!"no legal {target.name} L2-assisted dmaView tiling fits 2 MiB L2"

-- ============================================================================
-- Zero-Copy Subview Expansion & Flat Task Preparation
-- ============================================================================

structure PrepTask where
  name : String
  logicalId : String
  op : AneOp
  inputs : Array ValueId
  outVid : ValueId
  outShape : Shape4D
  /-- Parent value ID when this task writes a zero-copy subview into a shared parent buffer. -/
  parentVid? : Option ValueId := none
  subviewByteOff : Nat := 0
  minDramBytes : Nat := 0
  outPlacement : Option EdgePlacementMode := none
  src1Win : SurfaceWindow := {}
  src2Win : SurfaceWindow := {}
  resWin : SurfaceWindow := {}
  stripOutputIdx? : Option Nat := none
  /-- Explicit `ViewCopy` when expanded from non-aliased concat/view. -/
  explicitViewCopy? : Option ViewCopy := none
  deriving Inhabited

def lookupAssoc {α : Type} (arr : Array (ValueId × α)) (v : ValueId) : Option α :=
  (arr.find? fun p => p.1 == v).map Prod.snd

/-- Derive validated distinct 1..7-byte short names for all input and output surfaces. -/
def deriveSurfaceShortNames
    (inputs : Array (ValueId × String × TensorType))
    (inShortOverrides : Array String)
    (outCount : Nat)
    (outShortOverrides : Array String) : Except String (Array String × Array String) := do
  let mut outShorts : Array String := Array.mkEmpty outCount
  for oi in [:outCount] do
    let ov := outShortOverrides.getD oi ""
    let sn := if !ov.isEmpty then ov else if outCount == 1 then "y" else s!"y{oi}"
    if sn.utf8ByteSize < 1 || sn.utf8ByteSize > 7 then
      throw s!"output[{oi}]: shortName '{sn}' length must be 1..7"
    if outShorts.contains sn then
      throw s!"duplicate output shortName '{sn}'"
    outShorts := outShorts.push sn

  let mut inShorts : Array String := Array.mkEmpty inputs.size
  for ii in [:inputs.size] do
    let (_, nm, _) := inputs[ii]!
    let ov := inShortOverrides.getD ii ""
    let sn := if !ov.isEmpty then ov else if inputs.size == 1 then "x" else s!"in{ii}"
    if outShorts.contains sn then
      throw s!"input '{nm}': shortName '{sn}' is reserved for an output surface"
    if sn.utf8ByteSize < 1 || sn.utf8ByteSize > 7 then
      throw s!"input '{nm}': shortName '{sn}' length must be 1..7"
    if inShorts.contains sn then
      throw s!"duplicate input shortName '{sn}'"
    inShorts := inShorts.push sn
  pure (inShorts, outShorts)

/-- Pack logical output tensors sequentially at 64B-aligned byte offsets inside the single
    ABI v3 HWX output surface, returning `(slots, totalPackedBytes)`. -/
@[expose] def packOutputSlots (shapes : Array Shape4D) (names : Array String) : Array OutputSlot × Nat :=
  let rec go (i packOffset : Nat) (acc : Array OutputSlot) : Array OutputSlot × Nat :=
    if h : i < shapes.size then
      let sh := shapes[i]
      let rSt := alignUp (2 * sh.w) dmaLineBytes
      let pSt := sh.h * rSt
      let bSt := sh.c * pSt
      let sz := alignUp (sh.n * bSt) dmaLineBytes
      let nm := names.getD i (if shapes.size == 1 then "y" else s!"y{i}")
      let slot : OutputSlot := {
        name := nm, shape := sh, byteOffset := packOffset, byteSize := sz,
        rowStride := rSt, planeStride := pSt, batchStride := bSt
      }
      go (i + 1) (packOffset + sz) (acc.push slot)
    else
      (acc, packOffset)
  termination_by shapes.size - i
  go 0 0 (Array.mkEmpty shapes.size)

/-- Pure helper computing the packed multi-output HWX output surface shape `(hwxOutShape, isHomogeneous)`. -/
@[expose] def computeHwxOutShape (outSlots : Array OutputSlot) (packOffset : Nat) : Except String (Shape4D × Bool) :=
  if outSlots.size == 1 then
    .ok (outSlots[0]!.shape, true)
  else
    let sh0 := outSlots[0]!.shape
    let allSameHW := outSlots.all fun s => s.shape.n == 1 && s.shape.h == sh0.h && s.shape.w == sh0.w
    let totalC := outSlots.foldl (fun acc s => acc + s.shape.c) 0
    if allSameHW && totalC <= 65535 then
      .ok ({ n := 1, c := totalC, h := sh0.h, w := sh0.w }, true)
    else
      let totalLines := packOffset / dmaLineBytes
      let (cPack, hPack) :=
        if totalLines <= 65535 then (totalLines, 1)
        else
          let hp := (totalLines + 65534) / 65535
          ((totalLines + hp - 1) / hp, hp)
      if cPack == 0 || cPack > 65535 || hPack == 0 || hPack > 65535 then
        .error s!"MemoryPlan: packed multi-output size {packOffset}B exceeds HWX output surface limits"
      else
        .ok ({ n := 1, c := cPack, h := hPack, w := 32 }, false)

-- ============================================================================
-- Main L3 Memory Planner (`AneProgram → Except String MachineProgram`)
-- ============================================================================

def lookupPlaced (ps : List PlacedBuf) (id : Nat) : Option PlacedBuf :=
  ps.find? fun p => p.id == id

/-- Resolve whether an intermediate logical buffer `bufKey` (identified by representative task index)
    is legally eligible for L2 SRAM residence under all `Vane.Verify` hardware rules. -/
def isLogicalBufL2Eligible
    (target : Target)
    (tasks : Array PrepTask)
    (vidToOwner : Array (ValueId × Sum Nat Nat))
    (sharedParents : Array ValueId)
    (repIdx : Nat) : Bool := Id.run do
  let pt := tasks[repIdx]!
  if pt.parentVid?.isSome || sharedParents.contains pt.outVid then
    return false
  if l2ResidentBytes4D pt.outShape >= l2CapacityBytes then
    return false
  match pt.op with
  | .dmaView desc lbl =>
    -- Only `w_slice` and `unpack_in` (non-transpose, N=1, D=1) write directly to L2
    if (lbl != "w_slice" && lbl != "unpack_in") || desc.transposeCW || desc.batchN != 1 || desc.d != 1 then
      return false
  | .neMatmul heads _ _ _ _ _ _ _ totalM =>
    if heads > 1 || totalM > 16 then
      return false
  | _ => pure ()

  let outVid := pt.outVid
  for j in [repIdx + 1 : tasks.size] do
    let cons := tasks[j]!
    if cons.inputs.contains outVid then
      match cons.op with
      | .neConv kh kw sh sw pad mode cin cout _ _ _ _ _ _ hx vy edgePad =>
        if sh > 1 || sw > 1 then
          let cMode := mode.toConv3x3Mode?.getD .dense
          let effH :=
            if cons.inputs[0]? == some outVid && cons.src1Win.fullH > 0 then
              sh * cons.outShape.h
            else pt.outShape.h
          let effW :=
            if cons.inputs[0]? == some outVid && cons.src1Win.fullW > 0 then
              sw * cons.outShape.w
            else pt.outShape.w
          let cs : ConvSpec :=
            if kh == 3 && kw == 3 && sh == sw then
              { kernelSize := 3, mode := cMode, h := effH, w := effW,
                cin := cin, cout := cout, stride := sh, pad := pad,
                hx := hx, vy := vy, edgePad := edgePad }
            else
              { kernelSize := max kh kw, mode := cMode, h := effH, w := effW,
                cin := cin, cout := cout, stride := max sh sw, pad := pad,
                kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
                hx := hx, vy := vy, edgePad := edgePad }
          if cs.winReg != effW || cs.hinReg != effH then
            return false
      | .pe (.pool op kh kw sh sw pad excl) _ | .neAct (.nePool op kh kw sh sw pad excl) _ _ =>
        let pspec : PoolSpec := {
          target := target, op := op, dims := shape4DToDims pt.outShape,
          kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
        }
        match resolvePoolBackend pspec with
        | .ok (_, gh, gw) =>
          if gh.used != pt.outShape.h || gw.used != pt.outShape.w then return false
        | .error _ => return false
      | .dmaView desc lbl =>
        if (lbl != "w_stitch" && lbl != "pack_out") || desc.transposeCW || desc.batchN != 1 || desc.d != 1 then
          return false
      | .neMatmul heads .. =>
        -- Operand A (inputs[0]) is dynamic kernel (must be DRAM/Surface); operand B (inputs[1]) with heads>1 must be DRAM/Surface
        if cons.inputs[0]? == some outVid then return false
        if cons.inputs[1]? == some outVid && heads > 1 then return false
      | _ => pure ()
  let _ := vidToOwner
  return true

/-- Compute `(lastReadTask, firstWriteTask)` bounds for a candidate `(inIdx -> outIdx)` donation. -/
@[expose] def computeDonationTaskBounds
    (buffers : Array BufferStorage)
    (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat))
    (inIdx outIdx : Nat) : Except String (Nat × Nat) := do
  let mut lastRead? : Option Nat := none
  let mut firstWrite? : Option Nat := none
  for ti in [:machineTasks.size] do
    let mt := machineTasks[ti]!
    for inBid in mt.inputs do
      match ← resolveBufferStorage buffers inBid with
      | .surface sIdx .input _ _ _ _ =>
        if sIdx == inIdx then
          lastRead? := some (match lastRead? with | some prev => max prev ti | none => ti)
      | _ => pure ()
    if taskOutSurfIdx[ti]! == some outIdx then
      firstWrite? := some (match firstWrite? with | some prev => min prev ti | none => ti)
  let some lr := lastRead?
    | throw s!"MemoryPlan: buffer donation ({inIdx} -> {outIdx}) has no task reading input surface {inIdx}"
  let some fw := firstWrite?
    | throw s!"MemoryPlan: buffer donation ({inIdx} -> {outIdx}) has no task writing output {outIdx}"
  pure (lr, fw)

/-- Total recursive validator for buffer donation lists, enforcing bounds, uniqueness,
    exact shape & span match, and strict `lastReadTask < firstWriteTask` separation. -/
@[expose] def validateDonationsAux
    (inputSurfs : Array SurfaceSpec)
    (outSlots : Array OutputSlot)
    (hwxOutSpanBytes : Nat)
    (inSurfBufIds : Array BufferId)
    (outSurfBufId : BufferId)
    (buffers : Array BufferStorage)
    (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat))
    (seenIn seenOut : List Nat)
    (acc : Array BufferDonation) : List (Nat × Nat) → Except String (Array BufferDonation)
  | [] => .ok acc
  | (inIdx, outIdx) :: rest => do
    if inIdx >= inputSurfs.size || outIdx >= outSlots.size then
      throw s!"MemoryPlan: buffer donation ({inIdx} -> {outIdx}) out of bounds"
    if seenIn.contains inIdx then
      throw s!"MemoryPlan: duplicate buffer donation input index {inIdx}"
    if seenOut.contains outIdx then
      throw s!"MemoryPlan: duplicate buffer donation output index {outIdx}"
    let inS := inputSurfs[inIdx]!
    let outSl := outSlots[outIdx]!
    if inS.channels.toNat != outSl.shape.c || inS.height.toNat != outSl.shape.h ||
       inS.width.toNat != outSl.shape.w || inS.n.toNat != outSl.shape.n then
      throw s!"MemoryPlan: buffer donation ({inIdx} -> {outIdx}) shape mismatch"
    let inSpanBytes := inS.batchStride.toNat * inS.n.toNat
    if inSpanBytes != hwxOutSpanBytes then
      throw s!"MemoryPlan: buffer donation ({inIdx} -> {outIdx}) surface span mismatch ({inSpanBytes}B != {hwxOutSpanBytes}B)"
    let (lr, fw) ← computeDonationTaskBounds buffers machineTasks taskOutSurfIdx inIdx outIdx
    if lr >= fw then
      throw s!"MemoryPlan: unsafe buffer donation ({inIdx} -> {outIdx}): input last read at task {lr} is not strictly before output first write at task {fw}"
    let d : BufferDonation := {
      inputSurfIdx := inIdx
      outputSurfIdx := outIdx
      inputBuf := inSurfBufIds[inIdx]!
      outputBuf := outSurfBufId
      lastReadTask := lr
      firstWriteTask := fw
    }
    validateDonationsAux inputSurfs outSlots hwxOutSpanBytes inSurfBufIds outSurfBufId
      buffers machineTasks taskOutSurfIdx (inIdx :: seenIn) (outIdx :: seenOut) (acc.push d) rest

/-- Validate optional buffer donations with strict liveness safety:
    - Reject on packed multi-output programs (`outSlots.size > 1`)
    - Reject duplicate `inIdx` or duplicate `outIdx`
    - Shape and surface span must match exactly
    - `lastReadTask(inIdx) < firstWriteTask(outIdx)` strictly (never same-task or post-write read). -/
@[expose] def validateDonations
    (rawDonations : Array (Nat × Nat))
    (inputSurfs : Array SurfaceSpec)
    (outSlots : Array OutputSlot)
    (hwxOutSpanBytes : Nat)
    (inSurfBufIds : Array BufferId)
    (outSurfBufId : BufferId)
    (buffers : Array BufferStorage)
    (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat)) : Except String (Array BufferDonation) := do
  if !rawDonations.isEmpty && outSlots.size > 1 then
    throw s!"MemoryPlan: buffer donation is unsupported on packed multi-output programs (outputs={outSlots.size})"
  validateDonationsAux inputSurfs outSlots hwxOutSpanBytes inSurfBufIds outSurfBufId
    buffers machineTasks taskOutSurfIdx [] [] #[] rawDonations.toList

/-- Consumer shape-sensitivity tier for runtime input `vid` on a single `AneNode`
    (mirrors `Vane.Spec.dagNodeInputTier` identically). -/
private def aneNodeInputTier (vid : ValueId) (nd : IRNode AneOp) : Nat :=
  match nd.op with
  | .pe (.pool ..) _ => if nd.inputs.getD 0 0 == vid then 2 else 0
  | .pe (.reduce ..) _ => if nd.inputs.getD 0 0 == vid then 2 else 0
  | .neConv .. => if nd.inputs.getD 0 0 == vid then 1 else 0
  | .neAct (.nePool ..) => if nd.inputs.getD 0 0 == vid then 1 else 0
  | .neAct (.channelReduce ..) => if nd.inputs.getD 0 0 == vid then 1 else 0
  | .neMatmul .. => if nd.inputs.getD 1 0 == vid then 1 else 0
  | _ => 0

/-- Compute the canonical runtime input packing plan for `prog`, shared by `planMemory`
    and `Vane.Backend.Partition.packStageRuntimeInputRefs`:
    - Unpacked fast path (`numRt <= availRtSurfs`): 1:1 dedicated physical surfaces (zero overhead).
    - Packed path (`numRt > availRtSurfs`): `availRtSurfs - 1` dedicated surfaces + 1 packed runtime
      surface (`[1, cPack, hPack, 32]`), with leading `unpack_in` copies for shape-sensitive consumers. -/
def computeRuntimeInputPackPlan (prog : AneProgram) : Except String Vane.Spec.RuntimeInputPackPlan := do
  let g := prog.graph
  let isStaticVid (v : ValueId) : Bool := prog.staticConsts.any fun p => p.1 == v
  let rtInputs := g.inputs.filter fun e => !isStaticVid e.1
  let numRt := rtInputs.size
  let hasConstSurf := g.inputs.any fun e => isStaticVid e.1
  let availRtSurfs := if hasConstSurf then 2 else 3
  if numRt <= availRtSurfs then
    pure {
      isPacked := false
      dedicatedRtIdxs := List.range numRt
      packedSlots := []
      packedSurfDims := { c := 1, h := 1, w := 32 }
      packedPhysIdx := numRt
      staticPhysIdx := numRt
      unpackedInputIds := []
    }
  else
    match Vane.Spec.extractMultiDagAne? prog with
    | some desc =>
      pure (Vane.Spec.packRuntimeInputPlan desc.inputs.toList desc.nodes.toList)
    | none =>
      let mut rtDagInps : List Vane.Spec.DagAneInput := []
      for (vid, nm, ty) in rtInputs do
        let sh ← tensorTypeToShape4D ty s!"input '{nm}'"
        if sh.n != 1 then
          throw s!"MemoryPlan: packed runtime input '{nm}' requires batch N=1 (got N={sh.n})"
        rtDagInps := rtDagInps ++ [{ id := vid, dims := shape4DToDims sh, staticData? := none }]
      let dummyNodes : List Vane.Spec.DagAneNode :=
        rtDagInps.filterMap fun di =>
          let tier := g.nodes.foldl (fun acc nd => max acc (aneNodeInputTier di.id nd)) 0
          if tier == 2 then
            some (.pePool di.id 0 di.dims di.dims 1 1 1 1 0 0 .max)
          else if tier == 1 then
            some (.nePool di.id 0 di.dims di.dims 1 1 1 1 0 0 .max)
          else none
      pure (Vane.Spec.packRuntimeInputPlanList rtDagInps hasConstSurf dummyNodes)

/-- Check one axis ordering `(da, sa) <= (db, sb) <= (dc, sc)` for non-overlapping NE view writes
    (mirrors `Vane.Verify.vNeViewAxisOrderOk`). -/
private def neViewAxisOrderOk (rowW da sa db sb dc sc : Nat) : Bool :=
  let okA := da <= 1 || rowW <= sa
  let span1 := if da > 1 then da * sa else rowW
  let okB := db <= 1 || span1 <= sb
  let span2 := if db > 1 then db * sb else span1
  let okC := dc <= 1 || span2 <= sc
  okA && okB && okC

/-- Non-overlapping destination stride predicate for NE view tasks
    (mirrors `Vane.Verify.vNeViewDstNonOverlapping`). -/
private def neViewDstNonOverlapping (rowW n nSt outC cSt h hSt : Nat) : Bool :=
  neViewAxisOrderOk rowW h hSt outC cSt n nSt ||
  neViewAxisOrderOk rowW outC cSt h hSt n nSt ||
  neViewAxisOrderOk rowW h hSt n nSt outC cSt ||
  neViewAxisOrderOk rowW n nSt h hSt outC cSt ||
  neViewAxisOrderOk rowW outC cSt n nSt h hSt ||
  neViewAxisOrderOk rowW n nSt outC cSt h hSt

/-- Resolve a `ValueId` through `readSubviewOf` to `(rootVid, accumulatedByteOff)`. -/
def resolveReadAlias
    (rsv : Array (ValueId × ValueId × Nat × Shape4D)) (v : ValueId) : ValueId × Nat :=
  match rsv.find? fun e => e.1 == v with
  | some (_, rootVid, off, _) => (rootVid, off)
  | none => (v, 0)

/-- Build a strided T-mode `ViewCopy` writing a `transpose` chunk directly into a `wConcat` parent
    buffer of shape `fullOutSh` (at `outOff = 0`; the chunk's `2 * w0` offset is carried in
    `subviewByteOff`). Returns `(newCopy, rawActualOutExt, rawKernelOutExt)` when all stride and
    non-overlap invariants hold. -/
def tryBuildWConcatTransposeCopy
    (inSh outChunkSh fullOutSh : Shape4D) (desc : DmaViewSpec) :
    Option (ViewCopy × Nat × Nat) := Id.run do
  if !desc.transposeCW || desc.d != 1 || desc.concatAxis?.isSome ||
     desc.srcBaseOff != 0 || desc.dstBaseOff != 0 ||
     inSh.n != 1 || outChunkSh.n != 1 || fullOutSh.n != 1 ||
     outChunkSh.c != fullOutSh.c || outChunkSh.h != fullOutSh.h then
    return none
  let inDims := shape4DToDims inSh
  let outDims := shape4DToDims outChunkSh
  let some perm := Vane.Spec.matchTransposePerm? inDims outDims desc
    | return none
  if perm.size != 4 || perm[3]! == 3 then
    return none
  let aC := perm[3]!
  let posOf (ax : Nat) : Nat := Id.run do
    for i in [:4] do
      if perm[i]! == ax then return i
    return 0
  let xArr := inSh.toArray
  let rem : Array Nat := (#[0, 1, 2] : Array Nat).filter (fun a => a != aC)
  if rem.size != 2 then return none
  let (aN, aH) :=
    if xArr[rem[0]!]! == 1 && xArr[rem[1]!]! > 1 && posOf rem[1]! < posOf 3 then
      (rem[1]!, rem[0]!)
    else
      (rem[0]!, rem[1]!)
  let tn := xArr[aN]!
  let tc := xArr[aC]!
  let th := xArr[aH]!
  let tw := xArr[3]!
  let pCp := desc.toViewCopy
  if pCp.n != tn || pCp.c != tc || pCp.h != th || pCp.w != tw ||
     pCp.d != 1 || !pCp.transposeCW then
    return none
  let ys := fullOutSh.dramStrides
  let outNSt := if tn > 1 then ys[posOf aN]! else 0
  let outPSt := if tw > 1 then ys[posOf 3]! else 0
  let outRSt := if th > 1 then ys[posOf aH]! else 0
  let outRowW := alignUp (2 * tc) dmaLineBytes
  if !neViewDstNonOverlapping outRowW tn outNSt tw outPSt th outRSt then
    return none
  let rawActualOutExt := 2 * tc + (th - 1) * outRSt + (tw - 1) * outPSt + (tn - 1) * outNSt
  let rawKernelOutExt := 2 * tw + (th - 1) * outRSt + (tc - 1) * outPSt + (tn - 1) * outNSt
  let newCp : ViewCopy := {
    pCp with
    outOff := 0
    outNStride := outNSt
    outPlaneStride := outPSt
    outRowStride := outRSt
  }
  return some (newCp, rawActualOutExt, rawKernelOutExt)


end Vane.Backend.MemoryPlan
