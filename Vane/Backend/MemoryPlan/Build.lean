module

public import Vane.Backend.MemoryPlan.Prep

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

/-- Phase 3 of `planMemory`: build ABI v3 `SurfaceSpec`s, allocate `BufferStorage` entries,
    assemble `MachineTask`s with temporary L2 staging ranges and Linux kernel DMA tile bounds,
    and validate buffer donations. -/
def buildMachineProgram
    (prog : AneProgram)
    (prep : PreparedMemoryPlan)
    (taskOutSurfIdx : Array (Option Nat))
    (isRepBuf : Array Bool)
    (repOfTask : Array Nat)
    (bufShapeOf : Array Shape4D)
    (placedL2 : List PlacedBuf)
    (taskPlans : Array MachineTilePlan)
    (peakL2 : Nat)
    (placedScratch : List PlacedBuf)
    (scratchBytes : Nat) : Except String MachineProgram := do
  let g := prog.graph
  let rtInputs := prep.rtInputs
  let stInputs := prep.stInputs
  let stSlots := prep.stSlots
  let numRt := rtInputs.size
  let hasConstSurf := prep.hasConstSurf
  let shMap := prep.shMap
  let rtPlan := prep.rtPlan
  let packedInShape := prep.packedInShape
  let staticConstBytes := prep.staticConstBytes
  let constSurfShape := prep.constSurfShape
  let physInCount := prep.physInCount
  let inShorts := prep.inShorts
  let outShorts := prep.outShorts
  let outSlots := prep.outSlots
  let hwxOutShape := prep.hwxOutShape
  let readSubviewOf := prep.readSubviewOf
  let prepTasks := prep.prepTasks
  let n := prepTasks.size
  let getSh := fun (v : ValueId) (ctx : String) => do
    match lookupAssoc shMap v with
    | some s => pure s
    | none => throw s!"MemoryPlan ({ctx}): missing shape for %{v}"
  -- Build SurfaceSpecs: 1..3 physical input surfaces (dedicated + optional packed runtime + optional bundled static constant)
  -- + SINGLE ABI v3 HWX output surface (`buf_id = 4`)
  let mut inputSurfs : Array SurfaceSpec := Array.mkEmpty physInCount
  if !rtPlan.isPacked then
    for ii in [:numRt] do
      let (vid, nm, _) := rtInputs[ii]!
      let sh ← getSh vid nm
      let s ← makeFp16Surface g.target inShorts[ii]! s!"input_{nm}" .input sh.c sh.h sh.w sh.n
      inputSurfs := inputSurfs.push s
  else
    for pIdx in [:rtPlan.dedicatedRtIdxs.length] do
      let rtIdx := rtPlan.dedicatedRtIdxs[pIdx]!
      let (vid, nm, _) := rtInputs[rtIdx]!
      let sh ← getSh vid nm
      let s ← makeFp16Surface g.target inShorts[pIdx]! s!"input_{nm}" .input sh.c sh.h sh.w sh.n
      inputSurfs := inputSurfs.push s
    let sPack ← makeFp16Surface g.target inShorts[rtPlan.packedPhysIdx]! "input_packed" .input
      packedInShape.c packedInShape.h packedInShape.w 1
    let packSpan := sPack.batchStride.toNat * sPack.n.toNat
    if packSpan != Vane.Spec.surfSpan rtPlan.packedSurfDims then
      throw s!"MemoryPlan: packed runtime input surface span {packSpan} != expected {Vane.Spec.surfSpan rtPlan.packedSurfDims}"
    inputSurfs := inputSurfs.push sPack
  if hasConstSurf then
    let s ← makeFp16Surface g.target inShorts[rtPlan.staticPhysIdx]! "input_const" .input
      constSurfShape.c constSurfShape.h constSurfShape.w 1
    let constSpan := s.batchStride.toNat * s.n.toNat
    if constSpan != staticConstBytes.size then
      throw s!"MemoryPlan: static constant surface span {constSpan} != encoded bytes {staticConstBytes.size}"
    inputSurfs := inputSurfs.push s

  let hwxOutSym :=
    if g.outputs.size == 1 then s!"output_{outSlots[0]!.name}"
    else "output_packed"
  let hwxOutSurf ← makeFp16Surface g.target outShorts[0]! hwxOutSym .output
    hwxOutShape.c hwxOutShape.h hwxOutShape.w hwxOutShape.n
  let outputSurfs : Array SurfaceSpec := #[hwxOutSurf]

  -- Verify all packed logical output slots fit cleanly and pairwise non-overlapping inside `hwxOutSurf`
  let hwxOutSpanBytes := hwxOutSurf.batchStride.toNat * hwxOutSurf.n.toNat
  for oi in [:outSlots.size] do
    let sl := outSlots[oi]!
    if sl.byteOffset % dmaLineBytes != 0 || sl.byteOffset + sl.byteSize > hwxOutSpanBytes then
      throw s!"MemoryPlan: packed output[{oi}] [{sl.byteOffset}, {sl.byteOffset + sl.byteSize}) exceeds HWX output surface span {hwxOutSpanBytes}"
    for oj in [oi + 1 : outSlots.size] do
      let sj := outSlots[oj]!
      if sl.byteOffset < sj.byteOffset + sj.byteSize && sj.byteOffset < sl.byteOffset + sl.byteSize then
        throw s!"MemoryPlan: packed outputs {oi} and {oj} overlap in output surface"

  -- Allocate `BufferId`s in `buffers : Array BufferStorage`
  let mut buffers : Array BufferStorage := #[]
  let mut vidToBuf : Array (ValueId × BufferId) := #[]

  -- 1. Input surface buffers (BAR slots `6 .. 6 + physInCount - 1`)
  let mut inSurfBufIds : Array BufferId := Array.mkEmpty physInCount
  if !rtPlan.isPacked then
    for ii in [:numRt] do
      let (vid, nm, _) := rtInputs[ii]!
      let sh ← getSh vid nm
      let bid := buffers.size
      buffers := buffers.push (.surface ii .input (barSlotFirstSurface + ii.toUInt8) sh {})
      vidToBuf := vidToBuf.push (vid, bid)
      inSurfBufIds := inSurfBufIds.push bid
  else
    for pIdx in [:rtPlan.dedicatedRtIdxs.length] do
      let rtIdx := rtPlan.dedicatedRtIdxs[pIdx]!
      let (vid, nm, _) := rtInputs[rtIdx]!
      let sh ← getSh vid nm
      let bid := buffers.size
      buffers := buffers.push (.surface pIdx .input (barSlotFirstSurface + pIdx.toUInt8) sh {})
      vidToBuf := vidToBuf.push (vid, bid)
      inSurfBufIds := inSurfBufIds.push bid
    let packedBid := buffers.size
    buffers := buffers.push (.surface rtPlan.packedPhysIdx .input
      (barSlotFirstSurface + rtPlan.packedPhysIdx.toUInt8) packedInShape {})
    inSurfBufIds := inSurfBufIds.push packedBid
    for sl in rtPlan.packedSlots do
      let (vid, nm, _) := rtInputs[sl.rtIdx]!
      let sh ← getSh vid nm
      let subBid := buffers.size
      buffers := buffers.push (.subview packedBid sl.byteOff sh {})
      vidToBuf := vidToBuf.push (vid, subBid)
  if hasConstSurf then
    let constBid := buffers.size
    buffers := buffers.push (.surface rtPlan.staticPhysIdx .input
      (barSlotFirstSurface + rtPlan.staticPhysIdx.toUInt8) constSurfShape {})
    inSurfBufIds := inSurfBufIds.push constBid
    for (vid, nm, _) in stInputs do
      let sh ← getSh vid nm
      let some (_, slotOff) := stSlots.find? fun p => p.1.id == vid
        | throw s!"MemoryPlan: internal error: missing packed slot for static constant '{nm}' (%{vid})"
      let subBid := buffers.size
      buffers := buffers.push (.subview constBid slotOff sh {})
      vidToBuf := vidToBuf.push (vid, subBid)

  -- 2. Single ABI v3 HWX output surface buffer (BAR slot `6 + physInCount`)
  let outSurfIdx := physInCount
  let outSurfBufId := buffers.size
  buffers := buffers.push (.surface outSurfIdx .output (barSlotFirstSurface + outSurfIdx.toUInt8) hwxOutShape {})
  if g.outputs.size == 1 && prog.stripCount == 1 && prog.stripHeight == 0 then
    vidToBuf := vidToBuf.push (g.outputs[0]!, outSurfBufId)

  -- 3. Intermediate L2 and BAR 3 DRAM scratch buffers (one per representative `rep`)
  let mut repBufIds : Array (Option BufferId) := Array.replicate n none
  for rep in [:n] do
    if !isRepBuf[rep]! then continue
    let sh := bufShapeOf[rep]!
    let bid := buffers.size
    match lookupPlaced placedL2 rep with
    | some pb =>
      buffers := buffers.push (.l2 pb.base pb.bytes sh)
    | none =>
      match lookupPlaced placedScratch rep with
      | some pb =>
        buffers := buffers.push (.dramScratch pb.base pb.bytes sh)
      | none =>
        throw s!"internal error: representative buffer {rep} missing from L2 and scratch placements"
    repBufIds := repBufIds.set! rep (some bid)
    let keyVid := prepTasks[rep]!.parentVid?.getD prepTasks[rep]!.outVid
    vidToBuf := vidToBuf.push (keyVid, bid)

  -- 4. Zero-copy read subviews (contiguous C-axis slice aliases!)
  for (slVid, parentInVid, byteOff, slSh) in readSubviewOf do
    let some parentBid := lookupAssoc vidToBuf parentInVid
      | throw s!"internal error: read subview parent %{parentInVid} missing buffer"
    let bid := buffers.size
    buffers := buffers.push (.subview parentBid byteOff slSh {})
    vidToBuf := vidToBuf.push (slVid, bid)

  -- 5. Build `MachineTask`s with explicit input/output `BufferId`s (using zero-copy subviews for strips, SOK, & packed multi-outputs!)
  let mut machineTasks : Array MachineTask := Array.mkEmpty n
  for ti in [:n] do
    let pt := prepTasks[ti]!
    let pl := taskPlans[ti]!

    -- Resolve input BufferIds (adding zero-copy SurfaceWindow subviews when reading a strip band of an input surface)
    let mut inBufs : Array BufferId := Array.mkEmpty pt.inputs.size
    for slot in [:pt.inputs.size] do
      let iv := pt.inputs[slot]!
      let some baseBid := lookupAssoc vidToBuf iv
        | throw s!"internal error: task '{pt.name}' input %{iv} has no allocated BufferId"
      let win := if slot == 0 then pt.src1Win else if slot == 1 then pt.src2Win else {}
      if win.fullH > 0 || win.fullW > 0 then
        let inSh ← getSh iv pt.name
        let winH := if win.fullH > 0 then
          match pt.op with
          | .neConv kh kw sh sw pad _ _ _ _ _ _ _ _ _ _ vy _ =>
            if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
              pt.outShape.h / max 1 vy
            else if kh == 2 && kw == 2 && sh == 2 && sw == 2 then
              2 * pt.outShape.h
            else match pad with
              | .strip ptop pbot => if kh == 3 then pt.outShape.h + 2 - ptop - pbot else pt.outShape.h
              | .explicit ptop _ pbot _ => if kh == 3 then pt.outShape.h + 2 - ptop - pbot else pt.outShape.h
              | _ => pt.outShape.h
          | _ => pt.outShape.h
          else inSh.h
        let winW := if win.fullW > 0 then
          match pt.op with
          | .neConv kh kw sh sw pad _ _ _ _ _ _ _ _ _ hx _ _ =>
            if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
              pt.outShape.w / max 1 hx
            else if kh == 2 && kw == 2 && sh == 2 && sw == 2 then
              2 * pt.outShape.w
            else match pad with
              | .explicit _ pleft _ pright => if kw == 3 then pt.outShape.w + 2 - pleft - pright else pt.outShape.w
              | _ => pt.outShape.w
          | _ => pt.outShape.w
          else inSh.w
        let winSh : Shape4D := { inSh with h := winH, w := winW }
        let subBid := buffers.size
        buffers := buffers.push (.subview baseBid 0 winSh win)
        inBufs := inBufs.push subBid
      else
        inBufs := inBufs.push baseBid

    -- Resolve output BufferId (single HWX output surface, subview into packed output surface, or intermediate L2/DRAM)
    let outBid ← match taskOutSurfIdx[ti]! with
      | some _ =>
        if pt.subviewByteOff > 0 || pt.resWin.fullH > 0 || pt.resWin.fullW > 0 || pt.outShape != hwxOutShape then
          let subBid := buffers.size
          buffers := buffers.push (.subview outSurfBufId pt.subviewByteOff pt.outShape pt.resWin)
          pure subBid
        else
          pure outSurfBufId
      | none =>
        let rep := repOfTask[ti]!
        let some parBid := repBufIds[rep]!
          | throw s!"internal error: task '{pt.name}' missing intermediate BufferId for rep {rep}"
        if pt.subviewByteOff > 0 then
          let subBid := buffers.size
          buffers := buffers.push (.subview parBid pt.subviewByteOff pt.outShape {})
          pure subBid
        else
          pure parBid

    let (eng, isMb) : Engine × Bool := match pt.op, pl with
      | .neConv .., _ => (.ne, false)
      | .neAct .., _ => (.ne, false)
      | .neMatmul heads .., _ => (.ne, heads > 1)
      | .dmaView .., .dmaView _ cp _ _ => (.ne, cp.n > 1)
      | .dmaView desc _, _ => (.ne, desc.batchN > 1)
      | .pe (.reduce _ axes _) _, _ =>
        let inSh := (lookupAssoc shMap pt.inputs[0]!).getD pt.outShape
        (.pe, (peReduceAxes inSh.c inSh.h axes.reduceC axes.reduceH).sN > 1)
      | .pe .., _ => (.pe, false)

    -- Compute header[7] liveL2Mask (exact 64 KiB blocks for all L2 buffers live at task `ti`)
    let mut l2Mask : UInt32 := 0
    if ti + 1 < n then
      for r in liveAt placedL2 ti do
        l2Mask := l2Mask ||| l2BlockMask r.base r.hi

    -- Record task temporary L2 staging ranges for ALL MachineTilePlan variants (self-describing MachineIR!)
    let src1IsL2Buf := isBufferL2 buffers inBufs[0]!
    let resIsL2Buf := isBufferL2 buffers outBid
    let tempL2 : List Range := match pl with
      | .neConv cp _ _ =>
        let rSrc := if !src1IsL2Buf then [{ base := cp.srcStageBase, bytes := alignUp (srcL2BytesConv cp.shape cp.tiling) dmaLineBytes }] else []
        let rRes := if !resIsL2Buf then
          let rsz := if cp.direct then neDirectResBytes cp.tiling.f cp.tiling.fat cp.tiling.wu (effOcgConv cp.shape cp.tiling) * cp.shape.phases
                     else cp.tiling.tileHeight * cp.shape.vy * resRowStrideConv cp.shape cp.tiling
          [{ base := cp.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc ++ rRes
      | .neAct ap _ =>
        let stripW := ap.tiling.stripWidth
        let u := pt.outShape.c * (2 * min (alignUp pt.outShape.w 8) (max stripW 32))
        let rSrc := if !src1IsL2Buf then [{ base := ap.srcStageBase, bytes := alignUp (ap.tiling.tileHeight * u) dmaLineBytes }] else []
        let du := pt.outShape.c * (2 * min (alignUp pt.outShape.w 8) (max stripW 32))
        let rRes := if !resIsL2Buf then
          let rsz := if ap.direct then neActDirectResBytes ap.tiling.f ap.tiling.fat ap.tiling.wu else ap.tiling.tileHeight * du
          [{ base := ap.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc ++ rRes
      | .nePool np gh gw =>
        let inSh := buffers[inBufs[0]!]!.shape
        let stripW := np.stripWidth
        let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
        let rSrc := if !src1IsL2Buf then
          [{ base := np.srcStageBase, bytes := alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out np.tileHeight true * (inSh.c * 2 * px)) dmaLineBytes }]
        else []
        let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
        let rRes := if !resIsL2Buf then
          let rsz := if np.direct then neActDirectResBytes np.f np.fat np.wu else alignUp (np.tileHeight * inSh.c * drow) dmaLineBytes
          [{ base := np.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc ++ rRes
      | .neChannelReduce nc =>
        let inSh := buffers[inBufs[0]!]!.shape
        let stripW := nc.stripWidth
        let px := min (alignUp inSh.w 8) stripW
        let rSrc := if !src1IsL2Buf then [{ base := nc.srcStageBase, bytes := alignUp (nc.tileHeight * inSh.c * 2 * px) dmaLineBytes }] else []
        let drow := 2 * min (alignUp inSh.w 8) (max stripW 32)
        let rRes := if !resIsL2Buf then
          let rsz := if nc.direct then neActDirectResBytes nc.f nc.fat nc.wu else alignUp (nc.tileHeight * drow) dmaLineBytes
          [{ base := nc.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc ++ rRes
      | .neMatmul mp =>
        match pt.op with
        | .neMatmul _ m k nCols .. =>
          let stripW := (128 : Nat) >>> mp.tiling.shPref
          let bIsL2 := isBufferL2 buffers inBufs[1]!
          let rSrc := if !bIsL2 then [{ base := mp.srcStageBase, bytes := alignUp (k * (2 * min (alignUp nCols 8) (max stripW 32))) dmaLineBytes }] else []
          let dchs := 2 * min (alignUp nCols 8) (max stripW 32)
          let rRes := if !resIsL2Buf then
            let rsz := if mp.direct then neDirectResBytes mp.tiling.f mp.tiling.fat mp.tiling.wu 0 else m * dchs
            [{ base := mp.resStageBase, bytes := alignUp rsz dmaLineBytes }]
          else []
          rSrc ++ rRes
        | _ => []
      | .dmaView vp cp _ _ =>
        let rSrc := if !src1IsL2Buf then [{ base := vp.srcStageBase, bytes := alignUp (viewSrcL2Bytes cp vp.tiling) dmaLineBytes }] else []
        let rRes := if !resIsL2Buf then [{ base := vp.resStageBase, bytes := alignUp (viewResL2Bytes g.target cp vp.tiling) dmaLineBytes }] else []
        rSrc ++ rRes
      | .pe pp =>
        let effStripW := max (peStripWidth pp.tiling.k) 32
        let th := pp.tiling.tileHeight
        let whole1 := pp.hwSrc2?.isSome && pp.hwSrc1.c == 1 && pp.hwSrc1.h == 1 && pp.hwSrc1.w > 1 && pp.outDims.h > 1 && th < pp.outDims.h
        let row1 := 2 * (if whole1 then alignUp pp.hwSrc1.w 8 else min (alignUp pp.hwSrc1.w 8) effStripW)
        let sz1 := (if pp.hwSrc1.h > 1 then th else 1) * (pp.hwSrc1.c * row1)
        let rSrc1 := if !src1IsL2Buf then [{ base := pp.src1StageBase, bytes := alignUp sz1 dmaLineBytes }] else []
        let rSrc2 := match pp.hwSrc2?, inBufs[1]? with
          | some hw2, some b2 =>
            if !isBufferL2 buffers b2 then
              let whole2 := hw2.c == 1 && hw2.h == 1 && hw2.w > 1 && pp.outDims.h > 1 && th < pp.outDims.h
              let row2 := 2 * (if whole2 then alignUp hw2.w 8 else min (alignUp hw2.w 8) effStripW)
              let sz2 := (if hw2.h > 1 then th else 1) * (hw2.c * row2)
              [{ base := pp.src2StageBase, bytes := alignUp sz2 dmaLineBytes }]
            else []
          | _, _ => []
        let drow := 2 * min (alignUp pp.outDims.w 8) effStripW
        let rRes := if !resIsL2Buf then
          let rsz := if pp.direct then peDirectResBytes pp.outDims.c drow th else th * (pp.outDims.c * drow)
          [{ base := pp.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc1 ++ rSrc2 ++ rRes
      | .pePool pp gh gw =>
        let inSh := buffers[inBufs[0]!]!.shape
        let stripW := (1 : Nat) <<< pp.k
        let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
        let rSrc := if !src1IsL2Buf then
          [{ base := pp.srcStageBase, bytes := alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out pp.tileHeight false * (inSh.c * 2 * px)) dmaLineBytes }]
        else []
        let drow := 2 * min (alignUp gw.out 8) (max stripW 32)
        let rRes := if !resIsL2Buf then
          let rsz := if pp.direct then peDirectResBytes inSh.c drow pp.tileHeight else alignUp (pp.tileHeight * inSh.c * drow) dmaLineBytes
          [{ base := pp.resStageBase, bytes := alignUp rsz dmaLineBytes }]
        else []
        rSrc ++ rRes
      | .peReduce pr =>
        let inSh := buffers[inBufs[0]!]!.shape
        let ax := match pt.op with
          | .pe (.reduce _ axes _) _ => peReduceAxes inSh.c inSh.h axes.reduceC axes.reduceH
          | _ => peReduceAxes inSh.c inSh.h false false
        let stripW := (1 : Nat) <<< pr.k
        let px := min (alignUp inSh.w 8) (max stripW 32)
        let rSrc := if !src1IsL2Buf then [{ base := pr.srcStageBase, bytes := alignUp (pr.tileHeight * ax.sC * ax.sD * 2 * px) dmaLineBytes }] else []
        let rRes := if !resIsL2Buf then [{ base := pr.resStageBase, bytes := 2048 }] else []
        rSrc ++ rRes

    let (hwSrc1Win, hwSrc2Win) := match pt.op with
      | .pe (.binary _ true) _ => (pt.src2Win, pt.src1Win)
      | _ => (pt.src1Win, pt.src2Win)
    let src2IsL2Buf := match inBufs[1]? with
      | some b2 => isBufferL2 buffers b2
      | none => false
    let (hwSrc1IsL2, hwSrc2IsL2) := match pt.op with
      | .pe (.binary _ true) _ => (src2IsL2Buf, src1IsL2Buf)
      | _ => (src1IsL2Buf, src2IsL2Buf)
    machineTasks := machineTasks.push {
      id := ti
      name := pt.name
      logicalId := pt.logicalId
      opKind := pt.op.opKindLabel
      engine := eng
      isMultiBatch := isMb
      op := pt.op
      tilePlan := pl
      inputs := inBufs
      output := outBid
      outShape := pt.outShape
      tempL2 := tempL2
      liveL2Mask := l2Mask
      src1L2Win := if hwSrc1IsL2 then hwSrc1Win else {}
      src2L2Win := if hwSrc2IsL2 then hwSrc2Win else {}
    }

  -- 5b. Compute Linux kernel `ane_hx_dma_tile` / `ane_hx_dma_fits` upper bounds for every
  --     binary PE source port backed by an input surface (`input_const`, `input_packed`, or
  --     standalone unpacked input) or BAR 3 DRAM scratch. Bump `allocSize` (16 KiB-aligned)
  --     or `scratchBytes` (64B-aligned) only when `reqEnd` exceeds the default allocation,
  --     keeping logical surface `span`, `sectionSize`, `packedConstSurfDims`, and
  --     `constants.bin` unchanged.
  let mut inputMinAllocEnd : Array Nat := Array.replicate inputSurfs.size 0
  let mut maxScratchDmaEnd : Nat := 0
  let peKernelDmaEnd (outDims hw : TensorDims) (off dmaRow dmaPlane : Nat) : Nat :=
    if outDims.c == 0 || outDims.h == 0 || outDims.w == 0 then 0
    else
      let effRow := if hw.h > 1 || n == 1 then dmaRow else 0
      let effPlane := if hw.c > 1 || n == 1 then dmaPlane else 0
      let extent := 2 * outDims.w + (outDims.h - 1) * effRow + (outDims.c - 1) * effPlane
      off + alignUp extent dmaLineBytes
  for mt in machineTasks do
    match mt.op, mt.tilePlan with
    | .pe (.binary _ rev) _, .pe pp =>
      let b1 := if rev then mt.inputs[1]! else mt.inputs[0]!
      let b2 := if rev then mt.inputs[0]! else mt.inputs[1]!
      let outDims := pp.outDims
      let hw1 := pp.hwSrc1
      let hw2 := pp.hwSrc2?.getD outDims
      for (bid, hw) in #[(b1, hw1), (b2, hw2)] do
        match ← resolveBufferStorage buffers bid with
        | .surface sIdx .input _ bOff win _ =>
          let (wOff, dmaRow, dmaPlane, _) := surfaceDmaWindow win hw.c hw.h hw.w
          let reqEnd := peKernelDmaEnd outDims hw (bOff + wOff) dmaRow dmaPlane
          if sIdx < inputMinAllocEnd.size then
            inputMinAllocEnd := inputMinAllocEnd.set! sIdx (max inputMinAllocEnd[sIdx]! reqEnd)
        | .dramScratch o _ =>
          let dmaRow := alignUp (2 * hw.w) dmaLineBytes
          let dmaPlane := hw.h * dmaRow
          let reqEnd := peKernelDmaEnd outDims hw o dmaRow dmaPlane
          maxScratchDmaEnd := max maxScratchDmaEnd reqEnd
        | _ => pure ()
    | _, _ => pure ()

  for sIdx in [:inputSurfs.size] do
    let s := inputSurfs[sIdx]!
    let span := s.batchStride.toNat * s.n.toNat
    let defaultAlloc := alignUp span pageSize
    let reqEnd := inputMinAllocEnd[sIdx]!
    if reqEnd > defaultAlloc then
      let newAlloc := alignUp (max span reqEnd) pageSize
      if newAlloc > maxSegmentVmSize then
        throw s!"MemoryPlan: surface '{s.shortName}' kernel DMA allocSize {newAlloc} exceeds {maxSegmentVmSize}"
      let newAllocU64 ← natToU64Checked newAlloc s!"surface '{s.shortName}' allocSize"
      inputSurfs := inputSurfs.set! sIdx { s with allocSize := some newAllocU64 }

  let scratchBytes := max scratchBytes maxScratchDmaEnd
  if scratchBytes > maxSegmentVmSize then
    throw s!"MemoryPlan: BAR 3 scratch size {scratchBytes} exceeds {maxSegmentVmSize}"

  -- 6. Validate optional buffer donations with strict liveness safety (never donate packed/static surfaces)
  if rtPlan.isPacked && !prog.donations.isEmpty then
    throw "MemoryPlan: buffer donations are not supported when runtime inputs are packed"
  for (inIdx, _) in prog.donations do
    if inIdx >= numRt then
      throw s!"MemoryPlan: buffer donation input index {inIdx} targets static constant surface or is out of bounds (runtime={numRt})"
  let donations ← validateDonations prog.donations inputSurfs outSlots hwxOutSpanBytes
    inSurfBufIds outSurfBufId buffers machineTasks taskOutSurfIdx

  let witness : MemoryPlanWitness := {
    l2Placed := placedL2
    scratchPlaced := placedScratch
    l2Peak := peakL2
    l2Capacity := l2CapacityBytes
  }
  if !witness.l2WithinCapacity then
    throw s!"MemoryPlan witness violation: l2Peak={peakL2}B exceeds {l2CapacityBytes}B"

  pure {
    target := g.target
    inputSurfaces := inputSurfs
    outputSurfaces := outputSurfs
    outputs := outSlots
    buffers := buffers
    tasks := machineTasks
    kernelBytes := 0
    scratchBytes := scratchBytes
    l2PeakBytes := peakL2
    stripCount := prog.stripCount
    stripHeight := prog.stripHeight
    donations := donations
    staticConstBytes := staticConstBytes
    witness := witness
  }


end Vane.Backend.MemoryPlan
