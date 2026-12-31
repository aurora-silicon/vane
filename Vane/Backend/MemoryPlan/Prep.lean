module

public import Vane.Backend.MemoryPlan.TilePlan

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

/-- Output of Phase 1 (`prepareAnePlanTasks`): validated input/output surface packing,
    zero-copy subview resolution, and flat `PrepTask` list ready for live-interval L2/DRAM
    allocation. -/
structure PreparedMemoryPlan where
  rtInputs : Array (ValueId × String × TensorType)
  stInputs : Array (ValueId × String × TensorType)
  stSlots : List (Vane.Spec.DagAneInput × Nat)
  hasConstSurf : Bool
  shMap : Array (ValueId × Shape4D)
  rtPlan : Vane.Spec.RuntimeInputPackPlan
  packedInShape : Shape4D
  staticConstBytes : ByteArray
  constSurfShape : Shape4D
  physInCount : Nat
  inShorts : Array String
  outShorts : Array String
  outSlots : Array OutputSlot
  hwxOutShape : Shape4D
  readSubviewOf : Array (ValueId × ValueId × Nat × Shape4D)
  sharedParents : Array ValueId
  prepTasks : Array PrepTask
  directMultiOutMap : Array (Option Nat)

/-- Phase 1 of `planMemory`: validate inputs/outputs, pack static constants and runtime inputs,
    resolve zero-copy concat/reshape/slice aliases, and expand `AneProgram` nodes into flat
    `PrepTask`s. -/
def prepareAnePlanTasks (prog : AneProgram) : Except String PreparedMemoryPlan := do
  let g := prog.graph
  let isStaticVid (v : ValueId) : Bool := prog.staticConsts.any fun p => p.1 == v
  let mut rtInputs : Array (ValueId × String × TensorType) := #[]
  let mut stInputs : Array (ValueId × String × TensorType) := #[]
  let mut seenStatic : Bool := false
  for inp in g.inputs do
    if isStaticVid inp.1 then
      seenStatic := true
      stInputs := stInputs.push inp
    else
      if seenStatic then
        throw "MemoryPlan: runtime inputs must precede static constant inputs"
      rtInputs := rtInputs.push inp
  let numRt := rtInputs.size
  let hasConstSurf := !stInputs.isEmpty
  if numRt == 0 && !hasConstSurf then
    throw "MemoryPlan: graph must have at least 1 input surface"
  if g.outputs.isEmpty then
    throw "MemoryPlan: graph must have at least 1 output"
  if g.nodes.isEmpty && g.outputs.size < 2 then
    throw "MemoryPlan: graph must have at least 1 node"

  -- Collect shapes of all SSA values in `g`
  let mut shMap : Array (ValueId × Shape4D) := #[]
  for (vid, nm, ty) in g.inputs do
    shMap := shMap.push (vid, ← tensorTypeToShape4D ty s!"input '{nm}'")
  for nd in g.nodes do
    for (ov, oty) in nd.outputs do
      shMap := shMap.push (ov, ← tensorTypeToShape4D oty s!"node '{nd.name}'")

  let getSh := fun (v : ValueId) (ctx : String) => do
    match lookupAssoc shMap v with
    | some s => pure s
    | none => throw s!"MemoryPlan ({ctx}): missing shape for %{v}"

  let rtPlan ← computeRuntimeInputPackPlan prog

  let packedInShape : Shape4D :=
    { n := 1, c := rtPlan.packedSurfDims.c, h := rtPlan.packedSurfDims.h, w := rtPlan.packedSurfDims.w }
  if rtPlan.isPacked then
    if packedInShape.c == 0 || packedInShape.c > 65535 || packedInShape.h == 0 || packedInShape.h > 65535 then
      throw s!"MemoryPlan: packed runtime input surface dims {repr packedInShape} exceed ABI v3 surface limits"

  let physRtCount := if rtPlan.isPacked then rtPlan.dedicatedRtIdxs.length + 1 else numRt
  let physInCount := physRtCount + (if hasConstSurf then 1 else 0)
  if physInCount == 0 || physInCount > 3 then
    throw s!"MemoryPlan: graph must have 1..3 physical input surfaces, got {physInCount} (runtime={numRt}, hasStaticConst={hasConstSurf})"

  -- Pack all static constants (if any) into ONE physical ABI v3 input surface
  let mut stDagInps : Array Vane.Spec.DagAneInput := Array.mkEmpty stInputs.size
  for (vid, nm, _) in stInputs do
    let sh ← getSh vid nm
    if sh.n != 1 then
      throw s!"MemoryPlan: static constant input '{nm}' requires batch N=1 (got N={sh.n})"
    let some (_, words) := prog.staticConsts.find? fun p => p.1 == vid
      | throw s!"MemoryPlan: missing static constant payload for input '{nm}' (%{vid})"
    if words.size != sh.c * (sh.h * sh.w) then
      throw s!"MemoryPlan: static constant '{nm}' word count {words.size} != {sh.c}*{sh.h}*{sh.w}"
    stDagInps := stDagInps.push { id := vid, dims := shape4DToDims sh, staticData? := some words }
  let (stSlots, stTotalBytes) := Vane.Spec.layoutStaticSlots stDagInps.toList
  let constSurfDims := Vane.Spec.packedConstSurfDims stTotalBytes
  let constSurfShape : Shape4D := { n := 1, c := constSurfDims.c, h := constSurfDims.h, w := constSurfDims.w }
  let staticConstBytes : ByteArray :=
    if hasConstSurf then Vane.Spec.encodeStaticConstSurfaceBytes stDagInps.toList else ByteArray.empty

  -- ABI v3 requires exactly 1 HWX output surface (`buf_id = 4`), so 1..3 physical inputs + 1 output = 2..4 HWX surfaces.
  let mut physInDecls : Array (ValueId × String × TensorType) := Array.mkEmpty physInCount
  if !rtPlan.isPacked then
    physInDecls := rtInputs
  else
    for rtIdx in rtPlan.dedicatedRtIdxs do
      physInDecls := physInDecls.push rtInputs[rtIdx]!
    physInDecls := physInDecls.push (0, "in_packed", shape4DToTensorType packedInShape)
  if hasConstSurf then
    physInDecls := physInDecls.push (0, "const", shape4DToTensorType constSurfShape)
  let (inShorts, outShorts) ← deriveSurfaceShortNames physInDecls prog.inputShortNames 1 prog.outputShortNames

  -- Count consumers of every SSA value in `g`
  let mut useCount : Array (ValueId × Nat) := #[]
  let bumpUse := fun (m : Array (ValueId × Nat)) (v : ValueId) =>
    match m.findIdx? fun p => p.1 == v with
    | some idx => m.set! idx (v, m[idx]!.2 + 1)
    | none => m.push (v, 1)
  for nd in g.nodes do
    for iv in nd.inputs do useCount := bumpUse useCount iv
  for ov in g.outputs do useCount := bumpUse useCount ov

  let getUses := fun (v : ValueId) => (lookupAssoc useCount v).getD 0

  -- Build map from ValueId -> producer node index (for alias analysis)
  let mut prodNodeOf : Array (ValueId × Nat) := #[]
  for ni in [:g.nodes.size] do
    for (ov, _) in g.nodes[ni]!.outputs do
      prodNodeOf := prodNodeOf.push (ov, ni)

  -- Detect zero-copy aliasable `concat(axis=1)` joins (e.g., SOK channel split, matmul m>16 join),
  -- zero-copy `concat(axis=3)` direct-write T-mode transpose chunks, zero-copy byte-identical
  -- `reshape`/`matmul_pack` aliases, and generalized zero-copy contiguous C-axis `slice` views!
  let mut skippedNodes : Array Bool := Array.replicate g.nodes.size false
  -- Producer node `ni` redirected to write a subview `(parentOutVid, byteOffset, parentOutPlacement)`
  let mut prodSubviewOf : Array (Option (ValueId × Nat × Option EdgePlacementMode)) := Array.replicate g.nodes.size none
  -- Optional `(ViewCopy, minDramBytes)` override for a producer node redirected into a `wConcat` parent
  let mut prodViewOverride : Array (Option (ViewCopy × Nat)) := Array.replicate g.nodes.size none
  -- Read-subview output ValueId redirected to `(rootVid, byteOffset, viewShape)`
  let mut readSubviewOf : Array (ValueId × ValueId × Nat × Shape4D) := #[]
  let mut sharedParents : Array ValueId := #[]
  -- ValueIds guaranteed to contain `neNorm`-normalized fp16 values
  let mut normedVids : Array ValueId := #[]
  for (vid, words) in prog.staticConsts do
    if Vane.Spec.staticWordsNeNorm (some words) then
      normedVids := normedVids.push vid

  -- Lookup physical input surface placement `(isSurf, rootSurfOff, surfH, surfW)` for a root ValueId
  let rootSurfInfo (rootVid : ValueId) : Except String (Bool × Nat × Nat × Nat) := do
    if !rtPlan.isPacked then
      if rtInputs.any fun e => e.1 == rootVid then
        let rSh ← getSh rootVid "readSubview root"
        return (true, 0, rSh.h, rSh.w)
    else
      for rtIdx in rtPlan.dedicatedRtIdxs do
        if rtInputs[rtIdx]!.1 == rootVid then
          let rSh ← getSh rootVid "readSubview root"
          return (true, 0, rSh.h, rSh.w)
      if let some sl := rtPlan.packedSlots.find? fun s => s.inp.id == rootVid then
        return (true, sl.byteOff, packedInShape.h, packedInShape.w)
    if hasConstSurf then
      if let some (_, slotOff) := stSlots.find? fun p => p.1.id == rootVid then
        return (true, slotOff, constSurfShape.h, constSurfShape.w)
    return (false, 0, 0, 0)

  -- Check whether `outVid` (node `ni`) can safely alias `(rootVid, totalOff)` via `readSubviewOf`
  -- across every downstream consumer (respecting all `Vane.Verify` surface & DMA bounds).
  let readSubviewConsumersOk (ni : Nat) (outVid rootVid : ValueId) (totalOff : Nat) (outSh : Shape4D) :
      Except String Bool := do
    if rtPlan.unpackedInputIds.contains rootVid then
      return false
    if g.outputs.size == 1 && g.outputs[0]! == rootVid then
      return false
    if let some pIdx := lookupAssoc prodNodeOf rootVid then
      let pMeta := prog.getNodeMeta pIdx
      if pMeta.outPlacement == some .l2 || pMeta.resWin.fullH > 0 || pMeta.resWin.fullW > 0 ||
         pMeta.stripOutputIdx?.isSome then
        return false
    let (isSurf, rootSurfOff, surfH, surfW) ← rootSurfInfo rootVid
    let effOff := rootSurfOff + totalOff
    if effOff % dmaLineBytes != 0 then
      return false
    let mut hasAnyConsumer := g.outputs.size >= 2 && g.outputs.contains outVid
    for cj in [ni + 1 : g.nodes.size] do
      let cNd := g.nodes[cj]!
      if cNd.inputs.contains outVid then
        hasAnyConsumer := true
        let cMeta := prog.getNodeMeta cj
        if cNd.inputs[0]? == some outVid && (cMeta.src1Win.fullH > 0 || cMeta.src1Win.fullW > 0) then
          return false
        if cNd.inputs[1]? == some outVid && (cMeta.src2Win.fullH > 0 || cMeta.src2Win.fullW > 0) then
          return false
        match cNd.op with
        | .neConv _ kw _ sw .. =>
          if isSurf then
            let geomOk :=
              if kw == 1 || (kw == 3 && sw == 1) then outSh.h <= surfH && outSh.w <= surfW
              else outSh.h == surfH && outSh.w == surfW
            let bleedOk := outSh.c <= 1 || effOff % outSh.planeStride == 0
            if !geomOk || !bleedOk then return false
        | .pe (.unary _) _ | .pe (.binary _ _) _ | .neAct (.act _) _ _ =>
          if isSurf && outSh.c > 1 && effOff % outSh.planeStride != 0 then
            return false
        | .pe (.pool ..) _ | .pe (.reduce ..) _ | .neAct (.nePool ..) _ _ | .neAct (.channelReduce ..) _ _ =>
          if isSurf && (effOff != 0 || outSh.h != surfH || outSh.w != surfW) then
            return false
        | .neMatmul _ _ _ nCols .. =>
          if cNd.inputs[1]? == some outVid && isSurf && (surfH != 1 || surfW != nCols) then
            return false
        | .dmaView .. => pure ()
    return hasAnyConsumer

  for ni in [:g.nodes.size] do
    let nd := g.nodes[ni]!
    let outVid := nd.outputs[0]!.1
    match nd.op with
    | .dmaView desc lbl =>
      if desc.aliasable && desc.concatAxis? == some 1 then
        -- Zero-copy concat(axis=1) if every input has a single consumer (this concat)
        -- and is produced by an op that supports writing at an explicit `outByteOffset`
        -- (`neConv 1x1`, `neMatmul` for `matmul_join`, `neConv 3x3` when writing to scratch,
        -- or `pe` unary/binary ops).
        let mut canAlias : Bool := nd.inputs.size >= 2
        let mut offsets : Array Nat := Array.mkEmpty nd.inputs.size
        let mut prodIdxs : Array Nat := Array.mkEmpty nd.inputs.size
        let isOutSurf := g.outputs.contains outVid
        let catPlace := (prog.getNodeMeta ni).outPlacement
        let outSh ← getSh outVid nd.name
        let outPlaneSt := outSh.planeStride
        let mut cCursor : Nat := 0
        for si in [:nd.inputs.size] do
          let iv := nd.inputs[si]!
          if getUses iv != 1 then
            canAlias := false
          match lookupAssoc prodNodeOf iv with
          | none => canAlias := false
          | some pIdx =>
            let pNd := g.nodes[pIdx]!
            let pSh ← getSh iv pNd.name
            match pNd.op with
            | .neConv 1 1 1 1 _ _ _ _ _ _ _ _ _ _ 1 1 false =>
              offsets := offsets.push (cCursor * outPlaneSt)
              prodIdxs := prodIdxs.push pIdx
              cCursor := cCursor + pSh.c
            | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              if isOutSurf then canAlias := false
              else
                offsets := offsets.push (cCursor * outPlaneSt)
                prodIdxs := prodIdxs.push pIdx
                cCursor := cCursor + pSh.c
            | .neMatmul _ _ _ n _ _ _ m0 _ =>
              if lbl == "matmul_join" then
                let rowBN := alignUp (2 * n) dmaLineBytes
                offsets := offsets.push (m0 * rowBN)
                prodIdxs := prodIdxs.push pIdx
                cCursor := cCursor + pSh.c
              else
                canAlias := false
            | .pe (.unary _) _ | .pe (.binary _ _) _ =>
              if pSh.n == 1 && outSh.n == 1 then
                offsets := offsets.push (cCursor * outPlaneSt)
                prodIdxs := prodIdxs.push pIdx
                cCursor := cCursor + pSh.c
              else
                canAlias := false
            | _ => canAlias := false
        if canAlias then
          skippedNodes := skippedNodes.set! ni true
          sharedParents := sharedParents.push outVid
          for k in [:prodIdxs.size] do
            prodSubviewOf := prodSubviewOf.set! prodIdxs[k]! (some (outVid, offsets[k]!, catPlace))
      else if desc.concatAxis? == some 3 && (lbl == "concat" || lbl == "const_cat") &&
              nd.inputs.size >= 2 && !desc.transposeCW && desc.batchN == 1 then
        -- Zero-copy `wConcat` (axis=3, 32-aligned `w0`) direct-write aliasing for T-mode `transpose`
        -- chunks, guarded by exact `Vane.Verify` `ane_hx_dma_tile` kernel and actual destination bounds.
        let catMeta := prog.getNodeMeta ni
        let outSh ← getSh outVid nd.name
        let isOutSurf := g.outputs.contains outVid
        let isGuaranteedDirectOutSurf := g.outputs.size == 1 && g.outputs[0]! == outVid
        let mut canAlias : Bool :=
          outSh.n == 1 && catMeta.outPlacement != some .l2 &&
          catMeta.resWin.fullH == 0 && catMeta.resWin.fullW == 0 && catMeta.stripOutputIdx?.isNone
        let mut offsets : Array Nat := Array.mkEmpty nd.inputs.size
        let mut prodIdxs : Array Nat := Array.mkEmpty nd.inputs.size
        let mut copies : Array ViewCopy := Array.mkEmpty nd.inputs.size
        let mut minDrams : Array Nat := Array.mkEmpty nd.inputs.size
        let mut wCursor : Nat := 0
        let mut maxProdIdx : Nat := 0
        for si in [:nd.inputs.size] do
          if !canAlias then break
          let iv := nd.inputs[si]!
          if getUses iv != 1 || wCursor % 32 != 0 then
            canAlias := false
          else
            match lookupAssoc prodNodeOf iv with
            | none => canAlias := false
            | some pIdx =>
              let pMeta := prog.getNodeMeta pIdx
              if skippedNodes[pIdx]! || prodSubviewOf[pIdx]!.isSome || prodIdxs.contains pIdx ||
                 pMeta.outPlacement == some .l2 || pMeta.resWin.fullH > 0 || pMeta.resWin.fullW > 0 ||
                 pMeta.stripOutputIdx?.isSome then
                canAlias := false
              else
                let pNd := g.nodes[pIdx]!
                let pSh ← getSh iv pNd.name
                match pNd.op with
                | .dmaView pDesc "transpose" =>
                  match tryBuildWConcatTransposeCopy pDesc.inShape pSh outSh pDesc with
                  | some (newCp, rawActExt, rawKernExt) =>
                    let subOff := 2 * wCursor
                    let alignedActEnd := alignUp (subOff + rawActExt) dmaLineBytes
                    let alignedKernEnd := alignUp (subOff + rawKernExt) dmaLineBytes
                    let covOk := isGuaranteedDirectOutSurf ||
                      (match classifyStridedWriteCoverage newCp.n newCp.d newCp.w newCp.h newCp.c 0
                          newCp.outNStride newCp.outDStride newCp.outPlaneStride newCp.outRowStride with
                       | .sparse => false
                       | _ => true)
                    let boundsOk :=
                      covOk &&
                      alignedActEnd <= outSh.span &&
                      (if isOutSurf then alignedKernEnd <= outSh.span else alignedKernEnd <= maxSegmentVmSize)
                    if boundsOk then
                      offsets := offsets.push subOff
                      prodIdxs := prodIdxs.push pIdx
                      copies := copies.push newCp
                      minDrams := minDrams.push (max outSh.span alignedKernEnd)
                      wCursor := wCursor + pSh.w
                      maxProdIdx := max maxProdIdx pIdx
                    else
                      canAlias := false
                  | none => canAlias := false
                | _ => canAlias := false
        if canAlias && wCursor == outSh.w then
          let singleOutTailOk :=
            if g.outputs.size == 1 && g.outputs[0]! == outVid then
              ni == g.nodes.size - 1 &&
              (Array.range (ni - (maxProdIdx + 1))).all fun k => skippedNodes[maxProdIdx + 1 + k]!
            else true
          if singleOutTailOk then
            skippedNodes := skippedNodes.set! ni true
            sharedParents := sharedParents.push outVid
            for k in [:prodIdxs.size] do
              let pk := prodIdxs[k]!
              prodSubviewOf := prodSubviewOf.set! pk (some (outVid, offsets[k]!, catMeta.outPlacement))
              prodViewOverride := prodViewOverride.set! pk (some (copies[k]!, minDrams[k]!))
      else if desc.concatAxis?.isNone && (lbl == "reshape" || lbl == "matmul_pack") &&
              nd.inputs.size == 1 && !desc.transposeCW && desc.batchN == 1 && desc.d == 1 &&
              desc.srcBaseOff == 0 && desc.dstBaseOff == 0 then
        -- Zero-copy byte-identical `reshape` / `matmul_pack` aliasing (`inSh.w == outSh.w`, `n == 1`)
        let inVid := nd.inputs[0]!
        let inSh ← getSh inVid nd.name
        let outSh ← getSh outVid nd.name
        let applyNorm := lbl == "matmul_pack"
        let srcNorm := normedVids.contains inVid
        if inSh == desc.inShape && outSh == desc.outShape &&
           inSh.n == 1 && outSh.n == 1 && inSh.w == outSh.w &&
           inSh.c * inSh.h == outSh.c * outSh.h && (!applyNorm || srcNorm) then
          if !g.outputs.contains outVid || g.outputs.size >= 2 then
            let (rootVid, rootOff) := resolveReadAlias readSubviewOf inVid
            if ← readSubviewConsumersOk ni outVid rootVid rootOff outSh then
              skippedNodes := skippedNodes.set! ni true
              readSubviewOf := readSubviewOf.push (outVid, rootVid, rootOff, outSh)
              if (lookupAssoc prodNodeOf rootVid).isSome && !sharedParents.contains rootVid then
                sharedParents := sharedParents.push rootVid
          else if g.outputs.size == 1 && g.outputs[0]! == outVid &&
                  prog.stripCount == 1 && prog.stripHeight == 0 && ni == g.nodes.size - 1 &&
                  getUses inVid == 1 && !g.outputs.contains inVid &&
                  (resolveReadAlias readSubviewOf inVid).1 == inVid &&
                  !(readSubviewOf.any fun e => e.2.1 == inVid) then
            -- Single-output graph-output `reshape`: redirect producer(s) directly to output surface
            let outPlace := (prog.getNodeMeta ni).outPlacement
            match lookupAssoc prodNodeOf inVid with
            | none => pure ()
            | some pIdx =>
              if !skippedNodes[pIdx]! then
                let pMeta := prog.getNodeMeta pIdx
                let pOk :=
                  prodSubviewOf[pIdx]!.isNone && pMeta.outPlacement != some .l2 &&
                  pMeta.resWin.fullH == 0 && pMeta.resWin.fullW == 0 && pMeta.stripOutputIdx?.isNone &&
                  (match g.nodes[pIdx]!.op with
                    | .neMatmul .. => outSh.h == 1
                    | .dmaView d _ => d.minDramBytes <= outSh.span
                    | _ => true) &&
                  (match prodViewOverride[pIdx]! with | some (_, minD) => minD <= outSh.span | none => true) &&
                  (Array.range (ni - (pIdx + 1))).all fun k => skippedNodes[pIdx + 1 + k]!
                if pOk then
                  prodSubviewOf := prodSubviewOf.set! pIdx (some (outVid, 0, outPlace))
                  skippedNodes := skippedNodes.set! ni true
              else
                let mut childProds : Array (Nat × Nat) := #[]
                let mut maxChild : Nat := 0
                let mut allOk := true
                for k in [:pIdx] do
                  if let some (pv, off, _) := prodSubviewOf[k]! then
                    if pv == inVid then
                      let cOk :=
                        (match g.nodes[k]!.op with
                          | .neMatmul .. => outSh.h == 1
                          | .dmaView d _ => d.minDramBytes <= outSh.span
                          | _ => true) &&
                        (match prodViewOverride[k]! with | some (_, minD) => minD <= outSh.span | none => true)
                      if !cOk then allOk := false
                      childProds := childProds.push (k, off)
                      maxChild := max maxChild k
                if allOk && !childProds.isEmpty &&
                   ((Array.range (ni - (maxChild + 1))).all fun k => skippedNodes[maxChild + 1 + k]!) then
                  for (k, off) in childProds do
                    prodSubviewOf := prodSubviewOf.set! k (some (outVid, off, outPlace))
                  skippedNodes := skippedNodes.set! ni true
      else if desc.concatAxis?.isNone && lbl == "slice" &&
              nd.inputs.size == 1 && !desc.transposeCW && desc.batchN == 1 && desc.d == 1 &&
              desc.inShape.n == 1 && desc.outShape.n == 1 && desc.dstBaseOff == 0 then
        -- Generalized zero-copy contiguous C-axis `slice` aliasing from DRAM scratch or input surface
        let inVid := nd.inputs[0]!
        let inSh ← getSh inVid nd.name
        let outSh ← getSh outVid nd.name
        let plane := inSh.planeStride
        let row := inSh.rowStride
        let cp := desc.toViewCopy
        let isContigCSlice :=
          desc.aliasable &&
          inSh == desc.inShape && outSh == desc.outShape &&
          inSh.h == outSh.h && inSh.w == outSh.w &&
          plane > 0 && desc.srcBaseOff % plane == 0 &&
          (desc.srcBaseOff / plane) + outSh.c <= inSh.c &&
          (if outSh.c == 1 then cp.inPlaneStride == 0 || cp.inPlaneStride == plane else cp.inPlaneStride == plane) &&
          (if outSh.h == 1 then cp.inRowStride == 0 || cp.inRowStride == row else cp.inRowStride == row)
        let isContigHSlice :=
          inSh == desc.inShape && outSh == desc.outShape &&
          inSh.c == 1 && outSh.c == 1 && outSh.h < inSh.h && inSh.w == outSh.w &&
          row > 0 && desc.srcBaseOff % row == 0 &&
          (desc.srcBaseOff / row) + outSh.h <= inSh.h &&
          (if outSh.h == 1 then cp.inRowStride == 0 || cp.inRowStride == row else cp.inRowStride == row)
        if (isContigCSlice || isContigHSlice) && (!g.outputs.contains outVid || g.outputs.size >= 2) then
          let (rootVid, rootOff) := resolveReadAlias readSubviewOf inVid
          let totalOff := rootOff + desc.srcBaseOff
          if ← readSubviewConsumersOk ni outVid rootVid totalOff outSh then
            skippedNodes := skippedNodes.set! ni true
            readSubviewOf := readSubviewOf.push (outVid, rootVid, totalOff, outSh)
            if (lookupAssoc prodNodeOf rootVid).isSome && !sharedParents.contains rootVid then
              sharedParents := sharedParents.push rootVid
    | _ => pure ()

    if skippedNodes[ni]! then
      if nd.inputs.all (fun iv => normedVids.contains iv) then
        normedVids := normedVids.push outVid
    else
      normedVids := normedVids.push outVid

  -- Expand remaining `g.nodes` into flat `PrepTask`s (expanding non-aliased `concat` into `m` `dmaView` copy tasks)
  let mut prepTasks : Array PrepTask := #[]
  let mut nextVirtVid := g.nextValueId + 1
  for ni in [:g.nodes.size] do
    if skippedNodes[ni]! then continue
    let nd := g.nodes[ni]!
    let ndMeta := prog.getNodeMeta ni
    let outVid := nd.outputs[0]!.1
    let outSh ← getSh outVid nd.name
    let logicalId := if ndMeta.logicalId.isEmpty then nd.name else ndMeta.logicalId
    let s1Win : SurfaceWindow := {
      rowOffset := ndMeta.src1Win.rowOffset, fullH := ndMeta.src1Win.fullH,
      colOffset := ndMeta.src1Win.colOffset, fullW := ndMeta.src1Win.fullW
    }
    let s2Win : SurfaceWindow := {
      rowOffset := ndMeta.src2Win.rowOffset, fullH := ndMeta.src2Win.fullH,
      colOffset := ndMeta.src2Win.colOffset, fullW := ndMeta.src2Win.fullW
    }
    let rWin : SurfaceWindow := {
      rowOffset := ndMeta.resWin.rowOffset, fullH := ndMeta.resWin.fullH,
      colOffset := ndMeta.resWin.colOffset, fullW := ndMeta.resWin.fullW
    }

    match nd.op with
    | .dmaView desc lbl =>
      match desc.concatAxis? with
      | some ax =>
        -- Non-aliased concat: expand into `nd.inputs.size` `dmaView` copy tasks writing into shared parent
        let (effParentVid, effBaseOff, effOutPlace) := match prodSubviewOf[ni]! with
          | some (pv, off, catPlace) => (pv, off, catPlace)
          | none => (outVid, 0, ndMeta.outPlacement)
        let inShapes := desc.concatInShapes
        let vp ← planConcat inShapes ax
        sharedParents := sharedParents.push effParentVid
        for ci in [:vp.copies.size] do
          let cp := vp.copies[ci]!
          let cpZeroOut : ViewCopy := { cp with outOff := 0 }
          let slVid := nextVirtVid; nextVirtVid := nextVirtVid + 1
          let slSh := inShapes[ci]!
          prepTasks := prepTasks.push {
            name := s!"{nd.name}_c{ci}"
            logicalId := logicalId
            op := .dmaView { desc with inShape := slSh, outShape := slSh, concatAxis? := none, explicitCopy? := some cpZeroOut } lbl
            inputs := #[nd.inputs[ci]!]
            outVid := slVid
            outShape := slSh
            parentVid? := some effParentVid
            subviewByteOff := effBaseOff + cp.outOff
            outPlacement := effOutPlace
            src1Win := s1Win
            resWin := rWin
            stripOutputIdx? := ndMeta.stripOutputIdx?
            explicitViewCopy? := some cpZeroOut
          }
      | none =>
        let (pVid?, subOff, effOutPlace) := match prodSubviewOf[ni]! with
          | some (pv, off, catPlace) => (some pv, off, catPlace)
          | none => (none, 0, ndMeta.outPlacement)
        let (effCopy, effMinDram) := match prodViewOverride[ni]! with
          | some (cpOv, minD) => (cpOv, max desc.minDramBytes minD)
          | none => (desc.toViewCopy, desc.minDramBytes)
        prepTasks := prepTasks.push {
          name := nd.name
          logicalId := logicalId
          op := nd.op
          inputs := nd.inputs
          outVid := outVid
          outShape := outSh
          parentVid? := pVid?
          subviewByteOff := subOff
          minDramBytes := effMinDram
          outPlacement := effOutPlace
          src1Win := s1Win
          src2Win := s2Win
          resWin := rWin
          stripOutputIdx? := ndMeta.stripOutputIdx?
          explicitViewCopy? := some effCopy
        }
    | _ =>
      let (pVid?, subOff, effOutPlace) := match prodSubviewOf[ni]! with
        | some (pv, off, catPlace) => (some pv, off, catPlace)
        | none => (none, 0, ndMeta.outPlacement)
      prepTasks := prepTasks.push {
        name := nd.name
        logicalId := logicalId
        op := nd.op
        inputs := nd.inputs
        outVid := outVid
        outShape := outSh
        parentVid? := pVid?
        subviewByteOff := subOff
        outPlacement := effOutPlace
        src1Win := s1Win
        src2Win := s2Win
        resWin := rWin
        stripOutputIdx? := ndMeta.stripOutputIdx?
      }

  -- Determine full logical output shapes and canonical 64B-strided `OutputSlot` packing
  -- inside the SINGLE ABI v3 HWX output surface (`buf_id = 4`).
  let mut outLogicalShapes : Array Shape4D := Array.replicate g.outputs.size { n := 1, c := 1, h := 1, w := 1 }
  for oi in [:g.outputs.size] do
    let ov := g.outputs[oi]!
    let osh ← getSh ov s!"graph output[{oi}]"
    let mut fullSh := osh
    for ti in [:prepTasks.size] do
      let pt := prepTasks[ti]!
      if pt.stripOutputIdx? == some oi then
        if pt.resWin.fullH > 0 || pt.resWin.fullW > 0 then
          fullSh := {
            pt.outShape with
            h := if pt.resWin.fullH > 0 then pt.resWin.fullH else pt.outShape.h
            w := if pt.resWin.fullW > 0 then pt.resWin.fullW else pt.outShape.w
          }
        else if let .dmaView desc "w_stitch" := pt.op then
          fullSh := desc.outShape
    outLogicalShapes := outLogicalShapes.set! oi fullSh

  let (outSlots, packOffset) := packOutputSlots outLogicalShapes prog.outputNames
  for oi in [:outSlots.size] do
    if outSlots[oi]!.byteSize == 0 then
      throw s!"MemoryPlan: logical output[{oi}] has zero byte size"

  -- Determine the single ABI v3 HWX output surface shape:
  -- - Single output: exact legacy `[1, C, H, W]` shape (zero overhead).
  -- - Multi-output homogeneous `(H, W)` with `sum(C) <= 65535`: `[1, sum(C), H, W]` (zero padding; direct zero-copy for conv1x1 & dmaView).
  -- - Multi-output heterogeneous `(H, W)`: `[1, cPack, hPack, 32]` (`rowStride=64B`, `span >= packOffset`).
  let (hwxOutShape, isHomogeneousPack) ← computeHwxOutShape outSlots packOffset

  -- For multi-output programs (`g.outputs.size >= 2`), route each logical output `oi` either:
  -- 1. Zero-copy directly into `outSlots[oi].byteOffset` of the packed output surface (when homogeneous,
  --    not an input, not duplicated, not read downstream, and every writer is `neConv 1x1` or `dmaView`), OR
  -- 2. For H-stripped outputs (`resWin.fullH > 0`), insert a per-strip `pack_out_{oi}_s{si}` `dmaView` store
  --    immediately after each strip writer so L2 strip buffers die immediately for rolling reuse, OR
  -- 3. For unstripped outputs, append a `pack_out_{oi}` `dmaView` store task (supporting `n >= 1`).
  let mut directMultiOutMap : Array (Option Nat) := Array.replicate prepTasks.size none
  if g.outputs.size >= 2 then
    let origTaskCount := prepTasks.size
    let mut origTasks := prepTasks
    let mut origDirectOut : Array (Option Nat) := Array.replicate origTaskCount none
    let mut insertAfter : Array (Array (PrepTask × Nat)) := Array.replicate origTaskCount #[]
    let mut appendEnd : Array (PrepTask × Nat) := #[]
    for oi in [:g.outputs.size] do
      let ov := g.outputs[oi]!
      let slot := outSlots[oi]!
      let mut writerIdxs : Array Nat := #[]
      for ti in [:origTaskCount] do
        let pt := origTasks[ti]!
        if pt.stripOutputIdx? == some oi || (pt.stripOutputIdx?.isNone && (pt.parentVid?.getD pt.outVid) == ov) then
          writerIdxs := writerIdxs.push ti
      let writerOutVids := writerIdxs.map fun ti => origTasks[ti]!.outVid
      let isInput := g.inputs.any fun e => e.1 == ov
      let isDupOut := (g.outputs.filter (· == ov)).size > 1
      let hasDownstream := (Array.range origTaskCount).any fun ti =>
        origTasks[ti]!.inputs.any fun iv =>
          let (rootIv, _) := resolveReadAlias readSubviewOf iv
          iv == ov || rootIv == ov || writerOutVids.contains iv || writerOutVids.contains rootIv
      let hasOutAlias := (Array.range g.outputs.size).any fun oj =>
        oj != oi && (resolveReadAlias readSubviewOf g.outputs[oj]!).1 == ov
      let isStripped := writerIdxs.any fun ti => origTasks[ti]!.resWin.fullH > 0
      let allWritersDirectCapable := !writerIdxs.isEmpty && writerIdxs.all fun ti =>
        match origTasks[ti]!.op with
        | .neConv 1 1 1 1 _ _ _ _ _ _ _ _ _ _ 1 1 false => true
        | .dmaView .. => true
        | _ => false
      let canWriteDirect := isHomogeneousPack && !isInput && !isDupOut && !hasDownstream && !hasOutAlias && allWritersDirectCapable
      if canWriteDirect then
        for ti in writerIdxs do
          let pt := origTasks[ti]!
          origTasks := origTasks.set! ti { pt with subviewByteOff := slot.byteOffset + pt.subviewByteOff }
          origDirectOut := origDirectOut.set! ti (some oi)
      else if isStripped then
        for si in [:writerIdxs.size] do
          let ti := writerIdxs[si]!
          let pt := origTasks[ti]!
          let rowOff := pt.resWin.rowOffset
          -- Strip producer now writes its strip to L2/DRAM; clear `resWin` & `stripOutputIdx?`
          origTasks := origTasks.set! ti { pt with stripOutputIdx? := none, resWin := {} }
          let stripSh := pt.outShape
          let inPSt := stripSh.h * slot.rowStride
          let inBSt := stripSh.c * inPSt
          let cp : ViewCopy := {
            n := stripSh.n, c := stripSh.c, h := stripSh.h, w := stripSh.w, d := 1
            inOff := 0
            inRowStride := if stripSh.h > 1 then slot.rowStride else 0
            inPlaneStride := if stripSh.c > 1 then inPSt else 0
            inNStride := if stripSh.n > 1 then inBSt else 0
            outOff := 0
            outRowStride := if stripSh.h > 1 then slot.rowStride else 0
            outPlaneStride := if stripSh.c > 1 then slot.planeStride else 0
            outNStride := if stripSh.n > 1 then slot.batchStride else 0
            transposeCW := false
          }
          let desc : DmaViewSpec := {
            inShape := stripSh, outShape := stripSh
            srcStrides := stripSh.dramStrides, dstStrides := slot.shape.dramStrides
            batchN := stripSh.n
            explicitCopy? := some cp
          }
          let pv := nextVirtVid; nextVirtVid := nextVirtVid + 1
          shMap := shMap.push (pv, stripSh)
          let packTask : PrepTask := {
            name := s!"pack_out_{oi}_s{si}"
            logicalId := slot.name
            op := .dmaView desc "pack_out"
            inputs := #[pt.outVid]
            outVid := pv
            outShape := stripSh
            subviewByteOff := slot.byteOffset + rowOff * slot.rowStride
            stripOutputIdx? := some oi
            explicitViewCopy? := some cp
          }
          insertAfter := insertAfter.set! ti (insertAfter[ti]!.push (packTask, oi))
      else
        -- Clear stripOutputIdx? on producer tasks if any, and append `pack_out_{oi}` dmaView store task
        for ti in writerIdxs do
          let pt := origTasks[ti]!
          if pt.stripOutputIdx? == some oi then
            origTasks := origTasks.set! ti { pt with stripOutputIdx? := none }
        let cp : ViewCopy := {
          n := slot.shape.n, c := slot.shape.c, h := slot.shape.h, w := slot.shape.w, d := 1
          inOff := 0
          inRowStride := if slot.shape.h > 1 then slot.rowStride else 0
          inPlaneStride := if slot.shape.c > 1 then slot.planeStride else 0
          inNStride := if slot.shape.n > 1 then slot.batchStride else 0
          outOff := 0
          outRowStride := if slot.shape.h > 1 then slot.rowStride else 0
          outPlaneStride := if slot.shape.c > 1 then slot.planeStride else 0
          outNStride := if slot.shape.n > 1 then slot.batchStride else 0
          transposeCW := false
        }
        let desc : DmaViewSpec := {
          inShape := slot.shape, outShape := slot.shape
          srcStrides := slot.shape.dramStrides, dstStrides := slot.shape.dramStrides
          batchN := slot.shape.n
          explicitCopy? := some cp
        }
        let pv := nextVirtVid; nextVirtVid := nextVirtVid + 1
        shMap := shMap.push (pv, slot.shape)
        appendEnd := appendEnd.push ({
          name := s!"pack_out_{oi}"
          logicalId := slot.name
          op := .dmaView desc "pack_out"
          inputs := #[ov]
          outVid := pv
          outShape := slot.shape
          subviewByteOff := slot.byteOffset
          stripOutputIdx? := some oi
          explicitViewCopy? := some cp
        }, oi)
    -- Rebuild `prepTasks` and `directMultiOutMap` preserving exact interleaved strip order
    let mut rebuiltTasks : Array PrepTask := #[]
    let mut rebuiltOutMap : Array (Option Nat) := #[]
    for ti in [:origTaskCount] do
      rebuiltTasks := rebuiltTasks.push origTasks[ti]!
      rebuiltOutMap := rebuiltOutMap.push origDirectOut[ti]!
      for (ptPack, oiPack) in insertAfter[ti]! do
        rebuiltTasks := rebuiltTasks.push ptPack
        rebuiltOutMap := rebuiltOutMap.push (some oiPack)
    for (ptPack, oiPack) in appendEnd do
      rebuiltTasks := rebuiltTasks.push ptPack
      rebuiltOutMap := rebuiltOutMap.push (some oiPack)
    prepTasks := rebuiltTasks
    directMultiOutMap := rebuiltOutMap

  -- Prepend leading `unpack_in` `dmaView` identity copy tasks for any packed runtime input
  -- consumed by a shape-sensitive op (`neConv`, `pePool`, `nePool`, `neMatmul-B`, `peReduce`,
  -- `neChannelReduce`), rewriting consumer task inputs to read from the unpacked L2/scratch buffer.
  if rtPlan.isPacked && !rtPlan.unpackedInputIds.isEmpty then
    let mut unpackTasks : Array PrepTask := #[]
    let mut rewritePairs : Array (ValueId × ValueId) := #[]
    for sl in rtPlan.packedSlots do
      if sl.needsUnpack then
        let vid := sl.inp.id
        let sh ← getSh vid s!"unpack_in_{sl.rtIdx}"
        let rSt := sh.rowStride
        let pSt := sh.planeStride
        let bSt := sh.batchStride
        let cp : ViewCopy := {
          n := sh.n, c := sh.c, h := sh.h, w := sh.w, d := 1
          inOff := 0
          inRowStride := if sh.h > 1 then rSt else 0
          inPlaneStride := if sh.c > 1 then pSt else 0
          inNStride := if sh.n > 1 then bSt else 0
          outOff := 0
          outRowStride := if sh.h > 1 then rSt else 0
          outPlaneStride := if sh.c > 1 then pSt else 0
          outNStride := if sh.n > 1 then bSt else 0
          transposeCW := false
        }
        let desc : DmaViewSpec := {
          inShape := sh, outShape := sh
          srcStrides := sh.dramStrides, dstStrides := sh.dramStrides
          batchN := sh.n
          explicitCopy? := some cp
        }
        let uVid := nextVirtVid; nextVirtVid := nextVirtVid + 1
        shMap := shMap.push (uVid, sh)
        rewritePairs := rewritePairs.push (vid, uVid)
        unpackTasks := unpackTasks.push {
          name := s!"unpack_in_{sl.rtIdx}"
          logicalId := s!"unpack_in_{sl.rtIdx}"
          op := .dmaView desc "unpack_in"
          inputs := #[vid]
          outVid := uVid
          outShape := sh
          explicitViewCopy? := some cp
        }
    let rewrittenTasks := prepTasks.map fun pt =>
      { pt with
        inputs := pt.inputs.map fun iv =>
          match lookupAssoc rewritePairs iv with
          | some uv => uv
          | none => iv }
    prepTasks := unpackTasks ++ rewrittenTasks
    directMultiOutMap := Array.replicate unpackTasks.size none ++ directMultiOutMap

  pure {
    rtInputs := rtInputs
    stInputs := stInputs
    stSlots := stSlots
    hasConstSurf := hasConstSurf
    shMap := shMap
    rtPlan := rtPlan
    packedInShape := packedInShape
    staticConstBytes := staticConstBytes
    constSurfShape := constSurfShape
    physInCount := physInCount
    inShorts := inShorts
    outShorts := outShorts
    outSlots := outSlots
    hwxOutShape := hwxOutShape
    readSubviewOf := readSubviewOf
    sharedParents := sharedParents
    prepTasks := prepTasks
    directMultiOutMap := directMultiOutMap
  }

end Vane.Backend.MemoryPlan
