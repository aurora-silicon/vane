module

public import Vane.Backend.Cascade
public import Vane.Backend.ValidateDag

@[expose] public section

/-!
# Translation validator for W/sequence-stripped (`stripAxis == 3`) multi-output DAG programs

Checks that a W-stripped (`stripAxis == 3`, `stripCount > 1`, `stripW = stripHeight > 0`,
`stripW % 32 == 0`, `stripCount == ceilDiv wFull stripW`) HWX binary emitted by `compileAneProgram`
for a `MultiDagAneProgram` (`H = 1, W = wFull`, pointwise `unary`, non-broadcast `binary`, and
`1x1` stride `(1,1)` pad `(0,0)` dense `neConv`) decodes to `stripCount` consecutive strip
executions, each consisting of:
1. `#inputs` `w_slice` `.neView` copy tasks reading `inputWStripSurfRegion surf fullDims w0` into
   non-`.outputSurf` destinations (pairwise disjoint from already-staged inputs in this strip);
2. `desc.nodes` validated on W-stripped dimensions `{ d with w := curW }` (supporting SOK-split
   dense `1x1` convs and never writing `.outputSurf`);
3. `#outputs` `w_stitch` `.neView` copy tasks copying each output `oi` (`srcNorm = true`) to
   `outputWStripSurfRegionAt out0 fullOutDims_oi slotOff w0`.

Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.ValidateWStripDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.Cascade
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag

/-- Windowed `.chw` `MemRegion` reading columns `[w0, w0 + curW)` from an `H = 1` input surface. -/
def inputWStripSurfRegion (s : ValidatedSurface) (fullDims : TensorDims) (w0 : Nat) :
    Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := 2 * w0
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Windowed `.chw` `MemRegion` writing columns `[w0, w0 + curW)` into a packed `H = 1` output
    slot at `byteOff` inside `s`. -/
def outputWStripSurfRegionAt (s : ValidatedSurface) (fullDims : TensorDims)
    (byteOff w0 : Nat) : Machine.MemRegion := {
  target := .outputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := byteOff + 2 * w0
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Check W-strip eligibility of a single `DagAneNode` (`H = 1, W = wFull`, pointwise along W). -/
def checkWStripNodeEligible (wFull : Nat) (nd : DagAneNode) : Except String Unit :=
  match nd with
  | .unary _ _ dims _ =>
    guardOk (dims.h == 1 && dims.w == wFull)
      s!"W-strip DAG validator: unary node spatial dims {dims.h}x{dims.w} != 1x{wFull}"
  | .binary _ _ _ xDims zDims outDims _ _ =>
    guardOk (xDims.h == 1 && xDims.w == wFull &&
             zDims.h == 1 && zDims.w == wFull &&
             outDims.h == 1 && outDims.w == wFull &&
             xDims == outDims && zDims == outDims)
      s!"W-strip DAG validator: binary node must be non-broadcast 1x{wFull}"
  | .neConv _ _ inDims outDims kh kw sy sx pt pl isDw _ _ _ hx vy edgePad =>
    guardOk (inDims.h == 1 && inDims.w == wFull &&
             outDims.h == 1 && outDims.w == wFull &&
             kh == 1 && kw == 1 && sy == 1 && sx == 1 && pt == 0 && pl == 0 && !isDw &&
             hx == 1 && vy == 1 && !edgePad)
      s!"W-strip DAG validator: neConv must be dense 1x1 s=(1,1) pad=(0,0) on 1x{wFull}"
  | .neConvQuant _ _ inDims outDims kh kw pt pl _ _ _ =>
    guardOk (inDims.h == 1 && inDims.w == wFull &&
             outDims.h == 1 && outDims.w == wFull &&
             kh == 1 && kw == 1 && pt == 0 && pl == 0)
      s!"W-strip DAG validator: neConvQuant must be 1x1 pad=(0,0) on 1x{wFull}"
  | .pePool .. => .error "W-strip DAG validator: pePool is not eligible for W-strip"
  | .nePool .. => .error "W-strip DAG validator: nePool is not eligible for W-strip"
  | .cSlice .. => .error "W-strip DAG validator: cSlice is not eligible for W-strip"
  | .cConcat .. => .error "W-strip DAG validator: cConcat is not eligible for W-strip"
  | .peReduce .. => .error "W-strip DAG validator: peReduce is not eligible for W-strip"
  | .neChannelReduce .. => .error "W-strip DAG validator: neChannelReduce is not eligible for W-strip"
  | .reshape .. => .error "W-strip DAG validator: reshape is not eligible for W-strip"
  | .transpose .. => .error "W-strip DAG validator: transpose is not eligible for W-strip"
  | .matmulTr .. => .error "W-strip DAG validator: matmulTr is not eligible for W-strip"
  | .neMatmul .. => .error "W-strip DAG validator: neMatmul is not eligible for W-strip"
  | .matmulJoin .. => .error "W-strip DAG validator: matmulJoin is not eligible for W-strip"
  | .constAnchor .. => .error "W-strip DAG validator: constAnchor is not eligible for W-strip"
  | .slice4D .. => .error "W-strip DAG validator: slice4D is not eligible for W-strip"
  | .hwConcat .. => .error "W-strip DAG validator: hwConcat is not eligible for W-strip"

/-- Specialize a W-strip-eligible `DagAneNode` to strip width `curW`. -/
def stripNodeW (curW : Nat) : DagAneNode → DagAneNode
  | .unary inId outId dims op =>
    .unary inId outId { dims with w := curW } op
  | .binary xId zId outId xDims zDims outDims op rev =>
    .binary xId zId outId { xDims with w := curW } { zDims with w := curW } { outDims with w := curW } op rev
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    .neConv inId outId { inDims with w := curW } { outDims with w := curW } kh kw sy sx pt pl isDw weights bias? act hx vy edgePad
  | .neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    .neConvQuant inId outId { inDims with w := curW } { outDims with w := curW } kh kw pt pl qWeights bias? act
  | other => other

/-- Validate the `#inputs` `w_slice` `.neView` copy tasks at the start of strip `s` (`[w0, w0 + curW)`),
    populating the initial strip `LiveLocMap` with non-`.outputSurf` destinations (`isNormed = true`). -/
def validateWSliceTasks (info : HwxInfo) (out0 : ValidatedSurface) (w0 curW : Nat) :
    List (ValidatedSurface × DagAneInput) → Nat → List DecodedTask → LiveLocMap →
    Except String (LiveLocMap × Nat × List DecodedTask)
  | [], taskId, tasks, loc => .ok (loc, taskId, tasks)
  | (surf, inp) :: restIns, taskId, task :: restTasks, loc => do
    let stripDims : TensorDims := { inp.dims with w := curW }
    let expSrc := inputWStripSurfRegion surf inp.dims w0
    let (dst, stages) ← validateDagViewCopy info out0 task stripDims expSrc taskId
    guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
      s!"W-strip DAG validator (task {taskId}): w_slice writes to output surface"
    checkDisjointAll dst stripDims taskId loc
    checkStageDisjointAll stages taskId loc
    validateWSliceTasks info out0 w0 curW restIns (taskId + 1) restTasks
      ((inp.id, dst, stripDims, true) :: loc)
  | _ :: _, taskId, [], _ =>
    .error s!"W-strip DAG validator (task {taskId}): missing w_slice task"

/-- Validate the `#outputs` `w_stitch` `.neView` copy tasks at the end of strip `s` (`[w0, w0 + curW)`),
    copying each logical output `oi` (`srcNorm = true`) to `outputWStripSurfRegionAt out0 d slotOff w0`. -/
def validateWStitchTasks (info : HwxInfo) (out0 : ValidatedSurface)
    (allOuts : Array DagAneOutput) (w0 curW : Nat) :
    Nat → List DagAneOutput → Nat → List DecodedTask → LiveLocMap →
    Except String (Nat × List DecodedTask)
  | _, [], taskId, tasks, _ => .ok (taskId, tasks)
  | oi, outSpec :: restOuts, taskId, task :: restTasks, loc => do
    let stripDims : TensorDims := { outSpec.dims with w := curW }
    let slotOff := packedOutOffset allOuts oi
    let expDst := outputWStripSurfRegionAt out0 outSpec.dims slotOff w0
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc outSpec.id)
      s!"W-strip DAG validator (task {taskId}): w_stitch output[{oi}] value {outSpec.id} is not live"
    guardOk (decide (srcD = stripDims))
      s!"W-strip DAG validator (task {taskId}): w_stitch output[{oi}] dims mismatch"
    guardOk srcNorm
      s!"W-strip DAG validator (task {taskId}): w_stitch output[{oi}] requires neNorm-normalized source"
    let (dst, stages) ← validateDagViewCopy info out0 task stripDims srcReg taskId
    guardOk (memRegionEquiv stripDims dst expDst)
      s!"W-strip DAG validator (task {taskId}): w_stitch output[{oi}] region mismatch at w0={w0}"
    checkDisjointAll dst stripDims taskId loc
    checkStageDisjointAll stages taskId loc
    let stillNeeded := restOuts.any (·.id == outSpec.id)
    let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
    validateWStitchTasks info out0 allOuts w0 curW (oi + 1) restOuts (taskId + 1) restTasks loc'
  | oi, _ :: _, taskId, [], _ =>
    .error s!"W-strip DAG validator (task {taskId}): missing w_stitch task for output[{oi}]"

/-- Check that no live value in `loc` targets `.outputSurf` (compute nodes inside a W-strip never
    write directly to the output surface; only `w_stitch` does). -/
def checkNoOutputSurfInLoc (taskId : Nat) : LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, reg, _, _) :: rest => do
    guardOk (match reg.target with | .outputSurf _ _ => false | _ => true)
      s!"W-strip DAG validator (task {taskId}): compute value {v} targets output surface directly"
    checkNoOutputSurfInLoc taskId rest

/-- Validate all W-strips `s .. sCount - 1` sequentially over the decoded task list. -/
def validateWStripLoop (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (desc : MultiDagAneDesc) (inPairs : List (ValidatedSurface × DagAneInput))
    (lastUse : ValueId → Nat) (wFull stripW sCount totalTasks : Nat)
    (s taskId : Nat) (tasks : List DecodedTask) : Except String Unit :=
  if s >= sCount then
    guardOk tasks.isEmpty
      s!"W-strip DAG validator (task {taskId}): trailing tasks after final strip"
  else do
    let (w0, w1) := stripOutBand wFull stripW s
    guardOk (w0 < w1 && w1 <= wFull)
      s!"W-strip DAG validator: invalid W-strip band [{w0}, {w1}) for strip {s}"
    let curW := w1 - w0
    let (locAfterSlice, afterSliceId, afterSliceTasks) ←
      validateWSliceTasks info out0 w0 curW inPairs taskId tasks []
    let stripNodes := desc.nodes.toList.map (stripNodeW curW)
    let (afterStitchId, remTasks) ← validateDagStepsWithCont hwx info out0 totalTasks lastUse
      (fun tid rem locF => do
        checkNoOutputSurfInLoc tid locF
        validateWStitchTasks info out0 desc.outputs w0 curW 0 desc.outputs.toList tid rem locF)
      0 afterSliceId stripNodes afterSliceTasks locAfterSlice
      (forbidOutputSurf := true)
    validateWStripLoop hwx info out0 desc inPairs lastUse wFull stripW sCount totalTasks
      (s + 1) afterStitchId remTasks
termination_by sCount - s

/-- Validate that `(hwx, info)` implements the W/sequence-stripped (`stripAxis = 3`,
    `stripCount > 1`, `stripW % 32 == 0`) compilation of `aneIn` (`MultiDagAneProgram`).
    Fails closed when `strict = true`. -/
def validateWStripDagHwx (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false) : Except String Unit :=
  match extractMultiDagAne? aneIn with
  | none =>
    if strict then
      .error "W-strip DAG validator (strict): AneProgram is outside the formally verified fp16 DAG subset"
    else
      .ok ()
  | some desc => do
    guardOk desc.staticInputs.isEmpty
      "W-strip DAG validator: bundled static constant inputs are not supported in W-strip mode"
    guardOk (desc.inputs.size <= 3)
      "W-strip DAG validator: packed runtime inputs (> 3) are not supported in W-strip mode"
    guardOk (aneOut.stripAxis == 3)
      s!"W-strip DAG validator: expected stripAxis=3, got {aneOut.stripAxis}"
    let sCount := aneOut.stripCount
    let stripW := aneOut.stripHeight
    guardOk (sCount > 1)
      s!"W-strip DAG validator: expected stripCount > 1, got {sCount}"
    guardOk (stripW > 0 && stripW % 32 == 0)
      s!"W-strip DAG validator: stripW={stripW} must be a positive multiple of 32"
    guardOk (decide (desc.outputs.toList.map (·.id)).Nodup)
      "W-strip DAG validator: duplicate graph output ValueIds"
    let out0Spec ← requireSome desc.outputs[0]? "W-strip DAG validator: missing output 0"
    let wFull := out0Spec.dims.w
    guardOk (out0Spec.dims.h == 1 && wFull > stripW)
      s!"W-strip DAG validator: requires H=1 and W > stripW ({stripW}), got {out0Spec.dims.h}x{wFull}"
    guardOk (sCount == ceilDiv wFull stripW)
      s!"W-strip DAG validator: stripCount {sCount} != ceilDiv {wFull} {stripW}"
    for inp in desc.inputs do
      guardOk (inp.dims.h == 1 && inp.dims.w == wFull)
        s!"W-strip DAG validator: input {inp.id} spatial dims {inp.dims.h}x{inp.dims.w} != 1x{wFull}"
    for outSpec in desc.outputs do
      guardOk (outSpec.dims.h == 1 && outSpec.dims.w == wFull)
        s!"W-strip DAG validator: output {outSpec.id} spatial dims {outSpec.dims.h}x{outSpec.dims.w} != 1x{wFull}"
    for nd in desc.nodes do
      checkWStripNodeEligible wFull nd
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    guardOk (tasks.size >= 1) "W-strip DAG validator: program has no tasks"
    let ins := info.surfaces.filter (·.direction == .input)
    let outs := info.surfaces.filter (·.direction == .output)
    guardOk (ins.size == desc.inputs.size)
      s!"W-strip DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
    guardOk (outs.size == 1)
      s!"W-strip DAG validator: expected 1 output surface, got {outs.size}"
    guardOk (decide (ins.map (·.sect.addr)).toList.Nodup)
      "W-strip DAG validator: duplicate input surface VM address"
    guardOk (decide (outs.map (·.sect.addr)).toList.Nodup)
      "W-strip DAG validator: duplicate output surface VM address"
    let out0 ← requireSome outs[0]? "W-strip DAG validator: missing output surface 0"
    let totalPacked := packedOutTotalBytes desc.outputs
    if desc.outputs.size == 1 then
      guardOk (out0.span.toNat == totalPacked)
        s!"W-strip DAG validator: output surface span {out0.span.toNat} != expected {totalPacked}"
    else
      guardOk (out0.span.toNat >= totalPacked)
        s!"W-strip DAG validator: packed output surface span {out0.span.toNat} < required {totalPacked}"
    let inPairs := ins.toList.zip desc.inputs.toList
    for (surf, inp) in inPairs do
      guardOk (surf.span.toNat == surfSpan inp.dims)
        s!"W-strip DAG validator: input surface '{surf.shortName}' span {surf.span.toNat} != expected {surfSpan inp.dims}"
    let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
    validateWStripLoop hwx info out0 desc inPairs lastUse wFull stripW sCount tasks.size
      0 0 tasks.toList

end Vane.Backend.ValidateWStripDag
