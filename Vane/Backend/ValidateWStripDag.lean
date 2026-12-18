module

public import Vane.Backend.Cascade
public import Vane.Backend.ValidateDag

@[expose] public section

/-!
# Translation validator for W/sequence-stripped (`stripAxis == 3`) multi-output DAG programs

Checks that a W-stripped (`stripAxis == 3`, `stripCount > 1`, `stripW = stripHeight > 0`,
`stripW % 32 == 0`, `stripCount == ceilDiv wFull stripW`) HWX binary emitted by `compileAneProgram`
for a `MultiDagAneProgram` (`H = 1, W = wFull`, pointwise `unary`, `[1, C, 1, 1]` / `[1, 1, 1, 1]`
broadcast or full-width `binary`, and `1x1` stride `(1,1)` pad `(0,0)` dense `neConv` / `neConvQuant`,
including bundled static constant inputs) decodes to `stripCount` consecutive strip executions,
each consisting of:
1. `#fullWidthInputs` `w_slice` `.neView` copy tasks reading `inputWStripRegionFromBase baseReg w0`
   into non-`.outputSurf` destinations (pairwise disjoint from `bcastBase` and already-staged inputs
   in this strip), while `w = 1` broadcast runtime/static inputs remain directly bound to their
   read-only input surfaces;
2. `desc.nodes` validated on W-stripped dimensions (`stripDimsW wFull curW`, narrowing `w = wFull`
   to `curW` while keeping `w = 1` broadcast operands unchanged, supporting SOK-split dense `1x1`
   convs and never writing `.outputSurf`);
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

/-- Specialize `TensorDims` for a W-strip of width `curW`: full-width (`w == wFull`) tensors
    narrow to `curW`, while W-broadcast (`w == 1`) tensors stay width `1`. -/
def stripDimsW (wFull curW : Nat) (d : TensorDims) : TensorDims :=
  if d.w == wFull then { d with w := curW } else d

/-- Windowed `.chw` `MemRegion` reading columns `[w0, w0 + curW)` from a validated full-width
    input region `reg` (works uniformly for dedicated runtime surfaces and bundled static
    constant slots). -/
def inputWStripRegionFromBase (reg : Machine.MemRegion) (w0 : Nat) : Machine.MemRegion :=
  { reg with port := { reg.port with base := reg.port.base + 2 * w0 } }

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

/-- Check W-strip eligibility of a single `DagAneInput` (`H = 1`, width `wFull` or broadcast `1`;
    full-width static constants must contain no NaN because `w_slice` runs `neNorm`). -/
def checkWStripInputEligible (wFull : Nat) (inp : DagAneInput) : Except String Unit := do
  guardOk (inp.dims.h == 1 && (inp.dims.w == wFull || inp.dims.w == 1))
    s!"W-strip DAG validator: input {inp.id} spatial dims {inp.dims.h}x{inp.dims.w} must be 1x{wFull} or 1x1"
  if inp.isStatic && inp.dims.w == wFull then
    let ws ← requireSome inp.staticData?
      s!"W-strip DAG validator: full-width static input {inp.id} missing staticData"
    guardOk (ws.all f16NotNaN)
      s!"W-strip DAG validator: full-width static input {inp.id} contains NaN (incompatible with w_slice neNorm)"

/-- Check W-strip eligibility of a single `DagAneNode` (`H = 1`, width `wFull` or broadcast `1`,
    pointwise along W). -/
def checkWStripNodeEligible (wFull : Nat) (nd : DagAneNode) : Except String Unit :=
  match nd with
  | .unary _ _ dims _ =>
    guardOk (dims.h == 1 && (dims.w == wFull || dims.w == 1))
      s!"W-strip DAG validator: unary node spatial dims {dims.h}x{dims.w} must be 1x{wFull} or 1x1"
  | .binary _ _ _ xDims zDims outDims _ _ =>
    guardOk (xDims.h == 1 && (xDims.w == wFull || xDims.w == 1) &&
             zDims.h == 1 && (zDims.w == wFull || zDims.w == 1) &&
             outDims.h == 1 && (outDims.w == wFull || outDims.w == 1))
      s!"W-strip DAG validator: binary node spatial dims must be 1x{wFull} or 1x1"
  | .neConv _ _ inDims outDims kh kw sy sx pt pl isDw _ _ _ hx vy edgePad =>
    guardOk (inDims.h == 1 && outDims.h == 1 &&
             ((inDims.w == wFull && outDims.w == wFull) || (inDims.w == 1 && outDims.w == 1)) &&
             kh == 1 && kw == 1 && sy == 1 && sx == 1 && pt == 0 && pl == 0 && !isDw &&
             hx == 1 && vy == 1 && !edgePad)
      s!"W-strip DAG validator: neConv must be dense 1x1 s=(1,1) pad=(0,0) on 1x{wFull} or 1x1"
  | .neConvQuant _ _ inDims outDims kh kw pt pl _ _ _ =>
    guardOk (inDims.h == 1 && outDims.h == 1 &&
             ((inDims.w == wFull && outDims.w == wFull) || (inDims.w == 1 && outDims.w == 1)) &&
             kh == 1 && kw == 1 && pt == 0 && pl == 0)
      s!"W-strip DAG validator: neConvQuant must be 1x1 pad=(0,0) on 1x{wFull} or 1x1"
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

/-- Specialize a W-strip-eligible `DagAneNode` to strip width `curW` (preserving `w = 1`
    broadcast dimensions). -/
def stripNodeW (wFull curW : Nat) : DagAneNode → DagAneNode
  | .unary inId outId dims op =>
    .unary inId outId (stripDimsW wFull curW dims) op
  | .binary xId zId outId xDims zDims outDims op rev =>
    .binary xId zId outId (stripDimsW wFull curW xDims) (stripDimsW wFull curW zDims)
      (stripDimsW wFull curW outDims) op rev
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    .neConv inId outId (stripDimsW wFull curW inDims) (stripDimsW wFull curW outDims)
      kh kw sy sx pt pl isDw weights bias? act hx vy edgePad
  | .neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    .neConvQuant inId outId (stripDimsW wFull curW inDims) (stripDimsW wFull curW outDims)
      kh kw pt pl qWeights bias? act
  | other => other

/-- Validate the `#fullWidthInputs` `w_slice` `.neView` copy tasks at the start of strip `s`
    (`[w0, w0 + curW)`), extending the initial strip `LiveLocMap` (`bcastBase`) with
    non-`.outputSurf` destinations (`isNormed = true`). -/
def validateWSliceTasks (info : HwxInfo) (out0 : ValidatedSurface) (w0 curW : Nat) :
    LiveLocMap → Nat → List DecodedTask → LiveLocMap →
    Except String (LiveLocMap × Nat × List DecodedTask)
  | [], taskId, tasks, loc => .ok (loc, taskId, tasks)
  | (v, baseReg, fullDims, _) :: restIns, taskId, task :: restTasks, loc => do
    guardOk (baseReg.port.layout == .chw)
      s!"W-strip DAG validator (task {taskId}): w_slice source for value {v} must have CHW layout"
    let stripDims : TensorDims := { fullDims with w := curW }
    let expSrc := inputWStripRegionFromBase baseReg w0
    let (dst, stages) ← validateDagViewCopy info out0 task stripDims expSrc taskId
    guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
      s!"W-strip DAG validator (task {taskId}): w_slice writes to output surface"
    checkDisjointAll dst stripDims taskId loc
    checkStageDisjointAll stages taskId loc
    validateWSliceTasks info out0 w0 curW restIns (taskId + 1) restTasks
      ((v, dst, stripDims, true) :: loc)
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
    (desc : MultiDagAneDesc) (slicedBase bcastBase : LiveLocMap)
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
      validateWSliceTasks info out0 w0 curW slicedBase taskId tasks bcastBase
    let stripNodes := desc.nodes.toList.map (stripNodeW wFull curW)
    let (afterStitchId, remTasks) ← validateDagStepsWithCont hwx info out0 totalTasks lastUse
      (fun tid rem locF => do
        checkNoOutputSurfInLoc tid locF
        validateWStitchTasks info out0 desc.outputs w0 curW 0 desc.outputs.toList tid rem locF)
      0 afterSliceId stripNodes afterSliceTasks locAfterSlice
      (forbidOutputSurf := true)
    validateWStripLoop hwx info out0 desc slicedBase bcastBase lastUse wFull stripW sCount totalTasks
      (s + 1) afterStitchId remTasks
termination_by sCount - s

/-- Validate that `(hwx, info)` implements the W/sequence-stripped (`stripAxis = 3`,
    `stripCount > 1`, `stripW % 32 == 0`) compilation of `aneIn` (`MultiDagAneProgram`),
    including `[1, C, 1, 1]` / `[1, 1, 1, 1]` broadcast inputs and bundled static constants.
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
    let rtInps := desc.inputs.toList.filter (!·.isStatic)
    let stInps := desc.inputs.toList.filter (·.isStatic)
    let availRt := if stInps.isEmpty then 3 else 2
    guardOk (rtInps.length <= availRt)
      "W-strip DAG validator: packed runtime inputs are not supported in W-strip mode"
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
      checkWStripInputEligible wFull inp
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
    let expInSurfs := physicalInputCount desc.inputs
    guardOk (ins.size == expInSurfs)
      s!"W-strip DAG validator: expected {expInSurfs} physical input surface(s), got {ins.size}"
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
    let baseLoc ← initDagLoc false ins.toList desc.inputs.toList desc.nodes.toList
    let slicedBase := baseLoc.filter fun e => e.2.2.1.w == wFull
    let bcastBase := baseLoc.filter fun e => e.2.2.1.w == 1
    let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
    validateWStripLoop hwx info out0 desc slicedBase bcastBase lastUse wFull stripW sCount tasks.size
      0 0 tasks.toList

end Vane.Backend.ValidateWStripDag
