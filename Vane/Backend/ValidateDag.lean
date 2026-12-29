module

public import Vane.Spec.DagAneDesc
public import Vane.Backend.ValidatePe
public import Vane.Reach
import Vane.Backend.ValidateNeAct

public section

/-!
# Translation validator for multi-task PE + standalone NE activation DAG programs

Checks that an unstripped multi-task (`N ≥ 1`) HWX binary emitted by C2 `compileAneProgram` for a
`MultiDagAneProgram` decodes to the exact sequence of PE and standalone NE activation tasks expected by
`Vane.Spec.Machine.runProgram`, tracking live symbolic memory regions across Input/Output Surfaces,
L2 SRAM (`.hcw`), and BAR 3 DRAM Scratch (`.chw`), pruning dead bindings at their last use to
allow live-interval buffer reuse, and enforcing byte-range disjointness against all surviving live
values on every write.

Shares `Vane.Spec.extractMultiDagAne?` and `Vane.Spec.MultiDagAneDesc` directly from
`Vane/Spec/DagAneDesc.lean` and `expectedPwlLut?` from `Vane/Backend/ValidateNeAct.lean`.
Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.ValidateDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct

/-- Symbolic live region map associating each live `ValueId` with its hardware `MemRegion`,
    3D dimensions, and `isNormed` flag (`true` iff every element in the tensor is already a
    fixed point of `neNorm`). -/
abbrev LiveLocMap := List (ValueId × Machine.MemRegion × TensorDims × Bool)

/-- Look up the live `MemRegion`, dimensions, and `isNormed` flag bound to `v`. -/
@[expose] def lookupLoc (loc : LiveLocMap) (v : ValueId) : Option (Machine.MemRegion × TensorDims × Bool) :=
  match loc with
  | [] => none
  | (k, reg, d, normed) :: rest => if k == v then some (reg, d, normed) else lookupLoc rest v

/-- Two `MemRegion`s address identical element offsets across `d.c × d.h × d.w`:
    matching `target`, `layout`, `base`, matching `rowStride` when `d.h > 1`, and
    matching `chanStride` when `d.c > 1`. -/
def memRegionEquiv (d : TensorDims) (a b : Machine.MemRegion) : Bool :=
  a.target == b.target &&
  a.port.layout == b.port.layout &&
  a.port.base == b.port.base &&
  (d.h == 1 || a.port.rowStride == b.port.rowStride) &&
  (d.c == 1 || a.port.chanStride == b.port.chanStride)

/-- Expected `MemRegion` for an input surface of shape `d`. -/
def inputSurfRegion (s : ValidatedSurface) (d : TensorDims) : Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := { layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d }
}

/-- Expected `.chw` `MemRegion` for a static constant tensor of shape `d` packed at `byteOff`
    inside the bundled static constant input surface `s`. -/
def inputSurfRegionAt (s : ValidatedSurface) (d : TensorDims) (byteOff : Nat) : Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := { layout := .chw, base := byteOff, chanStride := surfPlane d, rowStride := surfRow d }
}

/-- Expected `.chw` `MemRegion` for a logical output of shape `d` packed at `byteOff` inside `s`. -/
def outputSurfRegionAt (s : ValidatedSurface) (d : TensorDims) (byteOff : Nat) : Machine.MemRegion := {
  target := .outputSurf s.sect.addr s.span.toNat
  port := { layout := .chw, base := byteOff, chanStride := surfPlane d, rowStride := surfRow d }
}

/-- Bind runtime inputs 1:1 to their physical input surfaces (`span == surfSpan d`). -/
def initRuntimeDagLoc (inputsNormed : Bool) :
    List ValidatedSurface → List DagAneInput → Except String LiveLocMap
  | [], [] => .ok []
  | s :: ss, inp :: inps => do
    guardOk inp.staticData?.isNone
      s!"DAG validator: unexpected static input {inp.id} in runtime input prefix"
    guardOk (s.span.toNat == surfSpan inp.dims)
      s!"DAG validator: input surface '{s.shortName}' span {s.span.toNat} != expected {surfSpan inp.dims}"
    let rest ← initRuntimeDagLoc inputsNormed ss inps
    pure ((inp.id, inputSurfRegion s inp.dims, inp.dims, inputsNormed) :: rest)
  | _, _ => .error "DAG validator: input surface count mismatch"

/-- Bind static constant inputs to their validated byte-offset slots inside the single bundled
    constant input surface `constSurf`. -/
def initStaticDagLoc (constSurf : ValidatedSurface) (slots : List (DagAneInput × Nat)) :
    List DagAneInput → Except String LiveLocMap
  | [] => .ok []
  | inp :: inps => do
    guardOk inp.staticData?.isSome
      s!"DAG validator: unexpected runtime input {inp.id} in static input suffix"
    let (_, off) ← requireSome (slots.find? fun p => p.1.id == inp.id)
      s!"DAG validator: missing packed static constant slot for value {inp.id}"
    guardOk (off % 64 == 0 && off % staticSlotAlign inp.dims == 0 &&
             off + surfSpan inp.dims <= constSurf.span.toNat)
      s!"DAG validator: static constant slot for value {inp.id} at off={off} invalid or out of bounds ({constSurf.span.toNat})"
    let rest ← initStaticDagLoc constSurf slots inps
    pure ((inp.id, inputSurfRegionAt constSurf inp.dims off, inp.dims, staticWordsNeNorm inp.staticData?) :: rest)

/-- Build initial `LiveLocMap` bindings for dedicated physical runtime input surfaces indexed by
    `dedicatedRtIdxs`. -/
def initDedicatedRuntimeDagLoc (inputsNormed : Bool) (rtArr : Array DagAneInput) :
    List ValidatedSurface → List Nat → Except String LiveLocMap
  | [], [] => pure []
  | surf :: surfs, rtIdx :: idxs => do
    let inp ← requireSome (rtArr[rtIdx]?)
      s!"DAG validator: dedicated runtime input index {rtIdx} out of bounds"
    guardOk (surf.span.toNat == surfSpan inp.dims)
      s!"DAG validator: input surface '{surf.shortName}' span {surf.span.toNat} != expected {surfSpan inp.dims}"
    let rest ← initDedicatedRuntimeDagLoc inputsNormed rtArr surfs idxs
    pure ((inp.id, inputSurfRegion surf inp.dims, inp.dims, inputsNormed) :: rest)
  | _, _ =>
    .error "DAG validator: dedicated runtime input surface count mismatch"

/-- Build initial `LiveLocMap` bindings for packed runtime inputs inside the single shared packed
    runtime HWX input surface, enforcing 64B alignment, `staticSlotAlign` plane-bleed alignment,
    and surface bounds. -/
def initPackedRuntimeDagLoc (inputsNormed : Bool) (packedSurf : ValidatedSurface) :
    List PackedRuntimeSlot → Except String LiveLocMap
  | [] => pure []
  | sl :: rest => do
    let inp := sl.inp
    let align := staticSlotAlign inp.dims
    let span := surfSpan inp.dims
    guardOk (sl.byteOff % 64 == 0 && sl.byteOff % align == 0 &&
             sl.byteOff + span <= packedSurf.span.toNat)
      s!"DAG validator: packed runtime input slot for value {inp.id} at off={sl.byteOff} invalid or out of bounds ({packedSurf.span.toNat})"
    let restLoc ← initPackedRuntimeDagLoc inputsNormed packedSurf rest
    pure ((inp.id, inputSurfRegionAt packedSurf inp.dims sl.byteOff, inp.dims, inputsNormed) :: restLoc)

/-- Build the initial `LiveLocMap` from validated HWX input surfaces and `desc.inputs`, verifying
    exact surface spans for dedicated runtime inputs, exact packed byte-offset slots inside the
    packed runtime surface when `plan.isPacked`, and exact packed slots inside the bundled static
    constant surface when static inputs are present. -/
def initDagLoc (inputsNormed : Bool := false)
    (ins : List ValidatedSurface) (inps : List DagAneInput)
    (nodes : List DagAneNode := []) : Except String LiveLocMap := do
  guardOk (runtimeBeforeStatic inps)
    "DAG validator: runtime inputs must precede static constant inputs"
  let rtInps := inps.filter (!·.isStatic)
  let stInps := inps.filter (·.isStatic)
  let plan := packRuntimeInputPlan inps nodes
  if !plan.isPacked then
    if stInps.isEmpty then
      initRuntimeDagLoc inputsNormed ins rtInps
    else
      guardOk (ins.length == rtInps.length + 1)
        s!"DAG validator: expected {rtInps.length + 1} input surfaces (incl. static const), got {ins.length}"
      let rtSurfs := ins.take rtInps.length
      let constSurf ← requireSome (ins[rtInps.length]?)
        "DAG validator: missing static constant input surface"
      let (slots, totalBytes) := layoutStaticSlots stInps
      let constDims := packedConstSurfDims totalBytes
      guardOk (constSurf.span.toNat == surfSpan constDims)
        s!"DAG validator: static constant surface '{constSurf.shortName}' span {constSurf.span.toNat} != expected {surfSpan constDims}"
      let rtLoc ← initRuntimeDagLoc inputsNormed rtSurfs rtInps
      let stLoc ← initStaticDagLoc constSurf slots stInps
      pure (rtLoc ++ stLoc)
  else
    let numDed := plan.dedicatedRtIdxs.length
    let expIns := numDed + 1 + (if stInps.isEmpty then 0 else 1)
    guardOk (ins.length == expIns)
      s!"DAG validator: expected {expIns} packed input surfaces, got {ins.length}"
    let dedSurfs := ins.take numDed
    let packedSurf ← requireSome (ins[numDed]?)
      "DAG validator: missing packed runtime input surface"
    guardOk (packedSurf.span.toNat == surfSpan plan.packedSurfDims)
      s!"DAG validator: packed runtime input surface '{packedSurf.shortName}' span {packedSurf.span.toNat} != expected {surfSpan plan.packedSurfDims}"
    let dedLoc ← initDedicatedRuntimeDagLoc inputsNormed rtInps.toArray dedSurfs plan.dedicatedRtIdxs
    let packLoc ← initPackedRuntimeDagLoc inputsNormed packedSurf plan.packedSlots
    if stInps.isEmpty then
      pure (dedLoc ++ packLoc)
    else
      let constSurf ← requireSome (ins[numDed + 1]?)
        "DAG validator: missing static constant input surface"
      let (slots, totalBytes) := layoutStaticSlots stInps
      let constDims := packedConstSurfDims totalBytes
      guardOk (constSurf.span.toNat == surfSpan constDims)
        s!"DAG validator: static constant surface '{constSurf.shortName}' span {constSurf.span.toNat} != expected {surfSpan constDims}"
      let stLoc ← initStaticDagLoc constSurf slots stInps
      pure (dedLoc ++ packLoc ++ stLoc)

/-- `true` iff two `MemTarget`s refer to the same underlying hardware memory buffer. -/
def targetsAlias : Machine.MemTarget → Machine.MemTarget → Bool
  | .l2, .l2 => true
  | .scratch _, .scratch _ => true
  | .outputSurf a1 _, .outputSurf a2 _ => a1 == a2
  | .inputSurf a1 _, .inputSurf a2 _ => a1 == a2
  | _, _ => false

/-- `true` iff writing `(resReg, resDims)` cannot overwrite any byte of `(liveReg, liveDims)`. -/
def regionDisjointFromWrite (resReg : Machine.MemRegion) (resDims : TensorDims)
    (liveReg : Machine.MemRegion) (liveDims : TensorDims) : Bool :=
  if !targetsAlias resReg.target liveReg.target then true
  else
    let resLo := resReg.port.base
    let resHi := resLo + resReg.port.extent resDims.c resDims.h resDims.w
    let liveLo := liveReg.port.base
    let liveHi := liveLo + liveReg.port.extent liveDims.c liveDims.h liveDims.w
    resHi <= liveLo || liveHi <= resLo

/-- Check that a write to `(resReg, resDims)` is disjoint from every live binding in `loc`. -/
def checkDisjointAll (resReg : Machine.MemRegion) (resDims : TensorDims) (taskId : Nat) :
    LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, liveReg, liveDims, _) :: rest => do
    guardOk (regionDisjointFromWrite resReg resDims liveReg liveDims)
      s!"DAG validator (task {taskId}): result region overlaps live value {v}"
    checkDisjointAll resReg resDims taskId rest

/-- `true` iff a strided `.chw` write to `(resReg, resDims)` (writing 64B-aligned row segments of
    width `alignUp (2 * resDims.w) 64` along multiples of `R = resReg.port.rowStride`) cannot
    overwrite any element byte of `(liveReg, liveDims)`. Either `regionDisjointFromWrite` holds,
    or both regions share `.chw` row stride `R > 0` with `chanStride % R == 0` and non-overlapping
    cyclic column slices mod `R`. -/
def regionDisjointFromStridedWrite (resReg : Machine.MemRegion) (resDims : TensorDims)
    (liveReg : Machine.MemRegion) (liveDims : TensorDims) : Bool :=
  if regionDisjointFromWrite resReg resDims liveReg liveDims then true
  else
    let R := resReg.port.rowStride
    let resW64 := alignUp (2 * resDims.w) 64
    let liveW := 2 * liveDims.w
    resReg.port.layout == .chw && liveReg.port.layout == .chw &&
    R > 0 &&
    (liveDims.h == 1 || liveReg.port.rowStride == R) &&
    (resDims.c == 1 || resReg.port.chanStride % R == 0) &&
    (liveDims.c == 1 || liveReg.port.chanStride % R == 0) &&
    if liveReg.port.base <= resReg.port.base then
      let delta := (resReg.port.base - liveReg.port.base) % R
      liveW <= delta && delta + resW64 <= R
    else
      let delta := (liveReg.port.base - resReg.port.base) % R
      resW64 <= delta && delta + liveW <= R

/-- Check that a strided `.chw` write to `(resReg, resDims)` is disjoint from every live binding in `loc`. -/
def checkStridedDisjointAll (resReg : Machine.MemRegion) (resDims : TensorDims) (taskId : Nat) :
    LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, liveReg, liveDims, _) :: rest => do
    guardOk (regionDisjointFromStridedWrite resReg resDims liveReg liveDims)
      s!"DAG validator (task {taskId}): strided result region overlaps live value {v}"
    checkStridedDisjointAll resReg resDims taskId rest

/-- Check that every DMA L2 staging range in `stages` is disjoint from `liveRange`. -/
def checkStagesDisjointRange (liveRange : Machine.L2Range) (v : ValueId) (taskId : Nat) :
    List Machine.L2Range → Except String Unit
  | [] => .ok ()
  | stg :: rest => do
    guardOk (stg.disjoint liveRange)
      s!"DAG validator (task {taskId}): DMA L2 staging [{stg.lo}, {stg.hi}) overlaps live value {v}"
    checkStagesDisjointRange liveRange v taskId rest

/-- Check that every DMA L2 staging range in `stages` is disjoint from every live L2 binding. -/
def checkStageDisjointAll (stages : List Machine.L2Range) (taskId : Nat) :
    LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, liveReg, liveDims, _) :: rest => do
    match liveReg.target with
    | .l2 =>
      let liveRange : Machine.L2Range := {
        lo := liveReg.port.base
        hi := liveReg.port.base + liveReg.port.extent liveDims.c liveDims.h liveDims.w
      }
      checkStagesDisjointRange liveRange v taskId stages
    | _ => pure ()
    checkStageDisjointAll stages taskId rest

/-- Validate a one-source task's register allowlist, dimensions, tile height, disabled `src2Cfg`,
    source region matching `expSrc`, decoded result region, same-task source/result disjointness,
    and DMA L2 staging ranges + intra-task L2 disjointness. -/
def validateDagOneSrc (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (known : List Nat) (isNeAct : Bool) (dims : TensorDims) (expSrc : Machine.MemRegion)
    (taskId : Nat) : Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !known.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed one-source register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == dims.c && h == dims.h && w == dims.w)
    s!"DAG validator (task {taskId}): decoded dims {c}x{h}x{w} != expected {dims.c}x{dims.h}x{dims.w}"
  let th ← Machine.decodeTh ws h
  checkDisabledSrc2 ws
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c h w "source port"
  guardOk (memRegionEquiv dims src expSrc)
    s!"DAG validator (task {taskId}): source port region mismatch"
  let dst ← Machine.decodeResMemPort info ws c h w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src c h w dst c h w "one-source task"
  let srcStage? ← Machine.decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← Machine.decodeResStage ws isNeAct dst c w th "result port"
  Machine.checkIntraTaskL2 (Machine.oneSrcL2Accesses src dst c h w srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a two-source PE binary task's registers, opcode, dims, tile height, broadcast dims,
    both source regions, decoded result region, same-task source/result disjointness, and DMA L2
    staging ranges + intra-task L2 disjointness. -/
def validateDagTwoSrc (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (binOp : PeBinOp) (rev : Bool) (xDims zDims outDims : TensorDims)
    (xReg zReg : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
    s!"DAG validator (task {taskId}): two-source PE task missing peOp register"
  guardOk (wOp.value == binOp.regValue)
    s!"DAG validator (task {taskId}): two-source peOp {toHex wOp.value.toNat} != expected {toHex binOp.regValue.toNat}"
  requireNone (ws.find? (fun w => !Machine.binaryRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed two-source PE register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == outDims.c && h == outDims.h && w == outDims.w)
    s!"DAG validator (task {taskId}): decoded dims {c}x{h}x{w} != expected {outDims.c}x{outDims.h}x{outDims.w}"
  let th ← Machine.decodeTh ws h
  let bcast ← Machine.reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← Machine.srcDims bcast "src1" c h w
  let (c2, h2, w2) ← Machine.srcDims bcast "src2" c h w
  let hw1 := if rev then zDims else xDims
  let hw2 := if rev then xDims else zDims
  let expReg1 := if rev then zReg else xReg
  let expReg2 := if rev then xReg else zReg
  guardOk (c1 == hw1.c && h1 == hw1.h && w1 == hw1.w)
    s!"DAG validator (task {taskId}): src1 broadcast dims {c1}x{h1}x{w1} != expected {hw1.c}x{hw1.h}x{hw1.w}"
  guardOk (c2 == hw2.c && h2 == hw2.h && w2 == hw2.w)
    s!"DAG validator (task {taskId}): src2 broadcast dims {c2}x{h2}x{w2} != expected {hw2.c}x{hw2.h}x{hw2.w}"
  let src1 ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c1 h1 w1 "source 1 port"
  let src2 ← Machine.decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
    regSrc2Base regSrc2ChanStride regSrc2RowStride
    regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
    c2 h2 w2 "source 2 port"
  guardOk (memRegionEquiv hw1 src1 expReg1)
    s!"DAG validator (task {taskId}): source 1 port region mismatch"
  guardOk (memRegionEquiv hw2 src2 expReg2)
    s!"DAG validator (task {taskId}): source 2 port region mismatch"
  let dst ← Machine.decodeResMemPort info ws c h w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src1 c1 h1 w1 dst c h w "two-source task (src1)"
  Machine.checkSrcDstDisjoint src2 c2 h2 w2 dst c h w "two-source task (src2)"
  let src1Stage? ← Machine.decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port"
  let src2Stage? ← Machine.decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port"
  let dstStage? ← Machine.decodeResStage ws false dst c w th "result port"
  Machine.checkIntraTaskL2
    (Machine.twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?)
  pure (dst, src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList)

/-- Normalize signed zero (`-0.0 = 0x8000`) to `+0.0 = 0x0000` for NE MAC weight comparison
    (matching hardware zero-skipping sparse encoding and `macProd` zero short-circuit). -/
def zeroNormF16 (w : UInt16) : UInt16 :=
  if (w &&& 0x7fff) == 0 then 0x0000 else w

/-- `true` iff two weight arrays have identical length and agree up to signed-zero normalization. -/
def weightsMatch (a b : Array UInt16) : Bool :=
  a.size == b.size &&
  (List.range a.size).all fun i => zeroNormF16 (a.getD i 0x0000) == zeroNormF16 (b.getD i 0x0000)

/-- Validate the `dwGroups` register presence and depthwise constraints for an NE conv task. -/
def checkDagNeConvDw (ws : Array DecodedWrite) (taskId cin cout kh kw sy sx ocg : Nat)
    (isDw : Bool) : Except String Unit := do
  let dwW? := ws.find? (·.byteAddr == regDwGroups)
  if isDw then
    let wDw ← requireSome dwW?
      s!"DAG validator (task {taskId}): depthwise NE conv missing dwGroups register"
    let pgi ← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn"
    guardOk (pgi == 1 && cin == cout && cin > 1 && ocg == 0 && !(kh == 1 && kw == 1 && sx == 1 && sy == 1))
      s!"DAG validator (task {taskId}): invalid depthwise NE conv dwGroups/ocg configuration"
  else
    requireNone dwW? fun _ =>
      s!"DAG validator (task {taskId}): dense NE conv must not write dwGroups register"

/-- Validate the fused post-MAC activation (`none`, `relu`, or general 128-byte LUT) of a decoded
    NE conv kernel, including its pre-LUT `neScale`. -/
def checkDagNeConvAct (taskId : Nat) (kern : Machine.DecodedNeConvKernel) (act : ConvActDesc) :
    Except String Unit := do
  match act with
  | .none =>
    guardOk (kern.relu == false && kern.lut? == none && kern.neScale == 0x3c00)
      s!"DAG validator (task {taskId}): expected NE conv post-op none"
  | .relu =>
    guardOk (kern.relu == true && kern.lut? == none && kern.neScale == 0x3c00)
      s!"DAG validator (task {taskId}): expected NE conv post-op relu"
  | .lut actOp =>
    let (expTbl, expPreScale, _) ← requireSome (expectedLutConfig? actOp)
      s!"DAG validator (task {taskId}): unsupported NE conv fused LUT op {repr actOp}"
    guardOk (kern.relu == false && kern.lut? == some expTbl && kern.neScale == expPreScale)
      s!"DAG validator (task {taskId}): decoded NE conv fused LUT or neScale mismatch"

/-- Validate a native fp16 NE convolution task's register allowlist, dims, convCfg, tile height,
    disabled `src2Cfg`, `neCommon`/`neTile`/`dwGroups`, decoded `__KERN_0` kernel (weights, bias,
    fused ReLU or PWL LUT), source & result regions, same-task source/result disjointness, and
    DMA L2 staging ranges + intra-task L2 disjointness. -/
def validateDagNeConv (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (ws : Array DecodedWrite)
    (inDims outDims : TensorDims) (kh kw sy sx pt pl : Nat) (isDw : Bool)
    (weights : Array UInt16) (bias? : Option (Array UInt16)) (act : ConvActDesc)
    (expSrc : Machine.MemRegion)
    (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neConvRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE conv register set"
  guardOk ((hx == 1 || hx == 2) && (vy == 1 || vy == 2) &&
           outDims.h % vy == 0 && outDims.w % hx == 0)
    s!"DAG validator (task {taskId}): invalid phase-conv factors (hx={hx}, vy={vy}) for outDims={repr outDims}"
  let expHq := outDims.h / vy
  let expWq := outDims.w / hx
  let (cin, hin, win, cout, hout, wout) ← Machine.decodeNeConvDims ws
  let expHin := Machine.convHinReg inDims.h kh sy pt expHq edgePad
  let expWin := Machine.convWinReg inDims.w kw sx pl expWq edgePad
  guardOk (cin == inDims.c && hin == expHin && win == expWin &&
      cout == outDims.c && hout == expHq && wout == expWq)
    s!"DAG validator (task {taskId}): NE conv dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout}) != expected ({inDims.c}x{expHin}x{expWin} -> {outDims.c}x{expHq}x{expWq})"
  let (dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy) ← Machine.decodeNeConvCfg ws hin win hout wout
  guardOk (dkh == kh && dkw == kw && dsy == sy && dsx == sx && dpt == pt && dpl == pl && dhx == hx && dvy == vy)
    s!"DAG validator (task {taskId}): NE convCfg ({dkh}x{dkw}, s={dsy}x{dsx}, p={dpt},{dpl}, hv={dhx}x{dvy}) != expected ({kh}x{kw}, s={sy}x{sx}, p={pt},{pl}, hv={hx}x{vy})"
  let th ← Machine.decodeTh ws hout
  checkDisabledSrc2 ws
  let neComWord ← Machine.reg ws regNeCommon "neCommon"
  let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
  let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
  guardOk (kind == 0 && wide3x3 == 0)
    s!"DAG validator (task {taskId}): NE conv expected neCommon kind=0, wide3x3=0"
  let f := (← decodeFieldChecked neCommonLayout neComWord "F").toNat
  let neTileWord ← Machine.reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTileWord "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTileWord "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTileWord "WU").toNat
  checkDagNeConvDw ws taskId cin cout kh kw sy sx ocg isDw
  let kern ← Machine.decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
    cin cout kh kw sy sx isDw f ocg fat wu hx vy
  guardOk kern.quant?.isNone
    s!"DAG validator (task {taskId}): expected fp16 NE conv kernel, got quantized/palettized kernel"
  guardOk (kern.edgePad == edgePad)
    s!"DAG validator (task {taskId}): NE conv edgePad mismatch ({kern.edgePad} != {edgePad})"
  guardOk (weightsMatch kern.weights weights)
    s!"DAG validator (task {taskId}): decoded NE conv weights mismatch"
  let totalLanes := cout * (hx * vy)
  let effBias? ← requireSome (effectiveConvBias? totalLanes bias? act)
    s!"DAG validator (task {taskId}): NE conv effective bias shift overflow"
  let expBias : Array UInt16 := match effBias? with
    | some b => b
    | none => Array.replicate totalLanes 0x0000
  guardOk (kern.bias == expBias)
    s!"DAG validator (task {taskId}): decoded NE conv bias mismatch"
  checkDagNeConvAct taskId kern act
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  guardOk (memRegionEquiv { c := cin, h := hin, w := win } src expSrc)
    s!"DAG validator (task {taskId}): NE conv source port region mismatch"
  guardOk (match src.target with | .l2 => hin == inDims.h && win == inDims.w | _ => true)
    s!"DAG validator (task {taskId}): L2-resident NE conv source cannot be cropped"
  let dst ← Machine.decodeResMemPort info ws cout outDims.h outDims.w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE conv result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin hin win dst cout outDims.h outDims.w "NE conv task"
  let srcStage? ← Machine.decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
  let effOcg := if isDw then 0 else ocg
  let dstStage? ← Machine.decodeNeConvResStage ws dst f effOcg fat th "result port" hx vy
  Machine.checkIntraTaskL2 (Machine.neConvL2Accesses src cin hin win dst cout outDims.h outDims.w srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Expected expanded fp16 weight array for a palette-encoded quantized NE conv. -/
def expectedPalWeights (cout cin taps : Nat) (pal : Array UInt16) (codes : Array UInt8) :
    Array UInt16 :=
  Array.ofFn (n := cout * cin * taps) fun i =>
    pal.getD (codes.getD i.val 0).toNat 0x0000

/-- Check that a decoded quantized/palettized NE conv kernel matches `qWeights` and `bias?`. -/
def checkNeConvQuantKernel (cout cin taps : Nat) (qWeights : QuantConvWeights)
    (bias? : Option (Array UInt16)) (kern : Machine.DecodedNeConvKernel) (taskId : Nat) :
    Except String Unit :=
  match qWeights, kern.quant? with
  | .pal wWidth pal codes, some (.pal dkWidth dkPal dkCodes) => do
    guardOk (dkWidth == wWidth && dkPal == pal && dkCodes == codes)
      s!"DAG validator (task {taskId}): decoded NE palette kernel mismatch"
    guardOk (kern.weights == expectedPalWeights cout cin taps pal codes)
      s!"DAG validator (task {taskId}): decoded NE palette expanded weights mismatch"
    let expBias : Array UInt16 := match bias? with
      | some b => b
      | none => Array.replicate cout 0x0000
    guardOk (kern.bias == expBias)
      s!"DAG validator (task {taskId}): decoded NE palette bias mismatch"
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?,
    some (.int dkKind dkHasZP dkBiasInKernel dkCodes dkScales dkPexp dkZps dkBiasShift) => do
    guardOk (dkKind == wKind && dkHasZP == zeroPoints?.isSome &&
             dkBiasInKernel == bias?.isSome && decide (dkCodes = codes) && dkPexp == scalePexp)
      s!"DAG validator (task {taskId}): decoded NE quant integer metadata/codes mismatch"
    let expScales : Array UInt16 :=
      if storedScales.size == 1 then Array.replicate cout (storedScales.getD 0 0x3c00)
      else storedScales
    guardOk (dkScales == expScales)
      s!"DAG validator (task {taskId}): decoded NE quant scales mismatch"
    let expZps : Array UInt8 := match zeroPoints? with
      | some zps => zps
      | none => Array.replicate cout 0
    guardOk (dkZps == expZps)
      s!"DAG validator (task {taskId}): decoded NE quant zero-points mismatch"
    match bias? with
    | none =>
      guardOk (dkBiasShift == 0)
        s!"DAG validator (task {taskId}): unbiased NE quant conv must have biasShift=0"
    | some b => do
      let (expBShift, expFolded) ← Vane.Quant.foldQuantBiasesExact storedScales scalePexp b forcedBiasShift?
      guardOk (dkBiasShift == expBShift && kern.bias == expFolded)
        s!"DAG validator (task {taskId}): decoded NE quant folded bias/shift mismatch"
  | _, _ =>
    .error s!"DAG validator (task {taskId}): NE quant conv kernel kind mismatch"

/-- Validate a quantized/palettized dense stride-1 NE convolution task (`.neConvQuant`). -/
def validateDagNeConvQuant (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (ws : Array DecodedWrite)
    (inDims outDims : TensorDims) (kh kw pt pl : Nat)
    (qWeights : QuantConvWeights) (bias? : Option (Array UInt16)) (act : ConvActDesc)
    (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neConvRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE conv register set"
  let (cin, hin, win, cout, hout, wout) ← Machine.decodeNeConvDims ws
  guardOk (cin == inDims.c && hin == inDims.h && win == inDims.w &&
      cout == outDims.c && hout == outDims.h && wout == outDims.w)
    s!"DAG validator (task {taskId}): NE quant conv dims mismatch"
  let (dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy) ← Machine.decodeNeConvCfg ws hin win hout wout
  guardOk (dkh == kh && dkw == kw && dsy == 1 && dsx == 1 && dpt == pt && dpl == pl && dhx == 1 && dvy == 1)
    s!"DAG validator (task {taskId}): NE quant convCfg mismatch"
  let th ← Machine.decodeTh ws hout
  checkDisabledSrc2 ws
  let neComWord ← Machine.reg ws regNeCommon "neCommon"
  let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
  let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
  guardOk (kind == 0 && wide3x3 == 0)
    s!"DAG validator (task {taskId}): NE quant conv expected neCommon kind=0, wide3x3=0"
  let f := (← decodeFieldChecked neCommonLayout neComWord "F").toNat
  let neTileWord ← Machine.reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTileWord "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTileWord "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTileWord "WU").toNat
  checkDagNeConvDw ws taskId cin cout kh kw 1 1 ocg false
  let kern ← Machine.decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
    cin cout kh kw 1 1 false f ocg fat wu
  guardOk (act.quantSupported qWeights.isPalette)
    s!"DAG validator (task {taskId}): NE quant conv fused LUT unsupported for weight format"
  checkDagNeConvAct taskId kern act
  checkNeConvQuantKernel cout cin (kh * kw) qWeights bias? kern taskId
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  guardOk (memRegionEquiv { c := cin, h := hin, w := win } src expSrc)
    s!"DAG validator (task {taskId}): NE quant conv source port region mismatch"
  let dst ← Machine.decodeResMemPort info ws cout hout wout "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE quant conv result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
  let srcStage? ← Machine.decodeNeConvSrcStage ws src kh kw hin 1 1 pt hout th "source port"
  let dstStage? ← Machine.decodeNeConvResStage ws dst f ocg fat th "result port"
  Machine.checkIntraTaskL2 (Machine.neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a PE 2D window pooling task (`.pePool`). -/
def validateDagPePool (info : HwxInfo) (out0 : ValidatedSurface) (taskId : Nat)
    (ws : Array DecodedWrite) (inDims outDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (kind : Machine.PePoolKind) (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.pePoolRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed PE pool register set"
  let (cin, hin, win, cout, hout, wout) ← Machine.decodePePoolDims ws
  let expHin := min inDims.h ((outDims.h - 1) * sy + kh - pt)
  let expWin := min inDims.w ((outDims.w - 1) * sx + kw - pl)
  guardOk (cin == inDims.c && hin == expHin && win == expWin &&
      cout == outDims.c && hout == outDims.h && wout == outDims.w)
    s!"DAG validator (task {taskId}): PE pool dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout}) != expected ({inDims.c}x{expHin}x{expWin} -> {outDims.c}x{outDims.h}x{outDims.w})"
  let tgtCfg ← Machine.reg ws regTargetCfg "targetCfg"
  guardOk (tgtCfg == 0)
    s!"DAG validator (task {taskId}): PE pool targetCfg != 0"
  let peComW ← Machine.reg ws regPeCommon "peCommon"
  let mode ← decodeFieldChecked peCommonLayout peComW "mode"
  guardOk (mode == peCommonPoolValue)
    s!"DAG validator (task {taskId}): PE pool peCommon mode != 0x10"
  let (dkh, dkw, dsy, dsx, dpt, dpl) ← Machine.decodePoolConvCfg ws 5 5 "PE pool"
  guardOk (dkh == kh && dkw == kw && dsy == sy && dsx == sx && dpt == pt && dpl == pl)
    s!"DAG validator (task {taskId}): PE pool convCfg mismatch"
  let th ← Machine.decodeTh ws hout
  checkDisabledSrc2 ws
  let dKind ← Machine.decodePePoolKind ws
  guardOk (dKind == kind)
    s!"DAG validator (task {taskId}): PE pool kind mismatch (got {repr dKind}, expected {repr kind})"
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  guardOk (memRegionEquiv { c := cin, h := hin, w := win } src expSrc)
    s!"DAG validator (task {taskId}): PE pool source port region mismatch"
  guardOk (match src.target with | .l2 => hin == inDims.h && win == inDims.w | _ => true)
    s!"DAG validator (task {taskId}): L2-resident PE pool source cannot be cropped"
  let dst ← Machine.decodeResMemPort info ws cout hout wout "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): PE pool result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
  let srcStage? ← Machine.decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
  let dstStage? ← Machine.decodeResStage ws false dst cout wout th "result port"
  Machine.checkIntraTaskL2 (Machine.poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a weightless NE 2D window pooling task (`.nePool`). -/
def validateDagNePool (info : HwxInfo) (out0 : ValidatedSurface) (taskId : Nat)
    (ws : Array DecodedWrite) (inDims outDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (kind : Machine.NePoolKind) (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.nePoolRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE pool register set"
  let (cin, hin, win, cout, hout, wout) ← Machine.decodePePoolDims ws
  let expHin := min inDims.h ((outDims.h - 1) * sy + kh - pt)
  let expWin := min inDims.w ((outDims.w - 1) * sx + kw - pl)
  guardOk (cin == inDims.c && hin == expHin && win == expWin &&
      cout == outDims.c && hout == outDims.h && wout == outDims.w)
    s!"DAG validator (task {taskId}): NE pool dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout}) != expected ({inDims.c}x{expHin}x{expWin} -> {outDims.c}x{outDims.h}x{outDims.w})"
  let (dkh, dkw, dsy, dsx, dpt, dpl) ← Machine.decodePoolConvCfg ws 15 8 "NE pool"
  guardOk (dkh == kh && dkw == kw && dsy == sy && dsx == sx && dpt == pt && dpl == pl)
    s!"DAG validator (task {taskId}): NE pool convCfg mismatch"
  let dwWord ← Machine.reg ws regDwGroups "dwGroups"
  let pgi ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
  guardOk (pgi == 1)
    s!"DAG validator (task {taskId}): NE pool dwGroups perGroupIn != 1"
  let neComWord ← Machine.reg ws regNeCommon "neCommon"
  let nKind ← decodeFieldChecked neCommonLayout neComWord "kind"
  let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
  guardOk (nKind == 0 && wide3x3 == 0)
    s!"DAG validator (task {taskId}): NE pool neCommon kind != 0 or wide3x3 != 0"
  let neTileWord ← Machine.reg ws regNeTile "neTile"
  let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
  guardOk (ocg == 0)
    s!"DAG validator (task {taskId}): NE pool neTile ocg != 0"
  let th ← Machine.decodeTh ws hout
  checkDisabledSrc2 ws
  let dKind ← Machine.decodeNePoolKind ws
  guardOk (dKind == kind)
    s!"DAG validator (task {taskId}): NE pool kind mismatch (got {repr dKind}, expected {repr kind})"
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  guardOk (memRegionEquiv { c := cin, h := hin, w := win } src expSrc)
    s!"DAG validator (task {taskId}): NE pool source port region mismatch"
  guardOk (match src.target with | .l2 => hin == inDims.h && win == inDims.w | _ => true)
    s!"DAG validator (task {taskId}): L2-resident NE pool source cannot be cropped"
  let dst ← Machine.decodeResMemPort info ws cout hout wout "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE pool result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
  let srcStage? ← Machine.decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
  let dstStage? ← Machine.decodeResStage ws true dst cout wout th "result port"
  Machine.checkIntraTaskL2 (Machine.poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Logical byte stride of one `PeRedLogAxis` in a 3D `MemPort` (`.chw` or `.hcw`). -/
def peRedAxisStride (port : Machine.MemPort) : PeRedLogAxis → Nat
  | .logC => port.chanStride
  | .logH => port.rowStride
  | .none => 0

/-- Canonical DMA output stride of one `PeRedLogAxis` for a `w = 1` PE reduction output `outDims`. -/
def peRedOutDmaStride (outDims : TensorDims) : PeRedLogAxis → Nat
  | .logC => surfPlane outDims
  | .logH => surfRow outDims
  | .none => 0

/-- Validate PE reduce result strides and synthesize the canonical 3D `MemRegion`. -/
def validatePeRedDstReg (inDims outDims : TensorDims) (rc rh : Bool)
    (sN sC taskId : Nat) (dst : Machine.PeRedDstPort) : Except String Machine.MemRegion := do
  let ax := peReduceAxes inDims.c inDims.h rc rh
  if dst.isL2 then
    pure {
      target := .l2
      port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 }
    }
  else
    guardOk ((sC == 1 || dst.cStride == peRedOutDmaStride outDims ax.axC) &&
             (sN == 1 || dst.nStride == peRedOutDmaStride outDims ax.axN))
      s!"DAG validator (task {taskId}): PE reduce DMA result stride mismatch"
    pure {
      target := dst.target
      port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
    }

/-- Decode optional L2 staging range for a PE reduce result port. -/
def decodePeRedDstStage (ws : Array DecodedWrite) (tgt : Machine.MemTarget) :
    Except String (Option Machine.L2Range) :=
  match tgt with
  | .l2 => pure none
  | _ => do
    let lo := (← Machine.reg ws regResBase "result port L2 staging base").toNat
    some <$> Machine.checkStageRange lo 2048 "result port"

/-- Validate an fp16 PE tensor reduction task (`.peReduce`), synthesizing its canonical 3D
    `MemRegion` (`.hcw` in L2 or packed `.chw` in DMA) so `LiveLocMap` stays 3D. -/
def validateDagPeReduce (info : HwxInfo) (out0 : ValidatedSurface) (taskId : Nat)
    (ws : Array DecodedWrite) (inDims outDims : TensorDims) (rc rh : Bool)
    (kind : Machine.PeReduceKind) (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.peReduceRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed PE reduce register set"
  let (sN, sC, sH, sD, w) ← Machine.decodePeReduceDims ws
  let ax := peReduceAxes inDims.c inDims.h rc rh
  guardOk (sN == ax.sN && sC == ax.sC && sH == ax.sH && sD == ax.sD && w == inDims.w &&
      outDims.c == ax.outC && outDims.h == ax.outH && outDims.w == 1)
    s!"DAG validator (task {taskId}): PE reduce dims ({sN}x{sC}x{sH}x{sD}x{w}) != expected ({ax.sN}x{ax.sC}x{ax.sH}x{ax.sD}x{inDims.w})"
  let tgtCfg ← Machine.reg ws regTargetCfg "targetCfg"
  guardOk (tgtCfg == 0)
    s!"DAG validator (task {taskId}): PE reduce targetCfg != 0"
  let peComW ← Machine.reg ws regPeCommon "peCommon"
  let mode ← decodeFieldChecked peCommonLayout peComW "mode"
  guardOk (mode == peCommonReduceValue)
    s!"DAG validator (task {taskId}): PE reduce peCommon mode != 0x50"
  let th ← Machine.decodeTh ws sH
  let peK ← Machine.decodePeReduceTile ws sC sH sD w th
  checkDisabledSrc2 ws
  let dKind ← Machine.decodePeReduceKind ws
  guardOk (dKind == kind)
    s!"DAG validator (task {taskId}): PE reduce kind mismatch (got {repr dKind}, expected {repr kind})"
  let src ← Machine.decodePeRedSrcPort info ws sN sC sH sD w
  guardOk (src.target == expSrc.target && src.base == expSrc.port.base &&
      (match src.target with | .l2 => expSrc.port.layout == .hcw | _ => expSrc.port.layout == .chw) &&
      (sN == 1 || src.nStride == peRedAxisStride expSrc.port ax.axN) &&
      (sC == 1 || src.cStride == peRedAxisStride expSrc.port ax.axC) &&
      (sH == 1 || src.hStride == peRedAxisStride expSrc.port ax.axH) &&
      (sD == 1 || src.dStride == peRedAxisStride expSrc.port ax.axD))
    s!"DAG validator (task {taskId}): PE reduce source port region/stride mismatch"
  let dst ← Machine.decodePeRedDstPort info ws sN sC
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): PE reduce result port targets unknown output surface"
  let dstReg ← validatePeRedDstReg inDims outDims rc rh sN sC taskId dst
  guardOk (!memTargetsAlias src.target dst.target ||
      dst.base + dst.extent sN sC <= src.base ||
      src.base + src.extent sN sC sH sD w <= dst.base)
    s!"DAG validator (task {taskId}): PE reduce overlapping same-task source and result"
  let srcStage? ← Machine.decodePeRedSrcStage ws sC sD w th peK src.target
  let dstStage? ← decodePeRedDstStage ws dst.target
  let l2Accs : List Machine.L2Access :=
    (match src.target with
     | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
     | _ => []) ++
    (srcStage?.map fun r => { range := r, isWrite := true : Machine.L2Access }).toList ++
    (match dst.target with
     | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
     | _ => []) ++
    (dstStage?.map fun r => { range := r, isWrite := true : Machine.L2Access }).toList
  Machine.checkIntraTaskL2 l2Accs
  pure (dstReg, srcStage?.toList ++ dstStage?.toList)

/-- Validate a weightless fp16 NE channel reduction task (`.neChannelReduce`). -/
def validateDagNeChannelReduce (info : HwxInfo) (out0 : ValidatedSurface) (taskId : Nat)
    (ws : Array DecodedWrite) (inDims outDims : TensorDims)
    (kind : Machine.NeChannelReduceKind) (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neChannelReduceRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE channel reduce register set"
  let (cin, h, w) ← Machine.decodeNeChannelReduceDims ws
  guardOk (cin == inDims.c && h == inDims.h && w == inDims.w &&
      outDims.c == 1 && outDims.h == inDims.h && outDims.w == inDims.w)
    s!"DAG validator (task {taskId}): NE channel reduce dims ({cin}x{h}x{w}) != expected ({inDims.c}x{inDims.h}x{inDims.w})"
  let tgtCfg ← Machine.reg ws regTargetCfg "targetCfg"
  guardOk (tgtCfg == targetCfgValue info.target)
    s!"DAG validator (task {taskId}): NE channel reduce targetCfg != {toHex (targetCfgValue info.target).toNat}"
  let dwWord ← Machine.reg ws regDwGroups "dwGroups"
  let chanCount := (← decodeFieldChecked neChanReduceGroupsLayout dwWord "chanCount").toNat
  guardOk (chanCount == cin)
    s!"DAG validator (task {taskId}): NE channel reduce dwGroups chanCount={chanCount} != Cin={cin}"
  let neComWord ← Machine.reg ws regNeCommon "neCommon"
  let nKind ← decodeFieldChecked neCommonLayout neComWord "kind"
  let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
  guardOk (nKind == 0 && wide3x3 == 0)
    s!"DAG validator (task {taskId}): NE channel reduce neCommon kind != 0 or wide3x3 != 0"
  let neTileWord ← Machine.reg ws regNeTile "neTile"
  let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
  guardOk (ocg == 3)
    s!"DAG validator (task {taskId}): NE channel reduce neTile ocg != 3"
  let th ← Machine.decodeTh ws h
  checkDisabledSrc2 ws
  let dKind ← Machine.decodeNeChannelReduceKind ws
  guardOk (dKind == kind)
    s!"DAG validator (task {taskId}): NE channel reduce kind mismatch (got {repr dKind}, expected {repr kind})"
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin h w "source port"
  guardOk (memRegionEquiv inDims src expSrc)
    s!"DAG validator (task {taskId}): NE channel reduce source port region mismatch"
  let dst ← Machine.decodeResMemPort info ws 1 h w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE channel reduce result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
  let srcStage? ← Machine.decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← Machine.decodeResStage ws true dst 1 w th "result port"
  Machine.checkIntraTaskL2 (Machine.poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a standalone `.neView` reshape task (`BatchN = 1`, `D = 1`, `transposeCW = false`)
    reading flat row-major `inDims` from canonical CHW `expSrc` into `outDims` (applying `neNorm`). -/
def validateDagReshape (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (inDims outDims : TensorDims) (expSrc : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neViewRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE view register set"
  let (batchN, c, h, w) ← Machine.decodeNeViewDims ws
  guardOk (batchN == 1 && c == outDims.c && h == outDims.h && w == outDims.w)
    s!"DAG validator (task {taskId}): reshape dims ({batchN}x{c}x{h}x{w}) != expected (1x{outDims.c}x{outDims.h}x{outDims.w})"
  let th ← Machine.decodeTh ws h
  let ctrl ← Machine.decodeNeViewCtrl info.target ws c w
  guardOk (!ctrl.transposeCW)
    s!"DAG validator (task {taskId}): reshape requires transposeCW = false"
  checkDisabledSrc2 ws
  let src ← Machine.decodeNeViewSrcPort info ws 1 c h w
  guardOk (!src.isL2 && expSrc.port.layout == .chw && (match expSrc.target with | .l2 => false | _ => true))
    s!"DAG validator (task {taskId}): reshape requires DMA CHW source"
  let canonIn : Machine.MemRegion := {
    target := expSrc.target
    port := { layout := .chw, base := expSrc.port.base, chanStride := surfPlane inDims, rowStride := surfRow inDims }
  }
  guardOk (memRegionEquiv inDims expSrc canonIn)
    s!"DAG validator (task {taskId}): reshape source region is not packed CHW"
  guardOk (src.target == expSrc.target && src.base == expSrc.port.base)
    s!"DAG validator (task {taskId}): reshape source target/base mismatch"
  guardOk (inDims.c * inDims.h * inDims.w == outDims.c * outDims.h * outDims.w)
    s!"DAG validator (task {taskId}): reshape element count mismatch"
  let rowPresOk : Bool :=
    outDims.w == inDims.w &&
    (outDims.h == 1 || src.hStride == surfRow inDims) &&
    (outDims.c == 1 || src.cStride == outDims.h * surfRow inDims)
  let flatDenseOk : Bool :=
    (inDims.w % 32 == 0 || (inDims.c == 1 && inDims.h == 1)) &&
    (outDims.h == 1 || src.hStride == 2 * outDims.w) &&
    (outDims.c == 1 || src.cStride == 2 * outDims.h * outDims.w)
  guardOk (rowPresOk || flatDenseOk)
    s!"DAG validator (task {taskId}): reshape source strides do not match flat row-major layout"
  let dst ← Machine.decodeNeViewDstPort info ws 1 c h w false
  guardOk (dst.isL2 || dst.axisOrder == .hcn)
    s!"DAG validator (task {taskId}): reshape result port must use L2 or NCHW (.hcn) axis order"
  let dstReg := dst.toMemRegion3D c h w
  guardOk (match dstReg.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): reshape result port targets unknown output surface"
  Machine.checkNeViewSrcDstDisjoint src 1 c h w dst c w
  let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
  Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst 1 c h w c w srcStage? dstStage?)
  pure (dstReg, srcStage?.toList ++ dstStage?.toList)

/-- Packed 4D DRAM stride lookup for axis `0..3` of a batch-1 `[1, d.c, d.h, d.w]` tensor. -/
def dims4DStride (d : TensorDims) : Nat → Nat
  | 0 => d.c * surfPlane d
  | 1 => surfPlane d
  | 2 => surfRow d
  | _ => 2

/-- 4D DRAM stride lookup for axis `0..3` of a batch-1 `[1, d.c, d.h, d.w]` tensor with explicit
    row stride `rowSt` (supporting strided writes directly into a wider `wConcat` parent buffer). -/
def dims4DStrideWithRow (d : TensorDims) (rowSt : Nat) : Nat → Nat
  | 0 => d.c * (d.h * rowSt)
  | 1 => d.h * rowSt
  | 2 => rowSt
  | _ => 2

/-- Validate a standalone `.neView` 4D transpose task (plain mode OR T-mode, including
    `planTransposeScratch` and strided direct writes into a `wConcat` parent buffer) reading
    canonical CHW `inDims` from `expSrc` and writing `.chw` `outDims` according to `perm`. -/
def validateDagTranspose (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (inDims outDims : TensorDims) (perm : Array Nat) (expSrc : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neViewRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE view register set"
  guardOk (perm.size == 4 && perm[0]! == 0 && isValidPerm perm)
    s!"DAG validator (task {taskId}): transpose invalid 4D perm {perm.toList}"
  let p1 := perm[1]!
  let p2 := perm[2]!
  let p3 := perm[3]!
  guardOk (outDims.c == dimAt inDims p1 && outDims.h == dimAt inDims p2 && outDims.w == dimAt inDims p3)
    s!"DAG validator (task {taskId}): transpose output dims do not match perm"
  let (batchN, c, h, w) ← Machine.decodeNeViewDims ws
  let th ← Machine.decodeTh ws h
  let ctrl ← Machine.decodeNeViewCtrl info.target ws c w
  checkDisabledSrc2 ws
  let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
  let src ← Machine.decodeNeViewSrcPort info ws batchN c h w
  let dst ← Machine.decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
  guardOk (!src.isL2 && !dst.isL2 && expSrc.port.layout == .chw &&
      (match expSrc.target with | .l2 => false | _ => true))
    s!"DAG validator (task {taskId}): transpose requires DMA CHW source and result"
  let canonIn : Machine.MemRegion := {
    target := expSrc.target
    port := { layout := .chw, base := expSrc.port.base, chanStride := surfPlane inDims, rowStride := surfRow inDims }
  }
  guardOk (memRegionEquiv inDims expSrc canonIn)
    s!"DAG validator (task {taskId}): transpose source region is not packed CHW"
  guardOk (src.target == expSrc.target && src.base == expSrc.port.base)
    s!"DAG validator (task {taskId}): transpose source target/base mismatch"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): transpose result port targets unknown output surface"
  let outRowSt ←
    if !ctrl.transposeCW then do
      guardOk (p3 == 3 || (inDims.w == 1 && outDims.w == 1))
        s!"DAG validator (task {taskId}): plain transpose requires W-preserving perm"
      guardOk (batchN == 1 && c == outDims.c && h == outDims.h && w == outDims.w)
        s!"DAG validator (task {taskId}): plain transpose dims mismatch"
      guardOk ((c == 1 || src.cStride == dims4DStride inDims p1) &&
               (h == 1 || src.hStride == dims4DStride inDims p2))
        s!"DAG validator (task {taskId}): plain transpose source stride mismatch"
      guardOk ((c == 1 || dst.cStride == surfPlane outDims) &&
               (h == 1 || dst.hStride == surfRow outDims))
        s!"DAG validator (task {taskId}): plain transpose destination stride mismatch"
      pure (surfRow outDims)
    else do
      guardOk (p3 != 3 && !(inDims.w == 1 && outDims.w == 1))
        s!"DAG validator (task {taskId}): T-mode transpose unexpected for W-preserving perm"
      let aC := p3
      let aOther := 3 - aC
      let posOf (ax : Nat) : Nat :=
        if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
      let (aN, aH) :=
        if dimAt inDims aOther > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      guardOk (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w)
        s!"DAG validator (task {taskId}): T-mode transpose dims mismatch"
      guardOk ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
               (c == 1 || src.cStride == dims4DStride inDims aC) &&
               (h == 1 || src.hStride == dims4DStride inDims aH))
        s!"DAG validator (task {taskId}): T-mode transpose source stride mismatch"
      let recRowSt : Nat :=
        if posOf 3 == 2 && outC > 1 then dst.cStride
        else if posOf 3 == 1 && outC > 1 && outDims.h > 0 then dst.cStride / outDims.h
        else if posOf aN == 2 && batchN > 1 then dst.nStride
        else if posOf aN == 1 && batchN > 1 && outDims.h > 0 then dst.nStride / outDims.h
        else if posOf aH == 2 && h > 1 then dst.hStride
        else if posOf aH == 1 && h > 1 && outDims.h > 0 then dst.hStride / outDims.h
        else surfRow outDims
      guardOk (surfRow outDims <= recRowSt && recRowSt % 64 == 0)
        s!"DAG validator (task {taskId}): T-mode transpose invalid output row stride {recRowSt}"
      guardOk ((batchN == 1 || dst.nStride == dims4DStrideWithRow outDims recRowSt (posOf aN)) &&
               (outC == 1 || dst.cStride == dims4DStrideWithRow outDims recRowSt (posOf 3)) &&
               (h == 1 || dst.hStride == dims4DStrideWithRow outDims recRowSt (posOf aH)))
        s!"DAG validator (task {taskId}): T-mode transpose destination stride mismatch"
      pure recRowSt
  Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
  let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
  Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
  let dstReg : Machine.MemRegion := {
    target := dst.target
    port := { layout := .chw, base := dst.base, chanStride := outDims.h * outRowSt, rowStride := outRowSt }
  }
  pure (dstReg, srcStage?.toList ++ dstStage?.toList)

/-- Validate a batched matmul scratch transpose `.neView` task (`[1, heads*rows, 1, cols] ->
    [1, heads*cols, 1, rows]`, applying `neNorm`), matching `planMatmulScratchTranspose`. -/
def validateDagMatmulTr (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (heads rows cols : Nat) (expSrc : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let inDims : TensorDims := { c := heads * rows, h := 1, w := cols }
  let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
  requireNone (ws.find? (fun w => !Machine.neViewRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE view register set"
  let (batchN, c, h, w) ← Machine.decodeNeViewDims ws
  guardOk (batchN == heads && c == rows && h == 1 && w == cols)
    s!"DAG validator (task {taskId}): matmulTr dims ({batchN}x{c}x{h}x{w}) != expected ({heads}x{rows}x1x{cols})"
  let th ← Machine.decodeTh ws h
  let ctrl ← Machine.decodeNeViewCtrl info.target ws c w
  guardOk (ctrl.transposeCW || (rows == 1 && cols == 1))
    s!"DAG validator (task {taskId}): matmulTr requires T-mode unless rows=cols=1"
  checkDisabledSrc2 ws
  let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
  let src ← Machine.decodeNeViewSrcPort info ws batchN c h w
  let dst ← Machine.decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
  guardOk (!src.isL2 && !dst.isL2 && expSrc.port.layout == .chw &&
      (match expSrc.target with | .l2 => false | _ => true))
    s!"DAG validator (task {taskId}): matmulTr requires DMA CHW source and result"
  let canonIn : Machine.MemRegion := {
    target := expSrc.target
    port := { layout := .chw, base := expSrc.port.base, chanStride := surfRow inDims, rowStride := surfRow inDims }
  }
  guardOk (memRegionEquiv inDims expSrc canonIn)
    s!"DAG validator (task {taskId}): matmulTr source region is not packed CHW"
  guardOk (src.target == expSrc.target && src.base == expSrc.port.base)
    s!"DAG validator (task {taskId}): matmulTr source target/base mismatch"
  guardOk ((rows == 1 || src.cStride == surfRow inDims) &&
           (heads == 1 || src.nStride == rows * surfRow inDims))
    s!"DAG validator (task {taskId}): matmulTr source stride mismatch"
  guardOk ((cols == 1 || dst.cStride == surfRow outDims) &&
           (heads == 1 || dst.nStride == cols * surfRow outDims))
    s!"DAG validator (task {taskId}): matmulTr destination stride mismatch"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): matmulTr result port targets unknown output surface"
  Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
  let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
  Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
  let dstReg : Machine.MemRegion := {
    target := dst.target
    port := { layout := .chw, base := dst.base, chanStride := surfRow outDims, rowStride := surfRow outDims }
  }
  pure (dstReg, srcStage?.toList ++ dstStage?.toList)

/-- Validate the registers, kernel (`A` at row offset `m0` within `totalM`), activation source (`B`),
    disjointness, and L2 staging of one `.neMatmul` HWX task, returning the raw `NeMatmulDstPort`
    and its DMA L2 staging ranges (shared between single-slice and multi-slice validation). -/
def validateDagNeMatmulRaw (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (ws : Array DecodedWrite)
    (heads m k n m0 totalM : Nat) (scaleBits : UInt16)
    (aReg bReg : Machine.MemRegion) :
    Except String (Machine.NeMatmulDstPort × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neMatmulRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE matmul register set"
  requireNone (ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32)) fun w =>
    s!"DAG validator (task {taskId}): neMatmul register {toHex w.byteAddr} carries __KERN_0 relocation"
  let (db, dm, dk, dn) ← Machine.decodeNeMatmulDims ws
  guardOk (db == heads && dm == m && dk == k && dn == n)
    s!"DAG validator (task {taskId}): neMatmul dims ({db}x{dm}x{dk}x{dn}) != expected ({heads}x{m}x{k}x{n})"
  let isLast := taskId + 1 == totalTasks
  let ctrl ← Machine.decodeNeMatmulCtrl info.target ws taskId isLast db dm dn
  guardOk (ctrl.scaleBits == scaleBits)
    s!"DAG validator (task {taskId}): neMatmul scale {toHex ctrl.scaleBits.toNat} != expected {toHex scaleBits.toNat}"
  checkDisabledSrc2 ws
  let kern ← Machine.decodeNeMatmulKernPort info ws taskId isLast db dm dk
  let src ← Machine.decodeNeMatmulSrcPort info ws db dk dn
  let dst ← Machine.decodeNeMatmulDstPort info ws db dm dn
  let aDims : TensorDims := { c := heads * totalM, h := 1, w := k }
  let bDims : TensorDims := { c := heads * k, h := 1, w := n }
  guardOk (aReg.port.layout == .chw && (match aReg.target with | .l2 => false | _ => true))
    s!"DAG validator (task {taskId}): neMatmul kernel A must be DMA CHW"
  let canonA : Machine.MemRegion := {
    target := aReg.target
    port := { layout := .chw, base := aReg.port.base, chanStride := surfRow aDims, rowStride := surfRow aDims }
  }
  guardOk (memRegionEquiv aDims aReg canonA)
    s!"DAG validator (task {taskId}): neMatmul kernel A is not packed CHW"
  let chunkSize := surfRow aDims
  guardOk (kern.target == aReg.target &&
           kern.base == aReg.port.base + m0 * chunkSize &&
           kern.chunkSize == chunkSize &&
           (heads == 1 || kern.batchStride == totalM * chunkSize))
    s!"DAG validator (task {taskId}): neMatmul kernel A port mismatch"
  if src.isL2 then
    guardOk (bReg.target == .l2 && bReg.port.layout == .hcw &&
             src.base == bReg.port.base &&
             (bDims.c == 1 || bReg.port.chanStride == src.kStride))
      s!"DAG validator (task {taskId}): neMatmul L2 source B port mismatch"
  else
    guardOk (bReg.port.layout == .chw && (match bReg.target with | .l2 => false | _ => true))
      s!"DAG validator (task {taskId}): neMatmul DMA source B must be CHW"
    let canonB : Machine.MemRegion := {
      target := bReg.target
      port := { layout := .chw, base := bReg.port.base, chanStride := surfRow bDims, rowStride := surfRow bDims }
    }
    guardOk (memRegionEquiv bDims bReg canonB)
      s!"DAG validator (task {taskId}): neMatmul DMA source B is not packed CHW"
    guardOk (src.target == bReg.target && src.base == bReg.port.base &&
             (k == 1 || src.kStride == surfRow bDims) &&
             (heads == 1 || src.nStride == k * surfRow bDims))
      s!"DAG validator (task {taskId}): neMatmul DMA source B port/stride mismatch"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): neMatmul result port targets unknown output surface"
  Machine.checkNeMatmulDisjoint kern src dst db dm dk dn
  let srcStage? ← Machine.decodeNeMatmulSrcStage ws src dk dn ctrl.stripW
  let dstStage? ← Machine.decodeNeMatmulDstStage info.target ws dst dm dn ctrl
  Machine.checkIntraTaskL2 (Machine.neMatmulL2Accesses src dst db dm dk dn srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a single-slice `.neMatmul` task (`m == totalM`, `m0 == 0`), synthesizing its canonical
    3D `MemRegion` (`.hcw` in L2 or packed `.chw` in DMA). -/
def validateDagNeMatmulSingle (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (ws : Array DecodedWrite)
    (heads m k n : Nat) (scaleBits : UInt16) (aReg bReg : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let (dst, stages) ← validateDagNeMatmulRaw info out0 totalTasks taskId ws
    heads m k n 0 m scaleBits aReg bReg
  let outDims : TensorDims := { c := heads * m, h := 1, w := n }
  if dst.isL2 then
    let dstReg : Machine.MemRegion := {
      target := .l2
      port := { layout := .hcw, base := dst.base, chanStride := dst.mStride, rowStride := heads * m * dst.mStride }
    }
    pure (dstReg, stages)
  else
    let rowBN := surfRow outDims
    guardOk ((m == 1 || dst.mStride == rowBN) && (heads == 1 || dst.nStride == m * rowBN))
      s!"DAG validator (task {taskId}): single-slice neMatmul DMA destination stride mismatch"
    let dstReg : Machine.MemRegion := {
      target := dst.target
      port := { layout := .chw, base := dst.base, chanStride := rowBN, rowStride := rowBN }
    }
    pure (dstReg, stages)

/-- Validate a standalone `.neView` plain copy task (`BatchN = 1`, `D = 1`, `transposeCW = false`,
    L2 or `.hcn` DMA) reading `expSrc` and applying `neNorm`. -/
def validateDagNeViewCopy (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (dims : TensorDims) (expSrc : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neViewRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE view register set"
  let (batchN, c, h, w) ← Machine.decodeNeViewDims ws
  guardOk (batchN == 1 && c == dims.c && h == dims.h && w == dims.w)
    s!"DAG validator (task {taskId}): NE view dims ({batchN}x{c}x{h}x{w}) != expected (1x{dims.c}x{dims.h}x{dims.w})"
  let th ← Machine.decodeTh ws h
  let ctrl ← Machine.decodeNeViewCtrl info.target ws c w
  guardOk (!ctrl.transposeCW)
    s!"DAG validator (task {taskId}): expected plain NE view copy (transposeCW = false)"
  checkDisabledSrc2 ws
  let src ← Machine.decodeNeViewSrcPort info ws 1 c h w
  guardOk (memRegionEquiv dims (src.toMemRegion3D c h w) expSrc)
    s!"DAG validator (task {taskId}): NE view source port region mismatch"
  let dst ← Machine.decodeNeViewDstPort info ws 1 c h w false
  guardOk (dst.isL2 || dst.axisOrder == .hcn)
    s!"DAG validator (task {taskId}): NE view result port must use L2 or NCHW (.hcn) axis order"
  let dstReg := dst.toMemRegion3D c h w
  guardOk (match dstReg.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE view result port targets unknown output surface"
  Machine.checkNeViewSrcDstDisjoint src 1 c h w dst c w
  let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
  Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst 1 c h w c w srcStage? dstStage?)
  pure (dstReg, srcStage?.toList ++ dstStage?.toList)

/-- Validate a standalone `.neView` / `.neAct` plain copy task (applying `neNorm`) reading `expSrc`. -/
@[expose] def validateDagViewCopy (info : HwxInfo) (out0 : ValidatedSurface) (task : DecodedTask)
    (dims : TensorDims) (expSrc : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let ws := task.writes
  guardOk (decide (ws.map (·.byteAddr)).toList.Nodup)
    s!"DAG validator (task {taskId}): duplicate register write"
  if classifyTask task == .neView then
    validateDagNeViewCopy info out0 ws dims expSrc taskId
  else
    guardOk (classifyTask task == .neAct)
      s!"DAG validator (task {taskId}): expected NE view/copy task"
    let dwWord ← Machine.reg ws regDwGroups "dwGroups"
    let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
    guardOk (perGroupIn == 1)
      s!"DAG validator (task {taskId}): expected dwGroups perGroupIn = 1"
    let neComWord ← Machine.reg ws regNeCommon "neCommon"
    let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
    let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
    guardOk (kind == 0 && wide3x3 == 0)
      s!"DAG validator (task {taskId}): expected neCommon kind=0, wide3x3=0"
    let neTileWord ← Machine.reg ws regNeTile "neTile"
    let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
    guardOk (ocg == 0)
      s!"DAG validator (task {taskId}): expected neTile ocg = 0"
    let neOpWord ← Machine.reg ws regNeOp "neOp"
    let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
    let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
    let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
    guardOk (noShift == 1 && lut == 0 && relu == 0)
      s!"DAG validator (task {taskId}): expected plain NE view copy (noShift=1, lut=0, relu=0)"
    let neScaleWord ← Machine.reg ws regNeScale "neScale"
    let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
    guardOk (scaleVal == fp16OneBits)
      s!"DAG validator (task {taskId}): expected neScale = 1.0"
    validateDagOneSrc info out0 ws Machine.neActRegs true dims expSrc taskId

/-- Validate the op, registers, ports, LUT/kernel (if any), and DMA L2 staging ranges of one
    single-task `(nd, task)` pair (`.unary`, `.binary`, `.neConv`, `.pePool`, `.nePool`),
    returning the decoded result `MemRegion` and DMA staging ranges. -/
def validateDagNodeTask (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (nd : DagAneNode) (task : DecodedTask) (loc : LiveLocMap) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let ws := task.writes
  match nd with
  | .unary inId _ dims op =>
    let (srcReg, srcDims, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): input value {inId} is not live"
    guardOk (decide (srcDims = dims))
      s!"DAG validator (task {taskId}): input value {inId} dims mismatch"
    match op with
    | .peAbs =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for abs"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"DAG validator (task {taskId}): unary abs task missing peOp register"
      guardOk (wOp.value == peOpAbsValue)
        s!"DAG validator (task {taskId}): expected peOp abs, got {toHex wOp.value.toNat}"
      validateDagOneSrc info out0 ws Machine.knownRegs false dims srcReg taskId
    | .peSquare =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for square"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"DAG validator (task {taskId}): unary square task missing peOp register"
      guardOk (wOp.value == peOpSquareValue)
        s!"DAG validator (task {taskId}): expected peOp square, got {toHex wOp.value.toNat}"
      validateDagOneSrc info out0 ws Machine.knownRegs false dims srcReg taskId
    | .peChain inScale bias scale =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for chain"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      requireNone (ws.find? (·.byteAddr == regPeOp)) fun _ =>
        s!"DAG validator (task {taskId}): chain task must not write peOp register"
      guardOk (inScale.isSome || bias.isSome || scale.isSome)
        s!"DAG validator (task {taskId}): chain task requires at least one constant"
      checkChainReg ws regPeInScale inScale "peInScale"
      checkChainReg ws regPeBias bias "peBias"
      checkChainReg ws regPeScale scale "peScale"
      validateDagOneSrc info out0 ws Machine.chainRegs false dims srcReg taskId
    | .neAct actOp =>
      if actOp == .copy && classifyTask task == .neView then
        validateDagNeViewCopy info out0 ws dims srcReg taskId
      else
        guardOk (classifyTask task == .neAct)
          s!"DAG validator (task {taskId}): expected standalone NE activation task"
        let dwWord ← Machine.reg ws regDwGroups "dwGroups"
        let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
        guardOk (perGroupIn == 1)
          s!"DAG validator (task {taskId}): expected dwGroups perGroupIn = 1, got {perGroupIn}"
        let neComWord ← Machine.reg ws regNeCommon "neCommon"
        let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
        let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
        guardOk (kind == 0 && wide3x3 == 0)
          s!"DAG validator (task {taskId}): expected neCommon kind=0, wide3x3=0"
        let neTileWord ← Machine.reg ws regNeTile "neTile"
        let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
        guardOk (ocg == 0)
          s!"DAG validator (task {taskId}): expected neTile ocg = 0, got {ocg}"
        let neOpWord ← Machine.reg ws regNeOp "neOp"
        let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
        let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
        let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
        let neScaleWord ← Machine.reg ws regNeScale "neScale"
        let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
        match expectedLutConfig? actOp with
        | none =>
          let expRelu : UInt32 := match actOp with | .relu => 1 | _ => 0
          guardOk (noShift == 1 && lut == 0 && relu == expRelu)
            s!"DAG validator (task {taskId}): expected neOp (noShift=1, lut=0, relu={expRelu}), got (noShift={noShift}, lut={lut}, relu={relu})"
          guardOk (scaleVal == fp16OneBits)
            s!"DAG validator (task {taskId}): expected neScale = 1.0, got {toHex scaleVal.toNat}"
          validateDagOneSrc info out0 ws Machine.neActRegs true dims srcReg taskId
        | some (expTbl, expPreScale, expShift?) =>
          guardOk (lut == 1 && relu == 0)
            s!"DAG validator (task {taskId}): expected neOp (lut=1, relu=0), got (lut={lut}, relu={relu})"
          guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale)
            s!"DAG validator (task {taskId}): expected neScale = {toHex expPreScale.toNat}, got {toHex scaleVal.toNat}"
          let tbl ← Machine.decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
          guardOk (tbl == expTbl)
            s!"DAG validator (task {taskId}): decoded LUT {repr tbl} != expected {repr expTbl}"
          match expShift? with
          | none =>
            guardOk (noShift == 1)
              s!"DAG validator (task {taskId}): expected neOp noShift = 1, got {noShift}"
            validateDagOneSrc info out0 ws Machine.neActLutRegs true dims srcReg taskId
          | some expShift =>
            guardOk (noShift == 0)
              s!"DAG validator (task {taskId}): expected neOp noShift = 0, got {noShift}"
            let shiftEnWord ← Machine.reg ws regNeActShiftEn "neActShiftEn"
            let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
            guardOk (shiftEn == 1)
              s!"DAG validator (task {taskId}): expected neActShiftEn enable = 1, got {shiftEn}"
            let sbWord ← Machine.reg ws regScalarBias "scalarBias"
            let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
            guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift)
              s!"DAG validator (task {taskId}): expected scalarBias = {toHex expShift.toNat}, got {toHex sbVal.toNat}"
            validateDagOneSrc info out0 ws Machine.neActLutShiftRegs true dims srcReg taskId
  | .binary xId zId _ xDims zDims outDims binOp rev =>
    let (xReg, xD, _) ← requireSome (lookupLoc loc xId)
      s!"DAG validator (task {taskId}): input value {xId} is not live"
    let (zReg, zD, _) ← requireSome (lookupLoc loc zId)
      s!"DAG validator (task {taskId}): input value {zId} is not live"
    guardOk (decide (xD = xDims ∧ zD = zDims))
      s!"DAG validator (task {taskId}): binary input dims mismatch"
    guardOk (classifyTask task == .peOp)
      s!"DAG validator (task {taskId}): expected PE task for binary op"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonTwoSrcValue)
      s!"DAG validator (task {taskId}): expected two-source PE mode, got {toHex mode.toNat}"
    validateDagTwoSrc info out0 ws binOp rev xDims zDims outDims xReg zReg taskId
  | .neConv inId _ inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): NE conv input value {inId} dims mismatch"
    guardOk (classifyTask task == .neConv)
      s!"DAG validator (task {taskId}): expected NE conv task"
    validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl isDw
      weights bias? act srcReg hx vy edgePad
  | .neConvQuant inId _ inDims outDims kh kw pt pl qWeights bias? act =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): NE quant conv input value {inId} dims mismatch"
    guardOk (classifyTask task == .neConv)
      s!"DAG validator (task {taskId}): expected NE conv task for neConvQuant"
    validateDagNeConvQuant hwx info out0 totalTasks taskId ws inDims outDims kh kw pt pl
      qWeights bias? act srcReg
  | .pePool inId _ inDims outDims kh kw sy sx pt pl kind =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): PE pool input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): PE pool input value {inId} dims mismatch"
    guardOk (classifyTask task == .pePool)
      s!"DAG validator (task {taskId}): expected PE pool task"
    validateDagPePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg
  | .nePool inId _ inDims outDims kh kw sy sx pt pl kind =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): NE pool input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): NE pool input value {inId} dims mismatch"
    guardOk (classifyTask task == .nePool)
      s!"DAG validator (task {taskId}): expected NE pool task"
    validateDagNePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg
  | .peReduce inId _ inDims outDims rc rh kind =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): PE reduce input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): PE reduce input value {inId} dims mismatch"
    guardOk (classifyTask task == .peReduce)
      s!"DAG validator (task {taskId}): expected PE reduce task"
    validateDagPeReduce info out0 taskId ws inDims outDims rc rh kind srcReg
  | .neChannelReduce inId _ inDims outDims kind =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): NE channel reduce input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): NE channel reduce input value {inId} dims mismatch"
    guardOk (classifyTask task == .neChannelReduce)
      s!"DAG validator (task {taskId}): expected NE channel reduce task"
    validateDagNeChannelReduce info out0 taskId ws inDims outDims kind srcReg
  | .reshape inId _ inDims outDims applyNorm =>
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): reshape input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): reshape input value {inId} dims mismatch"
    if !applyNorm then
      guardOk srcNorm
        s!"DAG validator (task {taskId}): bit-preserving reshape requires neNorm-normalized input {inId}"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for reshape"
    validateDagReshape info out0 ws inDims outDims srcReg taskId
  | .transpose inId _ inDims outDims perm =>
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): transpose input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): transpose input value {inId} dims mismatch"
    guardOk srcNorm
      s!"DAG validator (task {taskId}): transpose requires neNorm-normalized input {inId}"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for transpose"
    validateDagTranspose info out0 ws inDims outDims perm srcReg taskId
  | .matmulTr inId _ heads rows cols =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): matmulTr input value {inId} is not live"
    guardOk (decide (srcD = { c := heads * rows, h := 1, w := cols }))
      s!"DAG validator (task {taskId}): matmulTr input value {inId} dims mismatch"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for matmulTr"
    validateDagMatmulTr info out0 ws heads rows cols srcReg taskId
  | .neMatmul aId bId _ heads m k n m0 totalM scaleBits =>
    guardOk (m == totalM && m0 == 0)
      s!"DAG validator (task {taskId}): internal error: multi-slice neMatmul handled directly in validateDagSteps"
    let (aReg, aD, _) ← requireSome (lookupLoc loc aId)
      s!"DAG validator (task {taskId}): neMatmul input A value {aId} is not live"
    let (bReg, bD, _) ← requireSome (lookupLoc loc bId)
      s!"DAG validator (task {taskId}): neMatmul input B value {bId} is not live"
    guardOk (decide (aD = { c := heads * totalM, h := 1, w := k } ∧ bD = { c := heads * k, h := 1, w := n }))
      s!"DAG validator (task {taskId}): neMatmul input dims mismatch"
    guardOk (classifyTask task == .neMatmul)
      s!"DAG validator (task {taskId}): expected NE matmul task"
    validateDagNeMatmulSingle info out0 totalTasks taskId ws heads m k n scaleBits aReg bReg
  | .constAnchor inId _ inDims =>
    let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): constAnchor input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): constAnchor input value {inId} dims mismatch"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for constAnchor"
    validateDagNeViewCopy info out0 ws { c := 1, h := 1, w := 1 } srcReg taskId
  | .slice4D inId _ inDims outDims c0 h0 w0 cStep hStep =>
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): slice4D input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): slice4D input value {inId} dims mismatch"
    guardOk srcNorm
      s!"DAG validator (task {taskId}): slice4D requires neNorm-normalized input {inId}"
    guardOk (srcReg.port.layout == .chw)
      s!"DAG validator (task {taskId}): slice4D source must have CHW layout"
    guardOk (match srcReg.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): slice4D source cannot be L2-resident"
    let canonSrc : Machine.MemRegion := {
      target := srcReg.target
      port := {
        layout := .chw
        base := srcReg.port.base
        chanStride := surfPlane inDims
        rowStride := surfRow inDims
      }
    }
    guardOk (memRegionEquiv inDims srcReg canonSrc)
      s!"DAG validator (task {taskId}): slice4D source strides do not match packed CHW layout"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for slice4D"
    let sliceSrcReg : Machine.MemRegion := {
      target := srcReg.target
      port := {
        layout := .chw
        base := srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0
        chanStride := cStep * surfPlane inDims
        rowStride := hStep * surfRow inDims
      }
    }
    validateDagNeViewCopy info out0 ws outDims sliceSrcReg taskId
  | .cSlice .. | .cConcat .. | .hwConcat .. | .matmulJoin .. =>
    .error s!"DAG validator (task {taskId}): internal error: cSlice/cConcat/hwConcat/matmulJoin handled directly in validateDagSteps"

/-- Validate one single-task `(nd, task)` step at `(nodeIdx, taskId)`, enforcing disjointness of
    both the result region and all DMA L2 staging ranges against all currently live values before
    pruning dead bindings (`lastUse ≤ nodeIdx`). Every computed single-task op outputs `isNormed = true`. -/
def validateDagStep (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (lastUse : ValueId → Nat)
    (nodeIdx taskId : Nat) (nd : DagAneNode) (task : DecodedTask) (loc : LiveLocMap)
    (forbidOutputSurf : Bool := false) :
    Except String LiveLocMap := do
  guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
    s!"DAG validator (task {taskId}): duplicate register write"
  let (dst, stages) ← validateDagNodeTask hwx info out0 totalTasks taskId nd task loc
  if forbidOutputSurf then
    guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
      s!"DAG validator (task {taskId}): output surface destination forbidden in this context"
  checkDisjointAll dst nd.outDims taskId loc
  checkStageDisjointAll stages taskId loc
  let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
  pure ((nd.outId, dst, nd.outDims, true) :: pruned)

/-- Build the canonical `.chw` subview `MemRegion` for a C-axis slice starting at `cStart`. -/
def validateDagCSliceSubview (loc : LiveLocMap) (inId : ValueId)
    (inDims _outDims : TensorDims) (cStart taskId : Nat) :
    Except String (Machine.MemRegion × Bool) := do
  let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
    s!"DAG validator (task {taskId}): cSlice input value {inId} is not live"
  guardOk (decide (srcD = inDims))
    s!"DAG validator (task {taskId}): cSlice input value {inId} dims mismatch"
  guardOk (srcReg.port.layout == .chw)
    s!"DAG validator (task {taskId}): cSlice source must have CHW layout"
  guardOk (match srcReg.target with | .l2 => false | _ => true)
    s!"DAG validator (task {taskId}): cSlice source cannot be L2-resident"
  let canonSrc : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base
      chanStride := surfPlane inDims
      rowStride := surfRow inDims
    }
  }
  guardOk (memRegionEquiv inDims srcReg canonSrc)
    s!"DAG validator (task {taskId}): cSlice source strides do not match packed CHW layout"
  let subReg : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base + cStart * surfPlane inDims
      chanStride := surfPlane inDims
      rowStride := surfRow inDims
    }
  }
  pure (subReg, srcNorm)

/-- Validate a zero-copy byte-identical `reshape` / `matmul_pack` (`inDims.w == outDims.w`,
    `inDims.c * inDims.h == outDims.c * outDims.h`, non-L2 packed `.chw` layout),
    returning `(outReg, srcNorm)`. -/
def validateDagZeroCopyReshape (loc : LiveLocMap) (inId : ValueId)
    (inDims outDims : TensorDims) (applyNorm : Bool) (taskId : Nat) :
    Except String (Machine.MemRegion × Bool) := do
  let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
    s!"DAG validator (task {taskId}): zero-copy reshape input value {inId} is not live"
  guardOk (decide (srcD = inDims))
    s!"DAG validator (task {taskId}): zero-copy reshape input value {inId} dims mismatch"
  guardOk (!applyNorm || srcNorm)
    s!"DAG validator (task {taskId}): zero-copy matmul_pack requires neNorm-normalized input {inId}"
  guardOk (srcReg.port.layout == .chw)
    s!"DAG validator (task {taskId}): zero-copy reshape source must have CHW layout"
  guardOk (match srcReg.target with | .l2 => false | _ => true)
    s!"DAG validator (task {taskId}): zero-copy reshape source cannot be L2-resident"
  guardOk (inDims.w == outDims.w && inDims.c * inDims.h == outDims.c * outDims.h)
    s!"DAG validator (task {taskId}): zero-copy reshape requires identical W and C*H"
  let canonIn : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base
      chanStride := surfPlane inDims
      rowStride := surfRow inDims
    }
  }
  guardOk (memRegionEquiv inDims srcReg canonIn)
    s!"DAG validator (task {taskId}): zero-copy reshape source strides do not match packed CHW layout"
  let outReg : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base
      chanStride := surfPlane outDims
      rowStride := surfRow outDims
    }
  }
  pure (outReg, srcNorm)

/-- Build the canonical `.chw` subview `MemRegion` for a contiguous `c = 1` H-axis slice (`slice4D`). -/
def validateDagHSliceSubview (loc : LiveLocMap) (inId : ValueId)
    (inDims outDims : TensorDims) (c0 h0 w0 cStep hStep taskId : Nat) :
    Except String (Machine.MemRegion × Bool) := do
  let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
    s!"DAG validator (task {taskId}): zero-copy hSlice input value {inId} is not live"
  guardOk (decide (srcD = inDims))
    s!"DAG validator (task {taskId}): zero-copy hSlice input value {inId} dims mismatch"
  guardOk (inDims.c == 1 && outDims.c == 1 && c0 == 0 && w0 == 0 &&
           outDims.w == inDims.w && hStep == 1 && cStep >= 1)
    s!"DAG validator (task {taskId}): zero-copy hSlice requires contiguous C=1 H-slice"
  guardOk (srcReg.port.layout == .chw)
    s!"DAG validator (task {taskId}): zero-copy hSlice source must have CHW layout"
  guardOk (match srcReg.target with | .l2 => false | _ => true)
    s!"DAG validator (task {taskId}): zero-copy hSlice source cannot be L2-resident"
  let canonSrc : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base
      chanStride := surfPlane inDims
      rowStride := surfRow inDims
    }
  }
  guardOk (memRegionEquiv inDims srcReg canonSrc)
    s!"DAG validator (task {taskId}): zero-copy hSlice source strides do not match packed CHW layout"
  let subReg : Machine.MemRegion := {
    target := srcReg.target
    port := {
      layout := .chw
      base := srcReg.port.base + h0 * surfRow inDims
      chanStride := surfPlane outDims
      rowStride := surfRow outDims
    }
  }
  pure (subReg, srcNorm)

/-- Check that every `(v, d)` in `(inIds, inDims)` lives at strided `.chw` subviews starting at
    `parentBase + 2 * wOff` with parent strides `(surfPlane outDims, surfRow outDims)` in
    `parentTgt ≠ .l2`, returning `allNormed`. -/
def checkZeroCopyWConcatSlices (loc : LiveLocMap) (outDims : TensorDims)
    (parentTgt : Machine.MemTarget) (parentBase : Nat) (taskId : Nat) :
    Nat → List ValueId → List TensorDims → Except String Bool
  | _, [], [] => .ok true
  | wOff, v :: vs, d :: ds => do
    let (reg, d', normed) ← requireSome (lookupLoc loc v)
      s!"DAG validator (task {taskId}): zero-copy wConcat input value {v} is not live"
    guardOk (decide (d' = d))
      s!"DAG validator (task {taskId}): zero-copy wConcat input value {v} dims mismatch"
    let expSub : Machine.MemRegion := {
      target := parentTgt
      port := {
        layout := .chw
        base := parentBase + 2 * wOff
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d reg expSub)
      s!"DAG validator (task {taskId}): zero-copy wConcat input value {v} region mismatch"
    let restNorm ← checkZeroCopyWConcatSlices loc outDims parentTgt parentBase taskId (wOff + d.w) vs ds
    pure (normed && restNorm)
  | _, _, _ => .error s!"DAG validator (task {taskId}): zero-copy wConcat input/dims length mismatch"

/-- Validate a zero-copy W-axis (`axis = 3`) `hwConcat` (0 tasks), returning `(parentReg, allNormed)`. -/
def validateDagZeroCopyWConcat (loc : LiveLocMap) (inIds : List ValueId)
    (inDims : List TensorDims) (outDims : TensorDims) (taskId : Nat) :
    Except String (Machine.MemRegion × Bool) := do
  match inIds, inDims with
  | v0 :: _, d0 :: _ =>
    let (reg0, d0', _) ← requireSome (lookupLoc loc v0)
      s!"DAG validator (task {taskId}): zero-copy wConcat input value {v0} is not live"
    guardOk (decide (d0' = d0))
      s!"DAG validator (task {taskId}): zero-copy wConcat first input dims mismatch"
    guardOk (reg0.port.layout == .chw)
      s!"DAG validator (task {taskId}): zero-copy wConcat parent must have CHW layout"
    guardOk (match reg0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): zero-copy wConcat parent cannot be L2-resident"
    let allNorm ← checkZeroCopyWConcatSlices loc outDims reg0.target reg0.port.base taskId 0 inIds inDims
    let parentReg : Machine.MemRegion := {
      target := reg0.target
      port := {
        layout := .chw
        base := reg0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    pure (parentReg, allNorm)
  | _, _ => .error s!"DAG validator (task {taskId}): zero-copy wConcat requires >= 2 inputs"

/-- Check that every `(v, d)` in `(inIds, inDims)` lives at contiguous `.chw` subviews
    starting at `parentBase + cOff * surfPlane outDims` in `parentTgt ≠ .l2`, returning `allNormed`. -/
def checkZeroCopyCConcatSlices (loc : LiveLocMap) (outDims : TensorDims)
    (parentTgt : Machine.MemTarget) (parentBase : Nat) (taskId : Nat) :
    Nat → List ValueId → List TensorDims → Except String Bool
  | _, [], [] => .ok true
  | cOff, v :: vs, d :: ds => do
    let (reg, d', normed) ← requireSome (lookupLoc loc v)
      s!"DAG validator (task {taskId}): zero-copy cConcat input value {v} is not live"
    guardOk (decide (d' = d))
      s!"DAG validator (task {taskId}): zero-copy cConcat input value {v} dims mismatch"
    let expSub : Machine.MemRegion := {
      target := parentTgt
      port := {
        layout := .chw
        base := parentBase + cOff * surfPlane outDims
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d reg expSub)
      s!"DAG validator (task {taskId}): zero-copy cConcat input value {v} region mismatch"
    let restNorm ← checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId (cOff + d.c) vs ds
    pure (normed && restNorm)
  | _, _, _ => .error s!"DAG validator (task {taskId}): zero-copy cConcat input/dims length mismatch"

/-- Validate a zero-copy `cConcat` (0 tasks), returning `(parentReg, allNormed)`. -/
def validateDagZeroCopyCConcat (loc : LiveLocMap) (inIds : List ValueId)
    (inDims : List TensorDims) (outDims : TensorDims) (taskId : Nat) :
    Except String (Machine.MemRegion × Bool) := do
  match inIds, inDims with
  | v0 :: _, d0 :: _ =>
    let (reg0, d0', _) ← requireSome (lookupLoc loc v0)
      s!"DAG validator (task {taskId}): zero-copy cConcat input value {v0} is not live"
    guardOk (decide (d0' = d0))
      s!"DAG validator (task {taskId}): zero-copy cConcat first input dims mismatch"
    guardOk (reg0.port.layout == .chw)
      s!"DAG validator (task {taskId}): zero-copy cConcat parent must have CHW layout"
    guardOk (match reg0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): zero-copy cConcat parent cannot be L2-resident"
    let allNorm ← checkZeroCopyCConcatSlices loc outDims reg0.target reg0.port.base taskId 0 inIds inDims
    let parentReg : Machine.MemRegion := {
      target := reg0.target
      port := {
        layout := .chw
        base := reg0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    pure (parentReg, allNorm)
  | _, _ => .error s!"DAG validator (task {taskId}): zero-copy cConcat requires >= 2 inputs"

/-- Validate the remaining `.neView` copy tasks of a materialized `cConcat` starting at `(taskId, cOff)`. -/
def validateDagMatCConcatRest (info : HwxInfo) (out0 : ValidatedSurface)
    (loc : LiveLocMap) (outDims : TensorDims) (dstTgt : Machine.MemTarget) (dstBase : Nat) :
    Nat → Nat → List ValueId → List TensorDims → List DecodedTask →
    Except String (Nat × List DecodedTask)
  | taskId, _, [], [], tasks => .ok (taskId, tasks)
  | taskId, cOff, v :: vs, d :: ds, task :: tasks => do
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc v)
      s!"DAG validator (task {taskId}): materialized cConcat input value {v} is not live"
    guardOk (decide (srcD = d))
      s!"DAG validator (task {taskId}): materialized cConcat input value {v} dims mismatch"
    guardOk srcNorm
      s!"DAG validator (task {taskId}): materialized cConcat requires neNorm-normalized input {v}"
    let (dst, stages) ← validateDagViewCopy info out0 task d srcReg taskId
    let expSubDst : Machine.MemRegion := {
      target := dstTgt
      port := {
        layout := .chw
        base := dstBase + cOff * surfPlane outDims
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d dst expSubDst)
      s!"DAG validator (task {taskId}): materialized cConcat slice destination mismatch"
    checkDisjointAll dst d taskId loc
    checkStageDisjointAll stages taskId loc
    validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase
      (taskId + 1) (cOff + d.c) vs ds tasks
  | taskId, _, _, _, _ =>
    .error s!"DAG validator (task {taskId}): materialized cConcat task count mismatch"

/-- Validate a materialized `cConcat` (`inIds.length` consecutive `.neView` copy tasks),
    returning `(dstParentReg, nextTaskId, remainingTasks)`. -/
def validateDagMatCConcat (info : HwxInfo) (out0 : ValidatedSurface)
    (loc : LiveLocMap) (inIds : List ValueId) (inDims : List TensorDims) (outDims : TensorDims)
    (taskId : Nat) (tasks : List DecodedTask) :
    Except String (Machine.MemRegion × Nat × List DecodedTask) := do
  match inIds, inDims, tasks with
  | v0 :: vs, d0 :: ds, task0 :: tasks0 =>
    let (srcReg0, srcD0, srcNorm0) ← requireSome (lookupLoc loc v0)
      s!"DAG validator (task {taskId}): materialized cConcat input value {v0} is not live"
    guardOk (decide (srcD0 = d0))
      s!"DAG validator (task {taskId}): materialized cConcat first input dims mismatch"
    guardOk srcNorm0
      s!"DAG validator (task {taskId}): materialized cConcat requires neNorm-normalized input {v0}"
    let (dst0, stages0) ← validateDagViewCopy info out0 task0 d0 srcReg0 taskId
    guardOk (dst0.port.layout == .chw)
      s!"DAG validator (task {taskId}): materialized cConcat destination must have CHW layout"
    guardOk (match dst0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): materialized cConcat destination cannot be L2-resident"
    let parentReg : Machine.MemRegion := {
      target := dst0.target
      port := {
        layout := .chw
        base := dst0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d0 dst0 parentReg)
      s!"DAG validator (task {taskId}): materialized cConcat first slice destination mismatch"
    checkDisjointAll dst0 d0 taskId loc
    checkStageDisjointAll stages0 taskId loc
    let (nextTaskId, restTasks) ← validateDagMatCConcatRest info out0 loc outDims
      dst0.target dst0.port.base (taskId + 1) d0.c vs ds tasks0
    pure (parentReg, nextTaskId, restTasks)
  | _, _, _ =>
    .error s!"DAG validator (task {taskId}): materialized cConcat requires >= 2 inputs and matching tasks"

/-- Validate the remaining `.neView` copy tasks of a materialized H/W-axis `hwConcat`
    starting at `(taskId, axOff)`. -/
def validateDagMatHwConcatRest (info : HwxInfo) (out0 : ValidatedSurface)
    (loc : LiveLocMap) (outDims : TensorDims) (axis : Nat)
    (dstTgt : Machine.MemTarget) (dstBase : Nat) :
    Nat → Nat → List ValueId → List TensorDims → List DecodedTask →
    Except String (Nat × List DecodedTask)
  | taskId, _, [], [], tasks => .ok (taskId, tasks)
  | taskId, axOff, v :: vs, d :: ds, task :: tasks => do
    let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc v)
      s!"DAG validator (task {taskId}): hwConcat input value {v} is not live"
    guardOk (decide (srcD = d))
      s!"DAG validator (task {taskId}): hwConcat input value {v} dims mismatch"
    guardOk srcNorm
      s!"DAG validator (task {taskId}): hwConcat requires neNorm-normalized input {v}"
    guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
      s!"DAG validator (task {taskId}): duplicate register write"
    guardOk (classifyTask task == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for hwConcat"
    let (dst, stages) ← validateDagNeViewCopy info out0 task.writes d srcReg taskId
    let expSubDst : Machine.MemRegion := {
      target := dstTgt
      port := {
        layout := .chw
        base := dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff)
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d dst expSubDst)
      s!"DAG validator (task {taskId}): hwConcat slice destination mismatch"
    checkDisjointAll dst d taskId loc
    checkStageDisjointAll stages taskId loc
    let step := if axis == 2 then d.h else d.w
    validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase
      (taskId + 1) (axOff + step) vs ds tasks
  | taskId, _, _, _, _ =>
    .error s!"DAG validator (task {taskId}): hwConcat task count mismatch"

/-- Validate a materialized H/W-axis `hwConcat` (`inIds.length` consecutive `.neView` copy tasks),
    returning `(dstParentReg, nextTaskId, remainingTasks)`. -/
def validateDagMatHwConcat (info : HwxInfo) (out0 : ValidatedSurface)
    (loc : LiveLocMap) (inIds : List ValueId) (inDims : List TensorDims) (outDims : TensorDims)
    (axis taskId : Nat) (tasks : List DecodedTask) :
    Except String (Machine.MemRegion × Nat × List DecodedTask) := do
  match inIds, inDims, tasks with
  | v0 :: vs, d0 :: ds, task0 :: tasks0 =>
    let (srcReg0, srcD0, srcNorm0) ← requireSome (lookupLoc loc v0)
      s!"DAG validator (task {taskId}): hwConcat input value {v0} is not live"
    guardOk (decide (srcD0 = d0))
      s!"DAG validator (task {taskId}): hwConcat first input dims mismatch"
    guardOk srcNorm0
      s!"DAG validator (task {taskId}): hwConcat requires neNorm-normalized input {v0}"
    guardOk (decide (task0.writes.map (·.byteAddr)).toList.Nodup)
      s!"DAG validator (task {taskId}): duplicate register write"
    guardOk (classifyTask task0 == .neView)
      s!"DAG validator (task {taskId}): expected NE view task for hwConcat"
    let (dst0, stages0) ← validateDagNeViewCopy info out0 task0.writes d0 srcReg0 taskId
    guardOk (dst0.port.layout == .chw)
      s!"DAG validator (task {taskId}): hwConcat destination must have CHW layout"
    guardOk (match dst0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): hwConcat destination cannot be L2-resident"
    let parentReg : Machine.MemRegion := {
      target := dst0.target
      port := {
        layout := .chw
        base := dst0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d0 dst0 parentReg)
      s!"DAG validator (task {taskId}): hwConcat first slice destination mismatch"
    checkDisjointAll parentReg outDims taskId loc
    checkDisjointAll dst0 d0 taskId loc
    checkStageDisjointAll stages0 taskId loc
    let step0 := if axis == 2 then d0.h else d0.w
    let (nextTaskId, restTasks) ← validateDagMatHwConcatRest info out0 loc outDims axis
      dst0.target dst0.port.base (taskId + 1) step0 vs ds tasks0
    pure (parentReg, nextTaskId, restTasks)
  | _, _, _ =>
    .error s!"DAG validator (task {taskId}): hwConcat requires >= 2 inputs and matching tasks"

/-- Collect `k ≥ 2` consecutive dense `.neConv` tasks contiguously partitioning `[0, outDims.c)`
    with exact weight and bias slices, checking each slice's destination and DMA L2 staging ranges
    disjoint from `baseLoc` and all earlier slices. Returns `(slices, nextTaskId, remTasks)` where
    each slice is `(dst, sliceOutDims, c0)`. -/
def collectSokConvSlices (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (inDims outDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (weights : Array UInt16) (bias? : Option (Array UInt16))
    (act : ConvActDesc) (srcReg : Machine.MemRegion) (baseLoc : LiveLocMap)
    (cOff taskId : Nat) (tasks : List DecodedTask)
    (acc : List (Machine.MemRegion × TensorDims × Nat)) (sliceLoc : LiveLocMap)
    (forbidOutputSurf : Bool := false) :
    Except String (List (Machine.MemRegion × TensorDims × Nat) × Nat × List DecodedTask) :=
  if cOff >= outDims.c then
    if cOff == outDims.c && acc.length >= 2 then
      .ok (acc.reverse, taskId, tasks)
    else
      .error s!"DAG validator (task {taskId}): SOK conv channel partition mismatch ({cOff} != {outDims.c}, slices={acc.length})"
  else match tasks with
    | [] =>
      .error s!"DAG validator (task {taskId}): ran out of tasks mid-SOK conv (cOff={cOff}/{outDims.c})"
    | task :: rest => do
      guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
        s!"DAG validator (task {taskId}): duplicate register write in SOK conv slice"
      guardOk (classifyTask task == .neConv)
        s!"DAG validator (task {taskId}): expected NE conv task for SOK slice"
      let (_, _, _, dc, _, _) ← Machine.decodeNeConvDims task.writes
      guardOk (dc > 0 && cOff + dc <= outDims.c)
        s!"DAG validator (task {taskId}): SOK conv slice Cout={dc} out of bounds at cOff={cOff}/{outDims.c}"
      let sliceOutDims : TensorDims := { outDims with c := dc }
      let taps := kh * kw
      let wStart := cOff * inDims.c * taps
      let wEnd := (cOff + dc) * inDims.c * taps
      let wSlice := weights.extract wStart wEnd
      let bSlice? := bias?.map fun b => b.extract cOff (cOff + dc)
      let (dst, stages) ← validateDagNeConv hwx info out0 totalTasks taskId task.writes
        inDims sliceOutDims kh kw sy sx pt pl false wSlice bSlice? act srcReg
      if forbidOutputSurf then
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): SOK conv slice output surface destination forbidden in this context"
      let allLive := sliceLoc ++ baseLoc
      checkDisjointAll dst sliceOutDims taskId allLive
      checkStageDisjointAll stages taskId allLive
      let nextSliceLoc := (0, dst, sliceOutDims, true) :: sliceLoc
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
        weights bias? act srcReg baseLoc
        (cOff + dc) (taskId + 1) rest ((dst, sliceOutDims, cOff) :: acc) nextSliceLoc
        (forbidOutputSurf := forbidOutputSurf)
termination_by tasks.length

/-- Slice a `QuantConvWeights` along output channels `[c0, c0 + dc)` for SOK validation,
    pinning an explicit `forcedBShift?` for integer formats. -/
def sliceQuantConvWeights (qWeights : QuantConvWeights) (c0 dc cin taps : Nat)
    (forcedBShift? : Option Nat) : QuantConvWeights :=
  match qWeights with
  | .pal wWidth pal codes =>
    .pal wWidth pal (codes.extract (c0 * cin * taps) ((c0 + dc) * cin * taps))
  | .int wKind codes storedScales scalePexp zeroPoints? _ =>
    let scSlice := if storedScales.size > 1 then storedScales.extract c0 (c0 + dc) else storedScales
    let zpSlice := zeroPoints?.map fun zps => zps.extract c0 (c0 + dc)
    .int wKind (codes.extract (c0 * cin * taps) ((c0 + dc) * cin * taps))
      scSlice scalePexp zpSlice forcedBShift?

/-- Collect `k ≥ 2` consecutive quantized `.neConvQuant` tasks contiguously partitioning
    `[0, outDims.c)` with exact sliced codes/scales/zero-points/folded-biases. -/
def collectSokQuantConvSlices (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (inDims outDims : TensorDims)
    (kh kw pt pl : Nat) (qWeights : QuantConvWeights) (bias? : Option (Array UInt16))
    (forcedBShift? : Option Nat) (act : ConvActDesc)
    (srcReg : Machine.MemRegion) (baseLoc : LiveLocMap)
    (cOff taskId : Nat) (tasks : List DecodedTask)
    (acc : List (Machine.MemRegion × TensorDims × Nat)) (sliceLoc : LiveLocMap)
    (forbidOutputSurf : Bool := false) :
    Except String (List (Machine.MemRegion × TensorDims × Nat) × Nat × List DecodedTask) :=
  if cOff >= outDims.c then
    if cOff == outDims.c && acc.length >= 2 then
      .ok (acc.reverse, taskId, tasks)
    else
      .error s!"DAG validator (task {taskId}): SOK quant conv channel partition mismatch ({cOff} != {outDims.c}, slices={acc.length})"
  else match tasks with
    | [] =>
      .error s!"DAG validator (task {taskId}): ran out of tasks mid-SOK quant conv (cOff={cOff}/{outDims.c})"
    | task :: rest => do
      guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
        s!"DAG validator (task {taskId}): duplicate register write in SOK quant conv slice"
      guardOk (classifyTask task == .neConv)
        s!"DAG validator (task {taskId}): expected NE conv task for SOK quant slice"
      let (_, _, _, dc, _, _) ← Machine.decodeNeConvDims task.writes
      guardOk (dc > 0 && cOff + dc <= outDims.c)
        s!"DAG validator (task {taskId}): SOK quant conv slice Cout={dc} out of bounds at cOff={cOff}/{outDims.c}"
      let sliceOutDims : TensorDims := { outDims with c := dc }
      let taps := kh * kw
      let qSlice := sliceQuantConvWeights qWeights cOff dc inDims.c taps forcedBShift?
      let bSlice? := bias?.map fun b => b.extract cOff (cOff + dc)
      let (dst, stages) ← validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
        inDims sliceOutDims kh kw pt pl qSlice bSlice? act srcReg
      if forbidOutputSurf then
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): SOK quant conv slice output surface destination forbidden in this context"
      let allLive := sliceLoc ++ baseLoc
      checkDisjointAll dst sliceOutDims taskId allLive
      checkStageDisjointAll stages taskId allLive
      let nextSliceLoc := (0, dst, sliceOutDims, true) :: sliceLoc
      collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl
        qWeights bias? forcedBShift? act srcReg baseLoc
        (cOff + dc) (taskId + 1) rest ((dst, sliceOutDims, cOff) :: acc) nextSliceLoc
        (forbidOutputSurf := forbidOutputSurf)
termination_by tasks.length

/-- Validate Pattern 1A (zero-copy SOK): all `k ≥ 2` slice convs wrote contiguously into `.chw`
    `parentReg` (`target ≠ .l2`, `base = parentBase + c0 * surfPlane outDims`), consuming 0 join tasks. -/
def checkSokZeroCopy (outDims : TensorDims) (taskId : Nat)
    (slices : List (Machine.MemRegion × TensorDims × Nat)) : Except String Machine.MemRegion := do
  match slices with
  | (dst0, d0, c0) :: rest =>
    guardOk (c0 == 0) s!"DAG validator (task {taskId}): SOK zero-copy first slice c0 != 0"
    guardOk (dst0.port.layout == .chw)
      s!"DAG validator (task {taskId}): SOK zero-copy destination must have CHW layout"
    guardOk (match dst0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): SOK zero-copy destination cannot be L2-resident"
    let parentReg : Machine.MemRegion := {
      target := dst0.target
      port := {
        layout := .chw
        base := dst0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d0 dst0 parentReg)
      s!"DAG validator (task {taskId}): SOK zero-copy slice 0 region mismatch"
    for (dstJ, dJ, cJ) in rest do
      let expJ : Machine.MemRegion := {
        target := dst0.target
        port := {
          layout := .chw
          base := dst0.port.base + cJ * surfPlane outDims
          chanStride := surfPlane outDims
          rowStride := surfRow outDims
        }
      }
      guardOk (memRegionEquiv dJ dstJ expJ)
        s!"DAG validator (task {taskId}): SOK zero-copy slice at c={cJ} region mismatch"
    pure parentReg
  | [] => .error s!"DAG validator (task {taskId}): empty SOK slices"

/-- Validate the remaining `.neView` copy tasks (`sok_concat`) of a Pattern 1B materialized SOK conv,
    enforcing disjointness against `baseLoc` and all remaining unread slices. -/
def validateSokMatCopiesRest (info : HwxInfo) (out0 : ValidatedSurface)
    (baseLoc : LiveLocMap) (outDims : TensorDims)
    (parentTgt : Machine.MemTarget) (parentBase : Nat)
    (taskId : Nat) (slices : List (Machine.MemRegion × TensorDims × Nat))
    (tasks : List DecodedTask) (forbidOutputSurf : Bool := false) :
    Except String (Nat × List DecodedTask) :=
  match slices, tasks with
  | [], tasks => .ok (taskId, tasks)
  | (srcReg, d, c0) :: restSlices, task :: restTasks => do
    let (dst, stages) ← validateDagViewCopy info out0 task d srcReg taskId
    if forbidOutputSurf then
      guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
        s!"DAG validator (task {taskId}): SOK materialized copy output surface destination forbidden in this context"
    let expDst : Machine.MemRegion := {
      target := parentTgt
      port := {
        layout := .chw
        base := parentBase + c0 * surfPlane outDims
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d dst expDst)
      s!"DAG validator (task {taskId}): SOK materialized copy destination mismatch at c={c0}"
    let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
    checkDisjointAll dst d taskId (unreadLoc ++ baseLoc)
    checkStageDisjointAll stages taskId (unreadLoc ++ baseLoc)
    validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase
      (taskId + 1) restSlices restTasks (forbidOutputSurf := forbidOutputSurf)
  | _, _ =>
    .error s!"DAG validator (task {taskId}): SOK materialized copy task count mismatch"

/-- Validate Pattern 1B (materialized SOK): `k ≥ 2` consecutive `.neView` copy tasks (`sok_concat`)
    copying intermediate slice regions into `.chw` `parentReg` (`target ≠ .l2`), with destinations
    and DMA L2 staging ranges disjoint from `baseLoc` and remaining unread slices. -/
def validateSokMatCopies (info : HwxInfo) (out0 : ValidatedSurface)
    (baseLoc : LiveLocMap) (outDims : TensorDims)
    (slices : List (Machine.MemRegion × TensorDims × Nat))
    (taskId : Nat) (tasks : List DecodedTask)
    (forbidOutputSurf : Bool := false) :
    Except String (Machine.MemRegion × Nat × List DecodedTask) :=
  match slices, tasks with
  | (srcReg0, d0, c0) :: restSlices, task0 :: restTasks => do
    guardOk (c0 == 0) s!"DAG validator (task {taskId}): SOK materialized copy 0 c0 != 0"
    let (dst0, stages0) ← validateDagViewCopy info out0 task0 d0 srcReg0 taskId
    if forbidOutputSurf then
      guardOk (match dst0.target with | .outputSurf _ _ => false | _ => true)
        s!"DAG validator (task {taskId}): SOK materialized copy output surface destination forbidden in this context"
    guardOk (dst0.port.layout == .chw)
      s!"DAG validator (task {taskId}): SOK materialized copy destination must have CHW layout"
    guardOk (match dst0.target with | .l2 => false | _ => true)
      s!"DAG validator (task {taskId}): SOK materialized copy destination cannot be L2-resident"
    let parentReg : Machine.MemRegion := {
      target := dst0.target
      port := {
        layout := .chw
        base := dst0.port.base
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    }
    guardOk (memRegionEquiv d0 dst0 parentReg)
      s!"DAG validator (task {taskId}): SOK materialized copy 0 destination mismatch"
    let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
    checkDisjointAll dst0 d0 taskId (unreadLoc ++ baseLoc)
    checkStageDisjointAll stages0 taskId (unreadLoc ++ baseLoc)
    let (nextTaskId, remTasks) ← validateSokMatCopiesRest info out0 baseLoc outDims
      dst0.target dst0.port.base (taskId + 1) restSlices restTasks (forbidOutputSurf := forbidOutputSurf)
    pure (parentReg, nextTaskId, remTasks)
  | _, _ =>
    .error s!"DAG validator (task {taskId}): SOK materialized copy requires slices and tasks"

/-- Collect a contiguous run of `S ≥ 2` `.neMatmul` row-slice nodes sharing `(aId, bId, heads, k,
    n, totalM, scaleBits)` partitioning `[0, totalM)` followed immediately by the matching
    `.matmulJoin` node, returning `(sliceSpecs, joinOutId, remNds)` where each slice spec is
    `(sliceOutId, m0, mi)`. -/
def splitMatmulSliceGroup (aId bId : ValueId) (heads k n totalM : Nat) (scaleBits : UInt16) :
    Nat → List (ValueId × Nat × Nat) → List DagAneNode →
    Option (List (ValueId × Nat × Nat) × ValueId × List DagAneNode)
  | expM0, acc, .neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' :: rest =>
    if aId' == aId && bId' == bId && heads' == heads && k' == k && n' == n &&
       totalM' == totalM && sc' == scaleBits && m0' == expM0 &&
       1 <= mi && mi <= 16 && expM0 + mi <= totalM then
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits
        (expM0 + mi) ((sOutId, m0', mi) :: acc) rest
    else none
  | expM0, acc, .matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs :: rest =>
    let slices := acc.reverse
    if expM0 == totalM && slices.length >= 2 &&
       jHeads == heads && jTotalM == totalM && jN == n &&
       jInIds == slices.map (·.1) && jSliceMs == slices.map (·.2.2) then
      some (slices, jOutId, rest)
    else none
  | _, _, _ => none

private theorem splitMatmulSliceGroup_lt (aId bId : ValueId) (heads k n totalM : Nat)
    (scaleBits : UInt16) :
    ∀ {expM0 : Nat} {acc : List (ValueId × Nat × Nat)} {nds remNds : List DagAneNode}
      {slices : List (ValueId × Nat × Nat)} {joinOutId : ValueId},
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits expM0 acc nds =
        some (slices, joinOutId, remNds) →
      remNds.length < nds.length
  | _, _, [], _, _, _, h => by simp [splitMatmulSliceGroup] at h
  | expM0, acc, nd :: rest, remNds, slices, joinOutId, h => by
    cases nd with
    | neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' =>
      unfold splitMatmulSliceGroup at h
      split at h
      · have hlt := splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits h
        simp only [List.length_cons]; omega
      · cases h
    | matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs =>
      unfold splitMatmulSliceGroup at h
      dsimp only at h
      split at h
      · cases h; simp only [List.length_cons]; omega
      · cases h
    | _ => simp [splitMatmulSliceGroup] at h

/-- Validate the remaining slices `1 .. S - 1` of a multi-slice `.neMatmul` group writing into
    shared DMA CHW `parentTgt` at `parentBase + m0 * rowBN`. -/
def validateMatmulSlicesRest (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (heads k n totalM : Nat) (scaleBits : UInt16) (aReg bReg : Machine.MemRegion)
    (loc : LiveLocMap) (parentTgt : Machine.MemTarget) (parentBase rowBN : Nat) :
    Nat → List (ValueId × Nat × Nat) → List DecodedTask →
    Except String (Nat × List DecodedTask)
  | taskId, [], tasks => .ok (taskId, tasks)
  | taskId, (_, m0, mi) :: restSlices, task :: restTasks => do
    guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
      s!"DAG validator (task {taskId}): duplicate register write in multi-slice neMatmul"
    guardOk (classifyTask task == .neMatmul)
      s!"DAG validator (task {taskId}): expected NE matmul task in multi-slice group"
    let (dst, stages) ← validateDagNeMatmulRaw info out0 totalTasks taskId task.writes
      heads mi k n m0 totalM scaleBits aReg bReg
    guardOk (!dst.isL2 && dst.target == parentTgt && dst.base == parentBase + m0 * rowBN &&
             (mi == 1 || dst.mStride == rowBN) && (heads == 1 || dst.nStride == totalM * rowBN))
      s!"DAG validator (task {taskId}): multi-slice neMatmul destination port/stride mismatch at m0={m0}"
    checkStageDisjointAll stages taskId loc
    validateMatmulSlicesRest info out0 totalTasks heads k n totalM scaleBits aReg bReg
      loc parentTgt parentBase rowBN (taskId + 1) restSlices restTasks
  | taskId, _ :: _, [] =>
    .error s!"DAG validator (task {taskId}): ran out of tasks in multi-slice neMatmul group"

/-- Validate all `S ≥ 2` consecutive `.neMatmul` tasks of a multi-slice group writing into one
    shared DMA CHW parent buffer `parentReg` (`target ≠ .l2`), returning
    `(parentReg, nextTaskId, remTasks)`. -/
def validateMatmulSlices (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (heads k n totalM : Nat) (scaleBits : UInt16) (aReg bReg : Machine.MemRegion)
    (loc : LiveLocMap) (taskId : Nat) (slices : List (ValueId × Nat × Nat))
    (tasks : List DecodedTask) (forbidOutputSurf : Bool := false) :
    Except String (Machine.MemRegion × Nat × List DecodedTask) :=
  match slices, tasks with
  | (_, m0, mi) :: restSlices, task0 :: restTasks => do
    guardOk (m0 == 0)
      s!"DAG validator (task {taskId}): multi-slice neMatmul first slice m0={m0} != 0"
    guardOk (decide (task0.writes.map (·.byteAddr)).toList.Nodup)
      s!"DAG validator (task {taskId}): duplicate register write in multi-slice neMatmul"
    guardOk (classifyTask task0 == .neMatmul)
      s!"DAG validator (task {taskId}): expected NE matmul task in multi-slice group"
    let (dst0, stages0) ← validateDagNeMatmulRaw info out0 totalTasks taskId task0.writes
      heads mi k n 0 totalM scaleBits aReg bReg
    guardOk (!dst0.isL2 && (match dst0.target with | .l2 => false | _ => true))
      s!"DAG validator (task {taskId}): multi-slice neMatmul destination cannot be L2-resident"
    if forbidOutputSurf then
      guardOk (match dst0.target with | .outputSurf _ _ => false | _ => true)
        s!"DAG validator (task {taskId}): multi-slice neMatmul output surface destination forbidden in this context"
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let rowBN := surfRow outDims
    guardOk ((mi == 1 || dst0.mStride == rowBN) && (heads == 1 || dst0.nStride == totalM * rowBN))
      s!"DAG validator (task {taskId}): multi-slice neMatmul slice 0 destination stride mismatch"
    let parentReg : Machine.MemRegion := {
      target := dst0.target
      port := { layout := .chw, base := dst0.base, chanStride := rowBN, rowStride := rowBN }
    }
    checkDisjointAll parentReg outDims taskId loc
    checkStageDisjointAll stages0 taskId loc
    let (nextTaskId, remTasks) ← validateMatmulSlicesRest info out0 totalTasks heads k n totalM
      scaleBits aReg bReg loc dst0.target dst0.base rowBN (taskId + 1) restSlices restTasks
    pure (parentReg, nextTaskId, remTasks)
  | _, _ =>
    .error s!"DAG validator (task {taskId}): multi-slice neMatmul requires >= 2 slices and matching tasks"

/-- Validate a sequence of `DagAneNode`s against a decoded task stream (supporting variable task
    counts for zero-copy/materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split
    dense `.neConv`, and multi-slice `.neMatmul` + `.matmulJoin` groups), invoking `finish` on
    the remaining tasks and live map after the last node. -/
def validateDagStepsWithCont {α : Type} (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (lastUse : ValueId → Nat)
    (finish : Nat → List DecodedTask → LiveLocMap → Except String α)
    (nodeIdx taskId : Nat) (nds : List DagAneNode) (tasks : List DecodedTask) (loc : LiveLocMap)
    (forbidOutputSurf : Bool := false) : Except String α :=
  match nds with
  | [] => finish taskId tasks loc
  | nd :: restNds =>
    match nd with
    | .cSlice inId outId inDims outDims cStart =>
      let matRes : Except String α := do
        let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
        guardOk srcNorm
          s!"DAG validator (task {taskId}): materialized cSlice requires neNorm-normalized input {inId}"
        match tasks with
        | task :: restTasks =>
          let (dst, stages) ← validateDagViewCopy info out0 task outDims subReg taskId
          if forbidOutputSurf then
            guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
              s!"DAG validator (task {taskId}): materialized cSlice output surface destination forbidden in this context"
          checkDisjointAll dst outDims taskId loc
          checkStageDisjointAll stages taskId loc
          let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds restTasks ((outId, dst, outDims, true) :: pruned)
            (forbidOutputSurf := forbidOutputSurf)
        | [] => .error s!"DAG validator (task {taskId}): missing task for materialized cSlice"
      match matRes with
      | .ok r => .ok r
      | .error _ => do
        let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) taskId restNds tasks ((outId, subReg, outDims, srcNorm) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
    | .cConcat inIds outId inDims outDims =>
      let zcRes : Except String α := do
        let (parentReg, allNorm) ← validateDagZeroCopyCConcat loc inIds inDims outDims taskId
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) taskId restNds tasks ((outId, parentReg, outDims, allNorm) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
      match zcRes with
      | .ok r => .ok r
      | .error _ => do
        let (parentReg, nextTaskId, restTasks) ←
          validateDagMatCConcat info out0 loc inIds inDims outDims taskId tasks
        if forbidOutputSurf then
          guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
            s!"DAG validator (task {taskId}): materialized cConcat output surface destination forbidden in this context"
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
    | .hwConcat inIds outId inDims outDims axis =>
      if axis == 3 then
        let zcRes : Except String α := do
          let (parentReg, allNorm) ← validateDagZeroCopyWConcat loc inIds inDims outDims taskId
          let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) taskId restNds tasks ((outId, parentReg, outDims, allNorm) :: pruned)
            (forbidOutputSurf := forbidOutputSurf)
        match zcRes with
        | .ok r => .ok r
        | .error _ => do
          let (parentReg, nextTaskId, restTasks) ←
            validateDagMatHwConcat info out0 loc inIds inDims outDims axis taskId tasks
          if forbidOutputSurf then
            guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
              s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
          let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned)
            (forbidOutputSurf := forbidOutputSurf)
      else do
        let (parentReg, nextTaskId, restTasks) ←
          validateDagMatHwConcat info out0 loc inIds inDims outDims axis taskId tasks
        if forbidOutputSurf then
          guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
            s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
    | .reshape inId outId inDims outDims applyNorm =>
      let zcRes : Except String α := do
        let (outReg, srcNorm) ← validateDagZeroCopyReshape loc inId inDims outDims applyNorm taskId
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) taskId restNds tasks ((outId, outReg, outDims, srcNorm) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
      match zcRes with
      | .ok r => .ok r
      | .error _ =>
        match tasks with
        | task :: restTasks => do
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
            (forbidOutputSurf := forbidOutputSurf)
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds restTasks loc'
            (forbidOutputSurf := forbidOutputSurf)
        | [] => .error s!"DAG validator (task {taskId}): missing task for materialized reshape"
    | .transpose inId outId inDims outDims perm =>
      match tasks with
      | task :: restTasks => do
        guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
          s!"DAG validator (task {taskId}): duplicate register write"
        let (srcReg, srcD, srcNorm) ← requireSome (lookupLoc loc inId)
          s!"DAG validator (task {taskId}): transpose input value {inId} is not live"
        guardOk (decide (srcD = inDims))
          s!"DAG validator (task {taskId}): transpose input value {inId} dims mismatch"
        guardOk srcNorm
          s!"DAG validator (task {taskId}): transpose requires neNorm-normalized input {inId}"
        guardOk (classifyTask task == .neView)
          s!"DAG validator (task {taskId}): expected NE view task for transpose"
        let (dst, stages) ← validateDagTranspose info out0 task.writes inDims outDims perm srcReg taskId
        if forbidOutputSurf then
          guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
            s!"DAG validator (task {taskId}): output surface destination forbidden in this context"
        checkStridedDisjointAll dst outDims taskId loc
        checkStageDisjointAll stages taskId loc
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) (taskId + 1) restNds restTasks ((outId, dst, outDims, true) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
      | [] => .error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}"
    | .slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
      let zcRes : Except String α := do
        let (subReg, srcNorm) ← validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep taskId
        let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) taskId restNds tasks ((outId, subReg, outDims, srcNorm) :: pruned)
          (forbidOutputSurf := forbidOutputSurf)
      match zcRes with
      | .ok r => .ok r
      | .error _ =>
        match tasks with
        | task :: restTasks => do
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
            (forbidOutputSurf := forbidOutputSurf)
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds restTasks loc'
            (forbidOutputSurf := forbidOutputSurf)
        | [] => .error s!"DAG validator (task {taskId}): missing task for materialized slice4D"
    | .neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false =>
      match tasks with
      | [] => .error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}"
      | task0 :: rest0 => do
        guardOk (classifyTask task0 == .neConv)
          s!"DAG validator (task {taskId}): expected NE conv task"
        let (_, _, _, dc0, _, _) ← Machine.decodeNeConvDims task0.writes
        if dc0 == outDims.c then
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task0 loc
            (forbidOutputSurf := forbidOutputSurf)
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds rest0 loc'
            (forbidOutputSurf := forbidOutputSurf)
        else
          let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
            s!"DAG validator (task {taskId}): SOK conv input value {inId} is not live"
          guardOk (decide (srcD = inDims))
            s!"DAG validator (task {taskId}): SOK conv input value {inId} dims mismatch"
          let (slices, afterConvId, afterConvTasks) ←
            collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
              weights bias? act srcReg loc 0 taskId tasks [] [] (forbidOutputSurf := forbidOutputSurf)
          let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
          let pat1ARes : Except String α := do
            let parentReg ← checkSokZeroCopy outDims taskId slices
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterConvId restNds afterConvTasks ((outId, parentReg, outDims, true) :: pruned)
              (forbidOutputSurf := forbidOutputSurf)
          match pat1ARes with
          | .ok r => .ok r
          | .error _ => do
            let (parentReg, afterJoinId, afterJoinTasks) ←
              validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks
                (forbidOutputSurf := forbidOutputSurf)
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterJoinId restNds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned)
              (forbidOutputSurf := forbidOutputSurf)
    | .neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
      match tasks with
      | [] => .error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}"
      | task0 :: rest0 => do
        guardOk (classifyTask task0 == .neConv)
          s!"DAG validator (task {taskId}): expected NE conv task for neConvQuant"
        let (_, _, _, dc0, _, _) ← Machine.decodeNeConvDims task0.writes
        if dc0 == outDims.c then
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task0 loc
            (forbidOutputSurf := forbidOutputSurf)
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds rest0 loc'
            (forbidOutputSurf := forbidOutputSurf)
        else
          let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
            s!"DAG validator (task {taskId}): SOK quant conv input value {inId} is not live"
          guardOk (decide (srcD = inDims))
            s!"DAG validator (task {taskId}): SOK quant conv input value {inId} dims mismatch"
          let forcedBShift? ← match qWeights, bias? with
            | .int _ _ storedScales scalePexp _ fbs?, some b =>
              let (bShift, _) ← Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs?
              pure (some bShift)
            | _, _ => pure none
          let (slices, afterConvId, afterConvTasks) ←
            collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl
              qWeights bias? forcedBShift? act srcReg loc 0 taskId tasks [] []
              (forbidOutputSurf := forbidOutputSurf)
          let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
          let pat1ARes : Except String α := do
            let parentReg ← checkSokZeroCopy outDims taskId slices
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterConvId restNds afterConvTasks ((outId, parentReg, outDims, true) :: pruned)
              (forbidOutputSurf := forbidOutputSurf)
          match pat1ARes with
          | .ok r => .ok r
          | .error _ => do
            let (parentReg, afterJoinId, afterJoinTasks) ←
              validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks
                (forbidOutputSurf := forbidOutputSurf)
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterJoinId restNds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned)
              (forbidOutputSurf := forbidOutputSurf)
    | .neMatmul aId bId _ heads m k n m0 totalM scaleBits =>
      if m == totalM && m0 == 0 then
        match tasks with
        | task :: restTasks => do
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
            (forbidOutputSurf := forbidOutputSurf)
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) restNds restTasks loc'
            (forbidOutputSurf := forbidOutputSurf)
        | [] => .error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}"
      else
        match hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 [] (nd :: restNds) with
        | none =>
          .error s!"DAG validator (task {taskId}): invalid multi-slice neMatmul/matmulJoin group at node {nodeIdx}"
        | some (slices, joinOutId, remNds) => do
          have _hlt : remNds.length < (nd :: restNds).length :=
            splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit
          let joinNodeIdx := nodeIdx + slices.length
          guardOk (slices.all fun s => lastUse s.1 == joinNodeIdx)
            s!"DAG validator (task {taskId}): multi-slice neMatmul intermediate slice escapes matmulJoin"
          let (aReg, aD, _) ← requireSome (lookupLoc loc aId)
            s!"DAG validator (task {taskId}): multi-slice neMatmul input A value {aId} is not live"
          let (bReg, bD, _) ← requireSome (lookupLoc loc bId)
            s!"DAG validator (task {taskId}): multi-slice neMatmul input B value {bId} is not live"
          guardOk (decide (aD = { c := heads * totalM, h := 1, w := k } ∧ bD = { c := heads * k, h := 1, w := n }))
            s!"DAG validator (task {taskId}): multi-slice neMatmul input dims mismatch"
          let (parentReg, nextTaskId, remTasks) ←
            validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg
              loc taskId slices tasks (forbidOutputSurf := forbidOutputSurf)
          let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
          let pruned := loc.filter fun e => lastUse e.1 > joinNodeIdx
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (joinNodeIdx + 1) nextTaskId remNds remTasks ((joinOutId, parentReg, outDims, true) :: pruned)
            (forbidOutputSurf := forbidOutputSurf)
    | .matmulJoin .. =>
      .error s!"DAG validator (task {taskId}): unexpected standalone matmulJoin at node {nodeIdx}"
    | _ =>
      match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
          (forbidOutputSurf := forbidOutputSurf)
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
          (nodeIdx + 1) (taskId + 1) restNds restTasks loc'
          (forbidOutputSurf := forbidOutputSurf)
      | [] => .error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}"
termination_by nds.length

-- ============================================================================
-- Multi-Output Packed-Surface Validator (`validateMultiDagHwx`)
-- ============================================================================

/-- Last node index that reads `v`, or `totalNodes` if `v` is one of `outputs` (keeping every
    logical output alive through the end of `desc.nodes`). -/
def lastUseOfMulti (nodes : List DagAneNode) (outputs : Array DagAneOutput)
    (totalNodes : Nat) (v : ValueId) : Nat :=
  if outputs.any (·.id == v) then totalNodes
  else
    let rec go (idx best : Nat) : List DagAneNode → Nat
      | [] => best
      | nd :: rest =>
        let best' := if nd.inIds.contains v then idx else best
        go (idx + 1) best' rest
    go 0 0 nodes

/-- Validate trailing packed multi-output stores (`oi = 0 .. K - 1`): each logical output `out_oi`
    either already resides at `outputSurfRegionAt out0 d slotOff` (0 tasks consumed) or is copied
    there by the next `.neView` copy task (`pack_out`, requiring `srcNorm = true` and disjointness
    against `loc` and all previously packed output slots). Zero tasks may remain afterwards. -/
def validatePackedOutputs (info : HwxInfo) (out0 : ValidatedSurface)
    (allOuts : Array DagAneOutput) :
    Nat → List DagAneOutput → Nat → List DecodedTask → LiveLocMap →
    List (Machine.MemRegion × TensorDims) → Except String Unit
  | _, [], taskId, tasks, _, _ =>
    guardOk tasks.isEmpty
      s!"multi-DAG validator (task {taskId}): trailing tasks after packing all outputs"
  | oi, outSpec :: restOuts, taskId, tasks, loc, packedSlots => do
    let d := outSpec.dims
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 d slotOff
    let (curReg, curDims, curNorm) ← requireSome (lookupLoc loc outSpec.id)
      s!"multi-DAG validator (output[{oi}]): output value {outSpec.id} missing from live map"
    guardOk (decide (curDims = d))
      s!"multi-DAG validator (output[{oi}]): dims {repr curDims} != expected {repr d}"
    let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
    let stillNeeded := restOuts.any (·.id == outSpec.id)
    if memRegionEquiv d curReg expReg then
      checkDisjointAll curReg d taskId packedLoc
      let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
      validatePackedOutputs info out0 allOuts (oi + 1) restOuts taskId tasks loc'
        ((expReg, d) :: packedSlots)
    else
      guardOk curNorm
        s!"multi-DAG validator (output[{oi}], task {taskId}): pack_out requires neNorm-normalized source {outSpec.id}"
      match tasks with
      | [] =>
        .error s!"multi-DAG validator (output[{oi}], task {taskId}): missing pack_out task for output {outSpec.id}"
      | task :: restTasks => do
        let (dst, stages) ← validateDagViewCopy info out0 task d curReg taskId
        guardOk (memRegionEquiv d dst expReg)
          s!"multi-DAG validator (output[{oi}], task {taskId}): pack_out destination does not match packed slot offset {slotOff}"
        checkDisjointAll dst d taskId (packedLoc ++ loc)
        checkStageDisjointAll stages taskId loc
        let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
        validatePackedOutputs info out0 allOuts (oi + 1) restOuts (taskId + 1) restTasks loc'
          ((expReg, d) :: packedSlots)

/-- Validate leading `unpack_in` `dmaView` identity copy tasks for every logical runtime input
    in `unpackedIds` (requiring `curNorm = true` and live-disjoint destination/staging buffers). -/
def validateUnpackInputs (info : HwxInfo) (out0 : ValidatedSurface) :
    List ValueId → Nat → List DecodedTask → LiveLocMap →
    Except String (Nat × List DecodedTask × LiveLocMap)
  | [], tid, tasks, loc => pure (tid, tasks, loc)
  | vid :: restVids, tid, tasks, loc => do
    let (curReg, d, curNorm) ← requireSome (lookupLoc loc vid)
      s!"multi-DAG validator (unpack_in, task {tid}): input value {vid} missing from live map"
    guardOk curNorm
      s!"multi-DAG validator (unpack_in, task {tid}): unpack_in requires neNorm-normalized input {vid}"
    match tasks with
    | [] =>
      .error s!"multi-DAG validator (unpack_in, task {tid}): missing unpack_in task for input {vid}"
    | task :: restTasks => do
      let (dst, stages) ← validateDagViewCopy info out0 task d curReg tid
      checkDisjointAll dst d tid loc
      checkStageDisjointAll stages tid loc
      let loc' := (vid, dst, d, true) :: loc.filter (fun e => e.1 != vid)
      validateUnpackInputs info out0 restVids (tid + 1) restTasks loc'

/-- Validate that `(hwx, info)` implements the multi-output (`K ≥ 1`) unstripped `AneProgram`
    DAG `prog`, supporting SOK channel-split dense convs, `cSlice`/`cConcat`, packed runtime inputs
    with leading `unpack_in` copies, and ABI v3 packed multi-output surfaces. -/
def validateMultiDagHwx (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false) : Except String Unit :=
  match extractMultiDagAne? prog with
  | none =>
    if strict then
      .error "multi-DAG validator (strict): AneProgram is outside the formally verified fp16 DAG subset"
    else
      .ok ()
  | some desc => do
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    guardOk (tasks.size >= 1) "multi-DAG validator: program has no tasks"
    let ins := info.surfaces.filter (·.direction == .input)
    let outs := info.surfaces.filter (·.direction == .output)
    guardOk (ins.size == physicalInputCount desc.inputs)
      s!"multi-DAG validator: expected {physicalInputCount desc.inputs} physical input surface(s), got {ins.size}"
    guardOk (outs.size == 1)
      s!"multi-DAG validator: expected 1 output surface, got {outs.size}"
    guardOk (decide (ins.map (·.sect.addr)).toList.Nodup)
      "multi-DAG validator: duplicate input surface VM address"
    guardOk (decide (outs.map (·.sect.addr)).toList.Nodup)
      "multi-DAG validator: duplicate output surface VM address"
    let out0 ← requireSome outs[0]? "multi-DAG validator: missing output surface 0"
    let totalPacked := packedOutTotalBytes desc.outputs
    if desc.outputs.size == 1 then
      guardOk (out0.span.toNat == totalPacked)
        s!"multi-DAG validator: single-output surface span {out0.span.toNat} != expected {totalPacked}"
    else
      guardOk (out0.span.toNat >= totalPacked)
        s!"multi-DAG validator: packed output surface span {out0.span.toNat} < required {totalPacked}"
    let plan := packRuntimeInputPlan desc.inputs.toList desc.nodes.toList
    let loc0 ← initDagLoc desc.needsInputNeNorm ins.toList desc.inputs.toList desc.nodes.toList
    let (startTid, remTasks0, loc1) ←
      validateUnpackInputs info out0 plan.unpackedInputIds 0 tasks.toList loc0
    let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
    validateDagStepsWithCont hwx info out0 tasks.size lastUse
      (fun tid remTasks locF =>
        validatePackedOutputs info out0 desc.outputs 0 desc.outputs.toList tid remTasks locF [])
      0 startTid desc.nodes.toList remTasks0 loc1

-- ============================================================================
-- Buffer Donation Safety & All-Pairs HB Validator (`validateDonationsHwxRaw`)
-- ============================================================================

/-- Find the index of `surf` inside `info.surfaces` by matching section VM address
    (matching `Vane.Verify.findSurfaceIndex`). -/
@[expose] def surfaceIndexOf (info : HwxInfo) (surf : ValidatedSurface) : Nat :=
  (info.surfaces.findIdx? fun s => s.sect.addr == surf.sect.addr).getD 0

/-- Validate buffer donation safety directly against the independently verified HWX footprints:
    - When both `aneIn.donations` and `machineDonations` are empty, returns `.ok ()`.
    - Otherwise enforces: single-output `MultiDagAneDesc`, exact donation list agreement,
      distinct in-bounds input/output indices, exact surface span & tensor dims match, and
      for EVERY `(inIdx, outIdx)` donation, EVERY reader `k` of `inSurf[inIdx]` and EVERY
      writer `i` of `outSurf[outIdx]` satisfies `k < i && reachB hbTbl k i`. -/
@[expose] def validateDonationsHwxRaw (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (machineDonations : Array (Nat × Nat)) : Except String Unit := do
  if aneIn.donations.isEmpty && machineDonations.isEmpty then
    return ()
  guardOk (machineDonations == aneIn.donations)
    s!"donation validator: machine donations {repr machineDonations} != input donations {repr aneIn.donations}"
  let desc ← requireSome (extractMultiDagAne? aneIn)
    "donation validator: AneProgram is outside the formally verified fp16 DAG subset"
  guardOk (!(packRuntimeInputPlan desc.inputs.toList desc.nodes.toList).isPacked)
    "donation validator: buffer donations are not supported when runtime inputs are packed"
  guardOk (desc.outputs.size == 1)
    s!"donation validator: buffer donations require single-output graph, got {desc.outputs.size} outputs"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  guardOk (ins.size == physicalInputCount desc.inputs && outs.size == 1)
    s!"donation validator: surface count mismatch (ins={ins.size}/{physicalInputCount desc.inputs}, outs={outs.size})"
  let out0 ← requireSome outs[0]? "donation validator: missing output surface 0"
  let out0Desc ← requireSome desc.outputs[0]? "donation validator: missing output descriptor 0"
  let inIdxs := aneIn.donations.toList.map Prod.fst
  let outIdxs := aneIn.donations.toList.map Prod.snd
  guardOk (decide inIdxs.Nodup) "donation validator: duplicate donated input surface index"
  guardOk (decide outIdxs.Nodup) "donation validator: duplicate donated output surface index"
  for (inIdx, outIdx) in aneIn.donations do
    guardOk (inIdx < desc.runtimeInputs.size && inIdx < ins.size && outIdx < outs.size)
      s!"donation validator: donation ({inIdx} -> {outIdx}) out of bounds or targets static constant surface"
    let inS ← requireSome ins[inIdx]? s!"donation validator: missing input surface {inIdx}"
    let inDesc ← requireSome desc.runtimeInputs[inIdx]? s!"donation validator: missing runtime input descriptor {inIdx}"
    guardOk (inS.span == out0.span)
      s!"donation validator: donation ({inIdx} -> {outIdx}) surface span mismatch ({inS.span} != {out0.span})"
    guardOk (inDesc.dims == out0Desc.dims)
      s!"donation validator: donation ({inIdx} -> {outIdx}) dims mismatch ({repr inDesc.dims} != {repr out0Desc.dims})"
  let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
  let (hbTbl, _) := buildHBReachTables fps
  for (inIdx, outIdx) in aneIn.donations do
    let inS ← requireSome ins[inIdx]? s!"donation validator: missing input surface {inIdx}"
    let outS ← requireSome outs[outIdx]? s!"donation validator: missing output surface {outIdx}"
    let inAllIdx := surfaceIndexOf info inS
    let outAllIdx := surfaceIndexOf info outS
    for k in [:fps.size] do
      let readsIn := fps[k]!.dramAccesses.any fun a =>
        match a.resource with
        | .surface idx _ => idx == inAllIdx && !a.isWrite
        | _ => false
      if readsIn then
        for i in [:fps.size] do
          let writesOut := fps[i]!.dramAccesses.any fun b =>
            match b.resource with
            | .surface idx _ => idx == outAllIdx && b.isWrite
            | _ => false
          if writesOut then
            guardOk (k < i && reachB hbTbl k i)
              s!"donation validator: unsafe BO aliasing ({inIdx} -> {outIdx}): reader task {k} does not happen-before writer task {i}"

-- ============================================================================
-- BAR 3 Scratch `depDist` Freshness Validator (`validateScratchDepDistFresh`)
-- ============================================================================

/-- Boolean freshness check for a single BAR 3 scratch read `b` of task `i` against every earlier
    overlapping `resDma` scratch writer `p < i`: requires `dist < i` and `p ≤ i - 1 - dist`
    for `src1Dma` and `src2Dma`. -/
def checkScratchReadDepDistFresh (fps : Array VerifiedTaskFootprint) (i : Nat)
    (b : VerifiedDramAccess) : Bool :=
  if b.resource != .scratch || b.isWrite then true
  else
    let ti := fps[i]!
    (List.range i).all fun p =>
      fps[p]!.dramAccesses.toList.all fun a =>
        if a.resource == .scratch && a.port == .resDma && a.isWrite &&
           vIntervalsOverlap a.lo a.hi b.lo b.hi then
          (if b.port == .src1Dma then
            ti.sync.src1DepDist < i && p <= i - 1 - ti.sync.src1DepDist
           else true) &&
          (if b.port == .src2Dma then
            ti.sync.src2DepDist < i && p <= i - 1 - ti.sync.src2DepDist
           else true)
        else true

/-- Boolean counterpart of `Vane.Spec.ConcurrentMachine.ScratchDepDistFresh`. -/
def checkAllScratchDepDistFresh (fps : Array VerifiedTaskFootprint) : Bool :=
  (List.range fps.size).all fun i =>
    fps[i]!.dramAccesses.toList.all fun b =>
      checkScratchReadDepDistFresh fps i b

/-- Diagnostic helper identifying the first stale BAR 3 scratch `depDist` violation. -/
def firstStaleScratchDepDistMsg (fps : Array VerifiedTaskFootprint) : String := Id.run do
  for i in [:fps.size] do
    let ti := fps[i]!
    for b in ti.dramAccesses do
      if b.resource == .scratch && !b.isWrite then
        for p in [:i] do
          for a in fps[p]!.dramAccesses do
            if a.resource == .scratch && a.port == .resDma && a.isWrite &&
               vIntervalsOverlap a.lo a.hi b.lo b.hi then
              if b.port == .src1Dma && !(ti.sync.src1DepDist < i && p <= i - 1 - ti.sync.src1DepDist) then
                return s!"scratch depDist validator: task {i} ({repr ti.kind}) src1Dma BAR 3 scratch [{b.lo}, {b.hi}) has stale src1DepDist={ti.sync.src1DepDist} vs overlapping writer task {p}"
              if b.port == .src2Dma && !(ti.sync.src2DepDist < i && p <= i - 1 - ti.sync.src2DepDist) then
                return s!"scratch depDist validator: task {i} ({repr ti.kind}) src2Dma BAR 3 scratch [{b.lo}, {b.hi}) has stale src2DepDist={ti.sync.src2DepDist} vs overlapping writer task {p}"
  return "scratch depDist validator: stale BAR 3 scratch depDist"

/-- Fail-closed validator verifying that every BAR 3 scratch read (`src1Dma` or `src2Dma`) across
    the independently verified task footprints carries a fresh `depDist` covering every earlier
    overlapping `resDma` scratch writer (`dist < i` and `p ≤ i - 1 - dist`). -/
def validateScratchDepDistFresh (hwx : ByteArray) (info : HwxInfo) : Except String Unit := do
  let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
  if checkAllScratchDepDistFresh fps then
    .ok ()
  else
    .error (firstStaleScratchDepDistMsg fps)

-- ============================================================================
-- BAR 3 Scratch-Kernel `neMatmul` `keepLive` Validator (`validateNeMatmulKeepLive`)
-- ============================================================================

/-- Fail-closed validator verifying that every `.neMatmul` task `i` whose kernel port reads BAR 3
    scratch sets `keepLive = 1` (bit 7 of `chunkSlotDyn`, `0x5520 + 4*s`) on EVERY enabled chunk
    slot whenever any later task `j > i` reads an overlapping BAR 3 scratch kernel range (or shares
    the same `extProducerTask = some p` and reads BAR 3 scratch `.kernel`, covering multi-slice
    matmuls over disjoint sub-ranges of the same scratch kernel buffer) before any intervening task
    `w` (`i < w < j`) writes an overlapping BAR 3 scratch range. -/
def validateNeMatmulKeepLive (hwx : ByteArray) (info : HwxInfo) : Except String Unit := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
  guardOk (tasks.size == fps.size)
    s!"neMatmul keepLive validator: decoded task count {tasks.size} != verified footprint count {fps.size}"
  for i in [:fps.size] do
    let ti := fps[i]!
    if ti.kind == .neMatmul then
      let iKern := ti.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel
      if !iKern.isEmpty then
        let mut laterReader? : Option Nat := none
        for j in [i + 1 : fps.size] do
          if laterReader?.isNone then
            let tj := fps[j]!
            let jKern := tj.dramAccesses.filter fun b => b.resource == .scratch && b.port == .kernel
            if !jKern.isEmpty then
              let overlaps := iKern.any fun a =>
                jKern.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
              let sameProd := ti.extProducerTask.isSome && tj.extProducerTask == ti.extProducerTask
              if overlaps || sameProd then
                let mut clobbered := false
                for w in [i + 1 : j] do
                  if !clobbered then
                    let tw := fps[w]!
                    let writesOverlapI := tw.dramAccesses.any fun c =>
                      c.resource == .scratch && c.isWrite &&
                      iKern.any fun a => vIntervalsOverlap c.lo c.hi a.lo a.hi
                    let writesOverlapJ := tw.dramAccesses.any fun c =>
                      c.resource == .scratch && c.isWrite &&
                      jKern.any fun b => vIntervalsOverlap c.lo c.hi b.lo b.hi
                    if writesOverlapI || (sameProd && writesOverlapJ) then
                      clobbered := true
                if !clobbered then
                  laterReader? := some j
        if let some j := laterReader? then
          let rawTask := tasks[i]!
          let mut enabledSlots : Nat := 0
          for s in [:16] do
            if let some sw := rawTask.writes.find? (·.byteAddr == regChunkSlot s) then
              let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
              if en == 1 then
                enabledSlots := enabledSlots + 1
                let kl ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
                guardOk (kl == 1)
                  s!"neMatmul keepLive validator: task {i} chunkSlot[{s}] ({toHex sw.value.toNat}) clears keepLive despite later scratch-kernel reader task {j}"
          guardOk (enabledSlots > 0)
            s!"neMatmul keepLive validator: task {i} has no enabled chunkSlotDyn registers"

end Vane.Backend.ValidateDag