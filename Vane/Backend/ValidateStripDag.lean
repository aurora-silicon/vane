module

public import Vane.Backend.Validate2DStripDag

@[expose] public section

/-!
# Translation validator for spatially H-stripped multi-task PE + NE Act + NE Conv DAG programs

Checks that an H-stripped (`stripAxis == 2`, `stripCount > 1`, `total == stripCount * nodes.size`)
HWX binary emitted by C2 `compileAneProgram` for a `DagAneProgram` decodes to `stripCount`
consecutive strip executions of the DAG's `M` nodes, each reading windowed input surface regions
`[inLo, inHi)`, propagating 3x3 vertical halo `[outLo - 1, outHi + 1)` with boundary `stripPadTop`,
forbidding intermediate nodes from writing `.outputSurf`, and writing disjoint horizontal row bands
`[y0, y1)` into output surface 0 via `outputStripSurfRegion`.

Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.ValidateStripDag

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
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag

/-- Immutable table of validated HWX input surfaces paired with their `DagAneInput` specs. -/
abbrev StripInputMap := List (ValueId × ValidatedSurface × TensorDims)

/-- Symbolic live region map for internal values produced within the current strip, recording
    `(valueId, region, strippedDims, fullH, rowLo, rowHi)`. -/
abbrev StripLiveLocMap := List (ValueId × Machine.MemRegion × TensorDims × Nat × Nat × Nat)

/-- Project `StripLiveLocMap` to `ValidateDag.LiveLocMap` for disjointness checks. -/
def stripLocToLiveLoc (loc : StripLiveLocMap) : LiveLocMap :=
  loc.map fun (v, reg, d, _, _, _) => (v, reg, d, false)

/-- Look up a graph input in `inMap`. -/
def lookupStripInput (inMap : StripInputMap) (v : ValueId) :
    Option (ValidatedSurface × TensorDims) :=
  match inMap with
  | [] => none
  | (k, s, d) :: rest => if k == v then some (s, d) else lookupStripInput rest v

/-- Look up an internal live value in `stripLoc`. -/
def lookupStripLoc (loc : StripLiveLocMap) (v : ValueId) :
    Option (Machine.MemRegion × TensorDims × Nat × Nat × Nat) :=
  match loc with
  | [] => none
  | (k, reg, d, fullH, lo, hi) :: rest =>
    if k == v then some (reg, d, fullH, lo, hi) else lookupStripLoc rest v

/-- Shift an internal live `MemRegion` down by `rowOff` rows (layout-independent: both `.chw`
    and `.hcw` advance by `rowOff * port.rowStride`). -/
def shiftRegionRows (reg : Machine.MemRegion) (rowOff : Nat) : Machine.MemRegion :=
  { reg with port := { reg.port with base := reg.port.base + rowOff * reg.port.rowStride } }

/-- Windowed `.chw` `MemRegion` reading rows `[rowOff, rowOff + stripH)` from a full input surface. -/
def inputStripSurfRegion (s : ValidatedSurface) (fullDims : TensorDims) (rowOff : Nat) :
    Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := rowOff * surfRow fullDims
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Validate input surfaces against `desc.inputs` (supports multi-scale inputs). -/
def initStripInputMap (hFull wFull : Nat) :
    List ValidatedSurface → List DagAneInput → Except String StripInputMap
  | [], [] => .ok []
  | s :: ss, inp :: inps => do
    guardOk (s.span.toNat == surfSpan inp.dims)
      s!"strip DAG validator: input surface '{s.shortName}' span {s.span.toNat} != expected {surfSpan inp.dims}"
    guardOk (inp.dims.h >= 1 && inp.dims.w >= 1)
      s!"strip DAG validator: input {inp.id} has empty spatial dims {inp.dims.h}x{inp.dims.w}"
    let rest ← initStripInputMap hFull wFull ss inps
    pure ((inp.id, s, inp.dims) :: rest)
  | _, _ => .error "strip DAG validator: input surface count mismatch"

/-- Check H-strip eligibility of a single `DagAneNode` and return its vertical halo radius (`0` or `1`).
    Supports multi-scale `conv2x2 s=2` valid downsampling and `phase_conv1x1 (hx, vy ∈ {1, 2})` upsampling. -/
def dagNodeStripRadius (_hFull _wFull : Nat) (nd : DagAneNode) : Except String Nat :=
  match nd with
  | .unary _ _ dims _ => do
    guardOk (dims.h >= 1 && dims.w >= 1)
      s!"strip DAG validator: unary node has empty spatial dims {dims.h}x{dims.w}"
    pure 0
  | .binary _ _ _ xDims zDims outDims _ _ => do
    guardOk (xDims.h == outDims.h && xDims.w == outDims.w &&
             zDims.h == outDims.h && zDims.w == outDims.w &&
             outDims.h >= 1 && outDims.w >= 1)
      s!"strip DAG validator: binary node spatial dims mismatch"
    pure 0
  | .neConv _ _ inDims outDims kh kw sy sx pt pl isDw _ _ _ hx vy edgePad => do
    guardOk (!edgePad)
      s!"strip DAG validator: neConv edgePad ineligible for H-strip"
    if kh == 1 && kw == 1 && sy == 1 && sx == 1 && pt == 0 && pl == 0 &&
       (hx == 1 || hx == 2) && (vy == 1 || vy == 2) &&
       outDims.h == inDims.h * vy && outDims.w == inDims.w * hx then
      pure 0
    else if kh == 3 && kw == 3 && sy == 1 && sx == 1 && pt == 1 && pl == 1 &&
            hx == 1 && vy == 1 && outDims.h == inDims.h && outDims.w == inDims.w then
      pure 1
    else if kh == 2 && kw == 2 && sy == 2 && sx == 2 && pt == 0 && pl == 0 &&
            hx == 1 && vy == 1 && !isDw &&
            inDims.h == 2 * outDims.h && inDims.w == 2 * outDims.w then
      pure 0
    else
      .error s!"strip DAG validator: neConv {kh}x{kw} s=({sy},{sx}) pad=({pt},{pl}) hv=({hx},{vy}) ineligible for H-strip"
  | .neConvQuant _ _ inDims outDims kh kw pt pl _ _ _ => do
    guardOk (inDims.h == outDims.h && inDims.w == outDims.w &&
             outDims.h >= 1 && outDims.w >= 1)
      s!"strip DAG validator: neConvQuant dims ineligible for H-strip"
    if kh == 1 && kw == 1 && pt == 0 && pl == 0 then
      pure 0
    else if kh == 3 && kw == 3 && pt == 1 && pl == 1 then
      pure 1
    else
      .error s!"strip DAG validator: neConvQuant {kh}x{kw} pad=({pt},{pl}) ineligible for H-strip"
  | .pePool .. => .error "strip DAG validator: pePool is not eligible for H-strip"
  | .nePool .. => .error "strip DAG validator: nePool is not eligible for H-strip"
  | .cSlice .. => .error "strip DAG validator: cSlice is not eligible for H-strip"
  | .cConcat .. => .error "strip DAG validator: cConcat is not eligible for H-strip"
  | .peReduce .. => .error "strip DAG validator: peReduce is not eligible for H-strip"
  | .neChannelReduce .. => .error "strip DAG validator: neChannelReduce is not eligible for H-strip"
  | .reshape .. => .error "strip DAG validator: reshape is not eligible for H-strip"
  | .transpose .. => .error "strip DAG validator: transpose is not eligible for H-strip"
  | .matmulTr .. => .error "strip DAG validator: matmulTr is not eligible for H-strip"
  | .neMatmul .. => .error "strip DAG validator: neMatmul is not eligible for H-strip"
  | .matmulJoin .. => .error "strip DAG validator: matmulJoin is not eligible for H-strip"
  | .constAnchor .. => .error "strip DAG validator: constAnchor is not eligible for H-strip"
  | .slice4D .. => .error "strip DAG validator: slice4D is not eligible for H-strip"
  | .hwConcat .. => .error "strip DAG validator: hwConcat is not eligible for H-strip"

/-- Check H-strip eligibility across all nodes in `desc.nodes` and collect their halo radii. -/
def collectStripRadii (hFull wFull : Nat) (nodes : Array DagAneNode) : Except String (Array Nat) := do
  let mut out : Array Nat := Array.mkEmpty nodes.size
  for nd in nodes do
    let r ← dagNodeStripRadius hFull wFull nd
    out := out.push r
  pure out

/-- Resolve the expected hardware `MemRegion` for an input `v` read at strip row band `[inLo, inHi)`.
    Graph inputs resolve to windowed input surface regions; internal values resolve from `stripLoc`
    and support contained sub-windows `[inLo, inHi) ⊆ [vLo, vHi)` via `shiftRegionRows`. -/
def resolveStripInput (inMap : StripInputMap) (stripLoc : StripLiveLocMap)
    (v : ValueId) (fullInDims expDims : TensorDims) (inLo inHi taskId : Nat) :
    Except String Machine.MemRegion :=
  match lookupStripInput inMap v with
  | some (surf, fullDims) => do
    guardOk (inLo < inHi && inHi <= fullDims.h && decide (fullDims = fullInDims) &&
             decide ({ fullDims with h := inHi - inLo } = expDims))
      s!"strip DAG validator (task {taskId}): graph input {v} stripped dims/bounds mismatch"
    pure (inputStripSurfRegion surf fullDims inLo)
  | none => do
    let (reg, d, vFullH, vLo, vHi) ← requireSome (lookupStripLoc stripLoc v)
      s!"strip DAG validator (task {taskId}): internal value {v} is not live"
    guardOk (vLo <= inLo && inLo < inHi && inHi <= vHi &&
             vFullH == fullInDims.h &&
             d.c == fullInDims.c && d.w == fullInDims.w &&
             decide ({ fullInDims with h := inHi - inLo } = expDims))
      s!"strip DAG validator (task {taskId}): internal value {v} interval/dims mismatch"
    pure (shiftRegionRows reg (inLo - vLo))

/-- Validate the op, registers, ports, LUT/kernel (if any), and DMA L2 staging ranges of one
    stripped `(nd, task)` pair at global `taskId`, returning `(dst, stages)`. -/
def validateStripNodeTask (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (inMap : StripInputMap) (_hFull _wFull totalTasks taskId : Nat)
    (nd : DagAneNode) (task : DecodedTask) (outLo outHi inLo inHi : Nat)
    (stripLoc : StripLiveLocMap) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  guardOk (outLo < outHi && outHi <= nd.outDims.h)
    s!"strip DAG validator (task {taskId}): invalid output interval [{outLo}, {outHi})"
  guardOk (inLo < inHi)
    s!"strip DAG validator (task {taskId}): invalid input interval [{inLo}, {inHi})"
  let ws := task.writes
  match nd with
  | .unary inId _ dims op =>
    guardOk (inLo == outLo && inHi == outHi)
      s!"strip DAG validator (task {taskId}): unary node spatial interval mismatch"
    let stripDims : TensorDims := { dims with h := outHi - outLo }
    let srcReg ← resolveStripInput inMap stripLoc inId dims stripDims inLo inHi taskId
    match op with
    | .peAbs =>
      guardOk (classifyTask task == .peOp)
        s!"strip DAG validator (task {taskId}): expected PE task for abs"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"strip DAG validator (task {taskId}): expected one-source PE mode"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"strip DAG validator (task {taskId}): unary abs task missing peOp register"
      guardOk (wOp.value == peOpAbsValue)
        s!"strip DAG validator (task {taskId}): expected peOp abs"
      validateDagOneSrc info out0 ws Machine.knownRegs false stripDims srcReg taskId
    | .peSquare =>
      guardOk (classifyTask task == .peOp)
        s!"strip DAG validator (task {taskId}): expected PE task for square"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"strip DAG validator (task {taskId}): expected one-source PE mode"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"strip DAG validator (task {taskId}): unary square task missing peOp register"
      guardOk (wOp.value == peOpSquareValue)
        s!"strip DAG validator (task {taskId}): expected peOp square"
      validateDagOneSrc info out0 ws Machine.knownRegs false stripDims srcReg taskId
    | .peChain inScale bias scale =>
      guardOk (classifyTask task == .peOp)
        s!"strip DAG validator (task {taskId}): expected PE task for chain"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"strip DAG validator (task {taskId}): expected one-source PE mode"
      requireNone (ws.find? (·.byteAddr == regPeOp)) fun _ =>
        s!"strip DAG validator (task {taskId}): chain task must not write peOp register"
      guardOk (inScale.isSome || bias.isSome || scale.isSome)
        s!"strip DAG validator (task {taskId}): chain task requires at least one constant"
      checkChainReg ws regPeInScale inScale "peInScale"
      checkChainReg ws regPeBias bias "peBias"
      checkChainReg ws regPeScale scale "peScale"
      validateDagOneSrc info out0 ws Machine.chainRegs false stripDims srcReg taskId
    | .neAct actOp =>
      if actOp == .copy && classifyTask task == .neView then
        validateDagNeViewCopy info out0 ws stripDims srcReg taskId
      else
        guardOk (classifyTask task == .neAct)
          s!"strip DAG validator (task {taskId}): expected standalone NE activation task"
        let dwWord ← Machine.reg ws regDwGroups "dwGroups"
        let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
        guardOk (perGroupIn == 1)
          s!"strip DAG validator (task {taskId}): expected dwGroups perGroupIn = 1"
        let neComWord ← Machine.reg ws regNeCommon "neCommon"
        let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
        let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
        guardOk (kind == 0 && wide3x3 == 0)
          s!"strip DAG validator (task {taskId}): expected neCommon kind=0, wide3x3=0"
        let neTileWord ← Machine.reg ws regNeTile "neTile"
        let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
        guardOk (ocg == 0)
          s!"strip DAG validator (task {taskId}): expected neTile ocg = 0"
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
            s!"strip DAG validator (task {taskId}): expected neOp (noShift=1, lut=0, relu={expRelu})"
          guardOk (scaleVal == fp16OneBits)
            s!"strip DAG validator (task {taskId}): expected neScale = 1.0"
          validateDagOneSrc info out0 ws Machine.neActRegs true stripDims srcReg taskId
        | some (expTbl, expPreScale, expShift?) =>
          guardOk (lut == 1 && relu == 0)
            s!"strip DAG validator (task {taskId}): expected neOp (lut=1, relu=0)"
          guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale)
            s!"strip DAG validator (task {taskId}): expected neScale = {toHex expPreScale.toNat}"
          let tbl ← Machine.decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
          guardOk (tbl == expTbl)
            s!"strip DAG validator (task {taskId}): decoded LUT mismatch"
          match expShift? with
          | none =>
            guardOk (noShift == 1)
              s!"strip DAG validator (task {taskId}): expected neOp noShift = 1"
            validateDagOneSrc info out0 ws Machine.neActLutRegs true stripDims srcReg taskId
          | some expShift =>
            guardOk (noShift == 0)
              s!"strip DAG validator (task {taskId}): expected neOp noShift = 0"
            let shiftEnWord ← Machine.reg ws regNeActShiftEn "neActShiftEn"
            let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
            guardOk (shiftEn == 1)
              s!"strip DAG validator (task {taskId}): expected neActShiftEn enable = 1"
            let sbWord ← Machine.reg ws regScalarBias "scalarBias"
            let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
            guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift)
              s!"strip DAG validator (task {taskId}): expected scalarBias = {toHex expShift.toNat}"
            validateDagOneSrc info out0 ws Machine.neActLutShiftRegs true stripDims srcReg taskId
  | .binary xId zId _ xDims zDims outDims binOp rev =>
    guardOk (xDims.h == outDims.h && xDims.w == outDims.w &&
             zDims.h == outDims.h && zDims.w == outDims.w &&
             inLo == outLo && inHi == outHi)
      s!"strip DAG validator (task {taskId}): binary node spatial dims/interval mismatch"
    let xStrip : TensorDims := { xDims with h := outHi - outLo }
    let zStrip : TensorDims := { zDims with h := outHi - outLo }
    let outStrip : TensorDims := { outDims with h := outHi - outLo }
    let xReg ← resolveStripInput inMap stripLoc xId xDims xStrip inLo inHi taskId
    let zReg ← resolveStripInput inMap stripLoc zId zDims zStrip inLo inHi taskId
    guardOk (classifyTask task == .peOp)
      s!"strip DAG validator (task {taskId}): expected PE task for binary op"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonTwoSrcValue)
      s!"strip DAG validator (task {taskId}): expected two-source PE mode"
    validateDagTwoSrc info out0 ws binOp rev xStrip zStrip outStrip xReg zReg taskId
  | .neConv inId _ inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    guardOk (!edgePad)
      s!"strip DAG validator (task {taskId}): neConv edgePad ineligible for H-strip"
    let is1x1Phase := kh == 1 && kw == 1 && sy == 1 && sx == 1 && pt == 0 && pl == 0 &&
      (hx == 1 || hx == 2) && (vy == 1 || vy == 2) &&
      outDims.h == inDims.h * vy && outDims.w == inDims.w * hx
    let is3x3 := kh == 3 && kw == 3 && sy == 1 && sx == 1 && pt == 1 && pl == 1 &&
      hx == 1 && vy == 1 && outDims.h == inDims.h && outDims.w == inDims.w
    let is2x2s2 := kh == 2 && kw == 2 && sy == 2 && sx == 2 && pt == 0 && pl == 0 &&
      hx == 1 && vy == 1 && !isDw &&
      inDims.h == 2 * outDims.h && inDims.w == 2 * outDims.w
    guardOk (is1x1Phase || is3x3 || is2x2s2)
      s!"strip DAG validator (task {taskId}): neConv {kh}x{kw} s=({sy},{sx}) pad=({pt},{pl}) hv=({hx},{vy}) ineligible for H-strip"
    let ivOk :=
      if is3x3 then
        decide ((inLo, inHi) = haloInBand inDims.h 1 outLo outHi)
      else if is2x2s2 then
        inLo == 2 * outLo && inHi == 2 * outHi
      else
        outLo % vy == 0 && outHi % vy == 0 && inLo == outLo / vy && inHi == outHi / vy
    guardOk ivOk
      s!"strip DAG validator (task {taskId}): neConv input band [{inLo},{inHi}) != expected for [{outLo},{outHi})"
    let stripInDims : TensorDims := { inDims with h := inHi - inLo }
    let stripOutDims : TensorDims := { outDims with h := outHi - outLo }
    let stripPt := if is3x3 then stripPadTop outLo else 0
    let srcReg ← resolveStripInput inMap stripLoc inId inDims stripInDims inLo inHi taskId
    guardOk (classifyTask task == .neConv)
      s!"strip DAG validator (task {taskId}): expected NE conv task"
    validateDagNeConv hwx info out0 totalTasks taskId ws stripInDims stripOutDims
      kh kw sy sx stripPt pl isDw weights bias? act srcReg hx vy false
  | .neConvQuant inId _ inDims outDims kh kw pt pl qWeights bias? act =>
    guardOk (inDims.h == outDims.h && inDims.w == outDims.w)
      s!"strip DAG validator (task {taskId}): neConvQuant dims ineligible for H-strip"
    let is1x1 := kh == 1 && kw == 1 && pt == 0 && pl == 0
    let is3x3 := kh == 3 && kw == 3 && pt == 1 && pl == 1
    guardOk (is1x1 || is3x3)
      s!"strip DAG validator (task {taskId}): neConvQuant {kh}x{kw} pad=({pt},{pl}) ineligible for H-strip"
    let rad := if is3x3 then 1 else 0
    guardOk (decide ((inLo, inHi) = haloInBand inDims.h rad outLo outHi))
      s!"strip DAG validator (task {taskId}): neConvQuant input halo [{inLo},{inHi}) != expected for [{outLo},{outHi})"
    let stripInDims : TensorDims := { inDims with h := inHi - inLo }
    let stripOutDims : TensorDims := { outDims with h := outHi - outLo }
    let stripPt := if is3x3 then stripPadTop outLo else 0
    let srcReg ← resolveStripInput inMap stripLoc inId inDims stripInDims inLo inHi taskId
    guardOk (classifyTask task == .neConv)
      s!"strip DAG validator (task {taskId}): expected NE conv task for neConvQuant"
    validateDagNeConvQuant hwx info out0 totalTasks taskId ws stripInDims stripOutDims
      kh kw stripPt pl qWeights bias? act srcReg
  | .pePool .. => .error s!"strip DAG validator (task {taskId}): pePool is not eligible for H-strip"
  | .nePool .. => .error s!"strip DAG validator (task {taskId}): nePool is not eligible for H-strip"
  | .cSlice .. => .error s!"strip DAG validator (task {taskId}): cSlice is not eligible for H-strip"
  | .cConcat .. => .error s!"strip DAG validator (task {taskId}): cConcat is not eligible for H-strip"
  | .peReduce .. => .error s!"strip DAG validator (task {taskId}): peReduce is not eligible for H-strip"
  | .neChannelReduce .. => .error s!"strip DAG validator (task {taskId}): neChannelReduce is not eligible for H-strip"
  | .reshape .. => .error s!"strip DAG validator (task {taskId}): reshape is not eligible for H-strip"
  | .transpose .. => .error s!"strip DAG validator (task {taskId}): transpose is not eligible for H-strip"
  | .matmulTr .. => .error s!"strip DAG validator (task {taskId}): matmulTr is not eligible for H-strip"
  | .neMatmul .. => .error s!"strip DAG validator (task {taskId}): neMatmul is not eligible for H-strip"
  | .matmulJoin .. => .error s!"strip DAG validator (task {taskId}): matmulJoin is not eligible for H-strip"
  | .constAnchor .. => .error s!"strip DAG validator (task {taskId}): constAnchor is not eligible for H-strip"
  | .slice4D .. => .error s!"strip DAG validator (task {taskId}): slice4D is not eligible for H-strip"
  | .hwConcat .. => .error s!"strip DAG validator (task {taskId}): hwConcat is not eligible for H-strip"

-- ============================================================================
-- Multi-Output Packed Spatial H-Strip Validator (`validateMultiStripDagHwx`)
-- ============================================================================

/-- Windowed `.chw` `MemRegion` writing rows `[rowOff, rowOff + stripH)` of a packed output
    at `byteOff` inside `s`. -/
def outputStripSurfRegionAt (s : ValidatedSurface) (fullDims : TensorDims)
    (byteOff rowOff : Nat) : Machine.MemRegion := {
  target := .outputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := byteOff + rowOff * surfRow fullDims
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Pure reverse-halo propagation over `desc.nodes` seeding ALL logical outputs in `desc.outputs`
    with row band `[y0, y1)`. Supports multi-scale `conv2x2 s=2`, `phase_conv1x1 (vy=2)`, and
    hull-merged internal residual skips. -/
def propagateMultiDagStripIntervals (desc : MultiDagAneDesc) (radii : Array Nat)
    (hFull y0 y1 : Nat) : Except String (Array (Nat × Nat) × Array (Nat × Nat)) := do
  let m := desc.nodes.size
  guardOk (radii.size == m) "multi-strip DAG validator: radii length mismatch"
  guardOk (y0 < y1 && y1 <= hFull)
    s!"multi-strip DAG validator: invalid strip row band [{y0}, {y1}) for H={hFull}"
  let mut reqOut : Array (Option (Nat × Nat)) := Array.replicate m none
  let mut isGraphOut : Array Bool := Array.replicate m false
  let mut reqIn : Array (Nat × Nat) := Array.replicate m (0, 0)
  for outSpec in desc.outputs do
    let mut found := false
    for ni in [:m] do
      if let some nd := desc.nodes[ni]? then
        if nd.outId == outSpec.id then
          reqOut := reqOut.set! ni (some (y0, y1))
          isGraphOut := isGraphOut.set! ni true
          found := true
    guardOk found s!"multi-strip DAG validator: output value {outSpec.id} not produced by any node"
  for step in [:m] do
    let u := m - 1 - step
    let some (lo0, hi0) := reqOut[u]!
      | throw s!"multi-strip DAG validator: node {u} unreachable from outputs"
    let some ndU := desc.nodes[u]?
      | throw s!"multi-strip DAG validator: missing node {u}"
    let outH := ndU.outDims.h
    let (lo, hi) ← match ndU with
      | .neConv _ _ _ _ 1 1 1 1 0 0 _ _ _ _ _ vy false =>
        if vy == 2 then
          if isGraphOut[u]! then
            guardOk (lo0 % 2 == 0 && hi0 % 2 == 0)
              s!"multi-strip DAG validator: phase-conv output band [{lo0}, {hi0}) must be 2-aligned"
            pure (lo0, hi0)
          else
            let lo' := (lo0 / 2) * 2
            let hi' := min outH (ceilDiv hi0 2 * 2)
            guardOk (lo' < hi' && hi' <= outH && lo' % 2 == 0 && hi' % 2 == 0)
              s!"multi-strip DAG validator: phase-conv node {u} cannot 2-align [{lo0}, {hi0}) in H={outH}"
            reqOut := reqOut.set! u (some (lo', hi'))
            pure (lo', hi')
        else
          pure (lo0, hi0)
      | _ => pure (lo0, hi0)
    guardOk (lo < hi && hi <= outH)
      s!"multi-strip DAG validator: invalid output interval [{lo}, {hi}) at node {u} (H={outH})"
    let rad := radii[u]!
    let (inLo, inHi) := match ndU with
      | .neConv _ _ _ _ 2 2 2 2 0 0 false _ _ _ 1 1 false => (2 * lo, 2 * hi)
      | .neConv _ _ _ _ 1 1 1 1 0 0 _ _ _ _ _ vy false => (lo / max 1 vy, hi / max 1 vy)
      | _ => haloInBand outH rad lo hi
    guardOk (inLo < inHi)
      s!"multi-strip DAG validator: empty input interval [{inLo}, {inHi}) at node {u}"
    reqIn := reqIn.set! u (inLo, inHi)
    for iv in ndU.inIds do
      if !(desc.inputs.any fun inp => inp.id == iv) then
        match desc.nodes.findIdx? (fun nd => nd.outId == iv) with
        | some prodIdx =>
          match reqOut[prodIdx]! with
          | none => reqOut := reqOut.set! prodIdx (some (inLo, inHi))
          | some (prevLo, prevHi) =>
            if isGraphOut[prodIdx]! then
              guardOk (prevLo <= inLo && inHi <= prevHi)
                s!"multi-strip DAG validator: consumer interval [{inLo}, {inHi}) outside graph output [{prevLo}, {prevHi}) on node {prodIdx}"
            else
              reqOut := reqOut.set! prodIdx (some (min prevLo inLo, max prevHi inHi))
        | none =>
          throw s!"multi-strip DAG validator: unknown input value {iv} on node {u}"
  let mut outIntervals : Array (Nat × Nat) := Array.mkEmpty m
  for u in [:m] do
    let some iv := reqOut[u]!
      | throw s!"multi-strip DAG validator: missing output interval on node {u}"
    outIntervals := outIntervals.push iv
  pure (outIntervals, reqIn)

/-- Last in-strip consumer node index for value `v` (`0` if never read by another node). -/
def lastInStripUseOf (nodes : List DagAneNode) (v : ValueId) : Nat :=
  let rec go (idx best : Nat) : List DagAneNode → Nat
    | [] => best
    | nd :: rest =>
      let best' := if nd.inIds.contains v then idx else best
      go (idx + 1) best' rest
  go 0 0 nodes

/-- Validate all nodes of one multi-output H-strip `[y0, y1)`:
    - Non-output nodes consume 1 task and must never write `.outputSurf`.
    - Each output node `nd.outId == outputs[oi].id` either writes directly to
      `outputStripSurfRegionAt out0 fullOutDims slotOff y0` (1 task), OR writes to L2/DRAM
      and is followed immediately by a `pack_out` `.neView` copy task copying `dst` into
      `outputStripSurfRegionAt out0 fullOutDims slotOff y0` (2 tasks), matching `MemoryPlan.lean`
      `insertAfter`. Returns `(nextTaskId, remainingTasks)`. -/
def validateMultiStripSteps (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (outputs : Array DagAneOutput) (inMap : StripInputMap) (lastUse : ValueId → Nat)
    (hFull wFull y0 y1 totalTasks : Nat) :
    Nat → Nat → List DagAneNode → List DecodedTask → List ((Nat × Nat) × (Nat × Nat)) →
    StripLiveLocMap → Except String (Nat × List DecodedTask)
  | taskId, _, [], tasks, [], _ => .ok (taskId, tasks)
  | taskId, localIdx, nd :: nds, task :: restTasks, ((outLo, outHi), (inLo, inHi)) :: ivs, stripLoc => do
    guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
      s!"multi-strip DAG validator (task {taskId}): duplicate register write"
    let (dst, stages) ← validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc
    let stripOutDims : TensorDims := { nd.outDims with h := outHi - outLo }
    let liveLoc := stripLocToLiveLoc stripLoc
    checkDisjointAll dst stripOutDims taskId liveLoc
    checkStageDisjointAll stages taskId liveLoc
    let prunedAfterNd := stripLoc.filter fun e => lastUse e.1 > localIdx
    match outputs.findIdx? (fun o => o.id == nd.outId) with
    | none =>
      guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
        s!"multi-strip DAG validator (task {taskId}): non-output node writes to output surface"
      let nextLoc := (nd.outId, dst, stripOutDims, nd.outDims.h, outLo, outHi) :: prunedAfterNd
      validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 totalTasks
        (taskId + 1) (localIdx + 1) nds restTasks ivs nextLoc
    | some oi =>
      let outSpec ← requireSome outputs[oi]?
        s!"multi-strip DAG validator (task {taskId}): missing output[{oi}]"
      let slotOff := packedOutOffset outputs oi
      let expOutReg := outputStripSurfRegionAt out0 outSpec.dims slotOff y0
      guardOk (outLo == y0 && outHi == y1 && nd.outDims.h == hFull)
        s!"multi-strip DAG validator (task {taskId}): output[{oi}] band [{outLo},{outHi}) != [{y0},{y1})"
      guardOk (decide (stripOutDims = { outSpec.dims with h := y1 - y0 }))
        s!"multi-strip DAG validator (task {taskId}): output[{oi}] stripped dims mismatch"
      if memRegionEquiv stripOutDims dst expOutReg then
        let nextLoc :=
          if lastUse nd.outId > localIdx then
            (nd.outId, dst, stripOutDims, nd.outDims.h, outLo, outHi) :: prunedAfterNd
          else prunedAfterNd
        validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 totalTasks
          (taskId + 1) (localIdx + 1) nds restTasks ivs nextLoc
      else
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
          s!"multi-strip DAG validator (task {taskId}): non-direct output[{oi}] writes to wrong output surface region"
        match restTasks with
        | [] =>
          .error s!"multi-strip DAG validator (task {taskId + 1}): missing pack_out task for output[{oi}]"
        | packTask :: restAfterPack => do
          let (packDst, packStages) ←
            validateDagViewCopy info out0 packTask stripOutDims dst (taskId + 1)
          guardOk (memRegionEquiv stripOutDims packDst expOutReg)
            s!"multi-strip DAG validator (task {taskId + 1}): pack_out for output[{oi}] region mismatch"
          let liveAfterNd := stripLocToLiveLoc prunedAfterNd
          checkDisjointAll packDst stripOutDims (taskId + 1) liveAfterNd
          checkStageDisjointAll packStages (taskId + 1) liveAfterNd
          let nextLoc :=
            if lastUse nd.outId > localIdx then
              (nd.outId, dst, stripOutDims, nd.outDims.h, outLo, outHi) :: prunedAfterNd
            else prunedAfterNd
          validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 totalTasks
            (taskId + 2) (localIdx + 1) nds restAfterPack ivs nextLoc
  | taskId, _, _, _, _, _ =>
    .error s!"multi-strip DAG validator (task {taskId}): strip task/node/interval mismatch"

/-- Validate all multi-output H-strips `s .. sCount - 1` sequentially over the task stream. -/
def validateMultiStripLoop (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (desc : MultiDagAneDesc) (radii : Array Nat) (inMap : StripInputMap)
    (lastUse : ValueId → Nat) (hFull wFull hOut sCount totalTasks : Nat)
    (s taskId : Nat) (tasks : List DecodedTask) : Except String Unit :=
  if s >= sCount then
    guardOk tasks.isEmpty
      s!"multi-strip DAG validator (task {taskId}): trailing tasks after final strip"
  else do
    let (y0, y1) := stripOutBand hFull hOut s
    guardOk (y0 < y1 && y1 <= hFull)
      s!"multi-strip DAG validator: invalid output band [{y0}, {y1}) for strip {s}"
    let (outIvs, inIvs) ← propagateMultiDagStripIntervals desc radii hFull y0 y1
    guardOk (outIvs.size == desc.nodes.size && inIvs.size == desc.nodes.size)
      s!"multi-strip DAG validator: interval length mismatch on strip {s}"
    let ivPairs := outIvs.toList.zip inIvs.toList
    let (nextTaskId, remTasks) ← validateMultiStripSteps hwx info out0 desc.outputs
      inMap lastUse hFull wFull y0 y1 totalTasks taskId 0
      desc.nodes.toList tasks ivPairs []
    validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
      (s + 1) nextTaskId remTasks
termination_by sCount - s

/-- Validate that `(hwx, info)` implements the multi-output (`K ≥ 1`) spatially H-stripped
    (`stripAxis = 2`, `stripCount > 1`) or 2D (`W × H`, `stripWidth > 0`) compilation of `aneIn`.
    Fails closed when `strict = true`. -/
def validateMultiStripDagHwx (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false) : Except String Unit :=
  if aneOut.stripWidth > 0 then
    Vane.Backend.Validate2DStripDag.validate2DStripDagHwx aneIn aneOut hwx info strict
  else
  match extractMultiDagAne? aneIn with
  | none =>
    if strict then
      .error "multi-strip DAG validator (strict): AneProgram is outside the formally verified fp16 DAG subset"
    else
      .ok ()
  | some desc => do
    guardOk desc.staticInputs.isEmpty
      "strip DAG validator: bundled static constant inputs are not supported in strip mode"
    guardOk (desc.inputs.size <= 3)
      "strip DAG validator: packed runtime inputs (> 3) are not supported in strip mode"
    guardOk (aneOut.stripAxis == 2)
      s!"multi-strip DAG validator: expected stripAxis=2, got {aneOut.stripAxis}"
    let sCount := aneOut.stripCount
    let hOut := aneOut.stripHeight
    guardOk (sCount > 1)
      s!"multi-strip DAG validator: expected stripCount > 1, got {sCount}"
    guardOk (hOut >= 1)
      s!"multi-strip DAG validator: expected stripHeight >= 1, got {hOut}"
    guardOk (decide (desc.outputs.toList.map (·.id)).Nodup)
      "multi-strip DAG validator: duplicate graph output ValueIds"
    let out0Spec ← requireSome desc.outputs[0]? "multi-strip DAG validator: missing output 0"
    let hFull := out0Spec.dims.h
    let wFull := out0Spec.dims.w
    guardOk (hFull > 1 && wFull >= 1)
      s!"multi-strip DAG validator: invalid full spatial dims {hFull}x{wFull}"
    for outSpec in desc.outputs do
      guardOk (outSpec.dims.h == hFull && outSpec.dims.w == wFull)
        s!"multi-strip DAG validator: output {outSpec.id} spatial dims {outSpec.dims.h}x{outSpec.dims.w} != {hFull}x{wFull}"
    guardOk (sCount == ceilDiv hFull hOut)
      s!"multi-strip DAG validator: stripCount {sCount} != ceilDiv {hFull} {hOut}"
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    guardOk (tasks.size >= 1) "multi-strip DAG validator: program has no tasks"
    let ins := info.surfaces.filter (·.direction == .input)
    let outs := info.surfaces.filter (·.direction == .output)
    guardOk (ins.size == desc.inputs.size)
      s!"multi-strip DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
    guardOk (outs.size == 1)
      s!"multi-strip DAG validator: expected 1 output surface, got {outs.size}"
    guardOk (decide (ins.map (·.sect.addr)).toList.Nodup)
      "multi-strip DAG validator: duplicate input surface VM address"
    guardOk (decide (outs.map (·.sect.addr)).toList.Nodup)
      "multi-strip DAG validator: duplicate output surface VM address"
    let out0 ← requireSome outs[0]? "multi-strip DAG validator: missing output surface 0"
    let totalPacked := packedOutTotalBytes desc.outputs
    if desc.outputs.size == 1 then
      guardOk (out0.span.toNat == totalPacked)
        s!"multi-strip DAG validator: output surface span {out0.span.toNat} != expected {totalPacked}"
    else
      guardOk (out0.span.toNat >= totalPacked)
        s!"multi-strip DAG validator: packed output surface span {out0.span.toNat} < required {totalPacked}"
    let inMap ← initStripInputMap hFull wFull ins.toList desc.inputs.toList
    let radii ← collectStripRadii hFull wFull desc.nodes
    let lastUse := lastInStripUseOf desc.nodes.toList
    validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount tasks.size
      0 0 tasks.toList

end Vane.Backend.ValidateStripDag
