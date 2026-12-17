module

public import Vane.Backend.Cascade
public import Vane.Backend.ValidateDag
public import Vane.Backend.ValidateNeAct

@[expose] public section

/-!
# Translation validator for 2D (`W × H`) spatially stripped multi-task DAG programs

Checks that a 2D-stripped (`stripAxis == 2`, `stripWidth > 0`, `stripCount == wCols * hStrips > 1`,
`total == stripCount * nodes.size`) HWX binary emitted by `compileAneProgram` for a single-output
`MultiDagAneDesc` decodes to `wCols × hStrips` consecutive 2D tile executions of the DAG's `M`
nodes:
- Each column `c ∈ [0, wCols)` owns disjoint output columns `[x0, x1) = stripOutBand wFull wStep c`
  (`wStep % 32 == 0`) and reads horizontal halo `[inX0, inX1)` (`inX0 % 32 == 0`) from input surfaces.
- Each row strip `s ∈ [0, hStrips)` owns disjoint output rows `[y0, y1) = stripOutBand hFull hOut s`
  and propagates vertical 3x3 halo `[inLo, inHi)` with boundary `stripPadTop`.
- Every intermediate node runs on full tile width `workW = inX1 - inX0`, shrinks its valid column
  range `[validColLo, validColHi)` by 1 on non-frame boundaries across each 3x3 conv (`pl = pr = 1`),
  and never writes to `.outputSurf`.
- The final radius-0 output node reads cropped `[x0, x1) ⊆ [validColLo, validColHi)` (via
  `l2CropRegion` at `colOff = x0 - inX0`, or `input2DSurfRegion` at `x0` for direct graph inputs)
  and writes disjoint 2D rectangle `[y0, y1) × [x0, x1)` into output surface 0 via
  `output2DSurfRegion`.

Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.Validate2DStripDag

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
abbrev Strip2DInputMap := List (ValueId × ValidatedSurface × TensorDims)

/-- Symbolic live region map for internal values produced within the current 2D tile, recording
    `(valueId, region, tileDims, rowLo, rowHi, validColLo, validColHi)`. -/
abbrev Strip2DLiveLocMap := List (ValueId × Machine.MemRegion × TensorDims × Nat × Nat × Nat × Nat)

/-- Project `Strip2DLiveLocMap` to `ValidateDag.LiveLocMap` for disjointness checks. -/
def strip2DLocToLiveLoc (loc : Strip2DLiveLocMap) : LiveLocMap :=
  loc.map fun (v, reg, d, _, _, _, _) => (v, reg, d, false)

/-- Look up a graph input in `inMap`. -/
def lookup2DStripInput (inMap : Strip2DInputMap) (v : ValueId) :
    Option (ValidatedSurface × TensorDims) :=
  match inMap with
  | [] => none
  | (k, s, d) :: rest => if k == v then some (s, d) else lookup2DStripInput rest v

/-- Look up an internal live value in `loc`. -/
def lookup2DStripLoc (loc : Strip2DLiveLocMap) (v : ValueId) :
    Option (Machine.MemRegion × TensorDims × Nat × Nat × Nat × Nat) :=
  match loc with
  | [] => none
  | (k, reg, d, rLo, rHi, cLo, cHi) :: rest =>
    if k == v then some (reg, d, rLo, rHi, cLo, cHi) else lookup2DStripLoc rest v

/-- Windowed `.chw` `MemRegion` reading 2D sub-rectangle at `(rowOff, colOff)` from a full input surface. -/
def input2DSurfRegion (s : ValidatedSurface) (fullDims : TensorDims) (rowOff colOff : Nat) :
    Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := rowOff * surfRow fullDims + 2 * colOff
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Windowed `.chw` `MemRegion` writing 2D sub-rectangle at `(rowOff, colOff)` into a full output surface. -/
def output2DSurfRegion (s : ValidatedSurface) (fullDims : TensorDims) (rowOff colOff : Nat) :
    Machine.MemRegion := {
  target := .outputSurf s.sect.addr s.span.toNat
  port := {
    layout := .chw
    base := rowOff * surfRow fullDims + 2 * colOff
    chanStride := surfPlane fullDims
    rowStride := surfRow fullDims
  }
}

/-- Horizontally cropped sub-window of an existing `MemRegion` starting at local column `colOff`. -/
def cropColRegion (reg : Machine.MemRegion) (colOff : Nat) : Machine.MemRegion := {
  reg with
  port := { reg.port with base := reg.port.base + 2 * colOff }
}

/-- Validate input surfaces against `desc.inputs` and check uniform frame `(hFull, wFull)`. -/
def init2DStripInputMap (hFull wFull : Nat) :
    List ValidatedSurface → List DagAneInput → Except String Strip2DInputMap
  | [], [] => .ok []
  | s :: ss, inp :: inps => do
    guardOk (s.span.toNat == surfSpan inp.dims)
      s!"2D strip DAG validator: input surface '{s.shortName}' span {s.span.toNat} != expected {surfSpan inp.dims}"
    guardOk (inp.dims.h == hFull && inp.dims.w == wFull)
      s!"2D strip DAG validator: input {inp.id} spatial dims {inp.dims.h}x{inp.dims.w} != {hFull}x{wFull}"
    let rest ← init2DStripInputMap hFull wFull ss inps
    pure ((inp.id, s, inp.dims) :: rest)
  | _, _ => .error "2D strip DAG validator: input surface count mismatch"

/-- Check 2D-strip eligibility of a single `DagAneNode` and return its spatial halo radius (`0` or `1`). -/
def dagNode2DStripRadius (hFull wFull : Nat) (nd : DagAneNode) : Except String Nat :=
  match nd with
  | .unary _ _ dims _ => do
    guardOk (dims.h == hFull && dims.w == wFull)
      s!"2D strip DAG validator: unary node spatial dims {dims.h}x{dims.w} != {hFull}x{wFull}"
    pure 0
  | .binary _ _ _ xDims zDims outDims _ _ => do
    guardOk (xDims.h == hFull && xDims.w == wFull &&
             zDims.h == hFull && zDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull)
      s!"2D strip DAG validator: binary node spatial dims mismatch ({hFull}x{wFull})"
    pure 0
  | .neConv _ _ inDims outDims kh kw sy sx pt pl _ _ _ _ hx vy edgePad => do
    guardOk (inDims.h == hFull && inDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull &&
             sy == 1 && sx == 1 && hx == 1 && vy == 1 && !edgePad)
      s!"2D strip DAG validator: neConv dims/stride ineligible for 2D strip"
    if kh == 1 && kw == 1 && pt == 0 && pl == 0 then
      pure 0
    else if kh == 3 && kw == 3 && pt == 1 && pl == 1 then
      pure 1
    else
      .error s!"2D strip DAG validator: neConv {kh}x{kw} pad=({pt},{pl}) ineligible for 2D strip"
  | .neConvQuant _ _ inDims outDims kh kw pt pl _ _ _ => do
    guardOk (inDims.h == hFull && inDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull)
      s!"2D strip DAG validator: neConvQuant dims ineligible for 2D strip"
    if kh == 1 && kw == 1 && pt == 0 && pl == 0 then
      pure 0
    else if kh == 3 && kw == 3 && pt == 1 && pl == 1 then
      pure 1
    else
      .error s!"2D strip DAG validator: neConvQuant {kh}x{kw} pad=({pt},{pl}) ineligible for 2D strip"
  | _ => .error "2D strip DAG validator: op is not eligible for 2D strip"

/-- Check 2D-strip eligibility across all nodes in `nodes` and collect their halo radii. -/
def collect2DStripRadii (hFull wFull : Nat) (nodes : Array DagAneNode) : Except String (Array Nat) := do
  let mut out : Array Nat := Array.mkEmpty nodes.size
  for nd in nodes do
    let r ← dagNode2DStripRadius hFull wFull nd
    out := out.push r
  pure out

/-- Pure reverse-halo propagation over `desc.nodes` for output row band `[y0, y1)` on `outId`. -/
def propagate2DDagStripIntervals (desc : MultiDagAneDesc) (outId : ValueId) (radii : Array Nat)
    (hFull y0 y1 : Nat) : Except String (Array (Nat × Nat) × Array (Nat × Nat)) := do
  let m := desc.nodes.size
  guardOk (radii.size == m) "2D strip DAG validator: radii length mismatch"
  guardOk (y0 < y1 && y1 <= hFull)
    s!"2D strip DAG validator: invalid strip row band [{y0}, {y1}) for H={hFull}"
  let mut reqOut : Array (Option (Nat × Nat)) := Array.replicate m none
  let mut reqIn : Array (Nat × Nat) := Array.replicate m (0, 0)
  let mut foundOut := false
  for ni in [:m] do
    if let some nd := desc.nodes[ni]? then
      if nd.outId == outId then
        reqOut := reqOut.set! ni (some (y0, y1))
        foundOut := true
  guardOk foundOut s!"2D strip DAG validator: output value {outId} not produced by any node"
  for step in [:m] do
    let u := m - 1 - step
    let some (lo, hi) := reqOut[u]!
      | throw s!"2D strip DAG validator: node {u} unreachable from output {outId}"
    let some ndU := desc.nodes[u]?
      | throw s!"2D strip DAG validator: missing node {u}"
    let rad := radii[u]!
    let (inLo, inHi) := haloInBand hFull rad lo hi
    guardOk (inLo < inHi && inHi <= hFull)
      s!"2D strip DAG validator: empty input interval [{inLo}, {inHi}) at node {u}"
    reqIn := reqIn.set! u (inLo, inHi)
    for iv in ndU.inIds do
      if !(desc.inputs.any fun inp => inp.id == iv) then
        match desc.nodes.findIdx? (fun nd => nd.outId == iv) with
        | some prodIdx =>
          match reqOut[prodIdx]! with
          | none => reqOut := reqOut.set! prodIdx (some (inLo, inHi))
          | some (prevLo, prevHi) =>
            guardOk (prevLo == inLo && prevHi == inHi)
              s!"2D strip DAG validator: skip-halo interval mismatch on node {prodIdx}"
        | none =>
          throw s!"2D strip DAG validator: unknown input value {iv} on node {u}"
  let mut outIntervals : Array (Nat × Nat) := Array.mkEmpty m
  for u in [:m] do
    let some iv := reqOut[u]!
      | throw s!"2D strip DAG validator: missing output interval on node {u}"
    outIntervals := outIntervals.push iv
  pure (outIntervals, reqIn)

/-- Resolve the expected hardware `MemRegion` and valid global column range `(validColLo, validColHi)`
    for input `v` read by a task in tile `(inX0, inX1)`.
    - When `isCroppedOut = false`: reads full tile columns `[inX0, inX1)` (`tileW = inX1 - inX0`).
    - When `isCroppedOut = true`: reads cropped output columns `[x0, x1)` (`outW = x1 - x0`),
      requiring internal values to have `validColLo <= x0` and `x1 <= validColHi` and cropping via
      `cropColRegion reg (x0 - inX0)`. -/
def resolve2DStripInput (inMap : Strip2DInputMap) (loc : Strip2DLiveLocMap)
    (v : ValueId) (expDims : TensorDims) (inLo inHi inX0 inX1 x0 x1 : Nat)
    (isCroppedOut : Bool) (taskId : Nat) :
    Except String (Machine.MemRegion × Nat × Nat) :=
  match lookup2DStripInput inMap v with
  | some (surf, fullDims) => do
    if isCroppedOut then
      guardOk (decide ({ fullDims with h := inHi - inLo, w := x1 - x0 } = expDims))
        s!"2D strip DAG validator (task {taskId}): cropped graph input {v} dims mismatch"
      pure (input2DSurfRegion surf fullDims inLo x0, x0, x1)
    else
      guardOk (decide ({ fullDims with h := inHi - inLo, w := inX1 - inX0 } = expDims))
        s!"2D strip DAG validator (task {taskId}): graph input {v} tile dims mismatch"
      pure (input2DSurfRegion surf fullDims inLo inX0, inX0, inX1)
  | none => do
    let (reg, d, vLo, vHi, cLo, cHi) ← requireSome (lookup2DStripLoc loc v)
      s!"2D strip DAG validator (task {taskId}): internal value {v} is not live"
    if isCroppedOut then
      guardOk (vLo == inLo && vHi == inHi &&
               d.c == expDims.c && d.h == expDims.h && d.w == inX1 - inX0 &&
               expDims.w == x1 - x0)
        s!"2D strip DAG validator (task {taskId}): cropped internal value {v} interval/dims mismatch"
      guardOk (inX0 <= cLo && cLo <= x0 && x0 < x1 && x1 <= cHi && cHi <= inX1)
        s!"2D strip DAG validator (task {taskId}): internal value {v} valid cols [{cLo},{cHi}) do not cover [{x0},{x1})"
      pure (cropColRegion reg (x0 - inX0), x0, x1)
    else
      guardOk (vLo == inLo && vHi == inHi && decide (d = expDims))
        s!"2D strip DAG validator (task {taskId}): internal value {v} interval/dims mismatch"
      pure (reg, cLo, cHi)

/-- Validate the op-specific registers and ports of a unary node on a 2D tile. -/
def validate2DStripUnaryOp (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (task : DecodedTask) (tileDims : TensorDims)
    (srcReg : Machine.MemRegion) (op : DagNodeOp) :
    Except String (Machine.MemRegion × List Machine.L2Range) :=
  let ws := task.writes
  match op with
  | .peAbs => do
    guardOk (classifyTask task == .peOp)
      s!"2D strip DAG validator (task {taskId}): expected PE task for abs"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonOneSrcValue)
      s!"2D strip DAG validator (task {taskId}): expected one-source PE mode"
    let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
      s!"2D strip DAG validator (task {taskId}): unary abs task missing peOp register"
    guardOk (wOp.value == peOpAbsValue)
      s!"2D strip DAG validator (task {taskId}): expected peOp abs"
    validateDagOneSrc info out0 ws Machine.knownRegs false tileDims srcReg taskId
  | .peSquare => do
    guardOk (classifyTask task == .peOp)
      s!"2D strip DAG validator (task {taskId}): expected PE task for square"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonOneSrcValue)
      s!"2D strip DAG validator (task {taskId}): expected one-source PE mode"
    let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
      s!"2D strip DAG validator (task {taskId}): unary square task missing peOp register"
    guardOk (wOp.value == peOpSquareValue)
      s!"2D strip DAG validator (task {taskId}): expected peOp square"
    validateDagOneSrc info out0 ws Machine.knownRegs false tileDims srcReg taskId
  | .peChain inScale bias scale => do
    guardOk (classifyTask task == .peOp)
      s!"2D strip DAG validator (task {taskId}): expected PE task for chain"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonOneSrcValue)
      s!"2D strip DAG validator (task {taskId}): expected one-source PE mode"
    requireNone (ws.find? (·.byteAddr == regPeOp)) fun _ =>
      s!"2D strip DAG validator (task {taskId}): chain task must not write peOp register"
    guardOk (inScale.isSome || bias.isSome || scale.isSome)
      s!"2D strip DAG validator (task {taskId}): chain task requires at least one constant"
    checkChainReg ws regPeInScale inScale "peInScale"
    checkChainReg ws regPeBias bias "peBias"
    checkChainReg ws regPeScale scale "peScale"
    validateDagOneSrc info out0 ws Machine.chainRegs false tileDims srcReg taskId
  | .neAct actOp =>
    if actOp == .copy && classifyTask task == .neView then
      validateDagNeViewCopy info out0 ws tileDims srcReg taskId
    else do
      guardOk (classifyTask task == .neAct)
        s!"2D strip DAG validator (task {taskId}): expected standalone NE activation task"
      let dwWord ← Machine.reg ws regDwGroups "dwGroups"
      let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
      guardOk (perGroupIn == 1)
        s!"2D strip DAG validator (task {taskId}): expected dwGroups perGroupIn = 1"
      let neComWord ← Machine.reg ws regNeCommon "neCommon"
      let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
      let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
      guardOk (kind == 0 && wide3x3 == 0)
        s!"2D strip DAG validator (task {taskId}): expected neCommon kind=0, wide3x3=0"
      let neTileWord ← Machine.reg ws regNeTile "neTile"
      let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
      guardOk (ocg == 0)
        s!"2D strip DAG validator (task {taskId}): expected neTile ocg = 0"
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
          s!"2D strip DAG validator (task {taskId}): expected neOp (noShift=1, lut=0, relu={expRelu})"
        guardOk (scaleVal == fp16OneBits)
          s!"2D strip DAG validator (task {taskId}): expected neScale = 1.0"
        validateDagOneSrc info out0 ws Machine.neActRegs true tileDims srcReg taskId
      | some (expTbl, expPreScale, expShift?) =>
        guardOk (lut == 1 && relu == 0)
          s!"2D strip DAG validator (task {taskId}): expected neOp (lut=1, relu=0)"
        guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale)
          s!"2D strip DAG validator (task {taskId}): expected neScale = {toHex expPreScale.toNat}"
        let tbl ← Machine.decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
        guardOk (tbl == expTbl)
          s!"2D strip DAG validator (task {taskId}): decoded LUT mismatch"
        match expShift? with
        | none =>
          guardOk (noShift == 1)
            s!"2D strip DAG validator (task {taskId}): expected neOp noShift = 1"
          validateDagOneSrc info out0 ws Machine.neActLutRegs true tileDims srcReg taskId
        | some expShift =>
          guardOk (noShift == 0)
            s!"2D strip DAG validator (task {taskId}): expected neOp noShift = 0"
          let shiftEnWord ← Machine.reg ws regNeActShiftEn "neActShiftEn"
          let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
          guardOk (shiftEn == 1)
            s!"2D strip DAG validator (task {taskId}): expected neActShiftEn enable = 1"
          let sbWord ← Machine.reg ws regScalarBias "scalarBias"
          let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
          guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift)
            s!"2D strip DAG validator (task {taskId}): expected scalarBias = {toHex expShift.toNat}"
          validateDagOneSrc info out0 ws Machine.neActLutShiftRegs true tileDims srcReg taskId

/-- Validate one 2D-stripped `(nd, task)` pair at global `taskId`, returning
    `(dst, stages, validColLo, validColHi)`. -/
def validate2DStripNodeTask (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (inMap : Strip2DInputMap) (hFull wFull inX0 inX1 x0 x1 totalTasks taskId : Nat)
    (isCroppedOut : Bool) (nd : DagAneNode) (task : DecodedTask) (outLo outHi inLo inHi : Nat)
    (loc : Strip2DLiveLocMap) :
    Except String (Machine.MemRegion × List Machine.L2Range × Nat × Nat) := do
  guardOk (outLo < outHi && outHi <= hFull)
    s!"2D strip DAG validator (task {taskId}): invalid output row interval [{outLo}, {outHi})"
  guardOk (inLo < inHi && inHi <= hFull)
    s!"2D strip DAG validator (task {taskId}): invalid input row interval [{inLo}, {inHi})"
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  let ws := task.writes
  match nd with
  | .unary inId _ dims op =>
    guardOk (dims.h == hFull && dims.w == wFull && inLo == outLo && inHi == outHi)
      s!"2D strip DAG validator (task {taskId}): unary node spatial dims/interval mismatch"
    let tileDims : TensorDims := { dims with h := outHi - outLo, w := tileW }
    let (srcReg, cLo, cHi) ← resolve2DStripInput inMap loc inId tileDims inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId
    let (dst, stages) ← validate2DStripUnaryOp hwx info out0 totalTasks taskId task tileDims srcReg op
    pure (dst, stages, cLo, cHi)
  | .binary xId zId _ xDims zDims outDims binOp rev =>
    guardOk (xDims.h == hFull && xDims.w == wFull &&
             zDims.h == hFull && zDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull &&
             inLo == outLo && inHi == outHi)
      s!"2D strip DAG validator (task {taskId}): binary node spatial dims/interval mismatch"
    let xTile : TensorDims := { xDims with h := outHi - outLo, w := tileW }
    let zTile : TensorDims := { zDims with h := outHi - outLo, w := tileW }
    let outTile : TensorDims := { outDims with h := outHi - outLo, w := tileW }
    let (xReg, cLo1, cHi1) ← resolve2DStripInput inMap loc xId xTile inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId
    let (zReg, cLo2, cHi2) ← resolve2DStripInput inMap loc zId zTile inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId
    let cLo := max cLo1 cLo2
    let cHi := min cHi1 cHi2
    guardOk (cLo < cHi && cHi <= wFull)
      s!"2D strip DAG validator (task {taskId}): empty intersected valid col range [{cLo},{cHi})"
    guardOk (classifyTask task == .peOp)
      s!"2D strip DAG validator (task {taskId}): expected PE task for binary op"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonTwoSrcValue)
      s!"2D strip DAG validator (task {taskId}): expected two-source PE mode"
    let (dst, stages) ← validateDagTwoSrc info out0 ws binOp rev xTile zTile outTile xReg zReg taskId
    pure (dst, stages, cLo, cHi)
  | .neConv inId _ inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    guardOk (inDims.h == hFull && inDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull &&
             sy == 1 && sx == 1 && hx == 1 && vy == 1 && !edgePad)
      s!"2D strip DAG validator (task {taskId}): neConv dims/stride ineligible for 2D strip"
    let is1x1 := kh == 1 && kw == 1 && pt == 0 && pl == 0
    let is3x3 := kh == 3 && kw == 3 && pt == 1 && pl == 1
    guardOk (is1x1 || (is3x3 && !isCroppedOut))
      s!"2D strip DAG validator (task {taskId}): neConv {kh}x{kw} pad=({pt},{pl}) ineligible (isCroppedOut={isCroppedOut})"
    let rad := if is3x3 then 1 else 0
    guardOk (decide ((inLo, inHi) = haloInBand hFull rad outLo outHi))
      s!"2D strip DAG validator (task {taskId}): neConv input halo [{inLo},{inHi}) != expected for [{outLo},{outHi})"
    let tileInDims : TensorDims := { inDims with h := inHi - inLo, w := tileW }
    let tileOutDims : TensorDims := { outDims with h := outHi - outLo, w := tileW }
    let stripPt := if is3x3 then stripPadTop outLo else 0
    let (srcReg, cLo, cHi) ← resolve2DStripInput inMap loc inId tileInDims inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId
    guardOk (classifyTask task == .neConv)
      s!"2D strip DAG validator (task {taskId}): expected NE conv task"
    let (dst, stages) ← validateDagNeConv hwx info out0 totalTasks taskId ws tileInDims tileOutDims
      kh kw 1 1 stripPt pl isDw weights bias? act srcReg
    if is3x3 then
      let nextCLo := if cLo == 0 then 0 else cLo + 1
      let nextCHi := if cHi == wFull then wFull else cHi - 1
      guardOk (nextCLo < nextCHi && nextCHi <= wFull)
        s!"2D strip DAG validator (task {taskId}): 3x3 conv exhausted valid col range [{cLo},{cHi})"
      pure (dst, stages, nextCLo, nextCHi)
    else
      pure (dst, stages, cLo, cHi)
  | .neConvQuant inId _ inDims outDims kh kw pt pl qWeights bias? act =>
    guardOk (inDims.h == hFull && inDims.w == wFull &&
             outDims.h == hFull && outDims.w == wFull)
      s!"2D strip DAG validator (task {taskId}): neConvQuant dims ineligible for 2D strip"
    let is1x1 := kh == 1 && kw == 1 && pt == 0 && pl == 0
    let is3x3 := kh == 3 && kw == 3 && pt == 1 && pl == 1
    guardOk (is1x1 || (is3x3 && !isCroppedOut))
      s!"2D strip DAG validator (task {taskId}): neConvQuant {kh}x{kw} pad=({pt},{pl}) ineligible (isCroppedOut={isCroppedOut})"
    let rad := if is3x3 then 1 else 0
    guardOk (decide ((inLo, inHi) = haloInBand hFull rad outLo outHi))
      s!"2D strip DAG validator (task {taskId}): neConvQuant input halo [{inLo},{inHi}) != expected for [{outLo},{outHi})"
    let tileInDims : TensorDims := { inDims with h := inHi - inLo, w := tileW }
    let tileOutDims : TensorDims := { outDims with h := outHi - outLo, w := tileW }
    let stripPt := if is3x3 then stripPadTop outLo else 0
    let (srcReg, cLo, cHi) ← resolve2DStripInput inMap loc inId tileInDims inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId
    guardOk (classifyTask task == .neConv)
      s!"2D strip DAG validator (task {taskId}): expected NE conv task for neConvQuant"
    let (dst, stages) ← validateDagNeConvQuant hwx info out0 totalTasks taskId ws tileInDims tileOutDims
      kh kw stripPt pl qWeights bias? act srcReg
    if is3x3 then
      let nextCLo := if cLo == 0 then 0 else cLo + 1
      let nextCHi := if cHi == wFull then wFull else cHi - 1
      guardOk (nextCLo < nextCHi && nextCHi <= wFull)
        s!"2D strip DAG validator (task {taskId}): 3x3 quant conv exhausted valid col range [{cLo},{cHi})"
      pure (dst, stages, nextCLo, nextCHi)
    else
      pure (dst, stages, cLo, cHi)
  | _ => .error s!"2D strip DAG validator (task {taskId}): op is not eligible for 2D strip"

/-- Validate one 2D-stripped `(nd, task)` step at global `taskId` and local index `localIdx`. -/
def validate2DStripStep (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (descOutId : ValueId) (fullOutDims : TensorDims)
    (inMap : Strip2DInputMap) (lastUse : ValueId → Nat)
    (hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx : Nat)
    (nd : DagAneNode) (task : DecodedTask) (outLo outHi inLo inHi : Nat)
    (loc : Strip2DLiveLocMap) : Except String Strip2DLiveLocMap := do
  guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
    s!"2D strip DAG validator (task {taskId}): duplicate register write"
  let isOut := nd.outId == descOutId
  let (dst, stages, cLo, cHi) ← validate2DStripNodeTask hwx info out0 inMap
    hFull wFull inX0 inX1 x0 x1 totalTasks taskId isOut nd task outLo outHi inLo inHi loc
  let tileW := if isOut then x1 - x0 else inX1 - inX0
  let tileOutDims : TensorDims := { nd.outDims with h := outHi - outLo, w := tileW }
  if isOut then
    guardOk (outLo == y0 && outHi == y1 && cLo == x0 && cHi == x1)
      s!"2D strip DAG validator (task {taskId}): output node tile [{outLo},{outHi})x[{cLo},{cHi}) != [{y0},{y1})x[{x0},{x1})"
    guardOk (decide (tileOutDims = { fullOutDims with h := y1 - y0, w := x1 - x0 }))
      s!"2D strip DAG validator (task {taskId}): output node tile dims mismatch"
    guardOk (decide (dst = output2DSurfRegion out0 fullOutDims y0 x0))
      s!"2D strip DAG validator (task {taskId}): output node region does not match 2D output tile [{y0},{y1})x[{x0},{x1})"
  else
    guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
      s!"2D strip DAG validator (task {taskId}): non-output node writes to output surface"
  let liveLoc := strip2DLocToLiveLoc loc
  checkDisjointAll dst tileOutDims taskId liveLoc
  checkStageDisjointAll stages taskId liveLoc
  let pruned := loc.filter fun e => lastUse e.1 > localIdx
  pure ((nd.outId, dst, tileOutDims, outLo, outHi, cLo, cHi) :: pruned)

/-- Validate the `M` tasks of a single 2D tile `(c, s)` starting at global `taskId`. -/
def validate2DStripSteps (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (descOutId : ValueId) (fullOutDims : TensorDims)
    (inMap : Strip2DInputMap) (lastUse : ValueId → Nat)
    (hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks : Nat) :
    Nat → Nat → List DagAneNode → List DecodedTask → List ((Nat × Nat) × (Nat × Nat)) →
    Strip2DLiveLocMap → Except String Strip2DLiveLocMap
  | _, _, [], [], [], loc => .ok loc
  | taskId, localIdx, nd :: nds, task :: tasks, ((outLo, outHi), (inLo, inHi)) :: ivs, loc => do
    let loc' ← validate2DStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi loc
    validate2DStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks (taskId + 1) (localIdx + 1) nds tasks ivs loc'
  | _, _, _, _, _, _ => .error "2D strip DAG validator: tile task/node/interval length mismatch"

/-- Validate row strips `s .. hStrips - 1` inside column `c` (`[x0, x1)` with halo `[inX0, inX1)`),
    returning the remaining decoded task list after this column finishes. -/
def validate2DStripRowLoop (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (desc : MultiDagAneDesc) (outId : ValueId) (fullOutDims : TensorDims)
    (radii : Array Nat) (inMap : Strip2DInputMap) (lastUse : ValueId → Nat)
    (hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks : Nat)
    (s taskId : Nat) (tasks : List DecodedTask) : Except String (Nat × List DecodedTask) :=
  if s >= hStrips then
    .ok (taskId, tasks)
  else do
    let m := desc.nodes.size
    let stripTasks := tasks.take m
    let restTasks := tasks.drop m
    guardOk (stripTasks.length == m)
      s!"2D strip DAG validator: row strip {s} truncated ({stripTasks.length} < {m})"
    let (y0, y1) := stripOutBand hFull hOut s
    guardOk (y0 < y1 && y1 <= hFull)
      s!"2D strip DAG validator: invalid output row band [{y0}, {y1}) for strip {s}"
    let (outIvs, inIvs) ← propagate2DDagStripIntervals desc outId radii hFull y0 y1
    guardOk (outIvs.size == m && inIvs.size == m)
      s!"2D strip DAG validator: interval array length mismatch on strip {s}"
    let ivPairs := outIvs.toList.zip inIvs.toList
    let locFinal ← validate2DStripSteps hwx info out0 outId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId 0 desc.nodes.toList stripTasks ivPairs []
    let (outReg, outDims, outLo, outHi, cLo, cHi) ← requireSome (lookup2DStripLoc locFinal outId)
      s!"2D strip DAG validator: output value {outId} missing at end of row strip {s}"
    guardOk (outLo == y0 && outHi == y1 && cLo == x0 && cHi == x1)
      s!"2D strip DAG validator: strip {s} output tile [{outLo},{outHi})x[{cLo},{cHi}) != [{y0},{y1})x[{x0},{x1})"
    guardOk (decide (outDims = { fullOutDims with h := y1 - y0, w := x1 - x0 }))
      s!"2D strip DAG validator: strip {s} output dims mismatch"
    guardOk (decide (outReg = output2DSurfRegion out0 fullOutDims y0 x0))
      s!"2D strip DAG validator: strip {s} output region mismatch"
    validate2DStripRowLoop hwx info out0 desc outId fullOutDims radii inMap lastUse
      hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks (s + 1) (taskId + m) restTasks
termination_by hStrips - s

/-- Validate all columns `c .. wCols - 1` sequentially over the decoded task list. -/
def validate2DStripColLoop (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (desc : MultiDagAneDesc) (outId : ValueId) (fullOutDims : TensorDims)
    (radii : Array Nat) (totalRad : Nat) (inMap : Strip2DInputMap) (lastUse : ValueId → Nat)
    (hFull wFull hOut wStep hStrips wCols totalTasks : Nat)
    (c taskId : Nat) (tasks : List DecodedTask) : Except String Unit :=
  if c >= wCols then
    guardOk tasks.isEmpty "2D strip DAG validator: trailing tasks after final column"
  else do
    let (x0, x1) := stripOutBand wFull wStep c
    let inX0Raw := if x0 >= totalRad then x0 - totalRad else 0
    let inX0 := (inX0Raw / 32) * 32
    let inX1 := min wFull (x1 + totalRad)
    guardOk (inX0 <= x0 && x0 < x1 && x1 <= inX1 && inX1 <= wFull)
      s!"2D strip DAG validator: invalid column halo [{inX0},{inX1}) for output [{x0},{x1})"
    let (nextTaskId, remTasks) ← validate2DStripRowLoop hwx info out0 desc outId fullOutDims
      radii inMap lastUse hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks 0 taskId tasks
    validate2DStripColLoop hwx info out0 desc outId fullOutDims radii totalRad inMap lastUse
      hFull wFull hOut wStep hStrips wCols totalTasks (c + 1) nextTaskId remTasks
termination_by wCols - c

/-- Validate that `(hwx, info)` implements the 2D `(W × H)` stripped (`stripAxis = 2`,
    `stripWidth > 0`, `stripCount = wCols * hStrips > 1`) compilation of single-output
    `MultiDagAneProgram` `aneIn`. Fails closed when `strict = true`. -/
def validate2DStripDagHwx (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false) : Except String Unit :=
  match extractMultiDagAne? aneIn with
  | none =>
    if strict then
      .error "2D strip DAG validator (strict): AneProgram is outside the formally verified fp16 DAG subset"
    else
      .ok ()
  | some desc => do
    guardOk desc.staticInputs.isEmpty
      "2D strip DAG validator: bundled static constant inputs are not supported in 2D strip mode"
    guardOk (desc.inputs.size <= 3)
      "2D strip DAG validator: packed runtime inputs (> 3) are not supported in 2D strip mode"
    guardOk (desc.outputs.size == 1)
      "2D strip DAG validator: 2D strip mode requires a single-output graph"
    guardOk (aneOut.stripAxis == 2)
      s!"2D strip DAG validator: expected stripAxis=2, got {aneOut.stripAxis}"
    let sCount := aneOut.stripCount
    let hOut := aneOut.stripHeight
    let wStep := aneOut.stripWidth
    guardOk (sCount > 1)
      s!"2D strip DAG validator: expected stripCount > 1, got {sCount}"
    guardOk (hOut >= 1)
      s!"2D strip DAG validator: expected stripHeight >= 1, got {hOut}"
    guardOk (wStep >= 1 && wStep % 32 == 0)
      s!"2D strip DAG validator: expected positive 32-aligned stripWidth, got {wStep}"
    let out0Spec ← requireSome desc.outputs[0]? "2D strip DAG validator: missing output 0"
    let hFull := out0Spec.dims.h
    let wFull := out0Spec.dims.w
    guardOk (hFull >= 1 && wFull > wStep)
      s!"2D strip DAG validator: invalid full spatial dims {hFull}x{wFull} for stripWidth={wStep}"
    let wCols := ceilDiv wFull wStep
    let hStrips := ceilDiv hFull hOut
    guardOk (sCount == wCols * hStrips)
      s!"2D strip DAG validator: stripCount {sCount} != {wCols} * {hStrips}"
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    guardOk (tasks.size >= 1) "2D strip DAG validator: program has no tasks"
    guardOk (tasks.size == sCount * desc.nodes.size)
      s!"2D strip DAG validator: expected {sCount * desc.nodes.size} tasks, got {tasks.size}"
    let ins := info.surfaces.filter (·.direction == .input)
    let outs := info.surfaces.filter (·.direction == .output)
    guardOk (ins.size == desc.inputs.size)
      s!"2D strip DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
    guardOk (outs.size == 1)
      s!"2D strip DAG validator: expected 1 output surface, got {outs.size}"
    guardOk (decide (ins.map (·.sect.addr)).toList.Nodup)
      "2D strip DAG validator: duplicate input surface VM address"
    guardOk (decide (outs.map (·.sect.addr)).toList.Nodup)
      "2D strip DAG validator: duplicate output surface VM address"
    let out0 ← requireSome outs[0]? "2D strip DAG validator: missing output surface 0"
    guardOk (out0.span.toNat == surfSpan out0Spec.dims)
      s!"2D strip DAG validator: output surface span {out0.span.toNat} != expected {surfSpan out0Spec.dims}"
    let inMap ← init2DStripInputMap hFull wFull ins.toList desc.inputs.toList
    let radii ← collect2DStripRadii hFull wFull desc.nodes
    let totalRad := radii.foldl (· + ·) 0
    let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
    validate2DStripColLoop hwx info out0 desc out0Spec.id out0Spec.dims radii totalRad inMap lastUse
      hFull wFull hOut wStep hStrips wCols tasks.size 0 0 tasks.toList

end Vane.Backend.Validate2DStripDag
