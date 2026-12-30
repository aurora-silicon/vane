module

public import Vane.Backend.SpatialTile.Analysis

public section

namespace Vane.Backend.SpatialTile

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.Program
open Vane.Pe
open Vane.Pool
open Vane.View
open Vane.IR
open Vane.Ane

-- ============================================================================
-- Aligned Symmetric Output Partitioning
-- ============================================================================

/-- Partition `m >= g` units symmetrically into `g >= 1` positive integers so outer edges match
    whenever `g >= 3` (ensuring `<= 4` distinct programs on any `3x3` grid, and `1` on symmetric `2x2`). -/
private def symmetricSplitUnits (m g : Nat) : Array Nat := Id.run do
  if g <= 1 then return #[m]
  let q := m / g
  let r := m % g
  if g == 2 then
    return #[q + r, q]
  let mut out : Array Nat := Array.replicate g q
  if r == 0 then
    return out
  else if r <= g - 2 then
    -- Put `+1` on interior tiles `1 .. r` so both edge tiles `0` and `g - 1` stay `q`!
    for i in [:r] do
      out := out.set! (1 + i) (q + 1)
    return out
  else
    -- `r == g - 1`: put `q + 1` on all tiles except the middle tile `g / 2` (stays `q`) so edges stay equal!
    let mid := g / 2
    for i in [:g] do
      if i != mid then
        out := out.set! i (q + 1)
    return out

/-- Partition `[0, fullDim)` into `g` contiguous non-overlapping half-open intervals `[lo, hi)`
    whose interior boundaries are all exact multiples of `align`. -/
def partitionOutputAxis (fullDim g align : Nat) (axisLabel : String) :
    Except String (Array (Nat × Nat)) := do
  if g == 0 then
    throw s!"spatial-tile: grid {axisLabel} must be >= 1"
  if g == 1 then
    return #[(0, fullDim)]
  if align == 0 then
    throw s!"spatial-tile: internal error: alignment on {axisLabel} is 0"
  let fullUnits := fullDim / align
  let rem := fullDim % align
  if rem == 0 then
    if fullUnits < g then
      throw s!"spatial-tile: output {axisLabel}={fullDim} (alignment {align}) cannot be partitioned into {g} aligned tiles"
    let unitSizes := symmetricSplitUnits fullUnits g
    let mut intervals : Array (Nat × Nat) := Array.mkEmpty g
    let mut cur : Nat := 0
    for u in unitSizes do
      let nxt := cur + u * align
      intervals := intervals.push (cur, nxt)
      cur := nxt
    pure intervals
  else
    -- Interior cuts must be multiples of `align`; last tile ends flush at `fullDim`.
    if fullUnits + 1 < g then
      throw s!"spatial-tile: output {axisLabel}={fullDim} (alignment {align}) cannot be partitioned into {g} aligned tiles"
    let unitSizes :=
      if fullUnits >= g then
        symmetricSplitUnits fullUnits g
      else
        -- `g == fullUnits + 1`: `fullUnits` chunks of `align` plus final remainder `rem`
        (Array.replicate fullUnits 1).push 0
    let mut intervals : Array (Nat × Nat) := Array.mkEmpty g
    let mut cur : Nat := 0
    for i in [:g] do
      let nxt := if i + 1 == g then fullDim else cur + unitSizes[i]! * align
      if nxt <= cur then
        throw s!"spatial-tile: empty output tile on {axisLabel} at index {i}"
      intervals := intervals.push (cur, nxt)
      cur := nxt
    pure intervals

-- ============================================================================
-- Exact Interior-Only Backward Receptive-Field & Forward Verification
-- ============================================================================

private structure AxisForwardState where
  tileDim : Nat
  origin : Nat
  validLo : Nat
  validHi : Nat
  deriving Repr, BEq, Inhabited

/-- Compute `(outQ, padBefore)` for a `neConv` along one axis. -/
private def convAxisGeom (inDim k s : Nat) (pad : PadMode) (isHeight : Bool) :
    Except String (Nat × Nat) := do
  if inDim == 0 || k == 0 || s == 0 then
    throw "spatial-tile: invalid zero conv dimension/kernel/stride"
  match pad with
  | .valid =>
    if inDim < k then
      throw s!"spatial-tile: conv valid inDim={inDim} < k={k}"
    pure ((inDim - k) / s + 1, 0)
  | .same =>
    let oq := ceilDiv inDim s
    let padTotal := if (oq - 1) * s + k > inDim then (oq - 1) * s + k - inDim else 0
    pure (oq, padTotal / 2)
  | .explicit pt pl pb pr =>
    let pBefore := if isHeight then pt else pl
    let pAfter := if isHeight then pb else pr
    if inDim + pBefore + pAfter < k then
      throw s!"spatial-tile: conv explicit inDim({inDim})+pad({pBefore}+{pAfter}) < k({k})"
    pure ((inDim + pBefore + pAfter - k) / s + 1, pBefore)
  | .strip _ _ =>
    throw "spatial-tile: strip pad mode is not supported"

/-- Backward interval step for one `SpatialBlock` on axis `isHeight`. -/
private def backwardBlockAxis
    (target : Target) (blk : SpatialBlock) (inSh : Shape4D)
    (oLo oHi : Nat) (isHeight : Bool) : Except String (Nat × Nat) := do
  let inDim := if isHeight then inSh.h else inSh.w
  match blk.kind with
  | .conv _ kh kw sh sw pad _ _ _ hx vy =>
    let k := if isHeight then kh else kw
    let s := if isHeight then sh else sw
    let up := if isHeight then vy else hx
    let (_, pBefore) ← convAxisGeom inDim k s pad isHeight
    let qLo := oLo / up
    let qHi := ceilDiv oHi up
    if qLo >= qHi then
      throw "spatial-tile: empty query interval in conv backward pass"
    let rawLo : Int := (qLo * s : Int) - (pBefore : Int)
    let rawHi : Int := ((qHi - 1) * s + k : Int) - (pBefore : Int)
    let iLo := if rawLo <= 0 then 0 else min inDim rawLo.toNat
    let iHi := if rawHi <= 0 then 0 else min inDim rawHi.toNat
    pure (iLo, iHi)
  | .pool _ kind kh kw sh sw pad excl =>
    let pspec : PoolSpec := {
      target := target, op := kind, dims := shape4DToDims inSh,
      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
    }
    let (_, gh, gw) ← resolvePoolBackend pspec
    let g := if isHeight then gh else gw
    let rawLo : Int := (oLo * g.s : Int) - (g.padBefore : Int)
    let rawHi : Int := ((oHi - 1) * g.s + g.k : Int) - (g.padBefore : Int)
    let iLo := if rawLo <= 0 then 0 else min inDim rawLo.toNat
    let iHi := if rawHi <= 0 then 0 else min inDim rawHi.toNat
    pure (iLo, iHi)
  | .d2sW _ sW _ =>
    if isHeight then pure (oLo, oHi)
    else pure (oLo / sW, min inDim (ceilDiv oHi sW))
  | .d2sH _ sH _ =>
    if isHeight then pure (oLo / sH, min inDim (ceilDiv oHi sH))
    else pure (oLo, oHi)
  | .s2dW _ b _ =>
    if isHeight then pure (oLo, oHi)
    else pure (oLo * b, min inDim (oHi * b))
  | .s2dH _ b _ =>
    if isHeight then pure (oLo * b, min inDim (oHi * b))
    else pure (oLo, oHi)
  | .upsampleW _ sw _ =>
    if isHeight then pure (oLo, oHi)
    else pure (oLo / sw, min inDim (ceilDiv oHi sw))
  | .upsampleH _ sh _ =>
    if isHeight then pure (oLo / sh, min inDim (ceilDiv oHi sh))
    else pure (oLo, oHi)
  | _ =>
    pure (oLo, oHi)

/-- Exact forward interval & validity propagation for a windowed op (`conv` or `pool`) along one axis. -/
private def forwardWindowAxis
    (inSt : AxisForwardState) (inFullDim outFullQ k s ptFull ptTile outTileQ up : Nat)
    (ctx : String) : Except String AxisForwardState := do
  if outTileQ == 0 then
    throw s!"spatial-tile ({ctx}): tile produced 0 output pixels"
  if inSt.origin + inSt.tileDim > inFullDim then
    throw s!"spatial-tile ({ctx}): tile input [{inSt.origin}, {inSt.origin + inSt.tileDim}) exceeds full dim {inFullDim}"
  let num : Int := (inSt.origin : Int) + (ptFull : Int) - (ptTile : Int)
  if num < 0 || num % (s : Int) != 0 then
    throw s!"spatial-tile ({ctx}): phase misalignment (origin={inSt.origin}, ptFull={ptFull}, ptTile={ptTile}, stride={s})"
  let qOff : Nat := (num / (s : Int)).toNat
  let qTileEnd := min outFullQ (qOff + outTileQ)
  let qValLoRaw : Nat :=
    if inSt.validLo == 0 then 0
    else ceilDiv (inSt.validLo + ptFull) s
  let qValHiRaw : Nat :=
    if inSt.validHi == inFullDim then outFullQ
    else if inSt.validHi + ptFull < k then 0
    else (inSt.validHi + ptFull - k) / s + 1
  let qValLo := max qOff qValLoRaw
  let qValHi := min qTileEnd qValHiRaw
  let finalValHi := if qValHi < qValLo then qValLo else qValHi
  pure {
    tileDim := outTileQ * up
    origin := qOff * up
    validLo := qValLo * up
    validHi := finalValHi * up
  }

/-- Compute snapped input rectangle `[inY0, inY1) x [inX0, inX1)` and forward-verified tile output
    geometry `(tileOutH, tileOutW, cropY, cropX)` for target output rectangle `[outY0, outY1) x [outX0, outX1)`. -/
def planTileGeometry
    (target : Target) (sa : SpatialAnalysis)
    (outY0 outY1 outX0 outX1 : Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  -- Returns `(inY0, inX0, tileInH, tileInW, tileOutH, tileOutW, cropY, cropX)`
  let mut reqY : Array (ValueId × (Nat × Nat)) := #[(sa.outVid, (outY0, outY1))]
  let mut reqX : Array (ValueId × (Nat × Nat)) := #[(sa.outVid, (outX0, outX1))]

  let mergeReq := fun (m : Array (ValueId × (Nat × Nat))) (v : ValueId) (lo hi : Nat) =>
    match m.findIdx? (fun p => p.1 == v) with
    | some idx =>
      let (pLo, pHi) := m[idx]!.2
      m.set! idx (v, (min pLo lo, max pHi hi))
    | none =>
      m.push (v, (lo, hi))

  -- 1. Backward propagation through `sa.blocks` in reverse topological order
  for step in [:sa.blocks.size] do
    let blk := sa.blocks[sa.blocks.size - 1 - step]!
    if blk.outRole != .spatial then
      continue
    let some (oY0, oY1) := lookupAssoc reqY blk.outVid | continue
    let some (oX0, oX1) := lookupAssoc reqX blk.outVid | continue
    for iv in blk.inVids do
      let some r := lookupAssoc sa.vidRole iv | continue
      if r == .spatial then
        let some inSh := lookupAssoc sa.vidShape iv
          | throw s!"spatial-tile: missing shape for %{iv} in backward pass"
        let (iY0, iY1) ← backwardBlockAxis target blk inSh oY0 oY1 true
        let (iX0, iX1) ← backwardBlockAxis target blk inSh oX0 oX1 false
        reqY := mergeReq reqY iv iY0 iY1
        reqX := mergeReq reqX iv iX0 iX1

  let some (rawInY0, rawInY1) := lookupAssoc reqY sa.inVid
    | throw "spatial-tile: input tensor unreachable from output tensor"
  let some (rawInX0, rawInX1) := lookupAssoc reqX sa.inVid
    | throw "spatial-tile: input tensor unreachable from output tensor"

  -- 2. Interior-only halo snapping (flush at outer frame edges, aligned at interior seams)
  let snapAxis := fun (rawLo rawHi outLo outHi outFull inFull align : Nat) =>
    let lo := if outLo == 0 then 0 else (rawLo / align) * align
    let hi :=
      if outHi == outFull then inFull
      else
        let rem := inFull % align
        let delta := (rem + align - (rawHi % align)) % align
        min inFull (rawHi + delta)
    (lo, hi)

  let (inY0, inY1) := snapAxis rawInY0 rawInY1 outY0 outY1 sa.outShape.h sa.inShape.h sa.inAlignH
  let (inX0, inX1) := snapAxis rawInX0 rawInX1 outX0 outX1 sa.outShape.w sa.inShape.w sa.inAlignW
  if inY0 >= inY1 || inY1 > sa.inShape.h || inX0 >= inX1 || inX1 > sa.inShape.w then
    throw s!"spatial-tile: invalid snapped input box [{inY0},{inY1})x[{inX0},{inX1}) for input {sa.inShape.h}x{sa.inShape.w}"
  let tileInH := inY1 - inY0
  let tileInW := inX1 - inX0

  -- 3. Forward verification of every block's tile shapes, coordinate origins, and exact valid intervals
  let mut fwdY : Array (ValueId × AxisForwardState) := #[(sa.inVid, {
    tileDim := tileInH, origin := inY0, validLo := inY0, validHi := inY1
  })]
  let mut fwdX : Array (ValueId × AxisForwardState) := #[(sa.inVid, {
    tileDim := tileInW, origin := inX0, validLo := inX0, validHi := inX1
  })]

  let getFwd := fun (m : Array (ValueId × AxisForwardState)) (v : ValueId) (ctx : String) => do
    match lookupAssoc m v with
    | some st => pure st
    | none => throw s!"spatial-tile ({ctx}): missing forward state for %{v}"

  for blk in sa.blocks do
    if blk.outRole != .spatial then
      continue
    let (stY, stX) ← match blk.kind with
      | .conv _ kh kw sh sw pad mode cin cout hx vy =>
        let iv := blk.inVids[0]!
        let some inFullSh := lookupAssoc sa.vidShape iv
          | throw "spatial-tile: missing full shape in forward conv"
        let inY ← getFwd fwdY iv "conv.Y"
        let inX ← getFwd fwdX iv "conv.X"
        let some c3Mode := mode.toConv3x3Mode?
          | throw s!"spatial-tile: unsupported conv mode {mode.name}"
        let tileCs : ConvSpec := {
          kernelSize := max kh kw, mode := c3Mode, h := inY.tileDim, w := inX.tileDim,
          cin := cin, cout := cout, stride := max sh sw, pad := pad,
          kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
          hx := hx, vy := vy, edgePad := false
        }
        validateConvShape tileCs
        let (outFullQY, ptFullY) ← convAxisGeom inFullSh.h kh sh pad true
        let (outFullQX, ptFullX) ← convAxisGeom inFullSh.w kw sw pad false
        let (outTileQY, ptTileY) ← convAxisGeom inY.tileDim kh sh pad true
        let (outTileQX, ptTileX) ← convAxisGeom inX.tileDim kw sw pad false
        let oy ← forwardWindowAxis inY inFullSh.h outFullQY kh sh ptFullY ptTileY outTileQY vy "conv.Y"
        let ox ← forwardWindowAxis inX inFullSh.w outFullQX kw sw ptFullX ptTileX outTileQX hx "conv.X"
        pure (oy, ox)

      | .pool _ kind kh kw sh sw pad excl =>
        let iv := blk.inVids[0]!
        let some inFullSh := lookupAssoc sa.vidShape iv
          | throw "spatial-tile: missing full shape in forward pool"
        let inY ← getFwd fwdY iv "pool.Y"
        let inX ← getFwd fwdX iv "pool.X"
        let fullPspec : PoolSpec := {
          target := target, op := kind, dims := shape4DToDims inFullSh,
          kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
        }
        let tilePspec : PoolSpec := {
          target := target, op := kind,
          dims := { c := inFullSh.c, h := inY.tileDim, w := inX.tileDim },
          kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
        }
        let (_, fgh, fgw) ← resolvePoolBackend fullPspec
        let (tBackend, tgh, tgw) ← resolvePoolBackend tilePspec
        if tBackend == .peReduceGlobal then
          throw s!"spatial-tile: tiled pool collapsed to global reduce ({inY.tileDim}x{inX.tileDim})"
        let oy ← forwardWindowAxis inY inFullSh.h fgh.out kh sh fgh.padBefore tgh.padBefore tgh.out 1 "pool.Y"
        let ox ← forwardWindowAxis inX inFullSh.w fgw.out kw sw fgw.padBefore tgw.padBefore tgw.out 1 "pool.X"
        pure (oy, ox)

      | .elemUnary _ | .cSlice .. =>
        let iv := blk.inVids[0]!
        pure (← getFwd fwdY iv "unary.Y", ← getFwd fwdX iv "unary.X")

      | .elemBinary _ | .cConcat .. =>
        let mut refY? : Option AxisForwardState := none
        let mut refX? : Option AxisForwardState := none
        for iv in blk.inVids do
          let some r := lookupAssoc sa.vidRole iv | continue
          if r == .spatial then
            let sy ← getFwd fwdY iv "join.Y"
            let sx ← getFwd fwdX iv "join.X"
            match refY?, refX? with
            | none, none =>
              refY? := some sy; refX? := some sx
            | some py, some px =>
              if py.tileDim != sy.tileDim || py.origin != sy.origin then
                throw s!"spatial-tile: Y-axis branch mismatch at join ({py.tileDim}@{py.origin} vs {sy.tileDim}@{sy.origin})"
              if px.tileDim != sx.tileDim || px.origin != sx.origin then
                throw s!"spatial-tile: X-axis branch mismatch at join ({px.tileDim}@{px.origin} vs {sx.tileDim}@{sx.origin})"
              let vLoY := max py.validLo sy.validLo
              let vHiY := min py.validHi sy.validHi
              let vLoX := max px.validLo sx.validLo
              let vHiX := min px.validHi sx.validHi
              refY? := some { py with validLo := vLoY, validHi := if vHiY < vLoY then vLoY else vHiY }
              refX? := some { px with validLo := vLoX, validHi := if vHiX < vLoX then vLoX else vHiX }
            | _, _ => throw "spatial-tile: internal error in join forward pass"
        let some ry := refY? | throw "spatial-tile: join has no spatial inputs"
        let some rx := refX? | throw "spatial-tile: join has no spatial inputs"
        pure (ry, rx)

      | .d2sW _ sW _ | .upsampleW _ sW _ =>
        let iv := blk.inVids[0]!
        let inY ← getFwd fwdY iv "upW.Y"
        let inX ← getFwd fwdX iv "upW.X"
        pure (inY, {
          tileDim := inX.tileDim * sW
          origin := inX.origin * sW
          validLo := inX.validLo * sW
          validHi := inX.validHi * sW
        })

      | .d2sH _ sH _ | .upsampleH _ sH _ =>
        let iv := blk.inVids[0]!
        let inY ← getFwd fwdY iv "upH.Y"
        let inX ← getFwd fwdX iv "upH.X"
        pure ({
          tileDim := inY.tileDim * sH
          origin := inY.origin * sH
          validLo := inY.validLo * sH
          validHi := inY.validHi * sH
        }, inX)

      | .s2dW _ b _ =>
        let iv := blk.inVids[0]!
        let inY ← getFwd fwdY iv "s2dW.Y"
        let inX ← getFwd fwdX iv "s2dW.X"
        if inX.tileDim % b != 0 || inX.origin % b != 0 then
          throw s!"spatial-tile: SpaceToDepth(W, b={b}) tile alignment failure (tileW={inX.tileDim}, originX={inX.origin})"
        let vLo := ceilDiv inX.validLo b
        let vHi := inX.validHi / b
        pure (inY, {
          tileDim := inX.tileDim / b
          origin := inX.origin / b
          validLo := vLo
          validHi := if vHi < vLo then vLo else vHi
        })

      | .s2dH _ b _ =>
        let iv := blk.inVids[0]!
        let inY ← getFwd fwdY iv "s2dH.Y"
        let inX ← getFwd fwdX iv "s2dH.X"
        if inY.tileDim % b != 0 || inY.origin % b != 0 then
          throw s!"spatial-tile: SpaceToDepth(H, b={b}) tile alignment failure (tileH={inY.tileDim}, originY={inY.origin})"
        let vLo := ceilDiv inY.validLo b
        let vHi := inY.validHi / b
        pure ({
          tileDim := inY.tileDim / b
          origin := inY.origin / b
          validLo := vLo
          validHi := if vHi < vLo then vLo else vHi
        }, inX)

      | .constAnchor _ | .constGen _ =>
        throw "spatial-tile: internal error: non-spatial block marked spatial"

    if stY.tileDim == 0 || stX.tileDim == 0 then
      throw s!"spatial-tile: intermediate tensor %{blk.outVid} collapsed to zero spatial dim ({stY.tileDim}x{stX.tileDim})"
    fwdY := fwdY.push (blk.outVid, stY)
    fwdX := fwdX.push (blk.outVid, stX)

  let outY ← getFwd fwdY sa.outVid "output.Y"
  let outX ← getFwd fwdX sa.outVid "output.X"
  if outY.validLo > outY0 || outY1 > outY.validHi then
    throw s!"spatial-tile: output Y target [{outY0}, {outY1}) not covered by exact valid interval [{outY.validLo}, {outY.validHi})"
  if outX.validLo > outX0 || outX1 > outX.validHi then
    throw s!"spatial-tile: output X target [{outX0}, {outX1}) not covered by exact valid interval [{outX.validLo}, {outX.validHi})"
  if outY.origin > outY0 || outX.origin > outX0 then
    throw s!"spatial-tile: output target starts before tile origin"
  let cropY := outY0 - outY.origin
  let cropX := outX0 - outX.origin
  let outH := outY1 - outY0
  let outW := outX1 - outX0
  if cropY + outH > outY.tileDim || cropX + outW > outX.tileDim then
    throw s!"spatial-tile: crop box out of bounds (crop=({cropY},{cropX}), out=({outH},{outW}), tileOut=({outY.tileDim},{outX.tileDim}))"

  pure (inY0, inX0, tileInH, tileInW, outY.tileDim, outX.tileDim, cropY, cropX)

-- ============================================================================
-- Tile `AneProgram` Rewriter (Consistent Shape & View Re-Planning)
-- ============================================================================

def rewriteAneProgramForTile
    (prog : AneProgram) (sa : SpatialAnalysis) (tileInH tileInW : Nat) :
    Except String (AneProgram × Nat × Nat) := do
  let g := prog.graph
  let tileInSh : Shape4D := { sa.inShape with h := tileInH, w := tileInW }
  let mut vidSh : Array (ValueId × Shape4D) := #[(sa.inVid, tileInSh)]
  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty g.nodes.size
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty g.nodes.size

  let getTileSh := fun (m : Array (ValueId × Shape4D)) (v : ValueId) (ctx : String) => do
    match lookupAssoc m v with
    | some s => pure s
    | none => throw s!"spatial-tile rewrite ({ctx}): missing tile shape for %{v}"

  let pushNode (nds : Array (IRNode AneOp)) (ms : Array AneNodeMeta)
      (origIdx : Nat) (op : AneOp) (outSh : Shape4D)
      (placeOverride? : Option (Option EdgePlacementMode) := none) :=
    let origNd := g.nodes[origIdx]!
    let origM := prog.getNodeMeta origIdx
    let ov := origNd.outputs[0]!.1
    let nd' : IRNode AneOp := {
      origNd with
      op := op
      outputs := #[(ov, shape4DToTensorType outSh)]
    }
    let m' : AneNodeMeta := {
      logicalId := origM.logicalId
      outPlacement := match placeOverride? with | some po => po | none => origM.outPlacement
      src1Win := {}
      src2Win := {}
      resWin := {}
      stripOutputIdx? := none
    }
    (nds.push nd', ms.push m')

  for blk in sa.blocks do
    match blk.kind with
    | .constAnchor ni =>
      let vp ← planSlice tileInSh #[0, 0, 0, 0] #[1, 1, 1, 1] #[1, 1, 1, 1]
      let outSh : Shape4D := { n := 1, c := 1, h := 1, w := 1 }
      let op' : AneOp := .dmaView (dmaViewSpecFromPlan tileInSh vp (aliasable := false)) "const_anchor"
      let (n1, m1) := pushNode newNodes newMeta ni op' outSh
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, outSh)

    | .constGen ni =>
      let origNd := g.nodes[ni]!
      let op' : AneOp := match origNd.op with
        | .neConv kh kw sh sw pad mode cin cout w b act _ wg lbl hx vy ep =>
          .neConv kh kw sh sw pad mode cin cout w b act none wg lbl hx vy ep
        | other => other
      let (n1, m1) := pushNode newNodes newMeta ni op' blk.outShape
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, blk.outShape)

    | .conv ni kh kw sh sw pad mode cin cout hx vy =>
      let origNd := g.nodes[ni]!
      let inSh ← getTileSh vidSh blk.inVids[0]! origNd.name
      let outSh ←
        if blk.outRole == .broadcast1x1 then pure blk.outShape
        else
          let some c3Mode := mode.toConv3x3Mode?
            | throw s!"spatial-tile rewrite: unsupported conv mode {mode.name}"
          let cs : ConvSpec := {
            kernelSize := max kh kw, mode := c3Mode, h := inSh.h, w := inSh.w,
            cin := cin, cout := cout, stride := max sh sw, pad := pad,
            kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
            hx := hx, vy := vy, edgePad := false
          }
          validateConvShape cs
          pure { n := 1, c := cout, h := cs.outH, w := cs.outW }
      let op' : AneOp := match origNd.op with
        | .neConv kh' kw' sh' sw' pad' mode' cin' cout' w b act _ wg lbl hx' vy' ep =>
          .neConv kh' kw' sh' sw' pad' mode' cin' cout' w b act none wg lbl hx' vy' ep
        | other => other
      let (n1, m1) := pushNode newNodes newMeta ni op' outSh
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, outSh)

    | .pool ni kind kh kw sh sw pad excl =>
      let origNd := g.nodes[ni]!
      let inSh ← getTileSh vidSh blk.inVids[0]! origNd.name
      let pspec : PoolSpec := {
        target := g.target, op := kind, dims := shape4DToDims inSh,
        kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
      }
      let (backend, gh, gw) ← resolvePoolBackend pspec
      let outSh : Shape4D := { n := 1, c := inSh.c, h := gh.out, w := gw.out }
      let wg := match origNd.op with | .neAct _ _ wgId => wgId | _ => 0
      let op' : AneOp ← match backend with
        | .pePool => pure (.pe (.pool kind kh kw sh sw pad excl) none)
        | .nePool => pure (.neAct (.nePool kind kh kw sh sw pad excl) none wg)
        | .peReduceGlobal => throw s!"spatial-tile rewrite: pool '{origNd.name}' collapsed to global reduce"
      let (n1, m1) := pushNode newNodes newMeta ni op' outSh
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, outSh)

    | .elemUnary ni =>
      let origNd := g.nodes[ni]!
      let inSh ← getTileSh vidSh blk.inVids[0]! origNd.name
      let outSh : Shape4D := { blk.outShape with h := inSh.h, w := inSh.w }
      let op' : AneOp := match origNd.op with
        | .pe pOp _ => .pe pOp none
        | .neAct k _ wg => .neAct k none wg
        | other => other
      let (n1, m1) := pushNode newNodes newMeta ni op' outSh
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, outSh)

    | .elemBinary ni =>
      let origNd := g.nodes[ni]!
      let sh0 ← getTileSh vidSh blk.inVids[0]! origNd.name
      let sh1 ← getTileSh vidSh blk.inVids[1]! origNd.name
      let outD ← broadcastDims (shape4DToDims sh0) (shape4DToDims sh1)
      let outSh : Shape4D := { n := 1, c := outD.c, h := outD.h, w := outD.w }
      let op' : AneOp := match origNd.op with
        | .pe pOp _ => .pe pOp none
        | other => other
      let (n1, m1) := pushNode newNodes newMeta ni op' outSh
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, outSh)

    | .cSlice ni cBeg cEnd cStep =>
      let origNd := g.nodes[ni]!
      let inSh ← getTileSh vidSh blk.inVids[0]! origNd.name
      let vp ← planSlice inSh #[0, cBeg, 0, 0] #[1, cEnd, inSh.h, inSh.w] #[1, cStep, 1, 1]
      let lbl := match origNd.op with | .dmaView _ l => l | _ => "slice"
      let op' : AneOp := .dmaView (dmaViewSpecFromPlan inSh vp (aliasable := cStep == 1)) lbl
      let (n1, m1) := pushNode newNodes newMeta ni op' vp.outShape
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, vp.outShape)

    | .cConcat ni aliasable =>
      let origNd := g.nodes[ni]!
      let mut inShapes : Array Shape4D := Array.mkEmpty blk.inVids.size
      for iv in blk.inVids do
        inShapes := inShapes.push (← getTileSh vidSh iv origNd.name)
      let vp ← planConcat inShapes 1
      let lbl := match origNd.op with | .dmaView _ l => l | _ => "concat"
      let desc := dmaViewSpecFromConcat inShapes 1 vp.outShape (aliasable := aliasable)
      let op' : AneOp := .dmaView desc lbl
      let (n1, m1) := pushNode newNodes newMeta ni op' vp.outShape
      newNodes := n1; newMeta := m1; vidSh := vidSh.push (blk.outVid, vp.outShape)

    | .d2sW idxs sW c1 =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "d2sW"
      let h := inSh.h; let w := inSh.w
      let sh0 : Shape4D := { n := 1, c := sW * c1, h := w, w := h }
      let sh1 : Shape4D := { n := 1, c := sW, h := c1 * w, w := h }
      let sh2 : Shape4D := { n := 1, c := c1 * w, h := sW, w := h }
      let sh3 : Shape4D := { n := 1, c := c1, h := w * sW, w := h }
      let outSh : Shape4D := { n := 1, c := c1, h := h, w := w * sW }
      let (d0, p0) ← planTransposeAuto inSh #[0, 1, 3, 2] true
      let vp1 ← planReshape sh0 sh1
      let (d2, p2) ← planTransposeAuto sh1 #[0, 2, 1, 3] true
      let vp3 ← planReshape sh2 sh3
      let (d4, p4) ← planTransposeAuto sh3 #[0, 1, 3, 2] (blk.outVid != sa.outVid)
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView d0 "transpose") sh0 (some p0)
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView (dmaViewSpecFromPlan sh0 vp1) "reshape") sh1
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView d2 "transpose") sh2 (some p2)
      let (n3, m3) := pushNode n2 m2 idxs[3]! (.dmaView (dmaViewSpecFromPlan sh2 vp3) "reshape") sh3
      let (n4, m4) := pushNode n3 m3 idxs[4]! (.dmaView d4 "transpose") outSh (some p4)
      newNodes := n4; newMeta := m4; vidSh := vidSh.push (blk.outVid, outSh)

    | .d2sH idxs sH cOut =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "d2sH"
      let h := inSh.h; let w := inSh.w
      let sh0 : Shape4D := { n := 1, c := sH, h := cOut * h, w := w }
      let sh1 : Shape4D := { n := 1, c := cOut * h, h := sH, w := w }
      let outSh : Shape4D := { n := 1, c := cOut, h := h * sH, w := w }
      let vp0 ← planReshape inSh sh0
      let (d1, p1) ← planTransposeAuto sh0 #[0, 2, 1, 3] true
      let vp2 ← planReshape sh1 outSh
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView (dmaViewSpecFromPlan inSh vp0) "reshape") sh0
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView d1 "transpose") sh1 (some p1)
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView (dmaViewSpecFromPlan sh1 vp2) "reshape") outSh
      newNodes := n2; newMeta := m2; vidSh := vidSh.push (blk.outVid, outSh)

    | .s2dW idxs b cIn =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "s2dW"
      let h := inSh.h; let w := inSh.w
      if w % b != 0 then
        throw s!"spatial-tile rewrite: s2dW width {w} not divisible by {b}"
      let wOut := w / b
      let sh0 : Shape4D := { n := 1, c := cIn, h := w, w := h }
      let sh1 : Shape4D := { n := 1, c := cIn * wOut, h := b, w := h }
      let sh2 : Shape4D := { n := 1, c := b, h := cIn * wOut, w := h }
      let sh3 : Shape4D := { n := 1, c := b * cIn, h := wOut, w := h }
      let outSh : Shape4D := { n := 1, c := b * cIn, h := h, w := wOut }
      let (d0, p0) ← planTransposeAuto inSh #[0, 1, 3, 2] true
      let vp1 ← planReshape sh0 sh1
      let (d2, p2) ← planTransposeAuto sh1 #[0, 2, 1, 3] true
      let vp3 ← planReshape sh2 sh3
      let (d4, p4) ← planTransposeAuto sh3 #[0, 1, 3, 2] (blk.outVid != sa.outVid)
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView d0 "transpose") sh0 (some p0)
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView (dmaViewSpecFromPlan sh0 vp1) "reshape") sh1
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView d2 "transpose") sh2 (some p2)
      let (n3, m3) := pushNode n2 m2 idxs[3]! (.dmaView (dmaViewSpecFromPlan sh2 vp3) "reshape") sh3
      let (n4, m4) := pushNode n3 m3 idxs[4]! (.dmaView d4 "transpose") outSh (some p4)
      newNodes := n4; newMeta := m4; vidSh := vidSh.push (blk.outVid, outSh)

    | .s2dH idxs b cIn =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "s2dH"
      let h := inSh.h; let w := inSh.w
      if h % b != 0 then
        throw s!"spatial-tile rewrite: s2dH height {h} not divisible by {b}"
      let hOut := h / b
      let sh0 : Shape4D := { n := 1, c := cIn * hOut, h := b, w := w }
      let sh1 : Shape4D := { n := 1, c := b, h := cIn * hOut, w := w }
      let outSh : Shape4D := { n := 1, c := b * cIn, h := hOut, w := w }
      let vp0 ← planReshape inSh sh0
      let (d1, p1) ← planTransposeAuto sh0 #[0, 2, 1, 3] true
      let vp2 ← planReshape sh1 outSh
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView (dmaViewSpecFromPlan inSh vp0) "reshape") sh0
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView d1 "transpose") sh1 (some p1)
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView (dmaViewSpecFromPlan sh1 vp2) "reshape") outSh
      newNodes := n2; newMeta := m2; vidSh := vidSh.push (blk.outVid, outSh)

    | .upsampleW idxs sw c =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "upsampleW"
      let h := inSh.h; let w := inSh.w
      let sh0 : Shape4D := { n := 1, c := c, h := w, w := h }
      let sh1 : Shape4D := { n := 1, c := c * w, h := 1, w := h }
      let sh2 : Shape4D := { n := 1, c := c * w, h := sw, w := h }
      let sh3 : Shape4D := { n := 1, c := c, h := sw * w, w := h }
      let outSh : Shape4D := { n := 1, c := c, h := h, w := sw * w }
      let (d0, p0) ← planTransposeAuto inSh #[0, 1, 3, 2] true
      let vp1 ← planReshape sh0 sh1
      let catShapes := Array.replicate sw sh1
      let vp2 ← planConcat catShapes 2
      let d2 := dmaViewSpecFromConcat catShapes 2 vp2.outShape (aliasable := false)
      let vp3 ← planReshape sh2 sh3
      let (d4, p4) ← planTransposeAuto sh3 #[0, 1, 3, 2] (blk.outVid != sa.outVid)
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView d0 "transpose") sh0 (some p0)
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView (dmaViewSpecFromPlan sh0 vp1) "reshape") sh1
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView d2 "concat") sh2
      let (n3, m3) := pushNode n2 m2 idxs[3]! (.dmaView (dmaViewSpecFromPlan sh2 vp3) "reshape") sh3
      let (n4, m4) := pushNode n3 m3 idxs[4]! (.dmaView d4 "transpose") outSh (some p4)
      newNodes := n4; newMeta := m4; vidSh := vidSh.push (blk.outVid, outSh)

    | .upsampleH idxs sh c =>
      let inSh ← getTileSh vidSh blk.inVids[0]! "upsampleH"
      let h := inSh.h; let w := inSh.w
      let sh0 : Shape4D := { n := 1, c := c * h, h := 1, w := w }
      let sh1 : Shape4D := { n := 1, c := c * h, h := sh, w := w }
      let outSh : Shape4D := { n := 1, c := c, h := sh * h, w := w }
      let vp0 ← planReshape inSh sh0
      let catShapes := Array.replicate sh sh0
      let vp1 ← planConcat catShapes 2
      let d1 := dmaViewSpecFromConcat catShapes 2 vp1.outShape (aliasable := false)
      let vp2 ← planReshape sh1 outSh
      let (n0, m0) := pushNode newNodes newMeta idxs[0]! (.dmaView (dmaViewSpecFromPlan inSh vp0) "reshape") sh0
      let (n1, m1) := pushNode n0 m0 idxs[1]! (.dmaView d1 "concat") sh1
      let (n2, m2) := pushNode n1 m1 idxs[2]! (.dmaView (dmaViewSpecFromPlan sh1 vp2) "reshape") outSh
      newNodes := n2; newMeta := m2; vidSh := vidSh.push (blk.outVid, outSh)

  let tileOutSh ← getTileSh vidSh sa.outVid "output"
  let (inVid, inNm, _) := g.inputs[0]!
  let tileProg : AneProgram := {
    prog with
    graph := {
      g with
      inputs := #[(inVid, inNm, shape4DToTensorType tileInSh)]
      nodes := newNodes
    }
    nodeMeta := newMeta
    donations := #[]
    stripCount := 1
    stripHeight := 0
    stripAxis := 2
    outputLogicalShapes := #[tileOutSh.toArray]
  }
  pure (tileProg, tileOutSh.h, tileOutSh.w)


end Vane.Backend.SpatialTile
