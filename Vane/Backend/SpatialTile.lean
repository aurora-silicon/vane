module

public import Vane.Backend.SyncAndEmit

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
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- ============================================================================
-- Spatial Tiling Grid, Mode & Output Manifest Structures
-- ============================================================================

/-- 2D spatial tile grid (`gridH` rows × `gridW` columns, e.g. `2x2`, `1x2`, `2x1`, `3x3`). -/
structure SpatialTileGrid where
  gridH : Nat
  gridW : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace SpatialTileGrid

def name (g : SpatialTileGrid) : String :=
  s!"{g.gridH}x{g.gridW}"

end SpatialTileGrid

/-- CLI spatial tiling mode (`--spatial-tile <off|GyxGx>`). -/
inductive SpatialTileMode where
  | off
  | grid (g : SpatialTileGrid)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace SpatialTileMode

def name : SpatialTileMode → String
  | .off => "off"
  | .grid g => g.name

/-- Parse `"off"` or `"<Gy>x<Gx>"` requiring `Gy >= 1`, `Gx >= 1`, `Gy * Gx >= 2`. -/
def parse? (s : String) : Option SpatialTileMode :=
  let low := s.trimAscii.toString.toLower
  if low == "off" then
    some .off
  else
    let parts := low.splitOn "x"
    if parts.length != 2 then
      none
    else
      match parts[0]!.toNat?, parts[1]!.toNat? with
      | some gh, some gw =>
        if gh >= 1 && gw >= 1 && gh * gw >= 2 then
          some (.grid { gridH := gh, gridW := gw })
        else
          none
      | _, _ => none

end SpatialTileMode

/-- Reject combining `--spatial-tile` with `--partition` != `off`. -/
def checkSpatialTilePartitionConflict (tileMode : SpatialTileMode) (partitionActive : Bool) :
    Except String Unit := do
  if tileMode != .off && partitionActive then
    throw s!"cannot combine --spatial-tile {tileMode.name} with --partition (only one may be active)"

/-- Surface metadata for the full input or full output tensor in `tile_manifest.json`. -/
structure TileSurfaceMeta where
  name : String
  c : Nat
  h : Nat
  w : Nat
  rowStride : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One deduplicated compiled HWX tile program (`prog_<idx>`). -/
structure CompiledTileProgram where
  programIdx : Nat
  name : String
  hwxRelPath : String
  inH : Nat
  inW : Nat
  outH : Nat
  outW : Nat
  tileProgram : AneProgram
  aneProgram : AneProgram
  compiled : CompiledMachineProgram

/-- One concrete spatial tile placement (`tile_<gy>_<gx>`) in `tile_manifest.json`. -/
structure TilePlacement where
  name : String
  gridY : Nat
  gridX : Nat
  programIdx : Nat
  programName : String
  inY0 : Nat
  inX0 : Nat
  cropY : Nat
  cropX : Nat
  outY0 : Nat
  outX0 : Nat
  outH : Nat
  outW : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete spatially tiled compilation artifact ready for `tile_manifest.json` emission. -/
structure SpatialTiledProgram where
  target : Target
  grid : SpatialTileGrid
  input : TileSurfaceMeta
  output : TileSurfaceMeta
  borderMode : String := "zero"
  programs : Array CompiledTileProgram
  tiles : Array TilePlacement

-- ============================================================================
-- Exact Rational Scale & Alignment Helpers
-- ============================================================================

private structure PosRat where
  num : Nat
  den : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

private def PosRat.mkNorm (n d : Nat) : PosRat :=
  let g := Nat.gcd n d
  if g == 0 then { num := 1, den := 1 }
  else { num := n / g, den := d / g }

private def PosRat.mulFactor (r : PosRat) (up down : Nat) : PosRat :=
  PosRat.mkNorm (r.num * up) (r.den * down)

private def lcmNat (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0
  else (a / Nat.gcd a b) * b

private def lookupAssoc {α : Type} (arr : Array (ValueId × α)) (v : ValueId) : Option α :=
  (arr.find? fun p => p.1 == v).map Prod.snd

-- ============================================================================
-- DMA View Structural Matchers & Auto-Scratch Transpose Planner
-- ============================================================================

/-- Plan a 4D `transpose(x, perm)` matching `LayoutSelect.planTransposeScratch`: uses plain
    `planTranspose` when kernel bounds permit, falling back to DRAM-scratch-padded T-mode
    for intermediate nodes when `kernelOutEnd > y.span`. -/
private def planTransposeAuto (x : Shape4D) (perm : Array Nat) (allowScratch : Bool) :
    Except String (DmaViewSpec × Option EdgePlacementMode) := do
  match planTranspose x perm with
  | .ok vp =>
    if vp.outShape.n != 1 then
      throw s!"spatial-tile transpose: output N={vp.outShape.n} != 1"
    pure (dmaViewSpecFromPlan x vp, none)
  | .error err =>
    if !allowScratch then
      throw err
    x.validate "spatial-tile transpose input"
    if perm.size != 4 then
      throw s!"spatial-tile transpose: perm must have length 4, got {perm.size}"
    let mut seen : Array Bool := Array.replicate 4 false
    for p in perm do
      if p >= 4 then throw s!"spatial-tile transpose: perm axis {p} out of range 0..3"
      if seen[p]! then throw s!"spatial-tile transpose: duplicate axis {p} in perm"
      seen := seen.set! p true
    let xArr := x.toArray
    let yArr : Array Nat := #[xArr[perm[0]!]!, xArr[perm[1]!]!, xArr[perm[2]!]!, xArr[perm[3]!]!]
    let y ← Shape4D.ofArray yArr
    y.validate "spatial-tile transpose output"
    if y.n != 1 then
      throw s!"spatial-tile transpose: output batch dimension must be 1, got {y.n}"
    if perm[3]! == 3 || (x.w == 1 && y.w == 1) then
      let vp ← planTranspose x perm
      return (dmaViewSpecFromPlan x vp, none)
    let xs := x.dramStrides
    let ys := y.dramStrides
    let aC := perm[3]!
    let posOf := fun (ax : Nat) => Id.run do
      for i in [:4] do
        if perm[i]! == ax then return i
      return 0
    let rem : Array Nat := (#[0, 1, 2] : Array Nat).filter (fun a => a != aC)
    let (aN, aH) :=
      if xArr[rem[0]!]! == 1 && xArr[rem[1]!]! > 1 && posOf rem[1]! < posOf 3 then
        (rem[1]!, rem[0]!)
      else
        (rem[0]!, rem[1]!)
    let tn := xArr[aN]!
    let tc := xArr[aC]!
    let th := xArr[aH]!
    let tw := xArr[3]!
    if tc > 128 then
      throw s!"spatial-tile transpose T-mode ({x.n}x{x.c}x{x.h}x{x.w} -> {y.n}x{y.c}x{y.h}x{y.w}): channel count C={tc} exceeds hardware limit 128"
    let inNSt := if tn > 1 then xs[aN]! else 0
    let inPSt := if tc > 1 then xs[aC]! else 0
    let inRSt := if th > 1 then xs[aH]! else 0
    let outNSt := if tn > 1 then ys[posOf aN]! else 0
    let outPSt := if tw > 1 then ys[posOf 3]! else 0
    let outRSt := if th > 1 then ys[posOf aH]! else 0
    let kernelOutRaw := 2 * tw + (th - 1) * outRSt + (tc - 1) * outPSt + (tn - 1) * outNSt
    let kernelOutEnd := alignUp kernelOutRaw dmaLineBytes
    let reqScratch := alignUp (max y.span kernelOutEnd) dmaLineBytes
    let cp : ViewCopy := {
      n := tn, c := tc, h := th, w := tw, d := 1
      inOff := 0
      inNStride := inNSt, inPlaneStride := inPSt, inRowStride := inRSt
      outOff := 0
      outNStride := outNSt, outPlaneStride := outPSt, outRowStride := outRSt
      transposeCW := true
      inBuf := 0, outBuf := 0
    }
    let vp : ViewPlan := { opName := "transpose", inShapes := #[x], outShape := y, copies := #[cp] }
    pure ({ dmaViewSpecFromPlan x vp with minDramBytes := reqScratch }, some .dram)

private def viewCopyMatches (desc : DmaViewSpec) (exp : DmaViewSpec) : Bool :=
  desc.concatAxis? == none &&
  desc.inShape == exp.inShape &&
  desc.outShape == exp.outShape &&
  desc.transposeCW == exp.transposeCW &&
  desc.batchN == exp.batchN &&
  desc.d == exp.d &&
  desc.toViewCopy == exp.toViewCopy

private def matchesTransposeNode (nd : IRNode AneOp) (inSh outSh : Shape4D) (perm : Array Nat) : Bool :=
  match nd.op with
  | .dmaView desc _ =>
    match planTransposeAuto inSh perm true with
    | .ok (exp, _) => exp.outShape == outSh && viewCopyMatches desc exp
    | .error _ => false
  | _ => false

private def matchesReshapeNode (nd : IRNode AneOp) (inSh outSh : Shape4D) : Bool :=
  match nd.op with
  | .dmaView desc _ =>
    if desc.minDramBytes != 0 then false
    else
      match planReshape inSh outSh with
      | .ok vp => viewCopyMatches desc (dmaViewSpecFromPlan inSh vp)
      | .error _ => false
  | _ => false

private def matchesConcatAxisNode (nd : IRNode AneOp) (inShapes : Array Shape4D) (axis : Nat)
    (outSh : Shape4D) : Bool :=
  match nd.op with
  | .dmaView desc _ =>
    desc.concatAxis? == some axis &&
    desc.concatInShapes == inShapes &&
    desc.outShape == outSh &&
    !desc.transposeCW &&
    desc.batchN == 1 &&
    desc.d == 1 &&
    desc.minDramBytes == 0
  | _ => false

/-- Check whether `nd` is a pure C-axis slice `#[0, cBeg, 0, 0] -> #[1, cEnd, H, W]` with
    step `#[1, cStep, 1, 1]`, returning `some (cBeg, cEnd, cStep)` iff verified by `planSlice`. -/
private def matchChannelOnlySlice? (inSh outSh : Shape4D) (desc : DmaViewSpec) :
    Option (Nat × Nat × Nat) := Id.run do
  if desc.concatAxis?.isSome || desc.transposeCW || desc.batchN != 1 || desc.d != 1 ||
     desc.minDramBytes != 0 then
    return none
  if inSh.n != 1 || outSh.n != 1 || inSh.h != outSh.h || inSh.w != outSh.w || outSh.c == 0 then
    return none
  let cp := desc.toViewCopy
  let pStride := inSh.planeStride
  if pStride == 0 || cp.inOff % pStride != 0 then
    return none
  let cBeg := cp.inOff / pStride
  let cStep ←
    if outSh.c == 1 then
      if cp.inPlaneStride != 0 then return none
      pure 1
    else
      if cp.inPlaneStride % pStride != 0 then return none
      let st := cp.inPlaneStride / pStride
      if st == 0 then return none
      pure st
  let cEnd := cBeg + (outSh.c - 1) * cStep + 1
  if cEnd > inSh.c then
    return none
  match planSlice inSh #[0, cBeg, 0, 0] #[1, cEnd, inSh.h, inSh.w] #[1, cStep, 1, 1] with
  | .ok vp =>
    let exp := dmaViewSpecFromPlan inSh vp
    if viewCopyMatches desc exp then some (cBeg, cEnd, cStep) else none
  | .error _ => none

/-- Check whether `nd` is the exact `LayoutSelect` `[0..1, 0..1, 0..1, 0..1]` constant anchor slice. -/
private def isConstAnchorNode (inSh outSh : Shape4D) (desc : DmaViewSpec) (lbl : String) : Bool :=
  lbl == "const_anchor" &&
  outSh == { n := 1, c := 1, h := 1, w := 1 } &&
  desc.concatAxis?.isNone &&
  !desc.transposeCW &&
  desc.batchN == 1 &&
  desc.d == 1 &&
  desc.minDramBytes == 0 &&
  match planSlice inSh #[0, 0, 0, 0] #[1, 1, 1, 1] #[1, 1, 1, 1] with
  | .ok vp => viewCopyMatches desc (dmaViewSpecFromPlan inSh vp)
  | .error _ => false

/-- Check whether a `neConv` has all-zero FP16 weights (pure constant generator via bias). -/
private def isAllZeroFp16Weights : WeightData → Bool
  | .fp16 bs => Id.run do
    if bs.size % 2 != 0 then return false
    for i in [:bs.size / 2] do
      let lo := bs.get! (2 * i)
      let hi := bs.get! (2 * i + 1)
      let w : UInt16 := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
      if (w &&& 0x7fff) != 0 then return false
    return true
  | .quant _ => false

-- ============================================================================
-- Spatial Block IR & Macro-Pattern Recognition
-- ============================================================================

private inductive SpatialRole where
  | spatial
  | broadcast1x1
  | constAnchor
  deriving Repr, BEq, DecidableEq, Inhabited

private inductive SpatialBlockKind where
  /-- Standard translation-equivariant `neConv` (dense/depthwise, fp16/quant, `hx, vy ∈ {1, 2}`). -/
  | conv
      (nodeIdx : Nat)
      (kh kw sh sw : Nat) (pad : PadMode) (mode : ConvMode) (cin cout : Nat)
      (hx vy : Nat)
  /-- Spatially local `pe.pool` or `neAct.nePool`. -/
  | pool
      (nodeIdx : Nat)
      (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excludePad : Bool)
  /-- 1-to-1 spatial preserving unary op (`pe.unary`, `neAct.act`, `neAct.channelReduce`, `pe.reduce(c)`). -/
  | elemUnary (nodeIdx : Nat)
  /-- Elementwise binary op (`pe.binary`), supporting `.spatial` + `.spatial` or `.spatial` + `.broadcast1x1`. -/
  | elemBinary (nodeIdx : Nat)
  /-- Pure C-axis slice (`beg=[0, cBeg, 0, 0]`, `en=[1, cEnd, H, W]`, `st=[1, cStep, 1, 1]`). -/
  | cSlice (nodeIdx : Nat) (cBeg cEnd cStep : Nat)
  /-- Pure C-axis concat (`axis = 1`). -/
  | cConcat (nodeIdx : Nat) (aliasable : Bool)
  /-- Constant-anchor `[1, 1, 1, 1]` slice consumed solely by zero-weight `const_gen` `[1, C, 1, 1]`. -/
  | constAnchor (nodeIdx : Nat)
  /-- Zero-weight `neConv 1x1` generating a spatially constant `[1, C, 1, 1]` tensor. -/
  | constGen (nodeIdx : Nat)
  /-- Recognized 5-node `DepthToSpace` W-interleave (`[1, sW*c1, H, W] -> [1, c1, H, W*sW]`). -/
  | d2sW (nodeIdxs : Array Nat) (sW c1 : Nat)
  /-- Recognized 3-node `DepthToSpace` H-interleave (`[1, sH*cOut, H, W] -> [1, cOut, H*sH, W]`). -/
  | d2sH (nodeIdxs : Array Nat) (sH cOut : Nat)
  /-- Recognized 5-node `SpaceToDepth` W-unshuffle (`[1, cIn, H, W*b] -> [1, b*cIn, H, W]`). -/
  | s2dW (nodeIdxs : Array Nat) (b cIn : Nat)
  /-- Recognized 3-node `SpaceToDepth` H-unshuffle (`[1, cIn, H*b, W] -> [1, b*cIn, H, W]`). -/
  | s2dH (nodeIdxs : Array Nat) (b cIn : Nat)
  /-- Recognized 5-node nearest `Resize`/`Upsample` W-block (`[1, c, H, W] -> [1, c, H, W*sw]`). -/
  | upsampleW (nodeIdxs : Array Nat) (sw c : Nat)
  /-- Recognized 3-node nearest `Resize`/`Upsample` H-block (`[1, c, H, W] -> [1, c, H*sh, W]`). -/
  | upsampleH (nodeIdxs : Array Nat) (sh c : Nat)
  deriving Repr, BEq, Inhabited

private structure SpatialBlock where
  kind : SpatialBlockKind
  inVids : Array ValueId
  outVid : ValueId
  outShape : Shape4D
  outRole : SpatialRole
  deriving Repr, BEq, Inhabited

private structure SpatialAnalysis where
  inVid : ValueId
  inName : String
  inShape : Shape4D
  outVid : ValueId
  outName : String
  outShape : Shape4D
  vidShape : Array (ValueId × Shape4D)
  vidRole : Array (ValueId × SpatialRole)
  blocks : Array SpatialBlock
  inAlignH : Nat
  inAlignW : Nat
  outAlignH : Nat
  outAlignW : Nat

private def SpatialBlockKind.axisFactors : SpatialBlockKind → (Nat × Nat) × (Nat × Nat)
  -- Returns `((downY, upY), (downX, upX))`
  | .conv _ _ _ sh sw _ _ _ _ hx vy => ((sh, vy), (sw, hx))
  | .pool _ _ _ _ sh sw _ _ => ((sh, 1), (sw, 1))
  | .d2sW _ sW _ => ((1, 1), (1, sW))
  | .d2sH _ sH _ => ((1, sH), (1, 1))
  | .s2dW _ b _ => ((1, 1), (b, 1))
  | .s2dH _ b _ => ((b, 1), (1, 1))
  | .upsampleW _ sw _ => ((1, 1), (1, sw))
  | .upsampleH _ sh _ => ((1, sh), (1, 1))
  | _ => ((1, 1), (1, 1))

/-- Try to match a 5-node W-axis macro block (`d2sW`, `s2dW`, or `upsampleW`) ending at node `i4`. -/
private def matchMacroW5?
    (g : SSAGraph AneOp) (vidProd : Array (ValueId × Nat)) (vidShape : Array (ValueId × Shape4D))
    (onlyUsedBy : ValueId → Nat → Bool) (claimed : Array Bool) (i4 : Nat) :
    Option (SpatialBlockKind × ValueId × Shape4D × Array Nat) := Id.run do
  let n4 := g.nodes[i4]!
  if n4.inputs.size != 1 || n4.outputs.size != 1 then return none
  let v3 := n4.inputs[0]!
  let some i3 := lookupAssoc vidProd v3 | return none
  if claimed[i3]! || !onlyUsedBy v3 i4 then return none
  let n3 := g.nodes[i3]!
  if n3.inputs.size != 1 || n3.outputs.size != 1 then return none
  let v2 := n3.inputs[0]!
  let some i2 := lookupAssoc vidProd v2 | return none
  if claimed[i2]! || !onlyUsedBy v2 i3 then return none
  let n2 := g.nodes[i2]!
  if n2.inputs.isEmpty || n2.outputs.size != 1 then return none
  -- All inputs of n2 must be identical `v1` (1 for transpose, `sw` copies for upsample concat)
  let v1 := n2.inputs[0]!
  if !n2.inputs.all (· == v1) then return none
  let some i1 := lookupAssoc vidProd v1 | return none
  if claimed[i1]! || !onlyUsedBy v1 i2 then return none
  let n1 := g.nodes[i1]!
  if n1.inputs.size != 1 || n1.outputs.size != 1 then return none
  let v0 := n1.inputs[0]!
  let some i0 := lookupAssoc vidProd v0 | return none
  if claimed[i0]! || !onlyUsedBy v0 i1 then return none
  let n0 := g.nodes[i0]!
  if n0.inputs.size != 1 || n0.outputs.size != 1 then return none
  let inVid := n0.inputs[0]!
  let some inSh := lookupAssoc vidShape inVid | return none
  let some s0 := lookupAssoc vidShape v0 | return none
  let some s1 := lookupAssoc vidShape v1 | return none
  let some s2 := lookupAssoc vidShape v2 | return none
  let some s3 := lookupAssoc vidShape v3 | return none
  let some outSh := lookupAssoc vidShape n4.outputs[0]!.1 | return none
  if inSh.n != 1 || outSh.n != 1 || inSh.h != outSh.h then return none
  let h := inSh.h
  let w := inSh.w
  let idxs : Array Nat := #[i0, i1, i2, i3, i4]

  -- 1. `d2sW`: `[1, sW*c1, H, W] -> [1, c1, H, W*sW]`
  if n2.inputs.size == 1 && outSh.w > w && w > 0 && outSh.w % w == 0 then
    let sW := outSh.w / w
    let c1 := outSh.c
    if sW >= 2 && inSh.c == sW * c1 then
      let exp0 : Shape4D := { n := 1, c := inSh.c, h := w, w := h }
      let exp1 : Shape4D := { n := 1, c := sW, h := c1 * w, w := h }
      let exp2 : Shape4D := { n := 1, c := c1 * w, h := sW, w := h }
      let exp3 : Shape4D := { n := 1, c := c1, h := w * sW, w := h }
      if s0 == exp0 && s1 == exp1 && s2 == exp2 && s3 == exp3 &&
         matchesTransposeNode n0 inSh exp0 #[0, 1, 3, 2] &&
         matchesReshapeNode n1 exp0 exp1 &&
         matchesTransposeNode n2 exp1 exp2 #[0, 2, 1, 3] &&
         matchesReshapeNode n3 exp2 exp3 &&
         matchesTransposeNode n4 exp3 outSh #[0, 1, 3, 2] then
        return some (.d2sW idxs sW c1, inVid, outSh, idxs)

  -- 2. `s2dW`: `[1, cIn, H, W'*b] -> [1, b*cIn, H, W']`
  if n2.inputs.size == 1 && w > outSh.w && outSh.w > 0 && w % outSh.w == 0 then
    let b := w / outSh.w
    let cIn := inSh.c
    let wOut := outSh.w
    if b >= 2 && outSh.c == b * cIn then
      let exp0 : Shape4D := { n := 1, c := cIn, h := w, w := h }
      let exp1 : Shape4D := { n := 1, c := cIn * wOut, h := b, w := h }
      let exp2 : Shape4D := { n := 1, c := b, h := cIn * wOut, w := h }
      let exp3 : Shape4D := { n := 1, c := b * cIn, h := wOut, w := h }
      if s0 == exp0 && s1 == exp1 && s2 == exp2 && s3 == exp3 &&
         matchesTransposeNode n0 inSh exp0 #[0, 1, 3, 2] &&
         matchesReshapeNode n1 exp0 exp1 &&
         matchesTransposeNode n2 exp1 exp2 #[0, 2, 1, 3] &&
         matchesReshapeNode n3 exp2 exp3 &&
         matchesTransposeNode n4 exp3 outSh #[0, 1, 3, 2] then
        return some (.s2dW idxs b cIn, inVid, outSh, idxs)

  -- 3. `upsampleW`: `[1, C, H, W] -> [1, C, H, W*sw]`
  if n2.inputs.size >= 2 && outSh.c == inSh.c && outSh.w == w * n2.inputs.size then
    let sw := n2.inputs.size
    let c := inSh.c
    let exp0 : Shape4D := { n := 1, c := c, h := w, w := h }
    let exp1 : Shape4D := { n := 1, c := c * w, h := 1, w := h }
    let exp2 : Shape4D := { n := 1, c := c * w, h := sw, w := h }
    let exp3 : Shape4D := { n := 1, c := c, h := sw * w, w := h }
    if s0 == exp0 && s1 == exp1 && s2 == exp2 && s3 == exp3 &&
       matchesTransposeNode n0 inSh exp0 #[0, 1, 3, 2] &&
       matchesReshapeNode n1 exp0 exp1 &&
       matchesConcatAxisNode n2 (Array.replicate sw exp1) 2 exp2 &&
       matchesReshapeNode n3 exp2 exp3 &&
       matchesTransposeNode n4 exp3 outSh #[0, 1, 3, 2] then
      return some (.upsampleW idxs sw c, inVid, outSh, idxs)

  return none

/-- Try to match a 3-node H-axis macro block (`d2sH`, `s2dH`, or `upsampleH`) ending at node `i2`. -/
private def matchMacroH3?
    (g : SSAGraph AneOp) (vidProd : Array (ValueId × Nat)) (vidShape : Array (ValueId × Shape4D))
    (onlyUsedBy : ValueId → Nat → Bool) (claimed : Array Bool) (i2 : Nat) :
    Option (SpatialBlockKind × ValueId × Shape4D × Array Nat) := Id.run do
  let n2 := g.nodes[i2]!
  if n2.inputs.size != 1 || n2.outputs.size != 1 then return none
  let v1 := n2.inputs[0]!
  let some i1 := lookupAssoc vidProd v1 | return none
  if claimed[i1]! || !onlyUsedBy v1 i2 then return none
  let n1 := g.nodes[i1]!
  if n1.inputs.isEmpty || n1.outputs.size != 1 then return none
  let v0 := n1.inputs[0]!
  if !n1.inputs.all (· == v0) then return none
  let some i0 := lookupAssoc vidProd v0 | return none
  if claimed[i0]! || !onlyUsedBy v0 i1 then return none
  let n0 := g.nodes[i0]!
  if n0.inputs.size != 1 || n0.outputs.size != 1 then return none
  let inVid := n0.inputs[0]!
  let some inSh := lookupAssoc vidShape inVid | return none
  let some s0 := lookupAssoc vidShape v0 | return none
  let some s1 := lookupAssoc vidShape v1 | return none
  let some outSh := lookupAssoc vidShape n2.outputs[0]!.1 | return none
  if inSh.n != 1 || outSh.n != 1 || inSh.w != outSh.w then return none
  let h := inSh.h
  let w := inSh.w
  let idxs : Array Nat := #[i0, i1, i2]

  -- 1. `d2sH`: `[1, sH*cOut, H, W] -> [1, cOut, H*sH, W]`
  if n1.inputs.size == 1 && outSh.h > h && h > 0 && outSh.h % h == 0 then
    let sH := outSh.h / h
    let cOut := outSh.c
    if sH >= 2 && inSh.c == sH * cOut then
      let exp0 : Shape4D := { n := 1, c := sH, h := cOut * h, w := w }
      let exp1 : Shape4D := { n := 1, c := cOut * h, h := sH, w := w }
      if s0 == exp0 && s1 == exp1 &&
         matchesReshapeNode n0 inSh exp0 &&
         matchesTransposeNode n1 exp0 exp1 #[0, 2, 1, 3] &&
         matchesReshapeNode n2 exp1 outSh then
        return some (.d2sH idxs sH cOut, inVid, outSh, idxs)

  -- 2. `s2dH`: `[1, cIn, H'*b, W] -> [1, b*cIn, H', W]`
  if n1.inputs.size == 1 && h > outSh.h && outSh.h > 0 && h % outSh.h == 0 then
    let b := h / outSh.h
    let cIn := inSh.c
    let hOut := outSh.h
    if b >= 2 && outSh.c == b * cIn then
      let exp0 : Shape4D := { n := 1, c := cIn * hOut, h := b, w := w }
      let exp1 : Shape4D := { n := 1, c := b, h := cIn * hOut, w := w }
      if s0 == exp0 && s1 == exp1 &&
         matchesReshapeNode n0 inSh exp0 &&
         matchesTransposeNode n1 exp0 exp1 #[0, 2, 1, 3] &&
         matchesReshapeNode n2 exp1 outSh then
        return some (.s2dH idxs b cIn, inVid, outSh, idxs)

  -- 3. `upsampleH`: `[1, C, H, W] -> [1, C, H*sh, W]`
  if n1.inputs.size >= 2 && outSh.c == inSh.c && outSh.h == h * n1.inputs.size then
    let sh := n1.inputs.size
    let c := inSh.c
    let exp0 : Shape4D := { n := 1, c := c * h, h := 1, w := w }
    let exp1 : Shape4D := { n := 1, c := c * h, h := sh, w := w }
    if s0 == exp0 && s1 == exp1 &&
       matchesReshapeNode n0 inSh exp0 &&
       matchesConcatAxisNode n1 (Array.replicate sh exp0) 2 exp1 &&
       matchesReshapeNode n2 exp1 outSh then
      return some (.upsampleH idxs sh c, inVid, outSh, idxs)

  return none

-- ============================================================================
-- Eligibility & Translation-Equivariance Analysis (Fail Closed)
-- ============================================================================

private def analyzeSpatialProgram (prog : AneProgram) (grid : SpatialTileGrid) :
    Except String SpatialAnalysis := do
  let g := prog.graph
  if grid.gridH == 0 || grid.gridW == 0 || grid.gridH * grid.gridW < 2 then
    throw s!"spatial-tile: invalid grid {grid.name} (require gridH >= 1, gridW >= 1, gridH * gridW >= 2)"
  if prog.stripCount > 1 || prog.stripHeight > 0 then
    throw "spatial-tile: pre-stripped AneProgram is not supported"
  if g.inputs.size != 1 then
    throw s!"spatial-tile: requires exactly 1 input tensor, got {g.inputs.size}"
  if g.outputs.size != 1 then
    throw s!"spatial-tile: requires exactly 1 output tensor, got {g.outputs.size}"
  if g.nodes.isEmpty then
    throw "spatial-tile: graph has 0 nodes"

  let (inVid, rawInName, inTy) := g.inputs[0]!
  let inShape ← tensorTypeToShape4D inTy s!"spatial-tile input '{rawInName}'"
  if inShape.n != 1 || inShape.c == 0 || inShape.h == 0 || inShape.w == 0 then
    throw s!"spatial-tile: input shape must be [1, C>=1, H>=1, W>=1], got {inShape.toArray.toList}"
  let inName := if rawInName.isEmpty then "x" else rawInName

  let outVid := g.outputs[0]!
  if outVid == inVid then
    throw "spatial-tile: pass-through graph input output is not supported"

  let n := g.nodes.size
  let mut vidShape : Array (ValueId × Shape4D) := #[(inVid, inShape)]
  let mut vidProd : Array (ValueId × Nat) := #[]
  for ni in [:n] do
    let nd := g.nodes[ni]!
    let ndMeta := prog.getNodeMeta ni
    if ndMeta.src1Win.fullH > 0 || ndMeta.src2Win.fullH > 0 || ndMeta.resWin.fullH > 0 then
      throw s!"spatial-tile: node '{nd.name}' carries pre-existing strip surface window metadata"
    if nd.outputs.size != 1 then
      throw s!"spatial-tile: node[{ni}] ('{nd.name}') has {nd.outputs.size} outputs (expected 1)"
    let (ov, oty) := nd.outputs[0]!
    let osh ← tensorTypeToShape4D oty s!"spatial-tile node '{nd.name}'"
    if osh.n != 1 || osh.c == 0 || osh.h == 0 || osh.w == 0 then
      throw s!"spatial-tile: node '{nd.name}' output shape must be [1, C>=1, H>=1, W>=1], got {osh.toArray.toList}"
    vidShape := vidShape.push (ov, osh)
    vidProd := vidProd.push (ov, ni)

  let some outShape := lookupAssoc vidShape outVid
    | throw s!"spatial-tile: output value %{outVid} not found in graph"
  if outShape.n != 1 || outShape.c == 0 || outShape.h == 0 || outShape.w == 0 then
    throw s!"spatial-tile: output shape must be [1, C>=1, H>=1, W>=1], got {outShape.toArray.toList}"
  if grid.gridH > outShape.h || grid.gridW > outShape.w then
    throw s!"spatial-tile: grid {grid.name} exceeds output spatial dims ({outShape.h}x{outShape.w})"
  let rawOutName := prog.outputNames.getD 0 ""
  let outName := if rawOutName.isEmpty then "y" else rawOutName

  -- Helper: check if `v` is ONLY consumed by node `targetIdx` and is not the graph output.
  let onlyUsedBy := fun (v : ValueId) (targetIdx : Nat) => Id.run do
    if v == outVid then return false
    let mut usedByTarget := false
    for j in [:n] do
      if g.nodes[j]!.inputs.contains v then
        if j != targetIdx then return false
        usedByTarget := true
    return usedByTarget

  -- 1. Recognize multi-node spatial view macro blocks (`d2sW`, `d2sH`, `s2dW`, `s2dH`, `upsampleW`, `upsampleH`)
  --    in reverse topological order so outer macro outputs claim their internal nodes cleanly.
  let mut claimed : Array Bool := Array.replicate n false
  let mut macroAtEnd : Array (Option (SpatialBlockKind × ValueId × Shape4D)) := Array.replicate n none
  for step in [:n] do
    let ni := n - 1 - step
    if !claimed[ni]! then
      let m? := match matchMacroW5? g vidProd vidShape onlyUsedBy claimed ni with
        | some hit => some hit
        | none => matchMacroH3? g vidProd vidShape onlyUsedBy claimed ni
      if let some (kind, mInVid, mOutSh, idxs) := m? then
        for idx in idxs do
          claimed := claimed.set! idx true
        macroAtEnd := macroAtEnd.set! ni (some (kind, mInVid, mOutSh))

  -- 2. Classify every block in forward topological order and validate strict translation-equivariance.
  let mut vidRole : Array (ValueId × SpatialRole) := #[(inVid, .spatial)]
  let mut vidScaleY : Array (ValueId × PosRat) := #[(inVid, { num := 1, den := 1 })]
  let mut vidScaleX : Array (ValueId × PosRat) := #[(inVid, { num := 1, den := 1 })]
  let mut blocks : Array SpatialBlock := Array.mkEmpty n
  let mut inAlignH : Nat := 1
  let mut inAlignW : Nat := 1

  let getShape := fun (v : ValueId) (ctx : String) => do
    match lookupAssoc vidShape v with
    | some s => pure s
    | none => throw s!"spatial-tile ({ctx}): missing shape for %{v}"

  let getRole := fun (m : Array (ValueId × SpatialRole)) (v : ValueId) (ctx : String) => do
    match lookupAssoc m v with
    | some r => pure r
    | none => throw s!"spatial-tile ({ctx}): missing role for %{v}"

  let getScale := fun (m : Array (ValueId × PosRat)) (v : ValueId) (ctx : String) => do
    match lookupAssoc m v with
    | some r => pure r
    | none => throw s!"spatial-tile ({ctx}): missing scale for %{v}"

  for ni in [:n] do
    let nd := g.nodes[ni]!
    let ov := nd.outputs[0]!.1
    let osh ← getShape ov nd.name

    if let some (mKind, mInVid, mOutSh) := macroAtEnd[ni]! then
      let inRole ← getRole vidRole mInVid nd.name
      if inRole != .spatial then
        throw s!"spatial-tile: macro view '{nd.name}' requires spatial input"
      let syIn ← getScale vidScaleY mInVid nd.name
      let sxIn ← getScale vidScaleX mInVid nd.name
      let ((downY, upY), (downX, upX)) := mKind.axisFactors
      let syOut := syIn.mulFactor upY downY
      let sxOut := sxIn.mulFactor upX downX
      inAlignH := lcmNat inAlignH (lcmNat syIn.den (lcmNat syOut.den (syIn.mulFactor 1 downY).den))
      inAlignW := lcmNat inAlignW (lcmNat sxIn.den (lcmNat sxOut.den (sxIn.mulFactor 1 downX).den))
      vidRole := vidRole.push (ov, .spatial)
      vidScaleY := vidScaleY.push (ov, syOut)
      vidScaleX := vidScaleX.push (ov, sxOut)
      blocks := blocks.push {
        kind := mKind
        inVids := #[mInVid]
        outVid := ov
        outShape := mOutSh
        outRole := .spatial
      }
      continue

    if claimed[ni]! then
      -- Internal node of a recognized macro block (handled by its end node)
      continue

    match nd.op with
    | .neConv kh kw sh sw pad mode cin cout weight _ _ _ _ lbl hx vy edgePad =>
      if nd.inputs.size != 1 then
        throw s!"spatial-tile: conv node '{nd.name}' expected 1 input, got {nd.inputs.size}"
      let iv := nd.inputs[0]!
      let inSh ← getShape iv nd.name
      let inRole ← getRole vidRole iv nd.name
      if inRole == .constAnchor then
        -- Allow ONLY pure channel-only zero-weight constant generator (`[1, C, 1, 1]`)!
        if kh == 1 && kw == 1 && sh == 1 && sw == 1 && hx == 1 && vy == 1 && !edgePad &&
           osh.h == 1 && osh.w == 1 && isAllZeroFp16Weights weight then
          vidRole := vidRole.push (ov, .broadcast1x1)
          blocks := blocks.push {
            kind := .constGen ni
            inVids := #[iv]
            outVid := ov
            outShape := osh
            outRole := .broadcast1x1
          }
        else
          throw s!"spatial-tile: node '{nd.name}' ('{lbl}') materializes spatially-varying or non-constant tensor [1,{osh.c},{osh.h},{osh.w}] (fail closed)"
      else if inRole == .broadcast1x1 then
        if kh == 1 && kw == 1 && sh == 1 && sw == 1 && hx == 1 && vy == 1 && !edgePad &&
           osh.h == 1 && osh.w == 1 then
          vidRole := vidRole.push (ov, .broadcast1x1)
          blocks := blocks.push {
            kind := .conv ni kh kw sh sw pad mode cin cout hx vy
            inVids := #[iv]
            outVid := ov
            outShape := osh
            outRole := .broadcast1x1
          }
        else
          throw s!"spatial-tile: conv node '{nd.name}' on channel-only [1,C,1,1] input must be 1x1 stride-1"
      else
        if edgePad then
          throw s!"spatial-tile: conv node '{nd.name}' uses edge-replicate padding (only zero padding is supported)"
        match pad with
        | .strip _ _ =>
          throw s!"spatial-tile: conv node '{nd.name}' uses pre-stripped pad mode {pad.name}"
        | .same | .valid | .explicit _ _ _ _ => pure ()
        if kh == 0 || kw == 0 || sh == 0 || sw == 0 || hx == 0 || vy == 0 then
          throw s!"spatial-tile: conv node '{nd.name}' has zero kernel/stride/phase parameter"
        let some c3Mode := mode.toConv3x3Mode?
          | throw s!"spatial-tile: conv node '{nd.name}' grouped mode {mode.name} is not supported"
        let cs : ConvSpec := {
          kernelSize := max kh kw, mode := c3Mode, h := inSh.h, w := inSh.w,
          cin := cin, cout := cout, stride := max sh sw, pad := pad,
          kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
          hx := hx, vy := vy, edgePad := false
        }
        validateConvShape cs
        if cs.outH != osh.h || cs.outW != osh.w then
          throw s!"spatial-tile: conv node '{nd.name}' shape mismatch ({cs.outH}x{cs.outW} != {osh.h}x{osh.w})"
        let syIn ← getScale vidScaleY iv nd.name
        let sxIn ← getScale vidScaleX iv nd.name
        let syOut := syIn.mulFactor vy sh
        let sxOut := sxIn.mulFactor hx sw
        inAlignH := lcmNat inAlignH (lcmNat syIn.den (lcmNat syOut.den (syIn.mulFactor 1 sh).den))
        inAlignW := lcmNat inAlignW (lcmNat sxIn.den (lcmNat sxOut.den (sxIn.mulFactor 1 sw).den))
        vidRole := vidRole.push (ov, .spatial)
        vidScaleY := vidScaleY.push (ov, syOut)
        vidScaleX := vidScaleX.push (ov, sxOut)
        blocks := blocks.push {
          kind := .conv ni kh kw sh sw pad mode cin cout hx vy
          inVids := #[iv]
          outVid := ov
          outShape := osh
          outRole := .spatial
        }

    | .pe (.unary _) _ | .neAct (.act _) _ _ =>
      if nd.inputs.size != 1 then
        throw s!"spatial-tile: unary node '{nd.name}' expected 1 input, got {nd.inputs.size}"
      let iv := nd.inputs[0]!
      let inRole ← getRole vidRole iv nd.name
      if inRole == .constAnchor then
        throw s!"spatial-tile: unary node '{nd.name}' cannot directly consume const_anchor"
      if inRole == .spatial then
        let syIn ← getScale vidScaleY iv nd.name
        let sxIn ← getScale vidScaleX iv nd.name
        vidScaleY := vidScaleY.push (ov, syIn)
        vidScaleX := vidScaleX.push (ov, sxIn)
      vidRole := vidRole.push (ov, inRole)
      blocks := blocks.push {
        kind := .elemUnary ni
        inVids := #[iv]
        outVid := ov
        outShape := osh
        outRole := inRole
      }

    | .pe (.binary _ _) _ =>
      if nd.inputs.size != 2 then
        throw s!"spatial-tile: binary node '{nd.name}' expected 2 inputs, got {nd.inputs.size}"
      let iv0 := nd.inputs[0]!
      let iv1 := nd.inputs[1]!
      let sh0 ← getShape iv0 nd.name
      let sh1 ← getShape iv1 nd.name
      let r0 ← getRole vidRole iv0 nd.name
      let r1 ← getRole vidRole iv1 nd.name
      if r0 == .constAnchor || r1 == .constAnchor then
        throw s!"spatial-tile: binary node '{nd.name}' cannot consume const_anchor directly"
      match r0, r1 with
      | .broadcast1x1, .broadcast1x1 =>
        if osh.h != 1 || osh.w != 1 then
          throw s!"spatial-tile: binary node '{nd.name}' on [1,C,1,1] inputs produced non-1x1 shape"
        vidRole := vidRole.push (ov, .broadcast1x1)
        blocks := blocks.push {
          kind := .elemBinary ni, inVids := #[iv0, iv1], outVid := ov,
          outShape := osh, outRole := .broadcast1x1
        }
      | .spatial, .broadcast1x1 =>
        if sh1.h != 1 || sh1.w != 1 || sh0.h != osh.h || sh0.w != osh.w then
          throw s!"spatial-tile: binary node '{nd.name}' invalid broadcast ({sh0.toArray.toList} vs {sh1.toArray.toList})"
        let sy ← getScale vidScaleY iv0 nd.name
        let sx ← getScale vidScaleX iv0 nd.name
        vidRole := vidRole.push (ov, .spatial)
        vidScaleY := vidScaleY.push (ov, sy)
        vidScaleX := vidScaleX.push (ov, sx)
        blocks := blocks.push {
          kind := .elemBinary ni, inVids := #[iv0, iv1], outVid := ov,
          outShape := osh, outRole := .spatial
        }
      | .broadcast1x1, .spatial =>
        if sh0.h != 1 || sh0.w != 1 || sh1.h != osh.h || sh1.w != osh.w then
          throw s!"spatial-tile: binary node '{nd.name}' invalid broadcast ({sh0.toArray.toList} vs {sh1.toArray.toList})"
        let sy ← getScale vidScaleY iv1 nd.name
        let sx ← getScale vidScaleX iv1 nd.name
        vidRole := vidRole.push (ov, .spatial)
        vidScaleY := vidScaleY.push (ov, sy)
        vidScaleX := vidScaleX.push (ov, sx)
        blocks := blocks.push {
          kind := .elemBinary ni, inVids := #[iv0, iv1], outVid := ov,
          outShape := osh, outRole := .spatial
        }
      | .spatial, .spatial =>
        if sh0.h != sh1.h || sh0.w != sh1.w || sh0.h != osh.h || sh0.w != osh.w then
          throw s!"spatial-tile: binary node '{nd.name}' spatially mismatched inputs ({sh0.h}x{sh0.w} vs {sh1.h}x{sh1.w})"
        let sy0 ← getScale vidScaleY iv0 nd.name
        let sx0 ← getScale vidScaleX iv0 nd.name
        let sy1 ← getScale vidScaleY iv1 nd.name
        let sx1 ← getScale vidScaleX iv1 nd.name
        if sy0 != sy1 || sx0 != sx1 then
          throw s!"spatial-tile: binary node '{nd.name}' incompatible spatial scales between branches"
        vidRole := vidRole.push (ov, .spatial)
        vidScaleY := vidScaleY.push (ov, sy0)
        vidScaleX := vidScaleX.push (ov, sx0)
        blocks := blocks.push {
          kind := .elemBinary ni, inVids := #[iv0, iv1], outVid := ov,
          outShape := osh, outRole := .spatial
        }
      | _, _ =>
        throw s!"spatial-tile: binary node '{nd.name}' unsupported operand roles"

    | .pe (.pool kind kh kw sh sw pad excl) _ | .neAct (.nePool kind kh kw sh sw pad excl) _ _ =>
      if nd.inputs.size != 1 then
        throw s!"spatial-tile: pool node '{nd.name}' expected 1 input, got {nd.inputs.size}"
      let iv := nd.inputs[0]!
      let inSh ← getShape iv nd.name
      let inRole ← getRole vidRole iv nd.name
      if inRole != .spatial then
        throw s!"spatial-tile: pool node '{nd.name}' requires spatial input"
      if (kh >= inSh.h && kw >= inSh.w && osh.h == 1 && osh.w == 1) ||
         (kh == inSh.h && osh.h == 1 && grid.gridH > 1) ||
         (kw == inSh.w && osh.w == 1 && grid.gridW > 1) then
        throw s!"spatial-tile: global pooling on node '{nd.name}' (k={kh}x{kw}, in={inSh.h}x{inSh.w}, out={osh.h}x{osh.w}) is not spatially local"
      let pspec : PoolSpec := {
        target := g.target, op := kind, dims := shape4DToDims inSh,
        kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
      }
      let (backend, gh, gw) ← resolvePoolBackend pspec
      if backend == .peReduceGlobal then
        throw s!"spatial-tile: global pooling on node '{nd.name}' is not spatially local"
      if gh.out != osh.h || gw.out != osh.w then
        throw s!"spatial-tile: pool node '{nd.name}' shape mismatch ({gh.out}x{gw.out} != {osh.h}x{osh.w})"
      let syIn ← getScale vidScaleY iv nd.name
      let sxIn ← getScale vidScaleX iv nd.name
      let syOut := syIn.mulFactor 1 sh
      let sxOut := sxIn.mulFactor 1 sw
      inAlignH := lcmNat inAlignH (lcmNat syIn.den (lcmNat syOut.den (syIn.mulFactor 1 sh).den))
      inAlignW := lcmNat inAlignW (lcmNat sxIn.den (lcmNat sxOut.den (sxIn.mulFactor 1 sw).den))
      vidRole := vidRole.push (ov, .spatial)
      vidScaleY := vidScaleY.push (ov, syOut)
      vidScaleX := vidScaleX.push (ov, sxOut)
      blocks := blocks.push {
        kind := .pool ni kind kh kw sh sw pad excl
        inVids := #[iv]
        outVid := ov
        outShape := osh
        outRole := .spatial
      }

    | .neAct (.channelReduce _) _ _ =>
      if nd.inputs.size != 1 then
        throw s!"spatial-tile: channelReduce node '{nd.name}' expected 1 input, got {nd.inputs.size}"
      let iv := nd.inputs[0]!
      let inRole ← getRole vidRole iv nd.name
      if inRole == .constAnchor then
        throw s!"spatial-tile: channelReduce node '{nd.name}' cannot consume const_anchor"
      if inRole == .spatial then
        let syIn ← getScale vidScaleY iv nd.name
        let sxIn ← getScale vidScaleX iv nd.name
        vidScaleY := vidScaleY.push (ov, syIn)
        vidScaleX := vidScaleX.push (ov, sxIn)
      vidRole := vidRole.push (ov, inRole)
      blocks := blocks.push {
        kind := .elemUnary ni, inVids := #[iv], outVid := ov,
        outShape := osh, outRole := inRole
      }

    | .pe (.reduce _ axes _) _ =>
      if axes.reduceH || axes.reduceW then
        throw s!"spatial-tile: reduction node '{nd.name}' reduces spatial axes '{axes.name}' (only channel-only reduce 'c' is spatially local)"
      if !axes.reduceC then
        throw s!"spatial-tile: reduction node '{nd.name}' has empty axes"
      if nd.inputs.size != 1 then
        throw s!"spatial-tile: reduce node '{nd.name}' expected 1 input, got {nd.inputs.size}"
      let iv := nd.inputs[0]!
      let inRole ← getRole vidRole iv nd.name
      if inRole == .constAnchor then
        throw s!"spatial-tile: reduce node '{nd.name}' cannot consume const_anchor"
      if inRole == .spatial then
        let syIn ← getScale vidScaleY iv nd.name
        let sxIn ← getScale vidScaleX iv nd.name
        vidScaleY := vidScaleY.push (ov, syIn)
        vidScaleX := vidScaleX.push (ov, sxIn)
      vidRole := vidRole.push (ov, inRole)
      blocks := blocks.push {
        kind := .elemUnary ni, inVids := #[iv], outVid := ov,
        outShape := osh, outRole := inRole
      }

    | .neMatmul .. =>
      throw s!"spatial-tile: matmul node '{nd.name}' is not spatially local (fail closed)"

    | .dmaView desc lbl =>
      match desc.concatAxis? with
      | some 1 =>
        if desc.transposeCW || desc.batchN != 1 || desc.d != 1 || desc.minDramBytes != 0 then
          throw s!"spatial-tile: concat node '{nd.name}' has unsupported DMA view flags"
        if nd.inputs.size < 2 then
          throw s!"spatial-tile: concat node '{nd.name}' expected >= 2 inputs"
        let firstRole ← getRole vidRole nd.inputs[0]! nd.name
        if firstRole == .constAnchor then
          throw s!"spatial-tile: concat node '{nd.name}' cannot consume const_anchor"
        let firstSh ← getShape nd.inputs[0]! nd.name
        let mut syRef : PosRat := { num := 1, den := 1 }
        let mut sxRef : PosRat := { num := 1, den := 1 }
        if firstRole == .spatial then
          syRef ← getScale vidScaleY nd.inputs[0]! nd.name
          sxRef ← getScale vidScaleX nd.inputs[0]! nd.name
        for iv in nd.inputs do
          let r ← getRole vidRole iv nd.name
          let sh ← getShape iv nd.name
          if r != firstRole then
            throw s!"spatial-tile: concat node '{nd.name}' mixes spatial and non-spatial inputs"
          if sh.h != firstSh.h || sh.w != firstSh.w then
            throw s!"spatial-tile: concat node '{nd.name}' mismatched spatial shapes ({sh.h}x{sh.w} != {firstSh.h}x{firstSh.w})"
          if firstRole == .spatial then
            let sy ← getScale vidScaleY iv nd.name
            let sx ← getScale vidScaleX iv nd.name
            if sy != syRef || sx != sxRef then
              throw s!"spatial-tile: concat node '{nd.name}' mismatched spatial scales across inputs"
        if firstRole == .spatial then
          vidScaleY := vidScaleY.push (ov, syRef)
          vidScaleX := vidScaleX.push (ov, sxRef)
        vidRole := vidRole.push (ov, firstRole)
        blocks := blocks.push {
          kind := .cConcat ni desc.aliasable
          inVids := nd.inputs
          outVid := ov
          outShape := osh
          outRole := firstRole
        }
      | some ax =>
        throw s!"spatial-tile: concat node '{nd.name}' along spatial axis {ax} is not spatially local (only channel axis 1 is supported)"
      | none =>
        if nd.inputs.size != 1 then
          throw s!"spatial-tile: dmaView node '{nd.name}' expected 1 input, got {nd.inputs.size}"
        let iv := nd.inputs[0]!
        let inSh ← getShape iv nd.name
        let inRole ← getRole vidRole iv nd.name
        if iv == inVid && isConstAnchorNode inSh osh desc lbl then
          vidRole := vidRole.push (ov, .constAnchor)
          blocks := blocks.push {
            kind := .constAnchor ni
            inVids := #[iv]
            outVid := ov
            outShape := osh
            outRole := .constAnchor
          }
        else if let some (cBeg, cEnd, cStep) := matchChannelOnlySlice? inSh osh desc then
          if inRole == .constAnchor then
            throw s!"spatial-tile: slice node '{nd.name}' cannot consume const_anchor"
          if inRole == .spatial then
            let syIn ← getScale vidScaleY iv nd.name
            let sxIn ← getScale vidScaleX iv nd.name
            vidScaleY := vidScaleY.push (ov, syIn)
            vidScaleX := vidScaleX.push (ov, sxIn)
          vidRole := vidRole.push (ov, inRole)
          blocks := blocks.push {
            kind := .cSlice ni cBeg cEnd cStep
            inVids := #[iv]
            outVid := ov
            outShape := osh
            outRole := inRole
          }
        else
          throw s!"spatial-tile: unsupported spatial view op '{nd.name}' (label='{lbl}', {inSh.toArray.toList} -> {osh.toArray.toList}); spatial slice/reshape/transpose are not spatially local"

  -- Output MUST be spatial (cannot be a [1,C,1,1] constant or constAnchor)
  let outRole ← getRole vidRole outVid outName
  if outRole != .spatial then
    throw s!"spatial-tile: graph output '{outName}' is not a spatial tensor"
  let outSy ← getScale vidScaleY outVid outName
  let outSx ← getScale vidScaleX outVid outName
  let outAlignH := (inAlignH * outSy.num) / outSy.den
  let outAlignW := (inAlignW * outSx.num) / outSx.den
  if outAlignH == 0 || outAlignW == 0 then
    throw "spatial-tile: internal error: zero output alignment divisor"

  pure {
    inVid := inVid
    inName := inName
    inShape := inShape
    outVid := outVid
    outName := outName
    outShape := outShape
    vidShape := vidShape
    vidRole := vidRole
    blocks := blocks
    inAlignH := inAlignH
    inAlignW := inAlignW
    outAlignH := outAlignH
    outAlignW := outAlignW
  }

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
private def partitionOutputAxis (fullDim g align : Nat) (axisLabel : String) :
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
private def planTileGeometry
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

private def rewriteAneProgramForTile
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

-- ============================================================================
-- Main Spatial Tile Compiler Driver (Minimal Distinct Program Deduplication)
-- ============================================================================

/-- Compile an `AneProgram` into a 2D spatial tile grid with exact interior-only receptive-field
    halos, minimal distinct HWX program sharing (deduplicated by `(tileInH, tileInW)`), and full
    independent `Vane.Verify` + translation-validation verification on every distinct HWX program. -/
def compileSpatialTiledAneProgram
    (prog : AneProgram)
    (mode : SpatialTileMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String SpatialTiledProgram := do
  let grid ← match mode with
    | .off => throw "spatial-tile: compileSpatialTiledAneProgram called with mode=off"
    | .grid g => pure g

  let sa ← analyzeSpatialProgram prog grid
  let yBands ← partitionOutputAxis sa.outShape.h grid.gridH sa.outAlignH "H"
  let xBands ← partitionOutputAxis sa.outShape.w grid.gridW sa.outAlignW "W"

  let mut progCache : Array ((Nat × Nat) × Nat) := #[]
  let mut programs : Array CompiledTileProgram := #[]
  let mut tiles : Array TilePlacement := Array.mkEmpty (grid.gridH * grid.gridW)

  for gy in [:grid.gridH] do
    let (outY0, outY1) := yBands[gy]!
    let outH := outY1 - outY0
    for gx in [:grid.gridW] do
      let (outX0, outX1) := xBands[gx]!
      let outW := outX1 - outX0
      let (inY0, inX0, tileInH, tileInW, tileOutH, tileOutW, cropY, cropX) ←
        planTileGeometry prog.graph.target sa outY0 outY1 outX0 outX1

      let progIdx ← match progCache.find? fun e => e.1 == (tileInH, tileInW) with
        | some (_, idx) =>
          let some existing := programs[idx]?
            | throw s!"spatial-tile: internal error: missing cached program index {idx}"
          if existing.outH != tileOutH || existing.outW != tileOutW then
            throw s!"spatial-tile: internal error: program {existing.name} output shape {existing.outH}x{existing.outW} != {tileOutH}x{tileOutW}"
          pure idx
        | none =>
          let idx := programs.size
          let pName := s!"prog_{idx}"
          let (tileAne, rwOutH, rwOutW) ← rewriteAneProgramForTile prog sa tileInH tileInW
          if rwOutH != tileOutH || rwOutW != tileOutW then
            throw s!"spatial-tile: rewritten {pName} output dims ({rwOutH}x{rwOutW}) != verified ({tileOutH}x{tileOutW})"
          let (finalAne, cm) ← match compileAneProgram tileAne stripMode allowSequenceWStrip with
            | .ok res => pure res
            | .error err =>
              throw s!"spatial-tile: {pName} ({tileInH}x{tileInW} -> {tileOutH}x{tileOutW}) failed to compile: {err}"
          if cm.machine.inputSurfaces.size != 1 || cm.machine.outputs.size != 1 then
            throw s!"spatial-tile: {pName} compiled with unexpected I/O count ({cm.machine.inputSurfaces.size} in, {cm.machine.outputs.size} out)"
          let hwOutSh := cm.machine.outputs[0]!.shape
          if hwOutSh.c != sa.outShape.c || hwOutSh.h != tileOutH || hwOutSh.w != tileOutW then
            throw s!"spatial-tile: {pName} HWX output shape {hwOutSh.toArray.toList} != [1,{sa.outShape.c},{tileOutH},{tileOutW}]"
          let cp : CompiledTileProgram := {
            programIdx := idx
            name := pName
            hwxRelPath := s!"{pName}/program.hwx"
            inH := tileInH
            inW := tileInW
            outH := tileOutH
            outW := tileOutW
            tileProgram := tileAne
            aneProgram := finalAne
            compiled := cm
          }
          programs := programs.push cp
          progCache := progCache.push ((tileInH, tileInW), idx)
          pure idx

      tiles := tiles.push {
        name := s!"tile_{gy}_{gx}"
        gridY := gy
        gridX := gx
        programIdx := progIdx
        programName := s!"prog_{progIdx}"
        inY0 := inY0
        inX0 := inX0
        cropY := cropY
        cropX := cropX
        outY0 := outY0
        outX0 := outX0
        outH := outH
        outW := outW
      }

  let inMeta : TileSurfaceMeta := {
    name := sa.inName
    c := sa.inShape.c
    h := sa.inShape.h
    w := sa.inShape.w
    rowStride := alignUp (2 * sa.inShape.w) dmaLineBytes
  }
  let outMeta : TileSurfaceMeta := {
    name := sa.outName
    c := sa.outShape.c
    h := sa.outShape.h
    w := sa.outShape.w
    rowStride := alignUp (2 * sa.outShape.w) dmaLineBytes
  }

  pure {
    target := prog.graph.target
    grid := grid
    input := inMeta
    output := outMeta
    borderMode := "zero"
    programs := programs
    tiles := tiles
  }

-- ============================================================================
-- `tile_manifest.json` Renderer (`vane-runner run-tiled` Schema v1)
-- ============================================================================

private def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- RFC 8259 compliant JSON string escaper (escapes `"`, `\`, `\n`, `\r`, `\t`, and all U+0000..U+001F). -/
def escapeJsonStr (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      let code := c.toNat
      if code < 0x20 then
        let hi := hexDigitLower (code / 16)
        let lo := hexDigitLower (code % 16)
        ((acc ++ "\\u00").push hi).push lo
      else
        acc.push c
  ) ""

/-- Render `tile_manifest.json` matching `vane-runner run-tiled` schema v1 exactly. -/
def renderTileManifestJson (tiled : SpatialTiledProgram) : String :=
  let renderSurface (m : TileSurfaceMeta) : String :=
    "{\"name\": \"" ++ escapeJsonStr m.name ++
    "\", \"c\": " ++ toString m.c ++
    ", \"h\": " ++ toString m.h ++
    ", \"w\": " ++ toString m.w ++
    ", \"row_stride\": " ++ toString m.rowStride ++ "}"
  let progItems := tiled.programs.toList.map fun p =>
    "    {\"name\": \"" ++ escapeJsonStr p.name ++
    "\", \"hwx\": \"" ++ escapeJsonStr p.hwxRelPath ++
    "\", \"in_h\": " ++ toString p.inH ++
    ", \"in_w\": " ++ toString p.inW ++
    ", \"out_h\": " ++ toString p.outH ++
    ", \"out_w\": " ++ toString p.outW ++ "}"
  let tileItems := tiled.tiles.toList.map fun t =>
    "    {\"name\": \"" ++ escapeJsonStr t.name ++
    "\", \"program\": \"" ++ escapeJsonStr t.programName ++
    "\", \"in_y0\": " ++ toString t.inY0 ++
    ", \"in_x0\": " ++ toString t.inX0 ++
    ", \"crop_y\": " ++ toString t.cropY ++
    ", \"crop_x\": " ++ toString t.cropX ++
    ", \"out_y0\": " ++ toString t.outY0 ++
    ", \"out_x0\": " ++ toString t.outX0 ++
    ", \"out_h\": " ++ toString t.outH ++
    ", \"out_w\": " ++ toString t.outW ++ "}"
  "{\n" ++
  "  \"version\": 1,\n" ++
  "  \"input\": " ++ renderSurface tiled.input ++ ",\n" ++
  "  \"output\": " ++ renderSurface tiled.output ++ ",\n" ++
  "  \"border_mode\": \"" ++ escapeJsonStr tiled.borderMode ++ "\",\n" ++
  "  \"programs\": [\n" ++
  String.intercalate ",\n" progItems ++ "\n" ++
  "  ],\n" ++
  "  \"tiles\": [\n" ++
  String.intercalate ",\n" tileItems ++ "\n" ++
  "  ]\n" ++
  "}\n"

end Vane.Backend.SpatialTile
