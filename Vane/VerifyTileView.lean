module

public import Vane.VerifyTile

@[expose] public section

/-!
# Extended 2D Spatial Tiling Translation Validator with Spatial View Macros (`Vane.VerifyTileView`)

Extends `Vane.VerifyTile` with fail-closed, total translation validation for all 6 multi-node
spatial view macro blocks emitted by `Vane.Backend.SpatialTile` and extracted by
`Vane.Spec.extractMultiDagAne?`:
1. `d2sH` (3 nodes: `.reshape` → `.transpose #[0,2,1,3]` → `.reshape`), `[1, sH*cOut, H, W] -> [1, cOut, H*sH, W]`, `sH ≥ 2`, `upY = sH`.
2. `d2sW` (5 nodes: `.transpose #[0,1,3,2]` → `.reshape` → `.transpose #[0,2,1,3]` → `.reshape` → `.transpose #[0,1,3,2]`), `[1, sW*c1, H, W] -> [1, c1, H, W*sW]`, `sW ≥ 2`, `upX = sW`.
3. `s2dH` (3 nodes: `.reshape` → `.transpose #[0,2,1,3]` → `.reshape`), `[1, cIn, H*b, W] -> [1, b*cIn, H, W]`, `b ≥ 2`, `downY = b`.
4. `s2dW` (5 nodes: `.transpose #[0,1,3,2]` → `.reshape` → `.transpose #[0,2,1,3]` → `.reshape` → `.transpose #[0,1,3,2]`), `[1, cIn, H, W*b] -> [1, b*cIn, H, W]`, `b ≥ 2`, `downX = b`.
5. `upsampleH` (3 nodes: `.reshape` → `.hwConcat (axis=2, sh copies)` → `.reshape`), `[1, C, H, W] -> [1, C, H*sh, W]`, `sh ≥ 2`, `upY = sh`.
6. `upsampleW` (5 nodes: `.transpose #[0,1,3,2]` → `.reshape` → `.hwConcat (axis=2, sw copies)` → `.reshape` → `.transpose #[0,1,3,2]`), `[1, C, H, W] -> [1, C, H, W*sw]`, `sw ≥ 2`, `upX = sw`.

All single-node ops delegate directly to `Vane.VerifyTile.validateTileNodePair`.
Also adds manifest/surface hardening checks:
- Unique non-empty `p.name` and unique non-empty `p.hwxRelPath` across `tiled.programs`.
- Exact layout/span check on `p.compiled.machine.outputSurfaces[0]!` matching `packedOutTotalBytes`.

Outside the 5-module TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.VerifyTileView

open Vane.Binary
open Vane.Hwx
open Vane.Tiling
open Vane.Program
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.Spec

-- ============================================================================
-- 1. 1D Axis Scaling Helpers for View Macros
-- ============================================================================

/-- Exact 1D spatial validity propagation across a factor-`up` (`up ≥ 2`) spatial upsampling
    view macro (`d2sH`, `d2sW`, `upsampleH`, `upsampleW`). -/
def scaleUpAxis (st : AxisValidState) (up : Nat) : AxisValidState := {
  fullDim := st.fullDim * up
  tileDim := st.tileDim * up
  origin := st.origin * up
  validLo := st.validLo * up
  validHi := st.validHi * up
}

/-- Exact 1D spatial validity propagation across a factor-`b` (`b ≥ 2`) space-to-depth unshuffle
    macro (`s2dH`, `s2dW`), requiring exact `b`-divisibility on `fullDim`, `tileDim`, and `origin`. -/
def scaleDownAxis (st : AxisValidState) (b : Nat) : Except String AxisValidState := do
  if b < 2 then
    throw s!"verify-tile-view: space-to-depth block factor {b} < 2"
  if st.fullDim % b != 0 || st.tileDim % b != 0 || st.origin % b != 0 then
    throw s!"verify-tile-view: space-to-depth axis misalignment (full={st.fullDim}, tile={st.tileDim}, origin={st.origin}, b={b})"
  let outFull := st.fullDim / b
  let outTile := st.tileDim / b
  if outFull == 0 || outTile == 0 then
    throw "verify-tile-view: space-to-depth collapsed axis dimension to 0"
  let outOrig := st.origin / b
  let lo0 := max outOrig (ceilDiv st.validLo b)
  let hi0 := min (outOrig + outTile) (st.validHi / b)
  let vLo := if lo0 ≤ hi0 then lo0 else outOrig
  let vHi := if lo0 ≤ hi0 then hi0 else outOrig
  pure {
    fullDim := outFull
    tileDim := outTile
    origin := outOrig
    validLo := vLo
    validHi := vHi
  }

-- ============================================================================
-- 2. Single-Node `DagAneNode` Extractor Helpers & View Macro Validators
-- ============================================================================

/-- Extract fields of a `.reshape` node, returning `none` for all other constructors. -/
def asReshape? : DagAneNode → Option (ValueId × ValueId × TensorDims × TensorDims × Bool)
  | .reshape inId outId inDims outDims applyNorm => some (inId, outId, inDims, outDims, applyNorm)
  | _ => none

/-- Extract fields of a `.transpose` node, returning `none` for all other constructors. -/
def asTranspose? : DagAneNode → Option (ValueId × ValueId × TensorDims × TensorDims × Array Nat)
  | .transpose inId outId inDims outDims perm => some (inId, outId, inDims, outDims, perm)
  | _ => none

/-- Extract fields of an `.hwConcat` node, returning `none` for all other constructors. -/
def asHwConcat? : DagAneNode → Option (List ValueId × ValueId × List TensorDims × TensorDims × Nat)
  | .hwConcat inIds outId inDims outDims axis => some (inIds, outId, inDims, outDims, axis)
  | _ => none

/-- Unwrap a `.reshape` node via `asReshape?`, failing with `err` on all other constructors. -/
def withReshape {α : Type} (err : String) (nd : DagAneNode)
    (k : ValueId → ValueId → TensorDims → TensorDims → Bool → Except String α) : Except String α :=
  match asReshape? nd with
  | some (inId, outId, inDims, outDims, applyNorm) => k inId outId inDims outDims applyNorm
  | none => .error err

/-- Unwrap a `.transpose` node via `asTranspose?`, failing with `err` on all other constructors. -/
def withTranspose {α : Type} (err : String) (nd : DagAneNode)
    (k : ValueId → ValueId → TensorDims → TensorDims → Array Nat → Except String α) : Except String α :=
  match asTranspose? nd with
  | some (inId, outId, inDims, outDims, perm) => k inId outId inDims outDims perm
  | none => .error err

/-- Unwrap an `.hwConcat` node via `asHwConcat?`, failing with `err` on all other constructors. -/
def withHwConcat {α : Type} (err : String) (nd : DagAneNode)
    (k : List ValueId → ValueId → List TensorDims → TensorDims → Nat → Except String α) : Except String α :=
  match asHwConcat? nd with
  | some (inIds, outId, inDims, outDims, axis) => k inIds outId inDims outDims axis
  | none => .error err

/-- Validate a 3-node `d2sH` macro block (`[1, sH*cOut, H, W] -> [1, cOut, H*sH, W]`, `sH ≥ 2`). -/
def validateD2sH (env : List (ValueId × TileValState))
    (f0 f1 f2 t0 t1 t2 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed d2sH macro sequence at %{f2.outId}"
  withReshape err f0 fun fIn0 fV0 fInD fD0 fN0 =>
  withTranspose err f1 fun fIn1 fV1 fD1In fD1 fP1 =>
  withReshape err f2 fun fIn2 fOut fD2In fOutD fN2 =>
  withReshape err t0 fun tIn0 tV0 tInD tD0 tN0 =>
  withTranspose err t1 fun tIn1 tV1 tD1In tD1 tP1 =>
  withReshape err t2 fun tIn2 tOut tD2In tOutD tN2 => do
  if fIn0 != tIn0 || fV0 != tV0 || fIn1 != fV0 || tIn1 != tV0 ||
     fV1 != tV1 || fIn2 != fV1 || tIn2 != tV1 || fOut != tOut then
    throw s!"verify-tile-view: d2sH node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome then
    throw s!"verify-tile-view: d2sH internal value shadows live state at %{fOut}"
  if fN0 != false || tN0 != false || fN2 != false || tN2 != false then
    throw s!"verify-tile-view: d2sH unexpected applyNorm flag at %{fOut}"
  if fP1 != #[0, 2, 1, 3] || tP1 != #[0, 2, 1, 3] then
    throw s!"verify-tile-view: d2sH transpose perm mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: d2sH %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let cOut := fOutD.c
    if cOut == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: d2sH %{fOut} zero dimension"
    if fOutD.h % yIn.fullDim != 0 then
      throw s!"verify-tile-view: d2sH %{fOut} output height {fOutD.h} not divisible by {yIn.fullDim}"
    let sH := fOutD.h / yIn.fullDim
    if sH < 2 then
      throw s!"verify-tile-view: d2sH %{fOut} scale factor sH={sH} < 2"
    let fExpIn : TensorDims := { c := sH * cOut, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := sH, h := cOut * yIn.fullDim, w := xIn.fullDim }
    let fExp1 : TensorDims := { c := cOut * yIn.fullDim, h := sH, w := xIn.fullDim }
    let fExpOut : TensorDims := { c := cOut, h := yIn.fullDim * sH, w := xIn.fullDim }
    let tExpIn : TensorDims := { c := sH * cOut, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := sH, h := cOut * yIn.tileDim, w := xIn.tileDim }
    let tExp1 : TensorDims := { c := cOut * yIn.tileDim, h := sH, w := xIn.tileDim }
    let tExpOut : TensorDims := { c := cOut, h := yIn.tileDim * sH, w := xIn.tileDim }
    if fInD != fExpIn || fD0 != fExp0 || fD1In != fExp0 || fD1 != fExp1 || fD2In != fExp1 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tD1In != tExp0 || tD1 != tExp1 || tD2In != tExp1 || tOutD != tExpOut then
      throw s!"verify-tile-view: d2sH %{fOut} reshape/transpose dims mismatch"
    pure ((fOut, .spatial (scaleUpAxis yIn sH) xIn) :: env)
  | _ =>
    throw s!"verify-tile-view: d2sH %{fOut} requires spatial input"

/-- Validate a 3-node `s2dH` macro block (`[1, cIn, H*b, W] -> [1, b*cIn, H, W]`, `b ≥ 2`). -/
def validateS2dH (env : List (ValueId × TileValState))
    (f0 f1 f2 t0 t1 t2 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed s2dH macro sequence at %{f2.outId}"
  withReshape err f0 fun fIn0 fV0 fInD fD0 fN0 =>
  withTranspose err f1 fun fIn1 fV1 fD1In fD1 fP1 =>
  withReshape err f2 fun fIn2 fOut fD2In fOutD fN2 =>
  withReshape err t0 fun tIn0 tV0 tInD tD0 tN0 =>
  withTranspose err t1 fun tIn1 tV1 tD1In tD1 tP1 =>
  withReshape err t2 fun tIn2 tOut tD2In tOutD tN2 => do
  if fIn0 != tIn0 || fV0 != tV0 || fIn1 != fV0 || tIn1 != tV0 ||
     fV1 != tV1 || fIn2 != fV1 || tIn2 != tV1 || fOut != tOut then
    throw s!"verify-tile-view: s2dH node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome then
    throw s!"verify-tile-view: s2dH internal value shadows live state at %{fOut}"
  if fN0 != false || tN0 != false || fN2 != false || tN2 != false then
    throw s!"verify-tile-view: s2dH unexpected applyNorm flag at %{fOut}"
  if fP1 != #[0, 2, 1, 3] || tP1 != #[0, 2, 1, 3] then
    throw s!"verify-tile-view: s2dH transpose perm mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: s2dH %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let cIn := fInD.c
    if cIn == 0 || fOutD.h == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: s2dH %{fOut} zero dimension"
    if yIn.fullDim % fOutD.h != 0 then
      throw s!"verify-tile-view: s2dH %{fOut} input height {yIn.fullDim} not divisible by {fOutD.h}"
    let b := yIn.fullDim / fOutD.h
    let yOut ← scaleDownAxis yIn b
    let fHOut := yOut.fullDim
    let tHOut := yOut.tileDim
    let fExpIn : TensorDims := { c := cIn, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := cIn * fHOut, h := b, w := xIn.fullDim }
    let fExp1 : TensorDims := { c := b, h := cIn * fHOut, w := xIn.fullDim }
    let fExpOut : TensorDims := { c := b * cIn, h := fHOut, w := xIn.fullDim }
    let tExpIn : TensorDims := { c := cIn, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := cIn * tHOut, h := b, w := xIn.tileDim }
    let tExp1 : TensorDims := { c := b, h := cIn * tHOut, w := xIn.tileDim }
    let tExpOut : TensorDims := { c := b * cIn, h := tHOut, w := xIn.tileDim }
    if fInD != fExpIn || fD0 != fExp0 || fD1In != fExp0 || fD1 != fExp1 || fD2In != fExp1 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tD1In != tExp0 || tD1 != tExp1 || tD2In != tExp1 || tOutD != tExpOut then
      throw s!"verify-tile-view: s2dH %{fOut} reshape/transpose dims mismatch"
    pure ((fOut, .spatial yOut xIn) :: env)
  | _ =>
    throw s!"verify-tile-view: s2dH %{fOut} requires spatial input"

/-- Validate a 3-node `upsampleH` macro block (`[1, C, H, W] -> [1, C, H*sh, W]`, `sh ≥ 2`). -/
def validateUpsampleH (env : List (ValueId × TileValState))
    (f0 f1 f2 t0 t1 t2 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed upsampleH macro sequence at %{f2.outId}"
  withReshape err f0 fun fIn0 fV0 fInD fD0 fN0 =>
  withHwConcat err f1 fun fInIds fV1 fCatInDs fD1 fAx =>
  withReshape err f2 fun fIn2 fOut fD2In fOutD fN2 =>
  withReshape err t0 fun tIn0 tV0 tInD tD0 tN0 =>
  withHwConcat err t1 fun tInIds tV1 tCatInDs tD1 tAx =>
  withReshape err t2 fun tIn2 tOut tD2In tOutD tN2 => do
  if fIn0 != tIn0 || fV0 != tV0 || fV1 != tV1 || fIn2 != fV1 || tIn2 != tV1 || fOut != tOut then
    throw s!"verify-tile-view: upsampleH node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome then
    throw s!"verify-tile-view: upsampleH internal value shadows live state at %{fOut}"
  if fN0 != false || tN0 != false || fN2 != false || tN2 != false then
    throw s!"verify-tile-view: upsampleH unexpected applyNorm flag at %{fOut}"
  if fAx != 2 || tAx != 2 then
    throw s!"verify-tile-view: upsampleH hwConcat axis must be 2 at %{fOut}"
  let sh := fInIds.length
  if sh < 2 || fInIds != List.replicate sh fV0 || tInIds != List.replicate sh tV0 then
    throw s!"verify-tile-view: upsampleH hwConcat input list mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: upsampleH %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let c := fInD.c
    if c == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: upsampleH %{fOut} zero dimension"
    let fExpIn : TensorDims := { c := c, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := c * yIn.fullDim, h := 1, w := xIn.fullDim }
    let fExp1 : TensorDims := { c := c * yIn.fullDim, h := sh, w := xIn.fullDim }
    let fExpOut : TensorDims := { c := c, h := yIn.fullDim * sh, w := xIn.fullDim }
    let tExpIn : TensorDims := { c := c, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := c * yIn.tileDim, h := 1, w := xIn.tileDim }
    let tExp1 : TensorDims := { c := c * yIn.tileDim, h := sh, w := xIn.tileDim }
    let tExpOut : TensorDims := { c := c, h := yIn.tileDim * sh, w := xIn.tileDim }
    if fInD != fExpIn || fD0 != fExp0 || fCatInDs != List.replicate sh fExp0 ||
       fD1 != fExp1 || fD2In != fExp1 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tCatInDs != List.replicate sh tExp0 ||
       tD1 != tExp1 || tD2In != tExp1 || tOutD != tExpOut then
      throw s!"verify-tile-view: upsampleH %{fOut} reshape/hwConcat dims mismatch"
    pure ((fOut, .spatial (scaleUpAxis yIn sh) xIn) :: env)
  | _ =>
    throw s!"verify-tile-view: upsampleH %{fOut} requires spatial input"

/-- Validate a 5-node `d2sW` macro block (`[1, sW*c1, H, W] -> [1, c1, H, W*sW]`, `sW ≥ 2`). -/
def validateD2sW (env : List (ValueId × TileValState))
    (f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed d2sW macro sequence at %{f4.outId}"
  withTranspose err f0 fun fIn0 fV0 fInD fD0 fP0 =>
  withReshape err f1 fun fIn1 fV1 fD1In fD1 fN1 =>
  withTranspose err f2 fun fIn2 fV2 fD2In fD2 fP2 =>
  withReshape err f3 fun fIn3 fV3 fD3In fD3 fN3 =>
  withTranspose err f4 fun fIn4 fOut fD4In fOutD fP4 =>
  withTranspose err t0 fun tIn0 tV0 tInD tD0 tP0 =>
  withReshape err t1 fun tIn1 tV1 tD1In tD1 tN1 =>
  withTranspose err t2 fun tIn2 tV2 tD2In tD2 tP2 =>
  withReshape err t3 fun tIn3 tV3 tD3In tD3 tN3 =>
  withTranspose err t4 fun tIn4 tOut tD4In tOutD tP4 => do
  if fIn0 != tIn0 || fV0 != tV0 || fIn1 != fV0 || tIn1 != tV0 ||
     fV1 != tV1 || fIn2 != fV1 || tIn2 != tV1 ||
     fV2 != tV2 || fIn3 != fV2 || tIn3 != tV2 ||
     fV3 != tV3 || fIn4 != fV3 || tIn4 != tV3 || fOut != tOut then
    throw s!"verify-tile-view: d2sW node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome ||
     (lookupTileState env fV2).isSome || (lookupTileState env fV3).isSome then
    throw s!"verify-tile-view: d2sW internal value shadows live state at %{fOut}"
  if fN1 != false || tN1 != false || fN3 != false || tN3 != false then
    throw s!"verify-tile-view: d2sW unexpected applyNorm flag at %{fOut}"
  if fP0 != #[0, 1, 3, 2] || tP0 != #[0, 1, 3, 2] ||
     fP2 != #[0, 2, 1, 3] || tP2 != #[0, 2, 1, 3] ||
     fP4 != #[0, 1, 3, 2] || tP4 != #[0, 1, 3, 2] then
    throw s!"verify-tile-view: d2sW transpose perm mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: d2sW %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let c1 := fOutD.c
    if c1 == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: d2sW %{fOut} zero dimension"
    if fOutD.w % xIn.fullDim != 0 then
      throw s!"verify-tile-view: d2sW %{fOut} output width {fOutD.w} not divisible by {xIn.fullDim}"
    let sW := fOutD.w / xIn.fullDim
    if sW < 2 then
      throw s!"verify-tile-view: d2sW %{fOut} scale factor sW={sW} < 2"
    let fExpIn : TensorDims := { c := sW * c1, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := sW * c1, h := xIn.fullDim, w := yIn.fullDim }
    let fExp1 : TensorDims := { c := sW, h := c1 * xIn.fullDim, w := yIn.fullDim }
    let fExp2 : TensorDims := { c := c1 * xIn.fullDim, h := sW, w := yIn.fullDim }
    let fExp3 : TensorDims := { c := c1, h := xIn.fullDim * sW, w := yIn.fullDim }
    let fExpOut : TensorDims := { c := c1, h := yIn.fullDim, w := xIn.fullDim * sW }
    let tExpIn : TensorDims := { c := sW * c1, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := sW * c1, h := xIn.tileDim, w := yIn.tileDim }
    let tExp1 : TensorDims := { c := sW, h := c1 * xIn.tileDim, w := yIn.tileDim }
    let tExp2 : TensorDims := { c := c1 * xIn.tileDim, h := sW, w := yIn.tileDim }
    let tExp3 : TensorDims := { c := c1, h := xIn.tileDim * sW, w := yIn.tileDim }
    let tExpOut : TensorDims := { c := c1, h := yIn.tileDim, w := xIn.tileDim * sW }
    if fInD != fExpIn || fD0 != fExp0 || fD1In != fExp0 || fD1 != fExp1 || fD2In != fExp1 ||
       fD2 != fExp2 || fD3In != fExp2 || fD3 != fExp3 || fD4In != fExp3 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tD1In != tExp0 || tD1 != tExp1 || tD2In != tExp1 ||
       tD2 != tExp2 || tD3In != tExp2 || tD3 != tExp3 || tD4In != tExp3 || tOutD != tExpOut then
      throw s!"verify-tile-view: d2sW %{fOut} reshape/transpose dims mismatch"
    pure ((fOut, .spatial yIn (scaleUpAxis xIn sW)) :: env)
  | _ =>
    throw s!"verify-tile-view: d2sW %{fOut} requires spatial input"

/-- Validate a 5-node `s2dW` macro block (`[1, cIn, H, W*b] -> [1, b*cIn, H, W]`, `b ≥ 2`). -/
def validateS2dW (env : List (ValueId × TileValState))
    (f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed s2dW macro sequence at %{f4.outId}"
  withTranspose err f0 fun fIn0 fV0 fInD fD0 fP0 =>
  withReshape err f1 fun fIn1 fV1 fD1In fD1 fN1 =>
  withTranspose err f2 fun fIn2 fV2 fD2In fD2 fP2 =>
  withReshape err f3 fun fIn3 fV3 fD3In fD3 fN3 =>
  withTranspose err f4 fun fIn4 fOut fD4In fOutD fP4 =>
  withTranspose err t0 fun tIn0 tV0 tInD tD0 tP0 =>
  withReshape err t1 fun tIn1 tV1 tD1In tD1 tN1 =>
  withTranspose err t2 fun tIn2 tV2 tD2In tD2 tP2 =>
  withReshape err t3 fun tIn3 tV3 tD3In tD3 tN3 =>
  withTranspose err t4 fun tIn4 tOut tD4In tOutD tP4 => do
  if fIn0 != tIn0 || fV0 != tV0 || fIn1 != fV0 || tIn1 != tV0 ||
     fV1 != tV1 || fIn2 != fV1 || tIn2 != tV1 ||
     fV2 != tV2 || fIn3 != fV2 || tIn3 != tV2 ||
     fV3 != tV3 || fIn4 != fV3 || tIn4 != tV3 || fOut != tOut then
    throw s!"verify-tile-view: s2dW node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome ||
     (lookupTileState env fV2).isSome || (lookupTileState env fV3).isSome then
    throw s!"verify-tile-view: s2dW internal value shadows live state at %{fOut}"
  if fN1 != false || tN1 != false || fN3 != false || tN3 != false then
    throw s!"verify-tile-view: s2dW unexpected applyNorm flag at %{fOut}"
  if fP0 != #[0, 1, 3, 2] || tP0 != #[0, 1, 3, 2] ||
     fP2 != #[0, 2, 1, 3] || tP2 != #[0, 2, 1, 3] ||
     fP4 != #[0, 1, 3, 2] || tP4 != #[0, 1, 3, 2] then
    throw s!"verify-tile-view: s2dW transpose perm mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: s2dW %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let cIn := fInD.c
    if cIn == 0 || fOutD.w == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: s2dW %{fOut} zero dimension"
    if xIn.fullDim % fOutD.w != 0 then
      throw s!"verify-tile-view: s2dW %{fOut} input width {xIn.fullDim} not divisible by {fOutD.w}"
    let b := xIn.fullDim / fOutD.w
    let xOut ← scaleDownAxis xIn b
    let fWOut := xOut.fullDim
    let tWOut := xOut.tileDim
    let fExpIn : TensorDims := { c := cIn, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := cIn, h := xIn.fullDim, w := yIn.fullDim }
    let fExp1 : TensorDims := { c := cIn * fWOut, h := b, w := yIn.fullDim }
    let fExp2 : TensorDims := { c := b, h := cIn * fWOut, w := yIn.fullDim }
    let fExp3 : TensorDims := { c := b * cIn, h := fWOut, w := yIn.fullDim }
    let fExpOut : TensorDims := { c := b * cIn, h := yIn.fullDim, w := fWOut }
    let tExpIn : TensorDims := { c := cIn, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := cIn, h := xIn.tileDim, w := yIn.tileDim }
    let tExp1 : TensorDims := { c := cIn * tWOut, h := b, w := yIn.tileDim }
    let tExp2 : TensorDims := { c := b, h := cIn * tWOut, w := yIn.tileDim }
    let tExp3 : TensorDims := { c := b * cIn, h := tWOut, w := yIn.tileDim }
    let tExpOut : TensorDims := { c := b * cIn, h := yIn.tileDim, w := tWOut }
    if fInD != fExpIn || fD0 != fExp0 || fD1In != fExp0 || fD1 != fExp1 || fD2In != fExp1 ||
       fD2 != fExp2 || fD3In != fExp2 || fD3 != fExp3 || fD4In != fExp3 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tD1In != tExp0 || tD1 != tExp1 || tD2In != tExp1 ||
       tD2 != tExp2 || tD3In != tExp2 || tD3 != tExp3 || tD4In != tExp3 || tOutD != tExpOut then
      throw s!"verify-tile-view: s2dW %{fOut} reshape/transpose dims mismatch"
    pure ((fOut, .spatial yIn xOut) :: env)
  | _ =>
    throw s!"verify-tile-view: s2dW %{fOut} requires spatial input"

/-- Validate a 5-node `upsampleW` macro block (`[1, C, H, W] -> [1, C, H, W*sw]`, `sw ≥ 2`). -/
def validateUpsampleW (env : List (ValueId × TileValState))
    (f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  let err := s!"verify-tile-view: malformed upsampleW macro sequence at %{f4.outId}"
  withTranspose err f0 fun fIn0 fV0 fInD fD0 fP0 =>
  withReshape err f1 fun fIn1 fV1 fD1In fD1 fN1 =>
  withHwConcat err f2 fun fInIds fV2 fCatInDs fD2 fAx =>
  withReshape err f3 fun fIn3 fV3 fD3In fD3 fN3 =>
  withTranspose err f4 fun fIn4 fOut fD4In fOutD fP4 =>
  withTranspose err t0 fun tIn0 tV0 tInD tD0 tP0 =>
  withReshape err t1 fun tIn1 tV1 tD1In tD1 tN1 =>
  withHwConcat err t2 fun tInIds tV2 tCatInDs tD2 tAx =>
  withReshape err t3 fun tIn3 tV3 tD3In tD3 tN3 =>
  withTranspose err t4 fun tIn4 tOut tD4In tOutD tP4 => do
  if fIn0 != tIn0 || fV0 != tV0 || fIn1 != fV0 || tIn1 != tV0 ||
     fV1 != tV1 || fV2 != tV2 || fIn3 != fV2 || tIn3 != tV2 ||
     fV3 != tV3 || fIn4 != fV3 || tIn4 != tV3 || fOut != tOut then
    throw s!"verify-tile-view: upsampleW node chain/ValueId mismatch at %{fOut}"
  if (lookupTileState env fV0).isSome || (lookupTileState env fV1).isSome ||
     (lookupTileState env fV2).isSome || (lookupTileState env fV3).isSome then
    throw s!"verify-tile-view: upsampleW internal value shadows live state at %{fOut}"
  if fN1 != false || tN1 != false || fN3 != false || tN3 != false then
    throw s!"verify-tile-view: upsampleW unexpected applyNorm flag at %{fOut}"
  if fAx != 2 || tAx != 2 then
    throw s!"verify-tile-view: upsampleW hwConcat axis must be 2 at %{fOut}"
  if fP0 != #[0, 1, 3, 2] || tP0 != #[0, 1, 3, 2] ||
     fP4 != #[0, 1, 3, 2] || tP4 != #[0, 1, 3, 2] then
    throw s!"verify-tile-view: upsampleW transpose perm mismatch at %{fOut}"
  let sw := fInIds.length
  if sw < 2 || fInIds != List.replicate sw fV1 || tInIds != List.replicate sw tV1 then
    throw s!"verify-tile-view: upsampleW hwConcat input list mismatch at %{fOut}"
  let inSt ← match lookupTileState env fIn0 with
    | some s => pure s
    | none => throw s!"verify-tile-view: upsampleW %{fOut} missing state for input %{fIn0}"
  match inSt with
  | .spatial yIn xIn =>
    let c := fInD.c
    if c == 0 || yIn.fullDim == 0 || xIn.fullDim == 0 || yIn.tileDim == 0 || xIn.tileDim == 0 then
      throw s!"verify-tile-view: upsampleW %{fOut} zero dimension"
    let fExpIn : TensorDims := { c := c, h := yIn.fullDim, w := xIn.fullDim }
    let fExp0 : TensorDims := { c := c, h := xIn.fullDim, w := yIn.fullDim }
    let fExp1 : TensorDims := { c := c * xIn.fullDim, h := 1, w := yIn.fullDim }
    let fExp2 : TensorDims := { c := c * xIn.fullDim, h := sw, w := yIn.fullDim }
    let fExp3 : TensorDims := { c := c, h := xIn.fullDim * sw, w := yIn.fullDim }
    let fExpOut : TensorDims := { c := c, h := yIn.fullDim, w := xIn.fullDim * sw }
    let tExpIn : TensorDims := { c := c, h := yIn.tileDim, w := xIn.tileDim }
    let tExp0 : TensorDims := { c := c, h := xIn.tileDim, w := yIn.tileDim }
    let tExp1 : TensorDims := { c := c * xIn.tileDim, h := 1, w := yIn.tileDim }
    let tExp2 : TensorDims := { c := c * xIn.tileDim, h := sw, w := yIn.tileDim }
    let tExp3 : TensorDims := { c := c, h := xIn.tileDim * sw, w := yIn.tileDim }
    let tExpOut : TensorDims := { c := c, h := yIn.tileDim, w := xIn.tileDim * sw }
    if fInD != fExpIn || fD0 != fExp0 || fD1In != fExp0 || fD1 != fExp1 ||
       fCatInDs != List.replicate sw fExp1 || fD2 != fExp2 || fD3In != fExp2 ||
       fD3 != fExp3 || fD4In != fExp3 || fOutD != fExpOut ||
       tInD != tExpIn || tD0 != tExp0 || tD1In != tExp0 || tD1 != tExp1 ||
       tCatInDs != List.replicate sw tExp1 || tD2 != tExp2 || tD3In != tExp2 ||
       tD3 != tExp3 || tD4In != tExp3 || tOutD != tExpOut then
      throw s!"verify-tile-view: upsampleW %{fOut} reshape/hwConcat/transpose dims mismatch"
    pure ((fOut, .spatial yIn (scaleUpAxis xIn sw)) :: env)
  | _ =>
    throw s!"verify-tile-view: upsampleW %{fOut} requires spatial input"

/-- Dispatch a 3-node H-axis view macro (`d2sH`, `s2dH`, or `upsampleH`). -/
def validateMacroH3 (env : List (ValueId × TileValState))
    (f0 f1 f2 t0 t1 t2 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  match asTranspose? f1 with
  | some _ =>
    match asReshape? f0, asReshape? f2 with
    | some (_, _, fInD, _, _), some (_, _, _, fOutD, _) =>
      if fOutD.h > fInD.h then
        validateD2sH env f0 f1 f2 t0 t1 t2
      else
        validateS2dH env f0 f1 f2 t0 t1 t2
    | _, _ =>
      throw s!"verify-tile-view: unsupported 3-node H-axis view macro at %{f2.outId}"
  | none =>
    match asHwConcat? f1 with
    | some _ => validateUpsampleH env f0 f1 f2 t0 t1 t2
    | none =>
      throw s!"verify-tile-view: unsupported 3-node H-axis view macro at %{f2.outId}"

/-- Dispatch a 5-node W-axis view macro (`d2sW`, `s2dW`, or `upsampleW`). -/
def validateMacroW5 (env : List (ValueId × TileValState))
    (f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode) : Except String (List (ValueId × TileValState)) :=
  match asTranspose? f2 with
  | some _ =>
    match asTranspose? f0, asTranspose? f4 with
    | some (_, _, fInD, _, _), some (_, _, _, fOutD, _) =>
      if fOutD.w > fInD.w then
        validateD2sW env f0 f1 f2 f3 f4 t0 t1 t2 t3 t4
      else
        validateS2dW env f0 f1 f2 f3 f4 t0 t1 t2 t3 t4
    | _, _ =>
      throw s!"verify-tile-view: unsupported 5-node W-axis view macro at %{f4.outId}"
  | none =>
    match asHwConcat? f2 with
    | some _ => validateUpsampleW env f0 f1 f2 f3 f4 t0 t1 t2 t3 t4
    | none =>
      throw s!"verify-tile-view: unsupported 5-node W-axis view macro at %{f4.outId}"

/-- Walk full-frame and tile `DagAneNode` lists in lockstep, validating all 6 spatial view macro
    blocks (`d2sH`, `d2sW`, `s2dH`, `s2dW`, `upsampleH`, `upsampleW`) and delegating all single-node
    steps to `Vane.VerifyTile.validateTileNodePair`. -/
def validateTileNodesWithViews (env : List (ValueId × TileValState)) :
    List DagAneNode → List DagAneNode → Except String (List (ValueId × TileValState))
  | [], [] => .ok env
  | f0 :: fRest, t0 :: tRest =>
    if (asTranspose? f0).isSome && (asTranspose? t0).isSome then
      match fRest, tRest with
      | f1 :: f2 :: f3 :: f4 :: fTail, t1 :: t2 :: t3 :: t4 :: tTail => do
        let env' ← validateMacroW5 env f0 f1 f2 f3 f4 t0 t1 t2 t3 t4
        validateTileNodesWithViews env' fTail tTail
      | _, _ =>
        throw s!"verify-tile-view: incomplete 5-node W-axis view macro at %{f0.outId}"
    else if (asReshape? f0).isSome && (asReshape? t0).isSome then
      match fRest, tRest with
      | f1 :: f2 :: fTail, t1 :: t2 :: tTail => do
        let env' ← validateMacroH3 env f0 f1 f2 t0 t1 t2
        validateTileNodesWithViews env' fTail tTail
      | _, _ =>
        throw s!"verify-tile-view: incomplete 3-node H-axis view macro at %{f0.outId}"
    else do
      let env' ← validateTileNodePair env f0 t0
      validateTileNodesWithViews env' fRest tRest
  | _, _ =>
    throw "verify-tile-view: node count mismatch between full program and tile program"

-- ============================================================================
-- 3. Manifest & Output-Surface Hardening Checks
-- ============================================================================

/-- Validate that every compiled tile program has a safe, non-empty unique `name` and a
    matching canonical `hwxRelPath` (`"<name>/program.hwx"`). -/
def validateUniqueProgramMeta (seenNames seenPaths : List String) :
    List CompiledTileProgram → Except String Unit
  | [] => .ok ()
  | p :: rest => do
    if p.name.isEmpty then
      throw s!"verify-tile-view: program[{p.programIdx}] has empty name"
    if p.name == "." || p.name == ".." ||
       (p.name.any fun c => c == '/' || c == '\\' || c.toNat == 0) then
      throw s!"verify-tile-view: program[{p.programIdx}] has unsafe program name '{p.name}'"
    if seenNames.contains p.name then
      throw s!"verify-tile-view: duplicate program name '{p.name}'"
    if p.hwxRelPath.isEmpty then
      throw s!"verify-tile-view: program '{p.name}' has empty hwxRelPath"
    if p.hwxRelPath != p.name ++ "/program.hwx" then
      throw s!"verify-tile-view: program '{p.name}' hwxRelPath '{p.hwxRelPath}' != expected '{p.name}/program.hwx'"
    if seenPaths.contains p.hwxRelPath then
      throw s!"verify-tile-view: duplicate hwxRelPath '{p.hwxRelPath}'"
    validateUniqueProgramMeta (p.name :: seenNames) (p.hwxRelPath :: seenPaths) rest

/-- Validate that `p.compiled.machine.outputSurfaces[0]!` has exact layout and byte span matching
    `packedOutTotalBytes tileDesc.outputs` and `(totalOutC, p.outH, p.outW)` (matching
    `internal/ane/tiled.go` surface checks). -/
def validateProgramOutputSurfaceLayout (totalOutC : Nat) (p : CompiledTileProgram)
    (tileDesc : MultiDagAneDesc) : Except String Unit := do
  if p.compiled.machine.outputSurfaces.size != 1 then
    throw s!"verify-tile-view: program '{p.name}' expected 1 machine output surface, got {p.compiled.machine.outputSurfaces.size}"
  let s := p.compiled.machine.outputSurfaces[0]!
  let totalPacked := packedOutTotalBytes tileDesc.outputs
  let expDims : TensorDims := { c := totalOutC, h := p.outH, w := p.outW }
  if s.direction != .output || s.n != 1 ||
     s.channels.toNat != totalOutC || s.height.toNat != p.outH || s.width.toNat != p.outW ||
     s.rowStride.toNat != surfRow expDims || s.planeStride.toNat != surfPlane expDims ||
     s.batchStride.toNat != totalPacked || totalPacked != surfSpan expDims then
    throw s!"verify-tile-view: program '{p.name}' output surface '{s.symbolName}' layout/span mismatch (span={s.batchStride.toNat}, packed={totalPacked})"

/-- Validate `outputSurfaces[0]!` layout/span for every compiled tile program in lockstep with `tileDescs`. -/
def validateAllProgramOutputSurfaces (totalOutC : Nat) :
    List CompiledTileProgram → List MultiDagAneDesc → Except String Unit
  | [], [] => .ok ()
  | p :: ps, d :: ds => do
    validateProgramOutputSurfaceLayout totalOutC p d
    validateAllProgramOutputSurfaces totalOutC ps ds
  | _, _ => throw "verify-tile-view: program/tileDesc count mismatch"

-- ============================================================================
-- 4. Per-Tile & Full `SpatialTiledProgram` Validation with Spatial View Macros
-- ============================================================================

/-- Validate one concrete tile placement `t` against `fullDesc` and its referenced compiled program,
    propagating exact 2D spatial validity through all single-node ops AND all 6 spatial view macros. -/
def validateOneTileWithViews
    (fullDesc : MultiDagAneDesc) (programs : Array CompiledTileProgram)
    (tileDescs : Array MultiDagAneDesc) (fullOutH fullOutW : Nat)
    (t : TilePlacement) : Except String Unit := do
  let p ← match programs[t.programIdx]? with
    | some p => pure p
    | none => throw s!"verify-tile-view: tile '{t.name}' programIdx {t.programIdx} out of bounds ({programs.size})"
  let tileDesc ← match tileDescs[t.programIdx]? with
    | some d => pure d
    | none => throw s!"verify-tile-view: tile '{t.name}' missing tileDesc for programIdx {t.programIdx}"
  if t.programName != p.name then
    throw s!"verify-tile-view: tile '{t.name}' programName '{t.programName}' != '{p.name}'"
  let fullIn ← match fullDesc.inputs[0]? with
    | some x => pure x
    | none => throw "verify-tile-view: full program has no inputs"
  if t.inY0 + p.inH > fullIn.dims.h || t.inX0 + p.inW > fullIn.dims.w then
    throw s!"verify-tile-view: tile '{t.name}' input window [{t.inY0}+{p.inH}, {t.inX0}+{p.inW}] exceeds full input ({fullIn.dims.h}x{fullIn.dims.w})"
  if t.cropY + t.outH > p.outH || t.cropX + t.outW > p.outW then
    throw s!"verify-tile-view: tile '{t.name}' crop [{t.cropY}+{t.outH}, {t.cropX}+{t.outW}] exceeds program output ({p.outH}x{p.outW})"
  let initY : AxisValidState := {
    fullDim := fullIn.dims.h, tileDim := p.inH,
    origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH
  }
  let initX : AxisValidState := {
    fullDim := fullIn.dims.w, tileDim := p.inW,
    origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW
  }
  let envFinal ← validateTileNodesWithViews [(fullIn.id, .spatial initY initX)]
    fullDesc.nodes.toList tileDesc.nodes.toList
  validateTileOutputsCovered envFinal p t fullOutH fullOutW fullDesc.outputs.toList

/-- Validate every tile placement in `tiles` with spatial view macro support. -/
def validateAllTilesWithViews
    (fullDesc : MultiDagAneDesc) (programs : Array CompiledTileProgram)
    (tileDescs : Array MultiDagAneDesc) (fullOutH fullOutW : Nat) :
    List TilePlacement → Except String Unit
  | [] => .ok ()
  | t :: rest => do
    validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW t
    validateAllTilesWithViews fullDesc programs tileDescs fullOutH fullOutW rest

/-- Fail-closed, total 2D spatial tile translation validator supporting all single-node ops from
    `Vane.VerifyTile` AND all 6 spatial view macro blocks (`d2sH`, `d2sW`, `s2dH`, `s2dW`,
    `upsampleH`, `upsampleW`), plus manifest uniqueness and output-surface span hardening. -/
def validateSpatialTiledWithViews (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String Unit := do
  if tiled.target != prog.graph.target then
    throw s!"verify-tile-view: tiled target {tiled.target.name} != program target {prog.graph.target.name}"
  if tiled.borderMode != "zero" then
    throw s!"verify-tile-view: unsupported borderMode '{tiled.borderMode}' (only 'zero' is verified)"
  if tiled.programs.isEmpty then
    throw "verify-tile-view: tiled program list is empty"
  validateUniqueProgramMeta [] [] tiled.programs.toList
  validateGraphInputsAndBatch1 prog
  let fullDesc ← match extractMultiDagAne? prog with
    | some d => pure d
    | none => throw "verify-tile-view: full program is outside MultiDagAneProgram"
  if fullDesc.inputs.size != 1 then
    throw s!"verify-tile-view: expected 1 graph input, got {fullDesc.inputs.size}"
  if !fullDesc.staticInputs.isEmpty then
    throw "verify-tile-view: static constant inputs are not supported for spatially tiled view programs"
  if fullDesc.outputs.isEmpty then
    throw "verify-tile-view: full program has 0 outputs"
  let fullIn ← match fullDesc.inputs[0]? with
    | some x => pure x
    | none => throw "verify-tile-view: full program has no inputs"
  if tiled.input.c != fullIn.dims.c || tiled.input.h != fullIn.dims.h || tiled.input.w != fullIn.dims.w ||
     tiled.input.rowStride != alignUp (2 * fullIn.dims.w) dmaLineBytes then
    throw "verify-tile-view: full input surface metadata mismatch"
  let totalOutC ← validateFullOutputsSpatial tiled.output.h tiled.output.w fullDesc.outputs.toList
  if tiled.output.h == 0 || tiled.output.w == 0 || tiled.output.c != totalOutC ||
     tiled.output.rowStride != alignUp (2 * tiled.output.w) dmaLineBytes then
    throw "verify-tile-view: full output surface metadata mismatch"
  validateOutputPartition tiled.output.h tiled.output.w tiled.tiles
  let tileDescsList ← validateAllTilePrograms prog fullDesc 0 tiled.programs.toList
  validateAllProgramOutputSurfaces totalOutC tiled.programs.toList tileDescsList
  validateAllTilesWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w
    tiled.tiles.toList

end Vane.VerifyTileView
end

public section

namespace Vane.VerifyTileView

open Vane.Backend.SpatialTile
open Vane.Ane

-- ============================================================================
-- 5. Sealed `VerifiedTiledWithViews` Wrapper & Verified Compiler Entry Point
-- ============================================================================

/-- Sealed proof-carrying witness that `tiled` passed `validateSpatialTiledWithViews prog tiled`.
    Its constructor `mk` is `private`, so a `VerifiedTiledWithViews` can only be produced by
    `verifyAndSealTiledWithViews` or `compileVerifiedSpatialTiledWithViews`. -/
structure VerifiedTiledWithViews where
  private mk ::
  prog : AneProgram
  tiled : SpatialTiledProgram
  valid : validateSpatialTiledWithViews prog tiled = .ok ()

/-- Independently validate `tiled` against `prog` (including spatial view macros) and seal it into
    a `VerifiedTiledWithViews` certificate. -/
def verifyAndSealTiledWithViews (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String VerifiedTiledWithViews :=
  match h : validateSpatialTiledWithViews prog tiled with
  | .ok () => .ok (VerifiedTiledWithViews.mk prog tiled h)
  | .error e => .error e

/-- Compile `prog` into a 2D spatial tile grid and seal the result via `verifyAndSealTiledWithViews`. -/
def compileVerifiedSpatialTiledWithViews
    (prog : AneProgram)
    (mode : SpatialTileMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String VerifiedTiledWithViews := do
  let tiled ← compileSpatialTiledAneProgram prog mode stripMode allowSequenceWStrip
  verifyAndSealTiledWithViews prog tiled

theorem verifyAndSealTiledWithViews_ok {prog : AneProgram} {tiled : SpatialTiledProgram}
    {vt : VerifiedTiledWithViews}
    (h : verifyAndSealTiledWithViews prog tiled = .ok vt) :
    vt.prog = prog ∧ vt.tiled = tiled := by
  unfold verifyAndSealTiledWithViews at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem compileVerifiedSpatialTiledWithViews_ok
    {prog : AneProgram} {mode : SpatialTileMode} {stripMode : StripMode} {allowW : Bool}
    {vt : VerifiedTiledWithViews}
    (h : compileVerifiedSpatialTiledWithViews prog mode stripMode allowW = .ok vt) :
    vt.prog = prog := by
  unfold compileVerifiedSpatialTiledWithViews at h
  cases hc : compileSpatialTiledAneProgram prog mode stripMode allowW with
  | error _ => rw [hc] at h; cases h
  | ok tiled =>
    simp only [hc, bind, Except.bind] at h
    exact (verifyAndSealTiledWithViews_ok h).1

end Vane.VerifyTileView
