module

public import Vane.Backend.SpatialTile
public import Vane.Spec.DagAneDesc
public import Vane.Spec.MachineMicroOp

@[expose] public section

/-!
# Frozen 2D Spatially Tiled Concurrent Execution Semantics (`Vane.Spec.FrozenVerifyTile`)

Pins the formal 2D spatially tiled concurrent HWX execution semantics (`extractTileInputSurface`,
`scatterTileOutput`, `runTiledConcurrentStep`, `runTiledConcurrent`) shared by
`Vane.Spec.FrozenVerifyTileView`, `Vane.Spec.FrozenUnifiedChain`, and `Vane.Spec.FrozenE2E`.

## Scope & Modeling Notes

- **Sealed Entrypoint**: Production 2D spatial tiling seals through
  `Vane.VerifyTileView.VerifiedTiledWithViews` (`verifyAndSealTiledWithViews` /
  `compileVerifiedSpatialTiledWithViews`) and `Vane.UnifiedChain.VerifiedUnifiedChain`, with
  end-to-end soundness propositions pinned in `Vane.Spec.FrozenVerifyTileView`,
  `Vane.Spec.FrozenUnifiedChain`, and `Vane.Spec.FrozenE2E`.
- **Row-Padding Modeling Assumption**: `surfaceOf` (`Vane/Spec/PeAneDesc.lean`) encodes 64-byte
  row-stride padding halfwords as `none` (uninitialized), whereas `surfaceOfBytes`
  (`Vane/Spec/Machine.lean`) populates all halfwords from raw bytes and `internal/ane/tiled.go`'s
  `ExtractTileInput` zero-fills 64-byte row-stride padding bytes. Every validated hardware DMA
  access reads only valid `[0, C) × [0, H) × [0, W)` coordinates (`elem` / `elemAt`), so HWX
  execution is independent of row-stride padding contents.
-/

namespace Vane.Spec

open Vane.Hwx
open Vane.Pe
open Vane.Backend.SpatialTile
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

-- ============================================================================
-- 1. Formal 2D Spatially Tiled Concurrent Execution Semantics
-- ============================================================================

/-- Extract a tile input `Machine.Surface UInt16` of shape `(fullD.c, tileInH, tileInW)` at
    origin `(inY0, inX0)` from a full-frame `Machine.Surface UInt16`, zero-padding outside
    `[0, fullD.h) × [0, fullD.w)` (matching `internal/ane/tiled.go` `ExtractTileInput`). -/
def extractTileInputSurface (fullD : TensorDims) (fullInSurf : Machine.Surface UInt16)
    (inY0 inX0 tileInH tileInW : Nat) : Machine.Surface UInt16 :=
  let tileD : TensorDims := { c := fullD.c, h := tileInH, w := tileInW }
  surfaceOf tileD fun ch ty tx =>
    if h : inY0 + ty.val < fullD.h ∧ inX0 + tx.val < fullD.w then
      (elem fullD fullInSurf ch ⟨inY0 + ty.val, h.1⟩ ⟨inX0 + tx.val, h.2⟩).getD 0x0000
    else
      0x0000

/-- Scatter the valid cropped region `[t.cropY .. t.cropY + t.outH) × [t.cropX .. t.cropX + t.outW)`
    of one logical output from a tile's HWX output surface `yTile` (at packed byte offset `tileByteOff`)
    into `acc` at `[t.outY0 .. t.outY0 + t.outH) × [t.outX0 .. t.outX0 + t.outW)` (matching
    `internal/ane/tiled.go` `StitchTileOutput`). -/
def scatterTileOutput (fullOutD tileOutD : TensorDims) (tileByteOff : Nat)
    (t : TilePlacement) (yTile acc : Machine.Surface UInt16) : Machine.Surface UInt16 :=
  let fullPort : MemPort := {
    layout := .chw, base := 0, chanStride := surfPlane fullOutD, rowStride := surfRow fullOutD
  }
  Array.ofFn (n := surfSpan fullOutD / 2) fun i =>
    match fullPort.coordOf fullOutD.c fullOutD.h fullOutD.w (2 * i.val) with
    | some (ch, y, x) =>
      if t.outY0 ≤ y ∧ y < t.outY0 + t.outH ∧ t.outX0 ≤ x ∧ x < t.outX0 + t.outW then
        let dy := y - t.outY0
        let dx := x - t.outX0
        if hTile : ch < tileOutD.c ∧ t.cropY + dy < tileOutD.h ∧ t.cropX + dx < tileOutD.w then
          elemAt tileOutD tileByteOff yTile ⟨ch, hTile.1⟩ ⟨t.cropY + dy, hTile.2.1⟩ ⟨t.cropX + dx, hTile.2.2⟩
        else
          acc.getD i.val none
      else
        acc.getD i.val none
    | none => acc.getD i.val none

/-- Recursive tile execution & stitching loop for `runTiledConcurrent`. -/
def runTiledConcurrentStep
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput) (tiled : SpatialTiledProgram)
    (fullInSurf : Machine.Surface UInt16)
    (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (ti : Nat) (acc : Array (Machine.Surface UInt16)) :
    Except String (Array (Machine.Surface UInt16)) :=
  if hti : ti < tiled.tiles.size then do
    let t := tiled.tiles[ti]'hti
    let p ← match tiled.programs[t.programIdx]? with
      | some p => pure p
      | none => throw s!"runTiledConcurrent: invalid programIdx {t.programIdx}"
    let parsedInfo ← validateHwx p.compiled.hwx
    let tileInSurf := extractTileInputSurface fullInD fullInSurf t.inY0 t.inX0 p.inH p.inW
    let hwOuts ← runProgramConcurrent p.compiled.hwx parsedInfo #[tileInSurf] (tileTraces ⟨ti, hti⟩)
    let yTile ← match hwOuts[0]? with
      | some y => pure y
      | none => throw "runTiledConcurrent: tile program produced 0 output surfaces"
    let tileOuts := outSpecs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }
    let acc' := Array.ofFn (n := outSpecs.size) fun oi =>
      let fullOutD := (outSpecs[oi]'oi.isLt).dims
      let tileOutD := (tileOuts[oi.val]'(by simp [tileOuts])).dims
      let byteOff := packedOutOffset tileOuts oi.val
      scatterTileOutput fullOutD tileOutD byteOff t yTile (acc.getD oi.val #[])
    runTiledConcurrentStep fullInD outSpecs tiled fullInSurf tileTraces (ti + 1) acc'
  else
    .ok acc
termination_by tiled.tiles.size - ti

/-- Formal 2D spatially tiled concurrent HWX execution semantics matching `internal/ane/tiled.go`:
    for each tile `t`, extracts its zero-padded input surface
    `[inY0 .. inY0 + p.inH) × [inX0 .. inX0 + p.inW)`, runs `p.compiled.hwx` via
    `runProgramConcurrent` along concurrent trace `tileTraces ti`, unpacks every logical output
    `oi` at `packedOutOffset`, crops `[cropY .. cropY + outH) × [cropX .. cropX + outW)`, and
    scatters into the assembled full-frame output surfaces at
    `[outY0 .. outY0 + outH) × [outX0 .. outX0 + outW)`. -/
def runTiledConcurrent
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput) (tiled : SpatialTiledProgram)
    (fullInSurf : Machine.Surface UInt16)
    (tileTraces : Fin tiled.tiles.size → List MicroOp) :
    Except String (Array (Machine.Surface UInt16)) :=
  let initOuts := Array.ofFn (n := outSpecs.size) fun oi =>
    Array.replicate (surfSpan (outSpecs[oi]'oi.isLt).dims / 2) none
  runTiledConcurrentStep fullInD outSpecs tiled fullInSurf tileTraces 0 initOuts

end Vane.Spec
