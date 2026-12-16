module

public import Vane.Backend.LayoutSelect
public import Vane.IR.Passes.ViewSimplify
public import Vane.Spec.MachineMicroOp
public import Vane.VerifyTile

@[expose] public section

/-!
# Frozen End-to-End 2D Spatial Tiling Concurrent Soundness Specification (`Vane.Spec.FrozenVerifyTile`)

Pins the formal 2D spatially tiled concurrent HWX execution semantics (`extractTileInputSurface`,
`scatterTileOutput`, `runTiledConcurrentStep`, `runTiledConcurrent`) and two monomorphic end-to-end
soundness propositions:

1. `S_verifyTiled_e2e_concurrent`: for every sealed `vt : VerifiedTiled` and every
   `hProg : MultiDagAneProgram vt.prog`, every compiled tile program independently parses via
   `validateHwx` with chip target matching `vt.prog.graph.target` and passes
   `verifyHwxTasksWithFootprints`, and for every valid full-frame input `xs` and every family of
   complete per-tile concurrent hardware traces `tileTraces`, `runTiledConcurrent` produces the
   exact bit-for-bit `UInt16` output of `multiDagAneSem vt.prog hProg xs` at every logical output
   `oi` and every coordinate `(ch, r, col)`.
2. `S_e2e_core_to_tiled_concurrent`: unbroken end-to-end CoreIR → `dce` → `viewSimplify` →
   `lowerCoreToAne` → `verifyAndSealTiled` → 2D spatially tiled concurrent HWX execution soundness
   under `WellFormed g0`, matching `S_e2e_strict_verified_concurrent` in `Vane/Spec/FrozenStripE2E.lean`.

## Scope & Modeling Notes

- **CLI Sealing Gate Scope**: This module and `Vane/VerifyTile.lean` specify and verify the
  independent static 2D spatial tiling validator and sealed `VerifiedTiled` certificate
  (`verifyAndSealTiled`, `compileVerifiedSpatialTiledAneProgram`). Wiring the CLI
  `compile-graph --spatial-tile` emission path to require `VerifiedTiled` sealing lands in the
  follow-up CLI-gate PR.
- **Row-Padding Modeling Assumption**: `surfaceOf` (`Vane/Spec/PeAneDesc.lean`) encodes 64-byte
  row-stride padding halfwords as `none` (uninitialized), whereas `surfaceOfBytes`
  (`Vane/Spec/Machine.lean`) populates all halfwords from raw bytes and `internal/ane/tiled.go`'s
  `ExtractTileInput` zero-fills 64-byte row-stride padding bytes. Every validated hardware DMA
  access reads only valid `[0, C) × [0, H) × [0, W)` coordinates (`elem` / `elemAt`), so HWX
  execution is independent of row-stride padding contents.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SpatialTile
open Vane.VerifyTile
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

-- ============================================================================
-- 2. Frozen Monomorphic End-to-End Soundness Propositions
-- ============================================================================

/-- Frozen end-to-end 2D spatial tiling concurrent soundness proposition for any sealed
    `vt : VerifiedTiled` and `hProg : MultiDagAneProgram vt.prog`:
    `runTiledConcurrent` produces the exact bit-for-bit `UInt16` output of
    `multiDagAneSem vt.prog hProg xs` at every logical output `oi` and coordinate `(ch, r, col)`
    across all valid complete per-tile concurrent hardware traces. -/
def S_verifyTiled_e2e_concurrent : Prop :=
  ∀ (vt : VerifiedTiled) (hProg : MultiDagAneProgram vt.prog),
    ∃ (hInSz : (multiDagAneDesc vt.prog hProg).runtimeInputs.size = 1)
      (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin vt.tiled.programs.size,
        ∃ summary,
          validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
          (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = vt.prog.graph.target ∧
          verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
            (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (xs : MultiDagAneInputs vt.prog hProg),
        ((multiDagAneDesc vt.prog hProg).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (xs ii ch r col) = false) →
        ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc vt.prog hProg).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (xs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts vt.prog hProg).size),
            runTiledConcurrent fullInD (multiDagAneOuts vt.prog hProg) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts vt.prog hProg).size)
              (ch : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem vt.prog hProg xs oi ch r col)

/-- Frozen end-to-end CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → `verifyAndSealTiled` →
    2D spatially tiled concurrent HWX execution soundness proposition (aligned with
    `S_e2e_strict_verified_concurrent` in `Vane/Spec/FrozenStripE2E.lean`). -/
def S_e2e_core_to_tiled_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (tiled : SpatialTiledProgram) (vt : VerifiedTiled),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok aneProg →
    verifyAndSealTiled aneProg tiled = .ok vt →
    ∃ (hCore : MultiCoreDagGraph g2)
      (hDag : MultiDagAneProgram aneProg)
      (hInSz : (multiDagAneDesc aneProg hDag).inputs.size = 1)
      (hOutSz : (multiDagAneOuts aneProg hDag).size = (multiCoreDagOuts g2 hCore).size)
      (_hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
        ((multiDagAneOuts aneProg hDag)[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims)
      (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin tiled.programs.size,
        ∃ summary,
          validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
          (tiled.programs[pi]'pi.isLt).compiled.info.target = aneProg.graph.target ∧
          verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
            (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
        ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) → EnvNonNaN env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
          (∀ ti : Fin tiled.tiles.size,
            ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          ∃ (fullInSurf : Machine.Surface UInt16) (outSurfs : Array (Machine.Surface UInt16))
            (hSurfsSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size)
            (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
            multiCoreInputSurfaces g2 hCore env = some #[fullInSurf] ∧
            runTiledConcurrent fullInD (multiDagAneOuts aneProg hDag) tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hSurfsSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

end Vane.Spec
