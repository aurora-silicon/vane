module

public import Test.Harness
import Test.Verify.Common
import Vane.Backend.MemoryPlan
import Vane.VerifyTileView
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Program
open Vane.Pe
open Vane.Conv
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Backend.MemoryPlan
open Vane.Backend.SyncAndEmit
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.VerifyTileView
open Vane.Spec
open Vane.Spec.Machine
open VerifyCommon

/-!
# Formal 2D Spatial Tiling with Spatial View Macros Verification Tests (`Test.VerifyTileView`)

Positive and negative tamper-rejection tests for `Vane.VerifyTileView.validateSpatialTiledWithViews`,
`verifyAndSealTiledWithViews`, and `compileVerifiedSpatialTiledWithViews`.
-/

namespace VerifyTileViewTests

private def simulateTiled (tiled : SpatialTiledProgram) (fullInBytes : ByteArray) :
    Except String ByteArray := do
  let outC := tiled.output.c
  let outFullH := tiled.output.h
  let outRowSt := tiled.output.rowStride
  let outPlaneSt := outFullH * outRowSt
  let mut stitched := ByteArray.mk (Array.replicate (outC * outPlaneSt) 0)
  for t in tiled.tiles do
    let some p := tiled.programs[t.programIdx]?
      | throw s!"sim tiled: tile '{t.name}' missing program {t.programIdx}"
    let tileIn ← extractTileInput fullInBytes tiled.input.c tiled.input.h tiled.input.w
      t.inY0 t.inX0 p.inH p.inW
    let hwOuts ← Machine.runBytes p.compiled.hwx #[tileIn]
    if hwOuts.size != 1 then
      throw s!"sim tiled: tile '{t.name}' expected 1 HWX output surface, got {hwOuts.size}"
    let tileOut := hwOuts[0]!
    let tileOutRowSt := alignUp (2 * p.outW) dmaLineBytes
    let tileOutPlaneSt := p.outH * tileOutRowSt
    for ch in [:outC] do
      for r in [:t.outH] do
        let srcRow := ch * tileOutPlaneSt + (t.cropY + r) * tileOutRowSt + 2 * t.cropX
        let dstRow := ch * outPlaneSt + (t.outY0 + r) * outRowSt + 2 * t.outX0
        for col in [:t.outW] do
          let b0 ← readU8 tileOut (srcRow + 2 * col)
          let b1 ← readU8 tileOut (srcRow + 2 * col + 1)
          stitched := stitched.set! (dstRow + 2 * col) b0
          stitched := stitched.set! (dstRow + 2 * col + 1) b1
  pure stitched

private def expectRejected (label : String) (expectedSub : String)
    (res : Except String VerifiedTiledWithViews) : Except String Unit :=
  expectErrContains label expectedSub res

private def expectNodesRejected (label : String) (expectedSub : String)
    (res : Except String (List (ValueId × TileValState))) : Except String Unit :=
  expectErrContains label expectedSub res

private def mkSeqConv1x1Relu (target : Target) (c w : Nat) (seed : Nat := 5) : AneProgram :=
  let ty := mkTy c 1 w
  let w1 := mkSmallFp16Bytes (c * c) seed
  let b1 := mkBiasBytes c (seed + 1)
  let w2 := mkSmallFp16Bytes (c * c) (seed + 9)
  let b2 := mkBiasBytes c (seed + 4)
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "conv1", op := .neConv 1 1 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv1x1",
          inputs := #[0], outputs := #[(1, ty)] },
        { name := "conv2", op := .neConv 1 1 1 1 .same .dense c c (.fp16 w2) (some b2) .none none 2 "conv1x1",
          inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    outputNames := #["y"]
  }

public def runVerifyTileViewTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- Positive Tests (all seal via `verifyAndSealTiledWithViews` AND bit-exact!)
  -- ==========================================================================

  -- P4: H-strip (`stripAxis = 2`, `stripCount > 1`) tiled model
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: H-strip (stripAxis=2) tiled model seals & matches monolithic 0-ULP bit-exact" (do
    let prog := mkTwoLayerConv3x3 Target.h17 2 32 32 19
    let inBytes := mkTileSurfaceBytes { c := 2, h := 32, w := 32 } 41
    let (_, monoCm) ← compileAneProgram prog .off true
    let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!
    let vt ← compileVerifiedSpatialTiledWithViews prog (.grid { gridH := 2, gridW := 2 }) (.fixed 8) true
    let some p0 := vt.tiled.programs[0]? | throw "missing prog_0"
    if p0.aneProgram.stripAxis != 2 || p0.aneProgram.stripCount <= 1 then
      throw s!"expected H-strip (axis=2, count>1), got axis={p0.aneProgram.stripAxis}, count={p0.aneProgram.stripCount}"
    let stitched ← simulateTiled vt.tiled inBytes
    assertBitExactSurface "verify-tile-view/h-strip" { n := 1, c := 2, h := 32, w := 32 } stitched monoOut
  ))

  -- P5: W-strip (`stripAxis = 3`, `stripCount > 1`) tiled model (1x2 grid on [1, 4, 1, 128] -> tile [1, 4, 1, 64] W-stripped at stripW=32)
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: W-strip (stripAxis=3) tiled model seals & matches monolithic 0-ULP bit-exact" (do
    let fullProg := mkSeqConv1x1Relu Target.h17 4 128 13
    let tileProg := mkSeqConv1x1Relu Target.h17 4 64 13
    let inBytes := mkTileSurfaceBytes { c := 4, h := 1, w := 128 } 53
    let (_, monoCm) ← compileAneProgram fullProg .off true
    let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!
    let aneW ← unrollWStripCascade tileProg 32
    let mp ← planMemory aneW
    let cm0 ← syncAndEmit mp
    let (finalAne, cm) ← finalizeAneCompile tileProg aneW cm0
    if finalAne.stripAxis != 3 || finalAne.stripCount <= 1 then
      throw s!"expected W-strip (axis=3, count>1), got axis={finalAne.stripAxis}, count={finalAne.stripCount}"
    let cp : CompiledTileProgram := {
      programIdx := 0, name := "prog_0", hwxRelPath := "prog_0/program.hwx",
      inH := 1, inW := 64, outH := 1, outW := 64,
      tileProgram := tileProg, aneProgram := finalAne, compiled := cm
    }
    let tiles : Array TilePlacement := #[
      { name := "tile_0_0", gridY := 0, gridX := 0, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 0, cropY := 0, cropX := 0, outY0 := 0, outX0 := 0, outH := 1, outW := 64 },
      { name := "tile_0_1", gridY := 0, gridX := 1, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 64, cropY := 0, cropX := 0, outY0 := 0, outX0 := 64, outH := 1, outW := 64 }
    ]
    let tiled : SpatialTiledProgram := {
      target := .h17, borderMode := "zero", grid := { gridH := 1, gridW := 2 },
      input := { name := "x", c := 4, h := 1, w := 128, rowStride := alignUp (2 * 128) dmaLineBytes },
      output := { name := "y", c := 4, h := 1, w := 128, rowStride := alignUp (2 * 128) dmaLineBytes },
      programs := #[cp], tiles := tiles
    }
    let vt ← verifyAndSealTiledWithViews fullProg tiled
    let stitched ← simulateTiled vt.tiled inBytes
    assertBitExactSurface "verify-tile-view/w-strip" { n := 1, c := 4, h := 1, w := 128 } stitched monoOut
  ))

  -- ==========================================================================
  -- Negative Tamper-Rejection Tests
  -- ==========================================================================

  -- N1: Duplicate program name & empty hwxRelPath
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: duplicate program name and empty hwxRelPath are rejected" (do
    let prog := mkTwoLayerConv3x3 Target.h17 2 48 48 11
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 3, gridW := 3 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let some p1 := tiled.programs[1]? | throw "missing prog_1"
    -- Duplicate program name
    let dupNameTiled := { tiled with programs := tiled.programs.set! 1 { p1 with name := p0.name } }
    expectRejected "duplicate program name" "duplicate program name"
      (verifyAndSealTiledWithViews prog dupNameTiled)
    -- Empty hwxRelPath
    let emptyPathTiled := { tiled with programs := tiled.programs.set! 0 { p0 with hwxRelPath := "" } }
    expectRejected "empty hwxRelPath" "empty hwxRelPath"
      (verifyAndSealTiledWithViews prog emptyPathTiled)
    -- Mismatched hwxRelPath
    let mismatchPathTiled := { tiled with programs := tiled.programs.set! 0 { p0 with hwxRelPath := "other/program.hwx" } }
    expectRejected "mismatched hwxRelPath" "!= expected"
      (verifyAndSealTiledWithViews prog mismatchPathTiled)
    -- Path-traversal program name
    let badNameTiled := { tiled with programs := tiled.programs.set! 0 { p0 with name := "../evil", hwxRelPath := "../evil/program.hwx" } }
    expectRejected "unsafe program name" "unsafe program name"
      (verifyAndSealTiledWithViews prog badNameTiled)
  ))

  -- N2: Tampered output surface span (`outputSurfaces[0].batchStride`)
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: tampered output surface span is rejected" (do
    let prog := mkTwoLayerConv3x3 Target.h17 2 32 32 11
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let outSurf0 := p0.compiled.machine.outputSurfaces[0]!
    let badMach := { p0.compiled.machine with outputSurfaces := #[{ outSurf0 with batchStride := outSurf0.batchStride + 64 }] }
    let badTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badMach } }] }
    expectRejected "tampered output surface span" "layout/span mismatch"
      (verifyAndSealTiledWithViews prog badTiled)
  ))

  -- N3: Tampered d2s reshape dims & transpose perm
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: tampered d2s reshape dims and transpose perm are rejected" (do
    let initY : AxisValidState := { fullDim := 16, tileDim := 8, origin := 0, validLo := 0, validHi := 8 }
    let initX : AxisValidState := { fullDim := 16, tileDim := 8, origin := 0, validLo := 0, validHi := 8 }
    let env0 : List (ValueId × TileValState) := [(0, .spatial initY initX)]
    let fIn : TensorDims := { c := 4, h := 16, w := 16 }
    let fD0 : TensorDims := { c := 2, h := 32, w := 16 }
    let fD1 : TensorDims := { c := 32, h := 2, w := 16 }
    let fOut : TensorDims := { c := 2, h := 32, w := 16 }
    let tIn : TensorDims := { c := 4, h := 8, w := 8 }
    let tD0 : TensorDims := { c := 2, h := 16, w := 8 }
    let tD1 : TensorDims := { c := 16, h := 2, w := 8 }
    let tOut : TensorDims := { c := 2, h := 16, w := 8 }
    -- Tampered tile reshape intermediate dims (swap c=4, h=8 instead of c=2, h=16)
    let fNodes : List DagAneNode := [
      .reshape 0 1 fIn fD0 false,
      .transpose 1 2 fD0 fD1 #[0, 2, 1, 3],
      .reshape 2 3 fD1 fOut false
    ]
    let badDimsTNodes : List DagAneNode := [
      .reshape 0 1 tIn { c := 4, h := 8, w := 8 } false,
      .transpose 1 2 { c := 4, h := 8, w := 8 } { c := 8, h := 4, w := 8 } #[0, 2, 1, 3],
      .reshape 2 3 { c := 8, h := 4, w := 8 } tOut false
    ]
    expectNodesRejected "tampered d2sH reshape dims" "dims mismatch"
      (validateTileNodesWithViews env0 fNodes badDimsTNodes)
    -- Tampered transpose perm (`#[0, 1, 3, 2]` instead of `#[0, 2, 1, 3]`)
    let badPermTNodes : List DagAneNode := [
      .reshape 0 1 tIn tD0 false,
      .transpose 1 2 tD0 tD1 #[0, 1, 3, 2],
      .reshape 2 3 tD1 tOut false
    ]
    expectNodesRejected "tampered d2sH transpose perm" "transpose perm mismatch"
      (validateTileNodesWithViews env0 fNodes badPermTNodes)
  ))

  -- N4: Misaligned s2d origin (`origin % b != 0`)
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: misaligned s2d origin (origin % b != 0) is rejected" (do
    let misY : AxisValidState := { fullDim := 16, tileDim := 8, origin := 3, validLo := 3, validHi := 11 }
    let initX : AxisValidState := { fullDim := 16, tileDim := 8, origin := 0, validLo := 0, validHi := 8 }
    let env0 : List (ValueId × TileValState) := [(0, .spatial misY initX)]
    let fNodes : List DagAneNode := [
      .reshape 0 1 { c := 2, h := 16, w := 16 } { c := 16, h := 2, w := 16 } false,
      .transpose 1 2 { c := 16, h := 2, w := 16 } { c := 2, h := 16, w := 16 } #[0, 2, 1, 3],
      .reshape 2 3 { c := 2, h := 16, w := 16 } { c := 4, h := 8, w := 16 } false
    ]
    let tNodes : List DagAneNode := [
      .reshape 0 1 { c := 2, h := 8, w := 8 } { c := 8, h := 2, w := 8 } false,
      .transpose 1 2 { c := 8, h := 2, w := 8 } { c := 2, h := 8, w := 8 } #[0, 2, 1, 3],
      .reshape 2 3 { c := 2, h := 8, w := 8 } { c := 4, h := 4, w := 8 } false
    ]
    expectNodesRejected "misaligned s2dH origin=3, b=2" "axis misalignment"
      (validateTileNodesWithViews env0 fNodes tNodes)
  ))

  -- N6: Dangling reference to a macro-internal value (`%1` or `%2` inside a 3-node `d2sH` macro)
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: dangling reference to macro-internal value is rejected" (do
    let initY : AxisValidState := { fullDim := 16, tileDim := 8, origin := 0, validLo := 0, validHi := 8 }
    let initX : AxisValidState := { fullDim := 16, tileDim := 8, origin := 0, validLo := 0, validHi := 8 }
    let env0 : List (ValueId × TileValState) := [(0, .spatial initY initX)]
    let fD1 : TensorDims := { c := 32, h := 2, w := 16 }
    let tD1 : TensorDims := { c := 16, h := 2, w := 8 }
    let fNodes : List DagAneNode := [
      .reshape 0 1 { c := 4, h := 16, w := 16 } { c := 2, h := 32, w := 16 } false,
      .transpose 1 2 { c := 2, h := 32, w := 16 } fD1 #[0, 2, 1, 3],
      .reshape 2 3 fD1 { c := 2, h := 32, w := 16 } false,
      -- Downstream unary node illicitly reads macro-internal `%2` instead of macro output `%3`
      .unary 2 4 fD1 .peAbs
    ]
    let tNodes : List DagAneNode := [
      .reshape 0 1 { c := 4, h := 8, w := 8 } { c := 2, h := 16, w := 8 } false,
      .transpose 1 2 { c := 2, h := 16, w := 8 } tD1 #[0, 2, 1, 3],
      .reshape 2 3 tD1 { c := 2, h := 16, w := 8 } false,
      .unary 2 4 tD1 .peAbs
    ]
    expectNodesRejected "dangling reference to macro-internal %2" "unary"
      (validateTileNodesWithViews env0 fNodes tNodes)
    -- Also check when `fD1.c == tD1.c` (e.g. reading `%1` with matching channel count `c = 2`): fails closed on missing state!
    let fD0 : TensorDims := { c := 2, h := 32, w := 16 }
    let tD0 : TensorDims := { c := 2, h := 16, w := 8 }
    let fNodes2 : List DagAneNode := [
      .reshape 0 1 { c := 4, h := 16, w := 16 } fD0 false,
      .transpose 1 2 fD0 fD1 #[0, 2, 1, 3],
      .reshape 2 3 fD1 { c := 2, h := 32, w := 16 } false,
      .unary 1 4 fD0 .peAbs
    ]
    let tNodes2 : List DagAneNode := [
      .reshape 0 1 { c := 4, h := 8, w := 8 } tD0 false,
      .transpose 1 2 tD0 tD1 #[0, 2, 1, 3],
      .reshape 2 3 tD1 { c := 2, h := 16, w := 8 } false,
      .unary 1 4 tD0 .peAbs
    ]
    expectNodesRejected "dangling reference to macro-internal %1" "missing state for input %1"
      (validateTileNodesWithViews env0 fNodes2 tNodes2)
  ))

  runTasks parallel tasks

end VerifyTileViewTests
