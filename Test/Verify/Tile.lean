module

public import Test.Harness
import Vane.VerifyTileView
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Program
open Vane.Pe
open Vane.Conv
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.SpatialTile
open Vane.VerifyTileView

/-!
# Formal 2D Spatial Tiling Verification Tests (`Test.VerifyTile`)

Positive and negative tamper-rejection tests for `Vane.VerifyTileView.validateSpatialTiledWithViews`,
`verifyAndSealTiledWithViews`, and `compileVerifiedSpatialTiledWithViews`.
-/

namespace VerifyTileTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkSmallFp16Bytes (count : Nat) (seed : Nat) : ByteArray := Id.run do
  let vals : Array UInt16 := #[0x3000, 0xb000, 0x2c00, 0xac00, 0x3400, 0xb400, 0x2800, 0xa800]
  let mut bs := ByteArray.emptyWithCapacity (2 * count)
  for i in [:count] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3000
    bs := pushU16LE bs w
  return bs

private def mkBiasBytes (cout : Nat) (seed : Nat) : ByteArray := Id.run do
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0xb800, 0x3000, 0xb000, 0x3c00, 0xbc00]
  let mut bs := ByteArray.emptyWithCapacity (2 * cout)
  for i in [:cout] do
    let b := vals.getD ((i * 3 + seed) % vals.size) 0x3400
    bs := pushU16LE bs b
  return bs

private def mkConv1x1Relu (target : Target) (c h w : Nat) (seed : Nat := 1) : AneProgram :=
  let ty := mkTy c h w
  let w1 := mkSmallFp16Bytes (c * c) seed
  let b1 := mkBiasBytes c (seed + 2)
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        {
          name := "conv1x1"
          op := .neConv 1 1 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv1x1"
          inputs := #[0]
          outputs := #[(1, ty)]
        }
      ]
      outputs := #[1]
    }
    outputNames := #["y"]
  }

private def mkTwoLayerConv3x3Residual (target : Target) (c h w : Nat) (seed : Nat := 11) : AneProgram :=
  let ty := mkTy c h w
  let w1 := mkSmallFp16Bytes (c * c * 9) seed
  let b1 := mkBiasBytes c (seed + 3)
  let w2 := mkSmallFp16Bytes (c * c * 9) (seed + 17)
  let b2 := mkBiasBytes c (seed + 7)
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        {
          name := "conv1"
          op := .neConv 3 3 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv3x3"
          inputs := #[0]
          outputs := #[(1, ty)]
        },
        {
          name := "conv2"
          op := .neConv 3 3 1 1 .same .dense c c (.fp16 w2) (some b2) .none none 2 "conv3x3"
          inputs := #[1]
          outputs := #[(2, ty)]
        },
        {
          name := "res_add"
          op := .pe (.binary .add false)
          inputs := #[0, 2]
          outputs := #[(3, ty)]
        }
      ]
      outputs := #[3]
    }
    outputNames := #["y"]
  }

private def mkTwoLayerConv3x3 (target : Target) (c h w : Nat) (seed : Nat := 11) : AneProgram :=
  let ty := mkTy c h w
  let w1 := mkSmallFp16Bytes (c * c * 9) seed
  let b1 := mkBiasBytes c (seed + 3)
  let w2 := mkSmallFp16Bytes (c * c * 9) (seed + 17)
  let b2 := mkBiasBytes c (seed + 7)
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        {
          name := "conv1"
          op := .neConv 3 3 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv3x3"
          inputs := #[0]
          outputs := #[(1, ty)]
        },
        {
          name := "conv2"
          op := .neConv 3 3 1 1 .same .dense c c (.fp16 w2) (some b2) .none none 2 "conv3x3"
          inputs := #[1]
          outputs := #[(2, ty)]
        }
      ]
      outputs := #[2]
    }
    outputNames := #["y"]
  }

private def mkMultiOutConv3x3 (target : Target) (c1 c2 h w : Nat) : AneProgram :=
  let tyIn := mkTy c1 h w
  let ty1 := mkTy c1 h w
  let ty2 := mkTy c2 h w
  let w1 := mkSmallFp16Bytes (c1 * c1 * 9) 5
  let b1 := mkBiasBytes c1 2
  let w2 := mkSmallFp16Bytes (c2 * c1 * 9) 13
  let b2 := mkBiasBytes c2 4
  {
    graph := {
      target := target
      inputs := #[(0, "x", tyIn)]
      nodes := #[
        {
          name := "conv_a"
          op := .neConv 3 3 1 1 .same .dense c1 c1 (.fp16 w1) (some b1) .relu none 1 "conv3x3"
          inputs := #[0]
          outputs := #[(1, ty1)]
        },
        {
          name := "conv_b"
          op := .neConv 3 3 1 1 .same .dense c1 c2 (.fp16 w2) (some b2) .none none 1 "conv3x3"
          inputs := #[0]
          outputs := #[(2, ty2)]
        }
      ]
      outputs := #[1, 2]
    }
    outputNames := #["y0", "y1"]
  }

private def mkBroadcastConstAdd (target : Target) (c h w : Nat) : AneProgram :=
  let ty := mkTy c h w
  let tyAnchor := mkTy 1 1 1
  let tyBcast := mkTy c 1 1
  let zeroW := ByteArray.mk (Array.replicate (2 * c) 0)
  let constB := mkBiasBytes c 9
  let wConv := mkSmallFp16Bytes (c * c * 9) 15
  let anchorView : DmaViewSpec := {
    inShape := { n := 1, c := c, h := h, w := w }
    outShape := { n := 1, c := 1, h := 1, w := 1 }
    srcBaseOff := 0
    srcStrides := #[0, 0, 0]
  }
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        {
          name := "conv1"
          op := .neConv 3 3 1 1 .same .dense c c (.fp16 wConv) none .relu none 1 "conv3x3"
          inputs := #[0]
          outputs := #[(1, ty)]
        },
        {
          name := "anchor"
          op := .dmaView anchorView "const_anchor"
          inputs := #[0]
          outputs := #[(2, tyAnchor)]
        },
        {
          name := "const_gen"
          op := .neConv 1 1 1 1 .same .dense 1 c (.fp16 zeroW) (some constB) .none none 1 "const_gen"
          inputs := #[2]
          outputs := #[(3, tyBcast)]
        },
        {
          name := "add_bias"
          op := .pe (.binary .add false)
          inputs := #[1, 3]
          outputs := #[(4, ty)]
        }
      ]
      outputs := #[4]
    }
    outputNames := #["y"]
  }

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def expectRejected (label : String) (expectedSub : String)
    (res : Except String VerifiedTiledWithViews) : Except String Unit := do
  if expectedSub.isEmpty then
    throw s!"{label}: test bug — expectedSub must be non-empty"
  match res with
  | .error msg =>
    if !containsSubstr msg expectedSub then
      throw s!"{label}: expected error containing '{expectedSub}', got '{msg}'"
    pure ()
  | .ok _ => throw s!"{label}: expected verifyAndSealTiledWithViews rejection containing '{expectedSub}', but got .ok"

public def runVerifyTileTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- Positive Tests
  -- ==========================================================================

  -- P1: 1x1 pointwise conv + ReLU tiled 2x2 on H16 & H17
  tasks := tasks.push (fun () => checkOk "verify-tile [pos]: 1x1 conv+ReLU tiled 2x2 passes verifyAndSealTiledWithViews (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push fun () => do
        let prog := mkConv1x1Relu tgt 4 32 32 1
        let vt ← compileVerifiedSpatialTiledWithViews prog (.grid { gridH := 2, gridW := 2 }) .off true
        if vt.tiled.tiles.size != 4 || vt.tiled.programs.size != 1 then
          throw s!"{tgt.name}: unexpected tile/program count ({vt.tiled.tiles.size}, {vt.tiled.programs.size})"
    runChecks parallel checks
  ))

  -- P2: Multi-layer 3x3 conv + ReLU + residual Add tiled 2x2 on H16 & H17
  tasks := tasks.push (fun () => checkOk "verify-tile [pos]: 2-layer 3x3 conv + residual skip tiled 2x2 passes verifyAndSealTiledWithViews (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push fun () => do
        let prog := mkTwoLayerConv3x3Residual tgt 2 32 32 11
        let vt ← compileVerifiedSpatialTiledWithViews prog (.grid { gridH := 2, gridW := 2 }) .off true
        if vt.tiled.tiles.size != 4 || vt.tiled.programs.size != 1 then
          throw s!"{tgt.name}: unexpected tile/program count ({vt.tiled.tiles.size}, {vt.tiled.programs.size})"
    runChecks parallel checks
  ))

  -- P3: 3x3 grid on 2-layer biased 3x3 conv (corner / h-edge / w-edge / interior 4-program dedup)
  tasks := tasks.push (fun () => checkOk "verify-tile [pos]: 3x3 grid 2-layer 3x3 conv (4 deduplicated programs) passes verifyAndSealTiledWithViews" (do
    let prog := mkTwoLayerConv3x3 Target.h16 2 48 48 11
    let vt ← compileVerifiedSpatialTiledWithViews prog (.grid { gridH := 3, gridW := 3 }) .off true
    if vt.tiled.tiles.size != 9 || vt.tiled.programs.size != 4 then
      throw s!"expected 9 tiles & 4 deduplicated programs, got {vt.tiled.tiles.size} tiles & {vt.tiled.programs.size} programs"
  ))

  -- P4: Multi-output 3x3 conv tiled 2x2 (tests multi-output packedOutOffset + validateMachineOutputs)
  tasks := tasks.push (fun () => checkOk "verify-tile [pos]: multi-output 3x3 conv tiled 2x2 passes verifyAndSealTiledWithViews" (do
    let fullProg := mkMultiOutConv3x3 Target.h16 2 4 32 32
    let tileProg := mkMultiOutConv3x3 Target.h16 2 4 17 17
    let (finalAne, compiled) ← compileAneProgram tileProg .off true
    let cp : CompiledTileProgram := {
      programIdx := 0
      name := "prog_0"
      hwxRelPath := "prog_0/program.hwx"
      inH := 17
      inW := 17
      outH := 17
      outW := 17
      tileProgram := tileProg
      aneProgram := finalAne
      compiled := compiled
    }
    let tiles : Array TilePlacement := #[
      { name := "t00", gridY := 0, gridX := 0, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 0, cropY := 0, cropX := 0, outY0 := 0, outX0 := 0, outH := 16, outW := 16 },
      { name := "t01", gridY := 0, gridX := 1, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 15, cropY := 0, cropX := 1, outY0 := 0, outX0 := 16, outH := 16, outW := 16 },
      { name := "t10", gridY := 1, gridX := 0, programIdx := 0, programName := "prog_0",
        inY0 := 15, inX0 := 0, cropY := 1, cropX := 0, outY0 := 16, outX0 := 0, outH := 16, outW := 16 },
      { name := "t11", gridY := 1, gridX := 1, programIdx := 0, programName := "prog_0",
        inY0 := 15, inX0 := 15, cropY := 1, cropX := 1, outY0 := 16, outX0 := 16, outH := 16, outW := 16 }
    ]
    let tiled : SpatialTiledProgram := {
      target := Target.h16
      borderMode := "zero"
      grid := { gridH := 2, gridW := 2 }
      input := { name := "x", c := 2, h := 32, w := 32, rowStride := alignUp (2 * 32) dmaLineBytes }
      output := { name := "y0", c := 6, h := 32, w := 32, rowStride := alignUp (2 * 32) dmaLineBytes }
      programs := #[cp]
      tiles := tiles
    }
    let _ ← verifyAndSealTiledWithViews fullProg tiled
  ))

  -- P5: Broadcast [1, C, 1, 1] constAnchor + zero-weight constGen + Add tiled 2x2
  tasks := tasks.push (fun () => checkOk "verify-tile [pos]: broadcast [1,C,1,1] constAnchor+constGen+Add tiled 2x2 passes verifyAndSealTiledWithViews" (do
    let prog := mkBroadcastConstAdd Target.h16 4 32 32
    let vt ← compileVerifiedSpatialTiledWithViews prog (.grid { gridH := 2, gridW := 2 }) .off true
    if vt.tiled.tiles.size != 4 then
      throw s!"expected 4 tiles, got {vt.tiled.tiles.size}"
  ))

  -- ==========================================================================
  -- Negative Tamper-Rejection Tests
  -- ==========================================================================

  -- N1: Forged / desynced `compiled.info` (mutated workHint while hwx intact)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: forged/desynced compiled.info is rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let forgedInfo : HwxInfo := { p0.compiled.info with workHint := p0.compiled.info.workHint + 1 }
    let badP0 : CompiledTileProgram := { p0 with compiled := { p0.compiled with info := forgedInfo } }
    let badTiled := { tiled with programs := #[badP0] }
    expectRejected "forged compiled.info" "compiled.info does not match validateHwx(hwx)"
      (verifyAndSealTiledWithViews prog badTiled)
  ))

  -- N2: Same-shape different-op swapped tile HWX (valid HWX from different weights/op)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: same-shape different-op swapped tile HWX is rejected" (do
    let progA := mkConv1x1Relu Target.h16 4 32 32 1
    let progB := mkConv1x1Relu Target.h16 4 32 32 77
    let tiledA ← compileSpatialTiledAneProgram progA (.grid { gridH := 2, gridW := 2 }) .off true
    let tiledB ← compileSpatialTiledAneProgram progB (.grid { gridH := 2, gridW := 2 }) .off true
    let some pA := tiledA.programs[0]? | throw "missing progA"
    let some pB := tiledB.programs[0]? | throw "missing progB"
    let swapped := { tiledA with programs := #[{ pA with compiled := pB.compiled }] }
    expectRejected "same-shape swapped HWX" "decoded NE conv weights mismatch"
      (verifyAndSealTiledWithViews progA swapped)
  ))

  -- N3: Cross-chip H16-in-H17 tile HWX
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: cross-chip H16 HWX substituted into H17 tiled program is rejected" (do
    let prog17 := mkConv1x1Relu Target.h17 4 32 32 1
    let prog16 := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled17 ← compileSpatialTiledAneProgram prog17 (.grid { gridH := 2, gridW := 2 }) .off true
    let tiled16 ← compileSpatialTiledAneProgram prog16 (.grid { gridH := 2, gridW := 2 }) .off true
    let some p17 := tiled17.programs[0]? | throw "missing prog17"
    let some p16 := tiled16.programs[0]? | throw "missing prog16"
    let crossChip := { tiled17 with programs := #[{ p17 with compiled := p16.compiled }] }
    expectRejected "cross-chip H16-in-H17 HWX" "HWX target h16 != program target h17"
      (verifyAndSealTiledWithViews prog17 crossChip)
  ))

  -- N4: Corrupted `machine.outputs` byteOffset and byteSize
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: corrupted machine.outputs byteOffset & byteSize are rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let out0 := p0.compiled.machine.outputs[0]!
    let badOffMach := { p0.compiled.machine with outputs := #[{ out0 with byteOffset := 64 }] }
    let badOffTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badOffMach } }] }
    expectRejected "corrupted machine.outputs byteOffset" "machine output slot"
      (verifyAndSealTiledWithViews prog badOffTiled)
    let badSzMach := { p0.compiled.machine with outputs := #[{ out0 with byteSize := out0.byteSize + 64 }] }
    let badSzTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badSzMach } }] }
    expectRejected "corrupted machine.outputs byteSize" "machine output slot"
      (verifyAndSealTiledWithViews prog badSzTiled)
  ))

  -- N5: Tampered tile HWX bytes (single-bit flip in __TEXT task stream and in __kernel weights)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: single-bit tamper in tile HWX bytes is rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    -- Tamper inside __TEXT task-stream instruction word
    let textOff := p0.compiled.info.textSection.offset.toNat + 4
    let origText := p0.compiled.hwx.get! textOff
    let tamperedTextHwx := p0.compiled.hwx.set! textOff (origText ^^^ 0x01)
    let badTextTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with hwx := tamperedTextHwx } }] }
    expectRejected "tampered HWX __TEXT bytes" "task stream opening frame: non-zero reserved byte"
      (verifyAndSealTiledWithViews prog badTextTiled)
    -- Tamper inside __kernel weight bytes
    let some kSec := p0.compiled.info.kernelSection | throw "missing kernelSection"
    let kernOff := kSec.offset.toNat
    let origKern := p0.compiled.hwx.get! kernOff
    let tamperedKernHwx := p0.compiled.hwx.set! kernOff (origKern ^^^ 0x01)
    let badKernTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with hwx := tamperedKernHwx } }] }
    expectRejected "tampered HWX __kernel weight bytes" "bytes differ from primary slot 0"
      (verifyAndSealTiledWithViews prog badKernTiled)
  ))

  -- N6: Missing output tile (uncovered pixels)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: missing output tile (uncovered pixels) is rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let missingTile := { tiled with tiles := tiled.tiles.pop }
    expectRejected "missing output tile" "uncovered pixels"
      (verifyAndSealTiledWithViews prog missingTile)
  ))

  -- N7: Overlapping output tiles
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: overlapping output tiles are rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let t0 := tiled.tiles[0]!
    let overlapping := { tiled with tiles := tiled.tiles.set! 1 t0 }
    expectRejected "overlapping output tiles" "overlapping tile output rectangles"
      (verifyAndSealTiledWithViews prog overlapping)
  ))

  -- N8: Out-of-bounds output rect
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: out-of-bounds output rect is rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let t3 := tiled.tiles[3]!
    let oob := { tiled with tiles := tiled.tiles.set! 3 { t3 with outY0 := t3.outY0 + 1 } }
    expectRejected "out-of-bounds output rect" "out of bounds or empty"
      (verifyAndSealTiledWithViews prog oob)
  ))

  -- N9: Insufficient halo for 2-layer 3x3 conv depth (halo=1 tile program used where halo=2 is needed)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: insufficient halo for 2-layer 3x3 conv is rejected" (do
    let fullProg := mkTwoLayerConv3x3 Target.h16 2 32 32 11
    -- Build a 17x17 tile program (halo=1 instead of required halo=2 for 2-layer 3x3 conv)
    let smallTileProg := mkTwoLayerConv3x3 Target.h16 2 17 17 11
    let (finalAne, compiled) ← compileAneProgram smallTileProg .off true
    let cp : CompiledTileProgram := {
      programIdx := 0, name := "prog_0", hwxRelPath := "prog_0/program.hwx",
      inH := 17, inW := 17, outH := 17, outW := 17,
      tileProgram := smallTileProg, aneProgram := finalAne, compiled := compiled
    }
    let tiles : Array TilePlacement := #[
      { name := "t00", gridY := 0, gridX := 0, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 0, cropY := 0, cropX := 0, outY0 := 0, outX0 := 0, outH := 16, outW := 16 },
      { name := "t01", gridY := 0, gridX := 1, programIdx := 0, programName := "prog_0",
        inY0 := 0, inX0 := 15, cropY := 0, cropX := 1, outY0 := 0, outX0 := 16, outH := 16, outW := 16 },
      { name := "t10", gridY := 1, gridX := 0, programIdx := 0, programName := "prog_0",
        inY0 := 15, inX0 := 0, cropY := 1, cropX := 0, outY0 := 16, outX0 := 0, outH := 16, outW := 16 },
      { name := "t11", gridY := 1, gridX := 1, programIdx := 0, programName := "prog_0",
        inY0 := 15, inX0 := 15, cropY := 1, cropX := 1, outY0 := 16, outX0 := 16, outH := 16, outW := 16 }
    ]
    let badHalo : SpatialTiledProgram := {
      target := Target.h16, borderMode := "zero", grid := { gridH := 2, gridW := 2 },
      input := { name := "x", c := 2, h := 32, w := 32, rowStride := alignUp (2 * 32) dmaLineBytes },
      output := { name := "y", c := 2, h := 32, w := 32, rowStride := alignUp (2 * 32) dmaLineBytes },
      programs := #[cp], tiles := tiles
    }
    expectRejected "insufficient halo for 2-layer 3x3 conv" "outside valid"
      (verifyAndSealTiledWithViews fullProg badHalo)
  ))

  -- N10: Wrong crop offset
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: wrong crop offset is rejected" (do
    let prog := mkTwoLayerConv3x3 Target.h16 2 32 32 11
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let t3 := tiled.tiles[3]!
    let badCrop := { tiled with tiles := tiled.tiles.set! 3 { t3 with cropY := t3.cropY - 1 } }
    expectRejected "wrong crop offset" "crop/origin mismatch"
      (verifyAndSealTiledWithViews prog badCrop)
  ))

  -- N11: Mismatched programIdx (out-of-bounds and undersized corner program assigned to interior tile)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: out-of-bounds and mismatched programIdx are rejected" (do
    let prog := mkTwoLayerConv3x3 Target.h16 2 48 48 11
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 3, gridW := 3 }) .off true
    let t0 := tiled.tiles[0]!
    let oobIdx := { tiled with tiles := tiled.tiles.set! 0 { t0 with programIdx := 99 } }
    expectRejected "out-of-bounds programIdx" "programIdx 99 out of bounds"
      (verifyAndSealTiledWithViews prog oobIdx)
    -- Point interior tile 4 (needs 20x20 with halo=2 on all sides) to corner program 0 (18x18)
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let t4 := tiled.tiles[4]!
    let wrongIdx := { tiled with tiles := tiled.tiles.set! 4 { t4 with programIdx := 0, programName := p0.name } }
    expectRejected "mismatched programIdx" "outside valid"
      (verifyAndSealTiledWithViews prog wrongIdx)
  ))

  -- N12: 0-tile program and 0-output program are rejected
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: 0-tile and 0-output programs are rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let zeroTiles := { tiled with tiles := #[] }
    expectRejected "0-tile program" "tile list is empty"
      (verifyAndSealTiledWithViews prog zeroTiles)
    let zeroOutProg : AneProgram := { prog with graph := { prog.graph with outputs := #[] }, outputNames := #[] }
    expectRejected "0-output program" "full program has 0 outputs"
      (verifyAndSealTiledWithViews zeroOutProg tiled)
  ))

  -- N13: 0-input graph and batch N != 1 graph input are rejected (Go `internal/ane/tiled.go` parity)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: 0-input graph and N!=1 input shape are rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let zeroInProg : AneProgram := { prog with graph := { prog.graph with inputs := #[] } }
    expectRejected "0-input program" "full program has 0 inputs"
      (verifyAndSealTiledWithViews zeroInProg tiled)
    let badBatchTy : TensorType := { shape := #[2, 4, 32, 32], dtype := .fp16 }
    let badBatchProg : AneProgram := { prog with graph := { prog.graph with inputs := #[(0, "x", badBatchTy)] } }
    expectRejected "N=2 graph input" "batch dimension N=2 != 1"
      (verifyAndSealTiledWithViews badBatchProg tiled)
  ))

  -- N14: Corrupted `machine.inputSurfaces` / `machine.outputSurfaces` (N != 1, empty, wrong layout)
  tasks := tasks.push (fun () => checkOk "verify-tile [neg]: corrupted machine inputSurfaces & outputSurfaces (N!=1/empty/layout) are rejected" (do
    let prog := mkConv1x1Relu Target.h16 4 32 32 1
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let some p0 := tiled.programs[0]? | throw "missing prog_0"
    let in0 := p0.compiled.machine.inputSurfaces[0]!
    let out0 := p0.compiled.machine.outputSurfaces[0]!
    -- Empty machine.inputSurfaces
    let emptyInMach := { p0.compiled.machine with inputSurfaces := #[] }
    let emptyInTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := emptyInMach } }] }
    expectRejected "empty machine.inputSurfaces" "expected 1 machine input surface, got 0"
      (verifyAndSealTiledWithViews prog emptyInTiled)
    -- N = 2 on machine.inputSurfaces[0]
    let badInNMach := { p0.compiled.machine with inputSurfaces := #[{ in0 with n := 2 }] }
    let badInNTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badInNMach } }] }
    expectRejected "N=2 machine.inputSurfaces" "batch dimension N=2 != 1"
      (verifyAndSealTiledWithViews prog badInNTiled)
    -- Wrong rowStride on machine.inputSurfaces[0]
    let badInStrideMach := { p0.compiled.machine with inputSurfaces := #[{ in0 with rowStride := in0.rowStride + 64 }] }
    let badInStrideTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badInStrideMach } }] }
    expectRejected "wrong machine.inputSurfaces rowStride" "layout mismatch"
      (verifyAndSealTiledWithViews prog badInStrideTiled)
    -- N = 2 on machine.outputSurfaces[0]
    let badOutNMach := { p0.compiled.machine with outputSurfaces := #[{ out0 with n := 2 }] }
    let badOutNTiled := { tiled with programs := #[{ p0 with compiled := { p0.compiled with machine := badOutNMach } }] }
    expectRejected "N=2 machine.outputSurfaces" "batch dimension N=2 != 1"
      (verifyAndSealTiledWithViews prog badOutNTiled)
  ))

  runTasks parallel tasks

end VerifyTileTests
