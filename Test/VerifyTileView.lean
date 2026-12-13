module

public import Test.Harness
import Vane.Backend.MemoryPlan
import Vane.VerifyTileView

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
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Formal 2D Spatial Tiling with Spatial View Macros Verification Tests (`Test.VerifyTileView`)

Positive and negative tamper-rejection tests for `Vane.VerifyTileView.validateSpatialTiledWithViews`,
`verifyAndSealTiledWithViews`, and `compileVerifiedSpatialTiledWithViews`.
-/

namespace VerifyTileViewTests

private def tilePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x3000, 0xb000,
  0x2c00, 0xac00, 0x3600, 0xb600
]

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkSurfaceBytes (d : TensorDims) (seed : Nat) : ByteArray := Id.run do
  let rowSt := alignUp (2 * d.w) dmaLineBytes
  let planeSt := d.h * rowSt
  let span := d.c * planeSt
  let mut bs := ByteArray.mk (Array.replicate span 0)
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        let idx := (ch * 31 + r * 17 + col * 7 + seed) % tilePalette.size
        let v := tilePalette.getD idx 0x3c00
        let off := ch * planeSt + r * rowSt + 2 * col
        bs := bs.set! off (v &&& 0xff).toUInt8
        bs := bs.set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8
  return bs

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

private def extractTileInput (fullIn : ByteArray) (c fullH fullW inY0 inX0 tileH tileW : Nat) :
    Except String ByteArray := do
  if inY0 + tileH > fullH || inX0 + tileW > fullW then
    throw s!"extractTileInput out of bounds: [{inY0}+{tileH}, {inX0}+{tileW}] > ({fullH}, {fullW})"
  let fullRowSt := alignUp (2 * fullW) dmaLineBytes
  let fullPlaneSt := fullH * fullRowSt
  let tileRowSt := alignUp (2 * tileW) dmaLineBytes
  let tilePlaneSt := tileH * tileRowSt
  let mut out := ByteArray.mk (Array.replicate (c * tilePlaneSt) 0)
  for ch in [:c] do
    for r in [:tileH] do
      let srcOff := ch * fullPlaneSt + (inY0 + r) * fullRowSt + 2 * inX0
      let dstOff := ch * tilePlaneSt + r * tileRowSt
      for col in [:tileW] do
        let b0 ← readU8 fullIn (srcOff + 2 * col)
        let b1 ← readU8 fullIn (srcOff + 2 * col + 1)
        out := out.set! (dstOff + 2 * col) b0
        out := out.set! (dstOff + 2 * col + 1) b1
  pure out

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

private def assertBitExactSurface (label : String) (sh : Shape4D) (got want : ByteArray) :
    Except String Unit := do
  if got.size != want.size then
    throw s!"{label}: byte size mismatch ({got.size} != {want.size})"
  let rowSt := alignUp (2 * sh.w) dmaLineBytes
  let planeSt := sh.h * rowSt
  for ch in [:sh.c] do
    for r in [:sh.h] do
      for col in [:sh.w] do
        let off := ch * planeSt + r * rowSt + 2 * col
        let gv ← readU16LE got off
        let wv ← readU16LE want off
        if gv != wv then
          throw s!"{label}: mismatch at (c={ch},h={r},w={col}): got {toHex gv.toNat} != want {toHex wv.toNat}"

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

private def expectNodesRejected (label : String) (expectedSub : String)
    (res : Except String (List (ValueId × TileValState))) : Except String Unit := do
  match res with
  | .error msg =>
    if !containsSubstr msg expectedSub then
      throw s!"{label}: expected error containing '{expectedSub}', got '{msg}'"
    pure ()
  | .ok _ => throw s!"{label}: expected validateTileNodesWithViews rejection containing '{expectedSub}', but got .ok"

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
        { name := "conv1", op := .neConv 3 3 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv3x3",
          inputs := #[0], outputs := #[(1, ty)] },
        { name := "conv2", op := .neConv 3 3 1 1 .same .dense c c (.fp16 w2) (some b2) .none none 2 "conv3x3",
          inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    outputNames := #["y"]
  }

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

/-- Build the exact ONNX U-Net with `DepthToSpace(blocksize=2, mode="DCR")` from `Test/SpatialTile.lean:464`. -/
private def lowerUnetD2sOnnx (target : Target := .h17) : Except String LowerResult := do
  let c := 2; let h := 64; let w := 64
  let wEnc := mkDetF32 (c * c * 9) 0.05
  let bEnc := mkDetF32 c 0.1
  let wDown := mkDetF32 ((4 * c) * c * 9) 0.04
  let bDown := mkDetF32 (4 * c) 0.08
  let wOut := mkDetF32 (c * c * 9) 0.05
  let bOut := mkDetF32 c 0.06
  let gb := pbGraph "unet_d2s"
    #[pbVI "x" #[1, c, h, w]]
    #[pbVI "y" #[1, c, h, w]]
    #[
      pbF32Tensor "w_enc" #[c, c, 3, 3] wEnc,
      pbF32Tensor "b_enc" #[c] bEnc,
      pbF32Tensor "w_down" #[4 * c, c, 3, 3] wDown,
      pbF32Tensor "b_down" #[4 * c] bDown,
      pbF32Tensor "w_out" #[c, c, 3, 3] wOut,
      pbF32Tensor "b_out" #[c] bOut
    ]
    #[
      pbNode "Conv" "enc" #["x", "w_enc", "b_enc"] #["enc_out"]
        #[pbAttrInts "pads" #[1, 1, 1, 1]],
      pbNode "Conv" "down" #["enc_out", "w_down", "b_down"] #["down_out"]
        #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 1, 1]],
      pbNode "Relu" "down_relu" #["down_out"] #["relu_out"],
      pbNode "DepthToSpace" "d2s" #["relu_out"] #["up_out"]
        #[pbAttrInt "blocksize" 2, pbAttrString "mode" "DCR"],
      pbNode "Add" "skip_add" #["enc_out", "up_out"] #["merged"],
      pbNode "Conv" "head" #["merged", "w_out", "b_out"] #["y"]
        #[pbAttrInts "pads" #[1, 1, 1, 1]]
    ]
  let model ← parseVerifiedOnnx (pbWrapModel 17 gb)
  lowerOnnx model { target := target, allowViewOps := true }

public def runVerifyTileViewTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- Positive Tests (all seal via `verifyAndSealTiledWithViews` AND bit-exact!)
  -- ==========================================================================

  -- P1: Exact ONNX U-Net with DepthToSpace(2, DCR) from `Test/SpatialTile.lean:464`
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: ONNX U-Net with DepthToSpace(2) seals & matches monolithic 0-ULP bit-exact" (do
    let lowered ← lowerUnetD2sOnnx .h17
    let d : TensorDims := { c := 2, h := 64, w := 64 }
    let sh : Shape4D := { n := 1, c := 2, h := 64, w := 64 }
    let inBytes := mkSurfaceBytes d 73
    let (_, monoCm) ← compileAneProgram lowered.aneProgram .off true
    let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!
    let vt ← compileVerifiedSpatialTiledWithViews lowered.aneProgram (.grid { gridH := 2, gridW := 2 }) .off true
    if vt.tiled.programs.size != 1 || vt.tiled.tiles.size != 4 then
      throw s!"unet-d2s: expected 1 program & 4 tiles, got {vt.tiled.programs.size} & {vt.tiled.tiles.size}"
    let stitched ← simulateTiled vt.tiled inBytes
    assertBitExactSurface "verify-tile-view/unet-d2s" sh stitched monoOut
  ))

  -- P2: ONNX SpaceToDepth 2x2 (`s2dW` + `s2dH`) wrapped in Conv3x3 -> SpaceToDepth(2) -> Conv3x3
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: SpaceToDepth(2x2) pipeline seals & matches monolithic 0-ULP bit-exact" (do
    let c := 2; let h := 32; let w := 32
    let inD : TensorDims := { c := c, h := h, w := w }
    let outSh : Shape4D := { n := 1, c := 4 * c, h := h / 2, w := w / 2 }
    let inBytes := mkSurfaceBytes inD 97
    let w1 := mkDetF32 (c * c * 9) 0.06
    let b1 := mkDetF32 c 0.05
    let w2 := mkDetF32 ((4 * c) * (4 * c) * 9) 0.03
    let b2 := mkDetF32 (4 * c) 0.04
    let gb := pbGraph "s2d_net"
      #[pbVI "x" #[1, c, h, w]]
      #[pbVI "y" #[1, 4 * c, h / 2, w / 2]]
      #[
        pbF32Tensor "w1" #[c, c, 3, 3] w1,
        pbF32Tensor "b1" #[c] b1,
        pbF32Tensor "w2" #[4 * c, 4 * c, 3, 3] w2,
        pbF32Tensor "b2" #[4 * c] b2
      ]
      #[
        pbNode "Conv" "c1" #["x", "w1", "b1"] #["c1_out"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
        pbNode "SpaceToDepth" "s2d" #["c1_out"] #["s2d_out"] #[pbAttrInt "blocksize" 2],
        pbNode "Conv" "c2" #["s2d_out", "w2", "b2"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1]]
      ]
    let model ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx model { target := .h17, allowViewOps := true }
    let (_, monoCm) ← compileAneProgram lowered.aneProgram .off true
    let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!
    let vt ← compileVerifiedSpatialTiledWithViews lowered.aneProgram (.grid { gridH := 2, gridW := 2 }) .off true
    let stitched ← simulateTiled vt.tiled inBytes
    assertBitExactSurface "verify-tile-view/s2d-2x2" outSh stitched monoOut
  ))

  -- P3: ONNX Nearest Upsample 2x2 (`upsampleW` + `upsampleH`) wrapped in Conv3x3 -> Upsample(2x2) -> Conv3x3
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: nearest Upsample(2x2) pipeline seals & matches monolithic 0-ULP bit-exact" (do
    let c := 2; let h := 16; let w := 16
    let inD : TensorDims := { c := c, h := h, w := w }
    let outSh : Shape4D := { n := 1, c := c, h := 2 * h, w := 2 * w }
    let inBytes := mkSurfaceBytes inD 113
    let w1 := mkDetF32 (c * c * 9) 0.05
    let b1 := mkDetF32 c 0.07
    let w2 := mkDetF32 (c * c * 9) 0.04
    let b2 := mkDetF32 c 0.03
    let gb := pbGraph "upsample_net"
      #[pbVI "x" #[1, c, h, w]]
      #[pbVI "y" #[1, c, 2 * h, 2 * w]]
      #[
        pbF32Tensor "w1" #[c, c, 3, 3] w1,
        pbF32Tensor "b1" #[c] b1,
        pbF32Tensor "scales" #[4] #[1.0, 1.0, 2.0, 2.0],
        pbF32Tensor "w2" #[c, c, 3, 3] w2,
        pbF32Tensor "b2" #[c] b2
      ]
      #[
        pbNode "Conv" "c1" #["x", "w1", "b1"] #["c1_out"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
        pbNode "Resize" "up" #["c1_out", "", "scales"] #["up_out"]
          #[pbAttrString "mode" "nearest", pbAttrString "coordinate_transformation_mode" "asymmetric",
            pbAttrString "nearest_mode" "floor"],
        pbNode "Conv" "c2" #["up_out", "w2", "b2"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1]]
      ]
    let model ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx model { target := .h17, allowViewOps := true }
    let (_, monoCm) ← compileAneProgram lowered.aneProgram .off true
    let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!
    let vt ← compileVerifiedSpatialTiledWithViews lowered.aneProgram (.grid { gridH := 2, gridW := 2 }) .off true
    let stitched ← simulateTiled vt.tiled inBytes
    assertBitExactSurface "verify-tile-view/upsample-2x2" outSh stitched monoOut
  ))

  -- P4: H-strip (`stripAxis = 2`, `stripCount > 1`) tiled model
  tasks := tasks.push (fun () => checkOk "verify-tile-view [pos]: H-strip (stripAxis=2) tiled model seals & matches monolithic 0-ULP bit-exact" (do
    let prog := mkTwoLayerConv3x3 Target.h17 2 32 32 19
    let inBytes := mkSurfaceBytes { c := 2, h := 32, w := 32 } 41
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
    let inBytes := mkSurfaceBytes { c := 4, h := 1, w := 128 } 53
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

  -- N5: Non-trivial crop tamper (shifted `cropY`/`cropX` with in-bounds `outY0`/`outX0` on U-Net D2S)
  tasks := tasks.push (fun () => checkOk "verify-tile-view [neg]: non-trivial crop tamper (shifted cropY/cropX with in-bounds outY0/outX0) is rejected" (do
    let lowered ← lowerUnetD2sOnnx .h17
    let tiled ← compileSpatialTiledAneProgram lowered.aneProgram (.grid { gridH := 2, gridW := 2 }) .off true
    -- Tile 3 (`tile_1_1`) has `inY0=28, cropY=4, outY0=32, outH=32, p.outH=36`: shift `cropY` to 3 (still in bounds `3+32 <= 36`!)
    let t3 := tiled.tiles[3]!
    let badCropY := { tiled with tiles := tiled.tiles.set! 3 { t3 with cropY := t3.cropY - 1 } }
    expectRejected "shifted cropY with in-bounds outY0" "crop/origin mismatch"
      (verifyAndSealTiledWithViews lowered.aneProgram badCropY)
    let badCropX := { tiled with tiles := tiled.tiles.set! 3 { t3 with cropX := t3.cropX - 1 } }
    expectRejected "shifted cropX with in-bounds outX0" "crop/origin mismatch"
      (verifyAndSealTiledWithViews lowered.aneProgram badCropX)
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
