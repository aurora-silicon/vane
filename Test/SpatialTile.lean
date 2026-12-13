module

import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
public import Test.Harness
import Vane.Backend.SpatialTile

open Lean (Json)
open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Conv
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.SpatialTile
open Vane.Graph
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Track 2b Tests — 2D Spatial Tile Compiler (`Vane.Backend.SpatialTile`)
-/

namespace SpatialTileTests

/-- Deterministic fp16 value palette covering ±0, subnormals, normals, and signed values. -/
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

/-- Extract a 2D `[1, C, tileH, tileW]` patch at `(inY0, inX0)` from a 64B-row-aligned FP16
    surface `[1, C, fullH, fullW]`, matching `vane-runner run-tiled`. -/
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

/-- Simulate a `SpatialTiledProgram` end-to-end by independently verifying every distinct HWX
    program via `verifyHwxTasksSummary`, executing each tile through `Machine.runBytes` (`simHwx`),
    cropping `[cropY : cropY + outH, cropX : cropX + outW]`, and stitching into the full output
    surface (verifying exact 1-to-1 coverage with zero overlaps and zero gaps). -/
private def simulateSpatialTiled (tiled : SpatialTiledProgram) (fullInBytes : ByteArray) :
    Except String ByteArray := do
  let expInSpan := tiled.input.c * tiled.input.h * tiled.input.rowStride
  if fullInBytes.size != expInSpan then
    throw s!"sim tiled: input size {fullInBytes.size}B != expected {expInSpan}B"

  -- Independently re-verify every distinct compiled HWX program via TCB verifier
  for p in tiled.programs do
    let sum ← verifyHwxTasksSummary p.compiled.hwx p.compiled.info (requireKnownTask := true)
    if sum.total != p.compiled.verifySummary.total then
      throw s!"sim tiled: program '{p.name}' verifier task count mismatch"

  let outC := tiled.output.c
  let outFullH := tiled.output.h
  let outFullW := tiled.output.w
  let outRowSt := tiled.output.rowStride
  let outPlaneSt := outFullH * outRowSt
  let mut stitched := ByteArray.mk (Array.replicate (outC * outPlaneSt) 0)
  let mut covered : Array Bool := Array.replicate (outFullH * outFullW) false

  for t in tiled.tiles do
    let some p := tiled.programs[t.programIdx]?
      | throw s!"sim tiled: tile '{t.name}' references missing program index {t.programIdx}"
    if p.name != t.programName then
      throw s!"sim tiled: tile '{t.name}' program name '{t.programName}' != '{p.name}'"
    let tileIn ← extractTileInput fullInBytes tiled.input.c tiled.input.h tiled.input.w
      t.inY0 t.inX0 p.inH p.inW
    let hwOuts ← Machine.runBytes p.compiled.hwx #[tileIn]
    if hwOuts.size != 1 then
      throw s!"sim tiled: tile '{t.name}' expected 1 HWX output surface, got {hwOuts.size}"
    let tileOut := hwOuts[0]!
    let tileOutRowSt := alignUp (2 * p.outW) dmaLineBytes
    let tileOutPlaneSt := p.outH * tileOutRowSt
    if tileOut.size != outC * tileOutPlaneSt then
      throw s!"sim tiled: tile '{t.name}' output size {tileOut.size}B != {outC * tileOutPlaneSt}B"
    if t.cropY + t.outH > p.outH || t.cropX + t.outW > p.outW then
      throw s!"sim tiled: tile '{t.name}' crop exceeds tile output dims"
    if t.outY0 + t.outH > outFullH || t.outX0 + t.outW > outFullW then
      throw s!"sim tiled: tile '{t.name}' output placement exceeds full output dims"

    for r in [:t.outH] do
      for col in [:t.outW] do
        let flatIdx := (t.outY0 + r) * outFullW + (t.outX0 + col)
        if covered[flatIdx]! then
          throw s!"sim tiled: overlapping tile write at ({t.outY0 + r}, {t.outX0 + col})"
        covered := covered.set! flatIdx true

    for ch in [:outC] do
      for r in [:t.outH] do
        let srcRow := ch * tileOutPlaneSt + (t.cropY + r) * tileOutRowSt + 2 * t.cropX
        let dstRow := ch * outPlaneSt + (t.outY0 + r) * outRowSt + 2 * t.outX0
        for col in [:t.outW] do
          let b0 ← readU8 tileOut (srcRow + 2 * col)
          let b1 ← readU8 tileOut (srcRow + 2 * col + 1)
          stitched := stitched.set! (dstRow + 2 * col) b0
          stitched := stitched.set! (dstRow + 2 * col + 1) b1

  for idx in [:covered.size] do
    if !covered[idx]! then
      throw s!"sim tiled: uncovered output pixel at ({idx / outFullW}, {idx % outFullW})"

  pure stitched

/-- Assert 0-ULP bit-exact equality on every `(c, y, x)` FP16 word between stitched and monolithic outputs. -/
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

/-- Build a 2-layer biased `Conv3x3(same) + ReLU -> Conv3x3(same)` `AneProgram`. -/
private def mkTwoLayerBiasedConv3x3 (target : Target) (c h w : Nat) : AneProgram :=
  let ty := mkTy c h w
  let w1 := mkSmallFp16Bytes (c * c * 9) 11
  let b1 := mkBiasBytes c 3
  let w2 := mkSmallFp16Bytes (c * c * 9) 29
  let b2 := mkBiasBytes c 7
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

/-- Validate rendered `tile_manifest.json` parses cleanly and satisfies `vane-runner run-tiled` schema v1. -/
private def validateTileManifestSchema (label : String) (tiled : SpatialTiledProgram) :
    Except String Unit := do
  let raw := renderTileManifestJson tiled
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => throw s!"{label}: tile_manifest.json parse error: {e}"

  let ver ← match j.getObjValAs? Nat "version" with
    | .ok v => pure v | .error e => throw s!"{label}: missing version ({e})"
  if ver != 1 then
    throw s!"{label}: expected version=1, got {ver}"

  let bMode ← match j.getObjValAs? String "border_mode" with
    | .ok s => pure s | .error e => throw s!"{label}: missing border_mode ({e})"
  if bMode != "zero" then
    throw s!"{label}: expected border_mode='zero', got '{bMode}'"

  let checkSurf := fun (key : String) (exp : TileSurfaceMeta) => do
    let obj ← match j.getObjVal? key with
      | .ok o => pure o | .error e => throw s!"{label}: missing '{key}' ({e})"
    let nm ← match obj.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: {key}.name ({e})"
    let c ← match obj.getObjValAs? Nat "c" with
      | .ok n => pure n | .error e => throw s!"{label}: {key}.c ({e})"
    let h ← match obj.getObjValAs? Nat "h" with
      | .ok n => pure n | .error e => throw s!"{label}: {key}.h ({e})"
    let w ← match obj.getObjValAs? Nat "w" with
      | .ok n => pure n | .error e => throw s!"{label}: {key}.w ({e})"
    let rs ← match obj.getObjValAs? Nat "row_stride" with
      | .ok n => pure n | .error e => throw s!"{label}: {key}.row_stride ({e})"
    let expRs := alignUp (2 * exp.w) 64
    if nm != exp.name || c != exp.c || h != exp.h || w != exp.w || rs != expRs then
      throw s!"{label}: {key} mismatch ({nm},{c},{h},{w},{rs} vs {exp.name},{exp.c},{exp.h},{exp.w},{expRs})"
  checkSurf "input" tiled.input
  checkSurf "output" tiled.output

  let jProgs ← match j.getObjValAs? (Array Json) "programs" with
    | .ok arr => pure arr | .error e => throw s!"{label}: missing programs ({e})"
  if jProgs.size != tiled.programs.size then
    throw s!"{label}: programs length {jProgs.size} != {tiled.programs.size}"
  for i in [:jProgs.size] do
    let jp := jProgs[i]!
    let some p := tiled.programs[i]? | throw s!"{label}: missing program {i}"
    let nm ← match jp.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: programs[{i}].name ({e})"
    let hwx ← match jp.getObjValAs? String "hwx" with
      | .ok s => pure s | .error e => throw s!"{label}: programs[{i}].hwx ({e})"
    let inH ← match jp.getObjValAs? Nat "in_h" with
      | .ok n => pure n | .error e => throw s!"{label}: programs[{i}].in_h ({e})"
    let inW ← match jp.getObjValAs? Nat "in_w" with
      | .ok n => pure n | .error e => throw s!"{label}: programs[{i}].in_w ({e})"
    let outH ← match jp.getObjValAs? Nat "out_h" with
      | .ok n => pure n | .error e => throw s!"{label}: programs[{i}].out_h ({e})"
    let outW ← match jp.getObjValAs? Nat "out_w" with
      | .ok n => pure n | .error e => throw s!"{label}: programs[{i}].out_w ({e})"
    if nm != s!"prog_{i}" || hwx != s!"prog_{i}/program.hwx" ||
       inH != p.inH || inW != p.inW || outH != p.outH || outW != p.outW then
      throw s!"{label}: programs[{i}] mismatch"

  let jTiles ← match j.getObjValAs? (Array Json) "tiles" with
    | .ok arr => pure arr | .error e => throw s!"{label}: missing tiles ({e})"
  if jTiles.size != tiled.tiles.size then
    throw s!"{label}: tiles length {jTiles.size} != {tiled.tiles.size}"
  for i in [:jTiles.size] do
    let jt := jTiles[i]!
    let t := tiled.tiles[i]!
    let nm ← match jt.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: tiles[{i}].name ({e})"
    let pNm ← match jt.getObjValAs? String "program" with
      | .ok s => pure s | .error e => throw s!"{label}: tiles[{i}].program ({e})"
    let inY0 ← match jt.getObjValAs? Nat "in_y0" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].in_y0 ({e})"
    let inX0 ← match jt.getObjValAs? Nat "in_x0" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].in_x0 ({e})"
    let cropY ← match jt.getObjValAs? Nat "crop_y" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].crop_y ({e})"
    let cropX ← match jt.getObjValAs? Nat "crop_x" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].crop_x ({e})"
    let outY0 ← match jt.getObjValAs? Nat "out_y0" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].out_y0 ({e})"
    let outX0 ← match jt.getObjValAs? Nat "out_x0" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].out_x0 ({e})"
    let outH ← match jt.getObjValAs? Nat "out_h" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].out_h ({e})"
    let outW ← match jt.getObjValAs? Nat "out_w" with
      | .ok n => pure n | .error e => throw s!"{label}: tiles[{i}].out_w ({e})"
    if nm != t.name || pNm != t.programName || inY0 != t.inY0 || inX0 != t.inX0 ||
       cropY != t.cropY || cropX != t.cropX || outY0 != t.outY0 || outX0 != t.outX0 ||
       outH != t.outH || outW != t.outW then
      throw s!"{label}: tiles[{i}] mismatch"

public def runSpatialTileTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- Test 1: 2-layer biased Conv3x3(same) + ReLU -> Conv3x3(same) (64x64, 2x2 grid)
  -- Assert 1 shared program (34x34), simHwx all 4 tiles, stitch, 0-ULP bit-exact vs monolithic!
  tasks := tasks.push (fun () => checkOk "spatial-tile: 2-layer biased Conv3x3(same)+ReLU (64x64, 2x2) shares 1 program (34x34), 0-ULP bit-exact on H16 & H17" (do
    let d : TensorDims := { c := 2, h := 64, w := 64 }
    let sh : Shape4D := { n := 1, c := 2, h := 64, w := 64 }
    let inBytes := mkSurfaceBytes d 19
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push fun () => do
        let prog := mkTwoLayerBiasedConv3x3 tgt 2 64 64
        let (_, monoCm) ← compileAneProgram prog .off true
        let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

        let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
        if tiled.programs.size != 1 then
          throw s!"{tgt.name}: expected 1 shared program for 2x2 symmetric grid, got {tiled.programs.size}"
        let some p0 := tiled.programs[0]? | throw s!"{tgt.name}: missing prog_0"
        if p0.inH != 34 || p0.inW != 34 || p0.outH != 34 || p0.outW != 34 then
          throw s!"{tgt.name}: expected 34x34 -> 34x34 program, got {p0.inH}x{p0.inW} -> {p0.outH}x{p0.outW}"
        if tiled.tiles.size != 4 then
          throw s!"{tgt.name}: expected 4 tiles, got {tiled.tiles.size}"
        -- Verify interior-only halo coordinates: (0,0) -> in(0,0) crop(0,0); (1,1) -> in(30,30) crop(2,2)
        let t00 := tiled.tiles[0]!
        let t11 := tiled.tiles[3]!
        if t00.inY0 != 0 || t00.inX0 != 0 || t00.cropY != 0 || t00.cropX != 0 then
          throw s!"{tgt.name}: bad tile_0_0 placement {repr t00}"
        if t11.inY0 != 30 || t11.inX0 != 30 || t11.cropY != 2 || t11.cropX != 2 then
          throw s!"{tgt.name}: bad tile_1_1 placement {repr t11}"
        validateTileManifestSchema s!"{tgt.name}/2x2" tiled
        let stitched ← simulateSpatialTiled tiled inBytes
        assertBitExactSurface s!"{tgt.name}/2x2" sh stitched monoOut
    runChecks parallel checks
  ))

  -- Test 2: 1x2 horizontal split, 2x1 vertical split, and 3x3 grid on 2-layer biased Conv3x3(same)
  tasks := tasks.push (fun () => checkOk "spatial-tile: 1x2, 2x1, and 3x3 grids on 2-layer biased Conv3x3 deduplicate programs and match monolithic 0-ULP bit-exact" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 2a. 1x2 horizontal split on 64x64 -> 1 shared program (64x34)
    checks := checks.push fun () => do
      let d : TensorDims := { c := 2, h := 64, w := 64 }
      let sh : Shape4D := { n := 1, c := 2, h := 64, w := 64 }
      let inBytes := mkSurfaceBytes d 31
      let prog := mkTwoLayerBiasedConv3x3 .h17 2 64 64
      let (_, monoCm) ← compileAneProgram prog .off true
      let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

      let tiled1x2 ← compileSpatialTiledAneProgram prog (.grid { gridH := 1, gridW := 2 }) .off true
      if tiled1x2.programs.size != 1 then
        throw s!"1x2: expected 1 shared program, got {tiled1x2.programs.size}"
      let some p0 := tiled1x2.programs[0]? | throw "1x2: missing prog_0"
      if p0.inH != 64 || p0.inW != 34 then
        throw s!"1x2: expected 64x34 input, got {p0.inH}x{p0.inW}"
      validateTileManifestSchema "1x2" tiled1x2
      let out1x2 ← simulateSpatialTiled tiled1x2 inBytes
      assertBitExactSurface "1x2" sh out1x2 monoOut

      -- 2x1 vertical split on 64x64 -> 1 shared program (34x64)
      let tiled2x1 ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 1 }) .off true
      if tiled2x1.programs.size != 1 then
        throw s!"2x1: expected 1 shared program, got {tiled2x1.programs.size}"
      let some q0 := tiled2x1.programs[0]? | throw "2x1: missing prog_0"
      if q0.inH != 34 || q0.inW != 64 then
        throw s!"2x1: expected 34x64 input, got {q0.inH}x{q0.inW}"
      validateTileManifestSchema "2x1" tiled2x1
      let out2x1 ← simulateSpatialTiled tiled2x1 inBytes
      assertBitExactSurface "2x1" sh out2x1 monoOut

    -- 2b. 3x3 grid on 60x60 (exact multiple of 3 -> corner 22x22, h-edge 22x24, w-edge 24x22, interior 24x24)
    checks := checks.push fun () => do
      let d : TensorDims := { c := 2, h := 60, w := 60 }
      let sh : Shape4D := { n := 1, c := 2, h := 60, w := 60 }
      let inBytes := mkSurfaceBytes d 43
      let prog := mkTwoLayerBiasedConv3x3 .h17 2 60 60
      let (_, monoCm) ← compileAneProgram prog .off true
      let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

      let tiled3x3 ← compileSpatialTiledAneProgram prog (.grid { gridH := 3, gridW := 3 }) .off true
      if tiled3x3.tiles.size != 9 then
        throw s!"3x3(60): expected 9 tiles, got {tiled3x3.tiles.size}"
      if tiled3x3.programs.size != 4 then
        throw s!"3x3(60): expected 4 deduplicated programs (corner/h-edge/w-edge/interior), got {tiled3x3.programs.size}"
      validateTileManifestSchema "3x3-60" tiled3x3
      let out3x3 ← simulateSpatialTiled tiled3x3 inBytes
      assertBitExactSurface "3x3-60" sh out3x3 monoOut

    -- 2c. 3x3 grid on 64x64 (non-multiple of 3 -> symmetric [21,22,21] STILL deduplicates to 4 programs!)
    checks := checks.push fun () => do
      let d : TensorDims := { c := 2, h := 64, w := 64 }
      let sh : Shape4D := { n := 1, c := 2, h := 64, w := 64 }
      let inBytes := mkSurfaceBytes d 59
      let prog := mkTwoLayerBiasedConv3x3 .h17 2 64 64
      let (_, monoCm) ← compileAneProgram prog .off true
      let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

      let tiled3x3 ← compileSpatialTiledAneProgram prog (.grid { gridH := 3, gridW := 3 }) .off true
      if tiled3x3.tiles.size != 9 then
        throw s!"3x3(64): expected 9 tiles, got {tiled3x3.tiles.size}"
      if tiled3x3.programs.size != 4 then
        throw s!"3x3(64): expected <= 4 deduplicated programs, got {tiled3x3.programs.size}"
      validateTileManifestSchema "3x3-64" tiled3x3
      let out3x3 ← simulateSpatialTiled tiled3x3 inBytes
      assertBitExactSurface "3x3-64" sh out3x3 monoOut

    runChecks parallel checks
  ))

  -- Test 3: Multi-scale U-Net skip DAG:
  --   Conv3x3 -> Conv3x3(s=2) -> ReLU -> DepthToSpace(2) -> Add(skip) -> Conv3x3 (2x2 grid)
  --   Verified via BOTH ONNX `DepthToSpace(2)` lowering AND native phase-conv (`hx=2, vy=2`)!
  tasks := tasks.push (fun () => checkOk "spatial-tile: multi-scale U-Net skip DAG (Conv3x3 -> Conv3x3(s=2) -> ReLU -> DepthToSpace(2) -> Add(skip) -> Conv3x3, 2x2) 0-ULP bit-exact" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 3a. Full ONNX U-Net with `DepthToSpace(blocksize=2, mode="DCR")` on [1, 2, 64, 64]
    checks := checks.push fun () => do
      let c := 2
      let h := 64
      let w := 64
      let d : TensorDims := { c := c, h := h, w := w }
      let sh : Shape4D := { n := 1, c := c, h := h, w := w }
      let inBytes := mkSurfaceBytes d 73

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
      let lowered ← lowerOnnx model { target := .h17, allowViewOps := true }

      let (_, monoCm) ← compileAneProgram lowered.aneProgram .off true
      let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

      let tiled ← compileSpatialTiledAneProgram lowered.aneProgram (.grid { gridH := 2, gridW := 2 }) .off true
      if tiled.programs.size != 1 then
        throw s!"unet-d2s: expected 1 shared program for symmetric 2x2 U-Net, got {tiled.programs.size}"
      let some p0 := tiled.programs[0]? | throw "unet-d2s: missing prog_0"
      if p0.inH != 36 || p0.inW != 36 || p0.outH != 36 || p0.outW != 36 then
        throw s!"unet-d2s: expected 36x36 -> 36x36 U-Net tile program, got {p0.inH}x{p0.inW} -> {p0.outH}x{p0.outW}"
      validateTileManifestSchema "unet-d2s" tiled
      let stitched ← simulateSpatialTiled tiled inBytes
      assertBitExactSurface "unet-d2s" sh stitched monoOut

    -- 3b. Direct AneProgram multi-scale U-Net with MaxPool(2x2, s=2) + phase-conv(hx=2, vy=2) + skip Add
    checks := checks.push fun () => do
      let c := 2
      let h := 32
      let w := 32
      let d : TensorDims := { c := c, h := h, w := w }
      let sh : Shape4D := { n := 1, c := c, h := h, w := w }
      let inBytes := mkSurfaceBytes d 89
      let tyFull := mkTy c h w
      let tyHalf := mkTy c (h / 2) (w / 2)
      let wEnc := mkSmallFp16Bytes (c * c * 9) 5
      let bEnc := mkBiasBytes c 2
      -- Phase-conv 1x1 (hx=2, vy=2) has 4 phases * cout * cin * 1 taps
      let wUp := mkSmallFp16Bytes (c * 4 * c) 13
      let bUp := mkBiasBytes (c * 4) 17
      let wHead := mkSmallFp16Bytes (c * c * 9) 23
      let bHead := mkBiasBytes c 9
      let prog : AneProgram := {
        graph := {
          target := .h17
          inputs := #[(0, "x", tyFull)]
          nodes := #[
            { name := "enc", op := .neConv 3 3 1 1 .same .dense c c (.fp16 wEnc) (some bEnc) .none none 1 "conv3x3", inputs := #[0], outputs := #[(1, tyFull)] },
            { name := "pool", op := .pe (.pool .max 2 2 2 2 .valid true) none, inputs := #[1], outputs := #[(2, tyHalf)] },
            { name := "relu", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, tyHalf)] },
            { name := "up", op := .neConv 1 1 1 1 .same .dense c c (.fp16 wUp) (some bUp) .none none 2 "phase_up" 2 2 false, inputs := #[3], outputs := #[(4, tyFull)] },
            { name := "skip", op := .pe (.binary .add false) none, inputs := #[1, 4], outputs := #[(5, tyFull)] },
            { name := "head", op := .neConv 3 3 1 1 .same .dense c c (.fp16 wHead) (some bHead) .none none 3 "conv3x3", inputs := #[5], outputs := #[(6, tyFull)] }
          ]
          outputs := #[6]
        }
        outputNames := #["unet_phase_out"]
      }
      let (_, monoCm) ← compileAneProgram prog .off true
      let monoOut := (← Machine.runBytes monoCm.hwx #[inBytes])[0]!

      let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
      if tiled.programs.size != 1 then
        throw s!"unet-phase: expected 1 shared program, got {tiled.programs.size}"
      validateTileManifestSchema "unet-phase" tiled
      let stitched ← simulateSpatialTiled tiled inBytes
      assertBitExactSurface "unet-phase" sh stitched monoOut

    runChecks parallel checks
  ))

  -- Test 4: `tile_manifest.json` schema validation & RFC 8259 string escaping
  tasks := tasks.push (fun () => checkOk "spatial-tile: tile_manifest.json schema v1 & RFC 8259 control-character escaping" (do
    let baseProg := mkTwoLayerBiasedConv3x3 .h17 2 16 16
    let tiledBase ← compileSpatialTiledAneProgram baseProg (.grid { gridH := 2, gridW := 2 }) .off true
    validateTileManifestSchema "base-manifest" tiledBase
    let weirdIn := "in_\x00_\x01_\x08_\x0c_\x1b_\x1f_\n_\r_\t_\"_\\"
    let weirdOut := "out_\"quote\"_\\slash\\_\x02_\x1e_end"
    let tiled : SpatialTiledProgram := {
      tiledBase with
      input := { tiledBase.input with name := weirdIn }
      output := { tiledBase.output with name := weirdOut }
    }
    let raw := renderTileManifestJson tiled
    for esc in #["\\u0000", "\\u0001", "\\u0008", "\\u000c", "\\u001b", "\\u001f", "\\u0002", "\\u001e", "\\n", "\\r", "\\t", "\\\"", "\\\\"] do
      if (raw.splitOn esc).length <= 1 then
        throw s!"tile_manifest.json missing RFC 8259 escape '{esc}'"
    validateTileManifestSchema "rfc8259-manifest" tiled
  ))

  -- Test 5: Fail-closed tests (unsupported ops, multi-I/O, invalid specs, partition conflict)
  tasks := tasks.push (fun () => checkOk "spatial-tile: fail-closed on reduce(hw), matmul, spatial slice/concat, edgePad, multi-IO, bad specs, and --partition conflict" (do
    -- 5a. SpatialTileMode.parse? positive & negative
    if SpatialTileMode.parse? "off" != some .off then throw "failed to parse 'off'"
    if SpatialTileMode.parse? "OFF" != some .off then throw "failed to parse 'OFF'"
    if SpatialTileMode.parse? "2x2" != some (.grid { gridH := 2, gridW := 2 }) then throw "failed to parse '2x2'"
    if SpatialTileMode.parse? "1x2" != some (.grid { gridH := 1, gridW := 2 }) then throw "failed to parse '1x2'"
    if SpatialTileMode.parse? "2x1" != some (.grid { gridH := 2, gridW := 1 }) then throw "failed to parse '2x1'"
    if SpatialTileMode.parse? "3x3" != some (.grid { gridH := 3, gridW := 3 }) then throw "failed to parse '3x3'"
    for bad in #["0x2", "2x0", "1x1", "0x0", "bad", "2x", "x2", "2x2x2", "-1x2", ""] do
      if (SpatialTileMode.parse? bad).isSome then
        throw s!"SpatialTileMode.parse? must reject '{bad}'"

    -- 5b. Combining --spatial-tile with --partition != off must fail cleanly
    match checkSpatialTilePartitionConflict (.grid { gridH := 2, gridW := 2 }) true with
    | .ok _ => throw "must reject combining --spatial-tile with --partition"
    | .error _ => pure ()
    checkSpatialTilePartitionConflict (.grid { gridH := 2, gridW := 2 }) false
    checkSpatialTilePartitionConflict .off true

    let grid2x2 : SpatialTileMode := .grid { gridH := 2, gridW := 2 }
    let expectReject (label : String) (p : AneProgram) (m : SpatialTileMode := grid2x2) := do
      match compileSpatialTiledAneProgram p m .off true with
      | .ok _ => throw s!"{label}: unexpectedly accepted by spatial-tile compiler"
      | .error _ => pure ()

    let ty := mkTy 4 16 16

    -- 5c. Global reduce(hw) MUST be rejected
    let redHwProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "red_hw", op := .pe (.reduce .mean { reduceH := true, reduceW := true } 0) none, inputs := #[0], outputs := #[(1, mkTy 4 1 1)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    expectReject "reduce(hw)" redHwProg

    -- Channel-only reduce(c) MUST be accepted and 0-ULP bit-exact!
    let redCProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "red_c", op := .neAct (.channelReduce .sum) none 0, inputs := #[0], outputs := #[(1, mkTy 1 16 16)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    let tiledRedC ← compileSpatialTiledAneProgram redCProg grid2x2 .off true
    let inRedC := mkSurfaceBytes { c := 4, h := 16, w := 16 } 103
    let (_, monoRedC) ← compileAneProgram redCProg .off true
    let outRedCMono := (← Machine.runBytes monoRedC.hwx #[inRedC])[0]!
    let outRedCTiled ← simulateSpatialTiled tiledRedC inRedC
    assertBitExactSurface "reduce(c)" { n := 1, c := 1, h := 16, w := 16 } outRedCTiled outRedCMono

    -- 5d. MatMul MUST be rejected
    let mmProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", mkTy 8 1 8)]
        nodes := #[
          { name := "mm", op := .neMatmul 1 8 8 8 false false f16PosOne 0 8, inputs := #[0, 0], outputs := #[(1, mkTy 8 1 8)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    expectReject "matmul" mmProg (.grid { gridH := 1, gridW := 2 })

    -- 5e. Spatial slice (along H) MUST be rejected
    let inSh16 : Shape4D := { n := 1, c := 4, h := 16, w := 16 }
    let vpSlH ← planSlice inSh16 #[0, 0, 0, 0] #[1, 4, 8, 16] #[1, 1, 1, 1]
    let slHProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "sl_h", op := .dmaView (dmaViewSpecFromPlan inSh16 vpSlH) "slice", inputs := #[0], outputs := #[(1, mkTy 4 8 16)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    expectReject "spatial-slice(H)" slHProg

    -- 5f. Spatial concat (along H) MUST be rejected
    let catHDesc := dmaViewSpecFromConcat #[inSh16, inSh16] 2 { n := 1, c := 4, h := 32, w := 16 }
    let catHProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "cat_h", op := .dmaView catHDesc "concat", inputs := #[0, 0], outputs := #[(1, mkTy 4 32 16)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    expectReject "spatial-concat(H)" catHProg

    -- 5g. Non-zero edge-replicate padding (`edgePad = true`) MUST be rejected
    let wEdge := mkSmallFp16Bytes (4 * 4 * 9) 5
    let edgePadProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "conv_ep", op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 wEdge) none .none none 1 "conv3x3" 1 1 true, inputs := #[0], outputs := #[(1, ty)] }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    expectReject "edgePad" edgePadProg

    -- 5h. Multi-input (2 inputs) and multi-output (2 outputs) MUST be rejected
    let multiInProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x0", ty), (1, "x1", ty)]
        nodes := #[
          { name := "add", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
    }
    expectReject "multi-input" multiInProg

    let multiOutProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "a", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "b", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[1, 2]
      }
      outputNames := #["y0", "y1"]
    }
    expectReject "multi-output" multiOutProg

    -- 5i. Spatially-varying constant tensor (`H > 1 || W > 1`) MUST be rejected, while
    --     channel-only `[1, C, 1, 1]` broadcast constant MUST be accepted!
    let spatialConstGb := pbGraph "spatial_const"
      #[pbVI "x" #[1, 2, 8, 8]]
      #[pbVI "y" #[1, 2, 8, 8]]
      #[pbF32Tensor "c_hw" #[1, 2, 8, 8] (mkDetF32 (2 * 8 * 8) 0.1)]
      #[pbNode "Add" "add_c" #["x", "c_hw"] #["y"]]
    let scModel ← parseVerifiedOnnx (pbWrapModel 17 spatialConstGb)
    let scLowered ← lowerOnnx scModel { target := .h17, allowViewOps := true }
    expectReject "spatial-const-broadcast" scLowered.aneProgram

    let chanConstGb := pbGraph "chan_const"
      #[pbVI "x" #[1, 2, 8, 8]]
      #[pbVI "y" #[1, 2, 8, 8]]
      #[pbF32Tensor "c_ch" #[1, 2, 1, 1] #[0.25, -0.5]]
      #[pbNode "Add" "add_ch" #["x", "c_ch"] #["y"]]
    let ccModel ← parseVerifiedOnnx (pbWrapModel 17 chanConstGb)
    let ccLowered ← lowerOnnx ccModel { target := .h17, allowViewOps := true }
    let tiledCC ← compileSpatialTiledAneProgram ccLowered.aneProgram grid2x2 .off true
    let inCC := mkSurfaceBytes { c := 2, h := 8, w := 8 } 127
    let (_, monoCC) ← compileAneProgram ccLowered.aneProgram .off true
    let outCCMono := (← Machine.runBytes monoCC.hwx #[inCC])[0]!
    let outCCTiled ← simulateSpatialTiled tiledCC inCC
    assertBitExactSurface "channel-only-const-broadcast" { n := 1, c := 2, h := 8, w := 8 } outCCTiled outCCMono

    -- 5j. Grid exceeding output spatial dims MUST be rejected
    let smallProg := mkTwoLayerBiasedConv3x3 .h17 2 4 4
    expectReject "grid-gt-out" smallProg (.grid { gridH := 5, gridW := 2 })

    pure ()
  ))

  runTasks parallel tasks

end SpatialTileTests
