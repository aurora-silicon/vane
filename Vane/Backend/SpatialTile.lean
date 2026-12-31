module

import Vane.Backend.SpatialTile.Analysis
import Vane.Backend.SpatialTile.Plan
public import Vane.Backend.SyncAndEmit.Types
import Vane.Backend.SyncAndEmit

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

  let sa ← analyzeSpatialProgram prog grid.gridH grid.gridW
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
