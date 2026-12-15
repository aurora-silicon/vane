module

import Vane.Cli.Inspect
import Vane.Cli.Emit
import Vane.Frontend.Lower

open Vane.TaskStream
open Vane.Ane
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.UnifiedChain
open Vane.Spec
open Vane.Frontend.Lower
open Vane.Cli

private def usage : String :=
  "Usage:\n" ++
  "  vane compile-onnx --target <h16|h17> --model <path> [--placement auto|l2|dram]\n" ++
  "                    [--strip-height <off|auto|N>] [--partition <off|auto|N>]\n" ++
  "                    [--spatial-tile <off|GyxGx>] [--allow-w-strip]\n" ++
  "                    [--emit-sections] --out-dir <dir>\n" ++
  "  vane validate --hwx <path> [--check-tasks]\n" ++
  "  vane sim-hwx --hwx <program.hwx> --input <input.bin> [--input <input2.bin>] --out <out.bin>\n"

private def requireArgVal (flag : String) (rest : List String) :
    Except String (String × List String) :=
  match rest with
  | v :: tl => pure (v, tl)
  | [] => throw s!"missing value for {flag}"

private def parseTargetCli (s : String) : Option Target :=
  match s.toLower with
  | "h16" => some .h16
  | "h17" => some .h17
  | _ => none

private def parsePlacementCli (s : String) : Option EdgePlacementMode :=
  match s.toLower with
  | "auto" => some .auto
  | "l2" => some .l2
  | "dram" => some .dram
  | _ => none

private def parseStripModeCli (s : String) : Option StripMode :=
  match s.toLower with
  | "off" => some .off
  | "auto" => some .auto
  | raw =>
    match raw.toNat? with
    | some n => if n >= 1 then some (.fixed n) else none
    | none => none

private def parsePartitionModeCli (s : String) : Option PartitionMode :=
  match s.toLower with
  | "off" => some .off
  | "auto" => some .auto
  | raw =>
    match raw.toNat? with
    | some n => if n >= 1 then some (.stages n) else none
    | none => none

private def parseSpatialTileModeCli (s : String) : Option SpatialTileMode :=
  match s.toLower with
  | "off" => some .off
  | raw =>
    match raw.splitOn "x" with
    | [gyStr, gxStr] =>
      match gyStr.toNat?, gxStr.toNat? with
      | some gy, some gx =>
        if gy >= 1 && gx >= 1 && gy * gx >= 2 then
          some (.grid { gridH := gy, gridW := gx })
        else none
      | _, _ => none
    | _ => none

private def cmdCompileOnnx (args : List String) : IO UInt32 := do
  let mut target? : Option Target := none
  let mut modelPath? : Option String := none
  let mut placement : EdgePlacementMode := .auto
  let mut stripMode : StripMode := .off
  let mut partitionMode : PartitionMode := .off
  let mut spatialTileMode : SpatialTileMode := .off
  let mut allowWStrip : Bool := false
  let mut emitSections : Bool := false
  let mut outDir? : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgVal "--target" tl with
      | .ok (v, tl') =>
        match parseTargetCli v with
        | some t => target? := some t; rest := tl'
        | none => IO.eprintln s!"error: unknown target '{v}' (expected h16 or h17)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--model" :: tl =>
      match requireArgVal "--model" tl with
      | .ok (v, tl') => modelPath? := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--placement" :: tl =>
      match requireArgVal "--placement" tl with
      | .ok (v, tl') =>
        match parsePlacementCli v with
        | some p => placement := p; rest := tl'
        | none => IO.eprintln s!"error: unknown placement '{v}' (expected auto, l2, or dram)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--strip-height" :: tl =>
      match requireArgVal "--strip-height" tl with
      | .ok (v, tl') =>
        match parseStripModeCli v with
        | some m => stripMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --strip-height '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--partition" :: tl =>
      match requireArgVal "--partition" tl with
      | .ok (v, tl') =>
        match parsePartitionModeCli v with
        | some m => partitionMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --partition '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--spatial-tile" :: tl =>
      match requireArgVal "--spatial-tile" tl with
      | .ok (v, tl') =>
        match parseSpatialTileModeCli v with
        | some m => spatialTileMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --spatial-tile '{v}' (expected off or GyxGx with Gy*Gx>=2)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--allow-w-strip" :: tl =>
      allowWStrip := true; rest := tl
    | "--emit-sections" :: tl =>
      emitSections := true; rest := tl
    | "--out-dir" :: tl =>
      match requireArgVal "--out-dir" tl with
      | .ok (v, tl') => outDir? := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      if flag.startsWith "--partition=" then
        let val := (flag.drop 12).toString
        match parsePartitionModeCli val with
        | some m => partitionMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --partition '{val}'"; return 1
      else if flag.startsWith "--spatial-tile=" then
        let val := (flag.drop 15).toString
        match parseSpatialTileModeCli val with
        | some m => spatialTileMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --spatial-tile '{val}'"; return 1
      else
        IO.eprintln s!"error: unknown argument '{flag}' for compile-onnx"
        IO.eprintln usage
        return 1
    | [] => break

  let some target := target?
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some modelPath := modelPath?
    | do IO.eprintln "error: --model <path> is required"; return 1
  let some outDir := outDir?
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let rawOnnx ← try
    IO.FS.readBinFile (System.FilePath.mk modelPath)
  catch e =>
    IO.eprintln s!"error: failed to read ONNX model '{modelPath}': {e}"
    return 1

  let opts : CompileOnnxOpts := {
    target := target
    placement := placement
    stripMode := stripMode
    partitionMode := partitionMode
    spatialTileMode := spatialTileMode
    allowWStrip := allowWStrip
  }

  let chain ← match compileOnnxBytes rawOnnx opts with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: compile-onnx failed: {e}"
      return 1

  let (totalHwx, tasksStr) ← try
    writeVerifiedUnifiedChain (System.FilePath.mk outDir) chain .semantic emitSections
  catch e =>
    IO.eprintln s!"error: failed to write compiled outputs to '{outDir}': {e}"
    return 1

  IO.println s!"compiled {target.name} onnx (stages={chain.stageHwx.size}, tasks={tasksStr}, verification=semantic, total_hwx={totalHwx}B) to {outDir}"
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | "compile-onnx" :: rest => cmdCompileOnnx rest
  | "validate" :: rest => cmdValidate rest
  | "sim-hwx" :: rest => cmdSimHwx rest
  | "--help" :: _ | "-h" :: _ | [] =>
    IO.println usage
    return 0
  | cmd :: _ =>
    IO.eprintln s!"error: unknown subcommand '{cmd}'"
    IO.eprintln usage
    return 1
