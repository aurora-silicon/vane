module

import Vane.Cli.Inspect
import Vane.Cli.Emit
import Vane.Frontend.Lower

open Vane.TaskStream
open Vane.Ane
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.UnifiedChain
open Vane.Elf
open Vane.Spec
open Vane.Frontend.Lower
open Vane.Cli

private def usage : String :=
  "Usage:\n" ++
  "  vane compile-onnx --target <h16|h17> --model <path> [--placement auto|l2|dram]\n" ++
  "                    [--strip-height <off|auto|N>] [--partition <off|auto|N>]\n" ++
  "                    [--spatial-tile <off|GyxGx>] [--allow-w-strip]\n" ++
  "                    [--emit-sections] --out-dir <dir>\n" ++
  "  vane compile-server-elf [<model.onnx> | --model <path>] (--out|-o) <binary> [--target <h17|h16>]\n" ++
  "                          [--placement auto|l2|dram] [--strip-height <off|auto|N>]\n" ++
  "                          [--partition <off|auto|N>] [--allow-w-strip] [--json]\n" ++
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

private structure CompileCommonFlags where
  target?         : Option Target := none
  modelPath?      : Option String := none
  placement       : EdgePlacementMode := .auto
  stripMode       : StripMode := .off
  partitionMode   : PartitionMode := .off
  spatialTileMode : SpatialTileMode := .off
  allowWStrip     : Bool := false
  emitSections    : Bool := false
  outDir?         : Option String := none
  outPath?        : Option String := none
  jsonOutput      : Bool := false

private structure CompileFlagPolicy where
  cmdName              : String
  allowSpatialTile     : Bool := false
  allowEmitSections    : Bool := false
  allowOutDir          : Bool := false
  allowOutPath         : Bool := false
  allowPositionalModel : Bool := false
  allowJson            : Bool := false

private def parseCompileCommonFlags (policy : CompileFlagPolicy) (args : List String) :
    Except String CompileCommonFlags := do
  let mut cfg : CompileCommonFlags := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      let (v, tl') ← requireArgVal "--target" tl
      match parseTargetCli v with
      | some t => cfg := { cfg with target? := some t }; rest := tl'
      | none => throw s!"unknown target '{v}' (expected h16 or h17)"
    | "--model" :: tl =>
      let (v, tl') ← requireArgVal "--model" tl
      cfg := { cfg with modelPath? := some v }; rest := tl'
    | "--placement" :: tl =>
      let (v, tl') ← requireArgVal "--placement" tl
      match parsePlacementCli v with
      | some p => cfg := { cfg with placement := p }; rest := tl'
      | none => throw s!"unknown placement '{v}' (expected auto, l2, or dram)"
    | "--strip-height" :: tl =>
      let (v, tl') ← requireArgVal "--strip-height" tl
      match parseStripModeCli v with
      | some m => cfg := { cfg with stripMode := m }; rest := tl'
      | none => throw s!"invalid --strip-height '{v}' (expected off, auto, or positive integer)"
    | "--partition" :: tl =>
      let (v, tl') ← requireArgVal "--partition" tl
      match parsePartitionModeCli v with
      | some m => cfg := { cfg with partitionMode := m }; rest := tl'
      | none => throw s!"invalid --partition '{v}' (expected off, auto, or positive integer)"
    | "--allow-w-strip" :: tl =>
      cfg := { cfg with allowWStrip := true }; rest := tl
    | "--spatial-tile" :: tl =>
      if !policy.allowSpatialTile then
        throw s!"unknown argument '--spatial-tile' for {policy.cmdName}"
      let (v, tl') ← requireArgVal "--spatial-tile" tl
      match parseSpatialTileModeCli v with
      | some m => cfg := { cfg with spatialTileMode := m }; rest := tl'
      | none => throw s!"invalid --spatial-tile '{v}' (expected off or GyxGx with Gy*Gx>=2)"
    | "--emit-sections" :: tl =>
      if !policy.allowEmitSections then
        throw s!"unknown argument '--emit-sections' for {policy.cmdName}"
      cfg := { cfg with emitSections := true }; rest := tl
    | "--out-dir" :: tl =>
      if !policy.allowOutDir then
        throw s!"unknown argument '--out-dir' for {policy.cmdName}"
      let (v, tl') ← requireArgVal "--out-dir" tl
      cfg := { cfg with outDir? := some v }; rest := tl'
    | "--out" :: tl =>
      if !policy.allowOutPath then
        throw s!"unknown argument '--out' for {policy.cmdName}"
      let (v, tl') ← requireArgVal "--out" tl
      cfg := { cfg with outPath? := some v }; rest := tl'
    | "-o" :: tl =>
      if !policy.allowOutPath then
        throw s!"unknown argument '-o' for {policy.cmdName}"
      let (v, tl') ← requireArgVal "-o" tl
      cfg := { cfg with outPath? := some v }; rest := tl'
    | "--json" :: tl =>
      if !policy.allowJson then
        throw s!"unknown argument '--json' for {policy.cmdName}"
      cfg := { cfg with jsonOutput := true }; rest := tl
    | flag :: tl =>
      if flag.startsWith "--partition=" then
        let val := (flag.drop 12).toString
        match parsePartitionModeCli val with
        | some m => cfg := { cfg with partitionMode := m }; rest := tl
        | none => throw s!"invalid --partition '{val}'"
      else if policy.allowSpatialTile && flag.startsWith "--spatial-tile=" then
        let val := (flag.drop 15).toString
        match parseSpatialTileModeCli val with
        | some m => cfg := { cfg with spatialTileMode := m }; rest := tl
        | none => throw s!"invalid --spatial-tile '{val}'"
      else if policy.allowPositionalModel && !flag.startsWith "-" && cfg.modelPath?.isNone then
        cfg := { cfg with modelPath? := some flag }; rest := tl
      else
        throw s!"unknown argument '{flag}' for {policy.cmdName}"
    | [] => break
  return cfg

private def hexDigitLowerCli (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def escapeJsonCli (s : String) : String :=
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
        let hi := hexDigitLowerCli (code / 16)
        let lo := hexDigitLowerCli (code % 16)
        ((acc ++ "\\u00").push hi).push lo
      else
        acc.push c) ""

private def cmdCompileOnnx (args : List String) : IO UInt32 := do
  let policy : CompileFlagPolicy := {
    cmdName := "compile-onnx"
    allowSpatialTile := true
    allowEmitSections := true
    allowOutDir := true
  }
  let cfg ← match parseCompileCommonFlags policy args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      if e.startsWith "unknown argument" then IO.eprintln usage
      return 1

  let some target := cfg.target?
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some modelPath := cfg.modelPath?
    | do IO.eprintln "error: --model <path> is required"; return 1
  let some outDir := cfg.outDir?
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let rawOnnx ← try
    IO.FS.readBinFile (System.FilePath.mk modelPath)
  catch e =>
    IO.eprintln s!"error: failed to read ONNX model '{modelPath}': {e}"
    return 1

  let opts : CompileOnnxOpts := {
    target := target
    placement := cfg.placement
    stripMode := cfg.stripMode
    partitionMode := cfg.partitionMode
    spatialTileMode := cfg.spatialTileMode
    allowWStrip := cfg.allowWStrip
  }

  let chain ← match compileOnnxBytes rawOnnx opts with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: compile-onnx failed: {e}"
      return 1

  let (totalHwx, tasksStr) ← try
    writeVerifiedUnifiedChain (System.FilePath.mk outDir) chain .semantic cfg.emitSections
  catch e =>
    IO.eprintln s!"error: failed to write compiled outputs to '{outDir}': {e}"
    return 1

  IO.println s!"compiled {target.name} onnx (stages={chain.stageHwx.size}, tasks={tasksStr}, verification=semantic, total_hwx={totalHwx}B) to {outDir}"
  return 0

private def formatIoMetaJsonCli (items : Array (String × Nat)) : String :=
  let entries := items.toList.map fun (nm, sz) =>
    "{\"name\":\"" ++ escapeJsonCli nm ++ s!"\",\"bytes\":{sz}" ++ "}"
  "[" ++ String.intercalate "," entries ++ "]"

private def cmdCompileServerElf (args : List String) : IO UInt32 := do
  let policy : CompileFlagPolicy := {
    cmdName := "compile-server-elf"
    allowOutPath := true
    allowPositionalModel := true
    allowJson := true
  }
  let cfg ← match parseCompileCommonFlags policy args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      if e.startsWith "unknown argument" then IO.eprintln usage
      return 1

  let target := cfg.target?.getD .h17
  let some modelPath := cfg.modelPath?
    | do IO.eprintln "error: <model.onnx> or --model <path> is required"; return 1
  let some outPath := cfg.outPath?
    | do IO.eprintln "error: --out <binary> is required"; return 1

  let rawOnnx ← try
    IO.FS.readBinFile (System.FilePath.mk modelPath)
  catch e =>
    IO.eprintln s!"error: failed to read ONNX model '{modelPath}': {e}"
    return 1

  let opts : CompileOnnxOpts := {
    target := target
    placement := cfg.placement
    stripMode := cfg.stripMode
    partitionMode := cfg.partitionMode
    spatialTileMode := .off
    allowWStrip := cfg.allowWStrip
  }

  let srvElf ← match compileOnnxToVerifiedServerElf rawOnnx opts with
    | .ok e => pure e
    | .error err =>
      IO.eprintln s!"error: compile-server-elf failed: {err}"
      return 1

  let written ← match ← writeVerifiedElf (System.FilePath.mk outPath) srvElf.elf with
    | .ok n => pure n
    | .error err =>
      IO.eprintln s!"error: {err}"
      return 1

  let jsonPayload :=
    "{" ++
    s!"\"target\":\"{target.name}\"," ++
    s!"\"stages\":{srvElf.elf.chain.stageHwx.size}," ++
    s!"\"bytes\":{written}," ++
    s!"\"out\":\"{escapeJsonCli outPath}\"," ++
    s!"\"num_slots\":{srvElf.shmNumSlots}," ++
    s!"\"in_offset\":{srvElf.inOffset}," ++
    s!"\"in_bytes\":{srvElf.inBytes}," ++
    s!"\"out_offset\":{srvElf.outOffset}," ++
    s!"\"out_bytes\":{srvElf.outBytes}," ++
    s!"\"slot_stride\":{srvElf.slotStride}," ++
    s!"\"total_size\":{srvElf.totalSize}," ++
    s!"\"req_non_nan\":{if srvElf.reqNonNaN then "true" else "false"}," ++
    s!"\"req_ne_norm\":{if srvElf.reqNeNorm then "true" else "false"}," ++
    s!"\"inputs\":{formatIoMetaJsonCli srvElf.inputs}," ++
    s!"\"outputs\":{formatIoMetaJsonCli srvElf.outputs}" ++
    "}"

  if cfg.jsonOutput then
    IO.println jsonPayload
  else
    IO.println (s!"compiled {target.name} VaneServer static ELF64 (" ++
      s!"stages={srvElf.elf.chain.stageHwx.size}, bytes={written}B, verification=semantic, " ++
      s!"num_slots={srvElf.shmNumSlots}, in_offset={srvElf.inOffset}, in_bytes={srvElf.inBytes}, " ++
      s!"out_offset={srvElf.outOffset}, out_bytes={srvElf.outBytes}, slot_stride={srvElf.slotStride}, " ++
      s!"total_size={srvElf.totalSize}, req_non_nan={srvElf.reqNonNaN}, req_ne_norm={srvElf.reqNeNorm}) to {outPath}")
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | "compile-onnx" :: rest => cmdCompileOnnx rest
  | "compile-server-elf" :: rest => cmdCompileServerElf rest
  | "validate" :: rest => cmdValidate rest
  | "sim-hwx" :: rest => cmdSimHwx rest
  | "--help" :: _ | "-h" :: _ | [] =>
    IO.println usage
    return 0
  | cmd :: _ =>
    IO.eprintln s!"error: unknown subcommand '{cmd}'"
    IO.eprintln usage
    return 1
