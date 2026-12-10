module

import Lean.Data.Json.Printer
import Vane.Cli.Common
import Vane.Frontend.SafeTensors

namespace Vane.Cli

open Lean (Json)
open Vane.Hwx
open Vane.Sections
open Vane.Verify
open Vane.Frontend.SafeTensors

public def cmdValidate (args : List String) : IO UInt32 := do
  let mut hwxPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--hwx" :: tl =>
      match requireArgValue "--hwx" tl with
      | .ok (v, tl') => hwxPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--check-tasks" :: tl =>
      rest := tl
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for validate"
      IO.eprintln usage
      return 1
    | [] => break

  let some path := hwxPath
    | do IO.eprintln "error: --hwx <path> is required"; return 1

  let hwxBytes ← try
    IO.FS.readBinFile path
  catch e =>
    IO.eprintln s!"error: failed to read '{path}': {e}"
    return 1

  let info ← match validateHwx hwxBytes with
    | .ok i => pure i
    | .error e =>
      IO.eprintln s!"HWX validation failed: {e}"
      return 1

  let summary ← match verifyHwxTasksSummary hwxBytes info (requireKnownTask := true) with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"task-legality validation failed: {e}"
      return 1

  let secs ← match buildSections hwxBytes with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"LOAD section derivation failed: {e}"
      return 1
  match validateSectionsWithInfo info secs with
  | .ok () => pure ()
  | .error e =>
    IO.eprintln s!"LOAD section validation failed: {e}"
    return 1

  let surfDesc := info.surfaces.toList.map fun s =>
    s!"{s.shortName}({s.direction.name} {s.n}x{s.channels}x{s.height}x{s.width} span={s.span}B)"
  IO.println s!"status: ok"
  IO.println s!"target: {info.target.name}"
  IO.println s!"surfaces ({info.surfaces.size}): {String.intercalate ", " surfDesc}"
  IO.println s!"tasks: {info.taskStream.taskCount} (records={info.records}, text={info.textSection.size}B, relocs={info.relocCount})"
  if summary.total > 0 then
    IO.println s!"verified_tasks: {summary.total} (conv={summary.neConv}, ne_act={summary.neAct}, pe={summary.peOp}, pe_pool={summary.pePool}, pe_reduce={summary.peReduce}, ne_pool={summary.nePool}, ne_chan_reduce={summary.neChannelReduce}, ne_view={summary.neView}, ne_matmul={summary.neMatmul})"
    if summary.neConv > 0 then
      IO.println s!"verified_conv_tasks: {summary.neConv}"
  IO.println s!"bar_refs: {formatBarSlots info.taskStream.barSlots}"
  IO.println s!"kernel: {match info.kernelSection with | some k => s!"{k.size}B" | none => "none"}, scratch: {match info.scratchSection with | some sc => s!"{sc.size}B" | none => "none"}"
  IO.println s!"sections: generic={secs.generic.size}B operation={secs.operation.size}B procedure={secs.procedure.size}B text-properties={secs.textProperties.size}B"
  return 0

public def cmdInspectSafeTensors (args : List String) : IO UInt32 := do
  let mut filePath : Option String := none
  let mut exportDir : Option String := none
  let mut strict : Bool := false
  let mut asJson : Bool := false
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--file" :: tl =>
      match requireArgValue "--file" tl with
      | .ok (v, tl') => filePath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--export-dir" :: tl =>
      match requireArgValue "--export-dir" tl with
      | .ok (v, tl') => exportDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--strict" :: tl =>
      strict := true; rest := tl
    | "--json" :: tl =>
      asJson := true; rest := tl
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for inspect-safetensors"
      IO.eprintln usage
      return 1
    | [] => break

  let some fPath := filePath
    | do IO.eprintln "error: --file <path> is required"; return 1

  let sf ← match ← loadSafeTensors (System.FilePath.mk fPath) { strict := strict } with
    | .ok s => pure s
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let exported ← match exportDir with
    | none => pure #[]
    | some eDir =>
      match ← sf.exportFp16Dir (System.FilePath.mk eDir) with
      | .ok ex => pure ex
      | .error e => IO.eprintln s!"error: {e}"; return 1

  let totalBytes : Nat := sf.tensors.foldl (fun acc t => acc + t.byteLen) 0

  if asJson then
    let tensorJsons := sf.tensors.map fun t =>
      Json.mkObj [
        ("name", Json.str t.name),
        ("dtype", Json.str t.dtype),
        ("shape", Json.arr (t.shape.map fun (d : Nat) => Json.num d)),
        ("data_offsets", Json.arr #[Json.num t.beginOff, Json.num t.endOff]),
        ("byte_len", Json.num t.byteLen)
      ]
    let metaFields := if sf.metadata.isEmpty then [] else
      [("metadata", Json.mkObj (sf.metadata.toList.map fun (k, v) => (k, Json.str v)))]
    let exportFields := if exported.isEmpty then [] else
      [("exported", Json.arr (exported.map fun e => Json.mkObj [
        ("name", Json.str e.name),
        ("dtype", Json.str e.dtype),
        ("shape", Json.arr (e.shape.map fun (d : Nat) => Json.num d)),
        ("file", Json.str e.file),
        ("out_bytes", Json.num e.outBytes)
      ]))]
    let rep := Json.mkObj ([
      ("file", Json.str fPath),
      ("tensor_count", Json.num sf.tensors.size),
      ("total_bytes", Json.num totalBytes)
    ] ++ metaFields ++ [("tensors", Json.arr tensorJsons)] ++ exportFields)
    IO.println rep.pretty
    return 0

  IO.println s!"safetensors: {fPath} ({sf.tensors.size} tensors, {totalBytes} bytes)"
  for info in sf.tensors do
    IO.println s!"  {info.name} dtype={info.dtype} shape={info.shape.toList} bytes={info.byteLen}"
  if !exported.isEmpty then
    IO.println s!"exported {exported.size} fp16 tensor files to {exportDir.getD ""}"
  return 0

/-- Run a compiled program in the core machine model (`Vane.Spec.Machine`, fp16 instance).
    Takes one `--input` per input surface, in surface order (`x`, then `z` for a binary op).
    Input and output files use the raw surface format of `vane-runner run --input` / `--output-out`. -/
public def cmdSimHwx (args : List String) : IO UInt32 := do
  let mut hwxPath : Option String := none
  let mut inputPaths : Array String := #[]
  let mut outPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--hwx" :: tl =>
      match requireArgValue "--hwx" tl with
      | .ok (v, tl') => hwxPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--input" :: tl =>
      match requireArgValue "--input" tl with
      | .ok (v, tl') => inputPaths := inputPaths.push v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out" :: tl | "--output-out" :: tl =>
      match requireArgValue "--out" tl with
      | .ok (v, tl') => outPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for sim-hwx"
      IO.eprintln usage
      return 1
    | [] => break

  let some hPath := hwxPath
    | do IO.eprintln "error: --hwx <program.hwx> is required"; return 1
  let some oPath := outPath
    | do IO.eprintln "error: --out <out.bin> is required"; return 1
  if inputPaths.isEmpty then
    IO.eprintln "error: at least one --input <in.bin> is required"
    return 1

  let hwxBytes ← try IO.FS.readBinFile hPath catch e =>
    IO.eprintln s!"error: failed to read '{hPath}': {e}"; return 1
  let mut inputs : Array ByteArray := Array.mkEmpty inputPaths.size
  for p in inputPaths do
    let bs ← try IO.FS.readBinFile p catch e =>
      IO.eprintln s!"error: failed to read input '{p}': {e}"; return 1
    inputs := inputs.push bs

  let outs ← match Vane.Spec.Machine.runBytes hwxBytes inputs with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"error: core machine model: {e}"
      return 1
  let some out := outs[0]?
    | do IO.eprintln "error: core machine model returned no output surface"; return 1

  let path := System.FilePath.mk oPath
  try
    if let some parent := path.parent then
      if parent.toString != "" then
        IO.FS.createDirAll parent
    IO.FS.writeBinFile path out
  catch e =>
    IO.eprintln s!"error: failed to write output '{oPath}': {e}"
    return 1
  IO.println s!"sim-hwx: out={out.size}B"
  return 0

end Vane.Cli
