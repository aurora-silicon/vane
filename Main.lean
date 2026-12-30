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
  "                          [--partition <off|auto|N>] [--spatial-tile <off|GyxGx>]\n" ++
  "                          [--allow-w-strip] [--json]\n" ++
  "  vane compile-llm-server --manifest <onnx_manifest.json> --out-elf <path> --out-bundle <path>\n" ++
  "                          [--max-slots 4] [--top-k 64] [--max-prefill-tokens N] [--jobs 4] [--json]\n" ++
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
    allowSpatialTile := true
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
    spatialTileMode := cfg.spatialTileMode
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

-- ============================================================================
-- Pure-Stdlib Total JSON Parser for `compile-llm-server --manifest`
-- ============================================================================

private inductive MiniJson where
  | null
  | bool  (b : Bool)
  | num   (n : Int)
  | float
  | str   (s : String)
  | arr   (xs : Array MiniJson)
  | obj   (kvs : Array (String × MiniJson))

private def jsonSkipWs (cs : Array Char) (pos : Nat) : Nat :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      jsonSkipWs cs (pos + 1)
    else pos
  else pos
termination_by cs.size - pos

private def jsonHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

private def jsonParseHex4 (cs : Array Char) (pos : Nat) : Except String Nat :=
  if h : pos + 3 < cs.size then
    match jsonHexDigit (cs[pos]'(by omega)),
          jsonHexDigit (cs[pos + 1]'(by omega)),
          jsonHexDigit (cs[pos + 2]'(by omega)),
          jsonHexDigit (cs[pos + 3]'h) with
    | some d0, some d1, some d2, some d3 =>
      .ok ((d0 <<< 12) ||| (d1 <<< 8) ||| (d2 <<< 4) ||| d3)
    | _, _, _, _ => .error s!"json: invalid \\uXXXX hex escape at char {pos}"
  else
    .error "json: truncated \\uXXXX escape"

private def jsonParseStringAux (cs : Array Char) (pos : Nat) (acc : String) :
    Except String (String × Nat) :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if c == '"' then
      .ok (acc, pos + 1)
    else if c == '\\' then
      if h2 : pos + 1 < cs.size then
        let esc := cs[pos + 1]'h2
        if esc == 'u' then do
          let u ← jsonParseHex4 cs (pos + 2)
          if 0xD800 ≤ u && u ≤ 0xDBFF then
            if hPair : pos + 7 < cs.size then
              if cs[pos + 6]'(by omega) == '\\' && cs[pos + 7]'hPair == 'u' then
                let lo ← jsonParseHex4 cs (pos + 8)
                if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                  let cp := 0x10000 + ((u - 0xD800) <<< 10) + (lo - 0xDC00)
                  jsonParseStringAux cs (pos + 12) (acc.push (Char.ofNat cp))
                else
                  .error s!"json: invalid low surrogate \\u{lo} at char {pos + 6}"
              else
                .error s!"json: unpaired high surrogate at char {pos}"
            else
              .error s!"json: truncated high surrogate pair at char {pos}"
          else if 0xDC00 ≤ u && u ≤ 0xDFFF then
            .error s!"json: unpaired low surrogate at char {pos}"
          else
            jsonParseStringAux cs (pos + 6) (acc.push (Char.ofNat u))
        else
          let ch? : Option Char :=
            match esc with
            | '"' => some '"'
            | '\\' => some '\\'
            | '/' => some '/'
            | 'b' => some (Char.ofNat 0x08)
            | 'f' => some (Char.ofNat 0x0c)
            | 'n' => some '\n'
            | 'r' => some '\r'
            | 't' => some '\t'
            | _ => none
          match ch? with
          | some ch => jsonParseStringAux cs (pos + 2) (acc.push ch)
          | none => .error s!"json: unsupported escape '\\{esc}' at char {pos}"
      else
        .error "json: unterminated string escape"
    else
      jsonParseStringAux cs (pos + 1) (acc.push c)
  else
    .error "json: unterminated string literal"
termination_by cs.size - pos

private def jsonParseDigitsAux (cs : Array Char) (pos : Nat) (acc : Nat) (saw : Bool) :
    Except String (Nat × Nat) :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if '0' ≤ c && c ≤ '9' then
      jsonParseDigitsAux cs (pos + 1) (acc * 10 + (c.toNat - '0'.toNat)) true
    else if saw then
      .ok (acc, pos)
    else
      .error s!"json: expected digit at char {pos}"
  else if saw then
    .ok (acc, pos)
  else
    .error s!"json: unexpected EOF in number"
termination_by cs.size - pos

private def jsonParseFloatTail (cs : Array Char) (pos : Nat) : Except String (Bool × Nat) := do
  let (hasFrac, p1) ←
    if h : pos < cs.size then
      if cs[pos]'h == '.' then do
        let (_, pF) ← jsonParseDigitsAux cs (pos + 1) 0 false
        .ok (true, pF)
      else
        .ok (false, pos)
    else
      .ok (false, pos)
  if h2 : p1 < cs.size then
    let ch := cs[p1]'h2
    if ch == 'e' || ch == 'E' then do
      let pSign :=
        if h3 : p1 + 1 < cs.size then
          let s := cs[p1 + 1]'h3
          if s == '+' || s == '-' then p1 + 2 else p1 + 1
        else
          p1 + 1
      let (_, pE) ← jsonParseDigitsAux cs pSign 0 false
      .ok (true, pE)
    else
      .ok (hasFrac, p1)
  else
    .ok (hasFrac, p1)

private def jsonExpectWord (cs : Array Char) (pos : Nat) (word : List Char) : Option Nat :=
  match word with
  | [] => some pos
  | ch :: rest =>
    if h : pos < cs.size then
      if cs[pos]'h == ch then jsonExpectWord cs (pos + 1) rest else none
    else none

private def jsonParseValAux (cs : Array Char) : Nat → Nat → Except String (MiniJson × Nat)
  | 0, _ => .error "json: parser fuel exhausted"
  | fuel + 1, rawPos => do
    let pos := jsonSkipWs cs rawPos
    if h : pos < cs.size then
      let c := cs[pos]'h
      if c == '"' then
        let (s, next) ← jsonParseStringAux cs (pos + 1) ""
        .ok (.str s, next)
      else if c == '[' then
        jsonParseArrAux cs fuel (pos + 1) #[]
      else if c == '{' then
        jsonParseObjAux cs fuel (pos + 1) #[]
      else if c == 't' then
        match jsonExpectWord cs pos ['t', 'r', 'u', 'e'] with
        | some next => .ok (.bool true, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == 'f' then
        match jsonExpectWord cs pos ['f', 'a', 'l', 's', 'e'] with
        | some next => .ok (.bool false, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == 'n' then
        match jsonExpectWord cs pos ['n', 'u', 'l', 'l'] with
        | some next => .ok (.null, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == '-' || ('0' ≤ c && c ≤ '9') then
        let (neg, p0) := if c == '-' then (true, pos + 1) else (false, pos)
        let (mag, p1) ← jsonParseDigitsAux cs p0 0 false
        let (isFloat, p2) ← jsonParseFloatTail cs p1
        if isFloat then
          .ok (.float, p2)
        else
          let v : Int := if neg then -(mag : Int) else (mag : Int)
          .ok (.num v, p2)
      else
        .error s!"json: unexpected character '{c}' at char {pos}"
    else
      .error "json: unexpected EOF"
where
  jsonParseArrAux (cs : Array Char) : Nat → Nat → Array MiniJson → Except String (MiniJson × Nat)
    | 0, _, _ => .error "json: array parser fuel exhausted"
    | fuel + 1, rawPos, acc => do
      let pos := jsonSkipWs cs rawPos
      if h : pos < cs.size then
        if cs[pos]'h == ']' && acc.isEmpty then
          .ok (.arr acc, pos + 1)
        else
          let (v, p1) ← jsonParseValAux cs fuel pos
          let p2 := jsonSkipWs cs p1
          if h2 : p2 < cs.size then
            let ch := cs[p2]'h2
            if ch == ',' then
              jsonParseArrAux cs fuel (p2 + 1) (acc.push v)
            else if ch == ']' then
              .ok (.arr (acc.push v), p2 + 1)
            else
              .error s!"json: expected ',' or ']' in array at char {p2}"
          else
            .error "json: unterminated array"
      else
        .error "json: unterminated array"

  jsonParseObjAux (cs : Array Char) : Nat → Nat → Array (String × MiniJson) → Except String (MiniJson × Nat)
    | 0, _, _ => .error "json: object parser fuel exhausted"
    | fuel + 1, rawPos, acc => do
      let pos := jsonSkipWs cs rawPos
      if h : pos < cs.size then
        if cs[pos]'h == '}' && acc.isEmpty then
          .ok (.obj acc, pos + 1)
        else if cs[pos]'h == '"' then
          let (k, p1) ← jsonParseStringAux cs (pos + 1) ""
          let p2 := jsonSkipWs cs p1
          if h2 : p2 < cs.size then
            if cs[p2]'h2 != ':' then
              .error s!"json: expected ':' after key '{k}' at char {p2}"
            else
              let (v, p3) ← jsonParseValAux cs fuel (p2 + 1)
              let p4 := jsonSkipWs cs p3
              if h4 : p4 < cs.size then
                let ch := cs[p4]'h4
                if ch == ',' then
                  jsonParseObjAux cs fuel (p4 + 1) (acc.push (k, v))
                else if ch == '}' then
                  .ok (.obj (acc.push (k, v)), p4 + 1)
                else
                  .error s!"json: expected ',' or '}}' in object at char {p4}"
              else
                .error "json: unterminated object"
          else
            .error "json: unexpected EOF after object key"
        else
          .error s!"json: expected string key in object at char {pos}"
      else
        .error "json: unterminated object"

private def parseMiniJson (src : String) : Except String MiniJson := do
  let cs := src.toList.toArray
  let (v, next) ← jsonParseValAux cs (cs.size + 16) 0
  let tail := jsonSkipWs cs next
  if tail != cs.size then
    .error s!"json: trailing characters at char {tail}"
  else
    .ok v

private def jsonObjField? (kvs : Array (String × MiniJson)) (key : String) : Option MiniJson :=
  (kvs.find? fun p => p.1 == key).map Prod.snd

private def jsonReqNat (kvs : Array (String × MiniJson)) (key : String) : Except String Nat :=
  match jsonObjField? kvs key with
  | some (.num n) => if n ≥ 0 then .ok n.toNat else .error s!"manifest: '{key}' must be non-negative"
  | some _ => .error s!"manifest: '{key}' must be an integer"
  | none => .error s!"manifest: missing required integer field '{key}'"

private def jsonOptNat (kvs : Array (String × MiniJson)) (key : String) (dflt : Nat) : Except String Nat :=
  match jsonObjField? kvs key with
  | none | some .null => .ok dflt
  | some (.num n) => if n ≥ 0 then .ok n.toNat else .error s!"manifest: '{key}' must be non-negative"
  | some _ => .error s!"manifest: '{key}' must be an integer"

private def jsonReqStr (kvs : Array (String × MiniJson)) (key : String) : Except String String :=
  match jsonObjField? kvs key with
  | some (.str s) => if s.isEmpty then .error s!"manifest: '{key}' must be non-empty" else .ok s
  | some _ => .error s!"manifest: '{key}' must be a string"
  | none => .error s!"manifest: missing required string field '{key}'"

private def jsonOptStr (kvs : Array (String × MiniJson)) (key : String) : Except String (Option String) :=
  match jsonObjField? kvs key with
  | none | some .null => .ok none
  | some (.str s) => if s.isEmpty then .ok none else .ok (some s)
  | some _ => .error s!"manifest: '{key}' must be a string or null"

private def jsonReqArr (kvs : Array (String × MiniJson)) (key : String) : Except String (Array MiniJson) :=
  match jsonObjField? kvs key with
  | some (.arr xs) => .ok xs
  | some _ => .error s!"manifest: '{key}' must be an array"
  | none => .error s!"manifest: missing required array field '{key}'"

private def jsonOptArr (kvs : Array (String × MiniJson)) (key : String) : Except String (Array MiniJson) :=
  match jsonObjField? kvs key with
  | none | some .null => .ok #[]
  | some (.arr xs) => .ok xs
  | some _ => .error s!"manifest: '{key}' must be an array"

private structure LlmCliFlags where
  manifestPath?     : Option String := none
  outElfPath?       : Option String := none
  outBundlePath?    : Option String := none
  maxSlots          : Nat := 4
  topK              : Nat := 64
  maxPrefillTokens? : Option Nat := none
  jobs              : Nat := 4
  jsonOutput        : Bool := false

private def parseLlmCliFlags (args : List String) : Except String LlmCliFlags := do
  let mut cfg : LlmCliFlags := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--manifest" :: tl =>
      let (v, tl') ← requireArgVal "--manifest" tl
      cfg := { cfg with manifestPath? := some v }; rest := tl'
    | "--out-elf" :: tl =>
      let (v, tl') ← requireArgVal "--out-elf" tl
      cfg := { cfg with outElfPath? := some v }; rest := tl'
    | "--out-bundle" :: tl =>
      let (v, tl') ← requireArgVal "--out-bundle" tl
      cfg := { cfg with outBundlePath? := some v }; rest := tl'
    | "--max-slots" :: tl =>
      let (v, tl') ← requireArgVal "--max-slots" tl
      match v.toNat? with
      | some n => cfg := { cfg with maxSlots := n }; rest := tl'
      | none => throw s!"invalid --max-slots '{v}'"
    | "--top-k" :: tl =>
      let (v, tl') ← requireArgVal "--top-k" tl
      match v.toNat? with
      | some n => cfg := { cfg with topK := n }; rest := tl'
      | none => throw s!"invalid --top-k '{v}'"
    | "--max-prefill-tokens" :: tl =>
      let (v, tl') ← requireArgVal "--max-prefill-tokens" tl
      match v.toNat? with
      | some n => cfg := { cfg with maxPrefillTokens? := some n }; rest := tl'
      | none => throw s!"invalid --max-prefill-tokens '{v}'"
    | "--jobs" :: tl =>
      let (v, tl') ← requireArgVal "--jobs" tl
      match v.toNat? with
      | some n => if n ≥ 1 then cfg := { cfg with jobs := n }; rest := tl' else throw "--jobs must be >= 1"
      | none => throw s!"invalid --jobs '{v}'"
    | "--json" :: tl =>
      cfg := { cfg with jsonOutput := true }; rest := tl
    | flag :: _ =>
      throw s!"unknown argument '{flag}' for compile-llm-server"
    | [] => break
  return cfg

private def resolveRelPath (baseDir : System.FilePath) (p : String) : System.FilePath :=
  if p.startsWith "/" then System.FilePath.mk p else baseDir / p

private def runChunkJobsBounded (jobs : Nat)
    (tasks : Array (Unit → Except String CompiledChunkPlan)) :
    IO (Except String (Array CompiledChunkPlan)) := do
  let mut out : Array CompiledChunkPlan := Array.mkEmpty tasks.size
  let batchSize := Nat.max 1 jobs
  let mut idx : Nat := 0
  while idx < tasks.size do
    let endIdx := Nat.min tasks.size (idx + batchSize)
    let mut spawned : Array (Task (Except String CompiledChunkPlan)) := Array.mkEmpty (endIdx - idx)
    for i in [idx : endIdx] do
      let f := tasks[i]!
      spawned := spawned.push (Task.spawn f)
    let mut firstErr : Option String := none
    for t in spawned do
      match t.get with
      | .ok plan =>
        if firstErr.isNone then
          out := out.push plan
      | .error e =>
        if firstErr.isNone then
          firstErr := some e
    if let some e := firstErr then
      return .error e
    idx := endIdx
  return .ok out

private def cmdCompileLlmServer (args : List String) : IO UInt32 := do
  let cfg ← match parseLlmCliFlags args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      if e.startsWith "unknown argument" then IO.eprintln usage
      return 1

  let some manifestPathStr := cfg.manifestPath?
    | do IO.eprintln "error: --manifest <onnx_manifest.json> is required"; return 1
  let some outElfStr := cfg.outElfPath?
    | do IO.eprintln "error: --out-elf <path> is required"; return 1
  let some outBundleStr := cfg.outBundlePath?
    | do IO.eprintln "error: --out-bundle <path> is required"; return 1

  let manifestPath := System.FilePath.mk manifestPathStr
  let baseDir := manifestPath.parent.getD (System.FilePath.mk ".")
  let manifestSrc ← try
    IO.FS.readFile manifestPath
  catch e =>
    IO.eprintln s!"error: failed to read manifest '{manifestPathStr}': {e}"
    return 1

  let kvs ← match parseMiniJson manifestSrc with
    | .ok (.obj kvs) => pure kvs
    | .ok _ => do IO.eprintln "error: manifest root must be a JSON object"; return 1
    | .error e => do IO.eprintln s!"error: failed to parse manifest '{manifestPathStr}': {e}"; return 1

  let parsedMeta ← match (do
      let hiddenSize ← jsonReqNat kvs "hidden_size"
      let numLayers ← jsonReqNat kvs "num_layers"
      let numKVHeads ← jsonReqNat kvs "num_kv_heads"
      let headDim ← jsonReqNat kvs "head_dim"
      let vocabSize ← jsonReqNat kvs "vocab_size"
      let ctxLen ← jsonReqNat kvs "ctx_len"
      let prefillLen ← jsonOptNat kvs "prefill_len" 0
      let maskWord ← jsonReqNat kvs "mask_fp16"
      if maskWord > 0xffff then throw s!"manifest: mask_fp16 ({maskWord}) exceeds uint16"
      let embedRel ← jsonReqStr kvs "embed_path"
      let cosRel ← jsonReqStr kvs "cos_path"
      let sinRel ← jsonReqStr kvs "sin_path"
      let preArr ← jsonOptArr kvs "prefill_chunks"
      let decArr ← jsonReqArr kvs "decode_chunks"
      let fnRel? ← jsonOptStr kvs "final_norm_onnx"
      let lmArr ← jsonReqArr kvs "lm_head_chunks"
      let parseLayerRef (j : MiniJson) : Except String (String × Nat × Nat) :=
        match j with
        | .obj c => do
          let onnx ← jsonReqStr c "onnx"
          let ls ← jsonReqNat c "layer_start"
          let lc ← jsonReqNat c "layer_count"
          .ok (onnx, ls, lc)
        | _ => .error "manifest: layer chunk entry must be an object"
      let parseLmRef (j : MiniJson) : Except String (String × Nat × Nat) :=
        match j with
        | .obj c => do
          let onnx ← jsonReqStr c "onnx"
          let vs ← jsonReqNat c "vocab_start"
          let vc ← jsonReqNat c "vocab_count"
          .ok (onnx, vs, vc)
        | _ => .error "manifest: lm_head chunk entry must be an object"
      let preRefs ← preArr.mapM parseLayerRef
      let decRefs ← decArr.mapM parseLayerRef
      let lmRefs ← lmArr.mapM parseLmRef
      pure (hiddenSize, numLayers, numKVHeads, headDim, vocabSize, ctxLen, prefillLen,
            maskWord.toUInt16, embedRel, cosRel, sinRel, preRefs, decRefs, fnRel?, lmRefs) : Except String _) with
    | .ok m => pure m
    | .error e => do IO.eprintln s!"error: {e}"; return 1

  let (hiddenSize, numLayers, numKVHeads, headDim, vocabSize, ctxLen, prefillLen,
       maskFP16, embedRel, cosRel, sinRel, preRefs, decRefs, fnRel?, lmRefs) := parsedMeta

  let readBin (rel : String) : IO ByteArray :=
    IO.FS.readBinFile (resolveRelPath baseDir rel)

  let (embedTable, cosTable, sinTable, preChunks, decChunks, finalNorm?, lmChunks) ← try
    let emb ← readBin embedRel
    let cos ← readBin cosRel
    let sin ← readBin sinRel
    let mut pre : Array LlmLayerChunkSpec := Array.mkEmpty preRefs.size
    for (p, ls, lc) in preRefs do
      pre := pre.push { rawOnnx := ← readBin p, layerStart := ls, layerCount := lc }
    let mut dec : Array LlmLayerChunkSpec := Array.mkEmpty decRefs.size
    for (p, ls, lc) in decRefs do
      dec := dec.push { rawOnnx := ← readBin p, layerStart := ls, layerCount := lc }
    let fn? ← match fnRel? with
      | none => pure none
      | some p => pure (some (← readBin p))
    let mut lm : Array LlmLmHeadChunkSpec := Array.mkEmpty lmRefs.size
    for (p, vs, vc) in lmRefs do
      lm := lm.push { rawOnnx := ← readBin p, vocabStart := vs, vocabCount := vc }
    pure (emb, cos, sin, pre, dec, fn?, lm)
  catch e =>
    IO.eprintln s!"error: failed to load manifest assets: {e}"
    return 1

  let maxPrefillTokens := cfg.maxPrefillTokens?.getD ctxLen
  let spec : LlmModelSpec := {
    hiddenSize       := hiddenSize
    numLayers        := numLayers
    numKVHeads       := numKVHeads
    headDim          := headDim
    vocabSize        := vocabSize
    ctxLen           := ctxLen
    prefillLen       := prefillLen
    maxSlots         := cfg.maxSlots
    topK             := cfg.topK
    maxPrefillTokens := maxPrefillTokens
    embedTable       := embedTable
    cosTable         := cosTable
    sinTable         := sinTable
    maskFP16         := maskFP16
    prefillChunks    := preChunks
    decodeChunks     := decChunks
    finalNorm        := finalNorm?
    lmHeadChunks     := lmChunks
  }

  let srvElf ←
    if cfg.jobs == 1 then
      match compileLlmToVerifiedServerElf spec with
      | .ok s => pure s
      | .error e => do IO.eprintln s!"error: compile-llm-server failed: {e}"; return 1
    else do
      if let .error e := validateLlmModelSpec spec then
        IO.eprintln s!"error: compile-llm-server failed: {e}"
        return 1
      let opts := spec.compileOpts
      let mut allTasks : Array (Unit → Except String CompiledChunkPlan) := #[]
      for c in spec.prefillChunks do
        let inD := llmLayerChunkExpectedInDims spec spec.prefillLen c.layerCount
        let outD := llmLayerChunkExpectedOutDims spec spec.prefillLen c.layerCount
        allTasks := allTasks.push fun () => compileOneLlmChunk c.rawOnnx opts inD outD
      for c in spec.decodeChunks do
        let inD := llmLayerChunkExpectedInDims spec 1 c.layerCount
        let outD := llmLayerChunkExpectedOutDims spec 1 c.layerCount
        allTasks := allTasks.push fun () => compileOneLlmChunk c.rawOnnx opts inD outD
      let hasFn := spec.finalNorm.isSome
      if let some fnOnnx := spec.finalNorm then
        let fnD := llmFinalNormExpectedDims spec
        allTasks := allTasks.push fun () => compileOneLlmChunk fnOnnx opts fnD fnD
      for c in spec.lmHeadChunks do
        let inD := llmLmHeadChunkExpectedInDims spec
        let outD := llmLmHeadChunkExpectedOutDims c.vocabCount
        allTasks := allTasks.push fun () => compileOneLlmChunk c.rawOnnx opts inD outD
      let plans ← match ← runChunkJobsBounded cfg.jobs allTasks with
        | .ok ps => pure ps
        | .error e => do IO.eprintln s!"error: compile-llm-server failed: {e}"; return 1
      let nPre := spec.prefillChunks.size
      let nDec := spec.decodeChunks.size
      let nFn := if hasFn then 1 else 0
      let prePlans := plans.extract 0 nPre
      let decPlans := plans.extract nPre (nPre + nDec)
      let fnPlan := if hasFn then plans[nPre + nDec]? else none
      let lmPlans := plans.extract (nPre + nDec + nFn) plans.size
      match assembleVerifiedLlmServerElf spec prePlans decPlans fnPlan lmPlans with
      | .ok s => pure s
      | .error e => do IO.eprintln s!"error: compile-llm-server failed: {e}"; return 1

  try
    writeVerifiedLlmServer (System.FilePath.mk outElfStr) (System.FilePath.mk outBundleStr) srvElf
  catch e =>
    IO.eprintln s!"error: failed to write verified LLM server outputs: {e}"
    return 1

  let c := srvElf.compiled
  let lay := c.shmSlotLayout
  let jsonPayload :=
    "{" ++
    s!"\"out_elf\":\"{escapeJsonCli outElfStr}\"," ++
    s!"\"out_bundle\":\"{escapeJsonCli outBundleStr}\"," ++
    s!"\"elf_bytes\":{srvElf.elfBytes.size}," ++
    s!"\"bundle_bytes\":{c.bundleBytes.size}," ++
    s!"\"max_slots\":{c.maxSlots}," ++
    s!"\"top_k\":{c.topK}," ++
    s!"\"ctx_len\":{spec.ctxLen}," ++
    s!"\"prefill_len\":{spec.prefillLen}," ++
    s!"\"max_prefill_tokens\":{spec.maxPrefillTokens}," ++
    s!"\"vocab_size\":{spec.vocabSize}," ++
    s!"\"hidden_size\":{spec.hiddenSize}," ++
    s!"\"num_layers\":{spec.numLayers}," ++
    s!"\"num_progs\":{c.numProgs}," ++
    "\"shm_slot_layout\":{" ++
      s!"\"num_slots\":{lay.numSlots}," ++
      s!"\"slot_stride\":{lay.slotStride}," ++
      s!"\"in_offset\":{lay.inOffset}," ++
      s!"\"in_bytes\":{lay.inBytes}," ++
      s!"\"out_offset\":{lay.outOffset}," ++
      s!"\"out_bytes\":{lay.outBytes}," ++
      s!"\"total_size\":{lay.totalSize}" ++
    "}" ++
    "}"

  if cfg.jsonOutput then
    IO.println jsonPayload
  else
    IO.println (s!"compiled h17 LLM VaneServer static ELF64 (" ++
      s!"progs={c.numProgs}, elf={srvElf.elfBytes.size}B, bundle={c.bundleBytes.size}B, " ++
      s!"max_slots={c.maxSlots}, top_k={c.topK}, ctx_len={spec.ctxLen}, prefill_len={spec.prefillLen}, " ++
      s!"shm_total={lay.totalSize}B) to {outElfStr} + {outBundleStr}")
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | "compile-onnx" :: rest => cmdCompileOnnx rest
  | "compile-server-elf" :: rest => cmdCompileServerElf rest
  | "compile-llm-server" :: rest => cmdCompileLlmServer rest
  | "validate" :: rest => cmdValidate rest
  | "sim-hwx" :: rest => cmdSimHwx rest
  | "--help" :: _ | "-h" :: _ | [] =>
    IO.println usage
    return 0
  | cmd :: _ =>
    IO.eprintln s!"error: unknown subcommand '{cmd}'"
    IO.eprintln usage
    return 1
