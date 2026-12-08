module

public import Vane.Graph

namespace Vane.Cli

open Vane.Binary
open Vane.Float16
open Vane.Hwx
open Vane.Sections
open Vane.Quant
open Vane.Lut
open Vane.Conv
open Vane.View
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Graph

public def usage : String :=
  "Usage:\n" ++
  "  vane validate --hwx <path> [--sections <dir>] [--check-tasks]\n" ++
  "  vane sections --hwx <path> --out-dir <dir>\n" ++
  "  vane emit-demo --target <h16|h17> --out-dir <dir> [--with-kernel] [--with-scratch]\n" ++
  "  vane compile-conv1x1 --target <h16|h17> --h <H> --w <W> --cin <Cin> --cout <Cout>\n" ++
  "                       --weights <path> [--bias <path>] [--relu | --act <name> [act params]]\n" ++
  "                       [--weight-format <fp16|int8|uint8|int4|uint4|pal1|pal2|pal4|pal6|pal8>]\n" ++
  "                       [--scales <path>] [--zero-points <path>] [--palette <path>] --out-dir <dir>\n" ++
  "  vane compile-linear --target <h16|h17> --m <M> --k <K> --n <N> [--batch <B>]\n" ++
  "                      --weights <path> [--bias <path>] [--relu | --act <name> [act params]]\n" ++
  "                      [--weight-format <fp16|int8|uint8|int4|uint4|pal1|pal2|pal4|pal6|pal8>]\n" ++
  "                      [--scales <path>] [--zero-points <path>] [--palette <path>] --out-dir <dir>\n" ++
  "  vane compile-conv3x3 --target <h16|h17> --mode <dense|depthwise>\n" ++
  "                       --h <H> --w <W> --cin <Cin> --cout <Cout>\n" ++
  "                       --stride <1|2> --pad <same|valid>\n" ++
  "                       --weights <path> [--bias <path>] [--relu | --act <name> [act params]]\n" ++
  "                       [--weight-format <fp16|int8|uint8|int4|uint4|pal1|pal2|pal4|pal6|pal8>]\n" ++
  "                       [--scales <path>] [--zero-points <path>] [--palette <path>] --out-dir <dir>\n" ++
  "  vane compile-pe --target <h16|h17> --op <abs|square|linear|chain|sadd|ssub|srsub|smul|sdiv|add|sub|rsub|mul|max|min>\n" ++
  "                  --h <H> --w <W> --c <C> [--z-h <ZH> --z-w <ZW> --z-c <ZC>]\n" ++
  "                  [--alpha F] [--beta F] [--in-scale F] [--bias F] [--scale F] [--scalar F]\n" ++
  "                  --out-dir <dir>\n" ++
  "  vane compile-lut --target <h16|h17> --act <relu|copy|relu6|clip|leaky_relu|abs|sign|threshold|thresholded_relu|hard_sigmoid|clamp_max|clamp_min|elu|tanh|scaled_tanh|erf|sigmoid|gelu|silu|exp2|exp|sqrt|rsqrt|inverse|log2>\n" ++
  "                   --h <H> --w <W> --c <C>\n" ++
  "                   [--alpha F] [--beta F] [--lo F] [--hi F] [--eps F] [--scalar F]\n" ++
  "                   --out-dir <dir>\n" ++
  "  vane compile-pool --target <h16|h17> --op <max|avg> --h <H> --w <W> --c <C>\n" ++
  "                    --kh <KH> --kw <KW> [--sh <SH>] [--sw <SW>] [--pad <valid|same|custom>]\n" ++
  "                    [--pt N --pb N --pl N --pr N] [--exclude-pad <true|false>] --out-dir <dir>\n" ++
  "  vane compile-reduce --target <h16|h17> --op <sum|mean|max|min|l1|sum_square|l2|inv_sum|rsqrt_sum_square|rsqrt_mean_square>\n" ++
  "                      --h <H> --w <W> --c <C> --axes <w|h|c|hw|cw|ch|chw> [--eps F] --out-dir <dir>\n" ++
  "  vane compile-view --target <h16|h17> --op <transpose|slice|concat|split|reshape> [op flags] --out-dir <dir>\n" ++
  "  vane compile-matmul --target <h16|h17> [--b <B>] --m <M> --k <K> --n <N> [--transpose-a] [--transpose-b] [--scale <F>] --out-dir <dir>\n" ++
  "  vane compile-graph --spec <graph.json> [--strip-height <off|auto|N>] [--partition <off|auto|N>] [--spatial-tile <off|GyxGx>] [--strict-verified] [--allow-w-strip] [--dump-ir[=ane|machine|all]] --out-dir <dir>\n" ++
  "  vane compile-onnx --target <h16|h17> --model <path> [--safetensors <path>] [--input-shape NAME=C,H,W]...\n" ++
  "                    [--placement auto|l2|dram] [--strip-height <off|auto|N>] [--partition <off|auto|N>] [--spatial-tile <off|GyxGx>] [--no-fuse]\n" ++
  "                    [--allow-view-ops=true|false] [--quantize <int8|int4|pal4|pal2>] [--strict-verified] [--allow-w-strip]\n" ++
  "                    [--dump-ir[=high|core|ane|machine|all]] --out-dir <dir>\n" ++
  "  (All compilation commands unconditionally run the formally verified translation-validation pipeline;\n" ++
  "   --strict-verified is accepted as a backwards-compatible no-op.)\n" ++
  "  vane inspect-safetensors --file <path> [--export-dir <dir>] [--strict] [--json]\n" ++
  "  vane sim-hwx --hwx <program.hwx> --input <input.bin> [--input <input2.bin>] --out <out.bin>\n"

public def requireArgValue (flag : String) (rest : List String) : Except String (String × List String) :=
  match rest with
  | v :: tl => pure (v, tl)
  | [] => throw s!"missing value for {flag}"

public def parsePosNat (flag s : String) : Except String Nat :=
  match s.toNat? with
  | some n =>
    if n == 0 then throw s!"{flag} must be >= 1, got 0" else pure n
  | none => throw s!"invalid positive integer '{s}' for {flag}"

public def parseNonNegNat (flag s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"invalid non-negative integer '{s}' for {flag}"

public def parseBoolArg (flag s : String) : Except String Bool :=
  match s.toLower with
  | "true" | "1" => pure true
  | "false" | "0" => pure false
  | _ => throw s!"invalid boolean '{s}' for {flag} (expected true or false)"

public def parseFloatArg (flag s : String) : Except String Float :=
  match parseFloat? s with
  | some f =>
    if f.isNaN || f.isInf then
      throw s!"{flag} must be a finite floating-point number, got '{s}'"
    else
      pure f
  | none => throw s!"invalid floating-point value '{s}' for {flag}"

public def parseF16Arg (flag s : String) : Except String UInt16 := do
  let f ← parseFloatArg flag s
  pure (floatToF16CanonicalZero f)

public def parseNatCsv (flag raw : String) (allowZero : Bool := true) : Except String (Array Nat) := do
  let parts := raw.splitOn ","
  if parts.isEmpty || (parts.length == 1 && parts[0]!.trimAscii.isEmpty) then
    throw s!"{flag}: expected comma-separated integers, got '{raw}'"
  let mut out : Array Nat := Array.mkEmpty parts.length
  for p in parts do
    let s := p.trimAscii.toString
    match s.toNat? with
    | none => throw s!"{flag}: invalid integer '{s}' in '{raw}'"
    | some v =>
      if !allowZero && v == 0 then
        throw s!"{flag}: value must be >= 1 in '{raw}'"
      out := out.push v
  pure out

public def parseViewShapeToken (tok : String) : Except String Shape4D := do
  let parts := (tok.trimAscii.toString).splitOn "x"
  if parts.length == 3 then
    let h ← parsePosNat "--shapes (H)" parts[0]!
    let w ← parsePosNat "--shapes (W)" parts[1]!
    let c ← parsePosNat "--shapes (C)" parts[2]!
    pure { n := 1, c := c, h := h, w := w }
  else if parts.length == 4 then
    let n ← parsePosNat "--shapes (N)" parts[0]!
    let c ← parsePosNat "--shapes (C)" parts[1]!
    let h ← parsePosNat "--shapes (H)" parts[2]!
    let w ← parsePosNat "--shapes (W)" parts[3]!
    pure { n := n, c := c, h := h, w := w }
  else
    throw s!"invalid shape '{tok}' (expected HxWxC or NxCxHxW)"

public structure ActParamFlags where
  alpha : Option Float := none
  beta : Option Float := none
  lo : Option Float := none
  hi : Option Float := none
  eps : Option Float := none
  scalar : Option Float := none

private def parseLutSpec (actName : String) (p : ActParamFlags) : Except String LutSpec :=
  match actName.toLower with
  | "relu6" => pure .relu6
  | "clip" =>
    match p.lo, p.hi with
    | some lo, some hi => pure (.clip lo hi)
    | _, _ => throw "clip activation requires both --lo/--act-lo and --hi/--act-hi"
  | "leaky_relu" => pure (.leakyRelu (p.alpha.getD 0.01))
  | "abs" => pure .abs
  | "sign" => pure .sign
  | "threshold" =>
    let a := p.scalar.orElse (fun () => p.alpha) |>.orElse (fun () => p.lo) |>.getD 0.0
    pure (.threshold a)
  | "thresholded_relu" =>
    let a := p.alpha.orElse (fun () => p.scalar) |>.orElse (fun () => p.lo) |>.getD 1.0
    pure (.thresholdedRelu a)
  | "hard_sigmoid" => pure (.hardSigmoid (p.alpha.getD 0.2) (p.beta.getD 0.5))
  | "clamp_max" =>
    let v := p.scalar.orElse (fun () => p.lo) |>.orElse (fun () => p.alpha) |>.getD 0.0
    pure (.clampMax v)
  | "clamp_min" =>
    let v := p.scalar.orElse (fun () => p.hi) |>.orElse (fun () => p.alpha) |>.getD 0.0
    pure (.clampMin v)
  | "elu" => pure (.elu (p.alpha.getD 1.0))
  | "tanh" => pure .tanh
  | "scaled_tanh" => pure (.scaledTanh (p.alpha.getD 1.0) (p.beta.getD 1.0))
  | "erf" => pure .erf
  | "sigmoid" => pure .sigmoid
  | "gelu" => pure .gelu
  | "silu" => pure .silu
  | "exp2" => pure .exp2
  | "exp" => pure .exp
  | "sqrt" => pure .sqrt
  | "rsqrt" => pure (.rsqrt (p.eps.getD 0.0))
  | "inverse" => pure .inverse
  | "log2" => pure .log2
  | other => throw s!"unknown LUT activation '{other}'"

public def parseNeActSpec (actName : String) (p : ActParamFlags) : Except String NeActSpec :=
  match actName.toLower with
  | "relu" => pure .relu
  | "copy" => pure .copy
  | other => NeActSpec.lut <$> parseLutSpec other p

public def parseConvAct (reluFlag : Bool) (actName? : Option String) (p : ActParamFlags) : Except String ConvActivation :=
  match actName? with
  | none => pure (if reluFlag then .relu else .none)
  | some raw =>
    let low := raw.toLower
    if low == "none" then
      if reluFlag then throw "cannot combine --relu with --act none"
      else pure .none
    else if low == "relu" then
      pure .relu
    else if reluFlag then
      throw s!"cannot combine --relu with --act {raw}"
    else
      ConvActivation.lut <$> parseLutSpec low p

private def readF32ArrayLE (bs : ByteArray) (label : String) : Except String (Array Float) := do
  if bs.size % 4 != 0 then
    throw s!"{label}: byte size {bs.size} is not a multiple of 4 (raw LE float32)"
  let n := bs.size / 4
  let mut out : Array Float := Array.mkEmpty n
  for i in [:n] do
    let u ← readU32LE bs (4 * i)
    out := out.push (f32BitsToFloat u)
  pure out

private def readU16ArrayLE (bs : ByteArray) (label : String) : Except String (Array UInt16) := do
  if bs.size % 2 != 0 then
    throw s!"{label}: byte size {bs.size} is not a multiple of 2 (raw LE uint16)"
  let n := bs.size / 2
  let mut out : Array UInt16 := Array.mkEmpty n
  for i in [:n] do
    let u ← readU16LE bs (2 * i)
    out := out.push u
  pure out

public def loadQuantWeightSpecIO
    (fmtStr : String)
    (codesBytes : ByteArray)
    (scalesPath? zpPath? palPath? : Option System.FilePath)
    (ctx : String) : IO (Except String (Option QuantWeightSpec)) := do
  let low := fmtStr.toLower
  if low == "fp16" then
    if scalesPath?.isSome || zpPath?.isSome || palPath?.isSome then
      return .error s!"{ctx}: --scales, --zero-points, and --palette cannot be used with fp16 weights"
    return .ok none
  let some fmt := QuantFormat.parse? low
    | return .error s!"{ctx}: unknown weight format '{fmtStr}' (expected fp16, int8, uint8, int4, uint4, pal1, pal2, pal4, pal6, or pal8)"
  if fmt.isInteger then
    if palPath?.isSome then
      return .error s!"{ctx}: integer weight format '{fmt.name}' cannot specify a palette"
    let some sPath := scalesPath?
      | return .error s!"{ctx}: integer weight format '{fmt.name}' requires scales"
    let scalesBytes ← try IO.FS.readBinFile sPath catch e =>
      return .error s!"{ctx}: failed to read scales '{sPath}': {e}"
    let scales ← match readF32ArrayLE scalesBytes s!"{ctx} scales" with
      | .ok arr => pure arr
      | .error e => return .error e
    let zp? ← match zpPath? with
      | none => pure none
      | some zPath =>
        let zBytes ← try IO.FS.readBinFile zPath catch e =>
          return .error s!"{ctx}: failed to read zero-points '{zPath}': {e}"
        pure (some zBytes.data)
    let rawSpec : QuantWeightSpec := {
      format := fmt
      codes := codesBytes
      scales := scales
      zeroPoints := zp?
      palette := #[]
    }
    match rawSpec.materializeExactScales with
    | .ok matSpec => return .ok (some matSpec)
    | .error e => return .error s!"{ctx}: {e}"
  else
    if scalesPath?.isSome || zpPath?.isSome then
      return .error s!"{ctx}: palette weight format '{fmt.name}' cannot specify scales or zero-points"
    let some pPath := palPath?
      | return .error s!"{ctx}: palette weight format '{fmt.name}' requires a palette file"
    let palBytes ← try IO.FS.readBinFile pPath catch e =>
      return .error s!"{ctx}: failed to read palette '{pPath}': {e}"
    let pal ← match readU16ArrayLE palBytes s!"{ctx} palette" with
      | .ok arr => pure arr
      | .error e => return .error e
    return .ok (some {
      format := fmt
      codes := codesBytes
      scales := #[]
      zeroPoints := none
      palette := pal
    })

public def compileVerifiedGraphSpec (spec : GraphSpec) :
    Except String (AneProgram × CompiledMachineProgram) := do
  let aneProg ← graphSpecToAne spec
  compileAneProgram aneProg spec.stripMode spec.allowWStrip

public def formatBarSlots (slots : Array UInt8) : String :=
  let parts := slots.toList.map fun s => toString s.toNat
  "[" ++ String.intercalate ", " parts ++ "]"

private def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

public def escapeJsonString (s : String) : String :=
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

public def renderSurfacesJsonWithBatch (surfaces : Array ValidatedSurface) (batchN : Nat) : String :=
  let surfaceItems := surfaces.toList.map fun s =>
    let (nOut, cOut, bsOut) :=
      if batchN > 1 && s.n.toNat == 1 && s.channels.toNat % batchN == 0 then
        let cLog := s.channels.toNat / batchN
        (batchN, cLog, cLog * s.planeStride.toNat)
      else
        (s.n.toNat, s.channels.toNat, s.batchStride.toNat)
    "    {\n" ++
    s!"      \"short_name\": \"{escapeJsonString s.shortName}\",\n" ++
    s!"      \"symbol_name\": \"{escapeJsonString s.symbolName}\",\n" ++
    s!"      \"direction\": \"{s.direction.name}\",\n" ++
    s!"      \"shape\": [{nOut}, {cOut}, {s.height}, {s.width}],\n" ++
    s!"      \"strides\": [{bsOut}, {s.planeStride}, {s.rowStride}],\n" ++
    s!"      \"span\": {s.span},\n" ++
    s!"      \"section_size\": {s.sect.size},\n" ++
    s!"      \"alloc_size\": {s.vmSize}\n" ++
    "    }"
  String.intercalate ",\n" surfaceItems

public def renderSurfacesJson (surfaces : Array ValidatedSurface) : String :=
  renderSurfacesJsonWithBatch surfaces 1

public def renderManifestJson (info : HwxInfo) (secs : LoadSections) : String :=
  "{\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

public def formatNatListJson (xs : Array Nat) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"

end Vane.Cli
