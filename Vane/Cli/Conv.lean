module

import Vane.Cli.Common
import Vane.Cli.Emit

namespace Vane.Cli

open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Tiling
open Vane.Quant
open Vane.Lut
open Vane.Conv
open Vane.Graph
open Vane.VerifiedHwx

private structure CompiledConv1x1 where
  target : Target
  shape : Conv1x1Shape
  tiling : Tiling
  slices : Array Nat := #[0]
  hasBias : Bool
  relu : Bool
  activation : ConvActivation := .none
  lutBytes : Option ByteArray := none
  direct : Bool
  l2UseBytes : Nat
  kernelBytes : Nat
  verified : VerifiedHwx

private structure CompiledConv3x3 where
  target : Target
  shape : Conv3x3Shape
  tiling : Tiling
  sparse : Bool
  wide3x3 : Bool
  hasBias : Bool
  relu : Bool
  activation : ConvActivation := .none
  lutBytes : Option ByteArray := none
  direct : Bool
  l2UseBytes : Nat
  kernelBytes : Nat
  verified : VerifiedHwx

private def compileConv1x1Verified
    (target : Target) (shape : Conv1x1Shape) (weights : ByteArray)
    (bias? : Option ByteArray) (act : ConvActivation) (quant? : Option QuantWeightSpec)
    (isLinear : Bool := false) : Except String CompiledConv1x1 := do
  let nodeOp : NodeOp :=
    if isLinear then .linear shape.cin shape.cout weights bias? act quant?
    else .conv1x1 shape.cin shape.cout weights bias? act quant?
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{ id := if isLinear then "linear" else "conv1x1", inputs := #["x"], op := nodeOp }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #[if isLinear then "linear" else "conv1x1"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let vh ← sealHwxWithTarget target cm.hwx cm.sections
  let lutBytes? : Option ByteArray ← match act with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t =>
    match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let slices := convTasks.map fun t =>
    match t.tilePlan with | .neConv tp _ _ => tp.shape.cout | _ => shape.cout
  let (firstTiling, firstDirect) := match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) => (tp.tiling, tp.direct)
    | _ => (default, false)
  pure {
    target := target
    shape := shape
    tiling := firstTiling
    slices := if slices.isEmpty then #[shape.cout] else slices
    hasBias := bias?.isSome
    relu := act == ConvActivation.relu
    activation := act
    lutBytes := lutBytes?
    direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes
    kernelBytes := cm.machine.kernelBytes
    verified := vh
  }

private def compileConv3x3Verified
    (target : Target) (shape : Conv3x3Shape) (weights : ByteArray)
    (bias? : Option ByteArray) (act : ConvActivation) (quant? : Option QuantWeightSpec) :
    Except String CompiledConv3x3 := do
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{
      id := "conv3x3", inputs := #["x"],
      op := .conv3x3 shape.mode shape.cin shape.cout shape.stride shape.pad weights bias? act quant?
    }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["conv3x3"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let vh ← sealHwxWithTarget target cm.hwx cm.sections
  let lutBytes? : Option ByteArray ← match act with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t =>
    match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let (firstTiling, firstDirect, firstSparse, firstWide) :=
    match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) =>
      let w3 := match quant? with
        | none => computeWide3x3Conv target tp.shape tp.tiling
        | some q =>
          Vane.Register.neCommonQuantBit27 (computeWide3x3Conv target tp.shape tp.tiling) q.zeroPoints.isSome q.format.wKind == 1
      let sp := quant?.isNone && tp.shape.isSparse
      (tp.tiling, tp.direct, sp, w3)
    | _ => (default, false, false, false)
  pure {
    target := target
    shape := shape
    tiling := firstTiling
    sparse := firstSparse
    wide3x3 := firstWide
    hasBias := bias?.isSome
    relu := act == ConvActivation.relu
    activation := act
    lutBytes := lutBytes?
    direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes
    kernelBytes := cm.machine.kernelBytes
    verified := vh
  }

private def renderConv1x1ManifestJson (compiled : CompiledConv1x1) (opLabel : String := "conv1x1")
    (weightFormat : String := "fp16") : String :=
  let info := compiled.verified.info
  let secs := compiled.verified.sections
  let sh := compiled.shape
  let t := compiled.tiling
  let lutLine := if compiled.lutBytes.isSome then "  \"lut_file\": \"lut.bin\",\n" else ""
  let wfLine := if weightFormat != "fp16" then s!"  \"weight_format\": \"{escapeJsonString weightFormat}\",\n" else ""
  "{\n" ++
  s!"  \"op\": \"{escapeJsonString opLabel}\",\n" ++
  wfLine ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  "  \"shape\": {\n" ++
  s!"    \"h\": {sh.h},\n" ++
  s!"    \"w\": {sh.w},\n" ++
  s!"    \"cin\": {sh.cin},\n" ++
  s!"    \"cout\": {sh.cout}\n" ++
  "  },\n" ++
  s!"  \"slices\": {formatNatListJson compiled.slices},\n" ++
  s!"  \"has_bias\": {if compiled.hasBias then "true" else "false"},\n" ++
  s!"  \"relu\": {if compiled.relu then "true" else "false"},\n" ++
  s!"  \"activation\": \"{escapeJsonString compiled.activation.name}\",\n" ++
  lutLine ++
  "  \"tiling\": {\n" ++
  s!"    \"log_ne\": {t.logNE},\n" ++
  s!"    \"f\": {t.f},\n" ++
  s!"    \"fat\": {t.fat},\n" ++
  s!"    \"ocg\": {t.ocg},\n" ++
  s!"    \"wu\": {t.wu},\n" ++
  s!"    \"sh_pref\": {t.shPref},\n" ++
  s!"    \"sh_max\": {t.shMax},\n" ++
  s!"    \"tile_height\": {t.tileHeight},\n" ++
  s!"    \"src_skew\": {t.srcSkew},\n" ++
  s!"    \"res_skew\": {t.resSkew}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"kernel_bytes\": {compiled.kernelBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderConv3x3ManifestJson (compiled : CompiledConv3x3) (weightFormat : String := "fp16") : String :=
  let info := compiled.verified.info
  let secs := compiled.verified.sections
  let sh := compiled.shape
  let t := compiled.tiling
  let lutLine := if compiled.lutBytes.isSome then "  \"lut_file\": \"lut.bin\",\n" else ""
  let wfLine := if weightFormat != "fp16" then s!"  \"weight_format\": \"{escapeJsonString weightFormat}\",\n" else ""
  "{\n" ++
  "  \"op\": \"conv3x3\",\n" ++
  wfLine ++
  s!"  \"mode\": \"{sh.mode.name}\",\n" ++
  s!"  \"effective_mode\": \"{sh.effMode.name}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  "  \"shape\": {\n" ++
  s!"    \"h\": {sh.h},\n" ++
  s!"    \"w\": {sh.w},\n" ++
  s!"    \"cin\": {sh.cin},\n" ++
  s!"    \"cout\": {sh.cout},\n" ++
  s!"    \"ho\": {sh.outH},\n" ++
  s!"    \"wo\": {sh.outW},\n" ++
  s!"    \"stride\": {sh.stride},\n" ++
  s!"    \"pad\": \"{sh.pad.name}\",\n" ++
  s!"    \"pt\": {sh.padTop},\n" ++
  s!"    \"pl\": {sh.padLeft},\n" ++
  s!"    \"crop_h\": {sh.cropH},\n" ++
  s!"    \"crop_w\": {sh.cropW}\n" ++
  "  },\n" ++
  s!"  \"sparse\": {if compiled.sparse then "true" else "false"},\n" ++
  s!"  \"wide3x3\": {if compiled.wide3x3 then "true" else "false"},\n" ++
  s!"  \"has_bias\": {if compiled.hasBias then "true" else "false"},\n" ++
  s!"  \"relu\": {if compiled.relu then "true" else "false"},\n" ++
  s!"  \"activation\": \"{escapeJsonString compiled.activation.name}\",\n" ++
  lutLine ++
  "  \"tiling\": {\n" ++
  s!"    \"log_ne\": {t.logNE},\n" ++
  s!"    \"f\": {t.f},\n" ++
  s!"    \"fat\": {t.fat},\n" ++
  s!"    \"ocg\": {effOcg sh t},\n" ++
  s!"    \"wu\": {t.wu},\n" ++
  s!"    \"sh_pref\": {t.shPref},\n" ++
  s!"    \"sh_max\": {t.shMax},\n" ++
  s!"    \"tile_height\": {t.tileHeight},\n" ++
  s!"    \"src_skew\": {t.srcSkew},\n" ++
  s!"    \"res_skew\": {t.resSkew}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"kernel_bytes\": {compiled.kernelBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

public def cmdCompileConv1x1 (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cinStr : Option String := none
  let mut coutStr : Option String := none
  let mut weightsPath : Option String := none
  let mut biasPath : Option String := none
  let mut weightFormatStr : String := "fp16"
  let mut scalesPath : Option String := none
  let mut zeroPointsPath : Option String := none
  let mut palettePath : Option String := none
  let mut relu := false
  let mut actStr : Option String := none
  let mut actParams : ActParamFlags := {}
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--cin" :: tl =>
      match requireArgValue "--cin" tl with
      | .ok (v, tl') => cinStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--cout" :: tl =>
      match requireArgValue "--cout" tl with
      | .ok (v, tl') => coutStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weights" :: tl =>
      match requireArgValue "--weights" tl with
      | .ok (v, tl') => weightsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--bias" :: tl =>
      match requireArgValue "--bias" tl with
      | .ok (v, tl') => biasPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weight-format" :: tl =>
      match requireArgValue "--weight-format" tl with
      | .ok (v, tl') => weightFormatStr := v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scales" :: tl =>
      match requireArgValue "--scales" tl with
      | .ok (v, tl') => scalesPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--zero-points" :: tl =>
      match requireArgValue "--zero-points" tl with
      | .ok (v, tl') => zeroPointsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--palette" :: tl =>
      match requireArgValue "--palette" tl with
      | .ok (v, tl') => palettePath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--relu" :: tl =>
      relu := true; rest := tl
    | "--act" :: tl =>
      match requireArgValue "--act" tl with
      | .ok (v, tl') => actStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-alpha" :: tl =>
      match requireArgValue "--act-alpha" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-alpha" v with
        | .ok f => actParams := { actParams with alpha := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-beta" :: tl =>
      match requireArgValue "--act-beta" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-beta" v with
        | .ok f => actParams := { actParams with beta := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-lo" :: tl =>
      match requireArgValue "--act-lo" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-lo" v with
        | .ok f => actParams := { actParams with lo := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-hi" :: tl =>
      match requireArgValue "--act-hi" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-hi" v with
        | .ok f => actParams := { actParams with hi := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-eps" :: tl =>
      match requireArgValue "--act-eps" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-eps" v with
        | .ok f => actParams := { actParams with eps := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-scalar" :: tl =>
      match requireArgValue "--act-scalar" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-scalar" v with
        | .ok f => actParams := { actParams with scalar := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-conv1x1"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cinRaw := cinStr
    | do IO.eprintln "error: --cin <Cin> is required"; return 1
  let some coutRaw := coutStr
    | do IO.eprintln "error: --cout <Cout> is required"; return 1
  let some wPath := weightsPath
    | do IO.eprintln "error: --weights <path> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let act ← match parseConvAct relu actStr actParams with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let shape ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let cin ← parsePosNat "--cin" cinRaw
      let cout ← parsePosNat "--cout" coutRaw
      pure ({ h := h, w := w, cin := cin, cout := cout } : Conv1x1Shape)) with
    | .ok sh => pure sh
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let weightsBytes ← try
    IO.FS.readBinFile wPath
  catch e =>
    IO.eprintln s!"error: failed to read weights '{wPath}': {e}"
    return 1

  let biasBytes? ← match biasPath with
    | none => pure none
    | some bPath =>
      try
        let bs ← IO.FS.readBinFile bPath
        pure (some bs)
      catch e =>
        IO.eprintln s!"error: failed to read bias '{bPath}': {e}"
        return 1

  let quantSpec? ← match ← loadQuantWeightSpecIO weightFormatStr weightsBytes
      (scalesPath.map System.FilePath.mk) (zeroPointsPath.map System.FilePath.mk)
      (palettePath.map System.FilePath.mk) "compile-conv1x1" with
    | .ok q? => pure q?
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let wfName := match quantSpec? with | none => "fp16" | some q => q.format.name
  let compiled ← match compileConv1x1Verified target shape weightsBytes biasBytes? act quantSpec? false with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-conv1x1 failed: {e}"; return 1

  let manifest := renderConv1x1ManifestJson compiled "conv1x1" wfName
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir compiled.verified manifest compiled.lutBytes
  catch e =>
    IO.eprintln s!"error: failed to write compiled outputs to '{dirStr}': {e}"
    return 1

  let t := compiled.tiling
  let splitSuffix :=
    if compiled.slices.size > 1 then s!" slices={formatNatListJson compiled.slices}" else ""
  IO.println (
    s!"compiled {compiled.verified.info.target.name} conv1x1 ({shape.h}x{shape.w}, {shape.cin}->{shape.cout}, " ++
    s!"bias={compiled.hasBias}, act={compiled.activation.name}) to {dirStr}: " ++
    s!"hwx={compiled.verified.hwx.size}B kernel={compiled.kernelBytes}B l2={compiled.l2UseBytes}B " ++
    s!"direct={compiled.direct}{splitSuffix} tiling=(logNE={t.logNE},F={t.f},fat={t.fat},ocg={t.ocg},WU={t.wu},sh={t.shPref}..{t.shMax},TH={t.tileHeight})"
  )
  return 0

public def cmdCompileLinear (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut mStr : Option String := none
  let mut kStr : Option String := none
  let mut nStr : Option String := none
  let mut batchStr : Option String := none
  let mut weightsPath : Option String := none
  let mut biasPath : Option String := none
  let mut weightFormatStr : String := "fp16"
  let mut scalesPath : Option String := none
  let mut zeroPointsPath : Option String := none
  let mut palettePath : Option String := none
  let mut relu := false
  let mut actStr : Option String := none
  let mut actParams : ActParamFlags := {}
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--m" :: tl =>
      match requireArgValue "--m" tl with
      | .ok (v, tl') => mStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--k" :: tl =>
      match requireArgValue "--k" tl with
      | .ok (v, tl') => kStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--n" :: tl =>
      match requireArgValue "--n" tl with
      | .ok (v, tl') => nStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--batch" :: tl =>
      match requireArgValue "--batch" tl with
      | .ok (v, tl') => batchStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weights" :: tl =>
      match requireArgValue "--weights" tl with
      | .ok (v, tl') => weightsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--bias" :: tl =>
      match requireArgValue "--bias" tl with
      | .ok (v, tl') => biasPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weight-format" :: tl =>
      match requireArgValue "--weight-format" tl with
      | .ok (v, tl') => weightFormatStr := v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scales" :: tl =>
      match requireArgValue "--scales" tl with
      | .ok (v, tl') => scalesPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--zero-points" :: tl =>
      match requireArgValue "--zero-points" tl with
      | .ok (v, tl') => zeroPointsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--palette" :: tl =>
      match requireArgValue "--palette" tl with
      | .ok (v, tl') => palettePath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--relu" :: tl =>
      relu := true; rest := tl
    | "--act" :: tl =>
      match requireArgValue "--act" tl with
      | .ok (v, tl') => actStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-alpha" :: tl =>
      match requireArgValue "--act-alpha" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-alpha" v with
        | .ok f => actParams := { actParams with alpha := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-beta" :: tl =>
      match requireArgValue "--act-beta" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-beta" v with
        | .ok f => actParams := { actParams with beta := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-lo" :: tl =>
      match requireArgValue "--act-lo" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-lo" v with
        | .ok f => actParams := { actParams with lo := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-hi" :: tl =>
      match requireArgValue "--act-hi" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-hi" v with
        | .ok f => actParams := { actParams with hi := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-eps" :: tl =>
      match requireArgValue "--act-eps" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-eps" v with
        | .ok f => actParams := { actParams with eps := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-scalar" :: tl =>
      match requireArgValue "--act-scalar" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-scalar" v with
        | .ok f => actParams := { actParams with scalar := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-linear"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some mRaw := mStr
    | do IO.eprintln "error: --m <M> is required"; return 1
  let some kRaw := kStr
    | do IO.eprintln "error: --k <K> is required"; return 1
  let some nRaw := nStr
    | do IO.eprintln "error: --n <N> is required"; return 1
  let some wPath := weightsPath
    | do IO.eprintln "error: --weights <path> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let act ← match parseConvAct relu actStr actParams with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let (m, k, n, batch) ← match (do
      let m ← parsePosNat "--m" mRaw
      let k ← parsePosNat "--k" kRaw
      let n ← parsePosNat "--n" nRaw
      let b ← match batchStr with | some s => parsePosNat "--batch" s | none => pure 1
      pure (m, k, n, b)) with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let weightsBytes ← try
    IO.FS.readBinFile wPath
  catch e =>
    IO.eprintln s!"error: failed to read weights '{wPath}': {e}"
    return 1

  let biasBytes? ← match biasPath with
    | none => pure none
    | some bPath =>
      try some <$> IO.FS.readBinFile bPath
      catch e =>
        IO.eprintln s!"error: failed to read bias '{bPath}': {e}"
        return 1

  let quantSpec? ← match ← loadQuantWeightSpecIO weightFormatStr weightsBytes
      (scalesPath.map System.FilePath.mk) (zeroPointsPath.map System.FilePath.mk)
      (palettePath.map System.FilePath.mk) "compile-linear" with
    | .ok q? => pure q?
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let wfName := match quantSpec? with | none => "fp16" | some q => q.format.name
  let linShape : Conv1x1Shape := { h := batch, w := m, cin := k, cout := n }
  let compiled ← match compileConv1x1Verified target linShape weightsBytes biasBytes? act quantSpec? true with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-linear failed: {e}"; return 1

  let manifest := renderConv1x1ManifestJson compiled "linear" wfName
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir compiled.verified manifest compiled.lutBytes
  catch e =>
    IO.eprintln s!"error: failed to write compiled outputs to '{dirStr}': {e}"
    return 1

  IO.println (
    s!"compiled {compiled.verified.info.target.name} linear (batch={batch}, M={m}, K={k}, N={n}, " ++
    s!"slices={formatNatListJson compiled.slices}, bias={compiled.hasBias}, act={compiled.activation.name}) to {dirStr}: " ++
    s!"hwx={compiled.verified.hwx.size}B kernel={compiled.kernelBytes}B l2={compiled.l2UseBytes}B"
  )
  return 0

public def cmdCompileConv3x3 (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut modeStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cinStr : Option String := none
  let mut coutStr : Option String := none
  let mut strideStr : Option String := none
  let mut padStr : Option String := none
  let mut weightsPath : Option String := none
  let mut biasPath : Option String := none
  let mut weightFormatStr : String := "fp16"
  let mut scalesPath : Option String := none
  let mut zeroPointsPath : Option String := none
  let mut palettePath : Option String := none
  let mut relu := false
  let mut actStr : Option String := none
  let mut actParams : ActParamFlags := {}
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--mode" :: tl =>
      match requireArgValue "--mode" tl with
      | .ok (v, tl') => modeStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--cin" :: tl =>
      match requireArgValue "--cin" tl with
      | .ok (v, tl') => cinStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--cout" :: tl =>
      match requireArgValue "--cout" tl with
      | .ok (v, tl') => coutStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--stride" :: tl =>
      match requireArgValue "--stride" tl with
      | .ok (v, tl') => strideStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pad" :: tl =>
      match requireArgValue "--pad" tl with
      | .ok (v, tl') => padStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weights" :: tl =>
      match requireArgValue "--weights" tl with
      | .ok (v, tl') => weightsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--bias" :: tl =>
      match requireArgValue "--bias" tl with
      | .ok (v, tl') => biasPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--weight-format" :: tl =>
      match requireArgValue "--weight-format" tl with
      | .ok (v, tl') => weightFormatStr := v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scales" :: tl =>
      match requireArgValue "--scales" tl with
      | .ok (v, tl') => scalesPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--zero-points" :: tl =>
      match requireArgValue "--zero-points" tl with
      | .ok (v, tl') => zeroPointsPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--palette" :: tl =>
      match requireArgValue "--palette" tl with
      | .ok (v, tl') => palettePath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--relu" :: tl =>
      relu := true; rest := tl
    | "--act" :: tl =>
      match requireArgValue "--act" tl with
      | .ok (v, tl') => actStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-alpha" :: tl =>
      match requireArgValue "--act-alpha" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-alpha" v with
        | .ok f => actParams := { actParams with alpha := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-beta" :: tl =>
      match requireArgValue "--act-beta" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-beta" v with
        | .ok f => actParams := { actParams with beta := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-lo" :: tl =>
      match requireArgValue "--act-lo" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-lo" v with
        | .ok f => actParams := { actParams with lo := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-hi" :: tl =>
      match requireArgValue "--act-hi" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-hi" v with
        | .ok f => actParams := { actParams with hi := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-eps" :: tl =>
      match requireArgValue "--act-eps" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-eps" v with
        | .ok f => actParams := { actParams with eps := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act-scalar" :: tl =>
      match requireArgValue "--act-scalar" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--act-scalar" v with
        | .ok f => actParams := { actParams with scalar := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-conv3x3"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some mStr := modeStr
    | do IO.eprintln "error: --mode <dense|depthwise> is required"; return 1
  let some mode := Conv3x3Mode.parse? mStr
    | do IO.eprintln s!"error: unknown mode '{mStr}' (expected dense or depthwise)"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cinRaw := cinStr
    | do IO.eprintln "error: --cin <Cin> is required"; return 1
  let some coutRaw := coutStr
    | do IO.eprintln "error: --cout <Cout> is required"; return 1
  let some sRaw := strideStr
    | do IO.eprintln "error: --stride <1|2> is required"; return 1
  let some pStr := padStr
    | do IO.eprintln "error: --pad <same|valid> is required"; return 1
  let some padMode := PadMode.parse? pStr
    | do IO.eprintln s!"error: unknown pad '{pStr}' (expected same or valid)"; return 1
  let some wPath := weightsPath
    | do IO.eprintln "error: --weights <path> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let act ← match parseConvAct relu actStr actParams with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let shape ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let cin ← parsePosNat "--cin" cinRaw
      let cout ← parsePosNat "--cout" coutRaw
      let stride ← parsePosNat "--stride" sRaw
      pure ({
        mode := mode
        h := h
        w := w
        cin := cin
        cout := cout
        stride := stride
        pad := padMode
      } : Conv3x3Shape)) with
    | .ok sh => pure sh
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let weightsBytes ← try
    IO.FS.readBinFile wPath
  catch e =>
    IO.eprintln s!"error: failed to read weights '{wPath}': {e}"
    return 1

  let biasBytes? ← match biasPath with
    | none => pure none
    | some bPath =>
      try
        let bs ← IO.FS.readBinFile bPath
        pure (some bs)
      catch e =>
        IO.eprintln s!"error: failed to read bias '{bPath}': {e}"
        return 1

  let quantSpec? ← match ← loadQuantWeightSpecIO weightFormatStr weightsBytes
      (scalesPath.map System.FilePath.mk) (zeroPointsPath.map System.FilePath.mk)
      (palettePath.map System.FilePath.mk) "compile-conv3x3" with
    | .ok q? => pure q?
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let wfName := match quantSpec? with | none => "fp16" | some q => q.format.name
  let compiled ← match compileConv3x3Verified target shape weightsBytes biasBytes? act quantSpec? with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-conv3x3 failed: {e}"; return 1

  let manifest := renderConv3x3ManifestJson compiled wfName
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir compiled.verified manifest compiled.lutBytes
  catch e =>
    IO.eprintln s!"error: failed to write compiled outputs to '{dirStr}': {e}"
    return 1

  let t := compiled.tiling
  IO.println (
    s!"compiled {compiled.verified.info.target.name} conv3x3 {shape.mode.name} ({shape.h}x{shape.w}->{shape.outH}x{shape.outW}, " ++
    s!"{shape.cin}->{shape.cout}, s={shape.stride}, pad={shape.pad.name}, sparse={compiled.sparse}, " ++
    s!"wide3x3={compiled.wide3x3}, bias={compiled.hasBias}, act={compiled.activation.name}) to {dirStr}: " ++
    s!"hwx={compiled.verified.hwx.size}B kernel={compiled.kernelBytes}B l2={compiled.l2UseBytes}B " ++
    s!"direct={compiled.direct} tiling=(logNE={t.logNE},F={t.f},fat={t.fat},ocg={effOcg shape t},WU={t.wu},sh={t.shPref}..{t.shMax},TH={t.tileHeight})"
  )
  return 0

end Vane.Cli
