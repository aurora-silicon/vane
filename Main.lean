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
  "  vane sim-hwx --hwx <program.hwx> --input <input.bin> [--input <input2.bin>] --out <out.bin>\n" ++
  "  vane compare-surface --manifest <path> --actual <path> --expected <path>\n" ++
  "                       [--atol F] [--rtol F] [--max-ulp N] [--json]\n"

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

-- Shared total JSON parser (`MiniJson`, `parseMiniJson`, `jsonReq*`, `jsonOpt*`)
-- is imported from `Vane.Cli.Inspect` (`open Vane.Cli`).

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
  | "compare-surface" :: rest => cmdCompareSurface rest
  | "--help" :: _ | "-h" :: _ | [] =>
    IO.println usage
    return 0
  | cmd :: _ =>
    IO.eprintln s!"error: unknown subcommand '{cmd}'"
    IO.eprintln usage
    return 1
