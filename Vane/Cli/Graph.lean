module

import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Vane.Backend.Partition
import Vane.Backend.SpatialTile
import Vane.Cli.Common
import Vane.Cli.Emit
import Vane.Frontend.Lower
import Vane.IR.Passes.Quantize

namespace Vane.Cli

open Lean (Json)
open Vane.Float16
open Vane.TaskStream
open Vane.Tiling
open Vane.Quant
open Vane.Pe
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.Graph
open Vane.VerifiedHwx
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

private def jsonObjField? (j : Json) (key : String) : Option Json :=
  match j.getObjVal? key with
  | .ok v => if v.isNull then none else some v
  | .error _ => none

private def jsonReqStr (j : Json) (key ctx : String) : Except String String :=
  match j.getObjValAs? String key with
  | .ok s => pure s
  | .error e => throw s!"{ctx}: missing or invalid string field '{key}' ({e})"

private def jsonOptStr (j : Json) (key ctx : String) : Except String (Option String) :=
  match jsonObjField? j key with
  | none => pure none
  | some v =>
    match v.getStr? with
    | .ok s => pure (some s)
    | .error e => throw s!"{ctx}: invalid string field '{key}' ({e})"

private def jsonReqPosNat (j : Json) (key ctx : String) : Except String Nat :=
  match j.getObjValAs? Nat key with
  | .ok n => if n == 0 then throw s!"{ctx}: field '{key}' must be >= 1" else pure n
  | .error e => throw s!"{ctx}: missing or invalid positive integer '{key}' ({e})"

private def jsonOptPosNat (j : Json) (key ctx : String) : Except String (Option Nat) :=
  match jsonObjField? j key with
  | none => pure none
  | some v =>
    match v.getNat? with
    | .ok n => if n == 0 then throw s!"{ctx}: field '{key}' must be >= 1" else pure (some n)
    | .error e => throw s!"{ctx}: invalid positive integer '{key}' ({e})"

private def jsonOptNat (j : Json) (key ctx : String) : Except String (Option Nat) :=
  match jsonObjField? j key with
  | none => pure none
  | some v =>
    match v.getNat? with
    | .ok n => pure (some n)
    | .error e => throw s!"{ctx}: invalid non-negative integer '{key}' ({e})"

private def jsonOptBoolDefault (j : Json) (key ctx : String) (defaultVal : Bool) : Except String Bool :=
  match jsonObjField? j key with
  | none => pure defaultVal
  | some v =>
    match v.getBool? with
    | .ok b => pure b
    | .error e => throw s!"{ctx}: invalid boolean field '{key}' ({e})"

private def jsonOptFloat (j : Json) (key ctx : String) : Except String (Option Float) :=
  match jsonObjField? j key with
  | none => pure none
  | some v =>
    match v.getNum? with
    | .ok num =>
      let f := num.toFloat
      if f.isNaN || f.isInf then
        throw s!"{ctx}: field '{key}' must be a finite number"
      else
        pure (some f)
    | .error e => throw s!"{ctx}: invalid numeric field '{key}' ({e})"

private def jsonOptBool (j : Json) (key ctx : String) : Except String Bool :=
  match jsonObjField? j key with
  | none => pure false
  | some v =>
    match v.getBool? with
    | .ok b => pure b
    | .error e => throw s!"{ctx}: invalid boolean field '{key}' ({e})"

private def jsonReqStrArray (j : Json) (key ctx : String) : Except String (Array String) :=
  match j.getObjValAs? (Array Json) key with
  | .error e => throw s!"{ctx}: missing or invalid array '{key}' ({e})"
  | .ok arr => do
    let mut out : Array String := Array.mkEmpty arr.size
    for elem in arr do
      match elem.getStr? with
      | .ok s => out := out.push s
      | .error e => throw s!"{ctx}: element in '{key}' must be a string ({e})"
    pure out

private def jsonReqNatArray (j : Json) (key ctx : String) : Except String (Array Nat) :=
  match j.getObjValAs? (Array Json) key with
  | .error e => throw s!"{ctx}: missing or invalid integer array '{key}' ({e})"
  | .ok arr => do
    let mut out : Array Nat := Array.mkEmpty arr.size
    for elem in arr do
      match elem.getNat? with
      | .ok v => out := out.push v
      | .error e => throw s!"{ctx}: element in '{key}' must be a non-negative integer ({e})"
    pure out

private def jsonOptNatArray (j : Json) (key ctx : String) : Except String (Option (Array Nat)) :=
  match jsonObjField? j key with
  | none => pure none
  | some _ => some <$> jsonReqNatArray j key ctx

private def parseJsonActField (j : Json) (ctx : String) : Except String (Option (String × ActParamFlags)) := do
  match jsonObjField? j "act" with
  | none => pure none
  | some v =>
    match v.getStr? with
    | .ok s => pure (some (s, {}))
    | .error _ =>
      let nm ← jsonReqStr v "name" s!"{ctx}.act"
      let params : ActParamFlags := {
        alpha := ← jsonOptFloat v "alpha" s!"{ctx}.act"
        beta := ← jsonOptFloat v "beta" s!"{ctx}.act"
        lo := ← jsonOptFloat v "lo" s!"{ctx}.act"
        hi := ← jsonOptFloat v "hi" s!"{ctx}.act"
        eps := ← jsonOptFloat v "eps" s!"{ctx}.act"
        scalar := ← jsonOptFloat v "scalar" s!"{ctx}.act"
      }
      pure (some (nm, params))

private def resolveSpecRelPath (specDir : System.FilePath) (raw : String) : System.FilePath :=
  let p := System.FilePath.mk raw
  if p.isAbsolute then p else specDir / p

private structure JsonQuantPaths where
  format : String
  scales? : Option String := none
  zeroPoints? : Option String := none
  palette? : Option String := none

private def parseJsonQuantField (j : Json) (ctx : String) : Except String (Option JsonQuantPaths) := do
  match jsonObjField? j "quant" with
  | none => pure none
  | some qj =>
    let fmt ← jsonReqStr qj "format" s!"{ctx}.quant"
    let sc? ← jsonOptStr qj "scales" s!"{ctx}.quant"
    let zp? ← jsonOptStr qj "zero_points" s!"{ctx}.quant"
    let pal? ← jsonOptStr qj "palette" s!"{ctx}.quant"
    pure (some { format := fmt, scales? := sc?, zeroPoints? := zp?, palette? := pal? })

private def renderGraphManifestJson (compiled : CompiledGraph) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let nodeItems := compiled.nodes.toList.map fun nd =>
    let engStr := match nd.engine with | .ne => "ne" | .pe => "pe"
    "    {\n" ++
    s!"      \"id\": \"{escapeJsonString nd.id}\",\n" ++
    s!"      \"task_id\": {nd.taskId},\n" ++
    s!"      \"engine\": \"{engStr}\",\n" ++
    s!"      \"op\": \"{escapeJsonString nd.opKind}\",\n" ++
    s!"      \"shape\": [1, {nd.outDims.c}, {nd.outDims.h}, {nd.outDims.w}],\n" ++
    s!"      \"out_placement\": \"{nd.outLocation.placementName}\",\n" ++
    s!"      \"direct\": {if nd.direct then "true" else "false"},\n" ++
    s!"      \"l2_use_bytes\": {nd.l2UseBytes}\n" ++
    "    }"
  let outSlotItems : List String := match compiled.machineProgram with
    | some mp =>
      mp.outputs.toList.map fun o =>
        "    {\n" ++
        s!"      \"name\": \"{escapeJsonString o.name}\",\n" ++
        s!"      \"n\": {o.shape.n},\n" ++
        s!"      \"channels\": {o.shape.c},\n" ++
        s!"      \"height\": {o.shape.h},\n" ++
        s!"      \"width\": {o.shape.w},\n" ++
        s!"      \"row_stride\": {o.rowStride},\n" ++
        s!"      \"plane_stride\": {o.planeStride},\n" ++
        s!"      \"batch_stride\": {o.batchStride},\n" ++
        s!"      \"offset\": {o.byteOffset},\n" ++
        s!"      \"bytes\": {o.byteSize}\n" ++
        "    }"
    | none => []
  let outputsField :=
    if outSlotItems.isEmpty then ""
    else
      "  \"outputs\": [\n" ++
      String.intercalate ",\n" outSlotItems ++ "\n" ++
      "  ],\n"
  "{\n" ++
  "  \"op\": \"graph\",\n" ++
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
  s!"  \"kernel_bytes\": {compiled.kernelBytes},\n" ++
  s!"  \"scratch_bytes\": {compiled.scratchBytes},\n" ++
  s!"  \"l2_peak_bytes\": {compiled.l2PeakBytes},\n" ++
  s!"  \"strip_count\": {compiled.stripCount},\n" ++
  s!"  \"strip_height\": {compiled.stripHeight},\n" ++
  s!"  \"strip_axis\": {compiled.stripAxis},\n" ++
  s!"  \"requires_non_nan_inputs\": {if compiled.requiresNonNaNInputs then "true" else "false"},\n" ++
  outputsField ++
  "  \"nodes\": [\n" ++
  String.intercalate ",\n" nodeItems ++ "\n" ++
  "  ],\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def writeCompiledStageDir (dir : System.FilePath) (compiled : CompiledGraph) (vh : VerifiedHwx) : IO Unit := do
  let manifest := renderGraphManifestJson compiled vh
  writeVerifiedHwxBundle dir vh manifest

private def sealPartitionedStages (expectedTarget : Target) (part : PartitionedProgram) :
    Except String (Array (String × CompiledGraph × VerifiedHwx)) := do
  let mut sealed : Array (String × CompiledGraph × VerifiedHwx) := Array.mkEmpty part.stages.size
  for st in part.stages do
    let stCompiled := compiledMachineToGraph st.compiled (some st.aneProgram)
    match sealHwxWithTarget expectedTarget stCompiled.hwx stCompiled.sections with
    | .ok vh => sealed := sealed.push (st.name, stCompiled, vh)
    | .error e => throw s!"stage '{st.name}' failed verification/sealing: {e}"
  pure sealed

private def writePartitionedOutput (dirStr : String) (expectedTarget : Target) (part : PartitionedProgram) :
    IO (Except String (Nat × String)) := do
  let sealed ← match sealPartitionedStages expectedTarget part with
    | .ok s => pure s
    | .error e => return .error e
  let dir := System.FilePath.mk dirStr
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty sealed.size
  try
    IO.FS.createDirAll dir
    for (stName, stCompiled, vh) in sealed do
      writeCompiledStageDir (dir / stName) stCompiled vh
      totalHwx := totalHwx + vh.hwx.size
      taskCounts := taskCounts.push vh.info.taskStream.taskCount
    let chainPath := dir / "chain.json"
    IO.FS.writeFile chainPath (renderChainManifestJson part)
    let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
    return .ok (totalHwx, tasksStr)
  catch e =>
    return .error s!"failed to write partitioned outputs to '{dirStr}': {e}"

private def sealSpatialTiledPrograms (expectedTarget : Target) (tiled : SpatialTiledProgram) :
    Except String (Array (String × CompiledGraph × VerifiedHwx)) := do
  let mut sealed : Array (String × CompiledGraph × VerifiedHwx) := Array.mkEmpty tiled.programs.size
  for p in tiled.programs do
    let pCompiled := compiledMachineToGraph p.compiled (some p.aneProgram)
    match sealHwxWithTarget expectedTarget pCompiled.hwx pCompiled.sections with
    | .ok vh => sealed := sealed.push (p.name, pCompiled, vh)
    | .error e => throw s!"tile '{p.name}' failed verification/sealing: {e}"
  pure sealed

private def writeSpatialTiledOutput (dirStr : String) (expectedTarget : Target) (tiled : SpatialTiledProgram) :
    IO (Except String (Nat × String)) := do
  let sealed ← match sealSpatialTiledPrograms expectedTarget tiled with
    | .ok s => pure s
    | .error e => return .error e
  let dir := System.FilePath.mk dirStr
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty sealed.size
  try
    IO.FS.createDirAll dir
    for (pName, pCompiled, vh) in sealed do
      writeCompiledStageDir (dir / pName) pCompiled vh
      totalHwx := totalHwx + vh.hwx.size
      taskCounts := taskCounts.push vh.info.taskStream.taskCount
    let manifestPath := dir / "tile_manifest.json"
    IO.FS.writeFile manifestPath (renderTileManifestJson tiled)
    let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
    return .ok (totalHwx, tasksStr)
  catch e =>
    return .error s!"failed to write spatial-tiled outputs to '{dirStr}': {e}"

public def cmdCompileGraph (args : List String) : IO UInt32 := do
  let mut specPath : Option String := none
  let mut outDir : Option String := none
  let mut stripFlag : Option StripMode := none
  let mut partitionMode : PartitionMode := .off
  let mut spatialTileMode : SpatialTileMode := .off
  let mut allowWStrip : Bool := false
  let mut dumpIrMode : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--spec" :: tl =>
      match requireArgValue "--spec" tl with
      | .ok (v, tl') => specPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--strip-height" :: tl =>
      match requireArgValue "--strip-height" tl with
      | .ok (v, tl') =>
        match StripMode.parse? v with
        | some m => stripFlag := some m; rest := tl'
        | none => IO.eprintln s!"error: invalid --strip-height '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--partition" :: tl =>
      match requireArgValue "--partition" tl with
      | .ok (v, tl') =>
        match PartitionMode.parse? v with
        | some m => partitionMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --partition '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--spatial-tile" :: tl =>
      match requireArgValue "--spatial-tile" tl with
      | .ok (v, tl') =>
        match SpatialTileMode.parse? v with
        | some m => spatialTileMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --spatial-tile '{v}' (expected off or GyxGx with Gy>=1, Gx>=1, Gy*Gx>=2)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--strict-verified" :: tl =>
      -- Accepted as a backwards-compatible no-op: all compilation paths are unconditionally verified.
      rest := tl
    | "--allow-w-strip" :: tl =>
      allowWStrip := true; rest := tl
    | "--dump-ir" :: tl =>
      dumpIrMode := some "all"; rest := tl
    | "--dump-ir=ane" :: tl =>
      dumpIrMode := some "ane"; rest := tl
    | "--dump-ir=machine" :: tl =>
      dumpIrMode := some "machine"; rest := tl
    | "--dump-ir=all" :: tl =>
      dumpIrMode := some "all"; rest := tl
    | flag :: _ =>
      if flag.startsWith "--dump-ir=" then
        let val := (flag.drop 10).toString.toLower
        if val == "ane" || val == "machine" || val == "all" then
          dumpIrMode := some val; rest := rest.tail
        else
          IO.eprintln s!"error: invalid --dump-ir '{val}' (expected ane, machine, or all)"; return 1
      else if flag.startsWith "--partition=" then
        let val := (flag.drop 12).toString
        match PartitionMode.parse? val with
        | some m => partitionMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --partition '{val}' (expected off, auto, or positive integer)"; return 1
      else if flag.startsWith "--spatial-tile=" then
        let val := (flag.drop 15).toString
        match SpatialTileMode.parse? val with
        | some m => spatialTileMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --spatial-tile '{val}' (expected off or GyxGx with Gy>=1, Gx>=1, Gy*Gx>=2)"; return 1
      else
        IO.eprintln s!"error: unknown argument '{flag}' for compile-graph"
        IO.eprintln usage
        return 1
    | [] => break

  if let .error e := checkSpatialTilePartitionConflict spatialTileMode (partitionMode != .off) then
    IO.eprintln s!"error: {e}"
    return 1

  let some sPathStr := specPath
    | do IO.eprintln "error: --spec <graph.json> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let specFilePath := System.FilePath.mk sPathStr
  let specDir := specFilePath.parent.getD (System.FilePath.mk ".")

  let rawJson ← try
    IO.FS.readFile specFilePath
  catch e =>
    IO.eprintln s!"error: failed to read graph spec '{sPathStr}': {e}"
    return 1

  let root ← match Json.parse rawJson with
    | .ok j => pure j
    | .error e => IO.eprintln s!"error: invalid JSON in '{sPathStr}': {e}"; return 1

  let target ← match (do
      let tStr ← jsonReqStr root "target" "graph"
      match Target.parse? tStr with
      | some t => pure t
      | none => throw s!"unknown target '{tStr}' (expected h16 or h17)") with
    | .ok t => pure t
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let defaultPlacement ← match (do
      match ← jsonOptStr root "placement" "graph" with
      | none => pure EdgePlacementMode.auto
      | some pStr =>
        match EdgePlacementMode.parse? pStr with
        | some m => pure m
        | none => throw s!"unknown placement '{pStr}' (expected auto, l2, or dram)") with
    | .ok p => pure p
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let jsonStripMode : Option StripMode ← match ((do
      match jsonObjField? root "strip_height" with
      | none => pure none
      | some v =>
        match v.getStr? with
        | .ok s =>
          match StripMode.parse? s with
          | some m => pure (some m)
          | none => throw s!"invalid strip_height '{s}' (expected \"off\", \"auto\", or positive integer)"
        | .error _ =>
          match v.getNat? with
          | .ok n =>
            if n == 0 then throw "strip_height must be >= 1"
            else pure (some (.fixed n))
          | .error e => throw s!"invalid strip_height field ({e})") : Except String (Option StripMode)) with
    | .ok m => pure m
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let stripMode := stripFlag.getD (jsonStripMode.getD .off)

  let inputsArr ← match root.getObjValAs? (Array Json) "inputs" with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: graph missing 'inputs' array ({e})"; return 1

  let mut graphInputs : Array GraphInput := #[]
  let mut knownShapes : Array (String × TensorDims) := #[]
  for idx in [:inputsArr.size] do
    let ij := inputsArr[idx]!
    let ctx := s!"inputs[{idx}]"
    let gi ← match (do
        let nm ← jsonReqStr ij "name" ctx
        let c ← jsonReqPosNat ij "c" ctx
        let h ← jsonReqPosNat ij "h" ctx
        let w ← jsonReqPosNat ij "w" ctx
        let sn := (← jsonOptStr ij "short_name" ctx).getD ""
        pure ({ name := nm, shape := { c := c, h := h, w := w }, shortName := sn } : GraphInput)) with
      | .ok g => pure g
      | .error e => IO.eprintln s!"error: {e}"; return 1
    graphInputs := graphInputs.push gi
    knownShapes := knownShapes.push (gi.name, gi.shape)

  let nodesArr ← match root.getObjValAs? (Array Json) "nodes" with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: graph missing 'nodes' array ({e})"; return 1

  let mut graphNodes : Array GraphNode := #[]
  for idx in [:nodesArr.size] do
    let nj := nodesArr[idx]!
    let ctx := s!"nodes[{idx}]"
    let (ndId, ndOpStr, ndInputs, ndOutPlace?) ← match (do
        let id ← jsonReqStr nj "id" ctx
        let opStr ← jsonReqStr nj "op" ctx
        let inps ← jsonReqStrArray nj "inputs" ctx
        let op? ← match ← jsonOptStr nj "out_placement" ctx with
          | none => pure none
          | some pStr =>
            match EdgePlacementMode.parse? pStr with
            | some m => pure (some m)
            | none => throw s!"{ctx}: unknown out_placement '{pStr}'"
        pure (id, opStr.toLower, inps, op?)) with
      | .ok v => pure v
      | .error e => IO.eprintln s!"error: {e}"; return 1

    let lookupShape := fun (nm : String) =>
      knownShapes.find? (fun (k, _) => k == nm) |>.map Prod.snd

    let (nodeOp, inferredDims) ← match ndOpStr with
      | "conv1x1" | "linear" =>
        let isLinear := ndOpStr == "linear"
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} ({ndOpStr}): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx} ({ndOpStr}): unknown input '{ndInputs[0]!}'"
            let cin ← match ← jsonOptPosNat nj "cin" ctx with
              | some v => pure v
              | none =>
                match ← jsonOptPosNat nj "k" ctx with
                | some v => pure v
                | none => pure inDims.c
            let cout ← match ← jsonOptPosNat nj "cout" ctx with
              | some v => pure v
              | none =>
                match ← jsonOptPosNat nj "n" ctx with
                | some v => pure v
                | none => throw s!"{ctx} ({ndOpStr}): missing required field 'cout' (or 'n')"
            let wRel ← jsonReqStr nj "weights" ctx
            let bRel? ← jsonOptStr nj "bias" ctx
            let reluFlag ← jsonOptBool nj "relu" ctx
            let actInfo? ← parseJsonActField nj ctx
            let act ← match actInfo? with
              | none => parseConvAct reluFlag none {}
              | some (nm, p) => parseConvAct reluFlag (some nm) p
            let quantPaths? ← parseJsonQuantField nj ctx
            let hx := (← jsonOptPosNat nj "hx" ctx).getD 1
            let vy := (← jsonOptPosNat nj "vy" ctx).getD 1
            let edgePad ← jsonOptBool nj "edge_pad" ctx
            if isLinear && (hx != 1 || vy != 1 || edgePad) then
              throw s!"{ctx} (linear): hx, vy, and edge_pad are not supported on linear ops"
            let sh : ConvSpec := {
              kernelSize := 1, mode := .dense, h := inDims.h, w := inDims.w,
              cin := cin, cout := cout, stride := 1, pad := .same,
              hx := hx, vy := vy, edgePad := edgePad
            }
            validateConvShape sh
            pure (cin, cout, wRel, bRel?, act, quantPaths?, hx, vy, edgePad, { c := cout, h := sh.outH, w := sh.outW : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        let (cin, cout, wRel, bRel?, act, quantPaths?, hx, vy, edgePad, outDims) := parsed
        let wPath := resolveSpecRelPath specDir wRel
        let weightsBytes ← try IO.FS.readBinFile wPath catch e =>
          IO.eprintln s!"error: {ctx}: failed to read weights '{wPath}': {e}"; return 1
        let biasBytes? ← match bRel? with
          | none => pure none
          | some bRel =>
            let bPath := resolveSpecRelPath specDir bRel
            try some <$> IO.FS.readBinFile bPath catch e =>
              IO.eprintln s!"error: {ctx}: failed to read bias '{bPath}': {e}"; return 1
        let quantSpec? ← match quantPaths? with
          | none => pure none
          | some qp =>
            match ← loadQuantWeightSpecIO qp.format weightsBytes
                (qp.scales?.map (resolveSpecRelPath specDir))
                (qp.zeroPoints?.map (resolveSpecRelPath specDir))
                (qp.palette?.map (resolveSpecRelPath specDir)) ctx with
            | .ok q? => pure q?
            | .error e => IO.eprintln s!"error: {e}"; return 1
        let op := if isLinear then NodeOp.linear cin cout weightsBytes biasBytes? act quantSpec?
                  else NodeOp.conv1x1 cin cout weightsBytes biasBytes? act quantSpec? hx vy edgePad
        pure (op, outDims)

      | "conv3x3" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (conv3x3): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx} (conv3x3): unknown input '{ndInputs[0]!}'"
            let modeStr := (← jsonOptStr nj "mode" ctx).getD "dense"
            let some mode := Conv3x3Mode.parse? modeStr
              | throw s!"{ctx}: unknown conv3x3 mode '{modeStr}'"
            let cin := (← jsonOptPosNat nj "cin" ctx).getD inDims.c
            let cout ← match ← jsonOptPosNat nj "cout" ctx with
              | some co => pure co
              | none => if mode == Conv3x3Mode.depthwise then pure cin else throw s!"{ctx}: missing required field 'cout'"
            let stride := (← jsonOptPosNat nj "stride" ctx).getD 1
            let padStr := (← jsonOptStr nj "pad" ctx).getD "same"
            let some padMode := PadMode.parse? padStr
              | throw s!"{ctx}: unknown conv3x3 pad '{padStr}'"
            let hx := (← jsonOptPosNat nj "hx" ctx).getD 1
            let vy := (← jsonOptPosNat nj "vy" ctx).getD 1
            let edgePad ← jsonOptBool nj "edge_pad" ctx
            let wRel ← jsonReqStr nj "weights" ctx
            let bRel? ← jsonOptStr nj "bias" ctx
            let reluFlag ← jsonOptBool nj "relu" ctx
            let actInfo? ← parseJsonActField nj ctx
            let act ← match actInfo? with
              | none => parseConvAct reluFlag none {}
              | some (nm, p) => parseConvAct reluFlag (some nm) p
            let quantPaths? ← parseJsonQuantField nj ctx
            let sh : ConvSpec := {
              kernelSize := 3, mode := mode, h := inDims.h, w := inDims.w,
              cin := cin, cout := cout, stride := stride, pad := padMode,
              hx := hx, vy := vy, edgePad := edgePad
            }
            validateConvShape sh
            pure (mode, cin, cout, stride, padMode, hx, vy, edgePad, wRel, bRel?, act, quantPaths?, { c := cout, h := sh.outH, w := sh.outW : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        let (mode, cin, cout, stride, padMode, hx, vy, edgePad, wRel, bRel?, act, quantPaths?, outDims) := parsed
        let wPath := resolveSpecRelPath specDir wRel
        let weightsBytes ← try IO.FS.readBinFile wPath catch e =>
          IO.eprintln s!"error: {ctx}: failed to read weights '{wPath}': {e}"; return 1
        let biasBytes? ← match bRel? with
          | none => pure none
          | some bRel =>
            let bPath := resolveSpecRelPath specDir bRel
            try some <$> IO.FS.readBinFile bPath catch e =>
              IO.eprintln s!"error: {ctx}: failed to read bias '{bPath}': {e}"; return 1
        let quantSpec? ← match quantPaths? with
          | none => pure none
          | some qp =>
            match ← loadQuantWeightSpecIO qp.format weightsBytes
                (qp.scales?.map (resolveSpecRelPath specDir))
                (qp.zeroPoints?.map (resolveSpecRelPath specDir))
                (qp.palette?.map (resolveSpecRelPath specDir)) ctx with
            | .ok q? => pure q?
            | .error e => IO.eprintln s!"error: {e}"; return 1
        pure (NodeOp.conv3x3 mode cin cout stride padMode weightsBytes biasBytes? act quantSpec? hx vy edgePad, outDims)

      | "conv" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (conv): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx} (conv): unknown input '{ndInputs[0]!}'"
            let modeStr := (← jsonOptStr nj "mode" ctx).getD "dense"
            let some mode := Conv3x3Mode.parse? modeStr
              | throw s!"{ctx}: unknown conv mode '{modeStr}'"
            let kh ← jsonReqPosNat nj "kh" ctx
            let kw ← jsonReqPosNat nj "kw" ctx
            let cin := (← jsonOptPosNat nj "cin" ctx).getD inDims.c
            let cout ← match ← jsonOptPosNat nj "cout" ctx with
              | some co => pure co
              | none => if mode == Conv3x3Mode.depthwise then pure cin else throw s!"{ctx}: missing required field 'cout'"
            let sy := (← jsonOptPosNat nj "sy" ctx).getD ((← jsonOptPosNat nj "stride" ctx).getD 1)
            let sx := (← jsonOptPosNat nj "sx" ctx).getD ((← jsonOptPosNat nj "stride" ctx).getD 1)
            let padStr := (← jsonOptStr nj "pad" ctx).getD "same"
            let some padMode := PadMode.parse? padStr
              | throw s!"{ctx}: unknown conv pad '{padStr}'"
            let hx := (← jsonOptPosNat nj "hx" ctx).getD 1
            let vy := (← jsonOptPosNat nj "vy" ctx).getD 1
            let edgePad ← jsonOptBool nj "edge_pad" ctx
            let wRel ← jsonReqStr nj "weights" ctx
            let bRel? ← jsonOptStr nj "bias" ctx
            let reluFlag ← jsonOptBool nj "relu" ctx
            let actInfo? ← parseJsonActField nj ctx
            let act ← match actInfo? with
              | none => parseConvAct reluFlag none {}
              | some (nm, p) => parseConvAct reluFlag (some nm) p
            let quantPaths? ← parseJsonQuantField nj ctx
            let sh : ConvSpec := {
              kernelSize := max kh kw, mode := mode, h := inDims.h, w := inDims.w,
              cin := cin, cout := cout, stride := max sy sx, pad := padMode,
              kh? := some kh, kw? := some kw, sy? := some sy, sx? := some sx,
              hx := hx, vy := vy, edgePad := edgePad
            }
            validateConvShape sh
            pure (kh, kw, mode, cin, cout, sy, sx, padMode, hx, vy, edgePad, wRel, bRel?, act, quantPaths?, { c := cout, h := sh.outH, w := sh.outW : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        let (kh, kw, mode, cin, cout, sy, sx, padMode, hx, vy, edgePad, wRel, bRel?, act, quantPaths?, outDims) := parsed
        let wPath := resolveSpecRelPath specDir wRel
        let weightsBytes ← try IO.FS.readBinFile wPath catch e =>
          IO.eprintln s!"error: {ctx}: failed to read weights '{wPath}': {e}"; return 1
        let biasBytes? ← match bRel? with
          | none => pure none
          | some bRel =>
            let bPath := resolveSpecRelPath specDir bRel
            try some <$> IO.FS.readBinFile bPath catch e =>
              IO.eprintln s!"error: {ctx}: failed to read bias '{bPath}': {e}"; return 1
        let quantSpec? ← match quantPaths? with
          | none => pure none
          | some qp =>
            match ← loadQuantWeightSpecIO qp.format weightsBytes
                (qp.scales?.map (resolveSpecRelPath specDir))
                (qp.zeroPoints?.map (resolveSpecRelPath specDir))
                (qp.palette?.map (resolveSpecRelPath specDir)) ctx with
            | .ok q? => pure q?
            | .error e => IO.eprintln s!"error: {e}"; return 1
        pure (NodeOp.conv kh kw mode cin cout sy sx padMode weightsBytes biasBytes? act quantSpec? hx vy edgePad, outDims)

      | "pe" =>
        let parsed ← match (do
            let peOpStr := (← jsonReqStr nj "pe_op" ctx).toLower
            let optF16 := fun (key : String) => do
              match ← jsonOptFloat nj key ctx with
              | none => pure none
              | some f =>
                let bits := floatToF16CanonicalZero f
                if !f16IsFinite bits then
                  throw s!"{ctx}: '{key}' value {f} overflows finite fp16 range"
                pure (some bits)
            match peOpStr with
            | "abs" | "square" | "linear" | "chain" | "sadd" | "ssub" | "srsub" | "smul" | "sdiv" =>
              if ndInputs.size != 1 then throw s!"{ctx} (pe {peOpStr}): expected 1 input"
              let some inDims := lookupShape ndInputs[0]!
                | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
              let op ← match peOpStr with
                | "abs" => pure PeOp.abs
                | "square" => pure PeOp.square
                | "linear" =>
                  let a := (← optF16 "alpha").getD f16PosOne
                  let b := (← optF16 "beta").getD f16PosZero
                  pure (PeOp.linearActivation a b)
                | "chain" =>
                  let ins ← optF16 "in_scale"
                  let b ← optF16 "bias"
                  let sc ← optF16 "scale"
                  pure (PeOp.chain ins b sc)
                | "sadd" =>
                  let some s ← optF16 "scalar" | throw s!"{ctx}: sadd requires 'scalar'"
                  pure (PeOp.scalarAdd s)
                | "ssub" =>
                  let some s ← optF16 "scalar" | throw s!"{ctx}: ssub requires 'scalar'"
                  pure (PeOp.scalarSub s)
                | "srsub" =>
                  let some s ← optF16 "scalar" | throw s!"{ctx}: srsub requires 'scalar'"
                  pure (PeOp.scalarRSub s)
                | "smul" =>
                  let some s ← optF16 "scalar" | throw s!"{ctx}: smul requires 'scalar'"
                  pure (PeOp.scalarMul s)
                | "sdiv" =>
                  let some s ← optF16 "scalar" | throw s!"{ctx}: sdiv requires 'scalar'"
                  PeOp.scalarDiv s
                | _ => throw s!"{ctx}: unsupported PE op '{peOpStr}'"
              pure (NodeOp.pe1 op, inDims)
            | "add" | "sub" | "rsub" | "mul" | "max" | "min" =>
              if ndInputs.size != 2 then throw s!"{ctx} (pe {peOpStr}): expected 2 inputs"
              let some d1 := lookupShape ndInputs[0]!
                | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
              let some d2 := lookupShape ndInputs[1]!
                | throw s!"{ctx}: unknown input '{ndInputs[1]!}'"
              let outDims ← broadcastDims d1 d2
              let (binOp, rev) := match peOpStr with
                | "add" => (PeBinOp.add, false)
                | "sub" => (PeBinOp.sub, false)
                | "rsub" => (PeBinOp.sub, true)
                | "mul" => (PeBinOp.mul, false)
                | "max" => (PeBinOp.max, false)
                | _ => (PeBinOp.min, false)
              pure (NodeOp.pe2 binOp rev, outDims)
            | other => throw s!"{ctx}: unknown pe_op '{other}'") with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "lut" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (lut): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let some (actName, params) ← parseJsonActField nj ctx
              | throw s!"{ctx} (lut): missing required 'act' field"
            let neAct ← parseNeActSpec actName params
            pure (NodeOp.lut neAct, inDims)) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "max_pool" | "avg_pool" =>
        let poolKind : PoolKind := if ndOpStr == "max_pool" then .max else .avg
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} ({ndOpStr}): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let kh ← jsonReqPosNat nj "kh" ctx
            let kw ← jsonReqPosNat nj "kw" ctx
            let sh := (← jsonOptPosNat nj "sh" ctx).getD 1
            let sw := (← jsonOptPosNat nj "sw" ctx).getD 1
            let padStr := ((← jsonOptStr nj "pad" ctx).getD "valid").toLower
            let pad ← match padStr with
              | "valid" => pure PoolPad.valid
              | "same" => pure PoolPad.same
              | "custom" =>
                let pt := (← jsonOptNat nj "pt" ctx).getD 0
                let pb := (← jsonOptNat nj "pb" ctx).getD 0
                let pl := (← jsonOptNat nj "pl" ctx).getD 0
                let pr := (← jsonOptNat nj "pr" ctx).getD 0
                pure (PoolPad.custom pt pb pl pr)
              | other => throw s!"{ctx} ({ndOpStr}): unknown pad '{other}' (expected valid, same, or custom)"
            let excl ← jsonOptBoolDefault nj "exclude_pad" ctx true
            let pspec : PoolSpec := {
              target := target, op := poolKind, dims := inDims,
              kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
            }
            let (_, gh, gw) ← resolvePoolBackend pspec
            let outDims : TensorDims := { c := inDims.c, h := gh.out, w := gw.out }
            pure (NodeOp.pool poolKind kh kw sh sw pad excl, outDims)) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "reduce" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (reduce): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let redOpStr ← jsonReqStr nj "reduce_op" ctx
            let some redOp := ReduceOp.parse? redOpStr
              | throw s!"{ctx} (reduce): unknown reduce_op '{redOpStr}'"
            let axesStr ← jsonReqStr nj "axes" ctx
            let some axes := ReduceAxes.parse? axesStr
              | throw s!"{ctx} (reduce): invalid axes '{axesStr}' (expected w, h, c, hw, cw, ch, or chw)"
            let eps : UInt16 ← match ← jsonOptFloat nj "eps" ctx with
              | none => pure 0
              | some f =>
                if f < 0.0 then
                  throw s!"{ctx} (reduce): eps must be >= 0, got {f}"
                let bits := floatToF16CanonicalZero f
                if !f16IsFinite bits then
                  throw s!"{ctx} (reduce): eps value {f} overflows finite fp16 range"
                pure bits
            let rspec : ReduceSpec := {
              target := target, op := redOp, dims := inDims, axes := axes, eps := eps
            }
            let (_, outDims) ← resolveReduceBackend rspec
            pure (NodeOp.reduce redOp axes eps, outDims)) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "transpose" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (transpose): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let perm ← jsonReqNatArray nj "perm" ctx
            let vp ← planTranspose { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } perm
            if vp.outShape.n != 1 then
              throw s!"{ctx} (transpose): graph output requires N=1, got {vp.outShape.n}"
            pure (NodeOp.transpose perm, { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "slice" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (slice): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let beg ← jsonReqNatArray nj "begin" ctx
            let en ← jsonReqNatArray nj "end" ctx
            let st := (← jsonOptNatArray nj "step" ctx).getD #[1, 1, 1, 1]
            let vp ← planSlice { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } beg en st
            if vp.outShape.n != 1 then
              throw s!"{ctx} (slice): graph output requires N=1, got {vp.outShape.n}"
            pure (NodeOp.slice beg en st, { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "concat" =>
        let parsed ← match (do
            if ndInputs.size < 2 then throw s!"{ctx} (concat): expected >= 2 inputs"
            let ax ← match ← jsonOptNat nj "axis" ctx with
              | some v => pure v
              | none => throw s!"{ctx} (concat): missing required field 'axis'"
            let mut inShapes4 : Array Shape4D := Array.mkEmpty ndInputs.size
            for inpNm in ndInputs do
              let some d := lookupShape inpNm
                | throw s!"{ctx} (concat): unknown input '{inpNm}'"
              inShapes4 := inShapes4.push { n := 1, c := d.c, h := d.h, w := d.w }
            let vp ← planConcat inShapes4 ax
            pure (NodeOp.concat ax, { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "reshape" =>
        let parsed ← match (do
            if ndInputs.size != 1 then throw s!"{ctx} (reshape): expected 1 input"
            let some inDims := lookupShape ndInputs[0]!
              | throw s!"{ctx}: unknown input '{ndInputs[0]!}'"
            let oArr ← jsonReqNatArray nj "out_shape" ctx
            let targetDims : TensorDims ←
              if oArr.size == 4 then
                if oArr[0]! != 1 then
                  throw s!"{ctx} (reshape): graph output requires N=1, got {oArr[0]!}"
                pure { c := oArr[1]!, h := oArr[2]!, w := oArr[3]! }
              else if oArr.size == 3 then
                pure { c := oArr[0]!, h := oArr[1]!, w := oArr[2]! }
              else
                throw s!"{ctx} (reshape): out_shape must have length 4 ([1,C,H,W]) or 3 ([C,H,W]), got {oArr.size}"
            let vp ← planReshape { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
              { n := 1, c := targetDims.c, h := targetDims.h, w := targetDims.w }
            pure (NodeOp.reshape targetDims, { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | "matmul" =>
        let parsed ← match (do
            if ndInputs.size != 2 then throw s!"{ctx} (matmul): expected 2 inputs [a, b]"
            let some da := lookupShape ndInputs[0]!
              | throw s!"{ctx} (matmul): unknown input '{ndInputs[0]!}'"
            let some db := lookupShape ndInputs[1]!
              | throw s!"{ctx} (matmul): unknown input '{ndInputs[1]!}'"
            let heads := (← jsonOptPosNat nj "heads" ctx).getD 1
            let trA ← jsonOptBool nj "transpose_a" ctx
            let trB ← jsonOptBool nj "transpose_b" ctx
            let scaleBits ← match ← jsonOptFloat nj "scale" ctx with
              | none => pure f16PosOne
              | some f =>
                let bits := floatToF16CanonicalZero f
                if !f16IsFinite bits then
                  throw s!"{ctx} (matmul): scale value {f} overflows finite fp16 range"
                pure bits
            if da.h != 1 || db.h != 1 then
              throw s!"{ctx} (matmul): requires H=1 for both inputs (got A.h={da.h}, B.h={db.h})"
            if da.c % heads != 0 || db.c % heads != 0 then
              throw s!"{ctx} (matmul): input channels ({da.c}, {db.c}) not divisible by heads={heads}"
            let (m, ka) := if trA then (da.w, da.c / heads) else (da.c / heads, da.w)
            let (kb, n) := if trB then (db.w, db.c / heads) else (db.c / heads, db.w)
            if ka != kb then
              throw s!"{ctx} (matmul): inner dimension mismatch A.K={ka} != B.K={kb}"
            validateMatmulSpec {
              b := heads, m := m, k := ka, n := n,
              transposeA := trA, transposeB := trB, scaleBits := scaleBits
            }
            pure (NodeOp.matmul heads trA trB scaleBits, { c := heads * m, h := 1, w := n : TensorDims })) with
          | .ok v => pure v
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure parsed

      | other =>
        IO.eprintln s!"error: {ctx}: unsupported node op '{other}' (expected conv1x1, linear, conv3x3, pe, lut, max_pool, avg_pool, reduce, transpose, slice, concat, reshape, or matmul)"
        return 1

    graphNodes := graphNodes.push {
      id := ndId
      inputs := ndInputs
      op := nodeOp
      outPlacement := ndOutPlace?
    }
    knownShapes := knownShapes.push (ndId, inferredDims)

  let graphOutputs : Array String ← match ((do
      match jsonObjField? root "outputs" with
      | some _ => jsonReqStrArray root "outputs" "graph"
      | none =>
        match ← jsonOptStr root "output" "graph" with
        | some s => pure #[s]
        | none => pure #[]) : Except String (Array String)) with
    | .ok outs => pure outs
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let graphSpec : GraphSpec := {
    target := target
    inputs := graphInputs
    nodes := graphNodes
    defaultPlacement := defaultPlacement
    stripMode := stripMode
    outputs := graphOutputs
    allowWStrip := allowWStrip
  }

  if spatialTileMode != .off then
    let aneProg ← match graphSpecToAne graphSpec with
      | .ok a => pure a
      | .error e => IO.eprintln s!"error: compile-graph failed: {e}"; return 1

    let tiled ← match compileSpatialTiledAneProgram aneProg spatialTileMode stripMode allowWStrip with
      | .ok t => pure t
      | .error e => IO.eprintln s!"error: compile-graph failed: {e}"; return 1

    if let some mode := dumpIrMode then
      for p in tiled.programs do
        if mode == "ane" || mode == "all" then
          IO.println s!"=== {p.name} ({p.inH}x{p.inW} -> {p.outH}x{p.outW}) AneIR (L2) ==="
          IO.println p.aneProgram.dumpAne
        if mode == "machine" || mode == "all" then
          IO.println s!"=== {p.name} ({p.inH}x{p.inW} -> {p.outH}x{p.outW}) MachineIR (L3) ==="
          IO.println p.compiled.machine.pretty

    match ← writeSpatialTiledOutput dirStr target tiled with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (totalHwx, tasksStr) =>
      let manifestPath := System.FilePath.mk dirStr / "tile_manifest.json"
      IO.println (
        s!"compiled {target.name} spatial-tiled graph (grid={tiled.grid.name}, {tiled.tiles.size} tiles, " ++
        s!"{tiled.programs.size} distinct programs, tasks={tasksStr}, total_hwx={totalHwx}B) " ++
        s!"to {dirStr} (manifest={manifestPath})"
      )
      return 0

  if partitionMode == .off then
    let compiled ← match compileGraph graphSpec with
      | .ok c => pure c
      | .error e => IO.eprintln s!"error: compile-graph failed: {e}"; return 1

    if let some mode := dumpIrMode then
      if mode == "ane" || mode == "all" then
        if let some ane := compiled.aneProgram then
          IO.println "=== AneIR (L2) ==="
          IO.println ane.dumpAne
      if mode == "machine" || mode == "all" then
        if let some mp := compiled.machineProgram then
          IO.println "=== MachineIR (L3) ==="
          IO.println mp.pretty

    let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
      | .ok v => pure v
      | .error e =>
        IO.eprintln s!"error: compiled HWX failed verification/sealing: {e}"
        return 1

    try
      writeCompiledStageDir (System.FilePath.mk dirStr) compiled vh
    catch e =>
      IO.eprintln s!"error: failed to write graph outputs to '{dirStr}': {e}"
      return 1

    let stripInfo :=
      if compiled.stripCount > 1 || compiled.stripHeight > 0 then
        s!", strip_count={compiled.stripCount}, strip_height={compiled.stripHeight}"
      else ""
    IO.println (
      s!"compiled {vh.info.target.name} graph ({vh.info.taskStream.taskCount} tasks, placement={defaultPlacement.name}{stripInfo}) " ++
      s!"to {dirStr}: hwx={vh.hwx.size}B kernel={compiled.kernelBytes}B " ++
      s!"scratch={compiled.scratchBytes}B l2_peak={compiled.l2PeakBytes}B"
    )
    return 0

  let aneProg ← match graphSpecToAne graphSpec with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: compile-graph failed: {e}"; return 1

  let part ← match compilePartitionedAneProgram aneProg partitionMode stripMode allowWStrip with
    | .ok p => pure p
    | .error e => IO.eprintln s!"error: compile-graph failed: {e}"; return 1

  if h1 : part.stages.size = 1 then
    have h0 : 0 < part.stages.size := by omega
    let st := part.stages[0]
    let compiled := compiledMachineToGraph st.compiled (some st.aneProgram)
    if let some mode := dumpIrMode then
      if mode == "ane" || mode == "all" then
        if let some ane := compiled.aneProgram then
          IO.println "=== AneIR (L2) ==="
          IO.println ane.dumpAne
      if mode == "machine" || mode == "all" then
        if let some mp := compiled.machineProgram then
          IO.println "=== MachineIR (L3) ==="
          IO.println mp.pretty

    let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
      | .ok v => pure v
      | .error e =>
        IO.eprintln s!"error: compiled HWX failed verification/sealing: {e}"
        return 1

    try
      writeCompiledStageDir (System.FilePath.mk dirStr) compiled vh
    catch e =>
      IO.eprintln s!"error: failed to write graph outputs to '{dirStr}': {e}"
      return 1

    let stripInfo :=
      if compiled.stripCount > 1 || compiled.stripHeight > 0 then
        s!", strip_count={compiled.stripCount}, strip_height={compiled.stripHeight}"
      else ""
    IO.println (
      s!"compiled {vh.info.target.name} graph ({vh.info.taskStream.taskCount} tasks, placement={defaultPlacement.name}{stripInfo}) " ++
      s!"to {dirStr}: hwx={vh.hwx.size}B kernel={compiled.kernelBytes}B " ++
      s!"scratch={compiled.scratchBytes}B l2_peak={compiled.l2PeakBytes}B"
    )
    return 0
  else
    if let some mode := dumpIrMode then
      for st in part.stages do
        if mode == "ane" || mode == "all" then
          IO.println s!"=== {st.name} AneIR (L2) ==="
          IO.println st.aneProgram.dumpAne
        if mode == "machine" || mode == "all" then
          IO.println s!"=== {st.name} MachineIR (L3) ==="
          IO.println st.compiled.machine.pretty

    match ← writePartitionedOutput dirStr target part with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (totalHwx, tasksStr) =>
      let chainPath := System.FilePath.mk dirStr / "chain.json"
      IO.println (
        s!"compiled {target.name} partitioned graph (mode={partitionMode.name}, {part.stages.size} stages, " ++
        s!"tasks={tasksStr}, total_hwx={totalHwx}B) to {dirStr} (chain={chainPath})"
      )
      return 0

public def cmdCompileOnnx (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut modelPath : Option String := none
  let mut sfPath : Option String := none
  let mut inputShapes : Array (String × TensorDims) := #[]
  let mut placement : EdgePlacementMode := .auto
  let mut stripMode : StripMode := .off
  let mut partitionMode : PartitionMode := .off
  let mut spatialTileMode : SpatialTileMode := .off
  let mut noFuse : Bool := false
  let mut allowViewOps : Bool := true
  let mut quantizeFmt : Option QuantFormat := none
  let mut allowWStrip : Bool := false
  let mut dumpIrMode : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--model" :: tl =>
      match requireArgValue "--model" tl with
      | .ok (v, tl') => modelPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--safetensors" :: tl =>
      match requireArgValue "--safetensors" tl with
      | .ok (v, tl') => sfPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--input-shape" :: tl =>
      match requireArgValue "--input-shape" tl with
      | .ok (v, tl') =>
        match parseInputShapeOverride v with
        | .ok entry => inputShapes := inputShapes.push entry; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--placement" :: tl =>
      match requireArgValue "--placement" tl with
      | .ok (v, tl') =>
        match EdgePlacementMode.parse? v with
        | some p => placement := p; rest := tl'
        | none => IO.eprintln s!"error: unknown placement '{v}' (expected auto, l2, or dram)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--strip-height" :: tl =>
      match requireArgValue "--strip-height" tl with
      | .ok (v, tl') =>
        match StripMode.parse? v with
        | some m => stripMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --strip-height '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--partition" :: tl =>
      match requireArgValue "--partition" tl with
      | .ok (v, tl') =>
        match PartitionMode.parse? v with
        | some m => partitionMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --partition '{v}' (expected off, auto, or positive integer)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--spatial-tile" :: tl =>
      match requireArgValue "--spatial-tile" tl with
      | .ok (v, tl') =>
        match SpatialTileMode.parse? v with
        | some m => spatialTileMode := m; rest := tl'
        | none => IO.eprintln s!"error: invalid --spatial-tile '{v}' (expected off or GyxGx with Gy>=1, Gx>=1, Gy*Gx>=2)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--no-fuse" :: tl =>
      noFuse := true; rest := tl
    | "--strict-verified" :: tl =>
      -- Accepted as a backwards-compatible no-op: all compilation paths are unconditionally verified.
      rest := tl
    | "--allow-w-strip" :: tl =>
      allowWStrip := true; rest := tl
    | "--quantize" :: tl =>
      match requireArgValue "--quantize" tl with
      | .ok (v, tl') =>
        match Vane.IR.parsePTQFormat? v with
        | some fmt => quantizeFmt := some fmt; rest := tl'
        | none => IO.eprintln s!"error: invalid --quantize '{v}' (expected int8, int4, pal4, or pal2)"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--dump-ir" :: tl =>
      dumpIrMode := some "both"; rest := tl
    | "--dump-ir=high" :: tl =>
      dumpIrMode := some "high"; rest := tl
    | "--dump-ir=core" :: tl =>
      dumpIrMode := some "core"; rest := tl
    | "--dump-ir=ane" :: tl =>
      dumpIrMode := some "ane"; rest := tl
    | "--dump-ir=machine" :: tl =>
      dumpIrMode := some "machine"; rest := tl
    | "--dump-ir=all" :: tl =>
      dumpIrMode := some "all"; rest := tl
    | "--allow-view-ops=true" :: tl =>
      allowViewOps := true; rest := tl
    | "--allow-view-ops=false" :: tl =>
      allowViewOps := false; rest := tl
    | "--allow-view-ops" :: tl =>
      match tl with
      | v :: tl' =>
        if v.toLower == "true" || v.toLower == "false" || v == "1" || v == "0" then
          match parseBoolArg "--allow-view-ops" v with
          | .ok b => allowViewOps := b; rest := tl'
          | .error e => IO.eprintln s!"error: {e}"; return 1
        else
          allowViewOps := true; rest := tl
      | [] =>
        allowViewOps := true; rest := []
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      if flag.startsWith "--allow-view-ops=" then
        let val := (flag.drop 17).toString
        match parseBoolArg "--allow-view-ops" val with
        | .ok b => allowViewOps := b; rest := rest.tail
        | .error e => IO.eprintln s!"error: {e}"; return 1
      else if flag.startsWith "--dump-ir=" then
        let val := (flag.drop 10).toString.toLower
        if val == "high" || val == "core" || val == "ane" || val == "machine" || val == "all" then
          dumpIrMode := some val; rest := rest.tail
        else
          IO.eprintln s!"error: invalid --dump-ir '{val}' (expected high, core, ane, machine, or all)"; return 1
      else if flag.startsWith "--quantize=" then
        let val := (flag.drop 11).toString
        match Vane.IR.parsePTQFormat? val with
        | some fmt => quantizeFmt := some fmt; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --quantize '{val}' (expected int8, int4, pal4, or pal2)"; return 1
      else if flag.startsWith "--partition=" then
        let val := (flag.drop 12).toString
        match PartitionMode.parse? val with
        | some m => partitionMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --partition '{val}' (expected off, auto, or positive integer)"; return 1
      else if flag.startsWith "--spatial-tile=" then
        let val := (flag.drop 15).toString
        match SpatialTileMode.parse? val with
        | some m => spatialTileMode := m; rest := rest.tail
        | none => IO.eprintln s!"error: invalid --spatial-tile '{val}' (expected off or GyxGx with Gy>=1, Gx>=1, Gy*Gx>=2)"; return 1
      else
        IO.eprintln s!"error: unknown argument '{flag}' for compile-onnx"
        IO.eprintln usage
        return 1
    | [] => break

  if let .error e := checkSpatialTilePartitionConflict spatialTileMode (partitionMode != .off) then
    IO.eprintln s!"error: {e}"
    return 1

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some mPath := modelPath
    | do IO.eprintln "error: --model <path> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let sf? ← match sfPath with
    | none => pure none
    | some sp =>
      match ← loadSafeTensors (System.FilePath.mk sp) with
      | .ok sf => pure (some sf)
      | .error e => IO.eprintln s!"error: {e}"; return 1

  let model ← match ← loadOnnx (System.FilePath.mk mPath) with
    | .ok m => pure m
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let lowerOpts : LowerOptions := {
    target := target
    placement := placement
    stripMode := stripMode
    inputShapes := inputShapes
    safeTensors := sf?
    noFuse := noFuse
    allowViewOps := allowViewOps
    quantize := quantizeFmt
    allowWStrip := allowWStrip
  }

  if spatialTileMode != .off then
    let lowered ← match lowerOnnx model lowerOpts with
      | .ok r => pure r
      | .error e => IO.eprintln s!"error: compile-onnx failed: {e}"; return 1

    let tiled ← match compileSpatialTiledAneProgram lowered.aneProgram spatialTileMode stripMode allowWStrip with
      | .ok t => pure t
      | .error e => IO.eprintln s!"error: compile-onnx failed: {e}"; return 1

    if let some mode := dumpIrMode then
      if mode == "high" || mode == "both" || mode == "all" then
        IO.println "=== TensorIR (HighOp) ==="
        IO.println (Vane.IR.SSAGraph.dumpHigh lowered.highGraph)
      if mode == "core" || mode == "both" || mode == "all" then
        IO.println "=== TensorIR (CoreOp) ==="
        IO.println (Vane.IR.SSAGraph.dumpCore lowered.coreGraph)
      for p in tiled.programs do
        if mode == "ane" || mode == "all" then
          IO.println s!"=== {p.name} ({p.inH}x{p.inW} -> {p.outH}x{p.outW}) AneIR (L2) ==="
          IO.println p.aneProgram.dumpAne
        if mode == "machine" || mode == "all" then
          IO.println s!"=== {p.name} ({p.inH}x{p.inW} -> {p.outH}x{p.outW}) MachineIR (L3) ==="
          IO.println p.compiled.machine.pretty

    for w in lowered.summary.warnings do
      IO.eprintln w

    let sm := lowered.summary
    let outS := sm.outputShape
    match ← writeSpatialTiledOutput dirStr target tiled with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (totalHwx, tasksStr) =>
      let manifestPath := System.FilePath.mk dirStr / "tile_manifest.json"
      IO.println (
        s!"compiled {target.name} spatial-tiled onnx (grid={tiled.grid.name}, {tiled.tiles.size} tiles, " ++
        s!"{tiled.programs.size} distinct programs, tasks={tasksStr}, nodes={sm.nodeCount}, " ++
        s!"out=[{outS.n},{outS.c},{outS.h},{outS.w}], total_hwx={totalHwx}B) to {dirStr} (manifest={manifestPath})"
      )
      return 0

  if partitionMode == .off then
    let co ← match compileOnnx model lowerOpts with
      | .ok r => pure r
      | .error e => IO.eprintln s!"error: compile-onnx failed: {e}"; return 1

    let lowered := co.lowered
    let compiled := co.compiled
    if let some mode := dumpIrMode then
      if mode == "high" || mode == "both" || mode == "all" then
        IO.println "=== TensorIR (HighOp) ==="
        IO.println (Vane.IR.SSAGraph.dumpHigh lowered.highGraph)
      if mode == "core" || mode == "both" || mode == "all" then
        IO.println "=== TensorIR (CoreOp) ==="
        IO.println (Vane.IR.SSAGraph.dumpCore lowered.coreGraph)
      if mode == "ane" || mode == "all" then
        IO.println "=== AneIR (L2) ==="
        IO.println co.aneProgram.dumpAne
      if mode == "machine" || mode == "all" then
        IO.println "=== MachineIR (L3) ==="
        IO.println co.machineProgram.pretty

    for w in lowered.summary.warnings do
      IO.eprintln w

    let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
      | .ok v => pure v
      | .error e =>
        IO.eprintln s!"error: compiled HWX failed verification/sealing: {e}"
        return 1

    try
      writeCompiledStageDir (System.FilePath.mk dirStr) compiled vh
    catch e =>
      IO.eprintln s!"error: failed to write compiled outputs to '{dirStr}': {e}"
      return 1

    let sm := lowered.summary
    let outS := sm.outputShape
    let multiOutNote := if sm.outputs.size > 1 then s!", outputs={sm.outputs.size}" else ""
    IO.println (
      s!"compiled {vh.info.target.name} onnx ({vh.info.taskStream.taskCount} tasks, nodes={sm.nodeCount}, " ++
      s!"fused_bn={sm.fusedBnCount}, fused_act={sm.fusedActCount}, fused_mm={sm.fusedMatmulCount}, " ++
      s!"elided={sm.elidedCount}, out=[{outS.n},{outS.c},{outS.h},{outS.w}]{multiOutNote}) to {dirStr}: " ++
      s!"hwx={vh.hwx.size}B kernel={compiled.kernelBytes}B " ++
      s!"scratch={compiled.scratchBytes}B l2_peak={compiled.l2PeakBytes}B"
    )
    return 0

  let lowered ← match lowerOnnx model lowerOpts with
    | .ok r => pure r
    | .error e => IO.eprintln s!"error: compile-onnx failed: {e}"; return 1

  let part ← match compilePartitionedAneProgram lowered.aneProgram partitionMode stripMode allowWStrip with
    | .ok p => pure p
    | .error e => IO.eprintln s!"error: compile-onnx failed: {e}"; return 1

  if let some mode := dumpIrMode then
    if mode == "high" || mode == "both" || mode == "all" then
      IO.println "=== TensorIR (HighOp) ==="
      IO.println (Vane.IR.SSAGraph.dumpHigh lowered.highGraph)
    if mode == "core" || mode == "both" || mode == "all" then
      IO.println "=== TensorIR (CoreOp) ==="
      IO.println (Vane.IR.SSAGraph.dumpCore lowered.coreGraph)

  for w in lowered.summary.warnings do
    IO.eprintln w

  let sm := lowered.summary
  let outS := sm.outputShape
  let multiOutNote := if sm.outputs.size > 1 then s!", outputs={sm.outputs.size}" else ""

  if h1 : part.stages.size = 1 then
    have h0 : 0 < part.stages.size := by omega
    let st := part.stages[0]
    let compiled := compiledMachineToGraph st.compiled (some st.aneProgram)
    if let some mode := dumpIrMode then
      if mode == "ane" || mode == "all" then
        IO.println "=== AneIR (L2) ==="
        IO.println st.aneProgram.dumpAne
      if mode == "machine" || mode == "all" then
        IO.println "=== MachineIR (L3) ==="
        IO.println st.compiled.machine.pretty

    let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
      | .ok v => pure v
      | .error e =>
        IO.eprintln s!"error: compiled HWX failed verification/sealing: {e}"
        return 1

    try
      writeCompiledStageDir (System.FilePath.mk dirStr) compiled vh
    catch e =>
      IO.eprintln s!"error: failed to write compiled outputs to '{dirStr}': {e}"
      return 1

    IO.println (
      s!"compiled {vh.info.target.name} onnx ({vh.info.taskStream.taskCount} tasks, nodes={sm.nodeCount}, " ++
      s!"fused_bn={sm.fusedBnCount}, fused_act={sm.fusedActCount}, fused_mm={sm.fusedMatmulCount}, " ++
      s!"elided={sm.elidedCount}, out=[{outS.n},{outS.c},{outS.h},{outS.w}]{multiOutNote}) to {dirStr}: " ++
      s!"hwx={vh.hwx.size}B kernel={compiled.kernelBytes}B " ++
      s!"scratch={compiled.scratchBytes}B l2_peak={compiled.l2PeakBytes}B"
    )
    return 0
  else
    if let some mode := dumpIrMode then
      for st in part.stages do
        if mode == "ane" || mode == "all" then
          IO.println s!"=== {st.name} AneIR (L2) ==="
          IO.println st.aneProgram.dumpAne
        if mode == "machine" || mode == "all" then
          IO.println s!"=== {st.name} MachineIR (L3) ==="
          IO.println st.compiled.machine.pretty

    match ← writePartitionedOutput dirStr target part with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (totalHwx, tasksStr) =>
      let chainPath := System.FilePath.mk dirStr / "chain.json"
      IO.println (
        s!"compiled {target.name} partitioned onnx (mode={partitionMode.name}, {part.stages.size} stages, " ++
        s!"tasks={tasksStr}, nodes={sm.nodeCount}, out=[{outS.n},{outS.c},{outS.h},{outS.w}]{multiOutNote}, " ++
        s!"total_hwx={totalHwx}B) to {dirStr} (chain={chainPath})"
      )
      return 0

end Vane.Cli
