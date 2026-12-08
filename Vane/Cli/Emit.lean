module

public import Vane.UnifiedChain
import Vane.Cli.Common

public section

namespace Vane.Cli

open Vane.Sections
open Vane.Graph
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifiedHwx
open Vane.UnifiedChain

private def writeBundleFiles
    (dir : System.FilePath) (hwx : ByteArray) (secs : LoadSections)
    (manifest : String) (lutBytes? : Option ByteArray := none) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "program.hwx") hwx
  IO.FS.writeBinFile (dir / "generic.bin") secs.generic
  IO.FS.writeBinFile (dir / "operation.bin") secs.operation
  IO.FS.writeBinFile (dir / "procedure.bin") secs.procedure
  IO.FS.writeBinFile (dir / "text-properties.bin") secs.textProperties
  if let some lutBs := lutBytes? then
    IO.FS.writeBinFile (dir / "lut.bin") lutBs
  IO.FS.writeFile (dir / "manifest.json") manifest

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

private def writeDagChainBundle
    (dir : System.FilePath) (part : PartitionedProgram)
    (stageHwx : Array VerifiedHwx) (hSz : stageHwx.size = part.stages.size)
    (chainJson : String) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let isSingleRoot := part.stages.size == 1
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty part.stages.size
  for hi : i in [:part.stages.size] do
    let st := part.stages[i]'hi.2.1
    let vh := stageHwx[i]'(hSz.symm ▸ hi.2.1)
    let stCompiled := compiledMachineToGraph st.compiled (some st.aneProgram)
    let stDir := if isSingleRoot then dir else dir / st.name
    writeBundleFiles stDir vh.hwx vh.sections (renderGraphManifestJson stCompiled vh) none
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

private def writeSpatialTiledBundle
    (dir : System.FilePath) (tiled : SpatialTiledProgram)
    (progHwx : Array VerifiedHwx) (hSz : progHwx.size = tiled.programs.size)
    (chainJson : String) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty tiled.programs.size
  for hi : i in [:tiled.programs.size] do
    let p := tiled.programs[i]'hi.2.1
    let vh := progHwx[i]'(hSz.symm ▸ hi.2.1)
    let pCompiled := compiledMachineToGraph p.compiled (some p.aneProgram)
    writeBundleFiles (dir / p.name) vh.hwx vh.sections (renderGraphManifestJson pCompiled vh) none
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

/-- Sanctioned disk writer for compiled single-op HWX bundles. Accepts only a sealed `VerifiedHwx`
    token and writes `program.hwx`, the four LOAD section binaries, optional `lut.bin`, and
    `manifest.json` strictly from `vh.hwx` and `vh.sections`. -/
def writeVerifiedHwxBundle
    (dir : System.FilePath) (vh : VerifiedHwx) (manifest : String)
    (lutBytes? : Option ByteArray := none) : IO Unit :=
  writeBundleFiles dir vh.hwx vh.sections manifest lutBytes?

/-- Sanctioned disk writer for synthetic demo HWX bundles (`emit-demo`). Accepts only a
    sealed `VerifiedDemoHwx` token, statically separated from compiled `VerifiedHwx` bundles. -/
def writeVerifiedDemoBundle
    (dir : System.FilePath) (vd : VerifiedDemoHwx) (manifest : String) : IO Unit :=
  writeBundleFiles dir vd.hwx vd.sections manifest none

/-- Sanctioned disk writer for semantically verified unified chains (single-HWX 1-stage,
    multi-stage `--partition` DAG, or 2D `--spatial-tile`). Writes all stage/program HWX bundles,
    4 LOAD sections, per-stage `manifest.json`, and unified `chain.json` v2 (`"verification": "semantic"`). -/
def writeVerifiedUnifiedChain
    (dir : System.FilePath) (chain : VerifiedUnifiedChain) : IO (Nat × String) :=
  let hSz := chain.hwxSizeEq
  match hK : chain.kind with
  | .dag vc =>
    writeDagChainBundle dir vc.part chain.stageHwx (by simpa [hK] using hSz) (renderUnifiedChainJson chain)
  | .spatialTile vt =>
    writeSpatialTiledBundle dir vt.tiled chain.stageHwx (by simpa [hK] using hSz) (renderUnifiedChainJson chain)

/-- Sanctioned disk writer for explicitly tagged `"verification": "hwx_only"` chains (permitted
    strictly when `extractMultiDagAne? prog = none`). Every stage HWX + 4 LOAD sections are
    still sealed via `VerifiedHwx`. -/
def writeHwxSealedChain
    (dir : System.FilePath) (chain : HwxSealedChain) : IO (Nat × String) :=
  writeDagChainBundle dir chain.part chain.stageHwx chain.hwxSizeEq (renderHwxSealedChainJson chain)

end Vane.Cli
