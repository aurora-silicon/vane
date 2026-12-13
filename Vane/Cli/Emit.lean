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
    (dir : System.FilePath) (hwx : ByteArray)
    (manifest : String) (lutBytes? : Option ByteArray := none) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "program.hwx") hwx
  if let some lutBs := lutBytes? then
    IO.FS.writeBinFile (dir / "lut.bin") lutBs
  IO.FS.writeFile (dir / "manifest.json") manifest

private def renderGraphManifestJson
    (compiled : CompiledGraph) (vh : VerifiedHwx)
    (requiresNeNormInputs : Bool := false)
    (verLabel : ChainVerificationLabel := .semantic) : String :=
  let info := vh.info
  let nodeItems := compiled.nodes.toList.map fun nd =>
    let engStr := match nd.engine with | .ne => "ne" | .pe => "pe"
    "    {\n" ++
    s!"      \"id\": \"{escapeJsonStr nd.id}\",\n" ++
    s!"      \"task_id\": {nd.taskId},\n" ++
    s!"      \"engine\": \"{engStr}\",\n" ++
    s!"      \"op\": \"{escapeJsonStr nd.opKind}\",\n" ++
    s!"      \"shape\": [1, {nd.outDims.c}, {nd.outDims.h}, {nd.outDims.w}],\n" ++
    s!"      \"out_placement\": \"{nd.outLocation.placementName}\",\n" ++
    s!"      \"direct\": {if nd.direct then "true" else "false"},\n" ++
    s!"      \"l2_use_bytes\": {nd.l2UseBytes}\n" ++
    "    }"
  let outSlotItems : List String := match compiled.machineProgram with
    | some mp =>
      mp.outputs.toList.map fun o =>
        "    {\n" ++
        s!"      \"name\": \"{escapeJsonStr o.name}\",\n" ++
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
  s!"  \"verification\": \"{verLabel.tag}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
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
  s!"  \"requires_ne_norm_inputs\": {if requiresNeNormInputs then "true" else "false"},\n" ++
  outputsField ++
  "  \"nodes\": [\n" ++
  String.intercalate ",\n" nodeItems ++ "\n" ++
  "  ],\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def writeDagChainBundle
    (dir : System.FilePath) (chain : VerifiedUnifiedChain) (part : PartitionedProgram)
    (stageHwx : Array VerifiedHwx) (hSz : stageHwx.size = part.stages.size)
    (verLabel : ChainVerificationLabel) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let isSingleRoot := part.stages.size == 1
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty part.stages.size
  for hi : i in [:part.stages.size] do
    let st := part.stages[i]'hi.2.1
    let vh := stageHwx[i]'(hSz.symm ▸ hi.2.1)
    let stCompiled := compiledMachineToGraph st.compiled (some st.aneProgram)
    let stReqNeNorm :=
      (Vane.Spec.extractMultiDagAne? st.slicedProgram).map (·.needsInputNeNorm) |>.getD true
    let manifestJson := renderGraphManifestJson stCompiled vh stReqNeNorm verLabel
    let stDir := if isSingleRoot then dir else dir / st.name
    writeBundleFiles stDir vh.hwx manifestJson none
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  let chainJson := renderUnifiedChainJson chain verLabel
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

private def writeSpatialTiledBundle
    (dir : System.FilePath) (chain : VerifiedUnifiedChain) (tiled : SpatialTiledProgram)
    (progHwx : Array VerifiedHwx) (hSz : progHwx.size = tiled.programs.size)
    (verLabel : ChainVerificationLabel) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let reqNeNorm := unifiedChainRequiresNeNormInputs chain
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty tiled.programs.size
  for hi : i in [:tiled.programs.size] do
    let p := tiled.programs[i]'hi.2.1
    let vh := progHwx[i]'(hSz.symm ▸ hi.2.1)
    let pCompiled := compiledMachineToGraph p.compiled (some p.aneProgram)
    let manifestJson := renderGraphManifestJson pCompiled vh reqNeNorm verLabel
    writeBundleFiles (dir / p.name) vh.hwx manifestJson none
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  let chainJson := renderUnifiedChainJson chain verLabel
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

/-- Sanctioned disk writer for compiled single-op HWX bundles. Accepts only a semantically
    verified `VerifiedUnifiedChain` certificate (carrying both formal translation validation
    and `VerifiedHwx` sealing) and writes `program.hwx`, optional `lut.bin`, and `manifest.json`
    strictly from `uc.stageHwx[0]`. -/
def writeVerifiedHwxBundle
    (dir : System.FilePath) (uc : VerifiedUnifiedChain) (manifest : String)
    (lutBytes? : Option ByteArray := none) : IO Unit := do
  let some vh := uc.stageHwx[0]?
    | throw (IO.userError "writeVerifiedHwxBundle: empty VerifiedUnifiedChain")
  writeBundleFiles dir vh.hwx manifest lutBytes?

/-- Sanctioned disk writer for semantically verified unified chains (single-HWX 1-stage,
    multi-stage `--partition` DAG, or 2D `--spatial-tile`). Writes all stage/program HWX files,
    per-stage `manifest.json`, and unified `chain.json` v2 (`"verification": "semantic"` or
    `"semantic_post_ptq"`). -/
def writeVerifiedUnifiedChain
    (dir : System.FilePath) (chain : VerifiedUnifiedChain)
    (verLabel : ChainVerificationLabel := .semantic) : IO (Nat × String) :=
  let hSz := chain.hwxSizeEq
  match hK : chain.kind with
  | .dag vc =>
    writeDagChainBundle dir chain vc.part chain.stageHwx (by simpa [hK] using hSz) verLabel
  | .spatialTile vt =>
    writeSpatialTiledBundle dir chain vt.tiled chain.stageHwx (by simpa [hK] using hSz) verLabel

end Vane.Cli
