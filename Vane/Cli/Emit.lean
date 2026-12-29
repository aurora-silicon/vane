module

public import Vane.Elf.Elf64Emit
public import Vane.Elf.LlmServerEmit

public section

namespace Vane.Cli

open Vane.Hwx
open Vane.Machine
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifiedHwx
open Vane.UnifiedChain

private def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def escapeJsonString (s : String) : String :=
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

private def renderSurfacesJson (surfaces : Array ValidatedSurface) : String :=
  let surfaceItems := surfaces.toList.map fun s =>
    "    {\n" ++
    s!"      \"short_name\": \"{escapeJsonString s.shortName}\",\n" ++
    s!"      \"symbol_name\": \"{escapeJsonString s.symbolName}\",\n" ++
    s!"      \"direction\": \"{s.direction.name}\",\n" ++
    s!"      \"shape\": [{s.n.toNat}, {s.channels.toNat}, {s.height}, {s.width}],\n" ++
    s!"      \"strides\": [{s.batchStride.toNat}, {s.planeStride}, {s.rowStride}],\n" ++
    s!"      \"span\": {s.span},\n" ++
    s!"      \"section_size\": {s.sect.size},\n" ++
    s!"      \"alloc_size\": {s.vmSize}\n" ++
    "    }"
  String.intercalate ",\n" surfaceItems

private def writeBundleFiles
    (dir : System.FilePath) (vh : VerifiedHwx) (manifest : String)
    (emitSections : Bool := false) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "program.hwx") vh.hwx
  IO.FS.writeFile (dir / "manifest.json") manifest
  if emitSections then
    IO.FS.writeBinFile (dir / "generic.bin") vh.sections.generic
    IO.FS.writeBinFile (dir / "operation.bin") vh.sections.operation
    IO.FS.writeBinFile (dir / "procedure.bin") vh.sections.procedure
    IO.FS.writeBinFile (dir / "text-properties.bin") vh.sections.textProperties

private def storagePlacementNameAux (bufs : Array BufferStorage) : Nat → Nat → String
  | 0, _ => "dram"
  | fuel + 1, bufId =>
    match bufs[bufId]? with
    | some (.surface _ _ _ _ _) => "surface"
    | some (.l2 _ _ _) => "l2"
    | some (.dramScratch _ _ _) => "dram"
    | some (.subview parent _ _ _) => storagePlacementNameAux bufs fuel parent
    | none => "dram"

private def storagePlacementName (mp : MachineProgram) (bufId : Nat) : String :=
  storagePlacementNameAux mp.buffers (mp.buffers.size + 1) bufId

private def renderStageManifestJson
    (cm : CompiledMachineProgram) (ane : AneProgram) (vh : VerifiedHwx)
    (requiresNonNaNInputs requiresNeNormInputs : Bool)
    (verLabel : ChainVerificationLabel) : String :=
  let info := vh.info
  let mp := cm.machine
  let nodeItems := mp.tasks.toList.map fun mt =>
    let engStr := match mt.engine with | .ne => "ne" | .pe => "pe"
    let placeStr := storagePlacementName mp mt.output
    "    {\n" ++
    s!"      \"id\": \"{escapeJsonString mt.name}\",\n" ++
    s!"      \"task_id\": {mt.id},\n" ++
    s!"      \"engine\": \"{engStr}\",\n" ++
    s!"      \"op\": \"{escapeJsonString mt.opKind}\",\n" ++
    s!"      \"shape\": [1, {mt.outShape.c}, {mt.outShape.h}, {mt.outShape.w}],\n" ++
    s!"      \"out_placement\": \"{placeStr}\",\n" ++
    s!"      \"direct\": {if mt.tilePlan.direct then "true" else "false"},\n" ++
    s!"      \"l2_use_bytes\": {mt.tilePlan.l2Peak}\n" ++
    "    }"
  let outSlotItems : List String :=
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
  s!"  \"kernel_bytes\": {mp.kernelBytes},\n" ++
  s!"  \"scratch_bytes\": {mp.scratchBytes},\n" ++
  s!"  \"l2_peak_bytes\": {mp.l2PeakBytes},\n" ++
  s!"  \"strip_count\": {mp.stripCount},\n" ++
  s!"  \"strip_height\": {mp.stripHeight},\n" ++
  s!"  \"strip_axis\": {ane.stripAxis},\n" ++
  s!"  \"requires_non_nan_inputs\": {if requiresNonNaNInputs then "true" else "false"},\n" ++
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
    (verLabel : ChainVerificationLabel) (emitSections : Bool) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let isSingleRoot := part.stages.size == 1
  let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
  let reqNeNorm := unifiedChainRequiresNeNormInputs chain
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty part.stages.size
  for hi : i in [:part.stages.size] do
    let st := part.stages[i]'hi.2.1
    let vh := stageHwx[i]'(hSz.symm ▸ hi.2.1)
    let stReqNeNorm :=
      reqNeNorm ||
      ((Vane.Spec.extractMultiDagAne? st.slicedProgram).map (·.needsInputNeNorm) |>.getD true)
    let manifestJson := renderStageManifestJson st.compiled st.aneProgram vh reqNonNaN stReqNeNorm verLabel
    let stDir := if isSingleRoot then dir else dir / st.name
    writeBundleFiles stDir vh manifestJson emitSections
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  if !part.constantsBlob.isEmpty then
    IO.FS.writeBinFile (dir / "constants.bin") part.constantsBlob
  let chainJson := renderUnifiedChainJson chain verLabel
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

private def writeSpatialTiledBundle
    (dir : System.FilePath) (chain : VerifiedUnifiedChain) (tiled : SpatialTiledProgram)
    (progHwx : Array VerifiedHwx) (hSz : progHwx.size = tiled.programs.size)
    (verLabel : ChainVerificationLabel) (emitSections : Bool) : IO (Nat × String) := do
  IO.FS.createDirAll dir
  let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
  let reqNeNorm := unifiedChainRequiresNeNormInputs chain
  let mut totalHwx : Nat := 0
  let mut taskCounts : Array Nat := Array.mkEmpty tiled.programs.size
  for hi : i in [:tiled.programs.size] do
    let p := tiled.programs[i]'hi.2.1
    let vh := progHwx[i]'(hSz.symm ▸ hi.2.1)
    let manifestJson := renderStageManifestJson p.compiled p.aneProgram vh reqNonNaN reqNeNorm verLabel
    writeBundleFiles (dir / p.name) vh manifestJson emitSections
    totalHwx := totalHwx + vh.hwx.size
    taskCounts := taskCounts.push vh.info.taskStream.taskCount
  let chainJson := renderUnifiedChainJson chain verLabel
  IO.FS.writeFile (dir / "chain.json") chainJson
  let tasksStr := "[" ++ String.intercalate ", " (taskCounts.toList.map toString) ++ "]"
  pure (totalHwx, tasksStr)

/-- Sole sanctioned disk writer for semantically verified unified chains (single-HWX 1-stage,
    multi-stage `--partition` DAG, or 2D `--spatial-tile`). Writes all stage/program HWX files
    strictly from `chain.stageHwx`, per-stage `manifest.json`, and unified `chain.json` v2.
    When `emitSections` is `true`, also writes each stage's sealed ABI v3 LOAD section files
    (`generic.bin`, `operation.bin`, `procedure.bin`, `text-properties.bin`) from `vh.sections`. -/
def writeVerifiedUnifiedChain
    (dir : System.FilePath) (chain : VerifiedUnifiedChain)
    (verLabel : ChainVerificationLabel := .semantic)
    (emitSections : Bool := false) : IO (Nat × String) :=
  let hSz := chain.hwxSizeEq
  match hK : chain.kind with
  | .dag vc =>
    writeDagChainBundle dir chain vc.part chain.stageHwx (by simpa [hK] using hSz) verLabel emitSections
  | .spatialTile vt =>
    writeSpatialTiledBundle dir chain vt.tiled chain.stageHwx (by simpa [hK] using hSz) verLabel emitSections

/-- Sole sanctioned disk writer for semantically verified standalone static `aarch64-linux`
    ELF64 binaries (`Vane.Elf.VerifiedElf`). Writes `elf.bytes` to `path` and sets POSIX
    executable permissions (`0o755`), returning `.ok elf.bytes.size` or `.error msg`. -/
def writeVerifiedElf (path : System.FilePath) (elf : Vane.Elf.VerifiedElf) :
    IO (Except String Nat) := do
  try
    if let some parent := path.parent then
      if parent.toString != "" then
        IO.FS.createDirAll parent
    IO.FS.writeBinFile path elf.bytes
    let rx : IO.AccessRight := { read := true, execution := true }
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights path { user := rwx, group := rx, other := rx }
    pure (.ok elf.bytes.size)
  catch e =>
    pure (.error s!"failed to write verified ELF to '{path}': {e}")

/-- Sole sanctioned disk writer for semantically verified persistent multi-slot LLM `VaneServer`
    static `aarch64-linux` ELF64 executables and their 16 KiB-padded external weights bundles
    (`Vane.Elf.VerifiedLlmServerElf`). Writes `elfPath` with `0o755` and `bundlePath` with `0o644`. -/
def writeVerifiedLlmServer
    (elfPath bundlePath : System.FilePath) (srv : Vane.Elf.VerifiedLlmServerElf) : IO Unit := do
  if let some parent := elfPath.parent then
    if parent.toString != "" then
      IO.FS.createDirAll parent
  if let some parent := bundlePath.parent then
    if parent.toString != "" then
      IO.FS.createDirAll parent
  IO.FS.writeBinFile elfPath srv.elfBytes
  let rx : IO.AccessRight := { read := true, execution := true }
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights elfPath { user := rwx, group := rx, other := rx }
  IO.FS.writeBinFile bundlePath srv.compiled.bundleBytes
  let rOnly : IO.AccessRight := { read := true }
  let rw : IO.AccessRight := { read := true, write := true }
  IO.setAccessRights bundlePath { user := rw, group := rOnly, other := rOnly }

end Vane.Cli
