module

public import Vane.VerifyChain
public import Vane.VerifyTileView
public import Vane.VerifiedHwx

public section

/-!
# Unified Single-Chain Sealed IR (`Vane.UnifiedChain`)

Unifies all three ANE execution topologies under one type-sealed `VerifiedUnifiedChain` certificate
and one unified `chain.json` v2 manifest format:
1. Single-HWX (1-stage DAG wrapped via `wrapSingleStagePartitioned`, root `program.hwx` + `manifest.json`)
2. Multi-stage `--partition` (K-stage DAG via `Vane.VerifyChain.VerifiedChain`)
3. 2D `--spatial-tile` (T-step spatial tile grid including all 6 view macros via
   `Vane.VerifyTileView.VerifiedTiledWithViews`)

Every stage/program HWX and its 4 host-built LOAD sections are also independently sealed via
`Vane.VerifiedHwx.sealHwxWithTarget` before a `VerifiedUnifiedChain` can be constructed.

For programs strictly outside the `MultiDagAneProgram` semantic fragment (`extractMultiDagAne? prog = none`,
e.g. unmodeled ops or >3 inputs), `HwxSealedChain` provides an explicitly tagged `"verification": "hwx_only"`
token carrying a kernel-checked `extractMultiDagAne? prog = none` witness plus per-stage `VerifiedHwx`
certificates. `sealCliChain` fails closed whenever `extractMultiDagAne? prog = some _`, and
`sealUnifiedSpatialTiled` is unconditionally fail-closed.

Outside the 5-module TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.UnifiedChain

open Vane.TaskStream
open Vane.Hwx
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifyChain
open Vane.VerifyTileView
open Vane.VerifiedHwx
open Vane.Spec

-- ============================================================================
-- 1. Canonical 1-Stage Partitioned Wrapper for Single-HWX Programs
-- ============================================================================

/-- Wrap a single compiled `AneProgram` into a canonical 1-stage `PartitionedProgram`
    (`stageIdx := 0`, `name := "stage_0"`, `inputRefs := #[.graphInput 0, ..., .graphInput (k-1)]`,
    with `slicedProgram := prog` and `aneProgram := finalAne`).
    When rendered as a 1-stage root chain in `chain.json` v2, stage 0 references root
    `"program.hwx"`, `"sections_dir": "."`, and `"manifest": "manifest.json"`. -/
def wrapSingleStagePartitioned
    (prog : AneProgram) (compiled : CompiledMachineProgram)
    (finalAne : AneProgram := prog) : Except String PartitionedProgram := do
  let chainInputs ← buildChainInputs prog
  let g := prog.graph
  if g.outputs.isEmpty then
    throw "unified-chain: single-stage program has 0 outputs"
  let meta? := (buildDagMeta prog).toOption
  let mut outInfos : Array StageOutputInfo := Array.mkEmpty g.outputs.size
  let mut chainOuts : Array ChainOutputRef := Array.mkEmpty g.outputs.size
  for oi in [:g.outputs.size] do
    let ov := g.outputs[oi]!
    let sh : Shape4D ←
      match compiled.machine.outputs[oi]? with
      | some slot => pure slot.shape
      | none =>
        match meta?.bind (fun m => (m.vidShape.find? fun p => p.1 == ov).map Prod.snd) with
        | some s => pure s
        | none => throw s!"unified-chain: missing shape for output[{oi}] (%{ov})"
    let rawNm := prog.outputNames.getD oi ""
    let nm :=
      if !rawNm.isEmpty then rawNm
      else match compiled.machine.outputs[oi]? with
        | some slot =>
          if !slot.name.isEmpty then slot.name
          else if g.outputs.size == 1 then "y" else s!"y{oi}"
        | none => if g.outputs.size == 1 then "y" else s!"y{oi}"
    outInfos := outInfos.push { vid := ov, name := nm, shape := sh }
    chainOuts := chainOuts.push {
      name := nm
      stageIdx := 0
      stageName := "stage_0"
      outputIdx := oi
    }
  let inRefs := (Array.range g.inputs.size).map StageInputRef.graphInput
  let st : CompiledStage := {
    stageIdx := 0
    name := "stage_0"
    startIdx := 0
    endIdx := g.nodes.size
    slicedProgram := prog
    aneProgram := finalAne
    compiled := compiled
    inputRefs := inRefs
    outputs := outInfos
  }
  pure {
    target := g.target
    inputs := chainInputs
    stages := #[st]
    outputs := chainOuts
  }

-- ============================================================================
-- 2. Sealed `VerifiedUnifiedChain` & `HwxSealedChain` Certificates
-- ============================================================================

private def sealStageHwxArray (expectedTarget : Target) (stages : Array CompiledStage) :
    Except String (Array VerifiedHwx) := do
  let mut out : Array VerifiedHwx := Array.mkEmpty stages.size
  for st in stages do
    match sealHwxWithTarget expectedTarget st.compiled.hwx st.compiled.sections with
    | .ok vh => out := out.push vh
    | .error e => throw s!"stage '{st.name}' failed HWX/section sealing: {e}"
  pure out

private def sealTileProgHwxArray (expectedTarget : Target) (progs : Array CompiledTileProgram) :
    Except String (Array VerifiedHwx) := do
  let mut out : Array VerifiedHwx := Array.mkEmpty progs.size
  for p in progs do
    match sealHwxWithTarget expectedTarget p.compiled.hwx p.compiled.sections with
    | .ok vh => out := out.push vh
    | .error e => throw s!"tile program '{p.name}' failed HWX/section sealing: {e}"
  pure out

/-- Sealed semantic payload of a `VerifiedUnifiedChain`:
    - `.dag vc`: 1-stage single-HWX or K-stage `--partition` DAG (`Vane.VerifyChain.VerifiedChain`).
    - `.spatialTile vt`: T-step 2D spatial tile chain including view macros
      (`Vane.VerifyTileView.VerifiedTiledWithViews`). -/
inductive UnifiedChainKind where
  | dag (vc : VerifiedChain)
  | spatialTile (vt : VerifiedTiledWithViews)

/-- Sealed proof-carrying certificate unifying single-HWX (1-stage), `--partition` (K-stage DAG),
    and `--spatial-tile` (T-step 2D spatial tile) under a single verified chain IR.
    Its constructor `mk` is private so a `VerifiedUnifiedChain` can ONLY be constructed through
    `sealUnifiedSingle`, `sealUnifiedPartitioned`, or `sealUnifiedSpatialTiled`. -/
structure VerifiedUnifiedChain where
  private mk ::
  kind : UnifiedChainKind
  stageHwx : Array VerifiedHwx
  hwxSizeEq : match kind with
    | .dag vc => stageHwx.size = vc.part.stages.size
    | .spatialTile vt => stageHwx.size = vt.tiled.programs.size

/-- Seal a partitioned DAG (`1` stage or `K >= 2` stages) into a `VerifiedUnifiedChain` by passing
    full semantic translation validation (`verifyAndSealChain`) AND per-stage HWX/section sealing
    (`sealHwxWithTarget`). -/
def sealUnifiedPartitioned (prog : AneProgram) (part : PartitionedProgram) :
    Except String VerifiedUnifiedChain := do
  let vc ← verifyAndSealChain prog part
  let sealed ← sealStageHwxArray prog.graph.target vc.part.stages
  if hSz : sealed.size = vc.part.stages.size then
    pure (VerifiedUnifiedChain.mk (.dag vc) sealed hSz)
  else
    throw "unified-chain: internal error: sealed stage HWX count mismatch"

/-- Wrap a single compiled `AneProgram` into a canonical 1-stage `PartitionedProgram` and seal it
    into a `VerifiedUnifiedChain` via `verifyAndSealChain` + `sealHwxWithTarget`. -/
def sealUnifiedSingle
    (prog : AneProgram) (compiled : CompiledMachineProgram)
    (finalAne : AneProgram := prog) : Except String VerifiedUnifiedChain := do
  let part ← wrapSingleStagePartitioned prog compiled finalAne
  sealUnifiedPartitioned prog part

/-- Seal a 2D spatially tiled program (including all 6 spatial view macros) into a
    `VerifiedUnifiedChain` via `verifyAndSealTiledWithViews` + `sealHwxWithTarget`.
    Always fails closed: never falls back to `hwx_only`. -/
def sealUnifiedSpatialTiled (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String VerifiedUnifiedChain := do
  let vt ← verifyAndSealTiledWithViews prog tiled
  let sealed ← sealTileProgHwxArray prog.graph.target vt.tiled.programs
  if hSz : sealed.size = vt.tiled.programs.size then
    pure (VerifiedUnifiedChain.mk (.spatialTile vt) sealed hSz)
  else
    throw "unified-chain: internal error: sealed tile program HWX count mismatch"

/-- Explicitly tagged HWX-only sealed chain permitted ONLY when `extractMultiDagAne? prog = none`
    (unmodeled ops or >3 inputs). Every stage HWX and its 4 LOAD sections are still independently
    verified and sealed via `sealHwxWithTarget`. Constructor is private to `Vane.UnifiedChain`. -/
structure HwxSealedChain where
  private mk ::
  prog : AneProgram
  part : PartitionedProgram
  unmodeled : extractMultiDagAne? prog = none
  stageHwx : Array VerifiedHwx
  hwxSizeEq : stageHwx.size = part.stages.size

/-- Result of fail-closed CLI DAG chain sealing:
    - `.semantic uc`: full semantic verification (`VerifiedUnifiedChain`, `"verification": "semantic"`).
    - `.hwxOnly hc`: explicitly tagged HWX-only sealing (`HwxSealedChain`, `"verification": "hwx_only"`),
      permitted strictly when `extractMultiDagAne? prog = none`. -/
inductive CliSealedChain where
  | semantic (chain : VerifiedUnifiedChain)
  | hwxOnly (chain : HwxSealedChain)

/-- Fail-closed CLI DAG chain sealer:
    - Whenever `extractMultiDagAne? prog = some _`, MUST pass `sealUnifiedPartitioned`
      (`VerifyChain` + `sealHwxWithTarget`); NEVER falls back to `hwx_only` on failure.
    - Only when `extractMultiDagAne? prog = none` (unmodeled ops / >3 inputs) seals every stage
      HWX + LOAD sections via `sealHwxWithTarget` into an `HwxSealedChain`. -/
def sealCliChain (prog : AneProgram) (part : PartitionedProgram) :
    Except String CliSealedChain :=
  match hExt : extractMultiDagAne? prog with
  | some _ =>
    match sealUnifiedPartitioned prog part with
    | .ok uc => .ok (.semantic uc)
    | .error e => .error s!"semantic chain verification failed (fail-closed): {e}"
  | none => do
    if part.target != prog.graph.target then
      throw s!"hwx-only chain target mismatch: {part.target.name} != {prog.graph.target.name}"
    if part.stages.isEmpty then
      throw "hwx-only chain has 0 stages"
    let sealed ← sealStageHwxArray prog.graph.target part.stages
    if hSz : sealed.size = part.stages.size then
      pure (.hwxOnly (HwxSealedChain.mk prog part hExt sealed hSz))
    else
      throw "hwx-only chain: internal error: sealed stage HWX count mismatch"

/-- Fail-closed CLI single-HWX sealer: wraps into a canonical 1-stage `PartitionedProgram` and
    seals semantically via `sealUnifiedSingle` whenever `extractMultiDagAne? prog = some _`,
    falling back to `HwxSealedChain` (`hwx_only`) strictly when `extractMultiDagAne? prog = none`. -/
def sealCliSingle
    (prog : AneProgram) (compiled : CompiledMachineProgram)
    (finalAne : AneProgram := prog) : Except String CliSealedChain :=
  match extractMultiDagAne? prog with
  | some _ =>
    match sealUnifiedSingle prog compiled finalAne with
    | .ok uc => .ok (.semantic uc)
    | .error e => .error s!"semantic chain verification failed (fail-closed): {e}"
  | none => do
    let part ← wrapSingleStagePartitioned prog compiled finalAne
    sealCliChain prog part

-- ============================================================================
-- 3. Unified `chain.json` v2 Manifest Renderers (RFC 8259 Escaping)
-- ============================================================================

private def renderDagChainJsonV2 (part : PartitionedProgram) (verification : String) : String :=
  let isSingleRoot := part.stages.size == 1
  let inputItems := part.inputs.toList.map fun inp =>
    "    {\"name\": \"" ++ escapeJsonStr inp.name ++ "\", \"bytes\": " ++ toString inp.bytes ++ "}"
  let stageItems := part.stages.toList.map fun st =>
    let refItems := st.inputRefs.toList.map fun
      | .graphInput idx =>
        "        {\"from\": \"input\", \"index\": " ++ toString idx ++ "}"
      | .stageOutput srcStage srcOut =>
        "        {\"from\": \"stage\", \"stage\": \"stage_" ++ toString srcStage ++
        "\", \"output\": " ++ toString srcOut ++ "}"
    let stNm := escapeJsonStr st.name
    let hwxPath := if isSingleRoot then "program.hwx" else stNm ++ "/program.hwx"
    let secDir := if isSingleRoot then "." else stNm
    let manPath := if isSingleRoot then "manifest.json" else stNm ++ "/manifest.json"
    "    {\n" ++
    "      \"name\": \"" ++ stNm ++ "\",\n" ++
    "      \"hwx\": \"" ++ hwxPath ++ "\",\n" ++
    "      \"sections_dir\": \"" ++ secDir ++ "\",\n" ++
    "      \"manifest\": \"" ++ manPath ++ "\",\n" ++
    "      \"inputs\": [\n" ++
    String.intercalate ",\n" refItems ++ "\n" ++
    "      ]\n" ++
    "    }"
  let outputItems := part.outputs.toList.map fun o =>
    "    {\"name\": \"" ++ escapeJsonStr o.name ++
    "\", \"stage\": \"" ++ escapeJsonStr o.stageName ++
    "\", \"output\": " ++ toString o.outputIdx ++ "}"
  "{\n" ++
  "  \"version\": 2,\n" ++
  "  \"kind\": \"dag\",\n" ++
  "  \"verification\": \"" ++ escapeJsonStr verification ++ "\",\n" ++
  "  \"inputs\": [\n" ++
  String.intercalate ",\n" inputItems ++ "\n" ++
  "  ],\n" ++
  "  \"stages\": [\n" ++
  String.intercalate ",\n" stageItems ++ "\n" ++
  "  ],\n" ++
  "  \"outputs\": [\n" ++
  String.intercalate ",\n" outputItems ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderSpatialTileChainJsonV2 (tiled : SpatialTiledProgram) (verification : String) : String :=
  let renderSurface (m : TileSurfaceMeta) : String :=
    "{\"name\": \"" ++ escapeJsonStr m.name ++
    "\", \"c\": " ++ toString m.c ++
    ", \"h\": " ++ toString m.h ++
    ", \"w\": " ++ toString m.w ++
    ", \"row_stride\": " ++ toString m.rowStride ++ "}"
  let progItems := tiled.programs.toList.map fun p =>
    "    {\"name\": \"" ++ escapeJsonStr p.name ++
    "\", \"hwx\": \"" ++ escapeJsonStr p.hwxRelPath ++
    "\", \"sections_dir\": \"" ++ escapeJsonStr p.name ++
    "\", \"in_h\": " ++ toString p.inH ++
    ", \"in_w\": " ++ toString p.inW ++
    ", \"out_h\": " ++ toString p.outH ++
    ", \"out_w\": " ++ toString p.outW ++ "}"
  let tileItems := tiled.tiles.toList.map fun t =>
    "    {\"name\": \"" ++ escapeJsonStr t.name ++
    "\", \"program\": \"" ++ escapeJsonStr t.programName ++
    "\", \"in_y0\": " ++ toString t.inY0 ++
    ", \"in_x0\": " ++ toString t.inX0 ++
    ", \"crop_y\": " ++ toString t.cropY ++
    ", \"crop_x\": " ++ toString t.cropX ++
    ", \"out_y0\": " ++ toString t.outY0 ++
    ", \"out_x0\": " ++ toString t.outX0 ++
    ", \"out_h\": " ++ toString t.outH ++
    ", \"out_w\": " ++ toString t.outW ++ "}"
  "{\n" ++
  "  \"version\": 2,\n" ++
  "  \"kind\": \"spatial_tile\",\n" ++
  "  \"verification\": \"" ++ escapeJsonStr verification ++ "\",\n" ++
  "  \"input\": " ++ renderSurface tiled.input ++ ",\n" ++
  "  \"output\": " ++ renderSurface tiled.output ++ ",\n" ++
  "  \"border_mode\": \"" ++ escapeJsonStr tiled.borderMode ++ "\",\n" ++
  "  \"programs\": [\n" ++
  String.intercalate ",\n" progItems ++ "\n" ++
  "  ],\n" ++
  "  \"tiles\": [\n" ++
  String.intercalate ",\n" tileItems ++ "\n" ++
  "  ]\n" ++
  "}\n"

/-- Render unified `chain.json` v2 for a semantically verified `VerifiedUnifiedChain`
    (`"verification": "semantic"`, `"kind": "dag"` or `"spatial_tile"`). -/
def renderUnifiedChainJson (chain : VerifiedUnifiedChain) : String :=
  match chain.kind with
  | .dag vc => renderDagChainJsonV2 vc.part "semantic"
  | .spatialTile vt => renderSpatialTileChainJsonV2 vt.tiled "semantic"

/-- Render unified `chain.json` v2 for an explicitly tagged `HwxSealedChain`
    (`"verification": "hwx_only"`, `"kind": "dag"`). -/
def renderHwxSealedChainJson (chain : HwxSealedChain) : String :=
  renderDagChainJsonV2 chain.part "hwx_only"

end Vane.UnifiedChain
