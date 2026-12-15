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
All CLI compilation paths (`compile-graph`, `compile-onnx`, and single-op `compile-*`) fail closed
if a `VerifiedUnifiedChain` cannot be constructed (there is no `hwx_only` fallback).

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
    `"program.hwx"` and `"manifest": "manifest.json"`. -/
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
  let rtCount := (runtimeGraphInputs prog).size
  let baseRefs ← packStageRuntimeInputRefs prog ((Array.range rtCount).map StageInputLeafRef.graphInput)
  let cb := compiled.machine.staticConstBytes
  let inRefs := if cb.isEmpty then baseRefs else baseRefs.push (.staticConst 0 cb.size)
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
    constantsBlob := cb
  }

-- ============================================================================
-- 2. Sealed `VerifiedUnifiedChain` Certificate
-- ============================================================================

/-- Sealed semantic payload of a `VerifiedUnifiedChain`:
    - `.dag vc`: 1-stage single-HWX or K-stage `--partition` DAG (`Vane.VerifyChain.VerifiedChain`).
    - `.spatialTile vt`: T-step 2D spatial tile chain including view macros
      (`Vane.VerifyTileView.VerifiedTiledWithViews`). -/
inductive UnifiedChainKind where
  | dag (vc : VerifiedChain)
  | spatialTile (vt : VerifiedTiledWithViews)

/-- Expected target of `kind`. -/
def UnifiedChainKind.target : UnifiedChainKind → Target
  | .dag vc => vc.prog.graph.target
  | .spatialTile vt => vt.prog.graph.target

/-- Expected compiled HWX bytes for program/stage slot `i` of `kind`. -/
def unifiedChainKindSlotHwx? (kind : UnifiedChainKind) (i : Nat) : Option ByteArray :=
  match kind with
  | .dag vc => (vc.part.stages[i]?).map fun st => st.compiled.hwx
  | .spatialTile vt => (vt.tiled.programs[i]?).map fun p => p.compiled.hwx

private def sealStageHwxArrayAux
    (expectedTarget : Target) (stages : Array CompiledStage)
    (idx : Nat) (hIdx : idx ≤ stages.size) (acc : Array VerifiedHwx)
    (hLen : acc.size = idx)
    (hInv : ∀ (j : Nat) (hj : j < acc.size) (hjs : j < stages.size),
      acc[j].hwx = stages[j].compiled.hwx ∧
      sealHwxWithTarget expectedTarget acc[j].hwx acc[j].sections = .ok acc[j]) :
    Except String { arr : Array VerifiedHwx //
      arr.size = stages.size ∧
      ∀ (j : Nat) (hj : j < arr.size) (hjs : j < stages.size),
        arr[j].hwx = stages[j].compiled.hwx ∧
        sealHwxWithTarget expectedTarget arr[j].hwx arr[j].sections = .ok arr[j] } :=
  if hLt : idx < stages.size then
    let st := stages[idx]
    match hSeal : sealHwxWithTarget expectedTarget st.compiled.hwx st.compiled.sections with
    | .error e => .error s!"stage '{st.name}' failed HWX/section sealing: {e}"
    | .ok vh =>
      have hPres := sealHwxWithTarget_hwx_sections hSeal
      sealStageHwxArrayAux expectedTarget stages (idx + 1) (by omega) (acc.push vh)
        (by simp [hLen])
        (fun j hj hjs => by
          rw [Array.size_push] at hj
          by_cases hLast : j = acc.size
          · subst hLast
            simp only [Array.getElem_push_eq]
            refine ⟨by simpa [hLen, st] using hPres.1, ?_⟩
            rw [hPres.1, hPres.2]
            exact hSeal
          · have hj' : j < acc.size := by omega
            simp only [Array.getElem_push_lt hj']
            exact hInv j hj' hjs)
  else
    .ok ⟨acc, by omega, hInv⟩
termination_by stages.size - idx

private def sealTileProgHwxArrayAux
    (expectedTarget : Target) (progs : Array CompiledTileProgram)
    (idx : Nat) (hIdx : idx ≤ progs.size) (acc : Array VerifiedHwx)
    (hLen : acc.size = idx)
    (hInv : ∀ (j : Nat) (hj : j < acc.size) (hjp : j < progs.size),
      acc[j].hwx = progs[j].compiled.hwx ∧
      sealHwxWithTarget expectedTarget acc[j].hwx acc[j].sections = .ok acc[j]) :
    Except String { arr : Array VerifiedHwx //
      arr.size = progs.size ∧
      ∀ (j : Nat) (hj : j < arr.size) (hjp : j < progs.size),
        arr[j].hwx = progs[j].compiled.hwx ∧
        sealHwxWithTarget expectedTarget arr[j].hwx arr[j].sections = .ok arr[j] } :=
  if hLt : idx < progs.size then
    let p := progs[idx]
    match hSeal : sealHwxWithTarget expectedTarget p.compiled.hwx p.compiled.sections with
    | .error e => .error s!"tile program '{p.name}' failed HWX/section sealing: {e}"
    | .ok vh =>
      have hPres := sealHwxWithTarget_hwx_sections hSeal
      sealTileProgHwxArrayAux expectedTarget progs (idx + 1) (by omega) (acc.push vh)
        (by simp [hLen])
        (fun j hj hjp => by
          rw [Array.size_push] at hj
          by_cases hLast : j = acc.size
          · subst hLast
            simp only [Array.getElem_push_eq]
            refine ⟨by simpa [hLen, p] using hPres.1, ?_⟩
            rw [hPres.1, hPres.2]
            exact hSeal
          · have hj' : j < acc.size := by omega
            simp only [Array.getElem_push_lt hj']
            exact hInv j hj' hjp)
  else
    .ok ⟨acc, by omega, hInv⟩
termination_by progs.size - idx

/-- Sealed proof-carrying certificate unifying single-HWX (1-stage), `--partition` (K-stage DAG),
    and `--spatial-tile` (T-step 2D spatial tile) under a single verified chain IR.
    Its constructor `mk` is private so a `VerifiedUnifiedChain` can ONLY be constructed through
    `sealUnifiedSingle`, `sealUnifiedPartitioned`, or `sealUnifiedSpatialTiled`.

    In addition to `hwxSizeEq`, `stageHwxEq` ties every `stageHwx[i].hwx` byte-for-byte to
    `unifiedChainKindSlotHwx? kind i` (so emitted HWX bytes cannot diverge from the verified
    `kind`), and `stageHwxSealed` witnesses that every `stageHwx[i]` passed `sealHwxWithTarget`. -/
structure VerifiedUnifiedChain where
  private mk ::
  kind : UnifiedChainKind
  stageHwx : Array VerifiedHwx
  hwxSizeEq : match kind with
    | .dag vc => stageHwx.size = vc.part.stages.size
    | .spatialTile vt => stageHwx.size = vt.tiled.programs.size
  stageHwxEq : ∀ (i : Nat) (hi : i < stageHwx.size),
    unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx
  stageHwxSealed : ∀ (i : Nat) (hi : i < stageHwx.size),
    sealHwxWithTarget kind.target stageHwx[i].hwx stageHwx[i].sections = .ok stageHwx[i]

/-- Seal a partitioned DAG (`1` stage or `K >= 2` stages) into a `VerifiedUnifiedChain` by passing
    full semantic translation validation (`verifyAndSealChain`) AND per-stage HWX/section sealing
    (`sealHwxWithTarget`). -/
def sealUnifiedPartitioned (prog : AneProgram) (part : PartitionedProgram) :
    Except String VerifiedUnifiedChain :=
  if (extractMultiDagAne? prog).isNone then
    .error "unified-chain: program is outside the formally verified MultiDagAneProgram fragment (fail-closed)"
  else
    match hVc : verifyAndSealChain prog part with
    | .error e => .error e
    | .ok vc =>
      match sealStageHwxArrayAux vc.prog.graph.target vc.part.stages 0 (Nat.zero_le _)
          (Array.mkEmpty vc.part.stages.size) (by simp) (fun j hj _ => by simp at hj) with
      | .error e => .error e
      | .ok ⟨sealed, hProp⟩ =>
        .ok (VerifiedUnifiedChain.mk (.dag vc) sealed hProp.1
          (fun i hi => by
            have hLt : i < vc.part.stages.size := hProp.1 ▸ hi
            simp only [unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hLt, Option.map_some]
            exact congrArg some (hProp.2 i hi hLt).1.symm)
          (fun i hi => (hProp.2 i hi (hProp.1 ▸ hi)).2))

/-- Wrap a single compiled `AneProgram` into a canonical 1-stage `PartitionedProgram` and seal it
    into a `VerifiedUnifiedChain` via `verifyAndSealChain` + `sealHwxWithTarget`. -/
def sealUnifiedSingle
    (prog : AneProgram) (compiled : CompiledMachineProgram)
    (finalAne : AneProgram := prog) : Except String VerifiedUnifiedChain := do
  let part ← wrapSingleStagePartitioned prog compiled finalAne
  sealUnifiedPartitioned prog part

/-- `true` iff `s` is a safe single path component for on-disk bundle subdirectories
    (non-empty, not `.` or `..`, and contains no path separators or NUL). -/
private def isSafeBundleComponent (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." &&
  !(s.any fun c => c == '/' || c == '\\' || c.toNat == 0)

/-- Seal a 2D spatially tiled program (including all 6 spatial view macros) into a
    `VerifiedUnifiedChain` via `verifyAndSealTiledWithViews` + `sealHwxWithTarget`.
    Always fails closed. -/
def sealUnifiedSpatialTiled (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String VerifiedUnifiedChain :=
  match verifyAndSealTiledWithViews prog tiled with
  | .error e => .error e
  | .ok vt =>
    if !(vt.tiled.programs.all fun p =>
        isSafeBundleComponent p.name && p.hwxRelPath == p.name ++ "/program.hwx") then
      .error "unified-chain: spatial tile program has unsafe name or mismatched hwxRelPath"
    else
      match sealTileProgHwxArrayAux vt.prog.graph.target vt.tiled.programs 0 (Nat.zero_le _)
          (Array.mkEmpty vt.tiled.programs.size) (by simp) (fun j hj _ => by simp at hj) with
      | .error e => .error e
      | .ok ⟨sealed, hProp⟩ =>
        .ok (VerifiedUnifiedChain.mk (.spatialTile vt) sealed hProp.1
          (fun i hi => by
            have hLt : i < vt.tiled.programs.size := hProp.1 ▸ hi
            simp only [unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hLt, Option.map_some]
            exact congrArg some (hProp.2 i hi hLt).1.symm)
          (fun i hi => (hProp.2 i hi (hProp.1 ▸ hi)).2))

-- ============================================================================
-- 3. Verification Metadata Helpers
-- ============================================================================

/-- Closed verification label for `chain.json` v2 emitted from a sealed `VerifiedUnifiedChain`:
    - `.semantic`: exact source semantics (`"semantic"`).
    - `.semanticPostPtq`: exact semantics of the post-PTQ CoreIR graph after lossy
      post-training weight quantization (`"semantic_post_ptq"`). -/
inductive ChainVerificationLabel where
  | semantic
  | semanticPostPtq
  deriving Repr, BEq, DecidableEq

def ChainVerificationLabel.tag : ChainVerificationLabel → String
  | .semantic => "semantic"
  | .semanticPostPtq => "semantic_post_ptq"

/-- `true` iff `prog` executes at least one Neural Engine op that applies hardware `neNorm`
    (mapping `NaN → ±Inf`), requiring non-NaN inputs to match IEEE-754 ONNX semantics. -/
def aneProgHasNeNormOp (prog : AneProgram) : Bool :=
  prog.graph.nodes.any fun nd =>
    match nd.op with
    | .neAct .. | .neConv .. | .neMatmul .. | .dmaView .. => true
    | .pe .. => false

/-- `true` iff any HWX program executed by `chain` requires non-NaN whole-graph inputs
    (either due to sequence W-stripping `stripAxis = 3` or due to an NE op applying `neNorm`). -/
def unifiedChainRequiresNonNaNInputs (chain : VerifiedUnifiedChain) : Bool :=
  match chain.kind with
  | .dag vc => chainHasWStrip vc.part || aneProgHasNeNormOp vc.prog
  | .spatialTile vt =>
    aneProgHasNeNormOp vt.prog ||
    vt.tiled.programs.any fun p => p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1

/-- `true` iff `chain` requires `neNorm`-normalized whole-graph inputs (no NaN, no `-0.0`). -/
def unifiedChainRequiresNeNormInputs (chain : VerifiedUnifiedChain) : Bool :=
  match chain.kind with
  | .dag vc => chainNeedsInputNeNorm vc.part
  | .spatialTile vt =>
    match extractMultiDagAne? vt.prog with
    | some desc => desc.needsInputNeNorm
    | none => true

-- ============================================================================
-- 4. Unified `chain.json` v2 Manifest Renderers (Pinned RFC 8259 Escaping)
-- ============================================================================

private def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Pinned RFC 8259 JSON string escaper local to `Vane.UnifiedChain` so `chain.json`
    emission never delegates to unpinned backend modules. -/
private def escapeJsonStrLocal (s : String) : String :=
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

private def renderDagChainJsonV2
    (part : PartitionedProgram)
    (verification : String) (reqNonNaN reqNeNorm : Bool) : String :=
  let isSingleRoot := part.stages.size == 1
  let inputItems := part.inputs.toList.map fun inp =>
    "    {\"name\": \"" ++ escapeJsonStrLocal inp.name ++ "\", \"bytes\": " ++ toString inp.bytes ++ "}"
  let renderPackedSlot (sl : StageInputSlot) : String :=
    match sl.src with
    | .graphInput gi =>
      "{\"from\": \"input\", \"index\": " ++ toString gi ++
      ", \"dst_offset\": " ++ toString sl.offsetBytes ++
      ", \"bytes\": " ++ toString sl.byteSize ++ "}"
    | .stageOutput srcStage srcOut =>
      let outField := if srcOut == 0 then "" else ", \"output\": " ++ toString srcOut
      "{\"from\": \"stage\", \"stage\": \"stage_" ++ toString srcStage ++ "\"" ++
      outField ++
      ", \"dst_offset\": " ++ toString sl.offsetBytes ++
      ", \"bytes\": " ++ toString sl.byteSize ++ "}"
  let stageItems := part.stages.toList.map fun st =>
    let refItems := st.inputRefs.toList.map fun
      | .graphInput gIdx =>
        "        {\"from\": \"input\", \"index\": " ++ toString gIdx ++ "}"
      | .stageOutput srcStage srcOut =>
        "        {\"from\": \"stage\", \"stage\": \"stage_" ++ toString srcStage ++
        "\", \"output\": " ++ toString srcOut ++ "}"
      | .staticConst off sz =>
        "        {\"from\": \"const\", \"offset\": " ++ toString off ++
        ", \"bytes\": " ++ toString sz ++ "}"
      | .packed _ slots =>
        "        {\"from\": \"packed\", \"slots\": [" ++
        String.intercalate ", " (slots.toList.map renderPackedSlot) ++ "]}"
    let stNm := escapeJsonStrLocal st.name
    let hwxPath := if isSingleRoot then "program.hwx" else stNm ++ "/program.hwx"
    let manPath := if isSingleRoot then "manifest.json" else stNm ++ "/manifest.json"
    "    {\n" ++
    "      \"name\": \"" ++ stNm ++ "\",\n" ++
    "      \"hwx\": \"" ++ hwxPath ++ "\",\n" ++
    "      \"manifest\": \"" ++ manPath ++ "\",\n" ++
    "      \"inputs\": [\n" ++
    String.intercalate ",\n" refItems ++ "\n" ++
    "      ]\n" ++
    "    }"
  let outputItems := part.outputs.toList.map fun o =>
    "    {\"name\": \"" ++ escapeJsonStrLocal o.name ++
    "\", \"stage\": \"" ++ escapeJsonStrLocal o.stageName ++
    "\", \"output\": " ++ toString o.outputIdx ++ "}"
  let constFields :=
    if part.constantsBlob.isEmpty then ""
    else
      "  \"constants\": \"constants.bin\",\n" ++
      "  \"constants_bytes\": " ++ toString part.constantsBlob.size ++ ",\n"
  "{\n" ++
  "  \"version\": 2,\n" ++
  "  \"kind\": \"dag\",\n" ++
  "  \"verification\": \"" ++ escapeJsonStrLocal verification ++ "\",\n" ++
  "  \"requires_non_nan_inputs\": " ++ (if reqNonNaN then "true" else "false") ++ ",\n" ++
  "  \"requires_ne_norm_inputs\": " ++ (if reqNeNorm then "true" else "false") ++ ",\n" ++
  constFields ++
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

private def renderSpatialTileChainJsonV2
    (tiled : SpatialTiledProgram)
    (verification : String) (reqNonNaN reqNeNorm : Bool) : String :=
  let renderSurface (m : TileSurfaceMeta) : String :=
    "{\"name\": \"" ++ escapeJsonStrLocal m.name ++
    "\", \"c\": " ++ toString m.c ++
    ", \"h\": " ++ toString m.h ++
    ", \"w\": " ++ toString m.w ++
    ", \"row_stride\": " ++ toString m.rowStride ++ "}"
  let progItems := tiled.programs.toList.map fun p =>
    "    {\"name\": \"" ++ escapeJsonStrLocal p.name ++
    "\", \"hwx\": \"" ++ escapeJsonStrLocal (p.name ++ "/program.hwx") ++
    "\", \"manifest\": \"" ++ escapeJsonStrLocal (p.name ++ "/manifest.json") ++
    "\", \"in_h\": " ++ toString p.inH ++
    ", \"in_w\": " ++ toString p.inW ++
    ", \"out_h\": " ++ toString p.outH ++
    ", \"out_w\": " ++ toString p.outW ++ "}"
  let tileItems := tiled.tiles.toList.map fun t =>
    "    {\"name\": \"" ++ escapeJsonStrLocal t.name ++
    "\", \"program\": \"" ++ escapeJsonStrLocal t.programName ++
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
  "  \"verification\": \"" ++ escapeJsonStrLocal verification ++ "\",\n" ++
  "  \"requires_non_nan_inputs\": " ++ (if reqNonNaN then "true" else "false") ++ ",\n" ++
  "  \"requires_ne_norm_inputs\": " ++ (if reqNeNorm then "true" else "false") ++ ",\n" ++
  "  \"input\": " ++ renderSurface tiled.input ++ ",\n" ++
  "  \"output\": " ++ renderSurface tiled.output ++ ",\n" ++
  "  \"border_mode\": \"" ++ escapeJsonStrLocal tiled.borderMode ++ "\",\n" ++
  "  \"programs\": [\n" ++
  String.intercalate ",\n" progItems ++ "\n" ++
  "  ],\n" ++
  "  \"tiles\": [\n" ++
  String.intercalate ",\n" tileItems ++ "\n" ++
  "  ]\n" ++
  "}\n"

/-- Render unified `chain.json` v2 for a semantically verified `VerifiedUnifiedChain`
    (`"verification": "semantic"` or `"semantic_post_ptq"`, `"kind": "dag"` or `"spatial_tile"`),
    including input precondition flags (`requires_non_nan_inputs`, `requires_ne_norm_inputs`). -/
def renderUnifiedChainJson
    (chain : VerifiedUnifiedChain)
    (verLabel : ChainVerificationLabel := .semantic) : String :=
  let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
  let reqNeNorm := unifiedChainRequiresNeNormInputs chain
  match chain.kind with
  | .dag vc =>
    renderDagChainJsonV2 vc.part verLabel.tag reqNonNaN reqNeNorm
  | .spatialTile vt =>
    renderSpatialTileChainJsonV2 vt.tiled verLabel.tag reqNonNaN reqNeNorm

end Vane.UnifiedChain
