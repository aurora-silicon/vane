module

public import Test.Harness
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Vane.Cli.Emit
import Vane.Backend.SyncAndEmit

open Lean (Json)
open Vane.Binary
open Vane.TaskStream
open Vane.Pe
open Vane.Lut
open Vane.Conv
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.Cli
open Vane.UnifiedChain
open Vane.Spec

/-!
# Unified Single-Chain Tests (`Test.UnifiedChain`)

Tests covering:
1. Single-HWX (1-stage) wrapping via `wrapSingleStagePartitioned` + `sealUnifiedSingle`
   and unified `chain.json` v2 (`kind: "dag"`, `verification: "semantic"` / `"semantic_post_ptq"`,
   `requires_non_nan_inputs`, `requires_ne_norm_inputs`, root `program.hwx` / `manifest.json`).
2. Multi-stage `--partition` K-stage DAG sealing via `sealUnifiedPartitioned`
   and unified `chain.json` v2 (`kind: "dag"`, `verification: "semantic"`).
3. 2D `--spatial-tile` sealing via `sealUnifiedSpatialTiled` (including spatial view macros!)
   and unified `chain.json` v2 (`kind: "spatial_tile"`, `verification: "semantic"`).
4. Multi-output raw-input passthrough copy insertion.
5. Negative fail-closed tests:
   - Unmodeled 4-input graph MUST fail closed in `sealUnifiedPartitioned` (no `hwx_only` fallback!).
   - Modeled graph with tampered HWX or tampered partition MUST fail closed in `sealUnifiedPartitioned`.
   - Tampered spatial tile program MUST fail closed in `sealUnifiedSpatialTiled`.
   - RFC 8259 JSON escaping of control characters / quotes / backslashes in `chain.json` v2.
-/

namespace UnifiedChainTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkSmallWeights (cout cin kArea : Nat) (seed : Nat) : ByteArray := Id.run do
  let n := cout * cin * kArea
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3000, 0xb000, 0x3800, 0xb800, 0x2c00, 0xac00]
  for i in [:n] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3400
    bs := pushU16LE bs w
  return bs

private def parseJsonObj (label raw : String) : Except String Json :=
  match Json.parse raw with
  | .ok j => pure j
  | .error e => throw s!"{label}: invalid JSON: {e}"

private def expectStrField (label : String) (j : Json) (key want : String) : Except String Unit := do
  match j.getObjValAs? String key with
  | .ok got =>
    if got != want then
      throw s!"{label}: field '{key}' = {repr got}, expected {repr want}"
  | .error e => throw s!"{label}: missing string field '{key}' ({e})"

private def expectNatField (label : String) (j : Json) (key : String) (want : Nat) : Except String Unit := do
  match j.getObjValAs? Nat key with
  | .ok got =>
    if got != want then
      throw s!"{label}: field '{key}' = {got}, expected {want}"
  | .error e => throw s!"{label}: missing nat field '{key}' ({e})"

private def expectBoolField (label : String) (j : Json) (key : String) (want : Bool) : Except String Unit := do
  match j.getObjValAs? Bool key with
  | .ok got =>
    if got != want then
      throw s!"{label}: field '{key}' = {got}, expected {want}"
  | .error e => throw s!"{label}: missing bool field '{key}' ({e})"

private def testManifestRfc8259Escaping : IO TestResult := do
  let name := "unified-chain: RFC 8259 control-char escaping in emitted manifest.json"
  try
    let ty := mkTy 4 4 8
    let trickyName := "n\"\\\n\r\t" ++ String.ofList [Char.ofNat 0x01, Char.ofNat 0x1f]
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := trickyName, op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] }
        ]
        outputs := #[1]
      }
      outputNames := #[trickyName]
    }
    let (finalAne, cm) ← match compileAneProgram prog .off true with
      | .ok res => pure res
      | .error e => return { name := name, passed := false, detail := s!"compileAneProgram failed: {e}" }
    let uc ← match sealUnifiedSingle prog cm finalAne with
      | .ok res => pure res
      | .error e => return { name := name, passed := false, detail := s!"sealUnifiedSingle failed: {e}" }
    let tmpDir ← IO.FS.createTempDir
    try
      let _ ← writeVerifiedUnifiedChain tmpDir uc
      let rawManifest ← IO.FS.readFile (tmpDir / "manifest.json")
      let root ← match parseJsonObj "manifest_rfc8259" rawManifest with
        | .ok j => pure j
        | .error e => throw (IO.userError e)
      match expectStrField "manifest/verification" root "verification" "semantic" with
      | .ok () => pure ()
      | .error e => throw (IO.userError e)
      for esc in #["\\\"", "\\\\", "\\n", "\\r", "\\t", "\\u0001", "\\u001f"] do
        if (rawManifest.splitOn esc).length <= 1 then
          throw (IO.userError s!"manifest.json missing RFC 8259 escape '{esc}'")
      let nodes ← match root.getObjValAs? (Array Json) "nodes" with
        | .ok a => pure a
        | .error e => throw (IO.userError s!"manifest.json missing nodes: {e}")
      if nodes.size != 1 then
        throw (IO.userError s!"manifest.json expected 1 node, got {nodes.size}")
      match expectStrField "manifest/node0" nodes[0]! "id" trickyName with
      | .ok () => pure ()
      | .error e => throw (IO.userError e)
      let outputs ← match root.getObjValAs? (Array Json) "outputs" with
        | .ok a => pure a
        | .error e => throw (IO.userError s!"manifest.json missing outputs: {e}")
      if outputs.size != 1 then
        throw (IO.userError s!"manifest.json expected 1 output, got {outputs.size}")
      match expectStrField "manifest/out0" outputs[0]! "name" trickyName with
      | .ok () => pure ()
      | .error e => throw (IO.userError e)
    finally
      IO.FS.removeDirAll tmpDir
    return { name := name, passed := true, detail := "ok" }
  catch e =>
    return { name := name, passed := false, detail := s!"unexpected error: {e}" }

public def runUnifiedChainTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Single-HWX 1-stage sealing + chain.json v2 schema (H16 & H17)
  tasks := tasks.push (fun () => checkOk "unified-chain: single-HWX (1-stage) seals semantically & renders chain.json v2 root layout (H16 & H17)" (do
    let ty := mkTy 4 4 8
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let prog : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] }
          ]
          outputs := #[2]
        }
        outputNames := #["y"]
      }
      checks := checks.push fun () => do
        let (finalAne, cm) ← compileAneProgram prog .off true
        let uc ← sealUnifiedSingle prog cm finalAne
        if uc.stageHwx.size != 1 then
          throw s!"{tgt.name}: expected 1 sealed stage HWX, got {uc.stageHwx.size}"
        let raw := renderUnifiedChainJson uc
        let root ← parseJsonObj s!"{tgt.name}/single" raw
        expectNatField s!"{tgt.name}/single" root "version" 2
        expectStrField s!"{tgt.name}/single" root "kind" "dag"
        expectStrField s!"{tgt.name}/single" root "verification" "semantic"
        expectBoolField s!"{tgt.name}/single" root "requires_non_nan_inputs" true
        expectBoolField s!"{tgt.name}/single" root "requires_ne_norm_inputs" false
        let stages ← match root.getObjValAs? (Array Json) "stages" with
          | .ok a => pure a
          | .error e => throw s!"{tgt.name}/single: missing stages: {e}"
        if stages.size != 1 then
          throw s!"{tgt.name}/single: expected 1 stage, got {stages.size}"
        expectStrField s!"{tgt.name}/single/st0" stages[0]! "name" "stage_0"
        expectStrField s!"{tgt.name}/single/st0" stages[0]! "hwx" "program.hwx"
        expectStrField s!"{tgt.name}/single/st0" stages[0]! "manifest" "manifest.json"
        -- Also verify honest PTQ label renders "semantic_post_ptq"
        let rawPtq := renderUnifiedChainJson uc .semanticPostPtq
        let rootPtq ← parseJsonObj s!"{tgt.name}/single_ptq" rawPtq
        expectStrField s!"{tgt.name}/single_ptq" rootPtq "verification" "semantic_post_ptq"
    runChecks parallel checks
  ))

  -- 2. Multi-stage K-stage --partition DAG sealing + chain.json v2 schema
  tasks := tasks.push (fun () => checkOk "unified-chain: multi-stage --partition DAG seals semantically & renders chain.json v2" (do
    let ty := mkTy 4 4 8
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
          { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      outputNames := #["y"]
    }
    let part ← compilePartitionedAneProgram prog (.stages 2) .off true
    let uc ← sealUnifiedPartitioned prog part
    if uc.stageHwx.size != 2 then
      throw s!"expected 2 sealed stages, got {uc.stageHwx.size}"
    let raw := renderUnifiedChainJson uc
    let root ← parseJsonObj "dag2" raw
    expectNatField "dag2" root "version" 2
    expectStrField "dag2" root "kind" "dag"
    expectStrField "dag2" root "verification" "semantic"
    let stages ← match root.getObjValAs? (Array Json) "stages" with
      | .ok a => pure a
      | .error e => throw s!"dag2: missing stages: {e}"
    if stages.size != 2 then
      throw s!"dag2: expected 2 stages, got {stages.size}"
    expectStrField "dag2/st0" stages[0]! "hwx" "stage_0/program.hwx"
    expectStrField "dag2/st0" stages[0]! "manifest" "stage_0/manifest.json"
    expectStrField "dag2/st1" stages[1]! "hwx" "stage_1/program.hwx"
    expectStrField "dag2/st1" stages[1]! "manifest" "stage_1/manifest.json"
  ))

  -- 3. 2D --spatial-tile sealing + chain.json v2 schema
  tasks := tasks.push (fun () => checkOk "unified-chain: 2D --spatial-tile seals semantically & renders chain.json v2 spatial_tile" (do
    let inTy := mkTy 4 16 16
    let w1 := mkSmallWeights 4 4 9 3
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", inTy)]
        nodes := #[
          {
            name := "c0"
            op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w1) none ConvActivation.relu none 0 "conv3x3" 1 1 false
            inputs := #[0]
            outputs := #[(1, inTy)]
          }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    let tiled ← compileSpatialTiledAneProgram prog (.grid { gridH := 2, gridW := 2 }) .off true
    let uc ← sealUnifiedSpatialTiled prog tiled
    if uc.stageHwx.size != tiled.programs.size then
      throw s!"spatial-tile: sealed program count {uc.stageHwx.size} != {tiled.programs.size}"
    let raw := renderUnifiedChainJson uc
    let root ← parseJsonObj "spatial" raw
    expectNatField "spatial" root "version" 2
    expectStrField "spatial" root "kind" "spatial_tile"
    expectStrField "spatial" root "verification" "semantic"
    expectBoolField "spatial" root "requires_non_nan_inputs" true
    expectBoolField "spatial" root "requires_ne_norm_inputs" false
    expectStrField "spatial" root "border_mode" "zero"
    let tiles ← match root.getObjValAs? (Array Json) "tiles" with
      | .ok a => pure a
      | .error e => throw s!"spatial: missing tiles: {e}"
    if tiles.size != 4 then
      throw s!"spatial: expected 4 tiles, got {tiles.size}"
    let progs ← match root.getObjValAs? (Array Json) "programs" with
      | .ok a => pure a
      | .error e => throw s!"spatial: missing programs: {e}"
    if progs.size != tiled.programs.size then
      throw s!"spatial: expected {tiled.programs.size} programs, got {progs.size}"
  ))

  -- 4. Multi-output raw-input passthrough copy insertion
  tasks := tasks.push (fun () => checkOk "unified-chain: multi-output raw-input passthrough" (do
    -- Multi-output graph that passes raw input `x` directly as one of two outputs:
    -- `graphSpecToAne` must insert an identity copy node so `sealUnifiedSingle` succeeds!
    let gSpec : Vane.Graph.GraphSpec := {
      target := .h17
      inputs := #[{ name := "x", shape := { c := 4, h := 4, w := 8 } }]
      nodes := #[
        { id := "y0", inputs := #["x"], op := .pe1 .abs }
      ]
      outputs := #["y0", "x"]
    }
    let aneProg ← Vane.Graph.graphSpecToAne gSpec
    let (finalAne, cm) ← compileAneProgram aneProg .off true
    let uc ← sealUnifiedSingle aneProg cm finalAne
    if uc.stageHwx.size != 1 then
      throw s!"multi-output raw passthrough: expected 1 sealed stage, got {uc.stageHwx.size}"
  ))

  -- 5. Negative fail-closed tests: unmodeled & tampered graphs MUST fail closed (no hwx_only fallback!)
  tasks := tasks.push (fun () => checkOk "unified-chain: fail-closed rejection on unmodeled whole-graph DAG, tampered modeled DAG, and tampered spatial tile" (do
    let ty := mkTy 4 4 8
    -- Whole graph places static const before runtime input (`runtimeBeforeStatic = false`, so
    -- `extractMultiDagAne? = none`), while each sliced stage is individually strict-verified.
    -- `sealUnifiedPartitioned` MUST fail closed on the whole graph without any hwx_only fallback!
    let tyC := mkTy 4 1 1
    let unmodeledProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(100, "gamma", tyC), (0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .pe (.binary .mul false) none, inputs := #[1, 100], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
      staticConsts := #[(100, #[0x3c00, 0x3c00, 0x3c00, 0x3c00])]
    }
    if (extractMultiDagAne? unmodeledProg).isSome then
      throw "test setup error: expected static-before-runtime DAG to have extractMultiDagAne? = none"
    let unmodeledPart ← compilePartitionedAneProgram unmodeledProg (.stages 2) .off true
    match sealUnifiedPartitioned unmodeledProg unmodeledPart with
    | .ok _ => throw "unmodeled whole-graph DAG must fail closed without hwx_only fallback"
    | .error _ => pure ()

    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
    }
    let part ← compilePartitionedAneProgram prog (.stages 2) .off true
    let some st0 := part.stages[0]?
      | throw "test setup error: expected stage_0"
    -- Tamper 1: drop second stage (incomplete topological cover)
    let badPart : PartitionedProgram := { part with stages := #[st0] }
    match sealUnifiedPartitioned prog badPart with
    | .ok _ => throw "tampered modeled DAG must fail closed"
    | .error _ => pure ()

    -- Tamper 2: corrupt HWX byte in stage 0
    let badHwx := if st0.compiled.hwx.size > 0 then st0.compiled.hwx.set! 0 (st0.compiled.hwx.get! 0 ^^^ 0xff) else st0.compiled.hwx
    let badPartHwx : PartitionedProgram := {
      part with
      stages := part.stages.set! 0 { st0 with compiled := { st0.compiled with hwx := badHwx } }
    }
    match sealUnifiedPartitioned prog badPartHwx with
    | .ok _ => throw "tampered HWX in modeled DAG must fail closed"
    | .error _ => pure ()

    -- Tamper 3: spatial-tile with tampered borderMode must fail closed
    let inTy := mkTy 4 16 16
    let w1 := mkSmallWeights 4 4 9 11
    let spProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", inTy)]
        nodes := #[
          {
            name := "c0"
            op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w1) none ConvActivation.relu none 0 "conv3x3" 1 1 false
            inputs := #[0]
            outputs := #[(1, inTy)]
          }
        ]
        outputs := #[1]
      }
      outputNames := #["y"]
    }
    let tiled ← compileSpatialTiledAneProgram spProg (.grid { gridH := 2, gridW := 2 }) .off true
    let badTiled : SpatialTiledProgram := { tiled with borderMode := "edge" }
    match sealUnifiedSpatialTiled spProg badTiled with
    | .ok _ => throw "tampered spatial-tile borderMode must fail closed"
    | .error _ => pure ()
  ))

  -- 6. RFC 8259 control-character escaping in unified chain.json v2
  tasks := tasks.push (fun () => checkOk "unified-chain: RFC 8259 escaping in chain.json v2" (do
    let ty := mkTy 4 4 8
    let trickyName := "in\"\\\n\r\t" ++ String.ofList [Char.ofNat 0x01, Char.ofNat 0x1f]
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, trickyName, ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] }
        ]
        outputs := #[1]
      }
      outputNames := #[trickyName]
    }
    let (finalAne, cm) ← compileAneProgram prog .off true
    let uc ← sealUnifiedSingle prog cm finalAne
    let raw := renderUnifiedChainJson uc
    let _ ← parseJsonObj "rfc8259" raw
    for esc in #["\\\"", "\\\\", "\\n", "\\r", "\\t", "\\u0001", "\\u001f"] do
      if (raw.splitOn esc).length <= 1 then
        throw s!"chain.json v2 missing RFC 8259 escape '{esc}'"
  ))

  let pureResults ← runTasks parallel tasks
  let manifestEscResult ← testManifestRfc8259Escaping
  return pureResults.push manifestEscResult

end UnifiedChainTests
