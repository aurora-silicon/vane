module

import Vane.Cli.Common
import Vane.Cli.Emit

namespace Vane.Cli

open Vane.Float16
open Vane.TaskStream
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.VerifiedHwx

private def compilePeVerified
    (target : Target) (peOp : PeOp) (dims zDims : TensorDims) :
    Except String CompiledPe := do
  let (gInputs, nodeInputs, nodeOp) : Array GraphInput × Array String × NodeOp :=
    match peOp with
    | .binary binOp _ _ rev =>
      (#[{ name := "x", shape := dims }, { name := "z", shape := zDims }],
       #["x", "z"], .pe2 binOp rev)
    | _ =>
      (#[{ name := "x", shape := dims }], #["x"], .pe1 peOp)
  let gSpec : GraphSpec := {
    target := target
    inputs := gInputs
    nodes := #[{ id := "pe", inputs := nodeInputs, op := nodeOp }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["pe"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let (tiling, direct, outDims) := match cm.machine.tasks[0]?.map (·.tilePlan) with
    | some (.pe tp) => (tp.tiling, tp.direct, tp.outDims)
    | _ => (default, false, dims)
  pure {
    target := target
    op := peOp
    outDims := outDims
    tiling := tiling
    direct := direct
    l2UseBytes := cm.machine.l2PeakBytes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def compileNeActVerified
    (target : Target) (act : NeActSpec) (c h w : Nat) :
    Except String CompiledNeAct := do
  let dims : TensorDims := { c := c, h := h, w := w }
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := dims }]
    nodes := #[{ id := "lut", inputs := #["x"], op := .lut act }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["lut"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let lutPayload? : Option LutPayload ← match act with
    | .lut ls => some <$> buildLutTable ls
    | _ => pure none
  let (tiling, direct) := match cm.machine.tasks[0]?.map (·.tilePlan) with
    | some (.neAct tp _) => (tp.tiling, tp.direct)
    | _ => (default, false)
  pure {
    target := target
    act := act
    c := c
    h := h
    w := w
    tiling := tiling
    lutPayload := lutPayload?
    direct := direct
    l2UseBytes := cm.machine.l2PeakBytes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def compilePoolVerified (spec : PoolSpec) : Except String CompiledPool := do
  let (backend, gh, gw) ← resolvePoolBackend spec
  let outDims : TensorDims := { c := spec.dims.c, h := gh.out, w := gw.out }
  let gSpec : GraphSpec := {
    target := spec.target
    inputs := #[{ name := "x", shape := spec.dims }]
    nodes := #[{
      id := "pool", inputs := #["x"],
      op := .pool spec.op spec.kh spec.kw spec.sh spec.sw spec.pad spec.excludePad
    }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["pool"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let direct := (cm.machine.tasks[0]?.map fun t => t.tilePlan.direct).getD false
  pure {
    spec := spec
    backend := backend
    outDims := outDims
    direct := direct
    l2UseBytes := cm.machine.l2PeakBytes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def compileReduceVerified (spec : ReduceSpec) : Except String CompiledReduce := do
  let (backend, outDims) ← resolveReduceBackend spec
  let gSpec : GraphSpec := {
    target := spec.target
    inputs := #[{ name := "x", shape := spec.dims }]
    nodes := #[{ id := "reduce", inputs := #["x"], op := .reduce spec.op spec.axes spec.eps }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["reduce"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let direct := (cm.machine.tasks[0]?.map fun t => t.tilePlan.direct).getD false
  pure {
    spec := spec
    backend := backend
    outDims := outDims
    direct := direct
    l2UseBytes := cm.machine.l2PeakBytes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def compileViewVerified
    (target : Target) (opKind : String) (plan : ViewPlan)
    (perm? : Option (Array Nat)) (axis? : Option Nat) : Except String CompiledView := do
  let mut inputs : Array (ValueId × String × TensorType) := #[]
  let mut nodes : Array (IRNode AneOp) := #[]
  let mut nodeMeta : Array AneNodeMeta := #[]
  let mut nextVid : ValueId := 0
  let mut nextWg : Nat := 1
  let mut outVid : ValueId := 0

  match opKind with
  | "transpose" =>
    let inSh := plan.inShapes[0]!
    let outSh := plan.outShape
    let isIdPerm := perm? == some #[0, 1, 2, 3]
    if isIdPerm && outSh == inSh then
      let flatSh : Shape4D := { n := 1, c := inSh.n * inSh.c, h := inSh.h, w := inSh.w }
      let v0 := nextVid; nextVid := nextVid + 1
      inputs := inputs.push (v0, "x", shape4DToTensorType flatSh)
      let v1 := nextVid; nextVid := nextVid + 1
      let wg := nextWg; nextWg := nextWg + 1
      nodes := nodes.push {
        name := "transpose_id", op := .neAct (.act .copy) none wg,
        inputs := #[v0], outputs := #[(v1, shape4DToTensorType flatSh)]
      }
      nodeMeta := nodeMeta.push { logicalId := "transpose_id", outPlacement := some .auto }
      outVid := v1
    else if inSh.n == 1 && outSh.n == 1 then
      let v0 := nextVid; nextVid := nextVid + 1
      inputs := inputs.push (v0, "x", shape4DToTensorType inSh)
      let v1 := nextVid; nextVid := nextVid + 1
      nodes := nodes.push {
        name := "transpose", op := .dmaView (dmaViewSpecFromPlan inSh plan) "transpose",
        inputs := #[v0], outputs := #[(v1, shape4DToTensorType outSh)]
      }
      nodeMeta := nodeMeta.push { logicalId := "transpose", outPlacement := some .auto }
      outVid := v1
    else if inSh.n > 1 && outSh.n == inSh.n then
      let some perm := perm?
        | throw "compile-view transpose: missing permutation"
      if perm.getD 0 1 != 0 then
        throw s!"compile-view transpose: batch N={inSh.n} > 1 requires perm[0]=0"
      let flatIn : Shape4D := { n := 1, c := inSh.n * inSh.c, h := inSh.h, w := inSh.w }
      let flatOut : Shape4D := { n := 1, c := outSh.n * outSh.c, h := outSh.h, w := outSh.w }
      let v0 := nextVid; nextVid := nextVid + 1
      inputs := inputs.push (v0, "x", shape4DToTensorType flatIn)
      let sh1 : Shape4D := { n := 1, c := inSh.c, h := inSh.h, w := inSh.w }
      let vp1 ← planTranspose sh1 perm
      let mut partVids : Array ValueId := Array.mkEmpty inSh.n
      for b in [:inSh.n] do
        let slPlan ← planSlice flatIn #[0, b * inSh.c, 0, 0] #[1, (b + 1) * inSh.c, inSh.h, inSh.w] #[1, 1, 1, 1]
        let sVid := nextVid; nextVid := nextVid + 1
        nodes := nodes.push {
          name := s!"slice_b{b}", op := .dmaView (dmaViewSpecFromPlan flatIn slPlan (aliasable := true)) "slice",
          inputs := #[v0], outputs := #[(sVid, shape4DToTensorType sh1)]
        }
        nodeMeta := nodeMeta.push { logicalId := s!"slice_b{b}", outPlacement := some .auto }
        let tVid := nextVid; nextVid := nextVid + 1
        nodes := nodes.push {
          name := s!"transpose_b{b}", op := .dmaView (dmaViewSpecFromPlan sh1 vp1) "transpose",
          inputs := #[sVid], outputs := #[(tVid, shape4DToTensorType vp1.outShape)]
        }
        nodeMeta := nodeMeta.push { logicalId := s!"transpose_b{b}", outPlacement := some .auto }
        partVids := partVids.push tVid
      let catDesc : DmaViewSpec := {
        inShape := vp1.outShape
        outShape := flatOut
        concatAxis? := some 1
        concatInShapes := Array.replicate inSh.n vp1.outShape
        aliasable := true
      }
      let vOut := nextVid; nextVid := nextVid + 1
      nodes := nodes.push {
        name := "concat_batch", op := .dmaView catDesc "concat",
        inputs := partVids, outputs := #[(vOut, shape4DToTensorType flatOut)]
      }
      nodeMeta := nodeMeta.push { logicalId := "concat_batch", outPlacement := some .auto }
      outVid := vOut
    else
      throw s!"compile-view transpose: unsupported batch dimensions {inSh.n} -> {outSh.n}"

  | "slice" | "split" =>
    let inSh := plan.inShapes[0]!
    let outSh := plan.outShape
    if inSh.n != 1 || outSh.n != 1 then
      throw s!"compile-view {opKind}: verified path requires batch N=1 (got {inSh.n} -> {outSh.n})"
    let v0 := nextVid; nextVid := nextVid + 1
    inputs := inputs.push (v0, "x", shape4DToTensorType inSh)
    let v1 := nextVid; nextVid := nextVid + 1
    nodes := nodes.push {
      name := opKind, op := .dmaView (dmaViewSpecFromPlan inSh plan (aliasable := false)) "slice",
      inputs := #[v0], outputs := #[(v1, shape4DToTensorType outSh)]
    }
    nodeMeta := nodeMeta.push { logicalId := opKind, outPlacement := some .auto }
    outVid := v1

  | "concat" =>
    let some ax := axis?
      | throw "compile-view concat: missing axis"
    if plan.inShapes.size < 2 || plan.inShapes.size > 3 then
      throw s!"compile-view concat: verified path supports 2..3 inputs, got {plan.inShapes.size}"
    if plan.outShape.n != 1 || plan.inShapes.any (fun s => s.n != 1) then
      throw "compile-view concat: verified path requires batch N=1"
    let mut inVids : Array ValueId := Array.mkEmpty plan.inShapes.size
    for i in [:plan.inShapes.size] do
      let sh := plan.inShapes[i]!
      let vi := nextVid; nextVid := nextVid + 1
      inputs := inputs.push (vi, s!"x{i}", shape4DToTensorType sh)
      inVids := inVids.push vi
    let desc : DmaViewSpec := {
      inShape := plan.inShapes[0]!
      outShape := plan.outShape
      concatAxis? := some ax
      concatInShapes := plan.inShapes
      aliasable := false
    }
    let vOut := nextVid; nextVid := nextVid + 1
    nodes := nodes.push {
      name := "concat", op := .dmaView desc "concat",
      inputs := inVids, outputs := #[(vOut, shape4DToTensorType plan.outShape)]
    }
    nodeMeta := nodeMeta.push { logicalId := "concat", outPlacement := some .auto }
    outVid := vOut

  | "reshape" =>
    let inSh := plan.inShapes[0]!
    let outSh := plan.outShape
    if inSh.n != 1 || outSh.n != 1 then
      throw s!"compile-view reshape: verified path requires batch N=1 (got {inSh.n} -> {outSh.n})"
    let v0 := nextVid; nextVid := nextVid + 1
    inputs := inputs.push (v0, "x", shape4DToTensorType inSh)
    let v1 := nextVid; nextVid := nextVid + 1
    nodes := nodes.push {
      name := "reshape", op := .dmaView (dmaViewSpecFromPlan inSh plan) "matmul_pack",
      inputs := #[v0], outputs := #[(v1, shape4DToTensorType outSh)]
    }
    nodeMeta := nodeMeta.push { logicalId := "reshape", outPlacement := some .auto }
    outVid := v1

  | other => throw s!"compile-view: unknown view op '{other}'"

  let aneProg : AneProgram := {
    graph := {
      target := target
      inputs := inputs
      nodes := nodes
      outputs := #[outVid]
    }
    outputNames := #["out"]
    defaultPlacement := .auto
    nodeMeta := nodeMeta
  }
  let (_, cm) ← compileAneProgram aneProg .off false
  let viewPlans := cm.machine.tasks.filterMap fun t =>
    match t.tilePlan with | .dmaView tp _ _ _ => some tp | _ => none
  pure {
    target := target
    plan := plan
    taskPlans := viewPlans
    l2PeakBytes := cm.machine.l2PeakBytes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def compileMatmulVerified (target : Target) (spec : MatmulSpec) : Except String CompiledMatmul := do
  validateMatmulSpec spec
  let aDims : TensorDims :=
    if spec.transposeA then { c := spec.b * spec.k, h := 1, w := spec.m }
    else { c := spec.b * spec.m, h := 1, w := spec.k }
  let bDims : TensorDims :=
    if spec.transposeB then { c := spec.b * spec.n, h := 1, w := spec.k }
    else { c := spec.b * spec.k, h := 1, w := spec.n }
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "a", shape := aDims }, { name := "b", shape := bDims }]
    nodes := #[{
      id := "matmul", inputs := #["a", "b"],
      op := .matmul spec.b spec.transposeA spec.transposeB spec.scaleBits
    }]
    defaultPlacement := .auto
    stripMode := .off
    outputs := #["matmul"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let firstTiling := match cm.machine.tasks.findSome? fun t =>
      match t.tilePlan with | .neMatmul tp => some tp.tiling | _ => none with
    | some t => t
    | none => default
  let direct := cm.machine.tasks.all fun t =>
    match t.tilePlan with | .neMatmul tp => tp.direct | _ => true
  pure {
    target := target
    spec := spec
    tiling := firstTiling
    direct := direct
    l2PeakBytes := cm.machine.l2PeakBytes
    scratchBytes := cm.machine.scratchBytes
    taskCount := cm.info.taskStream.taskCount
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
  }

private def renderPeManifestJson (compiled : CompiledPe) (vh : VerifiedHwx) (peOpLabel : String) : String :=
  let info := vh.info
  let secs := vh.sections
  let t := compiled.tiling
  let m := peTileM compiled.op.isTwoSource t.k t.tileHeight
  "{\n" ++
  "  \"op\": \"pe\",\n" ++
  s!"  \"pe_op\": \"{escapeJsonString peOpLabel}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  "  \"tiling\": {\n" ++
  s!"    \"k\": {t.k},\n" ++
  s!"    \"m\": {m},\n" ++
  s!"    \"strip_width\": {peStripWidth t.k},\n" ++
  s!"    \"tile_height\": {t.tileHeight}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderNeActManifestJson (compiled : CompiledNeAct) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let t := compiled.tiling
  let lutExtra := match compiled.lutPayload with
    | none => ""
    | some lp =>
      let shiftLine := match lp.inputShiftBits with
        | some s => s!"  \"input_shift_f16\": {s.toNat},\n"
        | none => ""
      "  \"lut_file\": \"lut.bin\",\n" ++
      s!"  \"pre_scale_f16\": {lp.preScaleBits.toNat},\n" ++
      shiftLine
  "{\n" ++
  "  \"op\": \"ne_act\",\n" ++
  s!"  \"act\": \"{escapeJsonString compiled.act.name}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  lutExtra ++
  "  \"tiling\": {\n" ++
  s!"    \"log_ne\": {t.logNE},\n" ++
  s!"    \"f\": {t.f},\n" ++
  s!"    \"fat\": {t.fat},\n" ++
  s!"    \"wu\": {t.wu},\n" ++
  s!"    \"sh_pref\": {t.shPref},\n" ++
  s!"    \"sh_max\": {t.shMax},\n" ++
  s!"    \"tile_height\": {t.tileHeight}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderPoolManifestJson (compiled : CompiledPool) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let sp := compiled.spec
  "{\n" ++
  s!"  \"op\": \"{sp.op.opName}\",\n" ++
  s!"  \"backend\": \"{compiled.backend.name}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  "  \"pool\": {\n" ++
  s!"    \"kh\": {sp.kh}, \"kw\": {sp.kw}, \"sh\": {sp.sh}, \"sw\": {sp.sw},\n" ++
  s!"    \"pad\": \"{escapeJsonString sp.pad.name}\",\n" ++
  s!"    \"exclude_pad\": {if sp.excludePad then "true" else "false"}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderReduceManifestJson (compiled : CompiledReduce) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let sp := compiled.spec
  "{\n" ++
  "  \"op\": \"reduce\",\n" ++
  s!"  \"reduce_op\": \"{sp.op.name}\",\n" ++
  s!"  \"axes\": \"{sp.axes.name}\",\n" ++
  s!"  \"backend\": \"{compiled.backend.name}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  s!"  \"eps_f16\": {sp.eps.toNat},\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_use_bytes\": {compiled.l2UseBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJson info.surfaces ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderViewManifestJson (compiled : CompiledView) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let pl := compiled.plan
  let outS := pl.outShape
  let copyItems := pl.copies.toList.map fun cp =>
    s!"    \{\"n\": {cp.n}, \"c\": {cp.c}, \"h\": {cp.h}, \"w\": {cp.w}, \"in_off\": {cp.inOff}, \"out_off\": {cp.outOff}, \"transpose_cw\": {if cp.transposeCW then "true" else "false"}}"
  "{\n" ++
  "  \"op\": \"view\",\n" ++
  s!"  \"view_op\": \"{escapeJsonString pl.opName}\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  s!"  \"out_shape\": [{outS.n}, {outS.c}, {outS.h}, {outS.w}],\n" ++
  "  \"copies\": [\n" ++
  String.intercalate ",\n" copyItems ++ "\n" ++
  "  ],\n" ++
  s!"  \"l2_peak_bytes\": {compiled.l2PeakBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJsonWithBatch info.surfaces outS.n ++ "\n" ++
  "  ]\n" ++
  "}\n"

private def renderMatmulManifestJson (compiled : CompiledMatmul) (vh : VerifiedHwx) : String :=
  let info := vh.info
  let secs := vh.sections
  let sp := compiled.spec
  "{\n" ++
  "  \"op\": \"matmul\",\n" ++
  s!"  \"target\": \"{info.target.name}\",\n" ++
  "  \"hwx\": \"program.hwx\",\n" ++
  "  \"sections\": {\n" ++
  "    \"generic\": {\"file\": \"generic.bin\", \"size\": " ++ toString secs.generic.size ++ "},\n" ++
  "    \"operation\": {\"file\": \"operation.bin\", \"size\": " ++ toString secs.operation.size ++ "},\n" ++
  "    \"procedure\": {\"file\": \"procedure.bin\", \"size\": " ++ toString secs.procedure.size ++ "},\n" ++
  "    \"text_properties\": {\"file\": \"text-properties.bin\", \"size\": " ++ toString secs.textProperties.size ++ "}\n" ++
  "  },\n" ++
  "  \"matmul\": {\n" ++
  s!"    \"b\": {sp.b}, \"m\": {sp.m}, \"k\": {sp.k}, \"n\": {sp.n},\n" ++
  s!"    \"transpose_a\": {if sp.transposeA then "true" else "false"},\n" ++
  s!"    \"transpose_b\": {if sp.transposeB then "true" else "false"},\n" ++
  s!"    \"scale_f16\": {sp.scaleBits.toNat}\n" ++
  "  },\n" ++
  s!"  \"direct\": {if compiled.direct then "true" else "false"},\n" ++
  s!"  \"l2_peak_bytes\": {compiled.l2PeakBytes},\n" ++
  s!"  \"scratch_bytes\": {compiled.scratchBytes},\n" ++
  s!"  \"task_count\": {info.taskStream.taskCount},\n" ++
  s!"  \"record_count\": {info.records},\n" ++
  s!"  \"relocation_count\": {info.relocCount},\n" ++
  s!"  \"has_kernel\": {if info.kernelSection.isSome then "true" else "false"},\n" ++
  s!"  \"has_scratch\": {if info.scratchSection.isSome then "true" else "false"},\n" ++
  "  \"surfaces\": [\n" ++
  renderSurfacesJsonWithBatch info.surfaces sp.b ++ "\n" ++
  "  ]\n" ++
  "}\n"

public def cmdCompilePe (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut opStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cStr : Option String := none
  let mut zhStr : Option String := none
  let mut zwStr : Option String := none
  let mut zcStr : Option String := none
  let mut alphaStr : Option String := none
  let mut betaStr : Option String := none
  let mut inScaleStr : Option String := none
  let mut biasStr : Option String := none
  let mut scaleStr : Option String := none
  let mut scalarStr : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--op" :: tl =>
      match requireArgValue "--op" tl with
      | .ok (v, tl') => opStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--c" :: tl =>
      match requireArgValue "--c" tl with
      | .ok (v, tl') => cStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--z-h" :: tl =>
      match requireArgValue "--z-h" tl with
      | .ok (v, tl') => zhStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--z-w" :: tl =>
      match requireArgValue "--z-w" tl with
      | .ok (v, tl') => zwStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--z-c" :: tl =>
      match requireArgValue "--z-c" tl with
      | .ok (v, tl') => zcStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--alpha" :: tl =>
      match requireArgValue "--alpha" tl with
      | .ok (v, tl') => alphaStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--beta" :: tl =>
      match requireArgValue "--beta" tl with
      | .ok (v, tl') => betaStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--in-scale" :: tl =>
      match requireArgValue "--in-scale" tl with
      | .ok (v, tl') => inScaleStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--bias" :: tl =>
      match requireArgValue "--bias" tl with
      | .ok (v, tl') => biasStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scale" :: tl =>
      match requireArgValue "--scale" tl with
      | .ok (v, tl') => scaleStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scalar" :: tl =>
      match requireArgValue "--scalar" tl with
      | .ok (v, tl') => scalarStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-pe"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some opRaw := opStr
    | do IO.eprintln "error: --op <name> is required"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cRaw := cStr
    | do IO.eprintln "error: --c <C> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let dims ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let c ← parsePosNat "--c" cRaw
      pure ({ c := c, h := h, w := w } : TensorDims)) with
    | .ok d => pure d
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let zDims ← match (do
      let zh ← match zhStr with | some s => parsePosNat "--z-h" s | none => pure dims.h
      let zw ← match zwStr with | some s => parsePosNat "--z-w" s | none => pure dims.w
      let zc ← match zcStr with | some s => parsePosNat "--z-c" s | none => pure dims.c
      pure ({ c := zc, h := zh, w := zw } : TensorDims)) with
    | .ok d => pure d
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let opLow := opRaw.toLower
  let peOp ← match (do
      match opLow with
      | "abs" => pure PeOp.abs
      | "square" => pure PeOp.square
      | "linear" =>
        let a ← match alphaStr with | some s => parseF16Arg "--alpha" s | none => pure f16PosOne
        let b ← match betaStr with | some s => parseF16Arg "--beta" s | none => pure f16PosZero
        pure (PeOp.linearActivation a b)
      | "chain" =>
        let ins ← match inScaleStr with | some s => some <$> parseF16Arg "--in-scale" s | none => pure none
        let b ← match biasStr with | some s => some <$> parseF16Arg "--bias" s | none => pure none
        let sc ← match scaleStr with | some s => some <$> parseF16Arg "--scale" s | none => pure none
        pure (PeOp.chain ins b sc)
      | "sadd" =>
        let some s := scalarStr | throw "sadd requires --scalar F"
        pure (PeOp.scalarAdd (← parseF16Arg "--scalar" s))
      | "ssub" =>
        let some s := scalarStr | throw "ssub requires --scalar F"
        pure (PeOp.scalarSub (← parseF16Arg "--scalar" s))
      | "srsub" =>
        let some s := scalarStr | throw "srsub requires --scalar F"
        pure (PeOp.scalarRSub (← parseF16Arg "--scalar" s))
      | "smul" =>
        let some s := scalarStr | throw "smul requires --scalar F"
        pure (PeOp.scalarMul (← parseF16Arg "--scalar" s))
      | "sdiv" =>
        let some s := scalarStr | throw "sdiv requires --scalar F"
        PeOp.scalarDiv (← parseF16Arg "--scalar" s)
      | "add" => pure (.binary .add dims zDims false)
      | "sub" => pure (.binary .sub dims zDims false)
      | "rsub" => pure (.binary .sub dims zDims true)
      | "mul" => pure (.binary .mul dims zDims false)
      | "max" => pure (.binary .max dims zDims false)
      | "min" => pure (.binary .min dims zDims false)
      | other => throw s!"unknown PE op '{other}'") with
    | .ok o => pure o
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compilePeVerified target peOp dims zDims with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-pe failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-pe failed: {e}"; return 1

  let manifest := renderPeManifestJson compiled vh opLow
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest
  catch e =>
    IO.eprintln s!"error: failed to write PE outputs to '{dirStr}': {e}"
    return 1

  let t := compiled.tiling
  IO.println (
    s!"compiled {vh.info.target.name} pe {opLow} (out={compiled.outDims.c}x{compiled.outDims.h}x{compiled.outDims.w}) " ++
    s!"to {dirStr}: hwx={vh.hwx.size}B l2={compiled.l2UseBytes}B direct={compiled.direct} " ++
    s!"tiling=(k={t.k},T={peStripWidth t.k},TH={t.tileHeight})"
  )
  return 0

public def cmdCompileLut (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut actStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cStr : Option String := none
  let mut params : ActParamFlags := {}
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--act" :: tl =>
      match requireArgValue "--act" tl with
      | .ok (v, tl') => actStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--c" :: tl =>
      match requireArgValue "--c" tl with
      | .ok (v, tl') => cStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--alpha" :: tl =>
      match requireArgValue "--alpha" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--alpha" v with
        | .ok f => params := { params with alpha := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--beta" :: tl =>
      match requireArgValue "--beta" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--beta" v with
        | .ok f => params := { params with beta := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--lo" :: tl =>
      match requireArgValue "--lo" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--lo" v with
        | .ok f => params := { params with lo := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--hi" :: tl =>
      match requireArgValue "--hi" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--hi" v with
        | .ok f => params := { params with hi := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--eps" :: tl =>
      match requireArgValue "--eps" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--eps" v with
        | .ok f => params := { params with eps := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--scalar" :: tl =>
      match requireArgValue "--scalar" tl with
      | .ok (v, tl') =>
        match parseFloatArg "--scalar" v with
        | .ok f => params := { params with scalar := some f }; rest := tl'
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-lut"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some aStr := actStr
    | do IO.eprintln "error: --act <name> is required"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cRaw := cStr
    | do IO.eprintln "error: --c <C> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let act ← match parseNeActSpec aStr params with
    | .ok a => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let (c, h, w) ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let c ← parsePosNat "--c" cRaw
      pure (c, h, w)) with
    | .ok dims => pure dims
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compileNeActVerified target act c h w with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-lut failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-lut failed: {e}"; return 1

  let manifest := renderNeActManifestJson compiled vh
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest (compiled.lutPayload.map (·.bytes))
  catch e =>
    IO.eprintln s!"error: failed to write LUT outputs to '{dirStr}': {e}"
    return 1

  let t := compiled.tiling
  IO.println (
    s!"compiled {vh.info.target.name} ne_act {compiled.act.name} ({c}x{h}x{w}) " ++
    s!"to {dirStr}: hwx={vh.hwx.size}B l2={compiled.l2UseBytes}B direct={compiled.direct} " ++
    s!"tiling=(logNE={t.logNE},F={t.f},fat={t.fat},WU={t.wu},sh={t.shPref}..{t.shMax},TH={t.tileHeight})"
  )
  return 0

public def cmdCompilePool (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut opStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cStr : Option String := none
  let mut khStr : Option String := none
  let mut kwStr : Option String := none
  let mut shStr : Option String := none
  let mut swStr : Option String := none
  let mut padStr : String := "valid"
  let mut ptStr : Option String := none
  let mut pbStr : Option String := none
  let mut plStr : Option String := none
  let mut prStr : Option String := none
  let mut exclStr : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--op" :: tl =>
      match requireArgValue "--op" tl with
      | .ok (v, tl') => opStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--c" :: tl =>
      match requireArgValue "--c" tl with
      | .ok (v, tl') => cStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--kh" :: tl =>
      match requireArgValue "--kh" tl with
      | .ok (v, tl') => khStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--kw" :: tl =>
      match requireArgValue "--kw" tl with
      | .ok (v, tl') => kwStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--sh" :: tl =>
      match requireArgValue "--sh" tl with
      | .ok (v, tl') => shStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--sw" :: tl =>
      match requireArgValue "--sw" tl with
      | .ok (v, tl') => swStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pad" :: tl =>
      match requireArgValue "--pad" tl with
      | .ok (v, tl') => padStr := v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pt" :: tl =>
      match requireArgValue "--pt" tl with
      | .ok (v, tl') => ptStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pb" :: tl =>
      match requireArgValue "--pb" tl with
      | .ok (v, tl') => pbStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pl" :: tl =>
      match requireArgValue "--pl" tl with
      | .ok (v, tl') => plStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--pr" :: tl =>
      match requireArgValue "--pr" tl with
      | .ok (v, tl') => prStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--exclude-pad" :: tl =>
      match requireArgValue "--exclude-pad" tl with
      | .ok (v, tl') => exclStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-pool"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some oStr := opStr
    | do IO.eprintln "error: --op <max|avg> is required"; return 1
  let some poolOp := PoolKind.parse? oStr
    | do IO.eprintln s!"error: unknown pool op '{oStr}' (expected max or avg)"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cRaw := cStr
    | do IO.eprintln "error: --c <C> is required"; return 1
  let some khRaw := khStr
    | do IO.eprintln "error: --kh <KH> is required"; return 1
  let some kwRaw := kwStr
    | do IO.eprintln "error: --kw <KW> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let spec ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let c ← parsePosNat "--c" cRaw
      let kh ← parsePosNat "--kh" khRaw
      let kw ← parsePosNat "--kw" kwRaw
      let sh ← match shStr with | some s => parsePosNat "--sh" s | none => pure 1
      let sw ← match swStr with | some s => parsePosNat "--sw" s | none => pure 1
      let excl ← match exclStr with | some s => parseBoolArg "--exclude-pad" s | none => pure true
      let pad ← match padStr.toLower with
        | "valid" => pure PoolPad.valid
        | "same" => pure PoolPad.same
        | "custom" =>
          let pt ← match ptStr with | some s => parseNonNegNat "--pt" s | none => pure 0
          let pb ← match pbStr with | some s => parseNonNegNat "--pb" s | none => pure 0
          let pl ← match plStr with | some s => parseNonNegNat "--pl" s | none => pure 0
          let pr ← match prStr with | some s => parseNonNegNat "--pr" s | none => pure 0
          pure (PoolPad.custom pt pb pl pr)
        | other => throw s!"unknown --pad '{other}' (expected valid, same, or custom)"
      pure ({
        target := target, op := poolOp, dims := { c := c, h := h, w := w },
        kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
      } : PoolSpec)) with
    | .ok s => pure s
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compilePoolVerified spec with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-pool failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-pool failed: {e}"; return 1

  let manifest := renderPoolManifestJson compiled vh
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest
  catch e =>
    IO.eprintln s!"error: failed to write pool outputs to '{dirStr}': {e}"
    return 1

  IO.println (
    s!"compiled {vh.info.target.name} {spec.op.opName} ({spec.dims.c}x{spec.dims.h}x{spec.dims.w} -> " ++
    s!"{compiled.outDims.c}x{compiled.outDims.h}x{compiled.outDims.w}, k={spec.kh}x{spec.kw}, " ++
    s!"s={spec.sh}x{spec.sw}, pad={spec.pad.name}, backend={compiled.backend.name}) to {dirStr}: " ++
    s!"hwx={vh.hwx.size}B l2={compiled.l2UseBytes}B direct={compiled.direct}"
  )
  return 0

public def cmdCompileReduce (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut opStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut cStr : Option String := none
  let mut axesStr : Option String := none
  let mut epsStr : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--op" :: tl =>
      match requireArgValue "--op" tl with
      | .ok (v, tl') => opStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--c" :: tl =>
      match requireArgValue "--c" tl with
      | .ok (v, tl') => cStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--axes" :: tl =>
      match requireArgValue "--axes" tl with
      | .ok (v, tl') => axesStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--eps" :: tl =>
      match requireArgValue "--eps" tl with
      | .ok (v, tl') => epsStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-reduce"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some oStr := opStr
    | do IO.eprintln "error: --op <reduce_op> is required"; return 1
  let some redOp := ReduceOp.parse? oStr
    | do IO.eprintln s!"error: unknown reduce op '{oStr}'"; return 1
  let some hRaw := hStr
    | do IO.eprintln "error: --h <H> is required"; return 1
  let some wRaw := wStr
    | do IO.eprintln "error: --w <W> is required"; return 1
  let some cRaw := cStr
    | do IO.eprintln "error: --c <C> is required"; return 1
  let some axRaw := axesStr
    | do IO.eprintln "error: --axes <w|h|c|hw|cw|ch|chw> is required"; return 1
  let some axes := ReduceAxes.parse? axRaw
    | do IO.eprintln s!"error: invalid --axes '{axRaw}' (expected w, h, c, hw, cw, ch, or chw)"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let spec ← match (do
      let h ← parsePosNat "--h" hRaw
      let w ← parsePosNat "--w" wRaw
      let c ← parsePosNat "--c" cRaw
      let eps ← match epsStr with
        | some s =>
          let f ← parseFloatArg "--eps" s
          if f < 0.0 then
            throw s!"--eps must be >= 0, got '{s}'"
          let bits := floatToF16CanonicalZero f
          if !f16IsFinite bits then
            throw s!"--eps value {f} overflows finite fp16 range"
          pure bits
        | none => pure 0
      pure ({
        target := target, op := redOp, dims := { c := c, h := h, w := w },
        axes := axes, eps := eps
      } : ReduceSpec)) with
    | .ok s => pure s
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compileReduceVerified spec with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-reduce failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-reduce failed: {e}"; return 1

  let manifest := renderReduceManifestJson compiled vh
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest
  catch e =>
    IO.eprintln s!"error: failed to write reduce outputs to '{dirStr}': {e}"
    return 1

  IO.println (
    s!"compiled {vh.info.target.name} reduce {spec.op.name} axes={spec.axes.name} ({spec.dims.c}x{spec.dims.h}x{spec.dims.w} -> " ++
    s!"{compiled.outDims.c}x{compiled.outDims.h}x{compiled.outDims.w}, backend={compiled.backend.name}) to {dirStr}: " ++
    s!"hwx={vh.hwx.size}B l2={compiled.l2UseBytes}B direct={compiled.direct}"
  )
  return 0

public def cmdCompileView (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut opStr : Option String := none
  let mut nStr : Option String := none
  let mut cStr : Option String := none
  let mut hStr : Option String := none
  let mut wStr : Option String := none
  let mut permStr : Option String := none
  let mut beginStr : Option String := none
  let mut endStr : Option String := none
  let mut stepStr : Option String := none
  let mut axisStr : Option String := none
  let mut shapesStr : Option String := none
  let mut sizesStr : Option String := none
  let mut partStr : Option String := none
  let mut outShapeStr : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--op" :: tl =>
      match requireArgValue "--op" tl with
      | .ok (v, tl') => opStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--n" :: tl =>
      match requireArgValue "--n" tl with
      | .ok (v, tl') => nStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--c" :: tl =>
      match requireArgValue "--c" tl with
      | .ok (v, tl') => cStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--h" :: tl =>
      match requireArgValue "--h" tl with
      | .ok (v, tl') => hStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--w" :: tl =>
      match requireArgValue "--w" tl with
      | .ok (v, tl') => wStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--perm" :: tl =>
      match requireArgValue "--perm" tl with
      | .ok (v, tl') => permStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--begin" :: tl =>
      match requireArgValue "--begin" tl with
      | .ok (v, tl') => beginStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--end" :: tl =>
      match requireArgValue "--end" tl with
      | .ok (v, tl') => endStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--step" :: tl =>
      match requireArgValue "--step" tl with
      | .ok (v, tl') => stepStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--axis" :: tl =>
      match requireArgValue "--axis" tl with
      | .ok (v, tl') => axisStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--shapes" :: tl =>
      match requireArgValue "--shapes" tl with
      | .ok (v, tl') => shapesStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--sizes" :: tl =>
      match requireArgValue "--sizes" tl with
      | .ok (v, tl') => sizesStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--part" :: tl =>
      match requireArgValue "--part" tl with
      | .ok (v, tl') => partStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-shape" :: tl =>
      match requireArgValue "--out-shape" tl with
      | .ok (v, tl') => outShapeStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-view"
      IO.eprintln usage
      return 1
    | [] => break

  let some tStr := targetStr
    | do IO.eprintln "error: --target <h16|h17> is required"; return 1
  let some target := Target.parse? tStr
    | do IO.eprintln s!"error: unknown target '{tStr}' (expected h16 or h17)"; return 1
  let some opRaw := opStr
    | do IO.eprintln "error: --op <transpose|slice|concat|split|reshape> is required"; return 1
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let parseInShape := fun () => do
    let some hRaw := hStr | throw "--h <H> is required"
    let some wRaw := wStr | throw "--w <W> is required"
    let some cRaw := cStr | throw "--c <C> is required"
    let n ← match nStr with | some s => parsePosNat "--n" s | none => pure 1
    let c ← parsePosNat "--c" cRaw
    let h ← parsePosNat "--h" hRaw
    let w ← parsePosNat "--w" wRaw
    pure ({ n := n, c := c, h := h, w := w } : Shape4D)

  let (plan, perm?, axis?) ← match (do
      match opRaw.toLower with
      | "transpose" =>
        let sh ← parseInShape ()
        let some pRaw := permStr | throw "transpose requires --perm p0,p1,p2,p3"
        let perm ← parseNatCsv "--perm" pRaw true
        let vp ← planTranspose sh perm
        pure (vp, some perm, none)
      | "slice" =>
        let sh ← parseInShape ()
        let some bRaw := beginStr | throw "slice requires --begin b0,b1,b2,b3"
        let some eRaw := endStr | throw "slice requires --end e0,e1,e2,e3"
        let beg ← parseNatCsv "--begin" bRaw true
        let en ← parseNatCsv "--end" eRaw true
        let st ← match stepStr with
          | some sRaw => parseNatCsv "--step" sRaw false
          | none => pure #[1, 1, 1, 1]
        let vp ← planSlice sh beg en st
        pure (vp, none, none)
      | "concat" =>
        let some axRaw := axisStr | throw "concat requires --axis <1|2|3>"
        let ax ← parseNonNegNat "--axis" axRaw
        let some shRaw := shapesStr | throw "concat requires --shapes H0xW0xC0,H1xW1xC1,..."
        let toks := shRaw.splitOn ","
        let mut shs : Array Shape4D := Array.mkEmpty toks.length
        for tok in toks do
          shs := shs.push (← parseViewShapeToken tok)
        let vp ← planConcat shs ax
        pure (vp, none, some ax)
      | "split" =>
        let sh ← parseInShape ()
        let some axRaw := axisStr | throw "split requires --axis <1|2|3>"
        let ax ← parseNonNegNat "--axis" axRaw
        let some szRaw := sizesStr | throw "split requires --sizes s0,s1,..."
        let sizes ← parseNatCsv "--sizes" szRaw false
        let some pRaw := partStr | throw "split requires --part <idx>"
        let part ← parseNonNegNat "--part" pRaw
        let vp ← planSplitPart sh ax sizes part
        pure (vp, none, some ax)
      | "reshape" =>
        let sh ← parseInShape ()
        let some oRaw := outShapeStr | throw "reshape requires --out-shape No,Co,Ho,Wo"
        let oArr ← parseNatCsv "--out-shape" oRaw false
        let oSh ← Shape4D.ofArray oArr
        let vp ← planReshape sh oSh
        pure (vp, none, none)
      | other => throw s!"unknown view op '{other}' (expected transpose, slice, concat, split, or reshape)") with
    | .ok p => pure p
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compileViewVerified target opRaw.toLower plan perm? axis? with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-view failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-view failed: {e}"; return 1

  let manifest := renderViewManifestJson compiled vh
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest
  catch e =>
    IO.eprintln s!"error: failed to write view outputs to '{dirStr}': {e}"
    return 1

  let os := compiled.plan.outShape
  IO.println (
    s!"compiled {vh.info.target.name} view {compiled.plan.opName} (out={os.n}x{os.c}x{os.h}x{os.w}, " ++
    s!"tasks={vh.info.taskStream.taskCount}) to {dirStr}: hwx={vh.hwx.size}B l2_peak={compiled.l2PeakBytes}B"
  )
  return 0

public def cmdCompileMatmul (args : List String) : IO UInt32 := do
  let mut targetStr : Option String := none
  let mut bStr : Option String := none
  let mut mStr : Option String := none
  let mut kStr : Option String := none
  let mut nStr : Option String := none
  let mut transposeA := false
  let mut transposeB := false
  let mut scaleStr : Option String := none
  let mut outDir : Option String := none
  let mut rest := args

  while !rest.isEmpty do
    match rest with
    | "--target" :: tl =>
      match requireArgValue "--target" tl with
      | .ok (v, tl') => targetStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--b" :: tl =>
      match requireArgValue "--b" tl with
      | .ok (v, tl') => bStr := some v; rest := tl'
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
    | "--transpose-a" :: tl =>
      transposeA := true; rest := tl
    | "--transpose-b" :: tl =>
      transposeB := true; rest := tl
    | "--scale" :: tl =>
      match requireArgValue "--scale" tl with
      | .ok (v, tl') => scaleStr := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out-dir" :: tl | "--out" :: tl =>
      match requireArgValue "--out-dir" tl with
      | .ok (v, tl') => outDir := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for compile-matmul"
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
  let some dirStr := outDir
    | do IO.eprintln "error: --out-dir <dir> is required"; return 1

  let spec ← match (do
      let b ← match bStr with | some s => parsePosNat "--b" s | none => pure 1
      let m ← parsePosNat "--m" mRaw
      let k ← parsePosNat "--k" kRaw
      let n ← parsePosNat "--n" nRaw
      let scaleBits ← match scaleStr with
        | none => pure f16PosOne
        | some s =>
          let bits ← parseF16Arg "--scale" s
          if !f16IsFinite bits then
            throw s!"--scale '{s}' overflows finite fp16 range"
          pure bits
      pure ({
        b := b, m := m, k := k, n := n,
        transposeA := transposeA, transposeB := transposeB, scaleBits := scaleBits
      } : MatmulSpec)) with
    | .ok s => pure s
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let compiled ← match compileMatmulVerified target spec with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: compile-matmul failed: {e}"; return 1

  let vh ← match sealHwxWithTarget target compiled.hwx compiled.sections with
    | .ok v => pure v
    | .error e => IO.eprintln s!"error: compile-matmul failed: {e}"; return 1

  let manifest := renderMatmulManifestJson compiled vh
  let dir := System.FilePath.mk dirStr
  try
    writeVerifiedHwxBundle dir vh manifest
  catch e =>
    IO.eprintln s!"error: failed to write matmul outputs to '{dirStr}': {e}"
    return 1

  IO.println (
    s!"compiled {vh.info.target.name} matmul (B={spec.b}, M={spec.m}, K={spec.k}, N={spec.n}, " ++
    s!"trA={spec.transposeA}, trB={spec.transposeB}, tasks={vh.info.taskStream.taskCount}) to {dirStr}: " ++
    s!"hwx={vh.hwx.size}B scratch={compiled.scratchBytes}B l2_peak={compiled.l2PeakBytes}B"
  )
  return 0

end Vane.Cli
