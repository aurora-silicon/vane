import Test.Harness
import Vane.IR.Ops
import Vane.IR.Graph
import Vane.IR.Validate
import Vane.IR.Semantics
import Vane.IR.Passes.DCE
import Vane.IR.Passes.ViewSimplify
import Vane.IR.Passes.CoreFuse
import Vane.IR.Passes.Decompose
import Vane.Ane.Types
import Vane.Float16
import Vane.Reach
import Vane.Verify
import Vane.Backend.LayoutSelect
import Vane.Backend.ChannelSplit
import Vane.Backend.Cascade
import Vane.Backend.MemoryPlan
import Vane.Backend.ValidateCoreToAne
import Vane.Backend.ValidateNeAct
import Vane.Backend.ValidateDag
import Vane.Backend.ValidateStripDag
import Vane.Backend.ValidateWStripDag
import Vane.Backend.SyncAndEmit
import Vane.Graph
import Vane.Spec.Machine
import Vane.Spec.DagAneDesc
import Vane.Spec.CoreFp16Sem
import Vane.Spec.ConcurrentMachine
import Vane.Spec.MachineMicroOp
import Vane.Spec.FrozenStripE2E

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-!
# Stage 2 Strict Verified Tests — Pool/View Parity, Fail-Closed `--strict-verified`, & Real CNNs

Exercises:
1. Pure `Nat`-based `invF16 n == floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all `1 ≤ n ≤ 120`.
2. `pePool` (`max`/`avg`, `excludePad = true/false`, `2x2..5x5`), `nePool` (`max`/`avg`, `6x6`/`7x7`),
   and C-axis `cSlice`/`cConcat` (zero-copy & materialized, including `c = 1` / `h = 1`) under
   `strictVerified = true`, verified bit-exact against `coreFp16Sem` and `Machine.runProgram`.
3. Negative fail-closed rejection tests under `strictVerified = true`: `matmul`, `transpose`,
   unmodeled `elemUnary .log`, unsafe donation (`lastRead >= firstWrite`), and multi-output donation.
4. Positive real CNN end-to-end tests under `strictVerified = true`:
   - DnCNN-20 (20-layer `3x3` conv + residual skip with `StripMode.auto`)
   - ResNet block (`7x7` `s=2` stem + `3x3` `max_pool` `s=2` + `3x3` residual skip + `add` + `relu`)
   - MobileNet block (`3x3` depthwise + `1x1` pointwise `relu6` + `avg_pool`)
   - U-Net block (`3x3` conv + `2x2` `max_pool` + `cSlice` + `cConcat` skip merge + `1x1` conv)
-/

namespace V2StrictVerifiedTests

private def palette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff
]

private def mkTy (c h w : Nat) (dt : DType := .fp16) : TensorType :=
  { shape := #[1, c, h, w], dtype := dt }

private def mkF16Bytes (count seed : Nat) : ByteArray :=
  let pal : Array UInt16 := #[
    0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
    0x3000, 0xb000, 0x0000, 0x2c00, 0xac00, 0x3600
  ]
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * count)
    for i in [:count] do
      let w := pal.getD ((i * 7 + seed * 5 + 3) % pal.size) 0x3400
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def mkTensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % palette.size
    palette.getD idx 0x3c00

private def mkCoreEnv (g : SSAGraph CoreOp) (seed : Nat) : Except String (Env UInt16) := do
  let mut env : Env UInt16 := Env.empty
  for h : i in [:g.inputs.size] do
    let (vid, _, ty) := g.inputs[i]
    let some d := parseDims4D? ty.shape
      | throw s!"mkCoreEnv: input %{vid} does not have positive 4D shape {ty.shape.toList}"
    env := Env.set env vid (tensorToTensorVal d (mkTensor d (seed + i * 17)))
  pure env

/-- Materialize a `TensorVal UInt16` closure into a flat `Array UInt16` so deep graphs evaluate in
    O(depth) rather than re-evaluating exponential nested closures while remaining 100%
    extensionally identical to `coreFp16Sem`. -/
private def materializeTensorVal (tv : TensorVal UInt16) : TensorVal UInt16 :=
  let arr := Array.ofFn tv.data
  { tv with data := fun i => arr[i.val]! }

/-- Memoizing evaluator for `coreFp16Sem`: calls `coreFp16Sem.evalOp` node-by-node and
    materializes each output `TensorVal` into an `Array UInt16`. -/
private def evalGraphOutputsMemo (g : SSAGraph CoreOp) (env : Env UInt16) :
    Option (List (TensorVal UInt16)) := do
  if !inputShapesMatch env g.inputs.toList then
    none
  let mut curEnv := env
  for (vid, _, _) in g.inputs do
    match curEnv vid with
    | some tv => curEnv := Env.set curEnv vid (materializeTensorVal tv)
    | none => none
  for nd in g.nodes do
    let inVals ← lookupAll curEnv nd.inputs.toList
    let outTys := nd.outputs.toList.map Prod.snd
    let outVals ← coreFp16Sem.evalOp nd.op inVals outTys
    if !shapesMatch nd.outputs.toList outVals then
      none
    let memoVals := outVals.map materializeTensorVal
    curEnv := bindOutputs curEnv nd.outputs.toList memoVals
  lookupAll curEnv g.outputs.toList

/-- Compile `g0` through the full strict-verified pipeline (`validateGraph → dce → viewSimplify →
    lowerCoreToAne { strictVerified := true } → compileAneProgram ... true`)
    and optionally cross-check `Machine.runProgram` + `Machine.runBytes` bit-for-bit against
    `evalGraphOutputsMemo` (and, on shallow tests where `checkUnmemo = true`, verify
    `evalGraphOutputsMemo == evalGraphOutputs coreFp16Sem`). -/
private def checkStrictE2E (label : String) (g0 : SSAGraph CoreOp) (seed : Nat)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (fuel : Nat := 2) (checkRun : Bool := true) (checkUnmemo : Bool := true) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 { strictVerified := true }
  let (aneOut, cm) ← compileAneProgram aneProg stripMode allowW true
  if checkRun then
    if hCore : CoreDagGraph g2 then
      let env ← mkCoreEnv g0 seed
      let some [yCore] := evalGraphOutputsMemo g0 env
        | throw s!"{label}: evalGraphOutputsMemo g0 failed"
      if checkUnmemo then
        let some [yUnmemo] := evalGraphOutputs coreFp16Sem g0 env
          | throw s!"{label}: evalGraphOutputs coreFp16Sem g0 failed"
        if hShEq : yUnmemo.shape = yCore.shape then
          for hIdx : i in [:shapeProd yCore.shape] do
            let vMemo := yCore.data ⟨i, hIdx.upper⟩
            let vOrig := yUnmemo.data ⟨i, hShEq ▸ hIdx.upper⟩
            if vMemo != vOrig then
              throw s!"{label}: evalGraphOutputsMemo mismatch vs evalGraphOutputs at flat idx {i}: memo={vMemo}, orig={vOrig}"
        else
          throw s!"{label}: evalGraphOutputsMemo shape {yCore.shape} != evalGraphOutputs shape {yUnmemo.shape}"
      let some inSurfs := coreInputSurfaces g2 hCore env
        | throw s!"{label}: coreInputSurfaces g2 failed"
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let yHwx := outSurfs[0]!
      let d := coreDagOutDims g2 hCore
      if hsh : yCore.shape = [1, d.c, d.h, d.w] then
        for ch in [:d.c] do
          for r in [:d.h] do
            for col in [:d.w] do
              if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                let chF : Fin d.c := ⟨ch, hc.1⟩
                let rF : Fin d.h := ⟨r, hc.2.1⟩
                let colF : Fin d.w := ⟨col, hc.2.2⟩
                let got := elem d yHwx chF rF colF
                let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d chF rF colF⟩
                if got != some want then
                  throw s!"{label}: runProgram mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
        let inBytes := inSurfs.map bytesOfSurface
        let outBytesArr ← Machine.runBytes cm.hwx inBytes
        if outBytesArr.size != 1 then
          throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
        let wantBytes := bytesOfSurface (surfaceOf d (tensorValToTensor d yCore hsh))
        if outBytesArr[0]! != wantBytes then
          throw s!"{label}: Machine.runBytes mismatch vs coreFp16Sem"
      else
        throw s!"{label}: yCore shape {yCore.shape} != [1, {d.c}, {d.h}, {d.w}]"
    else
      throw s!"{label}: post-pass graph g2 failed CoreDagGraph despite strictVerified=true"
  pure (aneProg, aneOut, cm)

private def expectStrictRejected (label : String) (g0 : SSAGraph CoreOp)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (donations : Array (Nat × Nat) := #[]) : Except String Unit := do
  let res : Except String Unit := do
    let aneProg ← lowerCoreToAne g0 { strictVerified := true, donations := donations }
    let _ ← compileAneProgram aneProg stripMode allowW true
    pure ()
  match res with
  | .ok () => throw s!"{label}: expected strictVerified=true rejection, but compilation succeeded"
  | .error _ => pure ()

private def expectErrorContains {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needle}, but succeeded"
  | .error msg =>
    if (msg.splitOn needle).length > 1 then pure ()
    else throw s!"{label}: expected error containing {repr needle}, got {repr msg}"

/-- Verify `Machine.runProgram` (and `runProgramConcurrent` / `runProgramConcurrentDonated` when
    `checkConc = true`) against `evalGraphOutputsMemo` across ALL packed outputs (`outputs.size ≥ 1`). -/
private def verifyMultiRunExact (label : String) (g0 g2 : SSAGraph CoreOp)
    (cm : CompiledMachineProgram) (donations : Array (Nat × Nat)) (seed : Nat)
    (checkConc : Bool := false) : Except String Unit := do
  if hCore : MultiCoreDagGraph g2 then
    let env ← mkCoreEnv g0 seed
    let some ysCore := evalGraphOutputsMemo g0 env
      | throw s!"{label}: evalGraphOutputsMemo g0 failed"
    let outs := multiCoreDagOuts g2 hCore
    if hLen : ysCore.length = outs.size then
      let some inSurfs := multiCoreInputSurfaces g2 hCore env
        | throw s!"{label}: multiCoreInputSurfaces g2 failed"
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let yHwx := outSurfs[0]!
      for hOi : oi in [:outs.size] do
        let outSpec := outs[oi]
        let yCore := ysCore[oi]'(hLen.symm ▸ hOi.upper)
        let d := outSpec.dims
        let byteOff := packedOutOffset outs oi
        if hsh : yCore.shape = [1, d.c, d.h, d.w] then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let chF : Fin d.c := ⟨ch, hc.1⟩
                  let rF : Fin d.h := ⟨r, hc.2.1⟩
                  let colF : Fin d.w := ⟨col, hc.2.2⟩
                  let got := elemAt d byteOff yHwx chF rF colF
                  let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d chF rF colF⟩
                  if got != some want then
                    throw s!"{label}: output[{oi}] mismatch at ({ch},{r},{col}) (off={byteOff}): got={repr got}, want={repr (some want)}"
        else
          throw s!"{label}: output[{oi}] shape {yCore.shape} != [1, {d.c}, {d.h}, {d.w}]"
      if checkConc || !donations.isEmpty then
        let machDons := cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx)
        if machDons != donations then
          throw s!"{label}: machine donations {repr machDons} != expected {repr donations}"
        let tr := seqTrace cm.verifySummary.total
        let concSurfs ← runProgramConcurrent cm.hwx cm.info inSurfs tr
        let donSurfs ← runProgramConcurrentDonated cm.hwx cm.info donations.toList inSurfs tr
        if concSurfs != #[yHwx] then
          throw s!"{label}: runProgramConcurrent mismatch vs Machine.runProgram"
        if donSurfs != #[yHwx] then
          throw s!"{label}: runProgramConcurrentDonated mismatch vs Machine.runProgram"
    else
      throw s!"{label}: evalGraphOutputsMemo returned {ysCore.length} outputs, expected {outs.size}"
  else
    throw s!"{label}: post-pass graph g2 failed MultiCoreDagGraph despite strictVerified=true"

/-- Compile multi-output / SOK / donated / stripped `g0` under `strictVerified = true` and verify
    bit-exact equivalence against `coreFp16Sem`. -/
private def checkStrictMultiE2E (label : String) (g0 : SSAGraph CoreOp) (seed : Nat)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (donations : Array (Nat × Nat) := #[]) (placement : EdgePlacementMode := .auto)
    (fuel : Nat := 2) (checkRun : Bool := true) (checkConc : Bool := false) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 {
    strictVerified := true
    donations := donations
    placement := placement
  }
  let (aneOut, cm) ← compileAneProgram aneProg stripMode allowW true
  if checkRun then
    verifyMultiRunExact label g0 g2 cm donations seed checkConc
  pure (aneProg, aneOut, cm)

/-- Compile an `H = 1` graph with explicit W-strip width `stripW` through `unrollWStripCascade` +
    `planMemory` + `syncAndEmit` + `finalizeAneCompile ... true` and verify bit-exact equivalence. -/
private def checkStrictWStripFixed (label : String) (g0 : SSAGraph CoreOp) (stripW seed : Nat)
    (checkRun : Bool := true) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) 2
  let aneProg ← lowerCoreToAne g2 { strictVerified := true }
  let aneSplit ← Vane.Backend.ChannelSplit.channelSplitPass aneProg
  let aneW ← Vane.Backend.Cascade.unrollWStripCascade aneSplit stripW
  let mp ← Vane.Backend.MemoryPlan.planMemory aneW
  let cm ← syncAndEmit mp
  let (aneOut, cm) ← finalizeAneCompile aneProg aneW cm true
  if aneOut.stripAxis != 3 || aneOut.stripCount <= 1 then
    throw s!"{label}: expected W-strip (axis=3, count>1), got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
  if checkRun then
    verifyMultiRunExact label g0 g2 cm #[] seed false
  pure (aneProg, aneOut, cm)

/-- Build a 20-layer DnCNN-20 CoreIR graph (`3x3` conv × 20 with ReLU on layers 1..19 + residual skip `x - noise`). -/
private def mkDnCNN20 (tgt : Target) (cMid h w : Nat) : SSAGraph CoreOp := Id.run do
  let tyIn := mkTy 1 h w
  let tyMid := mkTy cMid h w
  let mut nodes : Array (IRNode CoreOp) := #[]
  let mut nextId : ValueId := 1
  let mut prevId : ValueId := 0
  -- Layer 0: 1 -> cMid, 3x3 conv + relu
  let w0Id := nextId; nextId := nextId + 1
  let b0Id := nextId; nextId := nextId + 1
  let y0Id := nextId; nextId := nextId + 1
  nodes := nodes.push {
    name := "w0", op := .const (.fp16 (mkF16Bytes (cMid * 1 * 9) 1)),
    inputs := #[], outputs := #[(w0Id, { shape := #[cMid, 1, 3, 3], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "b0", op := .const (.fp16 (mkF16Bytes cMid 2)),
    inputs := #[], outputs := #[(b0Id, { shape := #[cMid], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "conv0", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
    inputs := #[prevId, w0Id, b0Id], outputs := #[(y0Id, tyMid)]
  }
  prevId := y0Id
  -- Layers 1..18: cMid -> cMid, 3x3 conv + relu
  for l in [1:19] do
    let wId := nextId; nextId := nextId + 1
    let bId := nextId; nextId := nextId + 1
    let yId := nextId; nextId := nextId + 1
    nodes := nodes.push {
      name := s!"w{l}", op := .const (.fp16 (mkF16Bytes (cMid * cMid * 9) (l * 3 + 1))),
      inputs := #[], outputs := #[(wId, { shape := #[cMid, cMid, 3, 3], dtype := .fp16 })]
    }
    nodes := nodes.push {
      name := s!"b{l}", op := .const (.fp16 (mkF16Bytes cMid (l * 3 + 2))),
      inputs := #[], outputs := #[(bId, { shape := #[cMid], dtype := .fp16 })]
    }
    nodes := nodes.push {
      name := s!"conv{l}", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
      inputs := #[prevId, wId, bId], outputs := #[(yId, tyMid)]
    }
    prevId := yId
  -- Layer 19: cMid -> 1, 3x3 conv (linear)
  let w19Id := nextId; nextId := nextId + 1
  let b19Id := nextId; nextId := nextId + 1
  let y19Id := nextId; nextId := nextId + 1
  nodes := nodes.push {
    name := "w19", op := .const (.fp16 (mkF16Bytes (1 * cMid * 9) 91)),
    inputs := #[], outputs := #[(w19Id, { shape := #[1, cMid, 3, 3], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "b19", op := .const (.fp16 (mkF16Bytes 1 92)),
    inputs := #[], outputs := #[(b19Id, { shape := #[1], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "conv19", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none,
    inputs := #[prevId, w19Id, b19Id], outputs := #[(y19Id, tyIn)]
  }
  -- Residual skip: out = x - y19
  let outId := nextId
  nodes := nodes.push {
    name := "res_sub", op := .elemBinary .sub,
    inputs := #[0, y19Id], outputs := #[(outId, tyIn)]
  }
  return { target := tgt, inputs := #[(0, "x", tyIn)], nodes := nodes, outputs := #[outId] }

/-- Directly patch 16-bit word `wordIdx` of the fused LUT embedded at the start of every active
    kernel chunk of conv task `taskIdx` in `__KERN_0` (failing closed if `kernelBaseLo/Hi` or
    active chunk slots are absent). -/
private def patchConvTaskLutWord (hwx : ByteArray) (info : HwxInfo) (taskIdx wordIdx : Nat)
    (newWord : UInt16) : Except String ByteArray := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[taskIdx]?
    | throw s!"patchConvTaskLutWord: missing task {taskIdx} (total={tasks.size})"
  let some wLo := task.writes.find? (·.byteAddr == regKernelBaseLo)
    | throw s!"patchConvTaskLutWord: task {taskIdx} missing regKernelBaseLo"
  let some wHi := task.writes.find? (·.byteAddr == regKernelBaseHi)
    | throw s!"patchConvTaskLutWord: task {taskIdx} missing regKernelBaseHi"
  let kernBaseOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  let some kSec := info.kernelSection
    | throw "patchConvTaskLutWord: missing __KERN_0"
  let mut out := hwx
  let mut patched : Nat := 0
  for s in [:16] do
    if let some sw := task.writes.find? (·.byteAddr == regChunkSlot s) then
      let en ← decodeFieldChecked chunkSlotLayout sw.value "enable"
      if en == 1 then
        let some ow := task.writes.find? (·.byteAddr == regChunkOffset s)
          | throw s!"patchConvTaskLutWord: task {taskIdx} active slot {s} missing chunkOffset"
        let off := kSec.offset.toNat + kernBaseOff + ow.value.toNat + 2 * wordIdx
        out ← putU16LE out off newWord
        patched := patched + 1
  if patched == 0 then
    throw s!"patchConvTaskLutWord: task {taskIdx} had zero active kernel chunk slots"
  pure out

private def checkM1FusionRegression : Except String Unit := do
  -- 7a. ONNX `x * Sigmoid(x)` stays unfused under `strictVerified := true` (vs fused to `silu` when false)
  let gOnnxSilu := pbGraph "onnx_xsigmoid"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[]
    #[pbNode "Sigmoid" "sig" #["x"] #["s"],
      pbNode "Mul" "mul" #["x", "s"] #["y"]]
  let mSilu ← parseOnnx (pbWrapModel 17 gOnnxSilu)
  let lrSiluFused ← lowerOnnx mSilu { target := .h16, strictVerified := false }
  if lrSiluFused.coreGraph.nodes.size != 1 then
    throw s!"7a non-strict expected 1 fused silu node, got {lrSiluFused.coreGraph.nodes.size}"
  let lrSiluStrict ← lowerOnnx mSilu { target := .h16, strictVerified := true }
  if lrSiluStrict.coreGraph.nodes.size != 2 || lrSiluStrict.summary.fusedActCount != 0 then
    throw s!"7a strict lowerOnnx unexpectedly fused x*sigmoid(x): nodes={lrSiluStrict.coreGraph.nodes.size}, fusedAct={lrSiluStrict.summary.fusedActCount}"
  let coSiluStrict ← compileOnnx mSilu { target := .h16, strictVerified := true }
  if coSiluStrict.lowered.coreGraph.nodes.size != 2 || coSiluStrict.compiled.taskCount != 2 then
    throw s!"7a strict compileOnnx expected 2 unfused nodes & 2 tasks, got nodes={coSiluStrict.lowered.coreGraph.nodes.size}, tasks={coSiluStrict.compiled.taskCount}"
  -- Bit-exact check vs unfused `coreFp16Sem`
  if hCoreSilu : MultiCoreDagGraph coSiluStrict.lowered.coreGraph then
    let envSilu ← mkCoreEnv coSiluStrict.lowered.coreGraph 911
    let some [ySiluCore] := evalGraphOutputsMemo coSiluStrict.lowered.coreGraph envSilu
      | throw "7a evalGraphOutputsMemo failed"
    let some inSiluSurfs := multiCoreInputSurfaces coSiluStrict.lowered.coreGraph hCoreSilu envSilu
      | throw "7a multiCoreInputSurfaces failed"
    let outSiluSurfs ← Machine.runProgram coSiluStrict.compiled.hwx coSiluStrict.compiled.info inSiluSurfs
    let some outSpecSilu := (multiCoreDagOuts coSiluStrict.lowered.coreGraph hCoreSilu)[0]?
      | throw "7a missing output spec"
    let dSilu := outSpecSilu.dims
    if hsh : ySiluCore.shape = [1, dSilu.c, dSilu.h, dSilu.w] then
      for ch in [:dSilu.c] do
        for r in [:dSilu.h] do
          for col in [:dSilu.w] do
            if hc : ch < dSilu.c ∧ r < dSilu.h ∧ col < dSilu.w then
              let got := elem dSilu outSiluSurfs[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
              let want := ySiluCore.data ⟨flatIdx4D dSilu ch r col, hsh ▸ flatIdx4D_lt dSilu ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩⟩
              if got != some want then
                throw s!"7a strict x*sigmoid(x) mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
    else
      throw "7a shape mismatch"
  else
    throw "7a strict coreGraph failed MultiCoreDagGraph"

  -- 7b. ONNX `Conv(x, w, b) -> Pow(-0.5)` (`rsqrt(0)`) & `Conv(x, w, b) -> HardSigmoid(0.2, 0.0)` (shifted LUT)
  let wConv := Array.replicate (4 * 4 * 1 * 1) 0.25
  let bConv := #[0.1, -0.2, 0.3, 0.05]
  let gOnnxConvRsqrt := pbGraph "onnx_conv_rsqrt"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv,
      pbF32Tensor "exp" #[] #[-0.5]]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "Pow" "rsqrt0" #["c0", "exp"] #["y"]]
  let mConvRsqrt ← parseOnnx (pbWrapModel 17 gOnnxConvRsqrt)
  let lrCrFused ← lowerOnnx mConvRsqrt { target := .h16, strictVerified := false }
  if lrCrFused.summary.fusedActCount != 1 then
    throw s!"7b non-strict conv+bias->rsqrt expected fusedActCount=1, got {lrCrFused.summary.fusedActCount}"
  let coCrStrict ← compileOnnx mConvRsqrt { target := .h16, strictVerified := true }
  if coCrStrict.lowered.summary.fusedActCount != 0 || coCrStrict.compiled.taskCount != 2 then
    throw s!"7b strict compileOnnx conv+bias->rsqrt unexpectedly fused: fusedAct={coCrStrict.lowered.summary.fusedActCount}, tasks={coCrStrict.compiled.taskCount}"

  let gOnnxConvHs := pbGraph "onnx_conv_hardsigmoid"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "HardSigmoid" "hs0" #["c0"] #["y"] #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.0]]
  let mConvHs ← parseOnnx (pbWrapModel 17 gOnnxConvHs)
  let lrHsFused ← lowerOnnx mConvHs { target := .h16, strictVerified := false }
  if lrHsFused.summary.fusedActCount != 1 then
    throw s!"7b non-strict conv+bias->hardsigmoid expected fusedActCount=1, got {lrHsFused.summary.fusedActCount}"
  let coHsStrict ← compileOnnx mConvHs { target := .h16, strictVerified := true }
  if coHsStrict.lowered.summary.fusedActCount != 0 || coHsStrict.compiled.taskCount != 2 then
    throw s!"7b strict compileOnnx conv+bias->hardsigmoid unexpectedly fused: fusedAct={coHsStrict.lowered.summary.fusedActCount}, tasks={coHsStrict.compiled.taskCount}"

  -- 7c. HighOp `Conv(x, w, b) -> rsqrt(1e-3)` via `runStandardPipeline` with `enableFusion := true` vs `false`
  let gHiConvRsqrt1e3 : SSAGraph HighOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "w", op := .core (.const (.fp16 (mkF16Bytes (4 * 4 * 1) 912))),
        inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
      { name := "b", op := .core (.const (.fp16 (mkF16Bytes 4 913))),
        inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
      { name := "c", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
        inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] },
      { name := "r", op := .core (.lut (.lut (.rsqrt 1e-3))),
        inputs := #[3], outputs := #[(4, mkTy 4 4 8)] }
    ]
    outputs := #[4]
  }
  let pipeFused ← runStandardPipeline gHiConvRsqrt1e3 { enableFusion := true }
  if pipeFused.stats.fusedActCount != 1 then
    throw s!"7c enableFusion=true expected fusedActCount=1, got {pipeFused.stats.fusedActCount}"
  let pipeStrict ← runStandardPipeline gHiConvRsqrt1e3 { enableFusion := false }
  if pipeStrict.stats.fusedActCount != 0 then
    throw s!"7c enableFusion=false expected fusedActCount=0, got {pipeStrict.stats.fusedActCount}"
  let (_, _, cmUnfused) ← checkStrictMultiE2E "7c-unfused-conv-rsqrt-1e-3" pipeStrict.coreGraph 914
  if cmUnfused.verifySummary.total != 2 then
    throw s!"7c strict conv+bias->rsqrt(1e-3) expected 2 unfused tasks, got {cmUnfused.verifySummary.total}"
  pure ()

private def checkRealSiliconFixes : Except String Unit := do
  -- 8a. Standalone vs fused conv `scaled_tanh(1.0, 1e-6)` on edge inputs including `0x7c00..0x7fff`
  let lpSt ← buildLutTable (.scaledTanh 1.0 1e-6)
  let tblSt ← decodeLutBytes lpSt.bytes 0
  let sa7c00 := tblSt.eval lpSt.preScaleBits none 0x7c00 false
  let sa7c01 := tblSt.eval lpSt.preScaleBits none 0x7c01 false
  let sa7fff := tblSt.eval lpSt.preScaleBits none 0x7fff false
  let fc7c00 := tblSt.eval lpSt.preScaleBits none 0x7c00 true
  let fc7c01 := tblSt.eval lpSt.preScaleBits none 0x7c01 true
  let fc7fff := tblSt.eval lpSt.preScaleBits none 0x7fff true
  let fcFc00 := tblSt.eval lpSt.preScaleBits none 0xfc00 true
  let fcFfff := tblSt.eval lpSt.preScaleBits none 0xffff true
  if !(f16IsFinite sa7c00 && f16IsFinite sa7c01 && f16IsFinite sa7fff &&
       f16Ord sa7c00 < f16Ord 0x3c00 && sa7c00 != sa7fff) then
    throw s!"8a standalone scaled_tanh(1,1e-6) exp=31 raw preScale failed: 7c00->{toHex sa7c00.toNat}, 7c01->{toHex sa7c01.toNat}, 7fff->{toHex sa7fff.toNat}"
  if fc7c00 != 0x3c00 || fc7c01 != 0x3c00 || fc7fff != 0x3c00 ||
     fcFc00 != 0xbc00 || fcFfff != 0xbc00 then
    throw s!"8a fused conv scaled_tanh(1,1e-6) sticky +/-Inf failed: +Inf->{toHex fc7c00.toNat}, 7fff->{toHex fc7fff.toNat}, -Inf->{toHex fcFc00.toNat}"
  let edgeWords : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x3c00, 0xbc00, 0x7bff, 0xfbff,
    0x7c00, 0x7c01, 0x7dff, 0x7e00, 0x7fff, 0xfc00, 0xfc01, 0xffff
  ]
  let gSaSt : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[{ name := "st", op := .lut (.lut (.scaledTanh 1.0 1e-6)), inputs := #[0], outputs := #[(1, mkTy 2 2 4)] }]
    outputs := #[1]
  }
  let aneSaSt ← lowerCoreToAne gSaSt { strictVerified := true }
  let (_, cmSaSt) ← compileAneProgram aneSaSt .off true true
  let dEdge : TensorDims := { c := 2, h := 2, w := 4 }
  let tEdge : Tensor UInt16 dEdge := fun ch r col =>
    edgeWords.getD (ch.val * 8 + r.val * 4 + col.val) 0x0000
  let outSaSt ← Machine.runProgram cmSaSt.hwx cmSaSt.info #[surfaceOf dEdge tEdge]
  for ch in [:2] do
    for r in [:2] do
      for col in [:4] do
        if hc : ch < 2 ∧ r < 2 ∧ col < 4 then
          let u := tEdge ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let got := elem dEdge outSaSt[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let want := tblSt.eval lpSt.preScaleBits none u false
          if got != some want then
            throw s!"8a standalone HWX scaled_tanh(1,1e-6) mismatch on {toHex u.toNat}: got={repr got}, want={toHex want.toNat}"
  let wBig := Vane.Graph.u16ArrayToBytes #[0x7bff, 0x7bff, 0x7bff, 0x7bff]
  let gFcSt : SSAGraph CoreOp := {
    target := .h17
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[
      { name := "w", op := .const (.fp16 wBig), inputs := #[], outputs := #[(1, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
      { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.scaledTanh 1.0 1e-6)),
        inputs := #[0, 1], outputs := #[(2, mkTy 2 2 4)] }
    ]
    outputs := #[2]
  }
  let _ ← checkStrictE2E "8a-fused-conv-scaled-tanh-1e-6" gFcSt 921

  -- 8b. `rsqrt(1e-5)` (subnormal shift `0x00a8`): standalone and fused conv on H16 & H17
  let lpR5 ← buildLutTable (.rsqrt 1e-5)
  if lpR5.inputShiftBits != some 0x00a8 then
    throw s!"8b rsqrt(1e-5) expected inputShiftBits = some 0x00a8, got {repr lpR5.inputShiftBits}"
  for tgt in #[Target.h16, Target.h17] do
    let gR5Sa : SSAGraph CoreOp := {
      target := tgt
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r5", op := .lut (.lut (.rsqrt 1e-5)), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let _ ← checkStrictE2E s!"8b-{tgt.name}-standalone-rsqrt-1e-5" gR5Sa 922
    for hasBias in #[true, false] do
      let mut nodes : Array (IRNode CoreOp) := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 923)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] }
      ]
      if hasBias then
        nodes := nodes.push
          { name := "b", op := .const (.fp16 (mkF16Bytes 4 924)),
            inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] }
        nodes := nodes.push
          { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-5)),
            inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      else
        nodes := nodes.push
          { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.rsqrt 1e-5)),
            inputs := #[0, 1], outputs := #[(3, mkTy 4 4 8)] }
      let gR5Fc : SSAGraph CoreOp := {
        target := tgt, inputs := #[(0, "x", mkTy 4 4 8)], nodes := nodes, outputs := #[3]
      }
      let _ ← checkStrictE2E s!"8b-{tgt.name}-fused-rsqrt-1e-5-bias={hasBias}" gR5Fc 925

  -- 8c. `sym == 0x80` sign override semantics
  let tbl80 : LutTable := {
    lo := 0xfc00, hi := 0x7c00, outLo := 0xbc00, outHi := 0x3c00,
    ys := Array.replicate 33 0xbc00,
    ls := 0x0000, li := 0xbc00, rs := 0x0000, ri := 0xbc00,
    k := 0x0040, mode := 0x0081
  }
  if tbl80.eval 0x3c00 none 0x0000 false != 0xbc00 then
    throw s!"8c sym=0x80 x=+0 failed: got {toHex (tbl80.eval 0x3c00 none 0x0000 false).toNat}"
  if tbl80.eval 0x3c00 none 0x8000 false != 0xbc00 then
    throw s!"8c sym=0x80 x=-0 failed: got {toHex (tbl80.eval 0x3c00 none 0x8000 false).toNat}"
  if tbl80.eval 0x3c00 none 0x3c00 false != 0xbc00 then
    throw s!"8c sym=0x80 x=+1 res=-1 failed: got {toHex (tbl80.eval 0x3c00 none 0x3c00 false).toNat}"
  if tbl80.eval 0x3c00 none 0xbc00 false != 0x3c00 then
    throw s!"8c sym=0x80 x=-1 res=-1 failed: got {toHex (tbl80.eval 0x3c00 none 0xbc00 false).toNat}"
  let tbl80Pos : LutTable := {
    lo := 0xfc00, hi := 0x7c00, outLo := 0x3800, outHi := 0x3800,
    ys := Array.replicate 33 0x3800,
    ls := 0x0000, li := 0x3800, rs := 0x0000, ri := 0x3800,
    k := 0x0040, mode := 0x0081
  }
  if tbl80Pos.eval 0x3c00 none 0x0000 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=+0 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x0000 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0x8000 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=-0 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x8000 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0x3c00 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=+1 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x3c00 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0xbc00 false != 0x3800 then
    throw s!"8c sym=0x80 pos x=-1 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0xbc00 false).toNat}"

  -- 8d. `decodeLutBytes` rejects negative `lo` on `base ∈ {0x05 (sqrt), 0x06 (rsqrt), 0x09 (log2)}`
  for (tag, lspec) in #[("sqrt", LutSpec.sqrt), ("rsqrt", LutSpec.rsqrt 0.0), ("log2", LutSpec.log2)] do
    let lp ← buildLutTable lspec
    let badBytes ← putU16LE lp.bytes 0 0xbc00
    expectErrorContains s!"8d-neg-lo-{tag}" "requires lo >= 0" (decodeLutBytes badBytes 0)

private def checkGeneralLutTableSanity : Except String Unit := do
  let checkLutOp (tag : String) (spec : LutSpec) (xs : Array Float) (ref : Float → Float)
      (absTol relTol : Float) : Except String Unit := do
    let lp ← buildLutTable spec
    let tbl ← decodeLutBytes lp.bytes 0
    if tbl.ys.size != 33 then
      throw s!"{tag}: expected 33 LUT samples, got {tbl.ys.size}"
    for x in xs do
      let u := floatToF16CanonicalZero x
      let xF := f16ToFloat u
      let gotBits := tbl.eval lp.preScaleBits lp.inputShiftBits u false
      let got := f16ToFloat gotBits
      let want := ref xF
      let err := Float.abs (got - want)
      let lim := max absTol (relTol * Float.abs want)
      if err > lim || got.isNaN then
        throw s!"{tag} at x={xF} ({toHex u.toNat}): got={got} ({toHex gotBits.toNat}), want={want}, err={err} > lim={lim}"
  let stdGrid : Array Float := #[-4.0, -2.5, -1.5, -0.75, -0.25, 0.0, 0.25, 0.75, 1.5, 2.5, 4.0]
  let posGrid : Array Float := #[0.0625, 0.25, 0.5, 1.0, 2.0, 4.0, 16.0, 64.0]
  let nzGrid : Array Float := #[-8.0, -2.0, -0.5, -0.25, 0.25, 0.5, 2.0, 8.0]
  checkLutOp "leaky_relu" (.leakyRelu 0.01) stdGrid (fun x => if x < 0.0 then 0.01 * x else x) 0.01 0.02
  checkLutOp "hard_sigmoid_0.5" (.hardSigmoid 0.2 0.5) stdGrid (fun x => max 0.0 (min 1.0 (0.2 * x + 0.5))) 0.01 0.02
  checkLutOp "hard_sigmoid_0.0" (.hardSigmoid 0.2 0.0) stdGrid (fun x => max 0.0 (min 1.0 (0.2 * x))) 0.01 0.02
  checkLutOp "elu" (.elu 1.0) stdGrid (fun x => if x >= 0.0 then x else Float.exp x - 1.0) 0.02 0.02
  checkLutOp "tanh" .tanh stdGrid Float.tanh 0.02 0.02
  checkLutOp "scaled_tanh_pos" (.scaledTanh 1.7159 0.6667) stdGrid (fun x => 1.7159 * Float.tanh (0.6667 * x)) 0.03 0.02
  checkLutOp "scaled_tanh_neg" (.scaledTanh (-1.5) 0.5) stdGrid (fun x => -1.5 * Float.tanh (0.5 * x)) 0.03 0.02
  let erfPts : Array (Float × Float) := #[
    (-2.0, -0.995322), (-1.0, -0.842701), (-0.5, -0.520500), (0.0, 0.0),
    (0.5, 0.520500), (1.0, 0.842701), (2.0, 0.995322)
  ]
  let lpErf ← buildLutTable .erf
  let tblErf ← decodeLutBytes lpErf.bytes 0
  for (x, want) in erfPts do
    let u := floatToF16CanonicalZero x
    let got := f16ToFloat (tblErf.eval lpErf.preScaleBits lpErf.inputShiftBits u false)
    if Float.abs (got - want) > 0.02 then
      throw s!"erf at x={x}: got={got}, want={want}"
  checkLutOp "sigmoid" .sigmoid stdGrid (fun x => 1.0 / (1.0 + Float.exp (-x))) 0.02 0.02
  let geluPts : Array (Float × Float) := #[
    (-2.0, -0.045500), (-1.0, -0.158655), (-0.5, -0.154269), (0.0, 0.0),
    (0.5, 0.345731), (1.0, 0.841345), (2.0, 1.954500)
  ]
  let lpGelu ← buildLutTable .gelu
  let tblGelu ← decodeLutBytes lpGelu.bytes 0
  for (x, want) in geluPts do
    let u := floatToF16CanonicalZero x
    let got := f16ToFloat (tblGelu.eval lpGelu.preScaleBits lpGelu.inputShiftBits u false)
    if Float.abs (got - want) > 0.02 then
      throw s!"gelu at x={x}: got={got}, want={want}"
  checkLutOp "silu" .silu stdGrid (fun x => x / (1.0 + Float.exp (-x))) 0.02 0.02
  checkLutOp "exp2" .exp2 #[-4.0, -2.0, -0.5, 0.0, 0.5, 2.0, 4.0] (fun x => Float.pow 2.0 x) 0.02 0.02
  checkLutOp "exp" .exp #[-4.0, -2.0, -0.5, 0.0, 0.5, 2.0, 4.0] Float.exp 0.02 0.03
  checkLutOp "sqrt" .sqrt (#[0.0] ++ posGrid) Float.sqrt 0.02 0.02
  checkLutOp "rsqrt_0" (.rsqrt 0.0) posGrid (fun x => 1.0 / Float.sqrt x) 0.02 0.02
  checkLutOp "rsqrt_1e-3" (.rsqrt 1e-3) (#[0.0] ++ posGrid) (fun x => 1.0 / Float.sqrt (x + 1e-3)) 0.5 0.03
  checkLutOp "inverse" .inverse nzGrid (fun x => 1.0 / x) 0.02 0.02
  checkLutOp "log2" .log2 posGrid (fun x => Float.log x / Float.log 2.0) 0.02 0.02

private def checkReductionInvExactness : Except String Unit := do
  -- 10a. `invF32Exact n` matches `F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))` bit-for-bit
  let checkInvF32 (n : Nat) : Except String Unit := do
    let got := invF32Exact n
    let some want := (F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))).toOption
      | throw s!"invF32Exact {n}: Float reciprocal not finite"
    if got != want then
      throw s!"invF32Exact {n}: got {repr got}, want {repr want}"
  for n in [1:2049] do
    checkInvF32 n
  for k in [:49] do
    let p := 2 ^ k
    checkInvF32 p
    if p > 1 then checkInvF32 (p - 1)
    if k < 48 then
      checkInvF32 (p + 1)
      checkInvF32 (3 * p)
  -- 10b. `invF16 n` matches `floatToF16CanonicalZero (1.0 / Float.ofNat n)` and is finite-norm for all 1 <= n <= 16384
  for n in [1:16385] do
    let got := invF16 n
    let want := floatToF16CanonicalZero (1.0 / Float.ofNat n)
    if got != want then
      throw s!"invF16 {n}: got {toHex got.toNat}, want {toHex want.toNat}"
    if !neIsFiniteNorm got then
      throw s!"invF16 {n}: expected neIsFiniteNorm=true, got {toHex got.toNat}"
  pure ()

private def mkReduceGraph (tgt : Target) (op : ReduceOp) (axes : Array Nat)
    (c h w : Nat) (eps : UInt16 := 0) (keepDims : Bool := true) : SSAGraph CoreOp :=
  let rc := axes.contains 1
  let rh := axes.contains 2
  let rw := axes.contains 3
  let oc := if rc then 1 else c
  let oh := if rh then 1 else h
  let ow := if rw then 1 else w
  {
    target := tgt
    inputs := #[(0, "x", mkTy c h w)]
    nodes := #[{
      name := s!"red_{op.name}"
      op := .reduce op axes keepDims eps
      inputs := #[0]
      outputs := #[(1, mkTy oc oh ow)]
    }]
    outputs := #[1]
  }

private def checkVerifiedReductionsPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let all10Ops : Array (String × ReduceOp × UInt16) := #[
    ("sum",                .sum,             0x0000),
    ("mean",               .mean,            0x0000),
    ("max",                .max,             0x0000),
    ("min",                .min,             0x0000),
    ("l1",                 .l1,              0x0000),
    ("sumSquare",          .sumSquare,       0x0000),
    ("l2",                 .l2,              0x0000),
    ("invSum",             .invSum,          0x0000),
    ("rsqrtSumSquare_e0",  .rsqrtSumSquare,  0x0000),
    ("rsqrtSumSquare_e1",  .rsqrtSumSquare,  0x1c00),
    ("rsqrtMeanSquare_e0", .rsqrtMeanSquare, 0x0000),
    ("rsqrtMeanSquare_e1", .rsqrtMeanSquare, 0x1c00)
  ]
  for tgt in #[Target.h16, Target.h17] do
    -- All 10 ReduceOps (incl. eps=0 & eps>0) on native `.peReduce`
    for (tag, op, eps) in all10Ops do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[3] 4 3 8 eps
        let _ ← checkStrictE2E s!"{tgt.name}/pe-reduce/{tag}" g (1001 + eps.toNat)
        pure ()

    -- All 7 non-empty axis subsets + all 5 `peReduceAxes` cases (C=1 vs C>1, C>H vs C<=H)
    let axisCases : Array (String × Array Nat × Nat × Nat × Nat) := #[
      ("ax-w-c1",         #[3],       1, 4, 8),
      ("ax-w-cgt1",       #[3],       4, 3, 8),
      ("ax-h-w1",         #[2],       4, 5, 1),
      ("ax-c-w1",         #[1],       5, 4, 1),
      ("ax-c-wgt1",       #[1],       6, 3, 8),
      ("ax-hw",           #[2, 3],    4, 5, 8),
      ("ax-cw",           #[1, 3],    4, 5, 8),
      ("ax-ch-w1-cgth",   #[1, 2],    6, 4, 1),
      ("ax-ch-w1-cleh",   #[1, 2],    3, 5, 1),
      ("ax-chw-cgth",     #[1, 2, 3], 6, 4, 8),
      ("ax-chw-cleh",     #[1, 2, 3], 3, 5, 8),
      ("ax-chw-ceqh",     #[1, 2, 3], 4, 4, 8)
    ]
    for (tag, axes, c, h, w) in axisCases do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt .mean axes c h w
        let _ ← checkStrictE2E s!"{tgt.name}/axes/{tag}" g (1100 + c * 7 + h * 3 + w)
        pure ()

    -- Native `.neChannelReduce` (`W > 1`): max, min, sum, mean (including C=1 edge)
    for (tag, op) in #[("max", ReduceOp.max), ("min", ReduceOp.min), ("sum", ReduceOp.sum), ("mean", ReduceOp.mean)] do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[1] 6 4 8
        let _ ← checkStrictE2E s!"{tgt.name}/ne-chan-reduce/{tag}" g 1201
        pure ()
    checks := checks.push fun () => do
      let g := mkReduceGraph tgt .mean #[1] 1 3 8
      let _ ← checkStrictE2E s!"{tgt.name}/ne-chan-reduce/c1-mean" g 1202
      pure ()

    -- Composite C-axis reductions on `W > 1` (2-4 stage synthetic ValueId expansion)
    let compositeCases : Array (String × ReduceOp × UInt16) := #[
      ("rsqrtMeanSquare_e0", .rsqrtMeanSquare, 0x0000),
      ("rsqrtMeanSquare_e1", .rsqrtMeanSquare, 0x1c00),
      ("rsqrtSumSquare_e0",  .rsqrtSumSquare,  0x0000),
      ("rsqrtSumSquare_e1",  .rsqrtSumSquare,  0x1c00),
      ("sumSquare",          .sumSquare,       0x0000),
      ("l2",                 .l2,              0x0000),
      ("invSum",             .invSum,          0x0000)
    ]
    for (tag, op, eps) in compositeCases do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[1] 6 3 8 eps
        let _ ← checkStrictE2E s!"{tgt.name}/composite-c-wgt1/{tag}" g (1301 + eps.toNat)
        pure ()

    -- GlobalAveragePool & GlobalMaxPool (`7x7`, exercising `.peReduceGlobal` in `CoreOp.pool`)
    for (tag, pKind) in #[("global-avg-7x7", PoolKind.avg), ("global-max-7x7", PoolKind.max)] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 7 7)]
          nodes := #[{
            name := tag
            op := .pool pKind 7 7 1 1 (.custom 0 0 0 0) true
            inputs := #[0]
            outputs := #[(1, mkTy 4 1 1)]
          }]
          outputs := #[1]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" g 1401
        pure ()

  -- ONNX GlobalAveragePool (`7x7`) and MaxPool (`7x7` global) through `compileOnnx { strictVerified := true }`
  for (opName, tag, attrs) in #[
      ("GlobalAveragePool", "onnx-gap-7x7", #[]),
      ("MaxPool", "onnx-gmp-7x7", #[pbAttrInts "kernel_shape" #[7, 7]])] do
    checks := checks.push fun () => do
      let gOnnx := pbGraph tag #[pbVI "x" #[1, 4, 7, 7]] #[pbVI "y" #[1, 4, 1, 1]] #[]
        #[pbNode opName "gp" #["x"] #["y"] attrs]
      let m ← parseOnnx (pbWrapModel 17 gOnnx)
      let co ← compileOnnx m { target := .h16, strictVerified := true }
      if hCore : MultiCoreDagGraph co.lowered.coreGraph then
        let env ← mkCoreEnv co.lowered.coreGraph 1405
        let some [yCore] := evalGraphOutputsMemo co.lowered.coreGraph env
          | throw s!"{tag}: evalGraphOutputsMemo failed"
        let some inSurfs := multiCoreInputSurfaces co.lowered.coreGraph hCore env
          | throw s!"{tag}: multiCoreInputSurfaces failed"
        let outSurfs ← Machine.runProgram co.compiled.hwx co.compiled.info inSurfs
        let some outSpec := (multiCoreDagOuts co.lowered.coreGraph hCore)[0]?
          | throw s!"{tag}: missing output spec"
        let d := outSpec.dims
        if hsh : yCore.shape = [1, d.c, d.h, d.w] then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let got := elem d outSurfs[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
                  let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩⟩
                  if got != some want then
                    throw s!"{tag}: mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
        else throw s!"{tag}: shape mismatch"
      else throw s!"{tag}: coreGraph failed MultiCoreDagGraph"
      pure ()

  runChecks parallel checks

private def checkVerifiedReductionsHighOpsAndDags (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- HighOp `softmax` (axis=3 [W>1], axis=1 [W>1], axis=1 [W=1])
    let smCases : Array (String × Int × Nat × Nat × Nat) := #[
      ("softmax-ax3-w8", 3, 4, 3, 8),
      ("softmax-ax1-w8", 1, 4, 3, 8),
      ("softmax-ax1-w1", 1, 6, 4, 1)
    ]
    for (tag, ax, c, h, w) in smCases do
      checks := checks.push fun () => do
        let gHi : SSAGraph HighOp := {
          target := tgt
          inputs := #[(0, "x", mkTy c h w)]
          nodes := #[{ name := "sm", op := .softmax ax false, inputs := #[0], outputs := #[(1, mkTy c h w)] }]
          outputs := #[1]
        }
        let (gCore, _) ← decomposeGraph gHi
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" gCore 1501 (checkUnmemo := false)
        pure ()

    -- HighOp `layerNorm` (axis=3 [W>1] without/with runtime scale+bias, axis=1 [W=1, H=1])
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 8)]
        nodes := #[{ name := "ln", op := .layerNorm 3 1e-3 false false, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] }]
        outputs := #[1]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax3-w8-noscale" gCore 1511 (checkUnmemo := false)
      pure ()
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 8), (1, "sc", mkTy 1 1 8), (2, "b", mkTy 1 1 8)]
        nodes := #[{ name := "ln", op := .layerNorm 3 1e-3 true true, inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 3 8)] }]
        outputs := #[3]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax3-w8-rt-scale-bias" gCore 1512 (checkUnmemo := false)
      pure ()
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 1)]
        nodes := #[{ name := "ln", op := .layerNorm 1 1e-3 false false, inputs := #[0], outputs := #[(1, mkTy 8 1 1)] }]
        outputs := #[1]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax1-w1" gCore 1513 (checkUnmemo := false)
      pure ()

    -- HighOp `rmsNorm` (axis=3 [W>1], axis=1 [W=1 native], axis=1 [W>1 composite!])
    let rmsCases : Array (String × Int × Nat × Nat × Nat) := #[
      ("rmsnorm-ax3-w8", 3, 4, 3, 8),
      ("rmsnorm-ax1-w1", 1, 6, 4, 1),
      ("rmsnorm-ax1-w8-composite", 1, 6, 3, 8)
    ]
    for (tag, ax, c, h, w) in rmsCases do
      checks := checks.push fun () => do
        let gHi : SSAGraph HighOp := {
          target := tgt
          inputs := #[(0, "x", mkTy c h w)]
          nodes := #[{ name := "rms", op := .rmsNorm ax 1e-3 false, inputs := #[0], outputs := #[(1, mkTy c h w)] }]
          outputs := #[1]
        }
        let (gCore, _) ← decomposeGraph gHi
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" gCore 1521 (checkUnmemo := false)
        pure ()

    -- Multi-task L2 (`.auto`) & DRAM (`.dram`) DAGs involving `.peReduce` and `.neChannelReduce`
    for (pTag, pMode) in #[("l2-auto", EdgePlacementMode.auto), ("dram", EdgePlacementMode.dram)] do
      checks := checks.push fun () => do
        let gDagPe : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
            { name := "r", op := .reduce .mean #[3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 3 1)] },
            { name := "b", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 3 8)] },
            { name := "o", op := .lut .relu, inputs := #[3], outputs := #[(4, mkTy 4 3 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-pe-reduce/{pTag}" gDagPe 1601 .off true #[] pMode 2 true true
        -- Multi-row (`sH = 3 > 1`) L2/DMA PE reduce (`#[2, 3]`) verifies `k = 9, m = 0` on L2 source
        let gDagPeHw : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
            { name := "r", op := .reduce .mean #[2, 3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 1 1)] },
            { name := "b", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 3 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-pe-reduce-hw/{pTag}" gDagPeHw 1602 .off true #[] pMode 2 true true
        pure ()

      checks := checks.push fun () => do
        let gDagNe : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 3 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 6 * 1) 1605)),
              inputs := #[], outputs := #[(1, { shape := #[6, 6, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 6 3 8)] },
            { name := "r", op := .reduce .sum #[1] true 0, inputs := #[2], outputs := #[(3, mkTy 1 3 8)] },
            { name := "m", op := .elemBinary .mul, inputs := #[2, 3], outputs := #[(4, mkTy 6 3 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-ne-chan-reduce/{pTag}" gDagNe 1606 .off true #[] pMode 2 true true
        pure ()

  runChecks parallel checks

/-- Find the file byte offset of the payload word for `regAddr` in task `taskIdx`. -/
private def findRegFileOffsetAt (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

private def checkVerifiedReductionsNegativeAndTamper : Except String Unit := do
  -- Fail-closed rejections under strictVerified=true
  expectStrictRejected "reject-ne-mean-c16385" (mkReduceGraph .h16 .mean #[1] 16385 1 2)
  expectStrictRejected "reject-keepdims-false" (mkReduceGraph .h16 .sum #[3] 4 3 8 0 false)
  expectStrictRejected "reject-h-reduce-wgt1" (mkReduceGraph .h16 .sum #[2] 4 3 8)
  expectStrictRejected "reject-l1-c-wgt1" (mkReduceGraph .h16 .l1 #[1] 4 3 8)
  expectStrictRejected "reject-neg-eps" (mkReduceGraph .h16 .rsqrtMeanSquare #[3] 4 3 8 0xbc00)
  -- PE reduce multi-pass `sC > 384` hardware SRAM limit
  expectStrictRejected "reject-pe-multipass-sc385-sh2" (mkReduceGraph .h16 .sum #[2, 3] 385 2 8)
  expectStrictRejected "reject-pe-multipass-sc385-w520" (mkReduceGraph .h16 .sum #[3] 385 1 520)
  -- Positive boundary checks: single-pass `sC = 385, sH = 1, W = 512` and multi-pass `sC = 384`
  let _ ← checkStrictMultiE2E "allow-pe-singlepass-sc385-w512"
    (mkReduceGraph .h16 .sum #[3] 385 1 512) 1707 (checkRun := false)
  let _ ← checkStrictMultiE2E "allow-pe-multipass-sc384-sh2"
    (mkReduceGraph .h16 .sum #[2, 3] 384 2 8) 1708 (checkRun := false)

  -- Direct HWX tamper tests on reduction registers
  -- Setup 1: PE reduce `.mean` (`[1, 4, 3, 8]` `#[3]`, DMA mode with `sN = 3 > 1`)
  let (anePeMean, _, cmPeMean) ← checkStrictMultiE2E "tamper-setup-pe-mean"
    (mkReduceGraph .h16 .mean #[3] 4 3 8) 1701 (checkRun := false)
  let dPeMean : TensorDims := { c := 4, h := 3, w := 8 }
  let inSurfPeMean : Surface UInt16 := surfaceOf dPeMean (mkTensor dPeMean 1701)

  -- Tamper A: `regPeOp` on `.peReduce .mean` (change reducer 0 -> 2)
  let peOpOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regPeOp
  let badPeOpHwx ← putU32LE cmPeMean.hwx peOpOff 2
  let badPeOpInfo ← validateHwx badPeOpHwx
  expectErrorContains "tamper-pe-reduce-regPeOp" "PE reduce"
    (validateMultiDagHwx anePeMean badPeOpHwx badPeOpInfo true)

  -- Tamper B: `regPeRedScale` on `.peReduce .mean` (patch scale to 1.0f = 0x3f800000)
  let peScOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regPeRedScale
  let badPeScHwx ← putU32LE cmPeMean.hwx peScOff 0x3f800000
  let badPeScInfo ← validateHwx badPeScHwx
  expectErrorContains "tamper-pe-reduce-regPeRedScale" "PE reduce kind mismatch"
    (validateMultiDagHwx anePeMean badPeScHwx badPeScInfo true)

  -- Tamper B2/B3: non-positive `regPeRedScale` (`0x00000000` and `-1.0f = 0xbf800000`)
  for (lbl, badVal) in #[("zero", (0x00000000 : UInt32)), ("neg", (0xbf800000 : UInt32))] do
    let hwxBad ← putU32LE cmPeMean.hwx peScOff badVal
    let infoBad ← validateHwx hwxBad
    expectErrorContains s!"tamper-pe-reduce-regPeRedScale-{lbl}-validateDag" "non-positive peRedScale"
      (validateMultiDagHwx anePeMean hwxBad infoBad true)
    expectErrorContains s!"tamper-pe-reduce-regPeRedScale-{lbl}-runProgram" "non-positive peRedScale"
      (Machine.runProgram hwxBad infoBad #[inSurfPeMean])

  -- Tamper C: `regSrc1DmaNStride` on `.peReduce .mean` (`sN = 3 > 1` in DMA mode)
  let nStrOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regSrc1DmaNStride
  let badNStrHwx ← putU32LE cmPeMean.hwx nStrOff 128
  let badNStrInfo ← validateHwx badNStrHwx
  expectErrorContains "tamper-pe-reduce-regSrc1DmaNStride" "source port"
    (validateMultiDagHwx anePeMean badNStrHwx badNStrInfo true)

  -- Setup 2: PE reduce `.rsqrtMeanSquare` with `eps = 0x1c00`
  let (anePeEps, _, cmPeEps) ← checkStrictMultiE2E "tamper-setup-pe-eps"
    (mkReduceGraph .h16 .rsqrtMeanSquare #[3] 4 3 8 0x1c00) 1702 (checkRun := false)
  let inSurfPeEps : Surface UInt16 := surfaceOf dPeMean (mkTensor dPeMean 1702)
  -- Tamper D: `regPeEps` (patch eps to 1.0f = 0x3f800000)
  let peEpsOff ← findRegFileOffset cmPeEps.hwx cmPeEps.info regPeEps
  let badPeEpsHwx ← putU32LE cmPeEps.hwx peEpsOff 0x3f800000
  let badPeEpsInfo ← validateHwx badPeEpsHwx
  expectErrorContains "tamper-pe-reduce-regPeEps" "PE reduce kind mismatch"
    (validateMultiDagHwx anePeEps badPeEpsHwx badPeEpsInfo true)
  -- Tamper D2: negative `regPeEps` (`-1.0f = 0xbf800000`)
  let negPeEpsHwx ← putU32LE cmPeEps.hwx peEpsOff 0xbf800000
  let negPeEpsInfo ← validateHwx negPeEpsHwx
  expectErrorContains "tamper-pe-reduce-regPeEps-neg-validateDag" "negative peEps"
    (validateMultiDagHwx anePeEps negPeEpsHwx negPeEpsInfo true)
  expectErrorContains "tamper-pe-reduce-regPeEps-neg-runProgram" "negative peEps"
    (Machine.runProgram negPeEpsHwx negPeEpsInfo #[inSurfPeEps])

  -- Setup 3: PE reduce `.max`
  let (anePeMax, _, cmPeMax) ← checkStrictMultiE2E "tamper-setup-pe-max"
    (mkReduceGraph .h16 .max #[3] 4 3 8) 1703 (checkRun := false)
  -- Tamper E: `regCmpFlags` on `.peReduce .max` (flip max flag 0x4 -> min flag 0xc)
  let peCmpOff ← findRegFileOffset cmPeMax.hwx cmPeMax.info regCmpFlags
  let badPeCmpHwx ← putU32LE cmPeMax.hwx peCmpOff cmpFlagMinValue
  let badPeCmpInfo ← validateHwx badPeCmpHwx
  expectErrorContains "tamper-pe-reduce-regCmpFlags" "cmpFlags"
    (validateMultiDagHwx anePeMax badPeCmpHwx badPeCmpInfo true)

  -- Setup 4: PE reduce all-axes `[1, 4, 3, 8]` `#[1, 2, 3]` (`sD = 3 > 1` in DMA mode)
  let (anePeAll, _, cmPeAll) ← checkStrictMultiE2E "tamper-setup-pe-all"
    (mkReduceGraph .h16 .sum #[1, 2, 3] 4 3 8) 1704 (checkRun := false)
  -- Tamper F: `regSrc1DmaDStride` (`sD = 3 > 1`)
  let dStrOff ← findRegFileOffset cmPeAll.hwx cmPeAll.info regSrc1DmaDStride
  let badDStrHwx ← putU32LE cmPeAll.hwx dStrOff 128
  let badDStrInfo ← validateHwx badDStrHwx
  expectErrorContains "tamper-pe-reduce-regSrc1DmaDStride" "source port"
    (validateMultiDagHwx anePeAll badDStrHwx badDStrInfo true)

  -- Setup 5: NE channel reduce `.max` (`[1, 6, 3, 8]` `#[1]`)
  let (aneNeMax, _, cmNeMax) ← checkStrictMultiE2E "tamper-setup-ne-max"
    (mkReduceGraph .h16 .max #[1] 6 3 8) 1705 (checkRun := false)
  -- Tamper G: `regCmpFlags` on `.neChannelReduce .max` (flip 0x4 -> 0xc)
  let neCmpOff ← findRegFileOffset cmNeMax.hwx cmNeMax.info regCmpFlags
  let badNeCmpHwx ← putU32LE cmNeMax.hwx neCmpOff cmpFlagMinValue
  let badNeCmpInfo ← validateHwx badNeCmpHwx
  expectErrorContains "tamper-ne-chan-reduce-regCmpFlags" "cmpFlags"
    (validateMultiDagHwx aneNeMax badNeCmpHwx badNeCmpInfo true)

  -- Setup 6: NE channel reduce `.mean` (`[1, 6, 3, 8]` `#[1]`)
  let (aneNeMean, _, cmNeMean) ← checkStrictMultiE2E "tamper-setup-ne-mean"
    (mkReduceGraph .h16 .mean #[1] 6 3 8) 1706 (checkRun := false)
  let dNeMean : TensorDims := { c := 6, h := 3, w := 8 }
  let inSurfNeMean : Surface UInt16 := surfaceOf dNeMean (mkTensor dNeMean 1706)
  -- Tamper H: `regNeOp` on `.neChannelReduce .mean` (flip sum/mean op -> max op)
  let neOpOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regNeOp
  let badNeOpHwx ← putU32LE cmNeMean.hwx neOpOff nePoolMaxOpValue
  let badNeOpInfo ← validateHwx badNeOpHwx
  expectErrorContains "tamper-ne-chan-reduce-regNeOp" "NE channel reduce"
    (validateMultiDagHwx aneNeMean badNeOpHwx badNeOpInfo true)

  -- Tamper I: `regNeScale` on `.neChannelReduce .mean` (patch invF16 6 -> 1.0 = 0x3c00)
  let neScOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regNeScale
  let badNeScHwx ← putU32LE cmNeMean.hwx neScOff 0x3c00
  let badNeScInfo ← validateHwx badNeScHwx
  expectErrorContains "tamper-ne-chan-reduce-regNeScale" "NE channel reduce kind mismatch"
    (validateMultiDagHwx aneNeMean badNeScHwx badNeScInfo true)

  -- Tamper I2: `regTargetCfg` on `.neChannelReduce .mean` tampered to `0`
  let neTgtOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regTargetCfg
  let badNeTgtHwx ← putU32LE cmNeMean.hwx neTgtOff 0
  let badNeTgtInfo ← validateHwx badNeTgtHwx
  expectErrorContains "tamper-ne-chan-reduce-regTargetCfg-validateDag" "targetCfg"
    (validateMultiDagHwx aneNeMean badNeTgtHwx badNeTgtInfo true)
  expectErrorContains "tamper-ne-chan-reduce-regTargetCfg-runProgram" "targetCfg"
    (Machine.runProgram badNeTgtHwx badNeTgtInfo #[inSurfNeMean])

  -- Tamper J: `regPeTile` with `k=5, m=1` (`0x15`) on compiled strict-verified PE reduce task
  let peTileOff ← findRegFileOffset cmPeAll.hwx cmPeAll.info regPeTile
  let badPeTileHwx ← putU32LE cmPeAll.hwx peTileOff 0x15
  let badPeTileInfo ← validateHwx badPeTileHwx
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-validateDag" "peTile m=1 != 0"
    (validateMultiDagHwx anePeAll badPeTileHwx badPeTileInfo true)
  let dPeAll : TensorDims := { c := 4, h := 3, w := 8 }
  let inSurfPeAll : Surface UInt16 := surfaceOf dPeAll (mkTensor dPeAll 1704)
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-runProgram" "peTile m=1 != 0"
    (Machine.runProgram badPeTileHwx badPeTileInfo #[inSurfPeAll])
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-runProgramConcurrent" "peTile m=1 != 0"
    (runProgramConcurrent badPeTileHwx badPeTileInfo #[inSurfPeAll] (seqTrace 1))
  let badPeTileText ← readSlice badPeTileHwx badPeTileInfo.textSection.offset.toNat badPeTileInfo.textSection.size.toNat
  let badPeTileTasks ← decodeTaskStream badPeTileInfo.target badPeTileText
  let some badPeTileTask := badPeTileTasks[0]?
    | throw "tamper-pe-reduce-regPeTile-m1: missing task 0"
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-decodePeReduceOp" "peTile m=1 != 0"
    (decodePeReduceOp badPeTileInfo badPeTileTask.writes)

  -- Tamper K: `regPeTile` with `k=4, m=0` (`0x04`) out of range 5..9
  let badPeTileKHwx ← putU32LE cmPeAll.hwx peTileOff 0x04
  let badPeTileKInfo ← validateHwx badPeTileKHwx
  expectErrorContains "tamper-pe-reduce-regPeTile-k4-validateDag" "peTile k=4 out of range 5..9"
    (validateMultiDagHwx anePeAll badPeTileKHwx badPeTileKInfo true)
  expectErrorContains "tamper-pe-reduce-regPeTile-k4-runProgram" "peTile k=4 out of range 5..9"
    (Machine.runProgram badPeTileKHwx badPeTileKInfo #[inSurfPeAll])

  -- Tamper L: PE reduce DMA staging strides (`regSrc1ChanStride`, `regSrc1RowBytesA`, `regSrc1RowBytesB`)
  for (lbl, regAddr, needle, badVal) in #[
      ("src1ChanStride", regSrc1ChanStride, "src1ChanStride", (32 : UInt32)),
      ("src1RowBytesA", regSrc1RowBytesA, "src1RowBytesA", (32 : UInt32)),
      ("src1RowBytesB", regSrc1RowBytesB, "src1RowBytesB", (64 : UInt32))] do
    let off ← findRegFileOffset cmPeAll.hwx cmPeAll.info regAddr
    let badHwx ← putU32LE cmPeAll.hwx off badVal
    let badInfo ← validateHwx badHwx
    expectErrorContains s!"tamper-pe-reduce-{lbl}-validateDag" needle
      (validateMultiDagHwx anePeAll badHwx badInfo true)
    expectErrorContains s!"tamper-pe-reduce-{lbl}-runProgram" needle
      (Machine.runProgram badHwx badInfo #[inSurfPeAll])

  -- Tamper M: PE reduce multi-tile `W > 2^k` with `TH > 1` (`mkReduceGraph .h16 .sum #[2, 3] 1 2 520`)
  let (anePeW520, _, cmPeW520) ← checkStrictMultiE2E "pe-reduce-w520-e2e"
    (mkReduceGraph .h16 .sum #[2, 3] 1 2 520) 1709 (checkRun := true)
  let thOff520 ← findRegFileOffset cmPeW520.hwx cmPeW520.info regTH
  let origTh520 ← readU32LE cmPeW520.hwx thOff520
  if origTh520 != 1 then
    throw s!"pe-reduce-w520-e2e: expected compiled TH=1 for W=520, got {origTh520}"
  let badTh520Hwx ← putU32LE cmPeW520.hwx thOff520 2
  let badTh520Info ← validateHwx badTh520Hwx
  let dPeW520 : TensorDims := { c := 1, h := 2, w := 520 }
  let inSurfPeW520 : Surface UInt16 := surfaceOf dPeW520 (mkTensor dPeW520 1709)
  expectErrorContains "tamper-pe-reduce-w520-th2-validateDag" "multi-tile W=520"
    (validateMultiDagHwx anePeW520 badTh520Hwx badTh520Info true)
  expectErrorContains "tamper-pe-reduce-w520-th2-runProgram" "multi-tile W=520"
    (Machine.runProgram badTh520Hwx badTh520Info #[inSurfPeW520])
  expectErrorContains "tamper-pe-reduce-w520-th2-runProgramConcurrent" "multi-tile W=520"
    (runProgramConcurrent badTh520Hwx badTh520Info #[inSurfPeW520] (seqTrace 1))
  let badTh520Text ← readSlice badTh520Hwx badTh520Info.textSection.offset.toNat badTh520Info.textSection.size.toNat
  let badTh520Tasks ← decodeTaskStream badTh520Info.target badTh520Text
  let some badTh520Task := badTh520Tasks[0]?
    | throw "tamper-pe-reduce-w520-th2: missing task 0"
  expectErrorContains "tamper-pe-reduce-w520-th2-decodePeReduceOp" "multi-tile W=520"
    (decodePeReduceOp badTh520Info badTh520Task.writes)

  -- Unit check: `Machine.decodePeReduceTile` rejects multi-pass `sC = 385, sH = 2`
  let peAllText ← readSlice cmPeAll.hwx cmPeAll.info.textSection.offset.toNat cmPeAll.info.textSection.size.toNat
  let peAllTasks ← decodeTaskStream cmPeAll.info.target peAllText
  let some peAllTask := peAllTasks[0]?
    | throw "unit-decodePeReduceTile-sc385: missing task 0"
  expectErrorContains "unit-decodePeReduceTile-sc385" "multi-pass sC=385 > 384"
    (Machine.decodePeReduceTile peAllTask.writes 385 2 1 8 1)

  -- Tamper N: Multi-task tamper tests at `taskId = 1` (`abs -> peReduce` and `abs -> neChannelReduce`)
  let gAbsPe : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 8)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
      { name := "r", op := .reduce .mean #[3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 3 1)] }
    ]
    outputs := #[2]
  }
  let (aneAbsPe, _, cmAbsPe) ← checkStrictMultiE2E "tamper-setup-dag-abs-pe" gAbsPe 1710 (checkRun := false)
  let t1PeOpOff ← findRegFileOffsetAt cmAbsPe.hwx cmAbsPe.info 1 regPeOp
  let badT1PeOpHwx ← putU32LE cmAbsPe.hwx t1PeOpOff 2
  let badT1PeOpInfo ← validateHwx badT1PeOpHwx
  expectErrorContains "tamper-task1-pe-reduce-regPeOp" "PE reduce"
    (validateMultiDagHwx aneAbsPe badT1PeOpHwx badT1PeOpInfo true)

  let gAbsNe : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 6 3 8)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 6 3 8)] },
      { name := "r", op := .reduce .mean #[1] true 0, inputs := #[1], outputs := #[(2, mkTy 1 3 8)] }
    ]
    outputs := #[2]
  }
  let (aneAbsNe, _, cmAbsNe) ← checkStrictMultiE2E "tamper-setup-dag-abs-ne" gAbsNe 1711 (checkRun := false)
  let t1NeScOff ← findRegFileOffsetAt cmAbsNe.hwx cmAbsNe.info 1 regNeScale
  let badT1NeScHwx ← putU32LE cmAbsNe.hwx t1NeScOff 0x3c00
  let badT1NeScInfo ← validateHwx badT1NeScHwx
  expectErrorContains "tamper-task1-ne-chan-reduce-regNeScale" "NE channel reduce kind mismatch"
    (validateMultiDagHwx aneAbsNe badT1NeScHwx badT1NeScInfo true)

  -- Positive & negative unit checks for `choosePeReduceTilingForL2`
  let axHw := peReduceAxes 4 8 false true
  let planL2 ← choosePeReduceTilingForL2 .h16 8 axHw true false []
  if planL2.k != 9 || min (9 - planL2.k) (Vane.Tiling.ceilLog2 planL2.tileHeight) != 0 then
    throw s!"choosePeReduceTilingForL2 (srcIsL2): expected k=9 and m=0, got k={planL2.k}, th={planL2.tileHeight}"
  let planL2W520 ← choosePeReduceTilingForL2 .h16 520 axHw true false []
  if planL2W520.tileHeight != 1 then
    throw s!"choosePeReduceTilingForL2 (srcIsL2, W=520): expected th=1, got th={planL2W520.tileHeight}"
  let planDmaW520 ← choosePeReduceTilingForL2 .h16 520 axHw false false []
  if planDmaW520.tileHeight != 1 then
    throw s!"choosePeReduceTilingForL2 (DMA, W=520): expected th=1, got th={planDmaW520.tileHeight}"
  let axSc385 := peReduceAxes 385 2 false true
  expectErrorContains "choosePeReduceTilingForL2-l2-sc385-sh2" "sC=385 > 384"
    (choosePeReduceTilingForL2 .h16 8 axSc385 true false [])
  expectErrorContains "choosePeReduceTilingForL2-dma-sc385-sh2" "no legal"
    (choosePeReduceTilingForL2 .h16 8 axSc385 false false [])
  let axDmaFall := peReduceAxes 128 8 false true
  let planDmaFall ← choosePeReduceTilingForL2 .h16 512 axDmaFall false false
    [{ base := 0, bytes := l2CapacityBytes - 131072 }]
  if !(planDmaFall.k < 9 && planDmaFall.tileHeight == 1 &&
       min (9 - planDmaFall.k) (Vane.Tiling.ceilLog2 planDmaFall.tileHeight) == 0) then
    throw s!"choosePeReduceTilingForL2 (DMA k<9 fallback): expected k<9, th=1, m=0, got k={planDmaFall.k}, th={planDmaFall.tileHeight}"
  pure ()

/-- Helper: verify `g0` compiled under `--strict-verified` with an explicit `Env UInt16`
    (e.g. containing NaNs, subnormals, `-0.0`) bit-for-bit against `coreFp16Sem`. -/
private def checkStrictE2EWithEnv (label : String) (g0 : SSAGraph CoreOp) (env : Env UInt16)
    (fuel : Nat := 2) : Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 { strictVerified := true }
  let (aneOut, cm) ← compileAneProgram aneProg .off true true
  if hCore : CoreDagGraph g2 then
    let some [yCore] := evalGraphOutputs coreFp16Sem g0 env
      | throw s!"{label}: evalGraphOutputs coreFp16Sem g0 failed"
    let some inSurfs := coreInputSurfaces g2 hCore env
      | throw s!"{label}: coreInputSurfaces g2 failed"
    let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
    if outSurfs.size != 1 then
      throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
    let yHwx := outSurfs[0]!
    let d := coreDagOutDims g2 hCore
    if hsh : yCore.shape = [1, d.c, d.h, d.w] then
      for ch in [:d.c] do
        for r in [:d.h] do
          for col in [:d.w] do
            if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
              let chF : Fin d.c := ⟨ch, hc.1⟩
              let rF : Fin d.h := ⟨r, hc.2.1⟩
              let colF : Fin d.w := ⟨col, hc.2.2⟩
              let got := elem d yHwx chF rF colF
              let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d chF rF colF⟩
              if got != some want then
                throw s!"{label}: runProgram mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
      let inBytes := inSurfs.map bytesOfSurface
      let outBytesArr ← Machine.runBytes cm.hwx inBytes
      if outBytesArr.size != 1 then
        throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
      let wantBytes := bytesOfSurface (surfaceOf d (tensorValToTensor d yCore hsh))
      if outBytesArr[0]! != wantBytes then
        throw s!"{label}: Machine.runBytes mismatch vs coreFp16Sem"
    else
      throw s!"{label}: yCore shape {yCore.shape} != [1, {d.c}, {d.h}, {d.w}]"
  else
    throw s!"{label}: post-pass graph g2 failed CoreDagGraph despite strictVerified=true"
  pure (aneProg, aneOut, cm)

private def checkVerifiedViewPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. Identity zero-copy reshape `[1, 4, 2, 4] -> [1, 4, 2, 4]` (both fuel=0 zero-copy & fuel=2 viewSimplify)
    for fuel in #[0, 2] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 2 4)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 2 4)] },
            { name := "r_id", op := .reshape #[1, 4, 2, 4], inputs := #[1], outputs := #[(2, mkTy 4 2 4)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/reshape-id-f{fuel}" g 2102 (fuel := fuel)
        pure ()
    -- Also raw input -> identity reshape -> abs (fuel=0 keeps zero-copy identity reshape on raw input!)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4)]
        nodes := #[
          { name := "r_id", op := .reshape #[1, 4, 2, 4], inputs := #[0], outputs := #[(1, mkTy 4 2 4)] },
          { name := "a", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 2 4)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/reshape-id-raw-to-abs" g 2101 (fuel := 0)
      pure ()

    -- 2. Non-identity reshape after normed op (`add` and `silu`):
    --    `[1, 4, 2, 4] -> [1, 8, 1, 4]` and `[1, 8, 1, 4] -> [1, 2, 4, 4]`
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4), (1, "y", mkTy 4 2 4)]
        nodes := #[
          { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] },
          { name := "r1", op := .reshape #[1, 8, 1, 4], inputs := #[2], outputs := #[(3, mkTy 8 1 4)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/add-reshape-4x2x4-to-8x1x4" g 2103
      pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 4)]
        nodes := #[
          { name := "s", op := .lut (.lut .silu), inputs := #[0], outputs := #[(1, mkTy 8 1 4)] },
          { name := "r2", op := .reshape #[1, 2, 4, 4], inputs := #[1], outputs := #[(2, mkTy 2 4 4)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/silu-reshape-8x1x4-to-2x4x4" g 2104
      pure ()

    -- 3. Identity transpose `#[0, 1, 2, 3]` (both fuel=0 zero-copy & fuel=2, and on raw input -> abs)
    for fuel in #[0, 2] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 6)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
            { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[1], outputs := #[(2, mkTy 4 3 6)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/transpose-id-f{fuel}" g 2105 (fuel := fuel)
        pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 6)]
        nodes := #[
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
          { name := "a", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 3 6)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-id-raw-to-abs" g 2106 (fuel := 0)
      pure ()

    -- 4. All 5 non-identity 4D transpose permutations after normed op (`abs`) on `[1, 4, 3, 6]`
    let trCases : Array (String × Array Nat × Nat × Nat × Nat) := #[
      ("perm-0132", #[0, 1, 3, 2], 4, 6, 3),
      ("perm-0213", #[0, 2, 1, 3], 3, 4, 6),
      ("perm-0231", #[0, 2, 3, 1], 3, 6, 4),
      ("perm-0312", #[0, 3, 1, 2], 6, 4, 3),
      ("perm-0321", #[0, 3, 2, 1], 6, 3, 4)
    ]
    for (tag, perm, oc, oh, ow) in trCases do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 6)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
            { name := "tr", op := .transpose perm, inputs := #[1], outputs := #[(2, mkTy oc oh ow)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/transpose-{tag}" g 2110
        pure ()

    -- 5. `C > W` intermediate T-mode transpose triggering `planTransposeScratch`:
    --    `[1, 16, 2, 4]` -> `#[0, 3, 2, 1]` -> `[1, 4, 2, 16]` -> `relu`
    --    `[1, 12, 3, 4]` -> `#[0, 3, 1, 2]` -> `[1, 4, 12, 3]` -> `abs`
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 16 2 4)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 16 2 4)] },
          { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 4 2 16)] },
          { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 2 16)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-scratch-16x2x4-0321" g 2120
      pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 12 3 4)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 12 3 4)] },
          { name := "tr", op := .transpose #[0, 3, 1, 2], inputs := #[1], outputs := #[(2, mkTy 4 12 3)] },
          { name := "b", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy 4 12 3)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-scratch-12x3x4-0312" g 2121
      pure ()

  runChecks parallel checks

private def checkVerifiedMatmulPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. 4D matmul matrix: H=1/2/4, M=1/4/16/20(2-slice)/35(3-slice), non-1.0 scaleBits
    let mm4dCases : Array (String × Nat × Nat × Nat × Nat × Bool × Bool × UInt16) := #[
      ("h1-m1-k8-n4",         1,  1,  8,  4, false, false, 0x3c00),
      ("h1-m4-k8-n4",         1,  4,  8,  4, false, false, 0x3c00),
      ("h2-m16-k16-n8-sc025", 2, 16, 16,  8, false, false, 0x3400),
      ("h2-m20-k8-n6-2slice", 2, 20,  8,  6, false, false, 0x3800),
      ("h2-m35-k4-n4-3slice", 2, 35,  4,  4, false, false, 0x3c00),
      ("h4-m4-k8-n6-sc025",   4,  4,  8,  6, false, true,  0x3400),
      -- All 4 (trA, trB) combinations with H=2
      ("h2-trFF",             2,  5,  7,  6, false, false, 0x3c00),
      ("h2-trFT",             2,  5,  7,  6, false, true,  0x3c00),
      ("h2-trTF",             2,  5,  7,  6, true,  false, 0x3c00),
      ("h2-trTT",             2,  5,  7,  6, true,  true,  0x3c00)
    ]
    for (tag, heads, m, k, n, trA, trB, sc) in mm4dCases do
      checks := checks.push fun () => do
        let aTy := if trA then mkTy heads k m else mkTy heads m k
        let bTy := if trB then mkTy heads n k else mkTy heads k n
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "a", aTy), (1, "b", bTy)]
          nodes := #[{ name := "mm", op := .matmul trA trB sc, inputs := #[0, 1], outputs := #[(2, mkTy heads m n)] }]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mm4d-{tag}" g (2200 + m + heads * 3) (checkUnmemo := (m <= 16))
        pure ()

    -- 2. Head-stacked matmul (`[1, H * rows, 1, cols]`): H=1 & H=2, all 4 (trA, trB), and M=20 (multi-slice)
    let mmHsCases : Array (String × Nat × Nat × Nat × Nat × Bool × Bool × UInt16) := #[
      ("h1-m4-trFF",  1,  4, 6, 5, false, false, 0x3c00),
      ("h2-m4-trFF",  2,  4, 6, 5, false, false, 0x3c00),
      ("h1-m4-trFT",  1,  4, 6, 5, false, true,  0x3800),
      ("h1-m4-trTF",  1,  4, 6, 5, true,  false, 0x3c00),
      ("h1-m4-trTT",  1,  4, 6, 5, true,  true,  0x3400),
      ("h2-m20-trFF", 2, 20, 6, 5, false, false, 0x3800),
      ("h1-m20-trFT", 1, 20, 6, 5, false, true,  0x3800)
    ]
    for (tag, heads, m, k, n, trA, trB, sc) in mmHsCases do
      checks := checks.push fun () => do
        let aTy := if trA then mkTy (heads * k) 1 m else mkTy (heads * m) 1 k
        let bTy := if trB then mkTy (heads * n) 1 k else mkTy (heads * k) 1 n
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "a", aTy), (1, "b", bTy)]
          nodes := #[{ name := "mm", op := .matmul trA trB sc, inputs := #[0, 1], outputs := #[(2, mkTy (heads * m) 1 n)] }]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mmhs-{tag}" g (2250 + m + heads * 7) (checkUnmemo := (m <= 16))
        pure ()

    -- 3. keepLive / multi-output where A and B are consumed by BOTH matmul AND another op
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 2 4 6), (1, "b", mkTy 2 6 5)]
        nodes := #[
          { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 5)] },
          { name := "aa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy 2 4 6)] },
          { name := "bb", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy 2 6 5)] }
        ]
        outputs := #[2, 3, 4]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/mm4d-keeplive-multi-out" g 2280 .off true #[] .auto 2 true true
      pure ()

    -- 4. L2-staged vs DRAM intermediate B/Y paths (single-slice & multi-slice M=20)
    for (pTag, pMode) in #[("l2-auto", EdgePlacementMode.auto), ("dram", EdgePlacementMode.dram)] do
      for m in #[4, 20] do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "a", mkTy 2 m 6), (1, "b", mkTy 2 6 5)]
            nodes := #[
              { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 m 6)] },
              { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
              { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 m 5)] },
              { name := "out", op := .lut .relu, inputs := #[4], outputs := #[(5, mkTy 2 m 5)] }
            ]
            outputs := #[5]
          }
          let _ ← checkStrictMultiE2E s!"{tgt.name}/mm4d-dag-m{m}/{pTag}" g (2290 + m) .off true #[] pMode 2 true true
          pure ()

  -- 5. Raw un-normed inputs containing NaNs, subnormals, and `-0.0` across all 4 (trA, trB) combinations
  let nanPal : Array UInt16 := #[
    0x7e00, 0x7c01, 0xfe00, 0x7fff, 0x8000, 0x0001, 0x8001, 0x3c00, 0xbc00, 0x3800, 0xb400, 0x0000
  ]
  for (tag, trA, trB) in #[("FF", false, false), ("FT", false, true), ("TF", true, false), ("TT", true, true)] do
    checks := checks.push fun () => do
      let heads := 2; let m := 4; let k := 4; let n := 4
      let aDims : TensorDims := if trA then { c := heads, h := k, w := m } else { c := heads, h := m, w := k }
      let bDims : TensorDims := if trB then { c := heads, h := n, w := k } else { c := heads, h := k, w := n }
      let mkNanTensor (d : TensorDims) (off : Nat) : Tensor UInt16 d :=
        fun ch r col => nanPal.getD ((ch.val * 11 + r.val * 5 + col.val * 3 + off) % nanPal.size) 0x7e00
      let g : SSAGraph CoreOp := {
        target := .h16
        inputs := #[(0, "a", mkTy aDims.c aDims.h aDims.w), (1, "b", mkTy bDims.c bDims.h bDims.w)]
        nodes := #[{ name := "mm", op := .matmul trA trB 0x3800, inputs := #[0, 1], outputs := #[(2, mkTy heads m n)] }]
        outputs := #[2]
      }
      let env := Env.set (Env.set Env.empty 0 (tensorToTensorVal aDims (mkNanTensor aDims 1)))
        1 (tensorToTensorVal bDims (mkNanTensor bDims 7))
      let _ ← checkStrictE2EWithEnv s!"h16/mm4d-raw-nan-{tag}" g env
      pure ()

  runChecks parallel checks

private def mkSdpaHighGraph (tgt : Target) : SSAGraph HighOp := {
  target := tgt
  inputs := #[(0, "x", mkTy 8 1 6)]
  nodes := #[
    { name := "wq", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2301))),
      inputs := #[], outputs := #[(1, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wk", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2302))),
      inputs := #[], outputs := #[(2, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wv", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2303))),
      inputs := #[], outputs := #[(3, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wo", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2304))),
      inputs := #[], outputs := #[(4, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "q_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 1], outputs := #[(5, mkTy 8 1 6)] },
    { name := "k_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 2], outputs := #[(6, mkTy 8 1 6)] },
    { name := "v_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 3], outputs := #[(7, mkTy 8 1 6)] },
    { name := "q_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[5], outputs := #[(8, mkTy 2 4 6)] },
    { name := "k_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[6], outputs := #[(9, mkTy 2 4 6)] },
    { name := "v_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[7], outputs := #[(10, mkTy 2 4 6)] },
    { name := "q_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[8], outputs := #[(11, mkTy 2 6 4)] },
    { name := "k_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[9], outputs := #[(12, mkTy 2 6 4)] },
    { name := "v_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[10], outputs := #[(13, mkTy 2 6 4)] },
    { name := "qk", op := .core (.matmul false true 0x3800), inputs := #[11, 12], outputs := #[(14, mkTy 2 6 6)] },
    { name := "probs", op := .softmax 3 false, inputs := #[14], outputs := #[(15, mkTy 2 6 6)] },
    { name := "ctx", op := .core (.matmul false false 0x3c00), inputs := #[15, 13], outputs := #[(16, mkTy 2 6 4)] },
    { name := "ctx_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[16], outputs := #[(17, mkTy 2 4 6)] },
    { name := "ctx_r", op := .core (.reshape #[1, 8, 1, 6]), inputs := #[17], outputs := #[(18, mkTy 8 1 6)] },
    { name := "out_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[18, 4], outputs := #[(19, mkTy 8 1 6)] }
  ]
  outputs := #[19]
}

/-- Verify that for every task `i` in `cm.hwx` reading BAR 3 scratch:
    - `src1Dma` (`regSrc1Dep = 0x4d00`): decoded `depDist` satisfies `dist < i` and
      `i - 1 - dist >= latestScratchWriter`;
    - `src2Dma` (`regSrc2Dep = 0x4d04`): decoded `depDist` satisfies `dist < i` and
      `i - 1 - dist >= latestScratchWriter`;
    - `.kernel`: `extProducerTask = some p` with `p < i` covering `latestScratchWriter` (`p >= latestW`).
    Also checks `validateScratchDepDistFresh` and `validateNeMatmulKeepLive`.
    Returns `(checkedSrc1, reusedNeNonRaw, checkedSrc2, checkedKernel)`. -/
private def checkScratchDepDistFreshAll (label : String) (cm : CompiledMachineProgram) :
    Except String (Nat × Nat × Nat × Nat) := do
  validateScratchDepDistFresh cm.hwx cm.info
  validateNeMatmulKeepLive cm.hwx cm.info
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let rawTasks ← decodeTaskStream cm.info.target text
  if rawTasks.size != fps.size then
    throw s!"{label}: rawTasks.size ({rawTasks.size}) != fps.size ({fps.size})"
  let mut checkedSrc1 : Nat := 0
  let mut reusedNeNonRaw : Nat := 0
  let mut checkedSrc2 : Nat := 0
  let mut checkedKernel : Nat := 0
  for hI : i in [:fps.size] do
    let ti := fps[i]
    let rawTask := rawTasks[i]!
    for b in ti.dramAccesses do
      if b.resource == .scratch && !b.isWrite then
        let mut earlierWriters : Array Nat := #[]
        for j in [:i] do
          if fps[j]!.dramAccesses.any (fun a =>
              a.resource == .scratch && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
            earlierWriters := earlierWriters.push j
        if b.port == .src1Dma then
          let some wDep := rawTask.writes.find? (·.byteAddr == regSrc1Dep)
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via src1Dma without regSrc1Dep (0x4d00)"
          let dk := (← decodeFieldChecked (srcDepMultiLayout "src1Dep") wDep.value "depKind").toNat
          let dist := (← decodeFieldChecked (srcDepMultiLayout "src1Dep") wDep.value "depDist").toNat
          if dk != ti.sync.src1DepKind || dist != ti.sync.src1DepDist then
            throw s!"{label}: task {i} regSrc1Dep (kind={dk}, dist={dist}) != verified sync ({ti.sync.src1DepKind}, {ti.sync.src1DepDist})"
          if dk != 0 then
            if let some latestW := earlierWriters.back? then
              checkedSrc1 := checkedSrc1 + 1
              if earlierWriters.size >= 2 && ti.engine == .ne && i > 0 && !vSrc1DramReadsFromWrite fps[i - 1]! ti then
                reusedNeNonRaw := reusedNeNonRaw + 1
              if dist >= i || i - 1 - dist < latestW then
                throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch [{b.lo},{b.hi}) has stale src1DepDist={dist} (targets task {i - 1 - dist} < latestScratchWriter={latestW}; writers={earlierWriters.toList})"
        else if b.port == .src2Dma then
          let some wDep := rawTask.writes.find? (·.byteAddr == regSrc2Dep)
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via src2Dma without regSrc2Dep (0x4d04)"
          let dk := (← decodeFieldChecked (srcDepMultiLayout "src2Dep") wDep.value "depKind").toNat
          let dist := (← decodeFieldChecked (srcDepMultiLayout "src2Dep") wDep.value "depDist").toNat
          if dk != ti.sync.src2DepKind || dist != ti.sync.src2DepDist then
            throw s!"{label}: task {i} regSrc2Dep (kind={dk}, dist={dist}) != verified sync ({ti.sync.src2DepKind}, {ti.sync.src2DepDist})"
          if dk != 0 then
            if let some latestW := earlierWriters.back? then
              checkedSrc2 := checkedSrc2 + 1
              if dist >= i || i - 1 - dist < latestW then
                throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch [{b.lo},{b.hi}) has stale src2DepDist={dist} (targets task {i - 1 - dist} < latestScratchWriter={latestW}; writers={earlierWriters.toList})"
        else if b.port == .kernel then
          let some p := ti.extProducerTask
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via .kernel without extProducerTask"
          if p >= i then
            throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch .kernel extProducerTask={p} >= task {i}"
          if let some latestW := earlierWriters.back? then
            checkedKernel := checkedKernel + 1
            if p < latestW then
              throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch .kernel [{b.lo},{b.hi}) extProducerTask={p} < latestScratchWriter={latestW}"
  pure (checkedSrc1, reusedNeNonRaw, checkedSrc2, checkedKernel)

/-- PE 2-input scratch-reuse graph exercising `src2Dma` reading a reused BAR 3 scratch slot
    (slot 0 written by `t0` and overwritten by `t2`, then consumed by `t4 = add(t3, t2)` on `src2Dma`). -/
private def mkPe2ScratchReuseGraph (tgt : Target) : SSAGraph CoreOp := {
  target := tgt
  inputs := #[(0, "x", mkTy 4 4 8)]
  nodes := #[
    { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
    { name := "a1", op := .elemUnary .square, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
    { name := "a2", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] },
    { name := "a3", op := .elemUnary .abs, inputs := #[2], outputs := #[(4, mkTy 4 4 8)] },
    { name := "out", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, mkTy 4 4 8)] }
  ]
  outputs := #[5]
}

private def checkSdpaScratchReuseSrc1DepDist : Except String Unit := do
  for tgt in #[Target.h16, Target.h17] do
    let (gCore, _) ← decomposeGraph (mkSdpaHighGraph tgt)
    let (_, _, cmAuto) ← checkStrictMultiE2E s!"{tgt.name}/sdpa-scratch-depdist-auto" gCore 2310
      .off true #[] .auto 2 false false
    let _ ← checkScratchDepDistFreshAll s!"{tgt.name}/sdpa-scratch-depdist-auto" cmAuto
    let (_, _, cmDram) ← checkStrictMultiE2E s!"{tgt.name}/sdpa-scratch-depdist-dram" gCore 2310
      .off true #[] .dram 2 false false
    let (checkedSrc1, reusedNeNonRaw, _, checkedKernel) ←
      checkScratchDepDistFreshAll s!"{tgt.name}/sdpa-scratch-depdist-dram" cmDram
    if checkedSrc1 == 0 || reusedNeNonRaw == 0 || checkedKernel == 0 then
      throw s!"{tgt.name}/sdpa-scratch-depdist-dram: expected non-vacuous BAR 3 scratch checks (src1={checkedSrc1}, reusedNeNonRaw={reusedNeNonRaw}, kernel={checkedKernel})"

    -- 2-slice scratch-kernel matmul confirming `.kernel` extProducerTask & keepLive across both slices
    let g2Slice : SSAGraph CoreOp := {
      target := tgt
      inputs := #[(0, "a", mkTy 2 20 6), (1, "b", mkTy 2 6 5)]
      nodes := #[
        { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 20 6)] },
        { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
        { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 20 5)] }
      ]
      outputs := #[4]
    }
    let (_, _, cm2Slice) ← checkStrictMultiE2E s!"{tgt.name}/mm-2slice-scratch-kernel" g2Slice 2315
      .off true #[] .dram 2 true false
    let (_, _, _, k2Slice) ← checkScratchDepDistFreshAll s!"{tgt.name}/mm-2slice-scratch-kernel" cm2Slice
    if k2Slice < 2 then
      throw s!"{tgt.name}/mm-2slice-scratch-kernel: expected >= 2 scratch-kernel checks across 2 slices, got {k2Slice}"

    -- PE 2-input scratch-reuse graph exercising `src2Dma` depDist freshness
    let gPe2 := mkPe2ScratchReuseGraph tgt
    let (_, _, cmPe2) ← checkStrictMultiE2E s!"{tgt.name}/pe2-scratch-reuse-src2" gPe2 2318
      .off true #[] .dram 2 true false
    let (s1Pe2, _, s2Pe2, _) ← checkScratchDepDistFreshAll s!"{tgt.name}/pe2-scratch-reuse-src2" cmPe2
    if s1Pe2 == 0 || s2Pe2 == 0 then
      throw s!"{tgt.name}/pe2-scratch-reuse-src2: expected non-vacuous PE src1/src2 scratch checks (src1={s1Pe2}, src2={s2Pe2})"
  pure ()

private def checkVerifiedAttentionAndTransformer (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. Full `--strict-verified` Multi-Head Self-Attention (SDPA) DAG:
    --    X : [1, 8, 1, 6] (H=2 heads, dh=4, D=8, S=6)
    --    Q,K,V = 1x1 conv -> reshape [1,2,4,6] -> transpose [0,1,3,2] -> [1,2,6,4]
    --    Scores = Q @ K^T (scale = 0.5 = 1/sqrt(4)) -> [1,2,6,6]
    --    P = softmax(axis=3) -> [1,2,6,6]
    --    Ctx = P @ V -> [1,2,6,4]
    --    Out = transpose [0,1,3,2] -> reshape [1,8,1,6] -> 1x1 conv proj -> [1,8,1,6]
    checks := checks.push fun () => do
      let gHi := mkSdpaHighGraph tgt
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/sdpa-mha-dag" gCore 2310 (checkUnmemo := false)
      pure ()

    -- 2. Full `--strict-verified` Transformer Block DAG:
    --    RMSNorm -> SDPA + residual -> RMSNorm -> FFN (1x1 conv + SiLU + 1x1 conv) + residual
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 6)]
        nodes := #[
          { name := "norm1", op := .rmsNorm 1 1e-3 false, inputs := #[0], outputs := #[(1, mkTy 8 1 6)] },
          { name := "wq", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2321))),
            inputs := #[], outputs := #[(2, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wk", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2322))),
            inputs := #[], outputs := #[(3, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wv", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2323))),
            inputs := #[], outputs := #[(4, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wo", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2324))),
            inputs := #[], outputs := #[(5, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "q_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 2], outputs := #[(6, mkTy 8 1 6)] },
          { name := "k_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 3], outputs := #[(7, mkTy 8 1 6)] },
          { name := "v_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 4], outputs := #[(8, mkTy 8 1 6)] },
          { name := "q_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[6], outputs := #[(9, mkTy 2 4 6)] },
          { name := "k_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[7], outputs := #[(10, mkTy 2 4 6)] },
          { name := "v_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[8], outputs := #[(11, mkTy 2 4 6)] },
          { name := "q_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[9], outputs := #[(12, mkTy 2 6 4)] },
          { name := "k_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[10], outputs := #[(13, mkTy 2 6 4)] },
          { name := "v_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[11], outputs := #[(14, mkTy 2 6 4)] },
          { name := "qk", op := .core (.matmul false true 0x3800), inputs := #[12, 13], outputs := #[(15, mkTy 2 6 6)] },
          { name := "probs", op := .softmax 3 false, inputs := #[15], outputs := #[(16, mkTy 2 6 6)] },
          { name := "ctx", op := .core (.matmul false false 0x3c00), inputs := #[16, 14], outputs := #[(17, mkTy 2 6 4)] },
          { name := "ctx_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[17], outputs := #[(18, mkTy 2 4 6)] },
          { name := "ctx_r", op := .core (.reshape #[1, 8, 1, 6]), inputs := #[18], outputs := #[(19, mkTy 8 1 6)] },
          { name := "attn_out", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[19, 5], outputs := #[(20, mkTy 8 1 6)] },
          { name := "res1", op := .core (.elemBinary .add), inputs := #[0, 20], outputs := #[(21, mkTy 8 1 6)] },
          { name := "norm2", op := .rmsNorm 1 1e-3 false, inputs := #[21], outputs := #[(22, mkTy 8 1 6)] },
          { name := "w1", op := .core (.const (.fp16 (mkF16Bytes (16 * 8) 2325))),
            inputs := #[], outputs := #[(23, { shape := #[16, 8, 1, 1], dtype := .fp16 })] },
          { name := "w2", op := .core (.const (.fp16 (mkF16Bytes (8 * 16) 2326))),
            inputs := #[], outputs := #[(24, { shape := #[8, 16, 1, 1], dtype := .fp16 })] },
          { name := "ffn1", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[22, 23], outputs := #[(25, mkTy 16 1 6)] },
          { name := "act", op := .core (.lut (.lut .silu)), inputs := #[25], outputs := #[(26, mkTy 16 1 6)] },
          { name := "ffn2", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[26, 24], outputs := #[(27, mkTy 8 1 6)] },
          { name := "res2", op := .core (.elemBinary .add), inputs := #[21, 27], outputs := #[(28, mkTy 8 1 6)] }
        ]
        outputs := #[28]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/transformer-block-dag" gCore 2330 (checkUnmemo := false)
      pure ()

  runChecks parallel checks

/-- Find the first task index matching `kind` in an HWX program. -/
private def findTaskIdxByKind (hwx : ByteArray) (info : HwxInfo) (kind : TaskKind) : Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  for h : i in [:tasks.size] do
    if classifyTask tasks[i] == kind then
      return i
  throw s!"findTaskIdxByKind: no task of kind {repr kind} found"

private def checkVerifiedMatmulViewNegativeAndTamper : Except String Unit := do
  -- 1. Raw (non-normed) graph input directly to non-identity reshape / transpose MUST fail closed
  let gRawReshape : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[{ name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] }]
    outputs := #[1]
  }
  expectStrictRejected "strict-reject-raw-nonid-reshape" gRawReshape

  let gRawTranspose : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 6)]
    nodes := #[{ name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[0], outputs := #[(1, mkTy 4 6 3)] }]
    outputs := #[1]
  }
  expectStrictRejected "strict-reject-raw-nonid-transpose" gRawTranspose

  -- 2. Invalid matmul scaleBits (NaN, +Inf, -Inf, +0.0, -0.0) MUST fail closed
  for (lbl, badSc) in #[
      ("nan", (0x7e00 : UInt16)),
      ("pos-inf", (0x7c00 : UInt16)),
      ("neg-inf", (0xfc00 : UInt16)),
      ("pos-zero", (0x0000 : UInt16)),
      ("neg-zero", (0x8000 : UInt16))] do
    let gBadSc : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "a", mkTy 2 4 8), (1, "b", mkTy 2 8 4)]
      nodes := #[{ name := "mm", op := .matmul false false badSc, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }]
      outputs := #[2]
    }
    expectStrictRejected s!"strict-reject-matmul-scale-{lbl}" gBadSc

  -- 3. Direct HWX tamper tests on verified `neMatmul` (`H=2, M=4, K=8, N=4, DMA`)
  let gMmTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 4 8), (1, "b", mkTy 2 8 4)]
    nodes := #[{ name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }]
    outputs := #[2]
  }
  let (aneMm, _, cmMm) ← checkStrictMultiE2E "tamper-setup-nematmul" gMmTamper 2401 .off true #[] .dram 2 false
  let mmIdx ← findTaskIdxByKind cmMm.hwx cmMm.info .neMatmul

  -- 3a. Flip `regNeScale` (`0x3c00 -> 0x3800`)
  let mmScOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regNeScale
  let badMmScHwx ← putU32LE cmMm.hwx mmScOff 0x3800
  let badMmScInfo ← validateHwx badMmScHwx
  expectErrorContains "tamper-nematmul-scaleBits" "neMatmul scale"
    (validateMultiDagHwx aneMm badMmScHwx badMmScInfo true)

  -- 3b. Flip `regChunkOffset 0` (`0 -> 64`, stays in-bounds so `validateHwx` passes and `validateMultiDagHwx` catches it)
  let mmChkOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx (regChunkOffset 0)
  let origChk ← readU32LE cmMm.hwx mmChkOff
  let badMmChkHwx ← putU32LE cmMm.hwx mmChkOff (origChk + 64)
  let badMmChkInfo ← validateHwx badMmChkHwx
  expectErrorContains "tamper-nematmul-chunkOffset" "chunkOffset"
    (validateMultiDagHwx aneMm badMmChkHwx badMmChkInfo true)

  -- 3c. Flip `regKernelBatchStride` (`kBatchSt` on `heads = 2 > 1`: `256 -> 64`, in-bounds)
  let mmKbOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regKernelBatchStride
  let badMmKbHwx ← putU32LE cmMm.hwx mmKbOff 64
  let badMmKbInfo ← validateHwx badMmKbHwx
  expectErrorContains "tamper-nematmul-kBatchSt" "kernelBatchStride"
    (validateMultiDagHwx aneMm badMmKbHwx badMmKbInfo true)

  -- 3d. Flip `regResDmaNStride` (`outNSt` on `heads = 2 > 1`: `256 -> 64`, in-bounds)
  let mmOutNOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regResDmaNStride
  let badMmOutNHwx ← putU32LE cmMm.hwx mmOutNOff 64
  let badMmOutNInfo ← validateHwx badMmOutNHwx
  expectErrorContains "tamper-nematmul-outNSt" "resDmaNStride"
    (validateMultiDagHwx aneMm badMmOutNHwx badMmOutNInfo true)

  -- 3e. Flip `regResDmaPlaneStride` (`outPlaneSt` on `m = 4 > 1`: `64 -> 0`)
  let mmOutPOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regResDmaPlaneStride
  let badMmOutPHwx ← putU32LE cmMm.hwx mmOutPOff 0
  let badMmOutPInfo ← validateHwx badMmOutPHwx
  expectErrorContains "tamper-nematmul-outPlaneSt" "resDmaPlaneStride"
    (validateMultiDagHwx aneMm badMmOutPHwx badMmOutPInfo true)

  -- 4. Direct HWX tamper tests on verified `neView` (reshape plain mode & transpose T-mode)
  let gReshTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 2 4)] },
      { name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[1], outputs := #[(2, mkTy 8 1 4)] }
    ]
    outputs := #[2]
  }
  let (aneResh, _, cmResh) ← checkStrictMultiE2E "tamper-setup-neview-reshape" gReshTamper 2402 .off true #[] .dram 2 false
  let reshIdx ← findTaskIdxByKind cmResh.hwx cmResh.info .neView

  -- 4a. Flip `regSrc1DmaPlaneStride` on reshape `.neView` (`64 -> 0`, in-bounds)
  let rPlOff ← findRegFileOffsetAt cmResh.hwx cmResh.info reshIdx regSrc1DmaPlaneStride
  let badRPlHwx ← putU32LE cmResh.hwx rPlOff 0
  let badRPlInfo ← validateHwx badRPlHwx
  expectErrorContains "tamper-neview-reshape-planeStride" "src1DmaPlaneStride"
    (validateMultiDagHwx aneResh badRPlHwx badRPlInfo true)

  -- 4b. Flip `transposeOut` bit 28 in `regNeCommon` on plain-mode reshape `.neView`
  let rComOff ← findRegFileOffsetAt cmResh.hwx cmResh.info reshIdx regNeCommon
  let origRCom ← readU32LE cmResh.hwx rComOff
  let badRComHwx ← putU32LE cmResh.hwx rComOff (origRCom ^^^ ((1 : UInt32) <<< 28))
  let badRComInfo ← validateHwx badRComHwx
  expectErrorContains "tamper-neview-reshape-transposeOut" "T-mode"
    (validateMultiDagHwx aneResh badRComHwx badRComInfo true)

  let gTrTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 6)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
      { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 6 3 4)] }
    ]
    outputs := #[2]
  }
  let (aneTr, _, cmTr) ← checkStrictMultiE2E "tamper-setup-neview-transpose" gTrTamper 2403 .off true #[] .dram 2 false
  let trIdx ← findTaskIdxByKind cmTr.hwx cmTr.info .neView

  -- 4c. Flip `regSrc1DmaRowStride` on transpose `.neView` (`64 -> 0`, in-bounds)
  let tRowOff ← findRegFileOffsetAt cmTr.hwx cmTr.info trIdx regSrc1DmaRowStride
  let badTRowHwx ← putU32LE cmTr.hwx tRowOff 0
  let badTRowInfo ← validateHwx badTRowHwx
  expectErrorContains "tamper-neview-transpose-rowStride" "src1DmaRowStride"
    (validateMultiDagHwx aneTr badTRowHwx badTRowInfo true)

  -- 4d. Flip `transposeOut` bit 28 in `regNeCommon` on T-mode transpose `.neView`
  let tComOff ← findRegFileOffsetAt cmTr.hwx cmTr.info trIdx regNeCommon
  let origTCom ← readU32LE cmTr.hwx tComOff
  let badTComHwx ← putU32LE cmTr.hwx tComOff (origTCom ^^^ ((1 : UInt32) <<< 28))
  let badTComInfo ← validateHwx badTComHwx
  expectErrorContains "tamper-neview-transpose-transposeOut" "plain transpose"
    (validateMultiDagHwx aneTr badTComHwx badTComInfo true)

  -- 5. Direct HWX tamper tests for H1 (`validateScratchDepDistFresh`) and M2 (`validateNeMatmulKeepLive`)
  -- 5a. Stale `src1DepDist` on SDPA (.dram): patch `regSrc1Dep` on a reused scratch read to point to an earlier writer
  let (gSdpaCore, _) ← decomposeGraph (mkSdpaHighGraph .h16)
  let (_, _, cmSdpaDram) ← checkStrictMultiE2E "tamper-setup-sdpa-dram" gSdpaCore 2410 .off true #[] .dram 2 false false
  let (_, fpsSdpa) ← verifyHwxTasksWithFootprints cmSdpaDram.hwx cmSdpaDram.info true
  let mut sdpaTarget? : Option (Nat × Nat) := none
  for i in [:fpsSdpa.size] do
    if sdpaTarget?.isNone then
      for b in fpsSdpa[i]!.dramAccesses do
        if sdpaTarget?.isNone && b.resource == .scratch && !b.isWrite && b.port == .src1Dma then
          let mut ws : Array Nat := #[]
          for j in [:i] do
            if fpsSdpa[j]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push j
          if ws.size >= 2 then
            let latestW := ws.back!
            if i - latestW <= 15 then
              sdpaTarget? := some (i, i - latestW)
  let some (sdpaTid, sdpaStaleDist) := sdpaTarget?
    | throw "tamper-5a-sdpa-src1DepDist: could not locate reused BAR 3 scratch src1Dma task"
  let sdpaDepOff ← findRegFileOffsetAt cmSdpaDram.hwx cmSdpaDram.info sdpaTid regSrc1Dep
  let origSdpaDep ← readU32LE cmSdpaDram.hwx sdpaDepOff
  let sdpaDepCode ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "code"
  let sdpaDepTask ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "task"
  let sdpaDepKind ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "depKind"
  let badSdpaDepWord ← encodeWord (srcDepMultiLayout "src1Dep") #[
    ("code", sdpaDepCode), ("task", sdpaDepTask),
    ("depDist", sdpaStaleDist.toUInt32), ("depKind", sdpaDepKind)
  ]
  let badSdpaDepHwx ← putU32LE cmSdpaDram.hwx sdpaDepOff badSdpaDepWord
  let badSdpaDepInfo ← validateHwx badSdpaDepHwx
  expectErrorContains "tamper-5a-sdpa-stale-src1DepDist" "stale src1DepDist"
    (validateScratchDepDistFresh badSdpaDepHwx badSdpaDepInfo)

  -- 5b. Stale `src2DepDist` on PE 2-input scratch-reuse graph
  let (_, _, cmPe2Dram) ← checkStrictMultiE2E "tamper-setup-pe2-dram" (mkPe2ScratchReuseGraph .h16) 2411
    .off true #[] .dram 2 false false
  let (_, fpsPe2) ← verifyHwxTasksWithFootprints cmPe2Dram.hwx cmPe2Dram.info true
  let mut pe2Target? : Option (Nat × Nat) := none
  for i in [:fpsPe2.size] do
    if pe2Target?.isNone then
      for b in fpsPe2[i]!.dramAccesses do
        if pe2Target?.isNone && b.resource == .scratch && !b.isWrite && b.port == .src2Dma then
          let mut ws : Array Nat := #[]
          for j in [:i] do
            if fpsPe2[j]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push j
          if ws.size >= 2 then
            let latestW := ws.back!
            if i - latestW <= 15 then
              pe2Target? := some (i, i - latestW)
  let some (pe2Tid, pe2StaleDist) := pe2Target?
    | throw "tamper-5b-pe2-src2DepDist: could not locate reused BAR 3 scratch src2Dma task"
  let pe2DepOff ← findRegFileOffsetAt cmPe2Dram.hwx cmPe2Dram.info pe2Tid regSrc2Dep
  let origPe2Dep ← readU32LE cmPe2Dram.hwx pe2DepOff
  let pe2DepCode ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "code"
  let pe2DepTask ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "task"
  let pe2DepKind ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "depKind"
  let badPe2DepWord ← encodeWord (srcDepMultiLayout "src2Dep") #[
    ("code", pe2DepCode), ("task", pe2DepTask),
    ("depDist", pe2StaleDist.toUInt32), ("depKind", pe2DepKind)
  ]
  let badPe2DepHwx ← putU32LE cmPe2Dram.hwx pe2DepOff badPe2DepWord
  let badPe2DepInfo ← validateHwx badPe2DepHwx
  expectErrorContains "tamper-5b-pe2-stale-src2DepDist" "stale src2DepDist"
    (validateScratchDepDistFresh badPe2DepHwx badPe2DepInfo)

  -- 5c. Cleared `keepLive` bit (bit 7 of `0x5520`) on slice 0 of a 2-slice scratch-kernel `neMatmul`
  let g2SliceKl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 20 6), (1, "b", mkTy 2 6 5)]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 20 6)] },
      { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
      { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 20 5)] }
    ]
    outputs := #[4]
  }
  let (_, _, cm2SliceKl) ← checkStrictMultiE2E "tamper-setup-2slice-keeplive" g2SliceKl 2412
    .off true #[] .dram 2 false false
  let mmSlice0Idx ← findTaskIdxByKind cm2SliceKl.hwx cm2SliceKl.info .neMatmul
  let slot0Off ← findRegFileOffsetAt cm2SliceKl.hwx cm2SliceKl.info mmSlice0Idx (regChunkSlot 0)
  let origSlot0 ← readU32LE cm2SliceKl.hwx slot0Off
  let origKl ← decodeFieldChecked chunkSlotDynLayout origSlot0 "keepLive"
  if origKl != 1 then
    throw s!"tamper-5c-keeplive: expected keepLive=1 on slice 0 chunkSlot[0], got {toHex origSlot0.toNat}"
  let badKlHwx ← putU32LE cm2SliceKl.hwx slot0Off (origSlot0 &&& (~~~((1 : UInt32) <<< 7)))
  let badKlInfo ← validateHwx badKlHwx
  expectErrorContains "tamper-5c-cleared-keeplive" "clears keepLive"
    (validateNeMatmulKeepLive badKlHwx badKlInfo)

  -- 6. Direct `Machine.runBytes` negative tests for tightened `decodeNeMatmulCtrl` (`F > ceilLog2 M` and `shMax > 1`)
  let gMmCtrl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 1 4 8), (1, "b", mkTy 1 8 4)]
    nodes := #[{ name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, mkTy 1 4 4)] }]
    outputs := #[2]
  }
  let (_, _, cmMmCtrl) ← checkStrictMultiE2E "tamper-setup-nematmul-ctrl" gMmCtrl 2415 .off true #[] .dram 2 false false
  let dCtrlA : TensorDims := { c := 1, h := 4, w := 8 }
  let dCtrlB : TensorDims := { c := 1, h := 8, w := 4 }
  let mmCtrlInBytes : Array ByteArray := #[
    bytesOfSurface (surfaceOf dCtrlA (mkTensor dCtrlA 2415)),
    bytesOfSurface (surfaceOf dCtrlB (mkTensor dCtrlB 2416))
  ]
  -- Baseline succeeds before tampering
  let _ ← Machine.runBytes cmMmCtrl.hwx mmCtrlInBytes
  let mmCtrlIdx ← findTaskIdxByKind cmMmCtrl.hwx cmMmCtrl.info .neMatmul
  let mmComOff ← findRegFileOffsetAt cmMmCtrl.hwx cmMmCtrl.info mmCtrlIdx regNeCommon
  let origMmCom ← readU32LE cmMmCtrl.hwx mmComOff
  let origLo2 ← decodeFieldChecked neMatmulCommonLayout origMmCom "lo2"
  let origShPref ← decodeFieldChecked neMatmulCommonLayout origMmCom "shPref"
  let origShMin ← decodeFieldChecked neMatmulCommonLayout origMmCom "shMin"
  let origShMax ← decodeFieldChecked neMatmulCommonLayout origMmCom "shMax"
  let origF ← decodeFieldChecked neMatmulCommonLayout origMmCom "F"
  let origDyn ← decodeFieldChecked neMatmulCommonLayout origMmCom "dynKern"
  -- 6a. Tamper `F` from `ceilLog2 4 = 2` up to `3` (`F > ceilLog2 M`)
  let badFWord ← encodeWord neMatmulCommonLayout #[
    ("lo2", origLo2), ("shPref", origShPref), ("shMin", origShMin),
    ("shMax", origShMax), ("F", 3), ("dynKern", origDyn)
  ]
  let badFHwx ← putU32LE cmMmCtrl.hwx mmComOff badFWord
  expectErrorContains "tamper-6a-runBytes-F-gt-ceilLog2-M" "invalid F=3 for M=4"
    (Machine.runBytes badFHwx mmCtrlInBytes)
  -- 6b. Tamper `shMax` to `2` (above verified bound `1`)
  let badShMaxWord ← encodeWord neMatmulCommonLayout #[
    ("lo2", origLo2), ("shPref", origShPref), ("shMin", origShMin),
    ("shMax", 2), ("F", origF), ("dynKern", origDyn)
  ]
  let badShMaxHwx ← putU32LE cmMmCtrl.hwx mmComOff badShMaxWord
  expectErrorContains "tamper-6b-runBytes-shMax-gt-1" "invalid shifts"
    (Machine.runBytes badShMaxHwx mmCtrlInBytes)
  pure ()

def runV2StrictVerifiedTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Pure Nat-based `invF16 n == floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all 1 ≤ n ≤ 120
  tasks := tasks.push (fun () => checkOk "v2-strict: invF16 matches floatToF16CanonicalZero (1.0 / n) for all 1 <= n <= 120" (do
    for n in [1:121] do
      let got := invF16 n
      let want := floatToF16CanonicalZero (1.0 / Float.ofNat n)
      if got != want then
        throw s!"invF16 {n}: got {toHex got.toNat}, want {toHex want.toNat}"
    pure ()
  ))

  -- 2. pePool (max/avg, excludePad=true/false, 2x2..5x5) & nePool (max/avg, 6x6/7x7) under strictVerified=true
  tasks := tasks.push (fun () => checkOk "v2-strict positive: pePool (2x2..5x5, max/avg, excl=true/false) and nePool (6x6, 7x7) bit-exact vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- pePool cases: (label, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow)
      let peCases : Array (String × PoolKind × Nat × Nat × Nat × Nat × PoolPad × Bool × Nat × Nat × Nat × Nat × Nat) := #[
        ("pe-max-2x2-s2",   .max, 2, 2, 2, 2, .custom 0 0 0 0, true,  4, 8, 8, 4, 4),
        ("pe-avg-3x3-exT",  .avg, 3, 3, 1, 1, .custom 1 1 1 1, true,  4, 6, 8, 6, 8),
        ("pe-avg-3x3-exF",  .avg, 3, 3, 2, 2, .custom 1 1 1 1, false, 4, 7, 9, 4, 5),
        ("pe-max-5x5-s1",   .max, 5, 5, 1, 1, .custom 2 2 2 2, true,  4, 7, 8, 7, 8),
        ("pe-avg-4x4-s2",   .avg, 4, 4, 2, 2, .custom 0 0 0 0, false, 4, 8, 8, 3, 3)
      ]
      for (lbl, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow) in peCases do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy c h w)]
            nodes := #[
              { name := "p", op := .pool kind kh kw sh sw pad excl, inputs := #[0], outputs := #[(1, mkTy c oh ow)] }
            ]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/{lbl}" g (kh * 7 + kw)
          pure ()
      -- nePool cases: 6x6 & 7x7 max and avg (pad=0)
      let neCases : Array (String × PoolKind × Nat × Nat × Nat × Nat × PoolPad × Bool × Nat × Nat × Nat × Nat × Nat) := #[
        ("ne-max-6x6-s2",   .max, 6, 6, 2, 2, .custom 0 0 0 0, true,  4, 12, 12, 4, 4),
        ("ne-avg-6x6-s1",   .avg, 6, 6, 1, 1, .custom 0 0 0 0, false, 4, 8, 10, 3, 5),
        ("ne-max-7x7-s2",   .max, 7, 7, 2, 2, .custom 1 1 1 1, true,  4, 11, 11, 4, 4),
        ("ne-avg-7x7-exT0", .avg, 7, 7, 1, 1, .custom 0 0 0 0, true,  4, 9, 9, 3, 3)
      ]
      for (lbl, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow) in neCases do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy c h w)]
            nodes := #[
              { name := "np", op := .pool kind kh kw sh sw pad excl, inputs := #[0], outputs := #[(1, mkTy c oh ow)] }
            ]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/{lbl}" g (kh * 11 + kw)
          pure ()
    runChecks parallel checks
  ))

  -- 3. C-axis cSlice & cConcat (zero-copy & materialized, including c=1 and h=1) under strictVerified=true
  tasks := tasks.push (fun () => checkOk "v2-strict positive: cSlice and cConcat (zero-copy & materialized, incl. c=1 and h=1) bit-exact vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. Zero-copy cSlice from graph input -> 1x1 conv (0 tasks for slice, 1 task total)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 4 8)]
          nodes := #[
            { name := "sl", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 11)),
              inputs := #[], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/cslice-zerocopy" g 11
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/cslice-zerocopy: expected 1 task (zero-copy cSlice), got {cm.verifySummary.total}"
        pure ()
      -- 3b. Materialized cSlice: relu -> slice (graph output)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 6 4 8)] },
            { name := "sl", op := .slice #[0, 1, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 3 4 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cslice-materialized" g 13
        pure ()
      -- 3c. cSlice with c=1 and h=1 (both zero-copy and materialized)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 1 8)] },
            { name := "sl1", op := .slice #[0, 1, 0, 0] #[1, 2, 1, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 1 1 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cslice-c1-h1" g 17
        pure ()
      -- 3d. cConcat of two computed branches -> relu (and directly as graph output)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "b0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b1", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[1, 2], outputs := #[(3, mkTy 8 4 8)] },
            { name := "out", op := .elemUnary .neg, inputs := #[3], outputs := #[(4, mkTy 8 4 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cconcat-2branch" g 19
        pure ()
      -- 3e. Materialized cConcat with c=1, h=1 slices + shared branch (forces materialized copy)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 1 1 8)]
          nodes := #[
            { name := "b0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 1 1 8)] },
            { name := "cat", op := .concat 1, inputs := #[1, 1], outputs := #[(2, mkTy 2 1 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cconcat-c1-h1-mat" g 23
        pure ()
      -- 3f. Zero-copy cSlice -> independent 1x1 convs -> zero-copy cConcat (2 tasks total)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "s0", op := .slice #[0, 0, 0, 0] #[1, 2, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(1, mkTy 2 4 8)] },
            { name := "s1", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "w0", op := .const (.fp16 (mkF16Bytes (2 * 2 * 1) 29)),
              inputs := #[], outputs := #[(3, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
            { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 31)),
              inputs := #[], outputs := #[(4, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 3], outputs := #[(5, mkTy 2 4 8)] },
            { name := "c1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
              inputs := #[2, 4], outputs := #[(6, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[5, 6], outputs := #[(7, mkTy 6 4 8)] }
          ]
          outputs := #[7]
        }
        let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/slice-conv1x1-concat-zerocopy" g 29
        if cm.verifySummary.total != 2 then
          throw s!"{tgt.name}/slice-conv1x1-concat-zerocopy: expected 2 tasks (zero-copy slice+concat), got {cm.verifySummary.total}"
        pure ()
      -- 3g. Materialized cSlice (from computed relu) -> independent ops -> materialized cConcat
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 6 4 8)] },
            { name := "s0", op := .slice #[0, 0, 0, 0] #[1, 2, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 2 4 8)] },
            { name := "s1", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(3, mkTy 4 4 8)] },
            { name := "a0", op := .lut .relu, inputs := #[2], outputs := #[(4, mkTy 2 4 8)] },
            { name := "a1", op := .elemUnary .abs, inputs := #[3], outputs := #[(5, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[4, 5], outputs := #[(6, mkTy 6 4 8)] }
          ]
          outputs := #[6]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/slice-op-concat-mat" g 33
        pure ()
    runChecks parallel checks
  ))

  -- 4. Negative fail-closed strictVerified=true rejection tests (truly unsupported features)
  tasks := tasks.push (fun () => checkOk "v2-strict negative: strictVerified=true fails closed on raw-input non-id reshape/transpose, unmodeled elemUnary log, unsafe donation (lr>=fw), and multi-output donation" (do
    -- 4a. raw (non-normed) input directly to non-identity reshape
    let gRawResh : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 2 4)]
      nodes := #[{ name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-raw-reshape" gRawResh

    -- 4b. raw (non-normed) input directly to non-trivial transpose
    let gTr : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[0], outputs := #[(1, mkTy 4 8 4)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-transpose" gTr

    -- 4c. unmodeled elemUnary op (log)
    let gLog : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "lg", op := .elemUnary .log, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-elem-log" gLog

    -- 4d. unsafe buffer donation where lastReadTask >= firstWriteTask (single-task lr=0, fw=0)
    let gUnsafeDon : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-unsafe-donation-lr-ge-fw" gUnsafeDon .off true #[(0, 0)]

    -- 4e. buffer donation on multi-output graph (unsupported)
    let gMultiDon : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "a", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
        { name := "b", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
      ]
      outputs := #[1, 2]
    }
    expectStrictRejected "strict-reject-multi-output-donation" gMultiDon .off true #[(0, 0)]
  ))

  -- 4b. Positive SOK channel-split tests (Pattern 1A zero-copy to surface/scratch, Pattern 1B materialized sok_concat)
  tasks := tasks.push (fun () => checkOk "v2-strict positive SOK: 1x1 dense Cout=768 (Pattern 1A surface & scratch) and 3x3 dense Cout=640 (Pattern 1B sok_concat) bit-exact vs coreFp16Sem" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 1A-surf: 1x1 dense conv Cin=8 -> Cout=768, H=2, W=4 (zero-copy SOK directly to output surface)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 2 4)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 501)),
              inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
              inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-1x1-768-surf" g 501
        if cm.verifySummary.total < 2 then
          throw s!"{tgt.name}/sok-1x1-768-surf: expected SOK split (>= 2 tasks), got {cm.verifySummary.total}"
        pure ()

      -- 1A-scratch: 1x1 dense conv Cin=8 -> Cout=768 followed by PE abs (Pattern 1A to scratch -> PE)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 2 4)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 503)),
              inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 768 504)),
              inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] },
            { name := "p", op := .elemUnary .abs,
              inputs := #[3], outputs := #[(4, mkTy 768 2 4)] }
          ]
          outputs := #[4]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-1x1-768-scratch-pe" g 503
        if cm.verifySummary.total < 3 then
          throw s!"{tgt.name}/sok-1x1-768-scratch-pe: expected SOK split + PE (>= 3 tasks), got {cm.verifySummary.total}"
        pure ()

      -- 1B-mat: 3x3 dense conv Cin=96 -> Cout=640 as graph output (exceeds 64 KiB/chunk on both H16 & H17 => Pattern 1B materialized sok_concat!)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 96 1 2)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 96 * 9) 505)),
              inputs := #[], outputs := #[(1, { shape := #[640, 96, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 640 506)),
              inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 1 2)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-3x3-640-mat" g 505
        if cm.verifySummary.total < 4 then
          throw s!"{tgt.name}/sok-3x3-640-mat: expected Pattern 1B (>= 4 tasks), got {cm.verifySummary.total}"
        pure ()
    runChecks parallel checks
  ))

  -- 4c. Positive Multi-Output Packed Surface tests (2 homogeneous, 3 heterogeneous, H-stripped, W-stripped)
  tasks := tasks.push (fun () => checkOk "v2-strict positive multi-output: 2 homogeneous, 3 heterogeneous, multi-output H-strip (axis=2), and multi-output W-strip (axis=3) bit-exact vs coreFp16Sem" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 2 homogeneous outputs (mix of direct 1x1 conv + pack_out PE abs)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 601)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "a", op := .elemUnary .abs,
              inputs := #[0], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[2, 3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/multi-2-homog" g 601 (checkConc := true)
        pure ()

      -- 3 heterogeneous outputs (different H and W via pooling + 1x1 conv + PE)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 8 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 8 8)] },
            { name := "p1", op := .pool .max 2 2 2 2 (.custom 0 0 0 0) true,
              inputs := #[1], outputs := #[(2, mkTy 4 4 4)] },
            { name := "p2", op := .pool .avg 2 2 2 2 (.custom 0 0 0 0) false,
              inputs := #[2], outputs := #[(3, mkTy 4 2 2)] }
          ]
          outputs := #[1, 2, 3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/multi-3-heterog" g 603 (checkConc := true)
        pure ()

      -- Multi-output H-stripped (stripAxis = 2, fixed 4 on H=8, 2 outputs: 1x1 conv direct + PE pack_out)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 8 8)]
          nodes := #[
            { name := "w0", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 605)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
            { name := "c3", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 8 8)] },
            { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 606)),
              inputs := #[], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
              inputs := #[2, 3], outputs := #[(4, mkTy 4 8 8)] },
            { name := "y1", op := .elemUnary .abs,
              inputs := #[2], outputs := #[(5, mkTy 4 8 8)] }
          ]
          outputs := #[4, 5]
        }
        let (_, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/multi-hstrip" g 605 (.fixed 4) false
        if aneOut.stripAxis != 2 || aneOut.stripCount <= 1 then
          throw s!"{tgt.name}/multi-hstrip: expected H-strip (axis=2, count>1), got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
        pure ()

      -- Multi-output W-stripped (stripAxis = 3, W=96, stripW=32, 2 outputs)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 96)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 607)),
              inputs := #[], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 2], outputs := #[(3, mkTy 4 1 96)] },
            { name := "y1", op := .elemUnary .square,
              inputs := #[1], outputs := #[(4, mkTy 4 1 96)] }
          ]
          outputs := #[3, 4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/multi-wstrip" g 32 607
        pure ()
    runChecks parallel checks
  ))

  -- 4d. Positive W-strip (stripAxis = 3) tests: equal strips, non-aligned tail, automatic StripMode.auto
  tasks := tasks.push (fun () => checkOk "v2-strict positive W-strip: equal strips (W=96,s=32), non-aligned tail (W=100,s=32,curW=4 with LUT), and automatic StripMode.auto (allowW=true)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- Equal strips: W=96, stripW=32, PE + 1x1 conv
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 96)]
          nodes := #[
            { name := "s", op := .elemUnary (.scalarAdd 0x3800), inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 1) 701)),
              inputs := #[], outputs := #[(2, { shape := #[6, 4, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 6 702)),
              inputs := #[], outputs := #[(3, { shape := #[6], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[1, 2, 3], outputs := #[(4, mkTy 6 1 96)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/wstrip-96-s32" g 32 701
        pure ()

      -- Non-aligned tail: W=100, stripW=32 (curW=4 tail!) with relu6 LUT + binary add
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 100)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 100)] },
            { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 100)] },
            { name := "m", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 1 100)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/wstrip-100-s32-tail4-lut" g 32 703
        pure ()

    -- Automatic W-strip via StripMode.auto (allowW = true) under strictVerified = true!
    checks := checks.push fun () => do
      let tyW := mkTy 256 1 2048
      let gWStrip : SSAGraph CoreOp := {
        target := .h16
        inputs := #[(0, "x", tyW)]
        nodes := #[
          { name := "b0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, tyW)] },
          { name := "b1", op := .elemUnary .square, inputs := #[0], outputs := #[(2, tyW)] },
          { name := "b2", op := .lut .relu, inputs := #[0], outputs := #[(3, tyW)] },
          { name := "m0", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(4, tyW)] },
          { name := "m1", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, tyW)] },
          { name := "out", op := .elemBinary .add, inputs := #[5, 0], outputs := #[(6, tyW)] }
        ]
        outputs := #[6]
      }
      let (_, aneW, _) ← checkStrictMultiE2E "h16/wstrip-auto-strict" gWStrip 705 .auto true #[] .auto 2 false false
      if aneW.stripAxis != 3 || aneW.stripCount <= 1 then
        throw s!"h16/wstrip-auto-strict: expected W-strip (axis=3, count>1), got axis={aneW.stripAxis}, count={aneW.stripCount}"
      pure ()
    runChecks parallel checks
  ))

  -- 4e. Positive Buffer Donation tests (PE chain, NE conv->PE, 2-input in1->out0, cross-engine multi-reader HB(0,2), DRAM scratch + donate)
  tasks := tasks.push (fun () => checkOk "v2-strict positive donations: PE chain, NE conv->PE, 2-input in1->out0, cross-engine multi-reader HB(0,2), and DRAM scratch + donate match coreFp16Sem under runProgramConcurrentDonated" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- PE chain donate (0 -> 0)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-pe-chain" g 801 .off true #[(0, 0)] .auto 2 true true
        pure ()

      -- NE conv -> PE donate (0 -> 0)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 802)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "p", op := .elemUnary .neg,
              inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-neconv-pe" g 802 .off true #[(0, 0)] .auto 2 true true
        pure ()

      -- 2-input donate in1 -> out0
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8), (1, "y", mkTy 4 4 8)]
          nodes := #[
            { name := "s", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-2in-in1-out0" g 803 .off true #[(1, 0)] .auto 2 true true
        pure ()

      -- Cross-engine multi-reader donate: Task 0 (PE) reads in0, Task 1 (NE) reads in0 (lastReadTask=1),
      -- Task 2 (PE) adds t0+t1, Task 3 (NE) writes out0 (firstWriteTask=3). Tests all-pairs HB(0, 3) & HB(1, 3)!
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "t0_pe", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "t1_ne", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "t2_pe", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 4 8)] },
            { name := "t3_ne", op := .lut .relu, inputs := #[3], outputs := #[(4, mkTy 4 4 8)] }
          ]
          outputs := #[4]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/donate-cross-engine-multi-reader" g 804
          .off true #[(0, 0)] .auto 2 true true
        let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
        let (hbTbl, _) := buildHBReachTables fps
        if !(reachB hbTbl 0 3 && reachB hbTbl 1 3) then
          throw s!"{tgt.name}/donate-cross-engine-multi-reader: expected all-pairs HB(0,3) & HB(1,3), got hb(0,3)={reachB hbTbl 0 3}, hb(1,3)={reachB hbTbl 1 3}"
        pure ()

      -- DRAM scratch + donate (forced .dram placement)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b", op := .lut .relu, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "c", op := .elemUnary .square, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/donate-dram-scratch" g 805
          .off true #[(0, 0)] .dram 2 true true
        if cm.machine.scratchBytes == 0 then
          throw s!"{tgt.name}/donate-dram-scratch: expected non-zero DRAM scratchBytes"
        pure ()
    runChecks parallel checks
  ))

  -- 4f. Direct HWX-level tamper tests (validateMultiDagHwx, validateMultiStripDagHwx, validateWStripDagHwx, validateDonationsHwxRaw)
  tasks := tasks.push (fun () => checkOk "v2-strict direct HWX tamper: swapped/dropped multi-output, multi-H-strip, W-strip width & op, SOK weights, and donation validator rejections" (do
    -- 1. Multi-output HWX tamper (`validateMultiDagHwx`): swapped output & dropped output
    let gMulti2 : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 601)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
          inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
        { name := "a", op := .elemUnary .abs,
          inputs := #[0], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[2, 3]
    }
    let (aneMulti2, _, cmMulti2) ← checkStrictMultiE2E "tamper-setup-multi2" gMulti2 601 (checkRun := false)
    let aneSwapped : AneProgram := {
      aneMulti2 with
      graph := { aneMulti2.graph with outputs := #[aneMulti2.graph.outputs[1]!, aneMulti2.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-swapped-out" "multi-DAG validator"
      (validateMultiDagHwx aneSwapped cmMulti2.hwx cmMulti2.info true)
    let aneDropped : AneProgram := {
      aneMulti2 with
      graph := { aneMulti2.graph with outputs := #[aneMulti2.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-dropped-out" "multi-DAG validator: single-output surface span"
      (validateMultiDagHwx aneDropped cmMulti2.hwx cmMulti2.info true)

    -- 2. Multi-output H-strip HWX tamper (`validateMultiStripDagHwx`): wrong strip height & swapped outputs
    let gMultiH : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 8 8)]
      nodes := #[
        { name := "w0", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 605)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "c3", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .relu,
          inputs := #[0, 1], outputs := #[(2, mkTy 4 8 8)] },
        { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 606)),
          inputs := #[], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[2, 3], outputs := #[(4, mkTy 4 8 8)] },
        { name := "y1", op := .elemUnary .abs,
          inputs := #[2], outputs := #[(5, mkTy 4 8 8)] }
      ]
      outputs := #[4, 5]
    }
    let (aneMH, aneOutMH, cmMH) ← checkStrictMultiE2E "tamper-setup-multi-hstrip" gMultiH 605 (.fixed 4) false (checkRun := false)
    expectErrorContains "tamper-multi-hstrip-height" "multi-strip DAG validator: stripCount"
      (validateMultiStripDagHwx aneMH { aneOutMH with stripHeight := 2 } cmMH.hwx cmMH.info true)
    let aneMHSwapped : AneProgram := {
      aneMH with
      graph := { aneMH.graph with outputs := #[aneMH.graph.outputs[1]!, aneMH.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-hstrip-swapped" "multi-strip DAG validator"
      (validateMultiStripDagHwx aneMHSwapped aneOutMH cmMH.hwx cmMH.info true)

    -- 3. W-strip HWX tamper (`validateWStripDagHwx`): wrong strip width & tampered W-strip HWX op
    let gWA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 1 96)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
        { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 96)] }
      ]
      outputs := #[2]
    }
    let gWB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 1 96)]
      nodes := #[
        { name := "a", op := .elemUnary .square, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
        { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 96)] }
      ]
      outputs := #[2]
    }
    let (aneWA, aneOutWA, cmWA) ← checkStrictWStripFixed "tamper-setup-wstripA" gWA 32 701 (checkRun := false)
    let (_, _, cmWB) ← checkStrictWStripFixed "tamper-setup-wstripB" gWB 32 701 (checkRun := false)
    expectErrorContains "tamper-wstrip-wrong-width" "W-strip DAG validator"
      (validateWStripDagHwx aneWA { aneOutWA with stripHeight := 64 } cmWA.hwx cmWA.info true)
    expectErrorContains "tamper-wstrip-op-mismatch" "DAG validator"
      (validateWStripDagHwx aneWA aneOutWA cmWB.hwx cmWB.info true)

    -- 4. SOK channel-split HWX tamper (`validateMultiDagHwx`): tampered SOK kernel weights
    let gSokA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 8 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 501)),
          inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
          inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
      ]
      outputs := #[3]
    }
    let gSokB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 8 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 599)),
          inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
          inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
      ]
      outputs := #[3]
    }
    let (aneSokA, _, _) ← checkStrictMultiE2E "tamper-setup-sokA" gSokA 501 (checkRun := false)
    let (_, _, cmSokB) ← checkStrictMultiE2E "tamper-setup-sokB" gSokB 501 (checkRun := false)
    expectErrorContains "tamper-sok-weights" "decoded NE conv weights mismatch"
      (validateMultiDagHwx aneSokA cmSokB.hwx cmSokB.info true)

    -- 5. Direct `validateDonationsHwxRaw` tamper tests
    let g2In : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8), (1, "y", mkTy 4 4 8)]
      nodes := #[
        { name := "s", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
        { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let (ane2In, _, cm2In) ← checkStrictMultiE2E "tamper-setup-2in" g2In 803 (checkRun := false)
    expectErrorContains "tamper-don-dup-input" "duplicate donated input surface index"
      (validateDonationsHwxRaw { ane2In with donations := #[(0, 0), (0, 0)] } cm2In.hwx cm2In.info #[(0, 0), (0, 0)])
    expectErrorContains "tamper-don-dup-output" "duplicate donated output surface index"
      (validateDonationsHwxRaw { ane2In with donations := #[(0, 0), (1, 0)] } cm2In.hwx cm2In.info #[(0, 0), (1, 0)])
    expectErrorContains "tamper-don-oob" "donation (5 -> 0) out of bounds"
      (validateDonationsHwxRaw { ane2In with donations := #[(5, 0)] } cm2In.hwx cm2In.info #[(5, 0)])

    -- Single-task in-place donation directly rejected by `validateDonationsHwxRaw`
    let gSingle : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneSingle, _, cmSingle) ← checkStrictMultiE2E "tamper-setup-single" gSingle 804 (checkRun := false)
    expectErrorContains "tamper-don-single-inplace" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 0"
      (validateDonationsHwxRaw { aneSingle with donations := #[(0, 0)] } cmSingle.hwx cmSingle.info #[(0, 0)])

    -- Non-donated HWX missing donation sync wait rejected by `validateDonationsHwxRaw`
    let gChain : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
        { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
      ]
      outputs := #[2]
    }
    let (aneNoDon, _, cmNoDon) ← checkStrictMultiE2E "tamper-setup-chain-nodon" gChain 805 (checkRun := false)
    expectErrorContains "tamper-don-missing-sync-wait" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 1"
      (validateDonationsHwxRaw { aneNoDon with donations := #[(0, 0)] } cmNoDon.hwx cmNoDon.info #[(0, 0)])
  ))

  -- 4g. Discriminating positive donation test (donated HWX != non-donated HWX, validator accepts donated & rejects non-donated, concurrent donated matches exact output)
  tasks := tasks.push (fun () => checkOk "v2-strict discriminating donation: donated HWX differs from non-donated HWX, validateDonationsHwxRaw discriminates, and runProgramConcurrentDonated matches coreFp16Sem" (do
    for tgt in #[Target.h16, Target.h17] do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 4 8)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
          { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
        ]
        outputs := #[2]
      }
      let (_, _, cmNoDon) ← checkStrictMultiE2E s!"{tgt.name}/disc-nodon" g 811 .off true #[] .auto 2 false false
      let (aneDon, _, cmDon) ← checkStrictMultiE2E s!"{tgt.name}/disc-don" g 811 .off true #[(0, 0)] .auto 2 true true
      if cmDon.hwx == cmNoDon.hwx then
        throw s!"{tgt.name}/disc-don: donated HWX bytes unexpectedly identical to non-donated HWX (missing donation sync wait)"
      validateDonationsHwxRaw aneDon cmDon.hwx cmDon.info #[(0, 0)]
      expectErrorContains s!"{tgt.name}/disc-reject-nodon" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 1"
        (validateDonationsHwxRaw aneDon cmNoDon.hwx cmNoDon.info #[(0, 0)])
  ))

  -- 4h. Option A (`compileGraph` explicit opt-in for W-strip + manifest metadata) & MINOR 1 (`StripMode.auto` fallback to unstripped)
  tasks := tasks.push (fun () => checkOk "v2-strict Option A & auto fallback: allowWStrip opt-in on compileGraph, manifest metadata, and StripMode.auto fallback on W-strip broadcast & donated 64x128x128" (do
    -- Option A: compileGraph on 256x1x2048 diamond with strictVerified=true, stripMode=.auto
    let mkWSpec (allowW : Bool) : GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := 256, h := 1, w := 2048 } }]
      nodes := #[
        { id := "b0", inputs := #["x"], op := .pe1 .abs },
        { id := "b1", inputs := #["x"], op := .pe1 .square },
        { id := "b2", inputs := #["x"], op := .lut .relu },
        { id := "m0", inputs := #["b0", "b1"], op := .pe2 .add },
        { id := "m1", inputs := #["m0", "b2"], op := .pe2 .add },
        { id := "out", inputs := #["m1", "x"], op := .pe2 .add }
      ]
      stripMode := .auto
      strictVerified := true
      allowWStrip := allowW
    }
    let cgDefault ← compileGraph (mkWSpec false)
    if cgDefault.stripCount != 1 || cgDefault.stripAxis != 2 || cgDefault.requiresNonNaNInputs != false then
      throw s!"Option A default allowWStrip=false: expected stripCount=1, stripAxis=2, requiresNonNaNInputs=false; got count={cgDefault.stripCount}, axis={cgDefault.stripAxis}, nonNaN={cgDefault.requiresNonNaNInputs}"
    let cgOptIn ← compileGraph (mkWSpec true)
    if cgOptIn.stripCount <= 1 || cgOptIn.stripAxis != 3 || cgOptIn.requiresNonNaNInputs != true then
      throw s!"Option A opt-in allowWStrip=true: expected stripCount>1, stripAxis=3, requiresNonNaNInputs=true; got count={cgOptIn.stripCount}, axis={cgOptIn.stripAxis}, nonNaN={cgOptIn.requiresNonNaNInputs}"

    -- MINOR 1a: broadcast add at C=256, H=1, W=2048 (ValidateWStripDag rejects broadcast; auto falls back to unstripped!)
    let tyFull := mkTy 256 1 2048
    let tyBcast := mkTy 256 1 1
    let gBcastW : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", tyFull), (1, "b", tyBcast)]
      nodes := #[
        { name := "b0", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, tyFull)] },
        { name := "b1", op := .elemUnary .square, inputs := #[0], outputs := #[(3, tyFull)] },
        { name := "m0", op := .elemBinary .add, inputs := #[2, 3], outputs := #[(4, tyFull)] },
        { name := "out", op := .elemBinary .add, inputs := #[4, 1], outputs := #[(5, tyFull)] }
      ]
      outputs := #[5]
    }
    let (_, aneBcast, _) ← checkStrictMultiE2E "minor1-bcast-w-fallback" gBcastW 901 .auto true #[] .auto 2 false false
    if aneBcast.stripCount != 1 then
      throw s!"minor1-bcast-w-fallback: expected fallback to unstripped (stripCount=1), got stripCount={aneBcast.stripCount}, axis={aneBcast.stripAxis}"

    -- MINOR 1b: donated 64x128x128 graph under StripMode.auto + strictVerified=true (H-strip incompatible with donation; auto falls back to unstripped!)
    let tyBig := mkTy 64 128 128
    let gDonBig : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", tyBig)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, tyBig)] },
        { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, tyBig)] }
      ]
      outputs := #[2]
    }
    let (_, aneDonBig, cmDonBig) ← checkStrictMultiE2E "minor1-donated-64x128x128-fallback" gDonBig 902 .auto true #[(0, 0)] .auto 2 false false
    if aneDonBig.stripCount != 1 then
      throw s!"minor1-donated-64x128x128-fallback: expected fallback to unstripped (stripCount=1), got stripCount={aneDonBig.stripCount}, axis={aneDonBig.stripAxis}"
    if cmDonBig.machine.donations.size != 1 then
      throw s!"minor1-donated-64x128x128-fallback: expected 1 machine donation, got {cmDonBig.machine.donations.size}"
  ))

  -- 5. Positive real CNN end-to-end tests under strictVerified=true
  tasks := tasks.push (fun () => checkOk "v2-strict positive CNN: DnCNN-20 (20-layer 3x3 conv + residual skip) with StripMode.auto & bit-exact verification" (do
    -- 5a. Small DnCNN-20 verified bit-exact with both StripMode.auto (single strip) and StripMode.fixed 4 (multi-strip)
    let gSmall := mkDnCNN20 .h16 4 8 8
    let _ ← checkStrictE2E "h16/dncnn20-small-auto" gSmall 101 .auto true 2 true false
    let (_, aneFixed, _) ← checkStrictE2E "h16/dncnn20-small-fixed4" gSmall 102 (.fixed 4) true 2 true false
    if aneFixed.stripAxis != 2 || aneFixed.stripCount <= 1 then
      throw s!"h16/dncnn20-small-fixed4: expected H-strip (axis=2, count>1), got axis={aneFixed.stripAxis}, count={aneFixed.stripCount}"
    -- 5b. Larger DnCNN-20 (H16, C=16, H=144, W=256 -> 1.125 MiB/tensor, 2 live = 2.25 MiB > 2 MiB L2) triggering StripMode.auto H-strip cascade under strictVerified=true!
    let gAuto := mkDnCNN20 .h16 16 144 256
    let (_, aneAuto, _) ← checkStrictE2E "h16/dncnn20-auto-hstrip" gAuto 103 .auto true 2 false false
    if aneAuto.stripAxis != 2 || aneAuto.stripCount <= 1 then
      throw s!"h16/dncnn20-auto-hstrip: expected StripMode.auto to trigger H-strip, got axis={aneAuto.stripAxis}, count={aneAuto.stripCount}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict positive CNN: ResNet, MobileNet, and U-Net blocks bit-exact vs coreFp16Sem under strictVerified=true on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 5c. ResNet block: 7x7 s=2 stem -> 3x3 max_pool s=2 -> two 3x3 conv residual branch + skip add + relu
      checks := checks.push fun () => do
        let gResNet : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 3 16 16)]
          nodes := #[
            -- 7x7 s=2 stem: [1,3,16,16] -> [1,8,8,8]
            { name := "w_stem", op := .const (.fp16 (mkF16Bytes (8 * 3 * 49) 201)),
              inputs := #[], outputs := #[(1, { shape := #[8, 3, 7, 7], dtype := .fp16 })] },
            { name := "b_stem", op := .const (.fp16 (mkF16Bytes 8 202)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "stem", op := .conv 7 7 2 2 #[3, 3, 3, 3] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- 3x3 max_pool s=2 pad=1: [1,8,8,8] -> [1,8,4,4]
            { name := "mp", op := .pool .max 3 3 2 2 (.custom 1 1 1 1) true,
              inputs := #[3], outputs := #[(4, mkTy 8 4 4)] },
            -- Res block conv1 (3x3 + relu)
            { name := "w1", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 203)),
              inputs := #[], outputs := #[(5, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b1", op := .const (.fp16 (mkF16Bytes 8 204)),
              inputs := #[], outputs := #[(6, { shape := #[8], dtype := .fp16 })] },
            { name := "c1", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[4, 5, 6], outputs := #[(7, mkTy 8 4 4)] },
            -- Res block conv2 (3x3 linear)
            { name := "w2", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 205)),
              inputs := #[], outputs := #[(8, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b2", op := .const (.fp16 (mkF16Bytes 8 206)),
              inputs := #[], outputs := #[(9, { shape := #[8], dtype := .fp16 })] },
            { name := "c2", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none,
              inputs := #[7, 8, 9], outputs := #[(10, mkTy 8 4 4)] },
            -- Residual add + relu
            { name := "add", op := .elemBinary .add, inputs := #[10, 4], outputs := #[(11, mkTy 8 4 4)] },
            { name := "out", op := .lut .relu, inputs := #[11], outputs := #[(12, mkTy 8 4 4)] }
          ]
          outputs := #[12]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/resnet-block" gResNet 211 (checkUnmemo := false)
        pure ()

      -- 5d. MobileNet block: 3x3 depthwise + 1x1 pointwise + relu6 + 4x4 avg_pool
      checks := checks.push fun () => do
        let gMobile : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 8 8)]
          nodes := #[
            -- 3x3 depthwise conv (groups=8)
            { name := "w_dw", op := .const (.fp16 (mkF16Bytes (8 * 1 * 9) 301)),
              inputs := #[], outputs := #[(1, { shape := #[8, 1, 3, 3], dtype := .fp16 })] },
            { name := "b_dw", op := .const (.fp16 (mkF16Bytes 8 302)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "dw", op := .conv 3 3 1 1 #[1, 1, 1, 1] 8 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- 1x1 pointwise conv + relu6
            { name := "w_pw", op := .const (.fp16 (mkF16Bytes (12 * 8 * 1) 303)),
              inputs := #[], outputs := #[(4, { shape := #[12, 8, 1, 1], dtype := .fp16 })] },
            { name := "b_pw", op := .const (.fp16 (mkF16Bytes 12 304)),
              inputs := #[], outputs := #[(5, { shape := #[12], dtype := .fp16 })] },
            { name := "pw", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
              inputs := #[3, 4, 5], outputs := #[(6, mkTy 12 8 8)] },
            { name := "r6", op := .lut (.lut .relu6), inputs := #[6], outputs := #[(7, mkTy 12 8 8)] },
            -- 4x4 avg_pool s=2: [1,12,8,8] -> [1,12,3,3]
            { name := "ap", op := .pool .avg 4 4 2 2 (.custom 0 0 0 0) false,
              inputs := #[7], outputs := #[(8, mkTy 12 3 3)] }
          ]
          outputs := #[8]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mobilenet-block" gMobile 311 (checkUnmemo := false)
        pure ()

      -- 5e. U-Net block: 3x3 conv -> 2x2 max_pool s=2 -> cSlice + cConcat skip merge -> 1x1 conv
      checks := checks.push fun () => do
        let gUNet : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 8 8)]
          nodes := #[
            -- Encoder 3x3 conv + relu: [1,8,8,8] -> [1,8,8,8]
            { name := "w_enc", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 401)),
              inputs := #[], outputs := #[(1, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b_enc", op := .const (.fp16 (mkF16Bytes 8 402)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "enc", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- Downsample 2x2 max_pool s=2: [1,8,8,8] -> [1,8,4,4]
            { name := "down", op := .pool .max 2 2 2 2 (.custom 0 0 0 0) true,
              inputs := #[3], outputs := #[(4, mkTy 8 4 4)] },
            -- Split channels via cSlice: [1,8,4,4] -> [1,4,4,4] + [1,4,4,4]
            { name := "sl_a", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 4] #[1, 1, 1, 1],
              inputs := #[4], outputs := #[(5, mkTy 4 4 4)] },
            { name := "sl_b", op := .slice #[0, 4, 0, 0] #[1, 8, 4, 4] #[1, 1, 1, 1],
              inputs := #[4], outputs := #[(6, mkTy 4 4 4)] },
            -- Bottleneck 3x3 conv on branch b
            { name := "w_bot", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 403)),
              inputs := #[], outputs := #[(7, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
            { name := "b_bot", op := .const (.fp16 (mkF16Bytes 4 404)),
              inputs := #[], outputs := #[(8, { shape := #[4], dtype := .fp16 })] },
            { name := "bot", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[6, 7, 8], outputs := #[(9, mkTy 4 4 4)] },
            -- Skip merge via cConcat: [1,4,4,4] ++ [1,4,4,4] -> [1,8,4,4]
            { name := "merge", op := .concat 1, inputs := #[5, 9], outputs := #[(10, mkTy 8 4 4)] },
            -- Output 1x1 conv
            { name := "w_out", op := .const (.fp16 (mkF16Bytes (4 * 8 * 1) 405)),
              inputs := #[], outputs := #[(11, { shape := #[4, 8, 1, 1], dtype := .fp16 })] },
            { name := "b_out", op := .const (.fp16 (mkF16Bytes 4 406)),
              inputs := #[], outputs := #[(12, { shape := #[4], dtype := .fp16 })] },
            { name := "out_conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[10, 11, 12], outputs := #[(13, mkTy 4 4 4)] }
          ]
          outputs := #[13]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/unet-block" gUNet 411 (checkUnmemo := false)
        pure ()
    runChecks parallel checks
  ))

  -- 6. General NE LUT tests under strictVerified=true: all 25 standalone ops, fused neConv + LUT,
  --    DAG/H-strip/W-strip/multi-output with smooth LUTs, and 10 direct HWX tamper rejections
  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT standalone: all 25 NeActSpec ops (incl. shifted hard_sigmoid & rsqrt(1e-3)) bit-exact on H16 & H17" (do
    let all25Ops : Array (String × NeActSpec) := #[
      ("copy",               .copy),
      ("relu",               .relu),
      ("relu6",              .lut .relu6),
      ("clip",               .lut (.clip (-2.5) 3.5)),
      ("leaky_relu",         .lut (.leakyRelu 0.01)),
      ("abs",                .lut .abs),
      ("sign",               .lut .sign),
      ("threshold",          .lut (.threshold (-1.5))),
      ("thresholded_relu",   .lut (.thresholdedRelu 1.0)),
      ("hard_sigmoid_0.5",   .lut (.hardSigmoid 0.2 0.5)),
      ("hard_sigmoid_0.0",   .lut (.hardSigmoid 0.2 0.0)),
      ("clamp_max",          .lut (.clampMax (-1.0))),
      ("clamp_min",          .lut (.clampMin 1.5)),
      ("elu",                .lut (.elu 1.0)),
      ("tanh",               .lut .tanh),
      ("scaled_tanh",        .lut (.scaledTanh 1.7159 0.6667)),
      ("erf",                .lut .erf),
      ("sigmoid",            .lut .sigmoid),
      ("gelu",               .lut .gelu),
      ("silu",               .lut .silu),
      ("exp2",               .lut .exp2),
      ("exp",                .lut .exp),
      ("sqrt",               .lut .sqrt),
      ("rsqrt_0",            .lut (.rsqrt 0.0)),
      ("rsqrt_1e-3",         .lut (.rsqrt 1e-3)),
      ("inverse",            .lut .inverse),
      ("log2",               .lut .log2)
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (tag, spec) in all25Ops do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy 4 4 8)]
            nodes := #[{ name := "act", op := .lut spec, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/standalone-lut/{tag}" g 17
          pure ()
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT fused neConv: 1x1 dense (bias & no-bias), Cout=1 scalarBias, 3x3 dense/dw, and SOK Cout=640 bit-exact on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let fusedActs : Array (String × LutSpec) := #[
      ("silu",        .silu),
      ("gelu",        .gelu),
      ("tanh",        .tanh),
      ("sigmoid",     .sigmoid),
      ("exp",         .exp),
      ("scaled_tanh", .scaledTanh 1.7159 0.6667),
      ("rsqrt_1e-3",  .rsqrt 1e-3)
    ]
    for tgt in #[Target.h16, Target.h17] do
      -- 6a. 1x1 dense with and without bias across smooth, pre-scaled, and shifted LUTs
      for (tag, lspec) in fusedActs do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 1) 701)),
                inputs := #[], outputs := #[(1, { shape := #[6, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 6 702)),
                  inputs := #[], outputs := #[(2, { shape := #[6], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 6 4 8)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 6 4 8)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 4 8)]
              nodes := nodes
              outputs := #[3]
            }
            let _ ← checkStrictE2E s!"{tgt.name}/fused-1x1/{tag}/bias={hasBias}" g 703
            pure ()

      -- 6b. Cout=1 scalarBias with sqrt & rsqrt(1e-3) (with and without bias)
      for (tag, lspec) in #[("sqrt", LutSpec.sqrt), ("rsqrt_1e-3", LutSpec.rsqrt 1e-3)] do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (1 * 4 * 1) 711)),
                inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 1 712)),
                  inputs := #[], outputs := #[(2, { shape := #[1], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 1 4 8)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 1 4 8)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 4 8)]
              nodes := nodes
              outputs := #[3]
            }
            let _ ← checkStrictE2E s!"{tgt.name}/fused-cout1/{tag}/bias={hasBias}" g 713
            pure ()

      -- 6c. 3x3 dense with tanh & 3x3 depthwise with silu
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 6 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 9) 721)),
              inputs := #[], outputs := #[(1, { shape := #[6, 4, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 6 722)),
              inputs := #[], outputs := #[(2, { shape := #[6], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true (.lut .tanh),
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 6 6 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/fused-3x3-dense-tanh" g 723
        pure ()

      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 6 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 1 * 9) 724)),
              inputs := #[], outputs := #[(1, { shape := #[8, 1, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 8 725)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 8 true (.lut .silu),
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 6 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/fused-3x3-dw-silu" g 726
        pure ()

      -- 6d. SOK wide Cout=640 with silu and rsqrt(1e-3), both with and without bias
      for (tag, lspec) in #[("silu", LutSpec.silu), ("rsqrt_1e-3", LutSpec.rsqrt 1e-3)] do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 4 * 1) 731)),
                inputs := #[], outputs := #[(1, { shape := #[640, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 640 732)),
                  inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 2 4)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 640 2 4)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 2 4)]
              nodes := nodes
              outputs := #[3]
            }
            let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-640/{tag}/bias={hasBias}" g 733
            if cm.verifySummary.total < 2 then
              throw s!"{tgt.name}/sok-640/{tag}/bias={hasBias}: expected SOK split (>= 2 tasks), got {cm.verifySummary.total}"
            pure ()
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT DAG + H-strip + W-strip + multi-output + 10 direct HWX tamper tests" (do
    -- 6e. Multi-output DAG + H-strip with smooth & shifted LUTs (silu, gelu, sigmoid, rsqrt(1e-3))
    let gSmoothDag : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 8 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 741)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 742)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true (.lut .silu),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 8 8)] },
        { name := "g", op := .lut (.lut .gelu), inputs := #[3], outputs := #[(4, mkTy 4 8 8)] },
        { name := "s", op := .lut (.lut .sigmoid), inputs := #[3], outputs := #[(5, mkTy 4 8 8)] },
        { name := "r", op := .lut (.lut (.rsqrt 1e-3)), inputs := #[4], outputs := #[(6, mkTy 4 8 8)] }
      ]
      outputs := #[5, 6]
    }
    let _ ← checkStrictMultiE2E "smooth-dag-unstripped" gSmoothDag 743 .off false
    let (aneSmoothH, aneOutSmoothH, cmSmoothH) ← checkStrictMultiE2E "smooth-dag-hstrip" gSmoothDag 744 (.fixed 4) false
    if aneOutSmoothH.stripAxis != 2 || aneOutSmoothH.stripCount <= 1 then
      throw s!"smooth-dag-hstrip: expected H-strip (axis=2, count>1), got axis={aneOutSmoothH.stripAxis}, count={aneOutSmoothH.stripCount}"

    -- 6f. W-strip with smooth & shifted LUTs
    let gSmoothW : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 1 64)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 745)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1], outputs := #[(2, mkTy 4 1 64)] },
        { name := "g", op := .lut (.lut .silu), inputs := #[2], outputs := #[(3, mkTy 4 1 64)] }
      ]
      outputs := #[3]
    }
    let _ ← checkStrictWStripFixed "smooth-wstrip" gSmoothW 32 746

    -- 6g. 7 Direct HWX tamper tests (ValidateNeAct + ValidateDag)
    let gSilu : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut .silu), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneSilu, _, cmSilu) ← checkStrictMultiE2E "tamper-setup-silu" gSilu 750 (checkRun := false)
    let gExp : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut .exp), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneExp, _, cmExp) ← checkStrictMultiE2E "tamper-setup-exp" gExp 751 (checkRun := false)
    let gRsqrtSh : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut (.rsqrt 1e-3)), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneRsqrtSh, _, cmRsqrtSh) ← checkStrictMultiE2E "tamper-setup-rsqrt-sh" gRsqrtSh 752 (checkRun := false)

    -- Tamper 1: standalone LUT sample word (word 17 in __KERN_0)
    let some kSecSilu := cmSilu.info.kernelSection | throw "tamper-1: missing __KERN_0"
    let badLutSampleHwx ← putU16LE cmSilu.hwx (kSecSilu.offset.toNat + 2 * 17) 0x4200
    let badLutSampleInfo ← validateHwx badLutSampleHwx
    expectErrorContains "tamper-1-neact-lut-sample" "decoded LUT"
      (validateSingleNeActHwx aneSilu badLutSampleHwx badLutSampleInfo)
    expectErrorContains "tamper-1-dag-lut-sample" "decoded LUT"
      (validateMultiDagHwx aneSilu badLutSampleHwx badLutSampleInfo true)

    -- Tamper 2: standalone regNeScale (on exp which uses non-1.0 pre-LUT scale)
    let expScOff ← findRegFileOffset cmExp.hwx cmExp.info regNeScale
    let badExpScHwx ← putU32LE cmExp.hwx expScOff 0x3c00
    let badExpScInfo ← validateHwx badExpScHwx
    expectErrorContains "tamper-2-neact-nescale" "expected neScale"
      (validateSingleNeActHwx aneExp badExpScHwx badExpScInfo)
    expectErrorContains "tamper-2-dag-nescale" "expected neScale"
      (validateMultiDagHwx aneExp badExpScHwx badExpScInfo true)

    -- Tamper 3: standalone regScalarBias (input shift on rsqrt(1e-3))
    let sbOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regScalarBias
    let badSbHwx ← putU32LE cmRsqrtSh.hwx sbOff 0x3c00
    let badSbInfo ← validateHwx badSbHwx
    expectErrorContains "tamper-3-neact-scalarbias" "expected scalarBias"
      (validateSingleNeActHwx aneRsqrtSh badSbHwx badSbInfo)
    expectErrorContains "tamper-3-dag-scalarbias" "expected scalarBias"
      (validateMultiDagHwx aneRsqrtSh badSbHwx badSbInfo true)

    -- Tamper 4: standalone noShift (flip noShift=0 -> 1 on shifted rsqrt(1e-3))
    let rsqrtOpOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regNeOp
    let wNoShift1 ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 1)]
    let badNoShHwx ← putU32LE cmRsqrtSh.hwx rsqrtOpOff wNoShift1
    let badNoShInfo ← validateHwx badNoShHwx
    expectErrorContains "tamper-4-neact-noshift" "noShift"
      (validateSingleNeActHwx aneRsqrtSh badNoShHwx badNoShInfo)
    expectErrorContains "tamper-4-dag-noshift" "noShift"
      (validateMultiDagHwx aneRsqrtSh badNoShHwx badNoShInfo true)

    -- Setup fused convs for tampers 5, 6, 7
    let gConvExp : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (1 * 4 * 1) 761)),
          inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 1 762)),
          inputs := #[], outputs := #[(2, { shape := #[1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .exp),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 1 4 8)] }
      ]
      outputs := #[3]
    }
    let (aneConvExp, _, cmConvExp) ← checkStrictMultiE2E "tamper-setup-conv-exp" gConvExp 763 (checkRun := false)

    -- Tamper 5: fused conv LUT sample word patched directly via conv kernel descriptor (`regKernelBaseLo/Hi` + active chunk slots)
    let badConvLutHwx ← patchConvTaskLutWord cmConvExp.hwx cmConvExp.info 0 17 0x4200
    let badConvLutInfo ← validateHwx badConvLutHwx
    expectErrorContains "tamper-5-conv-lut-word" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneConvExp badConvLutHwx badConvLutInfo true)

    -- Tamper 6: fused conv regNeScale
    let convScOff ← findRegFileOffset cmConvExp.hwx cmConvExp.info regNeScale
    let badConvScHwx ← putU32LE cmConvExp.hwx convScOff 0x3c00
    let badConvScInfo ← validateHwx badConvScHwx
    expectErrorContains "tamper-6-conv-nescale" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneConvExp badConvScHwx badConvScInfo true)

    -- Tamper 7: tampered shifted conv bias (compile conv+rsqrt(1e-3) with bias A vs bias B, validate A against B's HWX)
    let gConvShA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 771)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 772)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let gConvShB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 771)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 779)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let (aneShA, _, _) ← checkStrictMultiE2E "tamper-setup-conv-sh-a" gConvShA 773 (checkRun := false)
    let (_, _, cmShB) ← checkStrictMultiE2E "tamper-setup-conv-sh-b" gConvShB 773 (checkRun := false)
    expectErrorContains "tamper-7-conv-shifted-bias" "decoded NE conv bias mismatch"
      (validateMultiDagHwx aneShA cmShB.hwx cmShB.info true)

    -- Tamper 8: tampered neActShiftEn register (1 -> 0) on shifted standalone LUT (`rsqrt(1e-3)`)
    let seOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regNeActShiftEn
    let badSeHwx ← putU32LE cmRsqrtSh.hwx seOff 0
    let badSeInfo ← validateHwx badSeHwx
    expectErrorContains "tamper-8-neact-shiften" "neActShiftEn"
      (validateSingleNeActHwx aneRsqrtSh badSeHwx badSeInfo)
    expectErrorContains "tamper-8-dag-shiften" "neActShiftEn"
      (validateMultiDagHwx aneRsqrtSh badSeHwx badSeInfo true)

    -- Tamper 9: tampered general LUT byte inside an H-stripped program (`gSmoothDag`, stripHeight=4)
    let textH ← readSlice cmSmoothH.hwx cmSmoothH.info.textSection.offset.toNat cmSmoothH.info.textSection.size.toNat
    let tasksH ← decodeTaskStream cmSmoothH.info.target textH
    let some kSecH := cmSmoothH.info.kernelSection | throw "tamper-9: missing __KERN_0"
    let mut hLutOff? : Option Nat := none
    for t in tasksH do
      if hLutOff?.isNone then
        if let (some wLo, some wHi) :=
            (t.writes.find? (·.byteAddr == regLutBaseLo), t.writes.find? (·.byteAddr == regLutBaseHi)) then
          hLutOff? := some ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)
    let some hLutOff := hLutOff? | throw "tamper-9: no standalone general LUT task found in H-stripped HWX"
    let curHLutW ← readU16LE cmSmoothH.hwx (kSecH.offset.toNat + hLutOff + 2 * 17)
    let newHLutW : UInt16 := if curHLutW == 0x4200 then 0x4400 else 0x4200
    let badHStripLutHwx ← putU16LE cmSmoothH.hwx (kSecH.offset.toNat + hLutOff + 2 * 17) newHLutW
    let badHStripLutInfo ← validateHwx badHStripLutHwx
    expectErrorContains "tamper-9-hstrip-general-lut" "decoded LUT"
      (validateMultiStripDagHwx aneSmoothH aneOutSmoothH badHStripLutHwx badHStripLutInfo true)

    -- Tamper 10: tampered general LUT byte inside SOK slice 1 (second slice, slice > 0, leaving slice 0 intact)
    let gSokSilu : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 4 * 1) 781)),
          inputs := #[], outputs := #[(1, { shape := #[640, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 640 782)),
          inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .silu),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 2 4)] }
      ]
      outputs := #[3]
    }
    let (aneSokSilu, _, cmSokSilu) ← checkStrictMultiE2E "tamper-setup-sok-silu" gSokSilu 783 (checkRun := false)
    if cmSokSilu.verifySummary.total < 2 then
      throw s!"tamper-10: expected SOK >= 2 slices, got {cmSokSilu.verifySummary.total}"
    let badSokSlice1Hwx ← patchConvTaskLutWord cmSokSilu.hwx cmSokSilu.info 1 17 0x4200
    let badSokSlice1Info ← validateHwx badSokSlice1Hwx
    expectErrorContains "tamper-10-sok-slice1-lut" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneSokSilu badSokSlice1Hwx badSokSlice1Info true)
  ))

  -- 7. Regression: `lowerOnnx` / `compileOnnx` with `strictVerified := true` disables unverified fusion
  tasks := tasks.push (fun () => checkOk "v2-strict M1 regression: lowerOnnx/compileOnnx strictVerified=true leaves x*sigmoid(x) and conv+bias -> rsqrt(1e-3)/shifted-LUT unfused"
    checkM1FusionRegression)

  -- 8. Real-silicon edge-case regression: standalone vs fused conv `scaled_tanh(1.0, 1e-6)` on `0x7c00..0x7fff`,
  --    `rsqrt(1e-5)` subnormal shift `0x00a8`, `sym == 0x80` sign override, and negative `lo` rejection
  tasks := tasks.push (fun () => checkOk "v2-strict real-silicon fixes: scaled_tanh(1,1e-6) raw exp=31 vs fused Inf, rsqrt(1e-5) subnormal shift 0x00a8, sym=0x80 sign override, and decodeLutBytes negative lo guard"
    checkRealSiliconFixes)

  -- 9. `buildLutTable` table sanity & error-bound checks across all 15 `.generalLut` ops vs Float reference math
  tasks := tasks.push (fun () => checkOk "v2-strict M2 regression: buildLutTable sanity & error bounds across all 15 .generalLut ops vs Float reference math"
    checkGeneralLutTableSanity)

  -- 10. Verified Reductions (Part B2): exactness of invF32Exact & invF16, all 10 ReduceOps, all 7 axes,
  --     neChannelReduce, composite C-axis reductions (W>1), GlobalAveragePool/GlobalMaxPool (7x7),
  --     HighOp softmax/layerNorm/rmsNorm (W=1 & W>1), multi-task L2/DRAM DAGs, fail-closed rejections, & HWX tamper tests
  tasks := tasks.push (fun () => checkOk "v2-strict reductions: invF32Exact (1..2048 & up to 2^48) and invF16 (1..16384) exactness vs Float"
    checkReductionInvExactness)
  tasks := tasks.push (fun () => checkOk "v2-strict reductions positive: all 10 ReduceOps, all 7 axes (all 5 peReduceAxes cases), neChannelReduce, composite C-axis (W>1), and GlobalAvg/MaxPool (7x7) bit-exact on H16 & H17"
    (checkVerifiedReductionsPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict reductions HighOp & DAGs: softmax, layerNorm, rmsNorm (W=1 & W>1), and multi-task L2/DRAM reduction DAGs bit-exact on H16 & H17"
    (checkVerifiedReductionsHighOpsAndDags parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict reductions negative & tamper: fail-closed rejections and direct HWX tamper tests (regPeOp, regPeRedScale, regPeEps, regCmpFlags, regNeOp, regNeScale, regSrc1DmaDStride/NStride)"
    checkVerifiedReductionsNegativeAndTamper)

  -- 11. Verified Matmul + Reshape + Transpose (Pass 2b):
  --     reshape (id & non-id), all 5 transpose perms incl. planTransposeScratch (C>W),
  --     4D & head-stacked matmul (H=1/2/4, M=1..35 multi-slice, all trA/trB, scaleBits, NaN-exact raw inputs, keepLive, L2/DRAM),
  --     full SDPA & Transformer Block DAGs, negative rejections & HWX tamper tests
  tasks := tasks.push (fun () => checkOk "v2-strict view positive: reshape (id & non-id) and transpose (id, all 5 perms, C>W planTransposeScratch) bit-exact on H16 & H17"
    (checkVerifiedViewPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict matmul positive: 4D & head-stacked (H=1/2/4, M=1..35 multi-slice, all trA/trB, scaleBits, NaN-exact raw inputs, keepLive, L2/DRAM) bit-exact on H16 & H17"
    (checkVerifiedMatmulPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict attention & transformer: full SDPA and Transformer Block DAGs bit-exact vs coreFp16Sem on H16 & H17"
    (checkVerifiedAttentionAndTransformer parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict regression: SDPA BAR 3 scratch reuse sets fresh src1DepDist (i - 1 - dist >= latestScratchWriter)"
    checkSdpaScratchReuseSrc1DepDist)
  tasks := tasks.push (fun () => checkOk "v2-strict matmul/view negative & tamper: raw non-id view & bad scaleBits rejections, plus neMatmul & neView HWX tamper tests"
    checkVerifiedMatmulViewNegativeAndTamper)

  runTasks parallel tasks

end V2StrictVerifiedTests
