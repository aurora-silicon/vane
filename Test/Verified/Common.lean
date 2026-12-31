module

public import Vane.Spec.CoreFp16Sem
import Test.Harness
import Vane.Backend.ChannelSplit
import Vane.Backend.LayoutSelect
import Vane.Backend.MemoryPlan
import Vane.IR.Passes.ViewSimplify
import Vane.Spec.MachineMicroOp
import Vane.Backend.Cascade
public import Vane.Backend.SyncAndEmit.Types
import Vane.Backend.SyncAndEmit

public section

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp


/-!
# Shared Test Helpers for `Test.Verified`
-/

namespace VerifiedTests

def palette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff
]

def mkF16Bytes (count seed : Nat) : ByteArray :=
  let pal : Array UInt16 := #[
    0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
    0x3000, 0xb000, 0x0000, 0x2c00, 0xac00, 0x3600
  ]
  u16ArrayToBytes (Array.ofFn (n := count) fun i => pal.getD ((i.val * 7 + seed * 5 + 3) % pal.size) 0x3400)

def mkTensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % palette.size
    palette.getD idx 0x3c00

def mkTensorNeNorm (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col => neNorm (mkTensor d seed ch r col)

def mkCoreEnv (g : SSAGraph CoreOp) (seed : Nat) (normInputs : Bool := false) :
    Except String (Env UInt16) := do
  let mut env : Env UInt16 := Env.empty
  for h : i in [:g.inputs.size] do
    let (vid, _, ty) := g.inputs[i]
    match hsh : logicalToDims? ty.shape.toList with
    | none =>
      throw s!"mkCoreEnv: input %{vid} does not have valid positive 2D/3D/4D shape {ty.shape.toList}"
    | some d =>
      let t := if normInputs then mkTensorNeNorm d (seed + i * 17) else mkTensor d (seed + i * 17)
      env := Env.set env vid (tensorToTensorValLogical ty.shape.toList d hsh t)
  pure env

/-- Materialize a `TensorVal CoreQuantScalar` closure into a flat array so deep graphs evaluate in
    O(depth) rather than re-evaluating exponential nested closures while remaining 100%
    extensionally identical to `coreFp16QuantSem`. -/
def materializeQuantTensorVal (tv : TensorVal CoreQuantScalar) : TensorVal CoreQuantScalar :=
  let arr := Array.ofFn tv.data
  { tv with data := fun i => arr[i.val]'(by simp [arr]) }

/-- Memoizing evaluator for `evalCoreFp16Outputs`: runs `coreFp16QuantSem.evalOp` node-by-node,
    materializing each output `TensorVal CoreQuantScalar` into a flat array, and unlifts the final
    pure-fp16 graph outputs. -/
def evalGraphOutputsMemo (g : SSAGraph CoreOp) (env : Env UInt16) :
    Option (List (TensorVal UInt16)) := do
  let qEnv0 := liftFp16Env env
  if !inputShapesMatch qEnv0 g.inputs.toList then
    none
  let mut curEnv := qEnv0
  for (vid, _, _) in g.inputs do
    match curEnv vid with
    | some tv => curEnv := Env.set curEnv vid (materializeQuantTensorVal tv)
    | none => none
  for nd in g.nodes do
    let inVals ← lookupAll curEnv nd.inputs.toList
    let outTys := nd.outputs.toList.map Prod.snd
    let outVals ← coreFp16QuantSem.evalOp nd.op inVals outTys
    if !shapesMatch nd.outputs.toList outVals then
      none
    let memoVals := outVals.map materializeQuantTensorVal
    curEnv := bindOutputs curEnv nd.outputs.toList memoVals
  let outsQ ← lookupAll curEnv g.outputs.toList
  unliftFp16Tensors? outsQ

/-- Compile `g0` through the full verified pipeline (`validateGraph → dce → viewSimplify →
    lowerCoreToAne → compileAneProgram`)
    and optionally cross-check `Machine.runProgram` + `Machine.runBytes` bit-for-bit against
    `evalGraphOutputsMemo` (and, on shallow tests where `checkUnmemo = true`, verify
    `evalGraphOutputsMemo == evalGraphOutputs coreFp16Sem`). -/
def checkStrictE2E (label : String) (g0 : SSAGraph CoreOp) (seed : Nat)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (fuel : Nat := 2) (checkRun : Bool := true) (checkUnmemo : Bool := true) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 {}
  let (aneOut, cm) ← compileAneProgram aneProg stripMode allowW
  if checkRun then
    if hCore : MultiCoreDagGraph g2 then
      let desc := multiCoreDagDesc g2 hCore
      if hOuts1 : desc.outputs.size = 1 then
        let env ← mkCoreEnv g0 seed desc.needsInputNeNorm
        let some [yCore] := evalGraphOutputsMemo g0 env
          | throw s!"{label}: evalGraphOutputsMemo g0 failed"
        if checkUnmemo then
          let some [yUnmemo] := evalCoreFp16Outputs g0 env
            | throw s!"{label}: evalCoreFp16Outputs g0 failed"
          if hShEq : yUnmemo.shape = yCore.shape then
            for hIdx : i in [:shapeProd yCore.shape] do
              let vMemo := yCore.data ⟨i, hIdx.upper⟩
              let vOrig := yUnmemo.data ⟨i, hShEq ▸ hIdx.upper⟩
              if vMemo != vOrig then
                throw s!"{label}: evalGraphOutputsMemo mismatch vs evalGraphOutputs at flat idx {i}: memo={vMemo}, orig={vOrig}"
          else
            throw s!"{label}: evalGraphOutputsMemo shape {yCore.shape} != evalGraphOutputs shape {yUnmemo.shape}"
        let some inSurfs := multiCoreHwxInputSurfaces g2 hCore env
          | throw s!"{label}: multiCoreHwxInputSurfaces g2 failed"
        let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
        if outSurfs.size != 1 then
          throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
        let yHwx := outSurfs[0]!
        let d := (desc.outputs[0]'(by omega)).dims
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
        throw s!"{label}: expected 1 output, got {desc.outputs.size}"
    else
      throw s!"{label}: post-pass graph g2 failed MultiCoreDagGraph"
  pure (aneProg, aneOut, cm)

def expectStrictRejected (label : String) (g0 : SSAGraph CoreOp)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (donations : Array (Nat × Nat) := #[]) : Except String Unit := do
  let res : Except String Unit := do
    let aneProg ← lowerCoreToAne g0 { donations := donations }
    let _ ← compileAneProgram aneProg stripMode allowW
    pure ()
  match res with
  | .ok () => throw s!"{label}: expected verified compilation rejection, but compilation succeeded"
  | .error _ => pure ()

def expectErrorContains {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  expectErrContains label needle res

/-- Verify `Machine.runProgram` (and `runProgramConcurrent` / `runProgramConcurrentDonated` when
    `checkConc = true`) against `evalGraphOutputsMemo` across ALL packed outputs (`outputs.size ≥ 1`). -/
def verifyMultiRunExact (label : String) (g0 g2 : SSAGraph CoreOp)
    (cm : CompiledMachineProgram) (donations : Array (Nat × Nat)) (seed : Nat)
    (checkConc : Bool := false) : Except String Unit := do
  if hCore : MultiCoreDagGraph g2 then
    let env ← mkCoreEnv g0 seed (multiCoreDagDesc g2 hCore).needsInputNeNorm
    let some ysCore := evalGraphOutputsMemo g0 env
      | throw s!"{label}: evalGraphOutputsMemo g0 failed"
    let outs := multiCoreDagOuts g2 hCore
    if hLen : ysCore.length = outs.size then
      let some inSurfs := multiCoreHwxInputSurfaces g2 hCore env
        | throw s!"{label}: multiCoreHwxInputSurfaces g2 failed"
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let yHwx := outSurfs[0]!
      for hOi : oi in [:outs.size] do
        let outSpec := outs[oi]
        let yCore := ysCore[oi]'(hLen.symm ▸ hOi.upper)
        let d := outSpec.dims
        let byteOff := packedOutOffset outs oi
        if hsh : logicalToDims? yCore.shape = some d then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let chF : Fin d.c := ⟨ch, hc.1⟩
                  let rF : Fin d.h := ⟨r, hc.2.1⟩
                  let colF : Fin d.w := ⟨col, hc.2.2⟩
                  let got := elemAt d byteOff yHwx chF rF colF
                  let want := yCore.data ⟨flatIdx4D d ch r col, flatIdx4D_lt_of_logicalToDims hsh chF rF colF⟩
                  if got != some want then
                    throw s!"{label}: output[{oi}] mismatch at ({ch},{r},{col}) (off={byteOff}): got={repr got}, want={repr (some want)}"
        else
          throw s!"{label}: output[{oi}] shape {yCore.shape} does not match logicalToDims? = some {repr d}"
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
    throw s!"{label}: post-pass graph g2 failed MultiCoreDagGraph"

/-- Compile multi-output / SOK / donated / stripped `g0` through the verified pipeline and verify
    bit-exact equivalence against `coreFp16Sem`. -/
def checkStrictMultiE2E (label : String) (g0 : SSAGraph CoreOp) (seed : Nat)
    (stripMode : StripMode := .off) (allowW : Bool := true)
    (donations : Array (Nat × Nat) := #[]) (placement : EdgePlacementMode := .auto)
    (fuel : Nat := 2) (checkRun : Bool := true) (checkConc : Bool := false) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 {
    donations := donations
    placement := placement
  }
  let (aneOut, cm) ← compileAneProgram aneProg stripMode allowW
  if checkRun then
    verifyMultiRunExact label g0 g2 cm donations seed checkConc
  pure (aneProg, aneOut, cm)

/-- Compile an `H = 1` graph with explicit W-strip width `stripW` through `unrollWStripCascade` +
    `planMemory` + `syncAndEmit` + `finalizeAneCompile ... true` and verify bit-exact equivalence. -/
def checkStrictWStripFixed (label : String) (g0 : SSAGraph CoreOp) (stripW seed : Nat)
    (checkRun : Bool := true) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) 2
  let aneProg ← lowerCoreToAne g2 {}
  let aneSplit ← Vane.Backend.ChannelSplit.channelSplitPass aneProg
  let aneW ← Vane.Backend.Cascade.unrollWStripCascade aneSplit stripW
  let mp ← Vane.Backend.MemoryPlan.planMemory aneW
  let cm ← syncAndEmit mp
  let (aneOut, cm) ← finalizeAneCompile aneProg aneW cm
  if aneOut.stripAxis != 3 || aneOut.stripCount <= 1 then
    throw s!"{label}: expected W-strip (axis=3, count>1), got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
  if checkRun then
    verifyMultiRunExact label g0 g2 cm #[] seed false
  pure (aneProg, aneOut, cm)


/-- Directly patch 16-bit word `wordIdx` of the fused LUT embedded at the start of every active
    kernel chunk of conv task `taskIdx` in `__KERN_0` (failing closed if `kernelBaseLo/Hi` or
    active chunk slots are absent). -/
def patchConvTaskLutWord (hwx : ByteArray) (info : HwxInfo) (taskIdx wordIdx : Nat)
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


/-- Find the file byte offset of the payload word for `regAddr` in task `taskIdx`. -/
def findRegFileOffsetAt (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat :=
  findTaskRegOffset hwx info taskIdx regAddr

def mkIntQuantSpec (fmt : Vane.Quant.QuantFormat) (cout cin kh kw : Nat)
    (storedScales : Array UInt16) (scalePexp : Nat := 0)
    (zeroPoints : Option (Array UInt8) := none) (seed : Nat := 1) : Vane.Quant.QuantWeightSpec :=
  let n := cout * cin * kh * kw
  let codes := Id.run do
    let mut out := ByteArray.emptyWithCapacity n
    for i in [:n] do
      let b : UInt8 := match fmt with
        | .int8 =>
          let v : Int := ((i * 19 + seed * 7 + 5) % 21 : Nat) - 10
          if v < 0 then (256 + v).toNat.toUInt8 else v.toNat.toUInt8
        | .uint8 => ((i * 17 + seed * 11 + 3) % 25).toUInt8
        | .int4 =>
          let v : Int := ((i * 13 + seed * 5 + 2) % 15 : Nat) - 7
          if v < 0 then (256 + v).toNat.toUInt8 else v.toNat.toUInt8
        | .uint4 => ((i * 11 + seed * 3 + 1) % 16).toUInt8
        | .pal _ => 0
      out := out.push b
    return out
  { format := fmt
    codes := codes
    scales := storedScales.map fun h => ldexp (f16ToFloat h) (-(scalePexp : Int))
    scalePexp := scalePexp
    storedScales := storedScales
    zeroPoints := zeroPoints
    palette := #[] }

def mkPalQuantSpec (bits : Nat) (cout cin kh kw : Nat) (seed : Nat := 1) : Vane.Quant.QuantWeightSpec :=
  let numEntries := (1 : Nat) <<< bits
  let basePal : Array UInt16 := #[
    0x0000, 0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0xb400, 0x4000,
    0xc000, 0x3000, 0xb000, 0x3600, 0xb600, 0x0001, 0x8001, 0x3a00
  ]
  let pal := Array.ofFn (n := numEntries) fun i =>
    basePal.getD ((i.val + seed) % basePal.size) 0x3800
  let n := cout * cin * kh * kw
  let codes := Id.run do
    let mut out := ByteArray.emptyWithCapacity n
    for i in [:n] do
      out := out.push ((i * 7 + seed * 3 + 1) % numEntries).toUInt8
    return out
  { format := .pal bits
    codes := codes
    scales := #[]
    scalePexp := 0
    storedScales := #[]
    zeroPoints := none
    palette := pal }

def mkQuantConvGraph (tgt : Target) (inTy outTy : TensorType)
    (kh kw : Nat) (pads : Array Nat) (q : Vane.Quant.QuantWeightSpec)
    (bias? : Option (Array UInt16)) (act : Vane.Conv.ConvActivation := .none) : SSAGraph CoreOp :=
  let cin := inTy.shape[1]!
  let cout := outTy.shape[1]!
  let wShape := #[cout, cin, kh, kw]
  let baseNodes : Array (IRNode CoreOp) := #[
    { name := "wq", op := .const (.quant q),
      inputs := #[], outputs := #[(1, { shape := wShape, dtype := DType.ofQuantFormat q.format })] },
    { name := "w_deq", op := .dequantize q.format,
      inputs := #[1], outputs := #[(2, { shape := wShape, dtype := .fp16 })] }
  ]
  let (nodes, outId) := match bias? with
    | none =>
      (baseNodes.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 false act,
        inputs := #[0, 2], outputs := #[(3, outTy)]
      }, 3)
    | some bWords =>
      let n1 := baseNodes.push {
        name := "b", op := .const (.fp16 (u16ArrayToBytes bWords)),
        inputs := #[], outputs := #[(3, { shape := #[cout], dtype := .fp16 })]
      }
      (n1.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 true act,
        inputs := #[0, 2, 3], outputs := #[(4, outTy)]
      }, 4)
  { target := tgt
    inputs := #[(0, "x", inTy)]
    nodes := nodes
    outputs := #[outId] }


/-- Helper: verify `g0` compiled under `--strict-verified` with an explicit `Env UInt16`
    (e.g. containing NaNs, subnormals, `-0.0`) bit-for-bit against `coreFp16Sem`. -/
def checkStrictE2EWithEnv (label : String) (g0 : SSAGraph CoreOp) (env : Env UInt16)
    (fuel : Nat := 2) : Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  let aneProg ← lowerCoreToAne g2 {}
  let (aneOut, cm) ← compileAneProgram aneProg .off true
  if hCore : MultiCoreDagGraph g2 then
    if hOut : (multiCoreDagOuts g2 hCore).size = 1 then
      let some [yCore] := evalCoreFp16Outputs g0 env
        | throw s!"{label}: evalCoreFp16Outputs g0 failed"
      let some inSurfs := multiCoreHwxInputSurfaces g2 hCore env
        | throw s!"{label}: multiCoreHwxInputSurfaces g2 failed"
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let yHwx := outSurfs[0]!
      let d := (multiCoreDagOuts g2 hCore)[0].dims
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
      throw s!"{label}: expected 1 output in MultiCoreDagGraph, got {(multiCoreDagOuts g2 hCore).size}"
  else
    throw s!"{label}: post-pass graph g2 failed MultiCoreDagGraph"
  pure (aneProg, aneOut, cm)


/-- Find the first task index matching `kind` in an HWX program. -/
def findTaskIdxByKind (hwx : ByteArray) (info : HwxInfo) (kind : TaskKind) : Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  for h : i in [:tasks.size] do
    if classifyTask tasks[i] == kind then
      return i
  throw s!"findTaskIdxByKind: no task of kind {repr kind} found"


end VerifiedTests
