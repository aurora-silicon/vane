module

import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
public import Test.Harness
import Vane.Backend.Partition
import Vane.Spec.Machine
import Vane.Backend.SyncAndEmit

open Lean (Json)
open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Graph
open Vane.Spec
open Vane.Spec.Machine

/-!
# Track 1b Tests — Automatic Multi-HWX `AneProgram` DAG Partitioning
-/

namespace PartitionTests

/-- Deterministic fp16 value palette covering ±0, subnormals, normals, and signed values. -/
private def partPalette : Array UInt16 := #[
  0x0000, 0x8000, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4400, 0xc400,
  0x4600, 0xc600, 0x3000, 0xb000, 0x2c00, 0xac00, 0x3600, 0xb600
]

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkSurfaceBytes (d : TensorDims) (seed : Nat) : ByteArray := Id.run do
  let rowSt := alignUp (2 * d.w) dmaLineBytes
  let planeSt := d.h * rowSt
  let span := d.c * planeSt
  let mut bs := ByteArray.mk (Array.replicate span 0)
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        let idx := (ch * 31 + r * 13 + col * 7 + seed) % partPalette.size
        let v := partPalette.getD idx 0x3c00
        let off := ch * planeSt + r * rowSt + 2 * col
        bs := bs.set! off (v &&& 0xff).toUInt8
        bs := bs.set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8
  return bs

private def mkConvWeights (cout cin : Nat) (seed : Nat) : ByteArray := Id.run do
  let n := cout * cin
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3000, 0xb000, 0x3800, 0xb800, 0x2c00, 0xac00]
  for i in [:n] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3400
    bs := pushU16LE bs w
  return bs

/-- Simulate a `PartitionedProgram` end-to-end by running each stage through `Machine.runBytes`,
    unpacking multi-output packed surfaces using `st.compiled.machine.outputs`, and routing
    tensors strictly according to `st.inputRefs` and `part.outputs`. -/
private def simulatePartitionedChain (part : PartitionedProgram) (graphInBytes : Array ByteArray) :
    Except String (Array ByteArray) := do
  if graphInBytes.size != part.inputs.size then
    throw s!"sim chain: expected {part.inputs.size} graph inputs, got {graphInBytes.size}"
  for i in [:part.inputs.size] do
    if graphInBytes[i]!.size != part.inputs[i]!.bytes then
      throw s!"sim chain: graph input[{i}] size {graphInBytes[i]!.size}B != declared {part.inputs[i]!.bytes}B"

  let mut stageOuts : Array (Array ByteArray) := Array.mkEmpty part.stages.size
  for st in part.stages do
    -- Re-verify every stage HWX independently through the TCB verifier
    let sum ← verifyHwxTasksSummary st.compiled.hwx st.compiled.info (requireKnownTask := true)
    if sum.total != st.compiled.verifySummary.total then
      throw s!"sim chain: stage '{st.name}' verifier task count mismatch"

    let mut stInBytes : Array ByteArray := Array.mkEmpty st.inputRefs.size
    for ref in st.inputRefs do
      match ref with
      | .graphInput gIdx =>
        let some bs := graphInBytes[gIdx]?
          | throw s!"sim chain: stage '{st.name}' missing graph input {gIdx}"
        stInBytes := stInBytes.push bs
      | .stageOutput srcStage srcOut =>
        let some outs := stageOuts[srcStage]?
          | throw s!"sim chain: stage '{st.name}' missing source stage {srcStage}"
        let some bs := outs[srcOut]?
          | throw s!"sim chain: stage '{st.name}' missing stage_{srcStage} output {srcOut}"
        stInBytes := stInBytes.push bs
      | .staticConst off sz =>
        if off + sz > part.constantsBlob.size then
          throw s!"sim chain: stage '{st.name}' staticConst [{off}, {off + sz}) out of bounds ({part.constantsBlob.size})"
        stInBytes := stInBytes.push (part.constantsBlob.extract off (off + sz))
      | .packed physBytes slots =>
        let mut buf := ByteArray.mk (Array.replicate physBytes 0)
        for sl in slots do
          let srcBytes ← match sl.src with
            | .graphInput gIdx =>
              let some bs := graphInBytes[gIdx]?
                | throw s!"sim chain: stage '{st.name}' packed slot missing graph input {gIdx}"
              pure bs
            | .stageOutput srcStage srcOut =>
              let some outs := stageOuts[srcStage]?
                | throw s!"sim chain: stage '{st.name}' packed slot missing source stage {srcStage}"
              let some bs := outs[srcOut]?
                | throw s!"sim chain: stage '{st.name}' packed slot missing stage_{srcStage} output {srcOut}"
              pure bs
          if srcBytes.size != sl.byteSize then
            throw s!"sim chain: stage '{st.name}' packed slot size {srcBytes.size} != {sl.byteSize}"
          if sl.offsetBytes + sl.byteSize > physBytes then
            throw s!"sim chain: stage '{st.name}' packed slot OOB ({sl.offsetBytes}+{sl.byteSize} > {physBytes})"
          buf := ByteArray.copySlice srcBytes 0 buf sl.offsetBytes sl.byteSize false
        stInBytes := stInBytes.push buf

    let hwOuts ← Machine.runBytes st.compiled.hwx stInBytes
    if hwOuts.size != 1 then
      throw s!"sim chain: stage '{st.name}' expected 1 HWX output surface, got {hwOuts.size}"
    let packed := hwOuts[0]!
    let slots := st.compiled.machine.outputs
    if slots.size != st.outputs.size then
      throw s!"sim chain: stage '{st.name}' output slot count {slots.size} != {st.outputs.size}"
    let mut unpacked : Array ByteArray := Array.mkEmpty slots.size
    for slot in slots do
      if slot.byteOffset + slot.byteSize > packed.size then
        throw s!"sim chain: stage '{st.name}' slot '{slot.name}' out of bounds ({slot.byteOffset}+{slot.byteSize} > {packed.size})"
      unpacked := unpacked.push (packed.extract slot.byteOffset (slot.byteOffset + slot.byteSize))
    stageOuts := stageOuts.push unpacked

  let mut finalOuts : Array ByteArray := Array.mkEmpty part.outputs.size
  for outRef in part.outputs do
    let some outs := stageOuts[outRef.stageIdx]?
      | throw s!"sim chain: missing output stage {outRef.stageIdx}"
    let some bs := outs[outRef.outputIdx]?
      | throw s!"sim chain: missing output {outRef.outputIdx} of stage {outRef.stageIdx}"
    finalOuts := finalOuts.push bs
  pure finalOuts

/-- Unpack monolithic `CompiledMachineProgram` outputs into per-logical-output byte arrays. -/
private def simulateMonolithic (cm : CompiledMachineProgram) (graphInBytes : Array ByteArray) :
    Except String (Array ByteArray) := do
  let hwOuts ← Machine.runBytes cm.hwx graphInBytes
  if hwOuts.size != 1 then
    throw s!"sim mono: expected 1 HWX output surface, got {hwOuts.size}"
  let packed := hwOuts[0]!
  let mut unpacked : Array ByteArray := Array.mkEmpty cm.machine.outputs.size
  for slot in cm.machine.outputs do
    if slot.byteOffset + slot.byteSize > packed.size then
      throw s!"sim mono: slot '{slot.name}' out of bounds"
    unpacked := unpacked.push (packed.extract slot.byteOffset (slot.byteOffset + slot.byteSize))
  pure unpacked

/-- Assert 0-ULP bit-exact equality between two arrays of FP16 surface buffers (checking every
    valid `(c, h, w)` FP16 word and exact byte length). -/
private def assertBitExactOutputs (label : String) (shapes : Array Shape4D)
    (got want : Array ByteArray) : Except String Unit := do
  if got.size != want.size || got.size != shapes.size then
    throw s!"{label}: output count mismatch (got={got.size}, want={want.size}, shapes={shapes.size})"
  for oi in [:got.size] do
    let g := got[oi]!
    let w := want[oi]!
    if g.size != w.size then
      throw s!"{label}: output[{oi}] byte length {g.size} != {w.size}"
    let sh := shapes[oi]!
    let rowSt := alignUp (2 * sh.w) dmaLineBytes
    let planeSt := sh.h * rowSt
    for ch in [:sh.c] do
      for r in [:sh.h] do
        for col in [:sh.w] do
          let off := ch * planeSt + r * rowSt + 2 * col
          let gv ← readU16LE g off
          let wv ← readU16LE w off
          if gv != wv then
            throw s!"{label}: output[{oi}] mismatch at (c={ch},h={r},w={col}): got {toHex gv.toNat} != want {toHex wv.toNat}"

/-- Validate rendered `chain.json` parses cleanly and satisfies `vane-runner run-chain` schema v1. -/
private def validateChainJsonSchema (label : String) (part : PartitionedProgram) : Except String Unit := do
  let raw := renderChainManifestJson part
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => throw s!"{label}: chain.json parse error: {e}"
  let ver ← match j.getObjValAs? Nat "version" with
    | .ok v => pure v
    | .error e => throw s!"{label}: missing version ({e})"
  if ver != 1 then
    throw s!"{label}: expected version=1, got {ver}"

  let jInputs ← match j.getObjValAs? (Array Json) "inputs" with
    | .ok arr => pure arr
    | .error e => throw s!"{label}: missing inputs ({e})"
  if jInputs.size != part.inputs.size then
    throw s!"{label}: inputs length {jInputs.size} != {part.inputs.size}"
  for i in [:jInputs.size] do
    let ji := jInputs[i]!
    let nm ← match ji.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: input[{i}] name ({e})"
    let bs ← match ji.getObjValAs? Nat "bytes" with
      | .ok n => pure n | .error e => throw s!"{label}: input[{i}] bytes ({e})"
    if nm != part.inputs[i]!.name || bs != part.inputs[i]!.bytes then
      throw s!"{label}: input[{i}] mismatch ({nm}/{bs} vs {part.inputs[i]!.name}/{part.inputs[i]!.bytes})"

  let jStages ← match j.getObjValAs? (Array Json) "stages" with
    | .ok arr => pure arr
    | .error e => throw s!"{label}: missing stages ({e})"
  if jStages.size != part.stages.size then
    throw s!"{label}: stages length {jStages.size} != {part.stages.size}"
  for si in [:jStages.size] do
    let js := jStages[si]!
    let some st := part.stages[si]? | throw s!"{label}: missing stage {si}"
    let nm ← match js.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: stage[{si}] name ({e})"
    let hwxP ← match js.getObjValAs? String "hwx" with
      | .ok s => pure s | .error e => throw s!"{label}: stage[{si}] hwx ({e})"
    let manP ← match js.getObjValAs? String "manifest" with
      | .ok s => pure s | .error e => throw s!"{label}: stage[{si}] manifest ({e})"
    if nm != s!"stage_{si}" || hwxP != s!"stage_{si}/program.hwx" || manP != s!"stage_{si}/manifest.json" then
      throw s!"{label}: stage[{si}] bad paths ({nm}, {hwxP}, {manP})"
    let jRefs ← match js.getObjValAs? (Array Json) "inputs" with
      | .ok arr => pure arr | .error e => throw s!"{label}: stage[{si}] inputs ({e})"
    if jRefs.size != st.inputRefs.size then
      throw s!"{label}: stage[{si}] input ref count {jRefs.size} != {st.inputRefs.size}"
    for ri in [:jRefs.size] do
      let jr := jRefs[ri]!
      let fromStr ← match jr.getObjValAs? String "from" with
        | .ok s => pure s | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] from ({e})"
      match st.inputRefs[ri]! with
      | .graphInput gIdx =>
        if fromStr != "input" then
          throw s!"{label}: stage[{si}].inputs[{ri}] expected from=input, got {fromStr}"
        let idx ← match jr.getObjValAs? Nat "index" with
          | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] index ({e})"
        if idx != gIdx then
          throw s!"{label}: stage[{si}].inputs[{ri}] index {idx} != {gIdx}"
        -- Verify byte size matches the compiled HWX input surface span!
        let inS := st.compiled.machine.inputSurfaces[ri]!
        let hwInSpan := inS.batchStride.toNat * inS.n.toNat
        if hwInSpan != part.inputs[gIdx]!.bytes then
          throw s!"{label}: stage[{si}].inputs[{ri}] HWX span {hwInSpan}B != chain input {part.inputs[gIdx]!.bytes}B"
      | .stageOutput srcS srcO =>
        if fromStr != "stage" then
          throw s!"{label}: stage[{si}].inputs[{ri}] expected from=stage, got {fromStr}"
        let srcName ← match jr.getObjValAs? String "stage" with
          | .ok s => pure s | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] stage ({e})"
        let outIdx ← match jr.getObjValAs? Nat "output" with
          | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] output ({e})"
        if srcName != s!"stage_{srcS}" || outIdx != srcO then
          throw s!"{label}: stage[{si}].inputs[{ri}] ref mismatch ({srcName}[{outIdx}] vs stage_{srcS}[{srcO}])"
        -- Verify byte size matches both producer output slot and consumer HWX input surface!
        let some prodSt := part.stages[srcS]? | throw s!"{label}: missing producer stage {srcS}"
        let prodSlot := prodSt.compiled.machine.outputs[srcO]!
        let inS := st.compiled.machine.inputSurfaces[ri]!
        let consInSpan := inS.batchStride.toNat * inS.n.toNat
        if prodSlot.byteSize != consInSpan then
          throw s!"{label}: stage[{si}].inputs[{ri}] consumer span {consInSpan}B != stage_{srcS} output[{srcO}] {prodSlot.byteSize}B"
      | .staticConst off sz =>
        if fromStr != "const" then
          throw s!"{label}: stage[{si}].inputs[{ri}] expected from=const, got {fromStr}"
        let jOff ← match jr.getObjValAs? Nat "offset" with
          | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] offset ({e})"
        let jSz ← match jr.getObjValAs? Nat "bytes" with
          | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] bytes ({e})"
        if jOff != off || jSz != sz then
          throw s!"{label}: stage[{si}].inputs[{ri}] const ref mismatch ({jOff}/{jSz} vs {off}/{sz})"
      | .packed physBytes slots =>
        if fromStr != "packed" then
          throw s!"{label}: stage[{si}].inputs[{ri}] expected from=packed, got {fromStr}"
        let inS := st.compiled.machine.inputSurfaces[ri]!
        let hwInSpan := inS.batchStride.toNat * inS.n.toNat
        if hwInSpan != physBytes then
          throw s!"{label}: stage[{si}].inputs[{ri}] packed HWX span {hwInSpan}B != {physBytes}B"
        let jSlots ← match jr.getObjValAs? (Array Json) "slots" with
          | .ok arr => pure arr | .error e => throw s!"{label}: stage[{si}].inputs[{ri}] slots ({e})"
        if jSlots.size != slots.size then
          throw s!"{label}: stage[{si}].inputs[{ri}] packed slots count {jSlots.size} != {slots.size}"
        for sj in [:jSlots.size] do
          let jsSl := jSlots[sj]!
          let sl := slots[sj]!
          let slFrom ← match jsSl.getObjValAs? String "from" with
            | .ok s => pure s | .error e => throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] from ({e})"
          let slOff ← match jsSl.getObjValAs? Nat "dst_offset" with
            | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] dst_offset ({e})"
          let slBytes ← match jsSl.getObjValAs? Nat "bytes" with
            | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] bytes ({e})"
          if slOff != sl.offsetBytes || slBytes != sl.byteSize then
            throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] off/bytes mismatch"
          match sl.src with
          | .graphInput gIdx =>
            if slFrom != "input" then
              throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] expected from=input"
            let idx ← match jsSl.getObjValAs? Nat "index" with
              | .ok n => pure n | .error e => throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] index ({e})"
            if idx != gIdx || slBytes != part.inputs[gIdx]!.bytes then
              throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] graphInput mismatch"
          | .stageOutput srcS srcO =>
            if slFrom != "stage" then
              throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] expected from=stage"
            let srcName ← match jsSl.getObjValAs? String "stage" with
              | .ok s => pure s | .error e => throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] stage ({e})"
            let outIdx := match jsSl.getObjValAs? Nat "output" with
              | .ok n => n | .error _ => 0
            if srcName != s!"stage_{srcS}" || outIdx != srcO then
              throw s!"{label}: stage[{si}].inputs[{ri}].slots[{sj}] stageOutput mismatch"

  let jOutputs ← match j.getObjValAs? (Array Json) "outputs" with
    | .ok arr => pure arr | .error e => throw s!"{label}: missing outputs ({e})"
  if jOutputs.size != part.outputs.size then
    throw s!"{label}: outputs length {jOutputs.size} != {part.outputs.size}"
  for oi in [:jOutputs.size] do
    let jo := jOutputs[oi]!
    let exp := part.outputs[oi]!
    let nm ← match jo.getObjValAs? String "name" with
      | .ok s => pure s | .error e => throw s!"{label}: output[{oi}] name ({e})"
    let stNm ← match jo.getObjValAs? String "stage" with
      | .ok s => pure s | .error e => throw s!"{label}: output[{oi}] stage ({e})"
    let oIdx ← match jo.getObjValAs? Nat "output" with
      | .ok n => pure n | .error e => throw s!"{label}: output[{oi}] output ({e})"
    if nm != exp.name || stNm != exp.stageName || oIdx != exp.outputIdx then
      throw s!"{label}: output[{oi}] mismatch ({nm}, {stNm}, {oIdx})"

public def runPartitionTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. PartitionMode.parse? unit tests
  tasks := tasks.push (fun () => checkOk "partition: PartitionMode.parse? accepts off/auto/pos-int and rejects 0/invalid" (do
    if PartitionMode.parse? "off" != some .off then throw "failed to parse 'off'"
    if PartitionMode.parse? "OFF" != some .off then throw "failed to parse 'OFF'"
    if PartitionMode.parse? "auto" != some .auto then throw "failed to parse 'auto'"
    if PartitionMode.parse? " Auto " != some .auto then throw "failed to parse ' Auto '"
    if PartitionMode.parse? "1" != some (.stages 1) then throw "failed to parse '1'"
    if PartitionMode.parse? "2" != some (.stages 2) then throw "failed to parse '2'"
    if PartitionMode.parse? "3" != some (.stages 3) then throw "failed to parse '3'"
    if PartitionMode.parse? "16" != some (.stages 16) then throw "failed to parse '16'"
    if PartitionMode.parse? "0" != none then throw "must reject '0'"
    if PartitionMode.parse? "foo" != none then throw "must reject 'foo'"
    if PartitionMode.parse? "-1" != none then throw "must reject '-1'"
    if PartitionMode.parse? "" != none then throw "must reject ''"
    if PartitionMode.parse? "2x" != none then throw "must reject '2x'"
    pure ()
  ))

  -- 2. Linear 6-op chain partitioned into 2 and 3 stages across H16 & H17 (0-ULP bit-exact vs monolithic)
  tasks := tasks.push (fun () => checkOk "partition: linear 6-op chain (2 & 3 stages, H16 & H17) 0-ULP bit-exact vs monolithic + chain.json" (do
    let d : TensorDims := { c := 4, h := 6, w := 11 }
    let sh : Shape4D := { n := 1, c := d.c, h := d.h, w := d.w }
    let ty := mkTy d.c d.h d.w
    let inBytes := mkSurfaceBytes d 17
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let prog : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] },
            { name := "n4", op := .pe (.unary (.chain (some 0x3800) (some 0x3c00) none)) none, inputs := #[4], outputs := #[(5, ty)] },
            { name := "n5", op := .neAct (.act (.lut .sign)) none 0, inputs := #[5], outputs := #[(6, ty)] }
          ]
          outputs := #[6]
        }
        outputNames := #["y"]
      }
      checks := checks.push fun () => do
        let (_, monoCm) ← compileAneProgram prog .off true
        let monoOuts ← simulateMonolithic monoCm #[inBytes]

        for k in #[2, 3] do
          let part ← compilePartitionedAneProgram prog (.stages k) .off true
          if part.stages.size != k then
            throw s!"{tgt.name}/linear-{k}: expected {k} stages, got {part.stages.size}"
          validateChainJsonSchema s!"{tgt.name}/linear-{k}" part
          let partOuts ← simulatePartitionedChain part #[inBytes]
          assertBitExactOutputs s!"{tgt.name}/linear-{k}" #[sh] partOuts monoOuts
    runChecks parallel checks
  ))

  -- 3. Skip-connection U-Net-like DAG partitioned into 2 and 3 stages (multi-output packed surface + skip routing)
  tasks := tasks.push (fun () => checkOk "partition: U-Net skip-connection DAG (2 & 3 stages, multi-output skip routing) 0-ULP bit-exact vs monolithic" (do
    let d4 : TensorDims := { c := 4, h := 4, w := 8 }
    let sh4 : Shape4D := { n := 1, c := 4, h := 4, w := 8 }
    let ty4 := mkTy 4 4 8
    let ty2 := mkTy 2 4 8
    let wDown := mkConvWeights 2 4 3
    let wBot := mkConvWeights 2 2 11
    let wUp := mkConvWeights 4 2 19
    let inBytes := mkSurfaceBytes d4 29

    -- U-Net DAG:
    --   x -> enc1 (c=4, skip to dec1)
    --     -> enc2 (conv 4->2, skip to dec2)
    --     -> bot  (conv 2->2)
    --     -> bot_act (relu)
    --     -> dec2 (add(enc2, bot_act))
    --     -> up   (conv 2->4)
    --     -> dec1 (add(enc1, up))
    --     -> head (lut relu6)
    let unetProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty4)]
        nodes := #[
          { name := "enc1", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty4)] },
          { name := "enc2", op := .neConv 1 1 1 1 .same .dense 4 2 (.fp16 wDown) none .none none 1 "conv1x1", inputs := #[1], outputs := #[(2, ty2)] },
          { name := "bot", op := .neConv 1 1 1 1 .same .dense 2 2 (.fp16 wBot) none .none none 2 "conv1x1", inputs := #[2], outputs := #[(3, ty2)] },
          { name := "bot_act", op := .neAct (.act .relu) none 0, inputs := #[3], outputs := #[(4, ty2)] },
          { name := "dec2", op := .pe (.binary .add false) none, inputs := #[2, 4], outputs := #[(5, ty2)] },
          { name := "up", op := .neConv 1 1 1 1 .same .dense 2 4 (.fp16 wUp) none .none none 3 "conv1x1", inputs := #[5], outputs := #[(6, ty4)] },
          { name := "dec1", op := .pe (.binary .add false) none, inputs := #[1, 6], outputs := #[(7, ty4)] },
          { name := "head", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[7], outputs := #[(8, ty4)] }
        ]
        outputs := #[8]
      }
      outputNames := #["unet_out"]
    }

    let (_, monoCm) ← compileAneProgram unetProg .off true
    let monoOuts ← simulateMonolithic monoCm #[inBytes]

    for k in #[2, 3] do
      let part ← compilePartitionedAneProgram unetProg (.stages k) .off true
      if part.stages.size != k then
        throw s!"unet-{k}: expected {k} stages, got {part.stages.size}"
      validateChainJsonSchema s!"unet-{k}" part
      -- Confirm long-range skip routing (stage_2 consumes directly from stage_0, skipping stage_1!)
      if k == 3 then
        let hasLongSkip := part.stages.any fun st =>
          st.inputRefs.any fun
            | .stageOutput srcS _ => srcS + 1 < st.stageIdx
            | .graphInput _ => false
            | .staticConst _ _ => false
            | .packed _ slots => slots.any fun sl =>
              match sl.src with
              | .stageOutput srcS _ => srcS + 1 < st.stageIdx
              | .graphInput _ => false
        if !hasLongSkip then
          throw "unet-3: expected long-range skip routing directly from an earlier non-adjacent stage"
      let partOuts ← simulatePartitionedChain part #[inBytes]
      assertBitExactOutputs s!"unet-{k}" #[sh4] partOuts monoOuts

    -- Narrow two-branch bottleneck fork (`stem c=8 -> branchA c=2, branchB c=2 -> add -> head`):
    -- Cutting after `[stem, branchA, branchB]` crosses 512B + 512B = 1024B (< 2048B after `stem`),
    -- so optimal min-cut strictly chooses a 2-output packed stage_0 feeding both inputs of stage_1!
    let d8c : TensorDims := { c := 8, h := 4, w := 8 }
    let sh2c : Shape4D := { n := 1, c := 2, h := 4, w := 8 }
    let ty8c := mkTy 8 4 8
    let ty2c := mkTy 2 4 8
    let wA := mkConvWeights 2 8 7
    let wB := mkConvWeights 2 8 13
    let inBytes8c := mkSurfaceBytes d8c 41
    let forkProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty8c)]
        nodes := #[
          { name := "stem", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty8c)] },
          { name := "branch_a", op := .neConv 1 1 1 1 .same .dense 8 2 (.fp16 wA) none .none none 1 "conv1x1", inputs := #[1], outputs := #[(2, ty2c)] },
          { name := "branch_b", op := .neConv 1 1 1 1 .same .dense 8 2 (.fp16 wB) none .none none 2 "conv1x1", inputs := #[1], outputs := #[(3, ty2c)] },
          { name := "merge", op := .pe (.binary .add false) none, inputs := #[2, 3], outputs := #[(4, ty2c)] }
        ]
        outputs := #[4]
      }
      outputNames := #["fork_out"]
    }
    let (_, monoForkCm) ← compileAneProgram forkProg .off true
    let monoForkOuts ← simulateMonolithic monoForkCm #[inBytes8c]
    let partFork ← compilePartitionedAneProgram forkProg (.stages 2) .off true
    if partFork.stages.size != 2 then
      throw s!"fork-2: expected 2 stages, got {partFork.stages.size}"
    let some fSt0 := partFork.stages[0]? | throw "fork-2: missing stage_0"
    let some fSt1 := partFork.stages[1]? | throw "fork-2: missing stage_1"
    if fSt0.outputs.size != 2 then
      throw s!"fork-2: expected stage_0 to pack 2 outputs (branch_a, branch_b), got {fSt0.outputs.size}"
    if fSt1.inputRefs != #[.stageOutput 0 0, .stageOutput 0 1] then
      throw s!"fork-2: unexpected stage_1 inputRefs {repr fSt1.inputRefs}"
    validateChainJsonSchema "fork-2" partFork
    let partForkOuts ← simulatePartitionedChain partFork #[inBytes8c]
    assertBitExactOutputs "fork-2" #[sh2c] partForkOuts monoForkOuts

    -- Also verify heterogeneous spatial multi-output stage packing (enc1 [1,4,8,8] + pooled [1,4,4,4])
    let d8 : TensorDims := { c := 4, h := 8, w := 8 }
    let sh8 : Shape4D := { n := 1, c := 4, h := 8, w := 8 }
    let shPool : Shape4D := { n := 1, c := 4, h := 4, w := 4 }
    let ty8 := mkTy 4 8 8
    let tyPool := mkTy 4 4 4
    let inBytes8 := mkSurfaceBytes d8 53
    let heteroProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty8)]
        nodes := #[
          { name := "enc1", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty8)] },
          { name := "down", op := .pe (.pool .max 2 2 2 2 .valid true) none, inputs := #[1], outputs := #[(2, tyPool)] },
          { name := "bot", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, tyPool)] },
          { name := "hi_act", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(4, ty8)] }
        ]
        outputs := #[4, 3]
      }
      outputNames := #["hi_out", "lo_out"]
    }
    let (_, monoHetCm) ← compileAneProgram heteroProg .off true
    let monoHetOuts ← simulateMonolithic monoHetCm #[inBytes8]
    let partHet ← compilePartitionedAneProgram heteroProg (.stages 2) .off true
    if partHet.stages.size != 2 then
      throw s!"hetero-2: expected 2 stages, got {partHet.stages.size}"
    validateChainJsonSchema "hetero-2" partHet
    let partHetOuts ← simulatePartitionedChain partHet #[inBytes8]
    assertBitExactOutputs "hetero-2" #[sh8, shPool] partHetOuts monoHetOuts
  ))

  -- 4. Bottleneck cut-scoring preference: chooses narrow bottleneck over wide layers
  tasks := tasks.push (fun () => checkOk "partition: cut scorer selects lowest-byte-volume bottleneck boundary" (do
    let tyWide := mkTy 16 4 8    -- 16 * 4 * 64 = 4096 B
    let tyNarrow := mkTy 2 4 8   --  2 * 4 * 64 =  512 B
    let wWide := mkConvWeights 16 16 1
    let wDown := mkConvWeights 2 16 2
    let wUp := mkConvWeights 16 2 3
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", tyWide)]
        nodes := #[
          { name := "c0", op := .neConv 1 1 1 1 .same .dense 16 16 (.fp16 wWide) none .none none 1 "conv1x1", inputs := #[0], outputs := #[(1, tyWide)] },
          { name := "down", op := .neConv 1 1 1 1 .same .dense 16 2 (.fp16 wDown) none .none none 2 "conv1x1", inputs := #[1], outputs := #[(2, tyNarrow)] },
          { name := "up", op := .neConv 1 1 1 1 .same .dense 2 16 (.fp16 wUp) none .none none 3 "conv1x1", inputs := #[2], outputs := #[(3, tyWide)] },
          { name := "c3", op := .pe (.unary .abs) none, inputs := #[3], outputs := #[(4, tyWide)] }
        ]
        outputs := #[4]
      }
      outputNames := #["y"]
    }
    -- Cut 2 is right after `down` (512 B); cuts 1 and 3 are 4096 B!
    let some bestCut ← chooseBestBisectCut prog 0 4
      | throw "expected a valid bisect cut"
    if bestCut != 2 then
      throw s!"expected bisect cut at bottleneck index 2 (512B), got {bestCut}"
    let bounds ← findKWayPartitionBounds prog 2
    if bounds != #[0, 2, 4] then
      throw s!"expected 2-way DP bounds #[0, 2, 4], got {bounds.toList}"
    pure ()
  ))

  -- 5. `--partition auto`: stays 1-stage when graph fits; auto-splits with maxTasks cap AND on >255-task chain!
  tasks := tasks.push (fun () => checkOk "partition: auto stays 1-stage on small graph, auto-splits on maxTasks cap & >255-task chain (0-ULP bit-exact)" (do
    let d : TensorDims := { c := 2, h := 2, w := 8 }
    let sh : Shape4D := { n := 1, c := 2, h := 2, w := 8 }
    let ty := mkTy 2 2 8
    let inBytes := mkSurfaceBytes d 71

    -- 5a. Small 4-node graph under `.auto` (default cap) stays 1-stage monolithic!
    let smallProg : AneProgram := {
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
    let smallAuto ← compilePartitionedAneProgram smallProg .auto .off true
    if smallAuto.stages.size != 1 then
      throw s!"auto on small graph must stay 1 stage, got {smallAuto.stages.size}"

    -- 5b. 10-node chain with small maxTasks cap = 3 -> auto recursively bisects so every stage has <= 3 tasks!
    let mut nodes10 : Array (IRNode AneOp) := Array.mkEmpty 10
    for i in [:10] do
      let op : AneOp :=
        if i % 3 == 0 then .pe (.unary .abs) none
        else if i % 3 == 1 then .neAct (.act .relu) none 0
        else .pe (.unary (.chain (some 0x3800) (some 0x3400) none)) none
      nodes10 := nodes10.push { name := s!"t{i}", op := op, inputs := #[i], outputs := #[(i + 1, ty)] }
    let prog10 : AneProgram := {
      graph := { target := .h17, inputs := #[(0, "x", ty)], nodes := nodes10, outputs := #[10] }
      outputNames := #["y"]
    }
    let (_, mono10) ← compileAneProgram prog10 .off true
    let mono10Outs ← simulateMonolithic mono10 #[inBytes]
    let autoCap3 ← compilePartitionedAneProgramWithMaxTasks prog10 .auto .off true (some 3)
    if autoCap3.stages.size < 4 then
      throw s!"auto(maxTasks=3) on 10 nodes expected >= 4 stages, got {autoCap3.stages.size}"
    for st in autoCap3.stages do
      if st.compiled.verifySummary.total > 3 then
        throw s!"auto(maxTasks=3): {st.name} has {st.compiled.verifySummary.total} > 3 tasks"
    validateChainJsonSchema "auto-cap3" autoCap3
    let autoCap3Outs ← simulatePartitionedChain autoCap3 #[inBytes]
    assertBitExactOutputs "auto-cap3" #[sh] autoCap3Outs mono10Outs

    -- 5c. Synthetic >255-task chain (270 lightweight ops on [1, 1, 1, 8])!
    --     Monolithic MUST fail (>256 tasks); `.auto` MUST automatically split into >= 2 verified
    --     stages matching exact FP16 reference 0-ULP bit-exact!
    let dTiny : TensorDims := { c := 1, h := 1, w := 8 }
    let shTiny : Shape4D := { n := 1, c := 1, h := 1, w := 8 }
    let tyTiny := mkTy 1 1 8
    let inTiny := mkSurfaceBytes dTiny 97
    let nBig := 270
    let mut bigNodes : Array (IRNode AneOp) := Array.mkEmpty nBig
    for i in [:nBig] do
      let op : AneOp :=
        if i == 0 then .pe (.unary .abs) none
        else if i % 2 == 1 then .neAct (.act .relu) none 0
        else .pe (.unary .abs) none
      bigNodes := bigNodes.push { name := s!"op{i}", op := op, inputs := #[i], outputs := #[(i + 1, tyTiny)] }
    let bigProg : AneProgram := {
      graph := { target := .h17, inputs := #[(0, "x", tyTiny)], nodes := bigNodes, outputs := #[nBig] }
      outputNames := #["y_big"]
    }
    -- Confirm monolithic compile fails (> 256 tasks)
    match compileAneProgram bigProg .off true with
    | .ok _ => throw "270-op chain unexpectedly succeeded monolithically!"
    | .error _ => pure ()

    let bigAuto ← compilePartitionedAneProgram bigProg .auto .off true
    if bigAuto.stages.size < 2 then
      throw s!"auto on 270-op chain expected >= 2 stages, got {bigAuto.stages.size}"
    validateChainJsonSchema "auto-270" bigAuto
    let bigOuts ← simulatePartitionedChain bigAuto #[inTiny]
    -- Since abs -> relu -> abs -> ... is idempotent after step 1 (abs followed by relu = abs for finite fp16),
    -- compare 0-ULP bit-exact against a 2-op monolithic reference (abs -> relu)!
    let refProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", tyTiny)]
        nodes := #[
          { name := "r0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, tyTiny)] },
          { name := "r1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, tyTiny)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y_ref"]
    }
    let (_, refCm) ← compileAneProgram refProg .off true
    let refOuts ← simulateMonolithic refCm #[inTiny]
    assertBitExactOutputs "auto-270-vs-ref" #[shTiny] bigOuts refOuts
  ))

  -- 6. Edge cases: multi-input routing, shared graph-output + later-stage consumer, and negative fail-closed tests
  tasks := tasks.push (fun () => checkOk "partition: multi-input routing, shared graph-output + later consumer, and negative fail-closed errors" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let sh : Shape4D := { n := 1, c := 4, h := 4, w := 8 }
    let ty := mkTy 4 4 8
    let xBytes := mkSurfaceBytes d 101
    let yBytes := mkSurfaceBytes d 137

    -- Graph with 2 inputs (x, y) and 2 outputs (mid, final), where `mid` is BOTH a graph output
    -- AND consumed by stage_1!
    let multiProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
          { name := "mid", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] },
          { name := "comb", op := .pe (.binary .add false) none, inputs := #[3, 1], outputs := #[(4, ty)] },
          { name := "final", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[4], outputs := #[(5, ty)] }
        ]
        outputs := #[3, 5]
      }
      outputNames := #["mid_out", "final_out"]
    }
    let (_, monoCm) ← compileAneProgram multiProg .off true
    let monoOuts ← simulateMonolithic monoCm #[xBytes, yBytes]

    let part ← compilePartitionedAneProgram multiProg (.stages 2) .off true
    if part.stages.size != 2 then
      throw s!"multi-shared: expected 2 stages, got {part.stages.size}"
    -- Stage 0 must emit `mid` ONCE (not duplicated!) even though it's both a graph output and consumed by stage 1
    let some st0 := part.stages[0]? | throw "multi-shared: missing stage_0"
    let some st1 := part.stages[1]? | throw "multi-shared: missing stage_1"
    if st0.outputs.size != 1 then
      throw s!"multi-shared: stage_0 should emit shared output once, got {st0.outputs.size} outputs"
    -- Stage 1 must receive `mid` from stage_0[0] and `y` from graph input[1]
    if !st1.inputRefs.contains (.stageOutput 0 0) ||
       !st1.inputRefs.contains (.graphInput 1) then
      throw s!"multi-shared: unexpected stage_1 inputRefs: {repr st1.inputRefs}"
    validateChainJsonSchema "multi-shared" part
    let partOuts ← simulatePartitionedChain part #[xBytes, yBytes]
    assertBitExactOutputs "multi-shared" #[sh, sh] partOuts monoOuts

    -- Negative fail-closed tests:
    match compilePartitionedAneProgram multiProg (.stages 0) .off true with
    | .ok _ => throw "stages=0 must be rejected"
    | .error _ => pure ()

    match compilePartitionedAneProgram multiProg (.stages 10) .off true with
    | .ok _ => throw "stages=10 on 4-node graph must be rejected"
    | .error _ => pure ()

    let passThroughProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[0, 2]
      }
      outputNames := #["x_pass", "y"]
    }
    match compilePartitionedAneProgram passThroughProg (.stages 2) .off true with
    | .ok _ => throw "pass-through graph input in outputs must fail closed for multi-stage partition"
    | .error _ => pure ()

    -- `.auto` mode must preserve BOTH `monoErr` and `pErr` when monolithic compile fails
    -- AND `validatePartitionableForMultiStage` fails (never masking the monolithic root cause!)
    let monoErr ← match compileAneProgram passThroughProg .off true with
      | .ok _ => throw "expected passThroughProg monolithic compile to fail"
      | .error e => pure e
    match compilePartitionedAneProgram passThroughProg .auto .off true with
    | .ok _ => throw "auto on passThroughProg must fail"
    | .error err =>
      if (err.splitOn monoErr).length <= 1 then
        throw s!"auto error masked monoErr ({monoErr}): {err}"
      if (err.splitOn "pass-through graph input").length <= 1 then
        throw s!"auto error missing partition validation error: {err}"

    -- RFC 8259 control-character escaping in `renderChainManifestJson`
    let ctrlInName := "in_\x01_\x08_\x1f_\n_\t_\"_\\"
    let ctrlOutName := "out_\x00_\x0c_\x1b_end"
    let ctrlPart : PartitionedProgram := {
      part with
      inputs := part.inputs.set! 0 { part.inputs[0]! with name := ctrlInName }
      outputs := part.outputs.set! 0 { part.outputs[0]! with name := ctrlOutName }
    }
    let ctrlJsonRaw := renderChainManifestJson ctrlPart
    for esc in #["\\u0001", "\\u0008", "\\u001f", "\\u0000", "\\u000c", "\\u001b"] do
      if (ctrlJsonRaw.splitOn esc).length <= 1 then
        throw s!"chain.json missing RFC 8259 escape '{esc}': {ctrlJsonRaw}"
    validateChainJsonSchema "ctrl-char-escape" ctrlPart

    pure ()
  ))

  -- 7. Scratch-padded `matmul_trA` / `matmul_trB` (`minDramBytes > alignedSurfaceBytes4D`) atomicity across H16 & H17
  tasks := tasks.push (fun () => checkOk "partition: scratch-padded matmul_trA/trB stays atomic with neMatmul (H16 & H17, 0-ULP bit-exact)" (do
    let assertNoCutIn (label : String) (bounds : Array Nat) (forbidden : Array Nat) : Except String Unit := do
      for f in forbidden do
        if bounds.contains f then
          throw s!"{label}: illegal cut at {f} in bounds {bounds.toList}"

    let assertStagesNoCutIn (label : String) (part : PartitionedProgram) (forbidden : Array Nat) : Except String Unit := do
      for st in part.stages do
        if forbidden.contains st.endIdx then
          throw s!"{label}: stage '{st.name}' illegally ends at cut {st.endIdx}"

    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 7a. `transposeA = true` with `K=64 > M=4`, `N=8`:
      --     `mm_trA` has `alignedSurfaceBytes4D = 4*128 = 512B`, `minDramBytes = 8128B > 512B`!
      checks := checks.push fun () => do
        let dA : TensorDims := { c := 64, h := 1, w := 4 }
        let dB : TensorDims := { c := 64, h := 1, w := 8 }
        let shOut : Shape4D := { n := 1, c := 4, h := 1, w := 8 }
        let spec : GraphSpec := {
          target := tgt
          inputs := #[{ name := "a", shape := dA }, { name := "b", shape := dB }]
          nodes := #[
            { id := "a_prep", inputs := #["a"], op := .pe1 .abs },
            { id := "mm", inputs := #["a_prep", "b"], op := .matmul 1 true false f16PosOne },
            { id := "post", inputs := #["mm"], op := .lut .relu }
          ]
          outputs := #["post"]
        }
        let prog ← graphSpecToAne spec
        -- Nodes: [0: a_prep, 1: mm_trA, 2: mm, 3: post] -> cut 2 is FORBIDDEN!
        if prog.graph.nodes.size != 4 then
          throw s!"{tgt.name}/trA: expected 4 AneIR nodes, got {prog.graph.nodes.size}"
        match ← chooseBestBisectCut prog 0 4 with
        | some 2 => throw s!"{tgt.name}/trA: chooseBestBisectCut illegally selected cut 2 after mm_trA"
        | some _ => pure ()
        | none => throw s!"{tgt.name}/trA: expected valid bisect cut"
        let b2 ← findKWayPartitionBounds prog 2
        assertNoCutIn s!"{tgt.name}/trA-dp2" b2 #[2]
        let b3 ← findKWayPartitionBounds prog 3
        if b3 != #[0, 1, 3, 4] then
          throw s!"{tgt.name}/trA-dp3: expected #[0, 1, 3, 4], got {b3.toList}"
        match findKWayPartitionBounds prog 4 with
        | .ok b4 => throw s!"{tgt.name}/trA-dp4: must reject 4 stages (would cut after mm_trA), got {b4.toList}"
        | .error _ => pure ()
        match sliceAneStageProgram prog 0 2 with
        | .ok _ => throw s!"{tgt.name}/trA: sliceAneStageProgram [0, 2) must reject scratch-padded mm_trA output"
        | .error _ => pure ()

        let inBytes := #[mkSurfaceBytes dA 11, mkSurfaceBytes dB 23]
        let (_, monoCm) ← compileAneProgram prog .off true
        let monoOuts ← simulateMonolithic monoCm inBytes
        for k in #[2, 3] do
          let part ← compilePartitionedAneProgram prog (.stages k) .off true
          assertStagesNoCutIn s!"{tgt.name}/trA-{k}" part #[2]
          validateChainJsonSchema s!"{tgt.name}/trA-{k}" part
          let partOuts ← simulatePartitionedChain part inBytes
          assertBitExactOutputs s!"{tgt.name}/trA-{k}" #[shOut] partOuts monoOuts
        let partAuto ← compilePartitionedAneProgramWithMaxTasks prog .auto .off true (some 2)
        if partAuto.stages.size < 2 then
          throw s!"{tgt.name}/trA-auto: expected >= 2 stages under maxTasks=2, got {partAuto.stages.size}"
        assertStagesNoCutIn s!"{tgt.name}/trA-auto" partAuto #[2]
        validateChainJsonSchema s!"{tgt.name}/trA-auto" partAuto
        let autoOuts ← simulatePartitionedChain partAuto inBytes
        assertBitExactOutputs s!"{tgt.name}/trA-auto" #[shOut] autoOuts monoOuts

      -- 7b. `Q @ K^T` (`transposeB = true`, `seq_len=N=64 > head_dim=K=4`, `M=16`):
      --     `mm_trB` has `alignedSurfaceBytes4D = 512B` (< `4096B` before and `< 2048B` after!),
      --     explicitly tempting a naive min-byte cut scorer to cut at index 2!
      checks := checks.push fun () => do
        let dQ : TensorDims := { c := 16, h := 1, w := 4 }
        let dK : TensorDims := { c := 64, h := 1, w := 4 }
        let shOut : Shape4D := { n := 1, c := 16, h := 1, w := 64 }
        let spec : GraphSpec := {
          target := tgt
          inputs := #[{ name := "q", shape := dQ }, { name := "k", shape := dK }]
          nodes := #[
            { id := "k_prep", inputs := #["k"], op := .pe1 .abs },
            { id := "qk", inputs := #["q", "k_prep"], op := .matmul 1 false true f16PosOne },
            { id := "post", inputs := #["qk"], op := .lut .relu }
          ]
          outputs := #["post"]
        }
        let prog ← graphSpecToAne spec
        -- Nodes: [0: k_prep, 1: qk_trB, 2: qk, 3: post] -> cut 2 is FORBIDDEN!
        if prog.graph.nodes.size != 4 then
          throw s!"{tgt.name}/trB: expected 4 AneIR nodes, got {prog.graph.nodes.size}"
        let some cut ← chooseBestBisectCut prog 0 4
          | throw s!"{tgt.name}/trB: expected valid bisect cut"
        if cut != 3 then
          throw s!"{tgt.name}/trB: expected bisect cut 3 (2048B, avoiding illegal 512B cut 2), got {cut}"
        let b2 ← findKWayPartitionBounds prog 2
        if b2 != #[0, 3, 4] then
          throw s!"{tgt.name}/trB-dp2: expected #[0, 3, 4], got {b2.toList}"
        let b3 ← findKWayPartitionBounds prog 3
        if b3 != #[0, 1, 3, 4] then
          throw s!"{tgt.name}/trB-dp3: expected #[0, 1, 3, 4], got {b3.toList}"
        match findKWayPartitionBounds prog 4 with
        | .ok b4 => throw s!"{tgt.name}/trB-dp4: must reject 4 stages, got {b4.toList}"
        | .error _ => pure ()
        match sliceAneStageProgram prog 0 2 with
        | .ok _ => throw s!"{tgt.name}/trB: sliceAneStageProgram [0, 2) must reject scratch-padded qk_trB output"
        | .error _ => pure ()

        let inBytes := #[mkSurfaceBytes dQ 31, mkSurfaceBytes dK 47]
        let (_, monoCm) ← compileAneProgram prog .off true
        let monoOuts ← simulateMonolithic monoCm inBytes
        for k in #[2, 3] do
          let part ← compilePartitionedAneProgram prog (.stages k) .off true
          assertStagesNoCutIn s!"{tgt.name}/trB-{k}" part #[2]
          validateChainJsonSchema s!"{tgt.name}/trB-{k}" part
          let partOuts ← simulatePartitionedChain part inBytes
          assertBitExactOutputs s!"{tgt.name}/trB-{k}" #[shOut] partOuts monoOuts
        let partAuto ← compilePartitionedAneProgramWithMaxTasks prog .auto .off true (some 2)
        if partAuto.stages.size < 2 then
          throw s!"{tgt.name}/trB-auto: expected >= 2 stages under maxTasks=2, got {partAuto.stages.size}"
        assertStagesNoCutIn s!"{tgt.name}/trB-auto" partAuto #[2]
        validateChainJsonSchema s!"{tgt.name}/trB-auto" partAuto
        let autoOuts ← simulatePartitionedChain partAuto inBytes
        assertBitExactOutputs s!"{tgt.name}/trB-auto" #[shOut] autoOuts monoOuts

      -- 7c. BOTH `trA` and `trB` preceding `neMatmul`:
      --     (i)  `M=4, K=16, N=64` -> BOTH `trA` and `trB` require scratch padding;
      --     (ii) `M=4, K=32, N=8`  -> ONLY `trA` requires scratch padding while non-padded `trB`
      --          sits between `trA` and `neMatmul` (cut after `trB` must STILL be rejected because
      --          `trA` is still live at that boundary!).
      for (tag, m, kDim, nDim) in #[("trAB-both", 4, 16, 64), ("trAB-onlyA", 4, 32, 8)] do
        checks := checks.push fun () => do
          let dA : TensorDims := { c := kDim, h := 1, w := m }
          let dB : TensorDims := { c := nDim, h := 1, w := kDim }
          let shOut : Shape4D := { n := 1, c := m, h := 1, w := nDim }
          let spec : GraphSpec := {
            target := tgt
            inputs := #[{ name := "a", shape := dA }, { name := "b", shape := dB }]
            nodes := #[
              { id := "a_prep", inputs := #["a"], op := .pe1 .abs },
              { id := "b_prep", inputs := #["b"], op := .pe1 .abs },
              { id := "mm", inputs := #["a_prep", "b_prep"], op := .matmul 1 true true f16PosOne },
              { id := "post", inputs := #["mm"], op := .lut .relu }
            ]
            outputs := #["post"]
          }
          let prog ← graphSpecToAne spec
          -- Nodes: [0: a_prep, 1: b_prep, 2: mm_trA, 3: mm_trB, 4: mm, 5: post]
          -- Cuts 3 and 4 MUST BOTH be forbidden!
          if prog.graph.nodes.size != 6 then
            throw s!"{tgt.name}/{tag}: expected 6 AneIR nodes, got {prog.graph.nodes.size}"
          match ← chooseBestBisectCut prog 0 6 with
          | some 3 | some 4 => throw s!"{tgt.name}/{tag}: chooseBestBisectCut illegally cut inside trA/trB/neMatmul"
          | some _ => pure ()
          | none => throw s!"{tgt.name}/{tag}: expected valid bisect cut"
          match ← chooseBestBisectCut prog 2 5 with
          | some c => throw s!"{tgt.name}/{tag}: [trA, trB, mm] must be indivisible, got cut {c}"
          | none => pure ()
          for k in #[2, 3] do
            let bk ← findKWayPartitionBounds prog k
            assertNoCutIn s!"{tgt.name}/{tag}-dp{k}" bk #[3, 4]
          match findKWayPartitionBounds prog 5 with
          | .ok b5 => throw s!"{tgt.name}/{tag}-dp5: must reject 5 stages, got {b5.toList}"
          | .error _ => pure ()

          let inBytes := #[mkSurfaceBytes dA 59, mkSurfaceBytes dB 67]
          let (_, monoCm) ← compileAneProgram prog .off true
          let monoOuts ← simulateMonolithic monoCm inBytes
          for k in #[2, 3] do
            let part ← compilePartitionedAneProgram prog (.stages k) .off true
            assertStagesNoCutIn s!"{tgt.name}/{tag}-{k}" part #[3, 4]
            validateChainJsonSchema s!"{tgt.name}/{tag}-{k}" part
            let partOuts ← simulatePartitionedChain part inBytes
            assertBitExactOutputs s!"{tgt.name}/{tag}-{k}" #[shOut] partOuts monoOuts
          let partAuto ← compilePartitionedAneProgramWithMaxTasks prog .auto .off true (some 3)
          if partAuto.stages.size < 2 then
            throw s!"{tgt.name}/{tag}-auto: expected >= 2 stages under maxTasks=3, got {partAuto.stages.size}"
          assertStagesNoCutIn s!"{tgt.name}/{tag}-auto" partAuto #[3, 4]
          validateChainJsonSchema s!"{tgt.name}/{tag}-auto" partAuto
          let autoOuts ← simulatePartitionedChain partAuto inBytes
          assertBitExactOutputs s!"{tgt.name}/{tag}-auto" #[shOut] autoOuts monoOuts
    runChecks parallel checks
  ))

  -- 8. Multi-slice `neMatmul` (`M > 16` + `matmul_join`) stays atomic across cuts (H16 & H17, 0-ULP bit-exact)
  tasks := tasks.push (fun () => checkOk "partition: multi-slice neMatmul (M=36 + matmul_join) never splits slice group (H16 & H17, 0-ULP bit-exact)" (do
    let dA : TensorDims := { c := 36, h := 1, w := 8 }
    let dB : TensorDims := { c := 8, h := 1, w := 8 }
    let shOut : Shape4D := { n := 1, c := 36, h := 1, w := 8 }
    let inBytes := #[mkSurfaceBytes dA 73, mkSurfaceBytes dB 83]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push fun () => do
        let spec : GraphSpec := {
          target := tgt
          inputs := #[{ name := "a", shape := dA }, { name := "b", shape := dB }]
          nodes := #[
            { id := "a_prep", inputs := #["a"], op := .pe1 .abs },
            { id := "b_prep", inputs := #["b"], op := .pe1 .abs },
            { id := "mm", inputs := #["a_prep", "b_prep"], op := .matmul 1 false false f16PosOne },
            { id := "post1", inputs := #["mm"], op := .lut .relu },
            { id := "post2", inputs := #["post1"], op := .pe1 .abs }
          ]
          outputs := #["post2"]
        }
        let prog ← graphSpecToAne spec
        -- Nodes (8): [0: a_prep, 1: b_prep, 2: mm_m0, 3: mm_m1, 4: mm_m2, 5: mm_join, 6: post1, 7: post2]
        -- Cuts 3, 4, 5 are strictly forbidden inside the multi-slice group!
        if prog.graph.nodes.size != 8 then
          throw s!"{tgt.name}/mslice: expected 8 AneIR nodes, got {prog.graph.nodes.size}"
        match ← chooseBestBisectCut prog 2 6 with
        | some c => throw s!"{tgt.name}/mslice: multi-slice group [2, 6) must be indivisible, got cut {c}"
        | none => pure ()
        match findKWayPartitionBounds prog 6 with
        | .ok b6 => throw s!"{tgt.name}/mslice-dp6: must reject 6 stages (only 5 atomic groups), got {b6.toList}"
        | .error _ => pure ()

        let (_, monoCm) ← compileAneProgram prog .off true
        let monoOuts ← simulateMonolithic monoCm inBytes
        for k in #[2, 3, 4] do
          let bk ← findKWayPartitionBounds prog k
          for f in #[3, 4, 5] do
            if bk.contains f then
              throw s!"{tgt.name}/mslice-dp{k}: illegal cut {f} inside multi-slice group ({bk.toList})"
          let part ← compilePartitionedAneProgram prog (.stages k) .off true
          if part.stages.size != k then
            throw s!"{tgt.name}/mslice-{k}: expected {k} stages, got {part.stages.size}"
          for st in part.stages do
            if st.endIdx == 3 || st.endIdx == 4 || st.endIdx == 5 then
              throw s!"{tgt.name}/mslice-{k}: stage '{st.name}' illegally cut multi-slice group at {st.endIdx}"
          validateChainJsonSchema s!"{tgt.name}/mslice-{k}" part
          let partOuts ← simulatePartitionedChain part inBytes
          assertBitExactOutputs s!"{tgt.name}/mslice-{k}" #[shOut] partOuts monoOuts

        let partAuto ← compilePartitionedAneProgramWithMaxTasks prog .auto .off true (some 3)
        if partAuto.stages.size < 2 then
          throw s!"{tgt.name}/mslice-auto: expected >= 2 stages under maxTasks=3, got {partAuto.stages.size}"
        for st in partAuto.stages do
          if st.endIdx == 3 || st.endIdx == 4 || st.endIdx == 5 then
            throw s!"{tgt.name}/mslice-auto: stage '{st.name}' illegally cut multi-slice group at {st.endIdx}"
        validateChainJsonSchema s!"{tgt.name}/mslice-auto" partAuto
        let autoOuts ← simulatePartitionedChain partAuto inBytes
        assertBitExactOutputs s!"{tgt.name}/mslice-auto" #[shOut] autoOuts monoOuts
    runChecks parallel checks
  ))

  -- 9. Duplicate `ValueId` in node inputs (`add(x, x)`) crossing a stage boundary & duplicate `ValueId` in `graph.outputs`
  tasks := tasks.push (fun () => checkOk "partition: duplicate ValueId in node inputs (add(x,x)) and graph.outputs across stages (0-ULP bit-exact)" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let sh : Shape4D := { n := 1, c := 4, h := 4, w := 8 }
    let ty := mkTy 4 4 8
    let inBytes := mkSurfaceBytes d 149

    -- 9a. `add(x, x)` crossing stage boundary: stage_1 must get exactly 1 input surface!
    let dupInProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "double", op := .pe (.binary .add false) none, inputs := #[2, 2], outputs := #[(3, ty)] },
          { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      outputNames := #["y_double"]
    }
    let (_, monoDupIn) ← compileAneProgram dupInProg .off true
    let monoDupInOuts ← simulateMonolithic monoDupIn #[inBytes]
    let partDupIn ← compilePartitionedAneProgram dupInProg (.stages 2) .off true
    if partDupIn.stages.size != 2 then
      throw s!"dup-in: expected 2 stages, got {partDupIn.stages.size}"
    let some diSt1 := partDupIn.stages[1]? | throw "dup-in: missing stage_1"
    if diSt1.startIdx != 2 then
      throw s!"dup-in: expected stage_1 to start at node 2 (add(x, x)), got {diSt1.startIdx}"
    if diSt1.inputRefs != #[.stageOutput 0 0] then
      throw s!"dup-in: expected 1 deduplicated inputRef [stage_0[0]], got {repr diSt1.inputRefs}"
    if diSt1.compiled.machine.inputSurfaces.size != 1 then
      throw s!"dup-in: expected 1 HWX input surface for stage_1, got {diSt1.compiled.machine.inputSurfaces.size}"
    validateChainJsonSchema "dup-in" partDupIn
    let partDupInOuts ← simulatePartitionedChain partDupIn #[inBytes]
    assertBitExactOutputs "dup-in" #[sh] partDupInOuts monoDupInOuts

    -- 9b. Duplicate `ValueId` in `prog.graph.outputs` (`outputs = #[4, 4]` and `outputs = #[2, 2, 4, 4]`)
    let dupOutTailProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
          { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4, 4]
      }
      outputNames := #["dup_a", "dup_b"]
    }
    let (_, monoDupTail) ← compileAneProgram dupOutTailProg .off true
    let monoDupTailOuts ← simulateMonolithic monoDupTail #[inBytes]
    let partDupTail ← compilePartitionedAneProgram dupOutTailProg (.stages 2) .off true
    if partDupTail.stages.size != 2 then
      throw s!"dup-out-tail: expected 2 stages, got {partDupTail.stages.size}"
    let some dtSt1 := partDupTail.stages[1]? | throw "dup-out-tail: missing stage_1"
    if dtSt1.outputs.size != 1 then
      throw s!"dup-out-tail: stage_1 must emit 1 deduplicated output, got {dtSt1.outputs.size}"
    if partDupTail.outputs.size != 2 ||
       partDupTail.outputs[0]!.stageIdx != 1 || partDupTail.outputs[0]!.outputIdx != 0 ||
       partDupTail.outputs[1]!.stageIdx != 1 || partDupTail.outputs[1]!.outputIdx != 0 then
      throw s!"dup-out-tail: unexpected chain outputs {repr partDupTail.outputs}"
    validateChainJsonSchema "dup-out-tail" partDupTail
    let partDupTailOuts ← simulatePartitionedChain partDupTail #[inBytes]
    assertBitExactOutputs "dup-out-tail" #[sh, sh] partDupTailOuts monoDupTailOuts

    let dupOutAcrossProg : AneProgram := {
      dupOutTailProg with
      graph := { dupOutTailProg.graph with outputs := #[2, 2, 4, 4] }
      outputNames := #["mid_a", "mid_b", "end_a", "end_b"]
    }
    let (_, monoDupAcross) ← compileAneProgram dupOutAcrossProg .off true
    let monoDupAcrossOuts ← simulateMonolithic monoDupAcross #[inBytes]
    let partDupAcross ← compilePartitionedAneProgram dupOutAcrossProg (.stages 2) .off true
    if partDupAcross.stages.size != 2 then
      throw s!"dup-out-across: expected 2 stages, got {partDupAcross.stages.size}"
    let some daSt0 := partDupAcross.stages[0]? | throw "dup-out-across: missing stage_0"
    let some daSt1 := partDupAcross.stages[1]? | throw "dup-out-across: missing stage_1"
    if daSt0.outputs.size != 1 || daSt1.outputs.size != 1 then
      throw s!"dup-out-across: expected 1 output per stage, got ({daSt0.outputs.size}, {daSt1.outputs.size})"
    if partDupAcross.outputs.size != 4 ||
       partDupAcross.outputs[0]!.stageIdx != 0 || partDupAcross.outputs[0]!.outputIdx != 0 ||
       partDupAcross.outputs[1]!.stageIdx != 0 || partDupAcross.outputs[1]!.outputIdx != 0 ||
       partDupAcross.outputs[2]!.stageIdx != 1 || partDupAcross.outputs[2]!.outputIdx != 0 ||
       partDupAcross.outputs[3]!.stageIdx != 1 || partDupAcross.outputs[3]!.outputIdx != 0 then
      throw s!"dup-out-across: unexpected chain outputs {repr partDupAcross.outputs}"
    validateChainJsonSchema "dup-out-across" partDupAcross
    let partDupAcrossOuts ← simulatePartitionedChain partDupAcross #[inBytes]
    assertBitExactOutputs "dup-out-across" #[sh, sh, sh, sh] partDupAcrossOuts monoDupAcrossOuts
  ))

  -- 10. Balanced & coalesced auto-partitioner:
  --     10a. Multi-block residual graph with tiny 1-channel bottleneck at the start of every block
  --          (mimicking LayerNorm's `reduce_mean` with large live residual input): must produce
  --          balanced stages with ZERO 1-task degenerate stages and 0-ULP bit-exact outputs.
  --     10b. Shrinking-spatial CNN pyramid (28 nodes, monotonically decreasing activation bytes
  --          from 16x16 down to 2x2) under maxTasks=15: must split into exact 2 balanced stages
  --          (instead of tail-peeling into 3-5 stages) and match monolithic at 0 ULP.
  tasks := tasks.push (fun () => checkOk "partition: balanced auto-partitioner & coalescing (zero 1-task stages, shrinking pyramid 2-stage, 0-ULP)" (do
    for tgt in #[Target.h16, Target.h17] do
      -- 10a. 4-block residual DAG (24 nodes total): each block starts with a tiny `16 -> 1`
      --      1x1 conv bottleneck while the wide `[1, 16, 4, 8]` residual stays live.
      let dWide : TensorDims := { c := 16, h := 4, w := 8 }
      let shWide : Shape4D := { n := 1, c := 16, h := 4, w := 8 }
      let tyWide := mkTy 16 4 8
      let tyTiny := mkTy 1 4 8
      let inWide := mkSurfaceBytes dWide 163
      let wSq := mkConvWeights 1 16 17
      let wEx := mkConvWeights 16 1 19
      let mut resNodes : Array (IRNode AneOp) := #[]
      let mut curVid : ValueId := 0
      let mut nextVid : ValueId := 1
      for blk in [:4] do
        let vTiny := nextVid; nextVid := nextVid + 1
        let vBack := nextVid; nextVid := nextVid + 1
        let vAct1 := nextVid; nextVid := nextVid + 1
        let vAct2 := nextVid; nextVid := nextVid + 1
        let vAct3 := nextVid; nextVid := nextVid + 1
        let vRes  := nextVid; nextVid := nextVid + 1
        resNodes := resNodes.push {
          name := s!"b{blk}_tiny"
          op := .neConv 1 1 1 1 .same .dense 16 1 (.fp16 wSq) none .none none (blk * 2 + 1) "conv1x1"
          inputs := #[curVid]
          outputs := #[(vTiny, tyTiny)]
        }
        resNodes := resNodes.push {
          name := s!"b{blk}_expand"
          op := .neConv 1 1 1 1 .same .dense 1 16 (.fp16 wEx) none .none none (blk * 2 + 2) "conv1x1"
          inputs := #[vTiny]
          outputs := #[(vBack, tyWide)]
        }
        resNodes := resNodes.push {
          name := s!"b{blk}_abs"
          op := .pe (.unary .abs) none
          inputs := #[vBack]
          outputs := #[(vAct1, tyWide)]
        }
        resNodes := resNodes.push {
          name := s!"b{blk}_relu"
          op := .neAct (.act .relu) none 0
          inputs := #[vAct1]
          outputs := #[(vAct2, tyWide)]
        }
        resNodes := resNodes.push {
          name := s!"b{blk}_sq"
          op := .pe (.unary .square) none
          inputs := #[vAct2]
          outputs := #[(vAct3, tyWide)]
        }
        resNodes := resNodes.push {
          name := s!"b{blk}_res"
          op := .pe (.binary .add false) none
          inputs := #[curVid, vAct3]
          outputs := #[(vRes, tyWide)]
        }
        curVid := vRes
      let resProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", tyWide)]
          nodes := resNodes
          outputs := #[curVid]
        }
        outputNames := #["y"]
      }
      let (_, monoRes) ← compileAneProgram resProg .off true
      let monoResOuts ← simulateMonolithic monoRes #[inWide]
      let partRes ← compilePartitionedAneProgramWithMaxTasks resProg .auto .off true (some 10)
      if partRes.stages.size > 4 then
        throw s!"{tgt.name}/bal-res: expected <= 4 stages for 24-node residual graph under maxTasks=10, got {partRes.stages.size}"
      for st in partRes.stages do
        if st.compiled.verifySummary.total < 2 then
          throw s!"{tgt.name}/bal-res: degenerate 1-task stage '{st.name}' with {st.compiled.verifySummary.total} tasks (stages={partRes.stages.size})"
      validateChainJsonSchema s!"{tgt.name}/bal-res" partRes
      let partResOuts ← simulatePartitionedChain partRes #[inWide]
      assertBitExactOutputs s!"{tgt.name}/bal-res" #[shWide] partResOuts monoResOuts
      let partRes13 ← compilePartitionedAneProgramWithMaxTasks resProg .auto .off true (some 13)
      if partRes13.stages.size != 2 then
        throw s!"{tgt.name}/bal-res-13: expected exact 2 stages for 4x6-node residual graph under maxTasks=13, got {partRes13.stages.size}"
      for st in partRes13.stages do
        if st.compiled.verifySummary.total < 10 then
          throw s!"{tgt.name}/bal-res-13: unbalanced stage '{st.name}' with {st.compiled.verifySummary.total} tasks"
      validateChainJsonSchema s!"{tgt.name}/bal-res-13" partRes13
      let partRes13Outs ← simulatePartitionedChain partRes13 #[inWide]
      assertBitExactOutputs s!"{tgt.name}/bal-res-13" #[shWide] partRes13Outs monoResOuts

      -- 10b. 28-node shrinking-spatial CNN pyramid: 16x16 (8 nodes) -> 8x8 (7 nodes) ->
      --      4x4 (7 nodes) -> 2x2 (6 nodes), under maxTasks=15 (minimum 2 stages).
      let dPyrIn : TensorDims := { c := 8, h := 16, w := 16 }
      let shPyrOut : Shape4D := { n := 1, c := 8, h := 2, w := 2 }
      let inPyr := mkSurfaceBytes dPyrIn 173
      let mut pyrNodes : Array (IRNode AneOp) := #[]
      let mut pCur : ValueId := 0
      let mut pNext : ValueId := 1
      let pyrStages : Array (Nat × Nat) := #[(16, 8), (8, 6), (4, 6), (2, 5)]
      for si in [:pyrStages.size] do
        let (hw, cnt) := pyrStages[si]!
        let ty := mkTy 8 hw hw
        if si > 0 then
          let vPool := pNext; pNext := pNext + 1
          pyrNodes := pyrNodes.push {
            name := s!"pool_{si}"
            op := .pe (.pool .max 2 2 2 2 .valid true) none
            inputs := #[pCur]
            outputs := #[(vPool, ty)]
          }
          pCur := vPool
        for k in [:cnt] do
          let vOut := pNext; pNext := pNext + 1
          let op : AneOp :=
            if k % 2 == 0 then .pe (.unary .abs) none
            else .neAct (.act .relu) none 0
          pyrNodes := pyrNodes.push {
            name := s!"s{si}_n{k}"
            op := op
            inputs := #[pCur]
            outputs := #[(vOut, ty)]
          }
          pCur := vOut
      let pyrProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 16 16)]
          nodes := pyrNodes
          outputs := #[pCur]
        }
        outputNames := #["y"]
      }
      let (_, monoPyr) ← compileAneProgram pyrProg .off true
      let monoPyrOuts ← simulateMonolithic monoPyr #[inPyr]
      let partPyr ← compilePartitionedAneProgramWithMaxTasks pyrProg .auto .off true (some 15)
      if partPyr.stages.size != 2 then
        throw s!"{tgt.name}/bal-pyr: expected exact 2 stages for 28-node pyramid under maxTasks=15, got {partPyr.stages.size}"
      for st in partPyr.stages do
        if st.compiled.verifySummary.total < 10 || st.compiled.verifySummary.total > 15 then
          throw s!"{tgt.name}/bal-pyr: unbalanced stage '{st.name}' with {st.compiled.verifySummary.total} tasks"
      validateChainJsonSchema s!"{tgt.name}/bal-pyr" partPyr
      let partPyrOuts ← simulatePartitionedChain partPyr #[inPyr]
      assertBitExactOutputs s!"{tgt.name}/bal-pyr" #[shPyrOut] partPyrOuts monoPyrOuts
  ))

  runTasks parallel tasks

end PartitionTests
