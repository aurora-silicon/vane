module

public import Vane.Binary
public import Vane.Float16
public import Vane.TaskStream
public import Vane.Hwx
public import Vane.Sections
public import Vane.Register
public import Vane.Reach
public import Vane.Alloc
public import Vane.Tiling
public import Vane.Quant
public import Vane.Program
public import Vane.Verify
public import Vane.Pe
public import Vane.Lut
public import Vane.Pool
public import Vane.Conv
public import Vane.Conv1x1
public import Vane.Conv3x3
public import Vane.View
public import Vane.Matmul
public import Vane.Graph
public import Vane.IR.Ops
public import Vane.IR.Graph
public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Rewrite
public import Vane.IR.Passes.DCE
public import Vane.IR.Passes.ViewSimplify
public import Vane.IR.Passes.Quantize
public import Vane.IR.Passes.ConstFold
public import Vane.IR.Passes.HighFuse
public import Vane.IR.Passes.Decompose
public import Vane.IR.Passes.CoreFuse
public import Vane.IR.Pipeline
public import Vane.IR.ToGraph
public import Vane.Frontend.SafeTensors
public import Vane.Frontend.Onnx
public import Vane.Frontend.Lower

@[expose] public section

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.Conv1x1
open Vane.Conv3x3
open Vane.View
open Vane.Matmul
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

structure TestResult where
  name : String
  passed : Bool
  detail : String

def checkOk {α : Type} (name : String) (res : Except String α) : TestResult :=
  match res with
  | .ok _ => { name := name, passed := true, detail := "ok" }
  | .error e => { name := name, passed := false, detail := s!"unexpected error: {e}" }

def checkErr {α : Type} (name : String) (res : Except String α) (needle : String := "") : TestResult :=
  match res with
  | .ok _ => { name := name, passed := false, detail := "expected error, but succeeded" }
  | .error e =>
    if needle.isEmpty || (e.splitOn needle).length > 1 then
      { name := name, passed := true, detail := s!"rejected as expected: {e}" }
    else
      { name := name, passed := false, detail := s!"error '{e}' did not mention '{needle}'" }

/-- Run independent pure test thunks concurrently on Lean's bounded worker thread pool,
    awaiting results in exact array order for 100% deterministic stdout. -/
def runTasksParallel (tasks : Array (Unit → TestResult)) : IO (Array TestResult) := do
  let mut handles : Array (Task TestResult) := Array.emptyWithCapacity tasks.size
  for f in tasks do
    handles := handles.push (Task.spawn (prio := .default) f)
  let mut results : Array TestResult := Array.emptyWithCapacity handles.size
  for h in handles do
    results := results.push (← IO.wait h)
  return results

/-- Run independent IO test suites concurrently on Lean's bounded worker thread pool,
    awaiting and flattening results in exact suite order for 100% deterministic stdout. -/
def runSuitesParallel (suites : Array (Unit → IO (Array TestResult))) : IO (Array TestResult) := do
  let mut handles : Array (Task (Except IO.Error (Array TestResult))) :=
    Array.emptyWithCapacity suites.size
  for suite in suites do
    handles := handles.push (← IO.asTask (prio := .default) (suite ()))
  let mut results : Array TestResult := #[]
  for h in handles do
    match ← IO.wait h with
    | .ok rs => results := results ++ rs
    | .error e => throw e
  return results

/-- Run independent pure test thunks in parallel (default) or sequentially (`--sequential`). -/
def runTasks (parallel : Bool) (tasks : Array (Unit → TestResult)) : IO (Array TestResult) :=
  if parallel then runTasksParallel tasks else pure (tasks.map (· ()))

/-- Run independent IO test suites in parallel (default) or sequentially (`--sequential`). -/
def runSuites (parallel : Bool) (suites : Array (Unit → IO (Array TestResult))) : IO (Array TestResult) := do
  if parallel then
    runSuitesParallel suites
  else
    let mut results : Array TestResult := #[]
    for suite in suites do
      results := results ++ (← suite ())
    return results

/-- Run independent pure sub-checks inside a single test concurrently on Lean's bounded worker pool
    (or sequentially when `parallel := false`), returning the first error in exact array order. -/
def runChecks (parallel : Bool) (checks : Array (Unit → Except String Unit)) : Except String Unit :=
  if parallel then
    let handles := checks.map (fun f => Task.spawn (prio := .default) f)
    handles.foldl (init := .ok ()) fun acc h => do
      acc
      h.get
  else
    checks.foldl (init := .ok ()) fun acc f => do
      acc
      f ()

/-- Run independent pure sub-checks concurrently on Lean's bounded worker pool,
    returning the first error in exact array order. -/
def runChecksParallel (checks : Array (Unit → Except String Unit)) : Except String Unit :=
  runChecks true checks

/-- Spawn a shared baseline fixture on Lean's bounded worker pool (or compute synchronously if sequential). -/
def spawnFixture {α : Type} (parallel : Bool) (label : String) (f : Unit → Except String α) :
    IO (Task (Except IO.Error α)) :=
  let act : IO α :=
    match f () with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"{label} setup failed: {e}")
  if parallel then
    IO.asTask (prio := .default) act
  else do
    let v ← act
    pure (Task.pure (.ok v))

def awaitFixture {α : Type} (h : Task (Except IO.Error α)) : IO α := do
  match ← IO.wait h with
  | .ok v => pure v
  | .error e => throw e


def unwrap {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{label} setup failed: {e}")

-- Helper: synthesize deterministic tagged 16-bit weight & bias buffers for testing
def mkTaggedWeights (cout cin : Nat) : ByteArray := Id.run do
  let mut bs := ByteArray.empty
  for o in [:cout] do
    for c in [:cin] do
      let tag : UInt16 := ((o * 257 + c * 17 + 1) % 65535).toUInt16
      bs := pushU16LE bs tag
  return bs

def mkTaggedBias (cout : Nat) : ByteArray := Id.run do
  let mut bs := ByteArray.empty
  for o in [:cout] do
    let tag : UInt16 := (0x8000 + ((o * 13 + 5) % 0x7fff)).toUInt16
    bs := pushU16LE bs tag
  return bs

-- Helper: locate a register's payload file offset inside a compiled single-task HWX
def findRegFileOffset (hwx : ByteArray) (info : HwxInfo) (regByteAddr : Nat) : Except String Nat := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target textBytes
  let some task := tasks[0]?
    | throw "no task in HWX"
  let some w := task.writes.find? (fun wr => wr.byteAddr == regByteAddr)
    | throw s!"register {toHex regByteAddr} not found in task 0"
  pure (info.textSection.offset.toNat + w.payloadOffset)

-- Helper: tamper a single register payload word in a compiled HWX and re-run validateHwx + verifyHwxTasks
def tamperRegAndVerify (compiled : CompiledConv1x1) (regByteAddr : Nat) (newVal : UInt32) : Except String Unit := do
  let fOff ← findRegFileOffset compiled.hwx compiled.info regByteAddr
  let badHwx ← putU32LE compiled.hwx fOff newVal
  let info ← validateHwx badHwx
  let _ ← verifyConvHwxTasks badHwx info (requireConvTask := true)
  pure ()

-- Helper: tamper a single register payload word in a compiled 3x3 HWX and verify with unified verifier
def tamperReg3x3AndVerify (compiled : CompiledConv3x3) (regByteAddr : Nat) (newVal : UInt32) : Except String Unit := do
  let fOff ← findRegFileOffset compiled.hwx compiled.info regByteAddr
  let badHwx ← putU32LE compiled.hwx fOff newVal
  let info ← validateHwx badHwx
  let _ ← verifyConvHwxTasks badHwx info (requireConvTask := true)
  pure ()

-- Helper: synthesize deterministic tagged 3x3 fp16 weights (`cout * cinW * 9` halfwords)
def mkTaggedWeights3x3 (cout cinW : Nat) (withZeros : Bool := false) : ByteArray := Id.run do
  let mut bs := ByteArray.empty
  let mut idx := 0
  for o in [:cout] do
    for ci in [:cinW] do
      for tp in [:9] do
        let tag : UInt16 :=
          if withZeros && idx % 5 == 0 then 0x0000
          else if withZeros && idx % 7 == 0 then 0x8000
          else
            -- Non-zero fp16-safe value (avoid 0x0000 and 0x8000)
            let raw := ((o * 257 + ci * 31 + tp * 13 + 1) % 0x3bff) + 1
            raw.toUInt16
        bs := pushU16LE bs tag
        idx := idx + 1
  return bs

def mkM5aW1x1 (cin cout seed : Nat) : ByteArray :=
  Vane.Graph.u16ArrayToBytes (Array.ofFn (n := cout * cin) fun i =>
    if (i.val + seed) % 3 == 0 then 0x3400 else 0x3800)

def mkM5aW3x3 (cin cout : Nat) (isDw : Bool) : ByteArray :=
  let cinW := if isDw then 1 else cin
  Vane.Graph.u16ArrayToBytes (Array.ofFn (n := cout * cinW * 9) fun i =>
    if i.val % 5 == 0 then 0x3800 else 0x3000)

def mkM5aBias (cout : Nat) : ByteArray :=
  Vane.Graph.u16ArrayToBytes (Array.replicate cout (0x3400 : UInt16))

def verifyM5aGraph (g : Vane.Graph.CompiledGraph) (expTasks : Nat) : Except String TaskVerifySummary := do
  let info ← validateHwx g.hwx
  validateSectionsWithInfo info g.sections
  let s ← verifyHwxTasksSummary g.hwx info (requireKnownTask := true)
  if s.total != expTasks then
    throw s!"expected {expTasks} verified tasks, got {s.total}"
  pure s

def findM5aTaskRegOffset (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) : Except String Nat := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target textBytes
  let some task := tasks[taskIdx]?
    | throw s!"missing task {taskIdx} (only {tasks.size} tasks)"
  match task.writes.find? (fun w => w.byteAddr == regAddr) with
  | some w => pure (info.textSection.offset.toNat + w.payloadOffset)
  | none => throw s!"task {taskIdx} does not write register {toHex regAddr}"

def tamperM5aTaskReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) (newVal : UInt32) :
    Except String Unit := do
  let fileOff ← findM5aTaskRegOffset hwx info taskIdx regAddr
  let badHwx ← putU32LE hwx fileOff newVal
  let badInfo ← validateHwx badHwx
  let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
  pure ()

/-- Re-validate an emitted program from its raw bytes (header, LOAD sections, static
    verifier) and check the verified task kinds. -/
def matrixVerify (tgt : Target) (hwx : ByteArray) (secs : LoadSections)
    (expected : TaskVerifySummary) : Except String Unit := do
  let info ← validateHwx hwx
  if info.target != tgt then
    throw s!"HWX target {info.target.name} != {tgt.name}"
  validateSectionsWithInfo info secs
  validateSections hwx secs
  let s ← verifyHwxTasksSummary hwx info (requireKnownTask := true)
  if s != expected then
    throw s!"verifier summary {repr s} != expected {repr expected}"

/-- Cross-target smoke matrix: representative programs compiled and independently
    verified for every target in `Target.all`, plus a tamper rejection per target. -/

def rebuildTaskWithExtraWrites
    (t : DecodedTask) (totalTasks : Nat) (extraPlain : Array RegWrite) : Except String TaskDesc := do
  let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut kRelocs : Array TaskReloc := #[]
  let mut i := 0
  while i < t.writes.size do
    let w := t.writes[i]!
    match w.barSlot with
    | none =>
      plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot && t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
        let bIdx := bars.size
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
        if w.byteAddr == regKernelBaseLo then
          kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  pure {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    plainWrites := plain ++ extraPlain
    barWrites := bars
    kernelRelocs := kRelocs
  }


def pbVI (name : String) (dims : Array Int) (symBatch : Bool := false) : ProtoBuilder := Id.run do
  let mut sh := ProtoBuilder.empty
  for i in [:dims.size] do
    let mut db := ProtoBuilder.empty
    if i == 0 && symBatch then
      db := db.writeString 2 "batch"
    else
      db := db.writeInt64 1 dims[i]!
    sh := sh.writeMessage 1 db
  let tt := (ProtoBuilder.empty.writeInt64 1 onnxFloat).writeMessage 2 sh
  let tp := ProtoBuilder.empty.writeMessage 1 tt
  return (ProtoBuilder.empty.writeString 1 name).writeMessage 2 tp

def pbF32Tensor (name : String) (dims : Array Int) (vals : Array Float) (useRaw : Bool := false) : ProtoBuilder := Id.run do
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat
  tb := tb.writePackedInt64 1 dims
  if useRaw then
    let mut raw := ByteArray.emptyWithCapacity (4 * vals.size)
    for v in vals do
      raw := pushU32LE raw (floatToF32Bits v)
    tb := tb.writeBytes 9 raw
  else
    tb := tb.writePackedFloat32 4 vals
  return tb

def pbI64Tensor (name : String) (dims : Array Int) (vals : Array Int) : ProtoBuilder :=
  (((ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxInt64).writePackedInt64 1 dims).writePackedInt64 7 vals

def pbF16Int32Tensor (name : String) (dims : Array Int) (vals : Array UInt16) : ProtoBuilder :=
  (((ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat16).writePackedInt64 1 dims).writePackedInt32 5
    (vals.map fun u => (u.toNat : Int))

def pbExternalTensor (name : String) (dims : Array Int) : ProtoBuilder :=
  (((ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat).writePackedInt64 1 dims).writeInt64 14 onnxDataExternal

def pbAttrInt (name : String) (v : Int) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writeInt64 3 v).writeInt64 20 attrInt

def pbAttrInts (name : String) (vals : Array Int) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writePackedInt64 8 vals).writeInt64 20 attrInts

def pbAttrFloat (name : String) (v : Float) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writeFloat32 2 v).writeInt64 20 attrFloat

def pbAttrString (name : String) (s : String) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writeString 4 s).writeInt64 20 attrString

def pbAttrTensor (name : String) (tb : ProtoBuilder) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writeMessage 5 tb).writeInt64 20 attrTensor

def pbNode (op name : String) (ins outs : Array String) (attrs : Array ProtoBuilder := #[]) : ProtoBuilder := Id.run do
  let mut nb := (ProtoBuilder.empty.writeString 4 op).writeString 3 name
  for s in ins do nb := nb.writeString 1 s
  for s in outs do nb := nb.writeString 2 s
  for a in attrs do nb := nb.writeMessage 5 a
  return nb

def pbWrapModel (opset : Int) (gb : ProtoBuilder) : ByteArray :=
  let op := (ProtoBuilder.empty.writeString 1 "").writeInt64 2 opset
  let mb := ((ProtoBuilder.empty.writeInt64 1 9).writeMessage 8 op).writeMessage 7 gb
  mb.bytes

def pbGraph (name : String) (inputs outputs : Array ProtoBuilder)
    (inits nodes : Array ProtoBuilder) : ProtoBuilder := Id.run do
  let mut gb := ProtoBuilder.empty.writeString 2 name
  for vi in inputs do gb := gb.writeMessage 11 vi
  for vi in outputs do gb := gb.writeMessage 12 vi
  for t in inits do gb := gb.writeMessage 5 t
  for nd in nodes do gb := gb.writeMessage 1 nd
  return gb

def mkF32Bytes (vals : Array Float) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (4 * vals.size)
  for v in vals do
    bs := pushU32LE bs (floatToF32Bits v)
  return bs

def mkF16Bytes (vals : Array Float) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * vals.size)
  for v in vals do
    bs := pushU16LE bs (floatToF16 v)
  return bs

def mkBF16Bytes (vals : Array Float) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * vals.size)
  for v in vals do
    let u32 := floatToF32Bits v
    bs := pushU16LE bs ((u32 >>> 16) &&& 0xffff).toUInt16
  return bs

def mkF64Bytes (vals : Array Float) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (8 * vals.size)
  for v in vals do
    bs := pushU64LE bs v.toBits
  return bs

def mkI64Bytes (vals : Array Int) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (8 * vals.size)
  for v in vals do
    bs := pushU64LE bs (int64ToU64 v)
  return bs

def mkI32Bytes (vals : Array Int) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (4 * vals.size)
  for v in vals do
    bs := pushU32LE bs (int32ToU32 v)
  return bs

def mkDetF32 (count : Nat) (scale : Float := 0.05) : Array Float :=
  Array.ofFn (n := count) fun i =>
    let k := (i.val % 7 : Nat)
    (Float.ofNat k - 3.0) * scale

def verifyCompiledOnnx (co : CompiledOnnx) : Except String TaskVerifySummary := do
  validateSections co.compiled.hwx co.compiled.sections
  let s ← verifyHwxTasksSummary co.compiled.hwx co.compiled.info (requireKnownTask := true)
  if s.total != co.compiled.taskCount then
    throw s!"verified task count {s.total} != compiled taskCount {co.compiled.taskCount}"
  pure s
