module

public import Vane.Frontend.Lower
import Vane.Backend.MemoryPlan
import Lean.Data.Json.Printer

public section

open Lean (Json)
open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

-- ============================================================================
-- Test-Only Low-Level Helpers (moved from Vane/ to keep production dead-code free)
-- ============================================================================

/-- Every supported target, in a fixed order, for cross-target smoke matrix tests. -/
def allTargets : List Target := [.h16, .h17]

/-- Construct a task with a standard 9-word zeroed header (word 8 low 2 bits = 0). -/
def taskMk9 (records : Array RegRecord) (header : Array UInt32 := Array.replicate 9 0)
    (leadingZeroBlocks : Nat := 0) : Vane.TaskStream.Task :=
  { header := header, records := records, leadingZeroBlocks := leadingZeroBlocks }

/-- Construct a task with a 10-word header (word 8 low 2 bits forced to 3). -/
def taskMk10 (records : Array RegRecord) (header : Array UInt32 := (Array.replicate 10 0).set! 8 3)
    (leadingZeroBlocks : Nat := 0) : Vane.TaskStream.Task :=
  { header := header, records := records, leadingZeroBlocks := leadingZeroBlocks }

/-- Create a tightly packed fp16 surface specification for `(n, channels, height, width)`. -/
def surfaceSpecPacked (shortName symbolName : String) (direction : SurfaceDirection)
    (n channels height width : UInt32) : SurfaceSpec :=
  let rowStride : UInt64 := width.toUInt64 * 2
  let planeStride : UInt64 := height.toUInt64 * rowStride
  let batchStride : UInt64 := channels.toUInt64 * planeStride
  {
    shortName := shortName
    symbolName := symbolName
    direction := direction
    n := n
    channels := channels
    height := height
    width := width
    rowStride := rowStride
    planeStride := planeStride
    batchStride := batchStride
  }

/-- Write a single byte at `off` into `bs`. -/
def putU8 (bs : ByteArray) (off : Nat) (v : UInt8) : Except String ByteArray := do
  if off >= bs.size then
    throw s!"putU8 out of bounds: offset {off} >= size {bs.size}"
  pure (bs.set! off v)

/-- Write a little-endian `UInt16` at `off` into `bs`. -/
def putU16LE (bs : ByteArray) (off : Nat) (v : UInt16) : Except String ByteArray := do
  if off + 2 > bs.size then
    throw s!"putU16LE out of bounds: offset {off}, size {bs.size}"
  let bs := bs.set! off (v &&& 0xff).toUInt8
  let bs := bs.set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8
  pure bs

/-- Return `true` iff `h` is an IEEE-754 binary16 NaN. -/
def f16IsNaN (h : UInt16) : Bool :=
  (h &&& 0x7c00) == 0x7c00 && (h &&& 0x03ff) != 0

/-- Next smaller IEEE-754 binary16 bit pattern strictly below `b` (saturating at `-inf`). -/
def prevF16 (b : UInt16) : UInt16 :=
  if (b &&& 0x7fff) == 0 then
    f16NegMinSubnormal
  else if (b &&& 0x8000) == 0 then
    b - 1
  else if b >= f16NegInf then
    f16NegInf
  else
    b + 1

/-- Next larger IEEE-754 binary16 bit pattern strictly above `b` (saturating at `+inf`). -/
def nextF16 (b : UInt16) : UInt16 :=
  if (b &&& 0x7fff) == 0 then
    f16MinSubnormal
  else if (b &&& 0x8000) != 0 then
    b - 1
  else if b >= f16PosInf then
    f16PosInf
  else
    b + 1

/-- Validate all four host-built LOAD sections against raw HWX bytes. -/
def validateSections (hwxBytes : ByteArray) (secs : LoadSections) : Except String Unit := do
  let info ← validateHwx hwxBytes
  validateSectionsWithInfo info secs

/-- Compatibility test helper verifying all recognized tasks decoded from a validated HWX binary. -/
def verifyConvHwxTasks (hwxBytes : ByteArray) (info : HwxInfo) (requireConvTask : Bool := true) :
    Except String Nat :=
  verifyHwxTasks hwxBytes info (requireKnownTask := requireConvTask)

/-- Convert an `Array UInt16` of fp16 bit patterns into little-endian bytes. -/
def u16ArrayToBytes (arr : Array UInt16) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * arr.size)
  for w in arr do
    bs := pushU16LE bs w
  return bs

/-- Choose the smallest `s ∈ [0, 15]` such that `max_o(|bias[o] / scale[o]|) / 2^s < 32768`. -/
def computeBiasShift (scales : Array Float) (biases : Array Float) : Nat := Id.run do
  if biases.isEmpty || scales.isEmpty then
    return 0
  let mut maxRatio : Float := 0.0
  for o in [:biases.size] do
    let s := if scales.size == 1 then scales[0]! else scales[o]!
    if s > 0.0 then
      let ratio := Float.abs (biases[o]! / s)
      if ratio > maxRatio then
        maxRatio := ratio
  for shift in [:maxQuantBiasShift + 1] do
    if ldexp maxRatio (-(shift : Int)) < 32768.0 then
      return shift
  return maxQuantBiasShift

/-- Flattened 16-entry stride-2 3x3 tap-slot list in hardware `(p, q, row, col)` phase order. -/
def stride2TapSlots : Array (Option Nat) := #[
  some 0, some 2,
  some 6, some 8,
  some 1, none,
  some 7, none,
  some 3, some 5,
  none, none,
  some 4, none,
  none, none
]

/-- Encode a slot stream (`Array (Option UInt16)`) into the zero-skipping sparse binary format. -/
def encodeSparseStream (slots : Array (Option UInt16)) : Except String ByteArray :=
  appendSparseStream ByteArray.empty slots

/-- Decode a zero-skipping sparse stream starting at `offset` in `bs`. -/
def decodeSparseStream (bs : ByteArray) (offset : Nat := 0) : Except String (Array UInt16 × Nat) := do
  if offset + 3 > bs.size then
    throw s!"sparse stream truncated at u24 length header (offset={offset}, size={bs.size})"
  let b0 := (← readU8 bs offset).toNat
  let b1 := (← readU8 bs (offset + 1)).toNat
  let b2 := (← readU8 bs (offset + 2)).toNat
  let bodyBytes := b0 ||| (b1 <<< 8) ||| (b2 <<< 16)
  if bodyBytes % 2 != 0 then
    throw s!"sparse stream body length {bodyBytes} is not a multiple of 2"
  let bodyEnd := offset + 3 + bodyBytes
  if bodyEnd > bs.size then
    throw s!"sparse stream body [{offset + 3}, {bodyEnd}) exceeds buffer size {bs.size}"
  let mut decoded : Array UInt16 := #[]
  let mut pos := offset + 3
  while pos < bodyEnd do
    let mask ← readU16LE bs pos
    pos := pos + 2
    for i in [:16] do
      if ((mask.toNat >>> i) &&& 1) == 1 then
        if pos + 2 > bodyEnd then
          throw s!"sparse stream truncated inside 16-slot vector at offset {pos} (bodyEnd={bodyEnd})"
        let w ← readU16LE bs pos
        pos := pos + 2
        decoded := decoded.push w
      else
        decoded := decoded.push 0
  pure (decoded, 3 + bodyBytes)

def kernelStageH17DynBit : UInt32 := (1 : UInt32) <<< 10
def cfgBitHandoffNe : UInt32 := (1 : UInt32) <<< 2
def cfgBitHandoffPe : UInt32 := (1 : UInt32) <<< 3

def encodeTaskHeader9Multi
    (target : Target) (taskId taskWords ene : Nat) (isFirst isLast : Bool)
    (liveL2Mask : UInt32 := 0) (header4Override : Option UInt32 := none) : Except String (Array UInt32) :=
  encodeTaskHeaderMulti target taskId taskWords ene isFirst isLast liveL2Mask header4Override none

def encodeTaskHeader9Ex (taskId taskWords ene : Nat) (header4 : UInt32 := taskHeaderWord4Const) :
    Except String (Array UInt32) :=
  encodeTaskHeader9Multi .h17 taskId taskWords ene true true 0 (some header4)

def encodeTaskHeader9 (taskId taskWords logNE : Nat) : Except String (Array UInt32) := do
  if logNE > 4 then
    throw s!"task header: logNE {logNE} exceeds maximum 4"
  encodeTaskHeader9Ex taskId taskWords (logNE + 1) taskHeaderWord4Const

-- Test shims for Conv1x1Shape / Conv3x3Shape forwarding to unified ConvSpec functions
def srcPx (sh : Conv1x1Shape) (t : Tiling) : Nat := srcPxConv sh.toConvSpec t
def chsBytes (sh : Conv1x1Shape) (t : Tiling) : Nat := chsBytesConv sh.toConvSpec t
def dchsBytes (sh : Conv1x1Shape) (t : Tiling) : Nat := dchsBytesConv sh.toConvSpec t
def srcRowStride (sh : Conv1x1Shape) (t : Tiling) : Nat := srcRowStrideConv sh.toConvSpec t
def resRowStride (sh : Conv1x1Shape) (t : Tiling) : Nat := resRowStrideConv sh.toConvSpec t
def isDirect (target : Target) (sh : Conv1x1Shape) (t : Tiling) : Bool := isDirectConv target sh.toConvSpec t
def srcL2Bytes (sh : Conv1x1Shape) (t : Tiling) : Nat := srcL2BytesConv sh.toConvSpec t
def resL2Bytes (target : Target) (sh : Conv1x1Shape) (t : Tiling) : Nat := resL2BytesConv target sh.toConvSpec t
def validateShape (sh : Conv1x1Shape) : Except String Unit := validateConvShape sh.toConvSpec
def validateTiling (target : Target) (sh : Conv1x1Shape) (t : Tiling) : Except String Unit :=
  validateConvTiling target sh.toConvSpec t

def groupOutputBlocks3x3 (sh : Conv3x3Shape) (t : Tiling) (g : Nat) : Array (Nat × Nat) :=
  groupOutputBlocksConv sh.toConvSpec t g
def maxBlockSlots3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := maxBlockSlotsConv sh.toConvSpec t
def srcPx3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := srcPxConv sh.toConvSpec t
def chsBytes3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := chsBytesConv sh.toConvSpec t
def srcRowStride3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := srcRowStrideConv sh.toConvSpec t
def inRows3x3 (sh : Conv3x3Shape) (th : Nat) : Nat := inRowsConv sh.toConvSpec th
def isDirect3x3 (target : Target) (sh : Conv3x3Shape) (t : Tiling) : Bool := isDirectConv target sh.toConvSpec t
def dchsBytes3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := dchsBytesConv sh.toConvSpec t
def resRowStride3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := resRowStrideConv sh.toConvSpec t
def srcL2Bytes3x3 (sh : Conv3x3Shape) (t : Tiling) : Nat := srcL2BytesConv sh.toConvSpec t
def resL2Bytes3x3 (target : Target) (sh : Conv3x3Shape) (t : Tiling) : Nat := resL2BytesConv target sh.toConvSpec t
def validateConv3x3Shape (sh : Conv3x3Shape) : Except String Unit := validateConvShape sh.toConvSpec
def validateConv3x3Tiling (target : Target) (sh : Conv3x3Shape) (t : Tiling) : Except String Unit :=
  validateConvTiling target sh.toConvSpec t

def packKernelChunks (target : Target) (shape : Conv1x1Shape) (tiling : Tiling)
    (weights : ByteArray) (bias : Option ByteArray)
    (lutPayload? : Option Vane.Lut.LutPayload := none) : Except String PackedKernel :=
  packConvKernelChunks target shape.toConvSpec tiling weights bias lutPayload?

def computeWide3x3 (target : Target) (sh : Conv3x3Shape) (t : Tiling) : Bool :=
  computeWide3x3Conv target sh.toConvSpec t

-- Test-only SafeTensors & ONNX ProtoBuilder helpers
def int64ToU64 (v : Int) : UInt64 :=
  (v.emod ((1 : Nat) <<< 64 : Int)).toNat.toUInt64

def safeTensorsToBool (sf : SafeTensorsFile) (name : String) : Except String (Array Bool) := do
  let some info := sf.find? name
    | throw s!"safetensors: tensor '{name}' not found"
  if info.dtype != "BOOL" then
    throw s!"safetensors tensor '{name}': dtype '{info.dtype}' is not BOOL"
  let raw ← sf.rawBytes name
  let mut out : Array Bool := Array.mkEmpty raw.size
  for i in [:raw.size] do
    let b ← readU8 raw i
    out := out.push (b != 0)
  pure out

def writeSafeTensors (tensors : Array SafeTensorWrite) (metadata : Array (String × String) := #[]) :
    Except String ByteArray := do
  let sorted := tensors.qsort fun a b => a.name < b.name
  let mut seen : Array String := #[]
  let mut dataBuf := ByteArray.empty
  let mut headerFields : List (String × Json) := []
  if !metadata.isEmpty then
    let sortedMeta := metadata.qsort fun a b => a.1 < b.1
    let metaFields := sortedMeta.toList.map fun (k, v) => (k, Json.str v)
    headerFields := headerFields ++ [("__metadata__", Json.mkObj metaFields)]
  for t in sorted do
    if t.name.isEmpty then
      throw "safetensors write: empty tensor name"
    if t.name == "__metadata__" then
      throw "safetensors write: tensor name cannot be __metadata__"
    if seen.contains t.name then
      throw s!"safetensors write: duplicate tensor name '{t.name}'"
    seen := seen.push t.name
    let some elemBytes := dtypeBytes? t.dtype
      | throw s!"safetensors write: unsupported dtype '{t.dtype}' for '{t.name}'"
    let numElems ← shapeProductChecked t.shape s!"safetensors write '{t.name}'"
    let wantBytes := numElems * elemBytes
    if wantBytes > maxU64Nat then
      throw s!"safetensors write '{t.name}': byte size overflow"
    if t.data.size != wantBytes then
      throw s!"safetensors write '{t.name}': data length {t.data.size} != expected {wantBytes}"
    let beginOff := dataBuf.size
    dataBuf := dataBuf ++ t.data
    let endOff := dataBuf.size
    let shapeJson := Json.arr (t.shape.map fun (d : Nat) => Json.num d)
    let offsJson := Json.arr #[Json.num beginOff, Json.num endOff]
    let entryJson := Json.mkObj [
      ("dtype", Json.str t.dtype),
      ("shape", shapeJson),
      ("data_offsets", offsJson)
    ]
    headerFields := headerFields ++ [(t.name, entryJson)]
  let headerStr := (Json.mkObj headerFields).compress
  let headerBytes := headerStr.toUTF8
  if headerBytes.size == 0 || headerBytes.size > maxHeaderBytes then
    throw s!"safetensors write: header size {headerBytes.size} out of bounds (1..{maxHeaderBytes})"
  let headerLenU64 ← natToU64Checked headerBytes.size "safetensors header_len"
  let mut out := ByteArray.emptyWithCapacity (8 + headerBytes.size + dataBuf.size)
  out := pushU64LE out headerLenU64
  out := out ++ headerBytes
  out := out ++ dataBuf
  pure out

def attrFloat  : Nat := 1
def attrInt    : Nat := 2
def attrString : Nat := 3
def attrTensor : Nat := 4
def attrInts   : Nat := 7

structure ProtoBuilder where
  buf : ByteArray := ByteArray.empty
  deriving BEq, Inhabited

namespace ProtoBuilder

def empty : ProtoBuilder := { buf := ByteArray.empty }

def appendVarint (b : ProtoBuilder) (v0 : UInt64) : ProtoBuilder := Id.run do
  let mut out := b.buf
  let mut v := v0
  for _ in [:10] do
    if v < 0x80 then
      out := out.push v.toUInt8
      return { buf := out }
    out := out.push ((v &&& 0x7f).toUInt8 ||| 0x80)
    v := v >>> 7
  return { buf := out }

def appendTag (b : ProtoBuilder) (fieldNum : Nat) (wireType : UInt8) : ProtoBuilder :=
  b.appendVarint ((fieldNum.toUInt64 <<< 3) ||| wireType.toUInt64)

def writeVarint (b : ProtoBuilder) (fieldNum : Nat) (v : UInt64) : ProtoBuilder :=
  (b.appendTag fieldNum wireVarint).appendVarint v

def writeInt64 (b : ProtoBuilder) (fieldNum : Nat) (v : Int) : ProtoBuilder :=
  b.writeVarint fieldNum (int64ToU64 v)

def writeFloat32 (b : ProtoBuilder) (fieldNum : Nat) (v : Float) : ProtoBuilder :=
  let b1 := b.appendTag fieldNum wireFixed32
  { buf := pushU32LE b1.buf (floatToF32Bits v) }

def writeFloat64 (b : ProtoBuilder) (fieldNum : Nat) (v : Float) : ProtoBuilder :=
  let b1 := b.appendTag fieldNum wireFixed64
  { buf := pushU64LE b1.buf v.toBits }

def writeBytes (b : ProtoBuilder) (fieldNum : Nat) (data : ByteArray) : ProtoBuilder :=
  let b1 := (b.appendTag fieldNum wireBytes).appendVarint data.size.toUInt64
  { buf := b1.buf ++ data }

def writeString (b : ProtoBuilder) (fieldNum : Nat) (s : String) : ProtoBuilder :=
  b.writeBytes fieldNum s.toUTF8

def writeMessage (b : ProtoBuilder) (fieldNum : Nat) (sub : ProtoBuilder) : ProtoBuilder :=
  b.writeBytes fieldNum sub.buf

def writePackedInt64 (b : ProtoBuilder) (fieldNum : Nat) (vals : Array Int) : ProtoBuilder :=
  let sub := vals.foldl (fun acc v => acc.appendVarint (int64ToU64 v)) ProtoBuilder.empty
  b.writeBytes fieldNum sub.buf

def writePackedInt32 (b : ProtoBuilder) (fieldNum : Nat) (vals : Array Int) : ProtoBuilder :=
  let sub := vals.foldl (fun acc v => acc.appendVarint (int64ToU64 v)) ProtoBuilder.empty
  b.writeBytes fieldNum sub.buf

def writePackedFloat32 (b : ProtoBuilder) (fieldNum : Nat) (vals : Array Float) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity (4 * vals.size)
  for v in vals do
    raw := pushU32LE raw (floatToF32Bits v)
  return b.writeBytes fieldNum raw

def writePackedFloat64 (b : ProtoBuilder) (fieldNum : Nat) (vals : Array Float) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity (8 * vals.size)
  for v in vals do
    raw := pushU64LE raw v.toBits
  return b.writeBytes fieldNum raw

def bytes (b : ProtoBuilder) : ByteArray :=
  b.buf

end ProtoBuilder

-- ============================================================================
-- Test Result & Parallel Runner Infrastructure
-- ============================================================================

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

-- ============================================================================
-- Live Verified-Pipeline Compilation Wrappers for Unit Tests
-- ============================================================================

structure CompiledConv where
  target : Target
  shape : ConvSpec
  tiling : Tiling
  sparse : Bool
  wide3x3 : Bool
  hasBias : Bool
  relu : Bool
  activation : ConvActivation := .none
  lutBytes : Option ByteArray := none
  direct : Bool
  l2UseBytes : Nat
  kernelBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

structure CompiledConv1x1 where
  target : Target
  shape : Conv1x1Shape
  tiling : Tiling
  slices : Array Nat := #[0]
  hasBias : Bool
  relu : Bool
  activation : ConvActivation := .none
  lutBytes : Option ByteArray := none
  direct : Bool
  l2UseBytes : Nat
  kernelBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

structure CompiledConv3x3 where
  target : Target
  shape : Conv3x3Shape
  tiling : Tiling
  sparse : Bool
  wide3x3 : Bool
  hasBias : Bool
  relu : Bool
  activation : ConvActivation := .none
  lutBytes : Option ByteArray := none
  direct : Bool
  l2UseBytes : Nat
  kernelBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

private def compileVerifiedGraphSpec (spec : GraphSpec) :
    Except String (AneProgram × CompiledMachineProgram) := do
  let aneProg ← graphSpecToAne spec
  compileAneProgram aneProg spec.stripMode spec.allowWStrip

private def resolveEffectiveConvAct (ctx : String) (relu : Bool) (act : ConvActivation) :
    Except String ConvActivation := do
  if relu then
    match act with
    | .lut spec => throw s!"{ctx}: cannot pass both relu=true and fused LUT activation '{spec.name}'"
    | _ => pure ConvActivation.relu
  else
    pure act

/-- Emit a single-task NE conv with an explicit `Tiling` through the live verified `syncAndEmit` pipeline. -/
def compileConvSingleWithTiling
    (target : Target) (sh : ConvSpec) (weights : ByteArray) (bias : Option ByteArray)
    (act : ConvActivation) (t : Tiling) : Except String CompiledConv := do
  let lutPayload? ← match act with
    | .lut spec => some <$> buildLutTable spec
    | _ => pure none
  let scalarBiasMode := sh.effMode == .dense && sh.cout == 1
  let shiftBits? := lutPayload?.bind (·.inputShiftBits)
  let hasEffBias := bias.isSome || shiftBits?.isSome
  let biasInKernel := hasEffBias && !scalarBiasMode
  let extraLut := if lutPayload?.isSome then lutTableBytes else 0
  validateConvSafety target sh t extraLut biasInKernel
  let srcSz := alignUp (srcL2BytesConv sh t) dmaLineBytes
  let resSz := alignUp (resL2BytesConv target sh t) dmaLineBytes
  let direct := isDirectConv target sh t
  let resBase := srcSz
  let l2Peak := resBase + resSz
  let inSh : Shape4D := { n := 1, c := sh.cin, h := sh.h, w := sh.w }
  let outSh : Shape4D := { n := 1, c := sh.cout, h := sh.outH, w := sh.outW }
  let inSurf ← makeFp16Surface target "x" "input_x" .input inSh.c inSh.h inSh.w
  let outSurf ← makeFp16Surface target "y" "output_y" .output outSh.c outSh.h outSh.w
  let convMode : ConvMode := match sh.mode with | .dense => .dense | .depthwise => .depthwise
  let op : AneOp := .neConv sh.kh sh.kw sh.sy sh.sx sh.pad convMode sh.cin sh.cout
    (.fp16 weights) bias act none 1 "conv"
  let tp : ConvTaskPlan := {
    shape := sh, tiling := t, direct := direct,
    srcStageBase := 0, resStageBase := resBase, l2TaskPeak := l2Peak
  }
  let mp : MachineProgram := {
    target := target
    inputSurfaces := #[inSurf]
    outputSurfaces := #[outSurf]
    buffers := #[
      .surface 0 .input barSlotFirstSurface inSh,
      .surface 0 .output (barSlotFirstSurface + 1) outSh
    ]
    tasks := #[{
      id := 0, name := "conv", opKind := "conv", engine := .ne, isNeCompute := true
      op := op, tilePlan := .neConv tp lutPayload? biasInKernel
      inputs := #[0], output := 1, outShape := outSh
    }]
    l2PeakBytes := l2Peak
    witness := { l2Placed := [], scratchPlaced := [], l2Peak := l2Peak }
  }
  let cm ← syncAndEmit mp
  pure {
    target := target, shape := sh, tiling := t, sparse := sh.isSparse
    wide3x3 := computeWide3x3Conv target sh t, hasBias := bias.isSome
    relu := act == ConvActivation.relu, activation := act, lutBytes := lutPayload?.map (·.bytes)
    direct := direct, l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

/-- Compile a single-task conv (`1x1`, `3x3`, or `.strip` padded `3x3`) via the live verified pipeline. -/
def compileConv
    (target : Target) (shape : ConvSpec) (weights : ByteArray)
    (bias : Option ByteArray := none) (relu : Bool := false)
    (tilingOverride : Option Tiling := none) (act : ConvActivation := .none) :
    Except String CompiledConv := do
  let effectiveAct ← resolveEffectiveConvAct "compileConv" relu act
  if let some t := tilingOverride then
    return ← compileConvSingleWithTiling target shape weights bias effectiveAct t
  let inSh : Shape4D := { n := 1, c := shape.cin, h := shape.h, w := shape.w }
  let outSh : Shape4D := { n := 1, c := shape.cout, h := shape.outH, w := shape.outW }
  let convMode : ConvMode := match shape.mode with | .dense => .dense | .depthwise => .depthwise
  let aneProg : AneProgram := {
    graph := {
      target := target
      inputs := #[(0, "x", shape4DToTensorType inSh)]
      nodes := #[{
        name := "conv"
        op := .neConv shape.kh shape.kw shape.sy shape.sx shape.pad convMode shape.cin shape.cout
          (.fp16 weights) bias effectiveAct none 1 "conv"
        inputs := #[0]
        outputs := #[(1, shape4DToTensorType outSh)]
      }]
      outputs := #[1]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[{ logicalId := "y", outPlacement := some .auto }]
  }
  let (_, cm) ← compileAneProgram aneProg .off false
  let lutBytes? ← match effectiveAct with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let (firstTiling, firstDirect) := match cm.machine.tasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) => (tp.tiling, tp.direct)
    | _ => (default, false)
  pure {
    target := target, shape := shape, tiling := firstTiling, sparse := shape.isSparse
    wide3x3 := computeWide3x3Conv target shape firstTiling, hasBias := bias.isSome
    relu := effectiveAct == ConvActivation.relu, activation := effectiveAct, lutBytes := lutBytes?
    direct := firstDirect, l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

/-- Compile a 1x1 conv (single-task or auto-split) via the live verified pipeline. -/
def compileConv1x1
    (target : Target) (shape : Conv1x1Shape) (weights : ByteArray)
    (bias : Option ByteArray := none) (relu : Bool := false)
    (tilingOverride : Option Tiling := none) (act : ConvActivation := .none) :
    Except String CompiledConv1x1 := do
  let effectiveAct ← resolveEffectiveConvAct "compileConv1x1" relu act
  if let some t := tilingOverride then
    let c ← compileConvSingleWithTiling target shape.toConvSpec weights bias effectiveAct t
    return {
      target := target, shape := shape, tiling := c.tiling, slices := #[shape.cout]
      hasBias := c.hasBias, relu := c.relu, activation := c.activation, lutBytes := c.lutBytes
      direct := c.direct, l2UseBytes := c.l2UseBytes, kernelBytes := c.kernelBytes
      hwx := c.hwx, info := c.info, sections := c.sections
    }
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{ id := "y", inputs := #["x"], op := .conv1x1 shape.cin shape.cout weights bias effectiveAct none }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["y"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let lutBytes? ← match effectiveAct with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t => match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let slices := convTasks.map fun t => match t.tilePlan with | .neConv tp _ _ => tp.shape.cout | _ => shape.cout
  let (firstTiling, firstDirect) := match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) => (tp.tiling, tp.direct)
    | _ => (default, false)
  pure {
    target := target, shape := shape, tiling := firstTiling
    slices := if slices.isEmpty then #[shape.cout] else slices
    hasBias := bias.isSome, relu := effectiveAct == ConvActivation.relu, activation := effectiveAct
    lutBytes := lutBytes?, direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compileLinear
    (target : Target) (m k n : Nat) (weights : ByteArray)
    (bias : Option ByteArray := none) (batch : Nat := 1) (relu : Bool := false)
    (act : ConvActivation := .none) : Except String CompiledConv1x1 :=
  compileConv1x1 target { h := batch, w := m, cin := k, cout := n } weights bias relu none act

def compileConv1x1Quant
    (target : Target) (shape : Conv1x1Shape) (quant : QuantWeightSpec)
    (bias : Option ByteArray := none) (relu : Bool := false)
    (tilingOverride : Option Tiling := none) (act : ConvActivation := .none) :
    Except String CompiledConv1x1 := do
  let _ := tilingOverride
  let effectiveAct ← resolveEffectiveConvAct "compileConv1x1Quant" relu act
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{ id := "conv1x1", inputs := #["x"], op := .conv1x1 shape.cin shape.cout ByteArray.empty bias effectiveAct (some quant) }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["conv1x1"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let lutBytes? ← match effectiveAct with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t => match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let slices := convTasks.map fun t => match t.tilePlan with | .neConv tp _ _ => tp.shape.cout | _ => shape.cout
  let (firstTiling, firstDirect) := match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) => (tp.tiling, tp.direct)
    | _ => (default, false)
  pure {
    target := target, shape := shape, tiling := firstTiling
    slices := if slices.isEmpty then #[shape.cout] else slices
    hasBias := bias.isSome, relu := effectiveAct == ConvActivation.relu, activation := effectiveAct
    lutBytes := lutBytes?, direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compileLinearQuant
    (target : Target) (m k n : Nat) (quant : QuantWeightSpec)
    (bias : Option ByteArray := none) (batch : Nat := 1) (relu : Bool := false)
    (act : ConvActivation := .none) : Except String CompiledConv1x1 :=
  compileConv1x1Quant target { h := batch, w := m, cin := k, cout := n } quant bias relu none act

def compileConv3x3
    (target : Target) (shape : Conv3x3Shape) (weights : ByteArray)
    (bias : Option ByteArray := none) (relu : Bool := false)
    (tilingOverride : Option Tiling := none) (act : ConvActivation := .none) :
    Except String CompiledConv3x3 := do
  let effectiveAct ← resolveEffectiveConvAct "compileConv3x3" relu act
  if let some t := tilingOverride then
    let c ← compileConvSingleWithTiling target shape.toConvSpec weights bias effectiveAct t
    return {
      target := target, shape := shape, tiling := c.tiling, sparse := c.sparse
      wide3x3 := c.wide3x3, hasBias := c.hasBias, relu := c.relu, activation := c.activation
      lutBytes := c.lutBytes, direct := c.direct, l2UseBytes := c.l2UseBytes
      kernelBytes := c.kernelBytes, hwx := c.hwx, info := c.info, sections := c.sections
    }
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{
      id := "conv3x3", inputs := #["x"]
      op := .conv3x3 shape.mode shape.cin shape.cout shape.stride shape.pad weights bias effectiveAct none
    }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["conv3x3"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let lutBytes? ← match effectiveAct with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t => match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let (firstTiling, firstDirect, firstSparse, firstWide) := match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) =>
      (tp.tiling, tp.direct, tp.shape.isSparse, computeWide3x3Conv target tp.shape tp.tiling)
    | _ => (default, false, false, false)
  pure {
    target := target, shape := shape, tiling := firstTiling, sparse := firstSparse
    wide3x3 := firstWide, hasBias := bias.isSome, relu := effectiveAct == ConvActivation.relu
    activation := effectiveAct, lutBytes := lutBytes?, direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compileConv3x3DenseQuant
    (target : Target) (shape : Conv3x3Shape) (quant : QuantWeightSpec)
    (bias : Option ByteArray := none) (relu : Bool := false)
    (tilingOverride : Option Tiling := none) (act : ConvActivation := .none) :
    Except String CompiledConv3x3 := do
  let _ := tilingOverride
  if shape.mode != .dense then
    throw s!"compileConv3x3DenseQuant: quantized 3x3 convolution only supports dense mode, got {shape.mode.name}"
  if shape.stride != 1 then
    throw s!"compileConv3x3DenseQuant: quantized 3x3 convolution only supports stride=1, got stride={shape.stride}"
  let effectiveAct ← resolveEffectiveConvAct "compileConv3x3DenseQuant" relu act
  let gSpec : GraphSpec := {
    target := target
    inputs := #[{ name := "x", shape := { c := shape.cin, h := shape.h, w := shape.w } }]
    nodes := #[{
      id := "conv3x3", inputs := #["x"]
      op := .conv3x3 shape.mode shape.cin shape.cout shape.stride shape.pad ByteArray.empty bias effectiveAct (some quant)
    }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["conv3x3"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let lutBytes? ← match effectiveAct with
    | .lut ls => pure (some (← buildLutTable ls).bytes)
    | _ => pure none
  let convTasks := cm.machine.tasks.filter fun t => match t.tilePlan with | .neConv _ _ _ => true | _ => false
  let (firstTiling, firstDirect, firstWide) := match convTasks[0]?.map (·.tilePlan) with
    | some (.neConv tp _ _) =>
      let w3 := Vane.Register.neCommonQuantBit27 (computeWide3x3Conv target tp.shape tp.tiling)
        quant.zeroPoints.isSome quant.format.wKind == 1
      (tp.tiling, tp.direct, w3)
    | _ => (default, false, false)
  pure {
    target := target, shape := shape, tiling := firstTiling, sparse := false
    wide3x3 := firstWide, hasBias := bias.isSome, relu := effectiveAct == ConvActivation.relu
    activation := effectiveAct, lutBytes := lutBytes?, direct := firstDirect
    l2UseBytes := cm.machine.l2PeakBytes, kernelBytes := cm.machine.kernelBytes
    hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

/-- Compile a single-task PE op via the live verified pipeline (`compileVerifiedGraphSpec` or `syncAndEmit`). -/
def compilePe
    (target : Target) (op : PeOp) (dims : TensorDims)
    (tilingOverride : Option PeTiling := none) : Except String CompiledPe := do
  match op with
  | .chain none none none =>
    throw "PE chain requires at least one of inScale, bias, or scale"
  | _ => pure ()
  if let some t := tilingOverride then
    let (outDims, hwSrc1, hwSrc2?, anePeOp, inSurfs, bufs, inIds, outBufId) ← match op with
      | .binary binOp xDims zDims rev =>
        let od ← broadcastDims xDims zDims
        let (hw1, hw2) := if rev then (zDims, xDims) else (xDims, zDims)
        let sX ← makeFp16Surface target "x" "input_x" .input xDims.c xDims.h xDims.w
        let sZ ← makeFp16Surface target "z" "input_z" .input zDims.c zDims.h zDims.w
        let xSh : Shape4D := { n := 1, c := xDims.c, h := xDims.h, w := xDims.w }
        let zSh : Shape4D := { n := 1, c := zDims.c, h := zDims.h, w := zDims.w }
        let ySh : Shape4D := { n := 1, c := od.c, h := od.h, w := od.w }
        let bufs : Array BufferStorage := #[
          .surface 0 .input barSlotFirstSurface xSh,
          .surface 1 .input (barSlotFirstSurface + 1) zSh,
          .surface 0 .output (barSlotFirstSurface + 2) ySh
        ]
        pure (od, hw1, some hw2, PeMachineOp.binary binOp rev, #[sX, sZ], bufs, #[0, 1], 2)
      | _ =>
        validateTensorDims dims "input"
        let sX ← makeFp16Surface target "x" "input_x" .input dims.c dims.h dims.w
        let xSh : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
        let bufs : Array BufferStorage := #[
          .surface 0 .input barSlotFirstSurface xSh,
          .surface 0 .output (barSlotFirstSurface + 1) xSh
        ]
        pure (dims, dims, none, PeMachineOp.unary op, #[sX], bufs, #[0], 1)
    validatePeTiling target outDims hwSrc1 hwSrc2? t
    let l2 := computePeL2Layout target outDims hwSrc1 hwSrc2? t
    let sY ← makeFp16Surface target "y" "output_y" .output outDims.c outDims.h outDims.w
    let outSh : Shape4D := { n := 1, c := outDims.c, h := outDims.h, w := outDims.w }
    let tp : PeTaskPlan := {
      outDims := outDims, hwSrc1 := hwSrc1, hwSrc2? := hwSrc2?
      tiling := t, direct := l2.direct
      src1StageBase := 0, src2StageBase := l2.src2Base, resStageBase := l2.resBase
      l2TaskPeak := l2.l2UseBytes
    }
    let mp : MachineProgram := {
      target := target, inputSurfaces := inSurfs, outputSurfaces := #[sY]
      buffers := bufs
      tasks := #[{
        id := 0, name := "pe", opKind := "pe", engine := .pe, isNeCompute := false
        op := .pe anePeOp none, tilePlan := .pe tp
        inputs := inIds, output := outBufId, outShape := outSh
      }]
      l2PeakBytes := l2.l2UseBytes
      witness := { l2Placed := [], scratchPlaced := [], l2Peak := l2.l2UseBytes }
    }
    let cm ← syncAndEmit mp
    return {
      target := target, op := op, outDims := outDims, tiling := t, direct := l2.direct
      l2UseBytes := cm.machine.l2PeakBytes, hwx := cm.hwx, info := cm.info, sections := cm.sections
    }
  let (gInputs, nodeInputs, nodeOp) : Array GraphInput × Array String × NodeOp :=
    match op with
    | .binary binOp xDims zDims rev =>
      (#[{ name := "x", shape := xDims }, { name := "z", shape := zDims }], #["x", "z"], .pe2 binOp rev)
    | _ =>
      (#[{ name := "x", shape := dims }], #["x"], .pe1 op)
  let gSpec : GraphSpec := {
    target := target, inputs := gInputs
    nodes := #[{ id := "pe", inputs := nodeInputs, op := nodeOp }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["pe"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let (tiling, direct, outDims) := match cm.machine.tasks[0]?.map (·.tilePlan) with
    | some (.pe tp) => (tp.tiling, tp.direct, tp.outDims)
    | _ => (default, false, dims)
  pure {
    target := target, op := op, outDims := outDims, tiling := tiling, direct := direct
    l2UseBytes := cm.machine.l2PeakBytes, hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compilePool (spec : PoolSpec) : Except String CompiledPool := do
  let (backend, gh, gw) ← resolvePoolBackend spec
  let outDims : TensorDims := { c := spec.dims.c, h := gh.out, w := gw.out }
  let gSpec : GraphSpec := {
    target := spec.target
    inputs := #[{ name := "x", shape := spec.dims }]
    nodes := #[{
      id := "y", inputs := #["x"]
      op := .pool spec.op spec.kh spec.kw spec.sh spec.sw spec.pad spec.excludePad
    }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["y"]
  }
  let cm ←
    if backend == .nePool && spec.kw > 8 then
      -- `DagAneDesc.extractDagNode?` models `nePool` for `kw <= 8`; larger `nePool` windows
      -- (`10x10`, `15x15`) still go through live `graphSpecToAne -> planMemory -> syncAndEmit` + `Vane.Verify`.
      let aneProg ← graphSpecToAne gSpec
      let mp ← Vane.Backend.MemoryPlan.planMemory aneProg
      syncAndEmit mp
    else
      let (_, cm) ← compileVerifiedGraphSpec gSpec
      pure cm
  let direct := (cm.machine.tasks[0]?.map fun t => t.tilePlan.direct).getD false
  pure {
    spec := spec, backend := backend, outDims := outDims, direct := direct
    l2UseBytes := cm.machine.l2PeakBytes, hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compileReduce (spec : ReduceSpec) : Except String CompiledReduce := do
  let (backend, outDims) ← resolveReduceBackend spec
  let gSpec : GraphSpec := {
    target := spec.target
    inputs := #[{ name := "x", shape := spec.dims }]
    nodes := #[{ id := "reduce", inputs := #["x"], op := .reduce spec.op spec.axes spec.eps }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["reduce"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let direct := (cm.machine.tasks[0]?.map fun t => t.tilePlan.direct).getD false
  pure {
    spec := spec, backend := backend, outDims := outDims, direct := direct
    l2UseBytes := cm.machine.l2PeakBytes, hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

def compileMatmul (target : Target) (spec : MatmulSpec) : Except String CompiledMatmul := do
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
    nodes := #[{ id := "matmul", inputs := #["a", "b"], op := .matmul spec.b spec.transposeA spec.transposeB spec.scaleBits }]
    defaultPlacement := .auto, stripMode := .off, outputs := #["matmul"]
  }
  let (_, cm) ← compileVerifiedGraphSpec gSpec
  let firstTiling := match cm.machine.tasks.findSome? fun t =>
      match t.tilePlan with | .neMatmul tp => some tp.tiling | _ => none with
    | some t => t
    | none => default
  let direct := cm.machine.tasks.all fun t =>
    match t.tilePlan with | .neMatmul tp => tp.direct | _ => true
  pure {
    target := target, spec := spec, tiling := firstTiling, direct := direct
    l2PeakBytes := cm.machine.l2PeakBytes, scratchBytes := cm.machine.scratchBytes
    taskCount := cm.info.taskStream.taskCount, hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

/-- Compile a `ViewPlan` (including 4D batch `N > 1` views) through the live verified `syncAndEmit` pipeline. -/
def compileView (target : Target) (plan : ViewPlan) : Except String CompiledView := do
  if plan.inShapes.isEmpty || plan.inShapes.size > 3 then
    throw s!"compileView ({plan.opName}): input surface count {plan.inShapes.size} must be in 1..3"
  if plan.copies.isEmpty || plan.copies.size > 256 then
    throw s!"compileView ({plan.opName}): task count {plan.copies.size} must be in 1..256"
  let mut inSurfs : Array SurfaceSpec := Array.mkEmpty plan.inShapes.size
  let mut bufs : Array BufferStorage := Array.mkEmpty (plan.inShapes.size + 1)
  for i in [:plan.inShapes.size] do
    let s := plan.inShapes[i]!
    let sn := if plan.inShapes.size == 1 then "x" else s!"in{i}"
    let sym := if plan.inShapes.size == 1 then "input_x" else s!"input_{i}"
    inSurfs := inSurfs.push (← makeFp16Surface target sn sym .input s.c s.h s.w s.n)
    bufs := bufs.push (.surface i .input (barSlotFirstSurface + i.toUInt8) s)
  let outBufId := plan.inShapes.size
  let outBarSlot : UInt8 := barSlotFirstSurface + plan.inShapes.size.toUInt8
  let outSurf ← makeFp16Surface target "y" "output_y" .output
    plan.outShape.c plan.outShape.h plan.outShape.w plan.outShape.n
  bufs := bufs.push (.surface 0 .output outBarSlot plan.outShape)
  let mut taskPlans : Array ViewTaskPlan := Array.mkEmpty plan.copies.size
  let mut mTasks : Array MachineTask := Array.mkEmpty plan.copies.size
  let mut peakL2 : Nat := 0
  for i in [:plan.copies.size] do
    let cp := plan.copies[i]!
    if cp.inBuf >= plan.inShapes.size then
      throw s!"compileView ({plan.opName}): copy[{i}] inBuf={cp.inBuf} >= {plan.inShapes.size}"
    let vp ← chooseViewTaskPlan target cp []
    peakL2 := max peakL2 vp.l2TaskPeak
    taskPlans := taskPlans.push vp
    let desc : DmaViewSpec := {
      inShape := plan.inShapes[cp.inBuf]!
      outShape := plan.outShape
      explicitCopy? := some cp
      aliasable := false
    }
    mTasks := mTasks.push {
      id := i, name := s!"view_{i}", opKind := plan.opName, engine := .ne, isNeCompute := false
      isMultiBatch := cp.n > 1, op := .dmaView desc plan.opName
      tilePlan := .dmaView vp cp false false
      inputs := #[cp.inBuf], output := outBufId, outShape := plan.outShape
    }
  let mp : MachineProgram := {
    target := target, inputSurfaces := inSurfs, outputSurfaces := #[outSurf]
    buffers := bufs, tasks := mTasks, l2PeakBytes := peakL2
    witness := { l2Placed := [], scratchPlaced := [], l2Peak := peakL2 }
  }
  let cm ← syncAndEmit mp
  pure {
    target := target, plan := plan, taskPlans := taskPlans
    l2PeakBytes := cm.machine.l2PeakBytes, hwx := cm.hwx, info := cm.info, sections := cm.sections
  }

-- ============================================================================
-- Deterministic Synthesis, Register Tampering, and Verification Helpers
-- ============================================================================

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
  u16ArrayToBytes (Array.ofFn (n := cout * cin) fun i =>
    if (i.val + seed) % 3 == 0 then 0x3400 else 0x3800)

def mkM5aW3x3 (cin cout : Nat) (isDw : Bool) : ByteArray :=
  let cinW := if isDw then 1 else cin
  u16ArrayToBytes (Array.ofFn (n := cout * cinW * 9) fun i =>
    if i.val % 5 == 0 then 0x3800 else 0x3000)

def mkM5aBias (cout : Nat) : ByteArray :=
  u16ArrayToBytes (Array.replicate cout (0x3400 : UInt16))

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
    logNE := if ene.toNat > 0 then ene.toNat - 1 else 0
    eneOverride := some ene.toNat
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    plainWrites := plain ++ extraPlain
    barWrites := bars
    kernelRelocs := kRelocs
  }

/-- Decode task 0 of a compiled single-task HWX back into a mutable `TaskDesc` for negative tamper tests. -/
def decodeSingleTaskDesc (hwx : ByteArray) (info : HwxInfo) : Except String TaskDesc := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let decoded ← decodeTaskStream info.target textBytes
  let some t0 := decoded[0]? | throw "missing task 0 in decoded stream"
  rebuildTaskWithExtraWrites t0 1 #[]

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
