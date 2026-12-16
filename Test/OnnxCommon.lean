module

public import Test.Harness
public import Vane.Spec.ConcurrentMachine
public import Vane.Spec.OnnxGraphSem
public import Vane.UnifiedChain
import Vane.Spec.FrozenE2E

public section

/-!
# Shared ONNX Concurrent 0-ULP E2E Test Harness (`Test.OnnxCommon`)

Shared deterministic FP16 tensor builders, value palettes, strict HWX concurrent trace
construction, 0-ULP parity checking (`checkOnnxConcurrent0Ulp`, with optional memoized
spec evaluation for deep graphs), and negative rejection assertions (`expectOnnxReject`)
used across `Test.OnnxTensorOps` and `Test.OnnxNormAct`.
-/

namespace OnnxCommon

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

def chainConstantsBlob (chain : VerifiedUnifiedChain) : ByteArray :=
  match chain.kind with
  | .dag vc => vc.part.constantsBlob
  | .spatialTile _ => ByteArray.empty

def dimsOfShape! (label : String) (sh : List Nat) : Except String TensorDims :=
  match onnxShapeToDims? sh with
  | some d => pure d
  | none => throw s!"{label}: unsupported logical shape {sh}"

def mkDetFp16Words (n : Nat) (seed : Nat) (vals : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := n) fun i =>
    vals.getD ((i.val * 7 + seed * 3 + 1) % vals.size) 0x3c00

def mkSurfacePattern (d : TensorDims) (seed : Nat) (vals : Array UInt16) : Machine.Surface UInt16 :=
  surfaceOf d fun ch r col =>
    let flat := (ch.val * d.h + r.val) * d.w + col.val
    vals.getD ((flat * 5 + seed * 11 + 1) % vals.size) 0x3c00

/-- `neNorm`-invariant finite FP16 values (no `-0.0` or NaN) for ops satisfying
    `InputsNeNorm` (`requires_ne_norm_inputs = true` in `S_compileOnnxBytes_e2e_sound`). -/
def neNormFp16Vals : Array UInt16 := #[
  0x0000, -- +0.0
  0x3400, -- +0.25
  0xb400, -- -0.25
  0x3800, -- +0.5
  0xb800, -- -0.5
  0x3a00, -- +0.75
  0xba00, -- -0.75
  0x3c00, -- +1.0
  0xbc00, -- -1.0
  0x3e00, -- +1.5
  0xbe00, -- -1.5
  0x4000, -- +2.0
  0xc000, -- -2.0
  0x4200, -- +3.0
  0xc200  -- -3.0
]

/-- Small finite FP16 values suited for MatMul and reduction accumulation without overflow. -/
def smallFp16Vals : Array UInt16 := #[
  0x2c00, -- +0.0625
  0xac00, -- -0.0625
  0x3000, -- +0.125
  0xb000, -- -0.125
  0x3200, -- +0.1875
  0xb200, -- -0.1875
  0x3400, -- +0.25
  0xb400, -- -0.25
  0x3600, -- +0.375
  0xb600, -- -0.375
  0x3800, -- +0.5
  0xb800  -- -0.5
]

/-- Positive non-zero finite FP16 values suited for divisors. -/
def posDivFp16Vals : Array UInt16 := #[
  0x3400, -- +0.25
  0x3800, -- +0.5
  0x3c00, -- +1.0
  0x4000, -- +2.0
  0x4400, -- +4.0
  0x4800, -- +8.0
  0x3e00, -- +1.5
  0x4200  -- +3.0
]

/-- Positive non-zero finite FP16 values suited for Reciprocal, Sqrt, and LayerNorm scales. -/
def posFp16Vals : Array UInt16 := #[
  0x3400, -- +0.25
  0x3800, -- +0.5
  0x3a00, -- +0.75
  0x3c00, -- +1.0
  0x3e00, -- +1.5
  0x4000, -- +2.0
  0x4200, -- +3.0
  0x4400  -- +4.0
]

/-- Convert a `List Nat` logical shape to ONNX protobuf `Array Int` dimensions. -/
def toIntDims (sh : List Nat) : Array Int :=
  sh.toArray.map Int.ofNat

/-- Pack an array of 4-bit nibbles (`0..15`) LSB-first (2 elements per byte). -/
def pack4BitNibbles (nibbles : Array UInt8) : ByteArray := Id.run do
  let nBytes := (nibbles.size + 1) / 2
  let mut out := ByteArray.emptyWithCapacity nBytes
  for i in [:nBytes] do
    let lo := (nibbles.getD (2 * i) 0) &&& 0x0f
    let hi := (nibbles.getD (2 * i + 1) 0) &&& 0x0f
    out := out.push (lo ||| (hi <<< 4))
  return out

/-- Encode a quantized `TensorProto` using `raw_data` (field 9). -/
def pbQuantRawTensor (name : String) (dataType : Nat) (dims : Array Int)
    (raw : ByteArray) : ProtoBuilder :=
  let b0 := dims.foldl (fun b d => b.writeInt64 1 d) ProtoBuilder.empty
  let b1 := b0.writeInt64 2 (Int.ofNat dataType)
  let b2 := b1.writeString 8 name
  b2.writeBytes 9 raw

/-- Encode a deterministic 4-bit nibble array (`0..15`, representing `UINT4` `0..15` or
    two's-complement `INT4` `-8..7`). -/
def mkDet4BitNibbles (n : Nat) (seed : Nat) : Array UInt8 :=
  Array.ofFn (n := n) fun i =>
    ((i.val * 5 + seed * 3 + 1) % 16).toUInt8

/-- Small positive FP16 scale words suited for quantized Conv/Gemm without overflow. -/
def quantScaleFp16Vals : Array UInt16 := #[
  0x2400, -- 2^-6 = 0.015625
  0x2800, -- 2^-5 = 0.03125
  0x2a00, -- 3 * 2^-6 = 0.046875
  0x2c00, -- 2^-4 = 0.0625
  0x2e00, -- 3 * 2^-5 = 0.09375
  0x3000  -- 2^-3 = 0.125
]

/-- Build complete concurrent step traces for a sealed `VerifiedUnifiedChain`
    by verifying every step with strict `verifyHwxTasksWithFootprints ... true`. -/
def buildConcurrentTraces (label : String) (chain : VerifiedUnifiedChain) :
    Except String (Array (List MicroOp)) := do
  let nSteps := unifiedChainStepCount chain
  let mut traces : Array (List MicroOp) := Array.mkEmpty nSteps
  for s in [:nSteps] do
    let some (hwx, info) := unifiedChainStepHwx? chain s
      | throw s!"{label}: missing step {s} HWX"
    let _ ← validateHwx hwx
    let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
    traces := traces.push (seqTrace fps.size)
  pure traces

/-- Materialize a `TensorVal UInt16` closure into an array-backed `TensorVal UInt16` with
    mathematically identical elements (`O(N)` per node instead of exponential closure re-evaluation
    on deep multi-layer DAGs like the 1-block ViT fixture). -/
private def materializeTensorVal (tv : TensorVal UInt16) : TensorVal UInt16 :=
  let arr := Array.ofFn (n := shapeProd tv.shape) tv.data
  { shape := tv.shape
    data := fun idx => arr[idx.val]'(by simp [arr]) }

/-- Materialize the `n` newest prefix entries of `env` into array-backed `TensorVal UInt16`s. -/
private def materializeEnvPrefix : Nat → OnnxValEnv → OnnxValEnv
  | 0, env => env
  | n + 1, (nm, tv) :: rest => (nm, materializeTensorVal tv) :: materializeEnvPrefix n rest
  | _ + 1, [] => []

/-- Exact memoized driver for `evalOnnxNodeAudio`: runs the exact pinned spec functions
    (`parseOnnx`, `extractDefaultOnnxOpset`, `extractOnnxAllInitSpecsWithQuant`,
    `extractOnnxInputSpecs`, `buildOnnxInputEnv`, `buildOnnxInitEnv`, `evalOnnxNodeAudio`,
    `collectOnnxOutputs`), materializing every newly produced FP16 tensor (including multi-output
    `Split` outputs) into an `Array UInt16` after each step so deep graphs evaluate in linear time
    while preserving bit-for-bit equality with `evalOnnxBytes`. -/
private def evalOnnxBytesMemoized (rawOnnx : ByteArray)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let model ← parseOnnx rawOnnx
  checkOnnxOpsetImports model.opsetImports.toList
  let opset ← extractDefaultOnnxOpset model.opsetImports.toList
  let g := model.graph
  let (initSpecs, int64Inits0, quantInits) ← extractOnnxAllInitSpecsWithQuant g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "evalOnnxBytesMemoized: ONNX graph has 0 outputs"
  let env0 ← buildOnnxInputEnv inSpecs.toList inputs.toList []
  let mut env := buildOnnxInitEnv initSpecs.toList env0
  let mut int64Inits := int64Inits0
  let mut deqEnv : OnnxDeqWeightMap := []
  for nd in g.nodes do
    let (env', int64Inits', deqEnv') ←
      evalOnnxNodeAudio opset initSpecs.toList int64Inits quantInits env deqEnv nd
    env :=
      if env'.length > env.length then
        materializeEnvPrefix (env'.length - env.length) env'
      else
        env'
    int64Inits := int64Inits'
    deqEnv := deqEnv'
  let outList ← collectOnnxOutputs env g.outputs.toList
  pure outList.toArray

/-- Compile raw ONNX bytes for both `h16` and `h17` (with arbitrary `CompileOnnxOpts` and
    `>= 1` outputs), verify HWX task footprints, run `runUnifiedChainConcurrentOnnx`, and assert
    0-ULP bit-exact parity against `evalOnnxBytes` (or `evalOnnxBytesMemoized` when
    `memoized := true`) on every active coordinate of every output surface. -/
def checkOnnxConcurrent0UlpMulti (label : String) (rawOnnx : ByteArray)
    (inShapes : Array (List Nat)) (inSurfs : Array (Machine.Surface UInt16))
    (outShapes : Array (List Nat))
    (opts : CompileOnnxOpts := {})
    (checkChain : Target → VerifiedUnifiedChain → Except String Unit := fun _ _ => pure ())
    (memoized : Bool := false) :
    Except String Unit := do
  if inShapes.size != inSurfs.size then
    throw s!"{label}: inShapes/inSurfs size mismatch"
  let outDims ← outShapes.mapM (dimsOfShape! label)
  let wantSurfs ←
    if memoized then evalOnnxBytesMemoized rawOnnx inSurfs
    else evalOnnxBytes rawOnnx opts inSurfs
  if wantSurfs.size != outShapes.size then
    let refName := if memoized then "evalOnnxBytesMemoized" else "evalOnnxBytes"
    throw s!"{label}: expected {outShapes.size} outputs from {refName}, got {wantSurfs.size}"
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawOnnx { opts with target := tgt }
    checkChain tgt chain
    let stepTraces ← buildConcurrentTraces s!"{label}/{tgt.name}" chain
    let gotSurfs ← runUnifiedChainConcurrentOnnx chain inSurfs stepTraces
    if gotSurfs.size != outShapes.size then
      throw s!"{label}/{tgt.name}: expected {outShapes.size} outputs from runUnifiedChainConcurrentOnnx, got {gotSurfs.size}"
    for oIdx in [:outDims.size] do
      let outD := outDims[oIdx]!
      let want := wantSurfs[oIdx]!
      let got := gotSurfs[oIdx]!
      for hCh : ch in [:outD.c] do
        for hR : r in [:outD.h] do
          for hCol : col in [:outD.w] do
            let wv := elem outD want ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            let gv := elem outD got ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            if gv != wv then
              throw s!"{label}/{tgt.name} out[{oIdx}]: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"

/-- Compile raw ONNX bytes for both `h16` and `h17`, verify HWX task footprints,
    run `runUnifiedChainConcurrentOnnx` (dispatching directly to `runUnifiedChainConcurrent`),
    and assert 0-ULP bit-exact parity against `evalOnnxBytes` (or its memoized driver when
    `memoized := true`) on every active coordinate. -/
def checkOnnxConcurrent0Ulp (label : String) (rawOnnx : ByteArray)
    (inShapes : Array (List Nat)) (inSurfs : Array (Machine.Surface UInt16))
    (outShape : List Nat)
    (checkChain : Target → VerifiedUnifiedChain → Except String Unit := fun _ _ => pure ())
    (memoized : Bool := false) :
    Except String Unit :=
  checkOnnxConcurrent0UlpMulti label rawOnnx inShapes inSurfs #[outShape] {} checkChain memoized

/-- Assert that both `compileOnnxBytes` and `evalOnnxBytes` reject `rawOnnx` on `.h17`. -/
def expectOnnxReject (label : String) (rawOnnx : ByteArray)
    (inSurfs : Array (Machine.Surface UInt16)) (detail : String) : Except String Unit := do
  match compileOnnxBytes rawOnnx { target := .h17 } with
  | .ok _ => throw s!"{label}: expected compileOnnxBytes to reject {detail}"
  | .error _ => pure ()
  match evalOnnxBytes rawOnnx { target := .h17 } inSurfs with
  | .ok _ => throw s!"{label}: expected evalOnnxBytes to reject {detail}"
  | .error _ => pure ()

def runCheck (name : String) (f : Unit → Except String Unit) : TestResult :=
  match f () with
  | .ok () => { name := name, passed := true, detail := "ok" }
  | .error e => { name := name, passed := false, detail := e }

end OnnxCommon
