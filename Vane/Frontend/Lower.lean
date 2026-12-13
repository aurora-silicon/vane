module

public import Vane.Frontend.VerifiedOnnxModel
import Vane.Frontend.VerifiedOp
import Vane.Backend.LayoutSelect
import Vane.IR.Pipeline
public import Vane.Frontend.SafeTensors
public import Vane.Graph

public section

namespace Vane.Frontend.Lower

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Tiling
open Vane.Quant
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Graph
open Vane.Frontend.SafeTensors
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Frontend.VerifiedOpWave6
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit

-- Re-export pure classifiers & helpers used by existing proofs and tests
export Vane.IR (
  PowKind powKindToF64Bits classifyPowBits classifyPowExponent
  GeluApprox classifyGeluApprox
  isValidLayerNormParamShape
)

/-- Compute default ONNX `Split` partition sizes for `dim` across `numOutputs` outputs
    (equal chunks when divisible, otherwise opset-18 `ceilDiv dim numOutputs` chunks with positive remainder). -/
def computeDefaultSplitSizes (dim numOutputs : Nat) : Except String (List Nat) :=
  if numOutputs == 0 then
    .error "Split: num_outputs must be >= 1"
  else if dim < numOutputs then
    .error s!"Split: cannot split dimension {dim} into {numOutputs} non-empty outputs"
  else if dim % numOutputs == 0 then
    .ok (List.replicate numOutputs (dim / numOutputs))
  else
    let chunk := ceilDiv dim numOutputs
    let prefixSum := chunk * (numOutputs - 1)
    if prefixSum < dim then
      .ok (List.replicate (numOutputs - 1) chunk ++ [dim - prefixSum])
    else
      .error s!"Split: cannot split dimension {dim} into {numOutputs} non-empty chunks using chunk size {chunk}"

-- ============================================================================
-- Public Lowering Options, Summary, Result & CLI Input-Shape Parser
-- ============================================================================

/-- Configuration options for lowering an ONNX model through L1 `TensorIR` into `Vane.Graph.GraphSpec`. -/
structure LowerOptions where
  target : Target := .h17
  placement : EdgePlacementMode := .auto
  stripMode : StripMode := .off
  inputShapes : Array (String × TensorDims) := #[]
  safeTensors : Option SafeTensorsFile := none
  noFuse : Bool := false
  /-- Enable emitting non-no-op M5C view ops (`transpose`, `slice`, `concat`, `reshape`, `split`).
      Enabled by default; pass `--allow-view-ops=false` to opt out. -/
  allowViewOps : Bool := true
  /-- Optional post-training weight quantization format (`int8`, `int4`, `pal4`, `pal2`). -/
  quantize : Option QuantFormat := none
  /-- Opt-in to sequence W-stripping (`stripAxis = 3`, requiring non-NaN inputs). -/
  allowWStrip : Bool := false
  deriving BEq, Inhabited

/-- Summary statistics and diagnostics produced by `lowerOnnx`. -/
structure LowerSummary where
  target : Target
  placement : EdgePlacementMode
  inputs : Array GraphInput
  output : String
  outputShape : Shape4D
  outputs : Array String := #[]
  outputShapes : Array Shape4D := #[]
  onnxNodeCount : Nat
  nodeCount : Nat
  fusedBnCount : Nat
  fusedActCount : Nat
  fusedMatmulCount : Nat
  elidedCount : Nat
  weightCount : Nat
  weightBytes : Nat
  safeTensorsUsed : Nat
  quantizedConvCount : Nat := 0
  warnings : Array String
  deriving Repr, BEq

/-- Result of pure Lean 4 ONNX lowering: `HighOp`/`CoreOp` SSA graphs, L2 `AneProgram`,
    and `LowerSummary`. -/
structure LowerResult where
  summary : LowerSummary
  highGraph : SSAGraph HighOp
  coreGraph : SSAGraph CoreOp
  aneProgram : AneProgram
  deriving BEq

/-- Result of full end-to-end ONNX compilation (L1 `TensorIR` → L2 `AneIR` → L3 `MachineIR` → L4 `SyncAndEmit`). -/
structure CompiledOnnx where
  lowered : LowerResult
  compiled : CompiledGraph
  aneProgram : AneProgram
  machineProgram : MachineProgram

/-- Parse a CLI `--input-shape` override of the form `NAME=C,H,W` or `NAME=1,C,H,W`. -/
def parseInputShapeOverride (raw : String) : Except String (String × TensorDims) := do
  let parts := raw.splitOn "="
  if parts.length != 2 then
    throw s!"invalid --input-shape '{raw}' (expected NAME=C,H,W)"
  let name := parts[0]!.trimAscii.toString
  let rhs := parts[1]!.trimAscii.toString
  if name.isEmpty || rhs.isEmpty then
    throw s!"invalid --input-shape '{raw}' (expected NAME=C,H,W)"
  let dimStrs := rhs.splitOn ","
  let mut dims : Array Nat := #[]
  for ds in dimStrs do
    let t := ds.trimAscii.toString
    match t.toNat? with
    | some n =>
      if n == 0 then
        throw s!"invalid --input-shape '{raw}': dimension '{t}' must be a positive integer"
      dims := dims.push n
    | none =>
      throw s!"invalid --input-shape '{raw}': dimension '{t}' must be a positive integer"
  if dims.size == 3 then
    pure (name, { c := dims[0]!, h := dims[1]!, w := dims[2]! })
  else if dims.size == 4 then
    if dims[0]! != 1 then
      throw s!"invalid --input-shape '{raw}': batch dimension N must be 1, got {dims[0]!}"
    pure (name, { c := dims[1]!, h := dims[2]!, w := dims[3]! })
  else
    throw s!"invalid --input-shape '{raw}' (expected NAME=C,H,W or NAME=1,C,H,W)"

-- ============================================================================
-- Mechanical ONNX + SafeTensors -> `SSAGraph HighOp` Decoder
-- ============================================================================

private inductive RawConstPayload where
  | onnx (t : OnnxTensor)
  | safetensors (sf : SafeTensorsFile)
  | inlineF64 (vals : Array Float)
  | inlineI64 (vals : Array Int)
  deriving Inhabited

private structure RawConst where
  name : String
  dims : Array Nat
  payload : RawConstPayload
  deriving Inhabited

private def RawConst.isFromSafeTensors (c : RawConst) : Bool :=
  match c.payload with
  | .safetensors _ => true
  | _ => false

private def RawConst.float64s (c : RawConst) : Except String (Array Float) :=
  match c.payload with
  | .inlineF64 vals => pure vals
  | .safetensors sf => sf.toFloat64 c.name
  | .onnx t => t.toFloat64
  | .inlineI64 _ => throw s!"constant '{c.name}' has no float data"

private def RawConst.int64s (c : RawConst) : Except String (Array Int) :=
  match c.payload with
  | .inlineI64 vals => pure vals
  | .safetensors sf => sf.toInt64 c.name
  | .onnx t => t.toInt64
  | .inlineF64 _ => throw s!"constant '{c.name}' has no integer data"

private def RawConst.isScalar (c : RawConst) : Except String Bool := do
  let n ← shapeProductChecked c.dims s!"constant '{c.name}'"
  pure (n == 1)

private def onnxInt16Type : Nat := 5

private def RawConst.exactInt64s? (c : RawConst) : Except String (Option (Array Int)) := do
  match c.payload with
  | .inlineI64 vals => pure (some vals)
  | .inlineF64 _ => pure none
  | .safetensors sf =>
    match sf.find? c.name with
    | some info =>
      if info.dtype == "I64" || info.dtype == "I32" then
        some <$> sf.toInt64 c.name
      else if info.dtype == "BOOL" then
        let raw ← sf.rawBytes c.name
        let n ← shapeProductChecked info.shape s!"safetensors '{c.name}'"
        if raw.size != n then
          throw s!"safetensors '{c.name}' (BOOL): byte length {raw.size} != {n}"
        let mut out : Array Int := Array.mkEmpty n
        for i in [:n] do
          let b ← readU8 raw i
          out := out.push (if b != 0 then 1 else 0)
        pure (some out)
      else if info.dtype == "U8" then
        let raw ← sf.rawBytes c.name
        let n ← shapeProductChecked info.shape s!"safetensors '{c.name}'"
        if raw.size != n then
          throw s!"safetensors '{c.name}' (U8): byte length {raw.size} != {n}"
        let mut out : Array Int := Array.mkEmpty n
        for i in [:n] do
          let b ← readU8 raw i
          out := out.push (b.toNat : Int)
        pure (some out)
      else if info.dtype == "I8" then
        let raw ← sf.rawBytes c.name
        let n ← shapeProductChecked info.shape s!"safetensors '{c.name}'"
        if raw.size != n then
          throw s!"safetensors '{c.name}' (I8): byte length {raw.size} != {n}"
        let mut out : Array Int := Array.mkEmpty n
        for i in [:n] do
          let b ← readU8 raw i
          let v : Int := if b.toNat >= 128 then (b.toNat : Int) - 256 else (b.toNat : Int)
          out := out.push v
        pure (some out)
      else if info.dtype == "I16" then
        let raw ← sf.rawBytes c.name
        let n ← shapeProductChecked info.shape s!"safetensors '{c.name}'"
        let want := n * 2
        if raw.size != want then
          throw s!"safetensors '{c.name}' (I16): byte length {raw.size} != {want}"
        let mut out : Array Int := Array.mkEmpty n
        for i in [:n] do
          let u ← readU16LE raw (2 * i)
          let v : Int := if u.toNat >= 32768 then (u.toNat : Int) - 65536 else (u.toNat : Int)
          out := out.push v
        pure (some out)
      else
        pure none
    | none => throw s!"safetensors: constant '{c.name}' not found"
  | .onnx t =>
    if t.dataLocation == onnxDataExternal then
      throw s!"tensor '{t.name}' uses external data_location=EXTERNAL"
    if t.dataType == onnxInt64 || t.dataType == onnxInt32 || t.dataType == onnxBool then
      some <$> t.toInt64
    else if t.dataType == onnxUint8 then
      let bs ← t.toByteCodes
      pure (some (bs.data.map fun b => (b.toNat : Int)))
    else if t.dataType == onnxInt8 then
      let bs ← t.toByteCodes
      pure (some (bs.data.map fun b =>
        if b.toNat >= 128 then (b.toNat : Int) - 256 else (b.toNat : Int)))
    else if t.dataType == onnxInt16Type then
      let nElems ← t.numElements
      if t.rawData.size > 0 then
        let want := nElems * 2
        if t.rawData.size != want then
          throw s!"tensor '{t.name}' (INT16): raw_data length {t.rawData.size} != expected {want}"
        let mut out : Array Int := Array.mkEmpty nElems
        for i in [:nElems] do
          let u ← readU16LE t.rawData (2 * i)
          let v : Int := if u.toNat >= 32768 then (u.toNat : Int) - 65536 else (u.toNat : Int)
          out := out.push v
        pure (some out)
      else
        if t.int32Data.size != nElems then
          throw s!"tensor '{t.name}' (INT16): int32_data length {t.int32Data.size} != expected {nElems}"
        let mut out : Array Int := Array.mkEmpty nElems
        for i in [:nElems] do
          let u : Nat := (int32ToU32 t.int32Data[i]! &&& 0xffff).toNat
          let v : Int := if u >= 32768 then (u : Int) - 65536 else (u : Int)
          out := out.push v
        pure (some out)
    else
      pure none

private def RawConst.numericFloat64s (c : RawConst) : Except String (Array Float) := do
  match ← c.exactInt64s? with
  | some ints => pure (ints.map Float.ofInt)
  | none =>
    let vals ← c.float64s
    for i in [:vals.size] do
      let v := vals[i]!
      if v.isNaN || v.isInf then
        throw s!"constant '{c.name}': non-finite value at index {i}"
    pure vals

private def RawConst.toBoolMask (c : RawConst) : Except String (Array Bool) := do
  match ← c.exactInt64s? with
  | some ints => pure (ints.map (· != 0))
  | none =>
    let vals ← c.numericFloat64s
    pure (vals.map (· != 0.0))

private def lookupAssoc {α : Type} (arr : Array (String × α)) (key : String) : Option α :=
  (arr.find? fun p => p.1 == key).map Prod.snd

private def setAssoc {α : Type} (arr : Array (String × α)) (key : String) (val : α) : Array (String × α) :=
  match arr.findIdx? fun p => p.1 == key with
  | some idx => arr.set! idx (key, val)
  | none => arr.push (key, val)

private def resolveAliasStr (aliases : Array (String × String)) (name : String) : String := Id.run do
  let mut cur := name
  for _ in [:256] do
    match lookupAssoc aliases cur with
    | some nxt =>
      if nxt == cur then return cur
      cur := nxt
    | none => return cur
  return cur

private def validateFiniteFp16ScalarLower (v : Float) (ctx : String) : Except String UInt16 := do
  if v.isNaN || v.isInf then
    throw s!"{ctx}: scalar {v} must be finite"
  let h := floatToF16CanonicalZero v
  if !f16IsFinite h then
    throw s!"{ctx}: scalar {v} overflows finite fp16 range"
  pure h

private def nodeNameOrOut (nd : VerifiedOnnxNode) (idx : Nat) : String :=
  if !nd.name.isEmpty then nd.name
  else if !nd.outputs.isEmpty && !nd.outputs[0]!.isEmpty then nd.outputs[0]!
  else s!"{nd.op.opTypeName.toLower}_{idx}"

private def requireVerifiedNodeOut (nd : VerifiedOnnxNode) (aliases : Array (String × String))
    (ctx : String) : Except String (Array String × String) := do
  if nd.outputs.isEmpty || nd.outputs[0]!.isEmpty then
    throw s!"{ctx}: missing output tensor name"
  let inps := nd.inputs.map fun s => if s.isEmpty then "" else resolveAliasStr aliases s
  pure (inps, nd.outputs[0]!)

-- Callers must pass non-empty `steps` (`steps.size > 0`, since `outVid := baseId + steps.size - 1`).
private def emitTypedCoreSteps (lbl : String) (xVid baseId : ValueId)
    (steps : Array TypedCoreStep)
    (nodes : Array (IRNode HighOp)) (tyOf : Array (ValueId × TensorType)) :
    Array (IRNode HighOp) × Array (ValueId × TensorType) × ValueId × ValueId :=
  let (nodes', tyOf') := (List.range steps.size).foldl (fun (accN, accT) k =>
    let step := steps[k]!
    let stepVid := baseId + k
    let stepInps := step.inputRefs.map fun r => if r == 0 then xVid else baseId + (r - 1)
    (accN.push { name := step.nodeName lbl, op := .core step.op, inputs := stepInps, outputs := #[(stepVid, step.outTy)] },
     accT.push (stepVid, step.outTy))
  ) (nodes, tyOf)
  (nodes', tyOf', baseId + steps.size, baseId + steps.size - 1)

private def emitWave6NodeSteps (lbl : String) (steps : Array Wave6NodeStep)
    (nodes : Array (IRNode HighOp)) (tyOf : Array (ValueId × TensorType)) :
    Array (IRNode HighOp) × Array (ValueId × TensorType) :=
  steps.foldl (fun (accN, accT) step =>
    (accN.push { name := step.nodeName lbl, op := step.op, inputs := step.inputs, outputs := step.outputs },
     step.outputs.foldl (fun t p => t.push p) accT)
  ) (nodes, tyOf)

/-- Lower Wave 6 ONNX `ConvTranspose` via `planConvTransposeWave6` + `computePolyphaseAxisGeometryWave6`
    + `lowerRectDepthToSpaceSteps` into `Wave6NodeStep`s (zero `nd`/`ctx`/`lbl` dependence).
    Plan/pad/polyphase-axis geometry is proved; host-side packing & tiling are outside semantic proof scope. -/
private def buildConvTransposeWave6Steps
    (attrs : Array OnnxAttribute) (inps : Array String) (allowViewOps : Bool)
    (consts : Array (String × RawConst)) (xVid0 : ValueId) (xTy0 : TensorType)
    (nextId0 : ValueId) (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array Wave6NodeStep × ValueId × Nat × Array String) := do
  if inps.size < 2 then
    throw "ConvTranspose requires at least 2 inputs (X, W)"
  if inps.size > 3 && !(inps.extract 3 inps.size).all String.isEmpty then
    throw s!"ConvTranspose expects at most 3 inputs (X, W[, B]), got {inps.size}"
  if inps[1]!.isEmpty then
    throw "ConvTranspose missing weight input"
  let some wc := lookupAssoc consts inps[1]!
    | throw s!"ConvTranspose weight '{inps[1]!}' must be a constant initializer"
  let hasBiasInp := inps.size >= 3 && !inps[2]!.isEmpty
  let bConst? : Option RawConst ←
    if hasBiasInp then
      let some bc := lookupAssoc consts inps[2]!
        | throw s!"ConvTranspose bias '{inps[2]!}' must be a constant initializer"
      pure (some bc)
    else
      pure none
  let plan ← planConvTransposeWave6 attrs xTy0.shape wc.dims (bConst?.map (·.dims)) allowViewOps
  let mut sfUsed := sfUsed0
  let mut sfCounted := sfCounted0
  let wRaw ← wc.float64s
  if wc.isFromSafeTensors && !sfCounted.contains inps[1]! then
    sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
  if wRaw.size != plan.cin * plan.coutPerG * plan.kh * plan.kw then
    throw s!"ConvTranspose weight element count {wRaw.size} != {plan.cin * plan.coutPerG * plan.kh * plan.kw}"
  let bRaw? : Option (Array Float) ← match bConst? with
    | some bc =>
      let bs ← bc.float64s
      if bc.isFromSafeTensors && !sfCounted.contains inps[2]! then
        sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[2]!
      if bs.size != plan.cout then
        throw s!"ConvTranspose bias length {bs.size} != Cout={plan.cout}"
      pure (some bs)
    | none => pure none

  let pt := plan.pads[0]!; let pl := plan.pads[1]!
  let mut yTaps : Array (Nat × Nat × Int) := #[]
  for byIdx in [:plan.sh] do
    for ky in [:plan.kh] do
      let numH : Int := (byIdx : Int) + (pt : Int) - (ky : Int) * (plan.dh : Int)
      if numH % (plan.sh : Int) == 0 then
        yTaps := yTaps.push (byIdx, ky, numH / (plan.sh : Int))
  let mut xTaps : Array (Nat × Nat × Int) := #[]
  for bxIdx in [:plan.sw] do
    for kx in [:plan.kw] do
      let numW : Int := (bxIdx : Int) + (pl : Int) - (kx : Int) * (plan.dw : Int)
      if numW % (plan.sw : Int) == 0 then
        xTaps := xTaps.push (bxIdx, kx, numW / (plan.sw : Int))

  let mut minDy : Int := if yTaps.isEmpty then 0 else yTaps[0]!.2.2
  let mut maxDy : Int := minDy
  for (_, _, dy) in yTaps do
    if dy < minDy then minDy := dy
    if dy > maxDy then maxDy := dy
  let mut minDx : Int := if xTaps.isEmpty then 0 else xTaps[0]!.2.2
  let mut maxDx : Int := minDx
  for (_, _, dx) in xTaps do
    if dx < minDx then minDx := dx
    if dx > maxDx then maxDx := dx

  let hGrid := ceilDiv plan.ho plan.sh
  let wGrid := ceilDiv plan.wo plan.sw
  let (convPt, convPb, pkH, convH) := computePolyphaseAxisGeometryWave6 plan.h hGrid minDy maxDy
  let (convPl, convPr, pkW, convW) := computePolyphaseAxisGeometryWave6 plan.w wGrid minDx maxDx

  let needsShuffle := plan.sh > 1 || plan.sw > 1
  let useCrd := plan.group > 1 && needsShuffle
  let phases := plan.sh * plan.sw
  let coutPoly := plan.cout * phases

  let wPoly : Array Float := Id.run do
    let mut arr := Array.replicate (coutPoly * plan.cinPerG * pkH * pkW) 0.0
    for gi in [:plan.group] do
      for icg in [:plan.cinPerG] do
        let ic := gi * plan.cinPerG + icg
        for ocg in [:plan.coutPerG] do
          let oc := gi * plan.coutPerG + ocg
          for (byIdx, ky, dy) in yTaps do
            let pky := (dy + (convPt : Int)).toNat
            for (bxIdx, kx, dx) in xTaps do
              let pkx := (dx + (convPl : Int)).toNat
              let ocPoly :=
                if useCrd then (oc * plan.sh + byIdx) * plan.sw + bxIdx
                else (byIdx * plan.sw + bxIdx) * plan.cout + oc
              let srcIdx := ((ic * plan.coutPerG + ocg) * plan.kh + ky) * plan.kw + kx
              let dstIdx := ((ocPoly * plan.cinPerG + icg) * pkH + pky) * pkW + pkx
              arr := arr.set! dstIdx wRaw[srcIdx]!
    return arr

  let mut steps : Array Wave6NodeStep := #[]
  let mut nextId := nextId0
  let wVid := nextId; nextId := nextId + 1
  let wTy : TensorType := { shape := #[coutPoly, plan.cinPerG, pkH, pkW], dtype := .f32 }
  steps := steps.push {
    suffix := "w", op := .core (.const (.f32 wPoly)), inputs := #[], outputs := #[(wVid, wTy)]
  }
  let mut convInps : Array ValueId := #[xVid0, wVid]
  let mut hasBias := false
  if let some bRaw := bRaw? then
    let bPoly : Array Float := Id.run do
      let mut arr := Array.replicate coutPoly 0.0
      for oc in [:plan.cout] do
        let bv := bRaw[oc]!
        for byIdx in [:plan.sh] do
          for bxIdx in [:plan.sw] do
            let ocPoly :=
              if useCrd then (oc * plan.sh + byIdx) * plan.sw + bxIdx
              else (byIdx * plan.sw + bxIdx) * plan.cout + oc
            arr := arr.set! ocPoly bv
      return arr
    let bVid := nextId; nextId := nextId + 1
    let bTy : TensorType := { shape := #[coutPoly], dtype := .f32 }
    steps := steps.push {
      suffix := "b", op := .core (.const (.f32 bPoly)), inputs := #[], outputs := #[(bVid, bTy)]
    }
    convInps := convInps.push bVid
    hasBias := true

  let needsFinalCrop :=
    if needsShuffle then hGrid * plan.sh != plan.ho || wGrid * plan.sw != plan.wo
    else convH != plan.ho || convW != plan.wo
  let convOutVid := nextId; nextId := nextId + 1
  let convOutTy : TensorType := { shape := #[1, coutPoly, convH, convW], dtype := .fp16 }
  steps := steps.push {
    suffix := if !needsShuffle && !needsFinalCrop then "" else "conv"
    op := .core (.conv pkH pkW 1 1 #[convPt, convPl, convPb, convPr] plan.group hasBias .none)
    inputs := convInps
    outputs := #[(convOutVid, convOutTy)]
  }

  let finalVid ←
    if needsShuffle then
      let (shufInVid, shufInTy) ←
        if convH > hGrid || convW > wGrid then
          let pv := nextId; nextId := nextId + 1
          let pTy : TensorType := { shape := #[1, coutPoly, hGrid, wGrid], dtype := .fp16 }
          steps := steps.push {
            suffix := "presl"
            op := .core (.slice #[0, 0, 0, 0] #[1, coutPoly, hGrid, wGrid] #[1, 1, 1, 1])
            inputs := #[convOutVid]
            outputs := #[(pv, pTy)]
          }
          pure (pv, pTy)
        else
          pure (convOutVid, convOutTy)
      let d2sMode := if useCrd then DepthToSpaceMode.crd else DepthToSpaceMode.dcr
      let d2sTag := if needsFinalCrop then "d2s" else ""
      let d2sTyped ← lowerRectDepthToSpaceSteps shufInTy.dtype coutPoly hGrid wGrid plan.sh plan.sw d2sMode d2sTag
      let d2sBase := nextId
      for k in [:d2sTyped.size] do
        let st := d2sTyped[k]!
        let stepVid := d2sBase + k
        let stepInps := st.inputRefs.map fun r => if r == 0 then shufInVid else d2sBase + (r - 1)
        steps := steps.push {
          suffix := st.suffix
          op := .core st.op
          inputs := stepInps
          outputs := #[(stepVid, st.outTy)]
        }
      let d2sVid := if d2sTyped.isEmpty then shufInVid else d2sBase + d2sTyped.size - 1
      nextId := d2sBase + d2sTyped.size
      if needsFinalCrop then
        let cv := nextId; nextId := nextId + 1
        let cTy : TensorType := { shape := #[1, plan.cout, plan.ho, plan.wo], dtype := .fp16 }
        steps := steps.push {
          suffix := ""
          op := .core (.slice #[0, 0, 0, 0] #[1, plan.cout, plan.ho, plan.wo] #[1, 1, 1, 1])
          inputs := #[d2sVid]
          outputs := #[(cv, cTy)]
        }
        pure cv
      else
        pure d2sVid
    else if needsFinalCrop then
      let cv := nextId; nextId := nextId + 1
      let cTy : TensorType := { shape := #[1, plan.cout, plan.ho, plan.wo], dtype := .fp16 }
      steps := steps.push {
        suffix := ""
        op := .core (.slice #[0, 0, 0, 0] #[1, plan.cout, plan.ho, plan.wo] #[1, 1, 1, 1])
        inputs := #[convOutVid]
        outputs := #[(cv, cTy)]
      }
      pure cv
    else
      pure convOutVid
  pure (finalVid, steps, nextId, sfUsed, sfCounted)

-- ============================================================================
-- Phase D Helpers: Comparisons, Logical Ops, Where, ArgMax/ArgMin, Cast
-- ============================================================================

private def validateFiniteFp16ArrayLower (vals : Array Float) (ctx : String) : Except String Unit := do
  for i in [:vals.size] do
    let _ ← validateFiniteFp16ScalarLower vals[i]! s!"{ctx}[{i}]"

private def canonZeroFloats (vals : Array Float) : Array Float :=
  vals.map fun v => if v == 0.0 then 0.0 else v

/-- Compute row-major flat index into a tensor of logical `shape` (right-aligned with leading `1`s)
    corresponding to output multi-index `outCoords`. -/
private def broadcastFlatIndex (shape outCoords : Array Nat) : Nat := Id.run do
  let outRank := outCoords.size
  let inRank := shape.size
  let offset := outRank - inRank
  let mut idx : Nat := 0
  for j in [:inRank] do
    let d := shape[j]!
    let c := if d == 1 then 0 else outCoords[offset + j]!
    idx := idx * d + c
  return idx

/-- Unflatten row-major flat index `flat` into coordinates for `shape`. -/
private def unflattenCoords (shape : Array Nat) (flat : Nat) : Array Nat := Id.run do
  let rank := shape.size
  let mut coords := Array.replicate rank 0
  let mut rem := flat
  for step in [:rank] do
    let ax := rank - 1 - step
    let d := shape[ax]!
    coords := coords.set! ax (rem % d)
    rem := rem / d
  return coords

/-- Constant-fold a broadcast binary operation `f` over two constant arrays with ONNX shapes `shA`, `shB`. -/
private def evalConstBinary {α β : Type} [Inhabited α]
    (shA shB : Array Nat) (valsA valsB : Array α) (f : α → α → β) (ctx : String) :
    Except String (Array Nat × Array β) := do
  let nA ← shapeProductChecked shA s!"{ctx} LHS"
  let nB ← shapeProductChecked shB s!"{ctx} RHS"
  if nA == 0 || nB == 0 then
    throw s!"{ctx}: zero-dimension constant tensor is not supported (shapes {shA.toList}, {shB.toList})"
  if valsA.size != nA then
    throw s!"{ctx}: constant LHS element count {valsA.size} != shape product {nA}"
  if valsB.size != nB then
    throw s!"{ctx}: constant RHS element count {valsB.size} != shape product {nB}"
  let outShape ← match broadcastShapes shA shB with
    | .ok s => pure s
    | .error e => throw s!"{ctx}: {e}"
  let total ← shapeProductChecked outShape s!"{ctx} output"
  let mut out : Array β := Array.mkEmpty total
  for flat in [:total] do
    let coords := unflattenCoords outShape flat
    let iA := broadcastFlatIndex shA coords
    let iB := broadcastFlatIndex shB coords
    out := out.push (f valsA[iA]! valsB[iB]!)
  pure (outShape, out)

/-- Constant-fold 3-way broadcast `Where(cond, X, Y)` with exact value selection. -/
private def evalConstWhere {α : Type} [Inhabited α]
    (shC shX shY : Array Nat) (conds : Array Bool) (valsX valsY : Array α) (ctx : String) :
    Except String (Array Nat × Array α) := do
  let nC ← shapeProductChecked shC s!"{ctx} condition"
  let nX ← shapeProductChecked shX s!"{ctx} X"
  let nY ← shapeProductChecked shY s!"{ctx} Y"
  if nC == 0 || nX == 0 || nY == 0 then
    throw s!"{ctx}: zero-dimension constant tensor is not supported (shapes {shC.toList}, {shX.toList}, {shY.toList})"
  if conds.size != nC then
    throw s!"{ctx}: Where condition element count {conds.size} != shape product {nC}"
  if valsX.size != nX then
    throw s!"{ctx}: Where X element count {valsX.size} != shape product {nX}"
  if valsY.size != nY then
    throw s!"{ctx}: Where Y element count {valsY.size} != shape product {nY}"
  let shCX ← match broadcastShapes shC shX with
    | .ok s => pure s
    | .error e => throw s!"{ctx}: {e}"
  let outShape ← match broadcastShapes shCX shY with
    | .ok s => pure s
    | .error e => throw s!"{ctx}: {e}"
  let total ← shapeProductChecked outShape s!"{ctx} output"
  let mut out : Array α := Array.mkEmpty total
  for flat in [:total] do
    let coords := unflattenCoords outShape flat
    let iC := broadcastFlatIndex shC coords
    let iX := broadcastFlatIndex shX coords
    let iY := broadcastFlatIndex shY coords
    out := out.push (if conds[iC]! then valsX[iX]! else valsY[iY]!)
  pure (outShape, out)

/-- Constant-fold `ArgMax` / `ArgMin` along normalized `axis` (`keepdims=1`). -/
private def evalConstArgExtremum {α : Type} [Inhabited α]
    (vals : Array α) (dims : Array Nat) (axis : Nat) (better : α → α → Bool) (ctx : String) :
    Except String (Array Nat × Array Int) := do
  let total ← shapeProductChecked dims s!"{ctx} input"
  if total == 0 then
    throw s!"{ctx}: zero-dimension constant tensor is not supported (shape {dims.toList})"
  if vals.size != total then
    throw s!"{ctx}: constant input element count {vals.size} != shape product {total}"
  let axisDim := dims[axis]!
  if axisDim == 0 || axisDim > 2048 then
    throw s!"{ctx}: axis {axis} dimension {axisDim} must be in 1..2048"
  let outShape := dims.set! axis 1
  let outTotal ← shapeProductChecked outShape s!"{ctx} output"
  let mut out : Array Int := Array.mkEmpty outTotal
  for flat in [:outTotal] do
    let baseCoords := unflattenCoords outShape flat
    let mut bestIdx : Nat := 0
    let mut bestVal : α := default
    for k in [:axisDim] do
      let inCoords := baseCoords.set! axis k
      let mut inFlat : Nat := 0
      for j in [:dims.size] do
        inFlat := inFlat * dims[j]! + inCoords[j]!
      let v := vals[inFlat]!
      if k == 0 then
        bestVal := v
        bestIdx := 0
      else if better v bestVal then
        bestVal := v
        bestIdx := k
    out := out.push (bestIdx : Int)
  pure (outShape, out)

private def isIntCastType (toType : Nat) : Bool :=
  toType == 2 || toType == 3 || toType == 5 || toType == 6 || toType == 7

/-- Constant-fold ONNX `Cast(c, to=toType)` with exact truncation toward zero + range checking for integer targets. -/
private def evalConstCast (c : RawConst) (outName : String) (toType : Nat) (ctx : String) :
    Except String RawConst := do
  if toType == onnxFloat16 then
    let vals ← c.numericFloat64s
    let mut out : Array Float := Array.mkEmpty vals.size
    for i in [:vals.size] do
      let h ← validateFiniteFp16ScalarLower vals[i]! s!"{ctx}[{i}]"
      out := out.push (f16ToFloat h)
    pure { name := outName, dims := c.dims, payload := .inlineF64 out }
  else if toType == onnxFloat then
    let vals ← c.numericFloat64s
    let mut out : Array Float := Array.mkEmpty vals.size
    for i in [:vals.size] do
      let v := vals[i]!
      if v.isNaN || v.isInf then
        throw s!"{ctx}: Cast to FLOAT requires finite value at index {i}"
      let f32 := f32BitsToFloat (floatToF32Bits v)
      if f32.isNaN || f32.isInf then
        throw s!"{ctx}: Cast to FLOAT overflows float32 at index {i} ({v})"
      out := out.push f32
    pure { name := outName, dims := c.dims, payload := .inlineF64 out }
  else if toType == onnxBool then
    let bs ← c.toBoolMask
    let out := bs.map fun b => if b then 1.0 else 0.0
    pure { name := outName, dims := c.dims, payload := .inlineF64 out }
  else if isIntCastType toType then
    let (minV, maxV, typeLabel) : Int × Int × String :=
      if toType == onnxUint8 then (0, 255, "UINT8")
      else if toType == onnxInt8 then (-128, 127, "INT8")
      else if toType == onnxInt16Type then (-32768, 32767, "INT16")
      else if toType == onnxInt32 then (-2147483648, 2147483647, "INT32")
      else (-9223372036854775808, 9223372036854775807, "INT64")
    match ← c.exactInt64s? with
    | some ints =>
      for i in [:ints.size] do
        let iv := ints[i]!
        if iv < minV || iv > maxV then
          throw s!"{ctx}: Cast to {typeLabel} value {iv} at index {i} out of range [{minV}, {maxV}]"
      pure { name := outName, dims := c.dims, payload := .inlineI64 ints }
    | none =>
      let vals ← c.numericFloat64s
      let mut out : Array Int := Array.mkEmpty vals.size
      for i in [:vals.size] do
        let v := vals[i]!
        if v.isNaN || v.isInf then
          throw s!"{ctx}: Cast to {typeLabel} requires finite value at index {i}"
        let t := if v >= 0.0 then Float.floor v else -(Float.floor (-v))
        let iv : Int ←
          if toType == onnxInt64 then
            if t < -9223372036854775808.0 || t >= 9223372036854775808.0 then
              throw s!"{ctx}: Cast to INT64 value {v} at index {i} out of range [{minV}, {maxV}]"
            if t >= 0.0 then
              pure (t.toUInt64.toNat : Int)
            else if t == -9223372036854775808.0 then
              pure (-9223372036854775808)
            else
              pure (-(((-t).toUInt64.toNat) : Int))
          else
            if t < Float.ofInt minV || t > Float.ofInt maxV then
              throw s!"{ctx}: Cast to {typeLabel} value {v} at index {i} out of range [{minV}, {maxV}]"
            let iv0 : Int :=
              if t >= 0.0 then (t.toUInt64.toNat : Int)
              else -(((-t).toUInt64.toNat) : Int)
            if iv0 < minV || iv0 > maxV then
              throw s!"{ctx}: Cast to {typeLabel} value {v} at index {i} out of range [{minV}, {maxV}]"
            pure iv0
        out := out.push iv
      pure { name := outName, dims := c.dims, payload := .inlineI64 out }
  else
    throw s!"{ctx}: unsupported Cast target data_type {toType}"

-- ============================================================================
-- Phase E Helpers: InstanceNorm, GroupNorm, LogSoftmax, Activations, Gather
-- ============================================================================

/-- Bypass round-trip 4D->3D->4D reshape for 3D `BatchNormalization` so `HighFuse` folds Conv1d+BN1d in f64. -/
private def findBypassedReshape4D
    (nds : Array (IRNode HighOp)) (tyM : Array (ValueId × TensorType))
    (xVid0 : ValueId) (x4Shape : Array Nat) : Option (ValueId × TensorType) := Id.run do
  for prevNd in nds do
    if prevNd.outputs.size == 1 && prevNd.outputs[0]!.1 == xVid0 then
      match prevNd.op with
      | .core (.reshape _) =>
        if prevNd.inputs.size == 1 then
          let origVid := prevNd.inputs[0]!
          match tyM.find? (fun p => p.1 == origVid) with
          | some (_, origTy) =>
            if origTy.shape == x4Shape then
              return some (origVid, origTy)
          | none => pure ()
      | _ => pure ()
  return none

/-- Inspect the logical shape of a normalization parameter (`scale` or `B`) from `consts` or runtime `valOf`. -/
private def lookupParamShapeWave6
    (consts : Array (String × RawConst)) (valOf : Array (String × ValueId))
    (tyOf : Array (ValueId × TensorType)) (nm paramLbl : String) : Except String (Array Nat) := do
  match lookupAssoc consts nm with
  | some cs => pure cs.dims
  | none =>
    let some vid := lookupAssoc valOf nm
      | throw s!"({paramLbl}): unknown runtime tensor '{nm}' (missing producer or constant)"
    let some (_, ty) := tyOf.find? (fun p => p.1 == vid)
      | throw s!"({paramLbl}): internal error: missing type for SSA value %{vid}"
    pure ty.shape

/-- Apply per-channel affine `y = x * scale + B` on `[1, C, H, W]` as pure `Wave6NodeStep`s. -/
private def emitChannelAffineWave6Steps
    (xVid : ValueId) (c h w : Nat) (scaleNm biasNm tagPrefix : String)
    (consts : Array (String × RawConst)) (valOf : Array (String × ValueId))
    (tyOf : Array (ValueId × TensorType)) (nextId0 : ValueId)
    (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array Wave6NodeStep × ValueId × Nat × Array String) := do
  let xTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
  let param4D : Array Nat := #[1, c, 1, 1]
  let mut steps : Array Wave6NodeStep := #[]
  let mut nextId := nextId0
  let mut sfUsed := sfUsed0
  let mut sfCounted := sfCounted0
  let resolveParam (nm tag : String) (stps : Array Wave6NodeStep) (nid : ValueId)
      (sfU : Nat) (sfC : Array String) :
      Except String (ValueId × Option UInt16 × Array Wave6NodeStep × ValueId × Nat × Array String) := do
    match lookupAssoc consts nm with
    | some cs =>
      if !isValidChannelParamShapeWave6 cs.dims c then
        throw s!"{tag} '{nm}' shape {cs.dims.toList} incompatible with C={c} (expected [{c}] or [1,{c},1,1])"
      let vals := canonZeroFloats (← cs.numericFloat64s)
      if vals.size != c then
        throw s!"{tag} '{nm}' element count {vals.size} != C={c}"
      validateFiniteFp16ArrayLower vals tag
      let (sfU', sfC') :=
        if cs.isFromSafeTensors && !sfC.contains nm then (sfU + 1, sfC.push nm) else (sfU, sfC)
      let b0 := floatToF16CanonicalZero vals[0]!
      let unif? := if vals.all (fun v => floatToF16CanonicalZero v == b0) then some b0 else none
      let vid := nid
      let ty : TensorType := { shape := param4D, dtype := .f32 }
      let stps' := stps.push {
        suffix := joinWave6Tag tagPrefix s!"{tag}_c"
        op := .core (.const (.f32 vals))
        inputs := #[]
        outputs := #[(vid, ty)]
      }
      pure (vid, unif?, stps', nid + 1, sfU', sfC')
    | none =>
      let some vid := lookupAssoc valOf nm
        | throw s!"unknown runtime tensor '{nm}' (missing producer or constant)"
      let some (_, ty) := tyOf.find? (fun p => p.1 == vid)
        | throw s!"internal error: missing type for SSA value %{vid}"
      if !isValidChannelParamShapeWave6 ty.shape c then
        throw s!"runtime {tag} '{nm}' shape {ty.shape.toList} incompatible with C={c} (expected [{c}] or [1,{c},1,1])"
      if ty.shape == param4D then
        pure (vid, none, stps, nid, sfU, sfC)
      else
        let rVid := nid
        let rTy : TensorType := { shape := param4D, dtype := ty.dtype }
        let stps' := stps.push {
          suffix := joinWave6Tag tagPrefix s!"{tag}_rs"
          op := .core (.reshape param4D)
          inputs := #[vid]
          outputs := #[(rVid, rTy)]
        }
        pure (rVid, none, stps', nid + 1, sfU, sfC)
  let (scVid, scUnif?, stps1, nid1, sfU1, sfC1) ← resolveParam scaleNm "scale" steps nextId sfUsed sfCounted
  let (bVid, bUnif?, stps2, nid2, sfU2, sfC2) ← resolveParam biasNm "B" stps1 nid1 sfU1 sfC1
  steps := stps2; nextId := nid2; sfUsed := sfU2; sfCounted := sfC2
  let skipScale := scUnif? == some f16PosOne
  let skipBias := bUnif? == some f16PosZero
  if skipScale && skipBias then
    return (xVid, steps, nextId, sfUsed, sfCounted)
  let mut curVid := xVid
  if !skipScale then
    let sv := nextId; nextId := nextId + 1
    steps := steps.push {
      suffix := if skipBias then tagPrefix else joinWave6Tag tagPrefix "scale"
      op := .core (.elemBinary .mul)
      inputs := #[curVid, scVid]
      outputs := #[(sv, xTy)]
    }
    curVid := sv
  if !skipBias then
    let bv := nextId; nextId := nextId + 1
    steps := steps.push {
      suffix := tagPrefix
      op := .core (.elemBinary .add)
      inputs := #[curVid, bVid]
      outputs := #[(bv, xTy)]
    }
    curVid := bv
  pure (curVid, steps, nextId, sfUsed, sfCounted)

/-- Lower Wave 6 ONNX `InstanceNormalization` or `GroupNormalization` via `planInstanceNormWave6` /
    `planGroupNormWave6` + `buildSpatialNormCoreWave6Steps` into pure `Wave6NodeStep`s
    (zero `nd`/`ctx`/`lbl` dependence). Spatial norm core is proved; `G < C` reshape wrapper and
    per-channel affine tails are outside semantic proof scope. -/
private def buildInstanceOrGroupNormWave6Steps
    (isGroup : Bool) (attrs : Array OnnxAttribute) (inps : Array String) (outputs : Array String)
    (allowViewOps : Bool) (xVid : ValueId) (xTy : TensorType)
    (consts : Array (String × RawConst)) (valOf : Array (String × ValueId))
    (tyOf : Array (ValueId × TensorType)) (nextId0 : ValueId)
    (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array Wave6NodeStep × ValueId × Nat × Array String) := do
  let opName := if isGroup then "GroupNormalization" else "InstanceNormalization"
  if outputs.size > 1 && !(outputs.extract 1 outputs.size).all String.isEmpty then
    throw s!"{opName} expects 1 output, got {outputs.size}"
  let scDims ← lookupParamShapeWave6 consts valOf tyOf inps[1]! "scale"
  let bDims ← lookupParamShapeWave6 consts valOf tyOf inps[2]! "B"
  if !isGroup then
    let plan ← planInstanceNormWave6 attrs xTy.shape scDims bDims
    let (normVid, spSteps, nid1) := buildSpatialNormCoreWave6Steps xVid plan.c plan.h plan.w plan.epsBits "" nextId0
    let (outVid, affSteps, nid2, sfU, sfC) ← emitChannelAffineWave6Steps normVid plan.c plan.h plan.w
      inps[1]! inps[2]! "" consts valOf tyOf nid1 sfUsed0 sfCounted0
    pure (outVid, spSteps ++ affSteps, nid2, sfU, sfC)
  else
    let plan ← planGroupNormWave6 attrs xTy.shape scDims bDims allowViewOps
    if plan.degenerateToIN then
      let (normVid, spSteps, nid1) := buildSpatialNormCoreWave6Steps xVid plan.c plan.h plan.w plan.epsBits "" nextId0
      let (outVid, affSteps, nid2, sfU, sfC) ← emitChannelAffineWave6Steps normVid plan.c plan.h plan.w
        inps[1]! inps[2]! "" consts valOf tyOf nid1 sfUsed0 sfCounted0
      pure (outVid, spSteps ++ affSteps, nid2, sfU, sfC)
    else
      let gTy : TensorType := { shape := plan.groupShape, dtype := .fp16 }
      let cTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
      let xGVid := nextId0
      let mut steps : Array Wave6NodeStep := #[{
        suffix := "grp_in", op := .core (.reshape plan.groupShape), inputs := #[xVid], outputs := #[(xGVid, gTy)]
      }]
      let (normGVid, spSteps, nid2) := buildSpatialNormCoreWave6Steps xGVid plan.numGroups plan.gh plan.w plan.epsBits "gn" (xGVid + 1)
      steps := steps ++ spSteps
      if !plan.isPerChannel then
        let (affGVid, affSteps, nid3, sfU, sfC) ← emitChannelAffineWave6Steps normGVid plan.numGroups plan.gh plan.w
          inps[1]! inps[2]! "aff" consts valOf tyOf nid2 sfUsed0 sfCounted0
        steps := steps ++ affSteps
        let outVid := nid3
        steps := steps.push {
          suffix := "", op := .core (.reshape cTy.shape), inputs := #[affGVid], outputs := #[(outVid, cTy)]
        }
        pure (outVid, steps, outVid + 1, sfU, sfC)
      else
        let normCVid := nid2
        steps := steps.push {
          suffix := "grp_out", op := .core (.reshape cTy.shape), inputs := #[normGVid], outputs := #[(normCVid, cTy)]
        }
        let (outVid, affSteps, nid4, sfU, sfC) ← emitChannelAffineWave6Steps normCVid plan.c plan.h plan.w
          inps[1]! inps[2]! "" consts valOf tyOf (normCVid + 1) sfUsed0 sfCounted0
        pure (outVid, steps ++ affSteps, nid4, sfU, sfC)


/-- Lower arbitrary unaligned 4D Gather along axis 3 (`W`) via `<= 128`-tiled `H <-> W` transpose,
    axis-2 contiguous-run `slice` + `concat`, and inverse `H <-> W` transpose into `Wave6NodeStep`s. -/
private def emitGatherAxis3TiledWave6Steps
    (xVid0 : ValueId) (xTy0 : TensorType) (runs : Array (Nat × Nat)) (wOut : Nat) (nextId0 : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId := Id.run do
  let c := xTy0.shape[1]!; let h := xTy0.shape[2]!; let w := xTy0.shape[3]!
  let mut steps : Array Wave6NodeStep := #[]
  let mut nextId := nextId0
  let hStep := min h 128
  let nH := ceilDiv h hStep
  let mut hBandVids : Array ValueId := Array.mkEmpty nH
  for hi in [:nH] do
    let y0 := hi * hStep; let y1 := min h (y0 + hStep); let bh := y1 - y0
    let tag := if nH == 1 then "w" else s!"hb{hi}"
    let mut bandInV := xVid0
    if nH > 1 then
      let sv := nextId; nextId := nextId + 1
      let slTy : TensorType := { shape := #[1, c, bh, w], dtype := xTy0.dtype }
      steps := steps.push {
        suffix := s!"{tag}_hsl"
        op := .core (.slice #[0, 0, y0, 0] #[1, c, y1, w] #[1, 1, 1, 1])
        inputs := #[xVid0]
        outputs := #[(sv, slTy)]
      }
      bandInV := sv
    let mut trInV : ValueId := bandInV
    if w <= 128 then
      let tv := nextId; nextId := nextId + 1
      let tTy : TensorType := { shape := #[1, c, w, bh], dtype := xTy0.dtype }
      steps := steps.push {
        suffix := s!"{tag}_tr1"
        op := .core (.transpose #[0, 1, 3, 2])
        inputs := #[bandInV]
        outputs := #[(tv, tTy)]
      }
      trInV := tv
    else
      let nWIn := ceilDiv w 128
      let mut inChunks : Array ValueId := Array.mkEmpty nWIn
      for wi in [:nWIn] do
        let x0 := wi * 128; let x1 := min w (x0 + 128); let bw := x1 - x0
        let sv := nextId; nextId := nextId + 1
        let slTy : TensorType := { shape := #[1, c, bh, bw], dtype := xTy0.dtype }
        steps := steps.push {
          suffix := s!"{tag}_wsl_{wi}"
          op := .core (.slice #[0, 0, 0, x0] #[1, c, bh, x1] #[1, 1, 1, 1])
          inputs := #[bandInV]
          outputs := #[(sv, slTy)]
        }
        let tv := nextId; nextId := nextId + 1
        let tTy : TensorType := { shape := #[1, c, bw, bh], dtype := xTy0.dtype }
        steps := steps.push {
          suffix := s!"{tag}_tr1_{wi}"
          op := .core (.transpose #[0, 1, 3, 2])
          inputs := #[sv]
          outputs := #[(tv, tTy)]
        }
        inChunks := inChunks.push tv
      let cv := nextId; nextId := nextId + 1
      let cTy : TensorType := { shape := #[1, c, w, bh], dtype := xTy0.dtype }
      steps := steps.push {
        suffix := s!"{tag}_in_cat"
        op := .core (.concat 2)
        inputs := inChunks
        outputs := #[(cv, cTy)]
      }
      trInV := cv
    let (gTrV, gSteps, nid2) := buildAxisGatherRunsWave6Steps trInV #[1, c, w, bh] xTy0.dtype 2
      runs wOut s!"{tag}_g" nextId
    steps := steps ++ gSteps; nextId := nid2
    let mut bandOutV : ValueId := gTrV
    if bh == 1 && wOut == 1 then
      bandOutV := gTrV
    else if wOut <= 128 then
      let needsGuard := nH == 1 &&
        match planTranspose { n := 1, c := c, h := wOut, w := bh } #[0, 1, 3, 2] with
        | .ok _ => false
        | .error _ => true
      let tv := nextId; nextId := nextId + 1
      let tTy : TensorType := { shape := #[1, c, bh, wOut], dtype := xTy0.dtype }
      steps := steps.push {
        suffix := if nH == 1 && !needsGuard then "" else s!"{tag}_tr2"
        op := .core (.transpose #[0, 1, 3, 2])
        inputs := #[gTrV]
        outputs := #[(tv, tTy)]
      }
      if needsGuard then
        let cv := nextId; nextId := nextId + 1
        steps := steps.push {
          suffix := ""
          op := .core (.lut .copy)
          inputs := #[tv]
          outputs := #[(cv, tTy)]
        }
        bandOutV := cv
      else
        bandOutV := tv
    else
      let nWOut := ceilDiv wOut 128
      let mut outChunks : Array ValueId := Array.mkEmpty nWOut
      for wi in [:nWOut] do
        let x0 := wi * 128; let x1 := min wOut (x0 + 128); let bwOut := x1 - x0
        let sv := nextId; nextId := nextId + 1
        let slTy : TensorType := { shape := #[1, c, bwOut, bh], dtype := xTy0.dtype }
        steps := steps.push {
          suffix := s!"{tag}_osl_{wi}"
          op := .core (.slice #[0, 0, x0, 0] #[1, c, x1, bh] #[1, 1, 1, 1])
          inputs := #[gTrV]
          outputs := #[(sv, slTy)]
        }
        let tv := nextId; nextId := nextId + 1
        let tTy : TensorType := { shape := #[1, c, bh, bwOut], dtype := xTy0.dtype }
        steps := steps.push {
          suffix := s!"{tag}_tr2_{wi}"
          op := .core (.transpose #[0, 1, 3, 2])
          inputs := #[sv]
          outputs := #[(tv, tTy)]
        }
        outChunks := outChunks.push tv
      let cv := nextId; nextId := nextId + 1
      let cTy : TensorType := { shape := #[1, c, bh, wOut], dtype := xTy0.dtype }
      steps := steps.push {
        suffix := if nH == 1 then "" else s!"{tag}_wcat"
        op := .core (.concat 3)
        inputs := outChunks
        outputs := #[(cv, cTy)]
      }
      bandOutV := cv
    hBandVids := hBandVids.push bandOutV
  if hBandVids.size == 1 then
    return (hBandVids[0]!, steps, nextId)
  else
    let fv := nextId; nextId := nextId + 1
    let fTy : TensorType := { shape := #[1, c, h, wOut], dtype := xTy0.dtype }
    steps := steps.push {
      suffix := ""
      op := .core (.concat 2)
      inputs := hBandVids
      outputs := #[(fv, fTy)]
    }
    return (fv, steps, nextId)

/-- Constant-fold ONNX `Gather(dataCs, rawIdx)` using verified axis/index/output-shape helpers. -/
private def buildGatherConstWave6
    (attrs : Array OnnxAttribute) (out0 : String) (dataCs : RawConst)
    (idxDims : Array Nat) (rawIdx : Array Int) : Except String RawConst := do
  let rank := dataCs.dims.size
  let axis0 := attrIntWave6 attrs "axis" 0
  let axis ← normalizeGatherAxisWave6 axis0 rank
  let dataTotal ← shapeProductChecked dataCs.dims "Gather data"
  if dataTotal == 0 then
    throw s!"Gather zero-dimension constant data is not supported (shape {dataCs.dims.toList})"
  let axisDim := dataCs.dims[axis]!
  let normIdx ← normalizeGatherIndicesWave6 rawIdx axisDim axis
  let outShape := computeGatherOutShapeWave6 dataCs.dims idxDims axis
  let idxTotal := normIdx.size
  let mut outerSize : Nat := 1
  for i in [:axis] do outerSize := outerSize * dataCs.dims[i]!
  let mut innerSize : Nat := 1
  for i in [axis + 1:rank] do innerSize := innerSize * dataCs.dims[i]!
  let outTotal := outerSize * idxTotal * innerSize
  let outPayload ← match ← dataCs.exactInt64s? with
    | some dataInts =>
      if dataInts.size != dataTotal then
        throw s!"Gather constant data element count {dataInts.size} != shape product {dataTotal}"
      let mut out : Array Int := Array.mkEmpty outTotal
      for o in [:outerSize] do
        for j in [:idxTotal] do
          let base := (o * axisDim + normIdx[j]!) * innerSize
          for i in [:innerSize] do
            out := out.push dataInts[base + i]!
      pure (RawConstPayload.inlineI64 out)
    | none =>
      let dataFs ← dataCs.numericFloat64s
      if dataFs.size != dataTotal then
        throw s!"Gather constant data element count {dataFs.size} != shape product {dataTotal}"
      let mut out : Array Float := Array.mkEmpty outTotal
      for o in [:outerSize] do
        for j in [:idxTotal] do
          let base := (o * axisDim + normIdx[j]!) * innerSize
          for i in [:innerSize] do
            out := out.push dataFs[base + i]!
      pure (RawConstPayload.inlineF64 out)
  pure { name := out0, dims := outShape, payload := outPayload }

/-- Lower Wave 6 runtime 4D `Gather` via `planRuntimeGatherWave6` into `Wave6NodeStep`s
    (`none` output `ValueId` signals zero-cost identity alias elision). Direct `buildAxisGatherRunsWave6Steps`
    is proved; unaligned axis-3 tiled `Gather` (`emitGatherAxis3TiledWave6Steps`) is outside semantic proof scope. -/
private def buildGatherRuntimeWave6Steps
    (attrs : Array OnnxAttribute) (xVid : ValueId) (xTy : TensorType)
    (idxDims : Array Nat) (rawIdx : Array Int) (allowViewOps : Bool) (nextId0 : ValueId) :
    Except String (Option ValueId × Array Wave6NodeStep × ValueId) := do
  let plan ← planRuntimeGatherWave6 attrs xTy.shape idxDims rawIdx allowViewOps
  if plan.isIdentityElide then
    return (none, #[], nextId0)
  if plan.axis == 1 || plan.axis == 2 then
    let (outVid, steps, nid') := buildAxisGatherRunsWave6Steps xVid xTy.shape xTy.dtype plan.axis
      plan.runs plan.normIdx.size "" nextId0
    pure (some outVid, steps, nid')
  else
    let (outVid, steps, nid') :=
      if plan.directWAligned then
        buildAxisGatherRunsWave6Steps xVid xTy.shape xTy.dtype 3 plan.runs plan.normIdx.size "" nextId0
      else
        emitGatherAxis3TiledWave6Steps xVid xTy plan.runs plan.normIdx.size nextId0
    pure (some outVid, steps, nid')

/-- Pack Wave 6 `Gemm` weights/bias (host-side FP64) and emit `Wave6NodeStep`s via `planGemmWave6`
    + `buildGemmCoreWave6Steps`. -/
private def buildGemmWave6Steps
    (attrs : Array OnnxAttribute) (inps : Array String) (xVid : ValueId) (xTy : TensorType)
    (consts : Array (String × RawConst)) (nextId0 : ValueId)
    (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array Wave6NodeStep × ValueId × Nat × Array String) := do
  if inps.size < 2 then throw "expected at least 2 inputs"
  let some bc := lookupAssoc consts inps[1]!
    | throw s!"weight input '{inps[1]!}' must be a constant initializer"
  let hasBiasInp := inps.size >= 3 && !inps[2]!.isEmpty
  let mut sfUsed := sfUsed0
  let mut sfCounted := sfCounted0
  let bRaw ← bc.float64s
  if bc.isFromSafeTensors && !sfCounted.contains inps[1]! then
    sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
  let cRaw? : Option (Array Float) ←
    if hasBiasInp then
      let some cc := lookupAssoc consts inps[2]!
        | throw s!"bias input '{inps[2]!}' must be a constant initializer"
      let cr ← cc.float64s
      if cc.isFromSafeTensors && !sfCounted.contains inps[2]! then
        sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[2]!
      pure (some cr)
    else
      pure none
  let plan ← planGemmWave6 attrs xTy.shape bc.dims (cRaw?.map (·.size))
  let wF64 : Array Float :=
    if plan.transB then
      bRaw.map fun v => plan.alpha * v
    else
      Id.run do
        let mut wArr : Array Float := Array.replicate (plan.cout * plan.cin) 0.0
        for c in [:plan.cin] do
          for o in [:plan.cout] do
            wArr := wArr.set! (o * plan.cin + c) (plan.alpha * bRaw[c * plan.cout + o]!)
        return wArr
  let mut steps : Array Wave6NodeStep := #[]
  let mut nextId := nextId0
  let wVid := nextId; nextId := nextId + 1
  let wTy : TensorType := { shape := #[plan.cout, plan.cin, 1, 1], dtype := .f32 }
  steps := steps.push { suffix := "w", op := .core (.const (.f32 wF64)), inputs := #[], outputs := #[(wVid, wTy)] }
  let mut bVid? : Option ValueId := none
  if let some cRaw := cRaw? then
    let bF64 : Array Float :=
      if cRaw.size == 1 then Array.replicate plan.cout (plan.beta * cRaw[0]!)
      else cRaw.map fun v => plan.beta * v
    let bVid := nextId; nextId := nextId + 1
    let bTy : TensorType := { shape := #[plan.cout], dtype := .f32 }
    steps := steps.push { suffix := "b", op := .core (.const (.f32 bF64)), inputs := #[], outputs := #[(bVid, bTy)] }
    bVid? := some bVid
  let (outVid, coreSteps, nextId') := buildGemmCoreWave6Steps plan xVid wVid bVid? nextId
  pure (outVid, steps ++ coreSteps, nextId', sfUsed, sfCounted)

/-- Pack Wave 6 static-weight `MatMul` (host-side FP64) and emit `Wave6NodeStep`s via
    `planStaticMatMulWave6` + `buildStaticMatMulCoreWave6Steps`. -/
private def buildStaticMatMulWave6Steps
    (xVid : ValueId) (xTy : TensorType) (bc : RawConst) (wName : String)
    (nextId0 : ValueId) (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array Wave6NodeStep × ValueId × Nat × Array String) := do
  let plan ← planStaticMatMulWave6 xTy.shape bc.dims
  let bRaw ← bc.float64s
  let (sfUsed, sfCounted) :=
    if bc.isFromSafeTensors && !sfCounted0.contains wName then
      (sfUsed0 + 1, sfCounted0.push wName)
    else (sfUsed0, sfCounted0)
  let wF64 : Array Float := Id.run do
    let mut arr : Array Float := Array.replicate (plan.cout * plan.cin) 0.0
    for c in [:plan.cin] do
      for o in [:plan.cout] do
        arr := arr.set! (o * plan.cin + c) bRaw[c * plan.cout + o]!
    return arr
  let wVid := nextId0
  let wTy : TensorType := { shape := #[plan.cout, plan.cin, 1, 1], dtype := .f32 }
  let (outVid, coreSteps, nextId') := buildStaticMatMulCoreWave6Steps plan xVid wVid (nextId0 + 1)
  let steps : Array Wave6NodeStep :=
    #[{ suffix := "w", op := .core (.const (.f32 wF64)), inputs := #[], outputs := #[(wVid, wTy)] }] ++ coreSteps
  pure (outVid, steps, nextId', sfUsed, sfCounted)

/-- Lower Wave 6 `DequantizeLinear` via `planDequantizeLinearWave6` + `expandZeroPointsWave6`
    + `dequantizeLinearStepsWave6` (host-side `materializeExactScales` is outside semantic proof scope). -/
private def buildDequantizeLinearWave6Steps
    (attrs : Array OnnxAttribute) (inps : Array String) (consts : Array (String × RawConst))
    (nextId0 : ValueId) : Except String (ValueId × Array Wave6NodeStep × ValueId) := do
  if inps.size < 2 then
    throw "DequantizeLinear requires at least 2 inputs (x, x_scale[, x_zero_point])"
  let some xCs := lookupAssoc consts inps[0]!
    | throw s!"DequantizeLinear x '{inps[0]!}' must be a constant quantized initializer"
  let some sCs := lookupAssoc consts inps[1]!
    | throw s!"DequantizeLinear x_scale '{inps[1]!}' must be a constant initializer"
  let xTensor ← match xCs.payload with
    | .onnx t => pure t
    | _ => throw s!"DequantizeLinear x '{inps[0]!}' must be an ONNX INT8/UINT8 initializer"
  let scales ← sCs.float64s
  let hasZp := inps.size >= 3 && !inps[2]!.isEmpty
  let zpTensor? : Option (OnnxTensor × Array Nat) ←
    if hasZp then
      let some zCs := lookupAssoc consts inps[2]!
        | throw s!"DequantizeLinear x_zero_point '{inps[2]!}' must be a constant initializer"
      match zCs.payload with
      | .onnx zt => pure (some (zt, zCs.dims))
      | _ => throw "DequantizeLinear zero_point must be an ONNX byte initializer"
    else pure none
  let zpInfo? := zpTensor?.map fun (zt, dims) => (zt.dataType, dims, dims.foldl (· * ·) 1)
  let plan ← planDequantizeLinearWave6 attrs xCs.dims xTensor.dataType sCs.dims scales.size zpInfo?
  let codesBytes ← xTensor.toByteCodes
  let zps? ← match zpTensor? with
    | none => pure none
    | some (zt, _) =>
      let zb ← zt.toByteCodes
      expandZeroPointsWave6 plan.fmt zb.data plan.cout
  let qSpec0 : QuantWeightSpec := {
    format := plan.fmt, codes := codesBytes, scales := scales, zeroPoints := zps?, palette := #[]
  }
  let qSpec := match qSpec0.materializeExactScales with
    | .ok mat => mat
    | .error _ => qSpec0
  let steps := dequantizeLinearStepsWave6 plan qSpec nextId0
  pure (nextId0 + 1, steps, nextId0 + 2)

/-- Zero-expand a constant float weight `[Cout, Cin/G, kH0, kW0]` by dilations `(dh, dw)` into
    `[Cout, Cin/G, effKH, effKW]` for verified dilated `Conv`. -/
private def expandDilatedConvWeightWave6 (plan : ConvPlan) (wRaw : Array Float) :
    Except String (Array Float) := do
  let expected := plan.cout * plan.cinPerG * plan.kh0 * plan.kw0
  if wRaw.size != expected then
    throw s!"dilated Conv weight element count {wRaw.size} != {expected}"
  return Id.run do
    let mut arr := Array.replicate (plan.cout * plan.cinPerG * plan.effKH * plan.effKW) 0.0
    for oc in [:plan.cout] do
      for ic in [:plan.cinPerG] do
        for ky in [:plan.kh0] do
          for kx in [:plan.kw0] do
            let srcIdx := ((oc * plan.cinPerG + ic) * plan.kh0 + ky) * plan.kw0 + kx
            let dstIdx := ((oc * plan.cinPerG + ic) * plan.effKH + ky * plan.dh) * plan.effKW + kx * plan.dw
            arr := arr.set! dstIdx wRaw[srcIdx]!
    return arr

/-- Build the `Wave6NodeStep`s for Wave 6 `Conv` (1D/2D, standard or dilated, optional bias).
    Standard 2D core step (`buildConv2dCoreWave6Steps`) is proved; 1D reshape wrapper and dilated
    weight expansion are outside semantic proof scope. -/
private def buildConvEmitWave6Steps
    (plan : ConvPlan) (xVid0 : ValueId) (xDType : DType)
    (wVid0? : Option (ValueId × DType)) (wExp? : Option (Array Float))
    (bVid? : Option ValueId) (nextId0 : ValueId) :
    Except String (ValueId × Array Wave6NodeStep × ValueId) := do
  let mut steps : Array Wave6NodeStep := #[]
  let mut nextId := nextId0
  let (xVid, wVid) ←
    if plan.dh > 1 || plan.dw > 1 then
      let some wExp := wExp? | throw "internal error: missing expanded dilated Conv weight"
      let wExpVid := nextId; nextId := nextId + 1
      let wExpTy : TensorType := { shape := #[plan.cout, plan.cinPerG, plan.effKH, plan.effKW], dtype := .f32 }
      steps := steps.push { suffix := "wdil", op := .core (.const (.f32 wExp)), inputs := #[], outputs := #[(wExpVid, wExpTy)] }
      let xUse ←
        if plan.isConv1d then
          let x4Vid := nextId; nextId := nextId + 1
          let x4Ty : TensorType := { shape := #[1, plan.cin, 1, plan.w], dtype := xDType }
          steps := steps.push { suffix := "in4d", op := .core (.reshape x4Ty.shape), inputs := #[xVid0], outputs := #[(x4Vid, x4Ty)] }
          pure x4Vid
        else pure xVid0
      pure (xUse, wExpVid)
    else
      let some (wVid0, wDt) := wVid0? | throw "internal error: missing Conv weight SSA value"
      if plan.isConv1d then
        let x4Vid := nextId; let w4Vid := nextId + 1; nextId := nextId + 2
        let x4Ty : TensorType := { shape := #[1, plan.cin, 1, plan.w], dtype := xDType }
        let w4Ty : TensorType := { shape := #[plan.cout, plan.cinPerG, 1, plan.effKW], dtype := wDt }
        steps := steps
          |>.push { suffix := "in4d", op := .core (.reshape x4Ty.shape), inputs := #[xVid0], outputs := #[(x4Vid, x4Ty)] }
          |>.push { suffix := "w4d", op := .core (.reshape w4Ty.shape), inputs := #[wVid0], outputs := #[(w4Vid, w4Ty)] }
        pure (x4Vid, w4Vid)
      else pure (xVid0, wVid0)
  let (convOutVid, coreSteps, nextId1) := buildConv2dCoreWave6Steps plan xVid wVid bVid? nextId
  steps := steps ++ coreSteps
  nextId := nextId1
  if plan.isConv1d then
    let out3Vid := nextId; nextId := nextId + 1
    let out3Ty : TensorType := { shape := plan.outShape, dtype := .fp16 }
    steps := steps.push { suffix := "", op := .core (.reshape out3Ty.shape), inputs := #[convOutVid], outputs := #[(out3Vid, out3Ty)] }
    pure (out3Vid, steps, nextId)
  else
    pure (convOutVid, steps, nextId)

/-- Materialize a constant-folded graph output into a verified runtime SSA value anchored to `ssaInputs[0]`. -/
private def materializeFoldedConstOutputIR
    (graphOutputName : String) (oi : Nat) (cs : RawConst)
    (in0Vid : ValueId) (in0Ty : TensorType)
    (nodes0 : Array (IRNode HighOp)) (tyOf0 : Array (ValueId × TensorType)) (nextId0 : ValueId)
    (sfUsed0 : Nat) (sfCounted0 : Array String) :
    Except String (ValueId × Array (IRNode HighOp) × Array (ValueId × TensorType) × ValueId × Nat × Array String) := do
  let oCtx := s!"graph output[{oi}] '{graphOutputName}'"
  let _ ← logicalToShape4D cs.dims oCtx
  let vals := canonZeroFloats (← cs.numericFloat64s)
  validateFiniteFp16ArrayLower vals oCtx
  let (sfUsed, sfCounted) :=
    if cs.isFromSafeTensors && !sfCounted0.contains graphOutputName then
      (sfUsed0 + 1, sfCounted0.push graphOutputName)
    else (sfUsed0, sfCounted0)
  let mut nodes := nodes0
  let mut tyOf := tyOf0
  let mut nextId := nextId0
  let outTy : TensorType := { shape := cs.dims, dtype := .fp16 }
  let unifBit? : Option UInt16 :=
    if vals.isEmpty then none
    else
      let b0 := floatToF16CanonicalZero vals[0]!
      if vals.all (fun v => floatToF16CanonicalZero v == b0) then some b0 else none
  match unifBit? with
  | some ub =>
    if cs.dims == in0Ty.shape then
      let vOut := nextId; nextId := nextId + 1
      nodes := nodes.push {
        name := s!"{graphOutputName}_const_out"
        op := .core (.elemUnary (.linearAct f16PosZero ub))
        inputs := #[in0Vid]
        outputs := #[(vOut, outTy)]
      }
      tyOf := tyOf.push (vOut, outTy)
      return (vOut, nodes, tyOf, nextId, sfUsed, sfCounted)
  | none => pure ()
  let (base1Vid, base1Shape) ←
    if in0Ty.numElems == 1 then
      pure (in0Vid, in0Ty.shape)
    else if in0Ty.shape.size == 4 then
      let rv := nextId; nextId := nextId + 1
      let rSh := #[1, 1, 1, 1]
      let rTy : TensorType := { shape := rSh, dtype := .fp16 }
      nodes := nodes.push {
        name := s!"{graphOutputName}_anchor"
        op := .core (.reduce .max #[1, 2, 3] true 0)
        inputs := #[in0Vid]
        outputs := #[(rv, rTy)]
      }
      tyOf := tyOf.push (rv, rTy)
      pure (rv, rSh)
    else if in0Ty.shape.size == 2 then
      let rv := nextId; nextId := nextId + 1
      let rSh := #[1, 1]
      let rTy : TensorType := { shape := rSh, dtype := .fp16 }
      nodes := nodes.push {
        name := s!"{graphOutputName}_anchor"
        op := .core (.reduce .max #[1] true 0)
        inputs := #[in0Vid]
        outputs := #[(rv, rTy)]
      }
      tyOf := tyOf.push (rv, rTy)
      pure (rv, rSh)
    else if in0Ty.shape.size == 3 then
      let h := in0Ty.shape[0]!
      let m := in0Ty.shape[1]!
      let k := in0Ty.shape[2]!
      let r4v := nextId; let rv := nextId + 1; nextId := nextId + 2
      let r4Sh := #[1, h * m, 1, k]
      let r4Ty : TensorType := { shape := r4Sh, dtype := .fp16 }
      let rSh := #[1, 1, 1, 1]
      let rTy : TensorType := { shape := rSh, dtype := .fp16 }
      nodes := nodes
        |>.push {
          name := s!"{graphOutputName}_anchor_4d"
          op := .core (.reshape r4Sh)
          inputs := #[in0Vid]
          outputs := #[(r4v, r4Ty)]
        }
        |>.push {
          name := s!"{graphOutputName}_anchor"
          op := .core (.reduce .max #[1, 2, 3] true 0)
          inputs := #[r4v]
          outputs := #[(rv, rTy)]
        }
      tyOf := tyOf.push (r4v, r4Ty) |>.push (rv, rTy)
      pure (rv, rSh)
    else
      throw s!"{oCtx}: unsupported anchor input rank {in0Ty.shape.size} ({in0Ty.shape.toList})"
  let z0Vid := nextId; nextId := nextId + 1
  let z0Ty : TensorType := { shape := base1Shape, dtype := .fp16 }
  nodes := nodes.push {
    name := s!"{graphOutputName}_zero"
    op := .core (.elemUnary (.linearAct f16PosZero f16PosZero))
    inputs := #[base1Vid]
    outputs := #[(z0Vid, z0Ty)]
  }
  tyOf := tyOf.push (z0Vid, z0Ty)
  let zero1Vid ←
    if base1Shape.size == cs.dims.size then
      pure z0Vid
    else
      let lv := nextId; nextId := nextId + 1
      let lTy : TensorType := { shape := Array.replicate cs.dims.size 1, dtype := .fp16 }
      nodes := nodes.push {
        name := s!"{graphOutputName}_zero_rs"
        op := .core (.reshape lTy.shape)
        inputs := #[z0Vid]
        outputs := #[(lv, lTy)]
      }
      tyOf := tyOf.push (lv, lTy)
      pure lv
  let cVid := nextId; let vOut := nextId + 1; nextId := nextId + 2
  let cTy : TensorType := { shape := cs.dims, dtype := .f32 }
  nodes := nodes
    |>.push { name := s!"{graphOutputName}_c", op := .core (.const (.f32 vals)), inputs := #[], outputs := #[(cVid, cTy)] }
    |>.push { name := s!"{graphOutputName}_out", op := .core (.elemBinary .add), inputs := #[zero1Vid, cVid], outputs := #[(vOut, outTy)] }
  tyOf := tyOf.push (cVid, cTy) |>.push (vOut, outTy)
  pure (vOut, nodes, tyOf, nextId, sfUsed, sfCounted)

/-- Decode a sealed `VerifiedOnnxModel` + optional `SafeTensorsFile` mechanically into a typed
    `SSAGraph HighOp` (zero lookahead fusion or composite op decomposition!). -/
def decodeOnnxToHighGraph (model : VerifiedOnnxModel) (opts : LowerOptions := {}) :
    Except String (SSAGraph HighOp × Nat × Nat) := do
  let g := model.graph
  if g.outputs.isEmpty then
    throw s!"graph '{g.name}': expected at least 1 output, got 0"

  -- 1. Collect initializers & SafeTensors overrides into a raw constant table.
  let mut consts : Array (String × RawConst) := #[]
  let mut initNames : Array String := #[]
  let mut sfUsed : Nat := 0
  let mut sfCounted : Array String := #[]

  for t in g.initializers do
    initNames := initNames.push t.name
    let tDims ← t.dimsToNat
    match opts.safeTensors with
    | some sf =>
      match sf.find? t.name with
      | some sfInfo =>
        if sfInfo.shape != tDims then
          throw s!"safetensors override for initializer '{t.name}': shape {sfInfo.shape.toList} != ONNX shape {tDims.toList}"
        consts := setAssoc consts t.name { name := t.name, dims := sfInfo.shape, payload := .safetensors sf }
        sfUsed := sfUsed + 1
        sfCounted := sfCounted.push t.name
      | none =>
        consts := setAssoc consts t.name { name := t.name, dims := tDims, payload := .onnx t }
    | none =>
      consts := setAssoc consts t.name { name := t.name, dims := tDims, payload := .onnx t }

  if let some sf := opts.safeTensors then
    for info in sf.tensors do
      if (lookupAssoc consts info.name).isNone then
        consts := setAssoc consts info.name { name := info.name, dims := info.shape, payload := .safetensors sf }

  -- 2. Resolve runtime graph inputs (occupying dense ValueIds `0 .. inputs.size - 1`).
  let mut ssaInputs : Array (ValueId × String × TensorType) := #[]
  let mut valOf : Array (String × ValueId) := #[]
  let mut tyOf : Array (ValueId × TensorType) := #[]
  let mut nextId : ValueId := 0

  for inp in g.inputs do
    if initNames.contains inp.name || (lookupAssoc consts inp.name).isSome then
      pure ()
    else
      let dims : Array Nat ←
        match lookupAssoc opts.inputShapes inp.name with
        | some ov => pure #[1, ov.c, ov.h, ov.w]
        | none =>
          if !inp.hasShape || inp.dims.isEmpty then
            throw s!"input '{inp.name}' has unknown shape (provide --input-shape {inp.name}=C,H,W)"
          let mut dimVals : Array Nat := Array.mkEmpty inp.dims.size
          for axis in [:inp.dims.size] do
            let d := inp.dims[axis]!
            if !d.hasValue || d.value <= 0 then
              throw s!"input '{inp.name}' has dynamic/invalid dim[{axis}] ('{d.param}') (provide --input-shape {inp.name}=C,H,W)"
            dimVals := dimVals.push d.value.toNat
          if dimVals.size == 4 then
            if dimVals[0]! != 1 then
              throw s!"input '{inp.name}' batch dimension N={dimVals[0]!} != 1 (only N=1 is supported; override with --input-shape {inp.name}=C,H,W)"
            pure dimVals
          else if dimVals.size == 3 then
            pure dimVals
          else if dimVals.size == 2 then
            if dimVals[0]! != 1 then
              throw s!"input '{inp.name}' batch dimension N={dimVals[0]!} != 1"
            pure dimVals
          else
            throw s!"input '{inp.name}' has unsupported rank {dimVals.size} (expected 4D [1,C,H,W], 3D [H,M,K], or override with --input-shape {inp.name}=C,H,W)"
      let vid := nextId
      nextId := nextId + 1
      let ty : TensorType := { shape := dims, dtype := .fp16 }
      ssaInputs := ssaInputs.push (vid, inp.name, ty)
      valOf := setAssoc valOf inp.name vid
      tyOf := tyOf.push (vid, ty)

  if ssaInputs.isEmpty then
    throw s!"graph '{g.name}' has no runtime inputs"
  if ssaInputs.size > 3 then
    throw s!"graph '{g.name}' has {ssaInputs.size} runtime inputs (Vane supports 1..3 inputs)"

  -- 3. Mechanical 1:1 node decoding into `SSAGraph HighOp`
  let opset := model.defaultOpsetVersion
  let legacySoftmax := opset > 0 && opset < 13
  let mut aliases : Array (String × String) := #[]
  -- Virtual 5D GQA tensors: `(name, base4DVid, base4DShape, shape5D, unsqAxis, repeatFactor)`
  let mut virt5D : Array (String × ValueId × Array Nat × Array Nat × Nat × Nat) := #[]
  let mut nodes : Array (IRNode HighOp) := #[]
  let mut elidedCount : Nat := 0

  let getTy := fun (tyM : Array (ValueId × TensorType)) (v : ValueId) (ctx : String) => do
    match tyM.find? fun p => p.1 == v with
    | some (_, ty) => pure ty
    | none => throw s!"{ctx}: internal error: missing type for SSA value %{v}"

  -- Materialize a float constant as a first-class SSA `CoreOp.const` node on demand
  let materializeFloatConst := fun (name : String) (consts' : Array (String × RawConst))
      (valM : Array (String × ValueId)) (tyM : Array (ValueId × TensorType))
      (nds : Array (IRNode HighOp)) (nid : ValueId)
      (sfCnt : Nat) (sfSeen : Array String) (ctx : String) => do
    match lookupAssoc valM name with
    | some existingVid => pure (existingVid, valM, tyM, nds, nid, sfCnt, sfSeen)
    | none =>
      let some cs := lookupAssoc consts' name
        | throw s!"{ctx}: unknown constant '{name}'"
      let vals ← cs.float64s
      let vid := nid
      let ty : TensorType := { shape := cs.dims, dtype := .f32 }
      let nd : IRNode HighOp := {
        name := name
        op := .core (.const (.f32 vals))
        inputs := #[]
        outputs := #[(vid, ty)]
      }
      let (sfCnt', sfSeen') :=
        if cs.isFromSafeTensors && !sfSeen.contains name then (sfCnt + 1, sfSeen.push name)
        else (sfCnt, sfSeen)
      pure (vid, setAssoc valM name vid, tyM.push (vid, ty), nds.push nd, nid + 1, sfCnt', sfSeen')

  let lookupRuntime := fun (valM : Array (String × ValueId)) (tyM : Array (ValueId × TensorType))
      (name ctx : String) => do
    let some vid := lookupAssoc valM name
      | throw s!"{ctx}: unknown runtime tensor '{name}' (missing producer or constant)"
    let ty ← getTy tyM vid ctx
    pure (vid, ty)

  let mut idx : Nat := 0
  for nd in g.nodes do
    let opName := nd.op.opTypeName
    let lbl := nodeNameOrOut nd idx
    idx := idx + 1
    let ctx := s!"node '{lbl}' ({opName})"

    match nd.op with
    | .constant =>
      let some (outName, payload) ← match extractVerifiedConstant? opName nd.attributes nd.outputs nd.name with
          | .ok r => pure r
          | .error e => throw s!"{ctx}: {e}"
        | throw s!"{ctx}: internal error: verified Constant returned none"
      let cs : RawConst := match payload with
        | .onnxTensor t dims => { name := outName, dims := dims, payload := .onnx t }
        | .inlineF64 dims vals => { name := outName, dims := dims, payload := .inlineF64 vals }
        | .inlineI64 dims vals => { name := outName, dims := dims, payload := .inlineI64 vals }
      match lookupAssoc consts cs.name with
      | some existing =>
        if existing.isFromSafeTensors then
          if existing.dims != cs.dims then
            throw s!"safetensors override for Constant '{cs.name}': shape {existing.dims.toList} != ONNX Constant shape {cs.dims.toList}"
        else
          consts := setAssoc consts cs.name cs
      | none =>
        consts := setAssoc consts cs.name cs
      elidedCount := elidedCount + 1
    | .passthrough pKind =>
      match pKind with
      | .identity =>
        if nd.inputs.size != 1 || nd.inputs[0]!.isEmpty || nd.outputs.size != 1 || nd.outputs[0]!.isEmpty then
          throw s!"{ctx}: Identity requires 1 non-empty input and 1 non-empty output"
        let src := resolveAliasStr aliases nd.inputs[0]!
        let isKnown := (lookupAssoc valOf src).isSome || (lookupAssoc consts src).isSome ||
          (virt5D.find? fun e => e.1 == src).isSome
        if !isKnown then
          throw s!"{ctx}: Identity unknown input '{nd.inputs[0]!}'"
        aliases := setAssoc aliases nd.outputs[0]! src
        elidedCount := elidedCount + 1
      | .dropout =>
        if nd.inputs.size < 1 || nd.inputs[0]!.isEmpty || nd.outputs.size < 1 || nd.outputs[0]!.isEmpty then
          throw s!"{ctx}: Dropout requires at least 1 non-empty input and 1 non-empty output"
        if nd.inputs.size > 3 && !(nd.inputs.extract 3 nd.inputs.size).all String.isEmpty then
          throw s!"{ctx}: Dropout expects at most 3 inputs (data[, ratio[, training_mode]]), got {nd.inputs.size}"
        if nd.outputs.size > 2 && !(nd.outputs.extract 2 nd.outputs.size).all String.isEmpty then
          throw s!"{ctx}: Dropout expects at most 2 outputs (output[, mask]), got {nd.outputs.size}"
        let src := resolveAliasStr aliases nd.inputs[0]!
        let isKnown := (lookupAssoc valOf src).isSome || (lookupAssoc consts src).isSome ||
          (virt5D.find? fun e => e.1 == src).isSome
        if !isKnown then
          throw s!"{ctx}: Dropout unknown input '{nd.inputs[0]!}'"
        if nd.inputs.size >= 3 && !nd.inputs[2]!.isEmpty then
          let tmName := resolveAliasStr aliases nd.inputs[2]!
          match lookupAssoc consts tmName with
          | some tmCs =>
            let tmBs ← tmCs.toBoolMask
            if tmBs.size != 1 then
              throw s!"{ctx}: Dropout training_mode '{nd.inputs[2]!}' must be a scalar bool, got {tmBs.size} elements"
            let _ ← (checkVerifiedPassthroughMode opName (some tmBs[0]!)).mapError fun e => s!"{ctx}: {e}"
          | none =>
            throw s!"{ctx}: Dropout non-constant training_mode '{nd.inputs[2]!}' is not supported (inference mode only)"
        if nd.outputs.size >= 2 && !nd.outputs[1]!.isEmpty then
          let maskName := nd.outputs[1]!
          let consumedByNode := g.nodes.any fun dnd => dnd.inputs.contains maskName
          let consumedByOut := g.outputs.any fun o => o.name == maskName
          if consumedByNode || consumedByOut then
            throw s!"{ctx}: Dropout mask output '{maskName}' is consumed, which is not supported (inference mode only)"
        aliases := setAssoc aliases nd.outputs[0]! src
        elidedCount := elidedCount + 1
    | .wave1Unary _ | .swish =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        let some cop ← (lowerVerifiedUnaryOpWithAttrs? opName nd.attributes).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified unary op returned none"
        if inps.size != 1 then throw s!"{ctx}: expected 1 input"
        let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
        let outVid := nextId; nextId := nextId + 1
        nodes := nodes.push {
          name := lbl, op := .core cop, inputs := #[xVid], outputs := #[(outVid, xTy)]
        }
        tyOf := tyOf.push (outVid, xTy)
        valOf := setAssoc valOf out0 outVid
    | .wave1Binary _ =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        let some bop := lowerVerifiedBinaryOp? opName
          | throw s!"{ctx}: internal error: verified binary op returned none"
        if inps.size != 2 then throw s!"{ctx}: expected 2 inputs, got {inps.size}"
        let resolveOperand := fun (nm : String) (valM : Array (String × ValueId))
            (tyM : Array (ValueId × TensorType)) (nds : Array (IRNode HighOp)) (nid : ValueId)
            (sfc : Nat) (sfs : Array String) => do
          match lookupAssoc valM nm with
          | some vid =>
            let ty ← getTy tyM vid ctx
            pure (vid, ty, valM, tyM, nds, nid, sfc, sfs)
          | none =>
            let (vid, vm, tm, nds', nid', sfc', sfs') ←
              materializeFloatConst nm consts valM tyM nds nid sfc sfs ctx
            let ty ← getTy tm vid ctx
            pure (vid, ty, vm, tm, nds', nid', sfc', sfs')
        let (aVid, aTy, vm1, tm1, nds1, nid1, sfc1, sfs1) ←
          resolveOperand inps[0]! valOf tyOf nodes nextId sfUsed sfCounted
        valOf := vm1; tyOf := tm1; nodes := nds1; nextId := nid1; sfUsed := sfc1; sfCounted := sfs1
        let (bVid, bTy, vm2, tm2, nds2, nid2, sfc2, sfs2) ←
          resolveOperand inps[1]! valOf tyOf nodes nextId sfUsed sfCounted
        valOf := vm2; tyOf := tm2; nodes := nds2; nextId := nid2; sfUsed := sfc2; sfCounted := sfs2
        let outShape ← match broadcastShapes aTy.shape bTy.shape with
          | .ok s => pure s
          | .error e => throw s!"{ctx}: {e}"
        let outVid := nextId; nextId := nextId + 1
        let outTy : TensorType := { shape := outShape, dtype := .fp16 }
        nodes := nodes.push {
          name := lbl
          op := .core (.elemBinary bop)
          inputs := #[aVid, bVid]
          outputs := #[(outVid, outTy)]
        }
        tyOf := tyOf.push (outVid, outTy)
        valOf := setAssoc valOf out0 outVid
    | .paramUnary pKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        let (xVid, xTy, optMin?, optMax?) ← match pKind with
          | .clip =>
            if inps.size < 1 then throw s!"{ctx}: expected at least 1 input"
            let (xv, xt) ← lookupRuntime valOf tyOf inps[0]! ctx
            let lo? ←
              if h1 : 1 < inps.size then
                let nm := inps[1]
                if !nm.isEmpty then
                  let some cs := lookupAssoc consts nm
                    | throw s!"{ctx}: input '{nm}' (min) must be a constant scalar"
                  let vals ← cs.float64s
                  if vals.size != 1 then throw s!"{ctx}: min must be scalar, got {vals.size} elements"
                  pure (some vals[0]!)
                else pure none
              else pure none
            let hi? ←
              if h2 : 2 < inps.size then
                let nm := inps[2]
                if !nm.isEmpty then
                  let some cs := lookupAssoc consts nm
                    | throw s!"{ctx}: input '{nm}' (max) must be a constant scalar"
                  let vals ← cs.float64s
                  if vals.size != 1 then throw s!"{ctx}: max must be scalar, got {vals.size} elements"
                  pure (some vals[0]!)
                else pure none
              else pure none
            pure (xv, xt, lo?, hi?)
          | _ =>
            if inps.size != 1 then throw s!"{ctx}: expected 1 input"
            let (xv, xt) ← lookupRuntime valOf tyOf inps[0]! ctx
            pure (xv, xt, none, none)
        let some cop ← (lowerVerifiedParamUnaryCoreOp? opName nd.attributes optMin? optMax?).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified param unary op returned none"
        let outVid := nextId; nextId := nextId + 1
        nodes := nodes.push {
          name := lbl, op := .core cop, inputs := #[xVid], outputs := #[(outVid, xTy)]
        }
        tyOf := tyOf.push (outVid, xTy)
        valOf := setAssoc valOf out0 outVid
    | .highUnary hKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        let (xVid, xTy, optExp?) ← match hKind with
          | .gelu =>
            if inps.size != 1 then throw s!"{ctx}: expected 1 input"
            let (xv, xt) ← lookupRuntime valOf tyOf inps[0]! ctx
            pure (xv, xt, none)
          | .pow =>
            if inps.size != 2 then throw s!"{ctx}: Pow requires 2 inputs (X, exponent)"
            let (xv, xt) ← lookupRuntime valOf tyOf inps[0]! ctx
            let some expCs := lookupAssoc consts inps[1]!
              | throw s!"{ctx}: Pow exponent '{inps[1]!}' must be a constant scalar"
            if !(← expCs.isScalar) then
              throw s!"{ctx}: Pow exponent '{inps[1]!}' must be scalar, got shape {expCs.dims.toList}"
            let expVals ← expCs.float64s
            pure (xv, xt, some expVals[0]!)
        let some hop ← (lowerVerifiedHighUnaryOp? opName nd.attributes optExp?).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified high unary op returned none"
        let outVid := nextId; nextId := nextId + 1
        nodes := nodes.push {
          name := lbl
          op := hop
          inputs := #[xVid]
          outputs := #[(outVid, xTy)]
        }
        tyOf := tyOf.push (outVid, xTy)
        valOf := setAssoc valOf out0 outVid
    | .compositeUnary _ =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        let some steps ← (lowerVerifiedCompositeUnaryCoreOp? opName nd.attributes).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified composite unary op returned none"
        if inps.size != 1 then throw s!"{ctx}: {opName} expects 1 input, got {inps.size}"
        match lookupAssoc consts inps[0]! with
        | some cs =>
          if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1
            sfCounted := sfCounted.push inps[0]!
          let vals ← cs.numericFloat64s
          let some outVals := evalCompositeUnaryConstF64? opName nd.attributes vals
            | throw s!"{ctx}: internal error: verified composite unary const-fold returned none"
          consts := setAssoc consts out0 { name := out0, dims := cs.dims, payload := .inlineF64 outVals }
          elidedCount := elidedCount + 1
        | none =>
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let baseId := nextId
          for k in [:steps.size] do
            let step := steps[k]!
            let stepVid := baseId + k
            let stepInps := step.inputRefs.map fun r => if r == 0 then xVid else baseId + (r - 1)
            nodes := nodes.push {
              name := step.nodeName lbl
              op := .core step.op
              inputs := stepInps
              outputs := #[(stepVid, xTy)]
            }
            tyOf := tyOf.push (stepVid, xTy)
          nextId := baseId + steps.size
          valOf := setAssoc valOf out0 (baseId + steps.size - 1)
    | .compare cmpKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 2 then throw s!"{ctx}: expected 2 inputs, got {inps.size}"
        let aConst? := lookupAssoc consts inps[0]!
        let bConst? := lookupAssoc consts inps[1]!
        match aConst?, bConst? with
        | some aCs, some bCs =>
          if aCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          if bCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
          let aInt? ← aCs.exactInt64s?
          let bInt? ← bCs.exactInt64s?
          let (outShape, outVals) ← match aInt?, bInt? with
            | some aIs, some bIs =>
              match evalConstBinary aCs.dims bCs.dims aIs bIs (evalCompareIntConst cmpKind) "Compare" with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            | _, _ =>
              let aFs ← aCs.numericFloat64s
              let bFs ← bCs.numericFloat64s
              match evalConstBinary aCs.dims bCs.dims aFs bFs (evalCompareFloatConst cmpKind) "Compare" with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
          consts := setAssoc consts out0 { name := out0, dims := outShape, payload := .inlineF64 outVals }
          elidedCount := elidedCount + 1
        | _, _ =>
          let (aVid, aTy) ← match aConst? with
            | some cs =>
              let vals := canonZeroFloats (← cs.numericFloat64s)
              match validateFiniteFp16ArrayLower vals "Compare lhs" with
              | .ok _ => pure ()
              | .error e => throw s!"{ctx}: {e}"
              if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
                sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
              let vid := nextId; nextId := nextId + 1
              let ty : TensorType := { shape := cs.dims, dtype := .f32 }
              nodes := nodes.push {
                name := s!"{lbl}_lhs_c"
                op := .core (.const (.f32 vals))
                inputs := #[]
                outputs := #[(vid, ty)]
              }
              tyOf := tyOf.push (vid, ty)
              pure (vid, ty)
            | none =>
              lookupRuntime valOf tyOf inps[0]! ctx
          let (bVid, bTy) ← match bConst? with
            | some cs =>
              let vals := canonZeroFloats (← cs.numericFloat64s)
              match validateFiniteFp16ArrayLower vals "Compare rhs" with
              | .ok _ => pure ()
              | .error e => throw s!"{ctx}: {e}"
              if cs.isFromSafeTensors && !sfCounted.contains inps[1]! then
                sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
              let vid := nextId; nextId := nextId + 1
              let ty : TensorType := { shape := cs.dims, dtype := .f32 }
              nodes := nodes.push {
                name := s!"{lbl}_rhs_c"
                op := .core (.const (.f32 vals))
                inputs := #[]
                outputs := #[(vid, ty)]
              }
              tyOf := tyOf.push (vid, ty)
              pure (vid, ty)
            | none =>
              lookupRuntime valOf tyOf inps[1]! ctx
          let outShape ← match broadcastShapes aTy.shape bTy.shape with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          match logicalToShape4D outShape "Compare" with
          | .ok _ => pure ()
          | .error e => throw s!"{ctx}: {e}"
          let some steps := lowerVerifiedCompareOp? opName
            | throw s!"{ctx}: internal error: verified compare op returned none"
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          let baseId := nextId
          for k in [:steps.size] do
            let step := steps[k]!
            let stepVid := baseId + k
            let stepInps := step.inputRefs.map fun r =>
              if r == 0 then aVid else if r == 1 then bVid else baseId + (r - 2)
            nodes := nodes.push {
              name := step.nodeName lbl
              op := .core step.op
              inputs := stepInps
              outputs := #[(stepVid, outTy)]
            }
            tyOf := tyOf.push (stepVid, outTy)
          nextId := baseId + steps.size
          valOf := setAssoc valOf out0 (baseId + steps.size - 1)
    | .logic logicKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        match logicKind with
        | .not =>
          if inps.size != 1 then throw s!"{ctx}: expected 1 input, got {inps.size}"
          match lookupAssoc consts inps[0]! with
          | some cs =>
            if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
              sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
            let bs ← cs.toBoolMask
            let outVals := bs.map fun b => if b then 0.0 else 1.0
            consts := setAssoc consts out0 { name := out0, dims := cs.dims, payload := .inlineF64 outVals }
            elidedCount := elidedCount + 1
          | none =>
            let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
            let some (_, steps) := lowerVerifiedLogicOp? opName
              | throw s!"{ctx}: internal error: verified logic op returned none"
            let outTy : TensorType := { shape := xTy.shape, dtype := .fp16 }
            let baseId := nextId
            for k in [:steps.size] do
              let step := steps[k]!
              let stepVid := baseId + k
              let stepInps := step.inputRefs.map fun r => if r == 0 then xVid else baseId + (r - 1)
              nodes := nodes.push {
                name := step.nodeName lbl
                op := .core step.op
                inputs := stepInps
                outputs := #[(stepVid, outTy)]
              }
              tyOf := tyOf.push (stepVid, outTy)
            nextId := baseId + steps.size
            valOf := setAssoc valOf out0 (baseId + steps.size - 1)
        | .and | .or | .xor =>
          if inps.size != 2 then throw s!"{ctx}: expected 2 inputs, got {inps.size}"
          let aConst? := lookupAssoc consts inps[0]!
          let bConst? := lookupAssoc consts inps[1]!
          match aConst?, bConst? with
          | some aCs, some bCs =>
            if aCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
              sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
            if bCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
              sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
            let aBs ← aCs.toBoolMask
            let bBs ← bCs.toBoolMask
            let (outShape, outVals) ← match evalConstBinary aCs.dims bCs.dims aBs bBs (evalLogicBinaryConst logicKind) "Logic" with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            consts := setAssoc consts out0 { name := out0, dims := outShape, payload := .inlineF64 outVals }
            elidedCount := elidedCount + 1
          | none, none =>
            let (aVid0, aTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
            let (bVid0, bTy0) ← lookupRuntime valOf tyOf inps[1]! ctx
            let outShape ← match broadcastShapes aTy0.shape bTy0.shape with
              | .ok s => pure s
              | .error e => throw s!"{ctx}: {e}"
            match logicalToShape4D outShape "Logic" with
            | .ok _ => pure ()
            | .error e => throw s!"{ctx}: {e}"
            let outTy : TensorType := { shape := outShape, dtype := .fp16 }
            if aTy0.shape == outShape && bTy0.shape == outShape then
              let some (_, steps) := lowerVerifiedLogicOp? opName
                | throw s!"{ctx}: internal error: verified logic op returned none"
              let baseId := nextId
              for k in [:steps.size] do
                let step := steps[k]!
                let stepVid := baseId + k
                let stepInps := step.inputRefs.map fun r =>
                  if r == 0 then aVid0 else if r == 1 then bVid0 else baseId + (r - 2)
                nodes := nodes.push {
                  name := step.nodeName lbl
                  op := .core step.op
                  inputs := stepInps
                  outputs := #[(stepVid, outTy)]
                }
                tyOf := tyOf.push (stepVid, outTy)
              nextId := baseId + steps.size
              valOf := setAssoc valOf out0 (baseId + steps.size - 1)
            else
              let aBase := nextId
              let aFp16Ty : TensorType := { shape := aTy0.shape, dtype := .fp16 }
              for k in [:isNonZeroCoreTemplates.size] do
                let stp := isNonZeroCoreTemplates[k]!
                let sv := aBase + k
                let sInps := stp.inputRefs.map fun r => if r == 0 then aVid0 else aBase + (r - 1)
                nodes := nodes.push {
                  name := stp.nodeName s!"{lbl}_lhs_bool"
                  op := .core stp.op
                  inputs := sInps
                  outputs := #[(sv, aFp16Ty)]
                }
                tyOf := tyOf.push (sv, aFp16Ty)
              let aVid := aBase + isNonZeroCoreTemplates.size - 1
              nextId := aBase + isNonZeroCoreTemplates.size
              let bBase := nextId
              let bFp16Ty : TensorType := { shape := bTy0.shape, dtype := .fp16 }
              for k in [:isNonZeroCoreTemplates.size] do
                let stp := isNonZeroCoreTemplates[k]!
                let sv := bBase + k
                let sInps := stp.inputRefs.map fun r => if r == 0 then bVid0 else bBase + (r - 1)
                nodes := nodes.push {
                  name := stp.nodeName s!"{lbl}_rhs_bool"
                  op := .core stp.op
                  inputs := sInps
                  outputs := #[(sv, bFp16Ty)]
                }
                tyOf := tyOf.push (sv, bFp16Ty)
              let bVid := bBase + isNonZeroCoreTemplates.size - 1
              nextId := bBase + isNonZeroCoreTemplates.size
              let some cSteps := logicBinaryCombineTemplates logicKind
                | throw s!"{ctx}: internal error: missing logic binary combine templates"
              let baseId := nextId
              for k in [:cSteps.size] do
                let step := cSteps[k]!
                let stepVid := baseId + k
                let stepInps := step.inputRefs.map fun r =>
                  if r == 0 then aVid else if r == 1 then bVid else baseId + (r - 2)
                nodes := nodes.push {
                  name := step.nodeName lbl
                  op := .core step.op
                  inputs := stepInps
                  outputs := #[(stepVid, outTy)]
                }
                tyOf := tyOf.push (stepVid, outTy)
              nextId := baseId + cSteps.size
              valOf := setAssoc valOf out0 (baseId + cSteps.size - 1)
          | _, _ =>
            let (aVid, aTy) ← match aConst? with
              | some cs =>
                let bs ← cs.toBoolMask
                let vals := bs.map fun b => if b then 1.0 else 0.0
                if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
                let vid := nextId; nextId := nextId + 1
                let ty : TensorType := { shape := cs.dims, dtype := .f32 }
                nodes := nodes.push {
                  name := s!"{lbl}_lhs_c"
                  op := .core (.const (.f32 vals))
                  inputs := #[]
                  outputs := #[(vid, ty)]
                }
                tyOf := tyOf.push (vid, ty)
                pure (vid, ty)
              | none =>
                let (rawVid, rawTy) ← lookupRuntime valOf tyOf inps[0]! ctx
                let aBase := nextId
                let aFp16Ty : TensorType := { shape := rawTy.shape, dtype := .fp16 }
                for k in [:isNonZeroCoreTemplates.size] do
                  let stp := isNonZeroCoreTemplates[k]!
                  let sv := aBase + k
                  let sInps := stp.inputRefs.map fun r => if r == 0 then rawVid else aBase + (r - 1)
                  nodes := nodes.push {
                    name := stp.nodeName s!"{lbl}_lhs_bool"
                    op := .core stp.op
                    inputs := sInps
                    outputs := #[(sv, aFp16Ty)]
                  }
                  tyOf := tyOf.push (sv, aFp16Ty)
                nextId := aBase + isNonZeroCoreTemplates.size
                pure (aBase + isNonZeroCoreTemplates.size - 1, aFp16Ty)
            let (bVid, bTy) ← match bConst? with
              | some cs =>
                let bs ← cs.toBoolMask
                let vals := bs.map fun b => if b then 1.0 else 0.0
                if cs.isFromSafeTensors && !sfCounted.contains inps[1]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
                let vid := nextId; nextId := nextId + 1
                let ty : TensorType := { shape := cs.dims, dtype := .f32 }
                nodes := nodes.push {
                  name := s!"{lbl}_rhs_c"
                  op := .core (.const (.f32 vals))
                  inputs := #[]
                  outputs := #[(vid, ty)]
                }
                tyOf := tyOf.push (vid, ty)
                pure (vid, ty)
              | none =>
                let (rawVid, rawTy) ← lookupRuntime valOf tyOf inps[1]! ctx
                let bBase := nextId
                let bFp16Ty : TensorType := { shape := rawTy.shape, dtype := .fp16 }
                for k in [:isNonZeroCoreTemplates.size] do
                  let stp := isNonZeroCoreTemplates[k]!
                  let sv := bBase + k
                  let sInps := stp.inputRefs.map fun r => if r == 0 then rawVid else bBase + (r - 1)
                  nodes := nodes.push {
                    name := stp.nodeName s!"{lbl}_rhs_bool"
                    op := .core stp.op
                    inputs := sInps
                    outputs := #[(sv, bFp16Ty)]
                  }
                  tyOf := tyOf.push (sv, bFp16Ty)
                nextId := bBase + isNonZeroCoreTemplates.size
                pure (bBase + isNonZeroCoreTemplates.size - 1, bFp16Ty)
            let outShape ← match broadcastShapes aTy.shape bTy.shape with
              | .ok s => pure s
              | .error e => throw s!"{ctx}: {e}"
            match logicalToShape4D outShape "Logic" with
            | .ok _ => pure ()
            | .error e => throw s!"{ctx}: {e}"
            let outTy : TensorType := { shape := outShape, dtype := .fp16 }
            let some cSteps := logicBinaryCombineTemplates logicKind
              | throw s!"{ctx}: internal error: missing logic binary combine templates"
            let baseId := nextId
            for k in [:cSteps.size] do
              let step := cSteps[k]!
              let stepVid := baseId + k
              let stepInps := step.inputRefs.map fun r =>
                if r == 0 then aVid else if r == 1 then bVid else baseId + (r - 2)
              nodes := nodes.push {
                name := step.nodeName lbl
                op := .core step.op
                inputs := stepInps
                outputs := #[(stepVid, outTy)]
              }
              tyOf := tyOf.push (stepVid, outTy)
            nextId := baseId + cSteps.size
            valOf := setAssoc valOf out0 (baseId + cSteps.size - 1)
    | .whereOp =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 3 then throw s!"{ctx}: Where requires 3 inputs (condition, X, Y), got {inps.size}"
        let cConst? := lookupAssoc consts inps[0]!
        let xConst? := lookupAssoc consts inps[1]!
        let yConst? := lookupAssoc consts inps[2]!
        match cConst?, xConst?, yConst? with
        | some cCs, some xCs, some yCs =>
          if cCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          if xCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
          if yCs.isFromSafeTensors && !sfCounted.contains inps[2]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[2]!
          let cBs ← cCs.toBoolMask
          let xInt? ← xCs.exactInt64s?
          let yInt? ← yCs.exactInt64s?
          let (outShape, outPayload) ← match xInt?, yInt? with
            | some xIs, some yIs =>
              match evalConstWhere cCs.dims xCs.dims yCs.dims cBs xIs yIs "Where" with
              | .ok (sh, outInts) => pure (sh, RawConstPayload.inlineI64 outInts)
              | .error e => throw s!"{ctx}: {e}"
            | _, _ =>
              let xFs ← xCs.numericFloat64s
              let yFs ← yCs.numericFloat64s
              match evalConstWhere cCs.dims xCs.dims yCs.dims cBs xFs yFs "Where" with
              | .ok (sh, outVals) => pure (sh, RawConstPayload.inlineF64 outVals)
              | .error e => throw s!"{ctx}: {e}"
          consts := setAssoc consts out0 { name := out0, dims := outShape, payload := outPayload }
          elidedCount := elidedCount + 1
        | _, _, _ =>
          let shC ← match cConst? with
            | some cs => pure cs.dims
            | none =>
              let (_, ty) ← lookupRuntime valOf tyOf inps[0]! ctx
              pure ty.shape
          let shX ← match xConst? with
            | some cs => pure cs.dims
            | none =>
              let (_, ty) ← lookupRuntime valOf tyOf inps[1]! ctx
              pure ty.shape
          let shY ← match yConst? with
            | some cs => pure cs.dims
            | none =>
              let (_, ty) ← lookupRuntime valOf tyOf inps[2]! ctx
              pure ty.shape
          let shCX ← match broadcastShapes shC shX with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          let shCY ← match broadcastShapes shC shY with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          let outShape ← match broadcastShapes shCX shCY with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          match logicalToShape4D outShape "Where" with
          | .ok _ => pure ()
          | .error e => throw s!"{ctx}: {e}"
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          if cConst?.isNone && xConst?.isNone && yConst?.isNone &&
             shC == outShape && shX == outShape && shY == outShape then
            let (cVid, _) ← lookupRuntime valOf tyOf inps[0]! ctx
            let (xVid, _) ← lookupRuntime valOf tyOf inps[1]! ctx
            let (yVid, _) ← lookupRuntime valOf tyOf inps[2]! ctx
            let some steps := lowerVerifiedWhereOp? opName
              | throw s!"{ctx}: internal error: verified Where returned none"
            let baseId := nextId
            for k in [:steps.size] do
              let step := steps[k]!
              let stepVid := baseId + k
              let stepInps := step.inputRefs.map fun r =>
                if r == 0 then cVid else if r == 1 then xVid else if r == 2 then yVid else baseId + (r - 3)
              nodes := nodes.push {
                name := step.nodeName lbl
                op := .core step.op
                inputs := stepInps
                outputs := #[(stepVid, outTy)]
              }
              tyOf := tyOf.push (stepVid, outTy)
            nextId := baseId + steps.size
            valOf := setAssoc valOf out0 (baseId + steps.size - 1)
          else
            let (mRt?, notMRt?, mConst?, notMConst?) ← match cConst? with
              | some cCs =>
                if cCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
                let bs ← cCs.toBoolMask
                let mFs := bs.map fun b => if b then 1.0 else 0.0
                let nmFs := bs.map fun b => if b then 0.0 else 1.0
                pure (none, none, some mFs, some nmFs)
              | none =>
                let (cVid, cTy) ← lookupRuntime valOf tyOf inps[0]! ctx
                let cBase := nextId
                let cFp16Ty : TensorType := { shape := cTy.shape, dtype := .fp16 }
                for k in [:isNonZeroCoreTemplates.size] do
                  let stp := isNonZeroCoreTemplates[k]!
                  let sv := cBase + k
                  let sInps := stp.inputRefs.map fun r => if r == 0 then cVid else cBase + (r - 1)
                  nodes := nodes.push {
                    name := stp.nodeName s!"{lbl}_cond"
                    op := .core stp.op
                    inputs := sInps
                    outputs := #[(sv, cFp16Ty)]
                  }
                  tyOf := tyOf.push (sv, cFp16Ty)
                let mVid := cBase + isNonZeroCoreTemplates.size - 1
                let nmVid := cBase + isNonZeroCoreTemplates.size
                nodes := nodes.push {
                  name := s!"{lbl}_notc"
                  op := .core (.elemUnary (.scalarRSub f16PosOne))
                  inputs := #[mVid]
                  outputs := #[(nmVid, cFp16Ty)]
                }
                tyOf := tyOf.push (nmVid, cFp16Ty)
                nextId := nmVid + 1
                pure (some mVid, some nmVid, none, none)
            let t1Vid ← match mConst?, xConst? with
              | some mFs, some vCs =>
                let vFs := canonZeroFloats (← vCs.numericFloat64s)
                match validateFiniteFp16ArrayLower vFs "Where t" with
                | .ok _ => pure ()
                | .error e => throw s!"{ctx}: {e}"
                if vCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
                let (bSh, bFs0) ← match evalConstBinary shC vCs.dims mFs vFs (· * ·) "Where t" with
                  | .ok r => pure r
                  | .error e => throw s!"{ctx}: {e}"
                let bFs := canonZeroFloats bFs0
                let bVid := nextId; nextId := nextId + 1
                let bTy : TensorType := { shape := bSh, dtype := .f32 }
                nodes := nodes.push {
                  name := s!"{lbl}_t_c"
                  op := .core (.const (.f32 bFs))
                  inputs := #[]
                  outputs := #[(bVid, bTy)]
                }
                tyOf := tyOf.push (bVid, bTy)
                pure bVid
              | some mFs, none =>
                let (vVid, _) ← lookupRuntime valOf tyOf inps[1]! ctx
                let mCVid := nextId; let outBVid := nextId + 1; nextId := nextId + 2
                let mCTy : TensorType := { shape := shC, dtype := .f32 }
                let outBTy : TensorType := { shape := shCX, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_t_mc"
                  op := .core (.const (.f32 mFs))
                  inputs := #[]
                  outputs := #[(mCVid, mCTy)]
                }
                nodes := nodes.push {
                  name := s!"{lbl}_t_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mCVid, vVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (mCVid, mCTy) |>.push (outBVid, outBTy)
                pure outBVid
              | none, some vCs =>
                let some mVid := mRt?
                  | throw s!"{ctx}: internal error missing runtime mask"
                let vFs := canonZeroFloats (← vCs.numericFloat64s)
                match validateFiniteFp16ArrayLower vFs "Where t" with
                | .ok _ => pure ()
                | .error e => throw s!"{ctx}: {e}"
                if vCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
                let vCVid := nextId; let outBVid := nextId + 1; nextId := nextId + 2
                let vCTy : TensorType := { shape := vCs.dims, dtype := .f32 }
                let outBTy : TensorType := { shape := shCX, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_t_vc"
                  op := .core (.const (.f32 vFs))
                  inputs := #[]
                  outputs := #[(vCVid, vCTy)]
                }
                nodes := nodes.push {
                  name := s!"{lbl}_t_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mVid, vCVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (vCVid, vCTy) |>.push (outBVid, outBTy)
                pure outBVid
              | none, none =>
                let some mVid := mRt?
                  | throw s!"{ctx}: internal error missing runtime mask"
                let (vVid, _) ← lookupRuntime valOf tyOf inps[1]! ctx
                let outBVid := nextId; nextId := nextId + 1
                let outBTy : TensorType := { shape := shCX, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_t_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mVid, vVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (outBVid, outBTy)
                pure outBVid
            let t2Vid ← match notMConst?, yConst? with
              | some mFs, some vCs =>
                let vFs := canonZeroFloats (← vCs.numericFloat64s)
                match validateFiniteFp16ArrayLower vFs "Where f" with
                | .ok _ => pure ()
                | .error e => throw s!"{ctx}: {e}"
                if vCs.isFromSafeTensors && !sfCounted.contains inps[2]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[2]!
                let (bSh, bFs0) ← match evalConstBinary shC vCs.dims mFs vFs (· * ·) "Where f" with
                  | .ok r => pure r
                  | .error e => throw s!"{ctx}: {e}"
                let bFs := canonZeroFloats bFs0
                let bVid := nextId; nextId := nextId + 1
                let bTy : TensorType := { shape := bSh, dtype := .f32 }
                nodes := nodes.push {
                  name := s!"{lbl}_f_c"
                  op := .core (.const (.f32 bFs))
                  inputs := #[]
                  outputs := #[(bVid, bTy)]
                }
                tyOf := tyOf.push (bVid, bTy)
                pure bVid
              | some mFs, none =>
                let (vVid, _) ← lookupRuntime valOf tyOf inps[2]! ctx
                let mCVid := nextId; let outBVid := nextId + 1; nextId := nextId + 2
                let mCTy : TensorType := { shape := shC, dtype := .f32 }
                let outBTy : TensorType := { shape := shCY, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_f_mc"
                  op := .core (.const (.f32 mFs))
                  inputs := #[]
                  outputs := #[(mCVid, mCTy)]
                }
                nodes := nodes.push {
                  name := s!"{lbl}_f_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mCVid, vVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (mCVid, mCTy) |>.push (outBVid, outBTy)
                pure outBVid
              | none, some vCs =>
                let some mVid := notMRt?
                  | throw s!"{ctx}: internal error missing runtime mask"
                let vFs := canonZeroFloats (← vCs.numericFloat64s)
                match validateFiniteFp16ArrayLower vFs "Where f" with
                | .ok _ => pure ()
                | .error e => throw s!"{ctx}: {e}"
                if vCs.isFromSafeTensors && !sfCounted.contains inps[2]! then
                  sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[2]!
                let vCVid := nextId; let outBVid := nextId + 1; nextId := nextId + 2
                let vCTy : TensorType := { shape := vCs.dims, dtype := .f32 }
                let outBTy : TensorType := { shape := shCY, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_f_vc"
                  op := .core (.const (.f32 vFs))
                  inputs := #[]
                  outputs := #[(vCVid, vCTy)]
                }
                nodes := nodes.push {
                  name := s!"{lbl}_f_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mVid, vCVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (vCVid, vCTy) |>.push (outBVid, outBTy)
                pure outBVid
              | none, none =>
                let some mVid := notMRt?
                  | throw s!"{ctx}: internal error missing runtime mask"
                let (vVid, _) ← lookupRuntime valOf tyOf inps[2]! ctx
                let outBVid := nextId; nextId := nextId + 1
                let outBTy : TensorType := { shape := shCY, dtype := .fp16 }
                nodes := nodes.push {
                  name := s!"{lbl}_f_mul"
                  op := .core (.elemBinary .mul)
                  inputs := #[mVid, vVid]
                  outputs := #[(outBVid, outBTy)]
                }
                tyOf := tyOf.push (outBVid, outBTy)
                pure outBVid
            let outVid := nextId; nextId := nextId + 1
            nodes := nodes.push {
              name := lbl
              op := .core (.elemBinary .add)
              inputs := #[t1Vid, t2Vid]
              outputs := #[(outVid, outTy)]
            }
            tyOf := tyOf.push (outVid, outTy)
            valOf := setAssoc valOf out0 outVid
    | .prelu =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 2 || inps[0]!.isEmpty || inps[1]!.isEmpty then
          throw s!"{ctx}: PRelu requires 2 inputs (X, slope), got {inps.size}"
        let xConst? := lookupAssoc consts inps[0]!
        let sConst? := lookupAssoc consts inps[1]!
        match xConst?, sConst? with
        | some xCs, some sCs =>
          if xCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          if sCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
          let xFs ← xCs.numericFloat64s
          let sFs ← sCs.numericFloat64s
          let (outShape, outVals) ← match evalConstBinary xCs.dims sCs.dims xFs sFs (fun x s => if x >= 0.0 then x else s * x) "PRelu" with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          if outShape != xCs.dims then
            throw s!"{ctx}: PRelu slope shape {sCs.dims.toList} is not unidirectionally broadcastable to X shape {xCs.dims.toList}"
          consts := setAssoc consts out0 { name := out0, dims := outShape, payload := .inlineF64 outVals }
          elidedCount := elidedCount + 1
        | some _, none =>
          throw s!"{ctx}: PRelu with constant X and runtime slope is not supported"
        | none, _ =>
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (sVid, sShape) ← match sConst? with
            | some sCs =>
              let vals := canonZeroFloats (← sCs.numericFloat64s)
              match validateFiniteFp16ArrayLower vals "PRelu slope" with
              | .ok _ => pure ()
              | .error e => throw s!"{ctx}: {e}"
              if sCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
                sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
              let sv := nextId; nextId := nextId + 1
              let sTy : TensorType := { shape := sCs.dims, dtype := .f32 }
              nodes := nodes.push {
                name := s!"{lbl}_slope_c"
                op := .core (.const (.f32 vals))
                inputs := #[]
                outputs := #[(sv, sTy)]
              }
              tyOf := tyOf.push (sv, sTy)
              pure (sv, sCs.dims)
            | none =>
              let (sv, sTy) ← lookupRuntime valOf tyOf inps[1]! ctx
              pure (sv, sTy.shape)
          let outShape ← match broadcastShapes xTy.shape sShape with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          if outShape != xTy.shape then
            throw s!"{ctx}: PRelu slope shape {sShape.toList} is not unidirectionally broadcastable to X shape {xTy.shape.toList}"
          match logicalToShape4D outShape "PRelu" with
          | .ok _ => pure ()
          | .error e => throw s!"{ctx}: {e}"
          let some steps := lowerVerifiedPReluOp? opName
            | throw s!"{ctx}: internal error: verified PRelu returned none"
          let baseId := nextId
          for k in [:steps.size] do
            let step := steps[k]!
            let stepVid := baseId + k
            let stepInps := step.inputRefs.map fun r =>
              if r == 0 then xVid else if r == 1 then sVid else baseId + (r - 2)
            nodes := nodes.push {
              name := step.nodeName lbl
              op := .core step.op
              inputs := stepInps
              outputs := #[(stepVid, xTy)]
            }
            tyOf := tyOf.push (stepVid, xTy)
          nextId := baseId + steps.size
          valOf := setAssoc valOf out0 (baseId + steps.size - 1)
    | .cast =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 1 then throw s!"{ctx}: Cast requires 1 input, got {inps.size}"
        let tgt ← (classifyCastTarget? nd.attributes).mapError fun e => s!"{ctx}: {e}"
        match lookupAssoc consts inps[0]! with
        | some cs =>
          if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          let folded ← match evalConstCast cs out0 tgt.toOnnxType "Cast" with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          consts := setAssoc consts out0 folded
          elidedCount := elidedCount + 1
        | none =>
          let some steps ← (lowerVerifiedCastRuntime? opName nd.attributes).mapError fun e => s!"{ctx}: {e}"
            | throw s!"{ctx}: internal error: verified Cast returned none"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          if steps.isEmpty then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            let outTy : TensorType := { shape := xTy.shape, dtype := .fp16 }
            let baseId := nextId
            for k in [:steps.size] do
              let step := steps[k]!
              let stepVid := baseId + k
              let stepInps := step.inputRefs.map fun r => if r == 0 then xVid else baseId + (r - 1)
              nodes := nodes.push {
                name := step.nodeName lbl
                op := .core step.op
                inputs := stepInps
                outputs := #[(stepVid, outTy)]
              }
              tyOf := tyOf.push (stepVid, outTy)
            nextId := baseId + steps.size
            valOf := setAssoc valOf out0 (baseId + steps.size - 1)
    | .reduce _ =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size < 1 then throw s!"{ctx}: expected at least 1 input"
        let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
        let optAxesInput? ← match nd.attrInts? "axes" with
          | some _ => pure none
          | none =>
            if inps.size >= 2 && !inps[1]!.isEmpty then
              let some ac := lookupAssoc consts inps[1]!
                | throw s!"{ctx}: axes input '{inps[1]!}' must be a constant int64 tensor"
              pure (some (← ac.int64s))
            else pure none
        let some plan ← (lowerVerifiedReduceOp? opName nd.attributes optAxesInput? xTy.shape).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified reduce op returned none"
        match plan with
        | .noop _ =>
          aliases := setAssoc aliases out0 inps[0]!
          elidedCount := elidedCount + 1
        | .reduce cop outTy =>
          let outVid := nextId; nextId := nextId + 1
          nodes := nodes.push {
            name := lbl, op := .core cop, inputs := #[xVid], outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
    | .softmax =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 1 then throw s!"{ctx}: expected 1 input"
        let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
        let some hop ← (lowerVerifiedSoftmaxOp? opName nd.attributes legacySoftmax xTy.shape).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified Softmax returned none"
        let outVid := nextId; nextId := nextId + 1
        nodes := nodes.push {
          name := lbl
          op := hop
          inputs := #[xVid]
          outputs := #[(outVid, xTy)]
        }
        tyOf := tyOf.push (outVid, xTy)
        valOf := setAssoc valOf out0 outVid
    | .logSoftmax =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 1 then throw s!"{ctx}: LogSoftmax expects 1 input, got {inps.size}"
        let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
        let some steps ← (lowerVerifiedLogSoftmaxOp? opName nd.attributes legacySoftmax opts.allowViewOps xTy.shape).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified LogSoftmax returned none"
        let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
        nodes := nodes'
        tyOf := tyOf'
        nextId := nextId'
        valOf := setAssoc valOf out0 outVid
    | .argExtremum _ =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        if inps.size != 1 then throw s!"{ctx}: expected 1 input, got {inps.size}"
        let some va ← (validateArgExtremumAttrs? opName nd.attributes).mapError fun e => s!"{ctx}: {e}"
          | throw s!"{ctx}: internal error: verified ArgMax/ArgMin returned none"
        match lookupAssoc consts inps[0]! with
        | some cs =>
          if cs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          let rank := cs.dims.size
          if rank == 0 then
            throw s!"{ctx}: {opName} requires rank >= 1 input, got scalar"
          let axInt := if va.axisRaw < 0 then va.axisRaw + (rank : Int) else va.axisRaw
          if axInt < 0 || axInt >= (rank : Int) then
            throw s!"{ctx}: {opName} axis {va.axisRaw} out of range [{-(rank : Int)}, {rank - 1}] for rank {rank}"
          let isMax := va.kind == .argMax
          let (outShape, outInts) ← match ← cs.exactInt64s? with
            | some ints =>
              let better (v best : Int) : Bool :=
                if isMax then (if va.selectLast then v >= best else v > best)
                else (if va.selectLast then v <= best else v < best)
              match evalConstArgExtremum ints cs.dims axInt.toNat better "ArgExtremum" with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            | none =>
              let vals ← cs.numericFloat64s
              let better (v best : Float) : Bool :=
                if isMax then (if va.selectLast then v >= best else v > best)
                else (if va.selectLast then v <= best else v < best)
              match evalConstArgExtremum vals cs.dims axInt.toNat better "ArgExtremum" with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
          consts := setAssoc consts out0 { name := out0, dims := outShape, payload := .inlineI64 outInts }
          elidedCount := elidedCount + 1
        | none =>
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let some steps ← (lowerVerifiedArgExtremumOp? opName nd.attributes opts.allowViewOps xTy.shape).mapError fun e => s!"{ctx}: {e}"
            | throw s!"{ctx}: internal error: verified ArgMax/ArgMin returned none"
          let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nextId'
          valOf := setAssoc valOf out0 outVid
    | .viewCore vcKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        match vcKind with
        | .reshape =>
          if inps.size != 2 then throw s!"{ctx}: Reshape requires 2 inputs (data, shape)"
          let some sc := lookupAssoc consts inps[1]!
            | throw s!"{ctx}: Reshape target shape '{inps[1]!}' must be a constant int64 tensor"
          let rawTarget ← sc.int64s
          let allowZero := nd.attrInt "allowzero" 0 != 0
          match virt5D.find? fun e => e.1 == inps[0]! with
          | some (_, xVid, base4DShape, shape5D, _, rep) =>
            let gqaPlan ← match planGqa5DReshape base4DShape shape5D rep rawTarget allowZero with
              | .ok p => pure p
              | .error e => throw s!"{ctx}: {e}"
            let steps := lowerGqa5DReshapeSteps gqaPlan
            if steps.isEmpty then
              valOf := setAssoc valOf out0 xVid
              elidedCount := elidedCount + 1
            else
              let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
              nodes := nodes'; tyOf := tyOf'; nextId := nextId'
              valOf := setAssoc valOf out0 outVid
          | none =>
            let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
            let outShape ← match planReshapeShape xTy.shape rawTarget allowZero with
              | .ok s => pure s
              | .error e => throw s!"{ctx}: {e}"
            let outVid := nextId; nextId := nextId + 1
            let outTy : TensorType := { shape := outShape, dtype := .fp16 }
            nodes := nodes.push {
              name := lbl
              op := .core (.reshape outShape)
              inputs := #[xVid]
              outputs := #[(outVid, outTy)]
            }
            tyOf := tyOf.push (outVid, outTy)
            valOf := setAssoc valOf out0 outVid
        | .flatten =>
          if inps.size != 1 then throw s!"{ctx}: Flatten requires 1 input"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let ax0 := nd.attrInt "axis" 1
          let outShape ← match planFlattenShape xTy.shape ax0 with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          let outVid := nextId; nextId := nextId + 1
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          nodes := nodes.push {
            name := lbl
            op := .core (.reshape outShape)
            inputs := #[xVid]
            outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
        | .squeeze =>
          if inps.size < 1 then throw s!"{ctx}: Squeeze missing data input"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let rawAxes ← match nd.attrInts? "axes" with
            | some ax => pure ax
            | none =>
              if inps.size >= 2 && !inps[1]!.isEmpty then
                let some ac := lookupAssoc consts inps[1]!
                  | throw s!"{ctx}: Squeeze axes '{inps[1]!}' must be a constant int64 tensor"
                ac.int64s
              else pure #[]
          let outShape ← match planSqueezeShape xTy.shape rawAxes with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          let outVid := nextId; nextId := nextId + 1
          let outTy : TensorType := { shape := outShape, dtype := xTy.dtype }
          nodes := nodes.push {
            name := lbl
            op := .core (.reshape outShape)
            inputs := #[xVid]
            outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
        | .unsqueeze =>
          if inps.size < 1 then throw s!"{ctx}: Unsqueeze missing data input"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let rawAxes ← match nd.attrInts? "axes" with
            | some ax => pure ax
            | none =>
              if inps.size >= 2 && !inps[1]!.isEmpty then
                let some ac := lookupAssoc consts inps[1]!
                  | throw s!"{ctx}: Unsqueeze axes '{inps[1]!}' must be a constant int64 tensor"
                ac.int64s
              else
                throw s!"{ctx}: Unsqueeze missing axes attribute/input"
          let unsqPlan ← match planUnsqueezeShape xTy.shape rawAxes with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          match unsqPlan with
          | .virt5DGqa outShape =>
            virt5D := virt5D.push (out0, xVid, xTy.shape, outShape, 2, 1)
            elidedCount := elidedCount + 1
          | .reshape outShape =>
            let outVid := nextId; nextId := nextId + 1
            let outTy : TensorType := { shape := outShape, dtype := xTy.dtype }
            nodes := nodes.push {
              name := lbl
              op := .core (.reshape outShape)
              inputs := #[xVid]
              outputs := #[(outVid, outTy)]
            }
            tyOf := tyOf.push (outVid, outTy)
            valOf := setAssoc valOf out0 outVid
        | .transpose =>
          if inps.size != 1 then throw s!"{ctx}: expected 1 input"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (perm, outShape) ← match planTransposeOp xTy.shape (nd.attrInts? "perm") with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let outVid := nextId; nextId := nextId + 1
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          nodes := nodes.push {
            name := lbl
            op := .core (.transpose perm)
            inputs := #[xVid]
            outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
    | .partition ptKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        match ptKind with
        | .concat =>
          if inps.size < 2 then throw s!"{ctx}: Concat requires at least 2 inputs, got {inps.size}"
          let mut cInps : Array ValueId := Array.mkEmpty inps.size
          let mut cShapes : Array (Array Nat) := Array.mkEmpty inps.size
          for nm in inps do
            let (v, ty) ← lookupRuntime valOf tyOf nm ctx
            cInps := cInps.push v
            cShapes := cShapes.push ty.shape
          let axAttr? := (nd.attr? "axis").map fun a => a.i
          let (axis, outShape) ← match planConcatOp cShapes axAttr? with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let outVid := nextId; nextId := nextId + 1
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          nodes := nodes.push {
            name := lbl
            op := .core (.concat axis)
            inputs := cInps
            outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
        | .split =>
          if inps.size < 1 then throw s!"{ctx}: Split missing data input"
          if nd.outputs.isEmpty then throw s!"{ctx}: Split requires at least 1 output"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let ax0 := nd.attrInt "axis" 0
          let numOutAttr? := (nd.attr? "num_outputs").map fun a => a.i
          let explicitSizes? : Option (Array Int) ←
            if inps.size >= 2 && !inps[1]!.isEmpty then
              let some sc := lookupAssoc consts inps[1]!
                | throw s!"{ctx}: Split sizes input '{inps[1]!}' must be a constant int64 tensor"
              some <$> sc.int64s
            else
              pure (nd.attrInts? "split")
          let (axis, sizes, outShapes) ← match planSplitOp xTy.shape ax0 numOutAttr? explicitSizes? nd.outputs.size with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let mut spOuts : Array (ValueId × TensorType) := Array.mkEmpty sizes.size
          for i in [:sizes.size] do
            let oVid := nextId; nextId := nextId + 1
            let oTy : TensorType := { shape := outShapes[i]!, dtype := .fp16 }
            spOuts := spOuts.push (oVid, oTy)
            tyOf := tyOf.push (oVid, oTy)
            if !nd.outputs[i]!.isEmpty then
              valOf := setAssoc valOf nd.outputs[i]! oVid
          nodes := nodes.push {
            name := lbl
            op := .split axis sizes
            inputs := #[xVid]
            outputs := spOuts
          }
        | .slice =>
          if inps.size < 1 then throw s!"{ctx}: Slice missing data input"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (starts, ends, axes0, steps0) ←
            if inps.size >= 3 then
              let readI64 := fun (slot : Nat) (label : String) => do
                let nm := inps[slot]!
                let some cs := lookupAssoc consts nm
                  | throw s!"{ctx}: Slice {label} '{nm}' must be a constant int64 tensor"
                cs.int64s
              let st ← readI64 1 "starts"
              let en ← readI64 2 "ends"
              let ax ← if inps.size >= 4 && !inps[3]!.isEmpty then readI64 3 "axes" else pure #[]
              let sp ← if inps.size >= 5 && !inps[4]!.isEmpty then readI64 4 "steps" else pure #[]
              pure (st, en, ax, sp)
            else
              let some st := nd.attrInts? "starts"
                | throw s!"{ctx}: Slice missing starts"
              let some en := nd.attrInts? "ends"
                | throw s!"{ctx}: Slice missing ends"
              let ax := (nd.attrInts? "axes").getD #[]
              pure (st, en, ax, #[])
          let (beg, en, st, outShape) ← match planSliceOp xTy.shape starts ends axes0 steps0 with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let outVid := nextId; nextId := nextId + 1
          let outTy : TensorType := { shape := outShape, dtype := .fp16 }
          nodes := nodes.push {
            name := lbl
            op := .core (.slice beg en st)
            inputs := #[xVid]
            outputs := #[(outVid, outTy)]
          }
          tyOf := tyOf.push (outVid, outTy)
          valOf := setAssoc valOf out0 outVid
    | .repPad rpKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        match rpKind with
        | .expand =>
          if inps.size != 2 then throw s!"{ctx}: Expand requires 2 inputs (input, shape)"
          let some sc := lookupAssoc consts inps[1]!
            | throw s!"{ctx}: Expand target shape '{inps[1]!}' must be a constant int64 tensor"
          let rawTarget ← sc.int64s
          match virt5D.find? fun e => e.1 == inps[0]! with
          | some (_, base4DVid, base4DShape, shape5D, unsqAx, _) =>
            let (out5D, rep) ← match planExpandVirt5D shape5D unsqAx rawTarget with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            virt5D := virt5D.push (out0, base4DVid, base4DShape, out5D, unsqAx, rep)
            elidedCount := elidedCount + 1
          | none =>
            let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
            let plan ← match planExpandOp xTy0.shape rawTarget with
              | .ok p => pure p
              | .error e => throw s!"{ctx}: {e}"
            let steps := lowerExpandSteps xTy0.dtype plan
            if steps.isEmpty then
              aliases := setAssoc aliases out0 inps[0]!
              elidedCount := elidedCount + 1
            else
              let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
              nodes := nodes'; tyOf := tyOf'; nextId := nextId'
              valOf := setAssoc valOf out0 outVid
        | .tile =>
          if inps.size != 2 then throw s!"{ctx}: Tile requires 2 inputs (input, repeats)"
          let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let some rc := lookupAssoc consts inps[1]!
            | throw s!"{ctx}: Tile repeats '{inps[1]!}' must be a constant int64 tensor"
          let rawReps ← rc.int64s
          let plan ← match planTileOp xTy0.shape rawReps with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let steps := lowerTileSteps xTy0.dtype plan
          if steps.isEmpty then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
            nodes := nodes'; tyOf := tyOf'; nextId := nextId'
            valOf := setAssoc valOf out0 outVid
        | .pad =>
          if inps.size < 1 then throw s!"{ctx}: Pad missing data input"
          if inps.size > 4 && !(inps.extract 4 inps.size).all String.isEmpty then
            throw s!"{ctx}: Pad expects at most 4 inputs (data, pads[, constant_value[, axes]]), got {inps.size}"
          let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let modeStr ← nd.attrStringChecked "mode" "constant"
          let rawPads ←
            if inps.size >= 2 && !inps[1]!.isEmpty then
              let some pc := lookupAssoc consts inps[1]!
                | throw s!"{ctx}: Pad pads '{inps[1]!}' must be a constant int64 tensor"
              if pc.dims.size != 1 then
                throw s!"{ctx}: Pad pads '{inps[1]!}' must be 1D, got shape {pc.dims.toList}"
              pc.int64s
            else if let some ps := nd.attrInts? "pads" then
              pure ps
            else
              throw s!"{ctx}: Pad missing constant 'pads' input/attribute"
          let rawAxes? : Option (Array Int) ←
            if inps.size >= 4 && !inps[3]!.isEmpty then
              let some ac := lookupAssoc consts inps[3]!
                | throw s!"{ctx}: Pad axes '{inps[3]!}' must be a constant int64 tensor"
              if ac.dims.size != 1 then
                throw s!"{ctx}: Pad axes '{inps[3]!}' must be 1D, got shape {ac.dims.toList}"
              some <$> ac.int64s
            else
              pure none
          let constVal : Float ←
            if inps.size >= 3 && !inps[2]!.isEmpty then
              let some vc := lookupAssoc consts inps[2]!
                | throw s!"{ctx}: Pad constant_value '{inps[2]!}' must be a constant scalar"
              if !(← vc.isScalar) then
                throw s!"{ctx}: Pad constant_value '{inps[2]!}' must be scalar, got shape {vc.dims.toList}"
              let vs ← vc.float64s
              if vs.size != 1 then
                throw s!"{ctx}: Pad constant_value must have 1 element, got {vs.size}"
              pure vs[0]!
            else if let some a := nd.attr? "value" then
              pure a.f
            else
              pure 0.0
          let plan ← match planPadOp xTy0.shape modeStr rawPads rawAxes? constVal with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          if plan.isElided then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            if !opts.allowViewOps then
              throw s!"{ctx}: non-zero Pad [{plan.pT},{plan.pL},{plan.pB},{plan.pR}] requires --allow-view-ops=true"
            let h1 := plan.pT + plan.h + plan.pB
            let w1 := plan.pL + plan.w + plan.pR
            let needsGuard := (h1 <= 128) && (w1 <= 128) &&
              match planTranspose { n := 1, c := plan.c, h := w1, w := h1 } #[0, 1, 3, 2] with
              | .ok _ => false
              | .error _ => true
            let steps := lowerSpatialPadSteps xTy0.dtype plan needsGuard
            let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
            nodes := nodes'; tyOf := tyOf'; nextId := nextId'
            valOf := setAssoc valOf out0 outVid
    | .spatialLayout slKind =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        match slKind with
        | .depthToSpace =>
          if inps.size != 1 then throw s!"{ctx}: DepthToSpace requires 1 input, got {inps.size}"
          let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let bsAttr? := (nd.attr? "blocksize").map fun a => a.i
          let modeStr ← nd.attrStringChecked "mode" "DCR"
          let plan ← match planDepthToSpaceOp xTy0.shape bsAttr? modeStr with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let steps ← match lowerDepthToSpaceSteps xTy0.dtype plan with
            | .ok s => pure s
            | .error e => throw s!"{ctx}: {e}"
          if steps.isEmpty then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
            nodes := nodes'; tyOf := tyOf'; nextId := nextId'
            valOf := setAssoc valOf out0 outVid
        | .spaceToDepth =>
          if inps.size != 1 then throw s!"{ctx}: SpaceToDepth requires 1 input, got {inps.size}"
          let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let bsAttr? := (nd.attr? "blocksize").map fun a => a.i
          let plan ← match planSpaceToDepthOp xTy0.shape bsAttr? with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let steps := lowerSpaceToDepthSteps xTy0.dtype plan
          if steps.isEmpty then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
            nodes := nodes'; tyOf := tyOf'; nextId := nextId'
            valOf := setAssoc valOf out0 outVid
        | .resize | .upsample =>
          let isUpsample := slKind == .upsample
          if inps.size < 1 then throw s!"{ctx}: {opName} missing data input"
          if !isUpsample then
            if inps.size > 4 && !(inps.extract 4 inps.size).all String.isEmpty then
              throw s!"{ctx}: Resize expects at most 4 inputs (X, roi, scales, sizes), got {inps.size}"
          else
            if inps.size > 2 && !(inps.extract 2 inps.size).all String.isEmpty then
              throw s!"{ctx}: Upsample expects at most 2 inputs (X, scales), got {inps.size}"
          let (xVid, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let hasRoi := !isUpsample && inps.size >= 2 && !inps[1]!.isEmpty
          let scales? : Option (Array Float) ←
            if isUpsample then
              if inps.size >= 2 && !inps[1]!.isEmpty then
                let some cs := lookupAssoc consts inps[1]!
                  | throw s!"{ctx}: Upsample scales must be constant"
                if cs.dims.size != 1 then
                  throw s!"{ctx}: Upsample scales '{inps[1]!}' must be 1D, got shape {cs.dims.toList}"
                some <$> cs.float64s
              else pure (nd.attrFloats? "scales")
            else
              if inps.size >= 3 && !inps[2]!.isEmpty then
                let some scCs := lookupAssoc consts inps[2]!
                  | throw s!"{ctx}: Resize scales '{inps[2]!}' must be a constant float tensor"
                if scCs.dims.size != 1 then
                  throw s!"{ctx}: Resize scales '{inps[2]!}' must be 1D, got shape {scCs.dims.toList}"
                some <$> scCs.float64s
              else pure none
          let sizes? : Option (Array Int) ←
            if !isUpsample && inps.size >= 4 && !inps[3]!.isEmpty then
              let some szCs := lookupAssoc consts inps[3]!
                | throw s!"{ctx}: Resize sizes '{inps[3]!}' must be a constant int64 tensor"
              if szCs.dims.size != 1 then
                throw s!"{ctx}: Resize sizes '{inps[3]!}' must be 1D, got shape {szCs.dims.toList}"
              some <$> szCs.int64s
            else pure none
          let plan ← match planResizeOp isUpsample xTy0.shape nd.attributes hasRoi scales? sizes? with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          if plan.isElided then
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          else
            if !opts.allowViewOps then
              let mName := if plan.mode == .linear then "linear" else "nearest"
              throw s!"{ctx}: {opName} mode='{mName}' with scales=({plan.sh},{plan.sw}) requires --allow-view-ops=true"
            let steps ← match plan.mode with
              | .linear =>
                match lowerBilinearResize2xSteps xTy0.dtype plan with
                | .ok s => pure s
                | .error e => throw s!"{ctx}: {e}"
              | .nearest =>
                match lowerNearestResizeSteps xTy0.dtype plan with
                | .ok s => pure s
                | .error e => throw s!"{ctx}: {e}"
            let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf
            nodes := nodes'; tyOf := tyOf'; nextId := nextId'
            valOf := setAssoc valOf out0 outVid
    | .conv convOp =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 convolution lowering (`Conv`, `ConvTranspose`):
        -- 2D standard `Conv` plan/shape + core step (`buildConv2dCoreWave6Steps`) and
        -- `ConvTranspose` plan/pad/polyphase-axis geometry validated by `Vane.Proofs.wave6_conv_sound`.
        -- Outside semantic proof scope: `Conv1d` reshape wrapper, dilated `Conv` host-side FP64
        -- weight expansion, and `ConvTranspose` host-side polyphase packing / `DepthToSpace` tiling.
        match convOp with
        | .conv =>
          if inps.size < 2 then throw s!"{ctx}: expected at least 2 inputs (X, W)"
          let (xVid0, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          if xTy0.shape.size != 4 && xTy0.shape.size != 3 then
            throw s!"{ctx}: Conv requires 4D [1,C,H,W] or 3D [1,C,L] input, got rank {xTy0.shape.size} ({xTy0.shape.toList})"
          if xTy0.shape[0]! != 1 then
            throw s!"{ctx}: Conv batch dimension N={xTy0.shape[0]!} != 1"
          let (dh, dw) ← match parseConvDilationsWave6 (xTy0.shape.size == 3) nd.attributes with
            | .ok d => pure d
            | .error e => throw s!"{ctx}: {e}"
          let hasBiasInp := inps.size >= 3 && !inps[2]!.isEmpty
          if dh > 1 || dw > 1 then
            let some wc := lookupAssoc consts inps[1]!
              | throw s!"{ctx}: dilated Conv (dilations=[{dh},{dw}]) requires a constant float weight initializer (runtime or quantized dilated weights are not supported)"
            let wRaw ← match wc.float64s with
              | .ok vs => pure vs
              | .error e => throw s!"{ctx}: dilated Conv weight '{inps[1]!}' must be a constant float tensor ({e})"
            if wc.isFromSafeTensors && !sfCounted.contains inps[1]! then
              sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
            let (bVid?, bShape?) ←
              if hasBiasInp then
                let (bv, vmB, tmB, ndsB, nidB, sfcB, sfsB) ←
                  materializeFloatConst inps[2]! consts valOf tyOf nodes nextId sfUsed sfCounted ctx
                valOf := vmB; tyOf := tmB; nodes := ndsB; nextId := nidB; sfUsed := sfcB; sfCounted := sfsB
                let bTy ← getTy tyOf bv ctx
                pure (some bv, some bTy.shape)
              else
                pure (none, none)
            let plan ← match planConvWave6 nd.attributes xTy0.shape wc.dims bShape? with
              | .ok p => pure p
              | .error e => throw s!"{ctx}: {e}"
            let wExp ← match expandDilatedConvWeightWave6 plan wRaw with
              | .ok we => pure we
              | .error e => throw s!"{ctx}: {e}"
            let (outVid, steps, nid') ← match buildConvEmitWave6Steps plan xVid0 xTy0.dtype none (some wExp) bVid? nextId with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
            nodes := nodes'
            tyOf := tyOf'
            nextId := nid'
            valOf := setAssoc valOf out0 outVid
          else
            let (wVid0, vmW, tmW, ndsW, nidW, sfcW, sfsW) ←
              materializeFloatConst inps[1]! consts valOf tyOf nodes nextId sfUsed sfCounted ctx
            valOf := vmW; tyOf := tmW; nodes := ndsW; nextId := nidW; sfUsed := sfcW; sfCounted := sfsW
            let wTy0 ← getTy tyOf wVid0 ctx
            let (bVid?, bShape?) ←
              if hasBiasInp then
                let (bv, vmB, tmB, ndsB, nidB, sfcB, sfsB) ←
                  materializeFloatConst inps[2]! consts valOf tyOf nodes nextId sfUsed sfCounted ctx
                valOf := vmB; tyOf := tmB; nodes := ndsB; nextId := nidB; sfUsed := sfcB; sfCounted := sfsB
                let bTy ← getTy tyOf bv ctx
                pure (some bv, some bTy.shape)
              else
                pure (none, none)
            let plan ← match planConvWave6 nd.attributes xTy0.shape wTy0.shape bShape? with
              | .ok p => pure p
              | .error e => throw s!"{ctx}: {e}"
            let (outVid, steps, nid') ← match buildConvEmitWave6Steps plan xVid0 xTy0.dtype (some (wVid0, wTy0.dtype)) none bVid? nextId with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
            nodes := nodes'
            tyOf := tyOf'
            nextId := nid'
            valOf := setAssoc valOf out0 outVid
        | .convTranspose =>
          if inps.size < 2 then
            throw s!"{ctx}: ConvTranspose requires at least 2 inputs (X, W)"
          let (xVid0, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (outVid, steps, nid', sfc', sfs') ←
            match buildConvTransposeWave6Steps nd.attributes inps opts.allowViewOps consts xVid0 xTy0 nextId sfUsed sfCounted with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nid'; sfUsed := sfc'; sfCounted := sfs'
          valOf := setAssoc valOf out0 outVid
    | .pool poolOp =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 pooling lowering (`MaxPool`, `AveragePool`, `GlobalAveragePool`,
        -- `GlobalMaxPool`): plan/shape + emitted step (`buildLocalPoolWave6Steps`,
        -- `buildGlobalPoolWave6Steps`) validated by `Vane.Proofs.wave6_pool_sound`.
        if inps.size != 1 then throw s!"{ctx}: expected 1 input"
        let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
        match poolOp with
        | .maxPool | .averagePool =>
          let kind : PoolKind := match poolOp with | .maxPool => .max | _ => .avg
          let plan ← match planLocalPoolWave6 opts.target kind nd.attributes xTy.shape with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let (outVid, steps, nid') := buildLocalPoolWave6Steps plan xVid nextId
          let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nid'
          valOf := setAssoc valOf out0 outVid
        | .globalAveragePool | .globalMaxPool =>
          let isMax : Bool := match poolOp with | .globalMaxPool => true | _ => false
          let plan ← match planGlobalPoolWave6 isMax xTy.shape with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let (outVid, steps, nid') := buildGlobalPoolWave6Steps plan xVid nextId
          let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nid'
          valOf := setAssoc valOf out0 outVid
    | .linear linOp =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 linear lowering (`Gemm`, `MatMul`):
        -- plan/shape + core emitted steps (`buildGemmCoreWave6Steps`,
        -- `buildStaticMatMulCoreWave6Steps`, `buildDynamicMatMulWave6Steps`) validated by
        -- `Vane.Proofs.wave6_linear_sound`.
        -- Outside semantic proof scope: host-side FP64 weight transposition / alpha-beta packing
        -- for `Gemm` and static-weight `MatMul`, and head-stacked 4D (`H_a = H_b = 1`) dynamic `MatMul`.
        match linOp with
        | .gemm =>
          if inps.size < 2 then throw s!"{ctx}: expected at least 2 inputs"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (outVid, steps, nid', sfc', sfs') ←
            match buildGemmWave6Steps nd.attributes inps xVid xTy consts nextId sfUsed sfCounted with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nid'; sfUsed := sfc'; sfCounted := sfs'
          valOf := setAssoc valOf out0 outVid
        | .matMul =>
          if inps.size != 2 then throw s!"{ctx}: expected 2 inputs, got {inps.size}"
          match lookupAssoc consts inps[1]! with
          | some bc =>
            let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
            let (outVid, steps, nid', sfc', sfs') ←
              match buildStaticMatMulWave6Steps xVid xTy bc inps[1]! nextId sfUsed sfCounted with
              | .ok r => pure r
              | .error e => throw s!"{ctx}: {e}"
            let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
            nodes := nodes'
            tyOf := tyOf'
            nextId := nid'; sfUsed := sfc'; sfCounted := sfs'
            valOf := setAssoc valOf out0 outVid
          | none =>
            if (lookupAssoc consts inps[0]!).isSome then
              throw s!"{ctx}: constant LHS with dynamic RHS in MatMul is not supported"
            let (aVid, aTy) ← lookupRuntime valOf tyOf inps[0]! ctx
            let (bVid, bTy) ← lookupRuntime valOf tyOf inps[1]! ctx
            let plan ← match planDynamicMatMulWave6 aTy.shape bTy.shape with
              | .ok p => pure p
              | .error e => throw s!"{ctx}: {e}"
            let (outVid, steps, nid') := buildDynamicMatMulWave6Steps plan aVid bVid nextId
            let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
            nodes := nodes'
            tyOf := tyOf'
            nextId := nid'
            valOf := setAssoc valOf out0 outVid
    | .norm normOp =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 normalization lowering (`BatchNormalization`, `LayerNormalization`,
        -- `RMSNormalization`, `SimplifiedLayerNormalization`, `InstanceNormalization`,
        -- `GroupNormalization`):
        -- plans/shapes + fixed 4D `decomposeNode` structural pinning validated by
        -- `Vane.Proofs.wave6_batchNorm_sound` and `wave6_layerRmsNorm_sound`; 6/7-step spatial
        -- norm core (`buildSpatialNormCoreWave6Steps`) + `GroupNormalization` reshape element-count
        -- preservation validated by `Vane.Proofs.wave6_instanceGroupNorm_sound`.
        -- Outside semantic proof scope: `GroupNormalization` (`G < C`) reshape wrapper,
        -- `InstanceNormalization`/`GroupNormalization` per-channel affine tails, `BatchNormalization`
        -- host-side `computeBNAffineF64`, and 3D BN reshape wrapper.
        match normOp with
        | .batchNorm =>
          if inps.size < 5 then throw s!"{ctx}: expected 5 inputs (X, scale, B, mean, var)"
          let (xVid0, xTy0) ← lookupRuntime valOf tyOf inps[0]! ctx
          let plan ← match planBatchNormWave6 nd.attributes xTy0.shape inps.size with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let (xVid, xTy) ←
            if plan.is3D then
              match findBypassedReshape4D nodes tyOf xVid0 plan.x4Shape with
              | some pair => pure pair
              | none =>
                let x4Vid := nextId; nextId := nextId + 1
                let x4Ty : TensorType := { shape := plan.x4Shape, dtype := xTy0.dtype }
                nodes := nodes.push {
                  name := s!"{lbl}_in4d"
                  op := .core (.reshape x4Ty.shape)
                  inputs := #[xVid0]
                  outputs := #[(x4Vid, x4Ty)]
                }
                tyOf := tyOf.push (x4Vid, x4Ty)
                pure (x4Vid, x4Ty)
            else
              pure (xVid0, xTy0)
          let mut bnInps : Array ValueId := #[xVid]
          for slot in [1:5] do
            let slotName := inps[slot]!
            let (cv, vm, tm, nds, nid, sfc, sfs) ←
              materializeFloatConst slotName consts valOf tyOf nodes nextId sfUsed sfCounted ctx
            valOf := vm; tyOf := tm; nodes := nds; nextId := nid; sfUsed := sfc; sfCounted := sfs
            bnInps := bnInps.push cv
          let bnOutVid := nextId; nextId := nextId + 1
          if plan.is3D then
            nodes := nodes.push {
              name := s!"{lbl}_bn"
              op := plan.highOp
              inputs := bnInps
              outputs := #[(bnOutVid, xTy)]
            }
            tyOf := tyOf.push (bnOutVid, xTy)
            let out3Vid := nextId; nextId := nextId + 1
            nodes := nodes.push {
              name := lbl
              op := .core (.reshape xTy0.shape)
              inputs := #[bnOutVid]
              outputs := #[(out3Vid, xTy0)]
            }
            tyOf := tyOf.push (out3Vid, xTy0)
            valOf := setAssoc valOf out0 out3Vid
          else
            nodes := nodes.push {
              name := lbl
              op := plan.highOp
              inputs := bnInps
              outputs := #[(bnOutVid, xTy)]
            }
            tyOf := tyOf.push (bnOutVid, xTy)
            valOf := setAssoc valOf out0 bnOutVid
        | .layerNorm =>
          if inps.size < 2 then throw s!"{ctx}: LayerNormalization requires at least 2 inputs (X, Scale[, B])"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let hasBias := inps.size >= 3 && !inps[2]!.isEmpty
          let plan ← match planLayerNormWave6 nd.attributes xTy.shape inps.size hasBias with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let mut lnInps : Array ValueId := #[xVid]
          let (scVid, vm1, tm1, nds1, nid1, sfc1, sfs1) ←
            match lookupAssoc valOf inps[1]! with
            | some sv => pure (sv, valOf, tyOf, nodes, nextId, sfUsed, sfCounted)
            | none =>
              materializeFloatConst inps[1]! consts valOf tyOf nodes nextId sfUsed sfCounted ctx
          valOf := vm1; tyOf := tm1; nodes := nds1; nextId := nid1; sfUsed := sfc1; sfCounted := sfs1
          lnInps := lnInps.push scVid
          if hasBias then
            let (bVid, vm2, tm2, nds2, nid2, sfc2, sfs2) ←
              match lookupAssoc valOf inps[2]! with
              | some bv => pure (bv, valOf, tyOf, nodes, nextId, sfUsed, sfCounted)
              | none =>
                materializeFloatConst inps[2]! consts valOf tyOf nodes nextId sfUsed sfCounted ctx
            valOf := vm2; tyOf := tm2; nodes := nds2; nextId := nid2; sfUsed := sfc2; sfCounted := sfs2
            lnInps := lnInps.push bVid
          let yVid := nextId; nextId := nextId + 1
          let mut lnOuts : Array (ValueId × TensorType) := #[(yVid, xTy)]
          tyOf := tyOf.push (yVid, xTy)
          valOf := setAssoc valOf out0 yVid
          let redTy : TensorType := { shape := plan.redShape, dtype := .fp16 }
          let hasMean := nd.outputs.size >= 2 && !nd.outputs[1]!.isEmpty
          let hasInvStd := nd.outputs.size >= 3 && !nd.outputs[2]!.isEmpty
          if hasMean || hasInvStd then
            let mVid := nextId; nextId := nextId + 1
            lnOuts := lnOuts.push (mVid, redTy)
            tyOf := tyOf.push (mVid, redTy)
            if hasMean then
              valOf := setAssoc valOf nd.outputs[1]! mVid
          if hasInvStd then
            let isVid := nextId; nextId := nextId + 1
            lnOuts := lnOuts.push (isVid, redTy)
            tyOf := tyOf.push (isVid, redTy)
            valOf := setAssoc valOf nd.outputs[2]! isVid
          nodes := nodes.push {
            name := lbl
            op := plan.highOp
            inputs := lnInps
            outputs := lnOuts
          }
        | .rmsNorm | .simplifiedLayerNorm =>
          let isSimp : Bool := match normOp with | .simplifiedLayerNorm => true | _ => false
          let opName := if isSimp then "SimplifiedLayerNormalization" else "RMSNormalization"
          if inps.size != 2 || inps[1]!.isEmpty then
            throw s!"{ctx}: {opName} requires 2 inputs (X, Scale)"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let scName := inps[1]!
          let scShape ← match lookupAssoc valOf scName with
            | some sv =>
              let svTy ← getTy tyOf sv ctx
              pure svTy.shape
            | none =>
              let some cs := lookupAssoc consts scName
                | throw s!"{ctx}: unknown scale '{scName}'"
              pure cs.dims
          let nonEmptyOuts := nd.outputs.map fun s => !s.isEmpty
          let plan ← match planRmsNormWave6 isSimp nd.attributes xTy.shape scShape nonEmptyOuts with
            | .ok p => pure p
            | .error e => throw s!"{ctx}: {e}"
          let scVid ← match lookupAssoc valOf scName with
            | some sv =>
              let svTy ← getTy tyOf sv ctx
              if svTy.numElems > 1 && svTy.shape != plan.scaleCanonShape then
                let rsVid := nextId; nextId := nextId + 1
                let rsTy : TensorType := { shape := plan.scaleCanonShape, dtype := svTy.dtype }
                nodes := nodes.push {
                  name := s!"{lbl}_scale_canon"
                  op := .core (.reshape plan.scaleCanonShape)
                  inputs := #[sv]
                  outputs := #[(rsVid, rsTy)]
                }
                tyOf := tyOf.push (rsVid, rsTy)
                pure rsVid
              else
                pure sv
            | none =>
              let some cs := lookupAssoc consts scName
                | throw s!"{ctx}: unknown scale '{scName}'"
              let vals ← cs.float64s
              if cs.isFromSafeTensors && !sfCounted.contains scName then
                sfUsed := sfUsed + 1; sfCounted := sfCounted.push scName
              let scShapeOut : Array Nat := if vals.size == 1 then #[] else plan.scaleCanonShape
              let sv := nextId; nextId := nextId + 1
              let scTy : TensorType := { shape := scShapeOut, dtype := .f32 }
              nodes := nodes.push {
                name := scName
                op := .core (.const (.f32 vals))
                inputs := #[]
                outputs := #[(sv, scTy)]
              }
              tyOf := tyOf.push (sv, scTy)
              pure sv
          let yVid := nextId; nextId := nextId + 1
          let mut rnOuts : Array (ValueId × TensorType) := #[(yVid, xTy)]
          tyOf := tyOf.push (yVid, xTy)
          valOf := setAssoc valOf out0 yVid
          if plan.hasInvStdOut then
            let redTy : TensorType := { shape := plan.redShape, dtype := xTy.dtype }
            let isVid := nextId; nextId := nextId + 1
            rnOuts := rnOuts.push (isVid, redTy)
            tyOf := tyOf.push (isVid, redTy)
            valOf := setAssoc valOf nd.outputs[1]! isVid
          nodes := nodes.push {
            name := lbl
            op := plan.highOp
            inputs := #[xVid, scVid]
            outputs := rnOuts
          }
        | .instanceNorm | .groupNorm =>
          let isGroup : Bool := match normOp with | .groupNorm => true | _ => false
          let opName := if isGroup then "GroupNormalization" else "InstanceNormalization"
          if inps.size != 3 || inps[0]!.isEmpty || inps[1]!.isEmpty || inps[2]!.isEmpty then
            throw s!"{ctx}: {opName} requires 3 non-empty inputs (X, scale, B), got {inps.size}"
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (outVid, steps, nid', sfc', sfs') ←
            match buildInstanceOrGroupNormWave6Steps isGroup nd.attributes inps nd.outputs opts.allowViewOps xVid xTy consts valOf tyOf nextId sfUsed sfCounted with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
          nodes := nodes'
          tyOf := tyOf'
          nextId := nid'; sfUsed := sfc'; sfCounted := sfs'
          valOf := setAssoc valOf out0 outVid
    | .gather =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 `Gather` lowering (constant folding + verified runtime 4D gather):
        -- output shape, contiguous-run coalescing, and direct axis-run step builder
        -- (`buildAxisGatherRunsWave6Steps`, incl. full-axis passthrough & repeated-slice reuse)
        -- validated against independent 4D `Gather` semantics by `Vane.Proofs.wave6_gather_sound`.
        -- Outside semantic proof scope: host-side constant-data folding and unaligned axis-3 tiled
        -- H<->W transpose `Gather` (`emitGatherAxis3TiledWave6Steps`).
        if inps.size != 2 || inps[0]!.isEmpty || inps[1]!.isEmpty then
          throw s!"{ctx}: Gather requires 2 non-empty inputs (data, indices), got {inps.size}"
        let some idxCs := lookupAssoc consts inps[1]!
          | throw s!"{ctx}: Gather indices '{inps[1]!}' must be a constant integer tensor (dynamic Gather indices are not supported)"
        if idxCs.isFromSafeTensors && !sfCounted.contains inps[1]! then
          sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[1]!
        let rawIdx ← idxCs.int64s
        let idxTotal ← match shapeProductChecked idxCs.dims "Gather indices" with
          | .ok n => pure n
          | .error e => throw s!"{ctx}: {e}"
        if idxTotal == 0 then
          throw s!"{ctx}: Gather indices must be non-empty (got shape {idxCs.dims.toList})"
        if rawIdx.size != idxTotal then
          throw s!"{ctx}: Gather indices element count {rawIdx.size} != shape product {idxTotal}"
        match lookupAssoc consts inps[0]! with
        | some dataCs =>
          if dataCs.isFromSafeTensors && !sfCounted.contains inps[0]! then
            sfUsed := sfUsed + 1; sfCounted := sfCounted.push inps[0]!
          let folded ← match buildGatherConstWave6 nd.attributes out0 dataCs idxCs.dims rawIdx with
            | .ok c => pure c
            | .error e => throw s!"{ctx}: {e}"
          consts := setAssoc consts out0 folded
          elidedCount := elidedCount + 1
        | none =>
          let (xVid, xTy) ← lookupRuntime valOf tyOf inps[0]! ctx
          let (outVid?, steps, nid') ←
            match buildGatherRuntimeWave6Steps nd.attributes xVid xTy idxCs.dims rawIdx opts.allowViewOps nextId with
            | .ok r => pure r
            | .error e => throw s!"{ctx}: {e}"
          match outVid? with
          | none =>
            aliases := setAssoc aliases out0 inps[0]!
            elidedCount := elidedCount + 1
          | some outVid =>
            let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
            nodes := nodes'
            tyOf := tyOf'
            nextId := nid'
            valOf := setAssoc valOf out0 outVid
    | .dequantizeLinear =>
        let (inps, out0) ← requireVerifiedNodeOut nd aliases ctx
        -- Proof-gated Wave 6 `DequantizeLinear` lowering:
        -- plan/shape/zero-point expansion + 2-node step emission (`dequantizeLinearStepsWave6`)
        -- validated by `Vane.Proofs.wave6_dequantizeLinear_sound`.
        -- Outside semantic proof scope: host-side `QuantWeightSpec.materializeExactScales`.
        let (outVid, steps, nid') ←
          match buildDequantizeLinearWave6Steps nd.attributes inps consts nextId with
          | .ok r => pure r
          | .error e => throw s!"{ctx}: {e}"
        let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf
        nodes := nodes'
        tyOf := tyOf'
        nextId := nid'
        valOf := setAssoc valOf out0 outVid

  let mut outVids : Array ValueId := Array.mkEmpty g.outputs.size
  for oi in [:g.outputs.size] do
    let graphOutputName := resolveAliasStr aliases g.outputs[oi]!.name
    let ov ← match lookupAssoc valOf graphOutputName with
      | some v => pure v
      | none =>
        match lookupAssoc consts graphOutputName with
        | some cs =>
          let (in0Vid, _, in0Ty) := ssaInputs[0]!
          let (vOut, nds', tm', nid', sfc', sfs') ← materializeFoldedConstOutputIR
            graphOutputName oi cs in0Vid in0Ty nodes tyOf nextId sfUsed sfCounted
          nodes := nds'; tyOf := tm'; nextId := nid'; sfUsed := sfc'; sfCounted := sfs'
          pure vOut
        | none =>
          throw s!"graph output[{oi}]: unknown runtime tensor '{graphOutputName}' (missing producer or constant)"
    outVids := outVids.push ov

  if nodes.isEmpty then
    let mut copiedOuts : Array ValueId := Array.mkEmpty outVids.size
    for oi in [:outVids.size] do
      let srcVid := outVids[oi]!
      let srcTy ← getTy tyOf srcVid s!"graph output[{oi}]"
      let dstVid := nextId; nextId := nextId + 1
      nodes := nodes.push {
        name := s!"{g.outputs[oi]!.name}_copy"
        op := .core (.lut .copy)
        inputs := #[srcVid]
        outputs := #[(dstVid, srcTy)]
      }
      tyOf := tyOf.push (dstVid, srcTy)
      copiedOuts := copiedOuts.push dstVid
    outVids := copiedOuts

  let highGraph : SSAGraph HighOp := {
    target := opts.target
    inputs := ssaInputs
    nodes := nodes
    outputs := outVids
  }
  pure (highGraph, elidedCount, sfUsed)

-- ============================================================================
-- End-to-End ONNX -> L1 TensorIR -> L2 AneIR -> L3 MachineIR -> L4 SyncAndEmit
-- ============================================================================

/-- Lower a sealed `VerifiedOnnxModel` through L1 (`TensorIR`) → L2 (`AneIR`) into a verified `LowerResult`. -/
def lowerOnnx (model : VerifiedOnnxModel) (opts : LowerOptions := {}) : Except String LowerResult := do
  let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts
  let pipeCfg : PassConfig := {
    enableFusion := !opts.noFuse
    allowViewOps := opts.allowViewOps
    quantize := opts.quantize
  }
  let pipeRes ← runStandardPipeline highGraph pipeCfg
  let outNames := model.graph.outputs.map fun o => o.name
  let aneProg ← Vane.Backend.LayoutSelect.lowerCoreToAne pipeRes.coreGraph {
    placement := opts.placement
    allowViewOps := opts.allowViewOps
    outputNames := outNames
  }

  -- Validate lowered output ONNX shapes against declared static output dimensions for ALL outputs.
  let mut outShapes4D : Array Shape4D := Array.mkEmpty model.graph.outputs.size
  for oi in [:model.graph.outputs.size] do
    let declOut := model.graph.outputs[oi]!
    let outLogical := aneProg.outputLogicalShapes[oi]!
    if declOut.hasShape && !declOut.dims.isEmpty then
      if outLogical.size != declOut.dims.size then
        throw s!"graph output '{declOut.name}': lowered ONNX shape {outLogical.toList} (rank {outLogical.size}) != declared output rank {declOut.dims.size}"
      for i in [:declOut.dims.size] do
        let d := declOut.dims[i]!
        if d.hasValue && d.value > 0 then
          if outLogical[i]! != d.value.toNat then
            throw s!"graph output '{declOut.name}': lowered ONNX shape {outLogical.toList} != declared output dim[{i}]={d.value}"
    let oSh4 ← logicalToShape4D outLogical s!"graph output '{declOut.name}'"
    outShapes4D := outShapes4D.push oSh4

  let gInputs : Array GraphInput := aneProg.graph.inputs.map fun (_, nm, ty) =>
    let sh := (tensorTypeToShape4D ty nm).toOption.getD { n := 1, c := 1, h := 1, w := 1 }
    { name := nm, shape := shape4DToDims sh }

  let summary : LowerSummary := {
    target := opts.target
    placement := opts.placement
    inputs := gInputs
    output := outNames[0]!
    outputShape := outShapes4D[0]!
    outputs := outNames
    outputShapes := outShapes4D
    onnxNodeCount := model.graph.nodes.size
    nodeCount := aneProg.graph.nodes.size
    fusedBnCount := pipeRes.stats.fusedBnCount
    fusedActCount := pipeRes.stats.fusedActCount
    fusedMatmulCount := pipeRes.stats.fusedMatmulCount
    elidedCount := decodeElided + pipeRes.stats.elidedCount
    weightCount := aneProg.weightCount
    weightBytes := aneProg.weightBytes
    safeTensorsUsed := sfUsed
    quantizedConvCount := pipeRes.stats.quantizedConvCount
    warnings := #[]
  }

  pure {
    summary := summary
    highGraph := pipeRes.highGraph
    coreGraph := pipeRes.coreGraph
    aneProgram := aneProg
  }

/-- Lower a sealed `VerifiedOnnxModel` directly through L1 (`TensorIR`) → L2 (`AneIR` + SOK + rolling cascades) →
    L3 (`MachineIR` + `MemoryPlan`) → L4 (`SyncAndEmit`) into a verified HWX + 4 LOAD sections.
    Supports both single-output and multi-output (`1..3` outputs) ONNX models natively! -/
def compileOnnx (model : VerifiedOnnxModel) (opts : LowerOptions := {}) : Except String CompiledOnnx := do
  let lowered ← lowerOnnx model opts
  let (finalAne, cm) ← compileAneProgram lowered.aneProgram opts.stripMode opts.allowWStrip
  let compiled := compiledMachineToGraph cm (some finalAne)
  pure {
    lowered := lowered
    compiled := compiled
    aneProgram := finalAne
    machineProgram := cm.machine
  }

end Vane.Frontend.Lower
