module

public import Test.Harness
import Test.OnnxCommon
import Vane.Spec.OnnxGraphSem

open Vane.Binary
open Vane.Float16
open Vane.Quant
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open OnnxCommon

/-!
# Verified ONNX Quantized Weight E2E Tests (`Test.OnnxQuant`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes with `DequantizeLinear`
(`UINT8`, `INT8`, `UINT4`, `INT4`), quantized `Conv` (`1×1` and `3×3`), static quantized `Gemm`,
fused quantized `Conv + Act`, standalone non-fused LUT (`HardSigmoid`), and SOK output-channel
splits (`Cout = 768 > 512`), verified via `compileOnnxBytes` → strict
`verifyHwxTasksWithFootprints ... true` → `runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes`
across both `h16` and `h17`, plus comprehensive negative rejection tests.
-/

namespace OnnxQuantTests

-- ============================================================================
-- Quantized ONNX Protobuf Tensor Builders
-- ============================================================================

/-- Pack an array of 4-bit nibbles (`0..15`) LSB-first (2 elements per byte). -/
private def pack4BitNibbles (nibbles : Array UInt8) : ByteArray := Id.run do
  let nBytes := (nibbles.size + 1) / 2
  let mut out := ByteArray.emptyWithCapacity nBytes
  for i in [:nBytes] do
    let lo := (nibbles.getD (2 * i) 0) &&& 0x0f
    let hi := (nibbles.getD (2 * i + 1) 0) &&& 0x0f
    out := out.push (lo ||| (hi <<< 4))
  return out

/-- Convert a `List Nat` logical shape to ONNX protobuf `Array Int` dimensions. -/
private def toIntDims (sh : List Nat) : Array Int :=
  sh.toArray.map Int.ofNat

/-- Encode a quantized `TensorProto` using `raw_data` (field 9). -/
private def pbQuantRawTensor (name : String) (dataType : Nat) (dims : Array Int)
    (raw : ByteArray) : ProtoBuilder :=
  let b0 := dims.foldl (fun b d => b.writeInt64 1 d) ProtoBuilder.empty
  let b1 := b0.writeInt64 2 (Int.ofNat dataType)
  let b2 := b1.writeString 8 name
  b2.writeBytes 9 raw

/-- Encode a quantized `TensorProto` using packed `int32_data` (field 5). -/
private def pbQuantInt32Tensor (name : String) (dataType : Nat) (dims : Array Int)
    (vals : Array Int) : ProtoBuilder :=
  let b0 := dims.foldl (fun b d => b.writeInt64 1 d) ProtoBuilder.empty
  let b1 := b0.writeInt64 2 (Int.ofNat dataType)
  let b2 := b1.writePackedInt32 5 vals
  b2.writeString 8 name

/-- Encode a deterministic `INT8` weight/ZP array as raw two's-complement bytes (`-64..63`). -/
private def mkDetInt8Bytes (n : Nat) (seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let v : Int := ((i * 13 + seed * 7 + 5) % 127 : Nat) - 63
    let b : UInt8 := (if v < 0 then (v + 256).toNat else v.toNat).toUInt8
    out := out.push b
  return out

/-- Encode a deterministic `UINT8` weight/ZP array (`0..255`). -/
private def mkDetUint8Bytes (n : Nat) (seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let b : UInt8 := ((i * 17 + seed * 11 + 3) % 256).toUInt8
    out := out.push b
  return out

/-- Encode a deterministic 4-bit nibble array (`0..15`, representing `UINT4` `0..15` or
    two's-complement `INT4` `-8..7`). -/
private def mkDet4BitNibbles (n : Nat) (seed : Nat) : Array UInt8 :=
  Array.ofFn (n := n) fun i =>
    ((i.val * 5 + seed * 3 + 1) % 16).toUInt8

/-- Encode a signed 4-bit integer `v ∈ [-8, 7]` into its 4-bit two's-complement nibble (`0..15`). -/
private def signed4Nibble (v : Int) : UInt8 :=
  (if v < 0 then (v + 16).toNat else v.toNat).toUInt8

/-- Convert a `ByteArray` into an `Array Int` of unsigned byte values (`0..255`) for
    packed `int32_data` encoding. -/
private def byteArrayToUint8Ints (bs : ByteArray) : Array Int :=
  Array.ofFn (n := bs.size) fun i => Int.ofNat (bs.get! i.val).toNat

/-- Small positive FP16 scale words suited for quantized Conv/Gemm without overflow. -/
private def quantScaleFp16Vals : Array UInt16 := #[
  0x2400, -- 2^-6 = 0.015625
  0x2800, -- 2^-5 = 0.03125
  0x2a00, -- 3 * 2^-6 = 0.046875
  0x2c00, -- 2^-4 = 0.0625
  0x2e00, -- 3 * 2^-5 = 0.09375
  0x3000  -- 2^-3 = 0.125
]

/-- Small finite FP16 bias words that fold cleanly with `quantScaleFp16Vals`. -/
private def quantBiasFp16Vals : Array UInt16 := #[
  0x0000, --  0.0
  0x3000, -- +0.125
  0xb000, -- -0.125
  0x3400, -- +0.25
  0xb400, -- -0.25
  0x3800, -- +0.5
  0xb800  -- -0.5
]

/-- Expected native quantized `AneOp.neConv` and compiled HWX properties verified on every
    positive test chain so no silent FP16 fallback or unsplit SOK path can slip through. -/
private structure ExpectQuantSpec where
  format : QuantFormat
  scalePexp : Nat := 0
  hasZeroPoint : Bool := false
  expectedAneOps? : Option Nat := none
  expectedNeConvOps : Nat := 1
  minHwxNeConvTasks : Nat := 1
  expectedConvActs? : Option (List Bool) := none
  expectStandaloneNeAct : Bool := false

/-- Verify that a compiled `VerifiedUnifiedChain` lowers to native `WeightData.quant` (never
    `WeightData.fp16`) at both top-level and post-split `AneProgram` IR levels, with exact
    `format`, `scalePexp`, `zeroPoints.isSome`, activation fusion, and HWX `neConv`/`neAct`
    task counts. -/
private def expectQuantChain (lbl : String) (exp : ExpectQuantSpec) :
    Target → VerifiedUnifiedChain → Except String Unit := fun tgt chain => do
  let checkNeConvNodes (scope : String) (nodes : Array (IRNode AneOp)) :
      Except String (List Bool) := do
    let mut acts : List Bool := []
    for nd in nodes do
      match nd.op with
      | .neConv _ _ _ _ _ _ _ _ weight _ act .. =>
        match weight with
        | .fp16 _ =>
          throw s!"{lbl}/{tgt.name} ({scope}): neConv fell back to WeightData.fp16 instead of WeightData.quant"
        | .quant qSpec =>
          if qSpec.format != exp.format then
            throw s!"{lbl}/{tgt.name} ({scope}): format mismatch: expected {exp.format.name}, got {qSpec.format.name}"
          if qSpec.scalePexp != exp.scalePexp then
            throw s!"{lbl}/{tgt.name} ({scope}): scalePexp mismatch: expected {exp.scalePexp}, got {qSpec.scalePexp}"
          if qSpec.zeroPoints.isSome != exp.hasZeroPoint then
            throw s!"{lbl}/{tgt.name} ({scope}): zeroPoints.isSome mismatch: expected {exp.hasZeroPoint}, got {qSpec.zeroPoints.isSome}"
          acts := acts ++ [act != .none]
      | _ => pure ()
    pure acts
  match chain.kind with
  | .spatialTile _ =>
    throw s!"{lbl}/{tgt.name}: unexpected spatialTile chain for quantized test"
  | .dag vc =>
    if let some wantOps := exp.expectedAneOps? then
      if vc.prog.graph.nodes.size != wantOps then
        throw s!"{lbl}/{tgt.name}: expected {wantOps} ANE op(s), got {vc.prog.graph.nodes.size}"
    let topActs ← checkNeConvNodes "prog" vc.prog.graph.nodes
    if topActs.length != exp.expectedNeConvOps then
      throw s!"{lbl}/{tgt.name}: expected {exp.expectedNeConvOps} neConv op(s) in prog, got {topActs.length}"
    if let some wantActs := exp.expectedConvActs? then
      if topActs != wantActs then
        throw s!"{lbl}/{tgt.name}: conv activation fusion flags mismatch: expected {wantActs}, got {topActs}"
    if exp.expectStandaloneNeAct then
      let hasNeAct := vc.prog.graph.nodes.any fun nd =>
        match nd.op with | .neAct .. => true | _ => false
      if !hasNeAct then
        throw s!"{lbl}/{tgt.name}: expected standalone AneOp.neAct node, found none"
    let mut stageNeConvCount : Nat := 0
    for st in vc.part.stages do
      let stActs ← checkNeConvNodes s!"stage[{st.stageIdx}]" st.aneProgram.graph.nodes
      stageNeConvCount := stageNeConvCount + stActs.length
    if stageNeConvCount < exp.minHwxNeConvTasks then
      throw s!"{lbl}/{tgt.name}: expected >= {exp.minHwxNeConvTasks} post-split quantized neConv op(s), got {stageNeConvCount}"
    let hwxNeConvTasks := chain.stageHwx.foldl (fun acc vh => acc + vh.summary.neConv) 0
    if hwxNeConvTasks < exp.minHwxNeConvTasks then
      throw s!"{lbl}/{tgt.name}: expected >= {exp.minHwxNeConvTasks} HWX neConv task(s), got {hwxNeConvTasks}"
    if exp.expectStandaloneNeAct then
      let hwxNeActTasks := chain.stageHwx.foldl (fun acc vh => acc + vh.summary.neAct) 0
      if hwxNeActTasks == 0 then
        throw s!"{lbl}/{tgt.name}: expected >= 1 HWX neAct task for standalone LUT, got 0"

/-- Small quantized Conv/Gemm builder: `DequantizeLinear(w_q, w_scale[, w_zp]) → w_deq → Conv(x, w_deq[, b])`. -/
private def mkQuantConvModel (opset : Int) (name : String)
    (xDims yDims : Array Int)
    (inits : Array ProtoBuilder)
    (deqIns : Array String) (deqAttrs : Array ProtoBuilder)
    (convIns : Array String) (convAttrs : Array ProtoBuilder)
    (postNodes : Array ProtoBuilder := #[])
    (outName : String := "y") : ByteArray :=
  let deqNd := pbNode "DequantizeLinear" s!"{name}_deq" deqIns #["w_deq"] deqAttrs
  let convNd := pbNode "Conv" s!"{name}_conv" convIns #[if postNodes.isEmpty then outName else "conv_out"] convAttrs
  let nodes := #[deqNd, convNd] ++ postNodes
  let g := pbGraph name #[pbVITyped "x" xDims] #[pbVITyped outName yDims] inits nodes
  pbWrapModel opset g

-- ============================================================================
-- 1. All 4 Quantized Formats on 1×1 Conv (INT8, UINT8, INT4, UINT4)
-- ============================================================================

private def testQuant1x1Formats (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 16
  let h : Nat := 2
  let w : Nat := 4
  let xSh : List Nat := [1, cin, h, w]
  let ySh : List Nat := [1, cout, h, w]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "q1x1" xSh
  let xSurf := mkSurfacePattern dX 1 smallFp16Vals

  -- 1a. INT8 per-tensor symmetric (no ZP, opset 19)
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 1)
  let sPt := pbTensorFp16Raw "w_s" #[] #[0x2800] -- 0.03125
  let raw1a := mkQuantConvModel 19 "q1x1_i8_sym" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q1x1_i8_sym" raw1a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_i8_sym" { format := .int8, hasZeroPoint := false })

  -- 1b. INT8 per-tensor symmetric with explicit all-zero scalar ZP (opset 19)
  let zpI8Zero := pbQuantRawTensor "w_zp" onnxInt8 #[] (ByteArray.mk #[0])
  let raw1b := mkQuantConvModel 19 "q1x1_i8_zero_zp" xDims yDims #[wI8, sPt, zpI8Zero]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q1x1_i8_zero_zp" raw1b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_i8_zero_zp" { format := .int8, hasZeroPoint := false })

  -- 1c. INT8 per-channel (axis=0, opset 19) with non-zero per-channel ZP + FP16 bias
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 2 quantScaleFp16Vals)
  let zpI8Pc := pbQuantRawTensor "w_zp" onnxInt8 cDims (mkDetInt8Bytes cout 3)
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 4 quantBiasFp16Vals)
  let raw1c := mkQuantConvModel 19 "q1x1_i8_pc_zp_bias" xDims yDims #[wI8, sPc, zpI8Pc, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[]
  checkOnnxConcurrent0Ulp "q1x1_i8_pc_zp_bias" raw1c #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_i8_pc_zp_bias" { format := .int8, hasZeroPoint := true })

  -- 1d. UINT8 per-tensor asymmetric (int32_data encoding, scalar ZP [1], opset 19)
  let wU8Bytes := mkDetUint8Bytes nW 5
  let wU8I32 := pbQuantInt32Tensor "w_q" onnxUint8 wDims (byteArrayToUint8Ints wU8Bytes)
  let zpU8Sc := pbQuantInt32Tensor "w_zp" onnxUint8 #[1] #[128]
  let sPt1 := pbTensorFp16Raw "w_s" #[1] #[0x2400] -- 0.015625
  let raw1d := mkQuantConvModel 19 "q1x1_u8_pt_i32" xDims yDims #[wU8I32, sPt1, zpU8Sc]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q1x1_u8_pt_i32" raw1d #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_u8_pt_i32" { format := .uint8, hasZeroPoint := true })

  -- 1e. UINT8 per-channel (axis=-4, raw_data, per-channel ZP + bias, opset 19)
  let wU8Raw := pbQuantRawTensor "w_q" onnxUint8 wDims wU8Bytes
  let zpU8Pc := pbQuantRawTensor "w_zp" onnxUint8 cDims (mkDetUint8Bytes cout 6)
  let raw1e := mkQuantConvModel 19 "q1x1_u8_pc_neg_ax" xDims yDims #[wU8Raw, sPc, zpU8Pc, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" (-4)] #["x", "w_deq", "b"] #[]
  checkOnnxConcurrent0Ulp "q1x1_u8_pc_neg_ax" raw1e #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_u8_pc_neg_ax" { format := .uint8, hasZeroPoint := true })

  -- 1f. INT4 raw_data per-channel (axis=0, opset 21) with negative INT4 ZPs (-8, -3, 0, +5) + bias
  let wI4Packed := pack4BitNibbles (mkDet4BitNibbles nW 7)
  let wI4Raw := pbQuantRawTensor "w_q" onnxInt4 wDims wI4Packed
  let i4ZpVals : Array Int := #[-8, -3, 0, 5, -1, 7, -4, 2, -6, 3, -2, 1, -7, 4, -5, 6]
  let zpI4Pc := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (i4ZpVals.map signed4Nibble))
  let raw1f := mkQuantConvModel 21 "q1x1_i4_raw_pc_negzp" xDims yDims #[wI4Raw, sPc, zpI4Pc, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[]
  checkOnnxConcurrent0Ulp "q1x1_i4_raw_pc_negzp" raw1f #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_i4_raw_pc_negzp" { format := .int4, hasZeroPoint := true })

  -- 1g. INT4 packed int32_data per-tensor asymmetric (negative ZP = -3, block_size=0, opset 21)
  let wI4I32 := pbQuantInt32Tensor "w_q" onnxInt4 wDims (byteArrayToUint8Ints wI4Packed)
  let zpI4Sc := pbQuantInt32Tensor "w_zp" onnxInt4 #[1] #[Int.ofNat (signed4Nibble (-3)).toNat]
  let raw1g := mkQuantConvModel 21 "q1x1_i4_i32_pt_negzp" xDims yDims #[wI4I32, sPt, zpI4Sc]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "block_size" 0] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q1x1_i4_i32_pt_negzp" raw1g #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_i4_i32_pt_negzp" { format := .int4, hasZeroPoint := true })

  -- 1h. UINT4 raw_data per-tensor asymmetric (zp = 7, bias, opset 21)
  let wU4Packed := pack4BitNibbles (mkDet4BitNibbles nW 8)
  let wU4Raw := pbQuantRawTensor "w_q" onnxUint4 wDims wU4Packed
  let zpU4Sc := pbQuantRawTensor "w_zp" onnxUint4 #[] (pack4BitNibbles #[7])
  let raw1h := mkQuantConvModel 21 "q1x1_u4_raw_pt_bias" xDims yDims #[wU4Raw, sPt, zpU4Sc, bFp16]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq", "b"] #[]
  checkOnnxConcurrent0Ulp "q1x1_u4_raw_pt_bias" raw1h #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_u4_raw_pt_bias" { format := .uint4, hasZeroPoint := true })

  -- 1i. UINT4 packed int32_data per-channel (axis=-4, per-channel ZP 0..15, opset 21)
  let wU4I32 := pbQuantInt32Tensor "w_q" onnxUint4 wDims (byteArrayToUint8Ints wU4Packed)
  let zpU4PcPacked := pack4BitNibbles (Array.ofFn (n := cout) fun i => (i.val % 16).toUInt8)
  let zpU4PcI32 := pbQuantInt32Tensor "w_zp" onnxUint4 cDims (byteArrayToUint8Ints zpU4PcPacked)
  let raw1i := mkQuantConvModel 21 "q1x1_u4_i32_pc" xDims yDims #[wU4I32, sPc, zpU4PcI32]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" (-4)] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q1x1_u4_i32_pc" raw1i #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q1x1_u4_i32_pc" { format := .uint4, hasZeroPoint := true })

-- ============================================================================
-- 2. Subnormal FP16 Scales (`scalePexp > 0`)
-- ============================================================================

private def testSubnormalScales (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 1, 4]
  let ySh : List Nat := [1, cout, 1, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let dX ← dimsOfShape! "qsub" xSh
  let xSurf := mkSurfacePattern dX 9 neNormFp16Vals

  -- 2a. Per-tensor subnormal FP16 scale 0x0040 (= 2^-18, scalePexp = 4) on INT8 1×1 Conv + tiny bias
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes (cout * cin) 10)
  let sSub := pbTensorFp16Raw "w_s" #[] #[0x0040]
  let bTiny := pbTensorFp16Raw "b" cDims (Array.replicate cout 0x1000) -- 2^-11
  let raw2a := mkQuantConvModel 19 "q_subnormal_pt_i8" xDims yDims #[wI8, sSub, bTiny]
    #["w_q", "w_s"] #[] #["x", "w_deq", "b"] #[]
  checkOnnxConcurrent0Ulp "q_subnormal_pt_i8" raw2a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_subnormal_pt_i8"
      { format := .int8, scalePexp := 4, hasZeroPoint := false })

  -- 2b. Per-channel mixed subnormal (0x0020 = 2^-19 -> pexp=5, 0x0040 = 2^-18) + small normal (0x0400 = 2^-14) on INT4
  let subScales := Array.ofFn (n := cout) fun i =>
    match i.val % 3 with
    | 0 => (0x0020 : UInt16)
    | 1 => (0x0040 : UInt16)
    | _ => (0x0400 : UInt16)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles (cout * cin) 11))
  let sMix := pbTensorFp16Raw "w_s" cDims subScales
  let zpI4 := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (Array.replicate cout (signed4Nibble (-2))))
  let raw2b := mkQuantConvModel 21 "q_subnormal_pc_i4" xDims yDims #[wI4, sMix, zpI4]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q_subnormal_pc_i4" raw2b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_subnormal_pc_i4"
      { format := .int4, scalePexp := 5, hasZeroPoint := true })

-- ============================================================================
-- 3. Quantized 3×3 Conv (SAME_UPPER & NOTSET pads)
-- ============================================================================

private def testQuant3x3Conv (_ : Unit) : Except String Unit := do
  let cin : Nat := 8
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 4, 4]
  let ySh4 : List Nat := [1, cout, 4, 4]
  let ySh2 : List Nat := [1, cout, 2, 2]
  let xDims := toIntDims xSh
  let wDims := toIntDims [cout, cin, 3, 3]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin * 9
  let dX ← dimsOfShape! "q3x3" xSh
  let xSurf := mkSurfacePattern dX 12 smallFp16Vals
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 13 quantScaleFp16Vals)
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 14 quantBiasFp16Vals)

  -- 3a. INT8 3×3 Conv with auto_pad="SAME_UPPER" + per-channel scale + bias
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 15)
  let raw3a := mkQuantConvModel 19 "q3x3_i8_same_upper" xDims (toIntDims ySh4)
    #[wI8, sPc, bFp16]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0]
    #["x", "w_deq", "b"] #[pbAttrString "auto_pad" "SAME_UPPER"]
  checkOnnxConcurrent0Ulp "q3x3_i8_same_upper" raw3a #[xSh] #[xSurf] ySh4
    (checkChain := expectQuantChain "q3x3_i8_same_upper" { format := .int8, hasZeroPoint := false })

  -- 3b. INT4 3×3 Conv with NOTSET pads=[1,1,1,1] + asymmetric ZP + bias
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 16))
  let zpI4 := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (Array.ofFn (n := cout) fun i => signed4Nibble (Int.ofNat (i.val % 7) - 3)))
  let raw3b := mkQuantConvModel 21 "q3x3_i4_notset_pad1" xDims (toIntDims ySh4)
    #[wI4, sPc, zpI4, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0]
    #["x", "w_deq", "b"] #[pbAttrInts "pads" #[1, 1, 1, 1]]
  checkOnnxConcurrent0Ulp "q3x3_i4_notset_pad1" raw3b #[xSh] #[xSurf] ySh4
    (checkChain := expectQuantChain "q3x3_i4_notset_pad1" { format := .int4, hasZeroPoint := true })

  -- 3c. UINT8 3×3 Conv with NOTSET pads=[0,0,0,0] (4×4 → 2×2)
  let wU8 := pbQuantRawTensor "w_q" onnxUint8 wDims (mkDetUint8Bytes nW 17)
  let sPt := pbTensorFp16Raw "w_s" #[1] #[0x2400]
  let zpU8 := pbQuantRawTensor "w_zp" onnxUint8 #[1] (ByteArray.mk #[120])
  let raw3c := mkQuantConvModel 19 "q3x3_u8_valid" xDims (toIntDims ySh2)
    #[wU8, sPt, zpU8]
    #["w_q", "w_s", "w_zp"] #[]
    #["x", "w_deq"] #[pbAttrInts "pads" #[0, 0, 0, 0]]
  checkOnnxConcurrent0Ulp "q3x3_u8_valid" raw3c #[xSh] #[xSurf] ySh2
    (checkChain := expectQuantChain "q3x3_u8_valid" { format := .uint8, hasZeroPoint := true })

-- ============================================================================
-- 4. Static Quantized Gemm (`transB = 1`, `[1, Cin] → [1, Cout]`)
-- ============================================================================

private def testQuantGemm (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 24
  let xSh : List Nat := [1, cin]
  let ySh : List Nat := [1, cout]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "qgemm" xSh
  let xSurf := mkSurfacePattern dX 18 smallFp16Vals
  let gemmAttrs := #[pbAttrInt "transB" 1, pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0]
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 19 quantScaleFp16Vals)
  let bC := pbTensorFp16Raw "c" cDims (mkDetFp16Words cout 20 quantBiasFp16Vals)

  let mkGemm (opset : Int) (lbl : String) (inits : Array ProtoBuilder)
      (deqIns : Array String) (deqAttrs : Array ProtoBuilder) (gemmIns : Array String) : ByteArray :=
    let deqNd := pbNode "DequantizeLinear" s!"{lbl}_deq" deqIns #["w_deq"] deqAttrs
    let gemmNd := pbNode "Gemm" s!"{lbl}_gemm" gemmIns #["y"] gemmAttrs
    let g := pbGraph lbl #[pbVITyped "x" xDims] #[pbVITyped "y" yDims] inits #[deqNd, gemmNd]
    pbWrapModel opset g

  -- 4a. INT8 static Gemm, per-channel axis=0, no bias
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 21)
  let raw4a := mkGemm 19 "qgemm_i8_pc" #[wI8, sPc] #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq"]
  checkOnnxConcurrent0Ulp "qgemm_i8_pc" raw4a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_i8_pc" { format := .int8, hasZeroPoint := false })

  -- 4b. UINT8 static Gemm, per-channel axis=-2, non-zero ZP + bias
  let wU8 := pbQuantRawTensor "w_q" onnxUint8 wDims (mkDetUint8Bytes nW 22)
  let zpU8 := pbQuantRawTensor "w_zp" onnxUint8 cDims (mkDetUint8Bytes cout 23)
  let raw4b := mkGemm 19 "qgemm_u8_pc_zp_bias" #[wU8, sPc, zpU8, bC]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" (-2)] #["x", "w_deq", "c"]
  checkOnnxConcurrent0Ulp "qgemm_u8_pc_zp_bias" raw4b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_u8_pc_zp_bias" { format := .uint8, hasZeroPoint := true })

  -- 4c. INT4 raw_data static Gemm, negative per-channel ZP (-8..-1) + bias (opset 21)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 24))
  let zpI4 := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (Array.ofFn (n := cout) fun i => signed4Nibble (-(Int.ofNat (i.val % 8 + 1)))))
  let raw4c := mkGemm 21 "qgemm_i4_raw_negzp_bias" #[wI4, sPc, zpI4, bC]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "c"]
  checkOnnxConcurrent0Ulp "qgemm_i4_raw_negzp_bias" raw4c #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_i4_raw_negzp_bias" { format := .int4, hasZeroPoint := true })

  -- 4d. UINT4 packed int32_data static Gemm, per-tensor subnormal scale 0x0040 + ZP (opset 21)
  let wU4Packed := pack4BitNibbles (mkDet4BitNibbles nW 25)
  let wU4I32 := pbQuantInt32Tensor "w_q" onnxUint4 wDims (byteArrayToUint8Ints wU4Packed)
  let sSub := pbTensorFp16Raw "w_s" #[] #[0x0040]
  let zpU4 := pbQuantInt32Tensor "w_zp" onnxUint4 #[1] #[5]
  let raw4d := mkGemm 21 "qgemm_u4_i32_subnormal" #[wU4I32, sSub, zpU4]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq"]
  checkOnnxConcurrent0Ulp "qgemm_u4_i32_subnormal" raw4d #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_u4_i32_subnormal"
      { format := .uint4, scalePexp := 4, hasZeroPoint := true })

-- ============================================================================
-- 5. Fused Quantized Conv + Activation & Non-Fused HardSigmoid LUT Path
-- ============================================================================

private def testQuantConvActFusion (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 2, 4]
  let ySh : List Nat := [1, cout, 2, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "qact" xSh
  let xSurf := mkSurfacePattern dX 26 smallFp16Vals
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 27 quantScaleFp16Vals)
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 28 quantBiasFp16Vals)
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 29)
  let wU8 := pbQuantRawTensor "w_q" onnxUint8 wDims (mkDetUint8Bytes nW 30)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 31))
  let zpI4 := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (Array.ofFn (n := cout) fun i => signed4Nibble (Int.ofNat (i.val % 5) - 2)))
  let zpU8 := pbQuantRawTensor "w_zp" onnxUint8 cDims (mkDetUint8Bytes cout 32)

  -- 5a. INT8 Conv + Relu (fused into single quantized ANE Conv op)
  let reluNd := pbNode "Relu" "act_relu" #["conv_out"] #["y"] #[]
  let raw5a := mkQuantConvModel 19 "q_conv_relu" xDims yDims #[wI8, sPc, bFp16]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[reluNd]
  checkOnnxConcurrent0Ulp "q_conv_relu" raw5a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_relu"
      { format := .int8, hasZeroPoint := false, expectedAneOps? := some 1,
        expectedConvActs? := some [true] })

  -- 5b. INT4 Conv + Clip(0, 6) (ReLU6)
  let clipMin := pbTensorFp16Raw "c_min" #[] #[0x0000] -- 0.0
  let clipMax := pbTensorFp16Raw "c_max" #[] #[0x4600] -- 6.0
  let clipNd := pbNode "Clip" "act_clip" #["conv_out", "c_min", "c_max"] #["y"] #[]
  let raw5b := mkQuantConvModel 21 "q_conv_relu6" xDims yDims #[wI4, sPc, zpI4, bFp16, clipMin, clipMax]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[clipNd]
  checkOnnxConcurrent0Ulp "q_conv_relu6" raw5b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_relu6"
      { format := .int4, hasZeroPoint := true, expectedAneOps? := some 1,
        expectedConvActs? := some [true] })

  -- 5c. UINT8 Conv + Sigmoid
  let sigNd := pbNode "Sigmoid" "act_sig" #["conv_out"] #["y"] #[]
  let raw5c := mkQuantConvModel 19 "q_conv_sigmoid" xDims yDims #[wU8, sPc, zpU8, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[sigNd]
  checkOnnxConcurrent0Ulp "q_conv_sigmoid" raw5c #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_sigmoid"
      { format := .uint8, hasZeroPoint := true, expectedAneOps? := some 1,
        expectedConvActs? := some [true] })

  -- 5d. INT4 Conv + Gelu (opset 21)
  let geluNd := pbNode "Gelu" "act_gelu" #["conv_out"] #["y"] #[]
  let raw5d := mkQuantConvModel 21 "q_conv_gelu" xDims yDims #[wI4, sPc, zpI4, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[geluNd]
  checkOnnxConcurrent0Ulp "q_conv_gelu" raw5d #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_gelu"
      { format := .int4, hasZeroPoint := true, expectedAneOps? := some 1,
        expectedConvActs? := some [true] })

  -- 5e. INT8 Conv + HardSigmoid(alpha=1/6, beta=0.5):
  --     non-fused standalone 2-op LUT path (`preScale = 5/6 < 1.0`, `isBitExactConvAct = false`)
  let hsigNd := pbNode "HardSigmoid" "act_hsig" #["conv_out"] #["y"]
    #[pbAttrFloat "alpha" (1.0 / 6.0), pbAttrFloat "beta" 0.5]
  let raw5e := mkQuantConvModel 19 "q_conv_hardsigmoid_1_6" xDims yDims #[wI8, sPc, bFp16]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[hsigNd]
  checkOnnxConcurrent0Ulp "q_conv_hardsigmoid_1_6" raw5e #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_hardsigmoid_1_6"
      { format := .int8, hasZeroPoint := false, expectedAneOps? := some 2,
        expectedConvActs? := some [false], expectStandaloneNeAct := true })

  -- 5f. INT8 Conv + HardSigmoid(alpha=0.25, beta=0.5):
  --     `preScale = 1.25 = 0x3d00 >= 1.0` so `isBitExactConvAct = true` for FP16, isolating
  --     `isConvActQuantLegalCore` (`quantFormatSupportsLut .int8 = false`) -> 2 ops (neConv .none + neAct)!
  let hsig25Nd := pbNode "HardSigmoid" "act_hsig_025" #["conv_out"] #["y"]
    #[pbAttrFloat "alpha" 0.25, pbAttrFloat "beta" 0.5]
  let raw5f := mkQuantConvModel 19 "q_conv_hardsigmoid_025_guard" xDims yDims #[wI8, sPc, bFp16]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[hsig25Nd]
  checkOnnxConcurrent0Ulp "q_conv_hardsigmoid_025_guard" raw5f #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_conv_hardsigmoid_025_guard"
      { format := .int8, hasZeroPoint := false, expectedAneOps? := some 2,
        expectedConvActs? := some [false], expectStandaloneNeAct := true })

-- ============================================================================
-- 6. SOK Output-Channel Split (`Cout = 768 > 512`, DeiT-Tiny `mlp.fc1` shape)
-- ============================================================================

private def testQuantSokSplit (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 768
  let xSh : List Nat := [1, cin, 1, 4]
  let ySh : List Nat := [1, cout, 1, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "qsok" xSh
  let xSurf := mkSurfacePattern dX 32 smallFp16Vals
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 33 quantScaleFp16Vals)
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 34 quantBiasFp16Vals)

  -- 6a. INT4 1×1 Conv (Cout=768 > 512) + FP16 bias + Gelu (DeiT-Tiny mlp.fc1 pattern)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 35))
  let geluNd := pbNode "Gelu" "fc1_gelu" #["conv_out"] #["y"] #[]
  let raw6a := mkQuantConvModel 21 "qsok_i4_768_gelu" xDims yDims #[wI4, sPc, bFp16]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[geluNd]
  checkOnnxConcurrent0Ulp "qsok_i4_768_gelu" raw6a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qsok_i4_768_gelu"
      { format := .int4, hasZeroPoint := false, expectedConvActs? := some [true],
        minHwxNeConvTasks := 2 })

  -- 6b. INT8 1×1 Conv (Cout=768 > 512) + per-channel ZP + FP16 bias + Relu
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 36)
  let zpI8 := pbQuantRawTensor "w_zp" onnxInt8 cDims (mkDetInt8Bytes cout 37)
  let reluNd := pbNode "Relu" "fc1_relu" #["conv_out"] #["y"] #[]
  let raw6b := mkQuantConvModel 19 "qsok_i8_768_relu" xDims yDims #[wI8, sPc, zpI8, bFp16]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "b"] #[] #[reluNd]
  checkOnnxConcurrent0Ulp "qsok_i8_768_relu" raw6b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qsok_i8_768_relu"
      { format := .int8, hasZeroPoint := true, expectedConvActs? := some [true],
        minHwxNeConvTasks := 2 })

-- ============================================================================
-- 7. Quantized Edge Cases (Weight Sharing, Empty ZP, Cout=1, Default Gemm Attrs)
-- ============================================================================

private def testQuantEdgeCases (_ : Unit) : Except String Unit := do
  -- 7a. Weight sharing: one DequantizeLinear output consumed by two Conv nodes
  --     (one fused with Relu, one standalone, merged via Add)
  let cin : Nat := 16
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 2, 4]
  let ySh : List Nat := [1, cout, 2, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let dX ← dimsOfShape! "qedge_share" xSh
  let xSurf := mkSurfacePattern dX 50 smallFp16Vals
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes (cout * cin) 51)
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 52 quantScaleFp16Vals)
  let zpI8 := pbQuantRawTensor "w_zp" onnxInt8 cDims (mkDetInt8Bytes cout 53)
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 54 quantBiasFp16Vals)
  let deqNd := pbNode "DequantizeLinear" "share_deq" #["w_q", "w_s", "w_zp"] #["w_deq"] #[pbAttrInt "axis" 0]
  let conv1Nd := pbNode "Conv" "share_conv1" #["x", "w_deq", "b"] #["c1"] #[]
  let relu1Nd := pbNode "Relu" "share_relu1" #["c1"] #["r1"] #[]
  let conv2Nd := pbNode "Conv" "share_conv2" #["x", "w_deq"] #["c2"] #[]
  let addNd := pbNode "Add" "share_add" #["r1", "c2"] #["y"] #[]
  let gShare := pbGraph "q_weight_share" #[pbVITyped "x" xDims] #[pbVITyped "y" yDims]
    #[wI8, sPc, zpI8, bFp16] #[deqNd, conv1Nd, relu1Nd, conv2Nd, addNd]
  checkOnnxConcurrent0Ulp "q_weight_share" (pbWrapModel 19 gShare) #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_weight_share"
      { format := .int8, hasZeroPoint := true, expectedNeConvOps := 2,
        minHwxNeConvTasks := 2, expectedConvActs? := some [true, false] })

  -- 7b. Empty-string "" optional x_zero_point (3-input DequantizeLinear)
  let sPt := pbTensorFp16Raw "w_s" #[] #[0x2800]
  let rawEmptyZp := mkQuantConvModel 19 "q_empty_zp_input" xDims yDims #[wI8, sPt]
    #["w_q", "w_s", ""] #[] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q_empty_zp_input" rawEmptyZp #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "q_empty_zp_input"
      { format := .int8, hasZeroPoint := false })

  -- 7c. Cout = 1 boundary: [1, Cin, 1, 1] weight with scaleShape = [1] and omitted default axis=1
  let ySh1 : List Nat := [1, 1, 2, 4]
  let wI8C1 := pbQuantRawTensor "w_q" onnxInt8 (toIntDims [1, cin, 1, 1]) (mkDetInt8Bytes cin 55)
  let sC1 := pbTensorFp16Raw "w_s" #[1] #[0x2c00] -- 0.0625
  let rawCout1 := mkQuantConvModel 19 "q_cout1_default_axis" xDims (toIntDims ySh1) #[wI8C1, sC1]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  checkOnnxConcurrent0Ulp "q_cout1_default_axis" rawCout1 #[xSh] #[xSurf] ySh1
    (checkChain := expectQuantChain "q_cout1_default_axis"
      { format := .int8, hasZeroPoint := false })

  -- 7d. Default Gemm attributes: only transB=1 specified (omitting alpha and beta)
  let gCin : Nat := 16
  let gCout : Nat := 16
  let gxSh : List Nat := [1, gCin]
  let gySh : List Nat := [1, gCout]
  let dGX ← dimsOfShape! "qedge_gemm" gxSh
  let gxSurf := mkSurfacePattern dGX 56 smallFp16Vals
  let wI4G := pbQuantRawTensor "w_q" onnxInt4 (toIntDims [gCout, gCin])
    (pack4BitNibbles (mkDet4BitNibbles (gCout * gCin) 57))
  let sG := pbTensorFp16Raw "w_s" (toIntDims [gCout]) (mkDetFp16Words gCout 58 quantScaleFp16Vals)
  let zpG := pbQuantRawTensor "w_zp" onnxInt4 (toIntDims [gCout])
    (pack4BitNibbles (Array.ofFn (n := gCout) fun i => signed4Nibble (Int.ofNat (i.val % 5) - 2)))
  let bG := pbTensorFp16Raw "c" (toIntDims [gCout]) (mkDetFp16Words gCout 59 quantBiasFp16Vals)
  let deqG := pbNode "DequantizeLinear" "qgemm_def_deq" #["w_q", "w_s", "w_zp"] #["w_deq"] #[pbAttrInt "axis" 0]
  let gemmG := pbNode "Gemm" "qgemm_def_gemm" #["x", "w_deq", "c"] #["y"] #[pbAttrInt "transB" 1]
  let gGemmDef := pbGraph "qgemm_default_attrs"
    #[pbVITyped "x" (toIntDims gxSh)] #[pbVITyped "y" (toIntDims gySh)]
    #[wI4G, sG, zpG, bG] #[deqG, gemmG]
  checkOnnxConcurrent0Ulp "qgemm_default_attrs" (pbWrapModel 21 gGemmDef) #[gxSh] #[gxSurf] gySh
    (checkChain := expectQuantChain "qgemm_default_attrs"
      { format := .int4, hasZeroPoint := true })

-- ============================================================================
-- 8. Negative Rejection Tests
-- ============================================================================

private def testQuantNegative (_ : Unit) : Except String Unit := do
  let cin : Nat := 8
  let cout : Nat := 8
  let xSh : List Nat := [1, cin, 2, 2]
  let xDims := toIntDims xSh
  let yDims := toIntDims [1, cout, 2, 2]
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "qneg" xSh
  let xSurf := mkSurfacePattern dX 40 smallFp16Vals

  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 41)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 42))
  let wU4 := pbQuantRawTensor "w_q" onnxUint4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 43))
  let sPt := pbTensorFp16Raw "w_s" #[] #[0x2800]
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 44 quantScaleFp16Vals)

  -- 7a. opset 18 rejected for FP16 DequantizeLinear (INT8)
  let rawOp18 := mkQuantConvModel 18 "neg_op18" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_op18" rawOp18 #[xSurf] "opset 18 DequantizeLinear"

  -- 7b. opset 20 rejected for INT4 DequantizeLinear
  let rawI4Op20 := mkQuantConvModel 20 "neg_i4_op20" xDims yDims #[wI4, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_i4_op20" rawI4Op20 #[xSurf] "opset 20 INT4 DequantizeLinear"

  -- 7c. opset 20 rejected for UINT4 DequantizeLinear
  let rawU4Op20 := mkQuantConvModel 20 "neg_u4_op20" xDims yDims #[wU4, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_u4_op20" rawU4Op20 #[xSurf] "opset 20 UINT4 DequantizeLinear"

  -- 7d. opset 20 rejected when block_size attribute is present
  let rawBsOp20 := mkQuantConvModel 20 "neg_bs_op20" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[pbAttrInt "block_size" 0] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bs_op20" rawBsOp20 #[xSurf] "opset 20 block_size attribute"

  -- 7e. block_size != 0 rejected at opset 21
  let rawBs32 := mkQuantConvModel 21 "neg_bs32" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[pbAttrInt "block_size" 32] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bs32" rawBs32 #[xSurf] "block_size=32"

  -- 7f. per-channel axis != 0 rejected
  let rawAx1 := mkQuantConvModel 19 "neg_axis1" xDims yDims #[wI8, sPc]
    #["w_q", "w_s"] #[pbAttrInt "axis" 1] #["x", "w_deq"] #[]
  expectOnnxReject "neg_axis1" rawAx1 #[xSurf] "per-channel axis=1"

  -- 7g. mismatched zp.format != x.format (INT8 x with UINT8 zero_point)
  let zpU8Bad := pbQuantRawTensor "w_zp" onnxUint8 #[] (ByteArray.mk #[0])
  let rawZpFmt := mkQuantConvModel 19 "neg_zp_fmt" xDims yDims #[wI8, sPt, zpU8Bad]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_zp_fmt" rawZpFmt #[xSurf] "mismatched zp format"

  -- 7h. non-positive (0.0, -1.0), NaN, and +Inf scales rejected
  for (tag, badWord) in #[("zero", (0x0000 : UInt16)), ("neg", 0xbc00), ("nan", 0x7e00), ("inf", 0x7c00)] do
    let sBad := pbTensorFp16Raw "w_s" #[] #[badWord]
    let rawBadS := mkQuantConvModel 19 s!"neg_scale_{tag}" xDims yDims #[wI8, sBad]
      #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
    expectOnnxReject s!"neg_scale_{tag}" rawBadS #[xSurf] s!"bad scale {tag}"

  -- 7i. wrong raw_data / int32_data payload lengths rejected
  let wI8BadRaw := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes (nW - 1) 45)
  let rawBadI8 := mkQuantConvModel 19 "neg_bad_i8_raw" xDims yDims #[wI8BadRaw, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bad_i8_raw" rawBadI8 #[xSurf] "wrong INT8 raw_data size"

  let wI4BadRaw := pbQuantRawTensor "w_q" onnxInt4 wDims (ByteArray.mk (Array.replicate (nW / 2 - 1) 0))
  let rawBadI4 := mkQuantConvModel 21 "neg_bad_i4_raw" xDims yDims #[wI4BadRaw, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bad_i4_raw" rawBadI4 #[xSurf] "wrong INT4 raw_data size"

  let wU4BadI32 := pbQuantInt32Tensor "w_q" onnxUint4 wDims (Array.replicate (nW / 2 + 1) 0)
  let rawBadU4I32 := mkQuantConvModel 21 "neg_bad_u4_i32" xDims yDims #[wU4BadI32, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bad_u4_i32" rawBadU4I32 #[xSurf] "wrong UINT4 int32_data length"

  -- 7j. stride-2 quantized Conv rejected
  let w3x3 := pbQuantRawTensor "w_q" onnxInt8 (toIntDims [cout, cin, 3, 3])
    (mkDetInt8Bytes (cout * cin * 9) 46)
  let rawStr2 := mkQuantConvModel 19 "neg_stride2" xDims (toIntDims [1, cout, 1, 1]) #[w3x3, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]]
  expectOnnxReject "neg_stride2" rawStr2 #[xSurf] "stride-2 quantized Conv"

  -- 7k. depthwise (group = cin) quantized Conv rejected
  let wDw := pbQuantRawTensor "w_q" onnxInt8 (toIntDims [cout, 1, 3, 3])
    (mkDetInt8Bytes (cout * 9) 47)
  let rawDw := mkQuantConvModel 19 "neg_depthwise" xDims yDims #[wDw, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[pbAttrInt "group" (Int.ofNat cin), pbAttrInts "pads" #[1, 1, 1, 1]]
  expectOnnxReject "neg_depthwise" rawDw #[xSurf] "depthwise quantized Conv"

  -- 7l. quantized weight (both dequantized output and raw quant initializer) as graph output rejected
  let deqNd := pbNode "DequantizeLinear" "deq_out" #["w_q", "w_s"] #["w_deq"] #[]
  let gDeqOut := pbGraph "neg_deq_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "w_deq" wDims]
    #[wI8, sPt] #[deqNd]
  expectOnnxReject "neg_deq_graph_out" (pbWrapModel 19 gDeqOut) #[xSurf] "dequantized weight as graph output"

  let reluNd := pbNode "Relu" "r" #["x"] #["y"] #[]
  let gRawQOut := pbGraph "neg_rawq_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "w_q" wDims]
    #[wI8] #[reluNd]
  expectOnnxReject "neg_rawq_graph_out" (pbWrapModel 19 gRawQOut) #[xSurf] "quantized initializer as graph output"

-- ============================================================================
-- Suite Registration
-- ============================================================================

public def runOnnxQuantTests (parallel : Bool := true) : IO (Array TestResult) := do
  let tasks : Array (Unit → TestResult) := #[
    fun () => runCheck "onnx_quant_1x1_formats" testQuant1x1Formats,
    fun () => runCheck "onnx_quant_subnormal_scales" testSubnormalScales,
    fun () => runCheck "onnx_quant_3x3_conv" testQuant3x3Conv,
    fun () => runCheck "onnx_quant_gemm" testQuantGemm,
    fun () => runCheck "onnx_quant_conv_act_fusion" testQuantConvActFusion,
    fun () => runCheck "onnx_quant_sok_split_768" testQuantSokSplit,
    fun () => runCheck "onnx_quant_edge_cases" testQuantEdgeCases,
    fun () => runCheck "onnx_quant_negative_rejections" testQuantNegative
  ]
  if parallel then runTasksParallel tasks
  else pure (tasks.map fun f => f ())

end OnnxQuantTests
