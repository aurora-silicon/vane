module

public import Test.Harness
import Test.Onnx.Common
import Vane.Frontend.Lower
import Vane.Spec.FrozenUnifiedChain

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
# Verified ONNX Quantized & Palettized Weight E2E Tests (`Test.OnnxQuant`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes with:
- Integer `DequantizeLinear` (`UINT8`, `INT8`, `UINT4`, `INT4`), quantized `Conv` (`1×1` and
  `3×3`), static quantized `Gemm`, fused quantized `Conv + Act`, standalone non-fused LUT
  (`HardSigmoid`), and SOK output-channel splits (`Cout = 768 > 512`).
- Palettized `Gather` (`pal1`–`pal8`, direct `INT64` and `Cast(UINT8/UINT4 → INT64) → Gather`),
  palettized `1×1`/`3×3` `Conv`, static `Gemm`, fused palettized `Conv + Act` (including fused
  1-op `Conv + HardSigmoid(alpha=0.25, beta=0.5)`), SOK split (`Cout = 768 > 512`), weight
  sharing, and comprehensive negative rejection tests.

All positive tests verify `compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes` across both `h16` and `h17`, asserting native
`WeightData.quant` (never FP16 fallback).
-/

namespace OnnxQuantTests

-- ============================================================================
-- Quantized ONNX Protobuf Tensor Builders
-- ============================================================================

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

/-- Encode a signed 4-bit integer `v ∈ [-8, 7]` into its 4-bit two's-complement nibble (`0..15`). -/
private def signed4Nibble (v : Int) : UInt8 :=
  (if v < 0 then (v + 16).toNat else v.toNat).toUInt8

/-- Convert a `ByteArray` into an `Array Int` of unsigned byte values (`0..255`) for
    packed `int32_data` encoding. -/
private def byteArrayToUint8Ints (bs : ByteArray) : Array Int :=
  Array.ofFn (n := bs.size) fun i => Int.ofNat (bs.get! i.val).toNat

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
  minPostSplitNeConvOps : Nat := 1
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
    let minPostSplit := max exp.minPostSplitNeConvOps exp.minHwxNeConvTasks
    if stageNeConvCount < minPostSplit then
      throw s!"{lbl}/{tgt.name}: expected >= {minPostSplit} post-split quantized neConv op(s), got {stageNeConvCount}"
    let hwxNeConvTasks := chain.stageHwx.foldl (fun acc vh => acc + vh.summary.neConv) 0
    if hwxNeConvTasks < exp.minHwxNeConvTasks then
      throw s!"{lbl}/{tgt.name}: expected >= {exp.minHwxNeConvTasks} HWX neConv task(s), got {hwxNeConvTasks}"
    let hwxNeActTasks := chain.stageHwx.foldl (fun acc vh => acc + vh.summary.neAct) 0
    if exp.expectStandaloneNeAct then
      if hwxNeActTasks == 0 then
        throw s!"{lbl}/{tgt.name}: expected >= 1 HWX neAct task for standalone LUT, got 0"
    else if exp.expectedAneOps? == some 1 then
      if hwxNeActTasks != 0 then
        throw s!"{lbl}/{tgt.name}: expected 0 HWX neAct tasks for single fused op, got {hwxNeActTasks}"

/-- Small quantized Conv builder: `DequantizeLinear(w_q, w_scale[, w_zp]) → w_deq → Conv(x, w_deq[, b])`. -/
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

/-- Small quantized static `Gemm` builder: `DequantizeLinear(w_q, w_scale[, w_zp]) → w_deq → Gemm(x, w_deq[, c])`. -/
private def mkQuantGemmModel (opset : Int) (name : String)
    (xDims yDims : Array Int)
    (inits : Array ProtoBuilder)
    (deqIns : Array String) (deqAttrs : Array ProtoBuilder)
    (gemmIns : Array String)
    (gemmAttrs : Array ProtoBuilder := #[pbAttrInt "transB" 1, pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0]) :
    ByteArray :=
  let deqNd := pbNode "DequantizeLinear" s!"{name}_deq" deqIns #["w_deq"] deqAttrs
  let gemmNd := pbNode "Gemm" s!"{name}_gemm" gemmIns #["y"] gemmAttrs
  let g := pbGraph name #[pbVITyped "x" xDims] #[pbVITyped "y" yDims] inits #[deqNd, gemmNd]
  pbWrapModel opset g

/-- Exercise the public model entrypoint and explicitly check which examples
    hit the patcher. Comparing only the fallback result would miss a dead cache. -/
private def testModelHint (_ : Unit) : Except String Unit := do
  for target in #[Target.h16, Target.h17] do
    let opts : CompileOnnxOpts := { target }
    for (cin, cout, four) in #[(7, 11, true), (128, 640, false)] do
      let make := fun (id : Nat) (scale : UInt16) (scalar : Bool) =>
        let w := if four then pack4BitNibbles (mkDet4BitNibbles (cin * cout) id)
                 else mkDetInt8Bytes (cin * cout) id
        let codes := pbQuantRawTensor "w_q" (if four then onnxInt4 else onnxInt8)
          (toIntDims [cout, cin, 1, 1]) w
        let scales := if scalar then pbTensorFp16Raw "w_s" #[] #[scale] else
          pbTensorFp16Raw "w_s" (toIntDims [cout]) (Array.replicate cout scale)
        mkQuantConvModel 21 "hint" (toIntDims [1,cin,1,2]) (toIntDims [1,cout,1,2])
          #[codes, scales] #["w_q","w_s"] #[pbAttrInt "axis" 0] #["x","w_deq"] #[]
      let raw := make 1 0x2800 false
      let seed ← Vane.Frontend.Lower.compileOnnxBytes raw opts
      let some hint := Vane.WeightTemplate.prepare? seed | throw "missing template"
      let check := fun (bytes : ByteArray) (o : CompileOnnxOpts) (hit : Bool) => do
        let model ← parseOnnx bytes
        let fresh ← Vane.Frontend.Lower.compileOnnxBytes bytes o
        let prog := unifiedChainProg fresh
        if (hint.tryCompile prog).toOption.isSome != hit then throw "unexpected reuse decision"
        let actual ← Vane.Frontend.Lower.compileOnnxModel model o (some hint)
        if unifiedChainProg actual != prog || actual.stageHwx.map (·.hwx) != fresh.stageHwx.map (·.hwx) then
          throw "hint changed program or emitted bytes"
        if bytes != raw && actual.stageHwx.map (·.hwx) == seed.stageHwx.map (·.hwx) then
          throw "stale template payload"
      check (make 2 0x2400 false) opts true
      check (make 3 0x0040 false) opts false
      check raw { opts with target := if target == .h16 then .h17 else .h16 } false
      let scalar := make 4 0x2400 true
      check scalar opts false
      if (Vane.WeightTemplate.prepare? (← Vane.Frontend.Lower.compileOnnxBytes scalar opts)).isSome then
        throw "register scale should disable reuse"
      let invalid ← parseOnnx (make 5 0 false)
      if (Vane.Frontend.Lower.compileOnnxModel invalid opts (some hint)).toOption.isSome then
        throw "seed concealed invalid scale"
      check raw opts true

/-- Equal-shaped projections with different weights cannot be identified by
    shape or initializer order. The normal ONNX name resolution must win. -/
private def testNamedHint (_ : Unit) : Except String Unit := do
  let dims := #[1, 16, 1, 4]
  let weight := fun name id => pbQuantRawTensor name onnxInt8 #[16,16,1,1] (mkDetInt8Bytes 256 id)
  let scale := pbTensorFp16Raw "s" #[16] (Array.replicate 16 0x2800)
  let deq := fun name out => pbNode "DequantizeLinear" out #[name, "s"] #[out] #[pbAttrInt "axis" 0]
  let graph := fun a b => pbWrapModel 21 (pbGraph "pair" #[pbVITyped "x" dims] #[pbVITyped "y" dims]
    #[weight "a" a, scale, weight "b" b] #[deq "a" "wa", deq "b" "wb",
      pbNode "Conv" "first" #["x","wa"] #["mid"] #[], pbNode "Conv" "second" #["mid","wb"] #["y"] #[]])
  for target in #[Target.h16, Target.h17] do
    let opts : CompileOnnxOpts := { target }
    let seed ← Vane.Frontend.Lower.compileOnnxBytes (graph 1 2) opts
    let some hint := Vane.WeightTemplate.prepare? seed | throw "missing pair hint"
    let swapped ← parseOnnx (graph 2 1)
    let reordered := { swapped with graph := { swapped.graph with initializers := swapped.graph.initializers.reverse } }
    let fresh ← Vane.Frontend.Lower.compileOnnxBytes (graph 2 1) opts
    let reused ← Vane.Frontend.Lower.compileOnnxModel reordered opts (some hint)
    if reused.stageHwx.map (·.hwx) != fresh.stageHwx.map (·.hwx) ||
        reused.stageHwx.map (·.hwx) == seed.stageHwx.map (·.hwx) then throw "incorrect initializer mapping"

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
  let sPc := pbTensorFp16Raw "w_s" cDims (mkDetFp16Words cout 19 quantScaleFp16Vals)
  let bC := pbTensorFp16Raw "c" cDims (mkDetFp16Words cout 20 quantBiasFp16Vals)

  -- 4a. INT8 static Gemm, per-channel axis=0, no bias
  let wI8 := pbQuantRawTensor "w_q" onnxInt8 wDims (mkDetInt8Bytes nW 21)
  let raw4a := mkQuantGemmModel 19 "qgemm_i8_pc" xDims yDims #[wI8, sPc]
    #["w_q", "w_s"] #[pbAttrInt "axis" 0] #["x", "w_deq"]
  checkOnnxConcurrent0Ulp "qgemm_i8_pc" raw4a #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_i8_pc" { format := .int8, hasZeroPoint := false })

  -- 4b. UINT8 static Gemm, per-channel axis=-2, non-zero ZP + bias
  let wU8 := pbQuantRawTensor "w_q" onnxUint8 wDims (mkDetUint8Bytes nW 22)
  let zpU8 := pbQuantRawTensor "w_zp" onnxUint8 cDims (mkDetUint8Bytes cout 23)
  let raw4b := mkQuantGemmModel 19 "qgemm_u8_pc_zp_bias" xDims yDims #[wU8, sPc, zpU8, bC]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" (-2)] #["x", "w_deq", "c"]
  checkOnnxConcurrent0Ulp "qgemm_u8_pc_zp_bias" raw4b #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_u8_pc_zp_bias" { format := .uint8, hasZeroPoint := true })

  -- 4c. INT4 raw_data static Gemm, negative per-channel ZP (-8..-1) + bias (opset 21)
  let wI4 := pbQuantRawTensor "w_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 24))
  let zpI4 := pbQuantRawTensor "w_zp" onnxInt4 cDims
    (pack4BitNibbles (Array.ofFn (n := cout) fun i => signed4Nibble (-(Int.ofNat (i.val % 8 + 1)))))
  let raw4c := mkQuantGemmModel 21 "qgemm_i4_raw_negzp_bias" xDims yDims #[wI4, sPc, zpI4, bC]
    #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "c"]
  checkOnnxConcurrent0Ulp "qgemm_i4_raw_negzp_bias" raw4c #[xSh] #[xSurf] ySh
    (checkChain := expectQuantChain "qgemm_i4_raw_negzp_bias" { format := .int4, hasZeroPoint := true })

  -- 4d. UINT4 packed int32_data static Gemm, per-tensor subnormal scale 0x0040 + ZP (opset 21)
  let wU4Packed := pack4BitNibbles (mkDet4BitNibbles nW 25)
  let wU4I32 := pbQuantInt32Tensor "w_q" onnxUint4 wDims (byteArrayToUint8Ints wU4Packed)
  let sSub := pbTensorFp16Raw "w_s" #[] #[0x0040]
  let zpU4 := pbQuantInt32Tensor "w_zp" onnxUint4 #[1] #[5]
  let raw4d := mkQuantGemmModel 21 "qgemm_u4_i32_subnormal" xDims yDims #[wU4I32, sSub, zpU4]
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
  -- An odd last element ignores the unused high nibble of the final byte.
  if unpackOnnx4BitRaw ⟨#[0x8f, 0xeb]⟩ 3 != ⟨#[15, 8, 11]⟩ then
    throw "incorrect odd-length INT4 initializer"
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
  let raw7d := mkQuantGemmModel 21 "qgemm_default_attrs" (toIntDims gxSh) (toIntDims gySh)
    #[wI4G, sG, zpG, bG] #["w_q", "w_s", "w_zp"] #[pbAttrInt "axis" 0] #["x", "w_deq", "c"]
    #[pbAttrInt "transB" 1]
  checkOnnxConcurrent0Ulp "qgemm_default_attrs" raw7d #[gxSh] #[gxSurf] gySh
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

  -- 8a. opset 18 rejected for FP16 DequantizeLinear (INT8)
  let rawOp18 := mkQuantConvModel 18 "neg_op18" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_op18" rawOp18 #[xSurf] "opset 18 DequantizeLinear"

  -- 8b. opset 20 rejected for INT4 DequantizeLinear
  let rawI4Op20 := mkQuantConvModel 20 "neg_i4_op20" xDims yDims #[wI4, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_i4_op20" rawI4Op20 #[xSurf] "opset 20 INT4 DequantizeLinear"

  -- 8c. opset 20 rejected for UINT4 DequantizeLinear
  let rawU4Op20 := mkQuantConvModel 20 "neg_u4_op20" xDims yDims #[wU4, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_u4_op20" rawU4Op20 #[xSurf] "opset 20 UINT4 DequantizeLinear"

  -- 8d. opset 20 rejected when block_size attribute is present
  let rawBsOp20 := mkQuantConvModel 20 "neg_bs_op20" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[pbAttrInt "block_size" 0] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bs_op20" rawBsOp20 #[xSurf] "opset 20 block_size attribute"

  -- 8e. block_size != 0 rejected at opset 21
  let rawBs32 := mkQuantConvModel 21 "neg_bs32" xDims yDims #[wI8, sPt]
    #["w_q", "w_s"] #[pbAttrInt "block_size" 32] #["x", "w_deq"] #[]
  expectOnnxReject "neg_bs32" rawBs32 #[xSurf] "block_size=32"

  -- 8f. per-channel axis != 0 rejected
  let rawAx1 := mkQuantConvModel 19 "neg_axis1" xDims yDims #[wI8, sPc]
    #["w_q", "w_s"] #[pbAttrInt "axis" 1] #["x", "w_deq"] #[]
  expectOnnxReject "neg_axis1" rawAx1 #[xSurf] "per-channel axis=1"

  -- 8g. mismatched zp.format != x.format (INT8 x with UINT8 zero_point)
  let zpU8Bad := pbQuantRawTensor "w_zp" onnxUint8 #[] (ByteArray.mk #[0])
  let rawZpFmt := mkQuantConvModel 19 "neg_zp_fmt" xDims yDims #[wI8, sPt, zpU8Bad]
    #["w_q", "w_s", "w_zp"] #[] #["x", "w_deq"] #[]
  expectOnnxReject "neg_zp_fmt" rawZpFmt #[xSurf] "mismatched zp format"

  -- 8h. non-positive (0.0, -1.0), NaN, and +Inf scales rejected
  for (tag, badWord) in #[("zero", (0x0000 : UInt16)), ("neg", 0xbc00), ("nan", 0x7e00), ("inf", 0x7c00)] do
    let sBad := pbTensorFp16Raw "w_s" #[] #[badWord]
    let rawBadS := mkQuantConvModel 19 s!"neg_scale_{tag}" xDims yDims #[wI8, sBad]
      #["w_q", "w_s"] #[] #["x", "w_deq"] #[]
    expectOnnxReject s!"neg_scale_{tag}" rawBadS #[xSurf] s!"bad scale {tag}"

  -- 8i. wrong raw_data / int32_data payload lengths rejected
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

  -- 8j. stride-2 quantized Conv rejected
  let w3x3 := pbQuantRawTensor "w_q" onnxInt8 (toIntDims [cout, cin, 3, 3])
    (mkDetInt8Bytes (cout * cin * 9) 46)
  let rawStr2 := mkQuantConvModel 19 "neg_stride2" xDims (toIntDims [1, cout, 1, 1]) #[w3x3, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]]
  expectOnnxReject "neg_stride2" rawStr2 #[xSurf] "stride-2 quantized Conv"

  -- 8k. depthwise (group = cin) quantized Conv rejected
  let wDw := pbQuantRawTensor "w_q" onnxInt8 (toIntDims [cout, 1, 3, 3])
    (mkDetInt8Bytes (cout * 9) 47)
  let rawDw := mkQuantConvModel 19 "neg_depthwise" xDims yDims #[wDw, sPt]
    #["w_q", "w_s"] #[] #["x", "w_deq"] #[pbAttrInt "group" (Int.ofNat cin), pbAttrInts "pads" #[1, 1, 1, 1]]
  expectOnnxReject "neg_depthwise" rawDw #[xSurf] "depthwise quantized Conv"

  -- 8l. quantized weight (both dequantized output and raw quant initializer) as graph output rejected
  let deqNd := pbNode "DequantizeLinear" "deq_out" #["w_q", "w_s"] #["w_deq"] #[]
  let gDeqOut := pbGraph "neg_deq_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "w_deq" wDims]
    #[wI8, sPt] #[deqNd]
  expectOnnxReject "neg_deq_graph_out" (pbWrapModel 19 gDeqOut) #[xSurf] "dequantized weight as graph output"

  let reluNd := pbNode "Relu" "r" #["x"] #["y"] #[]
  let gRawQOut := pbGraph "neg_rawq_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "w_q" wDims]
    #[wI8] #[reluNd]
  expectOnnxReject "neg_rawq_graph_out" (pbWrapModel 19 gRawQOut) #[xSurf] "quantized initializer as graph output"

-- ============================================================================
-- 9. Palettized Weight Helpers & All 5 Palette Formats (`pal1`–`pal8`)
-- ============================================================================

/-- Build a deterministic finite FP16 codebook of length `numEntries` with small alternating-sign
    normal values (`±[0.0625, 0.125)`). -/
private def mkDetPaletteWords (numEntries seed : Nat) : Array UInt16 :=
  Array.ofFn (n := numEntries) fun i =>
    let sign : UInt16 := if (i.val + seed) % 2 == 0 then 0x0000 else 0x8000
    let mag : UInt16 := 0x2c00 + ((i.val * 3 + seed * 5) % 512).toUInt16
    sign ||| mag

/-- Deterministic index array in `[0, numEntries)`. -/
private def mkDetPalIndices (n numEntries seed : Nat) : Array UInt8 :=
  Array.ofFn (n := n) fun i => ((i.val * 13 + seed * 7 + 3) % numEntries).toUInt8

/-- Build a static `Cast(idx_q → idx_i64, to = INT64)` node with optional `saturate` attribute. -/
private def pbCastToI64 (name : String) (saturate? : Option Int := none) : ProtoBuilder :=
  let attrs := match saturate? with
    | some s => #[pbAttrInt "to" 7, pbAttrInt "saturate" s]
    | none => #[pbAttrInt "to" 7]
  pbNode "Cast" name #["idx_q"] #["idx_i64"] attrs

/-- Shorthand for `expectQuantChain` on palettized weights (`scalePexp = 0`, `hasZeroPoint = false`). -/
private def expectPalChain (lbl : String) (wBits : Nat)
    (expectedAneOps? : Option Nat := some 1)
    (expectedNeConvOps : Nat := 1)
    (minPostSplitNeConvOps : Nat := 1)
    (minHwxNeConvTasks : Nat := 1)
    (expectedConvActs? : Option (List Bool) := none) :
    Target → VerifiedUnifiedChain → Except String Unit :=
  expectQuantChain lbl {
    format := .pal wBits
    scalePexp := 0
    hasZeroPoint := false
    expectedAneOps? := expectedAneOps?
    expectedNeConvOps := expectedNeConvOps
    minPostSplitNeConvOps := minPostSplitNeConvOps
    minHwxNeConvTasks := minHwxNeConvTasks
    expectedConvActs? := expectedConvActs?
    expectStandaloneNeAct := false
  }

/-- Build a palettized Conv model: optional `Cast(idx_q → idx_i64)` → `Gather(codebook, idx) → w_pal`
    → `Conv(x, w_pal[, b])` → `postNodes`. -/
private def mkPalConvModel (opset : Int) (name : String)
    (xDims yDims : Array Int)
    (inits : Array ProtoBuilder)
    (castNode? : Option ProtoBuilder)
    (idxName : String) (gatherAttrs : Array ProtoBuilder)
    (convIns : Array String) (convAttrs : Array ProtoBuilder)
    (postNodes : Array ProtoBuilder := #[])
    (outName : String := "y") : ByteArray :=
  let gatherNd := pbNode "Gather" s!"{name}_gather" #["codebook", idxName] #["w_pal"] gatherAttrs
  let convNd := pbNode "Conv" s!"{name}_conv" convIns
    #[if postNodes.isEmpty then outName else "conv_out"] convAttrs
  let preNodes := match castNode? with | some c => #[c, gatherNd] | none => #[gatherNd]
  let nodes := preNodes ++ #[convNd] ++ postNodes
  let g := pbGraph name #[pbVITyped "x" xDims] #[pbVITyped outName yDims] inits nodes
  pbWrapModel opset g

/-- Build a palettized static `Gemm` model (`transB = 1`). -/
private def mkPalGemmModel (opset : Int) (name : String)
    (xDims yDims : Array Int)
    (inits : Array ProtoBuilder)
    (castNode? : Option ProtoBuilder)
    (idxName : String) (gatherAttrs : Array ProtoBuilder)
    (gemmIns : Array String) : ByteArray :=
  let gatherNd := pbNode "Gather" s!"{name}_gather" #["codebook", idxName] #["w_pal"] gatherAttrs
  let gemmNd := pbNode "Gemm" s!"{name}_gemm" gemmIns #["y"]
    #[pbAttrInt "transB" 1, pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0]
  let preNodes := match castNode? with | some c => #[c, gatherNd] | none => #[gatherNd]
  let g := pbGraph name #[pbVITyped "x" xDims] #[pbVITyped "y" yDims] inits (preNodes ++ #[gemmNd])
  pbWrapModel opset g

private def testPalettized1x1Formats (_ : Unit) : Except String Unit := do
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
  let dX ← dimsOfShape! "pal1x1" xSh
  let xSurf := mkSurfacePattern dX 60 smallFp16Vals
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 61 quantBiasFp16Vals)

  -- 9a. pal1 (2 entries): Cast(UINT4 -> INT64, saturate=1) -> Gather -> 1x1 Conv
  let cb1 := pbTensorFp16Raw "codebook" #[2] (mkDetPaletteWords 2 1)
  let idx1U4 := pbQuantRawTensor "idx_q" onnxUint4 wDims (pack4BitNibbles (mkDetPalIndices nW 2 1))
  let raw9a := mkPalConvModel 21 "pal1_cast_u4" xDims yDims #[cb1, idx1U4]
    (some (pbCastToI64 "cast_pal1" (some 1))) "idx_i64" #[] #["x", "w_pal"] #[]
  checkOnnxConcurrent0Ulp "pal1_cast_u4" raw9a #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal1_cast_u4" 1)

  -- 9b. pal1 (2 entries): direct INT64 Gather -> 1x1 Conv + FP16 bias
  let idx1I64 := pbI64RawTensor "idx_i64" wDims ((mkDetPalIndices nW 2 2).map fun b => Int.ofNat b.toNat)
  let raw9b := mkPalConvModel 19 "pal1_direct_i64" xDims yDims #[cb1, idx1I64, bFp16]
    none "idx_i64" #[pbAttrInt "axis" 0] #["x", "w_pal", "b"] #[]
  checkOnnxConcurrent0Ulp "pal1_direct_i64" raw9b #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal1_direct_i64" 1)

  -- 9c. pal2 (4 entries): Cast(UINT4 int32_data -> INT64, saturate=0) -> Gather -> 1x1 Conv
  let cb2 := pbTensorFp16Raw "codebook" #[4] (mkDetPaletteWords 4 3)
  let idx2Packed := pack4BitNibbles (mkDetPalIndices nW 4 3)
  let idx2U4 := pbQuantInt32Tensor "idx_q" onnxUint4 wDims (byteArrayToUint8Ints idx2Packed)
  let raw9c := mkPalConvModel 21 "pal2_cast_u4" xDims yDims #[cb2, idx2U4]
    (some (pbCastToI64 "cast_pal2" (some 0))) "idx_i64" #[] #["x", "w_pal"] #[]
  checkOnnxConcurrent0Ulp "pal2_cast_u4" raw9c #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal2_cast_u4" 2)

  -- 9d. pal4 (16 entries): Cast(UINT4 raw_data -> INT64) -> Gather -> 1x1 Conv + FP16 bias
  let cb4 := pbTensorFp16Raw "codebook" #[16] (mkDetPaletteWords 16 4)
  let idx4U4 := pbQuantRawTensor "idx_q" onnxUint4 wDims (pack4BitNibbles (mkDetPalIndices nW 16 4))
  let raw9d := mkPalConvModel 21 "pal4_cast_u4" xDims yDims #[cb4, idx4U4, bFp16]
    (some (pbCastToI64 "cast_pal4")) "idx_i64" #[] #["x", "w_pal", "b"] #[]
  checkOnnxConcurrent0Ulp "pal4_cast_u4" raw9d #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal4_cast_u4" 4)

  -- 9e. pal4 (16 entries): direct INT64 Gather with axis=-1 -> 1x1 Conv + FP16 bias
  let idx4I64 := pbI64Tensor "idx_i64" wDims ((mkDetPalIndices nW 16 5).map fun b => Int.ofNat b.toNat)
  let raw9e := mkPalConvModel 19 "pal4_direct_i64_axneg1" xDims yDims #[cb4, idx4I64, bFp16]
    none "idx_i64" #[pbAttrInt "axis" (-1)] #["x", "w_pal", "b"] #[]
  checkOnnxConcurrent0Ulp "pal4_direct_i64_axneg1" raw9e #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal4_direct_i64_axneg1" 4)

  -- 9f. pal6 (64 entries): Cast(UINT8 raw_data -> INT64) -> Gather -> 1x1 Conv + FP16 bias
  let cb6 := pbTensorFp16Raw "codebook" #[64] (mkDetPaletteWords 64 6)
  let idx6U8 := pbQuantRawTensor "idx_q" onnxUint8 wDims (ByteArray.mk (mkDetPalIndices nW 64 6))
  let raw9f := mkPalConvModel 19 "pal6_cast_u8" xDims yDims #[cb6, idx6U8, bFp16]
    (some (pbCastToI64 "cast_pal6")) "idx_i64" #[] #["x", "w_pal", "b"] #[]
  checkOnnxConcurrent0Ulp "pal6_cast_u8" raw9f #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal6_cast_u8" 6)

  -- 9g. pal8 (256 entries): Cast(UINT8 int32_data -> INT64) -> Gather -> 1x1 Conv + FP16 bias
  let cb8 := pbTensorFp16Raw "codebook" #[256] (mkDetPaletteWords 256 7)
  let idx8Bytes := ByteArray.mk (mkDetPalIndices nW 256 7)
  let idx8U8 := pbQuantInt32Tensor "idx_q" onnxUint8 wDims (byteArrayToUint8Ints idx8Bytes)
  let raw9g := mkPalConvModel 19 "pal8_cast_u8" xDims yDims #[cb8, idx8U8, bFp16]
    (some (pbCastToI64 "cast_pal8")) "idx_i64" #[] #["x", "w_pal", "b"] #[]
  checkOnnxConcurrent0Ulp "pal8_cast_u8" raw9g #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal8_cast_u8" 8)

-- ============================================================================
-- 10. Palettized 3×3 Conv & Static Gemm
-- ============================================================================

private def testPalettized3x3AndGemm (_ : Unit) : Except String Unit := do
  let cin : Nat := 8
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 4, 4]
  let ySh4 : List Nat := [1, cout, 4, 4]
  let ySh2 : List Nat := [1, cout, 2, 2]
  let xDims := toIntDims xSh
  let w3Dims := toIntDims [cout, cin, 3, 3]
  let cDims := toIntDims [cout]
  let nW3 : Nat := cout * cin * 9
  let dX ← dimsOfShape! "pal3x3" xSh
  let xSurf := mkSurfacePattern dX 70 smallFp16Vals
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 71 quantBiasFp16Vals)

  -- 10a. pal4 3x3 Conv with auto_pad="SAME_UPPER" + FP16 bias
  let cb4 := pbTensorFp16Raw "codebook" #[16] (mkDetPaletteWords 16 10)
  let idx4U4 := pbQuantRawTensor "idx_q" onnxUint4 w3Dims (pack4BitNibbles (mkDetPalIndices nW3 16 10))
  let raw10a := mkPalConvModel 21 "pal4_3x3_same_upper" xDims (toIntDims ySh4) #[cb4, idx4U4, bFp16]
    (some (pbCastToI64 "cast_3x3_pal4")) "idx_i64" #[] #["x", "w_pal", "b"] #[pbAttrString "auto_pad" "SAME_UPPER"]
  checkOnnxConcurrent0Ulp "pal4_3x3_same_upper" raw10a #[xSh] #[xSurf] ySh4
    (checkChain := expectPalChain "pal4_3x3_same_upper" 4)

  -- 10b. pal6 3x3 Conv with NOTSET pads=[1,1,1,1], no bias
  let cb6 := pbTensorFp16Raw "codebook" #[64] (mkDetPaletteWords 64 11)
  let idx6U8 := pbQuantRawTensor "idx_q" onnxUint8 w3Dims (ByteArray.mk (mkDetPalIndices nW3 64 11))
  let raw10b := mkPalConvModel 19 "pal6_3x3_notset_pad1" xDims (toIntDims ySh4) #[cb6, idx6U8]
    (some (pbCastToI64 "cast_3x3_pal6")) "idx_i64" #[] #["x", "w_pal"] #[pbAttrInts "pads" #[1, 1, 1, 1]]
  checkOnnxConcurrent0Ulp "pal6_3x3_notset_pad1" raw10b #[xSh] #[xSurf] ySh4
    (checkChain := expectPalChain "pal6_3x3_notset_pad1" 6)

  -- 10c. pal2 3x3 Conv with NOTSET pads=[0,0,0,0] (4x4 -> 2x2), direct INT64 Gather
  let cb2 := pbTensorFp16Raw "codebook" #[4] (mkDetPaletteWords 4 12)
  let idx2I64 := pbI64RawTensor "idx_i64" w3Dims ((mkDetPalIndices nW3 4 12).map fun b => Int.ofNat b.toNat)
  let raw10c := mkPalConvModel 19 "pal2_3x3_valid" xDims (toIntDims ySh2) #[cb2, idx2I64]
    none "idx_i64" #[pbAttrInt "axis" (-1)] #["x", "w_pal"] #[pbAttrInts "pads" #[0, 0, 0, 0]]
  checkOnnxConcurrent0Ulp "pal2_3x3_valid" raw10c #[xSh] #[xSurf] ySh2
    (checkChain := expectPalChain "pal2_3x3_valid" 2)

  -- 10d-f. Static palettized Gemm (`transB=1`, `[1, Cin] -> [1, Cout]`)
  let gCin : Nat := 16
  let gCout : Nat := 24
  let gxSh : List Nat := [1, gCin]
  let gySh : List Nat := [1, gCout]
  let gxDims := toIntDims gxSh
  let gyDims := toIntDims gySh
  let gwDims := toIntDims [gCout, gCin]
  let gcDims := toIntDims [gCout]
  let nWG : Nat := gCout * gCin
  let dGX ← dimsOfShape! "palgemm" gxSh
  let gxSurf := mkSurfacePattern dGX 72 smallFp16Vals
  let gBias := pbTensorFp16Raw "c" gcDims (mkDetFp16Words gCout 73 quantBiasFp16Vals)

  -- 10d. pal4 static Gemm via Cast(UINT4 -> INT64) -> Gather + FP16 bias
  let idxG4 := pbQuantRawTensor "idx_q" onnxUint4 gwDims (pack4BitNibbles (mkDetPalIndices nWG 16 13))
  let raw10d := mkPalGemmModel 21 "pal4_gemm_bias" gxDims gyDims #[cb4, idxG4, gBias]
    (some (pbCastToI64 "cast_gemm_pal4")) "idx_i64" #[] #["x", "w_pal", "c"]
  checkOnnxConcurrent0Ulp "pal4_gemm_bias" raw10d #[gxSh] #[gxSurf] gySh
    (checkChain := expectPalChain "pal4_gemm_bias" 4)

  -- 10e. pal8 static Gemm via Cast(UINT8 -> INT64) -> Gather, no bias
  let cb8 := pbTensorFp16Raw "codebook" #[256] (mkDetPaletteWords 256 14)
  let idxG8 := pbQuantRawTensor "idx_q" onnxUint8 gwDims (ByteArray.mk (mkDetPalIndices nWG 256 14))
  let raw10e := mkPalGemmModel 19 "pal8_gemm_nobias" gxDims gyDims #[cb8, idxG8]
    (some (pbCastToI64 "cast_gemm_pal8")) "idx_i64" #[pbAttrInt "axis" (-1)] #["x", "w_pal"]
  checkOnnxConcurrent0Ulp "pal8_gemm_nobias" raw10e #[gxSh] #[gxSurf] gySh
    (checkChain := expectPalChain "pal8_gemm_nobias" 8)

  -- 10f. pal1 static Gemm via direct INT64 Gather + FP16 bias
  let cb1 := pbTensorFp16Raw "codebook" #[2] (mkDetPaletteWords 2 15)
  let idxG1 := pbI64Tensor "idx_i64" gwDims ((mkDetPalIndices nWG 2 15).map fun b => Int.ofNat b.toNat)
  let raw10f := mkPalGemmModel 19 "pal1_gemm_direct_i64" gxDims gyDims #[cb1, idxG1, gBias]
    none "idx_i64" #[] #["x", "w_pal", "c"]
  checkOnnxConcurrent0Ulp "pal1_gemm_direct_i64" raw10f #[gxSh] #[gxSurf] gySh
    (checkChain := expectPalChain "pal1_gemm_direct_i64" 1)

-- ============================================================================
-- 11. Fused Palettized Conv + Act (Relu, Gelu, and 1-Op Fused HardSigmoid!)
-- ============================================================================

private def testPalettizedConvActFusion (_ : Unit) : Except String Unit := do
  let cin : Nat := 16
  let cout : Nat := 16
  let xSh : List Nat := [1, cin, 2, 4]
  let ySh : List Nat := [1, cout, 2, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "palact" xSh
  let xSurf := mkSurfacePattern dX 80 smallFp16Vals
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 81 quantBiasFp16Vals)
  let cb4 := pbTensorFp16Raw "codebook" #[16] (mkDetPaletteWords 16 20)
  let idx4U4 := pbQuantRawTensor "idx_q" onnxUint4 wDims (pack4BitNibbles (mkDetPalIndices nW 16 20))
  let cast4 := pbCastToI64 "cast_act_pal4"

  -- 11a. pal4 Conv + Relu (1 fused ANE op)
  let reluNd := pbNode "Relu" "pal_act_relu" #["conv_out"] #["y"] #[]
  let raw11a := mkPalConvModel 21 "pal4_conv_relu" xDims yDims #[cb4, idx4U4, bFp16]
    (some cast4) "idx_i64" #[] #["x", "w_pal", "b"] #[] #[reluNd]
  checkOnnxConcurrent0Ulp "pal4_conv_relu" raw11a #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal4_conv_relu" 4 (expectedConvActs? := some [true]))

  -- 11b. pal4 Conv + Gelu (1 fused ANE op, opset 21)
  let geluNd := pbNode "Gelu" "pal_act_gelu" #["conv_out"] #["y"] #[]
  let raw11b := mkPalConvModel 21 "pal4_conv_gelu" xDims yDims #[cb4, idx4U4, bFp16]
    (some cast4) "idx_i64" #[] #["x", "w_pal", "b"] #[] #[geluNd]
  checkOnnxConcurrent0Ulp "pal4_conv_gelu" raw11b #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal4_conv_gelu" 4 (expectedConvActs? := some [true]))

  -- 11c. pal4 Conv + HardSigmoid(alpha=0.25, beta=0.5):
  --      `preScale = 1.25 = 0x3d00 >= 1.0` AND `quantFormatSupportsLut (.pal 4) = true`
  --      -> fuses into 1 single ANE op (unlike integer quant's 2-op standalone path in 5f)!
  let hsig25Nd := pbNode "HardSigmoid" "pal_act_hsig025" #["conv_out"] #["y"]
    #[pbAttrFloat "alpha" 0.25, pbAttrFloat "beta" 0.5]
  let raw11c := mkPalConvModel 21 "pal4_conv_hardsigmoid_025_fused" xDims yDims #[cb4, idx4U4, bFp16]
    (some cast4) "idx_i64" #[] #["x", "w_pal", "b"] #[] #[hsig25Nd]
  checkOnnxConcurrent0Ulp "pal4_conv_hardsigmoid_025_fused" raw11c #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "pal4_conv_hardsigmoid_025_fused" 4 (expectedConvActs? := some [true]))

-- ============================================================================
-- 12. Palettized SOK Split (`Cout = 768 > 512`) & Weight Sharing
-- ============================================================================

private def testPalettizedSokAndSharing (_ : Unit) : Except String Unit := do
  -- 12a. SOK output-channel split: Cout = 768 > 512, pal4 1x1 Conv + FP16 bias + Gelu
  let cin : Nat := 16
  let cout : Nat := 768
  let xSh : List Nat := [1, cin, 1, 4]
  let ySh : List Nat := [1, cout, 1, 4]
  let xDims := toIntDims xSh
  let yDims := toIntDims ySh
  let wDims := toIntDims [cout, cin, 1, 1]
  let cDims := toIntDims [cout]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "palsok" xSh
  let xSurf := mkSurfacePattern dX 90 smallFp16Vals
  let cb4 := pbTensorFp16Raw "codebook" #[16] (mkDetPaletteWords 16 25)
  let idx4U4 := pbQuantRawTensor "idx_q" onnxUint4 wDims (pack4BitNibbles (mkDetPalIndices nW 16 25))
  let bFp16 := pbTensorFp16Raw "b" cDims (mkDetFp16Words cout 91 quantBiasFp16Vals)
  let geluNd := pbNode "Gelu" "sok_pal_gelu" #["conv_out"] #["y"] #[]
  let rawSok := mkPalConvModel 21 "palsok_pal4_768_gelu" xDims yDims #[cb4, idx4U4, bFp16]
    (some (pbCastToI64 "cast_sok_pal4")) "idx_i64" #[] #["x", "w_pal", "b"] #[] #[geluNd]
  checkOnnxConcurrent0Ulp "palsok_pal4_768_gelu" rawSok #[xSh] #[xSurf] ySh
    (checkChain := expectPalChain "palsok_pal4_768_gelu" 4 (expectedAneOps? := none)
      (minPostSplitNeConvOps := 2) (minHwxNeConvTasks := 2) (expectedConvActs? := some [true]))

  -- 12b. Weight sharing: single Gather palettized weight feeding 2 Conv nodes
  --      (one fused Relu, one standalone, merged via Add)
  let sCout : Nat := 16
  let sxSh : List Nat := [1, cin, 2, 4]
  let sySh : List Nat := [1, sCout, 2, 4]
  let sxDims := toIntDims sxSh
  let syDims := toIntDims sySh
  let swDims := toIntDims [sCout, cin, 1, 1]
  let scDims := toIntDims [sCout]
  let dSX ← dimsOfShape! "palshare" sxSh
  let sxSurf := mkSurfacePattern dSX 92 smallFp16Vals
  let idxShare := pbQuantRawTensor "idx_q" onnxUint4 swDims
    (pack4BitNibbles (mkDetPalIndices (sCout * cin) 16 26))
  let bShare := pbTensorFp16Raw "b" scDims (mkDetFp16Words sCout 93 quantBiasFp16Vals)
  let castShare := pbCastToI64 "share_cast"
  let gatherShare := pbNode "Gather" "share_gather" #["codebook", "idx_i64"] #["w_pal"] #[]
  let conv1 := pbNode "Conv" "share_pal_conv1" #["x", "w_pal", "b"] #["c1"] #[]
  let relu1 := pbNode "Relu" "share_pal_relu1" #["c1"] #["r1"] #[]
  let conv2 := pbNode "Conv" "share_pal_conv2" #["x", "w_pal"] #["c2"] #[]
  let addNd := pbNode "Add" "share_pal_add" #["r1", "c2"] #["y"] #[]
  let gShare := pbGraph "pal_weight_share" #[pbVITyped "x" sxDims] #[pbVITyped "y" syDims]
    #[cb4, idxShare, bShare] #[castShare, gatherShare, conv1, relu1, conv2, addNd]
  checkOnnxConcurrent0Ulp "pal_weight_share" (pbWrapModel 21 gShare) #[sxSh] #[sxSurf] sySh
    (checkChain := expectPalChain "pal_weight_share" 4 (expectedAneOps? := none)
      (expectedNeConvOps := 2) (minPostSplitNeConvOps := 2) (minHwxNeConvTasks := 2)
      (expectedConvActs? := some [true, false]))

-- ============================================================================
-- 13. Palettized & Static Cast Negative Rejection Tests
-- ============================================================================

private def testPalettizedNegative (_ : Unit) : Except String Unit := do
  let cin : Nat := 8
  let cout : Nat := 8
  let xSh : List Nat := [1, cin, 2, 2]
  let xDims := toIntDims xSh
  let yDims := toIntDims [1, cout, 2, 2]
  let wDims := toIntDims [cout, cin, 1, 1]
  let nW : Nat := cout * cin
  let dX ← dimsOfShape! "palneg" xSh
  let xSurf := mkSurfacePattern dX 95 smallFp16Vals

  let cb4 := pbTensorFp16Raw "codebook" #[16] (mkDetPaletteWords 16 30)
  let idx4I64 := pbI64RawTensor "idx_i64" wDims ((mkDetPalIndices nW 16 30).map fun b => Int.ofNat b.toNat)
  let idx4U4 := pbQuantRawTensor "idx_q" onnxUint4 wDims (pack4BitNibbles (mkDetPalIndices nW 16 30))
  let idx4U8 := pbQuantRawTensor "idx_q" onnxUint8 wDims (ByteArray.mk (mkDetPalIndices nW 16 30))

  -- 13a. Invalid codebook length (8)
  let cb8Bad := pbTensorFp16Raw "codebook" #[8] (mkDetPaletteWords 8 31)
  let idx8Bad := pbI64RawTensor "idx_i64" wDims ((mkDetPalIndices nW 8 31).map fun b => Int.ofNat b.toNat)
  let rawLen8 := mkPalConvModel 19 "neg_pal_len8" xDims yDims #[cb8Bad, idx8Bad]
    none "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_pal_len8" rawLen8 #[xSurf] "invalid codebook length 8"

  -- 13b. Non-finite codebook entries (NaN and +Inf)
  for (tag, badWord) in #[("nan", (0x7e00 : UInt16)), ("inf", 0x7c00)] do
    let cbWords := (mkDetPaletteWords 16 32).set! 3 badWord
    let cbBad := pbTensorFp16Raw "codebook" #[16] cbWords
    let rawBadCb := mkPalConvModel 19 s!"neg_pal_cb_{tag}" xDims yDims #[cbBad, idx4I64]
      none "idx_i64" #[] #["x", "w_pal"] #[]
    expectOnnxReject s!"neg_pal_cb_{tag}" rawBadCb #[xSurf] s!"non-finite codebook entry {tag}"

  -- 13c. Negative index (-1)
  let negIdxVals := ((mkDetPalIndices nW 16 33).map fun b => Int.ofNat b.toNat).set! 0 (-1)
  let idxNeg := pbI64RawTensor "idx_i64" wDims negIdxVals
  let rawNegIdx := mkPalConvModel 19 "neg_pal_idx_neg1" xDims yDims #[cb4, idxNeg]
    none "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_pal_idx_neg1" rawNegIdx #[xSurf] "negative index -1"

  -- 13d. OOB index (== numEntries = 16)
  let oobIdxVals := ((mkDetPalIndices nW 16 34).map fun b => Int.ofNat b.toNat).set! 0 16
  let idxOob := pbI64RawTensor "idx_i64" wDims oobIdxVals
  let rawOobIdx := mkPalConvModel 19 "neg_pal_idx_oob" xDims yDims #[cb4, idxOob]
    none "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_pal_idx_oob" rawOobIdx #[xSurf] "OOB index == numEntries"

  -- 13e. Gather axis = 1 rejected
  let rawAx1 := mkPalConvModel 19 "neg_pal_axis1" xDims yDims #[cb4, idx4I64]
    none "idx_i64" #[pbAttrInt "axis" 1] #["x", "w_pal"] #[]
  expectOnnxReject "neg_pal_axis1" rawAx1 #[xSurf] "Gather axis=1"

  -- 13f. Cast to != INT64 (FLOAT16 = 10) rejected
  let castBadTo := pbNode "Cast" "cast_f16" #["idx_q"] #["idx_i64"] #[pbAttrInt "to" 10]
  let rawBadTo := mkPalConvModel 19 "neg_cast_to_f16" xDims yDims #[cb4, idx4U8]
    (some castBadTo) "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_cast_to_f16" rawBadTo #[xSurf] "Cast to=FLOAT16"

  -- 13g. Cast on INT8 rejected
  let idxI8 := pbQuantRawTensor "idx_q" onnxInt8 wDims (mkDetInt8Bytes nW 35)
  let castOk := pbCastToI64 "cast_i64"
  let rawCastI8 := mkPalConvModel 19 "neg_cast_int8" xDims yDims #[cb4, idxI8]
    (some castOk) "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_cast_int8" rawCastI8 #[xSurf] "Cast on INT8"

  -- 13h. Cast on INT4 rejected
  let idxI4 := pbQuantRawTensor "idx_q" onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW 36))
  let rawCastI4 := mkPalConvModel 21 "neg_cast_int4" xDims yDims #[cb4, idxI4]
    (some castOk) "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_cast_int4" rawCastI4 #[xSurf] "Cast on INT4"

  -- 13i. Cast UINT4 on opset = 20 rejected
  let rawCastU4Op20 := mkPalConvModel 20 "neg_cast_u4_op20" xDims yDims #[cb4, idx4U4]
    (some castOk) "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_cast_u4_op20" rawCastU4Op20 #[xSurf] "Cast UINT4 on opset 20"

  -- 13j. Cast saturate on opset = 18 rejected
  let rawCastSatOp18 := mkPalConvModel 18 "neg_cast_sat_op18" xDims yDims #[cb4, idx4U8]
    (some (pbCastToI64 "cast_sat" (some 1))) "idx_i64" #[] #["x", "w_pal"] #[]
  expectOnnxReject "neg_cast_sat_op18" rawCastSatOp18 #[xSurf] "Cast saturate on opset 18"

  -- 13k. Cast output returned as graph output rejected
  let gCastOut := pbGraph "neg_cast_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "idx_i64" wDims]
    #[idx4U8] #[castOk]
  expectOnnxReject "neg_cast_graph_out" (pbWrapModel 19 gCastOut) #[xSurf] "Cast output as graph output"

  -- 13l. Gather output returned as graph output rejected
  let gatherOut := pbNode "Gather" "gather_out" #["codebook", "idx_i64"] #["w_pal"] #[]
  let gGatherOut := pbGraph "neg_gather_graph_out" #[pbVITyped "x" xDims] #[pbVITyped "w_pal" wDims]
    #[cb4, idx4I64] #[gatherOut]
  expectOnnxReject "neg_gather_graph_out" (pbWrapModel 19 gGatherOut) #[xSurf] "Gather output as graph output"

-- ============================================================================
-- Suite Registration
-- ============================================================================

public def runOnnxQuantTests (parallel : Bool := true) : IO (Array TestResult) := do
  let tasks : Array (Unit → TestResult) := #[
    fun () => runCheck "onnx_template_hit_and_fallback" testModelHint,
    fun () => runCheck "onnx_template_named_projections" testNamedHint,
    fun () => runCheck "onnx_quant_1x1_formats" testQuant1x1Formats,
    fun () => runCheck "onnx_quant_subnormal_scales" testSubnormalScales,
    fun () => runCheck "onnx_quant_3x3_conv" testQuant3x3Conv,
    fun () => runCheck "onnx_quant_gemm" testQuantGemm,
    fun () => runCheck "onnx_quant_conv_act_fusion" testQuantConvActFusion,
    fun () => runCheck "onnx_quant_sok_split_768" testQuantSokSplit,
    fun () => runCheck "onnx_quant_edge_cases" testQuantEdgeCases,
    fun () => runCheck "onnx_quant_negative_rejections" testQuantNegative,
    fun () => runCheck "onnx_pal_1x1_formats" testPalettized1x1Formats,
    fun () => runCheck "onnx_pal_3x3_and_gemm" testPalettized3x3AndGemm,
    fun () => runCheck "onnx_pal_conv_act_fusion" testPalettizedConvActFusion,
    fun () => runCheck "onnx_pal_sok_and_sharing" testPalettizedSokAndSharing,
    fun () => runCheck "onnx_pal_negative_rejections" testPalettizedNegative
  ]
  if parallel then runTasksParallel tasks
  else pure (tasks.map fun f => f ())

end OnnxQuantTests
