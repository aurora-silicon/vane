module

public import Test.Harness
import Test.OnnxCommon

open Vane.Binary
open Vane.Float16
open Vane.Quant
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.Partition
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open OnnxCommon

/-!
# Verified ONNX 1D-`Conv` / `Split` / `Unsqueeze` / `Squeeze` E2E Tests (`Test.OnnxConv1DSplit`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes` across `h16` and `h17`:

1. FP16 3D 1D-`Conv`: Whisper conv1 (`k=3, s=1, pad=[1,1]` + bias), Whisper conv2 downsampling
   (`k=3, s=2, pad=[1,1]` + bias), asymmetric causal depthwise (`k=4, s=1, pad=[3,0], group=C`,
   no bias), `auto_pad = "SAME_UPPER"`, `"SAME_LOWER"`, `"VALID"`, plus extended 1D-`Conv`
   (`k=9`, `s=3`, `k=7 s=3` dense with/without bias, `k=9 s=1 group=C` depthwise, `k=16 s=2`
   padded, `k=1 s=3`, and `Win=400 k=7 s=3 -> hout=132 > 128` exercising `emitChunkedTransposeHW`),
   plus negative rejections (`dilations=[2]`, `k=17`, `strides=[0]`, `k=2 s=3 pads=[0,1]` H16
   overhang, `auto_pad` + `pads` conflict).
2. Quantized / Palettized 3D pointwise 1D-`Conv` (`K = 1`): `INT8`, `INT4` (with non-zero
   zero-point), and `PAL4` (`Cast(UINT4 → INT64) + Gather`), plus negative rejection for `K = 3`
   quantized 1D-`Conv`.
3. Multi-output `Split`: opset 18 equal split (`num_outputs = 3`), opset 18 uneven ceil-chunking
   (`dim = 7, num_outputs = 3 → [3, 3, 1]` on 3D and lifted 2D `[7, 4]`), opset 13 explicit
   `split = [2, 3, 3]` on 3D and 2D `[1, 8]` (with negative axis), plus negative rejections
   (opset 12, opset 18 missing `split` & `num_outputs`, `dim = 5, K = 4` zero-tail, duplicate
   output names, 4D `axis = 0, K = 2`).
4. `Unsqueeze` & `Squeeze`: 2D↔3D↔4D round-trips, negative axes, unsorted axes `[3, 0]`,
   `Squeeze` with omitted `axes` and explicit `axes`, plus negative rejections (duplicate
   normalized axes `[0, -3]` / `[0, -4]`, squeezing non-1 dim, output rank > 4 or < 2).
5. Compact End-to-End Whisper Encoder + Cross-Attention Decoder Block (`[1, 16, 32]` mel +
   `[1, 16, 8]` decoder hidden + `[1, 1, 8, 8]` causal mask → `[1, 16, 16]` encoder output &
   `[1, 16, 8]` decoder output), verified at 0 ULP on `h16` and `h17`.
-/

namespace OnnxConv1DSplitTests

-- ============================================================================
-- Local Protobuf Helpers
-- ============================================================================

private def pbCastToI64 (name inName outName : String) : ProtoBuilder :=
  pbNode "Cast" name #[inName] #[outName] #[pbAttrInt "to" 7]

private def mkDetPal4Codebook (seed : Nat) : Array UInt16 :=
  Array.ofFn (n := 16) fun i =>
    smallFp16Vals.getD ((i.val * 3 + seed) % smallFp16Vals.size) 0x3000

private def mkDetInt8Bytes (n : Nat) (seed : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n) fun i =>
    -- Values in [-4, 3] encoded as two's-complement INT8 bytes (small to avoid FP16 overflow)
    let v : Int := ((i.val * 5 + seed * 3) % 8 : Nat) - 4
    (if v < 0 then (v + 256).toNat else v.toNat).toUInt8)

private def checkHasQuantConv (lbl : String) (fmt : QuantFormat)
    (tgt : Target) (chain : VerifiedUnifiedChain) : Except String Unit := do
  match chain.kind with
  | .dag vc =>
    let found := vc.prog.graph.nodes.any fun nd =>
      match nd.op with
      | .neConv _ _ _ _ _ _ _ _ (.quant qSpec) .. => qSpec.format == fmt
      | _ => false
    if !found then
      throw s!"{lbl}/{tgt.name}: expected native {fmt.name} neConv op in compiled graph"
  | .spatialTile _ =>
    throw s!"{lbl}/{tgt.name}: unexpected spatialTile chain"

-- ============================================================================
-- 1. FP16 3D 1D-Conv (Whisper conv1/conv2, causal depthwise, auto_pad, negatives)
-- ============================================================================

private def testConv1DFp16 (_ : Unit) : Except String Unit := do
  -- 1a. Whisper conv1: k=3, s=1, pad=[1,1], with bias: [1, 8, 16] * [16, 8, 3] + [16] -> [1, 16, 16]
  let d1 ← dimsOfShape! "conv1d_w1" [1, 8, 16]
  let x1 := mkSurfacePattern d1 1 smallFp16Vals
  let w1 := pbTensorFp16Raw "w" #[16, 8, 3] (mkDetFp16Words (16 * 8 * 3) 2 smallFp16Vals)
  let b1 := pbTensorFp16Raw "b" #[16] (mkDetFp16Words 16 3 smallFp16Vals)
  let n1 := pbNode "Conv" "conv1" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[1], pbAttrInts "pads" #[1, 1]]
  let g1 := pbGraph "conv1d_whisper1" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 16, 16]] #[w1, b1] #[n1]
  checkOnnxConcurrent0Ulp "conv1d_whisper1_k3_s1" (pbWrapModel 20 g1) #[[1, 8, 16]] #[x1] [1, 16, 16]

  -- 1b. Whisper conv2 downsampling: k=3, s=2, pad=[1,1], with bias: [1, 16, 16] * [16, 16, 3] + [16] -> [1, 16, 8]
  let d2 ← dimsOfShape! "conv1d_w2" [1, 16, 16]
  let x2 := mkSurfacePattern d2 4 smallFp16Vals
  let w2 := pbTensorFp16Raw "w" #[16, 16, 3] (mkDetFp16Words (16 * 16 * 3) 5 smallFp16Vals)
  let b2 := pbTensorFp16Raw "b" #[16] (mkDetFp16Words 16 6 smallFp16Vals)
  let n2 := pbNode "Conv" "conv2" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[2], pbAttrInts "pads" #[1, 1]]
  let g2 := pbGraph "conv1d_whisper2" #[pbVITyped "x" #[1, 16, 16]] #[pbVITyped "y" #[1, 16, 8]] #[w2, b2] #[n2]
  checkOnnxConcurrent0Ulp "conv1d_whisper2_k3_s2" (pbWrapModel 20 g2) #[[1, 16, 16]] #[x2] [1, 16, 8]

  -- 1c. Asymmetric causal depthwise: k=4, s=1, pad=[3,0], group=C, no bias: [1, 8, 12] * [8, 1, 4] -> [1, 8, 12]
  let d3 ← dimsOfShape! "conv1d_dw" [1, 8, 12]
  let x3 := mkSurfacePattern d3 7 smallFp16Vals
  let w3 := pbTensorFp16Raw "w" #[8, 1, 4] (mkDetFp16Words (8 * 4) 8 smallFp16Vals)
  let n3 := pbNode "Conv" "conv_dw" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[4], pbAttrInts "strides" #[1],
      pbAttrInts "pads" #[3, 0], pbAttrInt "group" 8]
  let g3 := pbGraph "conv1d_causal_dw" #[pbVITyped "x" #[1, 8, 12]] #[pbVITyped "y" #[1, 8, 12]] #[w3] #[n3]
  checkOnnxConcurrent0Ulp "conv1d_causal_dw_k4_g8" (pbWrapModel 20 g3) #[[1, 8, 12]] #[x3] [1, 8, 12]

  -- 1d. auto_pad = "SAME_UPPER" (k=4, s=1 -> padW=3 -> pads=[1, 2]) on [1, 8, 10] -> [1, 8, 10]
  let d4 ← dimsOfShape! "conv1d_ap" [1, 8, 10]
  let x4 := mkSurfacePattern d4 9 smallFp16Vals
  let w4 := pbTensorFp16Raw "w" #[8, 8, 4] (mkDetFp16Words (8 * 8 * 4) 10 smallFp16Vals)
  let nSU := pbNode "Conv" "conv_su" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[4], pbAttrString "auto_pad" "SAME_UPPER"]
  let gSU := pbGraph "conv1d_same_upper" #[pbVITyped "x" #[1, 8, 10]] #[pbVITyped "y" #[1, 8, 10]] #[w4] #[nSU]
  checkOnnxConcurrent0Ulp "conv1d_same_upper_k4" (pbWrapModel 20 gSU) #[[1, 8, 10]] #[x4] [1, 8, 10]

  -- 1e. auto_pad = "SAME_LOWER" (k=4, s=1 -> padW=3 -> pads=[2, 1]) on [1, 8, 10] -> [1, 8, 10]
  let nSL := pbNode "Conv" "conv_sl" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[4], pbAttrString "auto_pad" "SAME_LOWER"]
  let gSL := pbGraph "conv1d_same_lower" #[pbVITyped "x" #[1, 8, 10]] #[pbVITyped "y" #[1, 8, 10]] #[w4] #[nSL]
  checkOnnxConcurrent0Ulp "conv1d_same_lower_k4" (pbWrapModel 20 gSL) #[[1, 8, 10]] #[x4] [1, 8, 10]

  -- 1f. auto_pad = "VALID" (k=3, s=1 -> pads=[0, 0]) on [1, 8, 10] -> [1, 8, 8]
  let wV := pbTensorFp16Raw "w" #[8, 8, 3] (mkDetFp16Words (8 * 8 * 3) 11 smallFp16Vals)
  let nV := pbNode "Conv" "conv_valid" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrString "auto_pad" "VALID"]
  let gV := pbGraph "conv1d_valid" #[pbVITyped "x" #[1, 8, 10]] #[pbVITyped "y" #[1, 8, 8]] #[wV] #[nV]
  checkOnnxConcurrent0Ulp "conv1d_valid_k3" (pbWrapModel 20 gV) #[[1, 8, 10]] #[x4] [1, 8, 8]

private def testConv1DExtended (_ : Unit) : Except String Unit := do
  -- 1g. Promoted from M13 negative: k=9, s=1, pads=[0,0] on [1, 8, 16] -> [1, 8, 8]
  let d16 ← dimsOfShape! "conv1d_ext_16" [1, 8, 16]
  let x16 := mkSurfacePattern d16 14 smallFp16Vals
  let w9 := pbTensorFp16Raw "w" #[8, 8, 9] (mkDetFp16Words (8 * 8 * 9) 15 smallFp16Vals)
  let nK9 := pbNode "Conv" "conv_k9" #["x", "w"] #["y"] #[pbAttrInts "kernel_shape" #[9]]
  let gK9 := pbGraph "conv1d_k9" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 8]] #[w9] #[nK9]
  checkOnnxConcurrent0Ulp "conv1d_ext_k9_s1" (pbWrapModel 20 gK9) #[[1, 8, 16]] #[x16] [1, 8, 8]

  -- 1h. Promoted from M13 negative: k=3, s=3, pads=[1,1] on [1, 8, 16] -> [1, 8, 6]
  let w3 := pbTensorFp16Raw "w" #[8, 8, 3] (mkDetFp16Words (8 * 8 * 3) 16 smallFp16Vals)
  let nS3 := pbNode "Conv" "conv_s3" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[3], pbAttrInts "pads" #[1, 1]]
  let gS3 := pbGraph "conv1d_s3" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 6]] #[w3] #[nS3]
  checkOnnxConcurrent0Ulp "conv1d_ext_k3_s3" (pbWrapModel 20 gS3) #[[1, 8, 16]] #[x16] [1, 8, 6]

  -- 1i. Dense k=7, s=3 on [1, 8, 25] -> [1, 8, 7] (without and with bias)
  let d25 ← dimsOfShape! "conv1d_ext_25" [1, 8, 25]
  let x25 := mkSurfacePattern d25 17 smallFp16Vals
  let w7 := pbTensorFp16Raw "w" #[8, 8, 7] (mkDetFp16Words (8 * 8 * 7) 18 smallFp16Vals)
  let b8 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 19 smallFp16Vals)
  let nK7S3 := pbNode "Conv" "conv_k7_s3" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "strides" #[3]]
  let gK7S3 := pbGraph "conv1d_k7_s3" #[pbVITyped "x" #[1, 8, 25]] #[pbVITyped "y" #[1, 8, 7]] #[w7] #[nK7S3]
  checkOnnxConcurrent0Ulp "conv1d_ext_k7_s3_nobias" (pbWrapModel 20 gK7S3) #[[1, 8, 25]] #[x25] [1, 8, 7]

  let nK7S3B := pbNode "Conv" "conv_k7_s3_b" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "strides" #[3]]
  let gK7S3B := pbGraph "conv1d_k7_s3_b" #[pbVITyped "x" #[1, 8, 25]] #[pbVITyped "y" #[1, 8, 7]] #[w7, b8] #[nK7S3B]
  checkOnnxConcurrent0Ulp "conv1d_ext_k7_s3_bias" (pbWrapModel 20 gK7S3B) #[[1, 8, 25]] #[x25] [1, 8, 7]

  -- 1j. Depthwise k=9, s=1, group=C, pads=[4,4] on [1, 8, 20] -> [1, 8, 20]
  let d20 ← dimsOfShape! "conv1d_ext_dw" [1, 8, 20]
  let x20 := mkSurfacePattern d20 20 smallFp16Vals
  let wDw9 := pbTensorFp16Raw "w" #[8, 1, 9] (mkDetFp16Words (8 * 9) 21 smallFp16Vals)
  let nDw9 := pbNode "Conv" "conv_dw9" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[9], pbAttrInts "strides" #[1],
      pbAttrInts "pads" #[4, 4], pbAttrInt "group" 8]
  let gDw9 := pbGraph "conv1d_dw_k9" #[pbVITyped "x" #[1, 8, 20]] #[pbVITyped "y" #[1, 8, 20]] #[wDw9] #[nDw9]
  checkOnnxConcurrent0Ulp "conv1d_ext_dw_k9_s1" (pbWrapModel 20 gDw9) #[[1, 8, 20]] #[x20] [1, 8, 20]

  -- 1k. k=16, s=2, pads=[7,7] on [1, 8, 24] -> hout=(24+14-16)/2+1=12: [1, 8, 12]
  let d24 ← dimsOfShape! "conv1d_ext_k16" [1, 8, 24]
  let x24 := mkSurfacePattern d24 22 smallFp16Vals
  let w16 := pbTensorFp16Raw "w" #[8, 8, 16] (mkDetFp16Words (8 * 8 * 16) 23 smallFp16Vals)
  let nK16 := pbNode "Conv" "conv_k16_s2" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[16], pbAttrInts "strides" #[2], pbAttrInts "pads" #[7, 7]]
  let gK16 := pbGraph "conv1d_k16_s2" #[pbVITyped "x" #[1, 8, 24]] #[pbVITyped "y" #[1, 8, 12]] #[w16, b8] #[nK16]
  checkOnnxConcurrent0Ulp "conv1d_ext_k16_s2" (pbWrapModel 20 gK16) #[[1, 8, 24]] #[x24] [1, 8, 12]

  -- 1l. Pointwise strided k=1, s=3 on [1, 8, 16] -> hout=(16-1)/3+1=6: [1, 8, 6]
  let w1 := pbTensorFp16Raw "w" #[8, 8, 1] (mkDetFp16Words (8 * 8) 24 smallFp16Vals)
  let nK1S3 := pbNode "Conv" "conv_k1_s3" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[1], pbAttrInts "strides" #[3]]
  let gK1S3 := pbGraph "conv1d_k1_s3" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 6]] #[w1] #[nK1S3]
  checkOnnxConcurrent0Ulp "conv1d_ext_k1_s3" (pbWrapModel 20 gK1S3) #[[1, 8, 16]] #[x16] [1, 8, 6]

  -- 1m. Chunked output transpose (hout > 128): Win=400, k=7, s=3 -> hout=(400-7)/3+1=132 > 128
  let d400 ← dimsOfShape! "conv1d_ext_400" [1, 8, 400]
  let x400 := mkSurfacePattern d400 25 smallFp16Vals
  let nChunk := pbNode "Conv" "conv_k7_s3_400" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "strides" #[3]]
  let gChunk := pbGraph "conv1d_k7_s3_400" #[pbVITyped "x" #[1, 8, 400]] #[pbVITyped "y" #[1, 8, 132]] #[w7] #[nChunk]
  checkOnnxConcurrent0Ulp "conv1d_ext_k7_s3_hout132" (pbWrapModel 20 gChunk) #[[1, 8, 400]] #[x400] [1, 8, 132]

private def testConv1DNegative (_ : Unit) : Except String Unit := do
  let d ← dimsOfShape! "conv1d_neg" [1, 8, 16]
  let xSurf := mkSurfacePattern d 12 smallFp16Vals
  let w3 := pbTensorFp16Raw "w" #[8, 8, 3] (mkDetFp16Words (8 * 8 * 3) 13 smallFp16Vals)

  -- Reject dilations=[2]
  let nDil := pbNode "Conv" "conv_dil2" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[2], pbAttrInts "pads" #[1, 1]]
  let gDil := pbGraph "conv1d_dil2" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 14]] #[w3] #[nDil]
  expectOnnxReject "conv1d_dil2" (pbWrapModel 20 gDil) #[xSurf] "1D Conv dilations=[2]"

  -- Reject k=17 (> 16)
  let d20 ← dimsOfShape! "conv1d_neg20" [1, 8, 20]
  let xSurf20 := mkSurfacePattern d20 14 smallFp16Vals
  let w17 := pbTensorFp16Raw "w" #[8, 8, 17] (mkDetFp16Words (8 * 8 * 17) 14 smallFp16Vals)
  let nK17 := pbNode "Conv" "conv_k17" #["x", "w"] #["y"] #[pbAttrInts "kernel_shape" #[17]]
  let gK17 := pbGraph "conv1d_k17" #[pbVITyped "x" #[1, 8, 20]] #[pbVITyped "y" #[1, 8, 4]] #[w17] #[nK17]
  expectOnnxReject "conv1d_k17" (pbWrapModel 20 gK17) #[xSurf20] "1D Conv k=17"

  -- Reject strides=[0]
  let nS0 := pbNode "Conv" "conv_s0" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[0]]
  let gS0 := pbGraph "conv1d_s0" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 14]] #[w3] #[nS0]
  expectOnnxReject "conv1d_s0" (pbWrapModel 20 gS0) #[xSurf] "1D Conv strides=[0]"

  -- Reject k=2, stride=3, pads=[0, 1] (H16 bottom overhang on stride-1 intermediate conv)
  let w2 := pbTensorFp16Raw "w" #[8, 8, 2] (mkDetFp16Words (8 * 8 * 2) 15 smallFp16Vals)
  let nOverhang := pbNode "Conv" "conv_k2_s3_p01" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[2], pbAttrInts "strides" #[3], pbAttrInts "pads" #[0, 1]]
  let gOverhang := pbGraph "conv1d_k2_s3_p01" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 6]] #[w2] #[nOverhang]
  expectOnnxReject "conv1d_k2_s3_p01" (pbWrapModel 20 gOverhang) #[xSurf] "1D Conv k=2 s=3 pads=[0,1] H16 overhang"

  -- Reject auto_pad + explicit pads conflict
  let nBoth := pbNode "Conv" "conv_both" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrString "auto_pad" "SAME_UPPER", pbAttrInts "pads" #[1, 1]]
  let gBoth := pbGraph "conv1d_both" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 16]] #[w3] #[nBoth]
  expectOnnxReject "conv1d_autopad_and_pads" (pbWrapModel 20 gBoth) #[xSurf] "1D Conv auto_pad + pads"

-- ============================================================================
-- 2. Quantized / Palettized 3D Pointwise 1D-Conv (INT8, INT4, PAL4, K=3 reject)
-- ============================================================================

private def testConv1DQuantPal (_ : Unit) : Except String Unit := do
  let d ← dimsOfShape! "conv1d_q" [1, 8, 12]
  let xSurf := mkSurfacePattern d 20 smallFp16Vals
  let conv1Attrs := #[pbAttrInts "kernel_shape" #[1], pbAttrInts "strides" #[1], pbAttrInts "pads" #[0, 0]]
  let biasInit := pbTensorFp16Raw "b" #[16] (mkDetFp16Words 16 21 smallFp16Vals)
  let scaleInit := pbTensorFp16Raw "ws" #[16] (mkDetFp16Words 16 22 quantScaleFp16Vals)

  -- 2a. INT8 pointwise 1D-Conv (per-channel axis=0, with bias)
  let wqInt8 := pbQuantRawTensor "wq" onnxInt8 #[16, 8, 1] (mkDetInt8Bytes (16 * 8) 23)
  let deqInt8 := pbNode "DequantizeLinear" "deq_i8" #["wq", "ws"] #["wd"] #[pbAttrInt "axis" 0]
  let convInt8 := pbNode "Conv" "conv_i8" #["x", "wd", "b"] #["y"] conv1Attrs
  let gInt8 := pbGraph "conv1d_int8" #[pbVITyped "x" #[1, 8, 12]] #[pbVITyped "y" #[1, 16, 12]]
    #[wqInt8, scaleInit, biasInit] #[deqInt8, convInt8]
  checkOnnxConcurrent0Ulp "conv1d_int8_k1" (pbWrapModel 21 gInt8) #[[1, 8, 12]] #[xSurf] [1, 16, 12]
    (checkChain := checkHasQuantConv "conv1d_int8_k1" .int8)

  -- 2b. INT4 pointwise 1D-Conv (per-channel axis=0, non-zero zero-point, with bias)
  let wqInt4 := pbQuantRawTensor "wq" onnxInt4 #[16, 8, 1] (pack4BitNibbles (mkDet4BitNibbles (16 * 8) 24))
  let zpInt4 := pbQuantRawTensor "wzp" onnxInt4 #[16] (pack4BitNibbles (Array.ofFn (n := 16) fun i => ((i.val % 3) + 1).toUInt8))
  let deqInt4 := pbNode "DequantizeLinear" "deq_i4" #["wq", "ws", "wzp"] #["wd"] #[pbAttrInt "axis" 0]
  let convInt4 := pbNode "Conv" "conv_i4" #["x", "wd", "b"] #["y"] conv1Attrs
  let gInt4 := pbGraph "conv1d_int4" #[pbVITyped "x" #[1, 8, 12]] #[pbVITyped "y" #[1, 16, 12]]
    #[wqInt4, scaleInit, zpInt4, biasInit] #[deqInt4, convInt4]
  checkOnnxConcurrent0Ulp "conv1d_int4_k1_zp" (pbWrapModel 21 gInt4) #[[1, 8, 12]] #[xSurf] [1, 16, 12]
    (checkChain := checkHasQuantConv "conv1d_int4_k1_zp" .int4)

  -- 2c. PAL4 pointwise 1D-Conv (Cast UINT4->INT64 + Gather axis=0 + Conv with bias)
  let cbInit := pbTensorFp16Raw "cb" #[16] (mkDetPal4Codebook 25)
  let iqInit := pbQuantRawTensor "iq" onnxUint4 #[16, 8, 1] (pack4BitNibbles (mkDet4BitNibbles (16 * 8) 26))
  let castNd := pbCastToI64 "cast_pal" "iq" "i64"
  let gatherNd := pbNode "Gather" "gather_pal" #["cb", "i64"] #["wp"] #[pbAttrInt "axis" 0]
  let convPal := pbNode "Conv" "conv_pal" #["x", "wp", "b"] #["y"] conv1Attrs
  let gPal := pbGraph "conv1d_pal4" #[pbVITyped "x" #[1, 8, 12]] #[pbVITyped "y" #[1, 16, 12]]
    #[cbInit, iqInit, biasInit] #[castNd, gatherNd, convPal]
  checkOnnxConcurrent0Ulp "conv1d_pal4_k1" (pbWrapModel 21 gPal) #[[1, 8, 12]] #[xSurf] [1, 16, 12]
    (checkChain := checkHasQuantConv "conv1d_pal4_k1" (.pal 4))

  -- 2d. Negative rejection: K=3 quantized 1D-Conv
  let wqK3 := pbQuantRawTensor "wq" onnxInt8 #[16, 8, 3] (mkDetInt8Bytes (16 * 8 * 3) 27)
  let convK3 := pbNode "Conv" "conv_i8_k3" #["x", "wd"] #["y"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[1], pbAttrInts "pads" #[1, 1]]
  let gK3 := pbGraph "conv1d_int8_k3" #[pbVITyped "x" #[1, 8, 12]] #[pbVITyped "y" #[1, 16, 12]]
    #[wqK3, scaleInit] #[deqInt8, convK3]
  expectOnnxReject "conv1d_int8_k3_reject" (pbWrapModel 21 gK3) #[xSurf] "K=3 quantized 1D Conv"

-- ============================================================================
-- 3. Multi-Output Split (opset 18 equal/uneven, opset 13 explicit, 4D/3D/2D, negatives)
-- ============================================================================

private def testSplitMultiOutput (_ : Unit) : Except String Unit := do
  -- 3a. Opset 18 equal split (num_outputs=3) on 4D [1, 12, 2, 4] axis=1 -> 3 x [1, 4, 2, 4]
  let d4 ← dimsOfShape! "split_4d" [1, 12, 2, 4]
  let x4 := mkSurfacePattern d4 30 neNormFp16Vals
  let n4 := pbNode "Split" "split_eq" #["x"] #["y0", "y1", "y2"]
    #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 3]
  let g4 := pbGraph "split_4d_eq3" #[pbVITyped "x" #[1, 12, 2, 4]]
    #[pbVITyped "y0" #[1, 4, 2, 4], pbVITyped "y1" #[1, 4, 2, 4], pbVITyped "y2" #[1, 4, 2, 4]] #[] #[n4]
  checkOnnxConcurrent0UlpMulti "split_op18_4d_eq3" (pbWrapModel 18 g4)
    #[[1, 12, 2, 4]] #[x4] #[[1, 4, 2, 4], [1, 4, 2, 4], [1, 4, 2, 4]]

  -- 3b. Opset 18 uneven ceil-chunking (dim=7, num_outputs=3 -> [3, 3, 1]) on 3D [1, 7, 4] axis=1
  let d3u ← dimsOfShape! "split_3d_u" [1, 7, 4]
  let x3u := mkSurfacePattern d3u 31 neNormFp16Vals
  let n3u := pbNode "Split" "split_u3" #["x"] #["y0", "y1", "y2"]
    #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 3]
  let g3u := pbGraph "split_3d_uneven" #[pbVITyped "x" #[1, 7, 4]]
    #[pbVITyped "y0" #[1, 3, 4], pbVITyped "y1" #[1, 3, 4], pbVITyped "y2" #[1, 1, 4]] #[] #[n3u]
  checkOnnxConcurrent0UlpMulti "split_op18_3d_uneven_7_3" (pbWrapModel 18 g3u)
    #[[1, 7, 4]] #[x3u] #[[1, 3, 4], [1, 3, 4], [1, 1, 4]]

  -- 3c. Opset 18 uneven ceil-chunking on lifted 2D [7, 4] axis=0 -> [3, 4], [3, 4], [1, 4]
  --     (exercises both 2D lifting and [1, 1, 4] -> [1, 4] unlift on output 2!)
  let d2l ← dimsOfShape! "split_2d_l" [7, 4]
  let x2l := mkSurfacePattern d2l 32 neNormFp16Vals
  let n2l := pbNode "Split" "split_2dl" #["x"] #["y0", "y1", "y2"]
    #[pbAttrInt "axis" 0, pbAttrInt "num_outputs" 3]
  let g2l := pbGraph "split_2d_lifted" #[pbVITyped "x" #[7, 4]]
    #[pbVITyped "y0" #[3, 4], pbVITyped "y1" #[3, 4], pbVITyped "y2" #[1, 4]] #[] #[n2l]
  checkOnnxConcurrent0UlpMulti "split_op18_2d_lifted_7_3" (pbWrapModel 18 g2l)
    #[[7, 4]] #[x2l] #[[3, 4], [3, 4], [1, 4]]

  -- 3d. Opset 13 explicit split=[2, 3, 3] on 3D [1, 8, 4] axis=1
  let d3e ← dimsOfShape! "split_3d_e" [1, 8, 4]
  let x3e := mkSurfacePattern d3e 33 neNormFp16Vals
  let spInit := pbI64RawTensor "sp" #[3] #[2, 3, 3]
  let n3e := pbNode "Split" "split_exp" #["x", "sp"] #["y0", "y1", "y2"] #[pbAttrInt "axis" 1]
  let g3e := pbGraph "split_op13_3d" #[pbVITyped "x" #[1, 8, 4]]
    #[pbVITyped "y0" #[1, 2, 4], pbVITyped "y1" #[1, 3, 4], pbVITyped "y2" #[1, 3, 4]] #[spInit] #[n3e]
  checkOnnxConcurrent0UlpMulti "split_op13_3d_233" (pbWrapModel 13 g3e)
    #[[1, 8, 4]] #[x3e] #[[1, 2, 4], [1, 3, 4], [1, 3, 4]]

  -- 3e. Opset 13 explicit split=[2, 3, 3] on 2D [1, 8] axis=-1
  let d2c ← dimsOfShape! "split_2d_1xc" [1, 8]
  let x2c := mkSurfacePattern d2c 34 neNormFp16Vals
  let n2c := pbNode "Split" "split_2dc" #["x", "sp"] #["y0", "y1", "y2"] #[pbAttrInt "axis" (-1)]
  let g2c := pbGraph "split_op13_2d_1xc" #[pbVITyped "x" #[1, 8]]
    #[pbVITyped "y0" #[1, 2], pbVITyped "y1" #[1, 3], pbVITyped "y2" #[1, 3]] #[spInit] #[n2c]
  checkOnnxConcurrent0UlpMulti "split_op13_2d_1xc_negax" (pbWrapModel 13 g2c)
    #[[1, 8]] #[x2c] #[[1, 2], [1, 3], [1, 3]]

private def testSplitNegative (_ : Unit) : Except String Unit := do
  let d3 ← dimsOfShape! "split_neg3" [1, 8, 4]
  let x3 := mkSurfacePattern d3 35 neNormFp16Vals
  let spInit := pbI64RawTensor "sp" #[2] #[4, 4]

  -- Reject opset 12
  let nOp12 := pbNode "Split" "sp12" #["x", "sp"] #["y0", "y1"] #[pbAttrInt "axis" 1]
  let gOp12 := pbGraph "sp12" #[pbVITyped "x" #[1, 8, 4]]
    #[pbVITyped "y0" #[1, 4, 4], pbVITyped "y1" #[1, 4, 4]] #[spInit] #[nOp12]
  expectOnnxReject "split_op12" (pbWrapModel 12 gOp12) #[x3] "Split opset 12"

  -- Reject opset 18 omitting both split and num_outputs
  let nMissing := pbNode "Split" "sp_miss" #["x"] #["y0", "y1"] #[pbAttrInt "axis" 1]
  let gMissing := pbGraph "sp_miss" #[pbVITyped "x" #[1, 8, 4]]
    #[pbVITyped "y0" #[1, 4, 4], pbVITyped "y1" #[1, 4, 4]] #[] #[nMissing]
  expectOnnxReject "split_op18_missing_both" (pbWrapModel 18 gMissing) #[x3]
    "Split opset 18 omitting split and num_outputs"

  -- Reject dim=5, K=4 zero-tail (ceil(5/4)=2 -> chunks [2, 2, 1, 0])
  let d5 ← dimsOfShape! "split_5" [1, 5, 4]
  let x5 := mkSurfacePattern d5 36 neNormFp16Vals
  let nZero := pbNode "Split" "sp_zero" #["x"] #["y0", "y1", "y2", "y3"]
    #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 4]
  let gZero := pbGraph "sp_zero" #[pbVITyped "x" #[1, 5, 4]]
    #[pbVITyped "y0" #[1, 2, 4], pbVITyped "y1" #[1, 2, 4], pbVITyped "y2" #[1, 1, 4], pbVITyped "y3" #[1, 0, 4]]
    #[] #[nZero]
  expectOnnxReject "split_dim5_k4_zero_tail" (pbWrapModel 18 gZero) #[x5] "Split dim=5 K=4 zero-tail"

  -- Reject duplicate output names
  let nDup := pbNode "Split" "sp_dup" #["x"] #["y0", "y0"] #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 2]
  let gDup := pbGraph "sp_dup" #[pbVITyped "x" #[1, 8, 4]]
    #[pbVITyped "y0" #[1, 4, 4]] #[] #[nDup]
  expectOnnxReject "split_dup_outputs" (pbWrapModel 18 gDup) #[x3] "Split duplicate output names"

  -- Reject 4D axis=0 K=2 (violates batch-1)
  let d4 ← dimsOfShape! "split_4d_ax0" [1, 8, 2, 4]
  let x4 := mkSurfacePattern d4 37 neNormFp16Vals
  let nAx0 := pbNode "Split" "sp_ax0" #["x"] #["y0", "y1"] #[pbAttrInt "axis" 0, pbAttrInt "num_outputs" 2]
  let gAx0 := pbGraph "sp_ax0" #[pbVITyped "x" #[1, 8, 2, 4]]
    #[pbVITyped "y0" #[1, 8, 2, 4], pbVITyped "y1" #[1, 8, 2, 4]] #[] #[nAx0]
  expectOnnxReject "split_4d_ax0_k2" (pbWrapModel 18 gAx0) #[x4] "Split 4D axis=0 K=2"

-- ============================================================================
-- 4. Unsqueeze & Squeeze (2D<->3D<->4D, negative/unsorted axes, omitted axes, negatives)
-- ============================================================================

private def testUnsqueezeSqueeze (_ : Unit) : Except String Unit := do
  -- 4a. 2D [1, 8] -> Unsqueeze([2]) -> [1, 8, 1] -> Unsqueeze([-1]) -> [1, 8, 1, 1]
  --     -> Relu -> Squeeze([2, 3]) -> [1, 8]
  let d2a ← dimsOfShape! "usq_2da" [1, 8]
  let x2a := mkSurfacePattern d2a 40 neNormFp16Vals
  let g1 := pbGraph "usq_sq_2d3d4d" #[pbVITyped "x" #[1, 8]] #[pbVITyped "y" #[1, 8]]
    #[pbI64RawTensor "ax2" #[1] #[2], pbI64RawTensor "axm1" #[1] #[-1], pbI64RawTensor "ax23" #[2] #[2, 3]]
    #[pbNode "Unsqueeze" "u1" #["x", "ax2"] #["t3"] #[],
      pbNode "Unsqueeze" "u2" #["t3", "axm1"] #["t4"] #[],
      pbNode "Relu" "r1" #["t4"] #["t4r"] #[],
      pbNode "Squeeze" "s1" #["t4r", "ax23"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "usq_sq_1x8_roundtrip" (pbWrapModel 20 g1) #[[1, 8]] #[x2a] [1, 8]

  -- 4b. Lifted 2D [4, 8] -> Unsqueeze([2, 0]) (unsorted!) -> [1, 4, 1, 8]
  --     -> Neg -> Squeeze([-2]) (negative axis) -> [1, 4, 8]
  let d2b ← dimsOfShape! "usq_2db" [4, 8]
  let x2b := mkSurfacePattern d2b 41 neNormFp16Vals
  let g2 := pbGraph "usq_unsorted_sq_neg" #[pbVITyped "x" #[4, 8]] #[pbVITyped "y" #[1, 4, 8]]
    #[pbI64RawTensor "ax20" #[2] #[2, 0], pbI64RawTensor "axm2" #[1] #[-2]]
    #[pbNode "Unsqueeze" "u_unsorted" #["x", "ax20"] #["t4"] #[],
      pbNode "Neg" "n2" #["t4"] #["t4n"] #[],
      pbNode "Squeeze" "s_neg" #["t4n", "axm2"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "usq_unsorted20_sq_neg2" (pbWrapModel 20 g2) #[[4, 8]] #[x2b] [1, 4, 8]

  -- 4b'. Lifted 2D [4, 1] -> Unsqueeze([3, 0]) (unsorted [3, 0]!) -> [1, 4, 1, 1]
  --      -> Neg -> Squeeze([-1]) (negative axis) -> [1, 4, 1]
  let d2b2 ← dimsOfShape! "usq_2db2" [4, 1]
  let x2b2 := mkSurfacePattern d2b2 46 neNormFp16Vals
  let g2b := pbGraph "usq_unsorted30_sq_neg1" #[pbVITyped "x" #[4, 1]] #[pbVITyped "y" #[1, 4, 1]]
    #[pbI64RawTensor "ax30" #[2] #[3, 0], pbI64RawTensor "axm1" #[1] #[-1]]
    #[pbNode "Unsqueeze" "u_unsorted30" #["x", "ax30"] #["t4"] #[],
      pbNode "Neg" "n2b" #["t4"] #["t4n"] #[],
      pbNode "Squeeze" "s_neg1" #["t4n", "axm1"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "usq_unsorted30_sq_neg1" (pbWrapModel 20 g2b) #[[4, 1]] #[x2b2] [1, 4, 1]

  -- 4c. 4D [1, 1, 4, 8] -> Squeeze() (omitted axes) -> lifted 2D [4, 8] -> Neg
  --     -> Unsqueeze([-3, -4]) -> [1, 1, 4, 8] -> Relu -> Squeeze([1, 0]) -> [4, 8]
  let d4 ← dimsOfShape! "sq_4d" [1, 1, 4, 8]
  let x4 := mkSurfacePattern d4 42 neNormFp16Vals
  let g3 := pbGraph "sq_omitted_usq_neg" #[pbVITyped "x" #[1, 1, 4, 8]] #[pbVITyped "y" #[4, 8]]
    #[pbI64RawTensor "ax_neg" #[2] #[-3, -4], pbI64RawTensor "ax10" #[2] #[1, 0]]
    #[pbNode "Squeeze" "s_omit" #["x"] #["t2"] #[],
      pbNode "Neg" "n3" #["t2"] #["t2n"] #[],
      pbNode "Unsqueeze" "u_neg" #["t2n", "ax_neg"] #["t4"] #[],
      pbNode "Relu" "r3" #["t4"] #["t4r"] #[],
      pbNode "Squeeze" "s_exp" #["t4r", "ax10"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "sq_omitted_and_explicit_4d2d" (pbWrapModel 20 g3) #[[1, 1, 4, 8]] #[x4] [4, 8]

private def testUnsqueezeSqueezeNegative (_ : Unit) : Except String Unit := do
  let d3 ← dimsOfShape! "usq_neg3" [1, 4, 1]
  let x3 := mkSurfacePattern d3 43 neNormFp16Vals
  let d4 ← dimsOfShape! "usq_neg4" [1, 4, 2, 8]
  let x4 := mkSurfacePattern d4 44 neNormFp16Vals
  let d2 ← dimsOfShape! "usq_neg2" [1, 8]
  let x2 := mkSurfacePattern d2 45 neNormFp16Vals

  -- Reject duplicate normalized axes [0, -3] on Squeeze of rank-3 [1, 4, 1]
  let gDupSq := pbGraph "sq_dup_ax" #[pbVITyped "x" #[1, 4, 1]] #[pbVITyped "y" #[4, 1]]
    #[pbI64RawTensor "ax" #[2] #[0, -3]] #[pbNode "Squeeze" "sq" #["x", "ax"] #["y"] #[]]
  expectOnnxReject "sq_dup_axes_0_neg3" (pbWrapModel 20 gDupSq) #[x3] "Squeeze duplicate normalized axes [0, -3]"

  -- Reject duplicate normalized axes [0, -4] on Unsqueeze of rank-2 [1, 8]
  let gDupUsq := pbGraph "usq_dup_ax" #[pbVITyped "x" #[1, 8]] #[pbVITyped "y" #[1, 1, 1, 8]]
    #[pbI64RawTensor "ax" #[2] #[0, -4]] #[pbNode "Unsqueeze" "usq" #["x", "ax"] #["y"] #[]]
  expectOnnxReject "usq_dup_axes_0_neg4" (pbWrapModel 20 gDupUsq) #[x2] "Unsqueeze duplicate normalized axes [0, -4]"

  -- Reject squeezing non-1 dim (axis=1 on [1, 4, 1])
  let gNon1 := pbGraph "sq_non1" #[pbVITyped "x" #[1, 4, 1]] #[pbVITyped "y" #[1, 1]]
    #[pbI64RawTensor "ax" #[1] #[1]] #[pbNode "Squeeze" "sq" #["x", "ax"] #["y"] #[]]
  expectOnnxReject "sq_non_unit_dim" (pbWrapModel 20 gNon1) #[x3] "Squeeze non-unit dim"

  -- Reject Unsqueeze output rank > 4 ([1, 4, 2, 8] + 1 axis -> rank 5)
  let gGt4 := pbGraph "usq_rank5" #[pbVITyped "x" #[1, 4, 2, 8]] #[pbVITyped "y" #[1, 1, 4, 2, 8]]
    #[pbI64RawTensor "ax" #[1] #[0]] #[pbNode "Unsqueeze" "usq" #["x", "ax"] #["y"] #[]]
  expectOnnxReject "usq_rank_gt4" (pbWrapModel 20 gGt4) #[x4] "Unsqueeze rank > 4"

  -- Reject Squeeze output rank < 2 ([1, 8] squeezing axis 0 -> rank 1)
  let gLt2 := pbGraph "sq_rank1" #[pbVITyped "x" #[1, 8]] #[pbVITyped "y" #[8]]
    #[pbI64RawTensor "ax" #[1] #[0]] #[pbNode "Squeeze" "sq" #["x", "ax"] #["y"] #[]]
  expectOnnxReject "sq_rank_lt2" (pbWrapModel 20 gLt2) #[x2] "Squeeze rank < 2"

-- ============================================================================
-- 5. Compact End-to-End Whisper Encoder + Cross-Attention Decoder Block (0-ULP)
-- ============================================================================

/-- Append channels-first 3D LayerNorm on `[1, D, T]`:
    `Unsqueeze([1]) -> [1, 1, D, T] -> Transpose([0,1,3,2]) -> [1, 1, T, D] ->
     LayerNormalization(axis=-1) -> Transpose([0,1,3,2]) -> Squeeze([1])`. -/
private def emitChannelsFirst3DLayerNorm (pfx inName outName : String) (dDim seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let uIn := s!"{pfx}_uin"
  let trIn := s!"{pfx}_trin"
  let lnOut := s!"{pfx}_ln"
  let trOut := s!"{pfx}_trout"
  let gName := s!"{pfx}_gamma"
  let bName := s!"{pfx}_beta"
  let gInit := pbTensorFp16Raw gName #[Int.ofNat dDim] (mkDetFp16Words dDim seed posFp16Vals)
  let bInit := pbTensorFp16Raw bName #[Int.ofNat dDim] (mkDetFp16Words dDim (seed + 1) smallFp16Vals)
  let u1 := pbNode "Unsqueeze" s!"{pfx}_u1" #[inName, "ax1"] #[uIn] #[]
  let tr1 := pbNode "Transpose" s!"{pfx}_tr1" #[uIn] #[trIn] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let ln := pbNode "LayerNormalization" s!"{pfx}_ln_nd" #[trIn, gName, bName] #[lnOut] #[pbAttrInt "axis" (-1)]
  let tr2 := pbNode "Transpose" s!"{pfx}_tr2" #[lnOut] #[trOut] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let s1 := pbNode "Squeeze" s!"{pfx}_s1" #[trOut, "ax1"] #[outName] #[]
  (inits ++ #[gInit, bInit], nodes ++ #[u1, tr1, ln, tr2, s1])

/-- Append an FP16 pointwise 1D-`Conv(k=1, s=1, pad=[0,0])` with bias (`[1, cin, T] -> [1, cout, T]`). -/
private def emitFp16Conv1DK1 (pfx inName outName : String) (cout cin seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let wName := s!"{pfx}_w"
  let bName := s!"{pfx}_b"
  let wInit := pbTensorFp16Raw wName #[Int.ofNat cout, Int.ofNat cin, 1] (mkDetFp16Words (cout * cin) seed smallFp16Vals)
  let bInit := pbTensorFp16Raw bName #[Int.ofNat cout] (mkDetFp16Words cout (seed + 1) smallFp16Vals)
  let nd := pbNode "Conv" s!"{pfx}_conv" #[inName, wName, bName] #[outName]
    #[pbAttrInts "kernel_shape" #[1], pbAttrInts "strides" #[1], pbAttrInts "pads" #[0, 0]]
  (inits ++ #[wInit, bInit], nodes.push nd)

/-- Append an INT4 quantized pointwise 1D-`Conv(k=1)` with bias (`[1, cin, T] -> [1, cout, T]`). -/
private def emitInt4Conv1DK1 (pfx inName outName : String) (cout cin seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let wqName := s!"{pfx}_wq"
  let wsName := s!"{pfx}_ws"
  let wdName := s!"{pfx}_wd"
  let bName := s!"{pfx}_b"
  let wqInit := pbQuantRawTensor wqName onnxInt4 #[Int.ofNat cout, Int.ofNat cin, 1]
    (pack4BitNibbles (mkDet4BitNibbles (cout * cin) seed))
  let wsInit := pbTensorFp16Raw wsName #[Int.ofNat cout] (mkDetFp16Words cout (seed + 1) quantScaleFp16Vals)
  let bInit := pbTensorFp16Raw bName #[Int.ofNat cout] (mkDetFp16Words cout (seed + 2) smallFp16Vals)
  let deqNd := pbNode "DequantizeLinear" s!"{pfx}_deq" #[wqName, wsName] #[wdName] #[pbAttrInt "axis" 0]
  let convNd := pbNode "Conv" s!"{pfx}_conv" #[inName, wdName, bName] #[outName]
    #[pbAttrInts "kernel_shape" #[1], pbAttrInts "strides" #[1], pbAttrInts "pads" #[0, 0]]
  (inits ++ #[wqInit, wsInit, bInit], nodes ++ #[deqNd, convNd])

/-- Build a compact end-to-end Whisper Encoder + Cross-Attention Decoder Block (opset 21):
    - `D = 16`, `H = 4`, `head_dim = 4`, `F = 32`, `T_mel = 32`, `T_enc = 16`, `T_dec = 8`
    - 3 runtime inputs: `mel [1, 16, 32]`, `dec_in [1, 16, 8]`, `dec_mask [1, 1, 8, 8]`
    - 2 outputs: `enc_out [1, 16, 16]`, `dec_out [1, 16, 8]`
    - Exercises: Whisper 1D `Conv(k=3,s=1)` + `Gelu` → 1D `Conv(k=3,s=2)` + `Gelu` → `LayerNorm` →
      QKV `Split(num_outputs=3)` → `Unsqueeze`/`Reshape` → bidirectional encoder self-attention →
      `Gelu` FFN → decoder causal self-attention (QKV `Split` + additive causal mask) →
      encoder-decoder cross-attention (KV `Split(num_outputs=2)`) → decoder `Gelu` FFN, including
      native INT4 quantized pointwise 1D-`Conv` projections. -/
private def buildWhisperEncDecBlockOnnx : ByteArray := Id.run do
  let mut inits : Array ProtoBuilder := #[
    pbI64RawTensor "ax1" #[1] #[1],
    pbI64RawTensor "ax2" #[1] #[2],
    pbI64RawTensor "sh_enc_h" #[4] #[1, 4, 4, 16],
    pbI64RawTensor "sh_dec_h" #[4] #[1, 4, 4, 8],
    pbI64RawTensor "sh_enc_3d" #[3] #[1, 16, 16],
    pbI64RawTensor "sh_dec_3d" #[3] #[1, 16, 8],
    pbTensorFp16Raw "attn_scale" #[1] #[0x3800] -- 1 / sqrt(4) = 0.5
  ]
  let mut nodes : Array ProtoBuilder := #[]

  -- 1. Whisper Audio Frontend: Conv1D(k=3, s=1, pad=[1,1]) + Gelu -> Conv1D(k=3, s=2, pad=[1,1]) + Gelu
  let wc1 := pbTensorFp16Raw "wc1" #[16, 16, 3] (mkDetFp16Words (16 * 16 * 3) 50 smallFp16Vals)
  let bc1 := pbTensorFp16Raw "bc1" #[16] (mkDetFp16Words 16 51 smallFp16Vals)
  let wc2 := pbTensorFp16Raw "wc2" #[16, 16, 3] (mkDetFp16Words (16 * 16 * 3) 52 smallFp16Vals)
  let bc2 := pbTensorFp16Raw "bc2" #[16] (mkDetFp16Words 16 53 smallFp16Vals)
  inits := inits ++ #[wc1, bc1, wc2, bc2]
  nodes := nodes ++ #[
    pbNode "Conv" "fe_conv1" #["mel", "wc1", "bc1"] #["fe1"]
      #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[1], pbAttrInts "pads" #[1, 1]],
    pbNode "Gelu" "fe_gelu1" #["fe1"] #["fe1_g"] #[],
    pbNode "Conv" "fe_conv2" #["fe1_g", "wc2", "bc2"] #["fe2"]
      #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[2], pbAttrInts "pads" #[1, 1]],
    pbNode "Gelu" "fe_gelu2" #["fe2"] #["enc_in"] #[]
  ]

  -- 2. Encoder Block: LayerNorm -> QKV Conv1D(16->48) -> Split(axis=1, num_outputs=3) ->
  --    Unsqueeze/Reshape -> bidirectional self-attention -> out-proj -> residual -> Gelu FFN -> residual
  let (i1, n1) := emitChannelsFirst3DLayerNorm "enc_ln1" "enc_in" "enc_n1" 16 54 inits nodes
  inits := i1; nodes := n1
  let (i2, n2) := emitInt4Conv1DK1 "enc_qkv" "enc_n1" "enc_qkv_cat" 48 16 56 inits nodes
  inits := i2; nodes := n2
  nodes := nodes ++ #[
    pbNode "Split" "enc_qkv_split" #["enc_qkv_cat"] #["enc_q", "enc_k", "enc_v"]
      #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 3],
    -- Unsqueeze + Reshape to multi-head [1, 4, 4, 16]
    pbNode "Unsqueeze" "enc_q_usq" #["enc_q", "ax2"] #["enc_q4"] #[],
    pbNode "Reshape" "enc_q_rsh" #["enc_q4", "sh_enc_h"] #["enc_qh"] #[],
    pbNode "Reshape" "enc_k_rsh" #["enc_k", "sh_enc_h"] #["enc_kh"] #[],
    pbNode "Reshape" "enc_v_rsh" #["enc_v", "sh_enc_h"] #["enc_vh"] #[],
    pbNode "Transpose" "enc_q_tr" #["enc_qh"] #["enc_qt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Transpose" "enc_v_tr" #["enc_vh"] #["enc_vt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "MatMul" "enc_mm_qk" #["enc_qt", "enc_kh"] #["enc_qk"] #[],
    pbNode "Mul" "enc_sc_qk" #["enc_qk", "attn_scale"] #["enc_qks"] #[],
    pbNode "Softmax" "enc_sm" #["enc_qks"] #["enc_probs"] #[pbAttrInt "axis" (-1)],
    pbNode "MatMul" "enc_mm_av" #["enc_probs", "enc_vt"] #["enc_avt"] #[],
    pbNode "Transpose" "enc_av_tr" #["enc_avt"] #["enc_avh"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Reshape" "enc_av_rsh" #["enc_avh", "sh_enc_3d"] #["enc_av"] #[]
  ]
  let (i3, n3) := emitFp16Conv1DK1 "enc_o" "enc_av" "enc_attn" 16 16 59 inits nodes
  inits := i3; nodes := n3
  nodes := nodes.push (pbNode "Add" "enc_res1" #["enc_in", "enc_attn"] #["enc_x1"] #[])

  let (i4, n4) := emitChannelsFirst3DLayerNorm "enc_ln2" "enc_x1" "enc_n2" 16 61 inits nodes
  inits := i4; nodes := n4
  let (i5, n5) := emitFp16Conv1DK1 "enc_fc1" "enc_n2" "enc_f1" 32 16 63 inits nodes
  inits := i5; nodes := n5
  nodes := nodes.push (pbNode "Gelu" "enc_ffn_gelu" #["enc_f1"] #["enc_f1g"] #[])
  let (i6, n6) := emitFp16Conv1DK1 "enc_fc2" "enc_f1g" "enc_ffn" 16 32 65 inits nodes
  inits := i6; nodes := n6
  nodes := nodes.push (pbNode "Add" "enc_res2" #["enc_x1", "enc_ffn"] #["enc_out"] #[])

  -- 3. Decoder Block: Causal Self-Attention -> Cross-Attention (over enc_out) -> Gelu FFN
  let (i7, n7) := emitChannelsFirst3DLayerNorm "dec_ln1" "dec_in" "dec_n1" 16 67 inits nodes
  inits := i7; nodes := n7
  let (i8, n8) := emitFp16Conv1DK1 "dec_qkv" "dec_n1" "dec_qkv_cat" 48 16 69 inits nodes
  inits := i8; nodes := n8
  nodes := nodes ++ #[
    pbNode "Split" "dec_qkv_split" #["dec_qkv_cat"] #["dec_q", "dec_k", "dec_v"]
      #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 3],
    pbNode "Reshape" "dec_q_rsh" #["dec_q", "sh_dec_h"] #["dec_qh"] #[],
    pbNode "Reshape" "dec_k_rsh" #["dec_k", "sh_dec_h"] #["dec_kh"] #[],
    pbNode "Reshape" "dec_v_rsh" #["dec_v", "sh_dec_h"] #["dec_vh"] #[],
    pbNode "Transpose" "dec_q_tr" #["dec_qh"] #["dec_qt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Transpose" "dec_v_tr" #["dec_vh"] #["dec_vt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "MatMul" "dec_mm_qk" #["dec_qt", "dec_kh"] #["dec_qk"] #[],
    pbNode "Mul" "dec_sc_qk" #["dec_qk", "attn_scale"] #["dec_qks"] #[],
    pbNode "Add" "dec_add_mask" #["dec_qks", "dec_mask"] #["dec_qkm"] #[],
    pbNode "Softmax" "dec_sm" #["dec_qkm"] #["dec_probs"] #[pbAttrInt "axis" (-1)],
    pbNode "MatMul" "dec_mm_av" #["dec_probs", "dec_vt"] #["dec_avt"] #[],
    pbNode "Transpose" "dec_av_tr" #["dec_avt"] #["dec_avh"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Reshape" "dec_av_rsh" #["dec_avh", "sh_dec_3d"] #["dec_av"] #[]
  ]
  let (i9, n9) := emitFp16Conv1DK1 "dec_o" "dec_av" "dec_sa" 16 16 71 inits nodes
  inits := i9; nodes := n9
  nodes := nodes.push (pbNode "Add" "dec_res1" #["dec_in", "dec_sa"] #["dec_x1"] #[])

  -- Cross-attention: Q from dec_x1 [1, 16, 8], KV from enc_out [1, 16, 16] via Split(num_outputs=2)
  let (i10, n10) := emitChannelsFirst3DLayerNorm "dec_ln2" "dec_x1" "dec_n2" 16 73 inits nodes
  inits := i10; nodes := n10
  let (i11, n11) := emitFp16Conv1DK1 "xa_q" "dec_n2" "xa_q3" 16 16 75 inits nodes
  inits := i11; nodes := n11
  let (i12, n12) := emitInt4Conv1DK1 "xa_kv" "enc_out" "xa_kv_cat" 32 16 77 inits nodes
  inits := i12; nodes := n12
  nodes := nodes ++ #[
    pbNode "Split" "xa_kv_split" #["xa_kv_cat"] #["xa_k3", "xa_v3"]
      #[pbAttrInt "axis" 1, pbAttrInt "num_outputs" 2],
    pbNode "Reshape" "xa_q_rsh" #["xa_q3", "sh_dec_h"] #["xa_qh"] #[],
    pbNode "Reshape" "xa_k_rsh" #["xa_k3", "sh_enc_h"] #["xa_kh"] #[],
    pbNode "Reshape" "xa_v_rsh" #["xa_v3", "sh_enc_h"] #["xa_vh"] #[],
    pbNode "Transpose" "xa_q_tr" #["xa_qh"] #["xa_qt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Transpose" "xa_v_tr" #["xa_vh"] #["xa_vt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "MatMul" "xa_mm_qk" #["xa_qt", "xa_kh"] #["xa_qk"] #[],
    pbNode "Mul" "xa_sc_qk" #["xa_qk", "attn_scale"] #["xa_qks"] #[],
    pbNode "Softmax" "xa_sm" #["xa_qks"] #["xa_probs"] #[pbAttrInt "axis" (-1)],
    pbNode "MatMul" "xa_mm_av" #["xa_probs", "xa_vt"] #["xa_avt"] #[],
    pbNode "Transpose" "xa_av_tr" #["xa_avt"] #["xa_avh"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Reshape" "xa_av_rsh" #["xa_avh", "sh_dec_3d"] #["xa_av"] #[]
  ]
  let (i13, n13) := emitFp16Conv1DK1 "xa_o" "xa_av" "dec_xa" 16 16 80 inits nodes
  inits := i13; nodes := n13
  nodes := nodes.push (pbNode "Add" "dec_res2" #["dec_x1", "dec_xa"] #["dec_x2"] #[])

  -- Decoder Gelu FFN + Squeeze/Unsqueeze identity check on final output
  let (i14, n14) := emitChannelsFirst3DLayerNorm "dec_ln3" "dec_x2" "dec_n3" 16 82 inits nodes
  inits := i14; nodes := n14
  let (i15, n15) := emitFp16Conv1DK1 "dec_fc1" "dec_n3" "dec_f1" 32 16 84 inits nodes
  inits := i15; nodes := n15
  nodes := nodes.push (pbNode "Gelu" "dec_ffn_gelu" #["dec_f1"] #["dec_f1g"] #[])
  let (i16, n16) := emitFp16Conv1DK1 "dec_fc2" "dec_f1g" "dec_ffn" 16 32 86 inits nodes
  inits := i16; nodes := n16
  nodes := nodes ++ #[
    pbNode "Add" "dec_res3" #["dec_x2", "dec_ffn"] #["dec_pre"] #[],
    pbNode "Unsqueeze" "dec_out_usq" #["dec_pre", "ax2"] #["dec_pre4"] #[],
    pbNode "Squeeze" "dec_out_sq" #["dec_pre4", "ax2"] #["dec_out"] #[]
  ]

  let g := pbGraph "whisper_enc_dec_block"
    #[pbVITyped "mel" #[1, 16, 32],
      pbVITyped "dec_in" #[1, 16, 8],
      pbVITyped "dec_mask" #[1, 1, 8, 8]]
    #[pbVITyped "enc_out" #[1, 16, 16],
      pbVITyped "dec_out" #[1, 16, 8]]
    inits nodes
  pbWrapModel 21 g

private def testWhisperEncDecBlock (_ : Unit) : Except String Unit := do
  let raw := buildWhisperEncDecBlockOnnx
  let shMel : List Nat := [1, 16, 32]
  let shDec : List Nat := [1, 16, 8]
  let shMask : List Nat := [1, 1, 8, 8]
  let shEncOut : List Nat := [1, 16, 16]
  let dMel ← dimsOfShape! "whisper_mel" shMel
  let dDec ← dimsOfShape! "whisper_dec" shDec
  let dMask ← dimsOfShape! "whisper_mask" shMask
  let maskSurf : Machine.Surface UInt16 :=
    surfaceOf dMask fun _ r col =>
      if col.val <= r.val then 0x0000 else 0xc800
  let inSurfs := #[
    mkSurfacePattern dMel 90 smallFp16Vals,
    mkSurfacePattern dDec 91 smallFp16Vals,
    maskSurf
  ]
  checkOnnxConcurrent0UlpMulti "whisper_enc_dec_block" raw
    #[shMel, shDec, shMask] inSurfs #[shEncOut, shDec]
    (checkChain := checkHasQuantConv "whisper_enc_dec_block" .int4)
    (memoized := true)

-- ============================================================================
-- 6. Constant Pad (opset >= 11: 4D H/C/W/multi-axis, 3D T/C, -0.0/""/zero-pad, & negatives)
-- ============================================================================

private def testPadPositive (_ : Unit) : Except String Unit := do
  -- 6a. 4D H-pad: [1, 4, 2, 4] pads=[0,0,1,0, 0,0,2,0] -> [1, 4, 5, 4]
  let d4 ← dimsOfShape! "pad_4d_h" [1, 4, 2, 4]
  let x4 := mkSurfacePattern d4 201 neNormFp16Vals
  let gH := pbGraph "pad_4d_h" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 5, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 2, 0]]
    #[pbNode "Pad" "pad_h" #["x", "pads"] #["y"] #[pbAttrString "mode" "constant"]]
  checkOnnxConcurrent0Ulp "pad_4d_h" (pbWrapModel 11 gH) #[[1, 4, 2, 4]] #[x4] [1, 4, 5, 4]

  -- 6b. 4D C-pad: [1, 4, 2, 4] pads=[0,2,0,0, 0,3,0,0] -> [1, 9, 2, 4]
  let gC := pbGraph "pad_4d_c" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 9, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 2, 0, 0, 0, 3, 0, 0]]
    #[pbNode "Pad" "pad_c" #["x", "pads"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_4d_c" (pbWrapModel 13 gC) #[[1, 4, 2, 4]] #[x4] [1, 9, 2, 4]

  -- 6c. 4D aligned W-pad (left only): pW0=32, w=16, pW1=0 -> [1, 4, 2, 48]
  let dW16 ← dimsOfShape! "pad_4d_w_left" [1, 4, 2, 16]
  let xW16 := mkSurfacePattern dW16 202 neNormFp16Vals
  let gWL := pbGraph "pad_4d_w_left" #[pbVITyped "x" #[1, 4, 2, 16]] #[pbVITyped "y" #[1, 4, 2, 48]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 32, 0, 0, 0, 0]]
    #[pbNode "Pad" "pad_wl" #["x", "pads"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_4d_w_left32" (pbWrapModel 13 gWL) #[[1, 4, 2, 16]] #[xW16] [1, 4, 2, 48]

  -- 6d. 4D aligned W-pad (both sides): pW0=32, w=32, pW1=32 -> [1, 4, 2, 96]
  let dW32 ← dimsOfShape! "pad_4d_w_both" [1, 4, 2, 32]
  let xW32 := mkSurfacePattern dW32 203 neNormFp16Vals
  let gWB := pbGraph "pad_4d_w_both" #[pbVITyped "x" #[1, 4, 2, 32]] #[pbVITyped "y" #[1, 4, 2, 96]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 32, 0, 0, 0, 32]]
    #[pbNode "Pad" "pad_wb" #["x", "pads"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_4d_w_both32" (pbWrapModel 13 gWB) #[[1, 4, 2, 32]] #[xW32] [1, 4, 2, 96]

  -- 6e. 4D multi-axis C+H+W pad with non-zero scalar constant_value = -1.5 (0xbe00, shape [])
  let gMulti := pbGraph "pad_4d_chw_cv" #[pbVITyped "x" #[1, 4, 2, 32]] #[pbVITyped "y" #[1, 7, 5, 96]]
    #[pbI64RawTensor "pads" #[8] #[0, 2, 1, 32, 0, 1, 2, 32],
      pbTensorFp16Raw "cv" #[] #[0xbe00]]
    #[pbNode "Pad" "pad_chw" #["x", "pads", "cv"] #["y"] #[pbAttrString "mode" "constant"]]
  checkOnnxConcurrent0Ulp "pad_4d_chw_neg1p5" (pbWrapModel 18 gMulti) #[[1, 4, 2, 32]] #[xW32] [1, 7, 5, 96]

  -- 6f. -0.0 (0x8000, shape [1]) canonicalized constant_value
  let gNegZero := pbGraph "pad_4d_negzero" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 1, 0],
      pbTensorFp16Raw "cv" #[1] #[0x8000]]
    #[pbNode "Pad" "pad_nz" #["x", "pads", "cv"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_4d_negzero_cv" (pbWrapModel 13 gNegZero) #[[1, 4, 2, 4]] #[x4] [1, 4, 4, 4]

  -- 6g. Optional empty "" 3rd input (defaults to +0.0)
  let gOptEmpty := pbGraph "pad_4d_empty3" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 7, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 1, 0, 0, 0, 2, 0, 0]]
    #[pbNode "Pad" "pad_e3" #["x", "pads", ""] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_4d_empty_cv" (pbWrapModel 13 gOptEmpty) #[[1, 4, 2, 4]] #[x4] [1, 7, 2, 4]

  -- 6h. 3D [1, 8, 32] T-pad & C-pad
  let d3 ← dimsOfShape! "pad_3d" [1, 8, 32]
  let x3 := mkSurfacePattern d3 204 neNormFp16Vals
  let g3T := pbGraph "pad_3d_t" #[pbVITyped "x" #[1, 8, 32]] #[pbVITyped "y" #[1, 8, 96]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 32, 0, 0, 32]]
    #[pbNode "Pad" "pad_3t" #["x", "pads"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_3d_t32" (pbWrapModel 13 g3T) #[[1, 8, 32]] #[x3] [1, 8, 96]

  let g3C := pbGraph "pad_3d_c" #[pbVITyped "x" #[1, 8, 32]] #[pbVITyped "y" #[1, 13, 32]]
    #[pbI64RawTensor "pads" #[6] #[0, 2, 0, 0, 3, 0],
      pbTensorFp16Raw "cv" #[1] #[0x3c00]]
    #[pbNode "Pad" "pad_3c" #["x", "pads", "cv"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_3d_c23_cv1" (pbWrapModel 13 g3C) #[[1, 8, 32]] #[x3] [1, 13, 32]

  -- 6i. All-zero Pad(0) composed with Relu (zero extra tasks for Pad(0))
  let gZeroRelu := pbGraph "pad_zero_relu" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 0, 0, 0, 0, 0]]
    #[pbNode "Pad" "pad0" #["x", "pads"] #["p"] #[],
      pbNode "Relu" "r0" #["p"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "pad_zero_relu" (pbWrapModel 13 gZeroRelu) #[[1, 4, 2, 4]] #[x4] [1, 4, 2, 4]
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        if vc.prog.graph.nodes.size != 1 then
          throw s!"pad_zero_relu/{tgt.name}: expected 1 node (zero tasks for Pad(0)), got {vc.prog.graph.nodes.size}"
      | .spatialTile _ =>
        throw s!"pad_zero_relu/{tgt.name}: unexpected spatialTile chain")

  -- 6j. End-of-graph Relu -> Pad(0) (zero extra tasks for trailing Pad(0))
  let gReluZero := pbGraph "relu_pad_zero" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 0, 0, 0, 0, 0]]
    #[pbNode "Relu" "r0" #["x"] #["r"] #[],
      pbNode "Pad" "pad0" #["r", "pads"] #["y"] #[]]
  checkOnnxConcurrent0Ulp "relu_pad_zero" (pbWrapModel 13 gReluZero) #[[1, 4, 2, 4]] #[x4] [1, 4, 2, 4]
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        if vc.prog.graph.nodes.size != 1 then
          throw s!"relu_pad_zero/{tgt.name}: expected 1 node (zero tasks for trailing Pad(0)), got {vc.prog.graph.nodes.size}"
      | .spatialTile _ =>
        throw s!"relu_pad_zero/{tgt.name}: unexpected spatialTile chain")

private def testPadNegative (_ : Unit) : Except String Unit := do
  let d4 ← dimsOfShape! "pad_neg_4" [1, 4, 2, 4]
  let x4 := mkSurfacePattern d4 210 neNormFp16Vals
  let dW16 ← dimsOfShape! "pad_neg_w16" [1, 4, 2, 16]
  let xW16 := mkSurfacePattern dW16 211 neNormFp16Vals

  -- Reject opset 10 (< 11)
  let gOp10 := pbGraph "pad_op10" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 1, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[]]
  expectOnnxReject "pad_op10" (pbWrapModel 10 gOp10) #[x4] "opset 10 Pad"

  -- Reject mode = "reflect"
  let gReflect := pbGraph "pad_reflect" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 1, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  expectOnnxReject "pad_reflect" (pbWrapModel 13 gReflect) #[x4] "Pad mode=reflect"

  -- Reject negative pad (-1)
  let gNeg := pbGraph "pad_neg" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, -1, 0, 0, 0, 1, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[]]
  expectOnnxReject "pad_neg_val" (pbWrapModel 13 gNeg) #[x4] "Pad negative value"

  -- Reject batch pad (pN0 = 1)
  let gBatch := pbGraph "pad_batch" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[2, 4, 2, 4]]
    #[pbI64RawTensor "pads" #[8] #[1, 0, 0, 0, 0, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[]]
  expectOnnxReject "pad_batch_n0" (pbWrapModel 13 gBatch) #[x4] "Pad batch pN0=1"

  -- Reject unaligned W-pad (pW0 = 1)
  let gUnalignL := pbGraph "pad_w_unalign_l" #[pbVITyped "x" #[1, 4, 2, 16]] #[pbVITyped "y" #[1, 4, 2, 17]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 1, 0, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[]]
  expectOnnxReject "pad_w_unalign_l1" (pbWrapModel 13 gUnalignL) #[xW16] "Pad unaligned pW0=1"

  -- Reject unaligned W-pad right start offset (pW0 = 32, w = 16, pW1 = 16 -> 32 + 16 = 48 % 32 != 0)
  let gUnalignR := pbGraph "pad_w_unalign_r" #[pbVITyped "x" #[1, 4, 2, 16]] #[pbVITyped "y" #[1, 4, 2, 64]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 32, 0, 0, 0, 16]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[]]
  expectOnnxReject "pad_w_unalign_r" (pbWrapModel 13 gUnalignR) #[xW16] "Pad unaligned pW0+w=48"

  -- Reject 4-input opset-18 axes
  let gAxes := pbGraph "pad_axes4" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[2] #[1, 1], pbI64RawTensor "axes" #[1] #[2]]
    #[pbNode "Pad" "p" #["x", "pads", "", "axes"] #["y"] #[]]
  expectOnnxReject "pad_op18_axes" (pbWrapModel 18 gAxes) #[x4] "Pad 4-input opset-18 axes"

  -- Reject runtime constant_value (graph input rather than static initializer)
  let dCv ← dimsOfShape! "pad_rt_cv" [1, 1, 1, 1]
  let cvSurf := mkSurfacePattern dCv 212 neNormFp16Vals
  let gRtCv := pbGraph "pad_rt_cv"
    #[pbVITyped "x" #[1, 4, 2, 4], pbVITyped "cv" #[1, 1, 1, 1]]
    #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 1, 0]]
    #[pbNode "Pad" "p" #["x", "pads", "cv"] #["y"] #[]]
  expectOnnxRejectWith "pad_runtime_cv" (pbWrapModel 13 gRtCv) #[x4, cvSurf]
    "Pad runtime constant_value" "must be a static FP16 initializer"

  -- Reject NaN constant_value (0x7e00)
  let gNanCv := pbGraph "pad_nan_cv" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 1, 0],
      pbTensorFp16Raw "cv" #[1] #[0x7e00]]
    #[pbNode "Pad" "p" #["x", "pads", "cv"] #["y"] #[]]
  expectOnnxReject "pad_nan_cv" (pbWrapModel 13 gNanCv) #[x4] "Pad NaN constant_value"

public def runOnnxConv1DSplitTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx-conv1d-split: FP16 1D-Conv (k=3 s=1/2, causal depthwise, SAME_UPPER/LOWER/VALID) 0-ULP" testConv1DFp16,
    fun () => runCheck "onnx-conv1d-split: FP16 Extended 1D-Conv (k=9, s=3, k=7 s=3, dw k=9, k=16 s=2, k=1 s=3, hout=132>128) 0-ULP" testConv1DExtended,
    fun () => runCheck "onnx-conv1d-split: FP16 1D-Conv negative (dilations=2, k=17, stride=0, k=2 s=3 p=[0,1] overhang, auto_pad+pads reject)" testConv1DNegative,
    fun () => runCheck "onnx-conv1d-split: Quantized/Palettized 1D-Conv K=1 (INT8, INT4+zp, PAL4) 0-ULP + K=3 reject" testConv1DQuantPal,
    fun () => runCheck "onnx-conv1d-split: Multi-output Split (opset 18 equal/uneven 4D/3D/2D-lifted, opset 13 explicit) 0-ULP" testSplitMultiOutput,
    fun () => runCheck "onnx-conv1d-split: Split negative (opset 12, missing split/num_outputs, zero-tail, dup outs, 4D ax=0)" testSplitNegative,
    fun () => runCheck "onnx-conv1d-split: Unsqueeze & Squeeze (2D<->3D<->4D, negative/unsorted axes, omitted/explicit) 0-ULP" testUnsqueezeSqueeze,
    fun () => runCheck "onnx-conv1d-split: Unsqueeze & Squeeze negative (dup axes, non-unit dim, rank >4 / <2)" testUnsqueezeSqueezeNegative,
    fun () => runCheck "onnx-conv1d-split: Compact Encoder + Cross-Attention Decoder Block (1D-Conv+Split+Unsqueeze/Squeeze+INT4) 0-ULP" testWhisperEncDecBlock,
    fun () => runCheck "onnx-conv1d-split: Constant Pad opset 11/13/18 (4D H/C/W/multi-axis, -0.0/''/3D T+C, Pad(0)->Relu) 0-ULP" testPadPositive,
    fun () => runCheck "onnx-conv1d-split: Constant Pad negative (opset 10, reflect, -1, batch, unaligned W, axes, runtime/NaN cv)" testPadNegative
  ]

end OnnxConv1DSplitTests
