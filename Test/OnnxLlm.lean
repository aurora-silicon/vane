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
# Verified ONNX LLM Foundations E2E Tests (`Test.OnnxLlm`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes` across `h16` and `h17`:

1. `Neg` (opset ≥ 6): 4D `[1, 16, 2, 8]`, 3D `[2, 4, 8]`, 2D `[1, 16]`, lifted 2D `[4, 8]`,
   edge FP16 values (`+0.0`, `-0.0`, subnormals, normals, `±inf`), plus negative attribute/arity
   rejections.
2. `RMSNormalization` (opset 23): 4D `axis = 1` & `axis = -1`, 3D `axis = -1` (FP16 initializer
   and runtime `[1, 8]` `Scale` parameter bridge), 2D `[1, 16]` & `[4, 8]`, default `eps = 1e-5`
   and explicit `eps = 0.0`, plus negative rejections (opset 22, `stash_type = 0`, 3-input bias,
   mismatched `Scale` shape, negative & NaN `epsilon`).
3. `> 3` runtime inputs + multi-output: 6 runtime inputs (`x, cos, sin, mask, k_cache, v_cache`)
   and 3 outputs (`y, k_new, v_new`) compiled end-to-end via both single-stage (`from:packed`
   runtime input packing + 3-output packing) and partitioned 2-stage chains, checked 0-ULP vs
   `evalOnnxBytes`.
4. Compact 1-block quantized LLM decoder — BOTH prefill (`W = 4`) AND decode (`W = 1` with 4D
   `M = 1` batched `MatMul` attention): channels-first `RMSNormalization` + RoPE (`Slice + Neg +
   Concat + Mul + Add`) + KV cache append (`Concat`) + 2:1 GQA KV repeat (`Slice + Concat`) +
   4D batched `MatMul` attention + additive causal mask + `Softmax` + SwiGLU (`INT4`
   `DequantizeLinear → Conv` + `Sigmoid` + `Mul` + `PAL4` `Cast → Gather → Conv` + `INT4` down) +
   residual, returning `[y, k_new, v_new]`, verified 0-ULP on `h16` and `h17`.
-/

namespace OnnxLlmTests

-- ============================================================================
-- Local Protobuf Helpers (Quantized / Palettized / Edge FP16)
-- ============================================================================

private def toIntDims (sh : List Nat) : Array Int :=
  sh.toArray.map Int.ofNat

private def pack4BitNibbles (nibbles : Array UInt8) : ByteArray := Id.run do
  let nBytes := (nibbles.size + 1) / 2
  let mut out := ByteArray.emptyWithCapacity nBytes
  for i in [:nBytes] do
    let lo := (nibbles.getD (2 * i) 0) &&& 0x0f
    let hi := (nibbles.getD (2 * i + 1) 0) &&& 0x0f
    out := out.push (lo ||| (hi <<< 4))
  return out

private def pbQuantRawTensor (name : String) (dataType : Nat) (dims : Array Int)
    (raw : ByteArray) : ProtoBuilder :=
  let b0 := dims.foldl (fun b d => b.writeInt64 1 d) ProtoBuilder.empty
  let b1 := b0.writeInt64 2 (Int.ofNat dataType)
  let b2 := b1.writeString 8 name
  b2.writeBytes 9 raw

private def mkDet4BitNibbles (n : Nat) (seed : Nat) : Array UInt8 :=
  Array.ofFn (n := n) fun i =>
    ((i.val * 5 + seed * 3 + 1) % 16).toUInt8

private def pbCastToI64 (name inName outName : String) : ProtoBuilder :=
  pbNode "Cast" name #[inName] #[outName] #[pbAttrInt "to" 7]

private def quantScaleFp16Vals : Array UInt16 := #[
  0x2400, -- 2^-6 = 0.015625
  0x2800, -- 2^-5 = 0.03125
  0x2a00, -- 3 * 2^-6 = 0.046875
  0x2c00, -- 2^-4 = 0.0625
  0x2e00, -- 3 * 2^-5 = 0.09375
  0x3000  -- 2^-3 = 0.125
]

private def mkDetPal4Codebook (seed : Nat) : Array UInt16 :=
  Array.ofFn (n := 16) fun i =>
    smallFp16Vals.getD ((i.val * 3 + seed) % smallFp16Vals.size) 0x3000

/-- Edge FP16 values covering `+0.0`, `-0.0`, subnormals, normals, and `±inf` (no NaNs). -/
private def negEdgeFp16Vals : Array UInt16 := #[
  0x0000, -- +0.0
  0x8000, -- -0.0
  0x0001, -- smallest positive subnormal
  0x8001, -- smallest negative subnormal
  0x03ff, -- largest positive subnormal
  0x83ff, -- largest negative subnormal
  0x0400, -- smallest positive normal
  0x8400, -- smallest negative normal
  0x3c00, -- +1.0
  0xbc00, -- -1.0
  0x7bff, -- +65504.0 (max finite)
  0xfbff, -- -65504.0 (min finite)
  0x7c00, -- +inf
  0xfc00  -- -inf
]

-- ============================================================================
-- 1. Neg (4D, 3D, 2D [1, C] & [M, K], edge FP16 values, negative rejections)
-- ============================================================================

private def testNegShapesAndEdges (_ : Unit) : Except String Unit := do
  let cases : Array (String × List Nat × Array Int × Nat) := #[
    ("neg_4d", [1, 16, 2, 8], #[1, 16, 2, 8], 1),
    ("neg_3d", [2, 4, 8], #[2, 4, 8], 2),
    ("neg_2d_1xc", [1, 16], #[1, 16], 3),
    ("neg_2d_mk", [4, 8], #[4, 8], 4)
  ]
  for (lbl, sh, dims, seed) in cases do
    let nd := pbNode "Neg" lbl #["x"] #["y"] #[]
    let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[nd]
    let raw := pbWrapModel 20 g
    let d ← dimsOfShape! lbl sh
    checkOnnxConcurrent0Ulp lbl raw #[sh] #[mkSurfacePattern d seed negEdgeFp16Vals] sh

private def testNegNegative (_ : Unit) : Except String Unit := do
  let sh : List Nat := [1, 8, 1, 8]
  let dims : Array Int := #[1, 8, 1, 8]
  let d ← dimsOfShape! "neg_neg" sh
  let xSurf := mkSurfacePattern d 5 smallFp16Vals
  -- Reject unexpected attribute
  let ndAttr := pbNode "Neg" "neg_attr" #["x"] #["y"] #[pbAttrInt "axis" 1]
  let gAttr := pbGraph "neg_attr" #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[ndAttr]
  expectOnnxReject "neg_attr" (pbWrapModel 20 gAttr) #[xSurf] "Neg with unexpected attribute"
  -- Reject wrong input arity (2 inputs)
  let nd2In := pbNode "Neg" "neg_2in" #["x", "x2"] #["y"] #[]
  let g2In := pbGraph "neg_2in" #[pbVITyped "x" dims, pbVITyped "x2" dims] #[pbVITyped "y" dims] #[] #[nd2In]
  expectOnnxReject "neg_2in" (pbWrapModel 20 g2In) #[xSurf, xSurf] "Neg with 2 inputs"
  -- Reject wrong output arity (2 outputs)
  let nd2Out := pbNode "Neg" "neg_2out" #["x"] #["y1", "y2"] #[]
  let g2Out := pbGraph "neg_2out" #[pbVITyped "x" dims] #[pbVITyped "y1" dims, pbVITyped "y2" dims] #[] #[nd2Out]
  expectOnnxReject "neg_2out" (pbWrapModel 20 g2Out) #[xSurf] "Neg with 2 outputs"

-- ============================================================================
-- 2. RMSNormalization (opset 23, 4D/3D/2D, eps=1e-5 & 0, negative rejections)
-- ============================================================================

private def testRmsNormShapesAndEps (_ : Unit) : Except String Unit := do
  -- 4D [1, 16, 2, 8] axis=1 (Scale=[16, 1, 1], default eps=1e-5)
  let d4 ← dimsOfShape! "rms_4d" [1, 16, 2, 8]
  let x4 := mkSurfacePattern d4 10 neNormFp16Vals
  let sc4Ch := pbTensorFp16Raw "scale" #[16, 1, 1] (mkDetFp16Words 16 11 posFp16Vals)
  let n4Ax1 := pbNode "RMSNormalization" "rms_4d_ax1" #["x", "scale"] #["y"] #[pbAttrInt "axis" 1]
  let g4Ax1 := pbGraph "rms_4d_ax1" #[pbVITyped "x" #[1, 16, 2, 8]] #[pbVITyped "y" #[1, 16, 2, 8]]
    #[sc4Ch] #[n4Ax1]
  checkOnnxConcurrent0Ulp "rms_4d_ax1" (pbWrapModel 23 g4Ax1) #[[1, 16, 2, 8]] #[x4] [1, 16, 2, 8]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"rms_4d_ax1/{tgt.name}: expected non-empty constantsBlob for RMSNorm Scale initializer")

  -- 4D [1, 16, 2, 8] axis=-1 (Scale=[8], explicit eps=0.0, stash_type=1)
  let sc4W := pbTensorFp16Raw "scale" #[8] (mkDetFp16Words 8 12 posFp16Vals)
  let n4AxNeg1 := pbNode "RMSNormalization" "rms_4d_axneg1" #["x", "scale"] #["y"]
    #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 0.0, pbAttrInt "stash_type" 1]
  let g4AxNeg1 := pbGraph "rms_4d_axneg1" #[pbVITyped "x" #[1, 16, 2, 8]] #[pbVITyped "y" #[1, 16, 2, 8]]
    #[sc4W] #[n4AxNeg1]
  checkOnnxConcurrent0Ulp "rms_4d_axneg1_eps0" (pbWrapModel 23 g4AxNeg1) #[[1, 16, 2, 8]] #[x4] [1, 16, 2, 8]

  -- 4D [1, 16, 2, 1] W=1 axis=1 (Scale=[16, 1, 1], exercises W=1 C-axis reduction)
  let d4w1 ← dimsOfShape! "rms_4d_w1" [1, 16, 2, 1]
  let x4w1 := mkSurfacePattern d4w1 18 neNormFp16Vals
  let n4w1 := pbNode "RMSNormalization" "rms_4d_w1" #["x", "scale"] #["y"] #[pbAttrInt "axis" 1]
  let g4w1 := pbGraph "rms_4d_w1" #[pbVITyped "x" #[1, 16, 2, 1]] #[pbVITyped "y" #[1, 16, 2, 1]]
    #[sc4Ch] #[n4w1]
  checkOnnxConcurrent0Ulp "rms_4d_w1_ax1" (pbWrapModel 23 g4w1) #[[1, 16, 2, 1]] #[x4w1] [1, 16, 2, 1]

  -- 4D [1, 4, 2, 8] axis=-1 with runtime [1, 8] Scale (exercises 4D emitLayerNormParamBridge)
  let d4rt ← dimsOfShape! "rms_4d_rt" [1, 4, 2, 8]
  let x4rt := mkSurfacePattern d4rt 19 neNormFp16Vals
  let dScRt ← dimsOfShape! "rms_rt_sc" [1, 8]
  let scRtSurf := mkSurfacePattern dScRt 14 posFp16Vals
  let n4rt := pbNode "RMSNormalization" "rms_4d_rt" #["x", "scale"] #["y"] #[pbAttrInt "axis" (-1)]
  let g4rt := pbGraph "rms_4d_rt_scale"
    #[pbVITyped "x" #[1, 4, 2, 8], pbVITyped "scale" #[1, 8]]
    #[pbVITyped "y" #[1, 4, 2, 8]] #[] #[n4rt]
  checkOnnxConcurrent0Ulp "rms_4d_rt_scale" (pbWrapModel 23 g4rt)
    #[[1, 4, 2, 8], [1, 8]] #[x4rt, scRtSurf] [1, 4, 2, 8]

  -- 3D [2, 4, 8] axis=-1 (FP16 initializer Scale=[8], default axis=-1 & eps=1e-5)
  let d3 ← dimsOfShape! "rms_3d" [2, 4, 8]
  let x3 := mkSurfacePattern d3 13 neNormFp16Vals
  let n3 := pbNode "RMSNormalization" "rms_3d" #["x", "scale"] #["y"] #[]
  let g3 := pbGraph "rms_3d" #[pbVITyped "x" #[2, 4, 8]] #[pbVITyped "y" #[2, 4, 8]] #[sc4W] #[n3]
  checkOnnxConcurrent0Ulp "rms_3d_axneg1" (pbWrapModel 23 g3) #[[2, 4, 8]] #[x3] [2, 4, 8]

  -- 3D [2, 4, 8] axis=-1 with runtime [1, 8] Scale (exercises emitLayerNormParamBridge)
  let g3Rt := pbGraph "rms_3d_rt_scale"
    #[pbVITyped "x" #[2, 4, 8], pbVITyped "scale" #[1, 8]]
    #[pbVITyped "y" #[2, 4, 8]] #[] #[n3]
  checkOnnxConcurrent0Ulp "rms_3d_rt_scale" (pbWrapModel 23 g3Rt)
    #[[2, 4, 8], [1, 8]] #[x3, scRtSurf] [2, 4, 8]

  -- 2D [1, 16] axis=-1 (Scale=[16], eps=1e-5)
  let d2a ← dimsOfShape! "rms_2d_1x16" [1, 16]
  let x2a := mkSurfacePattern d2a 15 neNormFp16Vals
  let sc16 := pbTensorFp16Raw "scale" #[16] (mkDetFp16Words 16 16 posFp16Vals)
  let n2a := pbNode "RMSNormalization" "rms_2d_1x16" #["x", "scale"] #["y"] #[pbAttrInt "axis" (-1)]
  let g2a := pbGraph "rms_2d_1x16" #[pbVITyped "x" #[1, 16]] #[pbVITyped "y" #[1, 16]] #[sc16] #[n2a]
  checkOnnxConcurrent0Ulp "rms_2d_1x16" (pbWrapModel 23 g2a) #[[1, 16]] #[x2a] [1, 16]

  -- Lifted 2D [4, 8] axis=-1 (Scale=[8], eps=0.0)
  let d2b ← dimsOfShape! "rms_2d_4x8" [4, 8]
  let x2b := mkSurfacePattern d2b 17 neNormFp16Vals
  let n2b := pbNode "RMSNormalization" "rms_2d_4x8" #["x", "scale"] #["y"]
    #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 0.0]
  let g2b := pbGraph "rms_2d_4x8" #[pbVITyped "x" #[4, 8]] #[pbVITyped "y" #[4, 8]] #[sc4W] #[n2b]
  checkOnnxConcurrent0Ulp "rms_2d_4x8" (pbWrapModel 23 g2b) #[[4, 8]] #[x2b] [4, 8]

private def testRmsNormNegative (_ : Unit) : Except String Unit := do
  let d3 ← dimsOfShape! "rms_neg" [1, 4, 8]
  let x3 := mkSurfacePattern d3 20 neNormFp16Vals
  let sc8 := pbTensorFp16Raw "scale" #[8] (mkDetFp16Words 8 21 posFp16Vals)
  let sc7 := pbTensorFp16Raw "scale7" #[7] (mkDetFp16Words 7 22 posFp16Vals)
  let bias8 := pbTensorFp16Raw "bias" #[8] (mkDetFp16Words 8 23 smallFp16Vals)

  -- 1. Reject opset 22 (< 23)
  let nOk := pbNode "RMSNormalization" "rms_op22" #["x", "scale"] #["y"] #[pbAttrInt "axis" (-1)]
  let gOk := pbGraph "rms_op22" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8] #[nOk]
  expectOnnxReject "rms_op22" (pbWrapModel 22 gOk) #[x3] "opset 22 RMSNormalization"

  -- 2. Reject stash_type = 0
  let nSt0 := pbNode "RMSNormalization" "rms_st0" #["x", "scale"] #["y"] #[pbAttrInt "stash_type" 0]
  let gSt0 := pbGraph "rms_st0" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8] #[nSt0]
  expectOnnxReject "rms_st0" (pbWrapModel 23 gSt0) #[x3] "stash_type=0"

  -- 3. Reject 3 inputs (bias unsupported in RMSNormalization)
  let n3In := pbNode "RMSNormalization" "rms_3in" #["x", "scale", "bias"] #["y"] #[]
  let g3In := pbGraph "rms_3in" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8, bias8] #[n3In]
  expectOnnxReject "rms_3in" (pbWrapModel 23 g3In) #[x3] "3-input RMSNormalization"

  -- 4. Reject mismatched Scale shape [7] for X=[1, 4, 8]
  let nBadSc := pbNode "RMSNormalization" "rms_badsc" #["x", "scale7"] #["y"] #[pbAttrInt "axis" (-1)]
  let gBadSc := pbGraph "rms_badsc" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc7] #[nBadSc]
  expectOnnxReject "rms_badsc" (pbWrapModel 23 gBadSc) #[x3] "mismatched Scale shape"

  -- 5. Reject negative epsilon
  let nNegEps := pbNode "RMSNormalization" "rms_negeps" #["x", "scale"] #["y"] #[pbAttrFloat "epsilon" (-1e-5)]
  let gNegEps := pbGraph "rms_negeps" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8] #[nNegEps]
  expectOnnxReject "rms_negeps" (pbWrapModel 23 gNegEps) #[x3] "negative epsilon"

  -- 6. Reject NaN epsilon
  let nanF : Float := 0.0 / 0.0
  let nNanEps := pbNode "RMSNormalization" "rms_naneps" #["x", "scale"] #["y"] #[pbAttrFloat "epsilon" nanF]
  let gNanEps := pbGraph "rms_naneps" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8] #[nNanEps]
  expectOnnxReject "rms_naneps" (pbWrapModel 23 gNanEps) #[x3] "NaN epsilon"

  -- 7. Reject FP16-overflowing epsilon (1e5 > 65504.0)
  let nBigEps := pbNode "RMSNormalization" "rms_bigeps" #["x", "scale"] #["y"] #[pbAttrFloat "epsilon" 1e5]
  let gBigEps := pbGraph "rms_bigeps" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[sc8] #[nBigEps]
  expectOnnxReject "rms_bigeps" (pbWrapModel 23 gBigEps) #[x3] "FP16-overflowing epsilon=1e5"

-- ============================================================================
-- 3. > 3 Runtime Inputs (6 Inputs) + Multi-Output (3 Outputs), Single & Partitioned
-- ============================================================================

private def testSixInputsThreeOutputs (_ : Unit) : Except String Unit := do
  -- 6 runtime inputs: x [1, 8, 1, 4], cos [1, 4, 1, 4], sin [1, 4, 1, 4],
  --   mask [1, 8, 1, 4], k_cache [1, 8, 1, 4], v_cache [1, 8, 1, 4]
  -- 3 outputs: y [1, 8, 1, 4], k_new [1, 8, 1, 8], v_new [1, 8, 1, 8]
  let shX : List Nat := [1, 8, 1, 4]
  let shHalf : List Nat := [1, 4, 1, 4]
  let shKvNew : List Nat := [1, 8, 1, 8]
  let sl0 := pbI64RawTensor "sl0" #[1] #[0]
  let sl4 := pbI64RawTensor "sl4" #[1] #[4]
  let sl8 := pbI64RawTensor "sl8" #[1] #[8]
  let ax1 := pbI64RawTensor "ax1" #[1] #[1]
  let st1 := pbI64RawTensor "st1" #[1] #[1]
  let inits := #[sl0, sl4, sl8, ax1, st1]
  let nodes := #[
    pbNode "Slice" "x_lo" #["x", "sl0", "sl4", "ax1", "st1"] #["xl"] #[],
    pbNode "Slice" "x_hi" #["x", "sl4", "sl8", "ax1", "st1"] #["xh"] #[],
    pbNode "Neg" "neg_xh" #["xh"] #["nxh"] #[],
    pbNode "Mul" "xl_cos" #["xl", "cos"] #["m1"] #[],
    pbNode "Mul" "nxh_sin" #["nxh", "sin"] #["m2"] #[],
    pbNode "Add" "rot_lo" #["m1", "m2"] #["rlo"] #[],
    pbNode "Mul" "xh_cos" #["xh", "cos"] #["m3"] #[],
    pbNode "Mul" "xl_sin" #["xl", "sin"] #["m4"] #[],
    pbNode "Add" "rot_hi" #["m3", "m4"] #["rhi"] #[],
    pbNode "Concat" "rot_cat" #["rlo", "rhi"] #["x_rot"] #[pbAttrInt "axis" 1],
    pbNode "Add" "add_mask" #["x_rot", "mask"] #["y"] #[],
    pbNode "Concat" "k_cat" #["k_cache", "x_rot"] #["k_new"] #[pbAttrInt "axis" 3],
    pbNode "Concat" "v_cat" #["v_cache", "x"] #["v_new"] #[pbAttrInt "axis" 3]
  ]
  let g := pbGraph "six_in_three_out"
    #[pbVITyped "x" (toIntDims shX),
      pbVITyped "cos" (toIntDims shHalf),
      pbVITyped "sin" (toIntDims shHalf),
      pbVITyped "mask" (toIntDims shX),
      pbVITyped "k_cache" (toIntDims shX),
      pbVITyped "v_cache" (toIntDims shX)]
    #[pbVITyped "y" (toIntDims shX),
      pbVITyped "k_new" (toIntDims shKvNew),
      pbVITyped "v_new" (toIntDims shKvNew)]
    inits nodes
  let raw := pbWrapModel 23 g
  let dX ← dimsOfShape! "6in_x" shX
  let dH ← dimsOfShape! "6in_h" shHalf
  let inSurfs := #[
    mkSurfacePattern dX 30 smallFp16Vals,
    mkSurfacePattern dH 31 smallFp16Vals,
    mkSurfacePattern dH 32 smallFp16Vals,
    mkSurfacePattern dX 33 smallFp16Vals,
    mkSurfacePattern dX 34 smallFp16Vals,
    mkSurfacePattern dX 35 smallFp16Vals
  ]
  let inShapes := #[shX, shHalf, shHalf, shX, shX, shX]
  let outShapes := #[shX, shKvNew, shKvNew]

  -- Single-stage: verify packed runtime input (`StageInputRef.packed`) + 3 packed outputs, 0-ULP vs evalOnnxBytes
  checkOnnxConcurrent0UlpMulti "6in_3out_single" raw inShapes inSurfs outShapes
    (opts := { partitionMode := .off })
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        if vc.part.stages.size != 1 then
          throw s!"6in_3out_single/{tgt.name}: expected 1 stage, got {vc.part.stages.size}"
        if vc.part.inputs.size != 6 || vc.part.outputs.size != 3 then
          throw s!"6in_3out_single/{tgt.name}: expected 6 inputs and 3 outputs, got {vc.part.inputs.size}/{vc.part.outputs.size}"
        let hasPackedIn := vc.part.stages.any fun st =>
          st.inputRefs.any fun r =>
            match r with
            | .packed _ slots => slots.size >= 2
            | _ => false
        if !hasPackedIn then
          throw s!"6in_3out_single/{tgt.name}: expected StageInputRef.packed for 6 runtime inputs"
      | .spatialTile _ =>
        throw s!"6in_3out_single/{tgt.name}: unexpected spatialTile chain")

  -- Partitioned 2-stage: verify 2 stages + 6 inputs + 3 outputs, 0-ULP vs evalOnnxBytes
  checkOnnxConcurrent0UlpMulti "6in_3out_part2" raw inShapes inSurfs outShapes
    (opts := { partitionMode := .stages 2 })
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        if vc.part.stages.size != 2 then
          throw s!"6in_3out_part2/{tgt.name}: expected 2 stages, got {vc.part.stages.size}"
        if vc.part.inputs.size != 6 || vc.part.outputs.size != 3 then
          throw s!"6in_3out_part2/{tgt.name}: expected 6 inputs and 3 outputs, got {vc.part.inputs.size}/{vc.part.outputs.size}"
      | .spatialTile _ =>
        throw s!"6in_3out_part2/{tgt.name}: unexpected spatialTile chain")

-- ============================================================================
-- 4. Compact 1-Block Quantized LLM Decoder (Prefill W=4 AND Decode W=1)
-- ============================================================================

/-- Append channels-first `RMSNormalization` (`[1, 16, 1, W] → [1, 16, 1, W]`):
    `Transpose [0, 2, 3, 1]` → `RMSNormalization(opset 23, axis=-1, eps=1e-5)` →
    `Transpose [0, 3, 1, 2]`. -/
private def emitChannelsFirstRmsNorm (pfx inName outName : String) (seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let scName := s!"{pfx}_scale"
  let scInit := pbTensorFp16Raw scName #[16] (mkDetFp16Words 16 seed posFp16Vals)
  let tIn := s!"{pfx}_tin"
  let nOut := s!"{pfx}_norm"
  let rmsNodes : Array ProtoBuilder := #[
    pbNode "Transpose" s!"{pfx}_tr_in" #[inName] #[tIn] #[pbAttrInts "perm" #[0, 2, 3, 1]],
    pbNode "RMSNormalization" s!"{pfx}_rms" #[tIn, scName] #[nOut] #[pbAttrInt "axis" (-1)],
    pbNode "Transpose" s!"{pfx}_tr_out" #[nOut] #[outName] #[pbAttrInts "perm" #[0, 3, 1, 2]]
  ]
  (inits.push scInit, nodes ++ rmsNodes)

/-- Append an INT4 symmetric `DequantizeLinear → 1×1 Conv` projection (`cin → cout`). -/
private def emitInt4Conv1x1 (pfx inName outName : String) (cout cin seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let wDims := toIntDims [cout, cin, 1, 1]
  let nW := cout * cin
  let wqName := s!"{pfx}_wq"
  let wsName := s!"{pfx}_ws"
  let wdName := s!"{pfx}_wd"
  let wqInit := pbQuantRawTensor wqName onnxInt4 wDims (pack4BitNibbles (mkDet4BitNibbles nW seed))
  let wsInit := pbTensorFp16Raw wsName #[Int.ofNat cout] (mkDetFp16Words cout (seed + 1) quantScaleFp16Vals)
  let convAttrs := #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]
  let deqNd := pbNode "DequantizeLinear" s!"{pfx}_deq" #[wqName, wsName] #[wdName] #[pbAttrInt "axis" 0]
  let convNd := pbNode "Conv" s!"{pfx}_conv" #[inName, wdName] #[outName] convAttrs
  (inits ++ #[wqInit, wsInit], nodes ++ #[deqNd, convNd])

/-- Append a PAL4 `Cast(UINT4 → INT64) → Gather → 1×1 Conv` projection (`cin → cout`). -/
private def emitPal4Conv1x1 (pfx inName outName : String) (cout cin seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let wDims := toIntDims [cout, cin, 1, 1]
  let nW := cout * cin
  let cbName := s!"{pfx}_cb"
  let iqName := s!"{pfx}_iq"
  let i64Name := s!"{pfx}_i64"
  let wpName := s!"{pfx}_wp"
  let cbInit := pbTensorFp16Raw cbName #[16] (mkDetPal4Codebook seed)
  let iqInit := pbQuantRawTensor iqName onnxUint4 wDims (pack4BitNibbles (mkDet4BitNibbles nW (seed + 1)))
  let convAttrs := #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]
  let castNd := pbCastToI64 s!"{pfx}_cast" iqName i64Name
  let gatherNd := pbNode "Gather" s!"{pfx}_gather" #[cbName, i64Name] #[wpName] #[pbAttrInt "axis" 0]
  let convNd := pbNode "Conv" s!"{pfx}_conv" #[inName, wpName] #[outName] convAttrs
  (inits ++ #[cbInit, iqInit], nodes ++ #[castNd, gatherNd, convNd])

/-- Append half-split RoPE (`Slice + Neg + Concat + Mul + Add`) on `[1, H, 4, W]` using
    `cos` / `sin` of shape `[1, 1, 2, W]`. -/
private def emitRope4D (pfx inName outName : String)
    (nodes : Array ProtoBuilder) : Array ProtoBuilder :=
  let lo := s!"{pfx}_lo"
  let hi := s!"{pfx}_hi"
  let nhi := s!"{pfx}_neg_hi"
  let m1 := s!"{pfx}_lo_cos"
  let m2 := s!"{pfx}_nhi_sin"
  let rlo := s!"{pfx}_rot_lo"
  let m3 := s!"{pfx}_hi_cos"
  let m4 := s!"{pfx}_lo_sin"
  let rhi := s!"{pfx}_rot_hi"
  nodes ++ #[
    pbNode "Slice" s!"{pfx}_sl_lo" #[inName, "c0", "c2", "ax2", "c1"] #[lo] #[],
    pbNode "Slice" s!"{pfx}_sl_hi" #[inName, "c2", "c4", "ax2", "c1"] #[hi] #[],
    pbNode "Neg" s!"{pfx}_neg" #[hi] #[nhi] #[],
    pbNode "Mul" s!"{pfx}_m1" #[lo, "cos"] #[m1] #[],
    pbNode "Mul" s!"{pfx}_m2" #[nhi, "sin"] #[m2] #[],
    pbNode "Add" s!"{pfx}_a1" #[m1, m2] #[rlo] #[],
    pbNode "Mul" s!"{pfx}_m3" #[hi, "cos"] #[m3] #[],
    pbNode "Mul" s!"{pfx}_m4" #[lo, "sin"] #[m4] #[],
    pbNode "Add" s!"{pfx}_a2" #[m3, m4] #[rhi] #[],
    pbNode "Concat" s!"{pfx}_cat" #[rlo, rhi] #[outName] #[pbAttrInt "axis" 2]
  ]

/-- Build a compact 1-block quantized channels-first LLM decoder ONNX model (opset 23):
    - `D = 16`, `H_q = 4`, `H_kv = 2` (2:1 GQA), `head_dim = 4`, `F = 32`
    - Past KV length `P = 4`, query length `W` (`W = 4` prefill or `W = 1` decode), `T = P + W`
    - 6 runtime inputs: `x [1, 16, 1, W]`, `cos [1, 1, 2, W]`, `sin [1, 1, 2, W]`,
      `mask [1, 1, W, T]`, `k_cache [1, 2, P, 4]`, `v_cache [1, 2, P, 4]`
    - 3 outputs: `y [1, 16, 1, W]`, `k_new [1, 2, T, 4]`, `v_new [1, 2, T, 4]`. -/
private def buildLlmDecoder1BlockOnnx (wLen pLen : Nat) : ByteArray := Id.run do
  let tLen := pLen + wLen
  let mut inits : Array ProtoBuilder := #[
    pbI64RawTensor "c0" #[1] #[0],
    pbI64RawTensor "c1" #[1] #[1],
    pbI64RawTensor "c2" #[1] #[2],
    pbI64RawTensor "c4" #[1] #[4],
    pbI64RawTensor "ax1" #[1] #[1],
    pbI64RawTensor "ax2" #[1] #[2],
    pbI64RawTensor "sh_qh" #[4] #[1, 4, 4, Int.ofNat wLen],
    pbI64RawTensor "sh_kvh" #[4] #[1, 2, 4, Int.ofNat wLen],
    pbI64RawTensor "sh_flat" #[4] #[1, 16, 1, Int.ofNat wLen],
    pbTensorFp16Raw "attn_scale" #[1] #[0x3800] -- 1 / sqrt(4) = 0.5
  ]
  let mut nodes : Array ProtoBuilder := #[]
  let conv1x1Attrs := #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]

  -- 1. Pre-attention RMSNorm
  let (inits1, nodes1) := emitChannelsFirstRmsNorm "rms1" "x" "x_norm1" 40 inits nodes
  inits := inits1; nodes := nodes1

  -- 2. Q (INT4 1x1 Conv 16->16), K (FP16 1x1 Conv 16->8), V (FP16 1x1 Conv 16->8)
  let (initsQ, nodesQ) := emitInt4Conv1x1 "q" "x_norm1" "q_proj" 16 16 42 inits nodes
  inits := initsQ; nodes := nodesQ
  nodes := nodes.push (pbNode "Reshape" "rsh_q" #["q_proj", "sh_qh"] #["q_h"] #[])

  let wk := pbTensorFp16Raw "w_k" #[8, 16, 1, 1] (mkDetFp16Words (8 * 16) 44 smallFp16Vals)
  let wv := pbTensorFp16Raw "w_v" #[8, 16, 1, 1] (mkDetFp16Words (8 * 16) 45 smallFp16Vals)
  inits := inits ++ #[wk, wv]
  nodes := nodes.push (pbNode "Conv" "conv_k" #["x_norm1", "w_k"] #["k_proj"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Reshape" "rsh_k" #["k_proj", "sh_kvh"] #["k_h"] #[])
  nodes := nodes.push (pbNode "Conv" "conv_v" #["x_norm1", "w_v"] #["v_proj"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Reshape" "rsh_v" #["v_proj", "sh_kvh"] #["v_h"] #[])

  -- 3. RoPE on Q [1, 4, 4, W] and K [1, 2, 4, W]
  nodes := emitRope4D "rope_q" "q_h" "q_rot" nodes
  nodes := emitRope4D "rope_k" "k_h" "k_rot" nodes

  -- 4. KV cache append along H sequence axis 2: [1, 2, P, 4] ++ [1, 2, W, 4] -> [1, 2, T, 4]
  nodes := nodes.push (pbNode "Transpose" "tr_k_rot" #["k_rot"] #["k_rot_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "Transpose" "tr_v_cur" #["v_h"] #["v_cur_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "Concat" "cat_k_new" #["k_cache", "k_rot_t"] #["k_new"] #[pbAttrInt "axis" 2])
  nodes := nodes.push (pbNode "Concat" "cat_v_new" #["v_cache", "v_cur_t"] #["v_new"] #[pbAttrInt "axis" 2])

  -- 5. GQA 2:1 repeat along head axis 1: [h0, h1] -> [h0, h0, h1, h1] ([1, 4, T, 4])
  nodes := nodes.push (pbNode "Slice" "k_h0" #["k_new", "c0", "c1", "ax1", "c1"] #["kh0"] #[])
  nodes := nodes.push (pbNode "Slice" "k_h1" #["k_new", "c1", "c2", "ax1", "c1"] #["kh1"] #[])
  nodes := nodes.push (pbNode "Concat" "k_rep_cat" #["kh0", "kh0", "kh1", "kh1"] #["k_rep"] #[pbAttrInt "axis" 1])
  nodes := nodes.push (pbNode "Slice" "v_h0" #["v_new", "c0", "c1", "ax1", "c1"] #["vh0"] #[])
  nodes := nodes.push (pbNode "Slice" "v_h1" #["v_new", "c1", "c2", "ax1", "c1"] #["vh1"] #[])
  nodes := nodes.push (pbNode "Concat" "v_rep_cat" #["vh0", "vh0", "vh1", "vh1"] #["v_rep"] #[pbAttrInt "axis" 1])

  -- 6. 4D batched MatMul attention + scale + additive causal mask + Softmax + out-proj + residual
  nodes := nodes.push (pbNode "Transpose" "tr_q" #["q_rot"] #["q_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "Transpose" "tr_k_rep" #["k_rep"] #["k_rep_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "MatMul" "mm_qk" #["q_t", "k_rep_t"] #["qk_raw"] #[])
  nodes := nodes.push (pbNode "Mul" "mul_scale" #["qk_raw", "attn_scale"] #["qk_scaled"] #[])
  nodes := nodes.push (pbNode "Add" "add_mask" #["qk_scaled", "mask"] #["qk_masked"] #[])
  nodes := nodes.push (pbNode "Softmax" "sm_attn" #["qk_masked"] #["attn_probs"] #[pbAttrInt "axis" (-1)])
  nodes := nodes.push (pbNode "MatMul" "mm_av" #["attn_probs", "v_rep"] #["av_t"] #[])
  nodes := nodes.push (pbNode "Transpose" "tr_av" #["av_t"] #["av_h"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "Reshape" "rsh_av" #["av_h", "sh_flat"] #["av_flat"] #[])
  let wo := pbTensorFp16Raw "w_o" #[16, 16, 1, 1] (mkDetFp16Words (16 * 16) 46 smallFp16Vals)
  inits := inits.push wo
  nodes := nodes.push (pbNode "Conv" "conv_o" #["av_flat", "w_o"] #["attn_out"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Add" "res1" #["x", "attn_out"] #["x1"] #[])

  -- 7. Post-attention RMSNorm + SwiGLU FFN (INT4 gate + Sigmoid + Mul + PAL4 up + INT4 down) + residual
  let (inits2, nodes2) := emitChannelsFirstRmsNorm "rms2" "x1" "x_norm2" 50 inits nodes
  inits := inits2; nodes := nodes2
  let (initsG, nodesG) := emitInt4Conv1x1 "gate" "x_norm2" "gate_lin" 32 16 52 inits nodes
  inits := initsG; nodes := nodesG
  nodes := nodes.push (pbNode "Sigmoid" "gate_sig" #["gate_lin"] #["gate_s"] #[])
  nodes := nodes.push (pbNode "Mul" "gate_silu" #["gate_lin", "gate_s"] #["gate_act"] #[])
  let (initsU, nodesU) := emitPal4Conv1x1 "up" "x_norm2" "up_lin" 32 16 54 inits nodes
  inits := initsU; nodes := nodesU
  nodes := nodes.push (pbNode "Mul" "swiglu_mul" #["gate_act", "up_lin"] #["ffn_h"] #[])
  let (initsD, nodesD) := emitInt4Conv1x1 "down" "ffn_h" "ffn_out" 16 32 56 inits nodes
  inits := initsD; nodes := nodesD
  nodes := nodes.push (pbNode "Add" "res2" #["x1", "ffn_out"] #["y"] #[])

  let g := pbGraph s!"llm_decoder_1block_w{wLen}"
    #[pbVITyped "x" #[1, 16, 1, Int.ofNat wLen],
      pbVITyped "cos" #[1, 1, 2, Int.ofNat wLen],
      pbVITyped "sin" #[1, 1, 2, Int.ofNat wLen],
      pbVITyped "mask" #[1, 1, Int.ofNat wLen, Int.ofNat tLen],
      pbVITyped "k_cache" #[1, 2, Int.ofNat pLen, 4],
      pbVITyped "v_cache" #[1, 2, Int.ofNat pLen, 4]]
    #[pbVITyped "y" #[1, 16, 1, Int.ofNat wLen],
      pbVITyped "k_new" #[1, 2, Int.ofNat tLen, 4],
      pbVITyped "v_new" #[1, 2, Int.ofNat tLen, 4]]
    inits nodes
  pbWrapModel 23 g

private def checkLlmDecoderBlock (lbl : String) (wLen pLen : Nat) : Except String Unit := do
  let tLen := pLen + wLen
  let raw := buildLlmDecoder1BlockOnnx wLen pLen
  let shX : List Nat := [1, 16, 1, wLen]
  let shCs : List Nat := [1, 1, 2, wLen]
  let shMask : List Nat := [1, 1, wLen, tLen]
  let shKvIn : List Nat := [1, 2, pLen, 4]
  let shKvOut : List Nat := [1, 2, tLen, 4]
  let dX ← dimsOfShape! s!"{lbl}_x" shX
  let dCs ← dimsOfShape! s!"{lbl}_cs" shCs
  let dMask ← dimsOfShape! s!"{lbl}_mask" shMask
  let dKv ← dimsOfShape! s!"{lbl}_kv" shKvIn
  -- Causal mask: 0.0 for allowed positions (col <= pLen + row), -8.0 (0xc800) for masked future tokens
  let maskSurf : Machine.Surface UInt16 :=
    surfaceOf dMask fun _ r col =>
      if col.val <= pLen + r.val then 0x0000 else 0xc800
  let inSurfs := #[
    mkSurfacePattern dX 60 smallFp16Vals,
    mkSurfacePattern dCs 61 smallFp16Vals,
    mkSurfacePattern dCs 62 smallFp16Vals,
    maskSurf,
    mkSurfacePattern dKv 63 smallFp16Vals,
    mkSurfacePattern dKv 64 smallFp16Vals
  ]
  let inShapes := #[shX, shCs, shCs, shMask, shKvIn, shKvIn]
  let outShapes := #[shX, shKvOut, shKvOut]
  checkOnnxConcurrent0UlpMulti lbl raw inShapes inSurfs outShapes
    (opts := { partitionMode := .off })
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        if vc.part.inputs.size != 6 || vc.part.outputs.size != 3 then
          throw s!"{lbl}/{tgt.name}: expected 6 inputs and 3 outputs, got {vc.part.inputs.size}/{vc.part.outputs.size}"
        let mut sawInt4 := false
        let mut sawPal4 := false
        for nd in vc.prog.graph.nodes do
          match nd.op with
          | .neConv _ _ _ _ _ _ _ _ (.quant qSpec) .. =>
            if qSpec.format == .int4 then sawInt4 := true
            if qSpec.format == .pal 4 then sawPal4 := true
          | _ => pure ()
        if !sawInt4 || !sawPal4 then
          throw s!"{lbl}/{tgt.name}: expected native INT4 and PAL4 quantized neConv ops (sawInt4={sawInt4}, sawPal4={sawPal4})"
        let hasPackedIn := vc.part.stages.any fun st =>
          st.inputRefs.any fun r =>
            match r with
            | .packed _ slots => slots.size >= 2
            | _ => false
        if !hasPackedIn then
          throw s!"{lbl}/{tgt.name}: expected StageInputRef.packed for 6 runtime inputs"
      | .spatialTile _ =>
        throw s!"{lbl}/{tgt.name}: unexpected spatialTile chain")
    (memoized := true)

private def testLlmDecoderPrefill (_ : Unit) : Except String Unit :=
  checkLlmDecoderBlock "llm_1block_prefill_w4" 4 4

private def testLlmDecoderDecode (_ : Unit) : Except String Unit :=
  checkLlmDecoderBlock "llm_1block_decode_w1" 1 4

public def runOnnxLlmTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx-llm: Neg (4D, 3D, 2D [1,C] & [M,K], ±0/subnormal/±inf) 0-ULP" testNegShapesAndEdges,
    fun () => runCheck "onnx-llm: Neg negative (attr, 2-input, 2-output reject)" testNegNegative,
    fun () => runCheck "onnx-llm: RMSNormalization opset 23 (4D ax=1/-1, 3D init+rt, 2D, eps=1e-5/0) 0-ULP" testRmsNormShapesAndEps,
    fun () => runCheck "onnx-llm: RMSNormalization negative (opset 22, stash_type=0, 3-in, bad scale, neg/NaN eps)" testRmsNormNegative,
    fun () => runCheck "onnx-llm: 6 runtime inputs + 3 outputs (single-stage packed & 2-stage partitioned) 0-ULP" testSixInputsThreeOutputs,
    fun () => runCheck "onnx-llm: Compact 1-block quantized LLM decoder Prefill (W=4, RMSNorm+RoPE+GQA+INT4/PAL4 SwiGLU) 0-ULP" testLlmDecoderPrefill,
    fun () => runCheck "onnx-llm: Compact 1-block quantized LLM decoder Decode (W=1, 4D M=1 MatMul + KV-cache) 0-ULP" testLlmDecoderDecode
  ]

end OnnxLlmTests
