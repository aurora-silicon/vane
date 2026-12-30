module

public import Test.Harness
import Test.Onnx.Common
import Vane.Frontend.Lower
import Vane.IR.Passes.CoreFuse
import Vane.IR.Passes.ViewSimplify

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
open OnnxCommon

/-!
# Verified ONNX Normalization, Activation & Transformer E2E Tests (`Test.OnnxNormAct`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes` across `h16` and `h17`:
1. `Gelu` (opset 20): 4D `[1, 16, 1, 16]`, 3D `[1, 8, 16]`, 2D `[4, 16]`, plus negative tests
   rejecting opset 19 and `approximate = "tanh"`.
2. `Reciprocal` & `Sqrt`: 4D `[1, 16, 1, 16]`, 3D `[1, 8, 16]`, 2D `[4, 16]`.
3. `ReduceMean`: opset 13 (attr `axes`) & opset 18 (input `INT64` `axes`), ViT channels-first
   `[1, 192, 1, 16]` `axes = [1], keepdims = 1`, spatial `[1, 16, 4, 4]` `axes = [2, 3]` with
   `keepdims = 1` and `keepdims = 0`, 3D `[1, 16, 32]` `axes = [-1], keepdims = 1`, and opset 18
   `noop_with_empty_axes = 1`.
4. `Softmax` (opset 13 / 20): 4D attention `[1, 3, 16, 16]` `axis = -1`, compile-only
   verification of ViT-Tiny `[1, 3, 197, 197]` `axis = -1`, 4D channel-axis `[1, 16, 1, 16]`
   `axis = 1`, 3D `[1, 8, 16]` `axis = -1`, 2D `[1, 32]` and `[4, 16]` `axis = -1`, plus negative
   test rejecting opset 12.
5. `LayerNormalization` (opset 17 / 20): tokens-first `[1, 16, 32]` `axis = -1` with FP16
   initializers (`Scale`, `B`), without bias (omitted and `""`), with `eps = 0.0`, plus negative
   test rejecting opset 16.
6. Compact 1-Block Channels-First ViT Backbone Fixture (single-input ONNX opset 20, 0-ULP).
7. `Tanh` (opset ≥ 6): 4D `[1, 4, 2, 4]`, 3D `[1, 8, 16]`, 2D `[4, 8]`, fused `Conv + Tanh`
   (2D fused `neConv(.lut .tanh)` + 1D `Conv1D + Tanh`), plus negative opset 5 / bad attributes.
8. `Sigmoid`: 3D `[1, 8, 16]` and 2D `[4, 8]` rank-polymorphic LUT paths.
9. `GroupNormalization` (opset ≥ 21): `G = 1` 3D (`[1, 16, 12]`, `[1, 288, 8]`), `G = 1` 4D
   (`[1, 8, 2, 4]`), `G = 4` 4D (`[1, 8, 2, 4]`), `G = 4` 3D (`[1, 8, 12]`), plus negative opset 18,
   `C % G ≠ 0`, negative/NaN `epsilon`, `stash_type = 0`, and wrong `scale`/`bias` shapes.
-/

namespace OnnxNormActTests

-- ============================================================================
-- 1. Gelu (opset >= 20, 4D / 3D / 2D + negative opset 19 & approximate="tanh")
-- ============================================================================

private def testGeluShapes (_ : Unit) : Except String Unit := do
  let cases : Array (String × List Nat × Array Int × Array ProtoBuilder × Nat) := #[
    ("gelu_4d", [1, 16, 1, 16], #[1, 16, 1, 16], #[], 1),
    ("gelu_3d", [1, 8, 16], #[1, 8, 16], #[pbAttrString "approximate" "none"], 2),
    ("gelu_2d", [4, 16], #[4, 16], #[], 3)
  ]
  for (lbl, sh, dims, attrs, seed) in cases do
    let nd := pbNode "Gelu" lbl #["x"] #["y"] attrs
    let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[nd]
    let raw := pbWrapModel 20 g
    let d ← dimsOfShape! lbl sh
    checkOnnxConcurrent0Ulp lbl raw #[sh] #[mkSurfacePattern d seed neNormFp16Vals] sh

private def testGeluNegative (_ : Unit) : Except String Unit := do
  -- Reject opset 19
  let nd19 := pbNode "Gelu" "g19" #["x"] #["y"] #[]
  let g19 := pbGraph "gelu_op19" #[pbVITyped "x" #[1, 16, 1, 16]] #[pbVITyped "y" #[1, 16, 1, 16]] #[] #[nd19]
  let raw19 := pbWrapModel 19 g19
  let d ← dimsOfShape! "gelu_op19" [1, 16, 1, 16]
  let xSurf := mkSurfacePattern d 4 neNormFp16Vals
  expectOnnxReject "gelu_op19" raw19 #[xSurf] "opset 19 Gelu"
  -- Reject approximate="tanh"
  let ndTanh := pbNode "Gelu" "gtanh" #["x"] #["y"] #[pbAttrString "approximate" "tanh"]
  let gTanh := pbGraph "gelu_tanh" #[pbVITyped "x" #[1, 16, 1, 16]] #[pbVITyped "y" #[1, 16, 1, 16]] #[] #[ndTanh]
  let rawTanh := pbWrapModel 20 gTanh
  expectOnnxReject "gelu_tanh" rawTanh #[xSurf] "approximate='tanh'"

-- ============================================================================
-- 2. Reciprocal & Sqrt (4D / 3D / 2D)
-- ============================================================================

private def testReciprocalAndSqrt (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat × Array Int × Nat) := #[
    ("4d", [1, 16, 1, 16], #[1, 16, 1, 16], 5),
    ("3d", [1, 8, 16], #[1, 8, 16], 6),
    ("2d", [4, 16], #[4, 16], 7)
  ]
  for opType in #["Reciprocal", "Sqrt"] do
    for (tag, sh, dims, seed) in shapes do
      let lbl := s!"{opType.toLower}_{tag}"
      let nd := pbNode opType lbl #["x"] #["y"] #[]
      let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[nd]
      let raw := pbWrapModel 20 g
      let d ← dimsOfShape! lbl sh
      checkOnnxConcurrent0Ulp lbl raw #[sh] #[mkSurfacePattern d seed posFp16Vals] sh

-- ============================================================================
-- 3. ReduceMean (opset < 18 & >= 18, channels-first ViT, spatial, 3D, noop)
-- ============================================================================

private def testReduceMeanOpset13And18 (_ : Unit) : Except String Unit := do
  -- Channels-first ViT LayerNorm reduction [1, 192, 1, 16] axes=[1], keepdims=1 (opset 13 attr & opset 18 input)
  let dVit ← dimsOfShape! "rm_vit" [1, 192, 1, 16]
  let xVit := mkSurfacePattern dVit 8 smallFp16Vals
  let n13 := pbNode "ReduceMean" "rm_vit_13" #["x"] #["y"] #[pbAttrInts "axes" #[1], pbAttrInt "keepdims" 1]
  let g13 := pbGraph "rm_vit_13" #[pbVITyped "x" #[1, 192, 1, 16]] #[pbVITyped "y" #[1, 1, 1, 16]] #[] #[n13]
  checkOnnxConcurrent0Ulp "rm_vit_op13" (pbWrapModel 13 g13) #[[1, 192, 1, 16]] #[xVit] [1, 1, 1, 16]

  let ax1 := pbI64RawTensor "axes1" #[1] #[1]
  let n18 := pbNode "ReduceMean" "rm_vit_18" #["x", "axes1"] #["y"] #[pbAttrInt "keepdims" 1]
  let g18 := pbGraph "rm_vit_18" #[pbVITyped "x" #[1, 192, 1, 16]] #[pbVITyped "y" #[1, 1, 1, 16]] #[ax1] #[n18]
  checkOnnxConcurrent0Ulp "rm_vit_op18" (pbWrapModel 18 g18) #[[1, 192, 1, 16]] #[xVit] [1, 1, 1, 16]

private def testReduceMeanSpatialAnd3d (_ : Unit) : Except String Unit := do
  -- Spatial [1, 16, 4, 4] axes=[2, 3], keepdims=1 -> [1, 16, 1, 1]
  let dSp ← dimsOfShape! "rm_sp" [1, 16, 4, 4]
  let xSp := mkSurfacePattern dSp 9 smallFp16Vals
  let ax23 := pbI64Tensor "axes23" #[2] #[2, 3]
  let nK1 := pbNode "ReduceMean" "rm_sp_k1" #["x", "axes23"] #["y"] #[pbAttrInt "keepdims" 1]
  let gK1 := pbGraph "rm_sp_k1" #[pbVITyped "x" #[1, 16, 4, 4]] #[pbVITyped "y" #[1, 16, 1, 1]] #[ax23] #[nK1]
  checkOnnxConcurrent0Ulp "rm_sp_k1" (pbWrapModel 18 gK1) #[[1, 16, 4, 4]] #[xSp] [1, 16, 1, 1]

  -- Spatial [1, 16, 4, 4] axes=[2, 3], keepdims=0 -> [1, 16]
  let nK0 := pbNode "ReduceMean" "rm_sp_k0" #["x", "axes23"] #["y"] #[pbAttrInt "keepdims" 0]
  let gK0 := pbGraph "rm_sp_k0" #[pbVITyped "x" #[1, 16, 4, 4]] #[pbVITyped "y" #[1, 16]] #[ax23] #[nK0]
  checkOnnxConcurrent0Ulp "rm_sp_k0" (pbWrapModel 18 gK0) #[[1, 16, 4, 4]] #[xSp] [1, 16]

  -- 3D [1, 16, 32] axes=[-1], keepdims=1 -> [1, 16, 1]
  let d3 ← dimsOfShape! "rm_3d" [1, 16, 32]
  let x3 := mkSurfacePattern d3 10 smallFp16Vals
  let axNeg1 := pbI64RawTensor "axes_neg1" #[1] #[-1]
  let n3 := pbNode "ReduceMean" "rm_3d" #["x", "axes_neg1"] #["y"] #[pbAttrInt "keepdims" 1]
  let g3 := pbGraph "rm_3d" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 1]] #[axNeg1] #[n3]
  checkOnnxConcurrent0Ulp "rm_3d" (pbWrapModel 18 g3) #[[1, 16, 32]] #[x3] [1, 16, 1]

  -- Opset 18 noop_with_empty_axes=1 (omitted axes input):
  -- Verify standalone spec identity AND E2E compile+execute in a graph with a downstream Relu
  -- (viewSimplify folds the identity reshape away cleanly).
  let nNoopOnly := pbNode "ReduceMean" "rm_noop_only" #["x"] #["y"] #[pbAttrInt "noop_with_empty_axes" 1]
  let gNoopOnly := pbGraph "rm_noop_only" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 32]] #[] #[nNoopOnly]
  let wantNoop ← evalOnnxBytes (pbWrapModel 18 gNoopOnly) { target := .h17 } #[x3]
  if wantNoop.size != 1 || wantNoop[0]! != x3 then
    throw "rm_noop_only: expected evalOnnxBytes to return exact identity surface"
  let nNoop := pbNode "ReduceMean" "rm_noop" #["x"] #["h"] #[pbAttrInt "noop_with_empty_axes" 1]
  let nRelu := pbNode "Relu" "rm_noop_relu" #["h"] #["y"] #[]
  let gNoop := pbGraph "rm_noop_relu" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 32]] #[] #[nNoop, nRelu]
  checkOnnxConcurrent0Ulp "rm_noop_op18" (pbWrapModel 18 gNoop) #[[1, 16, 32]] #[x3] [1, 16, 32]

-- ============================================================================
-- 4. Softmax (opset 13 / 20: 4D attn, ViT-Tiny compile-only, channel axis, 3D, 2D)
-- ============================================================================

private def testSoftmaxShapes (_ : Unit) : Except String Unit := do
  -- 4D attention [1, 3, 16, 16] axis=-1 (opset 13)
  let dAttn ← dimsOfShape! "sm_4d_attn" [1, 3, 16, 16]
  let nAttn := pbNode "Softmax" "sm_attn" #["x"] #["y"] #[pbAttrInt "axis" (-1)]
  let gAttn := pbGraph "sm_4d_attn" #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 3, 16, 16]] #[] #[nAttn]
  checkOnnxConcurrent0Ulp "sm_4d_attn" (pbWrapModel 13 gAttn) #[[1, 3, 16, 16]]
    #[mkSurfacePattern dAttn 11 smallFp16Vals] [1, 3, 16, 16]

  -- 4D channel-axis [1, 16, 1, 16] axis=1 (W > 1 -> neChannelReduce + inverse, opset 20)
  let dCh ← dimsOfShape! "sm_4d_ch" [1, 16, 1, 16]
  let nCh := pbNode "Softmax" "sm_ch" #["x"] #["y"] #[pbAttrInt "axis" 1]
  let gCh := pbGraph "sm_4d_ch" #[pbVITyped "x" #[1, 16, 1, 16]] #[pbVITyped "y" #[1, 16, 1, 16]] #[] #[nCh]
  checkOnnxConcurrent0Ulp "sm_4d_ch" (pbWrapModel 20 gCh) #[[1, 16, 1, 16]]
    #[mkSurfacePattern dCh 12 smallFp16Vals] [1, 16, 1, 16]

  -- 3D [1, 8, 16] axis=-1 (default axis omitted)
  let d3 ← dimsOfShape! "sm_3d" [1, 8, 16]
  let n3 := pbNode "Softmax" "sm_3d" #["x"] #["y"] #[]
  let g3 := pbGraph "sm_3d" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 16]] #[] #[n3]
  checkOnnxConcurrent0Ulp "sm_3d" (pbWrapModel 20 g3) #[[1, 8, 16]]
    #[mkSurfacePattern d3 13 smallFp16Vals] [1, 8, 16]

  -- 2D [1, 32] axis=-1 and 2D [4, 16] axis=-1
  let d2a ← dimsOfShape! "sm_2d_1x32" [1, 32]
  let n2a := pbNode "Softmax" "sm_2d_1x32" #["x"] #["y"] #[pbAttrInt "axis" (-1)]
  let g2a := pbGraph "sm_2d_1x32" #[pbVITyped "x" #[1, 32]] #[pbVITyped "y" #[1, 32]] #[] #[n2a]
  checkOnnxConcurrent0Ulp "sm_2d_1x32" (pbWrapModel 20 g2a) #[[1, 32]]
    #[mkSurfacePattern d2a 14 smallFp16Vals] [1, 32]

  let d2b ← dimsOfShape! "sm_2d_4x16" [4, 16]
  let n2b := pbNode "Softmax" "sm_2d_4x16" #["x"] #["y"] #[pbAttrInt "axis" (-1)]
  let g2b := pbGraph "sm_2d_4x16" #[pbVITyped "x" #[4, 16]] #[pbVITyped "y" #[4, 16]] #[] #[n2b]
  checkOnnxConcurrent0Ulp "sm_2d_4x16" (pbWrapModel 20 g2b) #[[4, 16]]
    #[mkSurfacePattern d2b 15 smallFp16Vals] [4, 16]

private def testSoftmaxVitTiny197CompileAndNegative (_ : Unit) : Except String Unit := do
  -- Compile-only verification of ViT-Tiny attention shape [1, 3, 197, 197] axis=-1
  let nVit := pbNode "Softmax" "sm_vit197" #["x"] #["y"] #[pbAttrInt "axis" (-1)]
  let gVit := pbGraph "sm_vit197" #[pbVITyped "x" #[1, 3, 197, 197]] #[pbVITyped "y" #[1, 3, 197, 197]] #[] #[nVit]
  let rawVit := pbWrapModel 20 gVit
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawVit { target := tgt }
    let _ ← buildConcurrentTraces s!"sm_vit197/{tgt.name}" chain

  -- Negative test rejecting opset 12
  let n12 := pbNode "Softmax" "sm_op12" #["x"] #["y"] #[pbAttrInt "axis" (-1)]
  let g12 := pbGraph "sm_op12" #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 3, 16, 16]] #[] #[n12]
  let raw12 := pbWrapModel 12 g12
  let d ← dimsOfShape! "sm_op12" [1, 3, 16, 16]
  let xSurf := mkSurfacePattern d 16 smallFp16Vals
  expectOnnxReject "sm_op12" raw12 #[xSurf] "opset 12 Softmax"

-- ============================================================================
-- 5. LayerNormalization (opset 17 / 20: with bias, without bias, eps=0, opset 16 reject)
-- ============================================================================

private def testLayerNormTokensFirst (_ : Unit) : Except String Unit := do
  let scaleWords := mkDetFp16Words 32 17 posFp16Vals
  let biasWords := mkDetFp16Words 32 18 smallFp16Vals
  let scaleInit := pbTensorFp16Raw "gamma" #[32] scaleWords
  let biasInit := pbTensorFp16Raw "beta" #[32] biasWords
  let dX ← dimsOfShape! "ln_3d" [1, 16, 32]
  let xSurf := mkSurfacePattern dX 19 neNormFp16Vals

  -- With Scale + B, default eps=1e-5, opset 17
  let nFull := pbNode "LayerNormalization" "ln_full" #["x", "gamma", "beta"] #["y"] #[pbAttrInt "axis" (-1)]
  let gFull := pbGraph "ln_full" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 32]] #[scaleInit, biasInit] #[nFull]
  checkOnnxConcurrent0Ulp "ln_full_op17" (pbWrapModel 17 gFull) #[[1, 16, 32]] #[xSurf] [1, 16, 32]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"ln_full_op17/{tgt.name}: expected non-empty constantsBlob for LayerNorm FP16 Scale/B initializers")

  -- Without bias (2 inputs), opset 20
  let nNoB := pbNode "LayerNormalization" "ln_nobias" #["x", "gamma"] #["y"] #[pbAttrInt "axis" (-1)]
  let gNoB := pbGraph "ln_nobias" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 32]] #[scaleInit] #[nNoB]
  checkOnnxConcurrent0Ulp "ln_nobias_2in" (pbWrapModel 20 gNoB) #[[1, 16, 32]] #[xSurf] [1, 16, 32]

  -- With empty bias name "" and explicit eps=0.0 (verifies unconditional scalarAdd(0x0000) parity)
  let nEmptyB := pbNode "LayerNormalization" "ln_empty_b_eps0" #["x", "gamma", ""] #["y"]
    #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 0.0]
  let gEmptyB := pbGraph "ln_empty_b_eps0" #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 16, 32]] #[scaleInit] #[nEmptyB]
  checkOnnxConcurrent0Ulp "ln_empty_b_eps0" (pbWrapModel 20 gEmptyB) #[[1, 16, 32]] #[xSurf] [1, 16, 32]

  -- Negative test rejecting opset 16
  let raw16 := pbWrapModel 16 gFull
  expectOnnxReject "ln_op16" raw16 #[xSurf] "opset 16 LayerNormalization"

-- ============================================================================
-- 6. Compact 1-Block Channels-First ViT Backbone Fixture (Single-Input ONNX, opset 20, 0-ULP)
-- ============================================================================

/-- Append a channels-first LayerNorm subgraph (`[1, 24, 1, 17] -> [1, 24, 1, 17]`):
    `ReduceMean(axis=1)` -> `Sub` -> `Mul(d, d)` -> `ReduceMean(axis=1)` -> `Add(eps)` ->
    `Sqrt` -> `Reciprocal` -> `Mul` -> `Mul(gamma)` -> `Add(beta)`. -/
private def emitChannelsFirstLn (pfx inName outName axesName epsName : String) (seed : Nat)
    (inits : Array ProtoBuilder) (nodes : Array ProtoBuilder) :
    Array ProtoBuilder × Array ProtoBuilder :=
  let gName := s!"{pfx}_gamma"
  let bName := s!"{pfx}_beta"
  let gammaInit := pbTensorFp16Raw gName #[1, 24, 1, 1] (mkDetFp16Words 24 seed posFp16Vals)
  let betaInit := pbTensorFp16Raw bName #[1, 24, 1, 1] (mkDetFp16Words 24 (seed + 1) smallFp16Vals)
  let meanName := s!"{pfx}_mean"
  let diffName := s!"{pfx}_diff"
  let sqName := s!"{pfx}_sq"
  let varName := s!"{pfx}_var"
  let varEpsName := s!"{pfx}_vareps"
  let stdName := s!"{pfx}_std"
  let invStdName := s!"{pfx}_invstd"
  let normName := s!"{pfx}_norm"
  let scaledName := s!"{pfx}_scaled"
  let lnNodes : Array ProtoBuilder := #[
    pbNode "ReduceMean" s!"{pfx}_rm1" #[inName, axesName] #[meanName] #[pbAttrInt "keepdims" 1],
    pbNode "Sub" s!"{pfx}_sub" #[inName, meanName] #[diffName] #[],
    pbNode "Mul" s!"{pfx}_sq" #[diffName, diffName] #[sqName] #[],
    pbNode "ReduceMean" s!"{pfx}_rm2" #[sqName, axesName] #[varName] #[pbAttrInt "keepdims" 1],
    pbNode "Add" s!"{pfx}_add_eps" #[varName, epsName] #[varEpsName] #[],
    pbNode "Sqrt" s!"{pfx}_sqrt" #[varEpsName] #[stdName] #[],
    pbNode "Reciprocal" s!"{pfx}_rcp" #[stdName] #[invStdName] #[],
    pbNode "Mul" s!"{pfx}_norm" #[diffName, invStdName] #[normName] #[],
    pbNode "Mul" s!"{pfx}_scale" #[normName, gName] #[scaledName] #[],
    pbNode "Add" s!"{pfx}_bias" #[scaledName, bName] #[outName] #[]
  ]
  (inits ++ #[gammaInit, betaInit], nodes ++ lnNodes)

private def buildVit1BlockOnnx (_ : Unit) : ByteArray := Id.run do
  let mut inits : Array ProtoBuilder := #[]
  let mut nodes : Array ProtoBuilder := #[]

  -- Shared static shape/axis/scalar initializers
  let clsInit := pbTensorFp16Raw "cls_token" #[1, 24, 1, 1] (mkDetFp16Words 24 30 smallFp16Vals)
  let posInit := pbTensorFp16Raw "pos_embed" #[1, 24, 1, 17] (mkDetFp16Words (24 * 17) 31 smallFp16Vals)
  let axCh1 := pbI64RawTensor "axes_ch1" #[1] #[1]
  let epsInit := pbTensorFp16Raw "ln_eps" #[1] #[0x1400] -- 2^-10 ~= 9.77e-4, finite positive FP16
  let shHeads := pbI64RawTensor "sh_heads" #[4] #[1, 3, 8, 17]
  let shFlat := pbI64RawTensor "sh_flat" #[4] #[1, 24, 1, 17]
  let qkScaleInit := pbTensorFp16Raw "qk_scale" #[1] #[0x35a8] -- ~= 1 / sqrt(8) = 0.353515625
  let slStarts := pbI64RawTensor "cls_starts" #[1] #[0]
  let slEnds := pbI64RawTensor "cls_ends" #[1] #[1]
  let slAxes := pbI64RawTensor "cls_axes" #[1] #[3]
  let slSteps := pbI64RawTensor "cls_steps" #[1] #[1]
  let shCls2d := pbI64RawTensor "sh_cls_2d" #[2] #[1, 24]
  inits := inits ++ #[clsInit, posInit, axCh1, epsInit, shHeads, shFlat, qkScaleInit,
                      slStarts, slEnds, slAxes, slSteps, shCls2d]

  -- Concat(cls_token [1, 24, 1, 1], patches [1, 24, 1, 16], axis=3) -> [1, 24, 1, 17]
  nodes := nodes.push (pbNode "Concat" "concat_cls" #["cls_token", "patches"] #["tok0"] #[pbAttrInt "axis" 3])
  -- Add(pos_embed [1, 24, 1, 17]) -> [1, 24, 1, 17]
  nodes := nodes.push (pbNode "Add" "add_pos" #["tok0", "pos_embed"] #["x0"] #[])

  -- Channels-First LN1
  let (inits1, nodes1) := emitChannelsFirstLn "ln1" "x0" "ln1_out" "axes_ch1" "ln_eps" 32 inits nodes
  inits := inits1
  nodes := nodes1

  -- MHSA: Conv 1x1 Q/K/V (24 -> 24)
  let conv1x1Attrs := #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]
  for (tag, seed) in #[("q", 40), ("k", 42), ("v", 44)] do
    let wInit := pbTensorFp16Raw s!"w_{tag}" #[24, 24, 1, 1] (mkDetFp16Words (24 * 24) seed smallFp16Vals)
    let bInit := pbTensorFp16Raw s!"b_{tag}" #[24] (mkDetFp16Words 24 (seed + 1) smallFp16Vals)
    inits := inits ++ #[wInit, bInit]
    nodes := nodes.push (pbNode "Conv" s!"conv_{tag}" #["ln1_out", s!"w_{tag}", s!"b_{tag}"] #[s!"{tag}_proj"] conv1x1Attrs)
    nodes := nodes.push (pbNode "Reshape" s!"rsh_{tag}" #[s!"{tag}_proj", "sh_heads"] #[s!"{tag}_h"] #[])

  -- Q_t = Transpose(Q_h, [0, 1, 3, 2]) : [1, 3, 17, 8]; MatMul(Q_t, K_h) -> [1, 3, 17, 17]
  nodes := nodes.push (pbNode "Transpose" "tr_q" #["q_h"] #["q_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "MatMul" "mm_qk" #["q_t", "k_h"] #["qk_raw"] #[])
  nodes := nodes.push (pbNode "Mul" "scale_qk" #["qk_raw", "qk_scale"] #["qk_scaled"] #[])
  nodes := nodes.push (pbNode "Softmax" "sm_attn" #["qk_scaled"] #["attn_probs"] #[pbAttrInt "axis" (-1)])

  -- V_t = Transpose(V_h, [0, 1, 3, 2]) : [1, 3, 17, 8]; MatMul(attn_probs, V_t) -> [1, 3, 17, 8]
  nodes := nodes.push (pbNode "Transpose" "tr_v" #["v_h"] #["v_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "MatMul" "mm_av" #["attn_probs", "v_t"] #["av_t"] #[])
  nodes := nodes.push (pbNode "Transpose" "tr_av" #["av_t"] #["av_h"] #[pbAttrInts "perm" #[0, 1, 3, 2]])
  nodes := nodes.push (pbNode "Reshape" "rsh_av" #["av_h", "sh_flat"] #["av_flat"] #[])

  -- Out-proj Conv 1x1 (24 -> 24) + Residual Add
  let wOut := pbTensorFp16Raw "w_out" #[24, 24, 1, 1] (mkDetFp16Words (24 * 24) 46 smallFp16Vals)
  let bOut := pbTensorFp16Raw "b_out" #[24] (mkDetFp16Words 24 47 smallFp16Vals)
  inits := inits ++ #[wOut, bOut]
  nodes := nodes.push (pbNode "Conv" "conv_out" #["av_flat", "w_out", "b_out"] #["attn_out"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Add" "res1" #["x0", "attn_out"] #["x1"] #[])

  -- Channels-First LN2 -> MLP (Conv 1x1 24->48 -> Gelu -> Conv 1x1 48->24) + Residual Add
  let (inits2, nodes2) := emitChannelsFirstLn "ln2" "x1" "ln2_out" "axes_ch1" "ln_eps" 50 inits nodes
  inits := inits2
  nodes := nodes2
  let wFc1 := pbTensorFp16Raw "w_fc1" #[48, 24, 1, 1] (mkDetFp16Words (48 * 24) 52 smallFp16Vals)
  let bFc1 := pbTensorFp16Raw "b_fc1" #[48] (mkDetFp16Words 48 53 smallFp16Vals)
  let wFc2 := pbTensorFp16Raw "w_fc2" #[24, 48, 1, 1] (mkDetFp16Words (24 * 48) 54 smallFp16Vals)
  let bFc2 := pbTensorFp16Raw "b_fc2" #[24] (mkDetFp16Words 24 55 smallFp16Vals)
  inits := inits ++ #[wFc1, bFc1, wFc2, bFc2]
  nodes := nodes.push (pbNode "Conv" "mlp_fc1" #["ln2_out", "w_fc1", "b_fc1"] #["mlp_h1"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Gelu" "mlp_gelu" #["mlp_h1"] #["mlp_act"] #[])
  nodes := nodes.push (pbNode "Conv" "mlp_fc2" #["mlp_act", "w_fc2", "b_fc2"] #["mlp_out"] conv1x1Attrs)
  nodes := nodes.push (pbNode "Add" "res2" #["x1", "mlp_out"] #["x2"] #[])

  -- Final Channels-First LN -> Slice token 0 -> Reshape [1, 24] -> Gemm classifier (24 -> 10)
  let (inits3, nodes3) := emitChannelsFirstLn "lnf" "x2" "lnf_out" "axes_ch1" "ln_eps" 60 inits nodes
  inits := inits3
  nodes := nodes3
  nodes := nodes.push (pbNode "Slice" "slice_cls" #["lnf_out", "cls_starts", "cls_ends", "cls_axes", "cls_steps"] #["cls_4d"] #[])
  nodes := nodes.push (pbNode "Reshape" "rsh_cls" #["cls_4d", "sh_cls_2d"] #["cls_2d"] #[])
  let wHead := pbTensorFp16Raw "w_head" #[10, 24] (mkDetFp16Words (10 * 24) 62 smallFp16Vals)
  let bHead := pbTensorFp16Raw "b_head" #[10] (mkDetFp16Words 10 63 smallFp16Vals)
  inits := inits ++ #[wHead, bHead]
  nodes := nodes.push (pbNode "Gemm" "cls_head" #["cls_2d", "w_head", "b_head"] #["logits"] #[pbAttrInt "transB" 1])

  let g := pbGraph "vit_1block_cf"
    #[pbVITyped "patches" #[1, 24, 1, 16]]
    #[pbVITyped "logits" #[1, 10]]
    inits nodes
  pbWrapModel 20 g

private def testVit1BlockChannelsFirst (_ : Unit) : Except String Unit := do
  let raw := buildVit1BlockOnnx ()
  -- Verify `fuseMatmulTransposeBitExactLoop` fuses `Transpose(Q) @ K` into `.matmul true false _`
  let model ← parseOnnx raw
  let g0 ← lowerOnnxToCore model .h17
  let g1 := (fuseConvActBitExactCore g0).1
  let g2 := viewSimplify (dce g1) compileOnnxViewFuel
  let (g3, fusedCount) := fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0
  if fusedCount < 1 then
    throw s!"vit_1block: expected fuseMatmulTransposeBitExactLoop fusedCount >= 1, got {fusedCount}"
  let hasTrA := g3.nodes.any fun nd =>
    match nd.op with
    | .matmul true false _ => true
    | _ => false
  if !hasTrA then
    throw "vit_1block: expected fused .matmul true false _ from Transpose(Q) @ K"

  -- Full E2E compile + verifyAndSealChain + strict footprint verification + 0-ULP concurrent execution
  let dIn ← dimsOfShape! "vit_1block" [1, 24, 1, 16]
  let xSurf := mkSurfacePattern dIn 70 smallFp16Vals
  checkOnnxConcurrent0Ulp "vit_1block" raw #[[1, 24, 1, 16]] #[xSurf] [1, 10]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"vit_1block/{tgt.name}: expected non-empty constantsBlob for ViT FP16 weights/params")
    (memoized := true)

-- ============================================================================
-- 7. Tanh (opset >= 6: 4D / 3D / 2D, Conv + Tanh fusion, Conv1D + Tanh, negatives)
-- ============================================================================

private def testTanhShapesAndFusion (_ : Unit) : Except String Unit := do
  -- 7a. Standalone Tanh across 4D [1, 4, 2, 4], 3D [1, 8, 16], 2D [4, 8]
  let cases : Array (String × List Nat × Array Int × Nat) := #[
    ("tanh_4d", [1, 4, 2, 4], #[1, 4, 2, 4], 81),
    ("tanh_3d", [1, 8, 16], #[1, 8, 16], 82),
    ("tanh_2d", [4, 8], #[4, 8], 83)
  ]
  for (lbl, sh, dims, seed) in cases do
    let nd := pbNode "Tanh" lbl #["x"] #["y"] #[]
    let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[nd]
    let d ← dimsOfShape! lbl sh
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 7 g) #[sh] #[mkSurfacePattern d seed neNormFp16Vals] sh

  -- 7b. 2D Conv + Tanh fused bit-exact via fuseConvActBitExactCore
  let dC2 ← dimsOfShape! "conv2d_tanh" [1, 4, 2, 4]
  let xC2 := mkSurfacePattern dC2 84 smallFp16Vals
  let wC2 := pbTensorFp16Raw "w" #[4, 4, 1, 1] (mkDetFp16Words (4 * 4) 85 smallFp16Vals)
  let bC2 := pbTensorFp16Raw "b" #[4] (mkDetFp16Words 4 86 smallFp16Vals)
  let nConv2 := pbNode "Conv" "c2" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]]
  let nTanh2 := pbNode "Tanh" "t2" #["h"] #["y"] #[]
  let gC2 := pbGraph "conv2d_tanh" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]]
    #[wC2, bC2] #[nConv2, nTanh2]
  checkOnnxConcurrent0Ulp "conv2d_tanh_fused" (pbWrapModel 20 gC2) #[[1, 4, 2, 4]] #[xC2] [1, 4, 2, 4]
    (checkChain := fun tgt chain => do
      match chain.kind with
      | .dag vc =>
        let hasFusedTanh := vc.prog.graph.nodes.any fun nd =>
          match nd.op with
          | .neConv _ _ _ _ _ _ _ _ _ _ (.lut .tanh) .. => true
          | _ => false
        let hasStandaloneAct := vc.prog.graph.nodes.any fun nd =>
          match nd.op with
          | .neAct .. => true
          | _ => false
        if !hasFusedTanh || hasStandaloneAct then
          throw s!"conv2d_tanh_fused/{tgt.name}: expected Conv+Tanh fused into neConv(.lut .tanh) with 0 standalone neAct"
      | .spatialTile _ =>
        throw s!"conv2d_tanh_fused/{tgt.name}: unexpected spatialTile chain")

  -- 7c. 1D Conv + Tanh 0-ULP E2E ([1, 8, 16] -> [1, 8, 16])
  let dC1 ← dimsOfShape! "conv1d_tanh" [1, 8, 16]
  let xC1 := mkSurfacePattern dC1 87 smallFp16Vals
  let wC1 := pbTensorFp16Raw "w" #[8, 8, 3] (mkDetFp16Words (8 * 8 * 3) 88 smallFp16Vals)
  let bC1 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 89 smallFp16Vals)
  let nConv1 := pbNode "Conv" "c1" #["x", "w", "b"] #["h"]
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "strides" #[1], pbAttrInts "pads" #[1, 1]]
  let nTanh1 := pbNode "Tanh" "t1" #["h"] #["y"] #[]
  let gC1 := pbGraph "conv1d_tanh" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 16]]
    #[wC1, bC1] #[nConv1, nTanh1]
  checkOnnxConcurrent0Ulp "conv1d_tanh_e2e" (pbWrapModel 20 gC1) #[[1, 8, 16]] #[xC1] [1, 8, 16]

private def testTanhNegative (_ : Unit) : Except String Unit := do
  let d ← dimsOfShape! "tanh_neg" [1, 4, 2, 4]
  let xSurf := mkSurfacePattern d 90 neNormFp16Vals
  -- Reject opset 5 (< 6)
  let nd5 := pbNode "Tanh" "t5" #["x"] #["y"] #[]
  let g5 := pbGraph "tanh_op5" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]] #[] #[nd5]
  expectOnnxReject "tanh_op5" (pbWrapModel 5 g5) #[xSurf] "opset 5 Tanh"
  -- Reject unsupported attribute
  let ndAttr := pbNode "Tanh" "tattr" #["x"] #["y"] #[pbAttrFloat "alpha" 1.0]
  let gAttr := pbGraph "tanh_attr" #[pbVITyped "x" #[1, 4, 2, 4]] #[pbVITyped "y" #[1, 4, 2, 4]] #[] #[ndAttr]
  expectOnnxReject "tanh_bad_attr" (pbWrapModel 20 gAttr) #[xSurf] "Tanh with attribute"

-- ============================================================================
-- 8. Sigmoid (rank-polymorphic 3D [1, 8, 16] and 2D [4, 8])
-- ============================================================================

private def testSigmoid3dAnd2d (_ : Unit) : Except String Unit := do
  let cases : Array (String × List Nat × Array Int × Nat) := #[
    ("sigmoid_3d", [1, 8, 16], #[1, 8, 16], 91),
    ("sigmoid_2d", [4, 8], #[4, 8], 92)
  ]
  for (lbl, sh, dims, seed) in cases do
    let nd := pbNode "Sigmoid" lbl #["x"] #["y"] #[]
    let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[] #[nd]
    let d ← dimsOfShape! lbl sh
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 20 g) #[sh] #[mkSurfacePattern d seed neNormFp16Vals] sh

-- ============================================================================
-- 9. GroupNormalization (opset >= 21: G=1 3D/4D, G=4 4D/3D, and negatives)
-- ============================================================================

private def testGroupNormPositive (_ : Unit) : Except String Unit := do
  let cases : Array (String × List Nat × Array Int × Nat × Nat × Nat) := #[
    ("gn_g1_3d_16x12", [1, 16, 12], #[1, 16, 12], 16, 1, 93),
    ("gn_g1_3d_288x8", [1, 288, 8], #[1, 288, 8], 288, 1, 94),
    ("gn_g1_4d_8x2x4", [1, 8, 2, 4], #[1, 8, 2, 4], 8, 1, 95),
    ("gn_g4_4d_8x2x4", [1, 8, 2, 4], #[1, 8, 2, 4], 8, 4, 96),
    ("gn_g4_3d_8x12", [1, 8, 12], #[1, 8, 12], 8, 4, 97)
  ]
  for (lbl, sh, dims, c, numGroups, seed) in cases do
    let scaleInit := pbTensorFp16Raw "scale" #[c] (mkDetFp16Words c (seed + 10) posFp16Vals)
    let biasInit := pbTensorFp16Raw "bias" #[c] (mkDetFp16Words c (seed + 20) smallFp16Vals)
    let nd := pbNode "GroupNormalization" lbl #["x", "scale", "bias"] #["y"]
      #[pbAttrInt "num_groups" numGroups]
    let g := pbGraph lbl #[pbVITyped "x" dims] #[pbVITyped "y" dims] #[scaleInit, biasInit] #[nd]
    let d ← dimsOfShape! lbl sh
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 21 g) #[sh] #[mkSurfacePattern d seed smallFp16Vals] sh
      (memoized := c > 32)

private def testGroupNormNegative (_ : Unit) : Except String Unit := do
  let d ← dimsOfShape! "gn_neg" [1, 8, 2, 4]
  let xSurf := mkSurfacePattern d 100 smallFp16Vals
  let scale8 := pbTensorFp16Raw "scale" #[8] (mkDetFp16Words 8 101 posFp16Vals)
  let bias8 := pbTensorFp16Raw "bias" #[8] (mkDetFp16Words 8 102 smallFp16Vals)
  let scale4 := pbTensorFp16Raw "scale" #[4] (mkDetFp16Words 4 103 posFp16Vals)
  let bias4 := pbTensorFp16Raw "bias" #[4] (mkDetFp16Words 4 104 smallFp16Vals)

  -- Reject opset 18 (< 21)
  let nOk := pbNode "GroupNormalization" "gn_ok" #["x", "scale", "bias"] #["y"] #[pbAttrInt "num_groups" 4]
  let gOk := pbGraph "gn_op18" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias8] #[nOk]
  expectOnnxReject "gn_op18" (pbWrapModel 18 gOk) #[xSurf] "opset 18 GroupNormalization"

  -- Reject C % G != 0 (C=8, G=3)
  let nDiv := pbNode "GroupNormalization" "gn_div" #["x", "scale", "bias"] #["y"] #[pbAttrInt "num_groups" 3]
  let gDiv := pbGraph "gn_div" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias8] #[nDiv]
  expectOnnxReject "gn_c_not_div_g" (pbWrapModel 21 gDiv) #[xSurf] "GroupNormalization C % G != 0"

  -- Reject negative epsilon
  let nNegEps := pbNode "GroupNormalization" "gn_negeps" #["x", "scale", "bias"] #["y"]
    #[pbAttrInt "num_groups" 4, pbAttrFloat "epsilon" (-1e-5)]
  let gNegEps := pbGraph "gn_negeps" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias8] #[nNegEps]
  expectOnnxReject "gn_neg_eps" (pbWrapModel 21 gNegEps) #[xSurf] "GroupNormalization negative epsilon"

  -- Reject NaN epsilon
  let nNanEps := pbNode "GroupNormalization" "gn_naneps" #["x", "scale", "bias"] #["y"]
    #[pbAttrInt "num_groups" 4, pbAttrFloat "epsilon" (0.0 / 0.0)]
  let gNanEps := pbGraph "gn_naneps" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias8] #[nNanEps]
  expectOnnxReject "gn_nan_eps" (pbWrapModel 21 gNanEps) #[xSurf] "GroupNormalization NaN epsilon"

  -- Reject stash_type = 0
  let nStash := pbNode "GroupNormalization" "gn_stash0" #["x", "scale", "bias"] #["y"]
    #[pbAttrInt "num_groups" 4, pbAttrInt "stash_type" 0]
  let gStash := pbGraph "gn_stash0" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias8] #[nStash]
  expectOnnxReject "gn_stash0" (pbWrapModel 21 gStash) #[xSurf] "GroupNormalization stash_type=0"

  -- Reject wrong scale shape [G] instead of [C]
  let gBadScale := pbGraph "gn_bad_scale" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale4, bias8] #[nOk]
  expectOnnxReject "gn_bad_scale_shape" (pbWrapModel 21 gBadScale) #[xSurf] "GroupNormalization scale shape [G]"

  -- Reject wrong bias shape [G] instead of [C]
  let gBadBias := pbGraph "gn_bad_bias" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] #[scale8, bias4] #[nOk]
  expectOnnxReject "gn_bad_bias_shape" (pbWrapModel 21 gBadBias) #[xSurf] "GroupNormalization bias shape [G]"

-- ============================================================================
-- 10. BatchNormalization (opset >= 9: 4D, 3D, Conv1D->BN->SiLU, and negatives)
-- ============================================================================

private def testBatchNormPositive (_ : Unit) : Except String Unit := do
  -- 10a. 4D [1, 8, 2, 4] (opset 9 with explicit epsilon, momentum, training_mode=0)
  let c4 : Nat := 8
  let sh4 : List Nat := [1, 8, 2, 4]
  let d4 ← dimsOfShape! "bn_4d" sh4
  let bn4Inits := #[
    pbTensorFp16Raw "scale" #[8] (mkDetFp16Words c4 110 posFp16Vals),
    pbTensorFp16Raw "b" #[8] (mkDetFp16Words c4 111 smallFp16Vals),
    pbTensorFp16Raw "mean" #[8] (mkDetFp16Words c4 112 smallFp16Vals),
    pbTensorFp16Raw "var" #[8] (mkDetFp16Words c4 113 posFp16Vals)
  ]
  let nBn4 := pbNode "BatchNormalization" "bn4" #["x", "scale", "b", "mean", "var"] #["y"]
    #[pbAttrFloat "epsilon" 1e-3, pbAttrFloat "momentum" 0.9, pbAttrInt "training_mode" 0]
  let gBn4 := pbGraph "bn_4d" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] bn4Inits #[nBn4]
  checkOnnxConcurrent0Ulp "bn_4d_8x2x4" (pbWrapModel 9 gBn4) #[sh4] #[mkSurfacePattern d4 114 smallFp16Vals] sh4

  -- 10b. 3D [1, 16, 12] (opset 15, default attrs)
  let c3 : Nat := 16
  let sh3 : List Nat := [1, 16, 12]
  let d3 ← dimsOfShape! "bn_3d" sh3
  let bn3Inits := #[
    pbTensorFp16Raw "scale" #[16] (mkDetFp16Words c3 115 posFp16Vals),
    pbTensorFp16Raw "b" #[16] (mkDetFp16Words c3 116 smallFp16Vals),
    pbTensorFp16Raw "mean" #[16] (mkDetFp16Words c3 117 smallFp16Vals),
    pbTensorFp16Raw "var" #[16] (mkDetFp16Words c3 118 posFp16Vals)
  ]
  let nBn3 := pbNode "BatchNormalization" "bn3" #["x", "scale", "b", "mean", "var"] #["y"] #[]
  let gBn3 := pbGraph "bn_3d" #[pbVITyped "x" #[1, 16, 12]] #[pbVITyped "y" #[1, 16, 12]] bn3Inits #[nBn3]
  checkOnnxConcurrent0Ulp "bn_3d_16x12" (pbWrapModel 15 gBn3) #[sh3] #[mkSurfacePattern d3 119 smallFp16Vals] sh3

  -- 10c. Conformer conv-module core: Conv1D(k=9, g=8, pads=[4,4]) -> BatchNormalization -> Sigmoid * Mul
  let shC : List Nat := [1, 8, 16]
  let dC ← dimsOfShape! "conv1d_bn_silu" shC
  let compInits := #[
    pbTensorFp16Raw "dw_w" #[8, 1, 9] (mkDetFp16Words (8 * 1 * 9) 120 smallFp16Vals),
    pbTensorFp16Raw "dw_b" #[8] (mkDetFp16Words 8 121 smallFp16Vals),
    pbTensorFp16Raw "bn_scale" #[8] (mkDetFp16Words 8 122 posFp16Vals),
    pbTensorFp16Raw "bn_b" #[8] (mkDetFp16Words 8 123 smallFp16Vals),
    pbTensorFp16Raw "bn_mean" #[8] (mkDetFp16Words 8 124 smallFp16Vals),
    pbTensorFp16Raw "bn_var" #[8] (mkDetFp16Words 8 125 posFp16Vals)
  ]
  let compNodes := #[
    pbNode "Conv" "dw_conv1d" #["x", "dw_w", "dw_b"] #["c_out"]
      #[pbAttrInts "kernel_shape" #[9], pbAttrInts "pads" #[4, 4], pbAttrInt "group" 8],
    pbNode "BatchNormalization" "bn" #["c_out", "bn_scale", "bn_b", "bn_mean", "bn_var"] #["bn_out"]
      #[pbAttrFloat "epsilon" 1e-5],
    pbNode "Sigmoid" "sig" #["bn_out"] #["sig_out"] #[],
    pbNode "Mul" "silu_mul" #["bn_out", "sig_out"] #["y"] #[]
  ]
  let gComp := pbGraph "conv1d_bn_silu" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 16]]
    compInits compNodes
  checkOnnxConcurrent0Ulp "conv1d_bn_silu" (pbWrapModel 15 gComp) #[shC]
    #[mkSurfacePattern dC 126 smallFp16Vals] shC

private def testBatchNormNegative (_ : Unit) : Except String Unit := do
  let d ← dimsOfShape! "bn_neg" [1, 8, 2, 4]
  let xSurf := mkSurfacePattern d 130 smallFp16Vals
  let scale8 := pbTensorFp16Raw "scale" #[8] (mkDetFp16Words 8 131 posFp16Vals)
  let b8 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 132 smallFp16Vals)
  let mean8 := pbTensorFp16Raw "mean" #[8] (mkDetFp16Words 8 133 smallFp16Vals)
  let var8 := pbTensorFp16Raw "var" #[8] (mkDetFp16Words 8 134 posFp16Vals)
  let scale9 := pbTensorFp16Raw "scale" #[9] (mkDetFp16Words 9 135 posFp16Vals)
  let inits8 := #[scale8, b8, mean8, var8]

  -- Reject opset 8 (< 9)
  let nOk := pbNode "BatchNormalization" "bn_ok" #["x", "scale", "b", "mean", "var"] #["y"] #[]
  let gOp8 := pbGraph "bn_op8" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] inits8 #[nOk]
  expectOnnxReject "bn_op8" (pbWrapModel 8 gOp8) #[xSurf] "opset 8 BatchNormalization"

  -- Reject training_mode = 1
  let nTrain := pbNode "BatchNormalization" "bn_train" #["x", "scale", "b", "mean", "var"] #["y"]
    #[pbAttrInt "training_mode" 1]
  let gTrain := pbGraph "bn_train" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] inits8 #[nTrain]
  expectOnnxReject "bn_train_mode1" (pbWrapModel 15 gTrain) #[xSurf] "BatchNormalization training_mode=1"

  -- Reject negative epsilon
  let nNegEps := pbNode "BatchNormalization" "bn_negeps" #["x", "scale", "b", "mean", "var"] #["y"]
    #[pbAttrFloat "epsilon" (-1e-5)]
  let gNegEps := pbGraph "bn_negeps" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] inits8 #[nNegEps]
  expectOnnxReject "bn_neg_eps" (pbWrapModel 15 gNegEps) #[xSurf] "BatchNormalization negative epsilon"

  -- Reject NaN epsilon
  let nNanEps := pbNode "BatchNormalization" "bn_naneps" #["x", "scale", "b", "mean", "var"] #["y"]
    #[pbAttrFloat "epsilon" (0.0 / 0.0)]
  let gNanEps := pbGraph "bn_naneps" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] inits8 #[nNanEps]
  expectOnnxReject "bn_nan_eps" (pbWrapModel 15 gNanEps) #[xSurf] "BatchNormalization NaN epsilon"

  -- Reject wrong param shape [C+1]
  let gBadSh := pbGraph "bn_bad_shape" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]]
    #[scale9, b8, mean8, var8] #[nOk]
  expectOnnxReject "bn_wrong_param_shape" (pbWrapModel 15 gBadSh) #[xSurf] "BatchNormalization scale shape [C+1]"

  -- Reject bad arity (4 inputs)
  let nArity := pbNode "BatchNormalization" "bn_arity4" #["x", "scale", "b", "mean"] #["y"] #[]
  let gArity := pbGraph "bn_arity4" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]]
    #[scale8, b8, mean8] #[nArity]
  expectOnnxReject "bn_arity4" (pbWrapModel 15 gArity) #[xSurf] "BatchNormalization 4 inputs"

  -- Reject unknown attribute
  let nUnk := pbNode "BatchNormalization" "bn_unk" #["x", "scale", "b", "mean", "var"] #["y"]
    #[pbAttrInt "spatial" 1]
  let gUnk := pbGraph "bn_unk" #[pbVITyped "x" #[1, 8, 2, 4]] #[pbVITyped "y" #[1, 8, 2, 4]] inits8 #[nUnk]
  expectOnnxReject "bn_unknown_attr" (pbWrapModel 15 gUnk) #[xSurf] "BatchNormalization unknown attribute"

public def runOnnxNormActTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx-norm-act: Gelu opset 20 (4D, 3D, 2D) 0-ULP" testGeluShapes,
    fun () => runCheck "onnx-norm-act: Gelu negative (opset 19 & approximate='tanh')" testGeluNegative,
    fun () => runCheck "onnx-norm-act: Reciprocal & Sqrt (4D, 3D, 2D) 0-ULP" testReciprocalAndSqrt,
    fun () => runCheck "onnx-norm-act: ReduceMean ViT [1,192,1,16] axis=1 (opset 13 & 18) 0-ULP" testReduceMeanOpset13And18,
    fun () => runCheck "onnx-norm-act: ReduceMean spatial keepdims=1/0, 3D axis=-1, opset 18 noop 0-ULP" testReduceMeanSpatialAnd3d,
    fun () => runCheck "onnx-norm-act: Softmax (4D attn, 4D ch, 3D, 2D [1,32] & [4,16]) 0-ULP" testSoftmaxShapes,
    fun () => runCheck "onnx-norm-act: Softmax ViT-Tiny [1,3,197,197] compile+verify & opset 12 reject" testSoftmaxVitTiny197CompileAndNegative,
    fun () => runCheck "onnx-norm-act: LayerNormalization opset 17/20 (bias, no-bias, eps=0, opset 16 reject) 0-ULP" testLayerNormTokensFirst,
    fun () => runCheck "onnx-norm-act: Compact 1-Block Channels-First ViT Backbone (opset 20, fused Q^T@K) 0-ULP" testVit1BlockChannelsFirst,
    fun () => runCheck "onnx-norm-act: Tanh opset 7 (4D, 3D, 2D, fused Conv+Tanh, Conv1D+Tanh) 0-ULP" testTanhShapesAndFusion,
    fun () => runCheck "onnx-norm-act: Tanh negative (opset 5 & bad attribute)" testTanhNegative,
    fun () => runCheck "onnx-norm-act: Sigmoid 3D [1,8,16] & 2D [4,8] 0-ULP" testSigmoid3dAnd2d,
    fun () => runCheck "onnx-norm-act: GroupNormalization opset 21 (G=1 3D/4D, G=4 4D/3D) 0-ULP" testGroupNormPositive,
    fun () => runCheck "onnx-norm-act: GroupNormalization negative (opset 18, C%G!=0, neg/NaN eps, stash_type=0, [G] params)" testGroupNormNegative,
    fun () => runCheck "onnx-norm-act: BatchNormalization opset 9/15 (4D, 3D, Conv1D->BN->Sigmoid*Mul) 0-ULP" testBatchNormPositive,
    fun () => runCheck "onnx-norm-act: BatchNormalization negative (opset 8, training_mode=1, neg/NaN eps, [C+1], arity 4, unknown attr)" testBatchNormNegative
  ]

end OnnxNormActTests
