module

public import Test.Harness
import Test.OnnxCommon
import Vane.Frontend.Lower
import Vane.IR.Passes.CoreFuse
import Vane.Spec.FrozenUnifiedChain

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
open OnnxCommon

/-!
# Verified ONNX Tensor Ops (Views, MatMul & Const-Binary) E2E Tests (`Test.OnnxTensorOps`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` (dispatching directly to `runUnifiedChainConcurrent`)
vs `evalOnnxBytes` across `h16` and `h17`:
1. `Reshape`: 4D↔3D↔2D with `0` and `-1` dims, both `int64Data` and little-endian `rawData`.
2. `Transpose`: 4D `[1, 3, 16, 64] -> [1, 3, 64, 16]` explicit `perm` and default reverse `perm`.
3. `Slice` (opset 13): 3D `H=1` CLS extraction, negative `starts`/`ends`/`axes`, `INT64_MAX`
   `ends`, optional `axes`/`steps`, plus negative test rejecting opset 9.
4. General `Concat`: 3D `H=1` `axis=1` and 4D `axis=3` W-concat with FP16 `cls_token`
   initializer (`!constantsBlob.isEmpty`).
5. Dynamic batched `MatMul` + `fuseMatmulTransposeBitExactLoop`: 2D, 3D, 4D attention-shaped
   `Q @ Transpose(K)` (verifying fusion into `trB = true`), and activation × FP16 initializer.
6. Constant-operand `Add`/`Sub`/`Mul`/`Div` (uniform scalar PE fast path with
   `constantsBlob.isEmpty` and non-uniform `pos_embed` / channel scale with
   `!constantsBlob.isEmpty`, both operand orders) plus activation × activation `Div`.
-/

namespace OnnxTensorOpsTests

-- ============================================================================
-- 1. Reshape (4D <-> 3D <-> 2D with 0 and -1, int64Data & rawData)
-- ============================================================================

private def testReshapeInt64Data : Except String Unit := do
  -- [1, 2, 4, 8] -> Reshape([0, 8, -1]) -> [1, 8, 8] -> Reshape([8, -1]) -> [8, 8] -> Reshape([1, 4, 2, 8])
  let s1 := pbI64Tensor "s1" #[3] #[0, 8, -1]
  let s2 := pbI64Tensor "s2" #[2] #[8, -1]
  let s3 := pbI64Tensor "s3" #[4] #[1, 4, 2, 8]
  let n1 := pbNode "Reshape" "r1" #["x", "s1"] #["h1"] #[]
  let n2 := pbNode "Reshape" "r2" #["h1", "s2"] #["h2"] #[pbAttrInt "allowzero" 0]
  let n3 := pbNode "Reshape" "r3" #["h2", "s3"] #["y"] #[pbAttrInt "allowzero" 1]
  let g := pbGraph "reshape_int64data"
    #[pbVITyped "x" #[1, 2, 4, 8]] #[pbVITyped "y" #[1, 4, 2, 8]]
    #[s1, s2, s3] #[n1, n2, n3]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "reshape_int64data" [1, 2, 4, 8]
  let xSurf := mkSurfacePattern inD 1 neNormFp16Vals
  checkOnnxConcurrent0Ulp "reshape_int64data" raw #[[1, 2, 4, 8]] #[xSurf] [1, 4, 2, 8]

private def testReshapeRawData : Except String Unit := do
  -- Same 4D -> 3D -> 2D -> 4D chain using little-endian raw_data INT64 initializers (W=32 contiguous)
  let s1 := pbI64RawTensor "s1" #[3] #[0, -1, 32]
  let s2 := pbI64RawTensor "s2" #[2] #[-1, 32]
  let s3 := pbI64RawTensor "s3" #[4] #[1, 4, 2, 32]
  let n1 := pbNode "Reshape" "r1" #["x", "s1"] #["h1"] #[]
  let n2 := pbNode "Reshape" "r2" #["h1", "s2"] #["h2"] #[]
  let n3 := pbNode "Reshape" "r3" #["h2", "s3"] #["y"] #[]
  let g := pbGraph "reshape_rawdata"
    #[pbVITyped "x" #[1, 2, 4, 32]] #[pbVITyped "y" #[1, 4, 2, 32]]
    #[s1, s2, s3] #[n1, n2, n3]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "reshape_rawdata" [1, 2, 4, 32]
  let xSurf := mkSurfacePattern inD 2 neNormFp16Vals
  checkOnnxConcurrent0Ulp "reshape_rawdata" raw #[[1, 2, 4, 32]] #[xSurf] [1, 4, 2, 32]

private def testReshape2dOutput : Except String Unit := do
  -- 4D [1, 4, 2, 8] -> 2D [8, 8] output (exercises 2D surface lifting on output)
  let s1 := pbI64RawTensor "s1" #[2] #[8, -1]
  let n1 := pbNode "Reshape" "r1" #["x", "s1"] #["y"] #[]
  let g := pbGraph "reshape_4d_to_2d"
    #[pbVITyped "x" #[1, 4, 2, 8]] #[pbVITyped "y" #[8, 8]]
    #[s1] #[n1]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "reshape_4d_to_2d" [1, 4, 2, 8]
  let xSurf := mkSurfacePattern inD 3 neNormFp16Vals
  checkOnnxConcurrent0Ulp "reshape_4d_to_2d" raw #[[1, 4, 2, 8]] #[xSurf] [8, 8]

-- ============================================================================
-- 2. Transpose (4D explicit perm and default reverse perm)
-- ============================================================================

private def testTranspose4dExplicit : Except String Unit := do
  let n1 := pbNode "Transpose" "t1" #["x"] #["y"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let g := pbGraph "transpose_4d"
    #[pbVITyped "x" #[1, 3, 16, 64]] #[pbVITyped "y" #[1, 3, 64, 16]]
    #[] #[n1]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "transpose_4d" [1, 3, 16, 64]
  let xSurf := mkSurfacePattern inD 4 neNormFp16Vals
  checkOnnxConcurrent0Ulp "transpose_4d" raw #[[1, 3, 16, 64]] #[xSurf] [1, 3, 64, 16]

private def testTransposeDefaultReverse : Except String Unit := do
  -- 4D [1, 4, 8, 1] with omitted `perm` -> defaults to reverse [3, 2, 1, 0] -> [1, 8, 4, 1]
  let n4 := pbNode "Transpose" "t4d" #["x"] #["y"] #[]
  let g4 := pbGraph "transpose_4d_rev"
    #[pbVITyped "x" #[1, 4, 8, 1]] #[pbVITyped "y" #[1, 8, 4, 1]]
    #[] #[n4]
  let raw4 := pbWrapModel 17 g4
  let inD4 ← dimsOfShape! "transpose_4d_rev" [1, 4, 8, 1]
  let xSurf4 := mkSurfacePattern inD4 5 neNormFp16Vals
  checkOnnxConcurrent0Ulp "transpose_4d_rev" raw4 #[[1, 4, 8, 1]] #[xSurf4] [1, 8, 4, 1]
  -- 2D [4, 8] with omitted `perm` -> defaults to reverse [1, 0] -> [8, 4]
  let n2 := pbNode "Transpose" "t2d" #["x"] #["y"] #[]
  let g2 := pbGraph "transpose_2d_rev"
    #[pbVITyped "x" #[4, 8]] #[pbVITyped "y" #[8, 4]]
    #[] #[n2]
  let raw2 := pbWrapModel 17 g2
  let inD2 ← dimsOfShape! "transpose_2d_rev" [4, 8]
  let xSurf2 := mkSurfacePattern inD2 6 neNormFp16Vals
  checkOnnxConcurrent0Ulp "transpose_2d_rev" raw2 #[[4, 8]] #[xSurf2] [8, 4]

-- ============================================================================
-- 3. Slice (opset 13: CLS extraction, negative indices, INT64_MAX, opt axes/steps, opset 9 reject)
-- ============================================================================

private def testSlice3dClsExtract : Except String Unit := do
  -- [1, 16, 32] -> Slice(starts=[0], ends=[1], axes=[1], steps=[1]) -> [1, 1, 32]
  let starts := pbI64Tensor "starts" #[1] #[0]
  let ends := pbI64Tensor "ends" #[1] #[1]
  let axes := pbI64Tensor "axes" #[1] #[1]
  let steps := pbI64Tensor "steps" #[1] #[1]
  let n1 := pbNode "Slice" "cls_slice" #["x", "starts", "ends", "axes", "steps"] #["y"] #[]
  let g := pbGraph "slice_3d_cls"
    #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 1, 32]]
    #[starts, ends, axes, steps] #[n1]
  let raw := pbWrapModel 13 g
  let inD ← dimsOfShape! "slice_3d_cls" [1, 16, 32]
  let xSurf := mkSurfacePattern inD 7 neNormFp16Vals
  checkOnnxConcurrent0Ulp "slice_3d_cls" raw #[[1, 16, 32]] #[xSurf] [1, 1, 32]

private def testSliceNegAndInt64Max : Except String Unit := do
  -- 4D [1, 4, 6, 96], axes=[-2, -1], starts=[-4, 32], ends=[INT64_MAX, -32], steps=[2, 1] -> [1, 4, 2, 32]
  let i64Max : Int := 9223372036854775807
  let starts := pbI64RawTensor "starts" #[2] #[-4, 32]
  let ends := pbI64RawTensor "ends" #[2] #[i64Max, -32]
  let axes := pbI64Tensor "axes" #[2] #[-2, -1]
  let steps := pbI64Tensor "steps" #[2] #[2, 1]
  let n1 := pbNode "Slice" "sl_neg" #["x", "starts", "ends", "axes", "steps"] #["y"] #[]
  let g := pbGraph "slice_neg_max"
    #[pbVITyped "x" #[1, 4, 6, 96]] #[pbVITyped "y" #[1, 4, 2, 32]]
    #[starts, ends, axes, steps] #[n1]
  let raw := pbWrapModel 13 g
  let inD ← dimsOfShape! "slice_neg_max" [1, 4, 6, 96]
  let xSurf := mkSurfacePattern inD 8 neNormFp16Vals
  checkOnnxConcurrent0Ulp "slice_neg_max" raw #[[1, 4, 6, 96]] #[xSurf] [1, 4, 2, 32]

private def testSliceOptionalAxesSteps : Except String Unit := do
  -- Case A: 3-input Slice [data, starts, ends] omitting both axes and steps
  let sA := pbI64Tensor "starts" #[2] #[0, 2]
  let eA := pbI64Tensor "ends" #[2] #[1, 10]
  let nA := pbNode "Slice" "sl_3in" #["x", "starts", "ends"] #["y"] #[]
  let gA := pbGraph "slice_3in"
    #[pbVITyped "x" #[1, 12, 16]] #[pbVITyped "y" #[1, 8, 16]]
    #[sA, eA] #[nA]
  let rawA := pbWrapModel 13 gA
  let inDA ← dimsOfShape! "slice_3in" [1, 12, 16]
  let xSurfA := mkSurfacePattern inDA 9 neNormFp16Vals
  checkOnnxConcurrent0Ulp "slice_3in" rawA #[[1, 12, 16]] #[xSurfA] [1, 8, 16]
  -- Case B: 5-input Slice with "" for axes (defaults to [0, 1, 2]) and explicit steps=[1, 1, 2]
  let sB := pbI64Tensor "starts" #[3] #[0, 1, 2]
  let eB := pbI64Tensor "ends" #[3] #[1, 4, 10]
  let stB := pbI64Tensor "steps" #[3] #[1, 1, 2]
  let nB := pbNode "Slice" "sl_empty_axes" #["x", "starts", "ends", "", "steps"] #["y"] #[]
  let gB := pbGraph "slice_empty_axes"
    #[pbVITyped "x" #[1, 4, 12, 16]] #[pbVITyped "y" #[1, 3, 4, 16]]
    #[sB, eB, stB] #[nB]
  let rawB := pbWrapModel 13 gB
  let inDB ← dimsOfShape! "slice_empty_axes" [1, 4, 12, 16]
  let xSurfB := mkSurfacePattern inDB 10 neNormFp16Vals
  checkOnnxConcurrent0Ulp "slice_empty_axes" rawB #[[1, 4, 12, 16]] #[xSurfB] [1, 3, 4, 16]

private def testSliceRejectOpset9 : Except String Unit := do
  let starts := pbI64Tensor "starts" #[1] #[0]
  let ends := pbI64Tensor "ends" #[1] #[1]
  let axes := pbI64Tensor "axes" #[1] #[1]
  let n1 := pbNode "Slice" "sl_op9" #["x", "starts", "ends", "axes"] #["y"] #[]
  let g := pbGraph "slice_opset9"
    #[pbVITyped "x" #[1, 16, 32]] #[pbVITyped "y" #[1, 1, 32]]
    #[starts, ends, axes] #[n1]
  let raw := pbWrapModel 9 g
  let inD ← dimsOfShape! "slice_opset9" [1, 16, 32]
  let xSurf := mkSurfacePattern inD 10 neNormFp16Vals
  expectOnnxReject "slice_opset9" raw #[xSurf] "opset 9 Slice"

-- ============================================================================
-- 4. General Concat (3D H=1 axis=1 and 4D axis=3 W-concat with cls_token init)
-- ============================================================================

private def testConcat3dAxis1ClsToken : Except String Unit := do
  -- cls_token [1, 1, 32] + runtime [1, 15, 32] along axis=1 -> [1, 16, 32]
  let clsWords := mkDetFp16Words 32 11 neNormFp16Vals
  let clsInit := pbTensorFp16Raw "cls_token" #[1, 1, 32] clsWords
  let n1 := pbNode "Concat" "cat_cls_3d" #["cls_token", "x"] #["y"] #[pbAttrInt "axis" 1]
  let g := pbGraph "concat_3d_cls"
    #[pbVITyped "x" #[1, 15, 32]] #[pbVITyped "y" #[1, 16, 32]]
    #[clsInit] #[n1]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "concat_3d_cls" [1, 15, 32]
  let xSurf := mkSurfacePattern inD 12 neNormFp16Vals
  checkOnnxConcurrent0Ulp "concat_3d_cls" raw #[[1, 15, 32]] #[xSurf] [1, 16, 32]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"concat_3d_cls/{tgt.name}: expected non-empty constantsBlob for FP16 cls_token initializer")

private def testConcat4dAxis3WClsToken : Except String Unit := do
  -- cls_token [1, 32, 1, 1] + runtime [1, 32, 1, 15] along axis=3 -> [1, 32, 1, 16]
  let clsWords := mkDetFp16Words 32 13 neNormFp16Vals
  let clsInit := pbTensorFp16Raw "cls_token" #[1, 32, 1, 1] clsWords
  let n1 := pbNode "Concat" "cat_cls_4d" #["cls_token", "x"] #["y"] #[pbAttrInt "axis" 3]
  let g := pbGraph "concat_4d_cls"
    #[pbVITyped "x" #[1, 32, 1, 15]] #[pbVITyped "y" #[1, 32, 1, 16]]
    #[clsInit] #[n1]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "concat_4d_cls" [1, 32, 1, 15]
  let xSurf := mkSurfacePattern inD 14 neNormFp16Vals
  checkOnnxConcurrent0Ulp "concat_4d_cls" raw #[[1, 32, 1, 15]] #[xSurf] [1, 32, 1, 16]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"concat_4d_cls/{tgt.name}: expected non-empty constantsBlob for 4D W-concat FP16 initializer")

-- ============================================================================
-- 5. Dynamic Batched MatMul + fuseMatmulTransposeBitExactLoop
-- ============================================================================

private def testMatMul2dAnd3d : Except String Unit := do
  -- 2D: [4, 16] x [16, 8] -> [4, 8]
  let n2d := pbNode "MatMul" "mm2d" #["a", "b"] #["y"] #[]
  let g2d := pbGraph "matmul_2d"
    #[pbVITyped "a" #[4, 16], pbVITyped "b" #[16, 8]] #[pbVITyped "y" #[4, 8]]
    #[] #[n2d]
  let raw2d := pbWrapModel 17 g2d
  let dA2 ← dimsOfShape! "matmul_2d/a" [4, 16]
  let dB2 ← dimsOfShape! "matmul_2d/b" [16, 8]
  checkOnnxConcurrent0Ulp "matmul_2d" raw2d #[[4, 16], [16, 8]]
    #[mkSurfacePattern dA2 15 smallFp16Vals, mkSurfacePattern dB2 16 smallFp16Vals] [4, 8]
  -- 3D: [2, 8, 16] x [2, 16, 8] -> [2, 8, 8]
  let n3d := pbNode "MatMul" "mm3d" #["a", "b"] #["y"] #[]
  let g3d := pbGraph "matmul_3d"
    #[pbVITyped "a" #[2, 8, 16], pbVITyped "b" #[2, 16, 8]] #[pbVITyped "y" #[2, 8, 8]]
    #[] #[n3d]
  let raw3d := pbWrapModel 17 g3d
  let dA3 ← dimsOfShape! "matmul_3d/a" [2, 8, 16]
  let dB3 ← dimsOfShape! "matmul_3d/b" [2, 16, 8]
  checkOnnxConcurrent0Ulp "matmul_3d" raw3d #[[2, 8, 16], [2, 16, 8]]
    #[mkSurfacePattern dA3 17 smallFp16Vals, mkSurfacePattern dB3 18 smallFp16Vals] [2, 8, 8]

private def testMatMul4dQTransposeKFused : Except String Unit := do
  -- Q [1, 3, 16, 64] @ Transpose(K [1, 3, 16, 64], [0, 1, 3, 2]) -> [1, 3, 16, 16]
  let nTr := pbNode "Transpose" "k_t" #["k"] #["kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let nMm := pbNode "MatMul" "qk" #["q", "kt"] #["y"] #[]
  let g := pbGraph "matmul_4d_qkt"
    #[pbVITyped "q" #[1, 3, 16, 64], pbVITyped "k" #[1, 3, 16, 64]]
    #[pbVITyped "y" #[1, 3, 16, 16]]
    #[] #[nTr, nMm]
  let raw := pbWrapModel 17 g
  -- Verify `fuseMatmulTransposeBitExactLoop` fuses Transpose(K) into CoreOp.matmul false true 0x3c00
  let model ← parseOnnx raw
  let g0 ← lowerOnnxToCore model .h17
  let g1 := (fuseConvActBitExactCore g0).1
  let g2 := viewSimplify (dce g1) compileOnnxViewFuel
  let (g3, fusedCount) := fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0
  if fusedCount != 1 then
    throw s!"matmul_4d_qkt: expected fuseMatmulTransposeBitExactLoop fused=1, got {fusedCount}"
  if g3.nodes.size != 1 then
    throw s!"matmul_4d_qkt: expected 1 fused CoreIR node, got {g3.nodes.size}"
  match g3.nodes[0]!.op with
  | .matmul false true 0x3c00 => pure ()
  | _ => throw "matmul_4d_qkt: expected fused .matmul false true 0x3c00"
  -- Verify sealed AneProgram uses fused neMatmul (trB=true) with zero standalone transpose views
  -- and achieves 0-ULP concurrent execution parity on h16 & h17
  let dQ ← dimsOfShape! "matmul_4d_qkt/q" [1, 3, 16, 64]
  let dK ← dimsOfShape! "matmul_4d_qkt/k" [1, 3, 16, 64]
  checkOnnxConcurrent0Ulp "matmul_4d_qkt" raw #[[1, 3, 16, 64], [1, 3, 16, 64]]
    #[mkSurfacePattern dQ 19 smallFp16Vals, mkSurfacePattern dK 20 smallFp16Vals] [1, 3, 16, 16]
    (checkChain := fun tgt chain => do
      let prog := unifiedChainProg chain
      let hasMatmulTrB := prog.graph.nodes.any fun nd =>
        match nd.op with
        | .dmaView _ kind => kind == "matmul_trB"
        | _ => false
      let hasNeMatmul := prog.graph.nodes.any fun nd =>
        match nd.op with
        | .neMatmul .. => true
        | _ => false
      if !hasMatmulTrB || !hasNeMatmul then
        throw s!"matmul_4d_qkt/{tgt.name}: expected fused matmul_trB + neMatmul in AneProgram"
      let hasTransposeView := prog.graph.nodes.any fun nd =>
        match nd.op with
        | .dmaView _ kind => kind == "transpose"
        | _ => false
      if hasTransposeView then
        throw s!"matmul_4d_qkt/{tgt.name}: unexpected unfused transpose dmaView remaining in AneProgram")

private def testMatMulActXInit : Except String Unit := do
  -- [1, 8, 16] x FP16 initializer [16, 32] -> [1, 8, 32]
  let wWords := mkDetFp16Words (16 * 32) 21 smallFp16Vals
  let wInit := pbTensorFp16Raw "w" #[16, 32] wWords
  let nMm := pbNode "MatMul" "mm_init" #["x", "w"] #["y"] #[]
  let g := pbGraph "matmul_act_init"
    #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 8, 32]]
    #[wInit] #[nMm]
  let raw := pbWrapModel 17 g
  let dX ← dimsOfShape! "matmul_act_init" [1, 8, 16]
  checkOnnxConcurrent0Ulp "matmul_act_init" raw #[[1, 8, 16]]
    #[mkSurfacePattern dX 22 smallFp16Vals] [1, 8, 32]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"matmul_act_init/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neMatmul != 0 || summary.neConv < 1 then
        throw s!"matmul_act_init/{tgt.name}: expected static-weight MatMul lifted to 1x1 Conv (neMatmul=0, neConv>=1), got {repr summary}")

-- ============================================================================
-- 6. Constant-Operand Add/Sub/Mul/Div & Activation x Activation Div
-- ============================================================================

private def testBinaryUniformScalarFastPath : Except String Unit := do
  -- x * (1 / sqrt(64)) = x * 0.125 (0x3000)
  let scaleInit := pbTensorFp16Raw "scale" #[1] #[0x3000]
  let nMul := pbNode "Mul" "mul_scale" #["x", "scale"] #["y"] #[]
  let gMul := pbGraph "mul_uniform_scalar"
    #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 3, 16, 16]]
    #[scaleInit] #[nMul]
  let rawMul := pbWrapModel 17 gMul
  let d ← dimsOfShape! "mul_uniform_scalar" [1, 3, 16, 16]
  let xSurf := mkSurfacePattern d 23 neNormFp16Vals
  checkOnnxConcurrent0Ulp "mul_uniform_scalar" rawMul #[[1, 3, 16, 16]] #[xSurf] [1, 3, 16, 16]
    (checkChain := fun tgt chain => do
      if !(chainConstantsBlob chain).isEmpty then
        throw s!"mul_uniform_scalar/{tgt.name}: expected empty constantsBlob (PE scalar fast path)")
  -- x / 8.0 (0x4800)
  let divInit := pbTensorFp16Raw "divisor" #[1] #[0x4800]
  let nDiv := pbNode "Div" "div_scale" #["x", "divisor"] #["y"] #[]
  let gDiv := pbGraph "div_uniform_scalar"
    #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 3, 16, 16]]
    #[divInit] #[nDiv]
  let rawDiv := pbWrapModel 17 gDiv
  checkOnnxConcurrent0Ulp "div_uniform_scalar" rawDiv #[[1, 3, 16, 16]] #[xSurf] [1, 3, 16, 16]
    (checkChain := fun tgt chain => do
      if !(chainConstantsBlob chain).isEmpty then
        throw s!"div_uniform_scalar/{tgt.name}: expected empty constantsBlob (PE scalar fast path)")

private def testBinaryNonUniformPosEmbedAndChannel : Except String Unit := do
  -- pos_embed [1, 32, 1, 16] Add: both x + pos_embed and pos_embed + x
  let posWords := mkDetFp16Words (32 * 16) 24 neNormFp16Vals
  let posInit := pbTensorFp16Raw "pos_embed" #[1, 32, 1, 16] posWords
  let dPos ← dimsOfShape! "pos_embed" [1, 32, 1, 16]
  let xPos := mkSurfacePattern dPos 25 neNormFp16Vals
  for (lbl, ins) in #[("pos_add_act_const", #["x", "pos_embed"]), ("pos_add_const_act", #["pos_embed", "x"])] do
    let nd := pbNode "Add" lbl ins #["y"] #[]
    let g := pbGraph lbl #[pbVITyped "x" #[1, 32, 1, 16]] #[pbVITyped "y" #[1, 32, 1, 16]] #[posInit] #[nd]
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 17 g) #[[1, 32, 1, 16]] #[xPos] [1, 32, 1, 16]
      (checkChain := fun tgt chain => do
        if (chainConstantsBlob chain).isEmpty then
          throw s!"{lbl}/{tgt.name}: expected non-empty constantsBlob for non-uniform pos_embed")
  -- Channel-wise [1, 32, 1, 1] Mul/Add/Sub/Div in both operand orders
  let chWords := mkDetFp16Words 32 26 posDivFp16Vals
  let chInit := pbTensorFp16Raw "gamma" #[1, 32, 1, 1] chWords
  let xPosDiv := mkSurfacePattern dPos 27 posDivFp16Vals
  let cases : Array (String × String × Array String × Machine.Surface UInt16) := #[
    ("ch_mul_act_const", "Mul", #["x", "gamma"], xPos),
    ("ch_mul_const_act", "Mul", #["gamma", "x"], xPos),
    ("ch_add_act_const", "Add", #["x", "gamma"], xPos),
    ("ch_add_const_act", "Add", #["gamma", "x"], xPos),
    ("ch_sub_act_const", "Sub", #["x", "gamma"], xPos),
    ("ch_sub_const_act", "Sub", #["gamma", "x"], xPos),
    ("ch_div_act_const", "Div", #["x", "gamma"], xPos),
    ("ch_div_const_act", "Div", #["gamma", "x"], xPosDiv)
  ]
  for (lbl, opType, ins, xSurf) in cases do
    let nd := pbNode opType lbl ins #["y"] #[]
    let g := pbGraph lbl #[pbVITyped "x" #[1, 32, 1, 16]] #[pbVITyped "y" #[1, 32, 1, 16]] #[chInit] #[nd]
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 17 g) #[[1, 32, 1, 16]] #[xSurf] [1, 32, 1, 16]
      (checkChain := fun tgt chain => do
        if (chainConstantsBlob chain).isEmpty then
          throw s!"{lbl}/{tgt.name}: expected non-empty constantsBlob for non-uniform channel const")

private def testBinaryActXActDiv : Except String Unit := do
  -- 4D [1, 4, 8, 8]: x / y
  let n4 := pbNode "Div" "div4d" #["x", "y"] #["z"] #[]
  let g4 := pbGraph "div_act_act_4d"
    #[pbVITyped "x" #[1, 4, 8, 8], pbVITyped "y" #[1, 4, 8, 8]] #[pbVITyped "z" #[1, 4, 8, 8]]
    #[] #[n4]
  let d4 ← dimsOfShape! "div_act_act_4d" [1, 4, 8, 8]
  checkOnnxConcurrent0Ulp "div_act_act_4d" (pbWrapModel 17 g4) #[[1, 4, 8, 8], [1, 4, 8, 8]]
    #[mkSurfacePattern d4 28 neNormFp16Vals, mkSurfacePattern d4 29 posDivFp16Vals] [1, 4, 8, 8]
  -- 2D [4, 8]: x / y (exercises evalOnnxPeBinary2DFallback for Div)
  let n2 := pbNode "Div" "div2d" #["x", "y"] #["z"] #[]
  let g2 := pbGraph "div_act_act_2d"
    #[pbVITyped "x" #[4, 8], pbVITyped "y" #[4, 8]] #[pbVITyped "z" #[4, 8]]
    #[] #[n2]
  let d2 ← dimsOfShape! "div_act_act_2d" [4, 8]
  checkOnnxConcurrent0Ulp "div_act_act_2d" (pbWrapModel 17 g2) #[[4, 8], [4, 8]]
    #[mkSurfacePattern d2 30 neNormFp16Vals, mkSurfacePattern d2 31 posDivFp16Vals] [4, 8]

-- ============================================================================
-- 7. Regression Tests for ViT-Tiny Shapes (H > 128) & 1xN / 3D H=1 Bridges
-- ============================================================================

private def testConcat4dAxis3WVit197 : Except String Unit := do
  -- 4D H=1 W-axis Concat at ViT-Tiny width wO=197: [1, 16, 1, 1] cls_token + [1, 16, 1, 196] -> [1, 16, 1, 197]
  let clsWords := mkDetFp16Words 16 32 neNormFp16Vals
  let clsInit := pbTensorFp16Raw "cls_token" #[1, 16, 1, 1] clsWords
  let nCat := pbNode "Concat" "cat_w_197" #["cls_token", "patches"] #["y"] #[pbAttrInt "axis" 3]
  let g := pbGraph "concat_4d_w_197"
    #[pbVITyped "patches" #[1, 16, 1, 196]] #[pbVITyped "y" #[1, 16, 1, 197]]
    #[clsInit] #[nCat]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "concat_4d_w_197" [1, 16, 1, 196]
  let xSurf := mkSurfacePattern inD 33 neNormFp16Vals
  checkOnnxConcurrent0Ulp "concat_4d_w_197" raw #[[1, 16, 1, 196]] #[xSurf] [1, 16, 1, 197]
    (checkChain := fun tgt chain => do
      if (chainConstantsBlob chain).isEmpty then
        throw s!"concat_4d_w_197/{tgt.name}: expected non-empty constantsBlob for cls_token initializer")

private def testTranspose4dVitH197 : Except String Unit := do
  -- 4D Transpose(#[0, 1, 3, 2]) at ViT-Tiny seq len H=197 > 128: [1, 3, 197, 64] -> [1, 3, 64, 197]
  let nTr := pbNode "Transpose" "tr_197" #["x"] #["y"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let g := pbGraph "transpose_4d_197"
    #[pbVITyped "x" #[1, 3, 197, 64]] #[pbVITyped "y" #[1, 3, 64, 197]]
    #[] #[nTr]
  let raw := pbWrapModel 17 g
  let inD ← dimsOfShape! "transpose_4d_197" [1, 3, 197, 64]
  let xSurf := mkSurfacePattern inD 34 neNormFp16Vals
  checkOnnxConcurrent0Ulp "transpose_4d_197" raw #[[1, 3, 197, 64]] #[xSurf] [1, 3, 64, 197]

private def testReshapeVitClsBridge192 : Except String Unit := do
  -- Forward ViT CLS-head bridge: [1, 1, 192] -> [1, 192]
  let sFwd := pbI64Tensor "sh_fwd" #[2] #[1, 192]
  let nFwd := pbNode "Reshape" "rsh_cls_fwd" #["x", "sh_fwd"] #["y"] #[]
  let gFwd := pbGraph "reshape_cls_192_fwd"
    #[pbVITyped "x" #[1, 1, 192]] #[pbVITyped "y" #[1, 192]]
    #[sFwd] #[nFwd]
  let dFwd ← dimsOfShape! "reshape_cls_192_fwd" [1, 1, 192]
  checkOnnxConcurrent0Ulp "reshape_cls_192_fwd" (pbWrapModel 17 gFwd) #[[1, 1, 192]]
    #[mkSurfacePattern dFwd 35 neNormFp16Vals] [1, 192]
  -- Reverse ViT CLS-head bridge (N = 192 > 128): [1, 192] -> [1, 1, 192]
  let sRev := pbI64Tensor "sh_rev" #[3] #[1, 1, 192]
  let nRev := pbNode "Reshape" "rsh_cls_rev" #["x", "sh_rev"] #["y"] #[]
  let gRev := pbGraph "reshape_cls_192_rev"
    #[pbVITyped "x" #[1, 192]] #[pbVITyped "y" #[1, 1, 192]]
    #[sRev] #[nRev]
  let dRev ← dimsOfShape! "reshape_cls_192_rev" [1, 192]
  checkOnnxConcurrent0Ulp "reshape_cls_192_rev" (pbWrapModel 17 gRev) #[[1, 192]]
    #[mkSurfacePattern dRev 36 neNormFp16Vals] [1, 1, 192]

private def testMatMul2dM1 : Except String Unit := do
  -- 2D MatMul with m == 1: [1, 16] x [16, 8] -> [1, 8]
  let nMm := pbNode "MatMul" "mm_2d_m1" #["a", "b"] #["y"] #[]
  let g := pbGraph "matmul_2d_m1"
    #[pbVITyped "a" #[1, 16], pbVITyped "b" #[16, 8]] #[pbVITyped "y" #[1, 8]]
    #[] #[nMm]
  let dA ← dimsOfShape! "matmul_2d_m1/a" [1, 16]
  let dB ← dimsOfShape! "matmul_2d_m1/b" [16, 8]
  checkOnnxConcurrent0Ulp "matmul_2d_m1" (pbWrapModel 17 g) #[[1, 16], [16, 8]]
    #[mkSurfacePattern dA 37 smallFp16Vals, mkSurfacePattern dB 38 smallFp16Vals] [1, 8]

private def testSlice2dOutRow1 : Except String Unit := do
  -- 2D Slice producing o0 == 1: [4, 16] -> [1, 16]
  let starts := pbI64Tensor "starts" #[1] #[2]
  let ends := pbI64Tensor "ends" #[1] #[3]
  let axes := pbI64Tensor "axes" #[1] #[0]
  let nSl := pbNode "Slice" "sl_2d_o0_1" #["x", "starts", "ends", "axes"] #["y"] #[]
  let g := pbGraph "slice_2d_o0_1"
    #[pbVITyped "x" #[4, 16]] #[pbVITyped "y" #[1, 16]]
    #[starts, ends, axes] #[nSl]
  let dX ← dimsOfShape! "slice_2d_o0_1" [4, 16]
  checkOnnxConcurrent0Ulp "slice_2d_o0_1" (pbWrapModel 13 g) #[[4, 16]]
    #[mkSurfacePattern dX 39 neNormFp16Vals] [1, 16]

private def testBinaryAdd2dRow1Broadcast : Except String Unit := do
  -- 2D Add with [1, 16] activation + [4, 16] activation -> [4, 16] (exercises liftBinaryOperand2D on [1, 16])
  let nAdd := pbNode "Add" "add_2d_1x16" #["a", "b"] #["y"] #[]
  let g := pbGraph "add_2d_1x16_bcast"
    #[pbVITyped "a" #[1, 16], pbVITyped "b" #[4, 16]] #[pbVITyped "y" #[4, 16]]
    #[] #[nAdd]
  let dA ← dimsOfShape! "add_2d_1x16_bcast/a" [1, 16]
  let dB ← dimsOfShape! "add_2d_1x16_bcast/b" [4, 16]
  checkOnnxConcurrent0Ulp "add_2d_1x16_bcast" (pbWrapModel 17 g) #[[1, 16], [4, 16]]
    #[mkSurfacePattern dA 40 neNormFp16Vals, mkSurfacePattern dB 41 neNormFp16Vals] [4, 16]

private def testTranspose3dH1NonTrivial : Except String Unit := do
  -- 3D h==1 Transpose: [1, 4, 8] with perm=[2, 1, 0] -> [8, 4, 1]
  let n210 := pbNode "Transpose" "tr3d_210" #["x"] #["y"] #[pbAttrInts "perm" #[2, 1, 0]]
  let g210 := pbGraph "transpose_3d_h1_210"
    #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[8, 4, 1]]
    #[] #[n210]
  let dX ← dimsOfShape! "transpose_3d_h1" [1, 4, 8]
  checkOnnxConcurrent0Ulp "transpose_3d_h1_210" (pbWrapModel 17 g210) #[[1, 4, 8]]
    #[mkSurfacePattern dX 42 neNormFp16Vals] [8, 4, 1]
  -- 3D h==1 Transpose: [1, 4, 8] with perm=[1, 2, 0] -> [4, 8, 1]
  let n120 := pbNode "Transpose" "tr3d_120" #["x"] #["y"] #[pbAttrInts "perm" #[1, 2, 0]]
  let g120 := pbGraph "transpose_3d_h1_120"
    #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[4, 8, 1]]
    #[] #[n120]
  checkOnnxConcurrent0Ulp "transpose_3d_h1_120" (pbWrapModel 17 g120) #[[1, 4, 8]]
    #[mkSurfacePattern dX 43 neNormFp16Vals] [4, 8, 1]

-- ============================================================================
-- 7. Zero-Copy View Aliasing (Reshape, Generalized cSlice, wConcat Transpose)
-- ============================================================================

private def testZeroCopyReshapeAndMatmulPack : Except String Unit := do
  -- Byte-identical Reshape [1,2,4,16] <-> [1,8,1,16], matmul_pack on normalized activations,
  -- matmul_unpack, and single-output graph-output Reshape -> 0 ne_view tasks on h16 & h17.
  let shPack := pbI64Tensor "sh_pack" #[4] #[1, 8, 1, 16]
  let sh4d := pbI64Tensor "sh_4d" #[4] #[1, 2, 4, 16]
  let shOutFlat := pbI64Tensor "sh_out_flat" #[4] #[1, 8, 1, 8]
  let shOut4d := pbI64Tensor "sh_out_4d" #[4] #[1, 2, 4, 8]
  let nReluA := pbNode "Relu" "ra" #["a"] #["a_n"] #[]
  let nReluB := pbNode "Relu" "rb" #["b"] #["b_n"] #[]
  let nR1 := pbNode "Reshape" "r1" #["a_n", "sh_pack"] #["a_flat"] #[]
  let nR2 := pbNode "Reshape" "r2" #["a_flat", "sh_4d"] #["a_4d"] #[]
  let nMm := pbNode "MatMul" "mm" #["a_4d", "b_n"] #["mm_out"] #[]
  let nR3 := pbNode "Reshape" "r3" #["mm_out", "sh_out_flat"] #["o_flat"] #[]
  let nAbs := pbNode "Abs" "abs" #["o_flat"] #["o_abs"] #[]
  let nR4 := pbNode "Reshape" "r4" #["o_abs", "sh_out_4d"] #["y"] #[]
  let g := pbGraph "zc_reshape_matmul_pack"
    #[pbVITyped "a" #[1, 2, 4, 16], pbVITyped "b" #[1, 2, 16, 8]]
    #[pbVITyped "y" #[1, 2, 4, 8]]
    #[shPack, sh4d, shOutFlat, shOut4d]
    #[nReluA, nReluB, nR1, nR2, nMm, nR3, nAbs, nR4]
  let dA ← dimsOfShape! "zc_reshape_matmul_pack/a" [1, 2, 4, 16]
  let dB ← dimsOfShape! "zc_reshape_matmul_pack/b" [1, 2, 16, 8]
  checkOnnxConcurrent0Ulp "zc_reshape_matmul_pack" (pbWrapModel 17 g) #[[1, 2, 4, 16], [1, 2, 16, 8]]
    #[mkSurfacePattern dA 44 smallFp16Vals, mkSurfacePattern dB 45 smallFp16Vals] [1, 2, 4, 8]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"zc_reshape_matmul_pack/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neView != 0 then
        throw s!"zc_reshape_matmul_pack/{tgt.name}: expected 0 ne_view tasks, got {summary.neView}")

private def testZeroCopyCSliceFromDramScratch : Except String Unit := do
  -- DRAM scratch buffer (produced by Relu) sliced along C into 4 consumers:
  -- neConv 1x1, pe Abs, neAct Relu, and dmaView Transpose(0,2,1,3).
  -- All 4 cSlice nodes must alias with 0 slice tasks (only 1 ne_view task for the Transpose).
  let s0 := pbI64Tensor "s0" #[1] #[0]
  let e0 := pbI64Tensor "e0" #[1] #[4]
  let e1 := pbI64Tensor "e1" #[1] #[8]
  let e2 := pbI64Tensor "e2" #[1] #[12]
  let e3 := pbI64Tensor "e3" #[1] #[16]
  let ax1 := pbI64Tensor "ax1" #[1] #[1]
  let wWords := mkDetFp16Words (4 * 4) 46 smallFp16Vals
  let wConv := pbTensorFp16Raw "w_conv" #[4, 4, 1, 1] wWords
  let nRelu0 := pbNode "Relu" "r0" #["x"] #["h0"] #[]
  let nSl0 := pbNode "Slice" "sl0" #["h0", "s0", "e0", "ax1"] #["c0"] #[]
  let nSl1 := pbNode "Slice" "sl1" #["h0", "e0", "e1", "ax1"] #["c1"] #[]
  let nSl2 := pbNode "Slice" "sl2" #["h0", "e1", "e2", "ax1"] #["c2"] #[]
  let nSl3 := pbNode "Slice" "sl3" #["h0", "e2", "e3", "ax1"] #["c3"] #[]
  let nConv := pbNode "Conv" "conv0" #["c0", "w_conv"] #["o0"] #[]
  let nAbs := pbNode "Abs" "pe1" #["c1"] #["o1"] #[]
  let nAct := pbNode "Relu" "act2" #["c2"] #["o2"] #[]
  let nTr := pbNode "Transpose" "tr3" #["c3"] #["o3"] #[pbAttrInts "perm" #[0, 2, 1, 3]]
  let nAdd01 := pbNode "Add" "add01" #["o0", "o1"] #["a01"] #[]
  let nAdd23 := pbNode "Add" "add23" #["o2", "o3"] #["a23"] #[]
  let nAddAll := pbNode "Add" "add_all" #["a01", "a23"] #["y"] #[]
  let g := pbGraph "zc_cslice_dram_scratch"
    #[pbVITyped "x" #[1, 16, 4, 16]] #[pbVITyped "y" #[1, 4, 4, 16]]
    #[s0, e0, e1, e2, e3, ax1, wConv]
    #[nRelu0, nSl0, nSl1, nSl2, nSl3, nConv, nAbs, nAct, nTr, nAdd01, nAdd23, nAddAll]
  let dX ← dimsOfShape! "zc_cslice_dram_scratch" [1, 16, 4, 16]
  checkOnnxConcurrent0Ulp "zc_cslice_dram_scratch" (pbWrapModel 17 g) #[[1, 16, 4, 16]]
    #[mkSurfacePattern dX 47 smallFp16Vals] [1, 4, 4, 16]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"zc_cslice_dram_scratch/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neView != 1 then
        throw s!"zc_cslice_dram_scratch/{tgt.name}: expected exactly 1 ne_view task (transpose only, 0 slice tasks), got {summary.neView}")

private def testZeroCopyChunkedTranspose3D : Except String Unit := do
  -- 3D chunked transpose [1, 260, 128] -> [1, 128, 260]: 3 chunks (128, 128, 4).
  -- Collapses from 3*3 = 9 ne_view tasks down to 3 ne_view tasks and 0 B scratch!
  let nTr := pbNode "Transpose" "tr3d_wide" #["x"] #["y"] #[pbAttrInts "perm" #[0, 2, 1]]
  let g := pbGraph "zc_chunked_tr_3d"
    #[pbVITyped "x" #[1, 260, 128]] #[pbVITyped "y" #[1, 128, 260]]
    #[] #[nTr]
  let dX ← dimsOfShape! "zc_chunked_tr_3d" [1, 260, 128]
  checkOnnxConcurrent0Ulp "zc_chunked_tr_3d" (pbWrapModel 17 g) #[[1, 260, 128]]
    #[mkSurfacePattern dX 48 neNormFp16Vals] [1, 128, 260]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"zc_chunked_tr_3d/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neView != 3 || summary.total != 3 then
        throw s!"zc_chunked_tr_3d/{tgt.name}: expected 3 ne_view / 3 total tasks, got ne_view={summary.neView}, total={summary.total}"
      if info.scratchSection.isSome then
        throw s!"zc_chunked_tr_3d/{tgt.name}: expected 0 B scratch, got scratch section")

private def testZeroCopyChunkedTranspose4DHW : Except String Unit := do
  -- 4D HW chunked transpose [1, 1, 260, 128] -> [1, 1, 128, 260]: 3 chunks (128, 128, 4).
  -- Collapses from 3*3 = 9 ne_view tasks down to 3 ne_view tasks and 0 B scratch!
  let nTr := pbNode "Transpose" "tr4d_hw_wide" #["x"] #["y"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let g := pbGraph "zc_chunked_tr_4d_hw"
    #[pbVITyped "x" #[1, 1, 260, 128]] #[pbVITyped "y" #[1, 1, 128, 260]]
    #[] #[nTr]
  let dX ← dimsOfShape! "zc_chunked_tr_4d_hw" [1, 1, 260, 128]
  checkOnnxConcurrent0Ulp "zc_chunked_tr_4d_hw" (pbWrapModel 17 g) #[[1, 1, 260, 128]]
    #[mkSurfacePattern dX 49 neNormFp16Vals] [1, 1, 128, 260]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"zc_chunked_tr_4d_hw/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neView != 3 || summary.total != 3 then
        throw s!"zc_chunked_tr_4d_hw/{tgt.name}: expected 3 ne_view / 3 total tasks, got ne_view={summary.neView}, total={summary.total}"
      if info.scratchSection.isSome then
        throw s!"zc_chunked_tr_4d_hw/{tgt.name}: expected 0 B scratch, got scratch section")

private def testWConcatFallbackEdgeCases : Except String Unit := do
  -- Edge case 1: wConcat mixing a T-mode transpose chunk and a PE Abs chunk -> safe fallback, 0-ULP.
  let nTr := pbNode "Transpose" "tr_left" #["a"] #["tl"] #[pbAttrInts "perm" #[0, 3, 2, 1]]
  let nAbs := pbNode "Abs" "pe_right" #["b"] #["pr"] #[]
  let nCat := pbNode "Concat" "wcat_mix" #["tl", "pr"] #["y"] #[pbAttrInt "axis" 3]
  let g1 := pbGraph "wcat_fallback_mixed"
    #[pbVITyped "a" #[1, 32, 1, 16], pbVITyped "b" #[1, 16, 1, 32]]
    #[pbVITyped "y" #[1, 16, 1, 64]]
    #[] #[nTr, nAbs, nCat]
  let dA1 ← dimsOfShape! "wcat_fallback_mixed/a" [1, 32, 1, 16]
  let dB1 ← dimsOfShape! "wcat_fallback_mixed/b" [1, 16, 1, 32]
  checkOnnxConcurrent0Ulp "wcat_fallback_mixed" (pbWrapModel 17 g1) #[[1, 32, 1, 16], [1, 16, 1, 32]]
    #[mkSurfacePattern dA1 50 neNormFp16Vals, mkSurfacePattern dB1 51 neNormFp16Vals] [1, 16, 1, 64]
  -- Edge case 2: two T-mode transposes where tc=32 > tw=16 into output surface triggers
  -- ane_hx_dma_tile kernel extent guard (`alignedKernelOutEnd > outSh.span`) -> safe fallback, 0-ULP!
  let nTr0 := pbNode "Transpose" "tr0" #["a"] #["t0"] #[pbAttrInts "perm" #[0, 3, 2, 1]]
  let nTr1 := pbNode "Transpose" "tr1" #["b"] #["t1"] #[pbAttrInts "perm" #[0, 3, 2, 1]]
  let nCat2 := pbNode "Concat" "wcat_ext" #["t0", "t1"] #["y"] #[pbAttrInt "axis" 3]
  let g2 := pbGraph "wcat_fallback_extent"
    #[pbVITyped "a" #[1, 32, 1, 16], pbVITyped "b" #[1, 32, 1, 16]]
    #[pbVITyped "y" #[1, 16, 1, 64]]
    #[] #[nTr0, nTr1, nCat2]
  let dA2 ← dimsOfShape! "wcat_fallback_extent/a" [1, 32, 1, 16]
  let dB2 ← dimsOfShape! "wcat_fallback_extent/b" [1, 32, 1, 16]
  checkOnnxConcurrent0Ulp "wcat_fallback_extent" (pbWrapModel 17 g2) #[[1, 32, 1, 16], [1, 32, 1, 16]]
    #[mkSurfacePattern dA2 52 neNormFp16Vals, mkSurfacePattern dB2 53 neNormFp16Vals] [1, 16, 1, 64]

private def testZeroCopyCConcatCSliceReshapeMatmulSync : Except String Unit := do
  -- Sync stress test: two 1x1 convs -> zero-copy cConcat (scratch) -> two overlapping/adjacent cSlices
  -- -> byte-identical Reshape -> dynamic MatMul + PE Add -> 0 ne_view tasks and 0-ULP on h16 & h17!
  let w0 := pbTensorFp16Raw "w0" #[4, 4, 1, 1] (mkDetFp16Words 16 54 smallFp16Vals)
  let w1 := pbTensorFp16Raw "w1" #[4, 4, 1, 1] (mkDetFp16Words 16 55 smallFp16Vals)
  let s0 := pbI64Tensor "s0" #[1] #[0]
  let e0 := pbI64Tensor "e0" #[1] #[4]
  let e1 := pbI64Tensor "e1" #[1] #[8]
  let ax1 := pbI64Tensor "ax1" #[1] #[1]
  let shMm := pbI64Tensor "sh_mm" #[4] #[1, 1, 4, 16]
  let nC0 := pbNode "Conv" "c0" #["x", "w0"] #["h0"] #[]
  let nC1 := pbNode "Conv" "c1" #["x", "w1"] #["h1"] #[]
  let nCat := pbNode "Concat" "cat" #["h0", "h1"] #["cat_out"] #[pbAttrInt "axis" 1]
  let nSlA := pbNode "Slice" "sla" #["cat_out", "s0", "e0", "ax1"] #["sa"] #[]
  let nSlB := pbNode "Slice" "slb" #["cat_out", "e0", "e1", "ax1"] #["sb"] #[]
  let nRA := pbNode "Reshape" "ra" #["sa", "sh_mm"] #["a4"] #[]
  let nAbsB := pbNode "Abs" "abs_b" #["b"] #["b_norm"] #[]
  let nMm := pbNode "MatMul" "mm" #["a4", "b_norm"] #["mm_out"] #[]
  let nAdd := pbNode "Add" "add" #["mm_out", "sb"] #["y"] #[]
  let g := pbGraph "zc_ccat_cslice_mm_sync"
    #[pbVITyped "x" #[1, 4, 1, 16], pbVITyped "b" #[1, 1, 16, 16]]
    #[pbVITyped "y" #[1, 4, 4, 16]]
    #[w0, w1, s0, e0, e1, ax1, shMm]
    #[nC0, nC1, nCat, nSlA, nSlB, nRA, nAbsB, nMm, nAdd]
  let dX ← dimsOfShape! "zc_ccat_cslice_mm_sync/x" [1, 4, 1, 16]
  let dB ← dimsOfShape! "zc_ccat_cslice_mm_sync/b" [1, 1, 16, 16]
  checkOnnxConcurrent0Ulp "zc_ccat_cslice_mm_sync" (pbWrapModel 17 g) #[[1, 4, 1, 16], [1, 1, 16, 16]]
    #[mkSurfacePattern dX 56 smallFp16Vals, mkSurfacePattern dB 57 smallFp16Vals] [1, 4, 4, 16]
    (checkChain := fun tgt chain => do
      let some (hwx, info) := unifiedChainStepHwx? chain 0
        | throw s!"zc_ccat_cslice_mm_sync/{tgt.name}: missing step 0 HWX"
      let (summary, _) ← verifyHwxTasksWithFootprints hwx info true
      if summary.neView != 0 then
        throw s!"zc_ccat_cslice_mm_sync/{tgt.name}: expected 0 ne_view tasks, got {summary.neView}")

private def testZeroCopyGraphOutReshapeMinDramGuard : Except String Unit := do
  -- Regression (Blocking 1): `[1,32,1,16] -> Abs -> Transpose(0,3,2,1) -> Reshape([1,8,2,32])`.
  -- The T-mode transpose has `minDramBytes > outSh.span` (C=32 > W=16 kernel extent guard), so
  -- graph-output reshape redirection must NOT redirect the transpose directly onto the smaller output surface.
  let shOut := pbI64Tensor "sh_out" #[4] #[1, 8, 2, 32]
  let nAbs := pbNode "Abs" "abs0" #["x"] #["h0"] #[]
  let nTr := pbNode "Transpose" "tr0" #["h0"] #["h1"] #[pbAttrInts "perm" #[0, 3, 2, 1]]
  let nResh := pbNode "Reshape" "rs0" #["h1", "sh_out"] #["y"] #[]
  let g := pbGraph "zc_graphout_reshape_mindram"
    #[pbVITyped "x" #[1, 32, 1, 16]] #[pbVITyped "y" #[1, 8, 2, 32]]
    #[shOut] #[nAbs, nTr, nResh]
  let dX ← dimsOfShape! "zc_graphout_reshape_mindram/x" [1, 32, 1, 16]
  checkOnnxConcurrent0Ulp "zc_graphout_reshape_mindram" (pbWrapModel 17 g) #[[1, 32, 1, 16]]
    #[mkSurfacePattern dX 58 smallFp16Vals] [1, 8, 2, 32]

private def testWConcatMultiOutputSparseCoverage : Except String Unit := do
  -- Regression (Blocking 2a): heterogeneous multi-output with batchN>1 chunked 4D HW transpose
  -- (`[1,2,260,128] -> Transpose(0,1,3,2)` + `[1,4,4,16] -> Abs`), where `wConcat` writes to scratch
  -- for `pack_out` and must not bypass S5 non-sparse coverage check.
  let nTr := pbNode "Transpose" "tr_het" #["a"] #["y0"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let nAbs := pbNode "Abs" "abs_het" #["b"] #["y1"] #[]
  let gHet := pbGraph "wcat_multiout_het"
    #[pbVITyped "a" #[1, 2, 260, 128], pbVITyped "b" #[1, 4, 4, 16]]
    #[pbVITyped "y0" #[1, 2, 128, 260], pbVITyped "y1" #[1, 4, 4, 16]]
    #[] #[nTr, nAbs]
  let dA ← dimsOfShape! "wcat_multiout_het/a" [1, 2, 260, 128]
  let dB ← dimsOfShape! "wcat_multiout_het/b" [1, 4, 4, 16]
  checkOnnxConcurrent0UlpMulti "wcat_multiout_het" (pbWrapModel 17 gHet)
    #[[1, 2, 260, 128], [1, 4, 4, 16]]
    #[mkSurfacePattern dA 59 neNormFp16Vals, mkSurfacePattern dB 60 neNormFp16Vals]
    #[[1, 2, 128, 260], [1, 4, 4, 16]]

  -- Regression (Blocking 2b): homogeneous multi-output with downstream consumer `Abs(y0)` reading
  -- the batchN>1 chunked 4D HW transpose output from scratch.
  let nTr2 := pbNode "Transpose" "tr_hom" #["a"] #["y0"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  let nAbs2 := pbNode "Abs" "abs_hom" #["y0"] #["y1"] #[]
  let gHom := pbGraph "wcat_multiout_hom_downstream"
    #[pbVITyped "a" #[1, 2, 260, 128]]
    #[pbVITyped "y0" #[1, 2, 128, 260], pbVITyped "y1" #[1, 2, 128, 260]]
    #[] #[nTr2, nAbs2]
  checkOnnxConcurrent0UlpMulti "wcat_multiout_hom_downstream" (pbWrapModel 17 gHom)
    #[[1, 2, 260, 128]]
    #[mkSurfacePattern dA 61 neNormFp16Vals]
    #[[1, 2, 128, 260], [1, 2, 128, 260]]

private def testCConcatCSliceSharedProducerMatmulKeepLive : Except String Unit := do
  -- Regression (Blocking 3): `c0(16ch), c1(16ch) -> cConcat(32ch) -> cSlice[0:8]->mm0, cSlice[8:24]->mm1`.
  -- `mm0` reads disjoint slice `[0:8)` (`extProducerTask = c0`) while `mm1` reads `[8:24)` spanning
  -- both `c0` and `c1` (`extProducerTask = c1`); Rule 3 of `verifyNeMatmulKeepLive` requires `mm0` to
  -- keep `c0`'s scratch kernel buffer live!
  let w0 := pbTensorFp16Raw "w0" #[16, 4, 1, 1] (mkDetFp16Words (16 * 4) 62 smallFp16Vals)
  let w1 := pbTensorFp16Raw "w1" #[16, 4, 1, 1] (mkDetFp16Words (16 * 4) 63 smallFp16Vals)
  let s0 := pbI64Tensor "s0" #[1] #[0]
  let e0 := pbI64Tensor "e0" #[1] #[8]
  let e1 := pbI64Tensor "e1" #[1] #[24]
  let ax1 := pbI64Tensor "ax1" #[1] #[1]
  let shA0 := pbI64Tensor "sh_a0" #[4] #[1, 1, 8, 16]
  let shA1 := pbI64Tensor "sh_a1" #[4] #[1, 1, 16, 16]
  let nC0 := pbNode "Conv" "c0" #["x", "w0"] #["h0"] #[]
  let nC1 := pbNode "Conv" "c1" #["x", "w1"] #["h1"] #[]
  let nCat := pbNode "Concat" "cat" #["h0", "h1"] #["cat_out"] #[pbAttrInt "axis" 1]
  let nSl0 := pbNode "Slice" "sl0" #["cat_out", "s0", "e0", "ax1"] #["sa0"] #[]
  let nSl1 := pbNode "Slice" "sl1" #["cat_out", "e0", "e1", "ax1"] #["sa1"] #[]
  let nR0 := pbNode "Reshape" "r0" #["sa0", "sh_a0"] #["a0"] #[]
  let nR1 := pbNode "Reshape" "r1" #["sa1", "sh_a1"] #["a1"] #[]
  let nAbsB := pbNode "Abs" "abs_b" #["b"] #["b_norm"] #[]
  let nMm0 := pbNode "MatMul" "mm0" #["a0", "b_norm"] #["m0"] #[]
  let nMm1 := pbNode "MatMul" "mm1" #["a1", "b_norm"] #["m1"] #[]
  let nOutCat := pbNode "Concat" "out_cat" #["m0", "m1"] #["y"] #[pbAttrInt "axis" 2]
  let g := pbGraph "ccat_cslice_shared_prod_keeplive"
    #[pbVITyped "x" #[1, 4, 1, 16], pbVITyped "b" #[1, 1, 16, 16]]
    #[pbVITyped "y" #[1, 1, 24, 16]]
    #[w0, w1, s0, e0, e1, ax1, shA0, shA1]
    #[nC0, nC1, nCat, nSl0, nSl1, nR0, nR1, nAbsB, nMm0, nMm1, nOutCat]
  let dX ← dimsOfShape! "ccat_cslice_shared_prod_keeplive/x" [1, 4, 1, 16]
  let dB ← dimsOfShape! "ccat_cslice_shared_prod_keeplive/b" [1, 1, 16, 16]
  checkOnnxConcurrent0Ulp "ccat_cslice_shared_prod_keeplive" (pbWrapModel 17 g)
    #[[1, 4, 1, 16], [1, 1, 16, 16]]
    #[mkSurfacePattern dX 64 smallFp16Vals, mkSurfacePattern dB 65 smallFp16Vals]
    [1, 1, 24, 16]

public def runOnnxTensorOpsTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel (#[
    fun () => runCheck "onnx-tensor-ops: Reshape 4D<->3D<->2D (0/-1, int64Data)" (fun () => testReshapeInt64Data),
    fun () => runCheck "onnx-tensor-ops: Reshape 4D<->3D<->2D (0/-1, rawData)" (fun () => testReshapeRawData),
    fun () => runCheck "onnx-tensor-ops: Reshape 4D->2D output" (fun () => testReshape2dOutput),
    fun () => runCheck "onnx-tensor-ops: Transpose 4D [1,3,16,64]->[1,3,64,16] explicit perm" (fun () => testTranspose4dExplicit),
    fun () => runCheck "onnx-tensor-ops: Transpose default reverse perm (4D & 2D)" (fun () => testTransposeDefaultReverse),
    fun () => runCheck "onnx-tensor-ops: Slice opset 13 3D H=1 CLS extraction" (fun () => testSlice3dClsExtract),
    fun () => runCheck "onnx-tensor-ops: Slice opset 13 negative indices/axes & INT64_MAX" (fun () => testSliceNegAndInt64Max),
    fun () => runCheck "onnx-tensor-ops: Slice opset 13 optional axes/steps" (fun () => testSliceOptionalAxesSteps),
    fun () => runCheck "onnx-tensor-ops: Slice opset 9 negative rejection" (fun () => testSliceRejectOpset9),
    fun () => runCheck "onnx-tensor-ops: Concat 3D H=1 axis=1 cls_token + runtime" (fun () => testConcat3dAxis1ClsToken),
    fun () => runCheck "onnx-tensor-ops: Concat 4D axis=3 W-concat cls_token + runtime" (fun () => testConcat4dAxis3WClsToken),
    fun () => runCheck "onnx-tensor-ops: MatMul 2D [4,16]x[16,8] & 3D [2,8,16]x[2,16,8]" (fun () => testMatMul2dAnd3d),
    fun () => runCheck "onnx-tensor-ops: MatMul 4D Q@Transpose(K) fused trB=true 0-ULP" (fun () => testMatMul4dQTransposeKFused),
    fun () => runCheck "onnx-tensor-ops: MatMul 3D act x FP16 initializer [1,8,16]x[16,32]" (fun () => testMatMulActXInit),
    fun () => runCheck "onnx-tensor-ops: Binary uniform scalar Mul & Div (PE fast path)" (fun () => testBinaryUniformScalarFastPath),
    fun () => runCheck "onnx-tensor-ops: Binary non-uniform pos_embed & channel Add/Sub/Mul/Div" (fun () => testBinaryNonUniformPosEmbedAndChannel),
    fun () => runCheck "onnx-tensor-ops: Binary activation x activation Div (4D & 2D)" (fun () => testBinaryActXActDiv),
    fun () => runCheck "onnx-tensor-ops: Concat 4D H=1 W-axis ViT wO=197 (chunked transpose)" (fun () => testConcat4dAxis3WVit197),
    fun () => runCheck "onnx-tensor-ops: Transpose 4D [1,3,197,64]->[1,3,64,197] (H=197 > 128)" (fun () => testTranspose4dVitH197),
    fun () => runCheck "onnx-tensor-ops: Reshape ViT CLS bridge [1,1,192]<->[1,192] (N=192 > 128)" (fun () => testReshapeVitClsBridge192),
    fun () => runCheck "onnx-tensor-ops: MatMul 2D m==1 [1,16]x[16,8]->[1,8]" (fun () => testMatMul2dM1),
    fun () => runCheck "onnx-tensor-ops: Slice 2D o0==1 [4,16]->[1,16]" (fun () => testSlice2dOutRow1),
    fun () => runCheck "onnx-tensor-ops: Binary Add 2D [1,16]+[4,16]->[4,16] (liftBinaryOperand2D)" (fun () => testBinaryAdd2dRow1Broadcast),
    fun () => runCheck "onnx-tensor-ops: Transpose 3D h==1 [1,4,8] perm=[2,1,0] & [1,2,0]" (fun () => testTranspose3dH1NonTrivial)
  ] ++ #[
    fun () => runCheck "onnx-tensor-ops: Zero-copy byte-identical Reshape & matmul_pack (0 ne_view, 0-ULP)" (fun () => testZeroCopyReshapeAndMatmulPack),
    fun () => runCheck "onnx-tensor-ops: Zero-copy cSlice from DRAM scratch into Conv/PE/NeAct/Transpose (0 slice tasks, 0-ULP)" (fun () => testZeroCopyCSliceFromDramScratch),
    fun () => runCheck "onnx-tensor-ops: Zero-copy chunked 3D Transpose [1,260,128]->[1,128,260] (3 ne_view, 0B scratch, 0-ULP)" (fun () => testZeroCopyChunkedTranspose3D),
    fun () => runCheck "onnx-tensor-ops: Zero-copy chunked 4D HW Transpose [1,1,260,128]->[1,1,128,260] (3 ne_view, 0B scratch, 0-ULP)" (fun () => testZeroCopyChunkedTranspose4DHW),
    fun () => runCheck "onnx-tensor-ops: wConcat fallback (mixed producer & ane_hx_dma_tile extent guard, 0-ULP)" (fun () => testWConcatFallbackEdgeCases),
    fun () => runCheck "onnx-tensor-ops: Zero-copy cConcat->cSlice->Reshape->MatMul sync (0 ne_view, 0-ULP)" (fun () => testZeroCopyCConcatCSliceReshapeMatmulSync),
    fun () => runCheck "onnx-tensor-ops: Zero-copy graph-output Reshape minDramBytes guard (0-ULP)" (fun () => testZeroCopyGraphOutReshapeMinDramGuard),
    fun () => runCheck "onnx-tensor-ops: wConcat multi-output sparse coverage guard (het & hom+downstream, 0-ULP)" (fun () => testWConcatMultiOutputSparseCoverage),
    fun () => runCheck "onnx-tensor-ops: cConcat->cSlice shared-producer neMatmul keepLive Rule 3 (0-ULP)" (fun () => testCConcatCSliceSharedProducerMatmulKeepLive)
  ])

end OnnxTensorOpsTests
