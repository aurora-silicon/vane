module

public import Test.Harness
import Test.Onnx.Common
import Vane.Spec.FrozenE2E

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
# Verified Extended ONNX Lifting, Folding, View Bridges & Raw ViT E2E Tests (`Test.OnnxExtended`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytes` across `h16` and `h17`:

1. Compile-time metadata, `Constant` (FP16 / INT64 / FLOAT32 → `Cast` → FP16), `Shape`
   (including opset 15 `start`/`end`), `Identity` (across runtime, const, INT64, F32, 5D views),
   extended `Cast` (`FP16→FP16`, `INT64→INT64`, `FLOAT32→FP16`), and all static `INT64`
   shape-graph ops (`Gather`, `Slice`, `Unsqueeze`, `Squeeze`, `Reshape`, `Concat`, `Add`, `Sub`,
   `Mul`, `Div`, `ConstantOfShape` in INT64/F32/FP16, `Expand`).
2. Zero-`Float` compile-time FP16 constant folding (`Transpose(const W)`, `Sqrt(Constant(64))`,
   `Div(1, Sqrt(64))`, `Expand(const)`, `Reshape`/`Slice`/`Concat`/`Gather`/`Pow`/`Neg`/`Relu`).
3. New runtime ops: `Erf` (4D/3D/2D), `Pow` (all 6 exponents `2.0`, `1.0`, `0.5`, `-0.5`, `-1.0`,
   `3.0`), runtime FP16 `Expand` (no-op + singleton expansion), and activation `Gather` (scalar
   index `x[:, 0]` + 1D contiguous & non-contiguous indices + negative index).
4. Power-of-two patchify 2D `Conv`: `4×4 s=4` (with & without bias), `8×8 s=8` with bias,
   `16×16 s=16` with bias.
5. Generalized view bridges & rank-5 symbolic view chain collapsing:
   - Chunked 3D transpose `[1, 192, 196] → [1, 196, 192]` and 4D `[1, 192, 1, 16] → [1, 16, 1, 192]`.
   - Non-32-aligned W flatten `[1, 16, 14, 14] → [1, 16, 196]` and `[1, 16, 1, 196]`.
   - Rank-5 QKV unpack `[1, 16, 576] → Reshape([1, 16, 3, 3, 64]) → Transpose([2, 0, 3, 1, 4])`
     collapsed via `3× Gather(axis=0)`, `Split(axis=0) + 3× Squeeze(axis=0)`, and `Slice + Reshape`.
6. Full compact raw tokens-first 1-block Vision Transformer (`[1, 3, 36, 36]` → patchify `4×4 s=4`
   → `Shape`-driven non-32-aligned flatten → transpose → CLS `Expand` + `Concat` + F32→FP16 `Cast`
   pos embed → `LayerNormalization` → const-folded `Transpose(W)` QKV `MatMul` → 5D QKV unpack →
   const-folded `1/sqrt(d_h)` scaled dot-product attention → output proj + residual →
   `LayerNormalization` + `Erf`-based GELU MLP + residual → final `LayerNormalization` → CLS
   `Gather(axis=1, idx=0)` → classifier head `[1, 8]`), verified at 0 ULP on `h16` and `h17`.
-/

namespace OnnxExtendedTests

-- ============================================================================
-- Local Zero-Float Protobuf Helpers & Memoized Extended Spec Driver
-- ============================================================================

/-- Encode raw IEEE-754 FLOAT32 `UInt32` bit words into a `TensorProto` (`data_type = 1`,
    zero `Float` usage). -/
private def pbF32BitsRawTensor (name : String) (dims : Array Int) (bits : Array UInt32) : ProtoBuilder :=
  let raw := bits.foldl (init := ByteArray.emptyWithCapacity (4 * bits.size)) fun acc w =>
    pushU32LE acc w
  let b := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat
  let b := if dims.isEmpty then b else b.writePackedInt64 1 dims
  b.writeBytes 9 raw

private def pbConstTensorNode (name outName : String) (tb : ProtoBuilder) : ProtoBuilder :=
  pbNode "Constant" name #[] #[outName] #[pbAttrTensor "value" tb]

private def pbCastNode (name inName outName : String) (toType : Int) : ProtoBuilder :=
  pbNode "Cast" name #[inName] #[outName] #[pbAttrInt "to" toType]

/-- Exact memoized driver for `evalOnnxGraphExtended`: materializes newly produced `TensorVal`
    closures after each node so deep graphs evaluate in linear time while preserving bit-exact
    equality with `evalOnnxBytes`. -/
private def materializeTensorValExt (tv : TensorVal UInt16) : TensorVal UInt16 :=
  let arr := Array.ofFn (n := shapeProd tv.shape) tv.data
  { shape := tv.shape
    data := fun idx => arr[idx.val]'(by simp [arr]) }

private def materializeEnvPrefixExt : Nat → OnnxValEnv → OnnxValEnv
  | 0, env => env
  | n + 1, (nm, tv) :: rest => (nm, materializeTensorValExt tv) :: materializeEnvPrefixExt n rest
  | _ + 1, [] => []

private def evalOnnxBytesExtendedMemoized (rawOnnx : ByteArray)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let model ← parseOnnx rawOnnx
  let opset ← extractDefaultOnnxOpset model.opsetImports.toList
  let g := model.graph
  let (fp16Inits, int64Inits, quantInits, f32Inits) ← extractOnnxAllInitSpecsWithF32 g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "evalOnnxBytesExtendedMemoized: ONNX graph has 0 outputs"
  let envIn ← buildOnnxInputEnv inSpecs.toList inputs.toList []
  let mut st : OnnxEvalState := {
    fp16Inits := fp16Inits.toList
    quantInits := quantInits
    int64Inits := int64Inits
    f32Inits := f32Inits
    deqEnv := []
    env := buildOnnxInitEnv fp16Inits.toList envIn
  }
  for nd in g.nodes do
    let prevLen := st.env.length
    let st' ← evalOnnxNodeExtended opset st nd
    let envM :=
      if st'.env.length > prevLen then
        materializeEnvPrefixExt (st'.env.length - prevLen) st'.env
      else
        st'.env
    st := { st' with env := envM }
  let outs ← collectOnnxOutputs st.env g.outputs.toList
  pure outs.toArray

private def checkOnnxExtendedMemoized0Ulp (label : String) (rawOnnx : ByteArray)
    (inShapes : Array (List Nat)) (inSurfs : Array (Machine.Surface UInt16))
    (outShapes : Array (List Nat))
    (opts : CompileOnnxOpts := {})
    (checkChain : Target → VerifiedUnifiedChain → TaskVerifySummary → Except String Unit := fun _ _ _ => pure ()) :
    Except String Unit := do
  if inShapes.size != inSurfs.size then
    throw s!"{label}: inShapes/inSurfs size mismatch"
  let outDims ← outShapes.mapM (dimsOfShape! label)
  let wantSurfs ← evalOnnxBytesExtendedMemoized rawOnnx inSurfs
  if wantSurfs.size != outShapes.size then
    throw s!"{label}: expected {outShapes.size} outputs, got {wantSurfs.size}"
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawOnnx { opts with target := tgt }
    let some (hwx0, info0) := unifiedChainStepHwx? chain 0
      | throw s!"{label}/{tgt.name}: missing step 0 HWX"
    let (summary, _) ← verifyHwxTasksWithFootprints hwx0 info0 true
    checkChain tgt chain summary
    let stepTraces ← buildConcurrentTraces s!"{label}/{tgt.name}" chain
    let gotSurfs ← runUnifiedChainConcurrentOnnx chain inSurfs stepTraces
    if gotSurfs.size != outShapes.size then
      throw s!"{label}/{tgt.name}: expected {outShapes.size} outputs, got {gotSurfs.size}"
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

-- ============================================================================
-- 1. Constant, Shape, Identity, Extended Cast, & Static INT64 Shape-Graph Ops
-- ============================================================================

private def testConstantCastIdentity (_ : Unit) : Except String Unit := do
  -- Exercises:
  -- - Constant(FP16) -> Identity(const FP16) -> Cast(FP16->FP16)
  -- - Constant(FLOAT32) -> Identity(F32) -> Cast(F32->FP16)
  -- - FLOAT32 initializer -> Cast(F32->FP16)
  -- - Identity(runtime FP16) -> Cast(FP16->FP16)
  -- - Constant(INT64) -> Identity(INT64) -> Cast(INT64->INT64) -> Reshape target
  let dIn ← dimsOfShape! "const_cast_id" [1, 2, 4, 8]
  let xSurf := mkSurfacePattern dIn 1 smallFp16Vals
  -- F32 bits: 0.5f = 0x3f000000, 1.5f = 0x3fc00000, -0.25f = 0xbe800000, 2.0f = 0x40000000
  let f32InitBits : Array UInt32 := #[0x3f000000, 0x3fc00000, 0xbe800000, 0x40000000,
    0x3f000000, 0x3fc00000, 0xbe800000, 0x40000000]
  let f32Init := pbF32BitsRawTensor "f32_scale" #[1, 1, 1, 8] f32InitBits
  let cF32 := pbConstTensorNode "c_f32" "f32_c" (pbF32BitsRawTensor "" #[1] #[0x3f800000]) -- 1.0f
  let cF16 := pbConstTensorNode "c_f16" "f16_c" (pbTensorFp16Raw "" #[1, 1, 1, 8] (mkDetFp16Words 8 2 smallFp16Vals))
  let cSh := pbConstTensorNode "c_sh" "sh_i64" (pbI64RawTensor "" #[3] #[1, 8, 8])
  let nodes : Array ProtoBuilder := #[
    cF32, cF16, cSh,
    pbNode "Identity" "id_x" #["x"] #["x_id"],
    pbCastNode "cast_x" "x_id" "x_c" onnxFloat16,
    pbNode "Identity" "id_f32" #["f32_c"] #["f32_c_id"],
    pbCastNode "cast_f32c" "f32_c_id" "f16_one" onnxFloat16,
    pbCastNode "cast_f32init" "f32_scale" "f16_scale" onnxFloat16,
    pbNode "Identity" "id_f16c" #["f16_c"] #["f16_c_id"],
    pbCastNode "cast_f16c" "f16_c_id" "f16_bias" onnxFloat16,
    pbNode "Mul" "mul1" #["x_c", "f16_scale"] #["h1"],
    pbNode "Add" "add1" #["h1", "f16_bias"] #["h2"],
    pbNode "Mul" "mul2" #["h2", "f16_one"] #["h3"],
    pbNode "Identity" "id_sh" #["sh_i64"] #["sh_id"],
    pbCastNode "cast_sh" "sh_id" "sh_c" _root_.onnxInt64,
    pbNode "Reshape" "rsh" #["h3", "sh_c"] #["y"]
  ]
  let g := pbGraph "const_cast_id" #[pbVITyped "x" #[1, 2, 4, 8]] #[pbVITyped "y" #[1, 8, 8]] #[f32Init] nodes
  checkOnnxConcurrent0Ulp "const_cast_id" (pbWrapModel 17 g) #[[1, 2, 4, 8]] #[xSurf] [1, 8, 8]

private def testShapeAndStaticInt64Graph (_ : Unit) : Except String Unit := do
  -- Input x : [1, 4, 2, 8]
  -- Exercises ALL static INT64 shape-graph ops:
  -- 1. Shape(x) -> [1, 4, 2, 8]
  -- 2. Shape(x, start=1, end=3) -> [4, 2]
  -- 3. Gather(sh_full, idx=0) -> scalar 1; Gather(sh_mid, idx=0) -> 4; Gather(sh_mid, idx=1) -> 2
  -- 4. Mul(4, 2) -> 8; Add(8, 0) -> 8; Sub(8, 0) -> 8; Div(8, 1) -> 8
  -- 5. Slice(sh_full, starts=[3], ends=[4]) -> [8]
  -- 6. Unsqueeze(scalar 1, [0]) -> [1]; Unsqueeze(8, [0]) -> [1] (value 8)
  -- 7. Squeeze([1, 1] -> [1]) + Reshape([1] -> [1])
  -- 8. Expand(INT64 [1] val=1 -> [2]) -> [1, 1], Slice [0:1] -> [1]
  -- 9. Concat([1], [8], [8], axis=0) -> target shape [1, 8, 8]
  -- 10. ConstantOfShape for INT64, FLOAT32 (-> Cast -> FP16), and FP16!
  let dIn ← dimsOfShape! "shape_i64" [1, 4, 2, 8]
  let xSurf := mkSurfacePattern dIn 3 smallFp16Vals
  let c0 := pbI64RawTensor "c0" #[] #[0]
  let c1 := pbI64RawTensor "c1" #[] #[1]
  let c3Arr := pbI64RawTensor "c3_arr" #[1] #[3]
  let c4Arr := pbI64RawTensor "c4_arr" #[1] #[4]
  let cAx0 := pbI64RawTensor "ax0" #[1] #[0]
  let cTwo := pbI64RawTensor "two_arr" #[1] #[2]
  let cSh11 := pbI64RawTensor "sh_1_1" #[2] #[1, 1]
  let cSh1 := pbI64RawTensor "sh_1" #[1] #[1]
  let cZeroArr := pbI64RawTensor "zero_arr" #[1] #[0]
  let cOneArr := pbI64RawTensor "one_arr" #[1] #[1]
  let nodes : Array ProtoBuilder := #[
    pbNode "Shape" "sh_all" #["x"] #["s_full"],
    pbNode "Shape" "sh_slice" #["x"] #["s_mid"] #[pbAttrInt "start" 1, pbAttrInt "end" 3],
    -- Gather scalars from s_full and s_mid
    pbNode "Gather" "g_b" #["s_full", "c0"] #["dim_b"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "g_c" #["s_mid", "c0"] #["dim_c"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "g_h" #["s_mid", "c1"] #["dim_h"] #[pbAttrInt "axis" 0],
    -- ConstantOfShape INT64 ([1] of 1s) -> Squeeze to scalar -> Add/Sub/Mul/Div
    pbNode "ConstantOfShape" "cos_i64" #["c1_arr"] #["i64_one_1d"] #[pbAttrTensor "value" (pbI64RawTensor "" #[1] #[1])],
    pbNode "Squeeze" "sq_one" #["i64_one_1d", "ax0"] #["i64_one_s"],
    pbNode "Mul" "mul_ch" #["dim_c", "dim_h"] #["ch_prod"],            -- 4 * 2 = 8
    pbNode "Add" "add_ch" #["ch_prod", "i64_one_s"] #["ch_p1"],        -- 9
    pbNode "Sub" "sub_ch" #["ch_p1", "i64_one_s"] #["ch_back"],        -- 8
    pbNode "Div" "div_ch" #["ch_back", "i64_one_s"] #["ch_final"],     -- 8
    -- Unsqueeze + Reshape + Expand + Slice on INT64
    pbNode "Unsqueeze" "unsq_b" #["dim_b", "ax0"] #["b_1d"],           -- [1]
    pbNode "Expand" "exp_b" #["b_1d", "two_arr"] #["b_2d"],            -- [1, 1]
    pbNode "Slice" "sl_b" #["b_2d", "zero_arr", "one_arr"] #["b_sl"],  -- [1]
    pbNode "Unsqueeze" "unsq_ch" #["ch_final", "ax0"] #["ch_1d"],      -- [8]
    pbNode "Reshape" "rsh_ch" #["ch_1d", "sh_1_1"] #["ch_2d"],         -- [[8]]
    pbNode "Squeeze" "sq_ch" #["ch_2d", "ax0"] #["ch_1d_ok"],          -- [8]
    pbNode "Slice" "sl_w" #["s_full", "c3_arr", "c4_arr"] #["w_1d"],   -- [8]
    pbNode "Concat" "cat_sh" #["b_sl", "ch_1d_ok", "w_1d"] #["target_sh"] #[pbAttrInt "axis" 0],
    -- Reshape x [1, 4, 2, 8] -> [1, 8, 8]
    pbNode "Reshape" "rsh_x" #["x", "target_sh"] #["x3"],
    -- ConstantOfShape FP16 (shape [1, 8, 8], val = 0.25 = 0x3400) + ConstantOfShape F32 (val = 0.5f = 0x3f000000) -> Cast -> FP16
    pbNode "ConstantOfShape" "cos_f16" #["target_sh"] #["c_add_f16"]
      #[pbAttrTensor "value" (pbTensorFp16Raw "" #[1] #[0x3400])],
    pbNode "ConstantOfShape" "cos_f32" #["target_sh"] #["c_mul_f32"]
      #[pbAttrTensor "value" (pbF32BitsRawTensor "" #[1] #[0x3f000000])],
    pbCastNode "cast_cos_f32" "c_mul_f32" "c_mul_f16" onnxFloat16,
    pbNode "Mul" "mul_out" #["x3", "c_mul_f16"] #["h1"],
    pbNode "Add" "add_out" #["h1", "c_add_f16"] #["y"]
  ]
  let g := pbGraph "shape_i64_graph" #[pbVITyped "x" #[1, 4, 2, 8]] #[pbVITyped "y" #[1, 8, 8]]
    #[c0, c1, c3Arr, c4Arr, cAx0, cTwo, cSh11, cSh1, cZeroArr, cOneArr,
      pbI64RawTensor "c1_arr" #[1] #[1]] nodes
  checkOnnxConcurrent0Ulp "shape_i64_graph" (pbWrapModel 17 g) #[[1, 4, 2, 8]] #[xSurf] [1, 8, 8]

-- ============================================================================
-- 2. Compile-Time FP16 Constant Folding (Zero-Float)
-- ============================================================================

private def testFp16ConstantFolding (_ : Unit) : Except String Unit := do
  -- Exercises compile-time FP16 constant folding (0 emitted ops for folded chains):
  -- - Transpose(const W [16, 8]) -> [8, 16] used in MatMul([1, 4, 8], W^T)
  -- - Sqrt(Constant(64.0)) -> 8.0, Div(Constant(1.0), Sqrt(64.0)) -> 0.125 used in Mul
  -- - Expand(const [1, 1, 16] -> [1, 4, 16]) + Neg + Relu used in Add
  -- - Reshape + Slice + Concat + Gather on FP16 constants
  let dIn ← dimsOfShape! "const_fold" [1, 4, 8]
  let xSurf := mkSurfacePattern dIn 5 smallFp16Vals
  let wInit := pbTensorFp16Raw "w_raw" #[16, 8] (mkDetFp16Words (16 * 8) 6 smallFp16Vals)
  let bSeed := pbTensorFp16Raw "b_seed" #[1, 1, 16] (mkDetFp16Words 16 7 smallFp16Vals)
  let c64 := pbConstTensorNode "c_64" "f16_64" (pbTensorFp16Raw "" #[1, 1] #[0x5400]) -- 64.0
  let c1 := pbConstTensorNode "c_1" "f16_1" (pbTensorFp16Raw "" #[1, 1] #[0x3c00])    -- 1.0
  let expSh := pbI64RawTensor "exp_sh" #[3] #[1, 4, 16]
  let nodes : Array ProtoBuilder := #[
    c64, c1,
    pbNode "Transpose" "tr_w" #["w_raw"] #["w_t"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "Sqrt" "sqrt_64" #["f16_64"] #["s8"],
    pbNode "Div" "inv_s8" #["f16_1", "s8"] #["scale"],
    pbNode "Expand" "exp_b" #["b_seed", "exp_sh"] #["b_exp"],
    pbNode "Neg" "neg_b" #["b_exp"] #["b_neg"],
    pbNode "Relu" "relu_b" #["b_neg"] #["b_folded"],
    pbNode "MatMul" "mm" #["x", "w_t"] #["h1"],
    pbNode "Mul" "mul_s" #["h1", "scale"] #["h2"],
    pbNode "Add" "add_b" #["h2", "b_folded"] #["y"]
  ]
  let g := pbGraph "fp16_const_fold" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 16]]
    #[wInit, bSeed, expSh] nodes
  checkOnnxConcurrent0Ulp "fp16_const_fold" (pbWrapModel 17 g) #[[1, 4, 8]] #[xSurf] [1, 4, 16]

-- ============================================================================
-- 3. New Runtime Ops: Erf, Pow (all 6 exponents), FP16 Expand, Activation Gather
-- ============================================================================

private def testErfOps (_ : Unit) : Except String Unit := do
  -- 4D Erf
  let d4 ← dimsOfShape! "erf_4d" [1, 4, 2, 8]
  let x4 := mkSurfacePattern d4 10 neNormFp16Vals
  let g4 := pbGraph "erf_4d" #[pbVITyped "x" #[1, 4, 2, 8]] #[pbVITyped "y" #[1, 4, 2, 8]] #[]
    #[pbNode "Erf" "erf1" #["x"] #["y"]]
  checkOnnxConcurrent0Ulp "erf_4d" (pbWrapModel 17 g4) #[[1, 4, 2, 8]] #[x4] [1, 4, 2, 8]

  -- 3D Erf
  let d3 ← dimsOfShape! "erf_3d" [1, 4, 8]
  let x3 := mkSurfacePattern d3 11 neNormFp16Vals
  let g3 := pbGraph "erf_3d" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[]
    #[pbNode "Erf" "erf2" #["x"] #["y"]]
  checkOnnxConcurrent0Ulp "erf_3d" (pbWrapModel 17 g3) #[[1, 4, 8]] #[x3] [1, 4, 8]

  -- 2D Erf
  let d2 ← dimsOfShape! "erf_2d" [4, 8]
  let x2 := mkSurfacePattern d2 12 neNormFp16Vals
  let g2 := pbGraph "erf_2d" #[pbVITyped "x" #[4, 8]] #[pbVITyped "y" #[4, 8]] #[]
    #[pbNode "Erf" "erf3" #["x"] #["y"]]
  checkOnnxConcurrent0Ulp "erf_2d" (pbWrapModel 17 g2) #[[4, 8]] #[x2] [4, 8]

private def testPowAllExponents (_ : Unit) : Except String Unit := do
  let cases : Array (String × UInt16 × Array UInt16 × List Nat) := #[
    ("pow_2",      0x4000, smallFp16Vals, [1, 4, 8]),
    ("pow_1",      0x3c00, neNormFp16Vals, [1, 4, 2, 8]),
    ("pow_0_5",    0x3800, posFp16Vals,   [1, 4, 8]),
    ("pow_neg0_5", 0xb800, posFp16Vals,   [1, 4, 8]),
    ("pow_neg1",   0xbc00, posDivFp16Vals, [4, 8]),
    ("pow_3",      0x4200, smallFp16Vals, [1, 4, 8])
  ]
  for (lbl, expWord, palette, sh) in cases do
    let d ← dimsOfShape! lbl sh
    let xSurf := mkSurfacePattern d 13 palette
    let eInit := pbTensorFp16Raw "exp" #[] #[expWord]
    let nodes : Array ProtoBuilder :=
      if expWord == 0x3c00 then
        -- Pow(x, 1.0) lowers to a 0-node identity alias; follow with Relu for a non-empty ANE DAG.
        #[pbNode "Pow" "pow1" #["x", "exp"] #["p1"], pbNode "Relu" "r1" #["p1"] #["y"]]
      else
        #[pbNode "Pow" "pow1" #["x", "exp"] #["y"]]
    let g := pbGraph lbl #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[eInit] nodes
    checkOnnxConcurrent0Ulp lbl (pbWrapModel 17 g) #[sh] #[xSurf] sh

private def testExpandFp16Runtime (_ : Unit) : Except String Unit := do
  -- 3a. No-op Expand (outShape == inShape, 0-node identity alias; followed by Relu for non-empty DAG)
  let d0 ← dimsOfShape! "expand_noop" [1, 4, 8]
  let x0 := mkSurfacePattern d0 14 neNormFp16Vals
  let s0 := pbI64RawTensor "s0" #[3] #[1, 4, 8]
  let g0 := pbGraph "expand_noop" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]] #[s0]
    #[pbNode "Expand" "exp0" #["x", "s0"] #["e0"], pbNode "Relu" "r0" #["e0"] #["y"]]
  checkOnnxConcurrent0Ulp "expand_noop" (pbWrapModel 17 g0) #[[1, 4, 8]] #[x0] [1, 4, 8]

  -- 3b. 3D singleton axis expansion [1, 1, 16] -> [1, 4, 16]
  let d1 ← dimsOfShape! "expand_3d" [1, 1, 16]
  let x1 := mkSurfacePattern d1 15 neNormFp16Vals
  let s1 := pbI64RawTensor "s1" #[3] #[1, 4, 16]
  let g1 := pbGraph "expand_3d" #[pbVITyped "x" #[1, 1, 16]] #[pbVITyped "y" #[1, 4, 16]] #[s1]
    #[pbNode "Expand" "exp1" #["x", "s1"] #["y"]]
  checkOnnxConcurrent0Ulp "expand_3d" (pbWrapModel 17 g1) #[[1, 1, 16]] #[x1] [1, 4, 16]

  -- 3c. 4D multi-axis expansion [1, 1, 1, 8] -> [1, 2, 3, 8]
  let d2 ← dimsOfShape! "expand_4d" [1, 1, 1, 8]
  let x2 := mkSurfacePattern d2 16 neNormFp16Vals
  let s2 := pbI64RawTensor "s2" #[4] #[1, 2, 3, 8]
  let g2 := pbGraph "expand_4d" #[pbVITyped "x" #[1, 1, 1, 8]] #[pbVITyped "y" #[1, 2, 3, 8]] #[s2]
    #[pbNode "Expand" "exp2" #["x", "s2"] #["y"]]
  checkOnnxConcurrent0Ulp "expand_4d" (pbWrapModel 17 g2) #[[1, 1, 1, 8]] #[x2] [1, 2, 3, 8]

private def testGatherActivation (_ : Unit) : Except String Unit := do
  -- 3a. Scalar index x[:, 0] on [1, 8, 16] -> [1, 16] (CLS token extraction)
  let d1 ← dimsOfShape! "gather_cls" [1, 8, 16]
  let x1 := mkSurfacePattern d1 17 neNormFp16Vals
  let idx0 := pbI64RawTensor "idx0" #[] #[0]
  let g1 := pbGraph "gather_cls" #[pbVITyped "x" #[1, 8, 16]] #[pbVITyped "y" #[1, 16]] #[idx0]
    #[pbNode "Gather" "g1" #["x", "idx0"] #["y"] #[pbAttrInt "axis" 1]]
  checkOnnxConcurrent0Ulp "gather_cls" (pbWrapModel 17 g1) #[[1, 8, 16]] #[x1] [1, 16]

  -- 3b. Scalar negative index axis=2 on 4D [1, 2, 4, 8] -> [1, 2, 8]
  let d2 ← dimsOfShape! "gather_4d_neg" [1, 2, 4, 8]
  let x2 := mkSurfacePattern d2 18 neNormFp16Vals
  let idxNeg := pbI64RawTensor "idx_neg" #[] #[-1]
  let g2 := pbGraph "gather_4d_neg" #[pbVITyped "x" #[1, 2, 4, 8]] #[pbVITyped "y" #[1, 2, 8]] #[idxNeg]
    #[pbNode "Gather" "g2" #["x", "idx_neg"] #["y"] #[pbAttrInt "axis" 2]]
  checkOnnxConcurrent0Ulp "gather_4d_neg" (pbWrapModel 17 g2) #[[1, 2, 4, 8]] #[x2] [1, 2, 8]

  -- 3c. 1D contiguous indices [1, 2, 3] along axis=1 on [1, 6, 8] -> [1, 3, 8]
  let d3 ← dimsOfShape! "gather_1d_contig" [1, 6, 8]
  let x3 := mkSurfacePattern d3 19 neNormFp16Vals
  let idxC := pbI64RawTensor "idx_c" #[3] #[1, 2, 3]
  let g3 := pbGraph "gather_1d_contig" #[pbVITyped "x" #[1, 6, 8]] #[pbVITyped "y" #[1, 3, 8]] #[idxC]
    #[pbNode "Gather" "g3" #["x", "idx_c"] #["y"] #[pbAttrInt "axis" 1]]
  checkOnnxConcurrent0Ulp "gather_1d_contig" (pbWrapModel 17 g3) #[[1, 6, 8]] #[x3] [1, 3, 8]

  -- 3d. 1D non-contiguous indices [4, 0, -1] along axis=1 on [1, 6, 8] -> [1, 3, 8]
  let idxG := pbI64RawTensor "idx_g" #[3] #[4, 0, -1]
  let g4 := pbGraph "gather_1d_general" #[pbVITyped "x" #[1, 6, 8]] #[pbVITyped "y" #[1, 3, 8]] #[idxG]
    #[pbNode "Gather" "g4" #["x", "idx_g"] #["y"] #[pbAttrInt "axis" 1]]
  checkOnnxConcurrent0Ulp "gather_1d_general" (pbWrapModel 17 g4) #[[1, 6, 8]] #[x3] [1, 3, 8]

-- ============================================================================
-- 4. Power-of-Two Patchify 2D Conv (4x4 s=4, 8x8 s=8, 16x16 s=16)
-- ============================================================================

private def testPatchifyConv2D (_ : Unit) : Except String Unit := do
  -- 4a. 4x4 s=4 with bias: [1, 3, 8, 8] * [8, 3, 4, 4] + [8] -> [1, 8, 2, 2]
  let d4 ← dimsOfShape! "patch4" [1, 3, 8, 8]
  let x4 := mkSurfacePattern d4 20 smallFp16Vals
  let w4 := pbTensorFp16Raw "w" #[8, 3, 4, 4] (mkDetFp16Words (8 * 3 * 4 * 4) 21 smallFp16Vals)
  let b4 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 22 smallFp16Vals)
  let n4 := pbNode "Conv" "p4" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[4, 4], pbAttrInts "strides" #[4, 4], pbAttrInts "pads" #[0, 0, 0, 0]]
  let g4 := pbGraph "patch4_bias" #[pbVITyped "x" #[1, 3, 8, 8]] #[pbVITyped "y" #[1, 8, 2, 2]] #[w4, b4] #[n4]
  checkOnnxConcurrent0Ulp "patch4_s4_bias" (pbWrapModel 17 g4) #[[1, 3, 8, 8]] #[x4] [1, 8, 2, 2]

  -- 4b. 4x4 s=4 without bias
  let n4nb := pbNode "Conv" "p4nb" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[4, 4], pbAttrInts "strides" #[4, 4]]
  let g4nb := pbGraph "patch4_nobias" #[pbVITyped "x" #[1, 3, 8, 8]] #[pbVITyped "y" #[1, 8, 2, 2]] #[w4] #[n4nb]
  checkOnnxConcurrent0Ulp "patch4_s4_nobias" (pbWrapModel 17 g4nb) #[[1, 3, 8, 8]] #[x4] [1, 8, 2, 2]

  -- 4c. 8x8 s=8 with bias: [1, 3, 16, 16] * [8, 3, 8, 8] + [8] -> [1, 8, 2, 2]
  let d8 ← dimsOfShape! "patch8" [1, 3, 16, 16]
  let x8 := mkSurfacePattern d8 23 smallFp16Vals
  let w8 := pbTensorFp16Raw "w" #[8, 3, 8, 8] (mkDetFp16Words (8 * 3 * 8 * 8) 24 smallFp16Vals)
  let b8 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 25 smallFp16Vals)
  let n8 := pbNode "Conv" "p8" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[8, 8], pbAttrInts "strides" #[8, 8], pbAttrInts "pads" #[0, 0, 0, 0]]
  let g8 := pbGraph "patch8_bias" #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 8, 2, 2]] #[w8, b8] #[n8]
  checkOnnxConcurrent0Ulp "patch8_s8_bias" (pbWrapModel 17 g8) #[[1, 3, 16, 16]] #[x8] [1, 8, 2, 2]

  -- 4d. 16x16 s=16 with bias: [1, 3, 16, 16] * [8, 3, 16, 16] + [8] -> [1, 8, 1, 1]
  let d16 ← dimsOfShape! "patch16" [1, 3, 16, 16]
  let x16 := mkSurfacePattern d16 26 smallFp16Vals
  let w16 := pbTensorFp16Raw "w" #[8, 3, 16, 16] (mkDetFp16Words (8 * 3 * 16 * 16) 27 smallFp16Vals)
  let b16 := pbTensorFp16Raw "b" #[8] (mkDetFp16Words 8 28 smallFp16Vals)
  let n16 := pbNode "Conv" "p16" #["x", "w", "b"] #["y"]
    #[pbAttrInts "kernel_shape" #[16, 16], pbAttrInts "strides" #[16, 16], pbAttrInts "pads" #[0, 0, 0, 0]]
  let g16 := pbGraph "patch16_bias" #[pbVITyped "x" #[1, 3, 16, 16]] #[pbVITyped "y" #[1, 8, 1, 1]] #[w16, b16] #[n16]
  checkOnnxExtendedMemoized0Ulp "patch16_s16_bias" (pbWrapModel 17 g16) #[[1, 3, 16, 16]] #[x16] #[[1, 8, 1, 1]]

-- ============================================================================
-- 5. Generalized View Bridges & Rank-5 Symbolic View Chain Collapsing
-- ============================================================================

private def testGeneralizedViewBridges (_ : Unit) : Except String Unit := do
  -- 5a. Chunked 3D transpose (M = 192 > 128): [1, 192, 196] -> [1, 196, 192]
  let d3t ← dimsOfShape! "chunk_tr3d" [1, 192, 196]
  let x3t := mkSurfacePattern d3t 30 neNormFp16Vals
  let g3t := pbGraph "chunk_tr3d" #[pbVITyped "x" #[1, 192, 196]] #[pbVITyped "y" #[1, 196, 192]] #[]
    #[pbNode "Transpose" "tr" #["x"] #["y"] #[pbAttrInts "perm" #[0, 2, 1]]]
  checkOnnxExtendedMemoized0Ulp "chunk_tr3d_192x196" (pbWrapModel 17 g3t) #[[1, 192, 196]] #[x3t] #[[1, 196, 192]]

  -- 5b. Chunked 4D transpose (C = 192 > 128): [1, 192, 1, 16] -> [1, 16, 1, 192]
  let d4t ← dimsOfShape! "chunk_tr4d" [1, 192, 1, 16]
  let x4t := mkSurfacePattern d4t 31 neNormFp16Vals
  let g4t := pbGraph "chunk_tr4d" #[pbVITyped "x" #[1, 192, 1, 16]] #[pbVITyped "y" #[1, 16, 1, 192]] #[]
    #[pbNode "Transpose" "tr" #["x"] #["y"] #[pbAttrInts "perm" #[0, 3, 2, 1]]]
  checkOnnxConcurrent0Ulp "chunk_tr4d_192x16" (pbWrapModel 17 g4t) #[[1, 192, 1, 16]] #[x4t] [1, 16, 1, 192]

  -- 5c. Non-32-aligned W flatten: [1, 16, 14, 14] -> [1, 16, 196] (3D) and [1, 16, 1, 196] (4D)
  let df ← dimsOfShape! "flat_w14" [1, 16, 14, 14]
  let xf := mkSurfacePattern df 32 neNormFp16Vals
  let sh3 := pbI64RawTensor "sh3" #[3] #[1, 16, 196]
  let gf3 := pbGraph "flat_w14_3d" #[pbVITyped "x" #[1, 16, 14, 14]] #[pbVITyped "y" #[1, 16, 196]] #[sh3]
    #[pbNode "Reshape" "rsh" #["x", "sh3"] #["y"]]
  checkOnnxConcurrent0Ulp "flat_w14_to_3d" (pbWrapModel 17 gf3) #[[1, 16, 14, 14]] #[xf] [1, 16, 196]

  let sh4 := pbI64RawTensor "sh4" #[4] #[1, 16, 1, 196]
  let gf4 := pbGraph "flat_w14_4d" #[pbVITyped "x" #[1, 16, 14, 14]] #[pbVITyped "y" #[1, 16, 1, 196]] #[sh4]
    #[pbNode "Reshape" "rsh" #["x", "sh4"] #["y"]]
  checkOnnxConcurrent0Ulp "flat_w14_to_4d" (pbWrapModel 17 gf4) #[[1, 16, 14, 14]] #[xf] [1, 16, 1, 196]

private def testRank5QkvUnpack (_ : Unit) : Except String Unit := do
  -- 5a. Stock-PyTorch 5D QKV unpack via Gather(axis=0) + Identity on 5D intermediate:
  -- [1, 16, 576] -> Reshape([1, 16, 3, 3, 64]) -> Transpose([2, 0, 3, 1, 4]) -> Identity -> 3x Gather(axis=0)
  let dIn ← dimsOfShape! "qkv5d" [1, 16, 576]
  let xIn := mkSurfacePattern dIn 33 neNormFp16Vals
  let sh5 := pbI64RawTensor "sh5" #[5] #[1, 16, 3, 3, 64]
  let i0 := pbI64RawTensor "i0" #[] #[0]
  let i1 := pbI64RawTensor "i1" #[] #[1]
  let i2 := pbI64RawTensor "i2" #[] #[2]
  let nodesG : Array ProtoBuilder := #[
    pbNode "Reshape" "r5" #["x", "sh5"] #["h5"],
    pbNode "Transpose" "t5" #["h5"] #["p5"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
    pbNode "Identity" "id5" #["p5"] #["p5_id"],
    pbNode "Gather" "gq" #["p5_id", "i0"] #["q"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "gk" #["p5_id", "i1"] #["k"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "gv" #["p5_id", "i2"] #["v"] #[pbAttrInt "axis" 0]
  ]
  let gG := pbGraph "qkv5d_gather"
    #[pbVITyped "x" #[1, 16, 576]]
    #[pbVITyped "q" #[1, 3, 16, 64], pbVITyped "k" #[1, 3, 16, 64], pbVITyped "v" #[1, 3, 16, 64]]
    #[sh5, i0, i1, i2] nodesG
  checkOnnxExtendedMemoized0Ulp "qkv5d_gather" (pbWrapModel 17 gG)
    #[[1, 16, 576]] #[xIn] #[[1, 3, 16, 64], [1, 3, 16, 64], [1, 3, 16, 64]]

  -- 5b. 5D QKV unpack via Split(axis=0, num_outputs=3) + 3x Squeeze(axis=0)
  let ax0 := pbI64RawTensor "ax0" #[1] #[0]
  let nodesS : Array ProtoBuilder := #[
    pbNode "Reshape" "r5" #["x", "sh5"] #["h5"],
    pbNode "Transpose" "t5" #["h5"] #["p5"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
    pbNode "Split" "sp5" #["p5"] #["q5", "k5", "v5"] #[pbAttrInt "axis" 0, pbAttrInt "num_outputs" 3],
    pbNode "Squeeze" "sq_q" #["q5", "ax0"] #["q"],
    pbNode "Squeeze" "sq_k" #["k5", "ax0"] #["k"],
    pbNode "Squeeze" "sq_v" #["v5", "ax0"] #["v"]
  ]
  let gS := pbGraph "qkv5d_split_squeeze"
    #[pbVITyped "x" #[1, 16, 576]]
    #[pbVITyped "q" #[1, 3, 16, 64], pbVITyped "k" #[1, 3, 16, 64], pbVITyped "v" #[1, 3, 16, 64]]
    #[sh5, ax0] nodesS
  checkOnnxExtendedMemoized0Ulp "qkv5d_split_squeeze" (pbWrapModel 18 gS)
    #[[1, 16, 576]] #[xIn] #[[1, 3, 16, 64], [1, 3, 16, 64], [1, 3, 16, 64]]

-- ============================================================================
-- 6. Compact Raw Tokens-First 1-Block ViT End-to-End (0 ULP vs evalOnnxBytes)
-- ============================================================================

private def testRawTokensFirstViT1Block (_ : Unit) : Except String Unit := do
  -- Image: [1, 3, 36, 36] -> patchify 4x4 s=4 -> [1, 64, 9, 9] -> Shape-driven non-32-aligned
  -- flatten [1, 64, 81] -> Transpose [1, 81, 64] -> CLS Expand+Concat [1, 82, 64] ->
  -- F32->FP16 Cast pos_embed Add -> LN1 -> QKV MatMul(Transpose(W)) + b ->
  -- 5D QKV unpack [1, 82, 3, 2, 32] -> Transpose [2, 0, 3, 1, 4] -> 3x Gather(axis=0) ->
  -- Scaled dot-product attention (scale = Div(1, Sqrt(32))) -> Transpose [0, 2, 1, 3] ->
  -- Reshape [1, 82, 64] -> Proj + residual -> LN2 -> FC1 [1, 82, 128] ->
  -- Erf-based GELU (0.5 * x * (1 + Erf(x / Sqrt(2)))) -> FC2 [1, 82, 64] + residual ->
  -- Final LN -> CLS Gather(axis=1, idx=0) [1, 64] -> Head MatMul [1, 8].
  let dImg ← dimsOfShape! "vit_1block" [1, 3, 36, 36]
  let xImg := mkSurfacePattern dImg 40 smallFp16Vals

  let cDim : Nat := 64
  let nHeads : Nat := 2
  let dHead : Nat := 32
  let nTok : Nat := 82
  let mlpDim : Nat := 128
  let nCls : Nat := 8

  -- Weights & initializers
  let wPatch := pbTensorFp16Raw "w_patch" (toIntDims [cDim, 3, 4, 4]) (mkDetFp16Words (cDim * 3 * 4 * 4) 41 smallFp16Vals)
  let bPatch := pbTensorFp16Raw "b_patch" (toIntDims [cDim]) (mkDetFp16Words cDim 42 smallFp16Vals)
  -- F32 positional embedding -> Cast to FP16
  let posBits : Array UInt32 := Array.ofFn (n := nTok * cDim) fun i =>
    let pat : Array UInt32 := #[0x3d800000, 0xbd800000, 0x3e000000, 0xbe000000] -- +/-0.0625, +/-0.125
    pat[i.val % pat.size]!
  let posF32 := pbF32BitsRawTensor "pos_f32" (toIntDims [1, nTok, cDim]) posBits

  let ln1Scale := pbTensorFp16Raw "ln1_g" (toIntDims [cDim]) (mkDetFp16Words cDim 43 posFp16Vals)
  let ln1Bias  := pbTensorFp16Raw "ln1_b" (toIntDims [cDim]) (mkDetFp16Words cDim 44 smallFp16Vals)
  let wQkv := pbTensorFp16Raw "w_qkv_raw" (toIntDims [3 * cDim, cDim]) (mkDetFp16Words (3 * cDim * cDim) 45 smallFp16Vals)
  let bQkv := pbTensorFp16Raw "b_qkv" (toIntDims [3 * cDim]) (mkDetFp16Words (3 * cDim) 46 smallFp16Vals)
  let wProj := pbTensorFp16Raw "w_proj_raw" (toIntDims [cDim, cDim]) (mkDetFp16Words (cDim * cDim) 47 smallFp16Vals)
  let bProj := pbTensorFp16Raw "b_proj" (toIntDims [cDim]) (mkDetFp16Words cDim 48 smallFp16Vals)

  let ln2Scale := pbTensorFp16Raw "ln2_g" (toIntDims [cDim]) (mkDetFp16Words cDim 49 posFp16Vals)
  let ln2Bias  := pbTensorFp16Raw "ln2_b" (toIntDims [cDim]) (mkDetFp16Words cDim 50 smallFp16Vals)
  let wFc1 := pbTensorFp16Raw "w_fc1_raw" (toIntDims [mlpDim, cDim]) (mkDetFp16Words (mlpDim * cDim) 51 smallFp16Vals)
  let bFc1 := pbTensorFp16Raw "b_fc1" (toIntDims [mlpDim]) (mkDetFp16Words mlpDim 52 smallFp16Vals)
  let wFc2 := pbTensorFp16Raw "w_fc2_raw" (toIntDims [cDim, mlpDim]) (mkDetFp16Words (cDim * mlpDim) 53 smallFp16Vals)
  let bFc2 := pbTensorFp16Raw "b_fc2" (toIntDims [cDim]) (mkDetFp16Words cDim 54 smallFp16Vals)

  let lnFScale := pbTensorFp16Raw "lnf_g" (toIntDims [cDim]) (mkDetFp16Words cDim 55 posFp16Vals)
  let lnFBias  := pbTensorFp16Raw "lnf_b" (toIntDims [cDim]) (mkDetFp16Words cDim 56 smallFp16Vals)
  let wHead := pbTensorFp16Raw "w_head_raw" (toIntDims [nCls, cDim]) (mkDetFp16Words (nCls * cDim) 57 smallFp16Vals)
  let bHead := pbTensorFp16Raw "b_head" (toIntDims [nCls]) (mkDetFp16Words nCls 58 smallFp16Vals)

  -- Shape/index INT64 initializers
  let i0 := pbI64RawTensor "i0" #[] #[0]
  let i1 := pbI64RawTensor "i1" #[] #[1]
  let i2 := pbI64RawTensor "i2" #[] #[2]
  let ax0 := pbI64RawTensor "ax0" #[1] #[0]
  let clsExpSh := pbI64RawTensor "cls_exp_sh" #[3] (toIntDims [1, 1, cDim])
  let shQkv5 := pbI64RawTensor "sh_qkv5" #[5] (toIntDims [1, nTok, 3, nHeads, dHead])
  let shMerge := pbI64RawTensor "sh_merge" #[3] (toIntDims [1, nTok, cDim])

  let inits : Array ProtoBuilder := #[
    wPatch, bPatch, posF32,
    ln1Scale, ln1Bias, wQkv, bQkv, wProj, bProj,
    ln2Scale, ln2Bias, wFc1, bFc1, wFc2, bFc2,
    lnFScale, lnFBias, wHead, bHead,
    i0, i1, i2, ax0, clsExpSh, shQkv5, shMerge
  ]

  let nodes : Array ProtoBuilder := #[
    -- 1. Patchify Conv 4x4 s=4: [1, 3, 36, 36] -> [1, 64, 9, 9]
    pbNode "Conv" "patch_conv" #["x", "w_patch", "b_patch"] #["p4d"]
      #[pbAttrInts "kernel_shape" #[4, 4], pbAttrInts "strides" #[4, 4], pbAttrInts "pads" #[0, 0, 0, 0]],
    -- 2. Shape-graph computed flatten shape [1, 64, 81]
    pbNode "Shape" "p_sh_bc" #["p4d"] #["sh_bc"] #[pbAttrInt "start" 0, pbAttrInt "end" 2],
    pbNode "Shape" "p_sh_hw" #["p4d"] #["sh_hw"] #[pbAttrInt "start" 2, pbAttrInt "end" 4],
    pbNode "Gather" "p_h" #["sh_hw", "i0"] #["dim_ph"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "p_w" #["sh_hw", "i1"] #["dim_pw"] #[pbAttrInt "axis" 0],
    pbNode "Mul" "p_hw" #["dim_ph", "dim_pw"] #["dim_s"],
    pbNode "Unsqueeze" "p_s1d" #["dim_s", "ax0"] #["s_1d"],
    pbNode "Concat" "p_flat_sh" #["sh_bc", "s_1d"] #["flat_sh"] #[pbAttrInt "axis" 0],
    -- 3. Non-32-aligned W flatten [1, 64, 9, 9] -> [1, 64, 81] + Transpose -> [1, 81, 64]
    pbNode "Reshape" "patch_flat" #["p4d", "flat_sh"] #["p_flat"],
    pbNode "Transpose" "patch_tr" #["p_flat"] #["tokens"] #[pbAttrInts "perm" #[0, 2, 1]],
    -- 4. CLS token Constant + Expand + Concat -> [1, 82, 64], plus F32->FP16 pos_embed Add
    pbConstTensorNode "c_cls" "cls_tok" (pbTensorFp16Raw "" (toIntDims [1, 1, cDim]) (mkDetFp16Words cDim 59 smallFp16Vals)),
    pbNode "Expand" "exp_cls" #["cls_tok", "cls_exp_sh"] #["cls_exp"],
    pbNode "Concat" "cat_cls" #["cls_exp", "tokens"] #["tok_cls"] #[pbAttrInt "axis" 1],
    pbCastNode "cast_pos" "pos_f32" "pos_f16" onnxFloat16,
    pbNode "Add" "add_pos" #["tok_cls", "pos_f16"] #["x0"],
    -- 5. Attention sub-block
    pbNode "LayerNormalization" "ln1" #["x0", "ln1_g", "ln1_b"] #["n1"] #[pbAttrInt "axis" (-1)],
    pbNode "Transpose" "tr_wqkv" #["w_qkv_raw"] #["w_qkv"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "MatMul" "mm_qkv" #["n1", "w_qkv"] #["qkv_mm"],
    pbNode "Add" "add_qkv" #["qkv_mm", "b_qkv"] #["qkv"],
    -- 5D QKV unpack: [1, 82, 192] -> [1, 82, 3, 2, 32] -> [3, 1, 2, 82, 32] -> 3x [1, 2, 82, 32]
    pbNode "Reshape" "qkv_r5" #["qkv", "sh_qkv5"] #["qkv5"],
    pbNode "Transpose" "qkv_t5" #["qkv5"] #["qkv5p"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
    pbNode "Gather" "qkv_q" #["qkv5p", "i0"] #["q"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "qkv_k" #["qkv5p", "i1"] #["k"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "qkv_v" #["qkv5p", "i2"] #["v"] #[pbAttrInt "axis" 0],
    -- Compile-time folded attention scale: 1 / sqrt(32)
    pbConstTensorNode "c_dh" "f16_dh" (pbTensorFp16Raw "" #[1, 1] #[0x5000]), -- 32.0
    pbConstTensorNode "c_one" "f16_one" (pbTensorFp16Raw "" #[1, 1] #[0x3c00]), -- 1.0
    pbNode "Sqrt" "sqrt_dh" #["f16_dh"] #["s_dh"],
    pbNode "Div" "inv_sdh" #["f16_one", "s_dh"] #["attn_scale"],
    pbNode "Transpose" "k_t" #["k"] #["kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "MatMul" "qk" #["q", "kt"] #["scores_raw"],
    pbNode "Mul" "qk_sc" #["scores_raw", "attn_scale"] #["scores"],
    pbNode "Softmax" "sm" #["scores"] #["probs"] #[pbAttrInt "axis" (-1)],
    pbNode "MatMul" "pv" #["probs", "v"] #["ctx4d"],
    pbNode "Transpose" "ctx_tr" #["ctx4d"] #["ctx_t"] #[pbAttrInts "perm" #[0, 2, 1, 3]],
    pbNode "Reshape" "ctx_m" #["ctx_t", "sh_merge"] #["ctx"],
    pbNode "Transpose" "tr_wproj" #["w_proj_raw"] #["w_proj"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "MatMul" "mm_proj" #["ctx", "w_proj"] #["proj_mm"],
    pbNode "Add" "add_proj" #["proj_mm", "b_proj"] #["proj"],
    pbNode "Add" "res1" #["x0", "proj"] #["x1"],
    -- 6. MLP sub-block with Erf-based GELU (0.5 * h * (1 + Erf(h / Sqrt(2))))
    pbNode "LayerNormalization" "ln2" #["x1", "ln2_g", "ln2_b"] #["n2"] #[pbAttrInt "axis" (-1)],
    pbNode "Transpose" "tr_wfc1" #["w_fc1_raw"] #["w_fc1"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "MatMul" "mm_fc1" #["n2", "w_fc1"] #["fc1_mm"],
    pbNode "Add" "add_fc1" #["fc1_mm", "b_fc1"] #["fc1"],
    pbConstTensorNode "c_two" "f16_two" (pbTensorFp16Raw "" #[1, 1] #[0x4000]), -- 2.0
    pbConstTensorNode "c_half" "f16_half" (pbTensorFp16Raw "" #[1, 1] #[0x3800]), -- 0.5
    pbNode "Sqrt" "sqrt_two" #["f16_two"] #["s_two"],
    pbNode "Div" "gelu_div" #["fc1", "s_two"] #["g_in"],
    pbNode "Erf" "gelu_erf" #["g_in"] #["g_erf"],
    pbNode "Add" "gelu_add1" #["g_erf", "f16_one"] #["g_p1"],
    pbNode "Mul" "gelu_m1" #["fc1", "g_p1"] #["g_xp1"],
    pbNode "Mul" "gelu_m2" #["g_xp1", "f16_half"] #["mlp_act"],
    pbNode "Transpose" "tr_wfc2" #["w_fc2_raw"] #["w_fc2"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "MatMul" "mm_fc2" #["mlp_act", "w_fc2"] #["fc2_mm"],
    pbNode "Add" "add_fc2" #["fc2_mm", "b_fc2"] #["fc2"],
    pbNode "Add" "res2" #["x1", "fc2"] #["x2"],
    -- 7. Final LN + CLS Gather(axis=1, idx=0) -> [1, 64] + Head MatMul -> [1, 8]
    pbNode "LayerNormalization" "lnf" #["x2", "lnf_g", "lnf_b"] #["nf"] #[pbAttrInt "axis" (-1)],
    pbNode "Gather" "cls_out" #["nf", "i0"] #["cls_vec"] #[pbAttrInt "axis" 1],
    pbNode "Transpose" "tr_whead" #["w_head_raw"] #["w_head"] #[pbAttrInts "perm" #[1, 0]],
    pbNode "MatMul" "mm_head" #["cls_vec", "w_head"] #["logits_mm"],
    pbNode "Add" "add_head" #["logits_mm", "b_head"] #["logits"]
  ]
  let g := pbGraph "raw_tokens_first_vit_1block"
    #[pbVITyped "x" #[1, 3, 36, 36]] #[pbVITyped "logits" (toIntDims [1, nCls])] inits nodes
  let raw := pbWrapModel 17 g
  -- Verify 0 ULP across h16 and h17 via strict verified concurrent machine execution,
  -- and assert all 5 static linear projections (qkv, proj, fc1, fc2, head) lifted to 1x1 Conv
  -- while only dynamic attention MatMuls (qk, pv) remain neMatmul and ZERO intermediate transposes
  -- appear between fc1 and fc2!
  checkOnnxExtendedMemoized0Ulp "raw_tokens_first_vit_1block" raw #[[1, 3, 36, 36]] #[xImg] #[[1, nCls]]
    (checkChain := fun tgt chain summary => do
      let prog := unifiedChainProg chain
      let mut aneMatmulNames : Array String := #[]
      let mut aneConvNames : Array String := #[]
      let mut inMlp := false
      let mut midViews : Nat := 0
      for nd in prog.graph.nodes do
        match nd.op with
        | .neMatmul .. => aneMatmulNames := aneMatmulNames.push nd.name
        | .neConv .. => aneConvNames := aneConvNames.push nd.name
        | _ => pure ()
        if nd.name == "mm_fc2_conv" then
          inMlp := false
        else if inMlp then
          match nd.op with
          | .dmaView .. => midViews := midViews + 1
          | _ => pure ()
        if nd.name == "mm_fc1_conv" then
          inMlp := true
      if aneMatmulNames.isEmpty || !aneMatmulNames.all (fun nm => nm.startsWith "qk" || nm.startsWith "pv") then
        throw s!"raw_tokens_first_vit_1block/{tgt.name}: expected only dynamic attention neMatmul AneOp nodes (qk*, pv*), got {aneMatmulNames} (summary={repr summary})"
      for expectedConv in #["mm_qkv_conv", "mm_proj_conv", "mm_fc1_conv", "mm_fc2_conv", "mm_head_mm_conv"] do
        if !aneConvNames.contains expectedConv then
          throw s!"raw_tokens_first_vit_1block/{tgt.name}: expected lifted 1x1 Conv '{expectedConv}' in AneProgram, got {aneConvNames}"
      if summary.neConv < 6 then
        throw s!"raw_tokens_first_vit_1block/{tgt.name}: expected >= 6 HWX neConv tasks (patch_conv + 5 lifted linear projections), got {repr summary}"
      if midViews != 0 then
        throw s!"raw_tokens_first_vit_1block/{tgt.name}: expected 0 intermediate dmaView transposes between mm_fc1_conv and mm_fc2_conv, got {midViews}")

-- ============================================================================
-- 7. Selective Channels-First Lifting Pass (`layoutLiftCore`) E2E 0-ULP Tests
-- ============================================================================

private def testLayoutLiftMatmulLarge (_ : Unit) : Except String Unit := do
  -- Standalone MatMul([1, 140, 64], const [64, 160]) -> [1, 140, 160]:
  -- Both S = 140 > 128 and F = 160 > 128 exercise chunked <=128 T-mode transposes on input & output!
  let sDim : Nat := 140
  let dDim : Nat := 64
  let fDim : Nat := 160
  let dX ← dimsOfShape! "lift_mm_large" [1, sDim, dDim]
  let xSurf := mkSurfacePattern dX 61 smallFp16Vals
  let wInit := pbTensorFp16Raw "w" (toIntDims [dDim, fDim]) (mkDetFp16Words (dDim * fDim) 62 smallFp16Vals)
  let nMm := pbNode "MatMul" "mm_large" #["x", "w"] #["y"] #[]
  let g := pbGraph "lift_mm_large"
    #[pbVITyped "x" (toIntDims [1, sDim, dDim])] #[pbVITyped "y" (toIntDims [1, sDim, fDim])]
    #[wInit] #[nMm]
  let raw := pbWrapModel 17 g
  checkOnnxExtendedMemoized0Ulp "lift_mm_large" raw #[[1, sDim, dDim]] #[xSurf] #[[1, sDim, fDim]]
    (checkChain := fun tgt _chain summary => do
      if summary.neMatmul != 0 || summary.neConv < 1 then
        throw s!"lift_mm_large/{tgt.name}: expected neMatmul=0 and neConv>=1, got {repr summary}")

private def testLayoutLiftMlpZeroMidTranspose (_ : Unit) : Except String Unit := do
  -- Subtest A: Tokens-first MLP [1, 32, 64] -> fc1 [1, 32, 96] + b1 -> Relu -> fc2 [1, 32, 64] + b2
  -- Verifies neMatmul == 0, neConv == 2, and neView == 2 (only 1 input transpose + 1 output transpose,
  -- ZERO intermediate transposes between fc1 and fc2).
  let sA : Nat := 32; let dA : Nat := 64; let fA : Nat := 96
  let dXA ← dimsOfShape! "lift_mlp_relu" [1, sA, dA]
  let xA := mkSurfacePattern dXA 70 smallFp16Vals
  let w1A := pbTensorFp16Raw "w1" (toIntDims [dA, fA]) (mkDetFp16Words (dA * fA) 71 smallFp16Vals)
  let b1A := pbTensorFp16Raw "b1" (toIntDims [fA]) (mkDetFp16Words fA 72 smallFp16Vals)
  let w2A := pbTensorFp16Raw "w2" (toIntDims [fA, dA]) (mkDetFp16Words (fA * dA) 73 smallFp16Vals)
  let b2A := pbTensorFp16Raw "b2" (toIntDims [dA]) (mkDetFp16Words dA 74 smallFp16Vals)
  let nodesA : Array ProtoBuilder := #[
    pbNode "MatMul" "mm_fc1" #["x", "w1"] #["h1_mm"] #[],
    pbNode "Add" "add_b1" #["h1_mm", "b1"] #["h1"] #[],
    pbNode "Relu" "act_relu" #["h1"] #["h1_act"] #[],
    pbNode "MatMul" "mm_fc2" #["h1_act", "w2"] #["h2_mm"] #[],
    pbNode "Add" "add_b2" #["h2_mm", "b2"] #["y"] #[]
  ]
  let rawA := pbWrapModel 17 (pbGraph "lift_mlp_relu"
    #[pbVITyped "x" (toIntDims [1, sA, dA])] #[pbVITyped "y" (toIntDims [1, sA, dA])]
    #[w1A, b1A, w2A, b2A] nodesA)
  checkOnnxExtendedMemoized0Ulp "lift_mlp_relu" rawA #[[1, sA, dA]] #[xA] #[[1, sA, dA]]
    (checkChain := fun tgt _chain summary => do
      if summary.neMatmul != 0 || summary.neConv != 2 || summary.neView != 2 then
        throw s!"lift_mlp_relu/{tgt.name}: expected neMatmul=0, neConv=2, neView=2 (0 intermediate transposes), got {repr summary}")

  -- Subtest B: Large S=140 > 128, F=160 > 128 MLP with Erf-based GELU
  -- (MatMul(fc1) -> Add(b1) -> Div(sqrt(2)) -> Erf -> Add(1) -> Mul(fc1) -> Mul(0.5) -> MatMul(fc2) -> Add(b2))
  -- Verifies neMatmul == 0, neConv >= 2, and ZERO intermediate dmaView transposes between fc1 and fc2!
  let sB : Nat := 140; let dB : Nat := 64; let fB : Nat := 160
  let dXB ← dimsOfShape! "lift_mlp_erf_large" [1, sB, dB]
  let xB := mkSurfacePattern dXB 80 smallFp16Vals
  let w1B := pbTensorFp16Raw "w1" (toIntDims [dB, fB]) (mkDetFp16Words (dB * fB) 81 smallFp16Vals)
  let b1B := pbTensorFp16Raw "b1" (toIntDims [fB]) (mkDetFp16Words fB 82 smallFp16Vals)
  let w2B := pbTensorFp16Raw "w2" (toIntDims [fB, dB]) (mkDetFp16Words (fB * dB) 83 smallFp16Vals)
  let b2B := pbTensorFp16Raw "b2" (toIntDims [dB]) (mkDetFp16Words dB 84 smallFp16Vals)
  let nodesB : Array ProtoBuilder := #[
    pbNode "MatMul" "mm_fc1" #["x", "w1"] #["fc1_mm"] #[],
    pbNode "Add" "add_b1" #["fc1_mm", "b1"] #["fc1"] #[],
    pbConstTensorNode "c_two" "f16_two" (pbTensorFp16Raw "" #[1, 1] #[0x4000]),
    pbConstTensorNode "c_one" "f16_one" (pbTensorFp16Raw "" #[1, 1] #[0x3c00]),
    pbConstTensorNode "c_half" "f16_half" (pbTensorFp16Raw "" #[1, 1] #[0x3800]),
    pbNode "Sqrt" "sqrt_two" #["f16_two"] #["s_two"] #[],
    pbNode "Div" "gelu_div" #["fc1", "s_two"] #["g_in"] #[],
    pbNode "Erf" "gelu_erf" #["g_in"] #["g_erf"] #[],
    pbNode "Add" "gelu_add1" #["g_erf", "f16_one"] #["g_p1"] #[],
    pbNode "Mul" "gelu_m1" #["fc1", "g_p1"] #["g_xp1"] #[],
    pbNode "Mul" "gelu_m2" #["g_xp1", "f16_half"] #["mlp_act"] #[],
    pbNode "MatMul" "mm_fc2" #["mlp_act", "w2"] #["fc2_mm"] #[],
    pbNode "Add" "add_b2" #["fc2_mm", "b2"] #["y"] #[]
  ]
  let rawB := pbWrapModel 17 (pbGraph "lift_mlp_erf_large"
    #[pbVITyped "x" (toIntDims [1, sB, dB])] #[pbVITyped "y" (toIntDims [1, sB, dB])]
    #[w1B, b1B, w2B, b2B] nodesB)
  checkOnnxExtendedMemoized0Ulp "lift_mlp_erf_large" rawB #[[1, sB, dB]] #[xB] #[[1, sB, dB]]
    (checkChain := fun tgt chain summary => do
      if summary.neMatmul != 0 || summary.neConv < 2 then
        throw s!"lift_mlp_erf_large/{tgt.name}: expected neMatmul=0, neConv>=2, got {repr summary}"
      let prog := unifiedChainProg chain
      let mut seenFc1 := false
      let mut inMlp := false
      let mut seenFc2 := false
      let mut midViews : Nat := 0
      for nd in prog.graph.nodes do
        if nd.name == "mm_fc2_conv" then
          inMlp := false; seenFc2 := true
        else if inMlp then
          match nd.op with
          | .dmaView .. => midViews := midViews + 1
          | _ => pure ()
        if nd.name == "mm_fc1_conv" then
          inMlp := true; seenFc1 := true
      if !seenFc1 || !seenFc2 || midViews != 0 then
        throw s!"lift_mlp_erf_large/{tgt.name}: expected mm_fc1_conv..mm_fc2_conv with 0 mid dmaView tasks, got seenFc1={seenFc1} seenFc2={seenFc2} midViews={midViews}")

private def testLayoutLiftQkv5dAndViewCancel (_ : Unit) : Except String Unit := do
  -- Subtest A: Large-S Raw-TF 5D QKV unpack (S=140 > 128, D=96, H=3, d_h=32, 3*D=288 > 128):
  -- Verifies QKV Add(bias) lifts to CF (`add_qkv_cf`), `mm_qkv_outtr*` disappears completely,
  -- `k_t` double-transpose cancels to 0 transposes, and full attention matches 0 ULP on h16 & h17!
  let sA : Nat := 140; let dA : Nat := 96; let hA : Nat := 3; let dhA : Nat := 32
  let dXA ← dimsOfShape! "lift_qkv5d_large" [1, sA, dA]
  let xA := mkSurfacePattern dXA 85 smallFp16Vals
  let initsA : Array ProtoBuilder := #[
    pbTensorFp16Raw "w_qkv" (toIntDims [dA, 3 * dA]) (mkDetFp16Words (dA * 3 * dA) 86 smallFp16Vals),
    pbTensorFp16Raw "b_qkv" (toIntDims [3 * dA]) (mkDetFp16Words (3 * dA) 87 smallFp16Vals),
    pbTensorFp16Raw "w_proj" (toIntDims [dA, dA]) (mkDetFp16Words (dA * dA) 88 smallFp16Vals),
    pbTensorFp16Raw "b_proj" (toIntDims [dA]) (mkDetFp16Words dA 89 smallFp16Vals),
    pbI64RawTensor "sh_qkv5" #[5] #[1, Int.ofNat sA, 3, Int.ofNat hA, Int.ofNat dhA],
    pbI64RawTensor "sh_merge" #[3] #[1, Int.ofNat sA, Int.ofNat dA],
    pbI64RawTensor "i0" #[] #[0],
    pbI64RawTensor "i1" #[] #[1],
    pbI64RawTensor "i2" #[] #[2]
  ]
  let nodesA : Array ProtoBuilder := #[
    pbNode "MatMul" "mm_qkv" #["x", "w_qkv"] #["qkv_mm"] #[],
    pbNode "Add" "add_qkv" #["qkv_mm", "b_qkv"] #["qkv"] #[],
    pbNode "Reshape" "qkv_r5" #["qkv", "sh_qkv5"] #["qkv5"] #[],
    pbNode "Transpose" "qkv_t5" #["qkv5"] #["qkv5p"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
    pbNode "Gather" "qkv_q" #["qkv5p", "i0"] #["q"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "qkv_k" #["qkv5p", "i1"] #["k"] #[pbAttrInt "axis" 0],
    pbNode "Gather" "qkv_v" #["qkv5p", "i2"] #["v"] #[pbAttrInt "axis" 0],
    pbNode "Transpose" "k_t" #["k"] #["kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "MatMul" "qk" #["q", "kt"] #["scores"] #[],
    pbNode "Softmax" "sm" #["scores"] #["probs"] #[pbAttrInt "axis" (-1)],
    pbNode "MatMul" "pv" #["probs", "v"] #["ctx4d"] #[],
    pbNode "Transpose" "ctx_tr" #["ctx4d"] #["ctx_t"] #[pbAttrInts "perm" #[0, 2, 1, 3]],
    pbNode "Reshape" "ctx_m" #["ctx_t", "sh_merge"] #["ctx"] #[],
    pbNode "MatMul" "mm_proj" #["ctx", "w_proj"] #["proj_mm"] #[],
    pbNode "Add" "add_proj" #["proj_mm", "b_proj"] #["y"] #[]
  ]
  let rawA := pbWrapModel 17 (pbGraph "lift_qkv5d_large"
    #[pbVITyped "x" (toIntDims [1, sA, dA])] #[pbVITyped "y" (toIntDims [1, sA, dA])]
    initsA nodesA)
  checkOnnxExtendedMemoized0Ulp "lift_qkv5d_large" rawA #[[1, sA, dA]] #[xA] #[[1, sA, dA]]
    (checkChain := fun tgt chain summary => do
      let prog := unifiedChainProg chain
      let mut hasQkvConv := false
      let mut hasAddQkvCf := false
      let mut aneMatmulNames : Array String := #[]
      for nd in prog.graph.nodes do
        match nd.op with
        | .neMatmul .. => aneMatmulNames := aneMatmulNames.push nd.name
        | _ => pure ()
        if nd.name == "mm_qkv_conv" then hasQkvConv := true
        if nd.name == "add_qkv_cf" then hasAddQkvCf := true
        if nd.name.startsWith "mm_qkv_outtr" then
          throw s!"lift_qkv5d_large/{tgt.name}: unexpected chunked mm_qkv_outtr node '{nd.name}' (QKV unpack must stay in CF)"
        if nd.name.startsWith "k_t" then
          throw s!"lift_qkv5d_large/{tgt.name}: unexpected k_t transpose node '{nd.name}' (must cancel with CF K transpose)"
        if nd.name.startsWith "qkv_k_tr_cf_tr" then
          throw s!"lift_qkv5d_large/{tgt.name}: unexpected K CF transpose '{nd.name}' (must cancel with k_t)"
      if !hasQkvConv || !hasAddQkvCf then
        throw s!"lift_qkv5d_large/{tgt.name}: expected mm_qkv_conv & add_qkv_cf, got hasQkvConv={hasQkvConv} hasAddQkvCf={hasAddQkvCf}"
      if aneMatmulNames.isEmpty || !aneMatmulNames.all (fun nm => nm.startsWith "qk" || nm.startsWith "pv") then
        throw s!"lift_qkv5d_large/{tgt.name}: expected only dynamic attention neMatmul nodes (qk*, pv*), got {aneMatmulNames} (summary={repr summary})")

  -- Subtest B: 3-block compact Raw-TF attention chain (S=16, D=64, H=2, d_h=32) exercising
  -- `compileOnnxViewFuelFor` beyond the old fixed fuel=4 so EVERY block cancels `k_t` and
  -- eliminates `mm_qkv_outtr` at literal 0 ULP on both h16 & h17!
  let sB : Nat := 16; let dB : Nat := 64; let hB : Nat := 2; let dhB : Nat := 32
  let dXB ← dimsOfShape! "lift_qkv5d_3blk" [1, sB, dB]
  let xB := mkSurfacePattern dXB 90 smallFp16Vals
  let mut initsB : Array ProtoBuilder := #[
    pbI64RawTensor "sh_qkv5" #[5] #[1, Int.ofNat sB, 3, Int.ofNat hB, Int.ofNat dhB],
    pbI64RawTensor "sh_merge" #[3] #[1, Int.ofNat sB, Int.ofNat dB],
    pbI64RawTensor "i0" #[] #[0],
    pbI64RawTensor "i1" #[] #[1],
    pbI64RawTensor "i2" #[] #[2]
  ]
  let mut nodesB : Array ProtoBuilder := #[]
  let mut cur := "x"
  for bi in [:3] do
    let p := s!"b{bi}_"
    initsB := initsB ++ #[
      pbTensorFp16Raw s!"{p}w_qkv" (toIntDims [dB, 3 * dB]) (mkDetFp16Words (dB * 3 * dB) (91 + 4 * bi) smallFp16Vals),
      pbTensorFp16Raw s!"{p}b_qkv" (toIntDims [3 * dB]) (mkDetFp16Words (3 * dB) (92 + 4 * bi) smallFp16Vals),
      pbTensorFp16Raw s!"{p}w_proj" (toIntDims [dB, dB]) (mkDetFp16Words (dB * dB) (93 + 4 * bi) smallFp16Vals),
      pbTensorFp16Raw s!"{p}b_proj" (toIntDims [dB]) (mkDetFp16Words dB (94 + 4 * bi) smallFp16Vals)
    ]
    nodesB := nodesB ++ #[
      pbNode "MatMul" s!"{p}mm_qkv" #[cur, s!"{p}w_qkv"] #[s!"{p}qkv_mm"] #[],
      pbNode "Add" s!"{p}add_qkv" #[s!"{p}qkv_mm", s!"{p}b_qkv"] #[s!"{p}qkv"] #[],
      pbNode "Reshape" s!"{p}qkv_r5" #[s!"{p}qkv", "sh_qkv5"] #[s!"{p}qkv5"] #[],
      pbNode "Transpose" s!"{p}qkv_t5" #[s!"{p}qkv5"] #[s!"{p}qkv5p"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
      pbNode "Gather" s!"{p}qkv_q" #[s!"{p}qkv5p", "i0"] #[s!"{p}q"] #[pbAttrInt "axis" 0],
      pbNode "Gather" s!"{p}qkv_k" #[s!"{p}qkv5p", "i1"] #[s!"{p}k"] #[pbAttrInt "axis" 0],
      pbNode "Gather" s!"{p}qkv_v" #[s!"{p}qkv5p", "i2"] #[s!"{p}v"] #[pbAttrInt "axis" 0],
      pbNode "Transpose" s!"{p}k_t" #[s!"{p}k"] #[s!"{p}kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
      pbNode "MatMul" s!"{p}qk" #[s!"{p}q", s!"{p}kt"] #[s!"{p}scores"] #[],
      pbNode "Softmax" s!"{p}sm" #[s!"{p}scores"] #[s!"{p}probs"] #[pbAttrInt "axis" (-1)],
      pbNode "MatMul" s!"{p}pv" #[s!"{p}probs", s!"{p}v"] #[s!"{p}ctx4d"] #[],
      pbNode "Transpose" s!"{p}ctx_tr" #[s!"{p}ctx4d"] #[s!"{p}ctx_t"] #[pbAttrInts "perm" #[0, 2, 1, 3]],
      pbNode "Reshape" s!"{p}ctx_m" #[s!"{p}ctx_t", "sh_merge"] #[s!"{p}ctx"] #[],
      pbNode "MatMul" s!"{p}mm_proj" #[s!"{p}ctx", s!"{p}w_proj"] #[s!"{p}proj_mm"] #[],
      pbNode "Add" s!"{p}add_proj" #[s!"{p}proj_mm", s!"{p}b_proj"] #[s!"{p}proj"] #[],
      pbNode "Add" s!"{p}res" #[cur, s!"{p}proj"] #[s!"{p}out"] #[]
    ]
    cur := s!"{p}out"
  let rawB := pbWrapModel 17 (pbGraph "lift_qkv5d_3blk"
    #[pbVITyped "x" (toIntDims [1, sB, dB])] #[pbVITyped cur (toIntDims [1, sB, dB])]
    initsB nodesB)
  checkOnnxExtendedMemoized0Ulp "lift_qkv5d_3blk" rawB #[[1, sB, dB]] #[xB] #[[1, sB, dB]]
    (checkChain := fun tgt chain _summary => do
      let prog := unifiedChainProg chain
      for nd in prog.graph.nodes do
        for bi in [:3] do
          if nd.name.startsWith s!"b{bi}_mm_qkv_outtr" then
            throw s!"lift_qkv5d_3blk/{tgt.name}: unexpected {nd.name}"
          if nd.name.startsWith s!"b{bi}_k_t" || nd.name.startsWith s!"b{bi}_qkv_k_tr_cf_tr" then
            throw s!"lift_qkv5d_3blk/{tgt.name}: uncancelled K transpose {nd.name} (viewSimplify fuel too low)")

-- ============================================================================
-- 8. Rank-5 Slice+Reshape Collapse & Negative Fail-Closed Rejection Tests
-- ============================================================================

private def expectCompileReject (label : String) (rawOnnx : ByteArray) : Except String Unit := do
  for tgt in #[Target.h16, Target.h17] do
    match compileOnnxBytes rawOnnx { target := tgt } with
    | .ok _ =>
      throw s!"{label}/{tgt.name}: expected compileOnnxBytes to reject, but succeeded"
    | .error _ => pure ()

private def testRank5QkvSliceReshape (_ : Unit) : Except String Unit := do
  -- 5c. 5D QKV unpack via 3x Slice(axis=0) + 3x Reshape([1, 3, 16, 64]):
  -- [1, 16, 576] -> Reshape([1, 16, 3, 3, 64]) -> Transpose([2, 0, 3, 1, 4]) ->
  -- 3x Slice(axis=0, [i..i+1]) -> 3x Reshape([1, 3, 16, 64]), 0 ULP on h16 & h17.
  let dIn ← dimsOfShape! "qkv5d_sl_rsh" [1, 16, 576]
  let xIn := mkSurfacePattern dIn 89 neNormFp16Vals
  let sh5 := pbI64RawTensor "sh5" #[5] #[1, 16, 3, 3, 64]
  let sh4 := pbI64RawTensor "sh4" #[4] #[1, 3, 16, 64]
  let st0 := pbI64RawTensor "st0" #[1] #[0]
  let st1 := pbI64RawTensor "st1" #[1] #[1]
  let st2 := pbI64RawTensor "st2" #[1] #[2]
  let st3 := pbI64RawTensor "st3" #[1] #[3]
  let ax0 := pbI64RawTensor "ax0" #[1] #[0]
  let nodes : Array ProtoBuilder := #[
    pbNode "Reshape" "r5" #["x", "sh5"] #["h5"],
    pbNode "Transpose" "t5" #["h5"] #["p5"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
    pbNode "Slice" "sl_q" #["p5", "st0", "st1", "ax0"] #["q5"],
    pbNode "Slice" "sl_k" #["p5", "st1", "st2", "ax0"] #["k5"],
    pbNode "Slice" "sl_v" #["p5", "st2", "st3", "ax0"] #["v5"],
    pbNode "Reshape" "r4_q" #["q5", "sh4"] #["q"],
    pbNode "Reshape" "r4_k" #["k5", "sh4"] #["k"],
    pbNode "Reshape" "r4_v" #["v5", "sh4"] #["v"]
  ]
  let g := pbGraph "qkv5d_slice_reshape"
    #[pbVITyped "x" #[1, 16, 576]]
    #[pbVITyped "q" #[1, 3, 16, 64], pbVITyped "k" #[1, 3, 16, 64], pbVITyped "v" #[1, 3, 16, 64]]
    #[sh5, sh4, st0, st1, st2, st3, ax0] nodes
  checkOnnxExtendedMemoized0Ulp "qkv5d_slice_reshape" (pbWrapModel 17 g)
    #[[1, 16, 576]] #[xIn] #[[1, 3, 16, 64], [1, 3, 16, 64], [1, 3, 16, 64]]

private def testNegativeFailClosed (_ : Unit) : Except String Unit := do
  -- 1a. Escaping 5D view directly as graph output must fail closed.
  let sh5 := pbI64RawTensor "sh5" #[5] #[1, 16, 3, 3, 64]
  let gEscOut := pbGraph "neg_5d_escape_output"
    #[pbVITyped "x" #[1, 16, 576]] #[pbVITyped "h5" #[1, 16, 3, 3, 64]]
    #[sh5] #[pbNode "Reshape" "r5" #["x", "sh5"] #["h5"]]
  expectCompileReject "neg_5d_escape_output" (pbWrapModel 17 gEscOut)

  -- 1b. Escaping 5D view consumed by an unsupported op (Relu) must fail closed.
  let gEscOp := pbGraph "neg_5d_escape_relu"
    #[pbVITyped "x" #[1, 16, 576]] #[pbVITyped "y" #[1, 16, 3, 3, 64]]
    #[sh5] #[
      pbNode "Reshape" "r5" #["x", "sh5"] #["h5"],
      pbNode "Relu" "bad_relu" #["h5"] #["y"]
    ]
  expectCompileReject "neg_5d_escape_relu" (pbWrapModel 17 gEscOp)

  -- 2. Unaligned d_h % 32 != 0 in 5D QKV unpack (H=2, d_h=48 => H*d_h=96 % 32 == 0, d_h % 32 == 16 != 0).
  let sh5BadDh := pbI64RawTensor "sh5_bad" #[5] #[1, 16, 3, 2, 48]
  let i0 := pbI64RawTensor "i0" #[] #[0]
  let i1 := pbI64RawTensor "i1" #[] #[1]
  let i2 := pbI64RawTensor "i2" #[] #[2]
  let gBadDh := pbGraph "neg_5d_unaligned_dh"
    #[pbVITyped "x" #[1, 16, 288]]
    #[pbVITyped "q" #[1, 2, 16, 48], pbVITyped "k" #[1, 2, 16, 48], pbVITyped "v" #[1, 2, 16, 48]]
    #[sh5BadDh, i0, i1, i2] #[
      pbNode "Reshape" "r5" #["x", "sh5_bad"] #["h5"],
      pbNode "Transpose" "t5" #["h5"] #["p5"] #[pbAttrInts "perm" #[2, 0, 3, 1, 4]],
      pbNode "Gather" "gq" #["p5", "i0"] #["q"] #[pbAttrInt "axis" 0],
      pbNode "Gather" "gk" #["p5", "i1"] #["k"] #[pbAttrInt "axis" 0],
      pbNode "Gather" "gv" #["p5", "i2"] #["v"] #[pbAttrInt "axis" 0]
    ]
  expectCompileReject "neg_5d_unaligned_dh" (pbWrapModel 17 gBadDh)

  -- 3. Unsupported Pow exponent (exponent = 4.0 = FP16 0x4400) must fail closed.
  let exp4 := pbTensorFp16Raw "exp4" #[1] #[0x4400]
  let gBadPow := pbGraph "neg_pow_exp4"
    #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[exp4] #[pbNode "Pow" "pow4" #["x", "exp4"] #["y"]]
  expectCompileReject "neg_pow_exp4" (pbWrapModel 17 gBadPow)

-- ============================================================================
-- 9. Static INT64 Signed 64-Bit Overflow Fail-Closed & In-Range Control Tests
-- ============================================================================

private def fp16ZeroToSeven : Array UInt16 := #[
  0x0000, 0x3c00, 0x4000, 0x4200, 0x4400, 0x4500, 0x4600, 0x4700
]

private def mkInt64GatherGraph (name : String) (inits : Array ProtoBuilder)
    (nodes : Array ProtoBuilder) : ByteArray :=
  pbWrapModel 20 (pbGraph name
    #[pbVITyped "X" #[1, 8, 1, 1]]
    #[pbVITyped "Y" #[1, 1, 1, 1]]
    inits nodes)

private def expectInt64OverflowReject (label : String) (rawOnnx : ByteArray)
    (xSurf : Machine.Surface UInt16) : Except String Unit := do
  expectCompileReject label rawOnnx
  match evalOnnxBytesExtendedMemoized rawOnnx #[xSurf] with
  | .ok _ => throw s!"{label}: expected evalOnnxBytes to reject INT64 overflow, but succeeded"
  | .error _ => pure ()

private def testInt64OverflowFailClosed (_ : Unit) : Except String Unit := do
  let dX ← dimsOfShape! "i64_ovf" [1, 8, 1, 1]
  let xSurf := surfaceOf dX fun ch _ _ => fp16ZeroToSeven.getD ch.val 0x0000
  let i64Min : Int := -9223372036854775808
  let i64Max : Int := 9223372036854775807
  let pow2_62 : Int := 4611686018427387904

  -- 1. Exact review reproducer: Mul(2^62, 4) -> Div(P, 2^62) -> Gather(X, I, axis=1)
  let rawRepro := mkInt64GatherGraph "neg_i64_mul_div_repro"
    #[pbI64RawTensor "A" #[1] #[pow2_62], pbI64RawTensor "B" #[1] #[4]]
    #[
      pbNode "Mul" "m1" #["A", "B"] #["P"],
      pbNode "Div" "d1" #["P", "A"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_mul_div_repro" rawRepro xSurf

  -- 2a. Add positive overflow: INT64_MAX + 1
  let rawAddPos := mkInt64GatherGraph "neg_i64_add_max_p1"
    #[pbI64RawTensor "A" #[1] #[i64Max], pbI64RawTensor "B" #[1] #[1]]
    #[
      pbNode "Add" "a1" #["A", "B"] #["S"],
      pbNode "Sub" "s1" #["S", "A"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_add_max_p1" rawAddPos xSurf

  -- 2b. Add negative overflow: INT64_MIN + (-1)
  let rawAddNeg := mkInt64GatherGraph "neg_i64_add_min_m1"
    #[pbI64RawTensor "A" #[1] #[i64Min], pbI64RawTensor "B" #[1] #[-1], pbI64RawTensor "C" #[1] #[i64Max]]
    #[
      pbNode "Add" "a1" #["A", "B"] #["S"],
      pbNode "Add" "a2" #["S", "C"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_add_min_m1" rawAddNeg xSurf

  -- 3a. Sub negative overflow: INT64_MIN - 1
  let rawSubNeg := mkInt64GatherGraph "neg_i64_sub_min_m1"
    #[pbI64RawTensor "A" #[1] #[i64Min], pbI64RawTensor "B" #[1] #[1], pbI64RawTensor "C" #[1] #[i64Max]]
    #[
      pbNode "Sub" "s1" #["A", "B"] #["S"],
      pbNode "Add" "a2" #["S", "C"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_sub_min_m1" rawSubNeg xSurf

  -- 3b. Sub positive overflow: INT64_MAX - (-1)
  let rawSubPos := mkInt64GatherGraph "neg_i64_sub_max_m_neg1"
    #[pbI64RawTensor "A" #[1] #[i64Max], pbI64RawTensor "B" #[1] #[-1]]
    #[
      pbNode "Sub" "s1" #["A", "B"] #["S"],
      pbNode "Sub" "s2" #["S", "A"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_sub_max_m_neg1" rawSubPos xSurf

  -- 4. Mul overflow: INT64_MIN * (-1)
  let rawMulMin := mkInt64GatherGraph "neg_i64_mul_min_neg1"
    #[pbI64RawTensor "A" #[1] #[i64Min], pbI64RawTensor "B" #[1] #[-1], pbI64RawTensor "D" #[1] #[pow2_62]]
    #[
      pbNode "Mul" "m1" #["A", "B"] #["P"],
      pbNode "Div" "d1" #["P", "D"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_mul_min_neg1" rawMulMin xSurf

  -- 5. Div overflow: INT64_MIN / (-1)
  let rawDivMin := mkInt64GatherGraph "neg_i64_div_min_neg1"
    #[pbI64RawTensor "A" #[1] #[i64Min], pbI64RawTensor "B" #[1] #[-1], pbI64RawTensor "D" #[1] #[pow2_62]]
    #[
      pbNode "Div" "d1" #["A", "B"] #["Q"],
      pbNode "Div" "d2" #["Q", "D"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_div_min_neg1" rawDivMin xSurf

  -- 6. Empty-tensor INT64 Concat axis-dimension overflow: [0, 2^62] ++ [0, 2^62] -> [0, 2^63]
  let rawCatOvf := mkInt64GatherGraph "neg_i64_concat_dim_ovf"
    #[
      pbI64RawTensor "E1" #[0, pow2_62] #[],
      pbI64RawTensor "E2" #[0, pow2_62] #[],
      pbI64RawTensor "D" #[1] #[pow2_62]
    ]
    #[
      pbNode "Concat" "c1" #["E1", "E2"] #["C"] #[pbAttrInt "axis" 1],
      pbNode "Shape" "sh1" #["C"] #["S"] #[pbAttrInt "start" 1, pbAttrInt "end" 2],
      pbNode "Div" "d1" #["S", "D"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  expectInt64OverflowReject "neg_i64_concat_dim_ovf" rawCatOvf xSurf

private def testInt64InRangeControl (_ : Unit) : Except String Unit := do
  let dX ← dimsOfShape! "i64_ctrl" [1, 8, 1, 1]
  let dY ← dimsOfShape! "i64_ctrl_y" [1, 1, 1, 1]
  let xSurf := surfaceOf dX fun ch _ _ => fp16ZeroToSeven.getD ch.val 0x0000
  let i64Min : Int := -9223372036854775808
  let i64Max : Int := 9223372036854775807
  let pow2_56 : Int := 72057594037927936

  let checkExactOut (label : String) (rawOnnx : ByteArray) (wantWord : UInt16) : Except String Unit := do
    let wants ← evalOnnxBytesExtendedMemoized rawOnnx #[xSurf]
    if h : 0 < dY.c ∧ 0 < dY.h ∧ 0 < dY.w then
      let gotWord := elem dY wants[0]! ⟨0, h.1⟩ ⟨0, h.2.1⟩ ⟨0, h.2.2⟩
      if gotWord != wantWord then
        throw s!"{label}: expected FP16 word {repr wantWord}, got {repr gotWord}"
    else
      throw s!"{label}: unexpected empty output dims {repr dY}"
    checkOnnxExtendedMemoized0Ulp label rawOnnx #[[1, 8, 1, 1]] #[xSurf] #[[1, 1, 1, 1]]

  -- 1. In-range control: A = 2^56, B = 4 -> P = 2^58, I = Div(P, A) = 4 -> Y = 4.0 (0x4400)
  let rawCtrl := mkInt64GatherGraph "i64_in_range_mul_div_ctrl"
    #[pbI64RawTensor "A" #[1] #[pow2_56], pbI64RawTensor "B" #[1] #[4]]
    #[
      pbNode "Mul" "m1" #["A", "B"] #["P"],
      pbNode "Div" "d1" #["P", "A"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  checkExactOut "i64_in_range_mul_div_ctrl" rawCtrl 0x4400

  -- 2. Boundary in-range Add/Sub: (INT64_MAX + 0) - (INT64_MAX - 3) = 3 -> Y = 3.0 (0x4200)
  let rawAddMax0 := mkInt64GatherGraph "i64_boundary_max_add0"
    #[
      pbI64RawTensor "A" #[1] #[i64Max],
      pbI64RawTensor "Z" #[1] #[0],
      pbI64RawTensor "C" #[1] #[i64Max - 3]
    ]
    #[
      pbNode "Add" "a1" #["A", "Z"] #["S"],
      pbNode "Sub" "s1" #["S", "C"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  checkExactOut "i64_boundary_max_add0" rawAddMax0 0x4200

  -- 3. Boundary in-range Div/Add: (INT64_MIN / 1) + INT64_MAX + 6 = 5 -> Y = 5.0 (0x4500)
  let rawDivMin1 := mkInt64GatherGraph "i64_boundary_min_div1"
    #[
      pbI64RawTensor "A" #[1] #[i64Min],
      pbI64RawTensor "One" #[1] #[1],
      pbI64RawTensor "Max" #[1] #[i64Max],
      pbI64RawTensor "Six" #[1] #[6]
    ]
    #[
      pbNode "Div" "d1" #["A", "One"] #["Q"],
      pbNode "Add" "a1" #["Q", "Max"] #["M1"],
      pbNode "Add" "a2" #["M1", "Six"] #["I"],
      pbNode "Gather" "g1" #["X", "I"] #["Y"] #[pbAttrInt "axis" 1]
    ]
  checkExactOut "i64_boundary_min_div1" rawDivMin1 0x4500

-- ============================================================================
-- Suite Entry Point
-- ============================================================================

public def runOnnxExtendedTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx_ext_constant_cast_identity" testConstantCastIdentity,
    fun () => runCheck "onnx_ext_shape_and_static_int64_graph" testShapeAndStaticInt64Graph,
    fun () => runCheck "onnx_ext_fp16_const_folding" testFp16ConstantFolding,
    fun () => runCheck "onnx_ext_erf_4d_3d_2d" testErfOps,
    fun () => runCheck "onnx_ext_pow_all_6_exponents" testPowAllExponents,
    fun () => runCheck "onnx_ext_expand_fp16_runtime" testExpandFp16Runtime,
    fun () => runCheck "onnx_ext_gather_activation" testGatherActivation,
    fun () => runCheck "onnx_ext_patchify_conv2d" testPatchifyConv2D,
    fun () => runCheck "onnx_ext_generalized_view_bridges" testGeneralizedViewBridges,
    fun () => runCheck "onnx_ext_rank5_qkv_unpack" testRank5QkvUnpack,
    fun () => runCheck "onnx_ext_rank5_qkv_slice_reshape" testRank5QkvSliceReshape,
    fun () => runCheck "onnx_ext_negative_fail_closed" testNegativeFailClosed,
    fun () => runCheck "onnx_ext_int64_overflow_fail_closed" testInt64OverflowFailClosed,
    fun () => runCheck "onnx_ext_int64_in_range_control" testInt64InRangeControl,
    fun () => runCheck "onnx_ext_raw_tokens_first_vit_1block" testRawTokensFirstViT1Block,
    fun () => runCheck "onnx_ext_layout_lift_matmul_large" testLayoutLiftMatmulLarge,
    fun () => runCheck "onnx_ext_layout_lift_mlp_zero_mid_transpose" testLayoutLiftMlpZeroMidTranspose,
    fun () => runCheck "onnx_ext_layout_lift_qkv5d_and_view_cancel" testLayoutLiftQkv5dAndViewCancel
  ]

end OnnxExtendedTests
