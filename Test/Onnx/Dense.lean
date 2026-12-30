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
# Verified Vision & Dense-Prediction ONNX E2E Tests (`Test.OnnxDense`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytesExtendedMemoized` across BOTH
`Target.h16` and `Target.h17`:

1. `LeakyRelu` (default `0.01`, custom `0.2`, negative `-0.1`, 4D/3D/2D).
2. `Elu` (default `1.0`, custom `0.5`, 4D/3D/2D).
3. `Swish` (opset 24 `alpha = 1.0`, default & explicit, 4D/3D/2D).
4. `Abs` & `Exp` (4D/3D/2D).
5. `PRelu` (scalar `[1]`, per-channel `[C, 1, 1]`/`[C, 1]`/`[C]`, runtime & static slope, 4D/3D/2D).
6. `InstanceNormalization` (4D `[1, C, H, W]` & 3D `[1, C, W]`, default & custom `epsilon`).
7. `Resize` nearest (`1×1` identity, `2×2`, `4×4`, `1×2`, `2×1`, 3D `2×`, `half_pixel`, `asymmetric`,
   `C=1` & `C=32`, F32 `scales`, FP16 `scales`, INT64 `sizes`, spec-ignored `cubic_coeff_a`/
   `extrapolation_value`, empty `[0]` F32 `roi` via `Constant` & initializer, plus extreme-magnitude
   & subnormal 0-ULP bit preservation including `|x| > 32768`, `65504.0`, `1e-5`, `0x0001`, and
   `C*H = 2048 > 1024` C-axis chunked view replication) and bilinear (`2×2`,
   `1×2`, `2×1`, 3D `2×`, `half_pixel`, `pytorch_half_pixel`, `asymmetric`, `H=1` boundary, `C=1`
   & `C=16`, spec-ignored `cubic_coeff_a`/`extrapolation_value`).
8. `ConvTranspose` 2D (`2×2 s=2 p=0`, `3×3 s=2 p=1 op=1`, `3×3 s=2 p=1 op=0`, `4×4 s=2 p=1`,
   `3×3 s=1 p=1`, asymmetric pads, `output_shape`, `SAME_UPPER`, `SAME_LOWER`, depthwise `group=C`,
   dense `Cout=96` SOK split) and 1D (`s=1`, `s=2 k=4`, `s=2 k=10`, H-transposed `9 ≤ kFx ≤ 16`,
   and dense `s=4`/`s=8`/`s=32` stride > 2 with & without trailing slice).
9. Multi-op encoder-decoder compositions:
   - `Conv -> InstanceNormalization -> LeakyRelu -> MaxPool -> Conv -> (ConvTranspose + Resize(linear)) -> Concat -> Conv`
   - `Conv -> BatchNormalization -> PRelu -> Resize(nearest) -> Conv`
10. Negative fail-closed tests (mismatched `Resize` `half_pixel + floor`, non-empty `Resize` `roi`,
    wrong-type/duplicate `Resize` `cubic_coeff_a`/`extrapolation_value`, `Swish` opset 23 or
    `alpha=2.0`, `PRelu` expanding broadcast, non-standard `"PReLU"` op name, `ConvTranspose`
    `dilations=2`).
-/

namespace OnnxDenseTests

-- ============================================================================
-- Local Zero-Float Protobuf Helpers & Memoized Extended Spec Driver
-- ============================================================================

private def pbF32BitsRawTensor (name : String) (dims : Array Int) (bits : Array UInt32) : ProtoBuilder :=
  let raw := bits.foldl (init := ByteArray.emptyWithCapacity (4 * bits.size)) fun acc w =>
    pushU32LE acc w
  let b := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat
  let b := if dims.isEmpty then b else b.writePackedInt64 1 dims
  b.writeBytes 9 raw

private def materializeTensorValDense (tv : TensorVal UInt16) : TensorVal UInt16 :=
  let arr := Array.ofFn (n := shapeProd tv.shape) tv.data
  { shape := tv.shape
    data := fun idx => arr[idx.val]'(by simp [arr]) }

private def materializeEnvPrefixDense : Nat → OnnxValEnv → OnnxValEnv
  | 0, env => env
  | n + 1, (nm, tv) :: rest => (nm, materializeTensorValDense tv) :: materializeEnvPrefixDense n rest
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
        materializeEnvPrefixDense (st'.env.length - prevLen) st'.env
      else
        st'.env
    st := { st' with env := envM }
  let outs ← collectOnnxOutputs st.env g.outputs.toList
  pure outs.toArray

private def checkOnnxDense0Ulp (label : String) (rawOnnx : ByteArray)
    (inShapes : Array (List Nat)) (inSurfs : Array (Machine.Surface UInt16))
    (outShape : List Nat)
    (opts : CompileOnnxOpts := {})
    (checkChain : Target → VerifiedUnifiedChain → TaskVerifySummary → Except String Unit := fun _ _ _ => pure ()) :
    Except String Unit := do
  if inShapes.size != inSurfs.size then
    throw s!"{label}: inShapes/inSurfs size mismatch"
  let outD ← dimsOfShape! label outShape
  let wantSurfs ← evalOnnxBytesExtendedMemoized rawOnnx inSurfs
  if wantSurfs.size != 1 then
    throw s!"{label}: expected 1 output from evalOnnxBytesExtendedMemoized, got {wantSurfs.size}"
  let want := wantSurfs[0]!
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawOnnx { opts with target := tgt }
    let some (hwx0, info0) := unifiedChainStepHwx? chain 0
      | throw s!"{label}/{tgt.name}: missing step 0 HWX"
    let (summary, _) ← verifyHwxTasksWithFootprints hwx0 info0 true
    checkChain tgt chain summary
    let stepTraces ← buildConcurrentTraces s!"{label}/{tgt.name}" chain
    let gotSurfs ← runUnifiedChainConcurrentOnnx chain inSurfs stepTraces
    if gotSurfs.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 output from runUnifiedChainConcurrentOnnx, got {gotSurfs.size}"
    let got := gotSurfs[0]!
    for hCh : ch in [:outD.c] do
      for hR : r in [:outD.h] do
        for hCol : col in [:outD.w] do
          let wv := elem outD want ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          let gv := elem outD got ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          if gv != wv then
            throw s!"{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"

private def expectDenseReject (label : String) (rawOnnx : ByteArray)
    (inSurfs : Array (Machine.Surface UInt16)) (detail : String) : Except String Unit := do
  match compileOnnxBytes rawOnnx { target := .h17 } with
  | .ok _ => throw s!"{label}: expected compileOnnxBytes to reject {detail}"
  | .error _ => pure ()
  match evalOnnxBytesExtendedMemoized rawOnnx inSurfs with
  | .ok _ => throw s!"{label}: expected evalOnnxBytesExtendedMemoized to reject {detail}"
  | .error _ => pure ()

-- ============================================================================
-- 1. LeakyRelu (default 0.01, custom 0.2, negative -0.1, 4D/3D/2D)
-- ============================================================================

private def testLeakyRelu (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat) := #[
    ("4d", [1, 4, 2, 8]),
    ("3d", [1, 4, 8]),
    ("2d", [1, 8])
  ]
  for (tag, sh) in shapes do
    let d ← dimsOfShape! s!"lrelu_def_{tag}" sh
    let x := mkSurfacePattern d 1 neNormFp16Vals
    let nd := pbNode "LeakyRelu" "lrelu" #["x"] #["y"]
    let g := pbGraph s!"lrelu_def_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[nd]
    checkOnnxDense0Ulp s!"lrelu_def_{tag}" (pbWrapModel 17 g) #[sh] #[x] sh
  -- Custom positive alpha = 0.2 and negative alpha = -0.1 on 4D
  let sh4 := [1, 4, 2, 8]
  let d4 ← dimsOfShape! "lrelu_alpha" sh4
  let x4 := mkSurfacePattern d4 2 neNormFp16Vals
  for (tag, alpha) in #[("alpha_0p2", 0.2), ("alpha_neg0p1", -0.1)] do
    let nd := pbNode "LeakyRelu" "lrelu" #["x"] #["y"] #[pbAttrFloat "alpha" alpha]
    let g := pbGraph s!"lrelu_{tag}" #[pbVITyped "x" (toIntDims sh4)] #[pbVITyped "y" (toIntDims sh4)] #[] #[nd]
    checkOnnxDense0Ulp s!"lrelu_{tag}" (pbWrapModel 17 g) #[sh4] #[x4] sh4

-- ============================================================================
-- 2. Elu (default 1.0, custom 0.5, 4D/3D/2D)
-- ============================================================================

private def testElu (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat) := #[
    ("4d", [1, 4, 2, 8]),
    ("3d", [1, 4, 8]),
    ("2d", [1, 8])
  ]
  for (tag, sh) in shapes do
    let d ← dimsOfShape! s!"elu_def_{tag}" sh
    let x := mkSurfacePattern d 3 neNormFp16Vals
    let nd := pbNode "Elu" "elu" #["x"] #["y"]
    let g := pbGraph s!"elu_def_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[nd]
    checkOnnxDense0Ulp s!"elu_def_{tag}" (pbWrapModel 17 g) #[sh] #[x] sh
  let sh4 := [1, 4, 2, 8]
  let d4 ← dimsOfShape! "elu_0p5" sh4
  let x4 := mkSurfacePattern d4 4 neNormFp16Vals
  let nd := pbNode "Elu" "elu" #["x"] #["y"] #[pbAttrFloat "alpha" 0.5]
  let g := pbGraph "elu_0p5" #[pbVITyped "x" (toIntDims sh4)] #[pbVITyped "y" (toIntDims sh4)] #[] #[nd]
  checkOnnxDense0Ulp "elu_0p5" (pbWrapModel 17 g) #[sh4] #[x4] sh4

-- ============================================================================
-- 3. Swish (opset 24 alpha=1.0, 4D/3D/2D)
-- ============================================================================

private def testSwish (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat) := #[
    ("4d", [1, 4, 2, 8]),
    ("3d", [1, 4, 8]),
    ("2d", [1, 8])
  ]
  for (tag, sh) in shapes do
    let d ← dimsOfShape! s!"swish_def_{tag}" sh
    let x := mkSurfacePattern d 5 neNormFp16Vals
    let nd := pbNode "Swish" "swish" #["x"] #["y"]
    let g := pbGraph s!"swish_def_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[nd]
    checkOnnxDense0Ulp s!"swish_def_{tag}" (pbWrapModel 24 g) #[sh] #[x] sh
  -- Explicit alpha = 1.0
  let sh4 := [1, 4, 2, 8]
  let d4 ← dimsOfShape! "swish_explicit" sh4
  let x4 := mkSurfacePattern d4 6 neNormFp16Vals
  let nd := pbNode "Swish" "swish" #["x"] #["y"] #[pbAttrFloat "alpha" 1.0]
  let g := pbGraph "swish_explicit" #[pbVITyped "x" (toIntDims sh4)] #[pbVITyped "y" (toIntDims sh4)] #[] #[nd]
  checkOnnxDense0Ulp "swish_explicit" (pbWrapModel 24 g) #[sh4] #[x4] sh4

-- ============================================================================
-- 4. Abs & Exp (4D/3D/2D)
-- ============================================================================

private def testAbsExp (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat) := #[
    ("4d", [1, 4, 2, 8]),
    ("3d", [1, 4, 8]),
    ("2d", [1, 8])
  ]
  for (tag, sh) in shapes do
    let d ← dimsOfShape! s!"abs_{tag}" sh
    let xAbs := mkSurfacePattern d 7 neNormFp16Vals
    let ndAbs := pbNode "Abs" "abs" #["x"] #["y"]
    let gAbs := pbGraph s!"abs_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[ndAbs]
    checkOnnxDense0Ulp s!"abs_{tag}" (pbWrapModel 17 gAbs) #[sh] #[xAbs] sh

    let xExp := mkSurfacePattern d 8 smallFp16Vals
    let ndExp := pbNode "Exp" "exp" #["x"] #["y"]
    let gExp := pbGraph s!"exp_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[ndExp]
    checkOnnxDense0Ulp s!"exp_{tag}" (pbWrapModel 17 gExp) #[sh] #[xExp] sh

-- ============================================================================
-- 5. PRelu (scalar & per-channel, 4D/3D/2D, runtime & static slope)
-- ============================================================================

private def testPReLU (_ : Unit) : Except String Unit := do
  -- Static slope initializer cases: 4D scalar [1], 4D per-channel [4, 1, 1], 3D [4, 1], 2D [8] & 2D M>=2 [4, 8]
  let staticCases : Array (String × List Nat × List Nat) := #[
    ("4d_scalar_static", [1, 4, 2, 8], [1]),
    ("4d_ch_static", [1, 4, 2, 8], [4, 1, 1]),
    ("3d_ch_static", [1, 4, 8], [4, 1]),
    ("2d_ch_static", [1, 8], [8]),
    ("2d_m4_static", [4, 8], [8])
  ]
  for (tag, xSh, sSh) in staticCases do
    let dX ← dimsOfShape! s!"prelu_{tag}" xSh
    let xSurf := mkSurfacePattern dX 9 neNormFp16Vals
    let sWords := mkDetFp16Words (shapeProd sSh) 3 smallFp16Vals
    let sInit := pbTensorFp16Raw "slope" (toIntDims sSh) sWords
    let nd := pbNode "PRelu" "prelu" #["x", "slope"] #["y"]
    let g := pbGraph s!"prelu_{tag}" #[pbVITyped "x" (toIntDims xSh)] #[pbVITyped "y" (toIntDims xSh)] #[sInit] #[nd]
    checkOnnxDense0Ulp s!"prelu_{tag}" (pbWrapModel 17 g) #[xSh] #[xSurf] xSh

  -- Runtime slope input cases: 4D [1, 4, 1, 1], 4D [1, 1, 1, 1], 3D [1, 4, 1], 2D [1, 8], and 2D M>=2 [4, 8]
  let runtimeCases : Array (String × List Nat × List Nat) := #[
    ("4d_scalar_rt", [1, 4, 2, 8], [1, 1, 1, 1]),
    ("4d_ch_rt", [1, 4, 2, 8], [1, 4, 1, 1]),
    ("3d_ch_rt", [1, 4, 8], [1, 4, 1]),
    ("2d_ch_rt", [1, 8], [1, 8]),
    ("2d_m4_rt", [4, 8], [4, 8]),
    ("2d_m4_row_rt", [4, 8], [1, 8])
  ]
  for (tag, xSh, sSh) in runtimeCases do
    let dX ← dimsOfShape! s!"prelu_{tag}_x" xSh
    let dS ← dimsOfShape! s!"prelu_{tag}_s" sSh
    let xSurf := mkSurfacePattern dX 10 neNormFp16Vals
    let sSurf := mkSurfacePattern dS 11 smallFp16Vals
    let nd := pbNode "PRelu" "prelu" #["x", "slope"] #["y"]
    let g := pbGraph s!"prelu_{tag}"
      #[pbVITyped "x" (toIntDims xSh), pbVITyped "slope" (toIntDims sSh)]
      #[pbVITyped "y" (toIntDims xSh)] #[] #[nd]
    checkOnnxDense0Ulp s!"prelu_{tag}" (pbWrapModel 17 g) #[xSh, sSh] #[xSurf, sSurf] xSh

-- ============================================================================
-- 6. InstanceNormalization (4D & 3D, default & custom epsilon)
-- ============================================================================

private def testInstanceNorm (_ : Unit) : Except String Unit := do
  -- 4D [1, 8, 4, 8]: default epsilon and custom epsilon = 1e-3
  let sh4 := [1, 8, 4, 8]
  let d4 ← dimsOfShape! "inorm_4d" sh4
  let x4 := mkSurfacePattern d4 12 smallFp16Vals
  let scale4 := pbTensorFp16Raw "scale" #[8] (mkDetFp16Words 8 1 posFp16Vals)
  let bias4 := pbTensorFp16Raw "bias" #[8] (mkDetFp16Words 8 2 smallFp16Vals)
  let ndDef := pbNode "InstanceNormalization" "inorm_def" #["x", "scale", "bias"] #["y"]
  let gDef := pbGraph "inorm_4d_def" #[pbVITyped "x" (toIntDims sh4)] #[pbVITyped "y" (toIntDims sh4)]
    #[scale4, bias4] #[ndDef]
  checkOnnxDense0Ulp "inorm_4d_def" (pbWrapModel 17 gDef) #[sh4] #[x4] sh4

  let ndEps := pbNode "InstanceNormalization" "inorm_eps" #["x", "scale", "bias"] #["y"]
    #[pbAttrFloat "epsilon" 0.001]
  let gEps := pbGraph "inorm_4d_eps" #[pbVITyped "x" (toIntDims sh4)] #[pbVITyped "y" (toIntDims sh4)]
    #[scale4, bias4] #[ndEps]
  checkOnnxDense0Ulp "inorm_4d_eps" (pbWrapModel 17 gEps) #[sh4] #[x4] sh4

  -- 3D [1, 8, 16]: custom epsilon = 1e-4
  let sh3 := [1, 8, 16]
  let d3 ← dimsOfShape! "inorm_3d" sh3
  let x3 := mkSurfacePattern d3 13 smallFp16Vals
  let nd3 := pbNode "InstanceNormalization" "inorm_3d" #["x", "scale", "bias"] #["y"]
    #[pbAttrFloat "epsilon" 0.0001]
  let g3 := pbGraph "inorm_3d_eps" #[pbVITyped "x" (toIntDims sh3)] #[pbVITyped "y" (toIntDims sh3)]
    #[scale4, bias4] #[nd3]
  checkOnnxDense0Ulp "inorm_3d_eps" (pbWrapModel 17 g3) #[sh3] #[x3] sh3

private def testInstanceNormIdentityElision (_ : Unit) : Except String Unit := do
  -- Palette exercising +0.0, -0.0, subnormals, normal signed values, and large magnitudes.
  let extremeVals : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x3c00, 0xbc00,
    0x4200, 0xc200, 0x5600, 0xd600, 0x6c00, 0xec00
  ]
  let ones8 : Array UInt16 := Array.replicate 8 0x3c00
  let zeros8 : Array UInt16 := Array.replicate 8 0x0000
  let nonOneScale8 := mkDetFp16Words 8 21 posFp16Vals
  let nonZeroBias8 := mkDetFp16Words 8 22 #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0xb400, 0x4000, 0xc000]

  let mkInormModel (tag : String) (sh : List Nat) (scWords biWords : Array UInt16) : ByteArray :=
    let scInit := pbTensorFp16Raw "scale" #[8] scWords
    let biInit := pbTensorFp16Raw "bias" #[8] biWords
    let nd := pbNode "InstanceNormalization" "inorm" #["x", "scale", "bias"] #["y"]
      #[pbAttrFloat "epsilon" 0.0001]
    pbWrapModel 17 (pbGraph tag #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)]
      #[scInit, biInit] #[nd])

  for (dimTag, sh) in #[("4d", [1, 8, 4, 8]), ("3d", [1, 8, 16])] do
    let d ← dimsOfShape! s!"inorm_id_{dimTag}" sh
    let x := mkSurfacePattern d 23 extremeVals
    -- Measure baseline task count (non-identity scale & bias) on h17
    let rawBase := mkInormModel s!"inorm_id_{dimTag}_base" sh nonOneScale8 nonZeroBias8
    let baseChain ← compileOnnxBytes rawBase { target := .h17 }
    let some (bHwx, bInfo) := unifiedChainStepHwx? baseChain 0
      | throw s!"inorm_id_{dimTag}_base: missing step 0 HWX"
    let (baseSum, _) ← verifyHwxTasksWithFootprints bHwx bInfo true
    let baseTasks := baseSum.total

    -- 1. scale=1.0, bias=0.0 -> elides BOTH scale mul and bias add (-2 tasks), 0-ULP on h16 & h17
    let rawBoth := mkInormModel s!"inorm_id_{dimTag}_both" sh ones8 zeros8
    checkOnnxDense0Ulp s!"inorm_id_{dimTag}_both" rawBoth #[sh] #[x] sh
      (checkChain := fun tgt _chain sum => do
        if sum.total + 2 != baseTasks then
          throw s!"inorm_id_{dimTag}_both/{tgt.name}: expected {baseTasks - 2} tasks (base={baseTasks} - 2), got {sum.total}")

    -- 2. scale=1.0, non-zero bias -> elides scale mul (-1 task), 0-ULP on h16 & h17
    let rawScale1 := mkInormModel s!"inorm_id_{dimTag}_scale1" sh ones8 nonZeroBias8
    checkOnnxDense0Ulp s!"inorm_id_{dimTag}_scale1" rawScale1 #[sh] #[x] sh
      (checkChain := fun tgt _chain sum => do
        if sum.total + 1 != baseTasks then
          throw s!"inorm_id_{dimTag}_scale1/{tgt.name}: expected {baseTasks - 1} tasks (base={baseTasks} - 1), got {sum.total}")

    -- 3. non-one scale, bias=0.0 -> elides bias add (-1 task), 0-ULP on h16 & h17
    let rawBias0 := mkInormModel s!"inorm_id_{dimTag}_bias0" sh nonOneScale8 zeros8
    checkOnnxDense0Ulp s!"inorm_id_{dimTag}_bias0" rawBias0 #[sh] #[x] sh
      (checkChain := fun tgt _chain sum => do
        if sum.total + 1 != baseTasks then
          throw s!"inorm_id_{dimTag}_bias0/{tgt.name}: expected {baseTasks - 1} tasks (base={baseTasks} - 1), got {sum.total}")

-- ============================================================================
-- 7. Resize (nearest & linear/bilinear, 4D & 3D, scales F32/FP16 & sizes INT64)
-- ============================================================================

private def f32One : UInt32 := 0x3f800000
private def f32Two : UInt32 := 0x40000000
private def f32Four : UInt32 := 0x40800000

private def testResizeNearest (_ : Unit) : Except String Unit := do
  -- Identity 1x1 (followed by Abs so graph has >= 1 compute node in MultiCoreDagGraph)
  let shId := [1, 4, 4, 4]
  let dId ← dimsOfShape! "resize_nn_id" shId
  let xId := mkSurfacePattern dId 14 neNormFp16Vals
  let scId := pbF32BitsRawTensor "scales" #[4] #[f32One, f32One, f32One, f32One]
  let ndId := pbNode "Resize" "rsz_id" #["x", "", "scales"] #["h_id"]
    #[pbAttrString "mode" "nearest", pbAttrString "coordinate_transformation_mode" "half_pixel"]
  let ndIdAbs := pbNode "Abs" "abs_id" #["h_id"] #["y"]
  let gId := pbGraph "resize_nn_id" #[pbVITyped "x" (toIntDims shId)] #[pbVITyped "y" (toIntDims shId)] #[scId] #[ndId, ndIdAbs]
  checkOnnxDense0Ulp "resize_nn_id" (pbWrapModel 17 gId) #[shId] #[xId] shId

  -- 4D nearest variants via F32 scales: 2x2 (C=1, C=32, half_pixel & asymmetric), 4x4, 1x2, 2x1
  let cases4D : Array (String × List Nat × List Nat × Array UInt32 × String × String) := #[
    ("2x2_c1_hp", [1, 1, 4, 4], [1, 1, 8, 8], #[f32One, f32One, f32Two, f32Two], "half_pixel", "round_prefer_floor"),
    ("2x2_c32_hp", [1, 32, 4, 4], [1, 32, 8, 8], #[f32One, f32One, f32Two, f32Two], "half_pixel", "round_prefer_floor"),
    ("2x2_c4_asym", [1, 4, 4, 4], [1, 4, 8, 8], #[f32One, f32One, f32Two, f32Two], "asymmetric", "floor"),
    ("4x4_c4_hp", [1, 4, 2, 2], [1, 4, 8, 8], #[f32One, f32One, f32Four, f32Four], "half_pixel", "round_prefer_floor"),
    ("1x2_c4_hp", [1, 4, 4, 4], [1, 4, 4, 8], #[f32One, f32One, f32One, f32Two], "half_pixel", "round_prefer_floor"),
    ("2x1_c4_hp", [1, 4, 4, 4], [1, 4, 8, 4], #[f32One, f32One, f32Two, f32One], "half_pixel", "round_prefer_floor")
  ]
  for (tag, inSh, outSh, scBits, coordMode, nearMode) in cases4D do
    let dIn ← dimsOfShape! s!"resize_nn_{tag}" inSh
    let x := mkSurfacePattern dIn 15 neNormFp16Vals
    let sc := pbF32BitsRawTensor "scales" #[4] scBits
    let nd := pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "nearest",
      pbAttrString "coordinate_transformation_mode" coordMode,
      pbAttrString "nearest_mode" nearMode
    ]
    let g := pbGraph s!"resize_nn_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] #[sc] #[nd]
    checkOnnxDense0Ulp s!"resize_nn_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh

  -- 3D nearest 2x via F32 scales
  let sh3In := [1, 8, 8]
  let sh3Out := [1, 8, 16]
  let d3 ← dimsOfShape! "resize_nn_3d_2x" sh3In
  let x3 := mkSurfacePattern d3 16 neNormFp16Vals
  let sc3 := pbF32BitsRawTensor "scales" #[3] #[f32One, f32One, f32Two]
  let nd3 := pbNode "Resize" "rsz3d" #["x", "", "scales"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "asymmetric",
    pbAttrString "nearest_mode" "floor"
  ]
  let g3 := pbGraph "resize_nn_3d_2x" #[pbVITyped "x" (toIntDims sh3In)] #[pbVITyped "y" (toIntDims sh3Out)] #[sc3] #[nd3]
  checkOnnxDense0Ulp "resize_nn_3d_2x" (pbWrapModel 17 g3) #[sh3In] #[x3] sh3Out

  -- Static FP16 scales initializer (2x2 nearest) + static INT64 sizes (2x2 nearest)
  let scF16 := pbTensorFp16Raw "scales_f16" #[4] #[0x3c00, 0x3c00, 0x4000, 0x4000]
  let ndF16 := pbNode "Resize" "rsz_f16" #["x", "", "scales_f16"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "half_pixel"
  ]
  let gF16 := pbGraph "resize_nn_fp16_scales" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[scF16] #[ndF16]
  checkOnnxDense0Ulp "resize_nn_fp16_scales" (pbWrapModel 17 gF16) #[[1, 4, 4, 4]] #[xId] [1, 4, 8, 8]

  let szI64 := pbI64RawTensor "sizes" #[4] #[1, 4, 8, 8]
  let ndSz := pbNode "Resize" "rsz_sz" #["x", "", "", "sizes"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "half_pixel"
  ]
  let gSz := pbGraph "resize_nn_sizes" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[szI64] #[ndSz]
  checkOnnxDense0Ulp "resize_nn_sizes" (pbWrapModel 17 gSz) #[[1, 4, 4, 4]] #[xId] [1, 4, 8, 8]

  -- Spec-ignored cubic_coeff_a (-0.75) + extrapolation_value (0.0) + empty [0] F32 roi via Constant
  let emptyRoiTensor := pbF32BitsRawTensor "" #[0] #[]
  let ndRoiConst := pbNode "Constant" "roi_c" #[] #["roi_empty"] #[pbAttrTensor "value" emptyRoiTensor]
  let sc2xF32 := pbF32BitsRawTensor "scales_2x" #[4] #[f32One, f32One, f32Two, f32Two]
  let ndEmptyRoiConst := pbNode "Resize" "rsz_roi_const" #["x", "roi_empty", "scales_2x"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "asymmetric",
    pbAttrString "nearest_mode" "floor",
    pbAttrFloat "cubic_coeff_a" (-0.75),
    pbAttrFloat "extrapolation_value" 0.0
  ]
  let gEmptyRoiConst := pbGraph "resize_nn_empty_roi_const" #[pbVITyped "x" #[1, 4, 4, 4]]
    #[pbVITyped "y" #[1, 4, 8, 8]] #[sc2xF32] #[ndRoiConst, ndEmptyRoiConst]
  checkOnnxDense0Ulp "resize_nn_empty_roi_const" (pbWrapModel 17 gEmptyRoiConst)
    #[[1, 4, 4, 4]] #[xId] [1, 4, 8, 8]

  -- Empty [0] F32 roi via graph initializer + PyTorch opset-20 style unused attributes
  let roiInit := pbF32BitsRawTensor "roi_init" #[0] #[]
  let ndEmptyRoiInit := pbNode "Resize" "rsz_roi_init" #["x", "roi_init", "scales_2x"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "half_pixel",
    pbAttrFloat "cubic_coeff_a" (-0.75),
    pbAttrFloat "extrapolation_value" 0.0
  ]
  let gEmptyRoiInit := pbGraph "resize_nn_empty_roi_init" #[pbVITyped "x" #[1, 4, 4, 4]]
    #[pbVITyped "y" #[1, 4, 8, 8]] #[roiInit, sc2xF32] #[ndEmptyRoiInit]
  checkOnnxDense0Ulp "resize_nn_empty_roi_init" (pbWrapModel 20 gEmptyRoiInit)
    #[[1, 4, 4, 4]] #[xId] [1, 4, 8, 8]

/-- Extreme-magnitude & subnormal FP16 bit patterns:
    `40000.0` (`0x78e2`), `-49984.0` (`0xfa1a`), `65504.0` (`0x7bff`), `-65504.0` (`0xfbff`),
    `0.001` (`0x1419`), `1e-5` (`0x00a8`), `-1e-5` (`0x80a8`), min subnormals `0x0001`/`0x8001`,
    max subnormal `0x03ff`, `1.0` (`0x3c00`), and `+0.0` (`0x0000`). -/
private def extremeResizeFp16Vals : Array UInt16 :=
  #[0x78e2, 0xfa1a, 0x7bff, 0xfbff, 0x1419, 0x00a8, 0x80a8, 0x0001, 0x8001, 0x03ff, 0x3c00, 0x0000]

private def testResizeNearestExtreme (_ : Unit) : Except String Unit := do
  -- 1. 4D 2x2 & 4x4 extreme magnitudes + subnormals (literal 0-ULP bit preservation on h16 & h17)
  let cases4D : Array (String × List Nat × List Nat × Array UInt32) := #[
    ("ext_2x2", [1, 4, 4, 4], [1, 4, 8, 8], #[f32One, f32One, f32Two, f32Two]),
    ("ext_4x4", [1, 4, 2, 3], [1, 4, 8, 12], #[f32One, f32One, f32Four, f32Four]),
    -- C * H = 64 * 32 = 2048 > 1024 exercises the C-axis chunked emitRepeatHSmallH path
    ("ext_ch2048_2x2", [1, 64, 32, 4], [1, 64, 64, 8], #[f32One, f32One, f32Two, f32Two])
  ]
  for (tag, inSh, outSh, scBits) in cases4D do
    let dIn ← dimsOfShape! s!"resize_nn_{tag}" inSh
    let x := mkSurfacePattern dIn 17 extremeResizeFp16Vals
    let sc := pbF32BitsRawTensor "scales" #[4] scBits
    let nd := pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "nearest",
      pbAttrString "coordinate_transformation_mode" "half_pixel",
      pbAttrString "nearest_mode" "round_prefer_floor"
    ]
    let g := pbGraph s!"resize_nn_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] #[sc] #[nd]
    checkOnnxDense0Ulp s!"resize_nn_{tag}" (pbWrapModel 20 g) #[inSh] #[x] outSh

  -- 2. 3D 2x extreme magnitudes + subnormals
  let sh3In := [1, 4, 6]
  let sh3Out := [1, 4, 12]
  let d3 ← dimsOfShape! "resize_nn_ext_3d_2x" sh3In
  let x3 := mkSurfacePattern d3 18 extremeResizeFp16Vals
  let sc3 := pbF32BitsRawTensor "scales" #[3] #[f32One, f32One, f32Two]
  let nd3 := pbNode "Resize" "rsz3d" #["x", "", "scales"] #["y"] #[
    pbAttrString "mode" "nearest",
    pbAttrString "coordinate_transformation_mode" "asymmetric",
    pbAttrString "nearest_mode" "floor"
  ]
  let g3 := pbGraph "resize_nn_ext_3d_2x" #[pbVITyped "x" (toIntDims sh3In)] #[pbVITyped "y" (toIntDims sh3Out)] #[sc3] #[nd3]
  checkOnnxDense0Ulp "resize_nn_ext_3d_2x" (pbWrapModel 20 g3) #[sh3In] #[x3] sh3Out

private def testResizeLinear (_ : Unit) : Except String Unit := do
  -- 4D linear (bilinear) variants: 2x2 (half_pixel, pytorch_half_pixel, asymmetric, C=1 & C=16),
  -- 1x2, 2x1, and H=1 boundary (half_pixel & pytorch_half_pixel)
  let cases4D : Array (String × List Nat × List Nat × Array UInt32 × String) := #[
    ("2x2_c1_hp", [1, 1, 4, 4], [1, 1, 8, 8], #[f32One, f32One, f32Two, f32Two], "half_pixel"),
    ("2x2_c16_hp", [1, 16, 4, 4], [1, 16, 8, 8], #[f32One, f32One, f32Two, f32Two], "half_pixel"),
    ("2x2_c16_php", [1, 16, 4, 4], [1, 16, 8, 8], #[f32One, f32One, f32Two, f32Two], "pytorch_half_pixel"),
    ("2x2_c4_asym", [1, 4, 4, 4], [1, 4, 8, 8], #[f32One, f32One, f32Two, f32Two], "asymmetric"),
    ("1x2_c4_hp", [1, 4, 4, 4], [1, 4, 4, 8], #[f32One, f32One, f32One, f32Two], "half_pixel"),
    ("2x1_c4_hp", [1, 4, 4, 4], [1, 4, 8, 4], #[f32One, f32One, f32Two, f32One], "half_pixel"),
    ("h1_bnd_hp", [1, 4, 1, 4], [1, 4, 2, 8], #[f32One, f32One, f32Two, f32Two], "half_pixel"),
    ("h1_bnd_php", [1, 4, 1, 4], [1, 4, 2, 8], #[f32One, f32One, f32Two, f32Two], "pytorch_half_pixel")
  ]
  for (tag, inSh, outSh, scBits, coordMode) in cases4D do
    let dIn ← dimsOfShape! s!"resize_lin_{tag}" inSh
    let x := mkSurfacePattern dIn 17 smallFp16Vals
    let sc := pbF32BitsRawTensor "scales" #[4] scBits
    let nd := pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "linear",
      pbAttrString "coordinate_transformation_mode" coordMode
    ]
    let g := pbGraph s!"resize_lin_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] #[sc] #[nd]
    checkOnnxDense0Ulp s!"resize_lin_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh

  -- 3D linear 2x (also exercising PyTorch opset-20 ignored cubic_coeff_a & extrapolation_value)
  let sh3In := [1, 8, 8]
  let sh3Out := [1, 8, 16]
  let d3 ← dimsOfShape! "resize_lin_3d_2x" sh3In
  let x3 := mkSurfacePattern d3 18 smallFp16Vals
  let sc3 := pbF32BitsRawTensor "scales" #[3] #[f32One, f32One, f32Two]
  let nd3 := pbNode "Resize" "rsz3d" #["x", "", "scales"] #["y"] #[
    pbAttrString "mode" "linear",
    pbAttrString "coordinate_transformation_mode" "half_pixel",
    pbAttrFloat "cubic_coeff_a" (-0.75),
    pbAttrFloat "extrapolation_value" 0.0
  ]
  let g3 := pbGraph "resize_lin_3d_2x" #[pbVITyped "x" (toIntDims sh3In)] #[pbVITyped "y" (toIntDims sh3Out)] #[sc3] #[nd3]
  checkOnnxDense0Ulp "resize_lin_3d_2x" (pbWrapModel 20 g3) #[sh3In] #[x3] sh3Out

-- ============================================================================
-- 8. ConvTranspose 2D & 1D (all 3 branches, padding modes, depthwise, SOK split)
-- ============================================================================

private def runConvT2DCase (tag : String) (inSh wSh outSh : List Nat) (withBias : Bool)
    (attrs : Array ProtoBuilder) (seed : Nat) : Except String Unit := do
  let cout := outSh[1]!
  let dIn ← dimsOfShape! s!"convt2d_{tag}" inSh
  let x := mkSurfacePattern dIn seed smallFp16Vals
  let wInit := pbTensorFp16Raw "w" (toIntDims wSh) (mkDetFp16Words (shapeProd wSh) (seed + 1) smallFp16Vals)
  let inits : Array ProtoBuilder :=
    if withBias then
      #[wInit, pbTensorFp16Raw "b" #[Int.ofNat cout] (mkDetFp16Words cout (seed + 2) smallFp16Vals)]
    else
      #[wInit]
  let ins : Array String := if withBias then #["x", "w", "b"] else #["x", "w"]
  let nd := pbNode "ConvTranspose" "ct" ins #["y"] attrs
  let g := pbGraph s!"convt2d_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] inits #[nd]
  checkOnnxDense0Ulp s!"convt2d_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh

private def testConvTranspose2D (_ : Unit) : Except String Unit := do
  -- 2x2 s=2 p=0 (with and without bias)
  runConvT2DCase "2x2_s2_p0_b" [1, 4, 4, 4] [4, 8, 2, 2] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]] 20
  runConvT2DCase "2x2_s2_p0_nob" [1, 4, 4, 4] [4, 8, 2, 2] [1, 8, 8, 8] false
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]] 21
  -- 3x3 s=2 p=1 op=1 (exact 8x8)
  runConvT2DCase "3x3_s2_p1_op1" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "output_padding" #[1, 1]] 22
  -- 3x3 s=2 p=1 op=0 (trailing slice: phaseH=8 > outH=7)
  runConvT2DCase "3x3_s2_p1_op0" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 7, 7] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "output_padding" #[0, 0]] 23
  -- 4x4 s=2 p=1
  runConvT2DCase "4x4_s2_p1" [1, 4, 4, 4] [4, 8, 4, 4] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]] 24
  -- 3x3 s=1 p=1
  runConvT2DCase "3x3_s1_p1" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 4, 4] true
    #[pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[1, 1, 1, 1]] 25
  -- Asymmetric pads [1, 0, 0, 1] with 3x3 s=2 -> outH=(4-1)*2+3-1-0=8, outW=(4-1)*2+3-0-1=8
  runConvT2DCase "3x3_s2_asym_pad" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 0, 0, 1]] 26
  -- Explicit output_shape [7, 8] with 4x4 s=2 (fullSpan=10)
  runConvT2DCase "4x4_s2_outshape" [1, 4, 4, 4] [4, 8, 4, 4] [1, 8, 7, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "output_shape" #[7, 8]] 27
  -- SAME_UPPER & SAME_LOWER (3x3 s=2 -> [1, 8, 8, 8])
  runConvT2DCase "3x3_s2_same_upper" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" "SAME_UPPER"] 28
  runConvT2DCase "3x3_s2_same_lower" [1, 4, 4, 4] [4, 8, 3, 3] [1, 8, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" "SAME_LOWER"] 29
  -- Depthwise group=C (4x4 s=2 p=1) and depthwise 1x1 s=2 (exercises 1x1 -> 1x3 bump)
  runConvT2DCase "dw_4x4_s2_p1" [1, 8, 4, 4] [8, 1, 4, 4] [1, 8, 8, 8] true
    #[pbAttrInt "group" 8, pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]] 30
  runConvT2DCase "dw_1x1_s2_p0" [1, 8, 4, 4] [8, 1, 1, 1] [1, 8, 7, 7] true
    #[pbAttrInt "group" 8, pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]] 31
  -- Dense Cout=96 SOK split (2x2 s=2 p=0, 96*4 = 384 phase channels)
  runConvT2DCase "dense_cout96_sok" [1, 8, 4, 4] [8, 96, 2, 2] [1, 96, 8, 8] true
    #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]] 32

private def runConvT1DCase (tag : String) (inSh wSh outSh : List Nat) (withBias : Bool)
    (attrs : Array ProtoBuilder) (seed : Nat) : Except String Unit := do
  let cout := outSh[1]!
  let dIn ← dimsOfShape! s!"convt1d_{tag}" inSh
  let x := mkSurfacePattern dIn seed smallFp16Vals
  let wInit := pbTensorFp16Raw "w" (toIntDims wSh) (mkDetFp16Words (shapeProd wSh) (seed + 1) smallFp16Vals)
  let inits : Array ProtoBuilder :=
    if withBias then
      #[wInit, pbTensorFp16Raw "b" #[Int.ofNat cout] (mkDetFp16Words cout (seed + 2) smallFp16Vals)]
    else
      #[wInit]
  let ins : Array String := if withBias then #["x", "w", "b"] else #["x", "w"]
  let nd := pbNode "ConvTranspose" "ct1d" ins #["y"] attrs
  let g := pbGraph s!"convt1d_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] inits #[nd]
  checkOnnxDense0Ulp s!"convt1d_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh

private def testConvTranspose1D (_ : Unit) : Except String Unit := do
  -- Branch 1: s=1 (k=3 p=1)
  runConvT1DCase "s1_k3_p1" [1, 4, 8] [4, 8, 3] [1, 8, 8] true
    #[pbAttrInts "strides" #[1], pbAttrInts "pads" #[1, 1]] 40
  -- Branch 1: s=2 k=4 p=1
  runConvT1DCase "s2_k4_p1" [1, 4, 8] [4, 8, 4] [1, 8, 16] true
    #[pbAttrInts "strides" #[2], pbAttrInts "pads" #[1, 1]] 41
  -- Branch 1: s=2 k=10 p=4 (kFx = 5 <= 8)
  runConvT1DCase "s2_k10_p4" [1, 4, 8] [4, 8, 10] [1, 8, 16] true
    #[pbAttrInts "strides" #[2], pbAttrInts "pads" #[4, 4]] 42
  -- Branch 2 (H-transposed 9 <= kFx <= 16): s=1 k=10 p=4 (kFx = 10, outW = 9)
  runConvT1DCase "s1_k10_p4_htr" [1, 4, 8] [4, 8, 10] [1, 8, 9] true
    #[pbAttrInts "strides" #[1], pbAttrInts "pads" #[4, 4]] 43
  -- Branch 2 (H-transposed 9 <= kFx <= 16): s=2 k=18 p=8 (kFx = 9, outW = 16)
  runConvT1DCase "s2_k18_p8_htr" [1, 4, 8] [4, 8, 18] [1, 8, 16] true
    #[pbAttrInts "strides" #[2], pbAttrInts "pads" #[8, 8]] 44
  -- Branch 2 with trailing slice: s=2 k=17 p=8 (kFx = 9, outW = 15 < phaseW = 16)
  runConvT1DCase "s2_k17_p8_htr_slice" [1, 4, 8] [4, 8, 17] [1, 8, 15] false
    #[pbAttrInts "strides" #[2], pbAttrInts "pads" #[8, 8]] 45
  -- Branch 3 (dense stride > 2): s=4 k=8 p=2 (outW = 32)
  runConvT1DCase "s4_k8_p2" [1, 4, 8] [4, 8, 8] [1, 8, 32] true
    #[pbAttrInts "strides" #[4], pbAttrInts "pads" #[2, 2]] 46
  -- Branch 3 with trailing slice: s=4 k=7 p=2 (outW = 31 < phaseW = 32)
  runConvT1DCase "s4_k7_p2_slice" [1, 4, 8] [4, 8, 7] [1, 8, 31] true
    #[pbAttrInts "strides" #[4], pbAttrInts "pads" #[2, 2]] 47
  -- Branch 3 (dense stride 8): s=8 k=16 p=4 (outW = 32)
  runConvT1DCase "s8_k16_p4" [1, 4, 4] [4, 8, 16] [1, 8, 32] true
    #[pbAttrInts "strides" #[8], pbAttrInts "pads" #[4, 4]] 48
  -- Branch 3 (dense stride 32 direct-reshape fast path: sx % 32 == 0, qConvX = 4 > 1)
  runConvT1DCase "s32_k32_direct" [1, 4, 4] [4, 8, 32] [1, 8, 128] true
    #[pbAttrInts "strides" #[32], pbAttrInts "pads" #[0, 0]] 49

-- ============================================================================
-- 9. Multi-Op Encoder-Decoder Compositions (0 ULP on h16 & h17)
-- ============================================================================

private def testEncoderDecoderCompositions (_ : Unit) : Except String Unit := do
  -- Composition A:
  -- x:[1,4,8,8] -> Conv(3x3,p=1)->[1,8,8,8] -> InstanceNormalization -> LeakyRelu(0.2)
  -- -> MaxPool(2x2,s=2)->[1,8,4,4] -> Conv(3x3,p=1)->[1,8,4,4]
  -- -> branch1: ConvTranspose(2x2,s=2,p=0)->[1,8,8,8]
  -- -> branch2: Resize(linear, 2x2)->[1,8,8,8]
  -- -> Add(branch1, branch2)->[1,8,8,8] -> Concat(skip, merged, axis=1)->[1,16,8,8]
  -- -> Conv(1x1)->[1,8,8,8]
  let inShA := [1, 4, 8, 8]
  let outShA := [1, 8, 8, 8]
  let dInA ← dimsOfShape! "enc_dec_a" inShA
  let xA := mkSurfacePattern dInA 50 smallFp16Vals
  let initsA : Array ProtoBuilder := #[
    pbTensorFp16Raw "w1" #[8, 4, 3, 3] (mkDetFp16Words (8 * 4 * 9) 51 smallFp16Vals),
    pbTensorFp16Raw "b1" #[8] (mkDetFp16Words 8 52 smallFp16Vals),
    pbTensorFp16Raw "in_scale" #[8] (mkDetFp16Words 8 53 posFp16Vals),
    pbTensorFp16Raw "in_bias" #[8] (mkDetFp16Words 8 54 smallFp16Vals),
    pbTensorFp16Raw "w2" #[8, 8, 3, 3] (mkDetFp16Words (8 * 8 * 9) 55 smallFp16Vals),
    pbTensorFp16Raw "b2" #[8] (mkDetFp16Words 8 56 smallFp16Vals),
    pbTensorFp16Raw "w_ct" #[8, 8, 2, 2] (mkDetFp16Words (8 * 8 * 4) 57 smallFp16Vals),
    pbTensorFp16Raw "b_ct" #[8] (mkDetFp16Words 8 58 smallFp16Vals),
    pbF32BitsRawTensor "sc_2x" #[4] #[f32One, f32One, f32Two, f32Two],
    pbTensorFp16Raw "w3" #[8, 16, 1, 1] (mkDetFp16Words (8 * 16) 59 smallFp16Vals),
    pbTensorFp16Raw "b3" #[8] (mkDetFp16Words 8 60 smallFp16Vals)
  ]
  let nodesA : Array ProtoBuilder := #[
    pbNode "Conv" "c1" #["x", "w1", "b1"] #["h1"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
    pbNode "InstanceNormalization" "in1" #["h1", "in_scale", "in_bias"] #["h2"] #[pbAttrFloat "epsilon" 0.001],
    pbNode "LeakyRelu" "lr1" #["h2"] #["skip"] #[pbAttrFloat "alpha" 0.2],
    pbNode "MaxPool" "mp1" #["skip"] #["p1"] #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]],
    pbNode "Conv" "c2" #["p1", "w2", "b2"] #["bot"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
    pbNode "ConvTranspose" "ct1" #["bot", "w_ct", "b_ct"] #["up_ct"]
      #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]],
    pbNode "Resize" "rsz1" #["bot", "", "sc_2x"] #["up_lin"]
      #[pbAttrString "mode" "linear", pbAttrString "coordinate_transformation_mode" "half_pixel"],
    pbNode "Add" "add_up" #["up_ct", "up_lin"] #["up_sum"],
    pbNode "Concat" "cat1" #["skip", "up_sum"] #["cat_out"] #[pbAttrInt "axis" 1],
    pbNode "Conv" "c3" #["cat_out", "w3", "b3"] #["y"]
  ]
  let gA := pbGraph "enc_dec_a" #[pbVITyped "x" (toIntDims inShA)] #[pbVITyped "y" (toIntDims outShA)] initsA nodesA
  checkOnnxDense0Ulp "enc_dec_a" (pbWrapModel 17 gA) #[inShA] #[xA] outShA

  -- Composition B:
  -- x:[1,4,4,4] -> Conv(3x3,p=1)->[1,8,4,4] -> BatchNormalization -> PRelu([8,1,1])
  -- -> Resize(nearest, 2x2)->[1,8,8,8] -> Conv(3x3,p=1)->[1,8,8,8]
  let inShB := [1, 4, 4, 4]
  let outShB := [1, 8, 8, 8]
  let dInB ← dimsOfShape! "enc_dec_b" inShB
  let xB := mkSurfacePattern dInB 61 smallFp16Vals
  let initsB : Array ProtoBuilder := #[
    pbTensorFp16Raw "w1" #[8, 4, 3, 3] (mkDetFp16Words (8 * 4 * 9) 62 smallFp16Vals),
    pbTensorFp16Raw "b1" #[8] (mkDetFp16Words 8 63 smallFp16Vals),
    pbTensorFp16Raw "bn_scale" #[8] (mkDetFp16Words 8 64 posFp16Vals),
    pbTensorFp16Raw "bn_b" #[8] (mkDetFp16Words 8 65 smallFp16Vals),
    pbTensorFp16Raw "bn_mean" #[8] (mkDetFp16Words 8 66 smallFp16Vals),
    pbTensorFp16Raw "bn_var" #[8] (mkDetFp16Words 8 67 posFp16Vals),
    pbTensorFp16Raw "prelu_slope" #[8, 1, 1] (mkDetFp16Words 8 68 smallFp16Vals),
    pbF32BitsRawTensor "sc_2x" #[4] #[f32One, f32One, f32Two, f32Two],
    pbTensorFp16Raw "w2" #[8, 8, 3, 3] (mkDetFp16Words (8 * 8 * 9) 69 smallFp16Vals),
    pbTensorFp16Raw "b2" #[8] (mkDetFp16Words 8 70 smallFp16Vals)
  ]
  let nodesB : Array ProtoBuilder := #[
    pbNode "Conv" "c1" #["x", "w1", "b1"] #["h1"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
    pbNode "BatchNormalization" "bn1" #["h1", "bn_scale", "bn_b", "bn_mean", "bn_var"] #["h2"]
      #[pbAttrFloat "epsilon" 0.001],
    pbNode "PRelu" "pr1" #["h2", "prelu_slope"] #["h3"],
    pbNode "Resize" "rsz1" #["h3", "", "sc_2x"] #["h4"]
      #[pbAttrString "mode" "nearest", pbAttrString "coordinate_transformation_mode" "half_pixel"],
    pbNode "Conv" "c2" #["h4", "w2", "b2"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1]]
  ]
  let gB := pbGraph "enc_dec_b" #[pbVITyped "x" (toIntDims inShB)] #[pbVITyped "y" (toIntDims outShB)] initsB nodesB
  checkOnnxDense0Ulp "enc_dec_b" (pbWrapModel 17 gB) #[inShB] #[xB] outShB

-- ============================================================================
-- 10. Negative Fail-Closed Tests
-- ============================================================================

private def testNegativeFailClosed (_ : Unit) : Except String Unit := do
  let d4 ← dimsOfShape! "neg_d4" [1, 4, 4, 4]
  let x4 := mkSurfacePattern d4 80 smallFp16Vals

  -- 1. Mismatched Resize nearest: half_pixel + floor
  let sc2x := pbF32BitsRawTensor "scales" #[4] #[f32One, f32One, f32Two, f32Two]
  let gRszBad := pbGraph "neg_rsz_hp_floor" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[sc2x] #[pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "nearest",
      pbAttrString "coordinate_transformation_mode" "half_pixel",
      pbAttrString "nearest_mode" "floor"
    ]]
  expectDenseReject "neg_rsz_hp_floor" (pbWrapModel 17 gRszBad) #[x4] "Resize half_pixel + floor"

  -- 2. Swish opset 23 (requires opset >= 24)
  let gSwish23 := pbGraph "neg_swish_op23" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[] #[pbNode "Swish" "sw" #["x"] #["y"]]
  expectDenseReject "neg_swish_op23" (pbWrapModel 23 gSwish23) #[x4] "Swish opset 23"

  -- 3. Swish opset 24 with alpha = 2.0 (only 1.0 supported)
  let gSwishAlpha := pbGraph "neg_swish_alpha2" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[] #[pbNode "Swish" "sw" #["x"] #["y"] #[pbAttrFloat "alpha" 2.0]]
  expectDenseReject "neg_swish_alpha2" (pbWrapModel 24 gSwishAlpha) #[x4] "Swish alpha=2.0"

  -- 4. PRelu expanding broadcast (X:[1,1,4,4], slope:[1,4,1,1] -> would expand X)
  let d1 ← dimsOfShape! "neg_prelu_x" [1, 1, 4, 4]
  let x1 := mkSurfacePattern d1 81 smallFp16Vals
  let slopeExp := pbTensorFp16Raw "slope" #[1, 4, 1, 1] (mkDetFp16Words 4 82 smallFp16Vals)
  let gPreluBad := pbGraph "neg_prelu_expand" #[pbVITyped "x" #[1, 1, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[slopeExp] #[pbNode "PRelu" "pr" #["x", "slope"] #["y"]]
  expectDenseReject "neg_prelu_expand" (pbWrapModel 17 gPreluBad) #[x1] "PRelu expanding broadcast"

  -- 5. Non-standard ONNX op casing "PReLU" rejected (official ONNX op name is "PRelu")
  let slopeScalar := pbTensorFp16Raw "slope" #[1] #[0x3800]
  let gPreluWrongCase := pbGraph "neg_prelu_casing" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]]
    #[slopeScalar] #[pbNode "PReLU" "pr_bad" #["x", "slope"] #["y"]]
  expectDenseReject "neg_prelu_casing" (pbWrapModel 17 gPreluWrongCase) #[x4] "non-standard PReLU casing"

  -- 6. Resize non-empty F32 roi ([8]) rejected
  let nonEmptyRoi := pbF32BitsRawTensor "roi_nonempty" #[8]
    #[0, 0, 0, 0, f32One, f32One, f32One, f32One]
  let gRszRoiBad := pbGraph "neg_rsz_nonempty_roi" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[nonEmptyRoi, sc2x] #[pbNode "Resize" "rsz" #["x", "roi_nonempty", "scales"] #["y"] #[
      pbAttrString "mode" "nearest",
      pbAttrString "coordinate_transformation_mode" "half_pixel"
    ]]
  expectDenseReject "neg_rsz_nonempty_roi" (pbWrapModel 17 gRszRoiBad) #[x4] "Resize non-empty roi"

  -- 7. Resize wrong-type cubic_coeff_a (INT instead of FLOAT) and duplicate extrapolation_value
  let gRszCubicType := pbGraph "neg_rsz_cubic_type" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[sc2x] #[pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "linear",
      pbAttrInt "cubic_coeff_a" 1
    ]]
  expectDenseReject "neg_rsz_cubic_type" (pbWrapModel 17 gRszCubicType) #[x4] "Resize INT cubic_coeff_a"

  let gRszExtrapDup := pbGraph "neg_rsz_extrap_dup" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 8, 8]]
    #[sc2x] #[pbNode "Resize" "rsz" #["x", "", "scales"] #["y"] #[
      pbAttrString "mode" "linear",
      pbAttrFloat "extrapolation_value" 0.0,
      pbAttrFloat "extrapolation_value" 0.0
    ]]
  expectDenseReject "neg_rsz_extrap_dup" (pbWrapModel 17 gRszExtrapDup) #[x4] "Resize duplicate extrapolation_value"

  -- 8. ConvTranspose 2D dilations=[2, 2]
  let wCt2 := pbTensorFp16Raw "w" #[4, 8, 3, 3] (mkDetFp16Words (4 * 8 * 9) 83 smallFp16Vals)
  let gCt2Dil := pbGraph "neg_ct2d_dil2" #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 8, 8, 8]]
    #[wCt2] #[pbNode "ConvTranspose" "ct" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[2, 2]]]
  expectDenseReject "neg_ct2d_dil2" (pbWrapModel 17 gCt2Dil) #[x4] "ConvTranspose 2D dilations=2"

  -- 9. ConvTranspose 1D dilations=[2]
  let d1d ← dimsOfShape! "neg_ct1d" [1, 4, 8]
  let x1d := mkSurfacePattern d1d 84 smallFp16Vals
  let wCt1 := pbTensorFp16Raw "w" #[4, 8, 3] (mkDetFp16Words (4 * 8 * 3) 85 smallFp16Vals)
  let gCt1Dil := pbGraph "neg_ct1d_dil2" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 8, 12]]
    #[wCt1] #[pbNode "ConvTranspose" "ct1" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[2]]]
  expectDenseReject "neg_ct1d_dil2" (pbWrapModel 17 gCt1Dil) #[x1d] "ConvTranspose 1D dilations=2"

-- ============================================================================
-- Suite Entry Point
-- ============================================================================

public def runOnnxDenseTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx_dense_leaky_relu" testLeakyRelu,
    fun () => runCheck "onnx_dense_elu" testElu,
    fun () => runCheck "onnx_dense_swish" testSwish,
    fun () => runCheck "onnx_dense_abs_exp" testAbsExp,
    fun () => runCheck "onnx_dense_prelu" testPReLU,
    fun () => runCheck "onnx_dense_instance_norm" testInstanceNorm,
    fun () => runCheck "onnx_dense_instance_norm_identity_elision" testInstanceNormIdentityElision,
    fun () => runCheck "onnx_dense_resize_nearest" testResizeNearest,
    fun () => runCheck "onnx_dense_resize_nearest_extreme" testResizeNearestExtreme,
    fun () => runCheck "onnx_dense_resize_linear" testResizeLinear,
    fun () => runCheck "onnx_dense_conv_transpose_2d" testConvTranspose2D,
    fun () => runCheck "onnx_dense_conv_transpose_1d" testConvTranspose1D,
    fun () => runCheck "onnx_dense_encoder_decoder_compositions" testEncoderDecoderCompositions,
    fun () => runCheck "onnx_dense_negative_fail_closed" testNegativeFailClosed
  ]

end OnnxDenseTests
