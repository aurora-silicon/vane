module

public import Test.Harness
import Test.Onnx.Common
import Vane.Spec.FrozenE2E

open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open OnnxCommon

/-!
# Verified Audio & Signal-Processing ONNX E2E Tests (`Test.OnnxAudio`)

End-to-end 0-ULP bit-exact tests exercising real ONNX protobuf bytes →
`compileOnnxBytes` → strict `verifyHwxTasksWithFootprints ... true` →
`runUnifiedChainConcurrentOnnx` vs `evalOnnxBytesExtendedMemoized` across BOTH
`Target.h16` and `Target.h17`:

1. `Sin` & `Cos`: 4D, 3D, 2D covering `0, ±π/2, ±π, ±4π, ±8π` plus `Snake1d`
   activation pattern `x + (1/α) * Sin(α * x)^2`.
2. `Pad(mode="reflect")`: 3D `[1, C, W]` (`pL=1, pR=0` & `pL=3, pR=2`), 4D `[1, C, H, W]`
   H+W, H-only, and W-only reflect, zero-pad identity, extreme FP16 magnitudes (`40000.0`, `65504.0`, subnormals),
   plus fail-closed rejects (`pL >= W`, non-empty `constant_value`, opset 10).
3. Dilated 1D `Conv`: small general path (`win=12, k=3, d=3`), `q % 32 == 0` fast blocked path
   (`win=192, k=3, d=3`, `win=160/320, k=7, d=5`, and `ChunkM` `cin * m = 640 > 512` at `C=32, q=640`), H-transposed `9 ≤ K ≤ 16` (`k=11, d=3`),
   depthwise `group = Cin`, `auto_pad = "SAME_UPPER"` / `"VALID"`, with & without bias, plus
   fail-closed rejects (`win % d != 0`, `pL % d != 0`, `stride = 2`, `k = 17`).
4. Scalable `ConvTranspose1D`: constant-32 blocked-flatten fast path (`qConvX = 64, sx = 6` and
   `qConvX = 64, sx = 10`) plus chunked `trBackNd` / `y4Nd` (`kFx0 = 10, qConvX = 160 > 128`).
5. Multi-op ISTFTNet-style ResBlock chain:
   `ConvTranspose1d(s=6) -> Snake1d(Mul+Sin+Pow2+Mul+Add) -> Dilated Conv1d(k=7,d=3) -> Dilated Conv1d(k=11,d=5) -> Pad(reflect,[1,0]) -> Conv1d(k=7)`.
-/

namespace OnnxAudioTests

-- ============================================================================
-- Local Zero-Float Memoized Extended Spec Driver & 0-ULP Checker
-- ============================================================================

private def materializeTensorValAudio (tv : TensorVal UInt16) : TensorVal UInt16 :=
  let arr := Array.ofFn (n := shapeProd tv.shape) tv.data
  { shape := tv.shape
    data := fun idx => arr[idx.val]'(by simp [arr]) }

private def materializeEnvPrefixAudio : Nat → OnnxValEnv → OnnxValEnv
  | 0, env => env
  | n + 1, (nm, tv) :: rest => (nm, materializeTensorValAudio tv) :: materializeEnvPrefixAudio n rest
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
        materializeEnvPrefixAudio (st'.env.length - prevLen) st'.env
      else
        st'.env
    st := { st' with env := envM }
  let outs ← collectOnnxOutputs st.env g.outputs.toList
  pure outs.toArray

private def checkOnnxAudio0Ulp (label : String) (rawOnnx : ByteArray)
    (inShapes : Array (List Nat)) (inSurfs : Array (Machine.Surface UInt16))
    (outShape : List Nat)
    (opts : CompileOnnxOpts := {})
    (maxStages? : Option Nat := none) (maxTasks? : Option Nat := none) : Except String Unit := do
  if inShapes.size != inSurfs.size then
    throw s!"{label}: inShapes/inSurfs size mismatch"
  let outD ← dimsOfShape! label outShape
  let wantSurfs ← evalOnnxBytesExtendedMemoized rawOnnx inSurfs
  if wantSurfs.size != 1 then
    throw s!"{label}: expected 1 output from evalOnnxBytesExtendedMemoized, got {wantSurfs.size}"
  let want := wantSurfs[0]!
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawOnnx { opts with target := tgt }
    let nSteps := unifiedChainStepCount chain
    if nSteps == 0 then
      throw s!"{label}/{tgt.name}: empty chain (0 stages)"
    let mut totalTasks : Nat := 0
    for s in [:nSteps] do
      let some (hwx, info) := unifiedChainStepHwx? chain s
        | throw s!"{label}/{tgt.name}: missing step {s} HWX"
      let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
      totalTasks := totalTasks + fps.size
    if let some ms := maxStages? then
      if nSteps > ms then
        throw s!"{label}/{tgt.name}: stage count {nSteps} exceeds budget {ms}"
    if let some mt := maxTasks? then
      if totalTasks > mt then
        throw s!"{label}/{tgt.name}: task count {totalTasks} exceeds budget {mt}"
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

private def checkOnnxAudioCompileBudget (label : String) (rawOnnx : ByteArray)
    (maxStages : Nat) (maxTasks : Nat) (opts : CompileOnnxOpts := {}) : Except String Unit := do
  for tgt in #[Target.h16, Target.h17] do
    let chain ← compileOnnxBytes rawOnnx { opts with target := tgt }
    let nSteps := unifiedChainStepCount chain
    if nSteps == 0 || nSteps > maxStages then
      throw s!"{label}/{tgt.name}: stage count {nSteps} out of budget 1..{maxStages}"
    let mut totalTasks : Nat := 0
    for s in [:nSteps] do
      let some (hwx, info) := unifiedChainStepHwx? chain s
        | throw s!"{label}/{tgt.name}: missing step {s} HWX"
      let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
      totalTasks := totalTasks + fps.size
    if totalTasks > maxTasks then
      throw s!"{label}/{tgt.name}: task count {totalTasks} exceeds budget {maxTasks}"

private def expectAudioReject (label : String) (rawOnnx : ByteArray)
    (inSurfs : Array (Machine.Surface UInt16)) (detail : String) : Except String Unit := do
  match compileOnnxBytes rawOnnx { target := .h17 } with
  | .ok _ => throw s!"{label}: expected compileOnnxBytes to reject {detail}"
  | .error _ => pure ()
  match evalOnnxBytesExtendedMemoized rawOnnx inSurfs with
  | .ok _ => throw s!"{label}: expected evalOnnxBytesExtendedMemoized to reject {detail}"
  | .error _ => pure ()

-- ============================================================================
-- 1. Sin & Cos (4D/3D/2D across 0, ±π/2, ±π, ±4π, ±8π + Snake1d pattern)
-- ============================================================================

/-- FP16 test palette spanning `0, ±π/2, ±π, ±2π, ±4π, ±8π` and intermediate angles. -/
private def trigFp16Vals : Array UInt16 := #[
  0x0000, -- 0.0
  0x3400, -- +0.25
  0xb400, -- -0.25
  0x3c00, -- +1.0
  0xbc00, -- -1.0
  0x3e48, -- +π/2 (1.5703125)
  0xbe48, -- -π/2
  0x4248, -- +π (3.140625)
  0xc248, -- -π
  0x4648, -- +2π (6.28125)
  0xc648, -- -2π
  0x4a48, -- +4π (12.5625)
  0xca48, -- -4π
  0x4e48, -- +8π (25.125)
  0xce48, -- -8π
  0x4400  -- +4.0
]

private def testSinCos (_ : Unit) : Except String Unit := do
  let shapes : Array (String × List Nat) := #[
    ("4d", [1, 4, 2, 16]),
    ("3d", [1, 4, 16]),
    ("2d", [1, 16])
  ]
  for (tag, sh) in shapes do
    let d ← dimsOfShape! s!"trig_{tag}" sh
    let x := mkSurfacePattern d 1 trigFp16Vals
    for opName in #["Sin", "Cos"] do
      let nd := pbNode opName s!"{opName}_nd" #["x"] #["y"]
      let g := pbGraph s!"{opName}_{tag}" #[pbVITyped "x" (toIntDims sh)] #[pbVITyped "y" (toIntDims sh)] #[] #[nd]
      checkOnnxAudio0Ulp s!"{opName}_{tag}" (pbWrapModel 17 g) #[sh] #[x] sh

  -- Snake1d pattern: x + (1/α) * Sin(α * x)^2 on 3D [1, 8, 16]
  let shS := [1, 8, 16]
  let dS ← dimsOfShape! "snake1d" shS
  let xS := mkSurfacePattern dS 2 trigFp16Vals
  let alphaWords : Array UInt16 := #[0x3800, 0x3c00, 0x4000, 0x3a00, 0x3e00, 0x3400, 0x4200, 0x3c00]
  let invAlphaWords : Array UInt16 := #[0x4000, 0x3c00, 0x3800, 0x3d55, 0x3955, 0x4400, 0x3555, 0x3c00]
  let initsS : Array ProtoBuilder := #[
    pbTensorFp16Raw "alpha" #[1, 8, 1] alphaWords,
    pbTensorFp16Raw "inv_alpha" #[1, 8, 1] invAlphaWords,
    pbTensorFp16Raw "two" #[1] #[0x4000]
  ]
  let nodesS : Array ProtoBuilder := #[
    pbNode "Mul" "sn_mul1" #["x", "alpha"] #["ax"],
    pbNode "Sin" "sn_sin" #["ax"] #["sax"],
    pbNode "Pow" "sn_pow2" #["sax", "two"] #["s2"],
    pbNode "Mul" "sn_mul2" #["s2", "inv_alpha"] #["scaled"],
    pbNode "Add" "sn_add" #["x", "scaled"] #["y"]
  ]
  let gS := pbGraph "snake1d" #[pbVITyped "x" (toIntDims shS)] #[pbVITyped "y" (toIntDims shS)] initsS nodesS
  checkOnnxAudio0Ulp "snake1d" (pbWrapModel 17 gS) #[shS] #[xS] shS

  -- Negative: Sin/Cos rejected below opset 7
  let shN := [1, 4, 8]
  let dN ← dimsOfShape! "neg_trig" shN
  let xN := mkSurfacePattern dN 3 trigFp16Vals
  for opName in #["Sin", "Cos"] do
    let gBad := pbGraph s!"neg_{opName}_op6" #[pbVITyped "x" (toIntDims shN)] #[pbVITyped "y" (toIntDims shN)]
      #[] #[pbNode opName "t" #["x"] #["y"]]
    expectAudioReject s!"neg_{opName}_op6" (pbWrapModel 6 gBad) #[xN] s!"{opName} opset 6"

-- ============================================================================
-- 2. Pad(mode="reflect") (3D, 4D H+W, zero-pad, extreme FP16, fail-closed)
-- ============================================================================

private def extremeBitFp16Vals : Array UInt16 := #[
  0x0000, -- +0.0
  0x0001, -- smallest positive subnormal
  0x8001, -- smallest negative subnormal
  0x03ff, -- largest positive subnormal
  0x3c00, -- +1.0
  0xbc00, -- -1.0
  0x78e2, -- ~40000.0
  0xf8e2, -- ~-40000.0
  0x7bff, -- +65504.0 (max finite FP16)
  0xfbff  -- -65504.0 (min finite FP16)
]

private def testPadReflect (_ : Unit) : Except String Unit := do
  -- 3D [1, 4, 8] with pL=1, pR=0 -> [1, 4, 9]
  let d3 ← dimsOfShape! "pad_ref_3d" [1, 4, 8]
  let x3 := mkSurfacePattern d3 10 neNormFp16Vals
  let g3a := pbGraph "pad_ref_3d_1_0" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 9]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 1, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_3d_1_0" (pbWrapModel 17 g3a) #[[1, 4, 8]] #[x3] [1, 4, 9]

  -- 3D [1, 4, 8] with pL=3, pR=2 -> [1, 4, 13]
  let g3b := pbGraph "pad_ref_3d_3_2" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 13]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 3, 0, 0, 2]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_3d_3_2" (pbWrapModel 17 g3b) #[[1, 4, 8]] #[x3] [1, 4, 13]

  -- 3D zero-pad identity composed with Relu (zero CoreIR nodes emitted for Pad(0))
  let g3z := pbGraph "pad_ref_3d_zero_relu" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 8]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 0, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["p0"] #[pbAttrString "mode" "reflect"],
      pbNode "Relu" "r" #["p0"] #["y"]]
  checkOnnxAudio0Ulp "pad_ref_3d_zero_relu" (pbWrapModel 17 g3z) #[[1, 4, 8]] #[x3] [1, 4, 8]

  -- 4D [1, 4, 5, 6] H+W reflect (pT=2, pB=3, pL=2, pR=1 -> [1, 4, 10, 9])
  let d4 ← dimsOfShape! "pad_ref_4d" [1, 4, 5, 6]
  let x4 := mkSurfacePattern d4 11 neNormFp16Vals
  let g4hw := pbGraph "pad_ref_4d_hw" #[pbVITyped "x" #[1, 4, 5, 6]] #[pbVITyped "y" #[1, 4, 10, 9]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 2, 2, 0, 0, 3, 1]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_4d_hw" (pbWrapModel 17 g4hw) #[[1, 4, 5, 6]] #[x4] [1, 4, 10, 9]

  -- 4D H-only reflect (pT=1, pB=2, pL=0, pR=0 -> [1, 4, 8, 6])
  let g4h := pbGraph "pad_ref_4d_h" #[pbVITyped "x" #[1, 4, 5, 6]] #[pbVITyped "y" #[1, 4, 8, 6]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 2, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_4d_h" (pbWrapModel 17 g4h) #[[1, 4, 5, 6]] #[x4] [1, 4, 8, 6]

  -- 4D W-only reflect (pT=0, pB=0, pL=2, pR=1 -> [1, 4, 5, 9])
  let g4w := pbGraph "pad_ref_4d_w" #[pbVITyped "x" #[1, 4, 5, 6]] #[pbVITyped "y" #[1, 4, 5, 9]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 2, 0, 0, 0, 1]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_4d_w" (pbWrapModel 17 g4w) #[[1, 4, 5, 6]] #[x4] [1, 4, 5, 9]

  -- 4D zero-pad identity composed with Relu (trailing Pad(0), zero CoreIR nodes emitted)
  let g4z := pbGraph "pad_ref_4d_relu_zero" #[pbVITyped "x" #[1, 4, 5, 6]] #[pbVITyped "y" #[1, 4, 5, 6]]
    #[pbI64RawTensor "pads" #[8] #[0, 0, 0, 0, 0, 0, 0, 0]]
    #[pbNode "Relu" "r" #["x"] #["r0"],
      pbNode "Pad" "p" #["r0", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_4d_relu_zero" (pbWrapModel 17 g4z) #[[1, 4, 5, 6]] #[x4] [1, 4, 5, 6]

  -- Extreme FP16 magnitudes (40000.0, 65504.0, subnormals): 0-ULP bit preservation!
  let x3Ext := mkSurfacePattern d3 12 extremeBitFp16Vals
  let gExt := pbGraph "pad_ref_3d_extreme" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 13]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 3, 0, 0, 2]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "pad_ref_3d_extreme" (pbWrapModel 17 gExt) #[[1, 4, 8]] #[x3Ext] [1, 4, 13]

  -- Fail-closed rejects:
  -- (a) pL >= W ([1, 4, 8] with pL = 8)
  let gBadPL := pbGraph "neg_pad_ref_pl_ge_w" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 16]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 8, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  expectAudioReject "neg_pad_ref_pl_ge_w" (pbWrapModel 17 gBadPL) #[x3] "Pad reflect pL >= W"

  -- (b) pR >= W ([1, 4, 8] with pR = 9)
  let gBadPR := pbGraph "neg_pad_ref_pr_ge_w" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 17]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 0, 0, 0, 9]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  expectAudioReject "neg_pad_ref_pr_ge_w" (pbWrapModel 17 gBadPR) #[x3] "Pad reflect pR >= W"

  -- (c) Non-empty constant_value with mode="reflect"
  let gBadCV := pbGraph "neg_pad_ref_cv" #[pbVITyped "x" #[1, 4, 8]] #[pbVITyped "y" #[1, 4, 9]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 1, 0, 0, 0], pbTensorFp16Raw "cv" #[] #[0x3c00]]
    #[pbNode "Pad" "p" #["x", "pads", "cv"] #["y"] #[pbAttrString "mode" "reflect"]]
  expectAudioReject "neg_pad_ref_cv" (pbWrapModel 17 gBadCV) #[x3] "Pad reflect non-empty constant_value"

  -- (d) opset 10 rejected (requires opset >= 11)
  expectAudioReject "neg_pad_ref_op10" (pbWrapModel 10 g3a) #[x3] "Pad reflect opset 10"

-- ============================================================================
-- 3. Dilated 1D Conv (general, blocked-32 fast path, 9 <= K <= 16, depthwise)
-- ============================================================================

private def runDilatedConv1DCase (tag : String) (inSh wSh outSh : List Nat) (withBias : Bool)
    (attrs : Array ProtoBuilder) (seed : Nat)
    (maxStages? : Option Nat := none) (maxTasks? : Option Nat := none) : Except String Unit := do
  let cout := outSh[1]!
  let dIn ← dimsOfShape! s!"dconv1d_{tag}" inSh
  let x := mkSurfacePattern dIn seed smallFp16Vals
  let wInit := pbTensorFp16Raw "w" (toIntDims wSh) (mkDetFp16Words (shapeProd wSh) (seed + 1) smallFp16Vals)
  let inits : Array ProtoBuilder :=
    if withBias then
      #[wInit, pbTensorFp16Raw "b" #[Int.ofNat cout] (mkDetFp16Words cout (seed + 2) smallFp16Vals)]
    else
      #[wInit]
  let ins : Array String := if withBias then #["x", "w", "b"] else #["x", "w"]
  let nd := pbNode "Conv" "dc1d" ins #["y"] attrs
  let g := pbGraph s!"dconv1d_{tag}" #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] inits #[nd]
  checkOnnxAudio0Ulp s!"dconv1d_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh {} maxStages? maxTasks?

private def testDilatedConv1D (_ : Unit) : Except String Unit := do
  -- Small general path (q = 4): win=12, k=3, d=3, p=[3, 3], with & without bias
  runDilatedConv1DCase "small_w12_k3_d3_bias" [1, 4, 12] [8, 4, 3] [1, 8, 12] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]] 20
  runDilatedConv1DCase "small_w12_k3_d3_nobias" [1, 4, 12] [8, 4, 3] [1, 8, 12] false
    #[pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]] 21

  -- Fast blocked-32 path (q = 64 = 2*32): win=192, k=3, d=3, p=[3, 3]
  runDilatedConv1DCase "fast_w192_k3_d3" [1, 4, 192] [8, 4, 3] [1, 8, 192] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]] 22

  -- q = 32 (boundary) and q = 64 (blocked-32): win=160 & win=320, k=7, d=5, p=[15, 15]
  runDilatedConv1DCase "w160_k7_d5" [1, 4, 160] [8, 4, 7] [1, 8, 160] true
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[5], pbAttrInts "pads" #[15, 15]] 23
  runDilatedConv1DCase "fast_w320_k7_d5" [1, 4, 320] [8, 4, 7] [1, 8, 320] false
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[5], pbAttrInts "pads" #[15, 15]] 24

  -- H-transposed single-accumulator 9 <= K <= 16: k=11, d=3, win=24, p=[15, 15] (with & without bias)
  runDilatedConv1DCase "k11_d3_bias" [1, 4, 24] [8, 4, 11] [1, 8, 24] true
    #[pbAttrInts "kernel_shape" #[11], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[15, 15]] 25
  runDilatedConv1DCase "k11_d3_nobias" [1, 4, 24] [8, 4, 11] [1, 8, 24] false
    #[pbAttrInts "kernel_shape" #[11], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[15, 15]] 26

  -- Depthwise group = Cin: [1, 8, 18], w=[8, 1, 3], d=3, p=[3, 3], group=8
  runDilatedConv1DCase "dw_g8_k3_d3" [1, 8, 18] [8, 1, 3] [1, 8, 18] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3], pbAttrInt "group" 8] 27

  -- ChunkM runtime path (cin = 32, q = 640 => m = 20, cin * m = 640 > 512, chunkM = 16 -> chunks 16 + 4):
  -- d=2, win=1280, k=3, cout=2 exercises emitDeinterleaveBlock32ChunkM across chunk seams on h16 & h17.
  runDilatedConv1DCase "chunkm_c32_q640_k3_d2" [1, 32, 1280] [2, 32, 3] [1, 2, 1280] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[2], pbAttrInts "pads" #[2, 2]] 30

  -- auto_pad = SAME_UPPER and VALID
  runDilatedConv1DCase "same_upper_k3_d3" [1, 4, 18] [8, 4, 3] [1, 8, 18] true
    #[pbAttrInts "dilations" #[3], pbAttrString "auto_pad" "SAME_UPPER"] 28
  runDilatedConv1DCase "valid_k3_d3" [1, 4, 18] [8, 4, 3] [1, 8, 12] false
    #[pbAttrInts "dilations" #[3], pbAttrString "auto_pad" "VALID"] 29

  -- Fail-closed rejects:
  let w3 := pbTensorFp16Raw "w" #[8, 4, 3] (mkDetFp16Words (8 * 4 * 3) 31 smallFp16Vals)
  -- (a) win not divisible by d (10 % 3 != 0)
  let gBadWin := pbGraph "neg_dc_win_mod" #[pbVITyped "x" #[1, 4, 10]] #[pbVITyped "y" #[1, 8, 10]]
    #[w3] #[pbNode "Conv" "c" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]]]
  match compileOnnxBytes (pbWrapModel 17 gBadWin) { target := .h17 } with
  | .ok _ => throw "neg_dc_win_mod: expected compileOnnxBytes to reject win % d != 0"
  | .error _ => pure ()
  -- (b) stride = 2 with dilation = 3
  let d12 ← dimsOfShape! "neg_dc12" [1, 4, 12]
  let x12 := mkSurfacePattern d12 32 smallFp16Vals
  let gBadS := pbGraph "neg_dc_s2" #[pbVITyped "x" #[1, 4, 12]] #[pbVITyped "y" #[1, 8, 6]]
    #[w3] #[pbNode "Conv" "c" #["x", "w"] #["y"]
      #[pbAttrInts "dilations" #[3], pbAttrInts "strides" #[2], pbAttrInts "pads" #[3, 3]]]
  match compileOnnxBytes (pbWrapModel 17 gBadS) { target := .h17 } with
  | .ok _ => throw "neg_dc_s2: expected compileOnnxBytes to reject dilated Conv1D stride=2"
  | .error _ => pure ()
  -- (c) pL not divisible by d (pL = 2, d = 3)
  let gBadPad := pbGraph "neg_dc_pad_mod" #[pbVITyped "x" #[1, 4, 12]] #[pbVITyped "y" #[1, 8, 10]]
    #[w3] #[pbNode "Conv" "c" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[3], pbAttrInts "pads" #[2, 2]]]
  match compileOnnxBytes (pbWrapModel 17 gBadPad) { target := .h17 } with
  | .ok _ => throw "neg_dc_pad_mod: expected compileOnnxBytes to reject pL % d != 0"
  | .error _ => pure ()
  -- (d) K = 17 rejected by both compiler and spec
  let w17 := pbTensorFp16Raw "w" #[8, 4, 17] (mkDetFp16Words (8 * 4 * 17) 33 smallFp16Vals)
  let gBadK17 := pbGraph "neg_dc_k17" #[pbVITyped "x" #[1, 4, 12]] #[pbVITyped "y" #[1, 8, 12]]
    #[w17] #[pbNode "Conv" "c" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[2], pbAttrInts "pads" #[16, 16]]]
  expectAudioReject "neg_dc_k17" (pbWrapModel 17 gBadK17) #[x12] "dilated Conv1D K=17"

-- ============================================================================
-- 4. Scalable ConvTranspose1D (constant-32 blocked-flatten + chunked trBackNd)
-- ============================================================================

private def runConvT1DAudio (tag : String) (inSh wSh outSh : List Nat) (withBias : Bool)
    (attrs : Array ProtoBuilder) (seed : Nat)
    (maxStages? : Option Nat := none) (maxTasks? : Option Nat := none) : Except String Unit := do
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
  checkOnnxAudio0Ulp s!"convt1d_{tag}" (pbWrapModel 17 g) #[inSh] #[x] outSh {} maxStages? maxTasks?

private def testScalableConvTranspose1D (_ : Unit) : Except String Unit := do
  -- Constant-32 blocked-flatten fast path: qConvX = 64, sx = 6 (outW = 384)
  runConvT1DAudio "q64_s6_k12" [1, 4, 64] [4, 8, 12] [1, 8, 384] true
    #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]] 40

  -- Constant-32 blocked-flatten fast path: qConvX = 64, sx = 10 (outW = 640)
  runConvT1DAudio "q64_s10_k20" [1, 4, 64] [4, 8, 20] [1, 8, 640] true
    #[pbAttrInts "strides" #[10], pbAttrInts "pads" #[5, 5]] 41

  -- Branch 2 chunked y4Nd (9 <= kFx0 <= 16, outW = 160 > 128): sx = 1, k = 10
  runConvT1DAudio "k10_s1_w160_chunked_y4" [1, 4, 160] [4, 8, 10] [1, 8, 160] true
    #[pbAttrInts "strides" #[1], pbAttrInts "pads" #[4, 5]] 42

  -- Branch 3 chunked trBackNd + blocked-32 flatten (kFx0 = 10, qConvX = 160 > 128, sx = 3, outW = 480)
  runConvT1DAudio "k10_s3_q160_chunked_trback" [1, 4, 160] [4, 8, 30] [1, 8, 480] true
    #[pbAttrInts "strides" #[3], pbAttrInts "pads" #[13, 14]] 43

-- ============================================================================
-- 5. Multi-Op ISTFTNet-Style ResBlock Chain (0 ULP on h16 & h17)
-- ============================================================================

private def testIstftResBlockChain (_ : Unit) : Except String Unit := do
  -- x:[1,4,10]
  -- -> ConvTranspose1d(s=6, k=12, p=[3,3]) -> [1,8,60]
  -- -> Snake1d(Mul(α) + Sin + Pow(2) + Mul(1/α) + Add) -> [1,8,60]
  -- -> Dilated Conv1d(k=7, d=3, p=[9,9]) -> [1,8,60]
  -- -> Dilated Conv1d(k=11, d=5, p=[25,25]) -> [1,8,60]
  -- -> Pad(mode="reflect", pads=[0,0,1, 0,0,0]) -> [1,8,61]
  -- -> Conv1d(k=7, s=1, p=[3,2]) -> [1,4,60]
  let inSh := [1, 4, 10]
  let outSh := [1, 4, 60]
  let dIn ← dimsOfShape! "istft_resblock" inSh
  let x := mkSurfacePattern dIn 50 smallFp16Vals
  let alphaWords : Array UInt16 := #[0x3800, 0x3c00, 0x4000, 0x3a00, 0x3e00, 0x3400, 0x4200, 0x3c00]
  let invAlphaWords : Array UInt16 := #[0x4000, 0x3c00, 0x3800, 0x3d55, 0x3955, 0x4400, 0x3555, 0x3c00]
  let inits : Array ProtoBuilder := #[
    pbTensorFp16Raw "w_up" #[4, 8, 12] (mkDetFp16Words (4 * 8 * 12) 51 smallFp16Vals),
    pbTensorFp16Raw "b_up" #[8] (mkDetFp16Words 8 52 smallFp16Vals),
    pbTensorFp16Raw "alpha" #[1, 8, 1] alphaWords,
    pbTensorFp16Raw "inv_alpha" #[1, 8, 1] invAlphaWords,
    pbTensorFp16Raw "two" #[1] #[0x4000],
    pbTensorFp16Raw "w_d3" #[8, 8, 7] (mkDetFp16Words (8 * 8 * 7) 53 smallFp16Vals),
    pbTensorFp16Raw "b_d3" #[8] (mkDetFp16Words 8 54 smallFp16Vals),
    pbTensorFp16Raw "w_d5" #[8, 8, 11] (mkDetFp16Words (8 * 8 * 11) 55 smallFp16Vals),
    pbTensorFp16Raw "b_d5" #[8] (mkDetFp16Words 8 56 smallFp16Vals),
    pbI64RawTensor "ref_pads" #[6] #[0, 0, 1, 0, 0, 0],
    pbTensorFp16Raw "w_out" #[4, 8, 7] (mkDetFp16Words (4 * 8 * 7) 57 smallFp16Vals),
    pbTensorFp16Raw "b_out" #[4] (mkDetFp16Words 4 58 smallFp16Vals)
  ]
  let nodes : Array ProtoBuilder := #[
    pbNode "ConvTranspose" "up" #["x", "w_up", "b_up"] #["h0"]
      #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]],
    pbNode "Mul" "sn_m1" #["h0", "alpha"] #["sn1"],
    pbNode "Sin" "sn_sin" #["sn1"] #["sn2"],
    pbNode "Pow" "sn_p2" #["sn2", "two"] #["sn3"],
    pbNode "Mul" "sn_m2" #["sn3", "inv_alpha"] #["sn4"],
    pbNode "Add" "sn_add" #["h0", "sn4"] #["h1"],
    pbNode "Conv" "dc_k7_d3" #["h1", "w_d3", "b_d3"] #["h2"]
      #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[9, 9]],
    pbNode "Conv" "dc_k11_d5" #["h2", "w_d5", "b_d5"] #["h3"]
      #[pbAttrInts "kernel_shape" #[11], pbAttrInts "dilations" #[5], pbAttrInts "pads" #[25, 25]],
    pbNode "Pad" "ref_pad" #["h3", "ref_pads"] #["h4"]
      #[pbAttrString "mode" "reflect"],
    pbNode "Conv" "conv_post" #["h4", "w_out", "b_out"] #["y"]
      #[pbAttrInts "kernel_shape" #[7], pbAttrInts "strides" #[1], pbAttrInts "pads" #[3, 2]]
  ]
  let g := pbGraph "istft_resblock_chain"
    #[pbVITyped "x" (toIntDims inSh)] #[pbVITyped "y" (toIntDims outSh)] inits nodes
  checkOnnxAudio0Ulp "istft_resblock_chain" (pbWrapModel 17 g) #[inSh] #[x] outSh

-- ============================================================================
-- 6. C-as-W Contiguous 1D Lowering (0-ULP + Stage/Task Budget Assertions)
-- ============================================================================

private def testCasW1D (_ : Unit) : Except String Unit := do
  -- (a) C-as-W Pad(reflect) with C=32 extreme FP16/subnormals ([1,0] & [3,2]) and C=128 W=160 ([1,0])
  let dRef32 ← dimsOfShape! "casw_ref_32" [1, 32, 16]
  let xRef32 := mkSurfacePattern dRef32 60 extremeBitFp16Vals
  let gRef32a := pbGraph "casw_ref_c32_1_0" #[pbVITyped "x" #[1, 32, 16]] #[pbVITyped "y" #[1, 32, 17]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 1, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "casw_ref_c32_1_0" (pbWrapModel 17 gRef32a) #[[1, 32, 16]] #[xRef32] [1, 32, 17] {} (some 1) (some 16)

  let gRef32b := pbGraph "casw_ref_c32_3_2" #[pbVITyped "x" #[1, 32, 16]] #[pbVITyped "y" #[1, 32, 21]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 3, 0, 0, 2]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "casw_ref_c32_3_2" (pbWrapModel 17 gRef32b) #[[1, 32, 16]] #[xRef32] [1, 32, 21] {} (some 1) (some 24)

  let dRef128 ← dimsOfShape! "casw_ref_128" [1, 128, 160]
  let xRef128 := mkSurfacePattern dRef128 61 extremeBitFp16Vals
  let gRef128 := pbGraph "casw_ref_c128_w160_1_0" #[pbVITyped "x" #[1, 128, 160]] #[pbVITyped "y" #[1, 128, 161]]
    #[pbI64RawTensor "pads" #[6] #[0, 0, 1, 0, 0, 0]]
    #[pbNode "Pad" "p" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudio0Ulp "casw_ref_c128_w160_1_0" (pbWrapModel 17 gRef128) #[[1, 128, 160]] #[xRef128] [1, 128, 161] {} (some 1) (some 16)

  -- (b) C-as-W Dilated Conv1D: divisible + native win % d != 0, k=3/7/11, d=3/5, C=32/128/256, dense & depthwise
  runDilatedConv1DCase "casw_c32_w36_k3_d3" [1, 32, 36] [32, 32, 3] [1, 32, 36] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]] 62 (some 1) (some 20)

  runDilatedConv1DCase "casw_c32_w37_k7_d3_nondiv" [1, 32, 37] [32, 32, 7] [1, 32, 37] true
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[9, 9]] 63 (some 1) (some 24)

  runDilatedConv1DCase "casw_c32_w61_k7_d5_nondiv_nobias" [1, 32, 61] [32, 32, 7] [1, 32, 61] false
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[5], pbAttrInts "pads" #[15, 15]] 64 (some 1) (some 24)

  runDilatedConv1DCase "casw_c32_w37_k11_d3_nondiv" [1, 32, 37] [32, 32, 11] [1, 32, 37] true
    #[pbAttrInts "kernel_shape" #[11], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[15, 15]] 65 (some 1) (some 24)

  runDilatedConv1DCase "casw_c32_w37_k3_d3_dw_same" [1, 32, 37] [32, 1, 3] [1, 32, 37] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrString "auto_pad" "SAME_UPPER", pbAttrInt "group" 32]
    66 (some 1) (some 24)

  runDilatedConv1DCase "casw_c32_w40_k3_d3_valid_nondiv" [1, 32, 40] [32, 32, 3] [1, 32, 34] false
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrString "auto_pad" "VALID"] 67 (some 1) (some 24)

  -- Chunked output transpose (wout = 193 > 128) + non-divisible width on C=32
  runDilatedConv1DCase "casw_c32_w193_k7_d3_chunkw" [1, 32, 193] [32, 32, 7] [1, 32, 193] true
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[9, 9]] 68 (some 1) (some 28)

  -- C=128 (single-task C transpose) + non-divisible width W=37, d=3, k=7
  runDilatedConv1DCase "casw_c128_w37_k7_d3_nondiv" [1, 128, 37] [128, 128, 7] [1, 128, 37] true
    #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[9, 9]] 69 (some 1) (some 24)

  -- C=256 > 128 (chunked C transpose on both input and output) + non-divisible width W=13, d=3, k=3
  runDilatedConv1DCase "casw_c256_w13_k3_d3_chunkc" [1, 256, 13] [256, 256, 3] [1, 256, 13] true
    #[pbAttrInts "kernel_shape" #[3], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[3, 3]] 70 (some 1) (some 36)

  -- (c) C-as-W Scalable ConvTranspose1D (s > 2): C=32 & C=128, s=6 & s=10, exact & trimmed outW
  runConvT1DAudio "casw_c32_q16_s6_k12" [1, 32, 16] [32, 32, 12] [1, 32, 96] true
    #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]] 71 (some 1) (some 20)

  runConvT1DAudio "casw_c32_q16_s10_k20" [1, 32, 16] [32, 32, 20] [1, 32, 160] true
    #[pbAttrInts "strides" #[10], pbAttrInts "pads" #[5, 5]] 72 (some 1) (some 24)

  runConvT1DAudio "casw_c32_q16_s6_k11_trim" [1, 32, 16] [32, 32, 11] [1, 32, 95] true
    #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]] 73 (some 1) (some 24)

  runConvT1DAudio "casw_c128_q24_s6_k12" [1, 64, 24] [64, 128, 12] [1, 128, 144] true
    #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]] 74 (some 1) (some 28)

  -- (d) Large audio-width compile + strict HWX verify + stage/task budget checks (h16 & h17):
  --     [1, 128, 5761] dilated Conv1D (k=7, d=3, native non-divisible width): 1 stage, <= 220 tasks
  --     (compared to 12 stages / 2,042 tasks before C-as-W lowering).
  let wBigD3 := pbTensorFp16Raw "w" #[128, 128, 7] (mkDetFp16Words (128 * 128 * 7) 75 smallFp16Vals)
  let bBigD3 := pbTensorFp16Raw "b" #[128] (mkDetFp16Words 128 76 smallFp16Vals)
  let gBigD3 := pbGraph "casw_budget_c128_w5761_k7_d3"
    #[pbVITyped "x" #[1, 128, 5761]] #[pbVITyped "y" #[1, 128, 5761]] #[wBigD3, bBigD3]
    #[pbNode "Conv" "dc" #["x", "w", "b"] #["y"]
      #[pbAttrInts "kernel_shape" #[7], pbAttrInts "dilations" #[3], pbAttrInts "pads" #[9, 9]]]
  checkOnnxAudioCompileBudget "casw_budget_c128_w5761_k7_d3" (pbWrapModel 17 gBigD3) 1 220 { partitionMode := .auto }

  --     ConvTranspose1D 256->128 (s=6, k=12, W=960 -> 5760) + Pad(reflect, [1,0]) -> 5761:
  --     <= 2 stages, <= 320 tasks (compared to 6 stages / 1,003 tasks before C-as-W lowering).
  let wBigUp := pbTensorFp16Raw "w" #[256, 128, 12] (mkDetFp16Words (256 * 128 * 12) 77 smallFp16Vals)
  let bBigUp := pbTensorFp16Raw "b" #[128] (mkDetFp16Words 128 78 smallFp16Vals)
  let gBigUp := pbGraph "casw_budget_up_s6_ref"
    #[pbVITyped "x" #[1, 256, 960]] #[pbVITyped "y" #[1, 128, 5761]]
    #[wBigUp, bBigUp, pbI64RawTensor "pads" #[6] #[0, 0, 1, 0, 0, 0]]
    #[pbNode "ConvTranspose" "up" #["x", "w", "b"] #["u"] #[pbAttrInts "strides" #[6], pbAttrInts "pads" #[3, 3]],
      pbNode "Pad" "ref" #["u", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
  checkOnnxAudioCompileBudget "casw_budget_up_s6_ref" (pbWrapModel 17 gBigUp) 2 320 { partitionMode := .auto }

-- ============================================================================
-- Suite Entry Point
-- ============================================================================

public def runOnnxAudioTests (parallel : Bool := true) : IO (Array TestResult) :=
  runTasks parallel #[
    fun () => runCheck "onnx_audio_sin_cos" testSinCos,
    fun () => runCheck "onnx_audio_pad_reflect" testPadReflect,
    fun () => runCheck "onnx_audio_dilated_conv1d" testDilatedConv1D,
    fun () => runCheck "onnx_audio_scalable_conv_transpose_1d" testScalableConvTranspose1D,
    fun () => runCheck "onnx_audio_istft_resblock_chain" testIstftResBlockChain,
    fun () => runCheck "onnx_audio_casw_1d" testCasW1D
  ]

end OnnxAudioTests
