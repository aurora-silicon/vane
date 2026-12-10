module

public import Test.Harness
import Vane.Spec.FrozenVerifiedOpWave6

open Vane.Float16
open Vane.TaskStream
open Vane.Pool
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave6
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpWave6Tests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

private def assertCloseF16 (label : String) (got : Array UInt16) (want : Array Float)
    (tol : Float := 0.05) : Except String Unit := do
  if got.size != want.size then
    throw s!"{label}: length mismatch got {got.size} != want {want.size}"
  for i in [:got.size] do
    let g := f16ToFloat got[i]!
    let w := want[i]!
    if Float.abs (g - w) > tol then
      throw s!"{label}[{i}]: got {g} (bits 0x{Nat.toDigits 16 got[i]!.toNat |> String.ofList}), want {w} (tol {tol})"

private def pbInt8Tensor (name : String) (dims : Array Int) (vals : Array Int) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for v in vals do
    let b : UInt8 := ((v.emod 256).toNat).toUInt8
    raw := raw.push b
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxInt8
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

private def pbUint8Tensor (name : String) (dims : Array Int) (vals : Array UInt8) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for b in vals do
    raw := raw.push b
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxUint8
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

public def runVerifiedOpWave6Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- 1. Registry shape, strict sorting, disjointness from Waves 1/2/3/4, 6-family partition
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6: registry has 16 sorted ops disjoint from Waves 1/2/3/4 and cleanly partitioned" (do
    if verifiedOnnxOpsWave6.size != 16 then
      throw s!"expected 16 verifiedOnnxOpsWave6, got {verifiedOnnxOpsWave6.size}"
    for i in [1:verifiedOnnxOpsWave6.size] do
      if !(verifiedOnnxOpsWave6[i - 1]! < verifiedOnnxOpsWave6[i]!) then
        throw s!"verifiedOnnxOpsWave6 not strictly sorted at {i}: '{verifiedOnnxOpsWave6[i - 1]!}' vs '{verifiedOnnxOpsWave6[i]!}'"
    for op in verifiedOnnxOpsWave6 do
      if verifiedOnnxOps.contains op then
        throw s!"Wave 6 op '{op}' overlaps with Wave 1"
      if verifiedOnnxOpsWave2.contains op then
        throw s!"Wave 6 op '{op}' overlaps with Wave 2"
      if verifiedOnnxOpsWave3.contains op then
        throw s!"Wave 6 op '{op}' overlaps with Wave 3"
      if verifiedOnnxOpsWave4.contains op then
        throw s!"Wave 6 op '{op}' overlaps with Wave 4"
      let cnt :=
        (if (parseConvOp? op).isSome then 1 else 0) +
        (if (parsePoolOp? op).isSome then 1 else 0) +
        (if (parseLinearOp? op).isSome then 1 else 0) +
        (if (parseNormOp? op).isSome then 1 else 0) +
        (if isVerifiedGatherOp op then 1 else 0) +
        (if isVerifiedDequantizeLinearOp op then 1 else 0)
      if cnt != 1 then
        throw s!"Wave 6 op '{op}' matched {cnt} Wave 6 families (expected 1)"
    for op in #["Relu", "Add", "Gelu", "Softmax", "Where", "Cast", "Reshape", "Concat", "ArgMax", "UnknownOp", ""] do
      if (parseConvOp? op).isSome || (parsePoolOp? op).isSome || (parseLinearOp? op).isSome ||
         (parseNormOp? op).isSome || isVerifiedGatherOp op || isVerifiedDequantizeLinearOp op then
        throw s!"non-Wave-6 op '{op}' unexpectedly matched Wave 6 dispatcher"
    pure ()
  ))

  -- ==========================================================================
  -- 2. Conv: 1x1 + concrete payload, 3x3 SAME_UPPER/SAME_LOWER/VALID, grouped, depthwise, dilated, 1D + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 Conv: 1x1 bias/no-bias concrete payload + HWX verify" (do
    -- X = [1, 2, 1, 2] = [[1, 2], [3, 4]], W = [2, 2, 1, 1] = [[1, 0], [1, 1]], B = [0.5, -1.0]
    -- Y[0] = 1*X[0] + 0*X[1] + 0.5 = [1.5, 2.5]; Y[1] = X[0] + X[1] - 1.0 = [3.0, 5.0]
    let gb := pbGraph "w6_conv1x1"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] #[1.0, 0.0, 1.0, 1.0],
        pbF32Tensor "b" #[2] #[0.5, -1.0]]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[pbAttrInts "kernel_shape" #[1, 1]]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2, 1, 2] #[floatToF16 1.0, floatToF16 2.0, floatToF16 3.0, floatToF16 4.0]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yCore] := evalCoreFp16Outputs low.coreGraph env
      | throw "evalCoreFp16Outputs failed for Conv 1x1"
    if yCore.shape != [1, 2, 1, 2] then throw s!"unexpected Conv 1x1 shape {yCore.shape}"
    assertCloseF16 "Conv 1x1 with bias" (tensorValWords yCore) #[1.5, 2.5, 3.0, 5.0] 0.01
    let co ← compileOnnx m { target := .h17 }
    let _ ← verifyCompiledOnnx co
    -- No-bias variant
    let gbNb := pbGraph "w6_conv1x1_nb"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] #[2.0, -1.0, 0.0, 0.5]]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"]]
    let mNb ← parseVerifiedOnnx (pbWrapModel 17 gbNb)
    let lowNb ← lowerOnnx mNb { target := .h17, noFuse := true }
    let some [yNb] := evalCoreFp16Outputs lowNb.coreGraph env
      | throw "evalCoreFp16Outputs failed for Conv 1x1 no-bias"
    assertCloseF16 "Conv 1x1 no-bias" (tensorValWords yNb) #[-1.0, 0.0, 1.5, 2.0] 0.01
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave6 Conv: SAME_UPPER / SAME_LOWER / VALID + grouped + depthwise + dilated + 1D" (do
    -- 1. SAME_UPPER vs SAME_LOWER vs VALID on 3x3 stride 2 input [1, 2, 4, 4]
    for (ap, wantH) in #[("VALID", 1), ("SAME_UPPER", 2), ("SAME_LOWER", 2)] do
      let gb := pbGraph s!"w6_conv_{ap}"
        #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, wantH, wantH]]
        #[pbF32Tensor "w" #[2, 2, 3, 3] (mkDetF32 36 0.1)]
        #[pbNode "Conv" "c0" #["x", "w"] #["y"]
          #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" ap]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let low ← lowerOnnx m { target := .h17 }
      if low.coreGraph.outputs.size != 1 then throw s!"Conv {ap}: expected 1 output"
      let co ← compileOnnx m { target := .h17 }
      let _ ← verifyCompiledOnnx co
    -- 2. Grouped Conv (group=2): [1, 4, 2, 2], W=[4, 2, 1, 1]
    let gbGrp := pbGraph "w6_conv_grp"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 2, 2]]
      #[pbF32Tensor "w" #[4, 2, 1, 1] (Array.replicate 8 1.0)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInt "group" 2]]
    let mGrp ← parseVerifiedOnnx (pbWrapModel 17 gbGrp)
    let lowGrp ← lowerOnnx mGrp { target := .h17, noFuse := true }
    let xGrp := mkF16TensorVal [1, 4, 2, 2]
      #[floatToF16 1, floatToF16 1, floatToF16 1, floatToF16 1,
        floatToF16 2, floatToF16 2, floatToF16 2, floatToF16 2,
        floatToF16 10, floatToF16 10, floatToF16 10, floatToF16 10,
        floatToF16 20, floatToF16 20, floatToF16 20, floatToF16 20]
    let some [yGrp] := evalCoreFp16Outputs lowGrp.coreGraph (fun v => if v == 0 then some xGrp else none)
      | throw "evalCoreFp16Outputs failed for grouped Conv"
    -- Group 0 sums ch 0+1 = 3.0; Group 1 sums ch 2+3 = 30.0
    assertCloseF16 "grouped Conv" (tensorValWords yGrp)
      #[3, 3, 3, 3, 3, 3, 3, 3, 30, 30, 30, 30, 30, 30, 30, 30] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx mGrp { target := .h17 })
    -- 3. Depthwise 3x3 Conv (group=C=4): [1, 4, 4, 4], W=[4, 1, 3, 3]
    let gbDw := pbGraph "w6_conv_dw"
      #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 4, 4]]
      #[pbF32Tensor "w" #[4, 1, 3, 3] (mkDetF32 36 0.1)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInt "group" 4, pbAttrInts "pads" #[1, 1, 1, 1]]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbDw)) { target := .h17 })
    -- 4. Dilated 2x2 Conv (dilations=[2,2] -> eff 3x3) concrete payload check:
    --    X = [1, 1, 3, 3] = [1..9], W = [1, 1, 2, 2] = [1, 1, 1, 1] -> picks corners 1+3+7+9 = 20.0
    let gbDil := pbGraph "w6_conv_dil"
      #[pbVI "x" #[1, 1, 3, 3]] #[pbVI "y" #[1, 1, 1, 1]]
      #[pbF32Tensor "w" #[1, 1, 2, 2] #[1.0, 1.0, 1.0, 1.0]]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[2, 2]]]
    let mDil ← parseVerifiedOnnx (pbWrapModel 17 gbDil)
    let lowDil ← lowerOnnx mDil { target := .h17, noFuse := true }
    let xDil := mkF16TensorVal [1, 1, 3, 3] (Array.ofFn (n := 9) fun i => floatToF16 (Float.ofNat (i.val + 1)))
    let some [yDil] := evalCoreFp16Outputs lowDil.coreGraph (fun v => if v == 0 then some xDil else none)
      | throw "evalCoreFp16Outputs failed for dilated Conv"
    assertCloseF16 "dilated Conv 2x2 d=2" (tensorValWords yDil) #[20.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx mDil { target := .h17 })
    -- 5. Conv1d ([1, 2, 4], W=[2, 2, 3], pads=[1, 1])
    let gb1d := pbGraph "w6_conv1d"
      #[pbVI "x" #[1, 2, 4]] #[pbVI "y" #[1, 2, 4]]
      #[pbF32Tensor "w" #[2, 2, 3] (mkDetF32 12 0.1)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInts "pads" #[1, 1]]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb1d)) { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg Conv: invalid group=0 rejected" (do
    let gb := pbGraph "w6_conv_bad_g" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] (Array.replicate 4 1.0)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInt "group" 0]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "invalid group")

  tasks := tasks.push (fun () => checkErr "wave6 neg Conv: mismatched weight channels rejected" (do
    let gb := pbGraph "w6_conv_bad_ch" #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "w" #[2, 3, 1, 1] (Array.replicate 6 1.0)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible Conv channels")

  tasks := tasks.push (fun () => checkErr "wave6 neg Conv: invalid dilations=[0,1] rejected" (do
    let gb := pbGraph "w6_conv_bad_dil" #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] (Array.replicate 4 1.0)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[0, 1]]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "dilations must be 2 positive")

  tasks := tasks.push (fun () => checkErr "wave6 neg Conv: unknown auto_pad rejected" (do
    let gb := pbGraph "w6_conv_bad_ap" #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] (Array.replicate 4 1.0)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrString "auto_pad" "BOGUS"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "unsupported auto_pad")

  -- ==========================================================================
  -- 3. ConvTranspose: strides, pads, output_padding, output_shape, groups + concrete payload + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 ConvTranspose: stride-2 concrete payload + pads/output_padding/output_shape/groups + HWX" (do
    -- 1. 2x2 kernel, stride 2, [1, 1, 2, 2] -> [1, 1, 4, 4], W = [1, 1, 2, 2] = [1, 2, 3, 4], B = [0.5]
    --    Input [[1, 2], [3, 4]] -> 2x2 block scaled by each input + 0.5
    let gb := pbGraph "w6_ct_s2"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "w" #[1, 1, 2, 2] #[1.0, 2.0, 3.0, 4.0],
        pbF32Tensor "b" #[1] #[0.5]]
      #[pbNode "ConvTranspose" "ct0" #["x", "w", "b"] #["y"] #[pbAttrInts "strides" #[2, 2]]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, allowViewOps := true, noFuse := true }
    let xVal := mkF16TensorVal [1, 1, 2, 2] #[floatToF16 1, floatToF16 2, floatToF16 3, floatToF16 4]
    let some [yCore] := evalCoreFp16Outputs low.coreGraph (fun v => if v == 0 then some xVal else none)
      | throw "evalCoreFp16Outputs failed for ConvTranspose stride-2"
    if yCore.shape != [1, 1, 4, 4] then throw s!"unexpected ConvTranspose shape {yCore.shape}"
    assertCloseF16 "ConvTranspose 2x2 s=2" (tensorValWords yCore)
      #[1.5, 2.5, 2.5, 4.5,
        3.5, 4.5, 6.5, 8.5,
        3.5, 6.5, 4.5, 8.5,
        9.5, 12.5, 12.5, 16.5] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17, allowViewOps := true })
    -- 2. pads=[1,1,1,1] + output_padding=[1,1] on 3x3 stride 2: [1, 2, 2, 2] -> out = (2-1)*2 + 3 - 2 + 1 = 4
    let gbOp := pbGraph "w6_ct_op"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 3, 3] (mkDetF32 36 0.1)]
      #[pbNode "ConvTranspose" "ct0" #["x", "w"] #["y"]
        #[pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "output_padding" #[1, 1]]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbOp)) { target := .h17, allowViewOps := true })
    -- 3. output_shape=[4, 4] + group=2
    let gbOs := pbGraph "w6_ct_os_g2"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 4, 4]]
      #[pbF32Tensor "w" #[4, 2, 3, 3] (mkDetF32 72 0.1)]
      #[pbNode "ConvTranspose" "ct0" #["x", "w"] #["y"]
        #[pbAttrInts "strides" #[2, 2], pbAttrInts "output_shape" #[4, 4], pbAttrInt "group" 2]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbOs)) { target := .h17, allowViewOps := true })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg ConvTranspose: output_padding >= stride rejected" (do
    let gb := pbGraph "w6_ct_bad_op" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 2, 2] (Array.replicate 16 1.0)]
      #[pbNode "ConvTranspose" "ct0" #["x", "w"] #["y"]
        #[pbAttrInts "strides" #[2, 2], pbAttrInts "output_padding" #[2, 0]]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := true }
  ) "invalid output_padding")

  tasks := tasks.push (fun () => checkErr "wave6 neg ConvTranspose: incompatible output_shape rejected" (do
    let gb := pbGraph "w6_ct_bad_os" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 10, 10]]
      #[pbF32Tensor "w" #[2, 2, 2, 2] (Array.replicate 16 1.0)]
      #[pbNode "ConvTranspose" "ct0" #["x", "w"] #["y"]
        #[pbAttrInts "strides" #[2, 2], pbAttrInts "output_shape" #[10, 10]]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := true }
  ) "incompatible with input")

  tasks := tasks.push (fun () => checkErr "wave6 neg ConvTranspose: stride > 1 without allowViewOps rejected" (do
    let gb := pbGraph "w6_ct_no_view" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 2, 2] (Array.replicate 16 1.0)]
      #[pbNode "ConvTranspose" "ct0" #["x", "w"] #["y"] #[pbAttrInts "strides" #[2, 2]]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := false }
  ) "allow-view-ops=true")

  -- ==========================================================================
  -- 4. MaxPool & AveragePool: pads, auto_pad, strides, count_include_pad, ceil_mode rejection + concrete payloads
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 MaxPool & AveragePool: concrete payloads, count_include_pad, auto_pad, HWX" (do
    -- X = [1, 1, 2, 2] = [[1, 3], [2, 4]]
    -- MaxPool 2x2 s=2 -> [4.0]; AveragePool 2x2 s=2 -> [2.5]
    let x4 := mkF16TensorVal [1, 1, 2, 2] #[floatToF16 1, floatToF16 3, floatToF16 2, floatToF16 4]
    let env4 : Env UInt16 := fun v => if v == 0 then some x4 else none
    let gbMax := pbGraph "w6_maxpool" #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "MaxPool" "mp0" #["x"] #["y"] #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]]]
    let mMax ← parseVerifiedOnnx (pbWrapModel 17 gbMax)
    let lowMax ← lowerOnnx mMax { target := .h17, noFuse := true }
    let some [yMax] := evalCoreFp16Outputs lowMax.coreGraph env4
      | throw "evalCoreFp16Outputs failed for MaxPool"
    assertCloseF16 "MaxPool 2x2" (tensorValWords yMax) #[4.0] 0.01
    let _ ← verifyCompiledOnnx (← compileOnnx mMax { target := .h17 })
    -- AveragePool 2x2 s=2 with pads=[0,0,0,0] -> 2.5
    let gbAvg := pbGraph "w6_avgpool" #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "AveragePool" "ap0" #["x"] #["y"] #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]]]
    let mAvg ← parseVerifiedOnnx (pbWrapModel 17 gbAvg)
    let lowAvg ← lowerOnnx mAvg { target := .h17, noFuse := true }
    let some [yAvg] := evalCoreFp16Outputs lowAvg.coreGraph env4
      | throw "evalCoreFp16Outputs failed for AveragePool"
    assertCloseF16 "AveragePool 2x2" (tensorValWords yAvg) #[2.5] 0.01
    let _ ← verifyCompiledOnnx (← compileOnnx mAvg { target := .h17 })
    -- AveragePool with pads=[1,1,1,1] count_include_pad=0 vs count_include_pad=1 on [1,1,2,2] all 4.0:
    -- 3x3 kernel s=1 pads=[1,1,1,1] -> [1,1,2,2], every window has 4 valid elements of value 4.0 (sum=16):
    --   count_include_pad=0 -> 16/4 = 4.0
    --   count_include_pad=1 -> 16/9 = 1.777...
    let xAll4 := mkF16TensorVal [1, 1, 2, 2] #[floatToF16 4, floatToF16 4, floatToF16 4, floatToF16 4]
    let envAll4 : Env UInt16 := fun v => if v == 0 then some xAll4 else none
    let gbCip0 := pbGraph "w6_avg_cip0" #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]] #[]
      #[pbNode "AveragePool" "ap0" #["x"] #["y"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1],
          pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 0]]
    let lowCip0 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbCip0)) { target := .h17, noFuse := true }
    let some [yCip0] := evalCoreFp16Outputs lowCip0.coreGraph envAll4 | throw "eval avg cip0 failed"
    assertCloseF16 "AveragePool count_include_pad=0" (tensorValWords yCip0) #[4.0, 4.0, 4.0, 4.0] 0.05
    let gbCip1 := pbGraph "w6_avg_cip1" #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]] #[]
      #[pbNode "AveragePool" "ap0" #["x"] #["y"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1],
          pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 1]]
    let lowCip1 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbCip1)) { target := .h17, noFuse := true }
    let some [yCip1] := evalCoreFp16Outputs lowCip1.coreGraph envAll4 | throw "eval avg cip1 failed"
    assertCloseF16 "AveragePool count_include_pad=1" (tensorValWords yCip1) #[1.777, 1.777, 1.777, 1.777] 0.05
    -- MaxPool with auto_pad=SAME_UPPER
    let gbSu := pbGraph "w6_max_su" #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "MaxPool" "mp0" #["x"] #["y"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" "SAME_UPPER"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbSu)) { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg MaxPool: ceil_mode=1 rejected fail-closed" (do
    let gb := pbGraph "w6_mp_ceil" #[pbVI "x" #[1, 1, 4, 4]] #[pbVI "y" #[1, 1, 2, 2]] #[]
      #[pbNode "MaxPool" "mp0" #["x"] #["y"]
        #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2], pbAttrInt "ceil_mode" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "ceil_mode != 0")

  tasks := tasks.push (fun () => checkErr "wave6 neg AveragePool: invalid kernel_shape=[0,2] rejected" (do
    let gb := pbGraph "w6_ap_badk" #[pbVI "x" #[1, 1, 4, 4]] #[pbVI "y" #[1, 1, 2, 2]] #[]
      #[pbNode "AveragePool" "ap0" #["x"] #["y"] #[pbAttrInts "kernel_shape" #[0, 2]]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "kernel_shape attribute must be 2 positive")

  -- ==========================================================================
  -- 5. GlobalAveragePool & GlobalMaxPool: exact bit parity with evalWave6GlobalPoolFp16 + HWX + negatives
  -- ==========================================================================
  for (opType, isMax, wantVals) in #[("GlobalAveragePool", false, #[2.5, 6.5]), ("GlobalMaxPool", true, #[4.0, 8.0])] do
    tasks := tasks.push (fun () => checkOk s!"wave6 {opType}: concrete FP16 bit parity + HWX verify" (do
      let gb := pbGraph s!"w6_{opType}" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 1, 1]] #[]
        #[pbNode opType "gp0" #["x"] #["y"]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let low ← lowerOnnx m { target := .h17, noFuse := true }
      let xVal := mkF16TensorVal [1, 2, 2, 2]
        #[floatToF16 1, floatToF16 2, floatToF16 3, floatToF16 4,
          floatToF16 5, floatToF16 6, floatToF16 7, floatToF16 8]
      let outTy : TensorType := { shape := #[1, 2, 1, 1], dtype := .fp16 }
      let some ySpec := evalWave6GlobalPoolFp16 isMax xVal outTy
        | throw s!"evalWave6GlobalPoolFp16 returned none for {opType}"
      let some [yCore] := evalCoreFp16Outputs low.coreGraph (fun v => if v == 0 then some xVal else none)
        | throw s!"evalCoreFp16Outputs failed for {opType}"
      if yCore.shape != [1, 2, 1, 1] || tensorValWords yCore != tensorValWords ySpec then
        throw s!"{opType} CoreIR FP16 bit mismatch vs frozen spec"
      assertCloseF16 opType (tensorValWords yCore) wantVals 0.01
      let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
      pure ()
    ))

  tasks := tasks.push (fun () => checkErr "wave6 neg GlobalAveragePool: 3D rank rejected" (do
    let gb := pbGraph "w6_gap_3d" #[pbVI "x" #[1, 2, 4]] #[pbVI "y" #[1, 2, 1]] #[]
      #[pbNode "GlobalAveragePool" "gp0" #["x"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "requires 4D")

  tasks := tasks.push (fun () => checkErr "wave6 neg GlobalMaxPool: 2D rank rejected" (do
    let gb := pbGraph "w6_gmp_2d" #[pbVI "x" #[1, 4]] #[pbVI "y" #[1, 4]] #[]
      #[pbNode "GlobalMaxPool" "gp0" #["x"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "requires 4D")

  -- ==========================================================================
  -- 6. Gemm: transB=0/1, alpha, beta, with/without C, broadcast C, concrete payload + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 Gemm: transB=1/0, alpha/beta, with/without bias, broadcast C, concrete payload + HWX" (do
    -- X = [1, 2] = [1.0, 2.0], W = [2, 2] = [[1, 3], [2, 4]] (transB=1), C = [10, 20], alpha=2.0, beta=0.5
    -- Y[0] = 2*(1*1 + 2*3) + 0.5*10 = 14 + 5 = 19.0
    -- Y[1] = 2*(1*2 + 2*4) + 0.5*20 = 20 + 10 = 30.0
    let gb := pbGraph "w6_gemm_tb1"
      #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1.0, 3.0, 2.0, 4.0],
        pbF32Tensor "c" #[2] #[10.0, 20.0]]
      #[pbNode "Gemm" "g0" #["x", "w", "c"] #["y"]
        #[pbAttrInt "transB" 1, pbAttrFloat "alpha" 2.0, pbAttrFloat "beta" 0.5]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2] #[floatToF16 1.0, floatToF16 2.0]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yCore] := evalCoreFp16Outputs low.coreGraph env
      | throw "evalCoreFp16Outputs failed for Gemm transB=1"
    assertCloseF16 "Gemm transB=1 alpha=2 beta=0.5" (tensorValWords yCore) #[19.0, 30.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
    -- transB=0, scalar broadcast C=[1] = [1.0], alpha=1.0, beta=3.0:
    -- W = [[1, 2], [3, 4]] -> X@W = [1*1+2*3, 1*2+2*4] = [7, 10], + 3*[1, 1] = [10, 13]
    let gb0 := pbGraph "w6_gemm_tb0"
      #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1.0, 2.0, 3.0, 4.0],
        pbF32Tensor "c" #[1] #[1.0]]
      #[pbNode "Gemm" "g0" #["x", "w", "c"] #["y"]
        #[pbAttrInt "transB" 0, pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 3.0]]
    let m0 ← parseVerifiedOnnx (pbWrapModel 17 gb0)
    let low0 ← lowerOnnx m0 { target := .h17, noFuse := true }
    let some [y0] := evalCoreFp16Outputs low0.coreGraph env | throw "eval Gemm transB=0 failed"
    assertCloseF16 "Gemm transB=0 broadcast C" (tensorValWords y0) #[10.0, 13.0] 0.05
    -- No bias C
    let gbNb := pbGraph "w6_gemm_nb"
      #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1.0, 2.0, 3.0, 4.0]]
      #[pbNode "Gemm" "g0" #["x", "w"] #["y"] #[pbAttrInt "transB" 0]]
    let lowNb ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbNb)) { target := .h17, noFuse := true }
    let some [yNb] := evalCoreFp16Outputs lowNb.coreGraph env | throw "eval Gemm no-C failed"
    assertCloseF16 "Gemm no-C" (tensorValWords yNb) #[7.0, 10.0] 0.05
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg Gemm: transA=1 rejected" (do
    let gb := pbGraph "w6_gemm_ta" #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1, 0, 0, 1]]
      #[pbNode "Gemm" "g0" #["x", "w"] #["y"] #[pbAttrInt "transA" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "transA=1 is not supported")

  tasks := tasks.push (fun () => checkErr "wave6 neg Gemm: K mismatch rejected" (do
    let gb := pbGraph "w6_gemm_badk" #[pbVI "x" #[1, 3]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 4] (Array.replicate 8 1.0)]
      #[pbNode "Gemm" "g0" #["x", "w"] #["y"] #[pbAttrInt "transB" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible with Cin=3")

  -- ==========================================================================
  -- 7. MatMul: 2D static, 3D dynamic, 4D batched dynamic + concrete payloads + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 MatMul: 2D static, 3D dynamic, 4D batched dynamic + concrete payload + HWX" (do
    -- 1. 2D static weight: [1, 2] @ [2, 2]
    let gb2 := pbGraph "w6_mm_2d"
      #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[2.0, -1.0, 0.5, 3.0]]
      #[pbNode "MatMul" "m0" #["x", "w"] #["y"]]
    let m2 ← parseVerifiedOnnx (pbWrapModel 17 gb2)
    let low2 ← lowerOnnx m2 { target := .h17, noFuse := true }
    let x2 := mkF16TensorVal [1, 2] #[floatToF16 2.0, floatToF16 4.0]
    let some [y2] := evalCoreFp16Outputs low2.coreGraph (fun v => if v == 0 then some x2 else none)
      | throw "evalCoreFp16Outputs failed for 2D static MatMul"
    -- [2*2 + 4*0.5, 2*(-1) + 4*3] = [6.0, 10.0]
    assertCloseF16 "MatMul 2D static" (tensorValWords y2) #[6.0, 10.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx m2 { target := .h17 })
    -- 2. 3D dynamic batched: [2, 2, 2] @ [2, 2, 2]
    let gb3 := pbGraph "w6_mm_3d"
      #[pbVI "a" #[2, 2, 2], pbVI "b" #[2, 2, 2]] #[pbVI "y" #[2, 2, 2]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    let m3 ← parseVerifiedOnnx (pbWrapModel 17 gb3)
    let low3 ← lowerOnnx m3 { target := .h17, noFuse := true }
    let a3 := mkF16TensorVal [2, 2, 2] #[floatToF16 1, floatToF16 2, floatToF16 3, floatToF16 4,
                                          floatToF16 2, floatToF16 0, floatToF16 0, floatToF16 2]
    let b3 := mkF16TensorVal [2, 2, 2] #[floatToF16 1, floatToF16 0, floatToF16 0, floatToF16 1,
                                          floatToF16 5, floatToF16 6, floatToF16 7, floatToF16 8]
    let some [y3] := evalCoreFp16Outputs low3.coreGraph (fun v => if v == 0 then some a3 else if v == 1 then some b3 else none)
      | throw "evalCoreFp16Outputs failed for 3D dynamic MatMul"
    assertCloseF16 "MatMul 3D dynamic" (tensorValWords y3) #[1, 2, 3, 4, 10, 12, 14, 16] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx m3 { target := .h17 })
    -- 3. 4D batched dynamic: [1, 2, 2, 2] @ [1, 2, 2, 2]
    let gb4 := pbGraph "w6_mm_4d"
      #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb4)) { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg MatMul: static weight K mismatch rejected" (do
    let gb := pbGraph "w6_mm_badk" #[pbVI "x" #[1, 3]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[4, 2] (Array.replicate 8 1.0)]
      #[pbNode "MatMul" "m0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible with Cin=3")

  tasks := tasks.push (fun () => checkErr "wave6 neg MatMul: dynamic rank mismatch rejected" (do
    let gb := pbGraph "w6_mm_badrank" #[pbVI "a" #[2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[2, 2, 2]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "dynamic MatMul requires matching")

  -- ==========================================================================
  -- 8. BatchNormalization: 4D affine fusion concrete payload + 3D + HWX + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 BatchNormalization: 4D concrete affine fusion + 3D + HWX verify" (do
    -- Ch 0: scale=2, B=1, mean=1, var=3, eps=1 -> invStd=0.5, y = (x-1)*1 + 1 = x
    -- Ch 1: scale=4, B=-2, mean=2, var=15, eps=1 -> invStd=0.25, y = (x-2)*1 - 2 = x - 4
    let gb := pbGraph "w6_bn4d"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbF32Tensor "sc" #[2] #[2.0, 4.0],
        pbF32Tensor "b" #[2] #[1.0, -2.0],
        pbF32Tensor "mn" #[2] #[1.0, 2.0],
        pbF32Tensor "vr" #[2] #[3.0, 15.0]]
      #[pbNode "BatchNormalization" "bn0" #["x", "sc", "b", "mn", "vr"] #["y"] #[pbAttrFloat "epsilon" 1.0]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2, 1, 2] #[floatToF16 3.0, floatToF16 5.0, floatToF16 6.0, floatToF16 10.0]
    let some [yCore] := evalCoreFp16Outputs low.coreGraph (fun v => if v == 0 then some xVal else none)
      | throw "evalCoreFp16Outputs failed for BatchNormalization 4D"
    assertCloseF16 "BatchNormalization 4D" (tensorValWords yCore) #[3.0, 5.0, 2.0, 6.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
    -- 3D BatchNormalization [1, 2, 4]
    let gb3 := pbGraph "w6_bn3d"
      #[pbVI "x" #[1, 2, 4]] #[pbVI "y" #[1, 2, 4]]
      #[pbF32Tensor "sc" #[2] #[1.0, 2.0], pbF32Tensor "b" #[2] #[0.0, 1.0],
        pbF32Tensor "mn" #[2] #[0.0, 0.0], pbF32Tensor "vr" #[2] #[1.0, 4.0]]
      #[pbNode "BatchNormalization" "bn0" #["x", "sc", "b", "mn", "vr"] #["y"] #[pbAttrFloat "epsilon" 0.0]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb3)) { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg BatchNormalization: training_mode=1 rejected" (do
    let gb := pbGraph "w6_bn_train" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[1, 1], pbF32Tensor "b" #[2] #[0, 0],
        pbF32Tensor "mn" #[2] #[0, 0], pbF32Tensor "vr" #[2] #[1, 1]]
      #[pbNode "BatchNormalization" "bn0" #["x", "sc", "b", "mn", "vr"] #["y"] #[pbAttrInt "training_mode" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "training_mode != 0")

  tasks := tasks.push (fun () => checkErr "wave6 neg BatchNormalization: mismatched param shape rejected" (do
    let gb := pbGraph "w6_bn_badp" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[3] #[1, 1, 1], pbF32Tensor "b" #[2] #[0, 0],
        pbF32Tensor "mn" #[2] #[0, 0], pbF32Tensor "vr" #[2] #[1, 1]]
      #[pbNode "BatchNormalization" "bn0" #["x", "sc", "b", "mn", "vr"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "scale")

  -- ==========================================================================
  -- 9. LayerNormalization: with/without bias, axis=-1, concrete payload + HWX + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 LayerNormalization: with/without bias concrete payload + HWX verify" (do
    -- X = [1, 1, 1, 4] = [1, 3, 5, 7], mean=4, diffs=[-3,-1,1,3], var=5, eps=4 -> std=3
    -- norm = [-1, -1/3, 1/3, 1], scale=[3,3,3,3], B=[1,1,1,1] -> [-2, 0, 2, 4]
    let gb := pbGraph "w6_ln_bias"
      #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "sc" #[4] #[3.0, 3.0, 3.0, 3.0],
        pbF32Tensor "b" #[4] #[1.0, 1.0, 1.0, 1.0]]
      #[pbNode "LayerNormalization" "ln0" #["x", "sc", "b"] #["y"] #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 4.0]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 1, 1, 4] #[floatToF16 1, floatToF16 3, floatToF16 5, floatToF16 7]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yCore] := evalCoreFp16Outputs low.coreGraph env
      | throw "evalCoreFp16Outputs failed for LayerNormalization with bias"
    assertCloseF16 "LayerNormalization with bias" (tensorValWords yCore) #[-2.0, 0.0, 2.0, 4.0] 0.15
    let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
    -- Without bias
    let gbNb := pbGraph "w6_ln_nb"
      #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "sc" #[4] #[3.0, 3.0, 3.0, 3.0]]
      #[pbNode "LayerNormalization" "ln0" #["x", "sc"] #["y"] #[pbAttrInt "axis" 3, pbAttrFloat "epsilon" 4.0]]
    let lowNb ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbNb)) { target := .h17, noFuse := true }
    let some [yNb] := evalCoreFp16Outputs lowNb.coreGraph env | throw "eval LN no-bias failed"
    assertCloseF16 "LayerNormalization no-bias" (tensorValWords yNb) #[-3.0, -1.0, 1.0, 3.0] 0.15
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg LayerNormalization: invalid axis=2 rejected" (do
    let gb := pbGraph "w6_ln_badax" #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbF32Tensor "sc" #[4] #[1, 1, 1, 1]]
      #[pbNode "LayerNormalization" "ln0" #["x", "sc"] #["y"] #[pbAttrInt "axis" 2]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "axis")

  -- ==========================================================================
  -- 10. RMSNormalization & SimplifiedLayerNormalization: concrete payloads + HWX + negatives
  -- ==========================================================================
  for opType in #["RMSNormalization", "SimplifiedLayerNormalization"] do
    tasks := tasks.push (fun () => checkOk s!"wave6 {opType}: concrete payload + HWX verify" (do
      -- X = [1, 1, 1, 4] = [3, -3, 3, -3], mean(x^2) = 9, eps = 7 -> rms = 4 -> x/4 * scale(4) = [3, -3, 3, -3]
      let gb := pbGraph s!"w6_{opType}"
        #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
        #[pbF32Tensor "sc" #[4] #[4.0, 4.0, 4.0, 4.0]]
        #[pbNode opType "rn0" #["x", "sc"] #["y"] #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 7.0]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let low ← lowerOnnx m { target := .h17, noFuse := true }
      let xVal := mkF16TensorVal [1, 1, 1, 4] #[floatToF16 3, floatToF16 (-3), floatToF16 3, floatToF16 (-3)]
      let some [yCore] := evalCoreFp16Outputs low.coreGraph (fun v => if v == 0 then some xVal else none)
        | throw s!"evalCoreFp16Outputs failed for {opType}"
      assertCloseF16 opType (tensorValWords yCore) #[3.0, -3.0, 3.0, -3.0] 0.15
      let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
      pure ()
    ))

  tasks := tasks.push (fun () => checkErr "wave6 neg RMSNormalization: scale shape mismatch rejected" (do
    let gb := pbGraph "w6_rms_badsc" #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "sc" #[3] #[1, 1, 1]]
      #[pbNode "RMSNormalization" "rn0" #["x", "sc"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible with normalized axis")

  tasks := tasks.push (fun () => checkErr "wave6 neg SimplifiedLayerNormalization: negative epsilon rejected" (do
    let gb := pbGraph "w6_sln_badeps" #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "sc" #[4] #[1, 1, 1, 1]]
      #[pbNode "SimplifiedLayerNormalization" "rn0" #["x", "sc"] #["y"] #[pbAttrFloat "epsilon" (-1.0)]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "invalid epsilon")

  -- ==========================================================================
  -- 11. InstanceNormalization & GroupNormalization: concrete payloads + spatialNorm spec parity + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 InstanceNormalization: concrete payload + HWX verify" (do
    -- X = [1, 2, 2, 2]:
    --   ch0 = [1, 3, 5, 7] (mean=4, var=5, eps=4 -> std=3) * scale(3) + B(1) = [-2, 0, 2, 4]
    --   ch1 = [2, 2, 6, 6] (mean=4, var=4, eps=4 -> std=sqrt(8)=2.828) * scale(1) + B(0) = [-0.707, -0.707, 0.707, 0.707]
    let gb := pbGraph "w6_in"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[3.0, 1.0], pbF32Tensor "b" #[2] #[1.0, 0.0]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" 4.0]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2, 2, 2]
      #[floatToF16 1, floatToF16 3, floatToF16 5, floatToF16 7,
        floatToF16 2, floatToF16 2, floatToF16 6, floatToF16 6]
    let some [yCore] := evalCoreFp16Outputs low.coreGraph (fun v => if v == 0 then some xVal else none)
      | throw "evalCoreFp16Outputs failed for InstanceNormalization"
    assertCloseF16 "InstanceNormalization" (tensorValWords yCore)
      #[-2.0, 0.0, 2.0, 4.0, -0.707, -0.707, 0.707, 0.707] 0.15
    -- Also check bit-exact match of mkWave6SpatialNormGraph vs evalWave6SpatialNormFp16
    let ty4 : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let epsBits := floatToF16 4.0
    let some ySpec := evalWave6SpatialNormFp16 xVal epsBits ty4
      | throw "evalWave6SpatialNormFp16 returned none"
    let some [yGraph] := evalCoreFp16Outputs (mkWave6SpatialNormGraph .h17 ty4 epsBits) (fun v => if v == 0 then some xVal else none)
      | throw "mkWave6SpatialNormGraph eval failed"
    if tensorValWords yGraph != tensorValWords ySpec then
      throw "mkWave6SpatialNormGraph bit mismatch vs evalWave6SpatialNormFp16"
    let _ ← verifyCompiledOnnx (← compileOnnx m { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg InstanceNormalization: non-4D input rejected" (do
    let gb := pbGraph "w6_in_rank" #[pbVI "x" #[1, 2, 4]] #[pbVI "y" #[1, 2, 4]]
      #[pbF32Tensor "sc" #[2] #[1, 1], pbF32Tensor "b" #[2] #[0, 0]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "requires 4D")

  tasks := tasks.push (fun () => checkErr "wave6 neg InstanceNormalization: mismatched scale shape rejected" (do
    let gb := pbGraph "w6_in_badsc" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[3] #[1, 1, 1], pbF32Tensor "b" #[2] #[0, 0]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "scale shape")

  tasks := tasks.push (fun () => checkErr "wave6 neg InstanceNormalization: mismatched B shape rejected" (do
    let gb := pbGraph "w6_in_badb" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[1, 1], pbF32Tensor "b" #[3] #[0, 0, 0]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "B shape")

  tasks := tasks.push (fun () => checkErr "wave6 neg InstanceNormalization: negative epsilon rejected" (do
    let gb := pbGraph "w6_in_badeps" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[1, 1], pbF32Tensor "b" #[2] #[0, 0]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" (-1.0)]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "must be finite and >= 0")

  tasks := tasks.push (fun () => checkOk "wave6 GroupNormalization: opset-18 [G] & opset-21 [C] + G=C + concrete payload + HWX" (do
    -- X = [1, 4, 1, 2] with num_groups=2:
    --   group 0 (ch 0,1): [1, 3, 5, 7] (mean=4, var=5, eps=4 -> std=3)
    --   group 1 (ch 2,3): [0, 0, 0, 0] (mean=0, var=0, eps=4 -> norm=0)
    -- opset 21 per-channel scale=[3,3,1,1], B=[1,1,2,2] -> [-2, 0, 2, 4, 2, 2, 2, 2]
    let gb21 := pbGraph "w6_gn_21"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 4, 1, 2]]
      #[pbF32Tensor "sc" #[4] #[3.0, 3.0, 1.0, 1.0], pbF32Tensor "b" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"]
        #[pbAttrInt "num_groups" 2, pbAttrFloat "epsilon" 4.0]]
    let m21 ← parseVerifiedOnnx (pbWrapModel 21 gb21)
    let low21 ← lowerOnnx m21 { target := .h17, allowViewOps := true, noFuse := true }
    let xVal := mkF16TensorVal [1, 4, 1, 2]
      #[floatToF16 1, floatToF16 3, floatToF16 5, floatToF16 7,
        floatToF16 0, floatToF16 0, floatToF16 0, floatToF16 0]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [y21] := evalCoreFp16Outputs low21.coreGraph env
      | throw "evalCoreFp16Outputs failed for GroupNormalization [C]"
    assertCloseF16 "GroupNormalization [C]" (tensorValWords y21) #[-2.0, 0.0, 2.0, 4.0, 2.0, 2.0, 2.0, 2.0] 0.15
    let _ ← verifyCompiledOnnx (← compileOnnx m21 { target := .h17, allowViewOps := true })
    -- opset 18 per-group scale=[3, 1], B=[1, 2] -> identical output!
    let gb18 := pbGraph "w6_gn_18"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 4, 1, 2]]
      #[pbF32Tensor "sc" #[2] #[3.0, 1.0], pbF32Tensor "b" #[2] #[1.0, 2.0]]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"]
        #[pbAttrInt "num_groups" 2, pbAttrFloat "epsilon" 4.0]]
    let m18 ← parseVerifiedOnnx (pbWrapModel 18 gb18)
    let low18 ← lowerOnnx m18 { target := .h17, allowViewOps := true, noFuse := true }
    let some [y18] := evalCoreFp16Outputs low18.coreGraph env
      | throw "evalCoreFp16Outputs failed for GroupNormalization [G]"
    assertCloseF16 "GroupNormalization [G]" (tensorValWords y18) #[-2.0, 0.0, 2.0, 4.0, 2.0, 2.0, 2.0, 2.0] 0.15
    -- G=C degeneration (does not require allowViewOps)
    let gbGC := pbGraph "w6_gn_gc"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[1.0, 1.0], pbF32Tensor "b" #[2] #[0.0, 0.0]]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 gbGC)) { target := .h17, allowViewOps := false })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg GroupNormalization: C % num_groups != 0 rejected" (do
    let gb := pbGraph "w6_gn_badg" #[pbVI "x" #[1, 6, 2, 2]] #[pbVI "y" #[1, 6, 2, 2]]
      #[pbF32Tensor "sc" #[6] (Array.replicate 6 1.0), pbF32Tensor "b" #[6] (Array.replicate 6 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 4]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 21 gb)) { allowViewOps := true }
  ) "must be divisible by num_groups")

  tasks := tasks.push (fun () => checkErr "wave6 neg GroupNormalization: G != C with allowViewOps=false rejected" (do
    let gb := pbGraph "w6_gn_noview" #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 2, 2]]
      #[pbF32Tensor "sc" #[4] (Array.replicate 4 1.0), pbF32Tensor "b" #[4] (Array.replicate 4 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 21 gb)) { allowViewOps := false }
  ) "allow-view-ops=true")

  -- ==========================================================================
  -- 12. Gather: const-fold (axis 0/1/-1, negative indices) + runtime (identity, 1-run, multi-run) + bit parity + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 Gather: const-fold concrete payload (axis 0/-1 + neg idx) + runtime bit-exact + HWX" (do
    -- 1. Constant-folded Gather along axis=-1 with negative index [-1, 0]:
    --    data = [[10, 20, 30], [40, 50, 60]] [1, 1, 2, 3], idx = [-1, 0] -> [[30, 10], [60, 40]] [1, 1, 2, 2]
    let gbCf := pbGraph "w6_gather_cf"
      #[pbVI "dummy" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbF32Tensor "d" #[1, 1, 2, 3] #[10, 20, 30, 40, 50, 60],
        pbI64Tensor "idx" #[2] #[-1, 0]]
      #[pbNode "Gather" "g0" #["d", "idx"] #["y"] #[pbAttrInt "axis" (-1)]]
    let lowCf ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbCf)) { target := .h17 }
    if lowCf.summary.elidedCount < 1 then throw "expected constant Gather to be folded"
    let dummy4 := mkF16TensorVal [1, 1, 2, 2] (Array.replicate 4 f16PosZero)
    let some [yCf] := evalCoreFp16Outputs lowCf.coreGraph (fun v => if v == 0 then some dummy4 else none)
      | throw "evalCoreFp16Outputs failed for constant-folded Gather"
    assertCloseF16 "const Gather axis=-1" (tensorValWords yCf) #[30.0, 10.0, 60.0, 40.0] 0.05
    -- 2. Runtime 4D Gather along axis=1 (multi-run + negative index): [1, 4, 1, 2], idx=[-1, 0, 1] -> [1, 3, 1, 2]
    let gbRt := pbGraph "w6_gather_rt1"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 3, 1, 2]]
      #[pbI64Tensor "idx" #[3] #[-1, 0, 1]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    let mRt ← parseVerifiedOnnx (pbWrapModel 17 gbRt)
    let lowRt ← lowerOnnx mRt { target := .h17, allowViewOps := true, noFuse := true }
    let xRt := mkF16TensorVal [1, 4, 1, 2]
      #[floatToF16 1, floatToF16 2, floatToF16 3, floatToF16 4,
        floatToF16 5, floatToF16 6, floatToF16 7, floatToF16 8]
    let some ySpec := evalWave6Gather4DFp16 1 [3, 0, 1] xRt
      | throw "evalWave6Gather4DFp16 returned none"
    let some [yRt] := evalCoreFp16Outputs lowRt.coreGraph (fun v => if v == 0 then some xRt else none)
      | throw "evalCoreFp16Outputs failed for runtime Gather axis=1"
    if yRt.shape != [1, 3, 1, 2] || tensorValWords yRt != tensorValWords ySpec then
      throw "runtime Gather axis=1 bit mismatch vs frozen spec"
    assertCloseF16 "runtime Gather axis=1" (tensorValWords yRt) #[7, 8, 1, 2, 3, 4] 0.01
    let _ ← verifyCompiledOnnx (← compileOnnx mRt { target := .h17, allowViewOps := true })
    -- 3. Identity elision on axis=0 with idx=[0] (works with allowViewOps=false!)
    let gbId := pbGraph "w6_gather_id0"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbI64Tensor "idx" #[1] #[0]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["t"] #[pbAttrInt "axis" 0],
        pbNode "Relu" "r0" #["t"] #["y"]]
    let lowId ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbId)) { target := .h17, allowViewOps := false }
    if lowId.coreGraph.nodes.size != 1 then
      throw s!"expected identity Gather axis=0 to elide, got {lowId.coreGraph.nodes.size} nodes"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg Gather: out-of-range axis rejected" (do
    let gb := pbGraph "w6_gather_badax" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbI64Tensor "idx" #[1] #[0]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 4]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := true }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave6 neg Gather: out-of-range index rejected" (do
    let gb := pbGraph "w6_gather_badidx" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbI64Tensor "idx" #[1] #[2]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := true }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave6 neg Gather: non-trivial runtime Gather without allowViewOps rejected" (do
    let gb := pbGraph "w6_gather_noview" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbI64Tensor "idx" #[1] #[1]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) { allowViewOps := false }
  ) "allow-view-ops=true")

  -- ==========================================================================
  -- 13. DequantizeLinear: INT8 & UINT8, per-tensor & per-axis=0, with/without ZP + concrete payload + negatives
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 DequantizeLinear: INT8/UINT8 per-tensor & per-axis=0 concrete payload + HWX" (do
    -- 1. INT8 per-channel (axis=0) into 1x1 Conv:
    --    qW = [2, 2, 1, 1] = [[2, -4], [6, 2]], scale = [0.5, 0.25], zp = [0, 2]
    --    deqW = [[1.0, -2.0], [(6-2)*0.25=1.0, (2-2)*0.25=0.0]]
    --    X = [1, 2, 1, 2] = [[2, 4], [1, 3]] -> Y[0] = [0, -2], Y[1] = [2, 4]
    let gbI8 := pbGraph "w6_dq_i8_pc"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbInt8Tensor "qw" #[2, 2, 1, 1] #[2, -4, 6, 2],
        pbF32Tensor "sc" #[2] #[0.5, 0.25],
        pbInt8Tensor "zp" #[2] #[0, 2]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc", "zp"] #["w"] #[pbAttrInt "axis" 0],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    let mI8 ← parseVerifiedOnnx (pbWrapModel 17 gbI8)
    let lowI8 ← lowerOnnx mI8 { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2, 1, 2] #[floatToF16 2, floatToF16 4, floatToF16 1, floatToF16 3]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yI8] := evalCoreFp16Outputs lowI8.coreGraph env
      | throw "evalCoreFp16Outputs failed for DequantizeLinear INT8 per-channel + Conv"
    assertCloseF16 "DequantizeLinear INT8 per-channel + Conv" (tensorValWords yI8) #[0.0, -2.0, 2.0, 4.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx mI8 { target := .h17 })
    -- 2. UINT8 per-tensor with non-zero zp=128, scale=0.5:
    --    qW = [2, 2, 1, 1] = [[130, 126], [132, 128]] -> deqW = [[1.0, -1.0], [2.0, 0.0]]
    --    X = [[2, 4], [1, 3]] -> Y[0] = [1, 1], Y[1] = [4, 8]
    let gbU8 := pbGraph "w6_dq_u8_pt"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbUint8Tensor "qw" #[2, 2, 1, 1] #[130, 126, 132, 128],
        pbF32Tensor "sc" #[] #[0.5],
        pbUint8Tensor "zp" #[] #[128]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc", "zp"] #["w"],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    let mU8 ← parseVerifiedOnnx (pbWrapModel 17 gbU8)
    let lowU8 ← lowerOnnx mU8 { target := .h17, noFuse := true }
    let some [yU8] := evalCoreFp16Outputs lowU8.coreGraph env
      | throw "evalCoreFp16Outputs failed for DequantizeLinear UINT8 per-tensor + Conv"
    assertCloseF16 "DequantizeLinear UINT8 per-tensor + Conv" (tensorValWords yU8) #[1.0, 1.0, 4.0, 8.0] 0.05
    let _ ← verifyCompiledOnnx (← compileOnnx mU8 { target := .h17 })
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave6 neg DequantizeLinear: unsupported dtype FLOAT rejected" (do
    let gb := pbGraph "w6_dq_baddt" #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbF32Tensor "qw" #[2, 2, 1, 1] #[1, 0, 0, 1], pbF32Tensor "sc" #[] #[1.0]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc"] #["w"],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "unsupported dataType")

  tasks := tasks.push (fun () => checkErr "wave6 neg DequantizeLinear: unit plan rejects FLOAT dataType" (do
    planDequantizeLinearWave6 #[] #[2, 2, 1, 1] onnxFloat #[] 1 none
  ) "unsupported dataType")

  tasks := tasks.push (fun () => checkErr "wave6 neg DequantizeLinear: zero_point dtype mismatch rejected" (do
    let gb := pbGraph "w6_dq_badzp" #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbInt8Tensor "qw" #[2, 2, 1, 1] #[1, 0, 0, 1],
        pbF32Tensor "sc" #[] #[1.0],
        pbUint8Tensor "zp" #[] #[0]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc", "zp"] #["w"],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "x_zero_point dataType")

  tasks := tasks.push (fun () => checkErr "wave6 neg DequantizeLinear: scale shape mismatch rejected" (do
    let gb := pbGraph "w6_dq_badsc" #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbInt8Tensor "qw" #[2, 2, 1, 1] #[1, 0, 0, 1],
        pbF32Tensor "sc" #[3] #[1.0, 1.0, 1.0]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc"] #["w"] #[pbAttrInt "axis" 0],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "!= expected [2]")

  tasks := tasks.push (fun () => checkErr "wave6 neg DequantizeLinear: block_size != 0 rejected" (do
    let gb := pbGraph "w6_dq_bs" #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]]
      #[pbInt8Tensor "qw" #[2, 2, 1, 1] #[1, 0, 0, 1], pbF32Tensor "sc" #[] #[1.0]]
      #[pbNode "DequantizeLinear" "dq0" #["qw", "sc"] #["w"] #[pbAttrInt "block_size" 32],
        pbNode "Conv" "c0" #["x", "w"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "block_size=32 is not supported")

  -- ==========================================================================
  -- 14. Runtime discharge of conditional non-vacuity hypotheses, DynamicMatMul
  --     inner-K / batch-head rejections, Gather dedup + full-axis passthrough,
  --     and H16 target lowering/compilation coverage
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave6 non-vacuity hypotheses hold on real production inputs (rsqrt LUT, eps=1e-5, norm planners)" (do
    if (extractNeActOp? (.lut (.rsqrt 0.0))).isNone then
      throw "expected extractNeActOp? (.lut (.rsqrt 0.0)) = some _"
    match validateFiniteFp16ScalarWave2 1e-5 "epsilon" with
    | .error e => throw s!"expected validateFiniteFp16ScalarWave2 1e-5 to succeed, got {e}"
    | .ok _ => pure ()
    let epsAttr : Array OnnxAttribute := #[{ name := "epsilon", attrType := 1, f := 1e-5 }]
    match planBatchNormWave6 epsAttr #[1, 2, 2, 2] 5 with
    | .error e => throw s!"planBatchNormWave6 (eps=1e-5) failed: {e}"
    | .ok _ => pure ()
    match planInstanceNormWave6 epsAttr #[1, 2, 2, 2] #[2] #[2] with
    | .error e => throw s!"planInstanceNormWave6 (eps=1e-5) failed: {e}"
    | .ok _ => pure ()
    match planLayerNormWave6 epsAttr #[1, 2, 2, 2] 2 false with
    | .error e => throw s!"planLayerNormWave6 (eps=1e-5) failed: {e}"
    | .ok _ => pure ()
    match planRmsNormWave6 false epsAttr #[1, 2, 2, 2] #[2] #[true] with
    | .error e => throw s!"planRmsNormWave6 (eps=1e-5) failed: {e}"
    | .ok _ => pure ()
    match planGroupNormWave6 (#[{ name := "num_groups", attrType := 2, i := 2 }] ++ epsAttr) #[1, 4, 2, 2] #[4] #[4] true with
    | .error e => throw s!"planGroupNormWave6 (eps=1e-5) failed: {e}"
    | .ok _ => pure ()
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave6 neg DynamicMatMul: planDynamicMatMulWave6 rejects inner-K and batch/head mismatches" (do
    for (label, aSh, bSh, needle) in #[
        ("3D K mismatch [2,3,4]x[2,5,6]", #[2, 3, 4], #[2, 5, 6], "inner dimension mismatch"),
        ("3D batch mismatch [2,3,4]x[3,4,6]", #[2, 3, 4], #[3, 4, 6], "head/batch count mismatch"),
        ("4D K mismatch [1,4,8,16]x[1,4,8,8]", #[1, 4, 8, 16], #[1, 4, 8, 8], "inner dimension mismatch"),
        ("4D head mismatch [1,4,8,16]x[1,2,16,8]", #[1, 4, 8, 16], #[1, 2, 16, 8], "head count mismatch"),
        ("4D batch N!=1 [2,4,8,16]x[1,4,16,8]", #[2, 4, 8, 16], #[1, 4, 16, 8], "dynamic MatMul requires matching")
      ] do
      match planDynamicMatMulWave6 aSh bSh with
      | .ok p => throw s!"{label}: expected rejection, got .ok {p.outShape.toList}"
      | .error e =>
        if (e.splitOn needle).length < 2 then
          throw s!"{label}: expected error containing '{needle}', got '{e}'"
    -- Also verify full lowerOnnx rejects [2,3,4]x[2,5,6] and [1,4,8,16]x[1,4,8,8]
    let gb3 := pbGraph "w6_mm3_badk" #[pbVI "a" #[2, 3, 4], pbVI "b" #[2, 5, 6]] #[pbVI "y" #[2, 3, 6]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    match lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb3)) {} with
    | .ok _ => throw "lowerOnnx expected to reject 3D [2,3,4]x[2,5,6]"
    | .error e =>
      if (e.splitOn "inner dimension mismatch").length < 2 then
        throw s!"3D [2,3,4]x[2,5,6] unexpected error: {e}"
    let gb4 := pbGraph "w6_mm4_badk" #[pbVI "a" #[1, 4, 8, 16], pbVI "b" #[1, 4, 8, 8]] #[pbVI "y" #[1, 4, 8, 8]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    match lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb4)) {} with
    | .ok _ => throw "lowerOnnx expected to reject 4D [1,4,8,16]x[1,4,8,8]"
    | .error e =>
      if (e.splitOn "inner dimension mismatch").length < 2 then
        throw s!"4D [1,4,8,16]x[1,4,8,8] unexpected error: {e}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave6 Gather: buildAxisGatherRunsWave6Steps deduplicates repeated runs & passes through full-axis runs" (do
    let ty : TensorType := { shape := #[1, 3, 1, 2], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 3, 1, 2]
      #[floatToF16 1, floatToF16 2, floatToF16 3, floatToF16 4, floatToF16 5, floatToF16 6]
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    -- Runs: [(0, 3), (1, 1), (0, 3), (1, 1)] -> 0 slices for (0,3), 1 deduplicated slice for (1,1), 1 concat = 2 steps!
    let runs : Array (Nat × Nat) := #[(0, 3), (1, 1), (0, 3), (1, 1)]
    let (_, steps, _) := buildAxisGatherRunsWave6Steps 0 ty.shape ty.dtype 1 runs 8 "" 1
    if steps.size != 2 then
      throw s!"expected 2 steps (1 deduplicated slice + 1 concat), got {steps.size}"
    let g := mkWave6GatherGraph .h17 ty 1 runs 8
    let some [yGot] := evalCoreFp16Outputs g env
      | throw "evalCoreFp16Outputs failed for deduplicated+passthrough Gather"
    let some ySpec := evalWave6Gather4DFp16 1 (expandRunsList runs.toList) xVal
      | throw "evalWave6Gather4DFp16 failed"
    if yGot.shape != ySpec.shape || tensorValWords yGot != tensorValWords ySpec then
      throw "deduplicated+passthrough Gather bit mismatch vs independent spec"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave6 H16 target: Conv, Pool, Gemm, MatMul, Gather, SpatialNorm compile & verify on .h16" (do
    -- 1. Conv 2D on .h16
    let gbConv := pbGraph "w6_h16_conv"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "w" #[2, 2, 1, 1] #[1, 0, 1, 1], pbF32Tensor "b" #[2] #[0.5, -0.5]]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbConv)) { target := .h16 })
    -- 2. MaxPool, AveragePool, GlobalAveragePool, GlobalMaxPool on .h16
    for (op, attrs, outSh) in #[
        ("MaxPool", #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]], #[1, 2, 1, 1]),
        ("AveragePool", #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]], #[1, 2, 1, 1]),
        ("GlobalAveragePool", #[], #[1, 2, 1, 1]),
        ("GlobalMaxPool", #[], #[1, 2, 1, 1])
      ] do
      let gbP := pbGraph s!"w6_h16_{op}" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" outSh] #[]
        #[pbNode op "p0" #["x"] #["y"] attrs]
      let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbP)) { target := .h16 })
    -- 3. Gemm on .h16
    let gbGemm := pbGraph "w6_h16_gemm"
      #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1, 2, 3, 4], pbF32Tensor "c" #[2] #[0.5, 1.0]]
      #[pbNode "Gemm" "g0" #["x", "w", "c"] #["y"] #[pbAttrInt "transB" 1]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbGemm)) { target := .h16 })
    -- 4. MatMul (static 2D + dynamic 3D & 4D) on .h16
    let gbMmS := pbGraph "w6_h16_mms" #[pbVI "x" #[1, 2]] #[pbVI "y" #[1, 2]]
      #[pbF32Tensor "w" #[2, 2] #[1, 0, 0, 1]]
      #[pbNode "MatMul" "m0" #["x", "w"] #["y"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbMmS)) { target := .h16 })
    let gbMm3 := pbGraph "w6_h16_mm3" #[pbVI "a" #[2, 2, 2], pbVI "b" #[2, 2, 2]] #[pbVI "y" #[2, 2, 2]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbMm3)) { target := .h16 })
    let gbMm4 := pbGraph "w6_h16_mm4" #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "MatMul" "m0" #["a", "b"] #["y"]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbMm4)) { target := .h16 })
    -- 5. Gather (runtime axis=1) on .h16
    let gbG := pbGraph "w6_h16_gather" #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 3, 1, 2]]
      #[pbI64Tensor "idx" #[3] #[-1, 0, 1]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbG)) { target := .h16, allowViewOps := true })
    -- 6. SpatialNorm (InstanceNormalization & GroupNormalization) on .h16
    let gbIn := pbGraph "w6_h16_in" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "sc" #[2] #[1.0, 2.0], pbF32Tensor "b" #[2] #[0.0, 0.5]]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" 1e-5]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbIn)) { target := .h16 })
    let gbGn := pbGraph "w6_h16_gn" #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 2, 2]]
      #[pbF32Tensor "sc" #[4] #[1, 1, 1, 1], pbF32Tensor "b" #[4] #[0, 0, 0, 0]]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2, pbAttrFloat "epsilon" 1e-5]]
    let _ ← verifyCompiledOnnx (← compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 gbGn)) { target := .h16, allowViewOps := true })
    pure ()
  ))

  runTasks parallel tasks

end VerifiedOpWave6Tests
