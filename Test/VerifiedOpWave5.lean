module

public import Test.Harness
import Vane.IR.Pipeline
import Vane.Spec.FrozenVerifiedOpWave5

open Vane.Float16
open Vane.TaskStream
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpWave5Tests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

private def pbAttrFloats (name : String) (vals : Array Float) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writePackedFloat32 7 vals).writeInt64 20 6

private def evalLoweredSingle (lowered : LowerResult) (inputs : Array (TensorVal UInt16)) :
    Except String (List (TensorVal UInt16)) := do
  let env : Env UInt16 := fun v => inputs[v]?
  match evalCoreFp16Outputs lowered.coreGraph env with
  | some ys => pure ys
  | none => throw "evalCoreFp16Outputs returned none"

private def evalHighPipelineSingle (m : VerifiedOnnxModel) (inputs : Array (TensorVal UInt16)) :
    Except String (List (TensorVal UInt16)) := do
  let (hg, _, _) ← decodeOnnxToHighGraph m { target := .h17, noFuse := true }
  let pipeRes ← runStandardPipeline hg { enableFusion := false, allowViewOps := true }
  let env : Env UInt16 := fun v => inputs[v]?
  match evalCoreFp16Outputs pipeRes.coreGraph env with
  | some ys => pure ys
  | none => throw "evalCoreFp16Outputs returned none"

private def assertWordsEq (ctx : String) (got want : Array UInt16) : Except String Unit := do
  if got != want then
    throw s!"{ctx}: word payload mismatch\n  got:  {got.toList.map f16ToFloat}\n  want: {want.toList.map f16ToFloat}"

private def f16Seq (n : Nat) (start : Float := 1.0) : Array UInt16 :=
  Array.ofFn (n := n) fun i => floatToF16 (start + Float.ofNat i.val)

public def runVerifiedOpWave5Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- 1. Registry integrity: 16 strictly sorted ops, disjoint from Waves 1/2/3/4
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5: registry has 16 sorted ops disjoint from Waves 1/2/3/4 and cleanly partitioned" (do
    if verifiedOnnxOpsWave5.size != 16 then
      throw s!"expected 16 verifiedOnnxOpsWave5, got {verifiedOnnxOpsWave5.size}"
    for i in [1:verifiedOnnxOpsWave5.size] do
      if !(verifiedOnnxOpsWave5[i - 1]! < verifiedOnnxOpsWave5[i]!) then
        throw s!"verifiedOnnxOpsWave5 not strictly sorted at {i}: '{verifiedOnnxOpsWave5[i - 1]!}' vs '{verifiedOnnxOpsWave5[i]!}'"
    for op in verifiedOnnxOpsWave5 do
      if verifiedOnnxOps.contains op then
        throw s!"Wave 5 op '{op}' overlaps with Wave 1"
      if verifiedOnnxOpsWave2.contains op then
        throw s!"Wave 5 op '{op}' overlaps with Wave 2"
      if verifiedOnnxOpsWave3.contains op then
        throw s!"Wave 5 op '{op}' overlaps with Wave 3"
      if verifiedOnnxOpsWave4.contains op then
        throw s!"Wave 5 op '{op}' overlaps with Wave 4"
      let cnt :=
        (if isVerifiedConstantOp op then 1 else 0) +
        (if (parseViewCoreOp? op).isSome then 1 else 0) +
        (if (parsePartitionOp? op).isSome then 1 else 0) +
        (if (parseRepPadOp? op).isSome then 1 else 0) +
        (if (parseSpatialLayoutOp? op).isSome then 1 else 0)
      if cnt != 1 then
        throw s!"Wave 5 op '{op}' matched {cnt} families (expected 1)"
    for op in #["Conv", "MatMul", "Relu", "Add", "Clip", "Equal", "Where", "Cast", "Softmax", "Gather", "UnknownOp", ""] do
      if isVerifiedConstantOp op || (parseViewCoreOp? op).isSome ||
         (parsePartitionOp? op).isSome || (parseRepPadOp? op).isSome ||
         (parseSpatialLayoutOp? op).isSome then
        throw s!"non-Wave-5 op '{op}' unexpectedly matched Wave 5 dispatcher"
    pure ()
  ))

  -- ==========================================================================
  -- 2. Constant: all 5 value_* attrs + concrete folded payloads + rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Constant: value, value_float, value_floats, value_int, value_ints concrete payloads" (do
    -- Exercises ALL 5 value_* attrs in one end-to-end graph:
    --   value (tensor [1,4,1,1]), value_float (2.0), value_int (1, used as Slice starts),
    --   value_ints ([1,4,1,1] for Reshape), value_floats ([1,1,2,2] for Upsample scales)
    let gb := pbGraph "w5_const_all"
      #[pbVI "x" #[1, 2, 2, 1]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[
        pbNode "Constant" "c_tensor" #[] #["ct"] #[pbAttrTensor "value" (pbF32Tensor "" #[1, 4, 1, 1] #[1.0, -2.0, 3.5, 0.25])],
        pbNode "Constant" "c_float" #[] #["cf"] #[pbAttrFloat "value_float" 2.0],
        pbNode "Constant" "c_int" #[] #["sl_st"] #[pbAttrInt "value_int" 1],
        pbNode "Constant" "c_int_en" #[] #["sl_en"] #[pbAttrInt "value_int" 3],
        pbNode "Constant" "c_int_ax" #[] #["sl_ax"] #[pbAttrInt "value_int" 1],
        pbNode "Constant" "c_ints" #[] #["sh"] #[pbAttrInts "value_ints" #[1, 4, 1, 1]],
        pbNode "Constant" "c_floats" #[] #["sc"] #[pbAttrFloats "value_floats" #[1.0, 1.0, 2.0, 2.0]],
        pbNode "Reshape" "rs0" #["x", "sh"] #["xr"],
        pbNode "Add" "a0" #["xr", "ct"] #["s0"],
        pbNode "Add" "a1" #["s0", "cf"] #["s1"],
        pbNode "Slice" "sl0" #["s1", "sl_st", "sl_en", "sl_ax"] #["s2"],
        pbNode "Upsample" "up0" #["s2", "sc"] #["y"] #[pbAttrString "mode" "nearest"]
      ]
    let m ← parseVerifiedOnnx (pbWrapModel 10 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xVal := mkF16TensorVal [1, 2, 2, 1] #[floatToF16 0.5, floatToF16 1.0, floatToF16 1.5, floatToF16 2.0]
    let [y] ← evalLoweredSingle low #[xVal] | throw "expected 1 output"
    if y.shape != [1, 2, 2, 2] then throw s!"unexpected Constant graph shape {y.shape}"
    -- Per-channel sums before slice: [0.5+1+2, 1-2+2, 1.5+3.5+2, 2+0.25+2] = [3.5, 1.0, 7.0, 4.25]
    -- Slice [1:3] along C -> [1.0, 7.0], then 2x2 Upsample -> [1,1,1,1, 7,7,7,7]
    let want := #[1.0, 1.0, 1.0, 1.0, 7.0, 7.0, 7.0, 7.0].map floatToF16
    assertWordsEq "Constant all 5 value_* concrete payload" (tensorValWords y) want
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: missing value_* attribute rejected" (do
    let gb := pbGraph "w5_bad_const_empty" #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "Constant" "c0" #[] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "missing supported value attribute")

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: unsupported value_string rejected" (do
    let gb := pbGraph "w5_bad_const_str" #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "Constant" "c0" #[] #["y"] #[pbAttrString "value_string" "hello"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "missing supported value attribute")

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: wrong output count rejected" (do
    let gb := pbGraph "w5_bad_const_outs" #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "Constant" "c0" #[] #["y", "y2"] #[pbAttrFloat "value_float" 1.0]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "expected 1 non-empty output")

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: multiple value_* attributes rejected" (do
    let gb := pbGraph "w5_bad_const_multi" #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "Constant" "c0" #[] #["y"] #[pbAttrFloat "value_float" 1.0, pbAttrInt "value_int" 2]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "multiple value attributes")

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: value tensor + value_int both present rejected" (do
    let gb := pbGraph "w5_bad_const_multi2" #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "Constant" "c0" #[] #["y"]
        #[pbAttrTensor "value" (pbF32Tensor "" #[1] #[1.0]), pbAttrInt "value_int" 2]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "multiple value attributes")

  tasks := tasks.push (fun () => checkErr "wave5 neg Constant: unnamed value tensor preserves output name in diagnostics" (do
    let gb := pbGraph "w5_unnamed_const_nan"
      #[pbVI "x" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[
        pbNode "Constant" "c_nan" #[] #["my_unnamed_const"]
          #[pbAttrTensor "value" (pbF32Tensor "" #[1, 1, 1, 1] #[0.0 / 0.0])],
        pbNode "Add" "a0" #["x", "my_unnamed_const"] #["y"]
      ]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "tensor 'my_unnamed_const'")

  -- ==========================================================================
  -- 3. Reshape: -1, 0 copy-dim, allowzero=1, 5D GQA, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Reshape: -1, 0 copy-dim, allowzero=1, 5D GQA concrete payload" (do
    -- Runtime -1 and 0 copy-dim with ANE-contiguous W=1: [1, 4, 2, 1] -> [0, -1, 1] -> [1, 8, 1] -> [1, 2, 4, 1]
    let gb := pbGraph "w5_reshape_rt"
      #[pbVI "x" #[1, 4, 2, 1]] #[pbVI "y" #[1, 2, 4, 1]]
      #[pbI64Tensor "s1" #[3] #[0, -1, 1], pbI64Tensor "s2" #[4] #[1, 2, 4, 1]]
      #[
        pbNode "Reshape" "r0" #["x", "s1"] #["t0"],
        pbNode "Reshape" "r1" #["t0", "s2"] #["y"] #[pbAttrInt "allowzero" 1]
      ]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xWords := f16Seq 8
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 4, 2, 1] xWords] | throw "expected 1 output"
    if y.shape != [1, 2, 4, 1] then throw s!"unexpected shape {y.shape}"
    assertWordsEq "Reshape preserves flat payload" (tensorValWords y) xWords
    -- 5D GQA reshape (planGqa5DReshape unit check)
    match planGqa5DReshape #[1, 2, 4, 8] #[1, 2, 2, 4, 8] 2 #[1, 4, 4, 8] false with
    | .ok (.sliceAndConcat outShape 2 4 8 2) =>
      if outShape != #[1, 4, 4, 8] then throw s!"unexpected 5D GQA reshape {outShape}"
      if (lowerGqa5DReshapeSteps (.sliceAndConcat outShape 2 4 8 2)).isEmpty then
        throw "expected non-empty GQA reshape steps for rep=2"
    | _ => throw "expected sliceAndConcat GQA reshape plan"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Reshape: multiple -1 rejected" (do
    planReshapeShape #[1, 4, 2, 2] #[1, -1, -1, 2] false
  ) "multiple -1")

  tasks := tasks.push (fun () => checkErr "wave5 neg Reshape: allowzero=1 with 0 dim rejected" (do
    planReshapeShape #[1, 4, 2, 2] #[1, 0, 2, 2] true
  ) "non-positive dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg Reshape: mismatched element count rejected" (do
    planReshapeShape #[1, 4, 2, 2] #[1, 3, 2, 2] false
  ) "element count")

  tasks := tasks.push (fun () => checkErr "wave5 neg Reshape: non-unit batch rejected" (do
    planReshapeShape #[1, 4, 2, 2] #[2, 2, 2, 2] false
  ) "batch dimension N must be 1")

  -- ==========================================================================
  -- 4. Flatten: axis=0, axis=1, negative axis, axis=rank, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Flatten: axis=0, axis=1, negative axis, axis=rank concrete payload" (do
    -- W=1 so Flatten [1, 2, 4, 1] -> [1, 8] is ANE-contiguous
    let gb := pbGraph "w5_flatten_rt"
      #[pbVI "x" #[1, 2, 4, 1]] #[pbVI "y" #[1, 8]] #[]
      #[pbNode "Flatten" "fl0" #["x"] #["y"] #[pbAttrInt "axis" (-3)]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xWords := f16Seq 8
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 2, 4, 1] xWords] | throw "expected 1 output"
    if y.shape != [1, 8] then throw s!"unexpected Flatten shape {y.shape}"
    assertWordsEq "Flatten negative axis payload" (tensorValWords y) xWords
    -- axis=0 and axis=rank unit checks
    let out0 ← planFlattenShape #[1, 2, 2, 2] 0
    if out0 != #[1, 8] then throw s!"axis=0 shape {out0}"
    let outR ← planFlattenShape #[1, 1, 1, 1] 4
    if outR != #[1, 1] then throw s!"axis=rank shape {outR}"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Flatten: out-of-range axis rejected" (do
    planFlattenShape #[1, 2, 2, 2] 5
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave5 neg Flatten: non-unit outer dim rejected" (do
    planFlattenShape #[1, 4, 2, 2] 2
  ) "batch dimension 4 != 1")

  -- ==========================================================================
  -- 5. Squeeze: opset <13 attr, opset >=13 input, empty axes, negative axis, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Squeeze: opset 11 attr, opset 13 input, negative axis, 4D->3D concrete payload" (do
    let xWords := f16Seq 4
    -- Opset 11 attr: [1, 4, 1, 1] -> Squeeze(axes=[2,3]) -> [1, 4]
    let gb11 := pbGraph "w5_sq11"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[1, 4]] #[]
      #[pbNode "Squeeze" "sq0" #["x"] #["y"] #[pbAttrInts "axes" #[2, 3]]]
    let m11 ← parseVerifiedOnnx (pbWrapModel 11 gb11)
    let [y11] ← evalHighPipelineSingle m11 #[mkF16TensorVal [1, 4, 1, 1] xWords] | throw "expected 1 output"
    if y11.shape != [1, 4] then throw s!"unexpected Squeeze11 shape {y11.shape}"
    assertWordsEq "Squeeze opset 11 payload" (tensorValWords y11) xWords
    -- Opset 13 input with negative axes [-2, -1]: [1, 4, 1, 1] -> [1, 4]
    let gb13 := pbGraph "w5_sq13"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[1, 4]]
      #[pbI64Tensor "ax" #[2] #[-2, -1]]
      #[pbNode "Squeeze" "sq0" #["x", "ax"] #["y"]]
    let [y13] ← evalHighPipelineSingle (← parseVerifiedOnnx (pbWrapModel 13 gb13)) #[mkF16TensorVal [1, 4, 1, 1] xWords] | throw "expected 1 output"
    if y13.shape != [1, 4] then throw s!"unexpected Squeeze13 shape {y13.shape}"
    assertWordsEq "Squeeze opset 13 neg-axis payload" (tensorValWords y13) xWords
    -- Opset 11 4D->3D Squeeze: [1, 4, 1, 2] -> [1, 4, 2]
    let x8 := f16Seq 8
    let gb3d := pbGraph "w5_sq_3d"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 4, 2]] #[]
      #[pbNode "Squeeze" "sq0" #["x"] #["y"] #[pbAttrInts "axes" #[2]]]
    let [y3d] ← evalHighPipelineSingle (← parseVerifiedOnnx (pbWrapModel 11 gb3d)) #[mkF16TensorVal [1, 4, 1, 2] x8] | throw "expected 1 output"
    if y3d.shape != [1, 4, 2] then throw s!"unexpected Squeeze 4D->3D shape {y3d.shape}"
    assertWordsEq "Squeeze 4D->3D payload" (tensorValWords y3d) x8
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Squeeze: runtime empty axes yielding N!=1 rejected" (do
    let gb := pbGraph "w5_sq_batch_ne1"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[4, 2]] #[]
      #[pbNode "Squeeze" "sq0" #["x"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 13 gb)
    decodeOnnxToHighGraph m { target := .h17, noFuse := true }
  ) "batch dimension N=4 != 1")

  tasks := tasks.push (fun () => checkErr "wave5 neg Squeeze: empty axes yielding rank 1 rejected" (do
    let gb := pbGraph "w5_sq_rank1"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[4]] #[]
      #[pbNode "Squeeze" "sq0" #["x"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 13 gb)
    decodeOnnxToHighGraph m { target := .h17, noFuse := true }
  ) "not supported")

  tasks := tasks.push (fun () => checkErr "wave5 neg Squeeze: non-unit axis rejected" (do
    planSqueezeShape #[1, 4, 2, 2] #[1]
  ) "dim 4 != 1")

  tasks := tasks.push (fun () => checkErr "wave5 neg Squeeze: duplicate axis rejected" (do
    planSqueezeShape #[1, 1, 2, 2] #[1, -3]
  ) "duplicate")

  tasks := tasks.push (fun () => checkErr "wave5 neg Squeeze: out-of-range axis rejected" (do
    planSqueezeShape #[1, 1, 2, 2] #[4]
  ) "out of range")

  -- ==========================================================================
  -- 6. Unsqueeze: opset <13 attr, opset >=13 input, negative axis, 5D GQA, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Unsqueeze: opset 11 attr, opset 13 input, negative axis, 5D GQA HWX concrete payload" (do
    let xWords := f16Seq 4
    -- Opset 11 attr: [1, 4] -> Unsqueeze(axes=[2,3]) -> [1, 4, 1, 1]
    let gb11 := pbGraph "w5_unsq11"
      #[pbVI "x" #[1, 4]] #[pbVI "y" #[1, 4, 1, 1]] #[]
      #[pbNode "Unsqueeze" "u0" #["x"] #["y"] #[pbAttrInts "axes" #[2, 3]]]
    let [y11] ← evalHighPipelineSingle (← parseVerifiedOnnx (pbWrapModel 11 gb11)) #[mkF16TensorVal [1, 4] xWords] | throw "expected 1 output"
    if y11.shape != [1, 4, 1, 1] then throw s!"unexpected Unsqueeze11 shape {y11.shape}"
    assertWordsEq "Unsqueeze opset 11 payload" (tensorValWords y11) xWords
    -- Opset 13 input with negative axes [-2, -1]: [1, 4] -> [1, 4, 1, 1]
    let gb13 := pbGraph "w5_unsq13"
      #[pbVI "x" #[1, 4]] #[pbVI "y" #[1, 4, 1, 1]]
      #[pbI64Tensor "ax" #[2] #[-2, -1]]
      #[pbNode "Unsqueeze" "u0" #["x", "ax"] #["y"]]
    let [y13] ← evalHighPipelineSingle (← parseVerifiedOnnx (pbWrapModel 13 gb13)) #[mkF16TensorVal [1, 4] xWords] | throw "expected 1 output"
    if y13.shape != [1, 4, 1, 1] then throw s!"unexpected Unsqueeze13 shape {y13.shape}"
    assertWordsEq "Unsqueeze opset 13 neg-axis payload" (tensorValWords y13) xWords
    -- 5D GQA virtual unsqueeze unit check: [1, 2, 4, 8] + axes=[2] -> virt5DGqa [1, 2, 1, 4, 8]
    match planUnsqueezeShape #[1, 2, 4, 8] #[2] with
    | .ok (.virt5DGqa sh5) => if sh5 != #[1, 2, 1, 4, 8] then throw s!"unexpected 5D GQA shape {sh5}"
    | _ => throw "expected virt5DGqa for 5D GQA unsqueeze"
    -- 5D GQA Unsqueeze -> Expand -> Reshape pipeline: [1, 2, 1, 2] -> [1, 2, 1, 1, 2] -> [1, 2, 2, 1, 2] -> [1, 4, 1, 2]
    let gbGqa := pbGraph "w5_unsq_gqa_hwx"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 4, 1, 2]]
      #[pbI64Tensor "ax" #[1] #[2], pbI64Tensor "esh" #[5] #[1, 2, 2, 1, 2], pbI64Tensor "rsh" #[4] #[1, 4, 1, 2]]
      #[pbNode "Unsqueeze" "u_gqa" #["x", "ax"] #["u5"],
        pbNode "Expand" "e_gqa" #["u5", "esh"] #["e5"],
        pbNode "Reshape" "r_gqa" #["e5", "rsh"] #["y"]]
    let mGqa ← parseVerifiedOnnx (pbWrapModel 13 gbGqa)
    let lowGqa ← lowerOnnx mGqa { target := .h17, noFuse := true }
    let [yGqa] ← evalLoweredSingle lowGqa #[mkF16TensorVal [1, 2, 1, 2] xWords] | throw "expected 1 output"
    if yGqa.shape != [1, 4, 1, 2] then throw s!"unexpected GQA output shape {yGqa.shape}"
    -- kv head 0 = [1,2] repeated twice, kv head 1 = [3,4] repeated twice -> [1,2, 1,2, 3,4, 3,4]
    assertWordsEq "5D GQA Unsqueeze->Expand->Reshape payload" (tensorValWords yGqa) (#[1.0, 2.0, 1.0, 2.0, 3.0, 4.0, 3.0, 4.0].map floatToF16)
    let co ← compileOnnx mGqa { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Unsqueeze: duplicate axis rejected" (do
    planUnsqueezeShape #[1, 4] #[2, 2]
  ) "duplicate")

  tasks := tasks.push (fun () => checkErr "wave5 neg Unsqueeze: out-of-range axis rejected" (do
    planUnsqueezeShape #[1, 4] #[5]
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave5 neg Unsqueeze: rank > 4 (non-GQA axis) rejected" (do
    planUnsqueezeShape #[1, 2, 2, 2] #[4]
  ) "is not supported")

  -- ==========================================================================
  -- 7. Transpose: explicit perm, default reverse perm, identity elision, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Transpose: explicit perm, default reverse perm, identity elision concrete payload" (do
    -- 4D [1, 2, 2, 3] -> perm [0, 1, 3, 2] -> [1, 2, 3, 2]
    let gb := pbGraph "w5_tr"
      #[pbVI "x" #[1, 2, 2, 3]] #[pbVI "y" #[1, 2, 3, 2]] #[]
      #[pbNode "Transpose" "tr0" #["x"] #["y"] #[pbAttrInts "perm" #[0, 1, 3, 2]]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let xWords := f16Seq 12
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 2, 2, 3] xWords] | throw "expected 1 output"
    if y.shape != [1, 2, 3, 2] then throw s!"unexpected Transpose shape {y.shape}"
    -- Channel 0: [[1,2,3],[4,5,6]]^T = [[1,4],[2,5],[3,6]]; Channel 1: [[7,10],[8,11],[9,12]]
    let want := #[1.0, 4.0, 2.0, 5.0, 3.0, 6.0, 7.0, 10.0, 8.0, 11.0, 9.0, 12.0].map floatToF16
    assertWordsEq "Transpose [0,1,3,2] payload" (tensorValWords y) want
    -- Identity elision (elided by CoreIR / lowerer or identity view)
    let gbId := pbGraph "w5_tr_id"
      #[pbVI "x" #[1, 2, 2, 3]] #[pbVI "y" #[1, 2, 2, 3]] #[]
      #[pbNode "Transpose" "tr0" #["x"] #["t"] #[pbAttrInts "perm" #[0, 1, 2, 3]],
        pbNode "Relu" "r0" #["t"] #["y"]]
    let lowId ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbId)) { target := .h17, noFuse := true }
    let [yId] ← evalLoweredSingle lowId #[mkF16TensorVal [1, 2, 2, 3] xWords] | throw "expected 1 output"
    assertWordsEq "Transpose identity payload" (tensorValWords yId) xWords
    -- Default reverse perm (omitted perm) via planTransposeOp + CoreIR evaluation
    let (revPerm, revSh) ← planTransposeOp #[1, 2, 3] none
    if revPerm != #[2, 1, 0] || revSh != #[3, 2, 1] then
      throw s!"unexpected default reverse perm ({revPerm}, {revSh})"
    let revG := mkWave5CoreGraph .h17 { shape := #[1, 2, 3], dtype := .fp16 }
      #[{ suffix := "", op := .transpose revPerm, inputRefs := #[0], outTy := { shape := revSh, dtype := .fp16 } }]
    let envRev : Env UInt16 := Env.set Env.empty 0 (mkF16TensorVal [1, 2, 3] (f16Seq 6))
    let some [yRev] := evalCoreFp16Outputs revG envRev | throw "evalCoreFp16Outputs reverse Transpose failed"
    -- [1,2,3] reversed to [3,2,1]: out[k,j,0] = in[0,j,k] => [1, 4, 2, 5, 3, 6]
    assertWordsEq "Transpose default reverse payload" (tensorValWords yRev) (#[1.0, 4.0, 2.0, 5.0, 3.0, 6.0].map floatToF16)
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Transpose: duplicate perm rejected" (do
    planTransposeOp #[1, 2, 2, 2] (some #[0, 1, 1, 2])
  ) "invalid permutation")

  tasks := tasks.push (fun () => checkErr "wave5 neg Transpose: out-of-range perm rejected" (do
    planTransposeOp #[1, 2, 2, 2] (some #[0, 1, 2, 5])
  ) "invalid permutation")

  tasks := tasks.push (fun () => checkErr "wave5 neg Transpose: wrong-length perm rejected" (do
    planTransposeOp #[1, 2, 2, 2] (some #[0, 1, 2])
  ) "perm must have length")

  tasks := tasks.push (fun () => checkErr "wave5 neg Transpose: negative perm rejected" (do
    planTransposeOp #[1, 2, 2, 2] (some #[0, 1, -1, 2])
  ) "invalid permutation")

  -- ==========================================================================
  -- 8. Concat: 4D, negative axis, 2D, 3D, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Concat: 4D axis=-3, H-axis, 2D/3D concrete payload" (do
    let gb := pbGraph "w5_cat"
      #[pbVI "a" #[1, 1, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 3, 2, 2]] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" (-3)]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    let aW := f16Seq 4 1.0
    let bW := f16Seq 8 10.0
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 1, 2, 2] aW, mkF16TensorVal [1, 2, 2, 2] bW] | throw "expected 1 output"
    if y.shape != [1, 3, 2, 2] then throw s!"unexpected Concat shape {y.shape}"
    assertWordsEq "Concat axis=-3 payload" (tensorValWords y) (aW ++ bW)
    -- 2D Concat axis=1 and 3D Concat axis=2
    let (ax2, sh2) ← planConcatOp #[#[1, 2], #[1, 3]] (some 1)
    if ax2 != 1 || sh2 != #[1, 5] then throw s!"unexpected 2D Concat ({ax2}, {sh2})"
    let (ax3, sh3) ← planConcatOp #[#[1, 2, 3], #[1, 2, 4]] (some (-1))
    if ax3 != 2 || sh3 != #[1, 2, 7] then throw s!"unexpected 3D Concat ({ax3}, {sh3})"
    -- 4D H-axis Concat
    let gbH := pbGraph "w5_cat_h"
      #[pbVI "a" #[1, 1, 1, 2], pbVI "b" #[1, 1, 1, 2]] #[pbVI "y" #[1, 1, 2, 2]] #[]
      #[pbNode "Concat" "cat_h" #["a", "b"] #["y"] #[pbAttrInt "axis" 2]]
    let lowH ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbH)) { target := .h17, noFuse := true }
    let [yH] ← evalLoweredSingle lowH #[mkF16TensorVal [1, 1, 1, 2] (f16Seq 2 1.0), mkF16TensorVal [1, 1, 1, 2] (f16Seq 2 3.0)] | throw "expected 1 output"
    assertWordsEq "Concat H-axis payload" (tensorValWords yH) (f16Seq 4 1.0)
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Concat: mismatched non-concat dims rejected" (do
    planConcatOp #[#[1, 2, 2, 2], #[1, 2, 3, 2]] (some 1)
  ) "mismatched non-concat dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg Concat: mismatched ranks rejected" (do
    planConcatOp #[#[1, 2, 2, 2], #[1, 2, 2]] (some 1)
  ) "rank 3 != input[0] rank 4")

  tasks := tasks.push (fun () => checkErr "wave5 neg Concat: missing axis rejected" (do
    planConcatOp #[#[1, 2, 2, 2], #[1, 2, 2, 2]] none
  ) "missing required axis")

  tasks := tasks.push (fun () => checkErr "wave5 neg Concat: < 2 inputs rejected" (do
    planConcatOp #[#[1, 2, 2, 2]] (some 1)
  ) "at least 2 inputs")

  -- ==========================================================================
  -- 9. Split: explicit attr/input, equal splits, opset 18 num_outputs, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Split: explicit attr, explicit input, equal, opset 18 uneven num_outputs concrete payload" (do
    -- Opset 11 explicit split attr [1, 3] on axis=-3 (axis 1)
    let gb11 := pbGraph "w5_sp11"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y0" #[1, 1, 2, 2], pbVI "y1" #[1, 3, 2, 2]] #[]
      #[pbNode "Split" "sp0" #["x"] #["y0", "y1"] #[pbAttrInt "axis" (-3), pbAttrInts "split" #[1, 3]]]
    let low11 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 11 gb11)) { target := .h17, noFuse := true }
    let xW := f16Seq 16
    let [y0, y1] ← evalLoweredSingle low11 #[mkF16TensorVal [1, 4, 2, 2] xW] | throw "expected 2 outputs"
    if y0.shape != [1, 1, 2, 2] || y1.shape != [1, 3, 2, 2] then throw "unexpected Split11 shapes"
    assertWordsEq "Split11 out0" (tensorValWords y0) (xW.extract 0 4)
    assertWordsEq "Split11 out1" (tensorValWords y1) (xW.extract 4 16)
    -- Opset 18 uneven num_outputs=2 on dim=5 -> [3, 2]
    let (ax18, sz18, sh18) ← planSplitOp #[1, 5, 1, 2] 1 (some 2) none 2
    if ax18 != 1 || sz18 != #[3, 2] || sh18 != #[#[1, 3, 1, 2], #[1, 2, 1, 2]] then
      throw s!"unexpected opset 18 uneven split: ({ax18}, {sz18}, {sh18})"
    -- Opset 13 explicit split input [1, 2] on runtime tensor [1, 3, 1, 2]
    let gb13 := pbGraph "w5_sp13"
      #[pbVI "x" #[1, 3, 1, 2]] #[pbVI "y0" #[1, 1, 1, 2], pbVI "y1" #[1, 2, 1, 2]]
      #[pbI64Tensor "sp" #[2] #[1, 2]]
      #[pbNode "Split" "sp0" #["x", "sp"] #["y0", "y1"] #[pbAttrInt "axis" 1]]
    let low13 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 13 gb13)) { target := .h17, noFuse := true }
    let x6 := f16Seq 6 10.0
    let [z0, z1] ← evalLoweredSingle low13 #[mkF16TensorVal [1, 3, 1, 2] x6] | throw "expected 2 outputs"
    assertWordsEq "Split13 out0 payload" (tensorValWords z0) (x6.extract 0 2)
    assertWordsEq "Split13 out1 payload" (tensorValWords z1) (x6.extract 2 6)
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Split: num_outputs mismatch rejected" (do
    planSplitOp #[1, 4, 2, 2] 1 (some 3) none 2
  ) "num_outputs")

  tasks := tasks.push (fun () => checkErr "wave5 neg Split: bad sum rejected" (do
    planSplitOp #[1, 4, 2, 2] 1 none (some #[1, 2]) 2
  ) "sum")

  tasks := tasks.push (fun () => checkErr "wave5 neg Split: non-positive split size rejected" (do
    planSplitOp #[1, 4, 2, 2] 1 none (some #[0, 4]) 2
  ) "must be >= 1")

  -- ==========================================================================
  -- 10. Slice: opset <10 attrs, opset >=10 inputs, negative bounds, steps > 1, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Slice: opset 9 attrs, opset 10+ inputs, negative/clamped bounds, steps=2 concrete payload" (do
    -- Opset 9 attrs along C: [1, 4, 1, 2] -> [1, 2, 1, 2]
    let gb9 := pbGraph "w5_sl9"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 2, 1, 2]] #[]
      #[pbNode "Slice" "sl0" #["x"] #["y"] #[pbAttrInts "starts" #[1], pbAttrInts "ends" #[3], pbAttrInts "axes" #[1]]]
    let m9 ← parseVerifiedOnnx (pbWrapModel 9 gb9)
    let low9 ← lowerOnnx m9 { target := .h17, noFuse := true }
    let xW := f16Seq 8
    let [y9] ← evalLoweredSingle low9 #[mkF16TensorVal [1, 4, 1, 2] xW] | throw "expected 1 output"
    assertWordsEq "Slice opset 9 payload" (tensorValWords y9) (xW.extract 2 6)
    -- Opset 17 inputs with negative start, clamped end, step=2 along H (axis -2): [1, 1, 6, 1] -> [1, 1, 2, 1]
    let gb17 := pbGraph "w5_sl17"
      #[pbVI "x" #[1, 1, 6, 1]] #[pbVI "y" #[1, 1, 2, 1]]
      #[pbI64Tensor "st" #[1] #[-4], pbI64Tensor "en" #[1] #[99], pbI64Tensor "ax" #[1] #[-2], pbI64Tensor "sp" #[1] #[2]]
      #[pbNode "Slice" "sl0" #["x", "st", "en", "ax", "sp"] #["y"]]
    let m17 ← parseVerifiedOnnx (pbWrapModel 17 gb17)
    let low17 ← lowerOnnx m17 { target := .h17, noFuse := true }
    let x6 := f16Seq 6
    let [y17] ← evalLoweredSingle low17 #[mkF16TensorVal [1, 1, 6, 1] x6] | throw "expected 1 output"
    -- indices 2, 4 -> values 3.0, 5.0
    assertWordsEq "Slice opset 17 neg/clamp/step=2 payload" (tensorValWords y17) #[floatToF16 3.0, floatToF16 5.0]
    let co ← compileOnnx m9 { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Slice: empty slice rejected" (do
    planSliceOp #[1, 4, 2, 2] #[2] #[2] #[1] #[1]
  ) "empty range")

  tasks := tasks.push (fun () => checkErr "wave5 neg Slice: zero step rejected" (do
    planSliceOp #[1, 4, 2, 2] #[0] #[2] #[1] #[0]
  ) "step")

  tasks := tasks.push (fun () => checkErr "wave5 neg Slice: negative step rejected" (do
    planSliceOp #[1, 4, 2, 2] #[0] #[2] #[1] #[-1]
  ) "step")

  tasks := tasks.push (fun () => checkErr "wave5 neg Slice: duplicate axis rejected" (do
    planSliceOp #[1, 4, 2, 2] #[0, 0] #[2, 2] #[1, -3] #[1, 1]
  ) "duplicate")

  -- ==========================================================================
  -- 11. Expand: 2D->4D lift + multi-axis broadcast + node naming + rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Expand: 2D->4D lift + multi-axis broadcast + node naming concrete payload" (do
    -- Multi-axis C & H broadcast (ANE-aligned): [1, 1, 1, 2] -> [1, 2, 3, 2]
    let gb := pbGraph "w5_exp"
      #[pbVI "x" #[1, 1, 1, 2]] #[pbVI "y" #[1, 2, 3, 2]]
      #[pbI64Tensor "sh" #[4] #[1, 2, 3, 2]]
      #[pbNode "Expand" "exp_node" #["x", "sh"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    -- Verify internal {lbl}_... prefix naming
    for nd in low.coreGraph.nodes do
      if !nd.name.startsWith "exp_node" then
        throw s!"expected Expand internal node name to start with 'exp_node', got '{nd.name}'"
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 1, 1, 2] #[floatToF16 3.0, floatToF16 7.0]] | throw "expected 1 output"
    if y.shape != [1, 2, 3, 2] then throw s!"unexpected Expand shape {y.shape}"
    let want := #[3.0, 7.0, 3.0, 7.0, 3.0, 7.0, 3.0, 7.0, 3.0, 7.0, 3.0, 7.0].map floatToF16
    assertWordsEq "Expand multi-axis C+H broadcast payload" (tensorValWords y) want
    -- 2D -> 4D lift: [1, 2] -> [1, 2, 1, 2] via CoreIR planner + eval
    let liftPlan ← planExpandOp #[1, 2] #[1, 2, 1, 2]
    let liftG := mkWave5CoreGraph .h17 { shape := #[1, 2], dtype := .fp16 } (lowerExpandSteps .fp16 liftPlan)
    let envLift : Env UInt16 := Env.set Env.empty 0 (mkF16TensorVal [1, 2] #[floatToF16 5.0, floatToF16 9.0])
    let some [yLift] := evalCoreFp16Outputs liftG envLift | throw "Expand 2D->4D eval failed"
    assertWordsEq "Expand 2D->4D lift payload" (tensorValWords yLift) (#[5.0, 9.0, 5.0, 9.0].map floatToF16)
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Expand: incompatible broadcast rejected" (do
    planExpandOp #[1, 2, 3, 2] #[1, 2, 4, 2]
  ) "incompatible")

  tasks := tasks.push (fun () => checkErr "wave5 neg Expand: non-positive target dim rejected" (do
    planExpandOp #[1, 2, 1, 2] #[1, 2, 0, 2]
  ) "non-positive dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg Expand: batch != 1 rejected" (do
    planExpandOp #[1, 2, 2, 2] #[2, 2, 2, 2]
  ) "batch dimension N=2 != 1")

  -- ==========================================================================
  -- 12. Tile: multi-axis repeats, all-ones elision, node naming, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Tile: multi-axis repeats, all-ones elision, node naming concrete payload" (do
    -- C & H repeats (ANE-aligned): [1, 1, 2, 2] * [1, 2, 2, 1] -> [1, 2, 4, 2]
    let gb := pbGraph "w5_tile"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 2, 4, 2]]
      #[pbI64Tensor "reps" #[4] #[1, 2, 2, 1]]
      #[pbNode "Tile" "tile_node" #["x", "reps"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let low ← lowerOnnx m { target := .h17, noFuse := true }
    for nd in low.coreGraph.nodes do
      if !nd.name.startsWith "tile_node" then
        throw s!"expected Tile node name prefix 'tile_node', got '{nd.name}'"
    let [y] ← evalLoweredSingle low #[mkF16TensorVal [1, 1, 2, 2] (f16Seq 4)] | throw "expected 1 output"
    if y.shape != [1, 2, 4, 2] then throw s!"unexpected Tile shape {y.shape}"
    let want := #[1.0, 2.0, 3.0, 4.0, 1.0, 2.0, 3.0, 4.0,
                  1.0, 2.0, 3.0, 4.0, 1.0, 2.0, 3.0, 4.0].map floatToF16
    assertWordsEq "Tile [1,2,2,1] payload" (tensorValWords y) want
    -- All-ones elision check
    let gbEl := pbGraph "w5_tile_el"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbI64Tensor "reps" #[4] #[1, 1, 1, 1]]
      #[pbNode "Tile" "t0" #["x", "reps"] #["t"], pbNode "Relu" "r0" #["t"] #["y"]]
    let lowEl ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbEl)) { target := .h17, noFuse := true }
    if lowEl.coreGraph.nodes.size != 1 then
      throw s!"expected all-ones Tile to elide, got {lowEl.coreGraph.nodes.size} nodes"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Tile: mismatched repeats length rejected" (do
    planTileOp #[1, 2, 2, 2] #[1, 2, 1]
  ) "repeats length")

  tasks := tasks.push (fun () => checkErr "wave5 neg Tile: non-positive repeat rejected" (do
    planTileOp #[1, 2, 2, 2] #[1, 0, 1, 1]
  ) "non-positive dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg Tile: batch-0 repeat > 1 rejected" (do
    planTileOp #[1, 2, 2, 2] #[2, 1, 1, 1]
  ) "N must stay 1")

  -- ==========================================================================
  -- 13. Pad: constant (non-zero!), edge, reflect, opset 10/18 axes, elision, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Pad: constant(2.5), edge, reflect, opset 18 axes, zero-pad elision, const-fold" (do
    -- Input [1, 1, 2, 2] = [[1, 2], [3, 4]]
    let x22 := mkF16TensorVal [1, 1, 2, 2] (f16Seq 4)
    -- 13a. constant mode with constant_value = 2.5, pads = [0,0,1,1, 0,0,1,1] -> [1,1,4,4]
    let gbC := pbGraph "w5_pad_const"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1], pbF32Tensor "cv" #[1] #[2.5]]
      #[pbNode "Pad" "pad_c" #["x", "pads", "cv"] #["y"] #[pbAttrString "mode" "constant"]]
    let mC ← parseVerifiedOnnx (pbWrapModel 11 gbC)
    let lowC ← lowerOnnx mC { target := .h17, noFuse := true }
    for nd in lowC.coreGraph.nodes do
      if !nd.name.startsWith "pad_c" then
        throw s!"expected Pad node name prefix 'pad_c', got '{nd.name}'"
    let [yC] ← evalLoweredSingle lowC #[x22] | throw "expected 1 output"
    let wantC := #[
      2.5, 2.5, 2.5, 2.5,
      2.5, 1.0, 2.0, 2.5,
      2.5, 3.0, 4.0, 2.5,
      2.5, 2.5, 2.5, 2.5
    ].map floatToF16
    assertWordsEq "Pad constant(2.5) 4x4 grid" (tensorValWords yC) wantC
    -- 13b. edge mode -> [1,1,4,4]
    let gbE := pbGraph "w5_pad_edge"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1]]
      #[pbNode "Pad" "pad_e" #["x", "pads"] #["y"] #[pbAttrString "mode" "edge"]]
    let lowE ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 11 gbE)) { target := .h17, noFuse := true }
    let [yE] ← evalLoweredSingle lowE #[x22] | throw "expected 1 output"
    let wantE := #[
      1.0, 1.0, 2.0, 2.0,
      1.0, 1.0, 2.0, 2.0,
      3.0, 3.0, 4.0, 4.0,
      3.0, 3.0, 4.0, 4.0
    ].map floatToF16
    assertWordsEq "Pad edge 4x4 grid" (tensorValWords yE) wantE
    -- 13c. reflect mode -> [1,1,4,4]
    let gbR := pbGraph "w5_pad_refl"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1]]
      #[pbNode "Pad" "pad_r" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
    let lowR ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 11 gbR)) { target := .h17, noFuse := true }
    let [yR] ← evalLoweredSingle lowR #[x22] | throw "expected 1 output"
    let wantR := #[
      4.0, 3.0, 4.0, 3.0,
      2.0, 1.0, 2.0, 1.0,
      4.0, 3.0, 4.0, 3.0,
      2.0, 1.0, 2.0, 1.0
    ].map floatToF16
    assertWordsEq "Pad reflect 4x4 grid" (tensorValWords yR) wantR
    -- 13d. opset 18 axes input (pad H only by [1, 1])
    let gb18 := pbGraph "w5_pad_18"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 2]]
      #[pbI64Tensor "pads" #[2] #[1, 1], pbF32Tensor "cv" #[1] #[0.0], pbI64Tensor "axes" #[1] #[2]]
      #[pbNode "Pad" "pad_18" #["x", "pads", "cv", "axes"] #["y"]]
    let low18 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 18 gb18)) { target := .h17, noFuse := true }
    let [y18] ← evalLoweredSingle low18 #[x22] | throw "expected 1 output"
    assertWordsEq "Pad opset 18 axes=[2]" (tensorValWords y18) (#[0.0, 0.0, 1.0, 2.0, 3.0, 4.0, 0.0, 0.0].map floatToF16)
    -- 13e. zero-pad elision: Pad([0..0]) -> Relu elides Pad leaving 1 CoreIR node
    let gbEl := pbGraph "w5_pad_elide"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbI64Tensor "zpads" #[8] #[0, 0, 0, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "pad_z" #["x", "zpads"] #["t0"], pbNode "Relu" "r0" #["t0"] #["y"]]
    let lowEl ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 11 gbEl)) { target := .h17, noFuse := true }
    if lowEl.coreGraph.nodes.size != 1 then
      throw s!"expected zero-pad Pad to elide, got {lowEl.coreGraph.nodes.size} nodes"
    let [yEl] ← evalLoweredSingle lowEl #[x22] | throw "expected 1 output"
    assertWordsEq "Pad zero-pad elision payload" (tensorValWords yEl) (f16Seq 4)
    -- 13f. Constant-folded pads & constant_value inputs into Pad
    let gbCf := pbGraph "w5_pad_const_inputs"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 2]] #[]
      #[
        pbNode "Constant" "c_pads" #[] #["cp"] #[pbAttrInts "value_ints" #[0, 0, 1, 0, 0, 0, 1, 0]],
        pbNode "Constant" "c_val" #[] #["cv"] #[pbAttrFloat "value_float" 3.5],
        pbNode "Pad" "pad_cf" #["x", "cp", "cv"] #["y"] #[pbAttrString "mode" "constant"]
      ]
    let lowCf ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 11 gbCf)) { target := .h17, noFuse := true }
    if lowCf.summary.elidedCount < 2 then
      throw s!"expected >= 2 elided Constant nodes feeding Pad, got {lowCf.summary.elidedCount}"
    let [yCf] ← evalLoweredSingle lowCf #[x22] | throw "expected 1 output"
    assertWordsEq "Pad with Constant-folded pads/value" (tensorValWords yCf) (#[3.5, 3.5, 1.0, 2.0, 3.0, 4.0, 3.5, 3.5].map floatToF16)
    let co ← compileOnnx mC { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: unsupported mode 'wrap' rejected" (do
    planPadOp #[1, 2, 4, 4] "wrap" #[0, 0, 1, 1, 0, 0, 1, 1] none 0.0
  ) "unsupported mode")

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: negative pad rejected" (do
    planPadOp #[1, 2, 4, 4] "constant" #[0, 0, -1, 0, 0, 0, 0, 0] none 0.0
  ) "negative pad")

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: non-spatial pad rejected" (do
    planPadOp #[1, 2, 4, 4] "constant" #[0, 1, 0, 0, 0, 1, 0, 0] none 0.0
  ) "only supports spatial")

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: reflect pad >= dim rejected" (do
    planPadOp #[1, 2, 4, 4] "reflect" #[0, 0, 4, 0, 0, 0, 0, 0] none 0.0
  ) "reflect requires pad < dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: duplicate axes rejected" (do
    planPadOp #[1, 2, 4, 4] "constant" #[1, 0, 1, 0] (some #[2, -2]) 0.0
  ) "duplicate axis")

  tasks := tasks.push (fun () => checkErr "wave5 neg Pad: non-finite constant_value rejected" (do
    planPadOp #[1, 2, 4, 4] "constant" #[0, 0, 1, 0, 0, 0, 0, 0] none (0.0 / 0.0)
  ) "must be finite")

  -- ==========================================================================
  -- 14. DepthToSpace & SpaceToDepth: DCR, CRD, S2D round-trip, elision, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 DepthToSpace (DCR & CRD) + SpaceToDepth exact permutation & round-trip" (do
    -- Input [1, 4, 1, 2] with channels 0..3 having distinct values [1,2], [3,4], [5,6], [7,8]
    let xW := f16Seq 8
    let xVal := mkF16TensorVal [1, 4, 1, 2] xW
    -- DCR: b=2, cOut=1: (by,bx) -> cIn = by*2+bx => row0=[ch0[0], ch1[0], ch0[1], ch1[1]]=[1,3,2,4], row1=[5,7,6,8]
    let gbDcr := pbGraph "w5_d2s_dcr"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 1, 2, 4]] #[]
      #[pbNode "DepthToSpace" "d2s_dcr" #["x"] #["y"] #[pbAttrInt "blocksize" 2, pbAttrString "mode" "DCR"]]
    let mDcr ← parseVerifiedOnnx (pbWrapModel 17 gbDcr)
    let lowDcr ← lowerOnnx mDcr { target := .h17, noFuse := true }
    let [yDcr] ← evalLoweredSingle lowDcr #[xVal] | throw "expected 1 output"
    if yDcr.shape != [1, 1, 2, 4] then throw s!"unexpected DCR shape {yDcr.shape}"
    assertWordsEq "DepthToSpace DCR payload" (tensorValWords yDcr) (#[1.0, 3.0, 2.0, 4.0, 5.0, 7.0, 6.0, 8.0].map floatToF16)
    -- CRD with C=8, b=2, cOut=2, H=1, W=1: ch=[1..8] -> cOut=0 gets [1,2;3,4], cOut=1 gets [5,6;7,8]
    let gbCrd := pbGraph "w5_d2s_crd"
      #[pbVI "x" #[1, 8, 1, 1]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "DepthToSpace" "d2s_crd" #["x"] #["y"] #[pbAttrInt "blocksize" 2, pbAttrString "mode" "CRD"]]
    let lowCrd ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbCrd)) { target := .h17, noFuse := true }
    let [yCrd] ← evalLoweredSingle lowCrd #[mkF16TensorVal [1, 8, 1, 1] xW] | throw "expected 1 output"
    assertWordsEq "DepthToSpace CRD payload" (tensorValWords yCrd) xW
    -- SpaceToDepth(DepthToSpace(DCR, x)) == x exact round-trip!
    let gbRt := pbGraph "w5_d2s_s2d_rt"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "z" #[1, 4, 1, 2]] #[]
      #[
        pbNode "DepthToSpace" "d2s0" #["x"] #["mid"] #[pbAttrInt "blocksize" 2, pbAttrString "mode" "DCR"],
        pbNode "SpaceToDepth" "s2d0" #["mid"] #["z"] #[pbAttrInt "blocksize" 2]
      ]
    let mRt ← parseVerifiedOnnx (pbWrapModel 17 gbRt)
    let lowRt ← lowerOnnx mRt { target := .h17, noFuse := true }
    let [zRt] ← evalLoweredSingle lowRt #[xVal] | throw "expected 1 output"
    assertWordsEq "SpaceToDepth ∘ DepthToSpace(DCR) round-trip" (tensorValWords zRt) xW
    -- blocksize=1 elision for both
    let gbEl := pbGraph "w5_ds_elide"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[
        pbNode "DepthToSpace" "d0" #["x"] #["t0"] #[pbAttrInt "blocksize" 1],
        pbNode "SpaceToDepth" "s0" #["t0"] #["t1"] #[pbAttrInt "blocksize" 1],
        pbNode "Relu" "r0" #["t1"] #["y"]
      ]
    let lowEl ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbEl)) { target := .h17, noFuse := true }
    if lowEl.coreGraph.nodes.size != 1 then
      throw s!"expected blocksize=1 D2S+S2D to elide, got {lowEl.coreGraph.nodes.size} nodes"
    let co ← compileOnnx mDcr { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg DepthToSpace: non-divisible C rejected" (do
    planDepthToSpaceOp #[1, 6, 2, 2] (some 2) "DCR"
  ) "divisible")

  tasks := tasks.push (fun () => checkErr "wave5 neg DepthToSpace: bad mode rejected" (do
    planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "XYZ"
  ) "unsupported mode")

  tasks := tasks.push (fun () => checkErr "wave5 neg DepthToSpace: missing blocksize rejected" (do
    planDepthToSpaceOp #[1, 4, 2, 2] none "DCR"
  ) "missing required 'blocksize'")

  tasks := tasks.push (fun () => checkErr "wave5 neg SpaceToDepth: non-divisible H rejected" (do
    planSpaceToDepthOp #[1, 2, 3, 4] (some 2)
  ) "divisible")

  tasks := tasks.push (fun () => checkErr "wave5 neg SpaceToDepth: non-divisible W rejected" (do
    planSpaceToDepthOp #[1, 2, 4, 5] (some 2)
  ) "divisible")

  tasks := tasks.push (fun () => checkErr "wave5 neg SpaceToDepth: non-positive blocksize rejected" (do
    planSpaceToDepthOp #[1, 2, 4, 4] (some 0)
  ) "must be >= 1")

  -- ==========================================================================
  -- 15. Resize & Upsample: scales vs sizes, nearest vs linear 2x, elision, rejections
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 Resize & Upsample: nearest (scales & sizes), linear 2x, 1x1 elision, HWX verify" (do
    let x22 := mkF16TensorVal [1, 1, 2, 2] (f16Seq 4)
    let wantNear := #[
      1.0, 1.0, 2.0, 2.0,
      1.0, 1.0, 2.0, 2.0,
      3.0, 3.0, 4.0, 4.0,
      3.0, 3.0, 4.0, 4.0
    ].map floatToF16
    -- 15a. Resize nearest via scales
    let gbNs := pbGraph "w5_rsz_near_sc"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "rsz_ns" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "nearest"]]
    let mNs ← parseVerifiedOnnx (pbWrapModel 17 gbNs)
    let lowNs ← lowerOnnx mNs { target := .h17, noFuse := true }
    let [yNs] ← evalLoweredSingle lowNs #[x22] | throw "expected 1 output"
    assertWordsEq "Resize nearest scales 2x2" (tensorValWords yNs) wantNear
    -- 15b. Resize nearest via sizes (asymmetric + floor)
    let gbNz := pbGraph "w5_rsz_near_sz"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbI64Tensor "sz" #[4] #[1, 1, 4, 4]]
      #[pbNode "Resize" "rsz_nz" #["x", "", "", "sz"] #["y"]
          #[pbAttrString "mode" "nearest", pbAttrString "coordinate_transformation_mode" "asymmetric",
            pbAttrString "nearest_mode" "floor"]]
    let lowNz ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbNz)) { target := .h17, noFuse := true }
    let [yNz] ← evalLoweredSingle lowNz #[x22] | throw "expected 1 output"
    assertWordsEq "Resize nearest sizes 2x2" (tensorValWords yNz) wantNear
    -- 15c. Upsample opset 7 (scales attr) & opset 9 (scales input)
    let gbUp7 := pbGraph "w5_up7"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]] #[]
      #[pbNode "Upsample" "up7" #["x"] #["y"] #[pbAttrString "mode" "nearest", pbAttrFloats "scales" #[1.0, 1.0, 2.0, 2.0]]]
    let lowUp7 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 7 gbUp7)) { target := .h17, noFuse := true }
    let [yUp7] ← evalLoweredSingle lowUp7 #[x22] | throw "expected 1 output"
    assertWordsEq "Upsample opset 7 attr scales 2x2" (tensorValWords yUp7) wantNear
    let gbUp9 := pbGraph "w5_up9"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Upsample" "up9" #["x", "sc"] #["y"] #[pbAttrString "mode" "nearest"]]
    let lowUp9 ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 9 gbUp9)) { target := .h17, noFuse := true }
    let [yUp9] ← evalLoweredSingle lowUp9 #[x22] | throw "expected 1 output"
    assertWordsEq "Upsample opset 9 input scales 2x2" (tensorValWords yUp9) wantNear
    -- 15d. Resize linear 2x2 (half_pixel) compiles & verifies cleanly on HWX and computes exact bilinear values!
    let gbLin := pbGraph "w5_rsz_lin"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "rsz_lin" #["x", "", "sc"] #["y"]
          #[pbAttrString "mode" "linear", pbAttrString "coordinate_transformation_mode" "half_pixel"]]
    let mLin ← parseVerifiedOnnx (pbWrapModel 17 gbLin)
    let lowLin ← lowerOnnx mLin { target := .h17, noFuse := true }
    let [yLin] ← evalLoweredSingle lowLin #[x22] | throw "expected 1 output"
    -- Row 0 (edge-clamped y=0): [1.0, 1.25, 1.75, 2.0]
    -- Row 1 (0.75*r0 + 0.25*r1): [1.5, 1.75, 2.25, 2.5]
    -- Row 2 (0.25*r0 + 0.75*r1): [2.5, 2.75, 3.25, 3.5]
    -- Row 3 (edge-clamped y=1): [3.0, 3.25, 3.75, 4.0]
    let wantLin := #[
      1.0, 1.25, 1.75, 2.0,
      1.5, 1.75, 2.25, 2.5,
      2.5, 2.75, 3.25, 3.5,
      3.0, 3.25, 3.75, 4.0
    ].map floatToF16
    assertWordsEq "Resize linear 2x2 half_pixel" (tensorValWords yLin) wantLin
    -- 15d2. Resize linear 2x2 (asymmetric): quarters [[4,0],[2,2]] -> exact bilinear values
    let gbLinAsym := pbGraph "w5_rsz_lin_asym"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "rsz_lin_asym" #["x", "", "sc"] #["y"]
          #[pbAttrString "mode" "linear", pbAttrString "coordinate_transformation_mode" "asymmetric"]]
    let lowLinAsym ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbLinAsym)) { target := .h17, noFuse := true }
    let [yLinAsym] ← evalLoweredSingle lowLinAsym #[x22] | throw "expected 1 output"
    let wantLinAsym := #[
      1.0, 1.5, 2.0, 2.0,
      2.0, 2.5, 3.0, 3.0,
      3.0, 3.5, 4.0, 4.0,
      3.0, 3.5, 4.0, 4.0
    ].map floatToF16
    assertWordsEq "Resize linear 2x2 asymmetric" (tensorValWords yLinAsym) wantLinAsym
    -- 15d3. Resize linear 2x2 (pytorch_half_pixel)
    let gbLinPy := pbGraph "w5_rsz_lin_py"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "rsz_lin_py" #["x", "", "sc"] #["y"]
          #[pbAttrString "mode" "linear", pbAttrString "coordinate_transformation_mode" "pytorch_half_pixel"]]
    let lowLinPy ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbLinPy)) { target := .h17, noFuse := true }
    let [yLinPy] ← evalLoweredSingle lowLinPy #[x22] | throw "expected 1 output"
    assertWordsEq "Resize linear 2x2 pytorch_half_pixel" (tensorValWords yLinPy) wantLin
    -- 15d4. Upsample opset 9 mode="linear" (asymmetric 2x2)
    let gbUpLin := pbGraph "w5_up9_lin"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 4, 4]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Upsample" "up9_lin" #["x", "sc"] #["y"] #[pbAttrString "mode" "linear"]]
    let lowUpLin ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 9 gbUpLin)) { target := .h17, noFuse := true }
    let [yUpLin] ← evalLoweredSingle lowUpLin #[x22] | throw "expected 1 output"
    assertWordsEq "Upsample opset 9 linear 2x2" (tensorValWords yUpLin) wantLinAsym
    -- 15e. 1x1 elision
    let gbEl := pbGraph "w5_rsz_elide"
      #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 2, 2]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 1.0, 1.0]]
      #[pbNode "Resize" "rsz_el" #["x", "", "sc"] #["t"], pbNode "Relu" "r0" #["t"] #["y"]]
    let lowEl ← lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gbEl)) { target := .h17, noFuse := true }
    if lowEl.coreGraph.nodes.size != 1 then
      throw s!"expected 1x1 Resize to elide, got {lowEl.coreGraph.nodes.size} nodes"
    let coNs ← compileOnnx mNs { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coNs
    let coLin ← compileOnnx mLin { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coLin
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave5 tiled (>128) smoke: DepthToSpace (wOut=160) & Resize (h=130) lower, eval & HWX verify" (do
    -- Tiled DepthToSpace: [1, 4, 2, 80] -> b=2 -> [1, 1, 4, 160] (wOut = 160 > 128)
    let gbD2sT := pbGraph "w5_d2s_tiled"
      #[pbVI "x" #[1, 4, 2, 80]] #[pbVI "y" #[1, 1, 4, 160]] #[]
      #[pbNode "DepthToSpace" "d2s_t" #["x"] #["y"] #[pbAttrInt "blocksize" 2, pbAttrString "mode" "DCR"]]
    let mD2sT ← parseVerifiedOnnx (pbWrapModel 17 gbD2sT)
    let lowD2sT ← lowerOnnx mD2sT { target := .h17, noFuse := true }
    let xD2sW : Array UInt16 := Array.ofFn (n := 4 * 2 * 80) fun i => floatToF16 (Float.ofNat (i.val % 17 + 1))
    let [yD2sT] ← evalLoweredSingle lowD2sT #[mkF16TensorVal [1, 4, 2, 80] xD2sW] | throw "expected 1 output"
    if yD2sT.shape != [1, 1, 4, 160] then throw s!"unexpected tiled D2S shape {yD2sT.shape}"
    -- Spot-check DCR at (co=0, yo=0, xo=0) -> cIn=0, yIn=0, xIn=0 (idx 0) and (yo=1, xo=1) -> cIn=3, yIn=0, xIn=0 (idx 3*160)
    let yW := tensorValWords yD2sT
    if yW[0]! != xD2sW[0]! then throw "tiled D2S spot-check (0,0) mismatch"
    if yW[160 + 1]! != xD2sW[3 * 160]! then throw "tiled D2S spot-check (1,1) mismatch"
    let coD2sT ← compileOnnx mD2sT { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coD2sT
    -- Tiled Resize nearest: [1, 1, 130, 2] -> 2x1 -> [1, 1, 260, 2] (h = 130 > 128)
    let gbRszT := pbGraph "w5_rsz_tiled"
      #[pbVI "x" #[1, 1, 130, 2]] #[pbVI "y" #[1, 1, 260, 2]]
      #[pbI64Tensor "sz" #[4] #[1, 1, 260, 2]]
      #[pbNode "Resize" "rsz_t" #["x", "", "", "sz"] #["y"] #[pbAttrString "mode" "nearest"]]
    let mRszT ← parseVerifiedOnnx (pbWrapModel 17 gbRszT)
    let lowRszT ← lowerOnnx mRszT { target := .h17, noFuse := true }
    let xRszW : Array UInt16 := Array.ofFn (n := 130 * 2) fun i => floatToF16 (Float.ofNat (i.val % 19 + 1))
    let [yRszT] ← evalLoweredSingle lowRszT #[mkF16TensorVal [1, 1, 130, 2] xRszW] | throw "expected 1 output"
    if yRszT.shape != [1, 1, 260, 2] then throw s!"unexpected tiled Resize shape {yRszT.shape}"
    let yRW := tensorValWords yRszT
    -- Spot-check row 259 col 1 -> src row 129 col 1
    if yRW[259 * 2 + 1]! != xRszW[129 * 2 + 1]! then throw "tiled Resize spot-check (259,1) mismatch"
    let coRszT ← compileOnnx mRszT { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coRszT
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: unsupported mode 'cubic' rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[{ name := "mode", attrType := 3, s := "cubic".toUTF8 }] false (some #[1.0, 1.0, 2.0, 2.0]) none
  ) "not supported")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: non-empty roi rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[] true (some #[1.0, 1.0, 2.0, 2.0]) none
  ) "roi")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: antialias=1 rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[{ name := "antialias", attrType := 2, i := 1 }] false (some #[1.0, 1.0, 2.0, 2.0]) none
  ) "antialias")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: both scales and sizes rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[] false (some #[1.0, 1.0, 2.0, 2.0]) (some #[1, 2, 8, 8])
  ) "cannot specify both")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: neither scales nor sizes rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[] false none none
  ) "requires either")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: non-integer multiple sizes rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[] false none (some #[1, 2, 6, 8])
  ) "integer multiples")

  tasks := tasks.push (fun () => checkErr "wave5 neg Resize: non-2x linear rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[{ name := "mode", attrType := 3, s := "linear".toUTF8 }] false none (some #[1, 2, 12, 12])
  ) "only supports 2x")

  tasks := tasks.push (fun () => checkErr "wave5 neg Upsample: missing scales rejected" (do
    planResizeOp true #[1, 2, 4, 4] #[] false none none
  ) "missing scales")

  -- ==========================================================================
  -- 16. Zero-size dimension fail-closed rejections across Wave 5 planners
  -- ==========================================================================
  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim Pad: zero channel/spatial dim rejected" (do
    planPadOp #[1, 0, 4, 4] "constant" #[0, 0, 1, 1, 0, 0, 1, 1] none 0.0
  ) "must all be > 0")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim DepthToSpace: zero spatial dim rejected" (do
    planDepthToSpaceOp #[1, 4, 0, 2] (some 2) "DCR"
  ) "must all be > 0")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim SpaceToDepth: zero spatial dim rejected" (do
    planSpaceToDepthOp #[1, 2, 4, 0] (some 2)
  ) "must all be > 0")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim Resize: zero spatial dim rejected" (do
    planResizeOp false #[1, 2, 0, 4] #[] false (some #[1.0, 1.0, 2.0, 2.0]) none
  ) "must all be > 0")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim Resize sizes: zero target dim rejected" (do
    planResizeOp false #[1, 2, 4, 4] #[] false none (some #[1, 2, 0, 8])
  ) "incompatible")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim Reshape: explicit zero target with allowzero=1 rejected" (do
    planReshapeShape #[1, 4, 2, 2] #[1, 4, 0, 2] true
  ) "non-positive dim")

  tasks := tasks.push (fun () => checkErr "wave5 neg zero-dim Concat: zero dim rejected" (do
    planConcatOp #[#[1, 0, 2, 2], #[1, 2, 2, 2]] (some 1)
  ) "must have all dims > 0")

  -- ==========================================================================
  -- 17. Cross-target H16 coverage (lower, eval, compile & verify on .h16)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "wave5 h16 smoke: Reshape, Transpose, Pad, DepthToSpace, Resize compile & verify on .h16" (do
    -- 17a. Constant + Reshape + Transpose + Pad (constant 2.5) on .h16
    let gb1 := pbGraph "w5_h16_pad"
      #[pbVI "x" #[1, 2, 1, 2]] #[pbVI "y" #[1, 1, 4, 4]] #[]
      #[
        pbNode "Constant" "c_sh" #[] #["sh"] #[pbAttrInts "value_ints" #[1, 1, 2, 2]],
        pbNode "Constant" "c_pads" #[] #["pads"] #[pbAttrInts "value_ints" #[0, 0, 1, 1, 0, 0, 1, 1]],
        pbNode "Constant" "c_val" #[] #["cv"] #[pbAttrFloat "value_float" 2.5],
        pbNode "Reshape" "rs0" #["x", "sh"] #["r0"],
        pbNode "Transpose" "tr0" #["r0"] #["t0"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
        pbNode "Pad" "pad0" #["t0", "pads", "cv"] #["y"] #[pbAttrString "mode" "constant"]
      ]
    let m1 ← parseVerifiedOnnx (pbWrapModel 17 gb1)
    let low1 ← lowerOnnx m1 { target := .h16, noFuse := true }
    let [y1] ← evalLoweredSingle low1 #[mkF16TensorVal [1, 2, 1, 2] (f16Seq 4)] | throw "expected 1 output"
    let want1 := #[
      2.5, 2.5, 2.5, 2.5,
      2.5, 1.0, 3.0, 2.5,
      2.5, 2.0, 4.0, 2.5,
      2.5, 2.5, 2.5, 2.5
    ].map floatToF16
    assertWordsEq "h16 Reshape+Transpose+Pad payload" (tensorValWords y1) want1
    let co1 ← compileOnnx m1 { target := .h16, noFuse := true }
    let _ ← verifyCompiledOnnx co1
    -- 17b. DepthToSpace (DCR) + Resize (nearest 2x2) on .h16
    let gb2 := pbGraph "w5_h16_d2s_rsz"
      #[pbVI "x" #[1, 4, 1, 2]] #[pbVI "y" #[1, 1, 4, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[
        pbNode "DepthToSpace" "d2s0" #["x"] #["mid"] #[pbAttrInt "blocksize" 2, pbAttrString "mode" "DCR"],
        pbNode "Resize" "rsz0" #["mid", "", "sc"] #["y"] #[pbAttrString "mode" "nearest"]
      ]
    let m2 ← parseVerifiedOnnx (pbWrapModel 17 gb2)
    let low2 ← lowerOnnx m2 { target := .h16, noFuse := true }
    let [y2] ← evalLoweredSingle low2 #[mkF16TensorVal [1, 4, 1, 2] (f16Seq 8)] | throw "expected 1 output"
    if y2.shape != [1, 1, 4, 8] then throw s!"unexpected h16 D2S+Resize shape {y2.shape}"
    let co2 ← compileOnnx m2 { target := .h16, noFuse := true }
    let _ ← verifyCompiledOnnx co2
    pure ()
  ))

  runTasks parallel tasks

end VerifiedOpWave5Tests
