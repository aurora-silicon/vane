module

public import Test.Harness
import Vane.Spec.FrozenVerifiedOpWave4

open Vane.Float16
open Vane.TaskStream
open Vane.Pool
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpWave4Tests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

private def sample8 : Array UInt16 := #[
  floatToF16 (-2.0), floatToF16 0.5, floatToF16 1.5, floatToF16 (-0.5),
  floatToF16 3.0,    floatToF16 1.0, floatToF16 3.0, floatToF16 (-2.0)
]

private def pbI64Tensor (name : String) (dims : Array Int) (vals : Array Int) : ProtoBuilder :=
  let tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxInt64
  let tb := tb.writePackedInt64 1 dims
  tb.writePackedInt64 7 vals

public def runVerifiedOpWave4Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Registry shape: verifiedOnnxOpsWave4 has 11 strictly sorted ops, disjoint from Waves 1..3,
  --    and each op belongs to exactly one of the 4 Wave 4 families.
  tasks := tasks.push (fun () => checkOk "wave4: registry has 11 sorted ops disjoint from Waves 1..3 and cleanly partitioned" (do
    if verifiedOnnxOpsWave4.size != 11 then
      throw s!"expected 11 verifiedOnnxOpsWave4, got {verifiedOnnxOpsWave4.size}"
    for i in [1:verifiedOnnxOpsWave4.size] do
      if !(verifiedOnnxOpsWave4[i - 1]! < verifiedOnnxOpsWave4[i]!) then
        throw s!"verifiedOnnxOpsWave4 not strictly sorted at {i}: '{verifiedOnnxOpsWave4[i - 1]!}' vs '{verifiedOnnxOpsWave4[i]!}'"
    for op in verifiedOnnxOpsWave4 do
      if verifiedOnnxOps.contains op then
        throw s!"Wave 4 op '{op}' overlaps with Wave 1 verifiedOnnxOps"
      if verifiedOnnxOpsWave2.contains op then
        throw s!"Wave 4 op '{op}' overlaps with Wave 2 verifiedOnnxOpsWave2"
      if verifiedOnnxOpsWave3.contains op then
        throw s!"Wave 4 op '{op}' overlaps with Wave 3 verifiedOnnxOpsWave3"
      let cnt :=
        (if (parseReduceOp? op).isSome then 1 else 0) +
        (if isVerifiedSoftmaxOp op then 1 else 0) +
        (if isVerifiedLogSoftmaxOp op then 1 else 0) +
        (if (parseArgExtremumOp? op).isSome then 1 else 0)
      if cnt != 1 then
        throw s!"Wave 4 op '{op}' matched {cnt} families (expected 1)"
    for op in #["Conv", "MatMul", "Relu", "Add", "Clip", "Gelu", "Identity", "Equal", "Where", "Cast", "UnknownOp", ""] do
      if (parseReduceOp? op).isSome || isVerifiedSoftmaxOp op ||
         isVerifiedLogSoftmaxOp op || (parseArgExtremumOp? op).isSome then
        throw s!"non-Wave-4 op '{op}' unexpectedly matched Wave 4 dispatcher"
    -- Verify natToF16Exact matches floatToF16CanonicalZero for every integer in 0..2048
    for n in [:2049] do
      let got := natToF16Exact n
      let want := floatToF16CanonicalZero (Float.ofNat n)
      if got != want then
        throw s!"natToF16Exact {n} mismatch: got 0x{Nat.toDigits 16 got.toNat |> String.ofList}, want 0x{Nat.toDigits 16 want.toNat |> String.ofList}"
    pure ()
  ))

  -- 2. Family 1 (all 7 Reduce* ops): bit-exact CoreIR parity + opset-18 axes input + noop + HWX verify.
  let reduceOps : Array String := #[
    "ReduceL1", "ReduceL2", "ReduceMax", "ReduceMean", "ReduceMin", "ReduceSum", "ReduceSumSquare"
  ]
  for opType in reduceOps do
    tasks := tasks.push (fun () => checkOk s!"wave4 reduce e2e + bit-exact + HWX verify: {opType}" (do
      let axAttr : Array OnnxAttribute := #[{ name := "axes", attrType := 7, ints := #[-1] }]
      let some (.reduce cop outTy) ← lowerVerifiedReduceOp? opType axAttr none #[1, 2, 2, 2]
        | throw s!"lowerVerifiedReduceOp? returned unexpected result for {opType}"
      if outTy.shape != #[1, 2, 2, 1] then
        throw s!"unexpected output shape for {opType}: {outTy.shape.toList}"
      let gb := pbGraph s!"w4_{opType}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 1]] #[]
        #[pbNode opType "n0" #["x"] #["y"] #[pbAttrInts "axes" #[-1], pbAttrInt "keepdims" 1]]
      let m ← parseOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != 1 then
        throw s!"expected 1 core node for {opType}, got {lowered.coreGraph.nodes.size}"
      let xVal := mkF16TensorVal [1, 2, 2, 2] sample8
      let inTy : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let some ySpec := evalWave4ReduceFp16 opType axAttr none xVal outTy
        | throw s!"evalWave4ReduceFp16 returned none for {opType}"
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {opType}"
      let some [yTpl] := evalCoreFp16Outputs
        (mkWave4CoreGraph .h17 inTy #[{ suffix := "", op := cop, inputRefs := #[0], outTy := outTy }]) env
        | throw s!"mkWave4CoreGraph failed for {opType}"
      if yCore.shape != ySpec.shape || tensorValWords yCore != tensorValWords ySpec ||
         yTpl.shape != ySpec.shape || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"CoreIR FP16 bit mismatch for {opType}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- ReduceSum opset-18 constant axes input, duplicate axes [3, -1], default empty axes (noop=0),
  -- empty opset-18 axes tensor (noop=1), and noop_with_empty_axes=1 passthrough
  tasks := tasks.push (fun () => checkOk "wave4 reduce: opset-18 axes, dup axes [3,-1], default empty axes, empty axes tensor noop=1" (do
    let gbAx := pbGraph "w4_redsum_op18"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 1, 1]]
      #[pbI64Tensor "ax" #[2] #[2, 3]]
      #[pbNode "ReduceSum" "r0" #["x", "ax"] #["y"] #[pbAttrInt "keepdims" 1]]
    let mAx ← parseOnnx (pbWrapModel 18 gbAx)
    let lowAx ← lowerOnnx mAx { target := .h17, noFuse := true }
    if lowAx.coreGraph.nodes.size != 1 then
      throw s!"expected 1 core node for opset-18 ReduceSum, got {lowAx.coreGraph.nodes.size}"
    let coAx ← compileOnnx mAx { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coAx
    -- Duplicate axes [3, -1] deduplicate cleanly to #[3] with shape #[1, 2, 2, 1]
    let dupAttr : Array OnnxAttribute := #[{ name := "axes", attrType := 7, ints := #[3, -1] }]
    let some (.reduce dupCop dupOutTy) ← lowerVerifiedReduceOp? "ReduceSum" dupAttr none #[1, 2, 2, 2]
      | throw "lowerVerifiedReduceOp? failed on duplicate axes [3, -1]"
    if dupCop != .reduce .sum #[3] true 0 || dupOutTy.shape != #[1, 2, 2, 1] then
      throw s!"duplicate axes [3, -1] did not deduplicate cleanly: outShape={dupOutTy.shape.toList}"
    let gbDup := pbGraph "w4_redsum_dup"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 1]] #[]
      #[pbNode "ReduceSum" "r_dup" #["x"] #["y"] #[pbAttrInts "axes" #[3, -1], pbAttrInt "keepdims" 1]]
    let lowDup ← lowerOnnx (← parseOnnx (pbWrapModel 17 gbDup)) { target := .h17, noFuse := true }
    if lowDup.coreGraph.nodes.size != 1 || lowDup.coreGraph.nodes[0]!.op != .reduce .sum #[3] true 0 then
      throw "e2e duplicate axes [3, -1] ReduceSum did not deduplicate to #[3]"
    -- Default empty axes with noop_with_empty_axes=0 reduces 4D #[1, 2, 3] -> #[1, 1, 1, 1]
    let defAttr : Array OnnxAttribute := #[{ name := "noop_with_empty_axes", attrType := 2, i := 0 }]
    let some (.reduce defCop defOutTy) ← lowerVerifiedReduceOp? "ReduceMean" defAttr none #[1, 2, 2, 2]
      | throw "lowerVerifiedReduceOp? failed on default empty axes (noop=0)"
    if defCop != .reduce .mean #[1, 2, 3] true 0 || defOutTy.shape != #[1, 1, 1, 1] then
      throw s!"default empty axes mismatch: outShape={defOutTy.shape.toList}"
    let gbDef := pbGraph "w4_redmean_def_empty"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "ReduceMean" "r_def" #["x"] #["y"] #[pbAttrInt "noop_with_empty_axes" 0]]
    let mDef ← parseOnnx (pbWrapModel 18 gbDef)
    let lowDef ← lowerOnnx mDef { target := .h17, noFuse := true }
    if lowDef.coreGraph.nodes.size != 1 || lowDef.coreGraph.nodes[0]!.op != .reduce .mean #[1, 2, 3] true 0 then
      throw "e2e default empty axes ReduceMean did not lower to #[1, 2, 3]"
    let coDef ← compileOnnx mDef { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx coDef
    -- noop_with_empty_axes=1 elision (no axes input)
    let gbNoop := pbGraph "w4_redsum_noop"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[
        pbNode "ReduceSum" "r0" #["x"] #["t"] #[pbAttrInt "noop_with_empty_axes" 1],
        pbNode "Relu" "a0" #["t"] #["y"]
      ]
    let mNoop ← parseOnnx (pbWrapModel 18 gbNoop)
    let lowNoop ← lowerOnnx mNoop { target := .h17, noFuse := true }
    if lowNoop.coreGraph.nodes.size != 1 || lowNoop.coreGraph.nodes[0]!.op != .lut .relu then
      throw s!"expected noop_with_empty_axes ReduceSum to elide, got {lowNoop.coreGraph.nodes.size} nodes"
    -- opset-18 empty constant axes tensor with noop_with_empty_axes=1 elides cleanly
    let gbNoopEmptyAx := pbGraph "w4_redsum_noop_empty_ax"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbI64Tensor "empty_ax" #[0] #[]]
      #[
        pbNode "ReduceSum" "r_empty" #["x", "empty_ax"] #["t"] #[pbAttrInt "noop_with_empty_axes" 1],
        pbNode "Relu" "a0" #["t"] #["y"]
      ]
    let mNoopEmptyAx ← parseOnnx (pbWrapModel 18 gbNoopEmptyAx)
    let lowNoopEmptyAx ← lowerOnnx mNoopEmptyAx { target := .h17, noFuse := true }
    if lowNoopEmptyAx.coreGraph.nodes.size != 1 || lowNoopEmptyAx.coreGraph.nodes[0]!.op != .lut .relu then
      throw s!"expected opset-18 empty axes tensor noop_with_empty_axes=1 ReduceSum to elide, got {lowNoopEmptyAx.coreGraph.nodes.size} nodes"
    pure ()
  ))

  -- 3. Family 2 (Softmax): opset 13+ (axis=-1 & axis=1 NE-channel-sum) + legacy opset 11 + bit-exact + HWX verify.
  tasks := tasks.push (fun () => checkOk "wave4 Softmax e2e + bit-exact (axis=-1 5-step, axis=1 6-step, legacy opset 11)" (do
    let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 2, 2, 2] sample8
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    for (opset, axAttrVal, wantSteps) in #[(17, -1, 5), (17, 1, 6), (11, 1, 5)] do
      let legacy := opset < 13
      let attrs : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := axAttrVal }]
      let some hop ← lowerVerifiedSoftmaxOp? "Softmax" attrs legacy ty.shape
        | throw s!"lowerVerifiedSoftmaxOp? returned none (opset={opset}, axis={axAttrVal})"
      let some steps := decomposeWave4SoftmaxSteps? hop ty
        | throw s!"decomposeWave4SoftmaxSteps? returned none (opset={opset}, axis={axAttrVal})"
      if steps.size != wantSteps then
        throw s!"expected {wantSteps} steps for Softmax (opset={opset}, axis={axAttrVal}), got {steps.size}"
      let gb := pbGraph s!"w4_sm_{opset}_{axAttrVal}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode "Softmax" "s0" #["x"] #["y"] #[pbAttrInt "axis" axAttrVal]]
      let m ← parseOnnx (pbWrapModel opset gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      let some ySpec := evalWave4SoftmaxFp16 "Softmax" attrs legacy xVal ty
        | throw s!"evalWave4SoftmaxFp16 returned none (opset={opset}, axis={axAttrVal})"
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for Softmax (opset={opset}, axis={axAttrVal})"
      let some [yTpl] := evalCoreFp16Outputs (mkWave4CoreGraph .h17 ty steps) env
        | throw s!"mkWave4CoreGraph failed for Softmax (opset={opset}, axis={axAttrVal})"
      if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"Softmax CoreIR FP16 bit mismatch (opset={opset}, axis={axAttrVal})"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
    -- Verify opset < 13 (default axis = 1 -> 5-step reducing C,H,W) vs opset >= 13 (default axis = -1 -> 5-step reducing W)
    for (opset, wantRedAxes) in #[(11, #[1, 2, 3]), (17, #[3])] do
      let legacy := opset < 13
      let some hop ← lowerVerifiedSoftmaxOp? "Softmax" #[] legacy ty.shape
        | throw s!"lowerVerifiedSoftmaxOp? failed on default axis (opset={opset})"
      let some steps := decomposeWave4SoftmaxSteps? hop ty
        | throw s!"decomposeWave4SoftmaxSteps? failed on default axis (opset={opset})"
      match steps[0]!.op with
      | .reduce .max ax _ _ =>
        if ax != wantRedAxes then
          throw s!"Softmax default-axis mismatch (opset={opset}): got {ax.toList}, want {wantRedAxes.toList}"
      | _ => throw s!"unexpected step 0 op for Softmax (opset={opset})"
      let gbDef := pbGraph s!"w4_sm_def_{opset}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode "Softmax" "sm_def" #["x"] #["y"]]
      let lowDef ← lowerOnnx (← parseOnnx (pbWrapModel opset gbDef)) { target := .h17, noFuse := true }
      let some ySpecDef := evalWave4SoftmaxFp16 "Softmax" #[] legacy xVal ty
        | throw s!"evalWave4SoftmaxFp16 default-axis failed (opset={opset})"
      let some [yCoreDef] := evalCoreFp16Outputs lowDef.coreGraph env
        | throw s!"evalCoreFp16Outputs default-axis failed (opset={opset})"
      if tensorValWords yCoreDef != tensorValWords ySpecDef then
        throw s!"Softmax default-axis CoreIR bit mismatch (opset={opset})"
    pure ()
  ))

  -- 4. Family 3 (LogSoftmax): size-1 exact-zero, direct 6-step, 4D H-axis 8-step transpose + legacy + default axis + node naming + HWX verify.
  tasks := tasks.push (fun () => checkOk "wave4 LogSoftmax e2e + bit-exact (size-1, axis=-1 6-step, axis=2 8-step transpose, legacy, default axis, {lbl} naming)" (do
    let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 2, 2, 2] sample8
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    for (opset, axAttrVal, wantSteps) in #[(17, -1, 6), (17, 2, 8), (17, 0, 1), (11, 2, 6)] do
      let legacy := opset < 13
      let attrs : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := axAttrVal }]
      let some steps ← lowerVerifiedLogSoftmaxOp? "LogSoftmax" attrs legacy true ty.shape
        | throw s!"lowerVerifiedLogSoftmaxOp? returned none (opset={opset}, axis={axAttrVal})"
      if steps.size != wantSteps then
        throw s!"expected {wantSteps} steps for LogSoftmax (opset={opset}, axis={axAttrVal}), got {steps.size}"
      let gb := pbGraph s!"w4_lsm_{opset}_{axAttrVal}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode "LogSoftmax" "ls0" #["x"] #["y"] #[pbAttrInt "axis" axAttrVal]]
      let m ← parseOnnx (pbWrapModel opset gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      -- Verify {lbl}_... node naming preserved bit-for-bit
      if lowered.coreGraph.nodes.size != wantSteps then
        throw s!"LogSoftmax lowered node count mismatch: got {lowered.coreGraph.nodes.size}, want {wantSteps}"
      for k in [:wantSteps] do
        let wantName := steps[k]!.nodeName "ls0"
        if lowered.coreGraph.nodes[k]!.name != wantName then
          throw s!"LogSoftmax node[{k}] name mismatch: got '{lowered.coreGraph.nodes[k]!.name}', want '{wantName}'"
      let some ySpec := evalWave4LogSoftmaxFp16 "LogSoftmax" attrs legacy true xVal ty
        | throw s!"evalWave4LogSoftmaxFp16 returned none (opset={opset}, axis={axAttrVal})"
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for LogSoftmax (opset={opset}, axis={axAttrVal})"
      let some [yTpl] := evalCoreFp16Outputs (mkWave4CoreGraph .h17 ty steps) env
        | throw s!"mkWave4CoreGraph failed for LogSoftmax (opset={opset}, axis={axAttrVal})"
      if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"LogSoftmax CoreIR FP16 bit mismatch (opset={opset}, axis={axAttrVal})"
      if !legacy && axAttrVal == 0 then
        let wantZeros := Array.replicate (shapeProd ty.shape.toList) f16PosZero
        if tensorValWords yCore != wantZeros then
          throw s!"LogSoftmax non-legacy size-1 axis=0 expected all f16PosZero words, got {(tensorValWords yCore).toList}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
    -- Verify opset < 13 (default axis = 1 -> reduces #[1,2,3]) vs opset >= 13 (default axis = -1 -> reduces #[3])
    for (opset, wantRedAxes) in #[(11, #[1, 2, 3]), (17, #[3])] do
      let legacy := opset < 13
      let some steps ← lowerVerifiedLogSoftmaxOp? "LogSoftmax" #[] legacy true ty.shape
        | throw s!"lowerVerifiedLogSoftmaxOp? failed on default axis (opset={opset})"
      match steps[0]!.op with
      | .reduce .max ax _ _ =>
        if ax != wantRedAxes then
          throw s!"LogSoftmax default-axis mismatch (opset={opset}): got {ax.toList}, want {wantRedAxes.toList}"
      | _ => throw s!"unexpected step 0 op for LogSoftmax (opset={opset})"
      let gbDef := pbGraph s!"w4_lsm_def_{opset}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode "LogSoftmax" "lsm_def" #["x"] #["y"]]
      let lowDef ← lowerOnnx (← parseOnnx (pbWrapModel opset gbDef)) { target := .h17, noFuse := true }
      let some ySpecDef := evalWave4LogSoftmaxFp16 "LogSoftmax" #[] legacy true xVal ty
        | throw s!"evalWave4LogSoftmaxFp16 default-axis failed (opset={opset})"
      let some [yCoreDef] := evalCoreFp16Outputs lowDef.coreGraph env
        | throw s!"evalCoreFp16Outputs default-axis failed (opset={opset})"
      if tensorValWords yCoreDef != tensorValWords ySpecDef then
        throw s!"LogSoftmax default-axis CoreIR bit mismatch (opset={opset})"
    pure ()
  ))

  -- 5. Family 4 (ArgMax, ArgMin): direct 10-step (select_last_index 0/1 tie-breaking), H-axis 11/12-step transpose,
  --    size-1 1-step, {lbl}_... naming, constant folding concrete payload verification, and HWX verify.
  for opType in #["ArgMax", "ArgMin"] do
    tasks := tasks.push (fun () => checkOk s!"wave4 {opType} e2e + bit-exact + tie-breaking + const-fold payload" (do
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let xVal := mkF16TensorVal [1, 2, 2, 2] sample8
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      for (axAttrVal, selLast, wantSteps, outSh) in #[
        (0, 0, 1, #[1, 2, 2, 2]),
        (3, 0, 10, #[1, 2, 2, 1]),
        (3, 1, 10, #[1, 2, 2, 1]),
        (2, 0, 12, #[1, 2, 1, 2]),
        (2, 1, 12, #[1, 2, 1, 2])
      ] do
        let attrs : Array OnnxAttribute := #[
          { name := "axis", attrType := 2, i := axAttrVal },
          { name := "keepdims", attrType := 2, i := 1 },
          { name := "select_last_index", attrType := 2, i := selLast }
        ]
        let some steps ← lowerVerifiedArgExtremumOp? opType attrs true ty.shape
          | throw s!"lowerVerifiedArgExtremumOp? returned none for {opType}"
        if steps.size != wantSteps then
          throw s!"expected {wantSteps} steps for {opType} (axis={axAttrVal}, sel={selLast}), got {steps.size}"
        let gb := pbGraph s!"w4_{opType}_{axAttrVal}_{selLast}"
          #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" (outSh.map Int.ofNat)] #[]
          #[pbNode opType "a0" #["x"] #["y"]
            #[pbAttrInt "axis" axAttrVal, pbAttrInt "keepdims" 1, pbAttrInt "select_last_index" selLast]]
        let m ← parseOnnx (pbWrapModel 17 gb)
        let lowered ← lowerOnnx m { target := .h17, noFuse := true }
        -- Verify {lbl}_... node naming preserved bit-for-bit
        if lowered.coreGraph.nodes.size != wantSteps then
          throw s!"{opType} lowered node count mismatch: got {lowered.coreGraph.nodes.size}, want {wantSteps}"
        for k in [:wantSteps] do
          let wantName := steps[k]!.nodeName "a0"
          if lowered.coreGraph.nodes[k]!.name != wantName then
            throw s!"{opType} node[{k}] name mismatch: got '{lowered.coreGraph.nodes[k]!.name}', want '{wantName}'"
        let some ySpec := evalWave4ArgExtremumFp16 opType attrs true xVal ty
          | throw s!"evalWave4ArgExtremumFp16 returned none for {opType}"
        let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
          | throw s!"evalCoreFp16Outputs failed for {opType}"
        let some [yTpl] := evalCoreFp16Outputs (mkWave4CoreGraph .h17 ty steps) env
          | throw s!"mkWave4CoreGraph failed for {opType}"
        if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
          throw s!"{opType} CoreIR FP16 bit mismatch (axis={axAttrVal}, sel={selLast})"
        let co ← compileOnnx m { target := .h17, noFuse := true }
        let _ ← verifyCompiledOnnx co
      -- Runtime tie-breaking: [1, 1, 1, 4] with tied max=3.0 at idx 1,2 and tied min=-2.0 at idx 0,3
      let tyTie : TensorType := { shape := #[1, 1, 1, 4], dtype := .fp16 }
      let tieVal := mkF16TensorVal [1, 1, 1, 4] #[
        floatToF16 (-2.0), floatToF16 3.0, floatToF16 3.0, floatToF16 (-2.0)
      ]
      let envTie : Env UInt16 := fun v => if v == 0 then some tieVal else none
      for (selLast, wantIdx) in #[
        (0, if opType == "ArgMax" then 1 else 0),
        (1, if opType == "ArgMax" then 2 else 3)
      ] do
        let attrsTie : Array OnnxAttribute := #[
          { name := "axis", attrType := 2, i := 3 },
          { name := "keepdims", attrType := 2, i := 1 },
          { name := "select_last_index", attrType := 2, i := selLast }
        ]
        let gbTie := pbGraph s!"w4_{opType}_tie_{selLast}"
          #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 1]] #[]
          #[pbNode opType "a_tie" #["x"] #["y"]
            #[pbAttrInt "axis" 3, pbAttrInt "keepdims" 1, pbAttrInt "select_last_index" selLast]]
        let lowTie ← lowerOnnx (← parseOnnx (pbWrapModel 17 gbTie)) { target := .h17, noFuse := true }
        let some [yTie] := evalCoreFp16Outputs lowTie.coreGraph envTie
          | throw s!"evalCoreFp16Outputs failed on tie-breaking for {opType} (sel={selLast})"
        let gotWords := tensorValWords yTie
        let wantWord := natToF16Exact wantIdx
        if gotWords != #[wantWord] then
          throw s!"runtime {opType} tie-breaking (sel={selLast}) mismatch: got {gotWords.toList}, want [{wantWord}]"
        let some ySpecTie := evalWave4ArgExtremumFp16 opType attrsTie true tieVal tyTie
          | throw s!"evalWave4ArgExtremumFp16 tie-breaking failed for {opType} (sel={selLast})"
        if tensorValWords ySpecTie != #[wantWord] then
          throw s!"spec {opType} tie-breaking (sel={selLast}) mismatch"
      -- 11-step C=1 H-swap (no post-transpose) through full lowerOnnx/compileOnnx/verifyCompiledOnnx
      let tyC1 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
      let attrsH : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := 2 }]
      let some stepsC1 ← lowerVerifiedArgExtremumOp? opType attrsH true tyC1.shape
        | throw s!"lowerVerifiedArgExtremumOp? returned none for {opType} C=1 H-swap"
      if stepsC1.size != 11 then
        throw s!"expected 11 steps for {opType} C=1 H-swap, got {stepsC1.size}"
      let gbC1 := pbGraph s!"w4_{opType}_c1_h"
        #[pbVI "x" #[1, 1, 2, 2]] #[pbVI "y" #[1, 1, 1, 2]] #[]
        #[pbNode opType "a_c1" #["x"] #["y"] #[pbAttrInt "axis" 2, pbAttrInt "keepdims" 1]]
      let mC1 ← parseOnnx (pbWrapModel 17 gbC1)
      let lowC1 ← lowerOnnx mC1 { target := .h17, noFuse := true }
      if lowC1.coreGraph.nodes.size != 11 then
        throw s!"expected 11 lowered core nodes for {opType} C=1 H-swap, got {lowC1.coreGraph.nodes.size}"
      for k in [:11] do
        let wantName := stepsC1[k]!.nodeName "a_c1"
        if lowC1.coreGraph.nodes[k]!.name != wantName then
          throw s!"{opType} C=1 H-swap node[{k}] name mismatch: got '{lowC1.coreGraph.nodes[k]!.name}', want '{wantName}'"
      let xValC1 := mkF16TensorVal [1, 1, 2, 2] (sample8.extract 0 4)
      let envC1 : Env UInt16 := fun v => if v == 0 then some xValC1 else none
      let some ySpecC1 := evalWave4ArgExtremumFp16 opType attrsH true xValC1 tyC1
        | throw s!"evalWave4ArgExtremumFp16 failed for {opType} C=1 H-swap"
      let some [yCoreC1] := evalCoreFp16Outputs lowC1.coreGraph envC1
        | throw s!"evalCoreFp16Outputs failed for {opType} C=1 H-swap"
      let some [yTplC1] := evalCoreFp16Outputs (mkWave4CoreGraph .h17 tyC1 stepsC1) envC1
        | throw s!"mkWave4CoreGraph failed for {opType} C=1 H-swap"
      if tensorValWords yCoreC1 != tensorValWords ySpecC1 || tensorValWords yTplC1 != tensorValWords ySpecC1 then
        throw s!"{opType} C=1 H-swap CoreIR bit mismatch"
      let coC1 ← compileOnnx mC1 { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx coC1
      -- Constant folding: verify concrete folded INT64 payload value for BOTH select_last_index = 0 and 1,
      -- covering both FLOAT32 constant inputs and INT64 constant inputs (`cs.exactInt64s?` branch).
      for (selLast, wantIdx) in #[
        (0, if opType == "ArgMax" then 1 else 0),
        (1, if opType == "ArgMax" then 2 else 3)
      ] do
        let gbCf := pbGraph s!"w4_{opType}_cf_{selLast}"
          #[pbVI "x" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]]
          #[pbF32Tensor "c" #[1, 1, 1, 4] #[-2.0, 3.0, 3.0, -2.0]]
          #[
            pbNode opType "a0" #["c"] #["idx"] #[pbAttrInt "axis" 3, pbAttrInt "select_last_index" selLast],
            pbNode "Cast" "c0" #["idx"] #["idx_f"] #[pbAttrInt "to" onnxFloat16],
            pbNode "Add" "add0" #["x", "idx_f"] #["y"]
          ]
        let mCf ← parseOnnx (pbWrapModel 17 gbCf)
        let lowCf ← lowerOnnx mCf { target := .h17, noFuse := true }
        if lowCf.summary.elidedCount < 2 then
          throw s!"expected constant {opType} + Cast (sel={selLast}) to fold"
        let zeroIn := mkF16TensorVal [1, 1, 1, 1] #[f16PosZero]
        let envZ : Env UInt16 := fun v => if v == 0 then some zeroIn else none
        let some [yCf] := evalCoreFp16Outputs lowCf.coreGraph envZ
          | throw s!"evalCoreFp16Outputs failed on constant-folded {opType} (sel={selLast})"
        let wantWord := natToF16Exact wantIdx
        if tensorValWords yCf != #[wantWord] then
          throw s!"constant-folded {opType} (sel={selLast}) payload mismatch: got {(tensorValWords yCf).toList}, want [{wantWord}]"
        -- INT64 constant-input branch (`cs.exactInt64s?`)
        let gbCfI64 := pbGraph s!"w4_{opType}_cf_i64_{selLast}"
          #[pbVI "x" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]]
          #[pbI64Tensor "c_i64" #[1, 1, 1, 4] #[-2, 3, 3, -2]]
          #[
            pbNode opType "a_i64" #["c_i64"] #["idx"] #[pbAttrInt "axis" 3, pbAttrInt "select_last_index" selLast],
            pbNode "Cast" "c0" #["idx"] #["idx_f"] #[pbAttrInt "to" onnxFloat16],
            pbNode "Add" "add0" #["x", "idx_f"] #["y"]
          ]
        let mCfI64 ← parseOnnx (pbWrapModel 17 gbCfI64)
        let lowCfI64 ← lowerOnnx mCfI64 { target := .h17, noFuse := true }
        if lowCfI64.summary.elidedCount < 2 then
          throw s!"expected INT64 constant {opType} + Cast (sel={selLast}) to fold"
        let some [yCfI64] := evalCoreFp16Outputs lowCfI64.coreGraph envZ
          | throw s!"evalCoreFp16Outputs failed on INT64 constant-folded {opType} (sel={selLast})"
        if tensorValWords yCfI64 != #[wantWord] then
          throw s!"INT64 constant-folded {opType} (sel={selLast}) payload mismatch: got {(tensorValWords yCfI64).toList}, want [{wantWord}]"
      pure ()
    ))

  -- 6. Dedicated Negative / Fail-Closed Validation Tests across all 11 Wave 4 ops.
  for opType in reduceOps do
    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} keepdims=0 rejected (unit)" (do
      lowerVerifiedReduceOp? opType #[{ name := "keepdims", attrType := 2, i := 0 }] none #[1, 2, 2, 2]
    ) "keepdims=0 is not supported")

  tasks := tasks.push (fun () => checkErr "wave4 neg: ReduceSum invalid keepdims=2 rejected (unit)" (do
    lowerVerifiedReduceOp? "ReduceSum" #[{ name := "keepdims", attrType := 2, i := 2 }] none #[1, 2, 2, 2]
  ) "invalid keepdims")

  tasks := tasks.push (fun () => checkErr "wave4 neg: ReduceMax axis out of range rejected (e2e)" (do
    let gb := pbGraph "w4_bad_red_ax" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 1]] #[]
      #[pbNode "ReduceMax" "r0" #["x"] #["y"] #[pbAttrInts "axes" #[4]]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave4 neg: ReduceSum non-constant runtime axes input rejected (e2e)" (do
    let gb := pbGraph "w4_bad_red_rt_ax" #[pbVI "x" #[1, 2, 2, 2], pbVI "ax" #[1, 1, 1, 1]] #[pbVI "y" #[1, 2, 2, 1]] #[]
      #[pbNode "ReduceSum" "r0" #["x", "ax"] #["y"] #[pbAttrInt "keepdims" 1]]
    lowerOnnx (← parseOnnx (pbWrapModel 18 gb)) {}
  ) "must be a constant int64 tensor")

  tasks := tasks.push (fun () => checkErr "wave4 neg: Softmax non-legacy axis=0 rejected (e2e)" (do
    let gb := pbGraph "w4_bad_sm_ax0" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Softmax" "s0" #["x"] #["y"] #[pbAttrInt "axis" 0]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "not in {1,2,3}")

  tasks := tasks.push (fun () => checkErr "wave4 neg: Softmax 3D axis=1 rejected (unit)" (do
    lowerVerifiedSoftmaxOp? "Softmax" #[{ name := "axis", attrType := 2, i := 1 }] false #[2, 3, 4]
  ) "3D Softmax axis")

  tasks := tasks.push (fun () => checkErr "wave4 neg: Softmax unsupported 5D rank rejected (unit)" (do
    lowerVerifiedSoftmaxOp? "Softmax" #[] false #[1, 1, 1, 1, 1]
  ) "unsupported rank")

  tasks := tasks.push (fun () => checkErr "wave4 neg: LogSoftmax axis out of range rejected (e2e)" (do
    let gb := pbGraph "w4_bad_lsm_ax" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "LogSoftmax" "ls0" #["x"] #["y"] #[pbAttrInt "axis" 4]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "wave4 neg: LogSoftmax H-axis W>1 with allowViewOps=false rejected (e2e)" (do
    let gb := pbGraph "w4_bad_lsm_noview" #[pbVI "x" #[1, 2, 3, 2]] #[pbVI "y" #[1, 2, 3, 2]] #[]
      #[pbNode "LogSoftmax" "ls0" #["x"] #["y"] #[pbAttrInt "axis" 2]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) { allowViewOps := false }
  ) "allow-view-ops")

  for opType in #["ArgMax", "ArgMin"] do
    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} keepdims=0 rejected (unit)" (do
      lowerVerifiedArgExtremumOp? opType #[{ name := "keepdims", attrType := 2, i := 0 }] true #[1, 2, 2, 2]
    ) "keepdims=0 is not supported")

    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} invalid select_last_index=2 rejected (unit)" (do
      lowerVerifiedArgExtremumOp? opType #[{ name := "select_last_index", attrType := 2, i := 2 }] true #[1, 2, 2, 2]
    ) "invalid select_last_index")

    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} axisDim=2049 > 2048 rejected (unit)" (do
      lowerVerifiedArgExtremumOp? opType #[{ name := "axis", attrType := 2, i := 3 }] true #[1, 1, 1, 2049]
    ) "1..2048")

    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} batch N!=1 rejected (unit)" (do
      lowerVerifiedArgExtremumOp? opType #[{ name := "axis", attrType := 2, i := 3 }] true #[2, 2, 2, 2]
    ) "batch dimension N=2 != 1")

    tasks := tasks.push (fun () => checkErr s!"wave4 neg: {opType} 3D non-last axis=1 rejected (unit)" (do
      lowerVerifiedArgExtremumOp? opType #[{ name := "axis", attrType := 2, i := 1 }] true #[2, 3, 4]
    ) "3D ArgMax/ArgMin axis 1 not supported")

  tasks := tasks.push (fun () => checkErr "wave4 neg: ArgMin H-axis W>1 with allowViewOps=false rejected (e2e)" (do
    let gb := pbGraph "w4_bad_argmin_noview" #[pbVI "x" #[1, 2, 3, 2]] #[pbVI "y" #[1, 2, 1, 2]] #[]
      #[pbNode "ArgMin" "a0" #["x"] #["y"] #[pbAttrInt "axis" 2]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) { allowViewOps := false }
  ) "allow-view-ops")

  runTasks parallel tasks

end VerifiedOpWave4Tests
