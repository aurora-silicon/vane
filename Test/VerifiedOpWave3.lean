module

public import Test.Harness
import Vane.Spec.FrozenVerifiedOpWave3

open Vane.Float16
open Vane.TaskStream
open Vane.Lut
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpWave3Tests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

private def sampleA : Array UInt16 := #[
  f16PosZero, f16NegZero, f16MinSubnormal, floatToF16 (-2.5),
  floatToF16 0.25, floatToF16 1.5, floatToF16 (-0.5), floatToF16 3.0
]

private def sampleB : Array UInt16 := #[
  f16PosZero, f16PosZero, f16NegMinSubnormal, floatToF16 (-2.5),
  floatToF16 1.0, floatToF16 0.5, floatToF16 0.0, floatToF16 3.0
]

private def sampleC : Array UInt16 := #[
  f16PosZero, f16NegZero, f16MinSubnormal, f16NegMinSubnormal,
  floatToF16 (-3.0), floatToF16 0.5, f16PosZero, f16PosOne
]

private def pbBoolTensor (name : String) (dims : Array Int) (vals : Array Bool) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for b in vals do
    raw := raw.push (if b then 1 else 0)
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxBool
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

public def runVerifiedOpWave3Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Registry shape: verifiedOnnxOpsWave3 has 12 strictly sorted ops, disjoint from Wave 1 & Wave 2,
  --    and each op belongs to exactly one of the Wave 3 families.
  tasks := tasks.push (fun () => checkOk "wave3: registry has 12 sorted ops disjoint from Wave 1 & Wave 2 and cleanly partitioned" (do
    if verifiedOnnxOpsWave3.size != 12 then
      throw s!"expected 12 verifiedOnnxOpsWave3, got {verifiedOnnxOpsWave3.size}"
    for i in [1:verifiedOnnxOpsWave3.size] do
      if !(verifiedOnnxOpsWave3[i - 1]! < verifiedOnnxOpsWave3[i]!) then
        throw s!"verifiedOnnxOpsWave3 not strictly sorted at {i}: '{verifiedOnnxOpsWave3[i - 1]!}' vs '{verifiedOnnxOpsWave3[i]!}'"
    for op in verifiedOnnxOpsWave3 do
      if verifiedOnnxOps.contains op then
        throw s!"Wave 3 op '{op}' overlaps with Wave 1 verifiedOnnxOps"
      if verifiedOnnxOpsWave2.contains op then
        throw s!"Wave 3 op '{op}' overlaps with Wave 2 verifiedOnnxOpsWave2"
      let cnt :=
        (if (parseCompareOp? op).isSome then 1 else 0) +
        (if (parseLogicOp? op).isSome then 1 else 0) +
        (if isVerifiedWhereOp op then 1 else 0) +
        (if isVerifiedPReluOp op then 1 else 0) +
        (if isVerifiedCastOp op then 1 else 0)
      if cnt != 1 then
        throw s!"Wave 3 op '{op}' matched {cnt} families (expected 1)"
    for op in #["Conv", "MatMul", "Relu", "Add", "Clip", "Gelu", "Identity", "Softmax", "UnknownOp", ""] do
      if (parseCompareOp? op).isSome || (parseLogicOp? op).isSome ||
         isVerifiedWhereOp op || isVerifiedPReluOp op || isVerifiedCastOp op then
        throw s!"non-Wave-3 op '{op}' unexpectedly matched Wave 3 dispatcher"
    pure ()
  ))

  -- 2. Family 1 (Equal, Greater, GreaterOrEqual, Less, LessOrEqual): bit-exact CoreIR parity + broadcast + HWX verify.
  let cmpCases : Array (String × Nat) := #[
    ("Equal", 4),
    ("Greater", 3),
    ("GreaterOrEqual", 4),
    ("Less", 3),
    ("LessOrEqual", 4)
  ]
  for (opType, wantNodes) in cmpCases do
    tasks := tasks.push (fun () => checkOk s!"wave3 compare e2e + bit-exact + broadcast: {opType}" (do
      let some steps := lowerVerifiedCompareOp? opType
        | throw s!"lowerVerifiedCompareOp? returned none for {opType}"
      if steps.size != wantNodes then
        throw s!"expected {wantNodes} template steps for {opType}, got {steps.size}"
      let gb := pbGraph s!"w3_{opType}"
        #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode opType "n0" #["a", "b"] #["y"]]
      let m ← parseOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != wantNodes then
        throw s!"expected {wantNodes} core nodes for {opType}, got {lowered.coreGraph.nodes.size}"
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let aVal := mkF16TensorVal [1, 2, 2, 2] sampleA
      let bVal := mkF16TensorVal [1, 2, 2, 2] sampleB
      let some ySpec := evalWave3CompareFp16 opType aVal bVal ty
        | throw s!"evalWave3CompareFp16 returned none for {opType}"
      let env : Env UInt16 := fun v => if v == 0 then some aVal else if v == 1 then some bVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {opType}"
      let some [yTpl] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty, ty] steps ty) env
        | throw s!"mkWave3CoreGraph eval failed for {opType}"
      if yCore.shape != ySpec.shape || tensorValWords yCore != tensorValWords ySpec then
        throw s!"lowered CoreIR FP16 bit mismatch for {opType}"
      if yTpl.shape != ySpec.shape || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"template CoreIR FP16 bit mismatch for {opType}"
      -- Broadcast check: [1, 2, 1, 2] op [1, 1, 2, 2] -> [1, 2, 2, 2]
      let aTyB : TensorType := { shape := #[1, 2, 1, 2], dtype := .fp16 }
      let bTyB : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
      let aValB := mkF16TensorVal [1, 2, 1, 2] (sampleA.extract 0 4)
      let bValB := mkF16TensorVal [1, 1, 2, 2] (sampleB.extract 0 4)
      let some ySpecB := evalWave3CompareFp16 opType aValB bValB ty
        | throw s!"broadcast evalWave3CompareFp16 returned none for {opType}"
      let envB : Env UInt16 := fun v => if v == 0 then some aValB else if v == 1 then some bValB else none
      let gbB := pbGraph s!"w3_{opType}_bc"
        #[pbVI "a" #[1, 2, 1, 2], pbVI "b" #[1, 1, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode opType "n0" #["a", "b"] #["y"]]
      let mB ← parseOnnx (pbWrapModel 17 gbB)
      let loweredB ← lowerOnnx mB { target := .h17, noFuse := true }
      let some [yCoreB] := evalCoreFp16Outputs loweredB.coreGraph envB
        | throw s!"broadcast evalCoreFp16Outputs failed for {opType}"
      let some [yTplB] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[aTyB, bTyB] steps ty) envB
        | throw s!"broadcast mkWave3CoreGraph eval failed for {opType}"
      if yCoreB.shape != ySpecB.shape || tensorValWords yCoreB != tensorValWords ySpecB ||
         yTplB.shape != ySpecB.shape || tensorValWords yTplB != tensorValWords ySpecB then
        throw s!"broadcast CoreIR FP16 bit mismatch for {opType}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 3. Family 2 (Not, And, Or, Xor): bit-exact CoreIR parity + constant folding + HWX verify.
  tasks := tasks.push (fun () => checkOk "wave3 logic unary e2e + bit-exact: Not" (do
    let some (ar, steps) := lowerVerifiedLogicOp? "Not"
      | throw "lowerVerifiedLogicOp? returned none for Not"
    if ar != 1 || steps.size != 3 then
      throw s!"unexpected Not arity/steps: ({ar}, {steps.size})"
    let gb := pbGraph "w3_Not" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Not" "n0" #["x"] #["y"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx m { target := .h17, noFuse := true }
    if lowered.coreGraph.nodes.size != 3 then
      throw s!"expected 3 core nodes for Not, got {lowered.coreGraph.nodes.size}"
    let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 2, 2, 2] sampleC
    let some ySpec := evalWave3LogicUnaryFp16 "Not" xVal ty
      | throw "evalWave3LogicUnaryFp16 returned none for Not"
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
      | throw "evalCoreFp16Outputs failed for Not"
    let some [yTpl] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty] steps ty) env
      | throw "mkWave3CoreGraph failed for Not"
    if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
      throw "CoreIR FP16 bit mismatch for Not"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  for (opType, wantNodes) in #[("And", 5), ("Or", 5), ("Xor", 6)] do
    tasks := tasks.push (fun () => checkOk s!"wave3 logic binary e2e + bit-exact: {opType}" (do
      let some (ar, steps) := lowerVerifiedLogicOp? opType
        | throw s!"lowerVerifiedLogicOp? returned none for {opType}"
      if ar != 2 || steps.size != wantNodes then
        throw s!"unexpected {opType} arity/steps: ({ar}, {steps.size})"
      let gb := pbGraph s!"w3_{opType}"
        #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode opType "n0" #["a", "b"] #["y"]]
      let m ← parseOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != wantNodes then
        throw s!"expected {wantNodes} core nodes for {opType}, got {lowered.coreGraph.nodes.size}"
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let aVal := mkF16TensorVal [1, 2, 2, 2] sampleA
      let bVal := mkF16TensorVal [1, 2, 2, 2] sampleB
      let some ySpec := evalWave3LogicBinaryFp16 opType aVal bVal ty
        | throw s!"evalWave3LogicBinaryFp16 returned none for {opType}"
      let env : Env UInt16 := fun v => if v == 0 then some aVal else if v == 1 then some bVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {opType}"
      let some [yTpl] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty, ty] steps ty) env
        | throw s!"mkWave3CoreGraph failed for {opType}"
      if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"CoreIR FP16 bit mismatch for {opType}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 4. Family 3 (Where, PRelu): bit-exact CoreIR parity + broadcast + HWX verify.
  tasks := tasks.push (fun () => checkOk "wave3 Where e2e + bit-exact (3-input runtime + const fold)" (do
    let some steps := lowerVerifiedWhereOp? "Where"
      | throw "lowerVerifiedWhereOp? returned none for Where"
    if steps.size != 6 then
      throw s!"expected 6 template steps for Where, got {steps.size}"
    let gb := pbGraph "w3_Where"
      #[pbVI "c" #[1, 2, 2, 2], pbVI "x" #[1, 2, 2, 2], pbVI "y" #[1, 2, 2, 2]] #[pbVI "z" #[1, 2, 2, 2]] #[]
      #[pbNode "Where" "n0" #["c", "x", "y"] #["z"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx m { target := .h17, noFuse := true }
    if lowered.coreGraph.nodes.size != 6 then
      throw s!"expected 6 core nodes for Where, got {lowered.coreGraph.nodes.size}"
    let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let cVal := mkF16TensorVal [1, 2, 2, 2] sampleC
    let xVal := mkF16TensorVal [1, 2, 2, 2] sampleA
    let yVal := mkF16TensorVal [1, 2, 2, 2] sampleB
    let some zSpec := evalWave3WhereFp16 "Where" cVal xVal yVal ty
      | throw "evalWave3WhereFp16 returned none for Where"
    let env : Env UInt16 := fun v =>
      if v == 0 then some cVal else if v == 1 then some xVal else if v == 2 then some yVal else none
    let some [zCore] := evalCoreFp16Outputs lowered.coreGraph env
      | throw "evalCoreFp16Outputs failed for Where"
    let some [zTpl] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty, ty, ty] steps ty) env
      | throw "mkWave3CoreGraph failed for Where"
    if tensorValWords zCore != tensorValWords zSpec || tensorValWords zTpl != tensorValWords zSpec then
      throw "CoreIR FP16 bit mismatch for Where"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "wave3 PRelu e2e + bit-exact (same-shape + per-channel broadcast slope)" (do
    let some steps := lowerVerifiedPReluOp? "PRelu"
      | throw "lowerVerifiedPReluOp? returned none for PRelu"
    if steps.size != 5 then
      throw s!"expected 5 template steps for PRelu, got {steps.size}"
    let gb := pbGraph "w3_PRelu"
      #[pbVI "x" #[1, 2, 2, 2], pbVI "s" #[1, 2, 1, 1]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "PRelu" "n0" #["x", "s"] #["y"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx m { target := .h17, noFuse := true }
    if lowered.coreGraph.nodes.size != 5 then
      throw s!"expected 5 core nodes for PRelu, got {lowered.coreGraph.nodes.size}"
    let outTy : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let sTy : TensorType := { shape := #[1, 2, 1, 1], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 2, 2, 2] sampleA
    let sVal := mkF16TensorVal [1, 2, 1, 1] #[floatToF16 0.25, floatToF16 0.5]
    let some ySpec := evalWave3PReluFp16 "PRelu" xVal sVal outTy
      | throw "evalWave3PReluFp16 returned none for PRelu"
    let env : Env UInt16 := fun v => if v == 0 then some xVal else if v == 1 then some sVal else none
    let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
      | throw "evalCoreFp16Outputs failed for PRelu"
    let some [yTpl] := evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[outTy, sTy] steps outTy) env
      | throw "mkWave3CoreGraph failed for PRelu"
    if tensorValWords yCore != tensorValWords ySpec || tensorValWords yTpl != tensorValWords ySpec then
      throw "CoreIR FP16 bit mismatch for PRelu"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  -- 5. Family 4 (Cast): FLOAT/FLOAT16 passthrough, BOOL isNonZero, constant integer Cast.
  tasks := tasks.push (fun () => checkOk "wave3 Cast e2e + bit-exact (FLOAT, FLOAT16 passthrough, BOOL isNonZero, const INT32)" (do
    let attrF32 : Array OnnxAttribute := #[{ name := "to", attrType := 2, i := 1 }]
    let attrF16 : Array OnnxAttribute := #[{ name := "to", attrType := 2, i := 10 }]
    let attrBool : Array OnnxAttribute := #[{ name := "to", attrType := 2, i := 9 }]
    let some stepsF32 ← lowerVerifiedCastRuntime? "Cast" attrF32
      | throw "Cast(FLOAT) returned none"
    let some stepsF16 ← lowerVerifiedCastRuntime? "Cast" attrF16
      | throw "Cast(FLOAT16) returned none"
    let some stepsBool ← lowerVerifiedCastRuntime? "Cast" attrBool
      | throw "Cast(BOOL) returned none"
    if !stepsF32.isEmpty || !stepsF16.isEmpty || stepsBool.size != 2 then
      throw s!"unexpected Cast runtime step counts: f32={stepsF32.size} f16={stepsF16.size} bool={stepsBool.size}"
    -- Passthrough FLOAT/FLOAT16 elision
    let gbPass := pbGraph "w3_cast_pass"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[
        pbNode "Cast" "c0" #["x"] #["t0"] #[pbAttrInt "to" 1],
        pbNode "Cast" "c1" #["t0"] #["t1"] #[pbAttrInt "to" 10],
        pbNode "Relu" "r0" #["t1"] #["y"]
      ]
    let mPass ← parseOnnx (pbWrapModel 17 gbPass)
    let lowPass ← lowerOnnx mPass { target := .h17, noFuse := true }
    if lowPass.coreGraph.nodes.size != 1 || lowPass.coreGraph.nodes[0]!.op != .lut .relu then
      throw s!"expected Cast(FLOAT)+Cast(FLOAT16) to elide, got {lowPass.coreGraph.nodes.size} nodes"
    -- Runtime BOOL isNonZero
    let gbBool := pbGraph "w3_cast_bool"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Cast" "c0" #["x"] #["y"] #[pbAttrInt "to" 9]]
    let mBool ← parseOnnx (pbWrapModel 17 gbBool)
    let lowBool ← lowerOnnx mBool { target := .h17, noFuse := true }
    if lowBool.coreGraph.nodes.size != 2 then
      throw s!"expected 2 core nodes for Cast(BOOL), got {lowBool.coreGraph.nodes.size}"
    let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
    let xVal := mkF16TensorVal [1, 2, 2, 2] sampleC
    let some ySpec := evalWave3CastRuntimeFp16 "Cast" attrBool xVal ty
      | throw "evalWave3CastRuntimeFp16 returned none for Cast(BOOL)"
    let env : Env UInt16 := fun v => if v == 0 then some xVal else none
    let some [yCore] := evalCoreFp16Outputs lowBool.coreGraph env
      | throw "evalCoreFp16Outputs failed for Cast(BOOL)"
    if tensorValWords yCore != tensorValWords ySpec then
      throw "CoreIR FP16 bit mismatch for Cast(BOOL)"
    let co ← compileOnnx mBool { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    -- Constant folding INT32 Cast
    let gbConst := pbGraph "w3_cast_cf_i32"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "c" #[1, 1, 1, 4] #[-2.9, -0.1, 0.9, 3.7]]
      #[pbNode "Cast" "c0" #["c"] #["y"] #[pbAttrInt "to" 6]]
    let mConst ← parseOnnx (pbWrapModel 17 gbConst)
    let lowConst ← lowerOnnx mConst { target := .h17 }
    if lowConst.summary.elidedCount < 1 then
      throw "expected constant Cast(INT32) to be folded"
    -- Constant folding bool Not/And
    let gbLogicCf := pbGraph "w3_logic_cf"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbBoolTensor "a" #[1, 1, 1, 4] #[true, false, true, false],
        pbBoolTensor "b" #[1, 1, 1, 4] #[true, true, false, false]]
      #[pbNode "And" "a0" #["a", "b"] #["t"], pbNode "Not" "n0" #["t"] #["y"]]
    let mLogicCf ← parseOnnx (pbWrapModel 17 gbLogicCf)
    let lowLogicCf ← lowerOnnx mLogicCf { target := .h17 }
    if lowLogicCf.summary.elidedCount < 2 then
      throw "expected constant And+Not to be folded"
    pure ()
  ))

  -- 6. Dedicated Negative / Fail-Closed Validation Tests across all Wave 3 families.
  tasks := tasks.push (fun () => checkErr "wave3 neg: Cast missing 'to' attribute rejected (unit)" (do
    lowerVerifiedCastRuntime? "Cast" #[]
  ) "missing required 'to'")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Cast unsupported target STRING(8) rejected (unit)" (do
    classifyCastTarget? #[{ name := "to", attrType := 2, i := 8 }]
  ) "unsupported Cast target")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Cast unsupported target DOUBLE(11) rejected (unit)" (do
    lowerVerifiedCastRuntime? "Cast" #[{ name := "to", attrType := 2, i := 11 }]
  ) "unsupported Cast target")

  for (label, code) in #[("UINT8", 2), ("INT8", 3), ("INT16", 5), ("INT32", 6), ("INT64", 7)] do
    tasks := tasks.push (fun () => checkErr s!"wave3 neg: runtime Cast to {label}({code}) rejected fail-closed" (do
      lowerVerifiedCastRuntime? "Cast" #[{ name := "to", attrType := 2, i := code }]
    ) "runtime Cast to integer")

  tasks := tasks.push (fun () => checkErr "wave3 neg: PRelu non-unidirectional slope broadcast rejected (e2e)" (do
    let gb := pbGraph "w3_bad_prelu"
      #[pbVI "x" #[1, 2, 1, 2], pbVI "s" #[1, 2, 3, 2]] #[pbVI "y" #[1, 2, 3, 2]] #[]
      #[pbNode "PRelu" "p0" #["x", "s"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "not unidirectionally broadcastable")

  tasks := tasks.push (fun () => checkErr "wave3 neg: PRelu constant X + runtime slope rejected (e2e)" (do
    let gb := pbGraph "w3_bad_prelu_cx"
      #[pbVI "s" #[1, 2, 1, 1]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "x" #[1, 2, 2, 2] (Array.replicate 8 1.0)]
      #[pbNode "PRelu" "p0" #["x", "s"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "constant X and runtime slope")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Equal wrong input count rejected (e2e)" (do
    let gb := pbGraph "w3_bad_eq" #[pbVI "a" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Equal" "e0" #["a"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "expected 2 inputs")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Not wrong input count rejected (e2e)" (do
    let gb := pbGraph "w3_bad_not"
      #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Not" "n0" #["a", "b"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "expected 1 input")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Where wrong input count rejected (e2e)" (do
    let gb := pbGraph "w3_bad_where"
      #[pbVI "c" #[1, 2, 2, 2], pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Where" "w0" #["c", "x"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "Where requires 3 inputs")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Compare incompatible broadcast rejected (e2e)" (do
    let gb := pbGraph "w3_bad_gt_bc"
      #[pbVI "a" #[1, 2, 3, 2], pbVI "b" #[1, 4, 3, 2]] #[pbVI "y" #[1, 4, 3, 2]] #[]
      #[pbNode "Greater" "g0" #["a", "b"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible ONNX broadcast")

  tasks := tasks.push (fun () => checkErr "wave3 neg: Logic And incompatible broadcast rejected (e2e)" (do
    let gb := pbGraph "w3_bad_and_bc"
      #[pbVI "a" #[1, 2, 3, 2], pbVI "b" #[1, 2, 5, 2]] #[pbVI "y" #[1, 2, 5, 2]] #[]
      #[pbNode "And" "a0" #["a", "b"] #["y"]]
    lowerOnnx (← parseOnnx (pbWrapModel 17 gb)) {}
  ) "incompatible ONNX broadcast")

  runTasks parallel tasks

end VerifiedOpWave3Tests
