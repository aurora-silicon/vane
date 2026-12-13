module

public import Test.Harness
import Vane.Spec.FrozenVerifiedOpWave2

open Vane.Float16
open Vane.TaskStream
open Vane.Lut
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpWave2Tests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def sampleF16Words : Array UInt16 := #[
  floatToF16 (-2.5), floatToF16 (-1.25), floatToF16 (-0.5), floatToF16 0.0,
  floatToF16 0.25, floatToF16 0.5, floatToF16 1.5, floatToF16 3.0
]

private def samplePosF16Words : Array UInt16 := #[
  floatToF16 0.25, floatToF16 0.5, floatToF16 0.75, floatToF16 1.0,
  floatToF16 1.5, floatToF16 2.0, floatToF16 3.0, floatToF16 4.0
]

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

private def pbBoolTensor (name : String) (dims : Array Int) (vals : Array Bool) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for b in vals do
    raw := raw.push (if b then 1 else 0)
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxBool
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

public def runVerifiedOpWave2Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Registry shape: verifiedOnnxOpsWave2 has 14 strictly sorted ops, disjoint from Wave 1,
  --    and each op belongs to exactly one of the 4 Wave 2 families.
  tasks := tasks.push (fun () => checkOk "wave2: registry has 14 sorted ops disjoint from Wave 1 and partitioned cleanly across 4 families" (do
    if verifiedOnnxOpsWave2.size != 14 then
      throw s!"expected 14 verifiedOnnxOpsWave2, got {verifiedOnnxOpsWave2.size}"
    for i in [1:verifiedOnnxOpsWave2.size] do
      if !(verifiedOnnxOpsWave2[i - 1]! < verifiedOnnxOpsWave2[i]!) then
        throw s!"verifiedOnnxOpsWave2 not strictly sorted at {i}: '{verifiedOnnxOpsWave2[i - 1]!}' vs '{verifiedOnnxOpsWave2[i]!}'"
    for op in verifiedOnnxOpsWave2 do
      if verifiedOnnxOps.contains op then
        throw s!"Wave 2 op '{op}' overlaps with Wave 1 verifiedOnnxOps"
      let cnt :=
        (if (parseParamUnaryCoreOp? op).isSome then 1 else 0) +
        (if (parseCompositeUnaryCoreOp? op).isSome then 1 else 0) +
        (if (parseHighUnaryOp? op).isSome then 1 else 0) +
        (if isVerifiedPassthroughOp op then 1 else 0)
      if cnt != 1 then
        throw s!"Wave 2 op '{op}' matched {cnt} families (expected 1)"
    for op in #["Conv", "MatMul", "Gemm", "Relu", "Add", "Softmax", "UnknownOp", ""] do
      if (parseParamUnaryCoreOp? op).isSome || (parseCompositeUnaryCoreOp? op).isSome ||
         (parseHighUnaryOp? op).isSome || isVerifiedPassthroughOp op then
        throw s!"non-Wave-2 op '{op}' unexpectedly matched Wave 2 dispatcher"
    pure ()
  ))

  -- 2. Family 1 (Elu, LeakyRelu, HardSigmoid, Clip): bit-exact CoreIR parity + HWX verify.
  let paramCases : Array (String × String × Array OnnxAttribute × Option Float × Option Float × Array ProtoBuilder × Array String) := #[
    ("Elu(default)", "Elu", #[], none, none, #[], #["x"]),
    ("Elu(alpha=0.5)", "Elu", #[{ name := "alpha", attrType := 1, f := 0.5 }], none, none, #[], #["x"]),
    ("LeakyRelu(default)", "LeakyRelu", #[], none, none, #[], #["x"]),
    ("LeakyRelu(alpha=0.2)", "LeakyRelu",
      #[{ name := "alpha", attrType := 1, f := Float32.toFloat (Float.toFloat32 0.2) }],
      none, none, #[], #["x"]),
    ("HardSigmoid(default)", "HardSigmoid", #[], none, none, #[], #["x"]),
    ("HardSigmoid(0.25,0.4)", "HardSigmoid",
      #[{ name := "alpha", attrType := 1, f := 0.25 },
        { name := "beta", attrType := 1, f := Float32.toFloat (Float.toFloat32 0.4) }],
      none, none, #[], #["x"]),
    ("Clip(0,6 -> relu6)", "Clip", #[], some 0.0, some 6.0,
      #[pbF32Tensor "lo" #[] #[0.0], pbF32Tensor "hi" #[] #[6.0]], #["x", "lo", "hi"]),
    ("Clip(-1.5,2.5)", "Clip", #[], some (-1.5), some 2.5,
      #[pbF32Tensor "lo" #[] #[-1.5], pbF32Tensor "hi" #[] #[2.5]], #["x", "lo", "hi"]),
    ("Clip(attrs -1,1)", "Clip",
      #[{ name := "min", attrType := 1, f := -1.0 }, { name := "max", attrType := 1, f := 1.0 }],
      none, none, #[], #["x"])
  ]
  for (label, opType, attrs, optMin?, optMax?, inits, inpNames) in paramCases do
    tasks := tasks.push (fun () => checkOk s!"wave2 param CoreOp e2e + bit-exact: {label}" (do
      let some cop ← lowerVerifiedParamUnaryCoreOp? opType attrs optMin? optMax?
        | throw s!"lowerVerifiedParamUnaryCoreOp? returned none for {label}"
      let pbAttrs := attrs.map fun a => pbAttrFloat a.name a.f
      let gb := pbGraph s!"w2_{opType}" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
        inits #[pbNode opType "n0" inpNames #["y"] pbAttrs]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != 1 || lowered.coreGraph.nodes[0]!.op != cop then
        throw s!"coreGraph op mismatch for {label}: expected {cop.pretty}"
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let xVal := mkF16TensorVal [1, 2, 2, 2] sampleF16Words
      let some ySpec := evalWave2ParamUnaryFp16 opType attrs optMin? optMax? xVal ty
        | throw s!"evalWave2ParamUnaryFp16 returned none for {label}"
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {label}"
      if yCore.shape != ySpec.shape || tensorValWords yCore != tensorValWords ySpec then
        throw s!"FP16 bit mismatch for {label}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 3. Family 2 (Gelu, Pow across all 5 exponents): HighIR + CoreIR bit-exact parity + HWX verify.
  let highCases : Array (String × String × Array OnnxAttribute × Option Float × Array ProtoBuilder × Array String × Array UInt16) := #[
    ("Gelu(default)", "Gelu", #[], none, #[], #["x"], sampleF16Words),
    ("Gelu(none)", "Gelu", #[{ name := "approximate", attrType := 3, s := "none".toUTF8 }],
      none, #[], #["x"], sampleF16Words),
    ("Pow(2.0)", "Pow", #[], some 2.0, #[pbF32Tensor "e" #[] #[2.0]], #["x", "e"], sampleF16Words),
    ("Pow(1.0)", "Pow", #[], some 1.0, #[pbF32Tensor "e" #[] #[1.0]], #["x", "e"], sampleF16Words),
    ("Pow(0.5)", "Pow", #[], some 0.5, #[pbF32Tensor "e" #[] #[0.5]], #["x", "e"], samplePosF16Words),
    ("Pow(-0.5)", "Pow", #[], some (-0.5), #[pbF32Tensor "e" #[] #[-0.5]], #["x", "e"], samplePosF16Words),
    ("Pow(-1.0)", "Pow", #[], some (-1.0), #[pbF32Tensor "e" #[] #[-1.0]], #["x", "e"], samplePosF16Words)
  ]
  for (label, opType, attrs, optExp?, inits, inpNames, words) in highCases do
    tasks := tasks.push (fun () => checkOk s!"wave2 HighOp e2e + bit-exact: {label}" (do
      let some hop ← lowerVerifiedHighUnaryOp? opType attrs optExp?
        | throw s!"lowerVerifiedHighUnaryOp? returned none for {label}"
      let pbAttrs := attrs.map fun a => pbAttrString a.name (String.fromUTF8! a.s)
      let gb := pbGraph s!"w2_{opType}" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
        inits #[pbNode opType "n0" inpNames #["y"] pbAttrs]
      let m ← parseVerifiedOnnx (pbWrapModel 20 gb)
      let (hg, _, _) ← decodeOnnxToHighGraph m { target := .h17 }
      if hg.nodes.size != 1 || hg.nodes[0]!.op != hop then
        throw s!"highGraph op mismatch for {label}: expected {hop.pretty}"
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let xVal := mkF16TensorVal [1, 2, 2, 2] words
      let some ySpec := evalWave2HighUnaryFp16 opType attrs optExp? xVal ty
        | throw s!"evalWave2HighUnaryFp16 returned none for {label}"
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      let some [yHigh] := evalGraphOutputs wave2HighFp16Sem hg env
        | throw s!"wave2HighFp16Sem failed for {label}"
      if yHigh.shape != ySpec.shape || tensorValWords yHigh != tensorValWords ySpec then
        throw s!"HighIR FP16 bit mismatch for {label}"
      let some steps := decomposeWave2HighTemplates hop
        | throw s!"decomposeWave2HighTemplates returned none for {label}"
      let some [yCore] := evalCoreFp16Outputs (mkWave2CoreGraph .h17 steps ty) env
        | throw s!"decomposed CoreIR eval failed for {label}"
      if yCore.shape != ySpec.shape || tensorValWords yCore != tensorValWords ySpec then
        throw s!"CoreIR FP16 bit mismatch for {label}"
      -- Compile & verify HWX (skip Pow(1.0) which elides to empty graph unless followed by op)
      if optExp? != some 1.0 then
        let co ← compileOnnx m { target := .h17, noFuse := true }
        let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 4. Family 3 (HardSwish, Mish, Selu, Celu, Softsign, Shrink): multi-node CoreIR bit-exact parity + HWX verify.
  let compositeCases : Array (String × String × Array OnnxAttribute × Nat) := #[
    ("HardSwish", "HardSwish", #[], 2),
    ("Mish", "Mish", #[], 3),
    ("Selu(default)", "Selu", #[], 2),
    ("Selu(gamma=1.0)", "Selu", #[{ name := "gamma", attrType := 1, f := 1.0 }], 1),
    ("Celu(alpha=1.0)", "Celu", #[{ name := "alpha", attrType := 1, f := 1.0 }], 1),
    ("Celu(alpha=0.5)", "Celu", #[{ name := "alpha", attrType := 1, f := 0.5 }], 5),
    ("Celu(alpha=2.0)", "Celu", #[{ name := "alpha", attrType := 1, f := 2.0 }], 5),
    ("Softsign", "Softsign", #[], 3),
    ("Shrink(bias=0.0,lambd=0.5)", "Shrink",
      #[{ name := "bias", attrType := 1, f := 0.0 }, { name := "lambd", attrType := 1, f := 0.5 }], 8),
    ("Shrink(bias=0.25,lambd=0.5)", "Shrink",
      #[{ name := "bias", attrType := 1, f := 0.25 }, { name := "lambd", attrType := 1, f := 0.5 }], 11)
  ]
  for (label, opType, attrs, wantNodes) in compositeCases do
    tasks := tasks.push (fun () => checkOk s!"wave2 composite CoreOp e2e + bit-exact: {label}" (do
      let some steps ← lowerVerifiedCompositeUnaryCoreOp? opType attrs
        | throw s!"lowerVerifiedCompositeUnaryCoreOp? returned none for {label}"
      if steps.size != wantNodes then
        throw s!"expected {wantNodes} template steps for {label}, got {steps.size}"
      let pbAttrs := attrs.map fun a => pbAttrFloat a.name a.f
      let gb := pbGraph s!"w2_{opType}" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
        #[] #[pbNode opType "n0" #["x"] #["y"] pbAttrs]
      let m ← parseVerifiedOnnx (pbWrapModel 18 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != wantNodes then
        throw s!"expected {wantNodes} core nodes for {label}, got {lowered.coreGraph.nodes.size}"
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let xVal := mkF16TensorVal [1, 2, 2, 2] sampleF16Words
      let some ySpec := evalWave2CompositeUnaryFp16 opType attrs xVal ty
        | throw s!"evalWave2CompositeUnaryFp16 returned none for {label}"
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {label}"
      let some [yTpl] := evalCoreFp16Outputs (mkWave2CoreGraph .h17 steps ty) env
        | throw s!"mkWave2CoreGraph eval failed for {label}"
      if yCore.shape != ySpec.shape || tensorValWords yCore != tensorValWords ySpec then
        throw s!"lowered CoreIR FP16 bit mismatch for {label}"
      if yTpl.shape != ySpec.shape || tensorValWords yTpl != tensorValWords ySpec then
        throw s!"template CoreIR FP16 bit mismatch for {label}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 5. Family 4 (Identity, Dropout inference mode): passthrough elision + HWX verify.
  tasks := tasks.push (fun () => checkOk "wave2 passthrough: Identity and Dropout(training_mode=false) elide cleanly" (do
    if !isVerifiedPassthroughOp "Identity" || !isVerifiedPassthroughOp "Dropout" then
      throw "expected Identity and Dropout to be verified passthrough ops"
    if (← checkVerifiedPassthroughMode "Identity" none) != true then
      throw "Identity passthrough mode check failed"
    if (← checkVerifiedPassthroughMode "Dropout" (some false)) != true then
      throw "Dropout(false) passthrough mode check failed"
    let gb := pbGraph "w2_passthrough"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "ratio" #[] #[0.25], pbBoolTensor "tm" #[] #[false]]
      #[
        pbNode "Identity" "id0" #["x"] #["t0"],
        pbNode "Dropout" "dr0" #["t0", "ratio", "tm"] #["t1", "unused_mask"],
        pbNode "Relu" "r0" #["t1"] #["y"]
      ]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let lowered ← lowerOnnx m { target := .h17, noFuse := true }
    if lowered.coreGraph.nodes.size != 1 || lowered.coreGraph.nodes[0]!.op != .lut .relu then
      throw s!"expected Identity+Dropout to elide leaving only Relu, got {lowered.coreGraph.nodes.size} nodes"
    let co ← compileOnnx m { target := .h17, noFuse := true }
    let _ ← verifyCompiledOnnx co
    pure ()
  ))

  -- 6. Dedicated Negative / Fail-Closed Validation Tests across all 4 Wave 2 families.
  tasks := tasks.push (fun () => checkErr "wave2 neg: HardSigmoid alpha <= 0 rejected" (do
    lowerVerifiedParamUnaryCoreOp? "HardSigmoid" #[{ name := "alpha", attrType := 1, f := 0.0 }]
  ) "alpha must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "wave2 neg: HardSigmoid alpha = -0.2 rejected (e2e)" (do
    let gb := pbGraph "bad_hsig" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "HardSigmoid" "h0" #["x"] #["y"] #[pbAttrFloat "alpha" (-0.2)]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "alpha must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Clip min > max rejected" (do
    lowerVerifiedParamUnaryCoreOp? "Clip" #[] (some 2.0) (some 1.0)
  ) "min <= max")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Clip missing bounds rejected" (do
    lowerVerifiedParamUnaryCoreOp? "Clip" #[] none none
  ) "constant min and max bounds")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Elu NaN alpha rejected" (do
    lowerVerifiedParamUnaryCoreOp? "Elu" #[{ name := "alpha", attrType := 1, f := 0.0 / 0.0 }]
  ) "must be finite")

  tasks := tasks.push (fun () => checkErr "wave2 neg: LeakyRelu overflowing alpha rejected" (do
    lowerVerifiedParamUnaryCoreOp? "LeakyRelu" #[{ name := "alpha", attrType := 1, f := 1e10 }]
  ) "overflows finite fp16")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Celu alpha <= 0 rejected" (do
    lowerVerifiedCompositeUnaryCoreOp? "Celu" #[{ name := "alpha", attrType := 1, f := -0.5 }]
  ) "alpha must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Shrink lambd < 0 rejected" (do
    lowerVerifiedCompositeUnaryCoreOp? "Shrink" #[{ name := "lambd", attrType := 1, f := -0.1 }]
  ) "lambd must be finite and >= 0")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Gelu approximate='tanh' rejected" (do
    lowerVerifiedHighUnaryOp? "Gelu" #[{ name := "approximate", attrType := 3, s := "tanh".toUTF8 }]
  ) "approximate='tanh' is not supported")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Gelu invalid approximate rejected (e2e)" (do
    let gb := pbGraph "bad_gelu" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Gelu" "g0" #["x"] #["y"] #[pbAttrString "approximate" "approx_bad"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 20 gb)) {}
  ) "unsupported approximate")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Pow unsupported exponent 3.0 rejected" (do
    lowerVerifiedHighUnaryOp? "Pow" #[] (some 3.0)
  ) "unsupported Pow exponent")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Pow missing constant exponent rejected" (do
    lowerVerifiedHighUnaryOp? "Pow" #[] none
  ) "constant scalar")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Dropout training_mode=true rejected (unit)" (do
    checkVerifiedPassthroughMode "Dropout" (some true)
  ) "training_mode=true")

  tasks := tasks.push (fun () => checkErr "wave2 neg: Dropout training_mode=true rejected (e2e)" (do
    let gb := pbGraph "bad_dropout" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "r" #[] #[0.5], pbBoolTensor "tm" #[] #[true]]
      #[pbNode "Dropout" "d0" #["x", "r", "tm"] #["y"]]
    lowerOnnx (← parseVerifiedOnnx (pbWrapModel 17 gb)) {}
  ) "training_mode=true")

  runTasks parallel tasks

end VerifiedOpWave2Tests
