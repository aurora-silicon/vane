module

public import Test.Harness
import Vane.Frontend.VerifiedOp

open Vane.Float16
open Vane.TaskStream
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.OnnxSem
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec

namespace VerifiedOpTests

private def mkF16TensorVal (shape : List Nat) (words : Array UInt16) : TensorVal UInt16 where
  shape := shape
  data := fun i => words.getD i.val 0x0000

private def sampleF16Words : Array UInt16 := #[
  floatToF16 0.5, floatToF16 (-1.25), floatToF16 2.0, floatToF16 0.25,
  floatToF16 1.5, floatToF16 (-0.5), floatToF16 3.0, floatToF16 0.125
]

private def samplePosF16Words : Array UInt16 := #[
  floatToF16 0.5, floatToF16 1.25, floatToF16 2.0, floatToF16 0.25,
  floatToF16 1.5, floatToF16 0.75, floatToF16 3.0, floatToF16 0.125
]

private def tensorValWords (t : TensorVal UInt16) : Array UInt16 :=
  Array.ofFn (n := shapeProd t.shape) fun i => t.data i

public def runVerifiedOpTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Registry shape: verifiedOnnxOps covers exact unary + binary rules, sorted & deduplicated.
  tasks := tasks.push (fun () => checkOk "verified-op: registry covers all 14 unary + 6 binary rules without overlap" (do
    if verifiedUnaryRules.size != 14 then
      throw s!"expected 14 verifiedUnaryRules, got {verifiedUnaryRules.size}"
    if verifiedBinaryRules.size != 6 then
      throw s!"expected 6 verifiedBinaryRules, got {verifiedBinaryRules.size}"
    if verifiedOnnxOps.size != 20 then
      throw s!"expected 20 verifiedOnnxOps, got {verifiedOnnxOps.size}"
    for i in [1:verifiedOnnxOps.size] do
      if !(verifiedOnnxOps[i - 1]! < verifiedOnnxOps[i]!) then
        throw s!"verifiedOnnxOps not strictly sorted at {i}: '{verifiedOnnxOps[i - 1]!}' vs '{verifiedOnnxOps[i]!}'"
    for r in verifiedUnaryRules do
      if lowerVerifiedUnaryOp? r.opType != some r.coreOp then
        throw s!"lowerVerifiedUnaryOp? '{r.opType}' mismatch"
      if (lowerVerifiedBinaryOp? r.opType).isSome then
        throw s!"unary op '{r.opType}' unexpectedly accepted by lowerVerifiedBinaryOp?"
      if !verifiedOnnxOps.contains r.opType then
        throw s!"unary op '{r.opType}' missing from verifiedOnnxOps"
    for r in verifiedBinaryRules do
      if lowerVerifiedBinaryOp? r.opType != some r.binOp then
        throw s!"lowerVerifiedBinaryOp? '{r.opType}' mismatch"
      if (lowerVerifiedUnaryOp? r.opType).isSome then
        throw s!"binary op '{r.opType}' unexpectedly accepted by lowerVerifiedUnaryOp?"
      if !verifiedOnnxOps.contains r.opType then
        throw s!"binary op '{r.opType}' missing from verifiedOnnxOps"
      if !(evalOnnxScalarBinaryFp16? r.onnxOp).isSome then
        throw s!"evalOnnxScalarBinaryFp16? returned none for '{r.opType}'"
    for r in verifiedUnaryRules do
      if !(evalOnnxScalarUnaryFp16? r.onnxOp).isSome then
        throw s!"evalOnnxScalarUnaryFp16? returned none for '{r.opType}'"
    pure ()
  ))

  -- 2. Unknown / legacy opTypes return `none` from both verified registries.
  tasks := tasks.push (fun () => checkOk "verified-op: unknown and legacy opTypes return none" (do
    for op in #["Conv", "MatMul", "Gemm", "Gelu", "Elu", "Clip", "Softmax", "UnknownOp", ""] do
      if (lowerVerifiedUnaryOp? op).isSome then
        throw s!"expected lowerVerifiedUnaryOp? '{op}' = none"
      if (lowerVerifiedBinaryOp? op).isSome then
        throw s!"expected lowerVerifiedBinaryOp? '{op}' = none"
      if (parseOnnxUnaryOp? op).isSome then
        throw s!"expected parseOnnxUnaryOp? '{op}' = none"
      if (parseOnnxBinaryOp? op).isSome then
        throw s!"expected parseOnnxBinaryOp? '{op}' = none"
    pure ()
  ))

  -- 3. End-to-end ONNX lowering & bit-exact FP16 parity for all 14 verified unary ops.
  for r in verifiedUnaryRules do
    tasks := tasks.push (fun () => checkOk s!"verified-op unary e2e + bit-exact: {r.opType}" (do
      let gb := pbGraph s!"vop_{r.opType}"
        #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode r.opType "n0" #["x"] #["y"]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != 1 then
        throw s!"expected 1 core node for {r.opType}, got {lowered.coreGraph.nodes.size}"
      let gotOp := lowered.coreGraph.nodes[0]!.op
      if gotOp != r.coreOp then
        throw s!"expected core op {r.coreOp.pretty}, got {gotOp.pretty}"
      -- Verify bit-exact FP16 output agreement between `evalOnnxUnaryFp16` and `evalCoreFp16Outputs`.
      let ty : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let xVal := mkF16TensorVal [1, 2, 2, 2] samplePosF16Words
      let some yOnnx := evalOnnxUnaryFp16 r.opType xVal ty
        | throw s!"evalOnnxUnaryFp16 returned none for {r.opType}"
      let env : Env UInt16 := fun v => if v == 0 then some xVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {r.opType}"
      if yCore.shape != yOnnx.shape || tensorValWords yCore != tensorValWords yOnnx then
        throw s!"FP16 bit mismatch for {r.opType}"
      -- Verify HWX compilation & static verification succeed on H17.
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 4. End-to-end ONNX lowering & bit-exact FP16 parity for all 6 verified binary ops (including broadcast).
  for r in verifiedBinaryRules do
    tasks := tasks.push (fun () => checkOk s!"verified-op binary e2e + bit-exact: {r.opType}" (do
      let gb := pbGraph s!"vop_{r.opType}"
        #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 1, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
        #[pbNode r.opType "n0" #["a", "b"] #["y"]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      let lowered ← lowerOnnx m { target := .h17, noFuse := true }
      if lowered.coreGraph.nodes.size != 1 then
        throw s!"expected 1 core node for {r.opType}, got {lowered.coreGraph.nodes.size}"
      let gotOp := lowered.coreGraph.nodes[0]!.op
      if gotOp != .elemBinary r.binOp then
        throw s!"expected core op elem_binary({r.binOp.name}), got {gotOp.pretty}"
      let outTy : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
      let aVal := mkF16TensorVal [1, 2, 2, 2] sampleF16Words
      let bVal := mkF16TensorVal [1, 2, 1, 2] (samplePosF16Words.extract 0 4)
      let some yOnnx := evalOnnxBinaryFp16 r.opType aVal bVal outTy
        | throw s!"evalOnnxBinaryFp16 returned none for {r.opType}"
      let env : Env UInt16 := fun v => if v == 0 then some aVal else if v == 1 then some bVal else none
      let some [yCore] := evalCoreFp16Outputs lowered.coreGraph env
        | throw s!"evalCoreFp16Outputs failed for {r.opType}"
      if yCore.shape != yOnnx.shape || tensorValWords yCore != tensorValWords yOnnx then
        throw s!"FP16 bit mismatch for {r.opType}"
      let co ← compileOnnx m { target := .h17, noFuse := true }
      let _ ← verifyCompiledOnnx co
      pure ()
    ))

  -- 5. Negative arity check preserved identically on verified unary & binary ops.
  tasks := tasks.push (fun () => checkErr "verified-op neg: unary Relu with 2 inputs rejected" (do
    let gb := pbGraph "bad_relu" #[pbVI "a" #[1, 2, 2, 2], pbVI "b" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Relu" "r0" #["a", "b"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    lowerOnnx m {}
  ) "expected 1 input")

  tasks := tasks.push (fun () => checkErr "verified-op neg: binary Add with 1 input rejected" (do
    let gb := pbGraph "bad_add" #[pbVI "a" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Add" "a0" #["a"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    lowerOnnx m {}
  ) "expected 2 inputs")

  -- 6. Swish `alpha` attribute validation (unit + end-to-end decodeOnnxToHighGraph).
  tasks := tasks.push (fun () => checkOk "verified-op: Swish omitted alpha and alpha=1.0 succeed" (do
    let rDefault ← lowerVerifiedUnaryOpWithAttrs? "Swish" #[]
    if rDefault != some (.lut (.lut .silu)) then
      throw "expected Swish with omitted alpha to lower to .lut (.lut .silu)"
    let rOne ← lowerVerifiedUnaryOpWithAttrs? "Swish" #[{ name := "alpha", attrType := 1, f := 1.0 }]
    if rOne != some (.lut (.lut .silu)) then
      throw "expected Swish with alpha=1.0 to lower to .lut (.lut .silu)"
    let gb := pbGraph "swish_alpha_one"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Swish" "s0" #["x"] #["y"] #[pbAttrFloat "alpha" 1.0]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let (hg, _, _) ← decodeOnnxToHighGraph m {}
    if hg.nodes.size != 1 || hg.nodes[0]!.op != .core (.lut (.lut .silu)) then
      throw "expected decodeOnnxToHighGraph Swish(alpha=1.0) to emit 1 silu node"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "verified-op neg: Swish alpha=2.0 rejected by lowerVerifiedUnaryOpWithAttrs?" (do
    lowerVerifiedUnaryOpWithAttrs? "Swish" #[{ name := "alpha", attrType := 1, f := 2.0 }]
  ) "alpha=1.0")

  tasks := tasks.push (fun () => checkErr "verified-op neg: Swish alpha=0.5 rejected by lowerVerifiedUnaryOpWithAttrs?" (do
    lowerVerifiedUnaryOpWithAttrs? "Swish" #[{ name := "alpha", attrType := 1, f := 0.5 }]
  ) "alpha=1.0")

  tasks := tasks.push (fun () => checkErr "verified-op neg: Swish alpha=NaN rejected by lowerVerifiedUnaryOpWithAttrs?" (do
    lowerVerifiedUnaryOpWithAttrs? "Swish" #[{ name := "alpha", attrType := 1, f := 0.0 / 0.0 }]
  ) "alpha=1.0")

  tasks := tasks.push (fun () => checkErr "verified-op neg: Swish non-float alpha rejected by lowerVerifiedUnaryOpWithAttrs?" (do
    lowerVerifiedUnaryOpWithAttrs? "Swish" #[{ name := "alpha", attrType := 2, i := 1 }]
  ) "alpha=1.0")

  tasks := tasks.push (fun () => checkErr "verified-op neg: e2e decodeOnnxToHighGraph rejects Swish alpha=2.0" (do
    let gb := pbGraph "swish_bad_alpha"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Swish" "s0" #["x"] #["y"] #[pbAttrFloat "alpha" 2.0]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    decodeOnnxToHighGraph m {}
  ) "alpha=1.0")

  tasks := tasks.push (fun () => checkErr "verified-op neg: e2e decodeOnnxToHighGraph rejects Swish int alpha=1" (do
    let gb := pbGraph "swish_int_alpha"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Swish" "s0" #["x"] #["y"] #[pbAttrInt "alpha" 1]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    decodeOnnxToHighGraph m {}
  ) "alpha=1.0")

  runTasks parallel tasks

end VerifiedOpTests
