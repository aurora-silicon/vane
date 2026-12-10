module

public import Test.Harness

namespace CompareWhereE2ETests

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.View
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower
open Vane.Spec.Machine

-- ============================================================================
-- Local ONNX Protobuf Builders & Exact FP16 Surface / Reference Helpers
-- ============================================================================

private def pbBoolTensor (name : String) (dims : Array Int) (vals : Array Bool) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for b in vals do
    raw := raw.push (if b then 1 else 0)
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxBool
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

private def pbI32Tensor (name : String) (dims : Array Int) (vals : Array Int) : ProtoBuilder :=
  (((ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxInt32).writePackedInt64 1 dims).writePackedInt32 5 vals

/-- Pack a contiguous `[1, C, H, W]` fp16 array into a 64B-row-aligned ANE surface `ByteArray`. -/
private def packSurfaceFp16 (sh : Shape4D) (vals : Array UInt16) : Except String ByteArray := do
  let expected := sh.c * sh.h * sh.w
  if vals.size != expected then
    throw s!"packSurfaceFp16: expected {expected} elements for {repr sh}, got {vals.size}"
  let rowSt := sh.rowStride
  let planeSt := sh.planeStride
  let mut bs := zeroBytes sh.span
  for c in [:sh.c] do
    for y in [:sh.h] do
      for x in [:sh.w] do
        let w := vals[(c * sh.h + y) * sh.w + x]!
        let off := c * planeSt + y * rowSt + 2 * x
        bs ← putU16LE bs off w
  pure bs

/-- Unpack a 64B-row-aligned ANE surface `ByteArray` into a contiguous `[1, C, H, W]` fp16 array. -/
private def unpackSurfaceFp16 (sh : Shape4D) (bs : ByteArray) : Except String (Array UInt16) := do
  if bs.size != sh.span then
    throw s!"unpackSurfaceFp16: surface size {bs.size} != expected span {sh.span} for {repr sh}"
  let rowSt := sh.rowStride
  let planeSt := sh.planeStride
  let mut out : Array UInt16 := Array.mkEmpty (sh.c * sh.h * sh.w)
  for c in [:sh.c] do
    for y in [:sh.h] do
      for x in [:sh.w] do
        let off := c * planeSt + y * rowSt + 2 * x
        let w ← readU16LE bs off
        out := out.push w
  pure out

/-- Verify a compiled multi-input ONNX model and simulate its raw HWX bytes through
    `Vane.Spec.Machine.runBytes` (the exact machine model behind `vane sim-hwx`). -/
private def verifyAndSimOnnxMulti
    (co : CompiledOnnx) (inSpecs : Array (Shape4D × Array UInt16)) (outSh : Shape4D) :
    Except String (Array UInt16) := do
  let _ ← verifyCompiledOnnx co
  if co.lowered.summary.outputShape != outSh then
    throw s!"outputShape {repr co.lowered.summary.outputShape} != expected {repr outSh}"
  let mut inBytes : Array ByteArray := Array.mkEmpty inSpecs.size
  for (sh, vals) in inSpecs do
    inBytes := inBytes.push (← packSurfaceFp16 sh vals)
  let outs ← Vane.Spec.Machine.runBytes co.compiled.hwx inBytes
  let some outBytes := outs[0]?
    | throw "Vane.Spec.Machine.runBytes returned no output surface"
  unpackSurfaceFp16 outSh outBytes

private def verifyAndSimOnnx1
    (co : CompiledOnnx) (inSh outSh : Shape4D) (xVals : Array UInt16) :
    Except String (Array UInt16) :=
  verifyAndSimOnnxMulti co #[(inSh, xVals)] outSh

private def checkBitsExact (got exp : Array UInt16) (label : String) : Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  for i in [:got.size] do
    if got[i]! != exp[i]! then
      throw s!"{label}: fp16 bit mismatch at idx={i}: got={toHex got[i]!.toNat} ({f16ToFloat got[i]!}) != exp={toHex exp[i]!.toNat} ({f16ToFloat exp[i]!})"

private def f16BoolBit (b : Bool) : UInt16 :=
  if b then f16PosOne else f16PosZero

private def f16IsNonZero (u : UInt16) : Bool :=
  (u &&& 0x7fff) != 0

private def f16CanonZero (u : UInt16) : UInt16 :=
  if u == f16NegZero then f16PosZero else u

private def bcastIdx4D (sh : Shape4D) (c y x : Nat) : Nat :=
  let cc := if sh.c == 1 then 0 else c
  let yy := if sh.h == 1 then 0 else y
  let xx := if sh.w == 1 then 0 else x
  (cc * sh.h + yy) * sh.w + xx

private def refCompare4D
    (op : String) (shA shB outSh : Shape4D) (a b : Array UInt16) : Array UInt16 := Id.run do
  let mut out : Array UInt16 := Array.mkEmpty (outSh.c * outSh.h * outSh.w)
  for c in [:outSh.c] do
    for y in [:outSh.h] do
      for x in [:outSh.w] do
        let va := f16ToFloat a[bcastIdx4D shA c y x]!
        let vb := f16ToFloat b[bcastIdx4D shB c y x]!
        let ok : Bool := match op with
          | "Equal" => va == vb
          | "Greater" => va > vb
          | "Less" => va < vb
          | "GreaterOrEqual" => va >= vb
          | _ => va <= vb
        out := out.push (f16BoolBit ok)
  return out

private def refLogic4D
    (op : String) (shA shB outSh : Shape4D) (a b : Array UInt16) : Array UInt16 := Id.run do
  let mut out : Array UInt16 := Array.mkEmpty (outSh.c * outSh.h * outSh.w)
  for c in [:outSh.c] do
    for y in [:outSh.h] do
      for x in [:outSh.w] do
        let ba := f16IsNonZero a[bcastIdx4D shA c y x]!
        let bb := f16IsNonZero b[bcastIdx4D shB c y x]!
        let ok : Bool := match op with
          | "And" => ba && bb
          | "Or" => ba || bb
          | _ => ba != bb
        out := out.push (f16BoolBit ok)
  return out

private def refWhere4D
    (shC shX shY outSh : Shape4D) (cond x y : Array UInt16) : Array UInt16 := Id.run do
  let mut out : Array UInt16 := Array.mkEmpty (outSh.c * outSh.h * outSh.w)
  for c in [:outSh.c] do
    for r in [:outSh.h] do
      for col in [:outSh.w] do
        let bc := f16IsNonZero cond[bcastIdx4D shC c r col]!
        let v := if bc then x[bcastIdx4D shX c r col]! else y[bcastIdx4D shY c r col]!
        out := out.push (f16CanonZero v)
  return out

private def refArgExtremum4D
    (sh : Shape4D) (x : Array UInt16) (axis : Nat) (isMax selectLast : Bool) : Array UInt16 := Id.run do
  let outC := if axis == 1 then 1 else sh.c
  let outH := if axis == 2 then 1 else sh.h
  let outW := if axis == 3 then 1 else sh.w
  let d := if axis == 1 then sh.c else if axis == 2 then sh.h else if axis == 3 then sh.w else 1
  let mut out : Array UInt16 := Array.mkEmpty (outC * outH * outW)
  for c in [:outC] do
    for r in [:outH] do
      for col in [:outW] do
        let mut bestIdx : Nat := 0
        let mut bestVal : Float := 0.0
        for k in [:d] do
          let ic := if axis == 1 then k else c
          let ir := if axis == 2 then k else r
          let ix := if axis == 3 then k else col
          let v := f16ToFloat x[(ic * sh.h + ir) * sh.w + ix]!
          if k == 0 then
            bestVal := v
            bestIdx := 0
          else
            let better : Bool :=
              if isMax then (if selectLast then v >= bestVal else v > bestVal)
              else (if selectLast then v <= bestVal else v < bestVal)
            if better then
              bestVal := v
              bestIdx := k
        out := out.push (floatToF16CanonicalZero (Float.ofNat bestIdx))
  return out

-- ============================================================================
-- Phase D End-to-End Test Suite
-- ============================================================================

public def runCompareWhereE2ETests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- 1. All 5 Comparisons: exact ties, -0.0 vs +0.0, subnormals, 1-ULP deltas,
  --    negatives, and large opposite-sign overflow deltas (H16 & H17 HWX sim)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD Compare (5 ops): ties, -0.0/+0.0, subnormals, 1-ULP & large deltas bit-exact HWX sim (H16 & H17)" (do
    let sh : Shape4D := { n := 1, c := 2, h := 2, w := 6 }
    -- 24 carefully crafted pairs exercising every IEEE-754 fp16 edge case
    let aVals : Array UInt16 := #[
      f16PosZero, f16PosZero, f16NegZero, f16PosOne, floatToF16 (-2.5), 0x7bff,       -- ties (+0/+0, +0/-0, -0/+0, 1/1, -2.5/-2.5, max/max)
      0xfbff,     f16PosZero, floatToF16 0.25, f16PosZero, f16PosZero, f16MinSubnormal, -- -max/-max, 0 vs 0.25, 0.25 vs 0, 0 vs +sub, 0 vs -sub, +sub vs -sub
      f16PosOne,  0x3c01,     f16NegOne,  0xbc01,    floatToF16 (-0.5), floatToF16 0.5, -- 1.0 vs 1+ulp, 1+ulp vs 1.0, -1 vs -1-ulp, -1-ulp vs -1, -0.5 vs 0.5, 0.5 vs -0.5
      floatToF16 40000.0, floatToF16 (-40000.0), 0x7bff, 0xfbff, floatToF16 (-3.25), floatToF16 12.5 -- large opposite-sign overflow deltas + normals
    ]
    let bVals : Array UInt16 := #[
      f16PosZero, f16NegZero, f16PosZero, f16PosOne, floatToF16 (-2.5), 0x7bff,
      0xfbff,     floatToF16 0.25, f16PosZero, f16MinSubnormal, f16NegMinSubnormal, f16NegMinSubnormal,
      0x3c01,     f16PosOne,  0xbc01,     f16NegOne, floatToF16 0.5, floatToF16 (-0.5),
      floatToF16 (-40000.0), floatToF16 40000.0, 0xfbff, 0x7bff, floatToF16 (-3.0), floatToF16 12.25
    ]
    let ops := #["Equal", "Greater", "Less", "GreaterOrEqual", "LessOrEqual"]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for op in ops do
      let exp := refCompare4D op sh sh sh aVals bVals
      let gb := pbGraph s!"cmp_{op}"
        #[pbVI "a" #[1, 2, 2, 6], pbVI "b" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
        #[pbNode op "c0" #["a", "b"] #["y"]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnxMulti co #[(sh, aVals), (sh, bVals)] sh
          checkBitsExact got exp s!"cmp_{op} ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 2. Comparisons: 4D broadcasting (runtime x runtime, runtime x const, const x runtime)
  --    & exact IEEE-754 constant folding
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD Compare: 4D broadcast (rt x rt, rt x const, const x rt) & constant folding bit-exact HWX sim (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    -- Runtime x Runtime 4D broadcast: [1,2,1,4] op [1,1,3,4] -> [1,2,3,4]
    let shA : Shape4D := { n := 1, c := 2, h := 1, w := 4 }
    let shB : Shape4D := { n := 1, c := 1, h := 3, w := 4 }
    let shOut : Shape4D := { n := 1, c := 2, h := 3, w := 4 }
    let aVals := #[-1.0, 0.0, 0.5, 2.0, -0.0, 1.0, 1.0009765625, -3.0].map floatToF16
    let bVals := #[
      -1.0, 0.0, 1.0, 2.0,
      0.0,  0.5, 1.0009765625, -3.0,
      -2.0, 0.0, 0.5, 4.0
    ].map floatToF16
    for op in #["Equal", "Greater", "Less", "GreaterOrEqual", "LessOrEqual"] do
      let exp := refCompare4D op shA shB shOut aVals bVals
      let gb := pbGraph s!"cmp_bcast_{op}"
        #[pbVI "a" #[1, 2, 1, 4], pbVI "b" #[1, 1, 3, 4]] #[pbVI "y" #[1, 2, 3, 4]] #[]
        #[pbNode op "c0" #["a", "b"] #["y"]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnxMulti co #[(shA, aVals), (shB, bVals)] shOut
          checkBitsExact got exp s!"cmp_bcast_{op} ({tgt.name})")

    -- Runtime x Scalar/Channel Constant & Constant x Runtime
    let shX : Shape4D := { n := 1, c := 2, h := 2, w := 4 }
    let xVals := #[
      -2.0, -0.5, -0.0, 0.0, 0.5, 1.0, 1.0009765625, 3.0,
      -1.0, 0.0,  0.5,  1.0, 1.5, 2.0, -0.25, 0.25
    ].map floatToF16
    let cScalar : Array UInt16 := #[floatToF16 0.5]
    let shSc : Shape4D := { n := 1, c := 1, h := 1, w := 1 }
    let expGtSc := refCompare4D "Greater" shX shSc shX xVals cScalar
    let gGtSc := pbGraph "cmp_gt_scalar"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbF32Tensor "c" #[] #[0.5]]
      #[pbNode "Greater" "c0" #["x", "c"] #["y"]]
    let mGtSc ← parseVerifiedOnnx (pbWrapModel 17 gGtSc)

    let cChanF := #[-0.5, 1.0]
    let cChan := cChanF.map floatToF16
    let shCh : Shape4D := { n := 1, c := 2, h := 1, w := 1 }
    let expLeCh := refCompare4D "LessOrEqual" shCh shX shX cChan xVals
    let gLeCh := pbGraph "cmp_le_const_lhs"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbF32Tensor "c" #[1, 2, 1, 1] cChanF]
      #[pbNode "LessOrEqual" "c0" #["c", "x"] #["y"]]
    let mLeCh ← parseVerifiedOnnx (pbWrapModel 17 gLeCh)

    -- Constant-folded comparisons (const x const -> graph output)
    let cfA := #[-0.0, 1.0, 2.0, -3.0]
    let cfB := #[0.0, 1.0009765625, 2.0, -4.0]
    let shCf : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let expCfEq := #[f16PosOne, f16PosZero, f16PosOne, f16PosZero]
    let gCfEq := pbGraph "cmp_cf_eq"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "a" #[1, 1, 1, 4] cfA, pbF32Tensor "b" #[1, 1, 1, 4] cfB]
      #[pbNode "Equal" "eq0" #["a", "b"] #["y"]]
    let mCfEq ← parseVerifiedOnnx (pbWrapModel 17 gCfEq)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mGtSc { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shX shX xVals) expGtSc s!"gt_scalar ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mLeCh { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shX shX xVals) expLeCh s!"le_const_lhs ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfEq { target := tgt }
        if co.lowered.summary.elidedCount < 1 then
          throw s!"cmp_cf_eq: expected elidedCount >= 1, got {co.lowered.summary.elidedCount}"
        checkBitsExact (← verifyAndSimOnnx1 co shCf shCf #[0, 0, 0, 0]) expCfEq s!"cmp_cf_eq ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 3. Logical Ops (Not, And, Or, Xor): non-binary truthy inputs, -0.0,
  --    subnormals, 4D broadcasting, BOOL initializers, and constant folding
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD Logic (Not, And, Or, Xor): truthy inputs, -0.0, subnormals, 4D broadcast & const fold (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh : Shape4D := { n := 1, c := 2, h := 2, w := 4 }
    let aVals : Array UInt16 := #[
      f16PosZero, f16NegZero, f16MinSubnormal, f16NegMinSubnormal,
      floatToF16 (-3.5), floatToF16 0.25, f16PosOne, floatToF16 42.0,
      f16PosZero, floatToF16 (-0.5), f16NegZero, 0x7bff,
      0xfbff, f16PosZero, floatToF16 2.0, f16NegOne
    ]
    let bVals : Array UInt16 := #[
      f16PosZero, f16PosOne, f16NegZero, floatToF16 (-1.5),
      f16PosZero, floatToF16 7.0, f16MinSubnormal, f16NegZero,
      floatToF16 (-2.0), f16PosZero, f16NegMinSubnormal, f16PosOne,
      f16NegZero, f16NegZero, floatToF16 (-9.0), floatToF16 0.125
    ]

    -- Not (runtime)
    let expNot := aVals.map fun u => f16BoolBit (!f16IsNonZero u)
    let gNot := pbGraph "logic_not" #[pbVI "a" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]] #[]
      #[pbNode "Not" "n0" #["a"] #["y"]]
    let mNot ← parseVerifiedOnnx (pbWrapModel 17 gNot)
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mNot { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh sh aVals) expNot s!"not ({tgt.name})")

    -- And, Or, Xor (runtime same-shape + runtime 4D broadcast)
    let shBA : Shape4D := { n := 1, c := 2, h := 1, w := 4 }
    let shBB : Shape4D := { n := 1, c := 1, h := 3, w := 4 }
    let shBO : Shape4D := { n := 1, c := 2, h := 3, w := 4 }
    let baVals : Array UInt16 := #[f16PosZero, f16NegZero, f16MinSubnormal, floatToF16 (-4.0),
                                   floatToF16 3.0, f16PosZero, f16NegMinSubnormal, f16PosOne]
    let bbVals : Array UInt16 := #[
      f16PosZero, floatToF16 2.0, f16NegZero, floatToF16 (-1.0),
      f16PosOne,  f16PosZero,     f16PosOne,  f16PosZero,
      floatToF16 (-0.25), floatToF16 5.0, f16PosZero, f16NegZero
    ]
    for op in #["And", "Or", "Xor"] do
      let expSame := refLogic4D op sh sh sh aVals bVals
      let gSame := pbGraph s!"logic_{op}"
        #[pbVI "a" #[1, 2, 2, 4], pbVI "b" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]] #[]
        #[pbNode op "l0" #["a", "b"] #["y"]]
      let mSame ← parseVerifiedOnnx (pbWrapModel 17 gSame)

      let expBc := refLogic4D op shBA shBB shBO baVals bbVals
      let gBc := pbGraph s!"logic_bc_{op}"
        #[pbVI "a" #[1, 2, 1, 4], pbVI "b" #[1, 1, 3, 4]] #[pbVI "y" #[1, 2, 3, 4]] #[]
        #[pbNode op "l0" #["a", "b"] #["y"]]
      let mBc ← parseVerifiedOnnx (pbWrapModel 17 gBc)

      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx mSame { target := tgt }
          checkBitsExact (← verifyAndSimOnnxMulti co #[(sh, aVals), (sh, bVals)] sh) expSame s!"{op}_same ({tgt.name})")
        checks := checks.push (fun () => do
          let co ← compileOnnx mBc { target := tgt }
          checkBitsExact (← verifyAndSimOnnxMulti co #[(shBA, baVals), (shBB, bbVals)] shBO) expBc s!"{op}_bcast ({tgt.name})")

    -- Runtime x BOOL initializer & Constant-folded Xor + Not
    let shMask : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let boolInit := #[true, false, true, false]
    let boolU16 := boolInit.map f16BoolBit
    let expAndInit := refLogic4D "And" sh shMask sh aVals boolU16
    let gAndInit := pbGraph "logic_and_bool_init"
      #[pbVI "a" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbBoolTensor "m" #[1, 1, 1, 4] boolInit]
      #[pbNode "And" "l0" #["a", "m"] #["y"]]
    let mAndInit ← parseVerifiedOnnx (pbWrapModel 17 gAndInit)

    -- Constant fold: Not(Xor([true, false, true, false], [false, false, true, true])) -> Not([1,0,0,1]) = [0,1,1,0]
    let expCf := #[f16PosZero, f16PosOne, f16PosOne, f16PosZero]
    let gCf := pbGraph "logic_cf"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbBoolTensor "a" #[1, 1, 1, 4] #[true, false, true, false],
        pbBoolTensor "b" #[1, 1, 1, 4] #[false, false, true, true]]
      #[
        pbNode "Xor" "x0" #["a", "b"] #["t"],
        pbNode "Not" "n0" #["t"] #["y"]
      ]
    let mCf ← parseVerifiedOnnx (pbWrapModel 17 gCf)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mAndInit { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh sh aVals) expAndInit s!"and_bool_init ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCf { target := tgt }
        if co.lowered.summary.elidedCount < 2 then
          throw s!"logic_cf: expected elidedCount >= 2, got {co.lowered.summary.elidedCount}"
        checkBitsExact (← verifyAndSimOnnx1 co shMask shMask #[0, 0, 0, 0]) expCf s!"logic_cf ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 4. Where(cond, X, Y): 3-way 4D broadcast, opposite-sign max values,
  --    composed Greater -> Where gating, mixed const/runtime, & const folding
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD Where: 3-way 4D broadcast, extreme values, Greater->Where gating, mixed const/rt & const fold (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 4a. Same-shape Where with non-binary cond & extreme opposite-sign X/Y (±65504.0)
    let sh1 : Shape4D := { n := 1, c := 1, h := 2, w := 4 }
    let c1 : Array UInt16 := #[f16PosZero, f16NegZero, f16MinSubnormal, f16NegMinSubnormal,
                               floatToF16 (-5.0), floatToF16 0.25, f16PosZero, f16PosOne]
    let x1 : Array UInt16 := #[0x7bff, 0xfbff, 0x7bff, 0xfbff, floatToF16 12.5, floatToF16 (-3.75), floatToF16 40000.0, floatToF16 (-40000.0)]
    let y1 : Array UInt16 := #[0xfbff, 0x7bff, 0xfbff, 0x7bff, floatToF16 (-9.25), floatToF16 8.5, floatToF16 (-40000.0), floatToF16 40000.0]
    let exp1 := refWhere4D sh1 sh1 sh1 sh1 c1 x1 y1
    let g1 := pbGraph "where_extreme"
      #[pbVI "c" #[1, 1, 2, 4], pbVI "x" #[1, 1, 2, 4], pbVI "y" #[1, 1, 2, 4]] #[pbVI "z" #[1, 1, 2, 4]] #[]
      #[pbNode "Where" "w0" #["c", "x", "y"] #["z"]]
    let m1 ← parseVerifiedOnnx (pbWrapModel 17 g1)

    -- 4b. Full 3-way 4D broadcasting: cond[1,2,1,1], X[1,1,3,1], Y[1,1,1,4] -> [1,2,3,4]
    let shC3 : Shape4D := { n := 1, c := 2, h := 1, w := 1 }
    let shX3 : Shape4D := { n := 1, c := 1, h := 3, w := 1 }
    let shY3 : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let shO3 : Shape4D := { n := 1, c := 2, h := 3, w := 4 }
    let c3 : Array UInt16 := #[f16PosOne, f16PosZero]
    let x3 : Array UInt16 := #[floatToF16 10.0, floatToF16 (-20.0), floatToF16 30.5]
    let y3 : Array UInt16 := #[floatToF16 (-1.5), floatToF16 2.25, floatToF16 0.0, floatToF16 4.75]
    let exp3 := refWhere4D shC3 shX3 shY3 shO3 c3 x3 y3
    let g3 := pbGraph "where_3way"
      #[pbVI "c" #[1, 2, 1, 1], pbVI "x" #[1, 1, 3, 1], pbVI "y" #[1, 1, 1, 4]] #[pbVI "z" #[1, 2, 3, 4]] #[]
      #[pbNode "Where" "w0" #["c", "x", "y"] #["z"]]
    let m3 ← parseVerifiedOnnx (pbWrapModel 17 g3)

    -- 4c. Composed Greater(x, thresh) -> Where(cond, x, fallback)
    let shG : Shape4D := { n := 1, c := 2, h := 2, w := 4 }
    let xG := #[-3.0, -0.5, 0.0, 0.5, 0.50048828125, 1.0, 2.5, -1.0,
                0.25, 0.5, 0.75, 1.25, -2.0, -0.0, 5.0, 0.499755859375].map floatToF16
    let threshBits := floatToF16 0.5
    let fallbackBits := floatToF16 (-1.0)
    let expGate := xG.map fun u => if f16ToFloat u > f16ToFloat threshBits then f16CanonZero u else fallbackBits
    let gGate := pbGraph "where_gt_gate"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "z" #[1, 2, 2, 4]]
      #[pbF32Tensor "th" #[] #[0.5], pbF32Tensor "fb" #[] #[-1.0]]
      #[
        pbNode "Greater" "gt0" #["x", "th"] #["m"],
        pbNode "Where" "w0" #["m", "x", "fb"] #["z"]
      ]
    let mGate ← parseVerifiedOnnx (pbWrapModel 17 gGate)

    -- 4d. Mixed (const cond, const X, runtime Y) — verifies Lean-side const*const folding!
    let cConst := #[true, false]
    let xConst := #[7.5, -2.5, 3.0]
    let shMixY : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let yMix := #[floatToF16 1.0, floatToF16 (-4.0), floatToF16 0.25, floatToF16 9.0]
    let expMix := refWhere4D shC3 shX3 shMixY shO3 (cConst.map f16BoolBit) (xConst.map floatToF16) yMix
    let gMix := pbGraph "where_const_cx_rt_y"
      #[pbVI "y" #[1, 1, 1, 4]] #[pbVI "z" #[1, 2, 3, 4]]
      #[pbBoolTensor "c" #[1, 2, 1, 1] cConst, pbF32Tensor "x" #[1, 1, 3, 1] xConst]
      #[pbNode "Where" "w0" #["c", "x", "y"] #["z"]]
    let mMix ← parseVerifiedOnnx (pbWrapModel 17 gMix)

    -- 4e. Full 3-way constant-folded Where
    let gCf := pbGraph "where_cf_3way"
      #[pbVI "dummy" #[1, 2, 3, 4]] #[pbVI "z" #[1, 2, 3, 4]]
      #[pbBoolTensor "c" #[1, 2, 1, 1] cConst,
        pbF32Tensor "x" #[1, 1, 3, 1] xConst,
        pbF32Tensor "y" #[1, 1, 1, 4] #[1.0, -4.0, 0.25, 9.0]]
      #[pbNode "Where" "w0" #["c", "x", "y"] #["z"]]
    let mCf ← parseVerifiedOnnx (pbWrapModel 17 gCf)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx m1 { target := tgt }
        checkBitsExact (← verifyAndSimOnnxMulti co #[(sh1, c1), (sh1, x1), (sh1, y1)] sh1) exp1 s!"where_extreme ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx m3 { target := tgt }
        checkBitsExact (← verifyAndSimOnnxMulti co #[(shC3, c3), (shX3, x3), (shY3, y3)] shO3) exp3 s!"where_3way ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mGate { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shG shG xG) expGate s!"where_gt_gate ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mMix { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shMixY shO3 yMix) expMix s!"where_mix_ccr ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCf { target := tgt }
        if co.lowered.summary.elidedCount < 1 then
          throw s!"where_cf_3way: expected elidedCount >= 1, got {co.lowered.summary.elidedCount}"
        checkBitsExact (← verifyAndSimOnnx1 co shO3 shO3 (Array.replicate 24 0)) expMix s!"where_cf_3way ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 5. ArgMax & ArgMin: C, H (W>1 & W=1), W, N axes, negative axes,
  --    select_last_index = 0 & 1 with ties, wide W=140 > 128, & constant folding
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD ArgMax/ArgMin: N/C/H/W & neg axes, select_last_index=0/1 with ties, W=140 & const fold (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    -- Input [1, 4, 3, 5] crafted with abundant ties along C, H, and W (including negative ties, -0/+0 ties, all-equal ties)
    let sh : Shape4D := { n := 1, c := 4, h := 3, w := 5 }
    let xF : Array Float := #[
      -- c = 0
       2.0, -1.0,  2.0,  0.0, -5.0,
      -3.0, -3.0, -3.0, -3.0, -3.0,
       1.5,  4.0, -0.0,  4.0,  1.5,
      -- c = 1
       2.0,  5.0,  1.0, -0.0, -5.0,
      -3.0,  0.5,  7.0,  7.0, -3.0,
       1.5,  4.0,  0.0, -2.0,  9.0,
      -- c = 2
      -4.0,  5.0,  2.0,  0.0, -5.0,
       6.0,  0.5,  7.0, -3.0,  6.0,
      -8.0, -8.0,  0.0,  4.0,  9.0,
      -- c = 3
       2.0, -1.0, -4.0,  0.0, -5.0,
       6.0, -3.0,  1.0,  7.0,  6.0,
       1.5,  4.0, -0.0, -8.0,  9.0
    ]
    let xVals := xF.map floatToF16

    let axisCases : Array (String × Int × Nat × Shape4D) := #[
      ("c_pos",  1, 1, { n := 1, c := 1, h := 3, w := 5 }),
      ("c_neg", -3, 1, { n := 1, c := 1, h := 3, w := 5 }),
      ("h_pos",  2, 2, { n := 1, c := 4, h := 1, w := 5 }),
      ("h_neg", -2, 2, { n := 1, c := 4, h := 1, w := 5 }),
      ("w_pos",  3, 3, { n := 1, c := 4, h := 3, w := 1 }),
      ("w_neg", -1, 3, { n := 1, c := 4, h := 3, w := 1 }),
      ("n_pos",  0, 0, { n := 1, c := 4, h := 3, w := 5 }),
      ("n_neg", -4, 0, { n := 1, c := 4, h := 3, w := 5 })
    ]

    for op in #["ArgMax", "ArgMin"] do
      let isMax := op == "ArgMax"
      for (aLbl, axAttr, axNorm, outSh) in axisCases do
        for selLast in #[0, 1] do
          let exp := refArgExtremum4D sh xVals axNorm isMax (selLast == 1)
          let gb := pbGraph s!"{op}_{aLbl}_s{selLast}"
            #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, outSh.c, outSh.h, outSh.w]] #[]
            #[pbNode op "a0" #["x"] #["y"] #[
              pbAttrInt "axis" axAttr,
              pbAttrInt "keepdims" 1,
              pbAttrInt "select_last_index" selLast
            ]]
          let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
          for tgt in #[Target.h16, Target.h17] do
            checks := checks.push (fun () => do
              let co ← compileOnnx m { target := tgt }
              checkBitsExact (← verifyAndSimOnnx1 co sh outSh xVals) exp s!"{op}_{aLbl}_s{selLast} ({tgt.name})")

    -- Direct H-axis with W == 1 (no transpose needed; works even with allowViewOps=false!)
    let shHw1 : Shape4D := { n := 1, c := 3, h := 5, w := 1 }
    let outHw1 : Shape4D := { n := 1, c := 3, h := 1, w := 1 }
    let xHw1 := #[1.0, 5.0, 5.0, -2.0, 5.0,  -4.0, -4.0, 0.0, -4.0, 3.0,  2.0, 2.0, 2.0, 2.0, 2.0].map floatToF16
    for (op, selLast) in #[("ArgMax", 0), ("ArgMax", 1), ("ArgMin", 0), ("ArgMin", 1)] do
      let exp := refArgExtremum4D shHw1 xHw1 2 (op == "ArgMax") (selLast == 1)
      let gb := pbGraph s!"{op}_hw1_s{selLast}"
        #[pbVI "x" #[1, 3, 5, 1]] #[pbVI "y" #[1, 3, 1, 1]] #[]
        #[pbNode op "a0" #["x"] #["y"] #[pbAttrInt "axis" 2, pbAttrInt "select_last_index" selLast]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt, allowViewOps := false }
          checkBitsExact (← verifyAndSimOnnx1 co shHw1 outHw1 xHw1) exp s!"{op}_hw1_s{selLast} ({tgt.name})")

    -- Wide W = 140 > 128 (exercises multi-chunk index ramp materialization!)
    let shWide : Shape4D := { n := 1, c := 1, h := 2, w := 140 }
    let outWide : Shape4D := { n := 1, c := 1, h := 2, w := 1 }
    let xWide : Array UInt16 := Array.ofFn (n := 2 * 140) fun i =>
      let row := i.val / 140
      let col := i.val % 140
      let v : Float :=
        if row == 0 then
          if col == 17 || col == 135 then 9.5
          else if col == 5 || col == 130 then -8.0
          else 0.0
        else
          if col == 0 || col == 139 then -12.0
          else if col == 64 || col == 129 then 15.0
          else 1.0
      floatToF16CanonicalZero v
    for (op, selLast) in #[("ArgMax", 0), ("ArgMax", 1), ("ArgMin", 0), ("ArgMin", 1)] do
      let exp := refArgExtremum4D shWide xWide 3 (op == "ArgMax") (selLast == 1)
      let gb := pbGraph s!"{op}_w140_s{selLast}"
        #[pbVI "x" #[1, 1, 2, 140]] #[pbVI "y" #[1, 1, 2, 1]] #[]
        #[pbNode op "a0" #["x"] #["y"] #[pbAttrInt "axis" (-1), pbAttrInt "select_last_index" selLast]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          checkBitsExact (← verifyAndSimOnnx1 co shWide outWide xWide) exp s!"{op}_w140_s{selLast} ({tgt.name})")

    -- Constant-folded ArgMax & ArgMin (both select_last_index=0 and 1)
    let shCf : Shape4D := { n := 1, c := 2, h := 1, w := 1 }
    let cfVals := #[1.0, 5.0, 5.0, 2.0,  -3.0, -3.0, 4.0, -3.0]
    let expCfMax0 := #[floatToF16 1.0, floatToF16 2.0]
    let expCfMin1 := #[floatToF16 0.0, floatToF16 3.0]
    let gCfMax0 := pbGraph "argmax_cf"
      #[pbVI "dummy" #[1, 2, 1, 1]] #[pbVI "y" #[1, 2, 1, 1]]
      #[pbF32Tensor "c" #[1, 2, 1, 4] cfVals]
      #[pbNode "ArgMax" "a0" #["c"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "select_last_index" 0]]
    let mCfMax0 ← parseVerifiedOnnx (pbWrapModel 17 gCfMax0)
    let gCfMin1 := pbGraph "argmin_cf"
      #[pbVI "dummy" #[1, 2, 1, 1]] #[pbVI "y" #[1, 2, 1, 1]]
      #[pbF32Tensor "c" #[1, 2, 1, 4] cfVals]
      #[pbNode "ArgMin" "a0" #["c"] #["y"] #[pbAttrInt "axis" (-1), pbAttrInt "select_last_index" 1]]
    let mCfMin1 ← parseVerifiedOnnx (pbWrapModel 17 gCfMin1)
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfMax0 { target := tgt }
        if co.lowered.summary.elidedCount < 1 then
          throw s!"argmax_cf: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co shCf shCf #[0, 0]) expCfMax0 s!"argmax_cf ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfMin1 { target := tgt }
        if co.lowered.summary.elidedCount < 1 then
          throw s!"argmin_cf: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co shCf shCf #[0, 0]) expCfMin1 s!"argmin_cf ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 6. Cast: FLOAT16, FLOAT, BOOL (runtime) & constant integer/float/bool casts
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD Cast: FLOAT16/FLOAT/BOOL runtime & constant INT/UINT/BOOL/FLOAT16 truncation casts (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh : Shape4D := { n := 1, c := 1, h := 2, w := 4 }
    let xVals : Array UInt16 := #[
      f16PosZero, f16NegZero, f16MinSubnormal, f16NegMinSubnormal,
      floatToF16 (-2.75), floatToF16 0.5, f16PosOne, floatToF16 15.25
    ]

    -- Runtime Cast to FLOAT16 (10) & FLOAT (1): identity pass-through
    let expId := xVals.map f16CanonZero
    for (lbl, toTy) in #[("f16", 10), ("f32", 1)] do
      let gb := pbGraph s!"cast_rt_{lbl}" #[pbVI "x" #[1, 1, 2, 4]] #[pbVI "y" #[1, 1, 2, 4]] #[]
        #[pbNode "Cast" "c0" #["x"] #["y"] #[pbAttrInt "to" toTy]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          if co.lowered.summary.elidedCount < 1 then
            throw s!"cast_rt_{lbl}: expected elidedCount >= 1"
          checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) expId s!"cast_rt_{lbl} ({tgt.name})")

    -- Runtime Cast to BOOL (9): exact {0.0, 1.0}
    let expBool := xVals.map fun u => f16BoolBit (f16IsNonZero u)
    let gBool := pbGraph "cast_rt_bool" #[pbVI "x" #[1, 1, 2, 4]] #[pbVI "y" #[1, 1, 2, 4]] #[]
      #[pbNode "Cast" "c0" #["x"] #["y"] #[pbAttrInt "to" 9]]
    let mBool ← parseVerifiedOnnx (pbWrapModel 17 gBool)
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mBool { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) expBool s!"cast_rt_bool ({tgt.name})")

    -- Constant Cast: FLOAT -> INT32 / INT8 / UINT8 / INT16 / INT64 (truncation toward zero) -> graph output & Reshape shape
    let shC6 : Shape4D := { n := 1, c := 1, h := 1, w := 6 }
    let gCfI32 := pbGraph "cast_cf_i32"
      #[pbVI "dummy" #[1, 1, 1, 6]] #[pbVI "y" #[1, 1, 1, 6]]
      #[pbF32Tensor "c" #[1, 1, 1, 6] #[2.9, -2.9, 0.5, -0.5, -0.0, 100.7]]
      #[pbNode "Cast" "c0" #["c"] #["y"] #[pbAttrInt "to" 6]]
    let mCfI32 ← parseVerifiedOnnx (pbWrapModel 17 gCfI32)
    let expCfI32 := #[2.0, -2.0, 0.0, 0.0, 0.0, 100.0].map floatToF16CanonicalZero

    let gCfU8 := pbGraph "cast_cf_u8"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "c" #[1, 1, 1, 4] #[0.0, -0.9, 127.8, 255.9]]
      #[pbNode "Cast" "c0" #["c"] #["y"] #[pbAttrInt "to" 2]]
    let mCfU8 ← parseVerifiedOnnx (pbWrapModel 17 gCfU8)
    let shC4 : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let expCfU8 := #[0.0, 0.0, 127.0, 255.0].map floatToF16CanonicalZero

    -- Constant Cast FLOAT -> INT64 feeding Reshape target shape!
    let shInRs : Shape4D := { n := 1, c := 2, h := 2, w := 2 }
    let shOutRs : Shape4D := { n := 1, c := 4, h := 1, w := 2 }
    let xRs := #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0].map floatToF16CanonicalZero
    let gCfRs := pbGraph "cast_cf_i64_reshape"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 4, 1, 2]]
      #[pbF32Tensor "sh_f" #[4] #[1.0, 4.9, 1.1, 2.0]]
      #[
        pbNode "Cast" "c0" #["sh_f"] #["sh_i"] #[pbAttrInt "to" 7],
        pbNode "Reshape" "r0" #["x", "sh_i"] #["y"]
      ]
    let mCfRs ← parseVerifiedOnnx (pbWrapModel 17 gCfRs)

    -- Constant Cast INT32 -> BOOL -> FLOAT16 -> Add with runtime input
    let gCfChain := pbGraph "cast_cf_chain"
      #[pbVI "x" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbI32Tensor "ci" #[1, 1, 1, 4] #[0, -5, 0, 12]]
      #[
        pbNode "Cast" "c0" #["ci"] #["cb"] #[pbAttrInt "to" 9],
        pbNode "Cast" "c1" #["cb"] #["cf"] #[pbAttrInt "to" 10],
        pbNode "Add" "a0" #["x", "cf"] #["y"]
      ]
    let mCfChain ← parseVerifiedOnnx (pbWrapModel 17 gCfChain)
    let xCh := #[1.0, 2.0, 3.0, 4.0].map floatToF16CanonicalZero
    let expCh := #[1.0, 3.0, 3.0, 5.0].map floatToF16CanonicalZero

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfI32 { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "cast_cf_i32: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co shC6 shC6 (Array.replicate 6 0)) expCfI32 s!"cast_cf_i32 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfU8 { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "cast_cf_u8: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co shC4 shC4 (Array.replicate 4 0)) expCfU8 s!"cast_cf_u8 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfRs { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shInRs shOutRs xRs) xRs s!"cast_cf_i64_reshape ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCfChain { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co shC4 shC4 xCh) expCh s!"cast_cf_chain ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 7. Fail-Closed Negative Tests
  -- ==========================================================================
  tasks := tasks.push (fun () => checkErr "phaseD neg Equal: incompatible broadcast shapes rejected" (do
    let g := pbGraph "eq_bad_sh"
      #[pbVI "a" #[1, 2, 3, 4], pbVI "b" #[1, 5, 3, 4]] #[pbVI "y" #[1, 5, 3, 4]] #[]
      #[pbNode "Equal" "e0" #["a", "b"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "incompatible ONNX broadcast")

  tasks := tasks.push (fun () => checkErr "phaseD neg And: incompatible broadcast shapes rejected" (do
    let g := pbGraph "and_bad_sh"
      #[pbVI "a" #[1, 2, 3, 4], pbVI "b" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 3, 4]] #[]
      #[pbNode "And" "a0" #["a", "b"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "incompatible ONNX broadcast")

  tasks := tasks.push (fun () => checkErr "phaseD neg Where: incompatible 3-way broadcast shapes rejected" (do
    let g := pbGraph "where_bad_sh"
      #[pbVI "c" #[1, 2, 1, 1], pbVI "x" #[1, 1, 3, 4], pbVI "y" #[1, 1, 5, 4]] #[pbVI "z" #[1, 2, 5, 4]] #[]
      #[pbNode "Where" "w0" #["c", "x", "y"] #["z"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "incompatible ONNX broadcast")

  tasks := tasks.push (fun () => checkErr "phaseD neg Cast: unsupported target type STRING(8) rejected" (do
    let g := pbGraph "cast_str" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Cast" "c0" #["x"] #["y"] #[pbAttrInt "to" 8]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "unsupported Cast target")

  tasks := tasks.push (fun () => checkErr "phaseD neg Cast: missing 'to' attribute rejected" (do
    let g := pbGraph "cast_no_to" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Cast" "c0" #["x"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "missing required 'to'")

  tasks := tasks.push (fun () => checkErr "phaseD neg Cast: runtime integer Cast(INT32) rejected" (do
    let g := pbGraph "cast_rt_i32" #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Cast" "c0" #["x"] #["y"] #[pbAttrInt "to" 6]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "runtime Cast to integer")

  tasks := tasks.push (fun () => checkErr "phaseD neg Cast: constant UINT8 out-of-range (-1.5) rejected" (do
    let g := pbGraph "cast_u8_neg"
      #[pbVI "dummy" #[1, 1, 1, 2]] #[pbVI "y" #[1, 1, 1, 2]]
      #[pbF32Tensor "c" #[1, 1, 1, 2] #[1.0, -1.5]]
      #[pbNode "Cast" "c0" #["c"] #["y"] #[pbAttrInt "to" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "phaseD neg Cast: constant INT8 overflow (200.0) rejected" (do
    let g := pbGraph "cast_i8_ovf"
      #[pbVI "dummy" #[1, 1, 1, 2]] #[pbVI "y" #[1, 1, 1, 2]]
      #[pbF32Tensor "c" #[1, 1, 1, 2] #[1.0, 200.0]]
      #[pbNode "Cast" "c0" #["c"] #["y"] #[pbAttrInt "to" 3]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: keepdims=0 rejected" (do
    let g := pbGraph "argmax_kd0" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "keepdims" 0]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "keepdims=0 is not supported")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMin: axis=4 out of range rejected" (do
    let g := pbGraph "argmin_ax4" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3, 1]] #[]
      #[pbNode "ArgMin" "a0" #["x"] #["y"] #[pbAttrInt "axis" 4]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: axis=-5 out of range rejected" (do
    let g := pbGraph "argmax_axm5" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3, 1]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" (-5)]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: invalid select_last_index=2 rejected" (do
    let g := pbGraph "argmax_sel2" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3, 1]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "select_last_index" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "invalid select_last_index")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: axisDim=2049 > 2048 rejected" (do
    let g := pbGraph "argmax_2049" #[pbVI "x" #[1, 1, 1, 2049]] #[pbVI "y" #[1, 1, 1, 1]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" 3]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "1..2048")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: H-axis with W>1 rejected when allowViewOps=false" (do
    let g := pbGraph "argmax_h_noview" #[pbVI "x" #[1, 2, 4, 3]] #[pbVI "y" #[1, 2, 1, 3]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17, allowViewOps := false }
  ) "allow-view-ops")

  -- ==========================================================================
  -- 8. Adversarial Review Regression Tests
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseD reg: constant-folded output materialized from 3D input [2,4,8] (allowViewOps=true & false, H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh3d : Shape4D := { n := 1, c := 8, h := 1, w := 8 }
    let dummyIn : Array UInt16 := Array.replicate 64 (floatToF16 3.5)
    let aVals : Array Float := Array.ofFn (n := 64) fun i => Float.ofNat (i.val % 5)
    let bVals : Array Float := Array.ofFn (n := 64) fun i => Float.ofNat ((i.val + 1) % 3)
    let exp3d : Array UInt16 := Array.ofFn (n := 64) fun i =>
      f16BoolBit (aVals[i.val]! > bVals[i.val]!)
    let g3d := pbGraph "const_out_from_3d_in"
      #[pbVI "x" #[2, 4, 8]] #[pbVI "y" #[2, 4, 8]]
      #[pbF32Tensor "a" #[2, 4, 8] aVals, pbF32Tensor "b" #[2, 4, 8] bVals]
      #[pbNode "Greater" "gt0" #["a", "b"] #["y"]]
    let m3d ← parseVerifiedOnnx (pbWrapModel 17 g3d)
    for tgt in #[Target.h16, Target.h17] do
      for allowV in #[true, false] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m3d { target := tgt, allowViewOps := allowV }
          if co.lowered.summary.elidedCount < 1 then
            throw s!"const_out_from_3d_in: expected elidedCount >= 1, got {co.lowered.summary.elidedCount}"
          checkBitsExact (← verifyAndSimOnnx1 co sh3d sh3d dummyIn) exp3d
            s!"const_out_from_3d_in ({tgt.name}, allowViewOps={allowV})")
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "phaseD reg: Equal -> Where(cond, int64ShapeA, int64ShapeB) -> Reshape & exact >2^53 INT64 folding (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    -- 2^53 = 9007199254740992, 2^53 + 1 = 9007199254740993 (indistinguishable in Float64!)
    let big0 : Int := 9007199254740992
    let big1 : Int := 9007199254740993
    -- 1. Equal -> Where(int64ShapeA, int64ShapeB) -> Reshape
    --    Equal([big0, big1, 1, 2], [big0, big0, 1, 3]) = [true, false, true, false]
    --    Where(cond, [1, 99, 1, 99], [99, 4, 99, 4]) = [1, 4, 1, 4] (.inlineI64 preserved!)
    let shIn : Shape4D := { n := 1, c := 2, h := 2, w := 4 }
    let shOut : Shape4D := { n := 1, c := 4, h := 1, w := 4 }
    let xVals : Array UInt16 := Array.ofFn (n := 16) fun i => floatToF16CanonicalZero (Float.ofNat i.val - 5.5)
    let gShapeChain := pbGraph "eq_where_i64_reshape"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 4, 1, 4]]
      #[
        pbI64Tensor "lhs" #[4] #[big0, big1, 1, 2],
        pbI64Tensor "rhs" #[4] #[big0, big0, 1, 3],
        pbI64Tensor "shapeA" #[4] #[1, 99, 1, 99],
        pbI64Tensor "shapeB" #[4] #[99, 4, 99, 4]
      ]
      #[
        pbNode "Equal" "eq0" #["lhs", "rhs"] #["cond"],
        pbNode "Where" "wh0" #["cond", "shapeA", "shapeB"] #["new_shape"],
        pbNode "Reshape" "rs0" #["x", "new_shape"] #["y"]
      ]
    let mShapeChain ← parseVerifiedOnnx (pbWrapModel 17 gShapeChain)

    -- 2. Exact >2^53 INT64 precision through Where -> Equal and constant-folded ArgMax
    let sh1x2 : Shape4D := { n := 1, c := 1, h := 1, w := 2 }
    let gWherePrec := pbGraph "where_i64_precision"
      #[pbVI "dummy" #[1, 1, 1, 2]] #[pbVI "y" #[1, 1, 1, 2]]
      #[
        pbBoolTensor "c" #[1, 1, 1, 2] #[true, false],
        pbI64Tensor "xi" #[1, 1, 1, 2] #[big1, big0],
        pbI64Tensor "yi" #[1, 1, 1, 2] #[big0, big0],
        pbI64Tensor "ref" #[1, 1, 1, 2] #[big0, big0]
      ]
      #[
        pbNode "Where" "wh0" #["c", "xi", "yi"] #["sel"],
        pbNode "Equal" "eq0" #["sel", "ref"] #["y"]
      ]
    let mWherePrec ← parseVerifiedOnnx (pbWrapModel 17 gWherePrec)
    let expWherePrec := #[f16PosZero, f16PosOne]

    let sh1x1 : Shape4D := { n := 1, c := 1, h := 1, w := 1 }
    let gArgMaxPrec := pbGraph "argmax_cf_i64_precision"
      #[pbVI "dummy" #[1, 1, 1, 1]] #[pbVI "y" #[1, 1, 1, 1]]
      #[pbI64Tensor "vals" #[1, 1, 1, 3] #[big0, big1, big0]]
      #[pbNode "ArgMax" "am0" #["vals"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "select_last_index" 0]]
    let mArgMaxPrec ← parseVerifiedOnnx (pbWrapModel 17 gArgMaxPrec)
    let expArgMaxPrec := #[f16PosOne]

    -- 3. SafeTensors U8 / I8 / I16 exact integer decoding in constant-folded Equal/ArgMin
    let sfBytes ← writeSafeTensors #[
      { name := "u8_c", dtype := "U8", shape := #[1, 1, 1, 2], data := ByteArray.mk #[200, 10] },
      { name := "i8_c", dtype := "I8", shape := #[1, 1, 1, 2], data := ByteArray.mk #[0xfe, 0x05] }, -- -2, 5
      { name := "i16_c", dtype := "I16", shape := #[1, 1, 1, 2], data := pushU16LE (pushU16LE ByteArray.empty 0xfc18) 0x03e8 } -- -1000, 1000
    ]
    let sf ← Vane.Frontend.SafeTensors.parseSafeTensors sfBytes
    let gSfInt := pbGraph "sf_u8_i8_i16_cf"
      #[pbVI "dummy" #[1, 1, 1, 2]] #[pbVI "y" #[1, 1, 1, 2]]
      #[
        pbExternalTensor "u8_c" #[1, 1, 1, 2],
        pbExternalTensor "i8_c" #[1, 1, 1, 2],
        pbExternalTensor "i16_c" #[1, 1, 1, 2]
      ]
      #[
        pbNode "Greater" "g0" #["u8_c", "i8_c"] #["m0"], -- [200 > -2, 10 > 5] = [true, true]
        pbNode "Where" "w0" #["m0", "i16_c", "i8_c"] #["y"] -- [-1000, 1000]
      ]
    let mSfInt ← parseVerifiedOnnx (pbWrapModel 17 gSfInt)
    let expSfInt := #[floatToF16 (-1000.0), floatToF16 1000.0]

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mShapeChain { target := tgt }
        if co.lowered.summary.elidedCount < 2 then
          throw s!"eq_where_i64_reshape: expected elidedCount >= 2, got {co.lowered.summary.elidedCount}"
        checkBitsExact (← verifyAndSimOnnx1 co shIn shOut xVals) xVals s!"eq_where_i64_reshape ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mWherePrec { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh1x2 sh1x2 #[0, 0]) expWherePrec s!"where_i64_precision ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mArgMaxPrec { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh1x1 sh1x1 #[0]) expArgMaxPrec s!"argmax_cf_i64_precision ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mSfInt { target := tgt, safeTensors := some sf }
        checkBitsExact (← verifyAndSimOnnx1 co sh1x2 sh1x2 #[0, 0]) expSfInt s!"sf_u8_i8_i16_cf ({tgt.name})")
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMax: invalid keepdims=2 rejected" (do
    let g := pbGraph "argmax_kd2" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3, 1]] #[]
      #[pbNode "ArgMax" "a0" #["x"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "keepdims" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "invalid keepdims")

  tasks := tasks.push (fun () => checkErr "phaseD neg ArgMin: invalid keepdims=-1 rejected" (do
    let g := pbGraph "argmin_kdm1" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 3, 1]] #[]
      #[pbNode "ArgMin" "a0" #["x"] #["y"] #[pbAttrInt "axis" 3, pbAttrInt "keepdims" (-1)]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "invalid keepdims")

  tasks := tasks.push (fun () => checkErr "phaseD neg Equal: zero-dimension constant tensor rejected" (do
    let g := pbGraph "eq_zero_dim_const"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "a" #[1, 0, 1, 4] #[], pbF32Tensor "b" #[1, 1, 1, 4] #[1.0, 2.0, 3.0, 4.0]]
      #[pbNode "Equal" "eq0" #["a", "b"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "zero-dimension")

  tasks := tasks.push (fun () => checkErr "phaseD neg Where: zero-dimension constant tensor rejected" (do
    let g := pbGraph "where_zero_dim_const"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[
        pbBoolTensor "c" #[1, 1, 1, 4] #[true, false, true, false],
        pbF32Tensor "x" #[1, 0, 1, 4] #[],
        pbF32Tensor "y0" #[1, 1, 1, 4] #[1.0, 2.0, 3.0, 4.0]
      ]
      #[pbNode "Where" "w0" #["c", "x", "y0"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "zero-dimension")

  runTasks parallel tasks

end CompareWhereE2ETests
