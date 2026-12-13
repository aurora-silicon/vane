module

public import Test.Harness

namespace NormActGatherE2ETests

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
-- Local ONNX Protobuf Builders & Surface / Reference Verification Helpers
-- ============================================================================

private def pbBoolTensor (name : String) (dims : Array Int) (vals : Array Bool) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity vals.size
  for b in vals do
    raw := raw.push (if b then 1 else 0)
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxBool
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

private def pbI8Tensor (name : String) (dims : Array Int) (vals : Array UInt8) : ProtoBuilder :=
  let raw := ByteArray.mk vals
  (((ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxInt8).writePackedInt64 1 dims).writeBytes 9 raw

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

private def f16CanonZero (u : UInt16) : UInt16 :=
  if u == f16NegZero then f16PosZero else u

private def checkBitsExact (got exp : Array UInt16) (label : String) : Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  for i in [:got.size] do
    if got[i]! != exp[i]! then
      throw s!"{label}: fp16 bit mismatch at idx={i}: got={toHex got[i]!.toNat} ({f16ToFloat got[i]!}) != exp={toHex exp[i]!.toNat} ({f16ToFloat exp[i]!})"

private def checkBitsCanonZero (got exp : Array UInt16) (label : String) : Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  for i in [:got.size] do
    let g := f16CanonZero got[i]!
    let e := f16CanonZero exp[i]!
    if g != e then
      throw s!"{label}: fp16 mismatch at idx={i}: got={toHex got[i]!.toNat} ({f16ToFloat got[i]!}) != exp={toHex exp[i]!.toNat} ({f16ToFloat exp[i]!})"

private def checkClose (got : Array UInt16) (exp : Array Float) (atol rtol : Float) (label : String) :
    Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  for i in [:got.size] do
    let gBits := got[i]!
    if !f16IsFinite gBits then
      throw s!"{label}: non-finite fp16 output at idx={i}: bits={toHex gBits.toNat}"
    let g := f16ToFloat gBits
    let e := exp[i]!
    let err := Float.abs (g - e)
    let tol := atol + rtol * Float.abs e
    if err > tol then
      throw s!"{label}: numerical mismatch at idx={i}: got={g} (bits={toHex gBits.toNat}), exp={e}, err={err} > tol={tol}"

private def mkTestVals (count : Nat) (seed : Nat) (scale : Float := 0.25) : Array UInt16 :=
  Array.ofFn (n := count) fun i =>
    let k : Int := (((i.val * 19 + seed * 13 + 7) % 33) : Int) - 16
    floatToF16CanonicalZero (Float.ofInt k * scale)

-- ============================================================================
-- Exact Float64 / FP16 Analytical Reference Implementations
-- ============================================================================

private def refGlobalMaxPool (sh : Shape4D) (x : Array UInt16) : Array UInt16 := Id.run do
  let mut out : Array UInt16 := Array.mkEmpty sh.c
  for c in [:sh.c] do
    let mut best := x[c * sh.h * sh.w]!
    let mut bestF := f16ToFloat best
    for y in [:sh.h] do
      for col in [:sh.w] do
        let u := x[(c * sh.h + y) * sh.w + col]!
        let f := f16ToFloat u
        if f > bestF then
          best := u
          bestF := f
    out := out.push best
  return out

private def refInstanceNorm
    (sh : Shape4D) (x : Array UInt16) (scale bias : Array Float) (eps : Float) : Array Float := Id.run do
  let spatial := sh.h * sh.w
  let mut out : Array Float := Array.mkEmpty (sh.c * spatial)
  for c in [:sh.c] do
    let base := c * spatial
    let mut sum := 0.0
    for i in [:spatial] do
      sum := sum + f16ToFloat x[base + i]!
    let mean := sum / Float.ofNat spatial
    let mut varSum := 0.0
    for i in [:spatial] do
      let d := f16ToFloat x[base + i]! - mean
      varSum := varSum + d * d
    let invStd := 1.0 / Float.sqrt (varSum / Float.ofNat spatial + eps)
    let sc := scale[c]!
    let b := bias[c]!
    for i in [:spatial] do
      let d := f16ToFloat x[base + i]! - mean
      out := out.push (d * invStd * sc + b)
  return out

private def refGroupNorm
    (sh : Shape4D) (x : Array UInt16) (numGroups : Nat) (scale bias : Array Float)
    (eps : Float) (perChannel : Bool) : Array Float := Id.run do
  let cpg := sh.c / numGroups
  let spatial := sh.h * sh.w
  let groupElems := cpg * spatial
  let mut out : Array Float := Array.replicate (sh.c * spatial) 0.0
  for g in [:numGroups] do
    let mut sum := 0.0
    for dc in [:cpg] do
      let c := g * cpg + dc
      for i in [:spatial] do
        sum := sum + f16ToFloat x[c * spatial + i]!
    let mean := sum / Float.ofNat groupElems
    let mut varSum := 0.0
    for dc in [:cpg] do
      let c := g * cpg + dc
      for i in [:spatial] do
        let d := f16ToFloat x[c * spatial + i]! - mean
        varSum := varSum + d * d
    let invStd := 1.0 / Float.sqrt (varSum / Float.ofNat groupElems + eps)
    for dc in [:cpg] do
      let c := g * cpg + dc
      let sc := if perChannel then scale[c]! else scale[g]!
      let b := if perChannel then bias[c]! else bias[g]!
      for i in [:spatial] do
        let idx := c * spatial + i
        let d := f16ToFloat x[idx]! - mean
        out := out.set! idx (d * invStd * sc + b)
  return out

private def refLogSoftmax4D (sh : Shape4D) (x : Array UInt16) (axis : Nat) : Array Float := Id.run do
  let total := sh.c * sh.h * sh.w
  let mut out : Array Float := Array.replicate total 0.0
  let getIdx (c y w : Nat) : Nat := (c * sh.h + y) * sh.w + w
  if axis == 1 then
    for y in [:sh.h] do
      for w in [:sh.w] do
        let mut mx := f16ToFloat x[getIdx 0 y w]!
        for c in [1:sh.c] do
          let v := f16ToFloat x[getIdx c y w]!
          if v > mx then mx := v
        let mut s := 0.0
        for c in [:sh.c] do
          s := s + Float.exp (f16ToFloat x[getIdx c y w]! - mx)
        let ls := Float.log s
        for c in [:sh.c] do
          let idx := getIdx c y w
          out := out.set! idx ((f16ToFloat x[idx]! - mx) - ls)
  else if axis == 2 then
    for c in [:sh.c] do
      for w in [:sh.w] do
        let mut mx := f16ToFloat x[getIdx c 0 w]!
        for y in [1:sh.h] do
          let v := f16ToFloat x[getIdx c y w]!
          if v > mx then mx := v
        let mut s := 0.0
        for y in [:sh.h] do
          s := s + Float.exp (f16ToFloat x[getIdx c y w]! - mx)
        let ls := Float.log s
        for y in [:sh.h] do
          let idx := getIdx c y w
          out := out.set! idx ((f16ToFloat x[idx]! - mx) - ls)
  else
    for c in [:sh.c] do
      for y in [:sh.h] do
        let mut mx := f16ToFloat x[getIdx c y 0]!
        for w in [1:sh.w] do
          let v := f16ToFloat x[getIdx c y w]!
          if v > mx then mx := v
        let mut s := 0.0
        for w in [:sh.w] do
          s := s + Float.exp (f16ToFloat x[getIdx c y w]! - mx)
        let ls := Float.log s
        for w in [:sh.w] do
          let idx := getIdx c y w
          out := out.set! idx ((f16ToFloat x[idx]! - mx) - ls)
  return out

private def refGather4D (sh : Shape4D) (x : Array UInt16) (axis : Nat) (rawIndices : Array Int) :
    Array UInt16 := Id.run do
  let dim := if axis == 1 then sh.c else if axis == 2 then sh.h else if axis == 3 then sh.w else 1
  let norm := rawIndices.map fun k => (if k < 0 then k + (dim : Int) else k).toNat
  let outC := if axis == 1 then norm.size else sh.c
  let outH := if axis == 2 then norm.size else sh.h
  let outW := if axis == 3 then norm.size else sh.w
  let mut out : Array UInt16 := Array.mkEmpty (outC * outH * outW)
  for c in [:outC] do
    let ic := if axis == 1 then norm[c]! else c
    for y in [:outH] do
      let iy := if axis == 2 then norm[y]! else y
      for w in [:outW] do
        let iw := if axis == 3 then norm[w]! else w
        out := out.push x[(ic * sh.h + iy) * sh.w + iw]!
  return out

private def refDilatedConv2d
    (cin h w cout kh kw sh sw dh dw pT pL pB pR groups : Nat)
    (x : Array UInt16) (weights : Array Float) (bias? : Option (Array Float)) :
    Array Float × Nat × Nat := Id.run do
  let effKH := (kh - 1) * dh + 1
  let effKW := (kw - 1) * dw + 1
  let ho := (h + pT + pB - effKH) / sh + 1
  let wo := (w + pL + pR - effKW) / sw + 1
  let cinPerG := cin / groups
  let coutPerG := cout / groups
  let mut out : Array Float := Array.mkEmpty (cout * ho * wo)
  for oc in [:cout] do
    let g := oc / coutPerG
    let bVal := match bias? with | some bs => bs[oc]! | none => 0.0
    for oy in [:ho] do
      for ox in [:wo] do
        let mut acc := bVal
        for icg in [:cinPerG] do
          let ic := g * cinPerG + icg
          for ky in [:kh] do
            let iy : Int := (oy * sh : Int) + (ky * dh : Int) - (pT : Int)
            if 0 <= iy && iy < (h : Int) then
              for kx in [:kw] do
                let ix : Int := (ox * sw : Int) + (kx * dw : Int) - (pL : Int)
                if 0 <= ix && ix < (w : Int) then
                  let xVal := f16ToFloat x[(ic * h + iy.toNat) * w + ix.toNat]!
                  let wVal := weights[((oc * cinPerG + icg) * kh + ky) * kw + kx]!
                  acc := acc + xVal * wVal
        out := out.push acc
  return (out, ho, wo)

-- ============================================================================
-- Phase E End-to-End Test Suite
-- ============================================================================

public def runNormActGatherE2ETests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- 1. Identity & Dropout (runtime + constant + optional inputs/mask, H16 & H17)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE Identity & Dropout: runtime, constant alias, ratio/training_mode=false & unused mask (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh : Shape4D := { n := 1, c := 2, h := 2, w := 4 }
    let xVals := mkTestVals 16 1 0.5
    let expId := xVals.map f16CanonZero

    -- 1a. Standalone Identity(x)
    let gId := pbGraph "id_rt" #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]] #[]
      #[pbNode "Identity" "id0" #["x"] #["y"]]
    let mId ← parseVerifiedOnnx (pbWrapModel 17 gId)

    -- 1b. Constant -> Identity -> Add(x, c_id)
    let cAdd := Array.replicate 16 1.5
    let expAdd := Array.ofFn (n := 16) fun i => floatToF16CanonicalZero (f16ToFloat xVals[i.val]! + 1.5)
    let gIdConst := pbGraph "id_const_add"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbF32Tensor "c" #[1, 2, 2, 4] cAdd]
      #[
        pbNode "Identity" "id_c" #["c"] #["c_id"],
        pbNode "Add" "add0" #["x", "c_id"] #["y"]
      ]
    let mIdConst ← parseVerifiedOnnx (pbWrapModel 17 gIdConst)

    -- 1c. Constant -> Identity -> graph output
    let cOut := #[1.0, -2.5, 0.25, 4.0]
    let expCOut := cOut.map floatToF16CanonicalZero
    let sh4 : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let gIdConstOut := pbGraph "id_const_out"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "c" #[1, 1, 1, 4] cOut]
      #[pbNode "Identity" "id0" #["c"] #["y"]]
    let mIdConstOut ← parseVerifiedOnnx (pbWrapModel 17 gIdConstOut)

    -- 1d. Dropout(x, ratio=0.5, training_mode=false) -> (y, unused_mask)
    let gDrop := pbGraph "dropout_infer"
      #[pbVI "x" #[1, 2, 2, 4]] #[pbVI "y" #[1, 2, 2, 4]]
      #[pbF32Tensor "ratio" #[] #[0.5], pbBoolTensor "tm" #[] #[false]]
      #[pbNode "Dropout" "dr0" #["x", "ratio", "tm"] #["y", "unused_mask"]]
    let mDrop ← parseVerifiedOnnx (pbWrapModel 17 gDrop)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mId { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "id_rt: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) expId s!"id_rt ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mIdConst { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "id_const_add: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) expAdd s!"id_const_add ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mIdConstOut { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "id_const_out: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co sh4 sh4 #[0, 0, 0, 0]) expCOut s!"id_const_out ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mDrop { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "dropout_infer: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) expId s!"dropout_infer ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 2. GlobalMaxPool (H16 & H17, including all-negative channels)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE GlobalMaxPool: 4D multi-channel incl. all-negative channels bit-exact HWX sim (H16 & H17)" (do
    let sh : Shape4D := { n := 1, c := 4, h := 3, w := 5 }
    let outSh : Shape4D := { n := 1, c := 4, h := 1, w := 1 }
    let xF : Array Float := #[
      -- c = 0: strictly negative values (max = -0.25)
      -5.0, -2.5, -1.0, -8.0, -0.25,
      -3.0, -4.5, -0.5, -9.0, -1.5,
      -6.0, -0.75, -2.0, -7.0, -12.0,
      -- c = 1: negative & -0.0 (max = 0.0)
      -3.0, -1.0, -0.5, -0.25, -4.0,
      -2.0, -0.125, -0.0, -1.5, -6.0,
      -8.0, -0.5, -2.5, -3.5, -0.75,
      -- c = 2: mixed positive/negative (max = 7.5)
      -2.0, 1.5, 3.0, -4.0, 0.5,
       7.5, -1.0, 2.0, 7.5, -3.0,
       0.0, 4.0, -5.0, 6.25, 1.0,
      -- c = 3: all identical negative (-3.5)
      -3.5, -3.5, -3.5, -3.5, -3.5,
      -3.5, -3.5, -3.5, -3.5, -3.5,
      -3.5, -3.5, -3.5, -3.5, -3.5
    ]
    let xVals := xF.map floatToF16
    let exp := refGlobalMaxPool sh xVals
    let g := pbGraph "gmaxpool" #[pbVI "x" #[1, 4, 3, 5]] #[pbVI "y" #[1, 4, 1, 1]] #[]
      #[pbNode "GlobalMaxPool" "gmp0" #["x"] #["y"]]
    let m ← parseVerifiedOnnx (pbWrapModel 17 g)
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx m { target := tgt }
        checkBitsCanonZero (← verifyAndSimOnnx1 co sh outSh xVals) exp s!"gmaxpool ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 3. InstanceNormalization (H16 & H17, multi-channel non-trivial scale/bias)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE InstanceNormalization: multi-channel non-trivial scale/bias ([C] & [1,C,1,1], H16 & H17)" (do
    let sh : Shape4D := { n := 1, c := 4, h := 3, w := 4 }
    let xVals := mkTestVals 48 3 0.375
    let scale := #[1.5, -0.75, 2.0, 0.5]
    let bias := #[0.25, -1.0, 0.5, -0.125]
    let eps := 1e-5
    let exp := refInstanceNorm sh xVals scale bias eps

    let g1 := pbGraph "inorm_1d"
      #[pbVI "x" #[1, 4, 3, 4]] #[pbVI "y" #[1, 4, 3, 4]]
      #[pbF32Tensor "sc" #[4] scale, pbF32Tensor "b" #[4] bias]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" eps]]
    let m1 ← parseVerifiedOnnx (pbWrapModel 17 g1)

    let eps2 := 0.05
    let exp2 := refInstanceNorm sh xVals scale bias eps2
    let g2 := pbGraph "inorm_4d"
      #[pbVI "x" #[1, 4, 3, 4]] #[pbVI "y" #[1, 4, 3, 4]]
      #[pbF32Tensor "sc" #[1, 4, 1, 1] scale, pbF32Tensor "b" #[1, 4, 1, 1] bias]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" eps2]]
    let m2 ← parseVerifiedOnnx (pbWrapModel 17 g2)

    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx m1 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) exp 0.02 0.02 s!"inorm_1d ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx m2 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) exp2 0.02 0.02 s!"inorm_4d ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 4. GroupNormalization: opset 21 per-channel [C] & opset 18 per-group [G],
  --    G=1, G=C, and intermediate C=8, G=2 (H16 & H17)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE GroupNormalization: opset 21 [C] & opset 18 [G], G=1, G=C, C=8/G=2 (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let eps := 1e-5

    -- 4a. Intermediate C=8, G=2 on [1, 8, 2, 3]: opset 21 per-channel [8] & opset 18 per-group [2]
    let sh8 : Shape4D := { n := 1, c := 8, h := 2, w := 3 }
    let x8 := mkTestVals 48 5 0.375
    let sc8 := #[1.25, -0.5, 0.75, 1.5, -1.0, 2.0, 0.5, 1.0]
    let b8 := #[0.125, -0.25, 0.5, -0.5, 0.25, 0.0, -0.75, 1.0]
    let exp8Op21 := refGroupNorm sh8 x8 2 sc8 b8 eps true
    let g8Op21 := pbGraph "gn_c8_g2_op21"
      #[pbVI "x" #[1, 8, 2, 3]] #[pbVI "y" #[1, 8, 2, 3]]
      #[pbF32Tensor "sc" #[8] sc8, pbF32Tensor "b" #[8] b8]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2, pbAttrFloat "epsilon" eps]]
    let m8Op21 ← parseVerifiedOnnx (pbWrapModel 21 g8Op21)

    let sc2 := #[1.5, -0.75]
    let b2 := #[0.25, -0.5]
    let exp8Op18 := refGroupNorm sh8 x8 2 sc2 b2 eps false
    let g8Op18 := pbGraph "gn_c8_g2_op18"
      #[pbVI "x" #[1, 8, 2, 3]] #[pbVI "y" #[1, 8, 2, 3]]
      #[pbF32Tensor "sc" #[2] sc2, pbF32Tensor "b" #[2] b2]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2, pbAttrFloat "epsilon" eps]]
    let m8Op18 ← parseVerifiedOnnx (pbWrapModel 18 g8Op18)

    -- 4b. G=1 on [1, 4, 2, 3]: opset 21 per-channel [4] & opset 18 per-group [1]
    let sh4 : Shape4D := { n := 1, c := 4, h := 2, w := 3 }
    let x4 := mkTestVals 24 9 0.375
    let sc4 := #[0.5, 1.5, -1.0, 2.0]
    let b4 := #[-0.25, 0.5, 0.125, -0.75]
    let expG1Op21 := refGroupNorm sh4 x4 1 sc4 b4 eps true
    let gG1Op21 := pbGraph "gn_c4_g1_op21"
      #[pbVI "x" #[1, 4, 2, 3]] #[pbVI "y" #[1, 4, 2, 3]]
      #[pbF32Tensor "sc" #[4] sc4, pbF32Tensor "b" #[4] b4]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 1, pbAttrFloat "epsilon" eps]]
    let mG1Op21 ← parseVerifiedOnnx (pbWrapModel 21 gG1Op21)

    let sc1 := #[1.25]
    let b1 := #[-0.5]
    let expG1Op18 := refGroupNorm sh4 x4 1 sc1 b1 eps false
    let gG1Op18 := pbGraph "gn_c4_g1_op18"
      #[pbVI "x" #[1, 4, 2, 3]] #[pbVI "y" #[1, 4, 2, 3]]
      #[pbF32Tensor "sc" #[1] sc1, pbF32Tensor "b" #[1] b1]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 1, pbAttrFloat "epsilon" eps]]
    let mG1Op18 ← parseVerifiedOnnx (pbWrapModel 18 gG1Op18)

    -- 4c. G=C=4 on [1, 4, 2, 3] (zero-reshape path, works with allowViewOps=false!)
    let expGC := refGroupNorm sh4 x4 4 sc4 b4 eps true
    let gGC := pbGraph "gn_c4_g4"
      #[pbVI "x" #[1, 4, 2, 3]] #[pbVI "y" #[1, 4, 2, 3]]
      #[pbF32Tensor "sc" #[4] sc4, pbF32Tensor "b" #[4] b4]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 4, pbAttrFloat "epsilon" eps]]
    let mGC ← parseVerifiedOnnx (pbWrapModel 21 gGC)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx m8Op21 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh8 sh8 x8) exp8Op21 0.02 0.02 s!"gn_c8_g2_op21 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx m8Op18 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh8 sh8 x8) exp8Op18 0.02 0.02 s!"gn_c8_g2_op18 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mG1Op21 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh4 sh4 x4) expG1Op21 0.02 0.02 s!"gn_c4_g1_op21 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mG1Op18 { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh4 sh4 x4) expG1Op18 0.02 0.02 s!"gn_c4_g1_op18 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mGC { target := tgt, allowViewOps := false }
        checkClose (← verifyAndSimOnnx1 co sh4 sh4 x4) expGC 0.02 0.02 s!"gn_c4_g4 ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 5. LogSoftmax (H16 & H17, axis=1, axis=-1, and axis=2)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE LogSoftmax: axis=1, axis=-1, and axis=2 HWX sim (H16 & H17)" (do
    let sh : Shape4D := { n := 1, c := 4, h := 2, w := 5 }
    let xVals := mkTestVals 40 11 0.25
    let mut checks : Array (Unit → Except String Unit) := #[]
    for (lbl, axAttr, axNorm) in #[("ax1", (1 : Int), 1), ("axm1", (-1 : Int), 3), ("ax2", (2 : Int), 2)] do
      let exp := refLogSoftmax4D sh xVals axNorm
      let g := pbGraph s!"logsm_{lbl}"
        #[pbVI "x" #[1, 4, 2, 5]] #[pbVI "y" #[1, 4, 2, 5]] #[]
        #[pbNode "LogSoftmax" "ls0" #["x"] #["y"] #[pbAttrInt "axis" axAttr]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 g)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          checkClose (← verifyAndSimOnnx1 co sh sh xVals) exp 0.03 0.02 s!"logsm_{lbl} ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 6. Phase E Activations: HardSwish, Mish, PRelu, Selu, Celu, Softsign, Shrink
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE Activations: HardSwish, Mish, Selu, Celu (alpha=1/0.5/2), Softsign + const fold (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh : Shape4D := { n := 1, c := 2, h := 2, w := 6 }
    let xF : Array Float := #[
      -5.0, -3.5, -2.0, -1.25, -0.5, -0.125,
       0.0,  0.125, 0.5,  1.25,  2.0,  3.5,
      -4.0, -2.5, -1.0, -0.25,  0.25, 1.0,
       2.5,  4.0,  5.0,  6.0,  -6.0,  0.75
    ]
    let xVals := xF.map floatToF16CanonicalZero

    -- HardSwish
    let expHsw := xVals.map fun u =>
      let x := f16ToFloat u
      x * max 0.0 (min 1.0 (x / 6.0 + 0.5))
    let gHsw := pbGraph "act_hsw" #[pbVI "x" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
      #[pbNode "HardSwish" "a0" #["x"] #["y"]]
    let mHsw ← parseVerifiedOnnx (pbWrapModel 17 gHsw)

    -- Mish
    let expMish := xVals.map fun u =>
      let x := f16ToFloat u
      let sp := if x > 20.0 then x else Float.log (1.0 + Float.exp x)
      x * Float.tanh sp
    let gMish := pbGraph "act_mish" #[pbVI "x" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
      #[pbNode "Mish" "a0" #["x"] #["y"]]
    let mMish ← parseVerifiedOnnx (pbWrapModel 18 gMish)

    -- Selu (default ONNX alpha/gamma)
    let seluA := 1.6732632423543772
    let seluG := 1.0507009873554805
    let expSelu := xVals.map fun u =>
      let x := f16ToFloat u
      seluG * (if x >= 0.0 then x else seluA * expm1 x)
    let gSelu := pbGraph "act_selu" #[pbVI "x" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
      #[pbNode "Selu" "a0" #["x"] #["y"]]
    let mSelu ← parseVerifiedOnnx (pbWrapModel 17 gSelu)

    -- Celu (alpha = 1.0, 0.5, 2.0)
    let celuCases : Array (String × Float) := #[("a1", 1.0), ("a05", 0.5), ("a2", 2.0)]
    let mut celuModels : Array (String × VerifiedOnnxModel × Array Float) := #[]
    for (cLbl, alpha) in celuCases do
      let expC := xVals.map fun u =>
        let x := f16ToFloat u
        if x >= 0.0 then x else alpha * expm1 (x / alpha)
      let gC := pbGraph s!"act_celu_{cLbl}" #[pbVI "x" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
        #[pbNode "Celu" "a0" #["x"] #["y"] #[pbAttrFloat "alpha" alpha]]
      let mC ← parseVerifiedOnnx (pbWrapModel 17 gC)
      celuModels := celuModels.push (cLbl, mC, expC)

    -- Softsign
    let expSs := xVals.map fun u =>
      let x := f16ToFloat u
      x / (1.0 + Float.abs x)
    let gSs := pbGraph "act_softsign" #[pbVI "x" #[1, 2, 2, 6]] #[pbVI "y" #[1, 2, 2, 6]] #[]
      #[pbNode "Softsign" "a0" #["x"] #["y"]]
    let mSs ← parseVerifiedOnnx (pbWrapModel 17 gSs)

    -- Constant-folded HardSwish -> Softsign chain
    let shCf : Shape4D := { n := 1, c := 1, h := 1, w := 4 }
    let cfIn := #[-3.0, 0.0, 1.5, 6.0]
    let expCf := cfIn.map fun x =>
      let h := x * max 0.0 (min 1.0 (x / 6.0 + 0.5))
      h / (1.0 + Float.abs h)
    let gCf := pbGraph "act_cf"
      #[pbVI "dummy" #[1, 1, 1, 4]] #[pbVI "y" #[1, 1, 1, 4]]
      #[pbF32Tensor "c" #[1, 1, 1, 4] cfIn]
      #[
        pbNode "HardSwish" "h0" #["c"] #["t"],
        pbNode "Softsign" "s0" #["t"] #["y"]
      ]
    let mCf ← parseVerifiedOnnx (pbWrapModel 17 gCf)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mHsw { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) expHsw 0.015 0.01 s!"hardswish ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mMish { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) expMish 0.03 0.02 s!"mish ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mSelu { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) expSelu 0.025 0.02 s!"selu ({tgt.name})")
      for (cLbl, mC, expC) in celuModels do
        checks := checks.push (fun () => do
          let co ← compileOnnx mC { target := tgt }
          checkClose (← verifyAndSimOnnx1 co sh sh xVals) expC 0.025 0.02 s!"celu_{cLbl} ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mSs { target := tgt }
        checkClose (← verifyAndSimOnnx1 co sh sh xVals) expSs 0.015 0.01 s!"softsign ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mCf { target := tgt }
        if co.lowered.summary.elidedCount < 2 then throw "act_cf: expected elidedCount >= 2"
        checkClose (← verifyAndSimOnnx1 co shCf shCf #[0, 0, 0, 0]) expCf 0.005 0.005 s!"act_cf ({tgt.name})")

    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "phaseE PRelu & Shrink: broadcast channel slope, exact +-lambd boundaries & bias (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 6a. PRelu with constant channel slope [C, 1, 1] and runtime slope [1, C, 1, 1]
    let shP : Shape4D := { n := 1, c := 3, h := 2, w := 4 }
    let xP := #[-4.0, -1.5, -0.5, -0.0, 0.0, 0.5, 2.0, 3.5,
                -2.0, -0.25, 0.0, 1.0, -3.0, 0.25, 1.5, -0.5,
                -1.0, 0.0, 0.75, -2.5, 4.0, -0.125, -3.5, 1.25].map floatToF16
    let slopes := #[0.25, -0.5, 0.75]
    let slopeU16 := slopes.map floatToF16
    let expP : Array UInt16 := Array.ofFn (n := 24) fun i =>
      let c := i.val / 8
      let xv := f16ToFloat xP[i.val]!
      if xv >= 0.0 then f16CanonZero xP[i.val]!
      else floatToF16CanonicalZero (xv * slopes[c]!)

    let gPConst := pbGraph "prelu_const_ch"
      #[pbVI "x" #[1, 3, 2, 4]] #[pbVI "y" #[1, 3, 2, 4]]
      #[pbF32Tensor "s" #[3, 1, 1] slopes]
      #[pbNode "PRelu" "p0" #["x", "s"] #["y"]]
    let mPConst ← parseVerifiedOnnx (pbWrapModel 17 gPConst)

    let shS : Shape4D := { n := 1, c := 3, h := 1, w := 1 }
    let gPRt := pbGraph "prelu_rt_ch"
      #[pbVI "x" #[1, 3, 2, 4], pbVI "s" #[1, 3, 1, 1]] #[pbVI "y" #[1, 3, 2, 4]] #[]
      #[pbNode "PRelu" "p0" #["x", "s"] #["y"]]
    let mPRt ← parseVerifiedOnnx (pbWrapModel 17 gPRt)

    -- 6b. Shrink: exact boundary x = +-lambd, +-lambd +- 1 ULP, +-0.0, with bias=0.0 and bias=0.25
    let shS2 : Shape4D := { n := 1, c := 1, h := 2, w := 6 }
    let lam05 := floatToF16 0.5
    let negLam05 := floatToF16 (-0.5)
    let xShrink : Array UInt16 := #[
      floatToF16 (-3.0), prevF16 negLam05, negLam05, nextF16 negLam05, floatToF16 (-0.25), f16NegZero,
      f16PosZero, floatToF16 0.25, prevF16 lam05, lam05, nextF16 lam05, floatToF16 3.0
    ]
    let refShrink (lam bias : Float) : Array UInt16 :=
      xShrink.map fun u =>
        let xv := f16ToFloat u
        if xv < -lam then floatToF16CanonicalZero (xv + bias)
        else if xv > lam then floatToF16CanonicalZero (xv - bias)
        else f16PosZero
    let expSh0 := refShrink 0.5 0.0
    let expShB := refShrink 0.5 0.25

    let gSh0 := pbGraph "shrink_b0" #[pbVI "x" #[1, 1, 2, 6]] #[pbVI "y" #[1, 1, 2, 6]] #[]
      #[pbNode "Shrink" "sh0" #["x"] #["y"] #[pbAttrFloat "lambd" 0.5, pbAttrFloat "bias" 0.0]]
    let mSh0 ← parseVerifiedOnnx (pbWrapModel 17 gSh0)

    let gShB := pbGraph "shrink_b025" #[pbVI "x" #[1, 1, 2, 6]] #[pbVI "y" #[1, 1, 2, 6]] #[]
      #[pbNode "Shrink" "sh0" #["x"] #["y"] #[pbAttrFloat "lambd" 0.5, pbAttrFloat "bias" 0.25]]
    let mShB ← parseVerifiedOnnx (pbWrapModel 17 gShB)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mPConst { target := tgt }
        checkBitsCanonZero (← verifyAndSimOnnx1 co shP shP xP) expP s!"prelu_const_ch ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mPRt { target := tgt }
        checkBitsCanonZero (← verifyAndSimOnnxMulti co #[(shP, xP), (shS, slopeU16)] shP) expP s!"prelu_rt_ch ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mSh0 { target := tgt }
        checkBitsCanonZero (← verifyAndSimOnnx1 co shS2 shS2 xShrink) expSh0 s!"shrink_b0 ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mShB { target := tgt }
        checkBitsCanonZero (← verifyAndSimOnnx1 co shS2 shS2 xShrink) expShB s!"shrink_b025 ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 7. Gather: runtime along C, H, W (negative, repeated, out-of-order,
  --    contiguous runs) + constant-folded int64 shape Gather -> Reshape!
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE Gather: runtime C/H/W (neg/repeat/out-of-order/contiguous) & const int64 shape Gather (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh : Shape4D := { n := 1, c := 5, h := 4, w := 6 }
    let xVals : Array UInt16 := Array.ofFn (n := 120) fun i =>
      floatToF16CanonicalZero (Float.ofInt ((i.val : Int) - 60) * 0.25)

    -- 7a. Axis 1 (C): [1, 2, 3, -1, 0, 1, 2] -> contiguous runs (1,3),(4,1),(0,3)
    let idxC : Array Int := #[1, 2, 3, -1, 0, 1, 2]
    let outShC : Shape4D := { n := 1, c := 7, h := 4, w := 6 }
    let expC := refGather4D sh xVals 1 idxC
    let gC := pbGraph "gather_c"
      #[pbVI "x" #[1, 5, 4, 6]] #[pbVI "y" #[1, 7, 4, 6]]
      #[pbI64Tensor "idx" #[7] idxC]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    let mC ← parseVerifiedOnnx (pbWrapModel 17 gC)

    -- 7b. Axis 2 (H): [3, -4, 1, 2, 1] -> [3, 0, 1, 2, 1]
    let idxH : Array Int := #[3, -4, 1, 2, 1]
    let outShH : Shape4D := { n := 1, c := 5, h := 5, w := 6 }
    let expH := refGather4D sh xVals 2 idxH
    let gH := pbGraph "gather_h"
      #[pbVI "x" #[1, 5, 4, 6]] #[pbVI "y" #[1, 5, 5, 6]]
      #[pbI64Tensor "idx" #[5] idxH]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 2]]
    let mH ← parseVerifiedOnnx (pbWrapModel 17 gH)

    -- 7c. Axis 3 (W): [5, 1, 2, 3, -6, 2, 5] -> unaligned W gather with wOut=7 > H=4!
    let idxW : Array Int := #[5, 1, 2, 3, -6, 2, 5]
    let outShW : Shape4D := { n := 1, c := 5, h := 4, w := 7 }
    let expW := refGather4D sh xVals 3 idxW
    let gW := pbGraph "gather_w"
      #[pbVI "x" #[1, 5, 4, 6]] #[pbVI "y" #[1, 5, 4, 7]]
      #[pbI64Tensor "idx" #[7] idxW]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" (-1)]]
    let mW ← parseVerifiedOnnx (pbWrapModel 17 gW)

    -- 7d. Axis 0 (batch) with single index [-1] -> identity elision
    let gN := pbGraph "gather_n"
      #[pbVI "x" #[1, 5, 4, 6]] #[pbVI "y" #[1, 5, 4, 6]]
      #[pbI64Tensor "idx" #[1] #[-1]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 0]]
    let mN ← parseVerifiedOnnx (pbWrapModel 17 gN)

    -- 7e. Constant-folded INT64 shape Gather -> Reshape (preserves `.inlineI64`!)
    --     input [1, 2, 3, 4] -> Reshape to gathered [1, 3, 2, 4] (W=4 preserved across 64B row stride!)
    let shRsIn : Shape4D := { n := 1, c := 2, h := 3, w := 4 }
    let shRsOut : Shape4D := { n := 1, c := 3, h := 2, w := 4 }
    let xRs := mkTestVals 24 15 0.5
    let gShapeGather := pbGraph "gather_i64_reshape"
      #[pbVI "x" #[1, 2, 3, 4]] #[pbVI "y" #[1, 3, 2, 4]]
      #[
        pbI64Tensor "pool" #[5] #[1, 99, 2, 4, 3],
        pbI64Tensor "sel" #[4] #[0, -1, 2, -2]
      ]
      #[
        pbNode "Gather" "g_sh" #["pool", "sel"] #["target_sh"] #[pbAttrInt "axis" 0],
        pbNode "Reshape" "rs0" #["x", "target_sh"] #["y"]
      ]
    let mShapeGather ← parseVerifiedOnnx (pbWrapModel 17 gShapeGather)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mC { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh outShC xVals) expC s!"gather_c ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mH { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh outShH xVals) expH s!"gather_h ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mW { target := tgt }
        checkBitsExact (← verifyAndSimOnnx1 co sh outShW xVals) expW s!"gather_w ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mN { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "gather_n: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co sh sh xVals) xVals s!"gather_n ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mShapeGather { target := tgt }
        if co.lowered.summary.elidedCount < 1 then throw "gather_i64_reshape: expected elidedCount >= 1"
        checkBitsExact (← verifyAndSimOnnx1 co shRsIn shRsOut xRs) xRs s!"gather_i64_reshape ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 8. Dilated Conv2d (k=3, d=2 -> 5x5 effective: SAME_UPPER, VALID, depthwise)
  --    & Dilated Conv1d (k=3, d=2 -> 1x5 effective: SAME_UPPER, VALID)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "phaseE Dilated Conv2d (SAME_UPPER/VALID/depthwise) & Conv1d (k=3, d=2) HWX sim (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 8a. Dense Dilated Conv2d: [1, 2, 6, 7], W [3, 2, 3, 3], d=[2, 2] -> 5x5 effective
    let shIn2 : Shape4D := { n := 1, c := 2, h := 6, w := 7 }
    let xIn2 := mkTestVals (2 * 6 * 7) 17 0.25
    let wDense : Array Float := Array.ofFn (n := 3 * 2 * 3 * 3) fun i =>
      let k : Int := (((i.val * 7 + 3) % 9) : Int) - 4
      Float.ofInt k * 0.25
    let bDense : Array Float := #[0.25, -0.5, 0.125]

    let (expSame, hoS, woS) := refDilatedConv2d 2 6 7 3 3 3 1 1 2 2 2 2 2 2 1 xIn2 wDense (some bDense)
    let shOutS : Shape4D := { n := 1, c := 3, h := hoS, w := woS }
    let gConvSame := pbGraph "dconv2d_same"
      #[pbVI "x" #[1, 2, 6, 7]] #[pbVI "y" #[1, 3, hoS, woS]]
      #[pbF32Tensor "w" #[3, 2, 3, 3] wDense, pbF32Tensor "b" #[3] bDense]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[
        pbAttrInts "dilations" #[2, 2],
        pbAttrString "auto_pad" "SAME_UPPER"
      ]]
    let mConvSame ← parseVerifiedOnnx (pbWrapModel 17 gConvSame)

    let (expValid, hoV, woV) := refDilatedConv2d 2 6 7 3 3 3 1 1 2 2 0 0 0 0 1 xIn2 wDense (some bDense)
    let shOutV : Shape4D := { n := 1, c := 3, h := hoV, w := woV }
    let gConvValid := pbGraph "dconv2d_valid"
      #[pbVI "x" #[1, 2, 6, 7]] #[pbVI "y" #[1, 3, hoV, woV]]
      #[pbF32Tensor "w" #[3, 2, 3, 3] wDense, pbF32Tensor "b" #[3] bDense]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[
        pbAttrInts "dilations" #[2, 2],
        pbAttrString "auto_pad" "VALID"
      ]]
    let mConvValid ← parseVerifiedOnnx (pbWrapModel 17 gConvValid)

    -- 8b. Depthwise Dilated Conv2d: [1, 4, 6, 6], W [4, 1, 3, 3], group=4, d=[2, 2], SAME_UPPER
    let shDw : Shape4D := { n := 1, c := 4, h := 6, w := 6 }
    let xDw := mkTestVals (4 * 6 * 6) 23 0.25
    let wDw : Array Float := Array.ofFn (n := 4 * 1 * 3 * 3) fun i =>
      let k : Int := (((i.val * 5 + 2) % 7) : Int) - 3
      Float.ofInt k * 0.25
    let bDw : Array Float := #[0.5, -0.25, 0.0, 0.75]
    let (expDw, hoDw, woDw) := refDilatedConv2d 4 6 6 4 3 3 1 1 2 2 2 2 2 2 4 xDw wDw (some bDw)
    let shOutDw : Shape4D := { n := 1, c := 4, h := hoDw, w := woDw }
    let gConvDw := pbGraph "dconv2d_dw"
      #[pbVI "x" #[1, 4, 6, 6]] #[pbVI "y" #[1, 4, hoDw, woDw]]
      #[pbF32Tensor "w" #[4, 1, 3, 3] wDw, pbF32Tensor "b" #[4] bDw]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[
        pbAttrInts "dilations" #[2, 2],
        pbAttrInt "group" 4,
        pbAttrString "auto_pad" "SAME_UPPER"
      ]]
    let mConvDw ← parseVerifiedOnnx (pbWrapModel 17 gConvDw)

    -- 8c. Dilated Conv1d: [1, 2, 9], W [3, 2, 3], d=[2] -> 1x5 effective (SAME_UPPER & VALID)
    --     Note: 3D logical [1, C, L] maps to physical ANE [1, C, 1, L]
    let shIn1d : Shape4D := { n := 1, c := 2, h := 1, w := 9 }
    let xIn1d := mkTestVals (2 * 9) 29 0.25
    let w1d : Array Float := Array.ofFn (n := 3 * 2 * 3) fun i =>
      let k : Int := (((i.val * 11 + 1) % 9) : Int) - 4
      Float.ofInt k * 0.25
    let b1d : Array Float := #[-0.25, 0.5, 0.125]
    let (exp1dSame, _, wo1S) := refDilatedConv2d 2 1 9 3 1 3 1 1 1 2 0 2 0 2 1 xIn1d w1d (some b1d)
    let shOut1dS : Shape4D := { n := 1, c := 3, h := 1, w := wo1S }
    let g1dSame := pbGraph "dconv1d_same"
      #[pbVI "x" #[1, 2, 9]] #[pbVI "y" #[1, 3, wo1S]]
      #[pbF32Tensor "w" #[3, 2, 3] w1d, pbF32Tensor "b" #[3] b1d]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[
        pbAttrInts "dilations" #[2],
        pbAttrString "auto_pad" "SAME_UPPER"
      ]]
    let m1dSame ← parseVerifiedOnnx (pbWrapModel 17 g1dSame)

    let (exp1dValid, _, wo1V) := refDilatedConv2d 2 1 9 3 1 3 1 1 1 2 0 0 0 0 1 xIn1d w1d (some b1d)
    let shOut1dV : Shape4D := { n := 1, c := 3, h := 1, w := wo1V }
    let g1dValid := pbGraph "dconv1d_valid"
      #[pbVI "x" #[1, 2, 9]] #[pbVI "y" #[1, 3, wo1V]]
      #[pbF32Tensor "w" #[3, 2, 3] w1d, pbF32Tensor "b" #[3] b1d]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["y"] #[
        pbAttrInts "dilations" #[2],
        pbAttrString "auto_pad" "VALID"
      ]]
    let m1dValid ← parseVerifiedOnnx (pbWrapModel 17 g1dValid)

    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx mConvSame { target := tgt }
        checkClose (← verifyAndSimOnnx1 co shIn2 shOutS xIn2) expSame 0.02 0.01 s!"dconv2d_same ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mConvValid { target := tgt }
        checkClose (← verifyAndSimOnnx1 co shIn2 shOutV xIn2) expValid 0.02 0.01 s!"dconv2d_valid ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx mConvDw { target := tgt }
        checkClose (← verifyAndSimOnnx1 co shDw shOutDw xDw) expDw 0.02 0.01 s!"dconv2d_dw ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx m1dSame { target := tgt }
        checkClose (← verifyAndSimOnnx1 co shIn1d shOut1dS xIn1d) exp1dSame 0.02 0.01 s!"dconv1d_same ({tgt.name})")
      checks := checks.push (fun () => do
        let co ← compileOnnx m1dValid { target := tgt }
        checkClose (← verifyAndSimOnnx1 co shIn1d shOut1dV xIn1d) exp1dValid 0.02 0.01 s!"dconv1d_valid ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 9. Fail-Closed Negative Tests
  -- ==========================================================================
  tasks := tasks.push (fun () => checkErr "phaseE neg Dropout: training_mode=true rejected" (do
    let g := pbGraph "dr_train"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbF32Tensor "r" #[] #[0.5], pbBoolTensor "tm" #[] #[true]]
      #[pbNode "Dropout" "d0" #["x", "r", "tm"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "training_mode=true")

  tasks := tasks.push (fun () => checkErr "phaseE neg Dropout: consumed 2nd mask output rejected" (do
    let g := pbGraph "dr_mask_used"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[
        pbNode "Dropout" "d0" #["x"] #["t", "mask"],
        pbNode "Add" "a0" #["t", "mask"] #["y"]
      ]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "mask output")

  tasks := tasks.push (fun () => checkErr "phaseE neg GroupNorm: num_groups not dividing C rejected" (do
    let g := pbGraph "gn_bad_g"
      #[pbVI "x" #[1, 8, 2, 2]] #[pbVI "y" #[1, 8, 2, 2]]
      #[pbF32Tensor "sc" #[8] (Array.replicate 8 1.0), pbF32Tensor "b" #[8] (Array.replicate 8 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 3]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 g)) { target := .h17 }
  ) "divisible")

  tasks := tasks.push (fun () => checkErr "phaseE neg GroupNorm: num_groups <= 0 rejected" (do
    let g := pbGraph "gn_g0"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 2, 2]]
      #[pbF32Tensor "sc" #[4] (Array.replicate 4 1.0), pbF32Tensor "b" #[4] (Array.replicate 4 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 0]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 g)) { target := .h17 }
  ) "num_groups")

  tasks := tasks.push (fun () => checkErr "phaseE neg GroupNorm: mismatched scale/B shapes rejected" (do
    let g := pbGraph "gn_mismatch"
      #[pbVI "x" #[1, 8, 2, 2]] #[pbVI "y" #[1, 8, 2, 2]]
      #[pbF32Tensor "sc" #[8] (Array.replicate 8 1.0), pbF32Tensor "b" #[2] (Array.replicate 2 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 g)) { target := .h17 }
  ) "mismatched")

  tasks := tasks.push (fun () => checkErr "phaseE neg GroupNorm: invalid scale/B length rejected" (do
    let g := pbGraph "gn_bad_len"
      #[pbVI "x" #[1, 8, 2, 2]] #[pbVI "y" #[1, 8, 2, 2]]
      #[pbF32Tensor "sc" #[4] (Array.replicate 4 1.0), pbF32Tensor "b" #[4] (Array.replicate 4 0.0)]
      #[pbNode "GroupNormalization" "gn0" #["x", "sc", "b"] #["y"] #[pbAttrInt "num_groups" 2]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 21 g)) { target := .h17 }
  ) "incompatible")

  tasks := tasks.push (fun () => checkErr "phaseE neg InstanceNorm: negative epsilon rejected" (do
    let g := pbGraph "in_neg_eps"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 4, 2, 2]]
      #[pbF32Tensor "sc" #[4] (Array.replicate 4 1.0), pbF32Tensor "b" #[4] (Array.replicate 4 0.0)]
      #[pbNode "InstanceNormalization" "in0" #["x", "sc", "b"] #["y"] #[pbAttrFloat "epsilon" (-1e-5)]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "epsilon")

  tasks := tasks.push (fun () => checkErr "phaseE neg Celu: alpha <= 0 rejected" (do
    let g := pbGraph "celu_a0"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Celu" "c0" #["x"] #["y"] #[pbAttrFloat "alpha" 0.0]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "alpha must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "phaseE neg Shrink: lambd < 0 rejected" (do
    let g := pbGraph "shrink_neg_lam"
      #[pbVI "x" #[1, 2, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Shrink" "s0" #["x"] #["y"] #[pbAttrFloat "lambd" (-0.25)]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "lambd must be finite and >= 0")

  tasks := tasks.push (fun () => checkErr "phaseE neg Gather: out-of-bounds index rejected" (do
    let g := pbGraph "gather_oob"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[1, 2, 2, 2]]
      #[pbI64Tensor "idx" #[2] #[0, 4]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "phaseE neg Gather: batch-axis 0 with len != 1 rejected" (do
    let g := pbGraph "gather_n2"
      #[pbVI "x" #[1, 4, 2, 2]] #[pbVI "y" #[2, 4, 2, 2]]
      #[pbI64Tensor "idx" #[2] #[0, 0]]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 0]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "batch axis 0")

  tasks := tasks.push (fun () => checkErr "phaseE neg Gather: dynamic runtime indices rejected" (do
    let g := pbGraph "gather_dyn"
      #[pbVI "x" #[1, 4, 2, 2], pbVI "idx" #[1, 2, 1, 1]] #[pbVI "y" #[1, 2, 2, 2]] #[]
      #[pbNode "Gather" "g0" #["x", "idx"] #["y"] #[pbAttrInt "axis" 1]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "constant integer tensor")

  tasks := tasks.push (fun () => checkErr "phaseE neg Conv: non-positive dilations rejected" (do
    let g := pbGraph "conv_bad_dil"
      #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, 4, 4]]
      #[pbF32Tensor "w" #[2, 2, 3, 3] (Array.replicate 36 0.25)]
      #[pbNode "Conv" "c0" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[0, 2]]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "dilations must be 2 positive ints")

  tasks := tasks.push (fun () => checkErr "phaseE neg Conv: quantized dilated weight rejected" (do
    let g := pbGraph "conv_q_dil"
      #[pbVI "x" #[1, 2, 6, 6]] #[pbVI "y" #[1, 2, 6, 6]]
      #[
        pbI8Tensor "wq" #[2, 2, 3, 3] (Array.replicate 36 1),
        pbF32Tensor "ws" #[] #[0.25]
      ]
      #[
        pbNode "DequantizeLinear" "dq0" #["wq", "ws"] #["w"],
        pbNode "Conv" "c0" #["x", "w"] #["y"] #[
          pbAttrInts "dilations" #[2, 2],
          pbAttrString "auto_pad" "SAME_UPPER"
        ]
      ]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "quantized dilated weights")

  runTasks parallel tasks

end NormActGatherE2ETests
