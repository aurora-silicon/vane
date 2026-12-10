module

public import Test.Harness

namespace PadResizeE2ETests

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
-- Local Protobuf Builders & Exact FP16 Surface / Reference Helpers
-- ============================================================================

private def attrFloats : Nat := 6

private def pbAttrFloats (name : String) (vals : Array Float) : ProtoBuilder :=
  ((ProtoBuilder.empty.writeString 1 name).writePackedFloat32 7 vals).writeInt64 20 attrFloats

private def pbAttrFloatBits (name : String) (bits : UInt32) : ProtoBuilder :=
  let b1 := (ProtoBuilder.empty.writeString 1 name).appendTag 2 wireFixed32
  let b2 : ProtoBuilder := { buf := pushU32LE b1.buf bits }
  b2.writeInt64 20 attrFloat

private def pbAttrFloatsBits (name : String) (bitsArr : Array UInt32) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity (4 * bitsArr.size)
  for u in bitsArr do
    raw := pushU32LE raw u
  return ((ProtoBuilder.empty.writeString 1 name).writeBytes 7 raw).writeInt64 20 attrFloats

private def pbF32BitsTensor (name : String) (dims : Array Int) (bitsArr : Array UInt32) : ProtoBuilder := Id.run do
  let mut raw := ByteArray.emptyWithCapacity (4 * bitsArr.size)
  for u in bitsArr do
    raw := pushU32LE raw u
  let mut tb := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat
  tb := tb.writePackedInt64 1 dims
  return tb.writeBytes 9 raw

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

/-- Verify a compiled single-input ONNX model and simulate its raw HWX bytes through
    `Vane.Spec.Machine.runBytes` (the exact machine model behind `vane sim-hwx`). -/
private def verifyAndSimOnnx
    (co : CompiledOnnx) (inSh outSh : Shape4D) (xVals : Array UInt16) :
    Except String (Array UInt16) := do
  let _ ← verifyCompiledOnnx co
  if co.lowered.summary.outputShape != outSh then
    throw s!"outputShape {repr co.lowered.summary.outputShape} != expected {repr outSh}"
  let inBytes ← packSurfaceFp16 inSh xVals
  let outs ← Vane.Spec.Machine.runBytes co.compiled.hwx #[inBytes]
  let some outBytes := outs[0]?
    | throw "Vane.Spec.Machine.runBytes returned no output surface"
  unpackSurfaceFp16 outSh outBytes

/-- Synthesize deterministic non-uniform dyadic fp16 values (exact multiples of `0.125` in `[-3.0, 3.0]`). -/
private def mkDyadicF16 (count seed : Nat) : Array UInt16 :=
  Array.ofFn (n := count) fun i =>
    let k : Int := (((i.val * 17 + seed * 11 + 5) % 49) : Int) - 24
    floatToF16CanonicalZero (Float.ofInt k * 0.125)

/-- Synthesize deterministic general fractional fp16 values (`0.13 * k`, non-dyadic). -/
private def mkFracF16 (count seed : Nat) : Array UInt16 :=
  Array.ofFn (n := count) fun i =>
    let k : Int := (((i.val * 23 + seed * 7 + 3) % 31) : Int) - 15
    floatToF16CanonicalZero (Float.ofInt k * 0.13)

/-- Analytical ONNX 2D spatial `Pad` reference matching `internal/ref/view.go` `Pad2d`. -/
private def refPad2d
    (x : Array UInt16) (c h w pT pL pB pR : Nat) (mode : String) (constValBits : UInt16) :
    Array UInt16 := Id.run do
  let outH := h + pT + pB
  let outW := w + pL + pR
  let fill := if constValBits == f16NegZero then f16PosZero else constValBits
  let twoMaxH : Int := 2 * ((h : Int) - 1)
  let twoMaxW : Int := 2 * ((w : Int) - 1)
  let mut out : Array UInt16 := Array.mkEmpty (c * outH * outW)
  for ch in [:c] do
    for oy in [:outH] do
      let iy0 : Int := (oy : Int) - (pT : Int)
      for ox in [:outW] do
        let ix0 : Int := (ox : Int) - (pL : Int)
        let v : UInt16 :=
          if mode == "constant" then
            if iy0 < 0 || iy0 >= (h : Int) || ix0 < 0 || ix0 >= (w : Int) then
              fill
            else
              x[(ch * h + iy0.toNat) * w + ix0.toNat]!
          else if mode == "edge" then
            let iy := if iy0 < 0 then 0 else if iy0 >= (h : Int) then h - 1 else iy0.toNat
            let ix := if ix0 < 0 then 0 else if ix0 >= (w : Int) then w - 1 else ix0.toNat
            x[(ch * h + iy) * w + ix]!
          else
            -- reflect
            let iy :=
              if iy0 < 0 then (-iy0).toNat
              else if iy0 >= (h : Int) then (twoMaxH - iy0).toNat
              else iy0.toNat
            let ix :=
              if ix0 < 0 then (-ix0).toNat
              else if ix0 >= (w : Int) then (twoMaxW - ix0).toNat
              else ix0.toNat
            x[(ch * h + iy) * w + ix]!
        out := out.push v
  return out

private structure LinearTap where
  i0 : Nat
  i1 : Nat
  w0 : Float
  w1 : Float
  deriving Inhabited

private def makeLinearTaps (inDim outDim : Nat) (coordMode : String) : Array LinearTap := Id.run do
  let maxCoord := Float.ofNat (inDim - 1)
  let mut taps : Array LinearTap := Array.mkEmpty outDim
  for o in [:outDim] do
    let src0 : Float :=
      if coordMode == "half_pixel" then
        (Float.ofNat o + 0.5) * Float.ofNat inDim / Float.ofNat outDim - 0.5
      else if coordMode == "pytorch_half_pixel" then
        if outDim > 1 then
          (Float.ofNat o + 0.5) * Float.ofNat inDim / Float.ofNat outDim - 0.5
        else
          0.0
      else
        -- asymmetric
        Float.ofNat o * Float.ofNat inDim / Float.ofNat outDim
    let src := if src0 < 0.0 then 0.0 else if src0 > maxCoord then maxCoord else src0
    let i0 := min (inDim - 1) src.floor.toUInt64.toNat
    let i1 := min (inDim - 1) (i0 + 1)
    let w1 := src - Float.ofNat i0
    let w0 := 1.0 - w1
    taps := taps.push { i0 := i0, i1 := i1, w0 := w0, w1 := w1 }
  return taps

/-- Analytical ONNX bilinear `Resize` reference matching `internal/ref/view.go` `ResizeLinear`
    (float64 interpolation rounded to fp16 with canonical `+0.0`). -/
private def refResizeLinear
    (x : Array UInt16) (c h w outH outW : Nat) (coordMode : String) : Array UInt16 := Id.run do
  if outH == h && outW == w then
    return x
  let yTaps := makeLinearTaps h outH coordMode
  let xTaps := makeLinearTaps w outW coordMode
  let mut out : Array UInt16 := Array.mkEmpty (c * outH * outW)
  for ch in [:c] do
    for oy in [:outH] do
      let yt := yTaps[oy]!
      for ox in [:outW] do
        let xt := xTaps[ox]!
        let v00 := f16ToFloat x[(ch * h + yt.i0) * w + xt.i0]!
        let v01 := f16ToFloat x[(ch * h + yt.i0) * w + xt.i1]!
        let v10 := f16ToFloat x[(ch * h + yt.i1) * w + xt.i0]!
        let v11 := f16ToFloat x[(ch * h + yt.i1) * w + xt.i1]!
        let top := xt.w0 * v00 + xt.w1 * v01
        let bot := xt.w0 * v10 + xt.w1 * v11
        out := out.push (floatToF16CanonicalZero (yt.w0 * top + yt.w1 * bot))
  return out

private def checkBitsExact (got exp : Array UInt16) (label : String) : Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  for i in [:got.size] do
    if got[i]! != exp[i]! then
      throw s!"{label}: fp16 bit mismatch at idx={i}: got={toHex got[i]!.toNat} ({f16ToFloat got[i]!}) != exp={toHex exp[i]!.toNat} ({f16ToFloat exp[i]!})"

private def checkFp16Tol (got exp : Array UInt16) (tol : Float) (label : String) : Except String Unit := do
  if got.size != exp.size then
    throw s!"{label}: length mismatch ({got.size} != {exp.size})"
  let mut maxErr : Float := 0.0
  let mut maxIdx : Nat := 0
  for i in [:got.size] do
    let gv := f16ToFloat got[i]!
    let ev := f16ToFloat exp[i]!
    if gv.isNaN || gv.isInf then
      throw s!"{label}: non-finite output at idx={i} ({toHex got[i]!.toNat})"
    let err := Float.abs (gv - ev)
    if err > maxErr then
      maxErr := err
      maxIdx := i
  if maxErr > tol then
    throw s!"{label}: maxAbsErr={maxErr} > tol={tol} at idx={maxIdx} (got={f16ToFloat got[maxIdx]!}, exp={f16ToFloat exp[maxIdx]!})"

/-- Analytical float64 Conv2d (with optional bias + optional ReLU) on fp16 inputs for U-Net check. -/
private def refConv2dFp16
    (x : Array UInt16) (cin h w : Nat)
    (weights : Array Float) (cout kh kw pt pl pb pr : Nat)
    (bias? : Option (Array Float) := none) (relu : Bool := false) : Array UInt16 := Id.run do
  let ho := h + pt + pb - kh + 1
  let wo := w + pl + pr - kw + 1
  let mut out : Array UInt16 := Array.mkEmpty (cout * ho * wo)
  for oc in [:cout] do
    let bVal := match bias? with | some bs => bs[oc]! | none => 0.0
    for oy in [:ho] do
      for ox in [:wo] do
        let mut acc := bVal
        for ic in [:cin] do
          for ky in [:kh] do
            let iy : Int := (oy + ky : Nat) - (pt : Int)
            if iy >= 0 && iy < (h : Int) then
              for kx in [:kw] do
                let ix : Int := (ox + kx : Nat) - (pl : Int)
                if ix >= 0 && ix < (w : Int) then
                  let xv := f16ToFloat x[(ic * h + iy.toNat) * w + ix.toNat]!
                  let wv := f16ToFloat (floatToF16CanonicalZero weights[((oc * cin + ic) * kh + ky) * kw + kx]!)
                  acc := acc + xv * wv
        let yv := if relu && acc < 0.0 then 0.0 else acc
        out := out.push (floatToF16CanonicalZero yv)
  return out

-- ============================================================================
-- Phase C2c+d Test Suite: Spatial Pad & Bilinear 2x Resize / Upsample
-- ============================================================================

public def runPadResizeE2ETests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- ==========================================================================
  -- 1. Spatial Pad: constant (0.0, +1.5, -2.25, -0.0), edge, reflect (opset 11+)
  --    Bit-exact HWX simulation via Vane.Spec.Machine on BOTH H16 & H17
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2c Pad (opset 11+): constant/edge/reflect + asymmetric + H/W-only + 1x1 bit-exact HWX sim (H16 & H17)" (do
    let cases : Array (String × Nat × Nat × Nat × Nat × Nat × Nat × Nat × String × Option Float) := #[
      ("const_zero",        3, 4, 5, 1, 2, 2, 1, "constant", some 0.0),
      ("const_pos",         2, 3, 4, 2, 1, 1, 3, "constant", some 1.5),
      ("const_neg",         2, 4, 3, 1, 3, 2, 1, "constant", some (-2.25)),
      ("const_neg_zero",    2, 3, 3, 1, 1, 1, 1, "constant", some (-0.0)),
      ("const_default_val", 2, 3, 4, 1, 2, 0, 1, "constant", none),
      ("const_h_only",      3, 4, 5, 2, 0, 1, 0, "constant", some 0.75),
      ("const_w_only",      3, 4, 5, 0, 2, 0, 3, "constant", some (-0.5)),
      ("const_1x1",         2, 1, 1, 1, 2, 2, 1, "constant", some 3.5),
      ("edge_asym",         3, 4, 5, 2, 1, 1, 3, "edge",     none),
      ("edge_h_only",       2, 3, 5, 2, 0, 1, 0, "edge",     none),
      ("edge_w_only",       2, 5, 3, 0, 2, 0, 1, "edge",     none),
      ("edge_1x1",          2, 1, 1, 1, 2, 1, 1, "edge",     none),
      ("reflect_asym",      3, 4, 5, 2, 3, 1, 2, "reflect",  none),
      ("reflect_max_dim",   2, 3, 4, 2, 3, 2, 3, "reflect",  none),
      ("reflect_h_only",    2, 4, 5, 3, 0, 2, 0, "reflect",  none),
      ("reflect_w_only",    2, 5, 4, 0, 2, 0, 3, "reflect",  none)
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for idx in [:cases.size] do
      let (lbl, c, h, w, pT, pL, pB, pR, mode, cVal?) := cases[idx]!
      let xVals := mkDyadicF16 (c * h * w) (idx + 1)
      let inSh : Shape4D := { n := 1, c := c, h := h, w := w }
      let outSh : Shape4D := { n := 1, c := c, h := h + pT + pB, w := w + pL + pR }
      let cBits := match cVal? with
        | some v => floatToF16CanonicalZero v
        | none => f16PosZero
      let exp := refPad2d xVals c h w pT pL pB pR mode cBits
      let mut inits : Array ProtoBuilder := #[pbI64Tensor "pads" #[8] #[0, 0, pT, pL, 0, 0, pB, pR]]
      let mut ndInps : Array String := #["x", "pads"]
      if let some v := cVal? then
        let shape := if idx % 2 == 0 then #[] else #[1]
        inits := inits.push (pbF32Tensor "cval" shape #[v])
        ndInps := ndInps.push "cval"
      let gb := pbGraph s!"pad_{lbl}"
        #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, outSh.h, outSh.w]]
        inits #[pbNode "Pad" "p0" ndInps #["y"] #[pbAttrString "mode" mode]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnx co inSh outSh xVals
          checkBitsExact got exp s!"pad_{lbl} ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 2. Spatial Pad: opset <= 10 attributes (pads + value) & opset 18 axes input
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2c Pad: opset 10 attributes (pads/value) & opset 18 axes (pos/neg/reversed/single) bit-exact HWX sim (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let xVals := mkDyadicF16 (2 * 4 * 5) 77
    let inSh : Shape4D := { n := 1, c := 2, h := 4, w := 5 }

    -- Opset 10 constant / edge / reflect
    for (mode, val) in #[("constant", -1.25), ("edge", 0.0), ("reflect", 0.0)] do
      let outSh : Shape4D := { n := 1, c := 2, h := 7, w := 8 }
      let exp := refPad2d xVals 2 4 5 1 2 2 1 mode (floatToF16CanonicalZero val)
      let attrs :=
        if mode == "constant" then
          #[pbAttrString "mode" mode, pbAttrInts "pads" #[0, 0, 1, 2, 0, 0, 2, 1], pbAttrFloat "value" val]
        else
          #[pbAttrString "mode" mode, pbAttrInts "pads" #[0, 0, 1, 2, 0, 0, 2, 1]]
      let gb := pbGraph s!"pad10_{mode}"
        #[pbVI "x" #[1, 2, 4, 5]] #[pbVI "y" #[1, 2, 7, 8]] #[]
        #[pbNode "Pad" "p0" #["x"] #["y"] attrs]
      let m ← parseVerifiedOnnx (pbWrapModel 10 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnx co inSh outSh xVals
          checkBitsExact got exp s!"pad10_{mode} ({tgt.name})")

    -- Opset 18 axes: [2, 3], [-2, -1], [3, 2] (reversed), [2] (H only), [-1] (W only)
    let axesCases : Array (String × Array Int × Array Int × Nat × Nat × Nat × Nat × String × Float) := #[
      ("ax_2_3",    #[2, 3],   #[1, 2, 2, 1], 1, 2, 2, 1, "constant", 2.5),
      ("ax_neg",    #[-2, -1], #[2, 1, 1, 2], 2, 1, 1, 2, "reflect",  0.0),
      ("ax_rev",    #[3, 2],   #[2, 1, 3, 2], 1, 2, 2, 3, "edge",     0.0),
      ("ax_h_only", #[2],      #[2, 1],       2, 0, 1, 0, "reflect",  0.0),
      ("ax_w_only", #[-1],     #[1, 3],       0, 1, 0, 3, "constant", -0.75)
    ]
    for (lbl, axes, pads, pT, pL, pB, pR, mode, cVal) in axesCases do
      let outSh : Shape4D := { n := 1, c := 2, h := 4 + pT + pB, w := 5 + pL + pR }
      let exp := refPad2d xVals 2 4 5 pT pL pB pR mode (floatToF16CanonicalZero cVal)
      let inits :=
        if mode == "constant" then
          #[pbI64Tensor "pads" #[pads.size] pads, pbF32Tensor "cval" #[] #[cVal], pbI64Tensor "axes" #[axes.size] axes]
        else
          #[pbI64Tensor "pads" #[pads.size] pads, pbI64Tensor "axes" #[axes.size] axes]
      let ndInps := if mode == "constant" then #["x", "pads", "cval", "axes"] else #["x", "pads", "", "axes"]
      let gb := pbGraph s!"pad18_{lbl}"
        #[pbVI "x" #[1, 2, 4, 5]] #[pbVI "y" #[1, 2, outSh.h, outSh.w]]
        inits #[pbNode "Pad" "p0" ndInps #["y"] #[pbAttrString "mode" mode]]
      let m ← parseVerifiedOnnx (pbWrapModel 18 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnx co inSh outSh xVals
          checkBitsExact got exp s!"pad18_{lbl} ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 3. Spatial Pad: zero-pad alias elision (including reflect on dim=1 & allowViewOps=false)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2c Pad: zero-pad elision (opset 10/11/18, reflect dim=1, allowViewOps=false) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let sh1 : Shape4D := { n := 1, c := 4, h := 1, w := 1 }
    let x1 := mkDyadicF16 4 99
    let expRelu := x1.map fun u => if (u &&& 0x8000) != 0 then f16PosZero else u
    -- Opset 11 reflect with 0 pads on dim=1 (1x1) -> Relu: zero-pad elides to 1 task even with allowViewOps=false
    let g11 := pbGraph "pad_zero_reflect_1x1"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[1, 4, 1, 1]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 0, 0, 0, 0, 0, 0]]
      #[
        pbNode "Pad" "p0" #["x", "pads"] #["p_out"] #[pbAttrString "mode" "reflect"],
        pbNode "Relu" "r0" #["p_out"] #["y"]
      ]
    let m11 ← parseVerifiedOnnx (pbWrapModel 17 g11)

    -- Opset 10 constant 0-pad -> Relu
    let g10 := pbGraph "pad_zero_op10"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[1, 4, 1, 1]] #[]
      #[
        pbNode "Pad" "p0" #["x"] #["p_out"] #[pbAttrInts "pads" #[0, 0, 0, 0, 0, 0, 0, 0], pbAttrFloat "value" 3.0],
        pbNode "Relu" "r0" #["p_out"] #["y"]
      ]
    let m10 ← parseVerifiedOnnx (pbWrapModel 10 g10)

    -- Opset 18 axes=[1] with [0, 0] pads (zero C-pad elides!) -> Relu
    let g18 := pbGraph "pad_zero_op18_c"
      #[pbVI "x" #[1, 4, 1, 1]] #[pbVI "y" #[1, 4, 1, 1]]
      #[pbI64Tensor "pads" #[2] #[0, 0], pbI64Tensor "axes" #[1] #[1]]
      #[
        pbNode "Pad" "p0" #["x", "pads", "", "axes"] #["p_out"] #[pbAttrString "mode" "edge"],
        pbNode "Relu" "r0" #["p_out"] #["y"]
      ]
    let m18 ← parseVerifiedOnnx (pbWrapModel 18 g18)

    for (lbl, m) in #[("op11_reflect_1x1", m11), ("op10_const", m10), ("op18_c0", m18)] do
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt, allowViewOps := false }
          if co.lowered.summary.elidedCount < 1 then
            throw s!"{lbl}: expected elidedCount >= 1, got {co.lowered.summary.elidedCount}"
          if co.compiled.taskCount != 1 then
            throw s!"{lbl}: expected 1 task after zero-pad elision, got {co.compiled.taskCount}"
          let got ← verifyAndSimOnnx co sh1 sh1 x1
          checkBitsExact got expRelu s!"{lbl} ({tgt.name})")
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 4. Spatial Pad: large tiled spatial sizes (W > 128 sim + 256x256 & 512x512 H16/H17)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2c Pad tiled: W=130 bit-exact sim + 256x256 & 512x512 verify on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    -- Bit-exact HWX simulation of tiled W > 128 (non-128-multiple W=130 -> W'=135)
    let shIn : Shape4D := { n := 1, c := 2, h := 4, w := 130 }
    let shOut : Shape4D := { n := 1, c := 2, h := 6, w := 135 }
    let xBigW := mkDyadicF16 (2 * 4 * 130) 123
    for mode in #["constant", "edge", "reflect"] do
      let cVal := if mode == "constant" then -1.5 else 0.0
      let exp := refPad2d xBigW 2 4 130 1 2 1 3 mode (floatToF16CanonicalZero cVal)
      let inits :=
        if mode == "constant" then
          #[pbI64Tensor "pads" #[8] #[0, 0, 1, 2, 0, 0, 1, 3], pbF32Tensor "cval" #[] #[cVal]]
        else
          #[pbI64Tensor "pads" #[8] #[0, 0, 1, 2, 0, 0, 1, 3]]
      let ndInps := if mode == "constant" then #["x", "pads", "cval"] else #["x", "pads"]
      let gb := pbGraph s!"pad_w130_{mode}"
        #[pbVI "x" #[1, 2, 4, 130]] #[pbVI "y" #[1, 2, 6, 135]]
        inits #[pbNode "Pad" "p0" ndInps #["y"] #[pbAttrString "mode" mode]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnx co shIn shOut xBigW
          checkBitsExact got exp s!"pad_w130_{mode} ({tgt.name})")

    -- Large 256x256 -> 260x260 and 512x512 -> 514x514 compile & verify on H16 & H17
    for (dim, pad, mode) in #[(256, 2, "constant"), (256, 2, "edge"), (256, 2, "reflect"),
                              (512, 1, "constant"), (512, 1, "edge"), (512, 1, "reflect")] do
      let outD := dim + 2 * pad
      let gb := pbGraph s!"pad_{dim}_{mode}"
        #[pbVI "x" #[1, 4, dim, dim]] #[pbVI "y" #[1, 4, outD, outD]]
        #[pbI64Tensor "pads" #[8] #[0, 0, pad, pad, 0, 0, pad, pad]]
        #[pbNode "Pad" "p0" #["x", "pads"] #["y"] #[pbAttrString "mode" mode]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let _ ← verifyCompiledOnnx co)
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 5. Spatial Pad fail-closed negative tests
  -- ==========================================================================
  tasks := tasks.push (fun () => checkErr "c2c neg Pad: non-zero N pad rejected" (do
    let g := pbGraph "pad_n" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[2, 4, 4, 4]]
      #[pbI64Tensor "pads" #[8] #[1, 0, 0, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "only supports spatial")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: non-zero C pad rejected" (do
    let g := pbGraph "pad_c" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 6, 4, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 1, 0, 0, 0, 1, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "only supports spatial")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: opset 18 non-zero C pad via axes=[1] rejected" (do
    let g := pbGraph "pad_ax_c" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 6, 4, 4]]
      #[pbI64Tensor "pads" #[2] #[1, 1], pbI64Tensor "axes" #[1] #[1]]
      #[pbNode "Pad" "p0" #["x", "pads", "", "axes"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 18 g)) { target := .h17 }
  ) "only supports spatial")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: negative pad rejected" (do
    let g := pbGraph "pad_neg" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 3, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, -1, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "negative pad")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: reflect pad == H rejected" (do
    let g := pbGraph "pad_ref_h" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 4, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "reflect requires pad < dim")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: reflect pad == 1 on dim == 1 rejected" (do
    let g := pbGraph "pad_ref_dim1" #[pbVI "x" #[1, 4, 1, 4]] #[pbVI "y" #[1, 4, 2, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "reflect requires pad < dim")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: reflect pad > W rejected" (do
    let g := pbGraph "pad_ref_w" #[pbVI "x" #[1, 4, 4, 3]] #[pbVI "y" #[1, 4, 4, 7]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 0, 0, 0, 0, 0, 4]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"] #[pbAttrString "mode" "reflect"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "reflect requires pad < dim")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: non-finite NaN constant_value (tensor) rejected" (do
    let g := pbGraph "pad_nan_t" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1], pbF32BitsTensor "cval" #[] #[0x7fc00000]]
      #[pbNode "Pad" "p0" #["x", "pads", "cval"] #["y"] #[pbAttrString "mode" "constant"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "non-finite")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: non-finite +Inf value attr (opset 10) rejected" (do
    let g := pbGraph "pad_inf_attr" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]] #[]
      #[pbNode "Pad" "p0" #["x"] #["y"] #[
        pbAttrString "mode" "constant",
        pbAttrInts "pads" #[0, 0, 1, 1, 0, 0, 1, 1],
        pbAttrFloatBits "value" 0x7f800000
      ]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 10 g)) { target := .h17 }
  ) "must be finite")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: fp16-overflow constant_value (100000.0) rejected" (do
    let g := pbGraph "pad_ovf" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1], pbF32Tensor "cval" #[] #[100000.0]]
      #[pbNode "Pad" "p0" #["x", "pads", "cval"] #["y"] #[pbAttrString "mode" "constant"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "overflows finite fp16")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: unsupported mode 'wrap' rejected" (do
    let g := pbGraph "pad_wrap" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"] #[pbAttrString "mode" "wrap"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 18 g)) { target := .h17 }
  ) "unsupported mode")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: duplicate opset 18 axes [2, -2] rejected" (do
    let g := pbGraph "pad_dup_ax" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 4]]
      #[pbI64Tensor "pads" #[4] #[1, 0, 1, 0], pbI64Tensor "axes" #[2] #[2, -2]]
      #[pbNode "Pad" "p0" #["x", "pads", "", "axes"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 18 g)) { target := .h17 }
  ) "duplicate axis")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: wrong pads length (4 without axes) rejected" (do
    let g := pbGraph "pad_len4" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]]
      #[pbI64Tensor "pads" #[4] #[1, 1, 1, 1]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "must have length 8")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: non-zero pad rejected when allowViewOps=false" (do
    let g := pbGraph "pad_noview" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 6]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17, allowViewOps := false }
  ) "allow-view-ops")

  tasks := tasks.push (fun () => checkErr "c2c neg Pad: huge output dim > 65535 rejected cleanly" (do
    let g := pbGraph "pad_huge" #[pbVI "x" #[1, 2, 4, 4]] #[pbVI "y" #[1, 2, 100004, 4]]
      #[pbI64Tensor "pads" #[8] #[0, 0, 100000, 0, 0, 0, 0, 0]]
      #[pbNode "Pad" "p0" #["x", "pads"] #["y"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "exceed maximum 65535")

  -- ==========================================================================
  -- 6. Bilinear 2x Resize: half_pixel, pytorch_half_pixel, asymmetric;
  --    (2,2), (2,1), (1,2) via scales AND sizes; C=1, 1x1, non-pow2; H16 & H17 HWX sim
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2d Resize(linear 2x): half_pixel/pytorch_half_pixel/asymmetric, 2x2/2x1/1x2, scales & sizes, exact HWX sim (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let shapes : Array (String × Nat × Nat × Nat) := #[
      ("c3_5x7",  3, 5, 7),
      ("c1_4x4",  1, 4, 4),
      ("c2_1x1",  2, 1, 1)
    ]
    let modes : Array String := #["half_pixel", "pytorch_half_pixel", "asymmetric"]
    let scalesList : Array (Nat × Nat) := #[(2, 2), (2, 1), (1, 2)]

    for sIdx in [:shapes.size] do
      let (sLbl, c, h, w) := shapes[sIdx]!
      let xDyadic := mkDyadicF16 (c * h * w) (sIdx + 11)
      let inSh : Shape4D := { n := 1, c := c, h := h, w := w }
      for cm in modes do
        for (sh, sw) in scalesList do
          let oh := h * sh; let ow := w * sw
          let outSh : Shape4D := { n := 1, c := c, h := oh, w := ow }
          let expDyadic := refResizeLinear xDyadic c h w oh ow cm
          for useSizes in #[false, true] do
            let tag := s!"rs_lin_{sLbl}_{cm}_{sh}x{sw}_{if useSizes then "sz" else "sc"}"
            let (inits, ndInps) :=
              if useSizes then
                (#[pbI64Tensor "sz" #[4] #[1, c, oh, ow]], #["x", "", "", "sz"])
              else
                (#[pbF32Tensor "sc" #[4] #[1.0, 1.0, Float.ofNat sh, Float.ofNat sw]], #["x", "", "sc"])
            let gb := pbGraph tag
              #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, oh, ow]]
              inits #[pbNode "Resize" "up" ndInps #["y"] #[
                pbAttrString "mode" "linear",
                pbAttrString "coordinate_transformation_mode" cm
              ]]
            let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
            for tgt in #[Target.h16, Target.h17] do
              checks := checks.push (fun () => do
                let co ← compileOnnx m { target := tgt }
                let got ← verifyAndSimOnnx co inSh outSh xDyadic
                checkBitsExact got expDyadic s!"{tag} ({tgt.name})")

    -- Also verify general non-dyadic fractional fp16 inputs within 1-2 fp16 ULPs across all 3 coordModes
    let xFrac := mkFracF16 (4 * 4 * 5) 55
    let inShF : Shape4D := { n := 1, c := 4, h := 4, w := 5 }
    let outShF : Shape4D := { n := 1, c := 4, h := 8, w := 10 }
    for cm in modes do
      let expFrac := refResizeLinear xFrac 4 4 5 8 10 cm
      let gb := pbGraph s!"rs_lin_frac_{cm}"
        #[pbVI "x" #[1, 4, 4, 5]] #[pbVI "y" #[1, 4, 8, 10]]
        #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
        #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[
          pbAttrString "mode" "linear",
          pbAttrString "coordinate_transformation_mode" cm
        ]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let got ← verifyAndSimOnnx co inShF outShF xFrac
          checkFp16Tol got expFrac 0.005 s!"rs_lin_frac_{cm} ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 7. Bilinear 2x Upsample (opset 7 attr & opset 9 tensor) + Resize/Upsample 1x1 elision
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2d Upsample(linear, opset 7 & 9) + Resize/Upsample 1x1 elision bit-exact HWX sim (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let c := 2; let h := 4; let w := 5
    let xVals := mkDyadicF16 (c * h * w) 33
    let inSh : Shape4D := { n := 1, c := c, h := h, w := w }

    for (sh, sw) in #[(2, 2), (2, 1), (1, 2)] do
      let oh := h * sh; let ow := w * sw
      let outSh : Shape4D := { n := 1, c := c, h := oh, w := ow }
      let exp := refResizeLinear xVals c h w oh ow "asymmetric"
      -- Opset 9 tensor input
      let g9 := pbGraph s!"ups9_{sh}x{sw}"
        #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, oh, ow]]
        #[pbF32Tensor "sc" #[4] #[1.0, 1.0, Float.ofNat sh, Float.ofNat sw]]
        #[pbNode "Upsample" "up" #["x", "sc"] #["y"] #[pbAttrString "mode" "linear"]]
      let m9 ← parseVerifiedOnnx (pbWrapModel 9 g9)
      -- Opset 7 attribute
      let g7 := pbGraph s!"ups7_{sh}x{sw}"
        #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, oh, ow]] #[]
        #[pbNode "Upsample" "up" #["x"] #["y"] #[
          pbAttrString "mode" "linear",
          pbAttrFloats "scales" #[1.0, 1.0, Float.ofNat sh, Float.ofNat sw]
        ]]
      let m7 ← parseVerifiedOnnx (pbWrapModel 7 g7)
      for (lbl, m) in #[(s!"ups9_{sh}x{sw}", m9), (s!"ups7_{sh}x{sw}", m7)] do
        for tgt in #[Target.h16, Target.h17] do
          checks := checks.push (fun () => do
            let co ← compileOnnx m { target := tgt }
            let got ← verifyAndSimOnnx co inSh outSh xVals
            checkBitsExact got exp s!"{lbl} ({tgt.name})")

    -- 1x1 elision for Resize(linear, scales), Resize(linear, sizes), Upsample(linear) -> Relu even with allowViewOps=false
    let expRelu := xVals.map fun u => if (u &&& 0x8000) != 0 then f16PosZero else u
    let g1Sc := pbGraph "rs_lin_1x1_sc" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 1.0, 1.0]]
      #[
        pbNode "Resize" "up" #["x", "", "sc"] #["u"] #[pbAttrString "mode" "linear"],
        pbNode "Relu" "r0" #["u"] #["y"]
      ]
    let g1Sz := pbGraph "rs_lin_1x1_sz" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]]
      #[pbI64Tensor "sz" #[4] #[1, c, h, w]]
      #[
        pbNode "Resize" "up" #["x", "", "", "sz"] #["u"] #[pbAttrString "mode" "linear", pbAttrString "coordinate_transformation_mode" "pytorch_half_pixel"],
        pbNode "Relu" "r0" #["u"] #["y"]
      ]
    let g1Up := pbGraph "ups_lin_1x1" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 1.0, 1.0]]
      #[
        pbNode "Upsample" "up" #["x", "sc"] #["u"] #[pbAttrString "mode" "linear"],
        pbNode "Relu" "r0" #["u"] #["y"]
      ]
    for (lbl, gb) in #[("rs_1x1_sc", g1Sc), ("rs_1x1_sz", g1Sz), ("ups_1x1", g1Up)] do
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt, allowViewOps := false }
          if co.lowered.summary.elidedCount < 1 then
            throw s!"{lbl}: expected elidedCount >= 1, got {co.lowered.summary.elidedCount}"
          if co.compiled.taskCount != 1 then
            throw s!"{lbl}: expected 1 task after 1x1 resize elision, got {co.compiled.taskCount}"
          let got ← verifyAndSimOnnx co inSh inSh xVals
          checkBitsExact got expRelu s!"{lbl} ({tgt.name})")

    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 8. Large tiled bilinear 2x Resize (128x128 -> 256x256, 256x256 -> 512x512) H16 & H17
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2d Resize(linear 2x) tiled: 128x128->256x256 & 256x256->512x512 verify on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for (c, dim) in #[(8, 128), (4, 256)] do
      let outD := 2 * dim
      let gb := pbGraph s!"rs_lin_{outD}"
        #[pbVI "x" #[1, c, dim, dim]] #[pbVI "y" #[1, c, outD, outD]]
        #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
        #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[
          pbAttrString "mode" "linear",
          pbAttrString "coordinate_transformation_mode" "half_pixel"
        ]]
      let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
      for tgt in #[Target.h16, Target.h17] do
        checks := checks.push (fun () => do
          let co ← compileOnnx m { target := tgt }
          let _ ← verifyCompiledOnnx co)
    runChecks parallel checks
  ))

  -- ==========================================================================
  -- 9. Resize & Upsample fail-closed negative tests (zero float-truncation loopholes)
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2d neg Resize/Upsample: non-exact & non-finite scales rejected cleanly (zero truncation loopholes)" (do
    let badScales : Array (String × Float) := #[
      ("2.4",       2.4),
      ("2.3",       2.3),
      ("1.5",       1.5),
      ("0.5",       0.5),
      ("1.99995",   1.99995),
      ("2.00005",   2.00005),
      ("0.0",       0.0),
      ("-2.0",      -2.0),
      ("1e20",      1.0e20)
    ]
    for mode in #["linear", "nearest"] do
      for (sLbl, sv) in badScales do
        -- Resize with scales tensor
        let gR := pbGraph s!"rs_bad_{mode}_{sLbl}"
          #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
          #[pbF32Tensor "sc" #[4] #[1.0, 1.0, sv, 2.0]]
          #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" mode]]
        match compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gR)) { target := .h17 } with
        | .ok _ => throw s!"Resize({mode}) unexpectedly accepted bad scale {sLbl}"
        | .error _ => pure ()
        -- Upsample opset 7 with scales attribute
        let gU := pbGraph s!"ups_bad_{mode}_{sLbl}"
          #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]] #[]
          #[pbNode "Upsample" "up" #["x"] #["y"] #[
            pbAttrString "mode" mode,
            pbAttrFloats "scales" #[1.0, 1.0, sv, 2.0]
          ]]
        match compileOnnx (← parseVerifiedOnnx (pbWrapModel 7 gU)) { target := .h17 } with
        | .ok _ => throw s!"Upsample({mode}) unexpectedly accepted bad scale {sLbl}"
        | .error _ => pure ()

    -- NaN, +Inf, -Inf via Constant value_floats and via Upsample scales attr
    let nonFiniteBits : Array (String × UInt32) := #[
      ("NaN",   0x7fc00000),
      ("+Inf",  0x7f800000),
      ("-Inf",  0xff800000)
    ]
    for (nfLbl, bits) in nonFiniteBits do
      let gRC := pbGraph s!"rs_nf_{nfLbl}"
        #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]] #[]
        #[
          pbNode "Constant" "c_sc" #[] #["sc"] #[pbAttrFloatsBits "value_floats" #[0x3f800000, 0x3f800000, bits, 0x40000000]],
          pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "linear"]
        ]
      match compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 gRC)) { target := .h17 } with
      | .ok _ => throw s!"Resize(linear) unexpectedly accepted non-finite scale {nfLbl}"
      | .error _ => pure ()
      let gUA := pbGraph s!"ups_nf_{nfLbl}"
        #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]] #[]
        #[pbNode "Upsample" "up" #["x"] #["y"] #[
          pbAttrString "mode" "linear",
          pbAttrFloatsBits "scales" #[0x3f800000, 0x3f800000, bits, 0x40000000]
        ]]
      match compileOnnx (← parseVerifiedOnnx (pbWrapModel 7 gUA)) { target := .h17 } with
      | .ok _ => throw s!"Upsample(linear) unexpectedly accepted non-finite scale {nfLbl}"
      | .error _ => pure ()
  ))

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): non-2x scale (3.0) rejected" (do
    let g := pbGraph "rs_lin_3x" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 12, 12]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 3.0, 3.0]]
      #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "only supports 2x")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): non-2x sizes (3x) rejected" (do
    let g := pbGraph "rs_lin_sz3" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 12, 8]]
      #[pbI64Tensor "sz" #[4] #[1, 4, 12, 8]]
      #[pbNode "Resize" "up" #["x", "", "", "sz"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "only supports 2x")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): non-multiple sizes (6x8 from 4x4) rejected" (do
    let g := pbGraph "rs_lin_sz6" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 6, 8]]
      #[pbI64Tensor "sz" #[4] #[1, 4, 6, 8]]
      #[pbNode "Resize" "up" #["x", "", "", "sz"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "integer multiples")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize: both scales and sizes set rejected" (do
    let g := pbGraph "rs_both" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0], pbI64Tensor "sz" #[4] #[1, 4, 8, 8]]
      #[pbNode "Resize" "up" #["x", "", "sc", "sz"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "cannot specify both")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize: antialias=1 rejected" (do
    let g := pbGraph "rs_aa" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "linear", pbAttrInt "antialias" 1]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 18 g)) { target := .h17 }
  ) "antialias")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): non-empty roi rejected" (do
    let g := pbGraph "rs_lin_roi" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "roi" #[8] (Array.replicate 8 0.0), pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "up" #["x", "roi", "sc"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "non-empty roi")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): unsupported coordMode 'align_corners' rejected" (do
    let g := pbGraph "rs_lin_ac" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[
        pbAttrString "mode" "linear",
        pbAttrString "coordinate_transformation_mode" "align_corners"
      ]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "coordinate_transformation_mode")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize: unsupported mode 'cubic' rejected" (do
    let g := pbGraph "rs_cubic" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "cubic"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "not supported")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize(linear): allowViewOps=false rejected" (do
    let g := pbGraph "rs_lin_noview" #[pbVI "x" #[1, 4, 4, 4]] #[pbVI "y" #[1, 4, 8, 8]]
      #[pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0]]
      #[pbNode "Resize" "up" #["x", "", "sc"] #["y"] #[pbAttrString "mode" "linear"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17, allowViewOps := false }
  ) "allow-view-ops")

  tasks := tasks.push (fun () => checkErr "c2d neg Resize: huge output dim > 65535 rejected cleanly" (do
    let g := pbGraph "rs_huge_sz" #[pbVI "x" #[1, 2, 1, 4]] #[pbVI "y" #[1, 2, 100000, 4]]
      #[pbI64Tensor "sz" #[4] #[1, 2, 100000, 4]]
      #[pbNode "Resize" "up" #["x", "", "", "sz"] #["y"] #[pbAttrString "mode" "nearest"]]
    compileOnnx (← parseVerifiedOnnx (pbWrapModel 17 g)) { target := .h17 }
  ) "exceed maximum 65535")

  -- ==========================================================================
  -- 10. Multi-op U-Net style decoder snippet:
  --     Conv(3x3, pad=1) + Relu -> Resize(linear, 2x, half_pixel) -> Pad(reflect, 1) -> Conv(3x3, valid) + Bias
  --     Compiles, verifies, and matches analytical reference via HWX simulation on H16 & H17
  -- ==========================================================================
  tasks := tasks.push (fun () => checkOk "c2cd U-Net snippet: Conv+Relu -> Resize(linear 2x) -> Pad(reflect) -> Conv verifies & simulates (H16 & H17)" (do
    let c0 : Nat := 4; let c1 : Nat := 4; let c2 : Nat := 4
    let h : Nat := 4; let w : Nat := 5
    let w1 := Array.ofFn (n := c1 * c0 * 9) fun i =>
      let k : Int := (((i.val * 7 + 3) % 9) : Int) - 4
      Float.ofInt k * 0.0625
    let w2 := Array.ofFn (n := c2 * c1 * 9) fun i =>
      let k : Int := (((i.val * 11 + 1) % 9) : Int) - 4
      Float.ofInt k * 0.0625
    let b2 : Array Float := #[0.125, -0.25, 0.0625, 0.25]

    let gb := pbGraph "unet_c2cd_snippet"
      #[pbVI "x" #[1, c0, h, w]] #[pbVI "y" #[1, c2, 2 * h, 2 * w]]
      #[
        pbF32Tensor "w1" #[c1, c0, 3, 3] w1,
        pbF32Tensor "sc" #[4] #[1.0, 1.0, 2.0, 2.0],
        pbI64Tensor "rpads" #[8] #[0, 0, 1, 1, 0, 0, 1, 1],
        pbF32Tensor "w2" #[c2, c1, 3, 3] w2,
        pbF32Tensor "b2" #[c2] b2
      ]
      #[
        pbNode "Conv" "c1" #["x", "w1"] #["c1_out"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
        pbNode "Relu" "r1" #["c1_out"] #["r1_out"],
        pbNode "Resize" "up" #["r1_out", "", "sc"] #["up_out"] #[
          pbAttrString "mode" "linear",
          pbAttrString "coordinate_transformation_mode" "half_pixel"
        ],
        pbNode "Pad" "refpad" #["up_out", "rpads"] #["pad_out"] #[pbAttrString "mode" "reflect"],
        pbNode "Conv" "c2" #["pad_out", "w2", "b2"] #["y"]
      ]
    let m ← parseVerifiedOnnx (pbWrapModel 17 gb)
    let xVals := mkDyadicF16 (c0 * h * w) 19
    let ref1 := refConv2dFp16 xVals c0 h w w1 c1 3 3 1 1 1 1 none true
    let ref2 := refResizeLinear ref1 c1 h w (2 * h) (2 * w) "half_pixel"
    let ref3 := refPad2d ref2 c1 (2 * h) (2 * w) 1 1 1 1 "reflect" f16PosZero
    let ref4 := refConv2dFp16 ref3 c1 (2 * h + 2) (2 * w + 2) w2 c2 3 3 0 0 0 0 (some b2) false

    let inSh : Shape4D := { n := 1, c := c0, h := h, w := w }
    let outSh : Shape4D := { n := 1, c := c2, h := 2 * h, w := 2 * w }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let co ← compileOnnx m { target := tgt }
        let got ← verifyAndSimOnnx co inSh outSh xVals
        checkFp16Tol got ref4 0.01 s!"unet_c2cd_snippet ({tgt.name})")
    runChecks parallel checks
  ))

  runTasks parallel tasks

end PadResizeE2ETests
