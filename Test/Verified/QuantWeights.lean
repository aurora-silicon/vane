module

public import Test.Harness
import Test.Verified.Common
import Vane.Backend.LayoutSelect

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 7 Strict Verified Tests — Formally Verified Native Quantized & Palettized Weights

Exercises bit-exact end-to-end `--strict-verified` compilation and execution (`Machine.runProgram`,
`runProgramConcurrent`, `runProgramConcurrentDonated`) on H16 & H17 against `evalCoreFp16Outputs`:
1. All 9 hardware formats (`int8`, `uint8`, `int4`, `uint4`, `pal1`, `pal2`, `pal4`, `pal6`, `pal8`),
   1×1 conv, 2D `[1, C]` linear, 3×3 dense stride-1 (`same` & `valid` pad), ReLU & no-ReLU.
2. Per-tensor & per-channel scales, `scalePexp > 0`, signed & unsigned zero points, with & without
   bias, `biasShift > 0`, and `Cout = 1` with bias.
3. Exact silicon-verified edge values: `|x| >= 4096` with `qz = 0` vs `qz != 0`, sticky Inf
   cancellation, and subnormal post-MAC double-rounding (`0x3ce6`, `pexp = 14`, `0x14e6 -> 0x0002`).
4. Multi-layer quantized graph, H-strip, W-strip, SOK channel-split (biased & unbiased, 1×1 & 3×3),
   and `compileOnnx` with `--quantize int8/int4/pal4/pal2`.
5. Explicit negative fail-closed tests pinning BOTH `(extractMultiCoreDag? g).isNone` and expected
   error substrings via `expectErrorContains`.
-/

namespace VerifiedTests

private def mkF16WordBytes (ws : Array UInt16) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
    for w in ws do
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def mkIntQuantSpec (fmt : QuantFormat) (cout cin kh kw : Nat)
    (storedScales : Array UInt16) (scalePexp : Nat := 0)
    (zeroPoints : Option (Array UInt8) := none) (seed : Nat := 1) : QuantWeightSpec :=
  let n := cout * cin * kh * kw
  let codes := Id.run do
    let mut out := ByteArray.emptyWithCapacity n
    for i in [:n] do
      let b : UInt8 := match fmt with
        | .int8 =>
          let v : Int := ((i * 19 + seed * 7 + 5) % 21 : Nat) - 10
          if v < 0 then (256 + v).toNat.toUInt8 else v.toNat.toUInt8
        | .uint8 => ((i * 17 + seed * 11 + 3) % 25).toUInt8
        | .int4 =>
          let v : Int := ((i * 13 + seed * 5 + 2) % 15 : Nat) - 7
          if v < 0 then (256 + v).toNat.toUInt8 else v.toNat.toUInt8
        | .uint4 => ((i * 11 + seed * 3 + 1) % 16).toUInt8
        | .pal _ => 0
      out := out.push b
    return out
  { format := fmt
    codes := codes
    scales := storedScales.map fun h => ldexp (f16ToFloat h) (-(scalePexp : Int))
    scalePexp := scalePexp
    storedScales := storedScales
    zeroPoints := zeroPoints
    palette := #[] }

private def mkPalQuantSpec (bits : Nat) (cout cin kh kw : Nat) (seed : Nat := 1) : QuantWeightSpec :=
  let numEntries := (1 : Nat) <<< bits
  let basePal : Array UInt16 := #[
    0x0000, 0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0xb400, 0x4000,
    0xc000, 0x3000, 0xb000, 0x3600, 0xb600, 0x0001, 0x8001, 0x3a00
  ]
  let pal := Array.ofFn (n := numEntries) fun i =>
    basePal.getD ((i.val + seed) % basePal.size) 0x3800
  let n := cout * cin * kh * kw
  let codes := Id.run do
    let mut out := ByteArray.emptyWithCapacity n
    for i in [:n] do
      out := out.push ((i * 7 + seed * 3 + 1) % numEntries).toUInt8
    return out
  { format := .pal bits
    codes := codes
    scales := #[]
    scalePexp := 0
    storedScales := #[]
    zeroPoints := none
    palette := pal }

private def mkQuantConvGraph (tgt : Target) (inTy outTy : TensorType)
    (kh kw : Nat) (pads : Array Nat) (q : QuantWeightSpec)
    (bias? : Option (Array UInt16)) (act : ConvActivation := .none) : SSAGraph CoreOp :=
  let cin := inTy.shape[1]!
  let cout := outTy.shape[1]!
  let wShape := #[cout, cin, kh, kw]
  let baseNodes : Array (IRNode CoreOp) := #[
    { name := "wq", op := .const (.quant q),
      inputs := #[], outputs := #[(1, { shape := wShape, dtype := DType.ofQuantFormat q.format })] },
    { name := "w_deq", op := .dequantize q.format,
      inputs := #[1], outputs := #[(2, { shape := wShape, dtype := .fp16 })] }
  ]
  let (nodes, outId) := match bias? with
    | none =>
      (baseNodes.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 false act,
        inputs := #[0, 2], outputs := #[(3, outTy)]
      }, 3)
    | some bWords =>
      let n1 := baseNodes.push {
        name := "b", op := .const (.fp16 (mkF16WordBytes bWords)),
        inputs := #[], outputs := #[(3, { shape := #[cout], dtype := .fp16 })]
      }
      (n1.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 true act,
        inputs := #[0, 2, 3], outputs := #[(4, outTy)]
      }, 4)
  { target := tgt
    inputs := #[(0, "x", inTy)]
    nodes := nodes
    outputs := #[outId] }

private def mkOnnxF32Tensor (name : String) (dims : Array Int) (vals : Array Float) : OnnxTensor :=
  { name := name, dims := dims, dataType := onnxFloat, floatData := vals }

private def mkOnnxValInfo (name : String) (dims : Array Int) : OnnxValueInfo :=
  { name := name
    elemType := onnxFloat
    hasShape := true
    dims := dims.map fun d => { hasValue := true, value := d } }

private def mkOnnxIntsAttr (name : String) (vs : Array Int) : OnnxAttribute :=
  { name := name, attrType := attrInts, ints := vs }

private def mkOnnxQuantTestModel : OnnxModel :=
  let w1 := Array.ofFn (n := 8 * 4 * 3 * 3) fun i =>
    let k := (i.val * 7 + 3) % 11
    (Float.ofNat k - 5.0) * 0.0625
  let b1 := Array.ofFn (n := 8) fun i => (Float.ofNat (i.val % 5) - 2.0) * 0.125
  let w2 := Array.ofFn (n := 4 * 8 * 1 * 1) fun i =>
    let k := (i.val * 11 + 1) % 9
    (Float.ofNat k - 4.0) * 0.0625
  let b2 := Array.ofFn (n := 4) fun i => (Float.ofNat (i.val % 3) - 1.0) * 0.25
  { irVersion := 8
    producerName := "vane-test"
    opsetImports := #[{ domain := "", version := 17 }]
    hasGraph := true
    graph := {
      name := "quant_strict_test"
      inputs := #[mkOnnxValInfo "x" #[1, 4, 4, 4]]
      outputs := #[mkOnnxValInfo "y" #[1, 4, 4, 4]]
      initializers := #[
        mkOnnxF32Tensor "w1" #[8, 4, 3, 3] w1,
        mkOnnxF32Tensor "b1" #[8] b1,
        mkOnnxF32Tensor "w2" #[4, 8, 1, 1] w2,
        mkOnnxF32Tensor "b2" #[4] b2
      ]
      nodes := #[
        { name := "conv1", opType := "Conv", inputs := #["x", "w1", "b1"], outputs := #["h1"],
          attributes := #[mkOnnxIntsAttr "pads" #[1, 1, 1, 1]] },
        { name := "relu1", opType := "Relu", inputs := #["h1"], outputs := #["h2"] },
        { name := "conv2", opType := "Conv", inputs := #["h2", "w2", "b2"], outputs := #["y"] }
      ]
    } }

public def quantWeightsStrictTasks (parallel : Bool := true) : Array (Unit → TestResult) := #[
  -- 1. All 9 formats (int8, uint8, int4, uint4, pal1, pal2, pal4, pal6, pal8) on H16 & H17
  (fun () => checkOk "v2-strict quant positive: all 9 formats (int8/uint8/int4/uint4/pal1/pal2/pal4/pal6/pal8), 1x1, 2D linear, 3x3 same/valid, bias/relu on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let intFmts : Array QuantFormat := #[.int8, .uint8, .int4, .uint4]
      for fmt in intFmts do
        -- 1x1 conv with per-channel scale, bias, and relu (concurrent + donated check)
        checks := checks.push fun () => do
          let scales : Array UInt16 := #[0x3400, 0x3800, 0x3a00, 0x3c00]
          let bias : Array UInt16 := #[0x3800, 0xb800, 0x3c00, 0x0000]
          let q := mkIntQuantSpec fmt 4 4 1 1 scales 0 none (fmt.wWidth + 11)
          let g := mkQuantConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some bias) .relu
          let _ ← checkStrictMultiE2E s!"{tgt.name}/{fmt.name}/1x1-bias-relu" g 13 (checkConc := true)
          pure ()
        -- 2D [1, C] linear (no bias, no relu)
        checks := checks.push fun () => do
          let scales : Array UInt16 := #[0x3800]
          let q := mkIntQuantSpec fmt 6 4 1 1 scales 0 none (fmt.wWidth + 23)
          let g := mkQuantConvGraph tgt (mkTy2D 4) (mkTy2D 6) 1 1 #[0, 0, 0, 0] q none .none
          let _ ← checkStrictMultiE2E s!"{tgt.name}/{fmt.name}/2d-linear" g 19 (checkConc := true)
          pure ()
        -- 3x3 dense stride-1 same pad
        checks := checks.push fun () => do
          let scales : Array UInt16 := #[0x3000, 0x3400, 0x3800, 0x3c00]
          let bias : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0xbc00]
          let q := mkIntQuantSpec fmt 4 4 3 3 scales 2 none (fmt.wWidth + 37)
          let g := mkQuantConvGraph tgt (mkTy 4 5 5) (mkTy 4 5 5) 3 3 #[1, 1, 1, 1] q (some bias) .none
          let _ ← checkStrictE2E s!"{tgt.name}/{fmt.name}/3x3-same" g 29
          pure ()
        -- 3x3 dense stride-1 valid pad
        checks := checks.push fun () => do
          let scales : Array UInt16 := #[0x3400]
          let q := mkIntQuantSpec fmt 4 3 3 3 scales 1 none (fmt.wWidth + 41)
          let g := mkQuantConvGraph tgt (mkTy 3 5 6) (mkTy 4 3 4) 3 3 #[0, 0, 0, 0] q none .relu
          let _ ← checkStrictE2E s!"{tgt.name}/{fmt.name}/3x3-valid" g 31
          pure ()
      let palBits : Array Nat := #[1, 2, 4, 6, 8]
      for bits in palBits do
        -- 1x1 palette conv with bias & relu
        checks := checks.push fun () => do
          let bias : Array UInt16 := #[0x3800, 0xb800, 0x3c00, 0xbc00]
          let q := mkPalQuantSpec bits 4 4 1 1 (bits + 5)
          let g := mkQuantConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some bias) .relu
          let _ ← checkStrictMultiE2E s!"{tgt.name}/pal{bits}/1x1-bias-relu" g (bits + 41) (checkConc := true)
          pure ()
        -- 3x3 palette conv valid pad (no bias, no relu)
        checks := checks.push fun () => do
          let q := mkPalQuantSpec bits 4 3 3 3 (bits + 17)
          let g := mkQuantConvGraph tgt (mkTy 3 5 5) (mkTy 4 3 3) 3 3 #[0, 0, 0, 0] q none .none
          let _ ← checkStrictE2E s!"{tgt.name}/pal{bits}/3x3-valid" g (bits + 53)
          pure ()
        -- 2D [1, C] palette linear
        checks := checks.push fun () => do
          let bias : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0x0000]
          let q := mkPalQuantSpec bits 4 4 1 1 (bits + 29)
          let g := mkQuantConvGraph tgt (mkTy2D 4) (mkTy2D 4) 1 1 #[0, 0, 0, 0] q (some bias) .none
          let _ ← checkStrictMultiE2E s!"{tgt.name}/pal{bits}/2d-linear" g (bits + 61) (checkConc := true)
          pure ()
    runChecks parallel checks
  )),

  -- 2. Scale pexp > 0, signed & unsigned ZP, biasShift > 0, and Cout = 1 with bias on H16 & H17
  (fun () => checkOk "v2-strict quant positive: scalePexp > 0, signed/unsigned ZP, biasShift > 0, and Cout = 1 with bias on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- Signed ZP on int8 & int4 with scalePexp > 0
      checks := checks.push fun () => do
        let zps : Array UInt8 := #[251, 3, 0, 249] -- -5, +3, 0, -7
        let q := mkIntQuantSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3c00, 0x3600] 7 (some zps) 71
        let g := mkQuantConvGraph tgt (mkTy 4 3 4) (mkTy 4 3 4) 1 1 #[0, 0, 0, 0] q (some #[0x3800, 0xbc00, 0x3400, 0x0000]) .none
        let _ ← checkStrictE2E s!"{tgt.name}/int8-signed-zp-pexp7" g 71
        pure ()
      checks := checks.push fun () => do
        let zps : Array UInt8 := #[248, 7, 255, 2] -- -8, +7, -1, +2
        let q := mkIntQuantSpec .int4 4 4 3 3 #[0x3800] 5 (some zps) 73
        let g := mkQuantConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 3 3 #[1, 1, 1, 1] q (some #[0x3c00, 0xb800, 0x0000, 0x3400]) .relu
        let _ ← checkStrictE2E s!"{tgt.name}/int4-signed-zp-pexp5" g 73
        pure ()
      -- Unsigned ZP on uint8 & uint4
      checks := checks.push fun () => do
        let zps : Array UInt8 := #[12, 128, 0, 200]
        let q := mkIntQuantSpec .uint8 4 4 1 1 #[0x3000, 0x3400, 0x3800, 0x3c00] 4 (some zps) 79
        let g := mkQuantConvGraph tgt (mkTy 4 3 4) (mkTy 4 3 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0xbc00]) .none
        let _ ← checkStrictE2E s!"{tgt.name}/uint8-zp-pexp4" g 79
        pure ()
      checks := checks.push fun () => do
        let zps : Array UInt8 := #[8, 15, 0, 5]
        let q := mkIntQuantSpec .uint4 4 4 1 1 #[0x3400] 3 (some zps) 83
        let g := mkQuantConvGraph tgt (mkTy 4 3 4) (mkTy 4 3 4) 1 1 #[0, 0, 0, 0] q none .relu
        let _ ← checkStrictE2E s!"{tgt.name}/uint4-zp-pexp3" g 83
        pure ()
      -- biasShift > 0: tiny scale (0x0400 * 2^-4 = 2^-18) with bias 0x4800 (8.0) -> ratio 2^21 -> biasShift > 0
      checks := checks.push fun () => do
        let scales : Array UInt16 := #[0x0400, 0x0800, 0x0c00, 0x0400]
        let bias : Array UInt16 := #[0x4800, 0xc800, 0x4400, 0x4000]
        let (bShift, _) ← foldQuantBiasesExact scales 4 bias
        if bShift == 0 then
          throw s!"{tgt.name}/biasShift-gt0: expected bShift > 0, got 0"
        let q := mkIntQuantSpec .int8 4 4 1 1 scales 4 none 89
        let g := mkQuantConvGraph tgt (mkTy 4 3 3) (mkTy 4 3 3) 1 1 #[0, 0, 0, 0] q (some bias) .none
        let _ ← checkStrictE2E s!"{tgt.name}/int8-biasShift-{bShift}" g 89
        pure ()
      -- Cout = 1 with bias (both integer and palette)
      checks := checks.push fun () => do
        let q := mkIntQuantSpec .int8 1 4 1 1 #[0x3800] 2 (some #[254]) 97
        let g := mkQuantConvGraph tgt (mkTy 4 3 4) (mkTy 1 3 4) 1 1 #[0, 0, 0, 0] q (some #[0x3c00]) .none
        let _ ← checkStrictE2E s!"{tgt.name}/int8-cout1-bias" g 97
        pure ()
      checks := checks.push fun () => do
        let q := mkPalQuantSpec 4 1 4 1 1 101
        let g := mkQuantConvGraph tgt (mkTy 4 3 4) (mkTy 1 3 4) 1 1 #[0, 0, 0, 0] q (some #[0xbc00]) .relu
        let _ ← checkStrictE2E s!"{tgt.name}/pal4-cout1-bias" g 101
        pure ()
    runChecks parallel checks
  )),

  -- 3. Silicon-verified edge values: |x| >= 4096 (qz=0 vs qz!=0), sticky Inf, subnormal double-rounding
  (fun () => checkOk "v2-strict quant edge values: |x| >= 4096 with qz=0 vs qz!=0, sticky Inf cancellation, subnormal double-rounding 0x3ce6 -> 0x0002 on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. |x| >= 4096 (0x6c00 = 4096.0, 0x7bff = 65504.0, 0x7c00 = +Inf) with qz = 0 vs qz = ±1 & cancellation
      checks := checks.push fun () => do
        -- Cin = 2, Cout = 4, H = 1, W = 4:
        -- oc=0: q=[0, 0] -> qz=0 even on |x|>=4096 / Inf -> 0x0000
        -- oc=1: q=[1, 0] -> sticky +Inf on x0>=4096
        -- oc=2: q=[-1, 0] -> sticky -Inf on x0>=4096
        -- oc=3: q=[1, -1] -> +Inf + -Inf cancellation when x0=x1>=4096 -> 0x0000
        let q : QuantWeightSpec := {
          format := .int8
          codes := ByteArray.mk #[0, 0,  1, 0,  255, 0,  1, 255]
          scales := #[]
          scalePexp := 0
          storedScales := #[0x3c00]
          zeroPoints := none
          palette := #[]
        }
        let g := mkQuantConvGraph tgt (mkTy 2 1 4) (mkTy 4 1 4) 1 1 #[0, 0, 0, 0] q none .none
        let dIn : TensorDims := { c := 2, h := 1, w := 4 }
        let xVals : Array UInt16 := #[0x6c00, 0x7bff, 0x7c00, 0x3c00]
        let tIn : Tensor UInt16 dIn := fun _ _ col => xVals.getD col.val 0x0000
        let hSh : logicalToDims? [1, 2, 1, 4] = some dIn := rfl
        let env := Env.set Env.empty 0 (tensorToTensorValLogical [1, 2, 1, 4] dIn hSh tIn)
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/quant-overflow-sticky-inf" g env
        -- Also assert exact expected bit patterns explicitly!
        let some [yCore] := evalCoreFp16Outputs g env
          | throw s!"{tgt.name}/quant-overflow-sticky-inf: evalCoreFp16Outputs failed"
        if yCore.shape == [1, 4, 1, 4] then
          -- In [1, 4, 1, 4] NCHW row-major: index = oc * 4 + col
          let checkPix (oc col : Nat) (expected : UInt16) : Except String Unit :=
            let idx := oc * 4 + col
            if hIdx : idx < shapeProd yCore.shape then
              let got := yCore.data ⟨idx, hIdx⟩
              if got != expected then
                throw s!"{tgt.name}/quant-overflow-sticky-inf: oc={oc} col={col} expected {toHex expected.toNat}, got {toHex got.toNat}"
              else pure ()
            else
              throw s!"{tgt.name}/quant-overflow-sticky-inf: index {idx} out of bounds"
          -- cols 0,1,2 have x >= 4096 (0x6c00, 0x7bff, 0x7c00); col 3 has x = 1.0 (0x3c00)
          for col in [0, 1, 2] do
            checkPix 0 col 0x0000
            checkPix 1 col 0x7c00
            checkPix 2 col 0xfc00
            checkPix 3 col 0x0000
          checkPix 0 3 0x0000
          checkPix 1 3 0x3c00
          checkPix 2 3 0xbc00
          checkPix 3 3 0x0000
        else
          throw s!"{tgt.name}/quant-overflow-sticky-inf: unexpected output shape {yCore.shape}"
      -- 3b. Subnormal post-MAC double-rounding probe: x = 0x3ce6, q = 1, pexp = 14, storedScale = 0x14e6 -> 0x0002
      checks := checks.push fun () => do
        let q : QuantWeightSpec := {
          format := .int8
          codes := ByteArray.mk #[1]
          scales := #[]
          scalePexp := 14
          storedScales := #[0x14e6]
          zeroPoints := none
          palette := #[]
        }
        let g := mkQuantConvGraph tgt (mkTy 1 1 1) (mkTy 1 1 1) 1 1 #[0, 0, 0, 0] q none .none
        let d1 : TensorDims := { c := 1, h := 1, w := 1 }
        let tIn : Tensor UInt16 d1 := fun _ _ _ => 0x3ce6
        let hSh : logicalToDims? [1, 1, 1, 1] = some d1 := rfl
        let env := Env.set Env.empty 0 (tensorToTensorValLogical [1, 1, 1, 1] d1 hSh tIn)
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/quant-subnormal-double-round" g env
        let some [yCore] := evalCoreFp16Outputs g env
          | throw s!"{tgt.name}/quant-subnormal-double-round: evalCoreFp16Outputs failed"
        if hPos : 0 < shapeProd yCore.shape then
          let got := yCore.data ⟨0, hPos⟩
          if got != 0x0002 then
            throw s!"{tgt.name}/quant-subnormal-double-round: expected 0x0002, got {toHex got.toNat}"
        else
          throw s!"{tgt.name}/quant-subnormal-double-round: empty output"
      -- 3c. NaN inputs (+NaN/-NaN payloads 0x7e00/0xfe00/0x7e55/0xfeaa) with int8 q ∈ {0, 1, -1}
      checks := checks.push fun () => do
        -- Cin = 1, Cout = 3, H = 1, W = 4: oc=0 has q=0, oc=1 has q=1, oc=2 has q=-1
        let q : QuantWeightSpec := {
          format := .int8
          codes := ByteArray.mk #[0, 1, 255]
          scales := #[]
          scalePexp := 0
          storedScales := #[0x3c00]
          zeroPoints := none
          palette := #[]
        }
        let g := mkQuantConvGraph tgt (mkTy 1 1 4) (mkTy 3 1 4) 1 1 #[0, 0, 0, 0] q none .none
        let dIn : TensorDims := { c := 1, h := 1, w := 4 }
        let nanVals : Array UInt16 := #[0x7e00, 0xfe00, 0x7e55, 0xfeaa]
        let tIn : Tensor UInt16 dIn := fun _ _ col => nanVals.getD col.val 0x7e00
        let hSh : logicalToDims? [1, 1, 1, 4] = some dIn := rfl
        let env := Env.set Env.empty 0 (tensorToTensorValLogical [1, 1, 1, 4] dIn hSh tIn)
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/quant-nan-inputs" g env
        -- Also verify explicit fp16 consistency check: evalGraphOutputs coreFp16Sem == evalCoreFp16Outputs
        let gFp16 : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 2 2)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4) 301)), inputs := #[],
              outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 4 302)), inputs := #[],
              outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu, inputs := #[0, 1, 2],
              outputs := #[(3, mkTy 4 2 2)] }
          ]
          outputs := #[3]
        }
        let envFp16 ← mkCoreEnv gFp16 303
        let some [ySem] := evalGraphOutputs coreFp16Sem gFp16 envFp16
          | throw s!"{tgt.name}/fp16-bridge-consistency: evalGraphOutputs coreFp16Sem failed"
        let some [yExt] := evalCoreFp16Outputs gFp16 envFp16
          | throw s!"{tgt.name}/fp16-bridge-consistency: evalCoreFp16Outputs failed"
        if hShEq : ySem.shape = yExt.shape then
          for hIdx : i in [:shapeProd ySem.shape] do
            if ySem.data ⟨i, hIdx.upper⟩ != yExt.data ⟨i, hShEq ▸ hIdx.upper⟩ then
              throw s!"{tgt.name}/fp16-bridge-consistency: mismatch at flat idx {i}"
        else
          throw s!"{tgt.name}/fp16-bridge-consistency: shape mismatch {ySem.shape} != {yExt.shape}"
    runChecks parallel checks
  )),

  -- 4. Multi-layer quantized graph, H-strip, W-strip, and SOK channel-split (1x1 & 3x3 same/valid, biased & unbiased)
  (fun () => checkOk "v2-strict quant positive: multi-layer, H-strip, W-strip, and SOK channel-split (1x1 & 3x3 same/valid, biased & unbiased) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 4a. Multi-layer quantized graph: int8 3x3 + bias + relu -> pal4 1x1 + bias -> int4 1x1
      checks := checks.push fun () => do
        let q1 := mkIntQuantSpec .int8 4 4 3 3 #[0x3400, 0x3800, 0x3400, 0x3800] 1 (some #[255, 1, 0, 2]) 111
        let q2 := mkPalQuantSpec 4 4 4 1 1 113
        let q3 := mkIntQuantSpec .int4 4 4 1 1 #[0x3800] 0 none 115
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 4)]
          nodes := #[
            { name := "w1q", op := .const (.quant q1), inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := DType.ofQuantFormat .int8 })] },
            { name := "w1d", op := .dequantize .int8, inputs := #[1], outputs := #[(2, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
            { name := "b1", op := .const (.fp16 (mkF16WordBytes #[0x3400, 0xb400, 0x3800, 0x0000])), inputs := #[], outputs := #[(3, { shape := #[4], dtype := .fp16 })] },
            { name := "c1", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu, inputs := #[0, 2, 3], outputs := #[(4, mkTy 4 4 4)] },
            { name := "w2q", op := .const (.quant q2), inputs := #[], outputs := #[(5, { shape := #[4, 4, 1, 1], dtype := .pal 4 })] },
            { name := "w2d", op := .dequantize (.pal 4), inputs := #[5], outputs := #[(6, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "b2", op := .const (.fp16 (mkF16WordBytes #[0x3000, 0xb000, 0x3400, 0xb400])), inputs := #[], outputs := #[(7, { shape := #[4], dtype := .fp16 })] },
            { name := "c2", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none, inputs := #[4, 6, 7], outputs := #[(8, mkTy 4 4 4)] },
            { name := "w3q", op := .const (.quant q3), inputs := #[], outputs := #[(9, { shape := #[4, 4, 1, 1], dtype := DType.ofQuantFormat .int4 })] },
            { name := "w3d", op := .dequantize .int4, inputs := #[9], outputs := #[(10, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c3", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[8, 10], outputs := #[(11, mkTy 4 4 4)] }
          ]
          outputs := #[11]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/quant-multilayer" g 117 (checkConc := true)
        pure ()
      -- 4b. H-strip quantized conv (int8 3x3 + pal4 1x1)
      checks := checks.push fun () => do
        let q := mkIntQuantSpec .int8 4 4 3 3 #[0x3400, 0x3800, 0x3400, 0x3800] 1 none 121
        let g := mkQuantConvGraph tgt (mkTy 4 12 4) (mkTy 4 12 4) 3 3 #[1, 1, 1, 1] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) .relu
        let (_, aneOut, _) ← checkStrictE2E s!"{tgt.name}/quant-hstrip-int8-3x3" g 121 (stripMode := .fixed 4)
        if aneOut.stripAxis != 2 || aneOut.stripCount <= 1 then
          throw s!"{tgt.name}/quant-hstrip-int8-3x3: expected H-strip, got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
      -- 4c. W-strip quantized conv (int8 1x1 & pal4 1x1, H = 1, W = 48, stripW = 32 -> 32 + 16 tail)
      checks := checks.push fun () => do
        let q := mkIntQuantSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 2 (some #[253, 0, 2, 255]) 127
        let g := mkQuantConvGraph tgt (mkTy 4 1 48) (mkTy 4 1 48) 1 1 #[0, 0, 0, 0] q (some #[0x3800, 0xb800, 0x3400, 0x0000]) .relu
        let _ ← checkStrictWStripFixed s!"{tgt.name}/quant-wstrip-int8-1x1" g 32 127
        pure ()
      checks := checks.push fun () => do
        let q := mkPalQuantSpec 4 4 4 1 1 131
        let g := mkQuantConvGraph tgt (mkTy 4 1 48) (mkTy 4 1 48) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0xbc00]) .none
        let _ ← checkStrictWStripFixed s!"{tgt.name}/quant-wstrip-pal4-1x1" g 32 131
        pure ()
      -- 4d. SOK channel-split quantized 1x1 biased (int8: Cin=128, Cout=640 -> 81,920B > 64 KiB, triggers SOK split + pinned global biasShift!)
      checks := checks.push fun () => do
        let scales := Array.ofFn (n := 640) fun i => if i.val == 0 then (0x0400 : UInt16) else 0x3800
        let bias := Array.ofFn (n := 640) fun i => if i.val == 0 then (0x4800 : UInt16) else 0x3400
        let q := mkIntQuantSpec .int8 640 128 1 1 scales 4 none 137
        let g := mkQuantConvGraph tgt (mkTy 128 1 2) (mkTy 640 1 2) 1 1 #[0, 0, 0, 0] q (some bias) .none
        let (aneProg, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/quant-sok-1x1-biased" g 137 (checkConc := false)
        if aneOut.graph.nodes.size <= aneProg.graph.nodes.size then
          throw s!"{tgt.name}/quant-sok-1x1-biased: expected SOK channel split, got nodes {aneOut.graph.nodes.size} <= {aneProg.graph.nodes.size}"
      -- 4e. SOK channel-split quantized 3x3 same-pad unbiased (int8: Cin=256, Cout=512 -> 32*256*9 = 73,728B/group > 64 KiB at F=4)
      checks := checks.push fun () => do
        let q := mkIntQuantSpec .int8 512 256 3 3 #[0x3400] 1 none 139
        let g := mkQuantConvGraph tgt (mkTy 256 1 2) (mkTy 512 1 2) 3 3 #[1, 1, 1, 1] q none .relu
        let (aneProg, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/quant-sok-3x3-unbiased" g 139 (checkConc := false)
        if aneOut.graph.nodes.size <= aneProg.graph.nodes.size then
          throw s!"{tgt.name}/quant-sok-3x3-unbiased: expected SOK channel split, got nodes {aneOut.graph.nodes.size} <= {aneProg.graph.nodes.size}"
      -- 4f. SOK channel-split quantized 3x3 valid-pad (int8: Cin=256, Cout=320, valid pad [0,0,0,0] on 3x4 -> 1x2; 20*256*9 = 46,080B, wait: use Cin=400 -> 20*400*9 = 72,000B > 64 KiB on both H16 & H17)
      checks := checks.push fun () => do
        let scales := Array.ofFn (n := 320) fun i => if i.val % 2 == 0 then (0x3400 : UInt16) else 0x3800
        let bias := Array.ofFn (n := 320) fun i => if i.val % 3 == 0 then (0x3400 : UInt16) else 0xb400
        let q := mkIntQuantSpec .int8 320 400 3 3 scales 2 none 143
        let g := mkQuantConvGraph tgt (mkTy 400 3 4) (mkTy 320 1 2) 3 3 #[0, 0, 0, 0] q (some bias) .relu
        let (aneProg, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/quant-sok-3x3-valid-cout320" g 143 (checkConc := false)
        if aneOut.graph.nodes.size <= aneProg.graph.nodes.size then
          throw s!"{tgt.name}/quant-sok-3x3-valid-cout320: expected SOK channel split, got nodes {aneOut.graph.nodes.size} <= {aneProg.graph.nodes.size}"
    runChecks parallel checks
  )),

  -- 5. compileOnnx with --quantize int8/int4/pal4/pal2 on H16 & H17
  (fun () => checkOk "v2-strict quant positive: compileOnnx with --quantize int8/int4/pal4/pal2 on H16 & H17" (do
    let model ← Vane.Frontend.VerifiedOnnxModel.sealOnnxModel mkOnnxQuantTestModel
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for fmt in #[QuantFormat.int8, QuantFormat.int4, QuantFormat.pal 4, QuantFormat.pal 2] do
        checks := checks.push fun () => do
          let co ← compileOnnx model {
            target := tgt
            quantize := some fmt
          }
          if co.lowered.summary.quantizedConvCount != 2 then
            throw s!"{tgt.name}/{fmt.name}: expected quantizedConvCount=2, got {co.lowered.summary.quantizedConvCount}"
          let gCore := co.lowered.coreGraph
          let env ← mkCoreEnv gCore (fmt.wWidth + 151)
          let some [yCore] := evalCoreFp16Outputs gCore env
            | throw s!"{tgt.name}/{fmt.name}: evalCoreFp16Outputs failed on lowered coreGraph"
          if hCore : MultiCoreDagGraph gCore then
            let some inSurfs := multiCoreInputSurfaces gCore hCore env
              | throw s!"{tgt.name}/{fmt.name}: multiCoreInputSurfaces failed"
            let outSurfs ← Machine.runProgram co.compiled.hwx co.compiled.info inSurfs
            if outSurfs.size != 1 then
              throw s!"{tgt.name}/{fmt.name}: expected 1 output surface, got {outSurfs.size}"
            let d : TensorDims := { c := 4, h := 4, w := 4 }
            if hsh : logicalToDims? yCore.shape = some d then
              for ch in [:d.c] do
                for r in [:d.h] do
                  for col in [:d.w] do
                    if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                      let chF : Fin d.c := ⟨ch, hc.1⟩
                      let rF : Fin d.h := ⟨r, hc.2.1⟩
                      let colF : Fin d.w := ⟨col, hc.2.2⟩
                      let got := elem d outSurfs[0]! chF rF colF
                      let want := yCore.data ⟨flatIdx4D d ch r col, flatIdx4D_lt_of_logicalToDims hsh chF rF colF⟩
                      if got != some want then
                        throw s!"{tgt.name}/{fmt.name}: compileOnnx runProgram mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
            else
              throw s!"{tgt.name}/{fmt.name}: unexpected output shape {yCore.shape}"
          else
            throw s!"{tgt.name}/{fmt.name}: lowered coreGraph failed MultiCoreDagGraph"
    runChecks parallel checks
  )),

  -- 6. Explicit negative fail-closed tests pinning BOTH (extractMultiCoreDag? g).isNone AND expected error substrings
  (fun () => checkOk "v2-strict quant negative: fail-closed rejection pinning extractMultiCoreDag?.isNone and error substrings" (do
    let qGood := mkIntQuantSpec .int8 4 4 1 1 #[0x3800] 0 none 201
    let q3x3 := mkIntQuantSpec .int8 4 4 3 3 #[0x3800] 0 none 202
    let qDw := mkIntQuantSpec .int8 4 1 3 3 #[0x3800] 0 none 203
    let checkNeg (label needle : String) (g : SSAGraph CoreOp) : Except String Unit := do
      if (extractMultiCoreDag? g).isSome then
        throw s!"{label}: expected extractMultiCoreDag? = none, got some"
      expectErrorContains label needle (lowerCoreToAne g {})
    -- 6a. dequantize consumed by non-conv (elemBinary .add)
    let gNonConv : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 1 1)]
      nodes := #[
        { name := "wq", op := .const (.quant (mkIntQuantSpec .int8 1 4 1 1 #[0x3800] 0 none 204)),
          inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
        { name := "add", op := .elemBinary .add,
          inputs := #[0, 2], outputs := #[(3, mkTy 4 1 1)] }
      ]
      outputs := #[3]
    }
    checkNeg "quant-neg-deq-non-conv" "can only be consumed as a Conv weight input" gNonConv
    -- 6b. Quantized depthwise 3x3 conv (groups = 4)
    let gDw : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qDw),
          inputs := #[], outputs := #[(1, { shape := #[4, 1, 3, 3], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 1, 3, 3], dtype := .fp16 })] },
        { name := "dw", op := .conv 3 3 1 1 #[1, 1, 1, 1] 4 false .none,
          inputs := #[0, 2], outputs := #[(3, mkTy 4 4 4)] }
      ]
      outputs := #[3]
    }
    checkNeg "quant-neg-depthwise" "CoreIR graph is outside the formally verified fp16 DAG subset" gDw
    -- 6c. Quantized stride-2 3x3 conv
    let gStride2 : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 6 6)]
      nodes := #[
        { name := "wq", op := .const (.quant q3x3),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "s2", op := .conv 3 3 2 2 #[1, 1, 1, 1] 1 false .none,
          inputs := #[0, 2], outputs := #[(3, mkTy 4 3 3)] }
      ]
      outputs := #[3]
    }
    checkNeg "quant-neg-stride2" "CoreIR graph is outside the formally verified fp16 DAG subset" gStride2
    -- 6d. Quantized conv with unsupported fused LUTs:
    --     - int8 + .lut .exp (preScaleBits != 0x3c00)
    --     - int8 + .lut (.rsqrt 0.001) (inputShiftBits != none)
    --     - pal4 + .lut (.rsqrt 0.001) (inputShiftBits != none)
    let gInt8Exp := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qGood none (.lut .exp)
    checkNeg "quant-neg-int8-lut-exp" "CoreIR graph is outside the formally verified fp16 DAG subset" gInt8Exp
    let gInt8Rsqrt := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qGood none (.lut (.rsqrt 0.001))
    checkNeg "quant-neg-int8-lut-rsqrt-eps" "CoreIR graph is outside the formally verified fp16 DAG subset" gInt8Rsqrt
    let qPal4Neg := mkPalQuantSpec 4 4 4 1 1 205
    let gPal4Rsqrt := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qPal4Neg none (.lut (.rsqrt 0.001))
    checkNeg "quant-neg-pal4-lut-rsqrt-eps" "CoreIR graph is outside the formally verified fp16 DAG subset" gPal4Rsqrt
    -- 6e. Quantized conv on 3D input shape [2, 4, 4]
    let g3D := mkQuantConvGraph .h16 (mkTy3D 2 4 4) (mkTy3D 2 4 4) 1 1 #[0, 0, 0, 0] qGood none .none
    checkNeg "quant-neg-3d-input" "conv requires 4D [1,C,H,W] or 2D [1,C] input" g3D
    -- 6f. Integer QuantWeightSpec with empty storedScales and empty scales
    let qEmptySc : QuantWeightSpec := { qGood with scales := #[], storedScales := #[] }
    let gEmptySc := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qEmptySc none .none
    checkNeg "quant-neg-empty-storedScales" "scales length 0 must be 1 (per-tensor) or Cout=4" gEmptySc
    -- 6g. Integer QuantWeightSpec with negative / zero / Inf storedScales
    for (tag, badSc) in #[("neg", (0xbc00 : UInt16)), ("zero", 0x0000), ("inf", 0x7c00)] do
      let qBadSc : QuantWeightSpec := { qGood with storedScales := #[badSc] }
      let gBadSc := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qBadSc none .none
      checkNeg s!"quant-neg-bad-scale-{tag}" "must be finite and strictly positive fp16" gBadSc
    -- 6h. Reshape and transpose inserted between CoreOp.dequantize and CoreOp.conv
    let gReshapeDeq : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qGood),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "w_rsh", op := .reshape #[4, 4, 1, 1],
          inputs := #[2], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "qconv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[0, 3], outputs := #[(4, mkTy 4 4 4)] }
      ]
      outputs := #[4]
    }
    checkNeg "quant-neg-reshape-after-deq" "can only be consumed as a Conv weight input" gReshapeDeq
    let gTransDeq : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qGood),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "w_tr", op := .transpose #[0, 1, 2, 3],
          inputs := #[2], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "qconv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[0, 3], outputs := #[(4, mkTy 4 4 4)] }
      ]
      outputs := #[4]
    }
    checkNeg "quant-neg-transpose-after-deq" "can only be consumed as a Conv weight input" gTransDeq
    -- 6i. CoreOp.const (.quant q) fed directly into CoreOp.conv (without dequantize)
    let gDirectQConst : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qGood),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := DType.ofQuantFormat .int8 })] },
        { name := "qconv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[0, 1], outputs := #[(2, mkTy 4 4 4)] }
      ]
      outputs := #[2]
    }
    checkNeg "quant-neg-direct-qconst-conv" "cannot extract raw fp16 bytes from quantized 'int8' payload without dequantization" gDirectQConst
    -- 6j. CoreOp.dequantize format mismatching CoreOp.const (.quant q) format
    let gFmtMismatch : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qGood),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .uint8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "qconv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[0, 2], outputs := #[(3, mkTy 4 4 4)] }
      ]
      outputs := #[3]
    }
    checkNeg "quant-neg-deq-format-mismatch" "dequantize format 'uint8' does not match quantized constant format 'int8'" gFmtMismatch
    -- 6k. int4 zero point outside [-8, 7] and uint4 code > 15
    let qBadInt4Zp := mkIntQuantSpec .int4 4 4 1 1 #[0x3800] 0 (some #[0, 8, 0, 0]) 211
    let gBadInt4Zp := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qBadInt4Zp none .none
    checkNeg "quant-neg-int4-zp-oor" "int4 zero-point[1] byte 8 outside signed [-8, 7] range" gBadInt4Zp
    let qUint4Base := mkIntQuantSpec .uint4 4 4 1 1 #[0x3800] 0 none 212
    let qBadUint4Code : QuantWeightSpec := { qUint4Base with codes := qUint4Base.codes.set! 0 16 }
    let gBadUint4Code := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qBadUint4Code none .none
    checkNeg "quant-neg-uint4-code-gt15" "uint4 code[0] = 16 exceeds range [0, 15]" gBadUint4Code
    -- 6l. Folded bias overflow (huge bias 0x7bff with tiny scale 0x0001 and scalePexp = 30 overflows fp16 even at max biasShift = 15)
    let qTinySc := mkIntQuantSpec .int8 4 4 1 1 #[0x0001] 30 none 213
    let gBiasOverflow := mkQuantConvGraph .h16 (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] qTinySc (some #[0x7bff, 0x0000, 0x0000, 0x0000]) .none
    checkNeg "quant-neg-bias-overflow-strict" "CoreIR graph is outside the formally verified fp16 DAG subset" gBiasOverflow
    expectErrorContains "quant-neg-bias-overflow-emit" "folded bias overflows finite fp16"
      (do
        let aneProg ← lowerCoreToAneRaw gBiasOverflow {}
        let _ ← compileAneProgram aneProg .off true
        pure ())
    -- 6m. 5x5 quantized kernel (non-1x1/3x3)
    let q5x5 := mkIntQuantSpec .int8 4 4 5 5 #[0x3800] 0 none 214
    let g5x5 := mkQuantConvGraph .h16 (mkTy 4 6 6) (mkTy 4 6 6) 5 5 #[2, 2, 2, 2] q5x5 none .none
    checkNeg "quant-neg-5x5-kernel" "CoreIR graph is outside the formally verified fp16 DAG subset" g5x5
    -- 6n. Grouped non-depthwise quantized conv (groups = 2, cin = 4, cout = 4)
    let qGrp := mkIntQuantSpec .int8 4 2 3 3 #[0x3800] 0 none 215
    let gGrp : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "wq", op := .const (.quant qGrp),
          inputs := #[], outputs := #[(1, { shape := #[4, 2, 3, 3], dtype := DType.ofQuantFormat .int8 })] },
        { name := "w_deq", op := .dequantize .int8,
          inputs := #[1], outputs := #[(2, { shape := #[4, 2, 3, 3], dtype := .fp16 })] },
        { name := "grp", op := .conv 3 3 1 1 #[1, 1, 1, 1] 2 false .none,
          inputs := #[0, 2], outputs := #[(3, mkTy 4 4 4)] }
      ]
      outputs := #[3]
    }
    checkNeg "quant-neg-grouped-conv" "grouped conv3x3 (group=2, cin=4, cout=4) is not supported" gGrp
    -- 6o. Wide-dynamic-range [2^-46; 160] ++ [1.0; 160] quantized 3x3 conv (unmaterialized storedScales)
    --     STILL fails closed under --strict-verified while succeeding in non-strict SOK splitting!
    let wideScales : Array Float := Array.ofFn (n := 320) fun i =>
      if i.val < 160 then ldexp 1.0 (-46) else 1.0
    let qWide : QuantWeightSpec := {
      format := .int8
      codes := ByteArray.mk (Array.replicate (320 * 400 * 9) (1 : UInt8))
      scales := wideScales
      scalePexp := 0
      storedScales := #[]
      zeroPoints := none
      palette := #[]
    }
    let gWide := mkQuantConvGraph .h16 (mkTy 400 3 4) (mkTy 320 3 4) 3 3 #[1, 1, 1, 1] qWide none .none
    checkNeg "quant-neg-wide-range-sok-strict" "CoreIR graph is outside the formally verified fp16 DAG subset" gWide
    pure ()
  )),

  -- 7. Regression: H16 3x3 SAME int8 [1,400,3,4] Cout=320 with wide scales [2^-46;160]++[1;160]
  --    unconditionally fails closed in BOTH `lowerCoreToAne` and direct `compileAneProgram`
  --    (no single global `scalePexp` can represent both 2^-46 and 1.0).
  (fun () => checkOk "v2-strict quant reg: H16 3x3 int8 wide scales [2^-46;160]++[1;160] unconditionally fails closed in lowerCoreToAne & compileAneProgram" (do
    let scales : Array Float := (Array.replicate 160 (ldexp 1.0 (-46))) ++ (Array.replicate 160 1.0)
    let qRaw : QuantWeightSpec := {
      format := .int8
      codes := ByteArray.mk (Array.replicate (320 * 400 * 9) (1 : UInt8))
      scales := scales
      scalePexp := 0
      storedScales := #[]
      zeroPoints := none
      palette := #[]
    }
    let g := mkQuantConvGraph .h16 (mkTy 400 3 4) (mkTy 320 3 4) 3 3 #[1, 1, 1, 1] qRaw none .none
    if (extractMultiCoreDag? g).isSome then
      throw "wide-scale H16 SOK: expected extractMultiCoreDag? = none"
    expectErrorContains "wide-scale-h16-lower-fail" "CoreIR graph is outside the formally verified fp16 DAG subset"
      (lowerCoreToAne g {})

    let aneDirect : AneProgram := {
      graph := {
        target := .h16
        inputs := #[(0, "x", mkTy 400 3 4)]
        nodes := #[{
          name := "qconv"
          op := .neConv 3 3 1 1 .same .dense 400 320 (.quant qRaw) none .none none 0 "qconv"
          inputs := #[0]
          outputs := #[(1, mkTy 320 3 4)]
        }]
        outputs := #[1]
      }
      nodeMeta := #[{ logicalId := "qconv" }]
    }
    expectErrorContains "wide-scale-h16-direct-compile-fail" "scale"
      (compileAneProgram aneDirect .off true)
  )),

  -- 8. PR #41 review regression: unconditional compileOnnx (DequantizeLinear axis=0) & compileGraph
  --    succeed on SOK split with shared biasShift=15 on both slices and match evalCoreFp16Outputs bit-exactly.
  (fun () => checkOk "v2-strict quant reg: compileOnnx & compileGraph succeed on SOK split with shared biasShift=15 and match evalCoreFp16Outputs bit-exactly" (do
    let codes := ByteArray.mk (Array.replicate (320 * 400 * 9) (1 : UInt8))
    let scales : Array Float := Array.ofFn (n := 320) fun i =>
      if i.val < 160 then ldexp 1.0 (-15) else 1.0
    let biasF32 : Array Float := Array.ofFn (n := 320) fun i =>
      if i.val < 160 then 16384.0 else ldexp 1.0 (-10)
    let biasWords : Array UInt16 := Array.ofFn (n := 320) fun i =>
      if i.val < 160 then (0x7400 : UInt16) else 0x1400
    let biasBytes := mkF16WordBytes biasWords

    let mkAttrInt (name : String) (v : Int) : OnnxAttribute :=
      { name := name, attrType := attrInt, i := v }
    let onnxModel : OnnxModel := {
      irVersion := 8
      producerName := "vane-test"
      opsetImports := #[{ domain := "", version := 18 }]
      hasGraph := true
      graph := {
        name := "sok_bias_shift_reg"
        inputs := #[mkOnnxValInfo "x" #[1, 400, 3, 4]]
        outputs := #[mkOnnxValInfo "y" #[1, 320, 3, 4]]
        initializers := #[
          { name := "wq", dims := #[320, 400, 3, 3], dataType := onnxInt8, rawData := codes },
          mkOnnxF32Tensor "sc" #[320] scales,
          mkOnnxF32Tensor "b" #[320] biasF32
        ]
        nodes := #[
          { name := "dq", opType := "DequantizeLinear", inputs := #["wq", "sc"], outputs := #["w"],
            attributes := #[mkAttrInt "axis" 0] },
          { name := "conv", opType := "Conv", inputs := #["x", "w", "b"], outputs := #["y"],
            attributes := #[mkOnnxIntsAttr "pads" #[1, 1, 1, 1]] }
        ]
      }
    }

    let qRaw : QuantWeightSpec := {
      format := .int8
      codes := codes
      scales := scales
      scalePexp := 0
      storedScales := #[]
      zeroPoints := none
      palette := #[]
    }
    let graphSpec : Vane.Graph.GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := 400, h := 3, w := 4 } }]
      nodes := #[{
        id := "conv"
        inputs := #["x"]
        op := .conv3x3 .dense 400 320 1 .same codes (some biasBytes) .none (some qRaw)
      }]
    }

    let dIn : TensorDims := { c := 400, h := 3, w := 4 }
    let dOut : TensorDims := { c := 320, h := 3, w := 4 }
    let zeroSurf : Surface UInt16 := surfaceOf dIn (fun _ _ _ => (0x0000 : UInt16))

    let checkSokBiasResult (label : String) (aneOut : AneProgram) (hwx : ByteArray) (info : Vane.Hwx.HwxInfo)
        (expBiasShifts : Array UInt32) (expCh160FoldedBias : UInt16) (expCh160ZeroOut : UInt16) :
        Except String (Array (Surface UInt16)) := do
      let convCoutSlices : Array Nat := aneOut.graph.nodes.filterMap fun nd =>
        match nd.op with
        | .neConv 3 3 1 1 .same .dense 400 cout (.quant _) (some _) .none _ _ _ => some cout
        | _ => none
      if convCoutSlices != #[160, 160] then
        throw s!"{label}: expected 2 SOK slices #[160, 160], got {convCoutSlices.toList}"
      let summary ← Vane.Verify.verifyHwxTasksSummary hwx info (requireKnownTask := true)
      if summary.neConv != 2 then
        throw s!"{label}: expected 2 verified neConv tasks, got {repr summary}"
      let some kSec := info.kernelSection
        | throw s!"{label}: missing __KERN_0 section"
      for taskIdx in [:2] do
        let wSb ← readU32LE hwx (← findM5aTaskRegOffset hwx info taskIdx Vane.Register.regScalarBias)
        let gotShift := wSb >>> 16
        let gotVal := wSb &&& 0xffff
        let expShift := expBiasShifts[taskIdx]!
        if gotShift != expShift || gotVal != 0 then
          throw s!"{label} slice {taskIdx}: expected scalarBias shift={expShift}, val=0, got shift={gotShift}, val={toHex gotVal.toNat}"
      -- Inspect slice 1 chunk 0 stored folded bias for local channel 0 (= global channel 160).
      let neCom1 ← readU32LE hwx (← findM5aTaskRegOffset hwx info 1 Vane.Register.regNeCommon)
      let f1 := (← Vane.Register.decodeFieldChecked Vane.Register.neCommonLayout neCom1 "F").toNat
      let neTile1 ← readU32LE hwx (← findM5aTaskRegOffset hwx info 1 Vane.Register.regNeTile)
      let ocg1 := (← Vane.Register.decodeFieldChecked Vane.Register.neTileLayout neTile1 "ocg").toNat
      let blocks1 := convGroupBlocks false 160 f1 ocg1 0
      if blocks1.isEmpty then
        throw s!"{label}: slice 1 chunk 0 has no output blocks"
      let blkN := blocks1[0]!.2
      let kLo1 := (← readU32LE hwx (← findM5aTaskRegOffset hwx info 1 Vane.Register.regKernelBaseLo)).toNat
      let kHi1 := (← readU32LE hwx (← findM5aTaskRegOffset hwx info 1 Vane.Register.regKernelBaseHi)).toNat
      let kBase1 := (kHi1 <<< 32) ||| kLo1
      let cOff1 := (← readU32LE hwx (← findM5aTaskRegOffset hwx info 1 (Vane.Register.regChunkOffset 0))).toNat
      -- Per-lane scales occupy [0 .. 2*blkN), folded biases start at 2*blkN (local ch 0 = global ch 160).
      let gotFoldedCh160 ← readU16LE hwx (kSec.offset.toNat + kBase1 + cOff1 + 2 * blkN)
      if gotFoldedCh160 != expCh160FoldedBias then
        throw s!"{label}: channel 160 stored folded bias expected {toHex expCh160FoldedBias.toNat}, got {toHex gotFoldedCh160.toNat}"
      -- Run Machine.runProgram on zero activations and check channel 160 output across all pixels.
      let outSurfs ← Machine.runProgram hwx info #[zeroSurf]
      if outSurfs.size != 1 then
        throw s!"{label}: expected 1 output surface, got {outSurfs.size}"
      let ch160 : Fin dOut.c := ⟨160, by decide⟩
      for r in [:dOut.h] do
        for col in [:dOut.w] do
          if hrc : r < dOut.h ∧ col < dOut.w then
            let got := elem dOut outSurfs[0]! ch160 ⟨r, hrc.1⟩ ⟨col, hrc.2⟩
            if got != some expCh160ZeroOut then
              throw s!"{label}: zero-activation channel 160 at ({r},{col}) expected {toHex expCh160ZeroOut.toNat}, got {repr got}"
      pure outSurfs

    let checkMatchesCore (label : String) (outSurfs : Array (Surface UInt16)) (yCoreZero : TensorVal UInt16) :
        Except String Unit := do
      if hsh : logicalToDims? yCoreZero.shape = some dOut then
        for ch in [:dOut.c] do
          for r in [:dOut.h] do
            for col in [:dOut.w] do
              if hc : ch < dOut.c ∧ r < dOut.h ∧ col < dOut.w then
                let chF : Fin dOut.c := ⟨ch, hc.1⟩
                let rF : Fin dOut.h := ⟨r, hc.2.1⟩
                let colF : Fin dOut.w := ⟨col, hc.2.2⟩
                let got := elem dOut outSurfs[0]! chF rF colF
                let want := yCoreZero.data ⟨flatIdx4D dOut ch r col, flatIdx4D_lt_of_logicalToDims hsh chF rF colF⟩
                if got != some want then
                  throw s!"{label}: zero-env mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
      else
        throw s!"{label}: unexpected yCoreZero shape {yCoreZero.shape}"

    -- (1) compileOnnx: shared biasShift=15 on both slices & bit-exact match vs evalCoreFp16Outputs
    let sealedOnnxModel ← Vane.Frontend.VerifiedOnnxModel.sealOnnxModel onnxModel
    let co ← compileOnnx sealedOnnxModel { target := .h16 }
    let some aneOnnx := co.compiled.aneProgram
      | throw "compileOnnx: missing aneProgram"
    let outOnnxZero ← checkSokBiasResult "compileOnnx" aneOnnx co.compiled.hwx co.compiled.info
      #[15, 15] 0x0000 0x0000
    let gCore := co.lowered.coreGraph
    let envZero : Env UInt16 :=
      let hSh : logicalToDims? [1, 400, 3, 4] = some dIn := rfl
      Env.set Env.empty 0 (tensorToTensorValLogical [1, 400, 3, 4] dIn hSh (fun _ _ _ => (0x0000 : UInt16)))
    let some [yCoreZero] := evalCoreFp16Outputs gCore envZero
      | throw "compileOnnx: evalCoreFp16Outputs failed on zero env"
    checkMatchesCore "compileOnnx" outOnnxZero yCoreZero

    -- (2) compileGraph: shared biasShift=15 on both slices & bit-exact match vs evalCoreFp16Outputs
    let cg ← Vane.Graph.compileGraph graphSpec
    let some aneGraph := cg.aneProgram
      | throw "compileGraph: missing aneProgram"
    let outGraphZero ← checkSokBiasResult "compileGraph" aneGraph cg.hwx cg.info
      #[15, 15] 0x0000 0x0000
    checkMatchesCore "compileGraph" outGraphZero yCoreZero
  ))
]

end VerifiedTests
