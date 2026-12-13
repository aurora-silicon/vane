module

public import Test.Harness
import Test.Verified.Common
import Vane.IR.Passes.CoreFuse

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Conv
open Vane.Pe
open Vane.Lut
open Vane.Quant
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Phase B Strict Verified Tests — Quantized & Palettized Conv + 128B Fused LUT

Exercises bit-exact single-task `--strict-verified` compilation, `Machine.runProgram`,
`runProgramConcurrent`, `CoreFuse`, `compileOnnx --quantize`, negative fail-closed checks,
and structural HWX tamper rejection for quantized/palettized `Conv + 128B LUT` on H16 & H17.
-/

namespace VerifiedTests

private def mkLutF16Bytes (ws : Array UInt16) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
    for w in ws do
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def mkLutIntSpec (fmt : QuantFormat) (cout cin kh kw : Nat)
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

private def mkLutPalSpec (bits : Nat) (cout cin kh kw : Nat) (seed : Nat := 1) : QuantWeightSpec :=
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

private def mkQuantLutConvGraph (tgt : Target) (inTy outTy : TensorType)
    (kh kw : Nat) (pads : Array Nat) (q : QuantWeightSpec)
    (bias? : Option (Array UInt16)) (act : ConvActivation) : SSAGraph CoreOp :=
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
        name := "b", op := .const (.fp16 (mkLutF16Bytes bWords)),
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

private def mkUnfusedQuantConvActGraph (tgt : Target) (inTy outTy : TensorType)
    (kh kw : Nat) (pads : Array Nat) (q : QuantWeightSpec)
    (bias? : Option (Array UInt16)) (actSpec : NeActSpec) : SSAGraph CoreOp :=
  let cin := inTy.shape[1]!
  let cout := outTy.shape[1]!
  let wShape := #[cout, cin, kh, kw]
  let baseNodes : Array (IRNode CoreOp) := #[
    { name := "wq", op := .const (.quant q),
      inputs := #[], outputs := #[(1, { shape := wShape, dtype := DType.ofQuantFormat q.format })] },
    { name := "w_deq", op := .dequantize q.format,
      inputs := #[1], outputs := #[(2, { shape := wShape, dtype := .fp16 })] }
  ]
  let (nodes, convOutId, nextId) := match bias? with
    | none =>
      (baseNodes.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 false .none,
        inputs := #[0, 2], outputs := #[(3, outTy)]
      }, 3, 4)
    | some bWords =>
      let n1 := baseNodes.push {
        name := "b", op := .const (.fp16 (mkLutF16Bytes bWords)),
        inputs := #[], outputs := #[(3, { shape := #[cout], dtype := .fp16 })]
      }
      (n1.push {
        name := "qconv", op := .conv kh kw 1 1 pads 1 true .none,
        inputs := #[0, 2, 3], outputs := #[(4, outTy)]
      }, 4, 5)
  let nodes' := nodes.push {
    name := "act", op := .lut actSpec,
    inputs := #[convOutId], outputs := #[(nextId, outTy)]
  }
  { target := tgt
    inputs := #[(0, "x", inTy)]
    nodes := nodes'
    outputs := #[nextId] }

private def mkLutOnnxF32Tensor (name : String) (dims : Array Int) (vals : Array Float) : OnnxTensor :=
  { name := name, dims := dims, dataType := onnxFloat, floatData := vals }

private def mkLutOnnxValInfo (name : String) (dims : Array Int) : OnnxValueInfo :=
  { name := name
    elemType := onnxFloat
    hasShape := true
    dims := dims.map fun d => { hasValue := true, value := d } }

private def mkSingleConvGeluOnnx : OnnxModel :=
  let w := Array.ofFn (n := 8 * 4 * 1 * 1) fun i =>
    let k := (i.val * 7 + 3) % 11
    (Float.ofNat k - 5.0) * 0.0625
  let b := Array.ofFn (n := 8) fun i => (Float.ofNat (i.val % 5) - 2.0) * 0.125
  { irVersion := 8
    producerName := "vane-test"
    opsetImports := #[{ domain := "", version := 20 }]
    hasGraph := true
    graph := {
      name := "quant_lut_onnx_test"
      inputs := #[mkLutOnnxValInfo "x" #[1, 4, 4, 4]]
      outputs := #[mkLutOnnxValInfo "y" #[1, 8, 4, 4]]
      initializers := #[
        mkLutOnnxF32Tensor "w" #[8, 4, 1, 1] w,
        mkLutOnnxF32Tensor "b" #[8] b
      ]
      nodes := #[
        { name := "c0", opType := "Conv", inputs := #["x", "w", "b"], outputs := #["h"] },
        { name := "g0", opType := "Gelu", inputs := #["h"], outputs := #["y"] }
      ]
    } }

private def patchReg (hwx : ByteArray) (info : HwxInfo) (taskIdx : Nat) (regAddr : Nat) (val : UInt32) :
    Except String ByteArray := do
  let off ← findM5aTaskRegOffset hwx info taskIdx regAddr
  putU32LE hwx off val

private def verifyTamperedFails (label needle : String) (hwx : ByteArray) : Except String Unit := do
  let res : Except String Unit := do
    let info ← validateHwx hwx
    let _ ← verifyHwxTasks hwx info (requireKnownTask := true)
    pure ()
  expectErrorContains label needle res

/-- Phase B strict-verified test suite for quantized & palettized `Conv + 128B LUT` fusion. -/
public def quantLutStrictTasks (parallel : Bool := true) : Array (Unit → TestResult) := #[
  -- 1. All 9 formats (int8, uint8+ZP, int4, uint4+ZP, pal1, pal2, pal4, pal6, pal8) with fused LUTs in 1 NE task on H16 & H17
  (fun () => checkOk "v2-strict phase-b positive: all 9 quant/pal formats with fused LUTs (1 task, bit-exact) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let bias4 : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0x0000]
    let sc4 : Array UInt16 := #[0x3400, 0x3800, 0x3a00, 0x3c00]
    for tgt in #[Target.h16, Target.h17] do
      let cases : Array (String × QuantWeightSpec × Option (Array UInt16) × LutSpec × Nat) := #[
        ("int8-gelu",       mkLutIntSpec .int8  4 4 1 1 sc4 0 none 11,                some bias4, .gelu,                    101),
        ("uint8-zp-silu",   mkLutIntSpec .uint8 4 4 1 1 sc4 0 (some #[2, 5, 1, 3]) 13, some bias4, .silu,                   103),
        ("int4-relu6",      mkLutIntSpec .int4  4 4 1 1 sc4 0 none 17,                none,       .relu6,                   105),
        ("uint4-zp-sigmoid",mkLutIntSpec .uint4 4 4 1 1 sc4 0 (some #[1, 2, 0, 4]) 19, some bias4, .sigmoid,                107),
        ("pal1-tanh",       mkLutPalSpec 1 4 4 1 1 23,                                some bias4, .tanh,                    109),
        ("pal2-leaky",      mkLutPalSpec 2 4 4 1 1 29,                                none,       .leakyRelu 0.25,          111),
        ("pal4-gelu",       mkLutPalSpec 4 4 4 1 1 31,                                some bias4, .gelu,                    113),
        ("pal6-thresh",     mkLutPalSpec 6 4 4 1 1 37,                                some bias4, .thresholdedRelu 0.5,     115),
        ("pal8-silu",       mkLutPalSpec 8 4 4 1 1 41,                                none,       .silu,                    117)
      ]
      for (lbl, q, b?, lspec, seed) in cases do
        checks := checks.push fun () => do
          let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q b? (.lut lspec)
          let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-{lbl}" g seed (checkConc := true)
          if cm.verifySummary.total != 1 || cm.verifySummary.neConv != 1 || cm.verifySummary.neAct != 0 then
            throw s!"{tgt.name}/qlut-{lbl}: expected 1 fused neConv task, got {repr cm.verifySummary}"
    runChecks parallel checks
  )),

  -- 2. Palette pre-scaled LUTs (`pal4 + exp`, `pal2 + scaled_tanh`), int8 Cout=1 per-tensor scale + gelu,
  --    int8 scalePexp > 0 + bias + sigmoid, 3x3 dense stride-1 int4 + gelu, and 2D linear int4 + silu (all 1 task!)
  (fun () => checkOk "v2-strict phase-b positive: pal4+exp, int8 Cout=1, int8 scalePexp>0+bias, 3x3 int4+gelu, 2D linear int4+silu (1 task each) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- pal4 + exp (preScaleBits = 0x3dc5 = 1/ln2)
      checks := checks.push fun () => do
        let q := mkLutPalSpec 4 4 4 1 1 51
        let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3000, 0xb000, 0x3400, 0x0000]) (.lut .exp)
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-pal4-exp" g 201 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-pal4-exp: expected 1 task, got {cm.verifySummary.total}"
      -- pal2 + scaled_tanh (preScaleBits != 0x3c00)
      checks := checks.push fun () => do
        let q := mkLutPalSpec 2 4 4 1 1 53
        let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q none (.lut (.scaledTanh 1.5 0.5))
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-pal2-scaled-tanh" g 203 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-pal2-scaled-tanh: expected 1 task, got {cm.verifySummary.total}"
      -- int8 Cout=1 (per-tensor scale) + gelu
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 1 4 1 1 #[0x3800] 0 none 59
        let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 1 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400]) (.lut .gelu)
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-int8-cout1-gelu" g 205 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-int8-cout1-gelu: expected 1 task, got {cm.verifySummary.total}"
      -- int8 scalePexp > 0 + bias (biasShift > 0) + sigmoid
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3600, 0x3c00] 5 none 61
        let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3c00, 0xbc00, 0x4000, 0x3800]) (.lut .sigmoid)
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-int8-pexp5-bias-sigmoid" g 207 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-int8-pexp5-bias-sigmoid: expected 1 task, got {cm.verifySummary.total}"
      -- 3x3 dense stride-1 int4 + gelu
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int4 4 4 3 3 #[0x3400, 0x3800, 0x3400, 0x3800] 1 none 67
        let g := mkQuantLutConvGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 3 3 #[1, 1, 1, 1] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .gelu)
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-int4-3x3-gelu" g 209 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-int4-3x3-gelu: expected 1 task, got {cm.verifySummary.total}"
      -- 2D linear [1, C] int4 + silu
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int4 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 0 none 71
        let g := mkQuantLutConvGraph tgt (mkTy2D 4) (mkTy2D 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0xbc00]) (.lut .silu)
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/qlut-int4-linear2d-silu" g 211 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-int4-linear2d-silu: expected 1 task, got {cm.verifySummary.total}"
    runChecks parallel checks
  )),

  -- 3. SOK channel-split (int8+gelu & pal4+exp), H-strip (int8 3x3 + gelu), and W-strip (int8 1x1 + gelu & pal4 1x1 + exp)
  (fun () => checkOk "v2-strict phase-b positive: SOK split (int8+gelu, pal4+exp), H-strip, and W-strip with fused LUT on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- SOK split int8 + gelu (3x3 Cin=400 -> Cout=320: 20*400*9 = 72,000B/chunk > 64 KiB, forces SOK split on BOTH H16 & H17!)
      checks := checks.push fun () => do
        let scales := Array.ofFn (n := 320) fun i => if i.val % 2 == 0 then (0x3400 : UInt16) else 0x3800
        let bias := Array.ofFn (n := 320) fun i => if i.val % 3 == 0 then (0x3400 : UInt16) else 0xb000
        let q := mkLutIntSpec .int8 320 400 3 3 scales 2 none 73
        let g := mkQuantLutConvGraph tgt (mkTy 400 1 2) (mkTy 320 1 2) 3 3 #[1, 1, 1, 1] q (some bias) (.lut .gelu)
        let (aneProg, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/qlut-sok-int8-320-gelu" g 301 (checkConc := false)
        if aneOut.graph.nodes.size <= aneProg.graph.nodes.size then
          throw s!"{tgt.name}/qlut-sok-int8-320-gelu: expected SOK split"
      -- SOK split pal4 + exp (1x1 Cin=256 -> Cout=640: Cout > 512 / OCG coverage cap triggers SOK split with pal4+exp!)
      checks := checks.push fun () => do
        let bias := Array.ofFn (n := 640) fun i => if i.val % 2 == 0 then (0x3000 : UInt16) else 0xb000
        let q := mkLutPalSpec 4 640 256 1 1 79
        let g := mkQuantLutConvGraph tgt (mkTy 256 1 2) (mkTy 640 1 2) 1 1 #[0, 0, 0, 0] q (some bias) (.lut .exp)
        let (aneProg, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/qlut-sok-pal4-640-exp" g 303 (checkConc := false)
        if aneOut.graph.nodes.size <= aneProg.graph.nodes.size then
          throw s!"{tgt.name}/qlut-sok-pal4-640-exp: expected SOK split"
      -- +128B LUT 64 KiB SOK boundary: int8 3x3 SAME Cin=454 -> Cout=256 with bias on 1x1:
      --   without LUT: chunk size = alignUp (16 * (4 + 9 * 454)) 64 = 65,472 B <= 65,536 B (1 task, NO SOK split)
      --   with +128B LUT: chunk size = 65,600 B > 65,536 B (triggers SOK split!)
      checks := checks.push fun () => do
        let scales := Array.ofFn (n := 256) fun i => if i.val % 2 == 0 then (0x3400 : UInt16) else 0x3800
        let bias := Array.ofFn (n := 256) fun i => if i.val % 3 == 0 then (0x3400 : UInt16) else 0xb000
        let q := mkLutIntSpec .int8 256 454 3 3 scales 1 none 81
        let gNoLut := mkQuantLutConvGraph tgt (mkTy 454 1 1) (mkTy 256 1 1) 3 3 #[1, 1, 1, 1] q (some bias) .none
        let (aneProg0, aneOut0, cm0) ← checkStrictMultiE2E s!"{tgt.name}/qlut-sok-64k-boundary-nolut" gNoLut 311 (checkConc := false)
        if aneOut0.graph.nodes.size != aneProg0.graph.nodes.size || cm0.verifySummary.total != 1 then
          throw s!"{tgt.name}/qlut-sok-64k-boundary-nolut: expected 1 unsplit task (65,472B <= 64 KiB), got nodes {aneOut0.graph.nodes.size} tasks={cm0.verifySummary.total}"
        let gWithLut := mkQuantLutConvGraph tgt (mkTy 454 1 1) (mkTy 256 1 1) 3 3 #[1, 1, 1, 1] q (some bias) (.lut .gelu)
        let (aneProg1, aneOut1, cm1) ← checkStrictMultiE2E s!"{tgt.name}/qlut-sok-64k-boundary-lut" gWithLut 313 (checkConc := false)
        if aneOut1.graph.nodes.size <= aneProg1.graph.nodes.size || cm1.verifySummary.neConv <= 1 then
          throw s!"{tgt.name}/qlut-sok-64k-boundary-lut: expected +128B LUT (65,600B > 64 KiB) to trigger SOK split, got nodes {aneOut1.graph.nodes.size} neConv={cm1.verifySummary.neConv}"
      -- H-strip int8 3x3 + gelu
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 4 4 3 3 #[0x3400, 0x3800, 0x3400, 0x3800] 1 none 83
        let g := mkQuantLutConvGraph tgt (mkTy 4 12 4) (mkTy 4 12 4) 3 3 #[1, 1, 1, 1] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .gelu)
        let (_, aneOut, _) ← checkStrictE2E s!"{tgt.name}/qlut-hstrip-int8-3x3-gelu" g 305 (stripMode := .fixed 4)
        if aneOut.stripAxis != 2 || aneOut.stripCount <= 1 then
          throw s!"{tgt.name}/qlut-hstrip-int8-3x3-gelu: expected H-strip, got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
      -- W-strip int8 1x1 + gelu & pal4 1x1 + exp
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 1 none 89
        let g := mkQuantLutConvGraph tgt (mkTy 4 1 48) (mkTy 4 1 48) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .gelu)
        let _ ← checkStrictWStripFixed s!"{tgt.name}/qlut-wstrip-int8-gelu" g 32 307
        pure ()
      checks := checks.push fun () => do
        let q := mkLutPalSpec 4 4 4 1 1 97
        let g := mkQuantLutConvGraph tgt (mkTy 4 1 48) (mkTy 4 1 48) 1 1 #[0, 0, 0, 0] q (some #[0x3000, 0xb000, 0x3400, 0x0000]) (.lut .exp)
        let _ ← checkStrictWStripFixed s!"{tgt.name}/qlut-wstrip-pal4-exp" g 32 309
        pure ()
    runChecks parallel checks
  )),

  -- 4. End-to-end fusion (`fuseConvActCore` + `compileOnnx --quantize --strict-verified`):
  --    int4+gelu, int8+sigmoid, pal4+exp fuse into 1 NE task; int8+exp stays 2 tasks and still passes strict-verified!
  (fun () => checkOk "v2-strict phase-b e2e fusion: fuseConvActCore + compileOnnx --quantize --strict-verified fuse legal LUTs into 1 task and keep int8+exp as 2 tasks" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let model ← Vane.Frontend.VerifiedOnnxModel.sealOnnxModel mkSingleConvGeluOnnx
    for tgt in #[Target.h16, Target.h17] do
      -- CoreFuse: int4+gelu -> 1 task
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int4 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 0 none 101
        let gOrig := mkUnfusedQuantConvActGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .gelu)
        let (gFused, cnt) := fuseConvActCore gOrig
        if cnt != 1 then throw s!"{tgt.name}/fuse-int4-gelu: expected 1 fusion, got {cnt}"
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/fuse-int4-gelu" gFused 401 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/fuse-int4-gelu: expected 1 NE task, got {cm.verifySummary.total}"
        verifyMultiRunExact s!"{tgt.name}/fuse-int4-gelu-vs-orig" gOrig gFused cm #[] 401
      -- CoreFuse: int8+sigmoid -> 1 task
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 1 none 103
        let gOrig := mkUnfusedQuantConvActGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .sigmoid)
        let (gFused, cnt) := fuseConvActCore gOrig
        if cnt != 1 then throw s!"{tgt.name}/fuse-int8-sigmoid: expected 1 fusion, got {cnt}"
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/fuse-int8-sigmoid" gFused 403 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/fuse-int8-sigmoid: expected 1 NE task, got {cm.verifySummary.total}"
        verifyMultiRunExact s!"{tgt.name}/fuse-int8-sigmoid-vs-orig" gOrig gFused cm #[] 403
      -- CoreFuse: pal4+exp -> 1 task
      checks := checks.push fun () => do
        let q := mkLutPalSpec 4 4 4 1 1 107
        let gOrig := mkUnfusedQuantConvActGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3000, 0xb000, 0x3400, 0x0000]) (.lut .exp)
        let (gFused, cnt) := fuseConvActCore gOrig
        if cnt != 1 then throw s!"{tgt.name}/fuse-pal4-exp: expected 1 fusion, got {cnt}"
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/fuse-pal4-exp" gFused 405 (checkConc := true)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/fuse-pal4-exp: expected 1 NE task, got {cm.verifySummary.total}"
        verifyMultiRunExact s!"{tgt.name}/fuse-pal4-exp-vs-orig" gOrig gFused cm #[] 405
      -- CoreFuse: int8+exp stays 2 tasks (NOT fused!) and still succeeds bit-exact under strict-verified!
      checks := checks.push fun () => do
        let q := mkLutIntSpec .int8 4 4 1 1 #[0x3400, 0x3800, 0x3a00, 0x3c00] 0 none 109
        let gOrig := mkUnfusedQuantConvActGraph tgt (mkTy 4 4 4) (mkTy 4 4 4) 1 1 #[0, 0, 0, 0] q (some #[0x3400, 0xb400, 0x3800, 0x0000]) (.lut .exp)
        let (gFused, cnt) := fuseConvActCore gOrig
        if cnt != 0 then throw s!"{tgt.name}/no-fuse-int8-exp: expected 0 fusions, got {cnt}"
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/no-fuse-int8-exp" gFused 407 (checkConc := true)
        if cm.verifySummary.total != 2 || cm.verifySummary.neConv != 1 || cm.verifySummary.neAct != 1 then
          throw s!"{tgt.name}/no-fuse-int8-exp: expected 2 tasks (1 neConv + 1 neAct), got {repr cm.verifySummary}"
      -- compileOnnx --quantize int8/int4/pal4 --strict-verified on Conv -> Gelu => 1 NE task!
      for fmt in #[QuantFormat.int8, .int4, .pal 4] do
        checks := checks.push fun () => do
          let co ← compileOnnx model { target := tgt, quantize := some fmt }
          let info ← validateHwx co.compiled.hwx
          let summary ← verifyHwxTasksSummary co.compiled.hwx info (requireKnownTask := true)
          if summary.total != 1 || summary.neConv != 1 || summary.neAct != 0 then
            throw s!"{tgt.name}/onnx-quant-{fmt.name}-gelu: expected 1 fused neConv task, got {repr summary}"
    runChecks parallel checks
  )),

  -- 5. Structural HWX tamper tests for quantized/palettized fused LUT (verifyHwx + Machine.runProgram)
  (fun () => checkOk "v2-strict phase-b negative tamper: relu+lut, wrong chunk size, bad LUT header/reserved, mismatched chunk LUT, bad pal neScale rejected" (do
    -- Base 1: int8 + gelu (Cin=4, Cout=32 -> multiple active chunks / replicated chunks on H16/H17)
    let qI8 := mkLutIntSpec .int8 32 4 1 1 (Array.replicate 32 0x3800) 0 none 131
    let gI8 := mkQuantLutConvGraph .h17 (mkTy 4 4 4) (mkTy 32 4 4) 1 1 #[0, 0, 0, 0] qI8 none (.lut .gelu)
    let (_, _, cmI8) ← checkStrictMultiE2E "tamper-base-int8-gelu" gI8 501 (checkRun := false)
    -- Base 2: pal4 + exp
    let qP4 := mkLutPalSpec 4 32 4 1 1 137
    let gP4 := mkQuantLutConvGraph .h17 (mkTy 4 4 4) (mkTy 32 4 4) 1 1 #[0, 0, 0, 0] qP4 none (.lut .exp)
    let (_, _, cmP4) ← checkStrictMultiE2E "tamper-base-pal4-exp" gP4 503 (checkRun := false)
    let some kSecI8 := cmI8.info.kernelSection | throw "missing kernelSection on int8+gelu"

    -- 5a. relu=1 && lut=1 rejected by verifyHwx AND Machine.runProgram
    let fOpI8 ← findM5aTaskRegOffset cmI8.hwx cmI8.info 0 regNeOp
    let origOpI8 ← readU32LE cmI8.hwx fOpI8
    let hwxReluLut ← putU32LE cmI8.hwx fOpI8 (origOpI8 ||| ((1 : UInt32) <<< 16))
    verifyTamperedFails "qlut-tamper-relu-and-lut" "neOp cannot enable both relu (bit 16) and lut (bit 17)" hwxReluLut
    let inSurf4 := #[surfaceOf { c := 4, h := 4, w := 4 } (mkTensor { c := 4, h := 4, w := 4 } 501)]
    let infoReluLut ← validateHwx hwxReluLut
    expectErrorContains "qlut-tamper-machine-relu-and-lut" "cannot enable both relu and fused LUT"
      (Machine.runProgram hwxReluLut infoReluLut inSurf4)

    -- 5b. Wrong quantized+LUT chunk size (shrinking chunk 0 size register by 64B) rejected
    let fSz0 ← findM5aTaskRegOffset cmI8.hwx cmI8.info 0 (regChunkSize 0)
    let origSz0 ← readU32LE cmI8.hwx fSz0
    let hwxBadSz ← putU32LE cmI8.hwx fSz0 (origSz0 - 64)
    verifyTamperedFails "qlut-tamper-wrong-chunk-size" "quantized size" hwxBadSz

    -- 5c. Corrupted LUT reserved words 44..45 (byte offset 0x58 in chunk 0 of __KERN_0) rejected by verifyHwx & Machine
    let fOff0 ← findM5aTaskRegOffset cmI8.hwx cmI8.info 0 (regChunkOffset 0)
    let cOff0 := (← readU32LE cmI8.hwx fOff0).toNat
    let lutBaseI8 := kSecI8.offset.toNat + cOff0
    let hwxBadLutRes ← putU32LE cmI8.hwx (lutBaseI8 + 0x58) 0xdeadbeef
    verifyTamperedFails "qlut-tamper-lut-reserved" "reserved" hwxBadLutRes
    let infoBadLutRes ← validateHwx hwxBadLutRes
    expectErrorContains "qlut-tamper-machine-lut-reserved" "reserved"
      (Machine.runProgram hwxBadLutRes infoBadLutRes inSurf4)

    -- 5d. Mismatched 128B LUT across active/replicated chunks (modify a valid y-entry in chunk 1 only)
    let fOff1 ← findM5aTaskRegOffset cmI8.hwx cmI8.info 0 (regChunkOffset 1)
    let cOff1 := (← readU32LE cmI8.hwx fOff1).toNat
    let lut1Base := kSecI8.offset.toNat + cOff1
    -- Flip bit 0 of y[0] (offset 0x10) in chunk 1: still a valid finite fp16 LUT, but differs from chunk 0!
    let origY0 ← readU32LE cmI8.hwx (lut1Base + 0x10)
    let hwxMismatchLut ← putU32LE cmI8.hwx (lut1Base + 0x10) (origY0 ^^^ 0x0001)
    let infoMismatch ← validateHwx hwxMismatchLut
    expectErrorContains "qlut-tamper-machine-chunk-lut-mismatch" "differs from earlier group"
      (Machine.runProgram hwxMismatchLut infoMismatch inSurf4)

    -- 5e. Invalid neScale on palette+LUT: NaN, Inf, non-zero pexp, and -0.0 (both Verify and Machine reject non-normed -0.0)
    let hwxPalInf ← patchReg cmP4.hwx cmP4.info 0 regNeScale 0x00007c00
    verifyTamperedFails "qlut-tamper-pal-scale-inf" "must be finite normalized fp16 for palette weights with fused LUT" hwxPalInf
    let hwxPalNan ← patchReg cmP4.hwx cmP4.info 0 regNeScale 0x00007e00
    verifyTamperedFails "qlut-tamper-pal-scale-nan" "must be finite normalized fp16 for palette weights with fused LUT" hwxPalNan
    let hwxPalPexp ← patchReg cmP4.hwx cmP4.info 0 regNeScale 0x00013dc5
    verifyTamperedFails "qlut-tamper-pal-scale-pexp" "neScale pexp (1) must be 0 for palette weights" hwxPalPexp
    let hwxPalNegZero ← patchReg cmP4.hwx cmP4.info 0 regNeScale 0x00008000
    verifyTamperedFails "qlut-tamper-pal-scale-negzero" "must be finite normalized fp16 for palette weights with fused LUT" hwxPalNegZero
    let infoPalNegZero ← validateHwx hwxPalNegZero
    expectErrorContains "qlut-tamper-machine-pal-scale-negzero" "is not finite normalized fp16"
      (Machine.runProgram hwxPalNegZero infoPalNegZero inSurf4)
    pure ()
  ))
]

end VerifiedTests
