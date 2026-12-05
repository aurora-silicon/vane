module

public import Test.Harness
import Vane.IR.Pipeline
import Test.V2StrictVerified.Common
import Vane.Backend.LayoutSelect
import Vane.Backend.ValidateStripDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine


/-!
# Strict Verified LUT, M1 Fusion Regression, & Real-Silicon Edge-Case Tests
-/

namespace V2StrictVerifiedTests

private def checkM1FusionRegression : Except String Unit := do
  -- Helper: verify compiled ONNX program runs bit-exact vs its lowered `coreGraph` under `coreFp16Sem`
  let verifyCompiledExact (label : String) (gCore : SSAGraph CoreOp) (hwx : ByteArray) (info : HwxInfo) (seed : Nat) : Except String Unit := do
    if hCore : MultiCoreDagGraph gCore then
      let env ← mkCoreEnv gCore seed
      let some [yCore] := evalGraphOutputsMemo gCore env
        | throw s!"{label}: evalGraphOutputsMemo failed"
      let some inSurfs := multiCoreInputSurfaces gCore hCore env
        | throw s!"{label}: multiCoreInputSurfaces failed"
      let outSurfs ← Machine.runProgram hwx info inSurfs
      let some outSpec := (multiCoreDagOuts gCore hCore)[0]?
        | throw s!"{label}: missing output spec"
      let d := outSpec.dims
      if hsh : yCore.shape = [1, d.c, d.h, d.w] then
        for ch in [:d.c] do
          for r in [:d.h] do
            for col in [:d.w] do
              if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                let got := elem d outSurfs[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
                let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩⟩
                if got != some want then
                  throw s!"{label}: mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
      else
        throw s!"{label}: shape mismatch"
    else
      throw s!"{label}: coreGraph failed MultiCoreDagGraph"

  -- 7a. ONNX `x * Sigmoid(x)`: `--strict-verified` enables L1 fusion by default (matching post-fusion
  --     `coreFp16Sem` 0-ULP), while `--no-fuse` keeps it unfused (matching unfused `coreFp16Sem` 0-ULP)
  let gOnnxSilu := pbGraph "onnx_xsigmoid"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[]
    #[pbNode "Sigmoid" "sig" #["x"] #["s"],
      pbNode "Mul" "mul" #["x", "s"] #["y"]]
  let mSilu ← parseOnnx (pbWrapModel 17 gOnnxSilu)
  let lrSiluV1 ← lowerOnnx mSilu { target := .h16, strictVerified := false }
  if lrSiluV1.coreGraph.nodes.size != 1 then
    throw s!"7a non-strict expected 1 fused silu node, got {lrSiluV1.coreGraph.nodes.size}"
  let coSiluStrict ← compileOnnx mSilu { target := .h16, strictVerified := true }
  if coSiluStrict.lowered.coreGraph.nodes.size != 1 || coSiluStrict.compiled.taskCount != 1 then
    throw s!"7a strict compileOnnx expected 1 fused silu node & 1 task, got nodes={coSiluStrict.lowered.coreGraph.nodes.size}, tasks={coSiluStrict.compiled.taskCount}"
  verifyCompiledExact "7a-strict-fused-silu" coSiluStrict.lowered.coreGraph coSiluStrict.compiled.hwx coSiluStrict.compiled.info 911
  let coSiluNoFuse ← compileOnnx mSilu { target := .h16, strictVerified := true, noFuse := true }
  if coSiluNoFuse.lowered.coreGraph.nodes.size != 2 || coSiluNoFuse.lowered.summary.fusedActCount != 0 || coSiluNoFuse.compiled.taskCount != 2 then
    throw s!"7a strict+noFuse expected 2 unfused nodes & 2 tasks, got nodes={coSiluNoFuse.lowered.coreGraph.nodes.size}, fusedAct={coSiluNoFuse.lowered.summary.fusedActCount}, tasks={coSiluNoFuse.compiled.taskCount}"
  verifyCompiledExact "7a-strict-nofuse-xsigmoid" coSiluNoFuse.lowered.coreGraph coSiluNoFuse.compiled.hwx coSiluNoFuse.compiled.info 911

  -- 7b. ONNX `Conv(x, w, b) -> Pow(-0.5)` (`rsqrt(0)`) & `Conv(x, w, b) -> HardSigmoid(0.2, 0.0)`:
  --     `--strict-verified` enables L1 fusion by default (matching post-fusion `coreFp16Sem` 0-ULP),
  --     while `--no-fuse` keeps them unfused (matching unfused `coreFp16Sem` 0-ULP)
  let wConv := Array.replicate (4 * 4 * 1 * 1) 0.25
  let bConv := #[0.1, -0.2, 0.3, 0.05]
  let gOnnxConvRsqrt := pbGraph "onnx_conv_rsqrt"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv,
      pbF32Tensor "exp" #[] #[-0.5]]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "Pow" "rsqrt0" #["c0", "exp"] #["y"]]
  let mConvRsqrt ← parseOnnx (pbWrapModel 17 gOnnxConvRsqrt)
  let coCrStrict ← compileOnnx mConvRsqrt { target := .h16, strictVerified := true }
  if coCrStrict.lowered.summary.fusedActCount != 1 || coCrStrict.compiled.taskCount != 1 then
    throw s!"7b strict compileOnnx conv+bias->rsqrt expected fusedActCount=1 & 1 task, got fusedAct={coCrStrict.lowered.summary.fusedActCount}, tasks={coCrStrict.compiled.taskCount}"
  verifyCompiledExact "7b-strict-fused-conv-rsqrt" coCrStrict.lowered.coreGraph coCrStrict.compiled.hwx coCrStrict.compiled.info 912
  let coCrNoFuse ← compileOnnx mConvRsqrt { target := .h16, strictVerified := true, noFuse := true }
  if coCrNoFuse.lowered.summary.fusedActCount != 0 || coCrNoFuse.compiled.taskCount != 2 then
    throw s!"7b strict+noFuse conv+bias->rsqrt expected fusedActCount=0 & 2 tasks, got fusedAct={coCrNoFuse.lowered.summary.fusedActCount}, tasks={coCrNoFuse.compiled.taskCount}"
  verifyCompiledExact "7b-strict-nofuse-conv-rsqrt" coCrNoFuse.lowered.coreGraph coCrNoFuse.compiled.hwx coCrNoFuse.compiled.info 912

  let gOnnxConvHs := pbGraph "onnx_conv_hardsigmoid"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "HardSigmoid" "hs0" #["c0"] #["y"] #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.0]]
  let mConvHs ← parseOnnx (pbWrapModel 17 gOnnxConvHs)
  let coHsStrict ← compileOnnx mConvHs { target := .h16, strictVerified := true }
  if coHsStrict.lowered.summary.fusedActCount != 1 || coHsStrict.compiled.taskCount != 1 then
    throw s!"7b strict compileOnnx conv+bias->hardsigmoid expected fusedActCount=1 & 1 task, got fusedAct={coHsStrict.lowered.summary.fusedActCount}, tasks={coHsStrict.compiled.taskCount}"
  verifyCompiledExact "7b-strict-fused-conv-hardsigmoid" coHsStrict.lowered.coreGraph coHsStrict.compiled.hwx coHsStrict.compiled.info 913
  let coHsNoFuse ← compileOnnx mConvHs { target := .h16, strictVerified := true, noFuse := true }
  if coHsNoFuse.lowered.summary.fusedActCount != 0 || coHsNoFuse.compiled.taskCount != 2 then
    throw s!"7b strict+noFuse conv+bias->hardsigmoid expected fusedActCount=0 & 2 tasks, got fusedAct={coHsNoFuse.lowered.summary.fusedActCount}, tasks={coHsNoFuse.compiled.taskCount}"
  verifyCompiledExact "7b-strict-nofuse-conv-hardsigmoid" coHsNoFuse.lowered.coreGraph coHsNoFuse.compiled.hwx coHsNoFuse.compiled.info 913

  -- 7c. HighOp `Conv(x, w, b) -> rsqrt(1e-3)` via `runStandardPipeline` with `enableFusion := true`
  --     (default under `--strict-verified`, matching post-fusion `coreFp16Sem` 0-ULP) vs
  --     `enableFusion := false` (`--no-fuse`, keeping unfused `coreFp16Sem` 0-ULP)
  let gHiConvRsqrt1e3 : SSAGraph HighOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "w", op := .core (.const (.fp16 (mkF16Bytes (4 * 4 * 1) 912))),
        inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
      { name := "b", op := .core (.const (.fp16 (mkF16Bytes 4 913))),
        inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
      { name := "c", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
        inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] },
      { name := "r", op := .core (.lut (.lut (.rsqrt 1e-3))),
        inputs := #[3], outputs := #[(4, mkTy 4 4 8)] }
    ]
    outputs := #[4]
  }
  let pipeFused ← runStandardPipeline gHiConvRsqrt1e3 { enableFusion := true }
  if pipeFused.stats.fusedActCount != 1 then
    throw s!"7c enableFusion=true expected fusedActCount=1, got {pipeFused.stats.fusedActCount}"
  let (_, _, cmFused) ← checkStrictMultiE2E "7c-fused-conv-rsqrt-1e-3" pipeFused.coreGraph 914
  if cmFused.verifySummary.total != 1 then
    throw s!"7c strict fused conv+bias->rsqrt(1e-3) expected 1 task, got {cmFused.verifySummary.total}"
  let pipeUnfused ← runStandardPipeline gHiConvRsqrt1e3 { enableFusion := false }
  if pipeUnfused.stats.fusedActCount != 0 then
    throw s!"7c enableFusion=false expected fusedActCount=0, got {pipeUnfused.stats.fusedActCount}"
  let (_, _, cmUnfused) ← checkStrictMultiE2E "7c-unfused-conv-rsqrt-1e-3" pipeUnfused.coreGraph 914
  if cmUnfused.verifySummary.total != 2 then
    throw s!"7c strict unfused conv+bias->rsqrt(1e-3) expected 2 tasks, got {cmUnfused.verifySummary.total}"
  pure ()

private def checkRealSiliconFixes : Except String Unit := do
  -- 8a. Standalone vs fused conv `scaled_tanh(1.0, 1e-6)` on edge inputs including `0x7c00..0x7fff`
  let lpSt ← buildLutTable (.scaledTanh 1.0 1e-6)
  let tblSt ← decodeLutBytes lpSt.bytes 0
  let sa7c00 := tblSt.eval lpSt.preScaleBits none 0x7c00 false
  let sa7c01 := tblSt.eval lpSt.preScaleBits none 0x7c01 false
  let sa7fff := tblSt.eval lpSt.preScaleBits none 0x7fff false
  let fc7c00 := tblSt.eval lpSt.preScaleBits none 0x7c00 true
  let fc7c01 := tblSt.eval lpSt.preScaleBits none 0x7c01 true
  let fc7fff := tblSt.eval lpSt.preScaleBits none 0x7fff true
  let fcFc00 := tblSt.eval lpSt.preScaleBits none 0xfc00 true
  let fcFfff := tblSt.eval lpSt.preScaleBits none 0xffff true
  if !(f16IsFinite sa7c00 && f16IsFinite sa7c01 && f16IsFinite sa7fff &&
       f16Ord sa7c00 < f16Ord 0x3c00 && sa7c00 != sa7fff) then
    throw s!"8a standalone scaled_tanh(1,1e-6) exp=31 raw preScale failed: 7c00->{toHex sa7c00.toNat}, 7c01->{toHex sa7c01.toNat}, 7fff->{toHex sa7fff.toNat}"
  if fc7c00 != 0x3c00 || fc7c01 != 0x3c00 || fc7fff != 0x3c00 ||
     fcFc00 != 0xbc00 || fcFfff != 0xbc00 then
    throw s!"8a fused conv scaled_tanh(1,1e-6) sticky +/-Inf failed: +Inf->{toHex fc7c00.toNat}, 7fff->{toHex fc7fff.toNat}, -Inf->{toHex fcFc00.toNat}"
  let edgeWords : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x3c00, 0xbc00, 0x7bff, 0xfbff,
    0x7c00, 0x7c01, 0x7dff, 0x7e00, 0x7fff, 0xfc00, 0xfc01, 0xffff
  ]
  let gSaSt : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[{ name := "st", op := .lut (.lut (.scaledTanh 1.0 1e-6)), inputs := #[0], outputs := #[(1, mkTy 2 2 4)] }]
    outputs := #[1]
  }
  let aneSaSt ← lowerCoreToAne gSaSt { strictVerified := true }
  let (_, cmSaSt) ← compileAneProgram aneSaSt .off true true
  let dEdge : TensorDims := { c := 2, h := 2, w := 4 }
  let tEdge : Tensor UInt16 dEdge := fun ch r col =>
    edgeWords.getD (ch.val * 8 + r.val * 4 + col.val) 0x0000
  let outSaSt ← Machine.runProgram cmSaSt.hwx cmSaSt.info #[surfaceOf dEdge tEdge]
  for ch in [:2] do
    for r in [:2] do
      for col in [:4] do
        if hc : ch < 2 ∧ r < 2 ∧ col < 4 then
          let u := tEdge ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let got := elem dEdge outSaSt[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let want := tblSt.eval lpSt.preScaleBits none u false
          if got != some want then
            throw s!"8a standalone HWX scaled_tanh(1,1e-6) mismatch on {toHex u.toNat}: got={repr got}, want={toHex want.toNat}"
  let wBig := Vane.Graph.u16ArrayToBytes #[0x7bff, 0x7bff, 0x7bff, 0x7bff]
  let gFcSt : SSAGraph CoreOp := {
    target := .h17
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[
      { name := "w", op := .const (.fp16 wBig), inputs := #[], outputs := #[(1, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
      { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.scaledTanh 1.0 1e-6)),
        inputs := #[0, 1], outputs := #[(2, mkTy 2 2 4)] }
    ]
    outputs := #[2]
  }
  let _ ← checkStrictE2E "8a-fused-conv-scaled-tanh-1e-6" gFcSt 921

  -- 8b. `rsqrt(1e-5)` (subnormal shift `0x00a8`): standalone and fused conv on H16 & H17
  let lpR5 ← buildLutTable (.rsqrt 1e-5)
  if lpR5.inputShiftBits != some 0x00a8 then
    throw s!"8b rsqrt(1e-5) expected inputShiftBits = some 0x00a8, got {repr lpR5.inputShiftBits}"
  for tgt in #[Target.h16, Target.h17] do
    let gR5Sa : SSAGraph CoreOp := {
      target := tgt
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r5", op := .lut (.lut (.rsqrt 1e-5)), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let _ ← checkStrictE2E s!"8b-{tgt.name}-standalone-rsqrt-1e-5" gR5Sa 922
    for hasBias in #[true, false] do
      let mut nodes : Array (IRNode CoreOp) := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 923)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] }
      ]
      if hasBias then
        nodes := nodes.push
          { name := "b", op := .const (.fp16 (mkF16Bytes 4 924)),
            inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] }
        nodes := nodes.push
          { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-5)),
            inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      else
        nodes := nodes.push
          { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.rsqrt 1e-5)),
            inputs := #[0, 1], outputs := #[(3, mkTy 4 4 8)] }
      let gR5Fc : SSAGraph CoreOp := {
        target := tgt, inputs := #[(0, "x", mkTy 4 4 8)], nodes := nodes, outputs := #[3]
      }
      let _ ← checkStrictE2E s!"8b-{tgt.name}-fused-rsqrt-1e-5-bias={hasBias}" gR5Fc 925

  -- 8c. `sym == 0x80` sign override semantics
  let tbl80 : LutTable := {
    lo := 0xfc00, hi := 0x7c00, outLo := 0xbc00, outHi := 0x3c00,
    ys := Array.replicate 33 0xbc00,
    ls := 0x0000, li := 0xbc00, rs := 0x0000, ri := 0xbc00,
    k := 0x0040, mode := 0x0081
  }
  if tbl80.eval 0x3c00 none 0x0000 false != 0xbc00 then
    throw s!"8c sym=0x80 x=+0 failed: got {toHex (tbl80.eval 0x3c00 none 0x0000 false).toNat}"
  if tbl80.eval 0x3c00 none 0x8000 false != 0xbc00 then
    throw s!"8c sym=0x80 x=-0 failed: got {toHex (tbl80.eval 0x3c00 none 0x8000 false).toNat}"
  if tbl80.eval 0x3c00 none 0x3c00 false != 0xbc00 then
    throw s!"8c sym=0x80 x=+1 res=-1 failed: got {toHex (tbl80.eval 0x3c00 none 0x3c00 false).toNat}"
  if tbl80.eval 0x3c00 none 0xbc00 false != 0x3c00 then
    throw s!"8c sym=0x80 x=-1 res=-1 failed: got {toHex (tbl80.eval 0x3c00 none 0xbc00 false).toNat}"
  let tbl80Pos : LutTable := {
    lo := 0xfc00, hi := 0x7c00, outLo := 0x3800, outHi := 0x3800,
    ys := Array.replicate 33 0x3800,
    ls := 0x0000, li := 0x3800, rs := 0x0000, ri := 0x3800,
    k := 0x0040, mode := 0x0081
  }
  if tbl80Pos.eval 0x3c00 none 0x0000 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=+0 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x0000 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0x8000 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=-0 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x8000 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0x3c00 false != 0xb800 then
    throw s!"8c sym=0x80 pos x=+1 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0x3c00 false).toNat}"
  if tbl80Pos.eval 0x3c00 none 0xbc00 false != 0x3800 then
    throw s!"8c sym=0x80 pos x=-1 failed: got {toHex (tbl80Pos.eval 0x3c00 none 0xbc00 false).toNat}"

  -- 8d. `decodeLutBytes` rejects negative `lo` on `base ∈ {0x05 (sqrt), 0x06 (rsqrt), 0x09 (log2)}`
  for (tag, lspec) in #[("sqrt", LutSpec.sqrt), ("rsqrt", LutSpec.rsqrt 0.0), ("log2", LutSpec.log2)] do
    let lp ← buildLutTable lspec
    let badBytes ← putU16LE lp.bytes 0 0xbc00
    expectErrorContains s!"8d-neg-lo-{tag}" "requires lo >= 0" (decodeLutBytes badBytes 0)

private def checkGeneralLutTableSanity : Except String Unit := do
  let checkLutOp (tag : String) (spec : LutSpec) (xs : Array Float) (ref : Float → Float)
      (absTol relTol : Float) : Except String Unit := do
    let lp ← buildLutTable spec
    let tbl ← decodeLutBytes lp.bytes 0
    if tbl.ys.size != 33 then
      throw s!"{tag}: expected 33 LUT samples, got {tbl.ys.size}"
    for x in xs do
      let u := floatToF16CanonicalZero x
      let xF := f16ToFloat u
      let gotBits := tbl.eval lp.preScaleBits lp.inputShiftBits u false
      let got := f16ToFloat gotBits
      let want := ref xF
      let err := Float.abs (got - want)
      let lim := max absTol (relTol * Float.abs want)
      if err > lim || got.isNaN then
        throw s!"{tag} at x={xF} ({toHex u.toNat}): got={got} ({toHex gotBits.toNat}), want={want}, err={err} > lim={lim}"
  let stdGrid : Array Float := #[-4.0, -2.5, -1.5, -0.75, -0.25, 0.0, 0.25, 0.75, 1.5, 2.5, 4.0]
  let posGrid : Array Float := #[0.0625, 0.25, 0.5, 1.0, 2.0, 4.0, 16.0, 64.0]
  let nzGrid : Array Float := #[-8.0, -2.0, -0.5, -0.25, 0.25, 0.5, 2.0, 8.0]
  checkLutOp "leaky_relu" (.leakyRelu 0.01) stdGrid (fun x => if x < 0.0 then 0.01 * x else x) 0.01 0.02
  checkLutOp "hard_sigmoid_0.5" (.hardSigmoid 0.2 0.5) stdGrid (fun x => max 0.0 (min 1.0 (0.2 * x + 0.5))) 0.01 0.02
  checkLutOp "hard_sigmoid_0.0" (.hardSigmoid 0.2 0.0) stdGrid (fun x => max 0.0 (min 1.0 (0.2 * x))) 0.01 0.02
  checkLutOp "elu" (.elu 1.0) stdGrid (fun x => if x >= 0.0 then x else Float.exp x - 1.0) 0.02 0.02
  checkLutOp "tanh" .tanh stdGrid Float.tanh 0.02 0.02
  checkLutOp "scaled_tanh_pos" (.scaledTanh 1.7159 0.6667) stdGrid (fun x => 1.7159 * Float.tanh (0.6667 * x)) 0.03 0.02
  checkLutOp "scaled_tanh_neg" (.scaledTanh (-1.5) 0.5) stdGrid (fun x => -1.5 * Float.tanh (0.5 * x)) 0.03 0.02
  let erfPts : Array (Float × Float) := #[
    (-2.0, -0.995322), (-1.0, -0.842701), (-0.5, -0.520500), (0.0, 0.0),
    (0.5, 0.520500), (1.0, 0.842701), (2.0, 0.995322)
  ]
  let lpErf ← buildLutTable .erf
  let tblErf ← decodeLutBytes lpErf.bytes 0
  for (x, want) in erfPts do
    let u := floatToF16CanonicalZero x
    let got := f16ToFloat (tblErf.eval lpErf.preScaleBits lpErf.inputShiftBits u false)
    if Float.abs (got - want) > 0.02 then
      throw s!"erf at x={x}: got={got}, want={want}"
  checkLutOp "sigmoid" .sigmoid stdGrid (fun x => 1.0 / (1.0 + Float.exp (-x))) 0.02 0.02
  let geluPts : Array (Float × Float) := #[
    (-2.0, -0.045500), (-1.0, -0.158655), (-0.5, -0.154269), (0.0, 0.0),
    (0.5, 0.345731), (1.0, 0.841345), (2.0, 1.954500)
  ]
  let lpGelu ← buildLutTable .gelu
  let tblGelu ← decodeLutBytes lpGelu.bytes 0
  for (x, want) in geluPts do
    let u := floatToF16CanonicalZero x
    let got := f16ToFloat (tblGelu.eval lpGelu.preScaleBits lpGelu.inputShiftBits u false)
    if Float.abs (got - want) > 0.02 then
      throw s!"gelu at x={x}: got={got}, want={want}"
  checkLutOp "silu" .silu stdGrid (fun x => x / (1.0 + Float.exp (-x))) 0.02 0.02
  checkLutOp "exp2" .exp2 #[-4.0, -2.0, -0.5, 0.0, 0.5, 2.0, 4.0] (fun x => Float.pow 2.0 x) 0.02 0.02
  checkLutOp "exp" .exp #[-4.0, -2.0, -0.5, 0.0, 0.5, 2.0, 4.0] Float.exp 0.02 0.03
  checkLutOp "sqrt" .sqrt (#[0.0] ++ posGrid) Float.sqrt 0.02 0.02
  checkLutOp "rsqrt_0" (.rsqrt 0.0) posGrid (fun x => 1.0 / Float.sqrt x) 0.02 0.02
  checkLutOp "rsqrt_1e-3" (.rsqrt 1e-3) (#[0.0] ++ posGrid) (fun x => 1.0 / Float.sqrt (x + 1e-3)) 0.5 0.03
  checkLutOp "inverse" .inverse nzGrid (fun x => 1.0 / x) 0.02 0.02
  checkLutOp "log2" .log2 posGrid (fun x => Float.log x / Float.log 2.0) 0.02 0.02


public def lutStrictTasks (parallel : Bool := true) : Array (Unit → TestResult) := Id.run do
  let mut tasks : Array (Unit → TestResult) := #[]
  -- 6. General NE LUT tests under strictVerified=true: all 25 standalone ops, fused neConv + LUT,
  --    DAG/H-strip/W-strip/multi-output with smooth LUTs, and 10 direct HWX tamper rejections
  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT standalone: all 25 NeActSpec ops (incl. shifted hard_sigmoid & rsqrt(1e-3)) bit-exact on H16 & H17" (do
    let all25Ops : Array (String × NeActSpec) := #[
      ("copy",               .copy),
      ("relu",               .relu),
      ("relu6",              .lut .relu6),
      ("clip",               .lut (.clip (-2.5) 3.5)),
      ("leaky_relu",         .lut (.leakyRelu 0.01)),
      ("abs",                .lut .abs),
      ("sign",               .lut .sign),
      ("threshold",          .lut (.threshold (-1.5))),
      ("thresholded_relu",   .lut (.thresholdedRelu 1.0)),
      ("hard_sigmoid_0.5",   .lut (.hardSigmoid 0.2 0.5)),
      ("hard_sigmoid_0.0",   .lut (.hardSigmoid 0.2 0.0)),
      ("clamp_max",          .lut (.clampMax (-1.0))),
      ("clamp_min",          .lut (.clampMin 1.5)),
      ("elu",                .lut (.elu 1.0)),
      ("tanh",               .lut .tanh),
      ("scaled_tanh",        .lut (.scaledTanh 1.7159 0.6667)),
      ("erf",                .lut .erf),
      ("sigmoid",            .lut .sigmoid),
      ("gelu",               .lut .gelu),
      ("silu",               .lut .silu),
      ("exp2",               .lut .exp2),
      ("exp",                .lut .exp),
      ("sqrt",               .lut .sqrt),
      ("rsqrt_0",            .lut (.rsqrt 0.0)),
      ("rsqrt_1e-3",         .lut (.rsqrt 1e-3)),
      ("inverse",            .lut .inverse),
      ("log2",               .lut .log2)
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (tag, spec) in all25Ops do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy 4 4 8)]
            nodes := #[{ name := "act", op := .lut spec, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/standalone-lut/{tag}" g 17
          pure ()
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT fused neConv: 1x1 dense (bias & no-bias), Cout=1 scalarBias, 3x3 dense/dw, and SOK Cout=640 bit-exact on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let fusedActs : Array (String × LutSpec) := #[
      ("silu",        .silu),
      ("gelu",        .gelu),
      ("tanh",        .tanh),
      ("sigmoid",     .sigmoid),
      ("exp",         .exp),
      ("scaled_tanh", .scaledTanh 1.7159 0.6667),
      ("rsqrt_1e-3",  .rsqrt 1e-3)
    ]
    for tgt in #[Target.h16, Target.h17] do
      -- 6a. 1x1 dense with and without bias across smooth, pre-scaled, and shifted LUTs
      for (tag, lspec) in fusedActs do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 1) 701)),
                inputs := #[], outputs := #[(1, { shape := #[6, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 6 702)),
                  inputs := #[], outputs := #[(2, { shape := #[6], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 6 4 8)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 6 4 8)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 4 8)]
              nodes := nodes
              outputs := #[3]
            }
            let _ ← checkStrictE2E s!"{tgt.name}/fused-1x1/{tag}/bias={hasBias}" g 703
            pure ()

      -- 6b. Cout=1 scalarBias with sqrt & rsqrt(1e-3) (with and without bias)
      for (tag, lspec) in #[("sqrt", LutSpec.sqrt), ("rsqrt_1e-3", LutSpec.rsqrt 1e-3)] do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (1 * 4 * 1) 711)),
                inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 1 712)),
                  inputs := #[], outputs := #[(2, { shape := #[1], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 1 4 8)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 1 4 8)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 4 8)]
              nodes := nodes
              outputs := #[3]
            }
            let _ ← checkStrictE2E s!"{tgt.name}/fused-cout1/{tag}/bias={hasBias}" g 713
            pure ()

      -- 6c. 3x3 dense with tanh & 3x3 depthwise with silu
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 6 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 9) 721)),
              inputs := #[], outputs := #[(1, { shape := #[6, 4, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 6 722)),
              inputs := #[], outputs := #[(2, { shape := #[6], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true (.lut .tanh),
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 6 6 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/fused-3x3-dense-tanh" g 723
        pure ()

      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 6 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 1 * 9) 724)),
              inputs := #[], outputs := #[(1, { shape := #[8, 1, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 8 725)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 8 true (.lut .silu),
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 6 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/fused-3x3-dw-silu" g 726
        pure ()

      -- 6d. SOK wide Cout=640 with silu and rsqrt(1e-3), both with and without bias
      for (tag, lspec) in #[("silu", LutSpec.silu), ("rsqrt_1e-3", LutSpec.rsqrt 1e-3)] do
        for hasBias in #[true, false] do
          checks := checks.push fun () => do
            let mut nodes : Array (IRNode CoreOp) := #[
              { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 4 * 1) 731)),
                inputs := #[], outputs := #[(1, { shape := #[640, 4, 1, 1], dtype := .fp16 })] }
            ]
            if hasBias then
              nodes := nodes.push
                { name := "b", op := .const (.fp16 (mkF16Bytes 640 732)),
                  inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] }
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut lspec),
                  inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 2 4)] }
            else
              nodes := nodes.push
                { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut lspec),
                  inputs := #[0, 1], outputs := #[(3, mkTy 640 2 4)] }
            let g : SSAGraph CoreOp := {
              target := tgt
              inputs := #[(0, "x", mkTy 4 2 4)]
              nodes := nodes
              outputs := #[3]
            }
            let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-640/{tag}/bias={hasBias}" g 733
            if cm.verifySummary.total < 2 then
              throw s!"{tgt.name}/sok-640/{tag}/bias={hasBias}: expected SOK split (>= 2 tasks), got {cm.verifySummary.total}"
            pure ()
    runChecks parallel checks
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict general NE LUT DAG + H-strip + W-strip + multi-output + 10 direct HWX tamper tests" (do
    -- 6e. Multi-output DAG + H-strip with smooth & shifted LUTs (silu, gelu, sigmoid, rsqrt(1e-3))
    let gSmoothDag : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 8 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 741)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 742)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true (.lut .silu),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 8 8)] },
        { name := "g", op := .lut (.lut .gelu), inputs := #[3], outputs := #[(4, mkTy 4 8 8)] },
        { name := "s", op := .lut (.lut .sigmoid), inputs := #[3], outputs := #[(5, mkTy 4 8 8)] },
        { name := "r", op := .lut (.lut (.rsqrt 1e-3)), inputs := #[4], outputs := #[(6, mkTy 4 8 8)] }
      ]
      outputs := #[5, 6]
    }
    let _ ← checkStrictMultiE2E "smooth-dag-unstripped" gSmoothDag 743 .off false
    let (aneSmoothH, aneOutSmoothH, cmSmoothH) ← checkStrictMultiE2E "smooth-dag-hstrip" gSmoothDag 744 (.fixed 4) false
    if aneOutSmoothH.stripAxis != 2 || aneOutSmoothH.stripCount <= 1 then
      throw s!"smooth-dag-hstrip: expected H-strip (axis=2, count>1), got axis={aneOutSmoothH.stripAxis}, count={aneOutSmoothH.stripCount}"

    -- 6f. W-strip with smooth & shifted LUTs
    let gSmoothW : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 1 64)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 745)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1], outputs := #[(2, mkTy 4 1 64)] },
        { name := "g", op := .lut (.lut .silu), inputs := #[2], outputs := #[(3, mkTy 4 1 64)] }
      ]
      outputs := #[3]
    }
    let _ ← checkStrictWStripFixed "smooth-wstrip" gSmoothW 32 746

    -- 6g. 7 Direct HWX tamper tests (ValidateNeAct + ValidateDag)
    let gSilu : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut .silu), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneSilu, _, cmSilu) ← checkStrictMultiE2E "tamper-setup-silu" gSilu 750 (checkRun := false)
    let gExp : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut .exp), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneExp, _, cmExp) ← checkStrictMultiE2E "tamper-setup-exp" gExp 751 (checkRun := false)
    let gRsqrtSh : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "a", op := .lut (.lut (.rsqrt 1e-3)), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneRsqrtSh, _, cmRsqrtSh) ← checkStrictMultiE2E "tamper-setup-rsqrt-sh" gRsqrtSh 752 (checkRun := false)

    -- Tamper 1: standalone LUT sample word (word 17 in __KERN_0)
    let some kSecSilu := cmSilu.info.kernelSection | throw "tamper-1: missing __KERN_0"
    let badLutSampleHwx ← putU16LE cmSilu.hwx (kSecSilu.offset.toNat + 2 * 17) 0x4200
    let badLutSampleInfo ← validateHwx badLutSampleHwx
    expectErrorContains "tamper-1-neact-lut-sample" "decoded LUT"
      (validateSingleNeActHwx aneSilu badLutSampleHwx badLutSampleInfo)
    expectErrorContains "tamper-1-dag-lut-sample" "decoded LUT"
      (validateMultiDagHwx aneSilu badLutSampleHwx badLutSampleInfo true)

    -- Tamper 2: standalone regNeScale (on exp which uses non-1.0 pre-LUT scale)
    let expScOff ← findRegFileOffset cmExp.hwx cmExp.info regNeScale
    let badExpScHwx ← putU32LE cmExp.hwx expScOff 0x3c00
    let badExpScInfo ← validateHwx badExpScHwx
    expectErrorContains "tamper-2-neact-nescale" "expected neScale"
      (validateSingleNeActHwx aneExp badExpScHwx badExpScInfo)
    expectErrorContains "tamper-2-dag-nescale" "expected neScale"
      (validateMultiDagHwx aneExp badExpScHwx badExpScInfo true)

    -- Tamper 3: standalone regScalarBias (input shift on rsqrt(1e-3))
    let sbOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regScalarBias
    let badSbHwx ← putU32LE cmRsqrtSh.hwx sbOff 0x3c00
    let badSbInfo ← validateHwx badSbHwx
    expectErrorContains "tamper-3-neact-scalarbias" "expected scalarBias"
      (validateSingleNeActHwx aneRsqrtSh badSbHwx badSbInfo)
    expectErrorContains "tamper-3-dag-scalarbias" "expected scalarBias"
      (validateMultiDagHwx aneRsqrtSh badSbHwx badSbInfo true)

    -- Tamper 4: standalone noShift (flip noShift=0 -> 1 on shifted rsqrt(1e-3))
    let rsqrtOpOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regNeOp
    let wNoShift1 ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 1)]
    let badNoShHwx ← putU32LE cmRsqrtSh.hwx rsqrtOpOff wNoShift1
    let badNoShInfo ← validateHwx badNoShHwx
    expectErrorContains "tamper-4-neact-noshift" "noShift"
      (validateSingleNeActHwx aneRsqrtSh badNoShHwx badNoShInfo)
    expectErrorContains "tamper-4-dag-noshift" "noShift"
      (validateMultiDagHwx aneRsqrtSh badNoShHwx badNoShInfo true)

    -- Setup fused convs for tampers 5, 6, 7
    let gConvExp : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (1 * 4 * 1) 761)),
          inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 1 762)),
          inputs := #[], outputs := #[(2, { shape := #[1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .exp),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 1 4 8)] }
      ]
      outputs := #[3]
    }
    let (aneConvExp, _, cmConvExp) ← checkStrictMultiE2E "tamper-setup-conv-exp" gConvExp 763 (checkRun := false)

    -- Tamper 5: fused conv LUT sample word patched directly via conv kernel descriptor (`regKernelBaseLo/Hi` + active chunk slots)
    let badConvLutHwx ← patchConvTaskLutWord cmConvExp.hwx cmConvExp.info 0 17 0x4200
    let badConvLutInfo ← validateHwx badConvLutHwx
    expectErrorContains "tamper-5-conv-lut-word" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneConvExp badConvLutHwx badConvLutInfo true)

    -- Tamper 6: fused conv regNeScale
    let convScOff ← findRegFileOffset cmConvExp.hwx cmConvExp.info regNeScale
    let badConvScHwx ← putU32LE cmConvExp.hwx convScOff 0x3c00
    let badConvScInfo ← validateHwx badConvScHwx
    expectErrorContains "tamper-6-conv-nescale" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneConvExp badConvScHwx badConvScInfo true)

    -- Tamper 7: tampered shifted conv bias (compile conv+rsqrt(1e-3) with bias A vs bias B, validate A against B's HWX)
    let gConvShA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 771)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 772)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let gConvShB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 771)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 4 779)),
          inputs := #[], outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut (.rsqrt 1e-3)),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let (aneShA, _, _) ← checkStrictMultiE2E "tamper-setup-conv-sh-a" gConvShA 773 (checkRun := false)
    let (_, _, cmShB) ← checkStrictMultiE2E "tamper-setup-conv-sh-b" gConvShB 773 (checkRun := false)
    expectErrorContains "tamper-7-conv-shifted-bias" "decoded NE conv bias mismatch"
      (validateMultiDagHwx aneShA cmShB.hwx cmShB.info true)

    -- Tamper 8: tampered neActShiftEn register (1 -> 0) on shifted standalone LUT (`rsqrt(1e-3)`)
    let seOff ← findRegFileOffset cmRsqrtSh.hwx cmRsqrtSh.info regNeActShiftEn
    let badSeHwx ← putU32LE cmRsqrtSh.hwx seOff 0
    let badSeInfo ← validateHwx badSeHwx
    expectErrorContains "tamper-8-neact-shiften" "neActShiftEn"
      (validateSingleNeActHwx aneRsqrtSh badSeHwx badSeInfo)
    expectErrorContains "tamper-8-dag-shiften" "neActShiftEn"
      (validateMultiDagHwx aneRsqrtSh badSeHwx badSeInfo true)

    -- Tamper 9: tampered general LUT byte inside an H-stripped program (`gSmoothDag`, stripHeight=4)
    let textH ← readSlice cmSmoothH.hwx cmSmoothH.info.textSection.offset.toNat cmSmoothH.info.textSection.size.toNat
    let tasksH ← decodeTaskStream cmSmoothH.info.target textH
    let some kSecH := cmSmoothH.info.kernelSection | throw "tamper-9: missing __KERN_0"
    let mut hLutOff? : Option Nat := none
    for t in tasksH do
      if hLutOff?.isNone then
        if let (some wLo, some wHi) :=
            (t.writes.find? (·.byteAddr == regLutBaseLo), t.writes.find? (·.byteAddr == regLutBaseHi)) then
          hLutOff? := some ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)
    let some hLutOff := hLutOff? | throw "tamper-9: no standalone general LUT task found in H-stripped HWX"
    let curHLutW ← readU16LE cmSmoothH.hwx (kSecH.offset.toNat + hLutOff + 2 * 17)
    let newHLutW : UInt16 := if curHLutW == 0x4200 then 0x4400 else 0x4200
    let badHStripLutHwx ← putU16LE cmSmoothH.hwx (kSecH.offset.toNat + hLutOff + 2 * 17) newHLutW
    let badHStripLutInfo ← validateHwx badHStripLutHwx
    expectErrorContains "tamper-9-hstrip-general-lut" "decoded LUT"
      (validateMultiStripDagHwx aneSmoothH aneOutSmoothH badHStripLutHwx badHStripLutInfo true)

    -- Tamper 10: tampered general LUT byte inside SOK slice 1 (second slice, slice > 0, leaving slice 0 intact)
    let gSokSilu : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 4 * 1) 781)),
          inputs := #[], outputs := #[(1, { shape := #[640, 4, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 640 782)),
          inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .silu),
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 2 4)] }
      ]
      outputs := #[3]
    }
    let (aneSokSilu, _, cmSokSilu) ← checkStrictMultiE2E "tamper-setup-sok-silu" gSokSilu 783 (checkRun := false)
    if cmSokSilu.verifySummary.total < 2 then
      throw s!"tamper-10: expected SOK >= 2 slices, got {cmSokSilu.verifySummary.total}"
    let badSokSlice1Hwx ← patchConvTaskLutWord cmSokSilu.hwx cmSokSilu.info 1 17 0x4200
    let badSokSlice1Info ← validateHwx badSokSlice1Hwx
    expectErrorContains "tamper-10-sok-slice1-lut" "fused LUT or neScale mismatch"
      (validateMultiDagHwx aneSokSilu badSokSlice1Hwx badSokSlice1Info true)
  ))

  -- 7. Regression: `lowerOnnx` / `compileOnnx` with `strictVerified := true` runs full verified L1 fusion (and `noFuse := true` disables it)
  tasks := tasks.push (fun () => checkOk "v2-strict Slice 2 fusion regression: strictVerified=true fuses x*sigmoid(x) and conv+bias->rsqrt/hardsigmoid (and noFuse=true disables fusion)"
    checkM1FusionRegression)

  -- 8. Real-silicon edge-case regression: standalone vs fused conv `scaled_tanh(1.0, 1e-6)` on `0x7c00..0x7fff`,
  --    `rsqrt(1e-5)` subnormal shift `0x00a8`, `sym == 0x80` sign override, and negative `lo` rejection
  tasks := tasks.push (fun () => checkOk "v2-strict real-silicon fixes: scaled_tanh(1,1e-6) raw exp=31 vs fused Inf, rsqrt(1e-5) subnormal shift 0x00a8, sym=0x80 sign override, and decodeLutBytes negative lo guard"
    checkRealSiliconFixes)

  -- 9. `buildLutTable` table sanity & error-bound checks across all 15 `.generalLut` ops vs Float reference math
  tasks := tasks.push (fun () => checkOk "v2-strict M2 regression: buildLutTable sanity & error bounds across all 15 .generalLut ops vs Float reference math"
    checkGeneralLutTableSanity)


  return tasks

end V2StrictVerifiedTests
