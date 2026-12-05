module

public import Test.Harness
import Test.V2StrictVerified.Common
import Vane.Spec.MachineMicroOp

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
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp


/-!
# Strict Verified Reduction Tests (`peReduce`, `neChannelReduce`, Global Pool, Softmax/LN/RMSNorm)
-/

namespace V2StrictVerifiedTests

private def checkReductionInvExactness : Except String Unit := do
  -- 10a. `invF32Exact n` matches `F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))` bit-for-bit
  let checkInvF32 (n : Nat) : Except String Unit := do
    let got := invF32Exact n
    let some want := (F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))).toOption
      | throw s!"invF32Exact {n}: Float reciprocal not finite"
    if got != want then
      throw s!"invF32Exact {n}: got {repr got}, want {repr want}"
  for n in [1:2049] do
    checkInvF32 n
  for k in [:49] do
    let p := 2 ^ k
    checkInvF32 p
    if p > 1 then checkInvF32 (p - 1)
    if k < 48 then
      checkInvF32 (p + 1)
      checkInvF32 (3 * p)
  -- 10b. `invF16 n` matches `floatToF16CanonicalZero (1.0 / Float.ofNat n)` and is finite-norm for all 1 <= n <= 16384
  for n in [1:16385] do
    let got := invF16 n
    let want := floatToF16CanonicalZero (1.0 / Float.ofNat n)
    if got != want then
      throw s!"invF16 {n}: got {toHex got.toNat}, want {toHex want.toNat}"
    if !neIsFiniteNorm got then
      throw s!"invF16 {n}: expected neIsFiniteNorm=true, got {toHex got.toNat}"
  pure ()

private def mkReduceGraph (tgt : Target) (op : ReduceOp) (axes : Array Nat)
    (c h w : Nat) (eps : UInt16 := 0) (keepDims : Bool := true) : SSAGraph CoreOp :=
  let rc := axes.contains 1
  let rh := axes.contains 2
  let rw := axes.contains 3
  let oc := if rc then 1 else c
  let oh := if rh then 1 else h
  let ow := if rw then 1 else w
  {
    target := tgt
    inputs := #[(0, "x", mkTy c h w)]
    nodes := #[{
      name := s!"red_{op.name}"
      op := .reduce op axes keepDims eps
      inputs := #[0]
      outputs := #[(1, mkTy oc oh ow)]
    }]
    outputs := #[1]
  }

private def checkVerifiedReductionsPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let all10Ops : Array (String × ReduceOp × UInt16) := #[
    ("sum",                .sum,             0x0000),
    ("mean",               .mean,            0x0000),
    ("max",                .max,             0x0000),
    ("min",                .min,             0x0000),
    ("l1",                 .l1,              0x0000),
    ("sumSquare",          .sumSquare,       0x0000),
    ("l2",                 .l2,              0x0000),
    ("invSum",             .invSum,          0x0000),
    ("rsqrtSumSquare_e0",  .rsqrtSumSquare,  0x0000),
    ("rsqrtSumSquare_e1",  .rsqrtSumSquare,  0x1c00),
    ("rsqrtMeanSquare_e0", .rsqrtMeanSquare, 0x0000),
    ("rsqrtMeanSquare_e1", .rsqrtMeanSquare, 0x1c00)
  ]
  for tgt in #[Target.h16, Target.h17] do
    -- All 10 ReduceOps (incl. eps=0 & eps>0) on native `.peReduce`
    for (tag, op, eps) in all10Ops do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[3] 4 3 8 eps
        let _ ← checkStrictE2E s!"{tgt.name}/pe-reduce/{tag}" g (1001 + eps.toNat)
        pure ()

    -- All 7 non-empty axis subsets + all 5 `peReduceAxes` cases (C=1 vs C>1, C>H vs C<=H)
    let axisCases : Array (String × Array Nat × Nat × Nat × Nat) := #[
      ("ax-w-c1",         #[3],       1, 4, 8),
      ("ax-w-cgt1",       #[3],       4, 3, 8),
      ("ax-h-w1",         #[2],       4, 5, 1),
      ("ax-c-w1",         #[1],       5, 4, 1),
      ("ax-c-wgt1",       #[1],       6, 3, 8),
      ("ax-hw",           #[2, 3],    4, 5, 8),
      ("ax-cw",           #[1, 3],    4, 5, 8),
      ("ax-ch-w1-cgth",   #[1, 2],    6, 4, 1),
      ("ax-ch-w1-cleh",   #[1, 2],    3, 5, 1),
      ("ax-chw-cgth",     #[1, 2, 3], 6, 4, 8),
      ("ax-chw-cleh",     #[1, 2, 3], 3, 5, 8),
      ("ax-chw-ceqh",     #[1, 2, 3], 4, 4, 8)
    ]
    for (tag, axes, c, h, w) in axisCases do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt .mean axes c h w
        let _ ← checkStrictE2E s!"{tgt.name}/axes/{tag}" g (1100 + c * 7 + h * 3 + w)
        pure ()

    -- Native `.neChannelReduce` (`W > 1`): max, min, sum, mean (including C=1 edge)
    for (tag, op) in #[("max", ReduceOp.max), ("min", ReduceOp.min), ("sum", ReduceOp.sum), ("mean", ReduceOp.mean)] do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[1] 6 4 8
        let _ ← checkStrictE2E s!"{tgt.name}/ne-chan-reduce/{tag}" g 1201
        pure ()
    checks := checks.push fun () => do
      let g := mkReduceGraph tgt .mean #[1] 1 3 8
      let _ ← checkStrictE2E s!"{tgt.name}/ne-chan-reduce/c1-mean" g 1202
      pure ()

    -- Composite C-axis reductions on `W > 1` (2-4 stage synthetic ValueId expansion)
    let compositeCases : Array (String × ReduceOp × UInt16) := #[
      ("rsqrtMeanSquare_e0", .rsqrtMeanSquare, 0x0000),
      ("rsqrtMeanSquare_e1", .rsqrtMeanSquare, 0x1c00),
      ("rsqrtSumSquare_e0",  .rsqrtSumSquare,  0x0000),
      ("rsqrtSumSquare_e1",  .rsqrtSumSquare,  0x1c00),
      ("sumSquare",          .sumSquare,       0x0000),
      ("l2",                 .l2,              0x0000),
      ("invSum",             .invSum,          0x0000)
    ]
    for (tag, op, eps) in compositeCases do
      checks := checks.push fun () => do
        let g := mkReduceGraph tgt op #[1] 6 3 8 eps
        let _ ← checkStrictE2E s!"{tgt.name}/composite-c-wgt1/{tag}" g (1301 + eps.toNat)
        pure ()

    -- GlobalAveragePool & GlobalMaxPool (`7x7`, exercising `.peReduceGlobal` in `CoreOp.pool`)
    for (tag, pKind) in #[("global-avg-7x7", PoolKind.avg), ("global-max-7x7", PoolKind.max)] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 7 7)]
          nodes := #[{
            name := tag
            op := .pool pKind 7 7 1 1 (.custom 0 0 0 0) true
            inputs := #[0]
            outputs := #[(1, mkTy 4 1 1)]
          }]
          outputs := #[1]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" g 1401
        pure ()

  -- ONNX GlobalAveragePool (`7x7`) and MaxPool (`7x7` global) through `compileOnnx { strictVerified := true }`
  for (opName, tag, attrs) in #[
      ("GlobalAveragePool", "onnx-gap-7x7", #[]),
      ("MaxPool", "onnx-gmp-7x7", #[pbAttrInts "kernel_shape" #[7, 7]])] do
    checks := checks.push fun () => do
      let gOnnx := pbGraph tag #[pbVI "x" #[1, 4, 7, 7]] #[pbVI "y" #[1, 4, 1, 1]] #[]
        #[pbNode opName "gp" #["x"] #["y"] attrs]
      let m ← parseOnnx (pbWrapModel 17 gOnnx)
      let co ← compileOnnx m { target := .h16, strictVerified := true }
      if hCore : MultiCoreDagGraph co.lowered.coreGraph then
        let env ← mkCoreEnv co.lowered.coreGraph 1405
        let some [yCore] := evalGraphOutputsMemo co.lowered.coreGraph env
          | throw s!"{tag}: evalGraphOutputsMemo failed"
        let some inSurfs := multiCoreInputSurfaces co.lowered.coreGraph hCore env
          | throw s!"{tag}: multiCoreInputSurfaces failed"
        let outSurfs ← Machine.runProgram co.compiled.hwx co.compiled.info inSurfs
        let some outSpec := (multiCoreDagOuts co.lowered.coreGraph hCore)[0]?
          | throw s!"{tag}: missing output spec"
        let d := outSpec.dims
        if hsh : yCore.shape = [1, d.c, d.h, d.w] then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let got := elem d outSurfs[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
                  let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩⟩
                  if got != some want then
                    throw s!"{tag}: mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
        else throw s!"{tag}: shape mismatch"
      else throw s!"{tag}: coreGraph failed MultiCoreDagGraph"
      pure ()

  runChecks parallel checks

private def checkVerifiedReductionsHighOpsAndDags (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- HighOp `softmax` (axis=3 [W>1], axis=1 [W>1], axis=1 [W=1])
    let smCases : Array (String × Int × Nat × Nat × Nat) := #[
      ("softmax-ax3-w8", 3, 4, 3, 8),
      ("softmax-ax1-w8", 1, 4, 3, 8),
      ("softmax-ax1-w1", 1, 6, 4, 1)
    ]
    for (tag, ax, c, h, w) in smCases do
      checks := checks.push fun () => do
        let gHi : SSAGraph HighOp := {
          target := tgt
          inputs := #[(0, "x", mkTy c h w)]
          nodes := #[{ name := "sm", op := .softmax ax false, inputs := #[0], outputs := #[(1, mkTy c h w)] }]
          outputs := #[1]
        }
        let (gCore, _) ← decomposeGraph gHi
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" gCore 1501 (checkUnmemo := false)
        pure ()

    -- HighOp `layerNorm` (axis=3 [W>1] without/with runtime scale+bias, axis=1 [W=1, H=1])
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 8)]
        nodes := #[{ name := "ln", op := .layerNorm 3 1e-3 false false, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] }]
        outputs := #[1]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax3-w8-noscale" gCore 1511 (checkUnmemo := false)
      pure ()
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 8), (1, "sc", mkTy 1 1 8), (2, "b", mkTy 1 1 8)]
        nodes := #[{ name := "ln", op := .layerNorm 3 1e-3 true true, inputs := #[0, 1, 2], outputs := #[(3, mkTy 4 3 8)] }]
        outputs := #[3]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax3-w8-rt-scale-bias" gCore 1512 (checkUnmemo := false)
      pure ()
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 1)]
        nodes := #[{ name := "ln", op := .layerNorm 1 1e-3 false false, inputs := #[0], outputs := #[(1, mkTy 8 1 1)] }]
        outputs := #[1]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/layernorm-ax1-w1" gCore 1513 (checkUnmemo := false)
      pure ()

    -- HighOp `rmsNorm` (axis=3 [W>1], axis=1 [W=1 native], axis=1 [W>1 composite!])
    let rmsCases : Array (String × Int × Nat × Nat × Nat) := #[
      ("rmsnorm-ax3-w8", 3, 4, 3, 8),
      ("rmsnorm-ax1-w1", 1, 6, 4, 1),
      ("rmsnorm-ax1-w8-composite", 1, 6, 3, 8)
    ]
    for (tag, ax, c, h, w) in rmsCases do
      checks := checks.push fun () => do
        let gHi : SSAGraph HighOp := {
          target := tgt
          inputs := #[(0, "x", mkTy c h w)]
          nodes := #[{ name := "rms", op := .rmsNorm ax 1e-3 false, inputs := #[0], outputs := #[(1, mkTy c h w)] }]
          outputs := #[1]
        }
        let (gCore, _) ← decomposeGraph gHi
        let _ ← checkStrictE2E s!"{tgt.name}/{tag}" gCore 1521 (checkUnmemo := false)
        pure ()

    -- Multi-task L2 (`.auto`) & DRAM (`.dram`) DAGs involving `.peReduce` and `.neChannelReduce`
    for (pTag, pMode) in #[("l2-auto", EdgePlacementMode.auto), ("dram", EdgePlacementMode.dram)] do
      checks := checks.push fun () => do
        let gDagPe : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
            { name := "r", op := .reduce .mean #[3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 3 1)] },
            { name := "b", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 3 8)] },
            { name := "o", op := .lut .relu, inputs := #[3], outputs := #[(4, mkTy 4 3 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-pe-reduce/{pTag}" gDagPe 1601 .off true #[] pMode 2 true true
        -- Multi-row (`sH = 3 > 1`) L2/DMA PE reduce (`#[2, 3]`) verifies `k = 9, m = 0` on L2 source
        let gDagPeHw : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
            { name := "r", op := .reduce .mean #[2, 3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 1 1)] },
            { name := "b", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 3 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-pe-reduce-hw/{pTag}" gDagPeHw 1602 .off true #[] pMode 2 true true
        pure ()

      checks := checks.push fun () => do
        let gDagNe : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 3 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 6 * 1) 1605)),
              inputs := #[], outputs := #[(1, { shape := #[6, 6, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 6 3 8)] },
            { name := "r", op := .reduce .sum #[1] true 0, inputs := #[2], outputs := #[(3, mkTy 1 3 8)] },
            { name := "m", op := .elemBinary .mul, inputs := #[2, 3], outputs := #[(4, mkTy 6 3 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/dag-ne-chan-reduce/{pTag}" gDagNe 1606 .off true #[] pMode 2 true true
        pure ()

  runChecks parallel checks


private def checkVerifiedReductionsNegativeAndTamper : Except String Unit := do
  -- Fail-closed rejections under strictVerified=true
  expectStrictRejected "reject-ne-mean-c16385" (mkReduceGraph .h16 .mean #[1] 16385 1 2)
  expectStrictRejected "reject-keepdims-false" (mkReduceGraph .h16 .sum #[3] 4 3 8 0 false)
  expectStrictRejected "reject-h-reduce-wgt1" (mkReduceGraph .h16 .sum #[2] 4 3 8)
  expectStrictRejected "reject-l1-c-wgt1" (mkReduceGraph .h16 .l1 #[1] 4 3 8)
  expectStrictRejected "reject-neg-eps" (mkReduceGraph .h16 .rsqrtMeanSquare #[3] 4 3 8 0xbc00)
  -- PE reduce multi-pass `sC > 384` hardware SRAM limit
  expectStrictRejected "reject-pe-multipass-sc385-sh2" (mkReduceGraph .h16 .sum #[2, 3] 385 2 8)
  expectStrictRejected "reject-pe-multipass-sc385-w520" (mkReduceGraph .h16 .sum #[3] 385 1 520)
  -- Positive boundary checks: single-pass `sC = 385, sH = 1, W = 512` and multi-pass `sC = 384`
  let _ ← checkStrictMultiE2E "allow-pe-singlepass-sc385-w512"
    (mkReduceGraph .h16 .sum #[3] 385 1 512) 1707 (checkRun := false)
  let _ ← checkStrictMultiE2E "allow-pe-multipass-sc384-sh2"
    (mkReduceGraph .h16 .sum #[2, 3] 384 2 8) 1708 (checkRun := false)

  -- Direct HWX tamper tests on reduction registers
  -- Setup 1: PE reduce `.mean` (`[1, 4, 3, 8]` `#[3]`, DMA mode with `sN = 3 > 1`)
  let (anePeMean, _, cmPeMean) ← checkStrictMultiE2E "tamper-setup-pe-mean"
    (mkReduceGraph .h16 .mean #[3] 4 3 8) 1701 (checkRun := false)
  let dPeMean : TensorDims := { c := 4, h := 3, w := 8 }
  let inSurfPeMean : Surface UInt16 := surfaceOf dPeMean (mkTensor dPeMean 1701)

  -- Tamper A: `regPeOp` on `.peReduce .mean` (change reducer 0 -> 2)
  let peOpOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regPeOp
  let badPeOpHwx ← putU32LE cmPeMean.hwx peOpOff 2
  let badPeOpInfo ← validateHwx badPeOpHwx
  expectErrorContains "tamper-pe-reduce-regPeOp" "PE reduce"
    (validateMultiDagHwx anePeMean badPeOpHwx badPeOpInfo true)

  -- Tamper B: `regPeRedScale` on `.peReduce .mean` (patch scale to 1.0f = 0x3f800000)
  let peScOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regPeRedScale
  let badPeScHwx ← putU32LE cmPeMean.hwx peScOff 0x3f800000
  let badPeScInfo ← validateHwx badPeScHwx
  expectErrorContains "tamper-pe-reduce-regPeRedScale" "PE reduce kind mismatch"
    (validateMultiDagHwx anePeMean badPeScHwx badPeScInfo true)

  -- Tamper B2/B3: non-positive `regPeRedScale` (`0x00000000` and `-1.0f = 0xbf800000`)
  for (lbl, badVal) in #[("zero", (0x00000000 : UInt32)), ("neg", (0xbf800000 : UInt32))] do
    let hwxBad ← putU32LE cmPeMean.hwx peScOff badVal
    let infoBad ← validateHwx hwxBad
    expectErrorContains s!"tamper-pe-reduce-regPeRedScale-{lbl}-validateDag" "non-positive peRedScale"
      (validateMultiDagHwx anePeMean hwxBad infoBad true)
    expectErrorContains s!"tamper-pe-reduce-regPeRedScale-{lbl}-runProgram" "non-positive peRedScale"
      (Machine.runProgram hwxBad infoBad #[inSurfPeMean])

  -- Tamper C: `regSrc1DmaNStride` on `.peReduce .mean` (`sN = 3 > 1` in DMA mode)
  let nStrOff ← findRegFileOffset cmPeMean.hwx cmPeMean.info regSrc1DmaNStride
  let badNStrHwx ← putU32LE cmPeMean.hwx nStrOff 128
  let badNStrInfo ← validateHwx badNStrHwx
  expectErrorContains "tamper-pe-reduce-regSrc1DmaNStride" "source port"
    (validateMultiDagHwx anePeMean badNStrHwx badNStrInfo true)

  -- Setup 2: PE reduce `.rsqrtMeanSquare` with `eps = 0x1c00`
  let (anePeEps, _, cmPeEps) ← checkStrictMultiE2E "tamper-setup-pe-eps"
    (mkReduceGraph .h16 .rsqrtMeanSquare #[3] 4 3 8 0x1c00) 1702 (checkRun := false)
  let inSurfPeEps : Surface UInt16 := surfaceOf dPeMean (mkTensor dPeMean 1702)
  -- Tamper D: `regPeEps` (patch eps to 1.0f = 0x3f800000)
  let peEpsOff ← findRegFileOffset cmPeEps.hwx cmPeEps.info regPeEps
  let badPeEpsHwx ← putU32LE cmPeEps.hwx peEpsOff 0x3f800000
  let badPeEpsInfo ← validateHwx badPeEpsHwx
  expectErrorContains "tamper-pe-reduce-regPeEps" "PE reduce kind mismatch"
    (validateMultiDagHwx anePeEps badPeEpsHwx badPeEpsInfo true)
  -- Tamper D2: negative `regPeEps` (`-1.0f = 0xbf800000`)
  let negPeEpsHwx ← putU32LE cmPeEps.hwx peEpsOff 0xbf800000
  let negPeEpsInfo ← validateHwx negPeEpsHwx
  expectErrorContains "tamper-pe-reduce-regPeEps-neg-validateDag" "negative peEps"
    (validateMultiDagHwx anePeEps negPeEpsHwx negPeEpsInfo true)
  expectErrorContains "tamper-pe-reduce-regPeEps-neg-runProgram" "negative peEps"
    (Machine.runProgram negPeEpsHwx negPeEpsInfo #[inSurfPeEps])

  -- Setup 3: PE reduce `.max`
  let (anePeMax, _, cmPeMax) ← checkStrictMultiE2E "tamper-setup-pe-max"
    (mkReduceGraph .h16 .max #[3] 4 3 8) 1703 (checkRun := false)
  -- Tamper E: `regCmpFlags` on `.peReduce .max` (flip max flag 0x4 -> min flag 0xc)
  let peCmpOff ← findRegFileOffset cmPeMax.hwx cmPeMax.info regCmpFlags
  let badPeCmpHwx ← putU32LE cmPeMax.hwx peCmpOff cmpFlagMinValue
  let badPeCmpInfo ← validateHwx badPeCmpHwx
  expectErrorContains "tamper-pe-reduce-regCmpFlags" "cmpFlags"
    (validateMultiDagHwx anePeMax badPeCmpHwx badPeCmpInfo true)

  -- Setup 4: PE reduce all-axes `[1, 4, 3, 8]` `#[1, 2, 3]` (`sD = 3 > 1` in DMA mode)
  let (anePeAll, _, cmPeAll) ← checkStrictMultiE2E "tamper-setup-pe-all"
    (mkReduceGraph .h16 .sum #[1, 2, 3] 4 3 8) 1704 (checkRun := false)
  -- Tamper F: `regSrc1DmaDStride` (`sD = 3 > 1`)
  let dStrOff ← findRegFileOffset cmPeAll.hwx cmPeAll.info regSrc1DmaDStride
  let badDStrHwx ← putU32LE cmPeAll.hwx dStrOff 128
  let badDStrInfo ← validateHwx badDStrHwx
  expectErrorContains "tamper-pe-reduce-regSrc1DmaDStride" "source port"
    (validateMultiDagHwx anePeAll badDStrHwx badDStrInfo true)

  -- Setup 5: NE channel reduce `.max` (`[1, 6, 3, 8]` `#[1]`)
  let (aneNeMax, _, cmNeMax) ← checkStrictMultiE2E "tamper-setup-ne-max"
    (mkReduceGraph .h16 .max #[1] 6 3 8) 1705 (checkRun := false)
  -- Tamper G: `regCmpFlags` on `.neChannelReduce .max` (flip 0x4 -> 0xc)
  let neCmpOff ← findRegFileOffset cmNeMax.hwx cmNeMax.info regCmpFlags
  let badNeCmpHwx ← putU32LE cmNeMax.hwx neCmpOff cmpFlagMinValue
  let badNeCmpInfo ← validateHwx badNeCmpHwx
  expectErrorContains "tamper-ne-chan-reduce-regCmpFlags" "cmpFlags"
    (validateMultiDagHwx aneNeMax badNeCmpHwx badNeCmpInfo true)

  -- Setup 6: NE channel reduce `.mean` (`[1, 6, 3, 8]` `#[1]`)
  let (aneNeMean, _, cmNeMean) ← checkStrictMultiE2E "tamper-setup-ne-mean"
    (mkReduceGraph .h16 .mean #[1] 6 3 8) 1706 (checkRun := false)
  let dNeMean : TensorDims := { c := 6, h := 3, w := 8 }
  let inSurfNeMean : Surface UInt16 := surfaceOf dNeMean (mkTensor dNeMean 1706)
  -- Tamper H: `regNeOp` on `.neChannelReduce .mean` (flip sum/mean op -> max op)
  let neOpOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regNeOp
  let badNeOpHwx ← putU32LE cmNeMean.hwx neOpOff nePoolMaxOpValue
  let badNeOpInfo ← validateHwx badNeOpHwx
  expectErrorContains "tamper-ne-chan-reduce-regNeOp" "NE channel reduce"
    (validateMultiDagHwx aneNeMean badNeOpHwx badNeOpInfo true)

  -- Tamper I: `regNeScale` on `.neChannelReduce .mean` (patch invF16 6 -> 1.0 = 0x3c00)
  let neScOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regNeScale
  let badNeScHwx ← putU32LE cmNeMean.hwx neScOff 0x3c00
  let badNeScInfo ← validateHwx badNeScHwx
  expectErrorContains "tamper-ne-chan-reduce-regNeScale" "NE channel reduce kind mismatch"
    (validateMultiDagHwx aneNeMean badNeScHwx badNeScInfo true)

  -- Tamper I2: `regTargetCfg` on `.neChannelReduce .mean` tampered to `0`
  let neTgtOff ← findRegFileOffset cmNeMean.hwx cmNeMean.info regTargetCfg
  let badNeTgtHwx ← putU32LE cmNeMean.hwx neTgtOff 0
  let badNeTgtInfo ← validateHwx badNeTgtHwx
  expectErrorContains "tamper-ne-chan-reduce-regTargetCfg-validateDag" "targetCfg"
    (validateMultiDagHwx aneNeMean badNeTgtHwx badNeTgtInfo true)
  expectErrorContains "tamper-ne-chan-reduce-regTargetCfg-runProgram" "targetCfg"
    (Machine.runProgram badNeTgtHwx badNeTgtInfo #[inSurfNeMean])

  -- Tamper J: `regPeTile` with `k=5, m=1` (`0x15`) on compiled strict-verified PE reduce task
  let peTileOff ← findRegFileOffset cmPeAll.hwx cmPeAll.info regPeTile
  let badPeTileHwx ← putU32LE cmPeAll.hwx peTileOff 0x15
  let badPeTileInfo ← validateHwx badPeTileHwx
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-validateDag" "peTile m=1 != 0"
    (validateMultiDagHwx anePeAll badPeTileHwx badPeTileInfo true)
  let dPeAll : TensorDims := { c := 4, h := 3, w := 8 }
  let inSurfPeAll : Surface UInt16 := surfaceOf dPeAll (mkTensor dPeAll 1704)
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-runProgram" "peTile m=1 != 0"
    (Machine.runProgram badPeTileHwx badPeTileInfo #[inSurfPeAll])
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-runProgramConcurrent" "peTile m=1 != 0"
    (runProgramConcurrent badPeTileHwx badPeTileInfo #[inSurfPeAll] (seqTrace 1))
  let badPeTileText ← readSlice badPeTileHwx badPeTileInfo.textSection.offset.toNat badPeTileInfo.textSection.size.toNat
  let badPeTileTasks ← decodeTaskStream badPeTileInfo.target badPeTileText
  let some badPeTileTask := badPeTileTasks[0]?
    | throw "tamper-pe-reduce-regPeTile-m1: missing task 0"
  expectErrorContains "tamper-pe-reduce-regPeTile-m1-decodePeReduceOp" "peTile m=1 != 0"
    (decodePeReduceOp badPeTileInfo badPeTileTask.writes)

  -- Tamper K: `regPeTile` with `k=4, m=0` (`0x04`) out of range 5..9
  let badPeTileKHwx ← putU32LE cmPeAll.hwx peTileOff 0x04
  let badPeTileKInfo ← validateHwx badPeTileKHwx
  expectErrorContains "tamper-pe-reduce-regPeTile-k4-validateDag" "peTile k=4 out of range 5..9"
    (validateMultiDagHwx anePeAll badPeTileKHwx badPeTileKInfo true)
  expectErrorContains "tamper-pe-reduce-regPeTile-k4-runProgram" "peTile k=4 out of range 5..9"
    (Machine.runProgram badPeTileKHwx badPeTileKInfo #[inSurfPeAll])

  -- Tamper L: PE reduce DMA staging strides (`regSrc1ChanStride`, `regSrc1RowBytesA`, `regSrc1RowBytesB`)
  for (lbl, regAddr, needle, badVal) in #[
      ("src1ChanStride", regSrc1ChanStride, "src1ChanStride", (32 : UInt32)),
      ("src1RowBytesA", regSrc1RowBytesA, "src1RowBytesA", (32 : UInt32)),
      ("src1RowBytesB", regSrc1RowBytesB, "src1RowBytesB", (64 : UInt32))] do
    let off ← findRegFileOffset cmPeAll.hwx cmPeAll.info regAddr
    let badHwx ← putU32LE cmPeAll.hwx off badVal
    let badInfo ← validateHwx badHwx
    expectErrorContains s!"tamper-pe-reduce-{lbl}-validateDag" needle
      (validateMultiDagHwx anePeAll badHwx badInfo true)
    expectErrorContains s!"tamper-pe-reduce-{lbl}-runProgram" needle
      (Machine.runProgram badHwx badInfo #[inSurfPeAll])

  -- Tamper M: PE reduce multi-tile `W > 2^k` with `TH > 1` (`mkReduceGraph .h16 .sum #[2, 3] 1 2 520`)
  let (anePeW520, _, cmPeW520) ← checkStrictMultiE2E "pe-reduce-w520-e2e"
    (mkReduceGraph .h16 .sum #[2, 3] 1 2 520) 1709 (checkRun := true)
  let thOff520 ← findRegFileOffset cmPeW520.hwx cmPeW520.info regTH
  let origTh520 ← readU32LE cmPeW520.hwx thOff520
  if origTh520 != 1 then
    throw s!"pe-reduce-w520-e2e: expected compiled TH=1 for W=520, got {origTh520}"
  let badTh520Hwx ← putU32LE cmPeW520.hwx thOff520 2
  let badTh520Info ← validateHwx badTh520Hwx
  let dPeW520 : TensorDims := { c := 1, h := 2, w := 520 }
  let inSurfPeW520 : Surface UInt16 := surfaceOf dPeW520 (mkTensor dPeW520 1709)
  expectErrorContains "tamper-pe-reduce-w520-th2-validateDag" "multi-tile W=520"
    (validateMultiDagHwx anePeW520 badTh520Hwx badTh520Info true)
  expectErrorContains "tamper-pe-reduce-w520-th2-runProgram" "multi-tile W=520"
    (Machine.runProgram badTh520Hwx badTh520Info #[inSurfPeW520])
  expectErrorContains "tamper-pe-reduce-w520-th2-runProgramConcurrent" "multi-tile W=520"
    (runProgramConcurrent badTh520Hwx badTh520Info #[inSurfPeW520] (seqTrace 1))
  let badTh520Text ← readSlice badTh520Hwx badTh520Info.textSection.offset.toNat badTh520Info.textSection.size.toNat
  let badTh520Tasks ← decodeTaskStream badTh520Info.target badTh520Text
  let some badTh520Task := badTh520Tasks[0]?
    | throw "tamper-pe-reduce-w520-th2: missing task 0"
  expectErrorContains "tamper-pe-reduce-w520-th2-decodePeReduceOp" "multi-tile W=520"
    (decodePeReduceOp badTh520Info badTh520Task.writes)

  -- Unit check: `Machine.decodePeReduceTile` rejects multi-pass `sC = 385, sH = 2`
  let peAllText ← readSlice cmPeAll.hwx cmPeAll.info.textSection.offset.toNat cmPeAll.info.textSection.size.toNat
  let peAllTasks ← decodeTaskStream cmPeAll.info.target peAllText
  let some peAllTask := peAllTasks[0]?
    | throw "unit-decodePeReduceTile-sc385: missing task 0"
  expectErrorContains "unit-decodePeReduceTile-sc385" "multi-pass sC=385 > 384"
    (Machine.decodePeReduceTile peAllTask.writes 385 2 1 8 1)

  -- Tamper N: Multi-task tamper tests at `taskId = 1` (`abs -> peReduce` and `abs -> neChannelReduce`)
  let gAbsPe : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 8)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
      { name := "r", op := .reduce .mean #[3] true 0, inputs := #[1], outputs := #[(2, mkTy 4 3 1)] }
    ]
    outputs := #[2]
  }
  let (aneAbsPe, _, cmAbsPe) ← checkStrictMultiE2E "tamper-setup-dag-abs-pe" gAbsPe 1710 (checkRun := false)
  let t1PeOpOff ← findRegFileOffsetAt cmAbsPe.hwx cmAbsPe.info 1 regPeOp
  let badT1PeOpHwx ← putU32LE cmAbsPe.hwx t1PeOpOff 2
  let badT1PeOpInfo ← validateHwx badT1PeOpHwx
  expectErrorContains "tamper-task1-pe-reduce-regPeOp" "PE reduce"
    (validateMultiDagHwx aneAbsPe badT1PeOpHwx badT1PeOpInfo true)

  let gAbsNe : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 6 3 8)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 6 3 8)] },
      { name := "r", op := .reduce .mean #[1] true 0, inputs := #[1], outputs := #[(2, mkTy 1 3 8)] }
    ]
    outputs := #[2]
  }
  let (aneAbsNe, _, cmAbsNe) ← checkStrictMultiE2E "tamper-setup-dag-abs-ne" gAbsNe 1711 (checkRun := false)
  let t1NeScOff ← findRegFileOffsetAt cmAbsNe.hwx cmAbsNe.info 1 regNeScale
  let badT1NeScHwx ← putU32LE cmAbsNe.hwx t1NeScOff 0x3c00
  let badT1NeScInfo ← validateHwx badT1NeScHwx
  expectErrorContains "tamper-task1-ne-chan-reduce-regNeScale" "NE channel reduce kind mismatch"
    (validateMultiDagHwx aneAbsNe badT1NeScHwx badT1NeScInfo true)

  -- Positive & negative unit checks for `choosePeReduceTilingForL2`
  let axHw := peReduceAxes 4 8 false true
  let planL2 ← choosePeReduceTilingForL2 .h16 8 axHw true false []
  if planL2.k != 9 || min (9 - planL2.k) (Vane.Tiling.ceilLog2 planL2.tileHeight) != 0 then
    throw s!"choosePeReduceTilingForL2 (srcIsL2): expected k=9 and m=0, got k={planL2.k}, th={planL2.tileHeight}"
  let planL2W520 ← choosePeReduceTilingForL2 .h16 520 axHw true false []
  if planL2W520.tileHeight != 1 then
    throw s!"choosePeReduceTilingForL2 (srcIsL2, W=520): expected th=1, got th={planL2W520.tileHeight}"
  let planDmaW520 ← choosePeReduceTilingForL2 .h16 520 axHw false false []
  if planDmaW520.tileHeight != 1 then
    throw s!"choosePeReduceTilingForL2 (DMA, W=520): expected th=1, got th={planDmaW520.tileHeight}"
  let axSc385 := peReduceAxes 385 2 false true
  expectErrorContains "choosePeReduceTilingForL2-l2-sc385-sh2" "sC=385 > 384"
    (choosePeReduceTilingForL2 .h16 8 axSc385 true false [])
  expectErrorContains "choosePeReduceTilingForL2-dma-sc385-sh2" "no legal"
    (choosePeReduceTilingForL2 .h16 8 axSc385 false false [])
  let axDmaFall := peReduceAxes 128 8 false true
  let planDmaFall ← choosePeReduceTilingForL2 .h16 512 axDmaFall false false
    [{ base := 0, bytes := l2CapacityBytes - 131072 }]
  if !(planDmaFall.k < 9 && planDmaFall.tileHeight == 1 &&
       min (9 - planDmaFall.k) (Vane.Tiling.ceilLog2 planDmaFall.tileHeight) == 0) then
    throw s!"choosePeReduceTilingForL2 (DMA k<9 fallback): expected k<9, th=1, m=0, got k={planDmaFall.k}, th={planDmaFall.tileHeight}"
  pure ()


public def reduceStrictTasks (parallel : Bool := true) : Array (Unit → TestResult) := Id.run do
  let mut tasks : Array (Unit → TestResult) := #[]
  -- 10. Verified Reductions (Part B2): exactness of invF32Exact & invF16, all 10 ReduceOps, all 7 axes,
  --     neChannelReduce, composite C-axis reductions (W>1), GlobalAveragePool/GlobalMaxPool (7x7),
  --     HighOp softmax/layerNorm/rmsNorm (W=1 & W>1), multi-task L2/DRAM DAGs, fail-closed rejections, & HWX tamper tests
  tasks := tasks.push (fun () => checkOk "v2-strict reductions: invF32Exact (1..2048 & up to 2^48) and invF16 (1..16384) exactness vs Float"
    checkReductionInvExactness)
  tasks := tasks.push (fun () => checkOk "v2-strict reductions positive: all 10 ReduceOps, all 7 axes (all 5 peReduceAxes cases), neChannelReduce, composite C-axis (W>1), and GlobalAvg/MaxPool (7x7) bit-exact on H16 & H17"
    (checkVerifiedReductionsPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict reductions HighOp & DAGs: softmax, layerNorm, rmsNorm (W=1 & W>1), and multi-task L2/DRAM reduction DAGs bit-exact on H16 & H17"
    (checkVerifiedReductionsHighOpsAndDags parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict reductions negative & tamper: fail-closed rejections and direct HWX tamper tests (regPeOp, regPeRedScale, regPeEps, regCmpFlags, regNeOp, regNeScale, regSrc1DmaDStride/NStride)"
    checkVerifiedReductionsNegativeAndTamper)


  return tasks

end V2StrictVerifiedTests
