module

public import Test.Harness
import Test.Verified.Common
import Vane.IR.Passes.ViewSimplify
import Vane.Backend.LayoutSelect
import Vane.Backend.ValidateWStripDag
import Vane.VerifyChain

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine

/-!
# W-Strip Broadcast & Static Constant Cascade Tests (`ValidateWStripDag`)

Exercises W-strip (`stripAxis = 3`) L2-resident cascades with `[1, C, 1, 1]` / `[1, 1, 1, 1]`
broadcast inputs and bundled static constant surfaces on both H16 and H17:
1. Wide periodic channel-broadcast PE chains (`x + c2 * sin^2(c1 * x)`), verifying 0-ULP
   bit-exact output, `stripAxis = 3`, `stripCount > 1`, `scratchBytes = 0`, and `chainHasWStrip`.
2. Channel-broadcast & scalar runtime graph inputs (both input orders `[W, 1]` and `[1, W]`),
   scalar `[1, 1, 1, 1]` static constants, and full-width `[1, C, 1, W]` non-NaN static constants.
3. Wide `1x1` gated MLP + channelwise broadcast affine (`W = 512..1024`) with `StripMode.auto`.
4. Edge cases: non-dividing tail strips (`W = 65` with `curW = 1` tail, `W = 100` with `curW = 4`),
   `C = 32, 64, 128, 256`, commutative & non-commutative broadcast (`x - b`, `b - x`, `x / b`),
   and safe fallback when W-strip does not apply (`pePool`, `neConv 3x3`, packed runtime inputs).
5. Dedicated negative HWX & validator tamper tests covering every new `ValidateWStripDag` check.
-/

namespace VerifiedTests

private def f16WordsBytes (ws : Array UInt16) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
  for w in ws do
    out := out.push (w &&& 0xff).toUInt8
    out := out.push ((w >>> 8) &&& 0xff).toUInt8
  return out

private def mkNonZeroF16Bytes (count seed : Nat) : ByteArray :=
  let pal : Array UInt16 := #[
    0x3800, 0xb800, 0x3c00, 0xbc00, 0x4000, 0xc000,
    0x3400, 0xb400, 0x3e00, 0xbe00, 0x4200, 0xc200
  ]
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * count)
    for i in [:count] do
      let w := pal.getD ((i * 7 + seed * 5 + 1) % pal.size) 0x3c00
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

/-- Build `y = x + c2 * (sinHalfPi(c1 * x))^2` with `[1, C, 1, 1]` fp16 static constants. -/
private def mkPeriodicBroadcastGraph (tgt : Target) (c w : Nat) (seed : Nat) : SSAGraph CoreOp :=
  let tyFull := mkTy c 1 w
  let tyBcast := mkTy c 1 1
  {
    target := tgt
    inputs := #[(0, "x", tyFull)]
    nodes := #[
      { name := "c1", op := .const (.fp16 (mkNonZeroF16Bytes c seed)),
        inputs := #[], outputs := #[(1, tyBcast)] },
      { name := "c2", op := .const (.fp16 (mkNonZeroF16Bytes c (seed + 13))),
        inputs := #[], outputs := #[(2, tyBcast)] },
      { name := "m1", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, tyFull)] },
      { name := "s1", op := .lut (.lut .sinHalfPi), inputs := #[3], outputs := #[(4, tyFull)] },
      { name := "sq", op := .elemUnary .square, inputs := #[4], outputs := #[(5, tyFull)] },
      { name := "m2", op := .elemBinary .mul, inputs := #[5, 2], outputs := #[(6, tyFull)] },
      { name := "out", op := .elemBinary .add, inputs := #[0, 6], outputs := #[(7, tyFull)] }
    ]
    outputs := #[7]
  }

/-- Build a `1x1` gated MLP + channelwise broadcast affine (`scale * down(silu(gate(x)) * up(x)) + bias`). -/
private def mkGatedMlpAffineGraph (tgt : Target) (c hMlp w : Nat) (seed : Nat) : SSAGraph CoreOp :=
  let tyIn := mkTy c 1 w
  let tyHid := mkTy hMlp 1 w
  let tyBcast := mkTy c 1 1
  {
    target := tgt
    inputs := #[(0, "x", tyIn)]
    nodes := #[
      { name := "w_gate", op := .const (.fp16 (mkF16Bytes (hMlp * c) seed)),
        inputs := #[], outputs := #[(1, { shape := #[hMlp, c, 1, 1], dtype := .fp16 })] },
      { name := "w_up", op := .const (.fp16 (mkF16Bytes (hMlp * c) (seed + 1))),
        inputs := #[], outputs := #[(2, { shape := #[hMlp, c, 1, 1], dtype := .fp16 })] },
      { name := "w_down", op := .const (.fp16 (mkF16Bytes (c * hMlp) (seed + 2))),
        inputs := #[], outputs := #[(3, { shape := #[c, hMlp, 1, 1], dtype := .fp16 })] },
      { name := "gamma", op := .const (.fp16 (mkNonZeroF16Bytes c (seed + 3))),
        inputs := #[], outputs := #[(4, tyBcast)] },
      { name := "beta", op := .const (.fp16 (mkNonZeroF16Bytes c (seed + 4))),
        inputs := #[], outputs := #[(5, tyBcast)] },
      { name := "gate", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
        inputs := #[0, 1], outputs := #[(6, tyHid)] },
      { name := "act", op := .lut (.lut .silu), inputs := #[6], outputs := #[(7, tyHid)] },
      { name := "up", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
        inputs := #[0, 2], outputs := #[(8, tyHid)] },
      { name := "prod", op := .elemBinary .mul, inputs := #[7, 8], outputs := #[(9, tyHid)] },
      { name := "down", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
        inputs := #[9, 3], outputs := #[(10, tyIn)] },
      { name := "scaled", op := .elemBinary .mul, inputs := #[10, 4], outputs := #[(11, tyIn)] },
      { name := "out", op := .elemBinary .add, inputs := #[11, 5], outputs := #[(12, tyIn)] }
    ]
    outputs := #[12]
  }

/-- Group 1: Wide periodic channel-broadcast PE chains on H16 & H17 (`W=96`, `W=512`, `W=5760`). -/
private def checkPeriodicBroadcastWStrip (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1a. 0-ULP exact W-strip run on C=32, W=96 (stripW=32) and C=128, W=512 (stripW=128)
    checks := checks.push fun () => do
      let gSmall := mkPeriodicBroadcastGraph tgt 32 96 4101
      let (_, aneSmall, cmSmall) ← checkStrictWStripFixed s!"{tgt.name}/periodic-c32-w96" gSmall 32 4101
      if cmSmall.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/periodic-c32-w96: expected scratchBytes=0, got {cmSmall.machine.scratchBytes}"
      if aneSmall.stripCount != 3 then
        throw s!"{tgt.name}/periodic-c32-w96: expected 3 strips, got {aneSmall.stripCount}"
      pure ()
    checks := checks.push fun () => do
      let gMed := mkPeriodicBroadcastGraph tgt 128 512 4102
      let (_, aneMed, cmMed) ← checkStrictWStripFixed s!"{tgt.name}/periodic-c128-w512" gMed 128 4102
      if cmMed.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/periodic-c128-w512: expected scratchBytes=0, got {cmMed.machine.scratchBytes}"
      if aneMed.stripCount != 4 then
        throw s!"{tgt.name}/periodic-c128-w512: expected 4 strips, got {aneMed.stripCount}"
      pure ()
    -- 1b. Wide C=128, W=5760 under StripMode.auto + VerifiedChain (`chainHasWStrip = true`, `scratchBytes = 0`)
    checks := checks.push fun () => do
      let gWide := mkPeriodicBroadcastGraph tgt 128 5760 4103
      let (aneProg, aneWide, cmWide) ←
        checkStrictMultiE2E s!"{tgt.name}/periodic-c128-w5760-auto" gWide 4103 .auto true #[] .auto 2 false false
      if aneWide.stripAxis != 3 || aneWide.stripCount <= 1 then
        throw s!"{tgt.name}/periodic-c128-w5760-auto: expected W-strip (axis=3, count>1), got axis={aneWide.stripAxis}, count={aneWide.stripCount}"
      if cmWide.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/periodic-c128-w5760-auto: expected 0B scratch, got {cmWide.machine.scratchBytes}"
      let vc ← compileVerifiedPartitionedAneProgram aneProg .auto .auto true
      if !chainHasWStrip vc.part then
        throw s!"{tgt.name}/periodic-c128-w5760-auto: expected chainHasWStrip = true"
      pure ()
  runChecks parallel checks

/-- Group 2: Broadcast runtime inputs (both orders), scalar `[1, 1, 1, 1]`, & full-width static constants. -/
private def checkBroadcastInputsAndConstants (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 2a. Runtime [1, C, 1, W] + [1, C, 1, 1] (normal input order)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 32 1 96), (1, "b", mkTy 32 1 1)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 32 1 96)] },
          { name := "m", op := .elemBinary .mul, inputs := #[2, 1], outputs := #[(3, mkTy 32 1 96)] },
          { name := "out", op := .elemBinary .add, inputs := #[3, 1], outputs := #[(4, mkTy 32 1 96)] }
        ]
        outputs := #[4]
      }
      let (_, _, cm) ← checkStrictWStripFixed s!"{tgt.name}/rt-bcast-normal" g 32 4201
      if cm.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/rt-bcast-normal: expected scratchBytes=0, got {cm.machine.scratchBytes}"
      pure ()
    -- 2b. Reversed runtime input order: input 0 is [1, C, 1, 1], input 1 is [1, C, 1, W]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "b", mkTy 32 1 1), (1, "x", mkTy 32 1 96)]
        nodes := #[
          { name := "s", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(2, mkTy 32 1 96)] },
          { name := "out", op := .elemBinary .add, inputs := #[2, 0], outputs := #[(3, mkTy 32 1 96)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictWStripFixed s!"{tgt.name}/rt-bcast-reversed-inputs" g 32 4202
      pure ()
    -- 2c. Scalar [1, 1, 1, 1] runtime input + [1, 1, 1, 1] static constant
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 32 1 96), (1, "s", mkTy 1 1 1)]
        nodes := #[
          { name := "c", op := .const (.fp16 (f16WordsBytes #[0x3e00])),
            inputs := #[], outputs := #[(2, mkTy 1 1 1)] },
          { name := "m", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, mkTy 32 1 96)] },
          { name := "out", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, mkTy 32 1 96)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictWStripFixed s!"{tgt.name}/scalar-rt-and-const" g 32 4203
      pure ()
    -- 2d. Full-width [1, C, 1, W] non-NaN static constant + [1, C, 1, 1] broadcast constant
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 96)]
        nodes := #[
          { name := "pos", op := .const (.fp16 (mkF16Bytes (8 * 96) 4204)),
            inputs := #[], outputs := #[(1, mkTy 8 1 96)] },
          { name := "scale", op := .const (.fp16 (mkNonZeroF16Bytes 8 4205)),
            inputs := #[], outputs := #[(2, mkTy 8 1 1)] },
          { name := "a", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(3, mkTy 8 1 96)] },
          { name := "out", op := .elemBinary .mul, inputs := #[3, 2], outputs := #[(4, mkTy 8 1 96)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictWStripFixed s!"{tgt.name}/full-w-static-const" g 32 4204
      pure ()
  runChecks parallel checks

/-- Group 3: Wide `1x1` gated MLP + channelwise broadcast affine on H16 & H17. -/
private def checkGatedMlpAffineWStrip (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 3a. 0-ULP bit-exact run: C=32, H_mlp=64, W=96, stripW=32
    checks := checks.push fun () => do
      let g := mkGatedMlpAffineGraph tgt 32 64 96 4301
      let (_, aneOut, cm) ← checkStrictWStripFixed s!"{tgt.name}/gated-mlp-c32-h64-w96" g 32 4301
      if cm.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/gated-mlp-c32-h64-w96: expected scratchBytes=0, got {cm.machine.scratchBytes}"
      if aneOut.stripCount != 3 then
        throw s!"{tgt.name}/gated-mlp-c32-h64-w96: expected 3 strips, got {aneOut.stripCount}"
      pure ()
    -- 3b. Wide 1x1 gated MLP + affine under StripMode.auto: activates W-strip with 0B scratch on H16 & H17!
    checks := checks.push fun () => do
      let (hMlp, wWide) := match tgt with | .h16 => (256, 2048) | .h17 => (512, 1024)
      let gWide := mkGatedMlpAffineGraph tgt 256 hMlp wWide 4302
      let (aneProg, aneWide, cmWide) ←
        checkStrictMultiE2E s!"{tgt.name}/gated-mlp-c256-h{hMlp}-w{wWide}-auto" gWide 4302 .auto true #[] .auto 2 false false
      if aneWide.stripAxis != 3 || aneWide.stripCount <= 1 then
        throw s!"{tgt.name}/gated-mlp-c256-h{hMlp}-w{wWide}-auto: expected W-strip (axis=3, count>1), got axis={aneWide.stripAxis}, count={aneWide.stripCount}"
      if cmWide.machine.scratchBytes != 0 then
        throw s!"{tgt.name}/gated-mlp-c256-h{hMlp}-w{wWide}-auto: expected 0B scratch, got {cmWide.machine.scratchBytes}"
      let vc ← compileVerifiedPartitionedAneProgram aneProg .auto .auto true
      if !chainHasWStrip vc.part then
        throw s!"{tgt.name}/gated-mlp-c256-h{hMlp}-w{wWide}-auto: expected chainHasWStrip = true"
      pure ()
  runChecks parallel checks

/-- Group 4: Edge cases (tail strips `curW=1`/`curW=4`, `C=32..256`, `src1` vs `src2` broadcast,
    non-commutative `sub` & `div`, and safe fallback when W-strip does not apply). -/
private def checkWStripEdgeCases (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 4a. Tail strip with curW = 1 (W=65, stripW=32 -> strips 32, 32, 1!) and curW = 4 (W=100, stripW=32)
    for wTail in #[65, 100] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 32 1 wTail), (1, "b", mkTy 32 1 1)]
          nodes := #[
            { name := "c", op := .const (.fp16 (mkNonZeroF16Bytes 32 (4400 + wTail))),
              inputs := #[], outputs := #[(2, mkTy 32 1 1)] },
            { name := "s1", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(3, mkTy 32 1 wTail)] },
            { name := "s2", op := .elemBinary .sub, inputs := #[2, 3], outputs := #[(4, mkTy 32 1 wTail)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/tail-w{wTail}" g 32 (4400 + wTail)
        pure ()
    -- 4b. Channel sizes C = 32, 64, 128, 256 with broadcast consts (W=96, stripW=32, 0-ULP exact)
    for ch in #[32, 64, 128, 256] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy ch 1 96)]
          nodes := #[
            { name := "scale", op := .const (.fp16 (mkNonZeroF16Bytes ch (4500 + ch))),
              inputs := #[], outputs := #[(1, mkTy ch 1 1)] },
            { name := "bias", op := .const (.fp16 (mkNonZeroF16Bytes ch (4600 + ch))),
              inputs := #[], outputs := #[(2, mkTy ch 1 1)] },
            { name := "m", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, mkTy ch 1 96)] },
            { name := "out", op := .elemBinary .add, inputs := #[2, 3], outputs := #[(4, mkTy ch 1 96)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/bcast-c{ch}-w96" g 32 (4500 + ch)
        pure ()
    -- 4c. Broadcast on src1 vs src2: non-commutative `sub` (`x - b` and `b - x`) and `div` (`x / b` -> width-1 `.inverse`!)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 16 1 96), (1, "b", mkTy 16 1 1)]
        nodes := #[
          { name := "c", op := .const (.fp16 (mkNonZeroF16Bytes 16 4701)),
            inputs := #[], outputs := #[(2, mkTy 16 1 1)] },
          { name := "sub_rhs", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(3, mkTy 16 1 96)] },
          { name := "sub_lhs", op := .elemBinary .sub, inputs := #[2, 3], outputs := #[(4, mkTy 16 1 96)] },
          { name := "div_rhs", op := .elemBinary .div, inputs := #[4, 2], outputs := #[(5, mkTy 16 1 96)] }
        ]
        outputs := #[5]
      }
      let _ ← checkStrictWStripFixed s!"{tgt.name}/bcast-sub-both-and-div" g 32 4701
      pure ()
    -- 4d. Safe fallback under StripMode.auto when W-strip does NOT apply:
    --     (i) `pePool` (1x3 max_pool), (ii) `neConv 3x3`, (iii) 3 runtime inputs + static constant (packed)
    checks := checks.push fun () => do
      let tyW := mkTy 128 1 2048
      let gPool : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", tyW)]
        nodes := #[
          { name := "p", op := .pool .max 1 3 1 1 .same true, inputs := #[0], outputs := #[(1, tyW)] },
          { name := "a", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, tyW)] }
        ]
        outputs := #[2]
      }
      let (_, anePool, _) ← checkStrictMultiE2E s!"{tgt.name}/fallback-pool" gPool 4801 .auto true #[] .auto 2 false false
      if anePool.stripCount != 1 then
        throw s!"{tgt.name}/fallback-pool: expected fallback stripCount=1, got {anePool.stripCount}"
      let gConv3 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 64 1 2048)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkF16Bytes (64 * 64 * 3) 4802)),
            inputs := #[], outputs := #[(1, { shape := #[64, 64, 1, 3], dtype := .fp16 })] },
          { name := "c", op := .conv 1 3 1 1 #[0, 1, 0, 1] 1 false .relu,
            inputs := #[0, 1], outputs := #[(2, mkTy 64 1 2048)] }
        ]
        outputs := #[2]
      }
      let (_, aneConv3, _) ← checkStrictMultiE2E s!"{tgt.name}/fallback-conv1x3" gConv3 4802 .auto true #[] .auto 2 false false
      if aneConv3.stripCount != 1 then
        throw s!"{tgt.name}/fallback-conv1x3: expected fallback stripCount=1, got {aneConv3.stripCount}"
      let gPacked : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", tyW), (1, "y", tyW), (2, "z", mkTy 128 1 1)]
        nodes := #[
          { name := "c", op := .const (.fp16 (mkNonZeroF16Bytes 128 4803)),
            inputs := #[], outputs := #[(3, mkTy 128 1 1)] },
          { name := "m0", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(4, tyW)] },
          { name := "m1", op := .elemBinary .mul, inputs := #[4, 2], outputs := #[(5, tyW)] },
          { name := "out", op := .elemBinary .add, inputs := #[5, 3], outputs := #[(6, tyW)] }
        ]
        outputs := #[6]
      }
      let (_, anePacked, _) ← checkStrictMultiE2E s!"{tgt.name}/fallback-packed-rt" gPacked 4803 .auto true #[] .auto 2 false false
      if anePacked.stripCount != 1 then
        throw s!"{tgt.name}/fallback-packed-rt: expected fallback stripCount=1, got {anePacked.stripCount}"
      pure ()
  runChecks parallel checks

/-- Group 5: Dedicated negative HWX & validator tamper tests for every new `ValidateWStripDag` check. -/
private def checkWStripBroadcastNegative : Except String Unit := do
  -- Setup A: W-strip graph with 2 `[1, 4, 1, 1]` static constants (`x * c1 + c2`, W=96, stripW=32)
  let gConst : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96)]
    nodes := #[
      { name := "c1", op := .const (.fp16 (mkNonZeroF16Bytes 4 4901)),
        inputs := #[], outputs := #[(1, mkTy 4 1 1)] },
      { name := "c2", op := .const (.fp16 (mkNonZeroF16Bytes 4 4902)),
        inputs := #[], outputs := #[(2, mkTy 4 1 1)] },
      { name := "m", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, mkTy 4 1 96)] },
      { name := "out", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, mkTy 4 1 96)] }
    ]
    outputs := #[4]
  }
  let (aneConst, aneConstOut, cmConst) ←
    checkStrictWStripFixed "tamper-setup-const" gConst 32 4901 (checkRun := false)

  -- Setup B: W-strip graph with NO static constant (1 physical input surface)
  let gNoConst : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
      { name := "b", op := .elemUnary .square, inputs := #[1], outputs := #[(2, mkTy 4 1 96)] }
    ]
    outputs := #[2]
  }
  let (_, _, cmNoConst) ←
    checkStrictWStripFixed "tamper-setup-noconst" gNoConst 32 4903 (checkRun := false)

  -- Setup C: W-strip graph with runtime `[1, 4, 1, 1]` broadcast input
  let gRtBcast : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96), (1, "b", mkTy 4 1 1)]
    nodes := #[
      { name := "m", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 96)] },
      { name := "out", op := .elemBinary .add, inputs := #[2, 1], outputs := #[(3, mkTy 4 1 96)] }
    ]
    outputs := #[3]
  }
  let (aneRt, aneRtOut, cmRt) ←
    checkStrictWStripFixed "tamper-setup-rtbcast" gRtBcast 32 4904 (checkRun := false)

  -- Setup D: W-strip graph with full-width `[1, 4, 1, 96]` non-NaN static constant
  let gFullConst : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96)]
    nodes := #[
      { name := "c", op := .const (.fp16 (mkF16Bytes (4 * 96) 4905)),
        inputs := #[], outputs := #[(1, mkTy 4 1 96)] },
      { name := "out", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 96)] }
    ]
    outputs := #[2]
  }
  let (aneFullC, aneFullCOut, cmFullC) ←
    checkStrictWStripFixed "tamper-setup-fullconst" gFullConst 32 4905 (checkRun := false)

  -- (N1) Packed runtime inputs rejected (`rtInps.length > availRt`: 3 runtime + 1 static)
  let gPacked : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96), (1, "y", mkTy 4 1 96), (2, "z", mkTy 4 1 1)]
    nodes := #[
      { name := "c", op := .const (.fp16 (mkNonZeroF16Bytes 4 4906)),
        inputs := #[], outputs := #[(3, mkTy 4 1 1)] },
      { name := "a", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(4, mkTy 4 1 96)] },
      { name := "m", op := .elemBinary .mul, inputs := #[4, 2], outputs := #[(5, mkTy 4 1 96)] },
      { name := "out", op := .elemBinary .add, inputs := #[5, 3], outputs := #[(6, mkTy 4 1 96)] }
    ]
    outputs := #[6]
  }
  let anePacked ← lowerCoreToAne (viewSimplify (dce gPacked) 2) {}
  expectErrorContains "neg-wstrip-packed-rt" "packed runtime inputs are not supported in W-strip mode"
    (validateWStripDagHwx anePacked aneConstOut cmConst.hwx cmConst.info true)

  -- (N2) Invalid input spatial dims rejected (`w = 2` neither `wFull` nor `1`)
  expectErrorContains "neg-wstrip-bad-inp-dims" "spatial dims 1x2 must be 1x96 or 1x1"
    (checkWStripInputEligible 96 { id := 7, dims := { c := 4, h := 1, w := 2 }, staticData? := none })

  -- (N3) Full-width static constant containing NaN (`0x7e00`) rejected
  let nanWords := Array.replicate (4 * 96) (0x3c00 : UInt16) |>.set! 17 0x7e00
  let gNanConst : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 96)]
    nodes := #[
      { name := "c", op := .const (.fp16 (f16WordsBytes nanWords)),
        inputs := #[], outputs := #[(1, mkTy 4 1 96)] },
      { name := "out", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 96)] }
    ]
    outputs := #[2]
  }
  let aneNan ← lowerCoreToAne (viewSimplify (dce gNanConst) 2) {}
  expectErrorContains "neg-wstrip-full-const-nan" "contains NaN (incompatible with w_slice neNorm)"
    (validateWStripDagHwx aneNan aneFullCOut cmFullC.hwx cmFullC.info true)

  -- (N4) Invalid `checkWStripNodeEligible` dims rejected (unary w=2, binary w=2, neConv mismatched 1 vs 96)
  expectErrorContains "neg-wstrip-unary-w2" "unary node spatial dims 1x2 must be 1x96 or 1x1"
    (checkWStripNodeEligible 96 (.unary 0 1 { c := 4, h := 1, w := 2 } .peAbs))
  expectErrorContains "neg-wstrip-binary-w2" "binary node spatial dims must be 1x96 or 1x1"
    (checkWStripNodeEligible 96 (.binary 0 1 2 { c := 4, h := 1, w := 96 } { c := 4, h := 1, w := 2 }
      { c := 4, h := 1, w := 96 } .add false))
  expectErrorContains "neg-wstrip-neconv-mismatch-w" "neConv must be dense 1x1"
    (checkWStripNodeEligible 96 (.neConv 0 1 { c := 4, h := 1, w := 1 } { c := 4, h := 1, w := 96 }
      1 1 1 1 0 0 false #[] none .none 1 1 false))

  -- (N5) Physical input surface count mismatch (missing static constant surface)
  expectErrorContains "neg-wstrip-missing-const-surf" "expected 2 physical input surface(s), got 1"
    (validateWStripDagHwx aneConst aneConstOut cmNoConst.hwx cmNoConst.info true)

  -- Decode `cmConst` tasks to locate strip-0 broadcast PE2 task (task 0 = w_slice, task 1 = mul x*c1, task 2 = add +c2)
  let textC ← readSlice cmConst.hwx cmConst.info.textSection.offset.toNat cmConst.info.textSection.size.toNat
  let tasksC ← decodeTaskStream cmConst.info.target textC
  let pe2Idx := 1 -- task 1 is `mul(x_strip0, c1)`
  let some pe2Task := tasksC[pe2Idx]? | throw "neg-wstrip-setup: missing task 1 in cmConst"

  -- (N6) HWX tamper: shift strip-0 broadcast `src2BaseLo` by +64B (points to wrong static constant slot)
  let offSrc2Lo ← findRegFileOffsetAt cmConst.hwx cmConst.info pe2Idx regSrc2BaseLo
  let some wSrc2Lo := pe2Task.writes.find? (·.byteAddr == regSrc2BaseLo)
    | throw "neg-wstrip-setup: missing regSrc2BaseLo in task 1"
  let hwxBadSrc2Base ← putU32LE cmConst.hwx offSrc2Lo (wSrc2Lo.value + 64)
  expectErrorContains "neg-wstrip-tamper-bcast-src2-base" "source 2 port region mismatch"
    (validateWStripDagHwx aneConst aneConstOut hwxBadSrc2Base cmConst.info true)

  -- (N7) HWX tamper: clear `regPeBcast` on strip-0 broadcast PE2 task (disables W-broadcast bit)
  let offBcast ← findRegFileOffsetAt cmConst.hwx cmConst.info pe2Idx regPeBcast
  let hwxBadBcast ← putU32LE cmConst.hwx offBcast 0
  expectErrorContains "neg-wstrip-tamper-pe-bcast" "src2 broadcast dims"
    (validateWStripDagHwx aneConst aneConstOut hwxBadBcast cmConst.info true)

  -- (N8) HWX tamper: corrupt `regSrc2DmaPlaneStride` on C=4 `[1, 4, 1, 1]` broadcast task
  let offSrc2PS ← findRegFileOffsetAt cmConst.hwx cmConst.info pe2Idx regSrc2DmaPlaneStride
  let some wSrc2PS := pe2Task.writes.find? (·.byteAddr == regSrc2DmaPlaneStride)
    | throw "neg-wstrip-setup: missing regSrc2DmaPlaneStride in task 1"
  let hwxBadSrc2PS ← putU32LE cmConst.hwx offSrc2PS (wSrc2PS.value + 64)
  expectErrorContains "neg-wstrip-tamper-bcast-src2-plane-stride" "source 2 port region mismatch"
    (validateWStripDagHwx aneConst aneConstOut hwxBadSrc2PS cmConst.info true)

  -- (N9) HWX tamper: clobber live runtime broadcast surface by redirecting `w_slice` destination
  --      onto the broadcast input surface VM address (and check compute write to `.outputSurf`!)
  let insRt := cmRt.info.surfaces.filter (·.direction == .input)
  let some bcastSurf := insRt[1]? | throw "neg-wstrip-setup: missing broadcast input surface 1"
  let outsRt := cmRt.info.surfaces.filter (·.direction == .output)
  let some outSurfRt := outsRt[0]? | throw "neg-wstrip-setup: missing output surface 0"
  let textRt ← readSlice cmRt.hwx cmRt.info.textSection.offset.toNat cmRt.info.textSection.size.toNat
  let tasksRt ← decodeTaskStream cmRt.info.target textRt
  let some sliceTask0 := tasksRt[0]? | throw "neg-wstrip-setup: missing task 0 in cmRt"
  -- Verify if task 0 has DMA res base (or L2 res base); patch `regResBaseLo` / `regResBaseHi` if DMA,
  -- otherwise verify compute task targeting `.outputSurf` on `cmRt` or `w_stitch` region mismatch!
  if let some _ := sliceTask0.writes.find? (·.byteAddr == regResBaseLo) then
    let offResLo ← findRegFileOffsetAt cmRt.hwx cmRt.info 0 regResBaseLo
    let offResHi ← findRegFileOffsetAt cmRt.hwx cmRt.info 0 regResBaseHi
    let hwxClob1 ← putU32LE cmRt.hwx offResLo (bcastSurf.sect.addr &&& 0xffffffff).toUInt32
    let hwxClob ← putU32LE hwxClob1 offResHi (bcastSurf.sect.addr >>> 32).toUInt32
    expectErrorContains "neg-wstrip-tamper-clobber-bcast-surf" "DAG validator"
      (validateWStripDagHwx aneRt aneRtOut hwxClob cmRt.info true)
  else
    -- `w_slice` wrote to L2 (100% L2-resident!): verify tampering `regResDmaCfg` / `w_slice` dst
    -- by flipping `regOut0` (result DMA enable) + pointing `regResBaseLo/Hi` to `.outputSurf` or
    -- verify `checkDisjointAll` directly on a live broadcast surface!
    let bcastReg : Machine.MemRegion := inputSurfRegion bcastSurf { c := 4, h := 1, w := 1 }
    let outReg : Machine.MemRegion := outputWStripSurfRegionAt outSurfRt { c := 4, h := 1, w := 96 } 0 0
    expectErrorContains "neg-wstrip-clobber-live-bcast" "result region overlaps live value"
      (checkDisjointAll bcastReg { c := 4, h := 1, w := 32 } 0 [(1, bcastReg, { c := 4, h := 1, w := 1 }, false)])
    expectErrorContains "neg-wstrip-compute-output-surf" "targets output surface directly"
      (checkNoOutputSurfInLoc 1 [(2, outReg, { c := 4, h := 1, w := 32 }, true)])

  -- (N10) HWX tamper: shift strip-1 full-width static constant `w_slice` `regSrc1BaseLo` by +64B
  -- In `cmFullC`, each strip has 2 `w_slice` tasks (x and c), 1 `add`, 1 `w_stitch` = 4 tasks/strip.
  -- Task 5 is strip-1 `w_slice` of static constant `c`.
  let textFC ← readSlice cmFullC.hwx cmFullC.info.textSection.offset.toNat cmFullC.info.textSection.size.toNat
  let tasksFC ← decodeTaskStream cmFullC.info.target textFC
  let sliceCIdx := 5
  let some sliceCTask := tasksFC[sliceCIdx]? | throw "neg-wstrip-setup: missing task 5 in cmFullC"
  let some wSrc1Lo := sliceCTask.writes.find? (·.byteAddr == regSrc1BaseLo)
    | throw "neg-wstrip-setup: missing regSrc1BaseLo in task 5"
  let offSrc1Lo ← findRegFileOffsetAt cmFullC.hwx cmFullC.info sliceCIdx regSrc1BaseLo
  let hwxBadFullCSlice ← putU32LE cmFullC.hwx offSrc1Lo (wSrc1Lo.value + 64)
  expectErrorContains "neg-wstrip-tamper-full-const-slice-src" "NE view source port region mismatch"
    (validateWStripDagHwx aneFullC aneFullCOut hwxBadFullCSlice cmFullC.info true)

public def wStripBroadcastStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict W-strip broadcast: wide periodic PE chains (C=32/128, W=96/512/5760, 0-ULP, 0B scratch, chainHasWStrip) on H16 & H17"
    (checkPeriodicBroadcastWStrip parallel),
  fun () => checkOk "v2-strict W-strip broadcast: runtime [1,C,1,1] (both input orders), scalar [1,1,1,1], & full-width static constants bit-exact on H16 & H17"
    (checkBroadcastInputsAndConstants parallel),
  fun () => checkOk "v2-strict W-strip broadcast: wide 1x1 gated MLP + channelwise affine (W=96 exact & W=1024 auto 0B scratch) on H16 & H17"
    (checkGatedMlpAffineWStrip parallel),
  fun () => checkOk "v2-strict W-strip broadcast: edge cases (tail curW=1 & curW=4, C=32..256, src1/src2 sub & div, and safe auto fallbacks) on H16 & H17"
    (checkWStripEdgeCases parallel),
  fun () => checkOk "v2-strict W-strip broadcast negative: dedicated tamper tests for packed-rt, bad dims, NaN full-const, missing surf, broadcast src2 base/peBcast/stride, clobber, & full-const slice"
    checkWStripBroadcastNegative
]

end VerifiedTests
