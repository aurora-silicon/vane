module

public import Test.Verified.Common
public import Test.Verified.Lut
public import Test.Verified.Reduce
public import Test.Verified.MatmulView
public import Test.Verified.Fusion
public import Test.Verified.ConstBinary
public import Test.Verified.GeneralView
public import Test.Verified.CompositeUnaryAndNoOp
public import Test.Verified.Logical2D3D
public import Test.Verified.QuantWeights
public import Test.Verified.QuantLut
public import Test.Verified.WStripBroadcast
import Vane.Backend.LayoutSelect
import Vane.Backend.SyncAndEmit
import Vane.Frontend.Lower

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
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine


/-!
# Stage 2 Verified Tests — Pool/View Parity, Fail-Closed Validation, & Real CNNs

Exercises:
1. Pure `Nat`-based `invF16 n == floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all `1 ≤ n ≤ 120`.
2. `pePool` (`max`/`avg`, `excludePad = true/false`, `2x2..5x5`), `nePool` (`max`/`avg`, `6x6`/`7x7`),
   and C-axis `cSlice`/`cConcat` (zero-copy & materialized, including `c = 1` / `h = 1`),
   verified bit-exact against `coreFp16Sem` and `Machine.runProgram`.
3. Positive raw-input view tests & negative fail-closed rejection tests: `scalarDiv 0`,
   unsafe donation (`lastRead >= firstWrite`), and multi-output donation.
4. Positive real CNN end-to-end tests:
   - DnCNN-20 (20-layer `3x3` conv + residual skip with `StripMode.auto`)
   - ResNet block (`7x7` `s=2` stem + `3x3` `max_pool` `s=2` + `3x3` residual skip + `add` + `relu`)
   - MobileNet block (`3x3` depthwise + `1x1` pointwise `relu6` + `avg_pool`)
   - U-Net block (`3x3` conv + `2x2` `max_pool` + `cSlice` + `cConcat` skip merge + `1x1` conv)
-/

namespace VerifiedTests


/-- Build a 20-layer DnCNN-20 CoreIR graph (`3x3` conv × 20 with ReLU on layers 1..19 + residual skip `x - noise`). -/
private def mkDnCNN20 (tgt : Target) (cMid h w : Nat) : SSAGraph CoreOp := Id.run do
  let tyIn := mkTy 1 h w
  let tyMid := mkTy cMid h w
  let mut nodes : Array (IRNode CoreOp) := #[]
  let mut nextId : ValueId := 1
  let mut prevId : ValueId := 0
  -- Layer 0: 1 -> cMid, 3x3 conv + relu
  let w0Id := nextId; nextId := nextId + 1
  let b0Id := nextId; nextId := nextId + 1
  let y0Id := nextId; nextId := nextId + 1
  nodes := nodes.push {
    name := "w0", op := .const (.fp16 (mkF16Bytes (cMid * 1 * 9) 1)),
    inputs := #[], outputs := #[(w0Id, { shape := #[cMid, 1, 3, 3], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "b0", op := .const (.fp16 (mkF16Bytes cMid 2)),
    inputs := #[], outputs := #[(b0Id, { shape := #[cMid], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "conv0", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
    inputs := #[prevId, w0Id, b0Id], outputs := #[(y0Id, tyMid)]
  }
  prevId := y0Id
  -- Layers 1..18: cMid -> cMid, 3x3 conv + relu
  for l in [1:19] do
    let wId := nextId; nextId := nextId + 1
    let bId := nextId; nextId := nextId + 1
    let yId := nextId; nextId := nextId + 1
    nodes := nodes.push {
      name := s!"w{l}", op := .const (.fp16 (mkF16Bytes (cMid * cMid * 9) (l * 3 + 1))),
      inputs := #[], outputs := #[(wId, { shape := #[cMid, cMid, 3, 3], dtype := .fp16 })]
    }
    nodes := nodes.push {
      name := s!"b{l}", op := .const (.fp16 (mkF16Bytes cMid (l * 3 + 2))),
      inputs := #[], outputs := #[(bId, { shape := #[cMid], dtype := .fp16 })]
    }
    nodes := nodes.push {
      name := s!"conv{l}", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
      inputs := #[prevId, wId, bId], outputs := #[(yId, tyMid)]
    }
    prevId := yId
  -- Layer 19: cMid -> 1, 3x3 conv (linear)
  let w19Id := nextId; nextId := nextId + 1
  let b19Id := nextId; nextId := nextId + 1
  let y19Id := nextId; nextId := nextId + 1
  nodes := nodes.push {
    name := "w19", op := .const (.fp16 (mkF16Bytes (1 * cMid * 9) 91)),
    inputs := #[], outputs := #[(w19Id, { shape := #[1, cMid, 3, 3], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "b19", op := .const (.fp16 (mkF16Bytes 1 92)),
    inputs := #[], outputs := #[(b19Id, { shape := #[1], dtype := .fp16 })]
  }
  nodes := nodes.push {
    name := "conv19", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none,
    inputs := #[prevId, w19Id, b19Id], outputs := #[(y19Id, tyIn)]
  }
  -- Residual skip: out = x - y19
  let outId := nextId
  nodes := nodes.push {
    name := "res_sub", op := .elemBinary .sub,
    inputs := #[0, y19Id], outputs := #[(outId, tyIn)]
  }
  return { target := tgt, inputs := #[(0, "x", tyIn)], nodes := nodes, outputs := #[outId] }


public def runVerifiedTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Pure Nat-based `invF16 n == floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all 1 ≤ n ≤ 120
  tasks := tasks.push (fun () => checkOk "v2-strict: invF16 matches floatToF16CanonicalZero (1.0 / n) for all 1 <= n <= 120" (do
    for n in [1:121] do
      let got := invF16 n
      let want := floatToF16CanonicalZero (1.0 / Float.ofNat n)
      if got != want then
        throw s!"invF16 {n}: got {toHex got.toNat}, want {toHex want.toNat}"
    pure ()
  ))

  -- 2. pePool (max/avg, excludePad=true/false, 2x2..5x5) & nePool (max/avg, 6x6/7x7)
  tasks := tasks.push (fun () => checkOk "v2-strict positive: pePool (2x2..5x5, max/avg, excl=true/false) and nePool (6x6, 7x7) bit-exact vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- pePool cases: (label, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow)
      let peCases : Array (String × PoolKind × Nat × Nat × Nat × Nat × PoolPad × Bool × Nat × Nat × Nat × Nat × Nat) := #[
        ("pe-max-2x2-s2",   .max, 2, 2, 2, 2, .custom 0 0 0 0, true,  4, 8, 8, 4, 4),
        ("pe-avg-3x3-exT",  .avg, 3, 3, 1, 1, .custom 1 1 1 1, true,  4, 6, 8, 6, 8),
        ("pe-avg-3x3-exF",  .avg, 3, 3, 2, 2, .custom 1 1 1 1, false, 4, 7, 9, 4, 5),
        ("pe-max-5x5-s1",   .max, 5, 5, 1, 1, .custom 2 2 2 2, true,  4, 7, 8, 7, 8),
        ("pe-avg-4x4-s2",   .avg, 4, 4, 2, 2, .custom 0 0 0 0, false, 4, 8, 8, 3, 3)
      ]
      for (lbl, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow) in peCases do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy c h w)]
            nodes := #[
              { name := "p", op := .pool kind kh kw sh sw pad excl, inputs := #[0], outputs := #[(1, mkTy c oh ow)] }
            ]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/{lbl}" g (kh * 7 + kw)
          pure ()
      -- nePool cases: 6x6 & 7x7 max and avg (pad=0)
      let neCases : Array (String × PoolKind × Nat × Nat × Nat × Nat × PoolPad × Bool × Nat × Nat × Nat × Nat × Nat) := #[
        ("ne-max-6x6-s2",   .max, 6, 6, 2, 2, .custom 0 0 0 0, true,  4, 12, 12, 4, 4),
        ("ne-avg-6x6-s1",   .avg, 6, 6, 1, 1, .custom 0 0 0 0, false, 4, 8, 10, 3, 5),
        ("ne-max-7x7-s2",   .max, 7, 7, 2, 2, .custom 1 1 1 1, true,  4, 11, 11, 4, 4),
        ("ne-avg-7x7-exT0", .avg, 7, 7, 1, 1, .custom 0 0 0 0, true,  4, 9, 9, 3, 3)
      ]
      for (lbl, kind, kh, kw, sh, sw, pad, excl, c, h, w, oh, ow) in neCases do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy c h w)]
            nodes := #[
              { name := "np", op := .pool kind kh kw sh sw pad excl, inputs := #[0], outputs := #[(1, mkTy c oh ow)] }
            ]
            outputs := #[1]
          }
          let _ ← checkStrictE2E s!"{tgt.name}/{lbl}" g (kh * 11 + kw)
          pure ()
    runChecks parallel checks
  ))

  -- 3. C-axis cSlice & cConcat (zero-copy & materialized, including c=1 and h=1)
  tasks := tasks.push (fun () => checkOk "v2-strict positive: cSlice and cConcat (zero-copy & materialized, incl. c=1 and h=1) bit-exact vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. Zero-copy cSlice from graph input -> 1x1 conv (0 tasks for slice, 1 task total)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 4 8)]
          nodes := #[
            { name := "sl", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 11)),
              inputs := #[], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/cslice-zerocopy" g 11
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/cslice-zerocopy: expected 1 task (zero-copy cSlice), got {cm.verifySummary.total}"
        pure ()
      -- 3b. Materialized cSlice: relu -> slice (graph output)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 6 4 8)] },
            { name := "sl", op := .slice #[0, 1, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 3 4 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cslice-materialized" g 13
        pure ()
      -- 3c. cSlice with c=1 and h=1 (both zero-copy and materialized)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 1 8)] },
            { name := "sl1", op := .slice #[0, 1, 0, 0] #[1, 2, 1, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 1 1 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cslice-c1-h1" g 17
        pure ()
      -- 3d. cConcat of two computed branches -> relu (and directly as graph output)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "b0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b1", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[1, 2], outputs := #[(3, mkTy 8 4 8)] },
            { name := "out", op := .elemUnary .neg, inputs := #[3], outputs := #[(4, mkTy 8 4 8)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cconcat-2branch" g 19
        pure ()
      -- 3e. Materialized cConcat with c=1, h=1 slices + shared branch (forces materialized copy)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 1 1 8)]
          nodes := #[
            { name := "b0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 1 1 8)] },
            { name := "cat", op := .concat 1, inputs := #[1, 1], outputs := #[(2, mkTy 2 1 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/cconcat-c1-h1-mat" g 23
        pure ()
      -- 3f. Zero-copy cSlice -> independent 1x1 convs -> zero-copy cConcat (2 tasks total)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "s0", op := .slice #[0, 0, 0, 0] #[1, 2, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(1, mkTy 2 4 8)] },
            { name := "s1", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "w0", op := .const (.fp16 (mkF16Bytes (2 * 2 * 1) 29)),
              inputs := #[], outputs := #[(3, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
            { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 31)),
              inputs := #[], outputs := #[(4, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 3], outputs := #[(5, mkTy 2 4 8)] },
            { name := "c1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
              inputs := #[2, 4], outputs := #[(6, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[5, 6], outputs := #[(7, mkTy 6 4 8)] }
          ]
          outputs := #[7]
        }
        let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/slice-conv1x1-concat-zerocopy" g 29
        if cm.verifySummary.total != 2 then
          throw s!"{tgt.name}/slice-conv1x1-concat-zerocopy: expected 2 tasks (zero-copy slice+concat), got {cm.verifySummary.total}"
        pure ()
      -- 3g. Materialized cSlice (from computed relu) -> independent ops -> materialized cConcat
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 6 4 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 6 4 8)] },
            { name := "s0", op := .slice #[0, 0, 0, 0] #[1, 2, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(2, mkTy 2 4 8)] },
            { name := "s1", op := .slice #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1],
              inputs := #[1], outputs := #[(3, mkTy 4 4 8)] },
            { name := "a0", op := .lut .relu, inputs := #[2], outputs := #[(4, mkTy 2 4 8)] },
            { name := "a1", op := .elemUnary .abs, inputs := #[3], outputs := #[(5, mkTy 4 4 8)] },
            { name := "cat", op := .concat 1, inputs := #[4, 5], outputs := #[(6, mkTy 6 4 8)] }
          ]
          outputs := #[6]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/slice-op-concat-mat" g 33
        pure ()
    runChecks parallel checks
  ))

  -- 4. Raw-input non-id reshape/transpose positive verified tests + negative fail-closed rejection tests
  tasks := tasks.push (fun () => checkOk "v2-strict raw-views & negative: raw-input non-id reshape/transpose verify bit-exact (needsInputNeNorm=true), while scalarDiv 0, unsafe donation (lr>=fw), and multi-output donation fail closed" (do
    -- 4a. raw input directly to non-identity reshape now compiles, verifies, and matches bit-exact under EnvNeNorm
    let gRawResh : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 2 4)]
      nodes := #[{ name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] }]
      outputs := #[1]
    }
    let some dResh := extractMultiCoreDag? gRawResh
      | throw "raw-reshape: expected extractMultiCoreDag? = some"
    if !dResh.needsInputNeNorm then
      throw "raw-reshape: expected needsInputNeNorm = true"
    let _ ← checkStrictE2E "h16/raw-reshape-positive" gRawResh 401

    -- 4b. raw input directly to non-trivial transpose now compiles, verifies, and matches bit-exact under EnvNeNorm
    let gTr : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[0], outputs := #[(1, mkTy 4 8 4)] }]
      outputs := #[1]
    }
    let some dTr := extractMultiCoreDag? gTr
      | throw "raw-transpose: expected extractMultiCoreDag? = some"
    if !dTr.needsInputNeNorm then
      throw "raw-transpose: expected needsInputNeNorm = true"
    let _ ← checkStrictE2E "h16/raw-transpose-positive" gTr 402

    -- 4c. unmodeled elemUnary op (scalarDiv by 0.0)
    let gDiv0 : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "d0", op := .elemUnary (.scalarDiv 0x0000), inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-elem-scalardiv-zero" gDiv0

    -- 4d. unsafe buffer donation where lastReadTask >= firstWriteTask (single-task lr=0, fw=0)
    let gUnsafeDon : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    expectStrictRejected "strict-reject-unsafe-donation-lr-ge-fw" gUnsafeDon .off true #[(0, 0)]

    -- 4e. buffer donation on multi-output graph (unsupported)
    let gMultiDon : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "a", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
        { name := "b", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
      ]
      outputs := #[1, 2]
    }
    expectStrictRejected "strict-reject-multi-output-donation" gMultiDon .off true #[(0, 0)]
  ))

  -- 4b. Positive SOK channel-split tests (Pattern 1A zero-copy to surface/scratch, Pattern 1B materialized sok_concat)
  tasks := tasks.push (fun () => checkOk "v2-strict positive SOK: 1x1 dense Cout=768 (Pattern 1A surface & scratch) and 3x3 dense Cout=640 (Pattern 1B sok_concat) bit-exact vs coreFp16Sem" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 1A-surf: 1x1 dense conv Cin=8 -> Cout=768, H=2, W=4 (zero-copy SOK directly to output surface)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 2 4)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 501)),
              inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
              inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-1x1-768-surf" g 501
        if cm.verifySummary.total < 2 then
          throw s!"{tgt.name}/sok-1x1-768-surf: expected SOK split (>= 2 tasks), got {cm.verifySummary.total}"
        pure ()

      -- 1A-scratch: 1x1 dense conv Cin=8 -> Cout=768 followed by PE abs (Pattern 1A to scratch -> PE)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 2 4)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 503)),
              inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 768 504)),
              inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] },
            { name := "p", op := .elemUnary .abs,
              inputs := #[3], outputs := #[(4, mkTy 768 2 4)] }
          ]
          outputs := #[4]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-1x1-768-scratch-pe" g 503
        if cm.verifySummary.total < 3 then
          throw s!"{tgt.name}/sok-1x1-768-scratch-pe: expected SOK split + PE (>= 3 tasks), got {cm.verifySummary.total}"
        pure ()

      -- 1B-mat: 3x3 dense conv Cin=96 -> Cout=640 as graph output (exceeds 64 KiB/chunk on both H16 & H17 => Pattern 1B materialized sok_concat!)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 96 1 2)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (640 * 96 * 9) 505)),
              inputs := #[], outputs := #[(1, { shape := #[640, 96, 3, 3], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 640 506)),
              inputs := #[], outputs := #[(2, { shape := #[640], dtype := .fp16 })] },
            { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 640 1 2)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/sok-3x3-640-mat" g 505
        if cm.verifySummary.total < 4 then
          throw s!"{tgt.name}/sok-3x3-640-mat: expected Pattern 1B (>= 4 tasks), got {cm.verifySummary.total}"
        pure ()
    runChecks parallel checks
  ))

  -- 4c. Positive Multi-Output Packed Surface tests (2 homogeneous, 3 heterogeneous, H-stripped, W-stripped)
  tasks := tasks.push (fun () => checkOk "v2-strict positive multi-output: 2 homogeneous, 3 heterogeneous, multi-output H-strip (axis=2), and multi-output W-strip (axis=3) bit-exact vs coreFp16Sem" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 2 homogeneous outputs (mix of direct 1x1 conv + pack_out PE abs)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 601)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "a", op := .elemUnary .abs,
              inputs := #[0], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[2, 3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/multi-2-homog" g 601 (checkConc := true)
        pure ()

      -- 3 heterogeneous outputs (different H and W via pooling + 1x1 conv + PE)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 8 8)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 8 8)] },
            { name := "p1", op := .pool .max 2 2 2 2 (.custom 0 0 0 0) true,
              inputs := #[1], outputs := #[(2, mkTy 4 4 4)] },
            { name := "p2", op := .pool .avg 2 2 2 2 (.custom 0 0 0 0) false,
              inputs := #[2], outputs := #[(3, mkTy 4 2 2)] }
          ]
          outputs := #[1, 2, 3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/multi-3-heterog" g 603 (checkConc := true)
        pure ()

      -- Multi-output H-stripped (stripAxis = 2, fixed 4 on H=8, 2 outputs: 1x1 conv direct + PE pack_out)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 8 8)]
          nodes := #[
            { name := "w0", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 605)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
            { name := "c3", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 8 8)] },
            { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 606)),
              inputs := #[], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
              inputs := #[2, 3], outputs := #[(4, mkTy 4 8 8)] },
            { name := "y1", op := .elemUnary .abs,
              inputs := #[2], outputs := #[(5, mkTy 4 8 8)] }
          ]
          outputs := #[4, 5]
        }
        let (_, aneOut, _) ← checkStrictMultiE2E s!"{tgt.name}/multi-hstrip" g 605 (.fixed 4) false
        if aneOut.stripAxis != 2 || aneOut.stripCount <= 1 then
          throw s!"{tgt.name}/multi-hstrip: expected H-strip (axis=2, count>1), got axis={aneOut.stripAxis}, count={aneOut.stripCount}"
        pure ()

      -- Multi-output W-stripped (stripAxis = 3, W=96, stripW=32, 2 outputs)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 96)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 607)),
              inputs := #[], outputs := #[(2, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[1, 2], outputs := #[(3, mkTy 4 1 96)] },
            { name := "y1", op := .elemUnary .square,
              inputs := #[1], outputs := #[(4, mkTy 4 1 96)] }
          ]
          outputs := #[3, 4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/multi-wstrip" g 32 607
        pure ()
    runChecks parallel checks
  ))

  -- 4d. Positive W-strip (stripAxis = 3) tests: equal strips, non-aligned tail, automatic StripMode.auto
  tasks := tasks.push (fun () => checkOk "v2-strict positive W-strip: equal strips (W=96,s=32), non-aligned tail (W=100,s=32,curW=4 with LUT), and automatic StripMode.auto (allowW=true)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- Equal strips: W=96, stripW=32, PE + 1x1 conv
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 96)]
          nodes := #[
            { name := "s", op := .elemUnary (.scalarAdd 0x3800), inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
            { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 4 * 1) 701)),
              inputs := #[], outputs := #[(2, { shape := #[6, 4, 1, 1], dtype := .fp16 })] },
            { name := "b", op := .const (.fp16 (mkF16Bytes 6 702)),
              inputs := #[], outputs := #[(3, { shape := #[6], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[1, 2, 3], outputs := #[(4, mkTy 6 1 96)] }
          ]
          outputs := #[4]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/wstrip-96-s32" g 32 701
        pure ()

      -- Non-aligned tail: W=100, stripW=32 (curW=4 tail!) with relu6 LUT + binary add
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 100)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 100)] },
            { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 100)] },
            { name := "m", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 1 100)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictWStripFixed s!"{tgt.name}/wstrip-100-s32-tail4-lut" g 32 703
        pure ()

    -- Automatic W-strip via StripMode.auto (allowW = true)!
    checks := checks.push fun () => do
      let tyW := mkTy 256 1 2048
      let gWStrip : SSAGraph CoreOp := {
        target := .h16
        inputs := #[(0, "x", tyW)]
        nodes := #[
          { name := "b0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, tyW)] },
          { name := "b1", op := .elemUnary .square, inputs := #[0], outputs := #[(2, tyW)] },
          { name := "b2", op := .lut .relu, inputs := #[0], outputs := #[(3, tyW)] },
          { name := "m0", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(4, tyW)] },
          { name := "m1", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, tyW)] },
          { name := "out", op := .elemBinary .add, inputs := #[5, 0], outputs := #[(6, tyW)] }
        ]
        outputs := #[6]
      }
      let (_, aneW, _) ← checkStrictMultiE2E "h16/wstrip-auto-strict" gWStrip 705 .auto true #[] .auto 2 false false
      if aneW.stripAxis != 3 || aneW.stripCount <= 1 then
        throw s!"h16/wstrip-auto-strict: expected W-strip (axis=3, count>1), got axis={aneW.stripAxis}, count={aneW.stripCount}"
      pure ()
    runChecks parallel checks
  ))

  -- 4e. Positive Buffer Donation tests (PE chain, NE conv->PE, 2-input in1->out0, cross-engine multi-reader HB(0,2), DRAM scratch + donate)
  tasks := tasks.push (fun () => checkOk "v2-strict positive donations: PE chain, NE conv->PE, 2-input in1->out0, cross-engine multi-reader HB(0,2), and DRAM scratch + donate match coreFp16Sem under runProgramConcurrentDonated" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- PE chain donate (0 -> 0)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-pe-chain" g 801 .off true #[(0, 0)] .auto 2 true true
        pure ()

      -- NE conv -> PE donate (0 -> 0)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 802)),
              inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
            { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
              inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "p", op := .elemUnary .neg,
              inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-neconv-pe" g 802 .off true #[(0, 0)] .auto 2 true true
        pure ()

      -- 2-input donate in1 -> out0
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8), (1, "y", mkTy 4 4 8)]
          nodes := #[
            { name := "s", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/donate-2in-in1-out0" g 803 .off true #[(1, 0)] .auto 2 true true
        pure ()

      -- Cross-engine multi-reader donate: Task 0 (PE) reads in0, Task 1 (NE) reads in0 (lastReadTask=1),
      -- Task 2 (PE) adds t0+t1, Task 3 (NE) writes out0 (firstWriteTask=3). Tests all-pairs HB(0, 3) & HB(1, 3)!
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "t0_pe", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "t1_ne", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy 4 4 8)] },
            { name := "t2_pe", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, mkTy 4 4 8)] },
            { name := "t3_ne", op := .lut .relu, inputs := #[3], outputs := #[(4, mkTy 4 4 8)] }
          ]
          outputs := #[4]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/donate-cross-engine-multi-reader" g 804
          .off true #[(0, 0)] .auto 2 true true
        let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
        let (hbTbl, _) := buildHBReachTables fps
        if !(reachB hbTbl 0 3 && reachB hbTbl 1 3) then
          throw s!"{tgt.name}/donate-cross-engine-multi-reader: expected all-pairs HB(0,3) & HB(1,3), got hb(0,3)={reachB hbTbl 0 3}, hb(1,3)={reachB hbTbl 1 3}"
        pure ()

      -- DRAM scratch + donate (forced .dram placement)
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 4 8)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
            { name := "b", op := .lut .relu, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
            { name := "c", op := .elemUnary .square, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
          ]
          outputs := #[3]
        }
        let (_, _, cm) ← checkStrictMultiE2E s!"{tgt.name}/donate-dram-scratch" g 805
          .off true #[(0, 0)] .dram 2 true true
        if cm.machine.scratchBytes == 0 then
          throw s!"{tgt.name}/donate-dram-scratch: expected non-zero DRAM scratchBytes"
        pure ()
    runChecks parallel checks
  ))

  -- 4f. Direct HWX-level tamper tests (validateMultiDagHwx, validateMultiStripDagHwx, validateWStripDagHwx, validateDonationsHwxRaw)
  tasks := tasks.push (fun () => checkOk "v2-strict direct HWX tamper: swapped/dropped multi-output, multi-H-strip, W-strip width & op, SOK weights, and donation validator rejections" (do
    -- 1. Multi-output HWX tamper (`validateMultiDagHwx`): swapped output & dropped output
    let gMulti2 : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 601)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
          inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
        { name := "a", op := .elemUnary .abs,
          inputs := #[0], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[2, 3]
    }
    let (aneMulti2, _, cmMulti2) ← checkStrictMultiE2E "tamper-setup-multi2" gMulti2 601 (checkRun := false)
    let aneSwapped : AneProgram := {
      aneMulti2 with
      graph := { aneMulti2.graph with outputs := #[aneMulti2.graph.outputs[1]!, aneMulti2.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-swapped-out" "multi-DAG validator"
      (validateMultiDagHwx aneSwapped cmMulti2.hwx cmMulti2.info true)
    let aneDropped : AneProgram := {
      aneMulti2 with
      graph := { aneMulti2.graph with outputs := #[aneMulti2.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-dropped-out" "multi-DAG validator: single-output surface span"
      (validateMultiDagHwx aneDropped cmMulti2.hwx cmMulti2.info true)

    -- 2. Multi-output H-strip HWX tamper (`validateMultiStripDagHwx`): wrong strip height & swapped outputs
    let gMultiH : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 8 8)]
      nodes := #[
        { name := "w0", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 605)),
          inputs := #[], outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "c3", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .relu,
          inputs := #[0, 1], outputs := #[(2, mkTy 4 8 8)] },
        { name := "w1", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 606)),
          inputs := #[], outputs := #[(3, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "y0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
          inputs := #[2, 3], outputs := #[(4, mkTy 4 8 8)] },
        { name := "y1", op := .elemUnary .abs,
          inputs := #[2], outputs := #[(5, mkTy 4 8 8)] }
      ]
      outputs := #[4, 5]
    }
    let (aneMH, aneOutMH, cmMH) ← checkStrictMultiE2E "tamper-setup-multi-hstrip" gMultiH 605 (.fixed 4) false (checkRun := false)
    expectErrorContains "tamper-multi-hstrip-height" "multi-strip DAG validator: stripCount"
      (validateMultiStripDagHwx aneMH { aneOutMH with stripHeight := 2 } cmMH.hwx cmMH.info true)
    let aneMHSwapped : AneProgram := {
      aneMH with
      graph := { aneMH.graph with outputs := #[aneMH.graph.outputs[1]!, aneMH.graph.outputs[0]!] }
    }
    expectErrorContains "tamper-multi-hstrip-swapped" "multi-strip DAG validator"
      (validateMultiStripDagHwx aneMHSwapped aneOutMH cmMH.hwx cmMH.info true)

    -- 3. W-strip HWX tamper (`validateWStripDagHwx`): wrong strip width & tampered W-strip HWX op
    let gWA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 1 96)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
        { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 96)] }
      ]
      outputs := #[2]
    }
    let gWB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 1 96)]
      nodes := #[
        { name := "a", op := .elemUnary .square, inputs := #[0], outputs := #[(1, mkTy 4 1 96)] },
        { name := "l", op := .lut (.lut .relu6), inputs := #[1], outputs := #[(2, mkTy 4 1 96)] }
      ]
      outputs := #[2]
    }
    let (aneWA, aneOutWA, cmWA) ← checkStrictWStripFixed "tamper-setup-wstripA" gWA 32 701 (checkRun := false)
    let (_, _, cmWB) ← checkStrictWStripFixed "tamper-setup-wstripB" gWB 32 701 (checkRun := false)
    expectErrorContains "tamper-wstrip-wrong-width" "W-strip DAG validator"
      (validateWStripDagHwx aneWA { aneOutWA with stripHeight := 64 } cmWA.hwx cmWA.info true)
    expectErrorContains "tamper-wstrip-op-mismatch" "DAG validator"
      (validateWStripDagHwx aneWA aneOutWA cmWB.hwx cmWB.info true)

    -- 4. SOK channel-split HWX tamper (`validateMultiDagHwx`): tampered SOK kernel weights
    let gSokA : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 8 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 501)),
          inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
          inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
      ]
      outputs := #[3]
    }
    let gSokB : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 8 2 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (768 * 8 * 1) 599)),
          inputs := #[], outputs := #[(1, { shape := #[768, 8, 1, 1], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 (mkF16Bytes 768 502)),
          inputs := #[], outputs := #[(2, { shape := #[768], dtype := .fp16 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
          inputs := #[0, 1, 2], outputs := #[(3, mkTy 768 2 4)] }
      ]
      outputs := #[3]
    }
    let (aneSokA, _, _) ← checkStrictMultiE2E "tamper-setup-sokA" gSokA 501 (checkRun := false)
    let (_, _, cmSokB) ← checkStrictMultiE2E "tamper-setup-sokB" gSokB 501 (checkRun := false)
    expectErrorContains "tamper-sok-weights" "decoded NE conv weights mismatch"
      (validateMultiDagHwx aneSokA cmSokB.hwx cmSokB.info true)

    -- 5. Direct `validateDonationsHwxRaw` tamper tests
    let g2In : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8), (1, "y", mkTy 4 4 8)]
      nodes := #[
        { name := "s", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 4 8)] },
        { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] }
      ]
      outputs := #[3]
    }
    let (ane2In, _, cm2In) ← checkStrictMultiE2E "tamper-setup-2in" g2In 803 (checkRun := false)
    expectErrorContains "tamper-don-dup-input" "duplicate donated input surface index"
      (validateDonationsHwxRaw { ane2In with donations := #[(0, 0), (0, 0)] } cm2In.hwx cm2In.info #[(0, 0), (0, 0)])
    expectErrorContains "tamper-don-dup-output" "duplicate donated output surface index"
      (validateDonationsHwxRaw { ane2In with donations := #[(0, 0), (1, 0)] } cm2In.hwx cm2In.info #[(0, 0), (1, 0)])
    expectErrorContains "tamper-don-oob" "donation (5 -> 0) out of bounds"
      (validateDonationsHwxRaw { ane2In with donations := #[(5, 0)] } cm2In.hwx cm2In.info #[(5, 0)])

    -- Single-task in-place donation directly rejected by `validateDonationsHwxRaw`
    let gSingle : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] }]
      outputs := #[1]
    }
    let (aneSingle, _, cmSingle) ← checkStrictMultiE2E "tamper-setup-single" gSingle 804 (checkRun := false)
    expectErrorContains "tamper-don-single-inplace" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 0"
      (validateDonationsHwxRaw { aneSingle with donations := #[(0, 0)] } cmSingle.hwx cmSingle.info #[(0, 0)])

    -- Non-donated HWX missing donation sync wait rejected by `validateDonationsHwxRaw`
    let gChain : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 8)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
        { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
      ]
      outputs := #[2]
    }
    let (aneNoDon, _, cmNoDon) ← checkStrictMultiE2E "tamper-setup-chain-nodon" gChain 805 (checkRun := false)
    expectErrorContains "tamper-don-missing-sync-wait" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 1"
      (validateDonationsHwxRaw { aneNoDon with donations := #[(0, 0)] } cmNoDon.hwx cmNoDon.info #[(0, 0)])
  ))

  -- 4g. Discriminating positive donation test (donated HWX != non-donated HWX, validator accepts donated & rejects non-donated, concurrent donated matches exact output)
  tasks := tasks.push (fun () => checkOk "v2-strict discriminating donation: donated HWX differs from non-donated HWX, validateDonationsHwxRaw discriminates, and runProgramConcurrentDonated matches coreFp16Sem" (do
    for tgt in #[Target.h16, Target.h17] do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 4 8)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
          { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
        ]
        outputs := #[2]
      }
      let (_, _, cmNoDon) ← checkStrictMultiE2E s!"{tgt.name}/disc-nodon" g 811 .off true #[] .auto 2 false false
      let (aneDon, _, cmDon) ← checkStrictMultiE2E s!"{tgt.name}/disc-don" g 811 .off true #[(0, 0)] .auto 2 true true
      if cmDon.hwx == cmNoDon.hwx then
        throw s!"{tgt.name}/disc-don: donated HWX bytes unexpectedly identical to non-donated HWX (missing donation sync wait)"
      validateDonationsHwxRaw aneDon cmDon.hwx cmDon.info #[(0, 0)]
      expectErrorContains s!"{tgt.name}/disc-reject-nodon" "unsafe BO aliasing (0 -> 0): reader task 0 does not happen-before writer task 1"
        (validateDonationsHwxRaw aneDon cmNoDon.hwx cmNoDon.info #[(0, 0)])
  ))

  -- 4h. Option A (`compileGraph` explicit opt-in for W-strip + manifest metadata) & MINOR 1 (`StripMode.auto` fallback to unstripped)
  tasks := tasks.push (fun () => checkOk "v2-strict Option A & auto fallback: allowWStrip opt-in on compileGraph, manifest metadata, and StripMode.auto fallback on W-strip broadcast & donated 64x128x128" (do
    -- Option A: compileGraph on 256x1x2048 diamond with stripMode=.auto
    let mkWSpec (allowW : Bool) : GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := 256, h := 1, w := 2048 } }]
      nodes := #[
        { id := "b0", inputs := #["x"], op := .pe1 .abs },
        { id := "b1", inputs := #["x"], op := .pe1 .square },
        { id := "b2", inputs := #["x"], op := .lut .relu },
        { id := "m0", inputs := #["b0", "b1"], op := .pe2 .add },
        { id := "m1", inputs := #["m0", "b2"], op := .pe2 .add },
        { id := "out", inputs := #["m1", "x"], op := .pe2 .add }
      ]
      stripMode := .auto
      allowWStrip := allowW
    }
    let cgDefault ← compileGraph (mkWSpec false)
    if cgDefault.stripCount != 1 || cgDefault.stripAxis != 2 || cgDefault.requiresNonNaNInputs != false then
      throw s!"Option A default allowWStrip=false: expected stripCount=1, stripAxis=2, requiresNonNaNInputs=false; got count={cgDefault.stripCount}, axis={cgDefault.stripAxis}, nonNaN={cgDefault.requiresNonNaNInputs}"
    let cgOptIn ← compileGraph (mkWSpec true)
    if cgOptIn.stripCount <= 1 || cgOptIn.stripAxis != 3 || cgOptIn.requiresNonNaNInputs != true then
      throw s!"Option A opt-in allowWStrip=true: expected stripCount>1, stripAxis=3, requiresNonNaNInputs=true; got count={cgOptIn.stripCount}, axis={cgOptIn.stripAxis}, nonNaN={cgOptIn.requiresNonNaNInputs}"

    -- MINOR 1a: broadcast add at C=256, H=1, W=2048 now activates W-strip (`stripAxis=3, stripCount>1, 0B scratch`)
    --           while genuinely ineligible H=1, W=2048 ops (`pePool`) still fall back safely to unstripped (`stripCount=1`)!
    let tyFull := mkTy 256 1 2048
    let tyBcast := mkTy 256 1 1
    let gBcastW : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", tyFull), (1, "b", tyBcast)]
      nodes := #[
        { name := "b0", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, tyFull)] },
        { name := "b1", op := .elemUnary .square, inputs := #[0], outputs := #[(3, tyFull)] },
        { name := "m0", op := .elemBinary .add, inputs := #[2, 3], outputs := #[(4, tyFull)] },
        { name := "out", op := .elemBinary .add, inputs := #[4, 1], outputs := #[(5, tyFull)] }
      ]
      outputs := #[5]
    }
    let (_, aneBcast, cmBcast) ← checkStrictMultiE2E "minor1-bcast-w-strip" gBcastW 901 .auto true #[] .auto 2 false false
    if aneBcast.stripAxis != 3 || aneBcast.stripCount <= 1 || cmBcast.machine.scratchBytes != 0 then
      throw s!"minor1-bcast-w-strip: expected W-strip with 0B scratch, got stripCount={aneBcast.stripCount}, axis={aneBcast.stripAxis}, scratch={cmBcast.machine.scratchBytes}"
    let gPoolW : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", tyFull)]
      nodes := #[
        { name := "p0", op := .pool .max 1 3 1 1 .same true, inputs := #[0], outputs := #[(1, tyFull)] },
        { name := "out", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, tyFull)] }
      ]
      outputs := #[2]
    }
    let (_, anePoolW, _) ← checkStrictMultiE2E "minor1-pool-w-fallback" gPoolW 903 .auto true #[] .auto 2 false false
    if anePoolW.stripCount != 1 then
      throw s!"minor1-pool-w-fallback: expected fallback to unstripped (stripCount=1), got stripCount={anePoolW.stripCount}, axis={anePoolW.stripAxis}"

    -- MINOR 1b: donated 64x128x128 graph under StripMode.auto (H-strip incompatible with donation; auto falls back to unstripped!)
    let tyBig := mkTy 64 128 128
    let gDonBig : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", tyBig)]
      nodes := #[
        { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, tyBig)] },
        { name := "b", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[1], outputs := #[(2, tyBig)] }
      ]
      outputs := #[2]
    }
    let (_, aneDonBig, cmDonBig) ← checkStrictMultiE2E "minor1-donated-64x128x128-fallback" gDonBig 902 .auto true #[(0, 0)] .auto 2 false false
    if aneDonBig.stripCount != 1 then
      throw s!"minor1-donated-64x128x128-fallback: expected fallback to unstripped (stripCount=1), got stripCount={aneDonBig.stripCount}, axis={aneDonBig.stripAxis}"
    if cmDonBig.machine.donations.size != 1 then
      throw s!"minor1-donated-64x128x128-fallback: expected 1 machine donation, got {cmDonBig.machine.donations.size}"
  ))

  -- 5. Positive real CNN end-to-end tests
  tasks := tasks.push (fun () => checkOk "v2-strict positive CNN: DnCNN-20 (20-layer 3x3 conv + residual skip) with StripMode.auto & bit-exact verification" (do
    -- 5a. Small DnCNN-20 verified bit-exact with both StripMode.auto (single strip) and StripMode.fixed 4 (multi-strip)
    let gSmall := mkDnCNN20 .h16 4 8 8
    let _ ← checkStrictE2E "h16/dncnn20-small-auto" gSmall 101 .auto true 2 true false
    let (_, aneFixed, _) ← checkStrictE2E "h16/dncnn20-small-fixed4" gSmall 102 (.fixed 4) true 2 true false
    if aneFixed.stripAxis != 2 || aneFixed.stripCount <= 1 then
      throw s!"h16/dncnn20-small-fixed4: expected H-strip (axis=2, count>1), got axis={aneFixed.stripAxis}, count={aneFixed.stripCount}"
    -- 5b. Larger DnCNN-20 (H16, C=16, H=144, W=256 -> 1.125 MiB/tensor, 2 live = 2.25 MiB > 2 MiB L2) triggering StripMode.auto H-strip cascade!
    let gAuto := mkDnCNN20 .h16 16 144 256
    let (_, aneAuto, _) ← checkStrictE2E "h16/dncnn20-auto-hstrip" gAuto 103 .auto true 2 false false
    if aneAuto.stripAxis != 2 || aneAuto.stripCount <= 1 then
      throw s!"h16/dncnn20-auto-hstrip: expected StripMode.auto to trigger H-strip, got axis={aneAuto.stripAxis}, count={aneAuto.stripCount}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v2-strict positive CNN: ResNet, MobileNet, and U-Net blocks bit-exact vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 5c. ResNet block: 7x7 s=2 stem -> 3x3 max_pool s=2 -> two 3x3 conv residual branch + skip add + relu
      checks := checks.push fun () => do
        let gResNet : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 3 16 16)]
          nodes := #[
            -- 7x7 s=2 stem: [1,3,16,16] -> [1,8,8,8]
            { name := "w_stem", op := .const (.fp16 (mkF16Bytes (8 * 3 * 49) 201)),
              inputs := #[], outputs := #[(1, { shape := #[8, 3, 7, 7], dtype := .fp16 })] },
            { name := "b_stem", op := .const (.fp16 (mkF16Bytes 8 202)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "stem", op := .conv 7 7 2 2 #[3, 3, 3, 3] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- 3x3 max_pool s=2 pad=1: [1,8,8,8] -> [1,8,4,4]
            { name := "mp", op := .pool .max 3 3 2 2 (.custom 1 1 1 1) true,
              inputs := #[3], outputs := #[(4, mkTy 8 4 4)] },
            -- Res block conv1 (3x3 + relu)
            { name := "w1", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 203)),
              inputs := #[], outputs := #[(5, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b1", op := .const (.fp16 (mkF16Bytes 8 204)),
              inputs := #[], outputs := #[(6, { shape := #[8], dtype := .fp16 })] },
            { name := "c1", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[4, 5, 6], outputs := #[(7, mkTy 8 4 4)] },
            -- Res block conv2 (3x3 linear)
            { name := "w2", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 205)),
              inputs := #[], outputs := #[(8, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b2", op := .const (.fp16 (mkF16Bytes 8 206)),
              inputs := #[], outputs := #[(9, { shape := #[8], dtype := .fp16 })] },
            { name := "c2", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none,
              inputs := #[7, 8, 9], outputs := #[(10, mkTy 8 4 4)] },
            -- Residual add + relu
            { name := "add", op := .elemBinary .add, inputs := #[10, 4], outputs := #[(11, mkTy 8 4 4)] },
            { name := "out", op := .lut .relu, inputs := #[11], outputs := #[(12, mkTy 8 4 4)] }
          ]
          outputs := #[12]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/resnet-block" gResNet 211 (checkUnmemo := false)
        pure ()

      -- 5d. MobileNet block: 3x3 depthwise + 1x1 pointwise + relu6 + 4x4 avg_pool
      checks := checks.push fun () => do
        let gMobile : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 8 8)]
          nodes := #[
            -- 3x3 depthwise conv (groups=8)
            { name := "w_dw", op := .const (.fp16 (mkF16Bytes (8 * 1 * 9) 301)),
              inputs := #[], outputs := #[(1, { shape := #[8, 1, 3, 3], dtype := .fp16 })] },
            { name := "b_dw", op := .const (.fp16 (mkF16Bytes 8 302)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "dw", op := .conv 3 3 1 1 #[1, 1, 1, 1] 8 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- 1x1 pointwise conv + relu6
            { name := "w_pw", op := .const (.fp16 (mkF16Bytes (12 * 8 * 1) 303)),
              inputs := #[], outputs := #[(4, { shape := #[12, 8, 1, 1], dtype := .fp16 })] },
            { name := "b_pw", op := .const (.fp16 (mkF16Bytes 12 304)),
              inputs := #[], outputs := #[(5, { shape := #[12], dtype := .fp16 })] },
            { name := "pw", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
              inputs := #[3, 4, 5], outputs := #[(6, mkTy 12 8 8)] },
            { name := "r6", op := .lut (.lut .relu6), inputs := #[6], outputs := #[(7, mkTy 12 8 8)] },
            -- 4x4 avg_pool s=2: [1,12,8,8] -> [1,12,3,3]
            { name := "ap", op := .pool .avg 4 4 2 2 (.custom 0 0 0 0) false,
              inputs := #[7], outputs := #[(8, mkTy 12 3 3)] }
          ]
          outputs := #[8]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mobilenet-block" gMobile 311 (checkUnmemo := false)
        pure ()

      -- 5e. U-Net block: 3x3 conv -> 2x2 max_pool s=2 -> cSlice + cConcat skip merge -> 1x1 conv
      checks := checks.push fun () => do
        let gUNet : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 8 8 8)]
          nodes := #[
            -- Encoder 3x3 conv + relu: [1,8,8,8] -> [1,8,8,8]
            { name := "w_enc", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 401)),
              inputs := #[], outputs := #[(1, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
            { name := "b_enc", op := .const (.fp16 (mkF16Bytes 8 402)),
              inputs := #[], outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
            { name := "enc", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[0, 1, 2], outputs := #[(3, mkTy 8 8 8)] },
            -- Downsample 2x2 max_pool s=2: [1,8,8,8] -> [1,8,4,4]
            { name := "down", op := .pool .max 2 2 2 2 (.custom 0 0 0 0) true,
              inputs := #[3], outputs := #[(4, mkTy 8 4 4)] },
            -- Split channels via cSlice: [1,8,4,4] -> [1,4,4,4] + [1,4,4,4]
            { name := "sl_a", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 4] #[1, 1, 1, 1],
              inputs := #[4], outputs := #[(5, mkTy 4 4 4)] },
            { name := "sl_b", op := .slice #[0, 4, 0, 0] #[1, 8, 4, 4] #[1, 1, 1, 1],
              inputs := #[4], outputs := #[(6, mkTy 4 4 4)] },
            -- Bottleneck 3x3 conv on branch b
            { name := "w_bot", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 403)),
              inputs := #[], outputs := #[(7, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
            { name := "b_bot", op := .const (.fp16 (mkF16Bytes 4 404)),
              inputs := #[], outputs := #[(8, { shape := #[4], dtype := .fp16 })] },
            { name := "bot", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
              inputs := #[6, 7, 8], outputs := #[(9, mkTy 4 4 4)] },
            -- Skip merge via cConcat: [1,4,4,4] ++ [1,4,4,4] -> [1,8,4,4]
            { name := "merge", op := .concat 1, inputs := #[5, 9], outputs := #[(10, mkTy 8 4 4)] },
            -- Output 1x1 conv
            { name := "w_out", op := .const (.fp16 (mkF16Bytes (4 * 8 * 1) 405)),
              inputs := #[], outputs := #[(11, { shape := #[4, 8, 1, 1], dtype := .fp16 })] },
            { name := "b_out", op := .const (.fp16 (mkF16Bytes 4 406)),
              inputs := #[], outputs := #[(12, { shape := #[4], dtype := .fp16 })] },
            { name := "out_conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
              inputs := #[10, 11, 12], outputs := #[(13, mkTy 4 4 4)] }
          ]
          outputs := #[13]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/unet-block" gUNet 411 (checkUnmemo := false)
        pure ()
    runChecks parallel checks
  ))


  -- 6. Dedicated regression: ALL 4 compilation entrypoints unconditionally fail closed with default options (no flag)
  tasks := tasks.push (fun () => checkOk "v2-strict unconditional fail-closed: lowerCoreToAne, compileAneProgram, compileGraph, and compileOnnx all reject unverified inputs with default options" (do
    let inTy := mkTy 4 12 12
    let outTy := mkTy 4 2 2
    -- MaxPool 10x10 stride=2 has kw=10 > 8 and is rejected immediately by resolvePoolBackend (15x8 cap);
    -- neChannelReduce .mean with C=16385 > 16384 passes lowering & Vane.Verify and is rejected by finalizeAneCompile
    let gPoolW10 : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", inTy)]
      nodes := #[{
        name := "pool10"
        op := .pool .max 10 10 2 2 .valid true
        inputs := #[0]
        outputs := #[(1, outTy)]
      }]
      outputs := #[1]
    }
    let gMeanBigC : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 16385 1 16)]
      nodes := #[{
        name := "mean_bigc"
        op := .reduce .mean #[1] true 0
        inputs := #[0]
        outputs := #[(1, mkTy 1 1 16)]
      }]
      outputs := #[1]
    }
    -- 1) lowerCoreToAne with default opts
    expectErrorContains "uncond-lowerCoreToAne-pool10" "exceeds weightless NE maximum 15x8"
      (Vane.Backend.LayoutSelect.lowerCoreToAne gPoolW10)
    expectErrorContains "uncond-lowerCoreToAne" "outside the formally verified fp16 DAG subset"
      (Vane.Backend.LayoutSelect.lowerCoreToAne gMeanBigC)
    -- 2) compileAneProgram with default args on raw unvalidated AneProgram
    let aneMeanBigC ← Vane.Backend.LayoutSelect.lowerCoreToAneRaw gMeanBigC {}
    expectErrorContains "uncond-compileAneProgram" "outside the formally verified fp16 DAG subset"
      (compileAneProgram aneMeanBigC .off false)
    -- 3) compileGraph with default GraphSpec (no strict flag)
    let gSpecPoolW10 : GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := 4, h := 12, w := 12 } }]
      nodes := #[{ id := "pool10", inputs := #["x"], op := .pool .max 10 10 2 2 .valid true }]
      outputs := #["pool10"]
    }
    expectErrorContains "uncond-compileGraph-pool10" "exceeds weightless NE maximum 15x8"
      (compileGraph gSpecPoolW10)
    let gSpecMeanBigC : GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := 16385, h := 1, w := 16 } }]
      nodes := #[{ id := "mean_bigc", inputs := #["x"], op := .reduce .mean { reduceC := true } }]
      outputs := #["mean_bigc"]
    }
    expectErrorContains "uncond-compileGraph" "outside the formally verified fp16 DAG subset"
      (compileGraph gSpecMeanBigC)
    -- 4) compileOnnxBytes rejects unsupported ONNX ops unconditionally
    let onnxPoolW10 := pbWrapModel 17
      (pbGraph "pool_w10_uncond"
        #[pbVI "x" #[1, 4, 12, 12]]
        #[pbVI "y" #[1, 4, 2, 2]]
        #[]
        #[pbNode "MaxPool" "pool10" #["x"] #["y"]
            #[pbAttrInts "kernel_shape" #[10, 10], pbAttrInts "strides" #[2, 2]]])
    expectErrorContains "uncond-compileOnnx" "FLOAT16"
      (compileOnnxBytes onnxPoolW10 { target := .h16 })
  ))

  tasks := tasks ++ lutStrictTasks parallel
  tasks := tasks ++ reduceStrictTasks parallel
  tasks := tasks ++ matmulViewStrictTasks parallel
  tasks := tasks ++ fusionStrictTasks parallel
  tasks := tasks ++ constBinaryStrictTasks parallel
  tasks := tasks ++ generalViewStrictTasks parallel
  tasks := tasks ++ compositeUnaryAndNoOpStrictTasks parallel
  tasks := tasks ++ logical2D3DStrictTasks parallel
  tasks := tasks ++ quantWeightsStrictTasks parallel
  tasks := tasks ++ quantLutStrictTasks parallel
  tasks := tasks ++ wStripBroadcastStrictTasks parallel

  runTasks parallel tasks

end VerifiedTests
