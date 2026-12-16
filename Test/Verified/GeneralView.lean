module

public import Test.Harness
import Test.Verified.Common
import Vane.Backend.LayoutSelect
import Vane.Backend.MemoryPlan
import Vane.Backend.ValidateStripDag
import Vane.Backend.ValidateWStripDag

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Spec

/-!
# Slice 4 Strict Verified Tests — General 4D `slice`, H/W `concat`, and Wide (`W > 128`) Constants

Exercises:
1. Positive E2E `--strict-verified` CoreIR → HWX → `Machine.runProgram` bit-exact tests:
   - General 4D `slice` (H-axis contiguous & strided `sH=2`, W-axis 64B-aligned `w0=32/64` incl.
     non-multiple-of-32 output width `W_out=13`, strided C-axis `sC=2` + singleton-dim canonical
     step edge cases `c_out=1, sC=3` and `h_out=1, sH=3`, combined multi-axis C+H+W slice).
   - General 4D `concat` along H (`axis=2`, 2-way and 3-way with varying H incl. `h=1`) and W
     (`axis=3`, 2-way and 3-way with 64B-aligned prefix starts `0, 32, 64` incl. trailing
     non-multiple-of-32 width `32 + 32 + 13 = 77` and `c=1`/`h=1` shapes).
   - Wide (`W > 128`) materialized 4D constants (`W = 135, 140, 160, 192, 256`) in `elemBinary`
     (`add`, `mul`, `div`), including cache reuse across two consumers.
   - Composed end-to-end graphs (W-slice + PE/NE op + W-concat; H-slice + 3x3 conv + H-concat).
2. Dedicated pinned-error-substring negative tests for every new validator rejection rule in
   `ValidateDag`, `ValidateCoreToAne`, `ValidateStripDag`, `ValidateWStripDag`, and strict E2E.
-/

namespace VerifiedTests

private def f16WordsToBytesGV (ws : Array UInt16) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
    for w in ws do
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def mkQ15SafeWords (count seed : Nat) : Array UInt16 :=
  let pal : Array UInt16 := #[
    0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0xc000,
    0x3400, 0xb400, 0x4200, 0xc200, 0x3e00, 0xbe00
  ]
  Array.ofFn (n := count) fun i => pal[(i.val * 7 + seed * 3 + 1) % pal.size]!

/-- Group 1: General 4D `slice` (H, W, strided C/H, singleton canonical step, combined C+H+W). -/
private def checkGeneralSlice4D (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 1a. Contiguous H-axis slice: [1, 4, 6, 8] -> [1, 4, 3, 8] (h0=2, h1=5, sH=1)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 6 8)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
          { name := "sl_h", op := .slice #[0, 0, 2, 0] #[1, 4, 5, 8] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 4 3 8)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-h-contig" g 4101
      pure ()

    -- 1b. Strided H-axis slice: [1, 4, 7, 8] -> [1, 4, 3, 8] (h0=1, h1=7, sH=2)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 7 8)]
        nodes := #[
          { name := "norm", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 7 8)] },
          { name := "sl_h_stride", op := .slice #[0, 0, 1, 0] #[1, 4, 7, 8] #[1, 1, 2, 1],
            inputs := #[1], outputs := #[(2, mkTy 4 3 8)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-h-strided" g 4102
      pure ()

    -- 1c. W-axis slice at w0=32 with non-multiple-of-32 output width W_out=13: [1, 3, 4, 64] -> [1, 3, 4, 13]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 3 4 64)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 3 4 64)] },
          { name := "sl_w32", op := .slice #[0, 0, 0, 32] #[1, 3, 4, 45] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 3 4 13)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-w32-odd13" g 4103
      pure ()

    -- 1d. W-axis slice at w0=64 with W_out=13: [1, 2, 3, 80] -> [1, 2, 3, 13]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 3 80)]
        nodes := #[
          { name := "norm", op := .elemUnary .square, inputs := #[0], outputs := #[(1, mkTy 2 3 80)] },
          { name := "sl_w64", op := .slice #[0, 0, 0, 64] #[1, 2, 3, 77] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 2 3 13)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-w64-odd13" g 4104
      pure ()

    -- 1e. Strided C-axis slice (sC=2): [1, 7, 3, 8] -> [1, 3, 3, 8] (c0=1, c1=7, sC=2)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 7 3 8)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 7 3 8)] },
          { name := "sl_c_stride", op := .slice #[0, 1, 0, 0] #[1, 7, 3, 8] #[1, 2, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 3 3 8)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-c-strided" g 4105
      pure ()

    -- 1f. Singleton-dim canonical step edge case: c_out=1 with sC=3 (c0=2, c1=4, sC=3 -> ceilDiv 2 3 = 1)
    --     and h_out=1 with sH=3 (h0=1, h1=3, sH=3 -> ceilDiv 2 3 = 1)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 5 4 8)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 5 4 8)] },
          { name := "sl_sing_c", op := .slice #[0, 2, 0, 0] #[1, 4, 4, 8] #[1, 3, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 1 4 8)] },
          { name := "sl_sing_h", op := .slice #[0, 0, 1, 0] #[1, 1, 3, 8] #[1, 1, 3, 1],
            inputs := #[2], outputs := #[(3, mkTy 1 1 8)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-singleton-canonical-step" g 4106
      pure ()

    -- 1g. Combined multi-axis C+H+W slice: c0=1, h0=1, w0=32, sC=2, sH=2, sW=1
    --     [1, 6, 6, 48] -> [1, 3, 3, 13]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 6 6 48)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 6 6 48)] },
          { name := "sl_chw", op := .slice #[0, 1, 1, 32] #[1, 6, 6, 45] #[1, 2, 2, 1],
            inputs := #[1], outputs := #[(2, mkTy 3 3 13)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/slice4d-combined-chw" g 4107
      pure ()
  runChecks parallel checks

/-- Group 2: General 4D `concat` along H (`axis=2`) and W (`axis=3`). -/
private def checkGeneralHwConcat (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 2a. 2-way H-concat: [1, 4, 2, 8] ++ [1, 4, 3, 8] -> [1, 4, 5, 8]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 3 8)]
        nodes := #[
          { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
          { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 3 8)] },
          { name := "cat_h2", op := .concat 2, inputs := #[2, 3], outputs := #[(4, mkTy 4 5 8)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/hwconcat-h-2way" g 4201
      pure ()

    -- 2b. 3-way H-concat with varying H incl. h=1: [1, 3, 1, 10] ++ [1, 3, 3, 10] ++ [1, 3, 2, 10] -> [1, 3, 6, 10]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 3 1 10), (1, "b", mkTy 3 3 10), (2, "c", mkTy 3 2 10)]
        nodes := #[
          { name := "na", op := .lut .relu, inputs := #[0], outputs := #[(3, mkTy 3 1 10)] },
          { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy 3 3 10)] },
          { name := "nc", op := .elemUnary .square, inputs := #[2], outputs := #[(5, mkTy 3 2 10)] },
          { name := "cat_h3", op := .concat 2, inputs := #[3, 4, 5], outputs := #[(6, mkTy 3 6 10)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/hwconcat-h-3way" g 4202
      pure ()

    -- 2c. 2-way W-concat: [1, 3, 2, 32] ++ [1, 3, 2, 16] -> [1, 3, 2, 48]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 3 2 32), (1, "b", mkTy 3 2 16)]
        nodes := #[
          { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 3 2 32)] },
          { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 3 2 16)] },
          { name := "cat_w2", op := .concat 3, inputs := #[2, 3], outputs := #[(4, mkTy 3 2 48)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/hwconcat-w-2way" g 4203
      pure ()

    -- 2d. 3-way W-concat with 64B-aligned prefix starts 0, 32, 64 and trailing width 13: 32 + 32 + 13 = 77
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 3 2 32), (1, "b", mkTy 3 2 32), (2, "c", mkTy 3 2 13)]
        nodes := #[
          { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy 3 2 32)] },
          { name := "nb", op := .lut .relu, inputs := #[1], outputs := #[(4, mkTy 3 2 32)] },
          { name := "nc", op := .elemUnary .square, inputs := #[2], outputs := #[(5, mkTy 3 2 13)] },
          { name := "cat_w3", op := .concat 3, inputs := #[3, 4, 5], outputs := #[(6, mkTy 3 2 77)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/hwconcat-w-3way-odd13" g 4204
      pure ()

    -- 2e. 3-way W-concat with h=1 (exercises singleton-H rowStride in preservation proof): [1, 4, 1, 32+32+13]
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 4 1 32), (1, "b", mkTy 4 1 32), (2, "c", mkTy 4 1 13)]
        nodes := #[
          { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy 4 1 32)] },
          { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy 4 1 32)] },
          { name := "nc", op := .elemUnary .abs, inputs := #[2], outputs := #[(5, mkTy 4 1 13)] },
          { name := "cat_w3_h1", op := .concat 3, inputs := #[3, 4, 5], outputs := #[(6, mkTy 4 1 77)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/hwconcat-w-3way-h1" g 4205
      pure ()
  runChecks parallel checks

/-- Group 3: Wide (`W > 128`) materialized 4D constants (`W = 135, 140, 160, 192, 256`)
    in `add`, `mul`, `div`, including cache reuse. -/
private def checkWideMaterializedConst (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 3a. W = 160 in `add` (2 chunks: 128 + 32)
    checks := checks.push fun () => do
      let ws := mkQ15SafeWords (2 * 2 * 160) 11
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 2 160)]
        nodes := #[
          { name := "c160", op := .const (.fp16 (f16WordsToBytesGV ws)),
            inputs := #[], outputs := #[(1, { shape := #[1, 2, 2, 160], dtype := .fp16 })] },
          { name := "add160", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 160)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/wide-const-w160-add" g 4301 (checkUnmemo := false)
      pure ()

    -- 3b. W = 192 in `mul` (2 chunks: 128 + 64) with broadcast `[1, 1, 1, 192]` -> `[1, 2, 2, 192]`
    checks := checks.push fun () => do
      let ws := mkQ15SafeWords 192 22
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 2 192)]
        nodes := #[
          { name := "c192", op := .const (.fp16 (f16WordsToBytesGV ws)),
            inputs := #[], outputs := #[(1, { shape := #[192], dtype := .fp16 })] },
          { name := "mul192", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 192)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/wide-const-w192-mul-bcast" g 4302 (checkUnmemo := false)
      pure ()

    -- 3c. W = 256 in `div` (2 chunks: 128 + 128) + cache reuse across two binary ops (`add` then `div`)
    checks := checks.push fun () => do
      let ws := mkQ15SafeWords (2 * 1 * 256) 33
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 1 256)]
        nodes := #[
          { name := "c256", op := .const (.fp16 (f16WordsToBytesGV ws)),
            inputs := #[], outputs := #[(1, { shape := #[1, 2, 1, 256], dtype := .fp16 })] },
          { name := "add256", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 1 256)] },
          { name := "div256", op := .elemBinary .div, inputs := #[2, 1], outputs := #[(3, mkTy 2 1 256)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/wide-const-w256-div-cached" g 4303 (checkUnmemo := false)
      pure ()

    -- 3d. Non-multiple-of-32 trailing width W = 140 (128 + 12) and W = 135 (128 + 7)
    checks := checks.push fun () => do
      let ws140 := mkQ15SafeWords (2 * 2 * 140) 44
      let g140 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 2 140)]
        nodes := #[
          { name := "c140", op := .const (.fp16 (f16WordsToBytesGV ws140)),
            inputs := #[], outputs := #[(1, { shape := #[1, 2, 2, 140], dtype := .fp16 })] },
          { name := "add140", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 140)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/wide-const-w140-add" g140 4304 (checkUnmemo := false)
      let ws135 := mkQ15SafeWords 135 55
      let g135 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 1 135)]
        nodes := #[
          { name := "c135", op := .const (.fp16 (f16WordsToBytesGV ws135)),
            inputs := #[], outputs := #[(1, { shape := #[135], dtype := .fp16 })] },
          { name := "mul135", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, mkTy 2 1 135)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/wide-const-w135-mul" g135 4305 (checkUnmemo := false)
      pure ()
  runChecks parallel checks

/-- Group 4: End-to-end composed graphs (W-slice + PE/NE op + W-concat; H-slice + conv + H-concat). -/
private def checkComposedGeneralViews (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 4a. W-slice + PE/NE op + W-concat: [1, 3, 2, 77] -> slice [0..32], [32..64], [64..77] -> ops -> W-concat
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 3 2 77)]
        nodes := #[
          { name := "norm", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 3 2 77)] },
          { name := "w0", op := .slice #[0, 0, 0, 0] #[1, 3, 2, 32] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 3 2 32)] },
          { name := "w1", op := .slice #[0, 0, 0, 32] #[1, 3, 2, 64] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(3, mkTy 3 2 32)] },
          { name := "w2", op := .slice #[0, 0, 0, 64] #[1, 3, 2, 77] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(4, mkTy 3 2 13)] },
          { name := "op0", op := .elemUnary .square, inputs := #[2], outputs := #[(5, mkTy 3 2 32)] },
          { name := "op1", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(6, mkTy 3 2 32)] },
          { name := "op2", op := .elemUnary .abs, inputs := #[4], outputs := #[(7, mkTy 3 2 13)] },
          { name := "join_w", op := .concat 3, inputs := #[5, 6, 7], outputs := #[(8, mkTy 3 2 77)] }
        ]
        outputs := #[8]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/composed-wslice-op-wconcat" g 4401 (checkUnmemo := false)
      pure ()

    -- 4b. H-slice + 3x3 conv + H-concat: [1, 4, 6, 8] -> slice [0..3], [3..6] -> 3x3 conv -> H-concat
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 6 8)]
        nodes := #[
          { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
          { name := "h_top", op := .slice #[0, 0, 0, 0] #[1, 4, 3, 8] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(2, mkTy 4 3 8)] },
          { name := "h_bot", op := .slice #[0, 0, 3, 0] #[1, 4, 6, 8] #[1, 1, 1, 1],
            inputs := #[1], outputs := #[(3, mkTy 4 3 8)] },
          { name := "w_c", op := .const (.fp16 (mkF16Bytes (4 * 4 * 9) 441)),
            inputs := #[], outputs := #[(4, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b_c", op := .const (.fp16 (mkF16Bytes 4 442)),
            inputs := #[], outputs := #[(5, { shape := #[4], dtype := .fp16 })] },
          { name := "conv_top", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu,
            inputs := #[2, 4, 5], outputs := #[(6, mkTy 4 3 8)] },
          { name := "conv_bot", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none,
            inputs := #[3, 4, 5], outputs := #[(7, mkTy 4 3 8)] },
          { name := "join_h", op := .concat 2, inputs := #[6, 7], outputs := #[(8, mkTy 4 6 8)] }
        ]
        outputs := #[8]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/composed-hslice-conv-hconcat" g 4402 (checkUnmemo := false)
      pure ()
  runChecks parallel checks

/-- Group 5: Pinned-error-message negative tests for EVERY new validator rejection rule
    (`ValidateDag`, `ValidateCoreToAne`, `ValidateStripDag`, `ValidateWStripDag`, and strict E2E). -/
private def checkGeneralViewNegative : Except String Unit := do
  -- Setup 1: valid compiled `.slice4D` program (H-slice [1, 4, 6, 8] -> [1, 4, 3, 8])
  let gSlice : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 6 8)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
      { name := "sl_h", op := .slice #[0, 0, 2, 0] #[1, 4, 5, 8] #[1, 1, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 4 3 8)] }
    ]
    outputs := #[2]
  }
  let (aneSl, _, cmSl) ← checkStrictE2E "neg-setup-slice4d" gSlice 4501 (checkRun := false)
  let textSl ← readSlice cmSl.hwx cmSl.info.textSection.offset.toNat cmSl.info.textSection.size.toNat
  let tasksSl ← decodeTaskStream cmSl.info.target textSl
  let some taskPeSl := tasksSl[0]? | throw "neg-setup-slice4d: missing task 0"
  let some taskSlView := tasksSl[1]? | throw "neg-setup-slice4d: missing task 1"
  let some out0Sl := (cmSl.info.surfaces.filter (·.direction == .output))[0]? | throw "neg-setup-slice4d: missing out0"
  let some in0Sl := (cmSl.info.surfaces.filter (·.direction == .input))[0]? | throw "neg-setup-slice4d: missing in0"
  let inDimsSl : TensorDims := { c := 4, h := 6, w := 8 }
  let outDimsSl : TensorDims := { c := 4, h := 3, w := 8 }
  let inRegSl : Machine.MemRegion := inputSurfRegion in0Sl inDimsSl
  let slNode : DagAneNode := .slice4D 1 2 inDimsSl outDimsSl 0 2 0 1 1

  -- (1) ValidateDag `.slice4D` rejection rules
  expectErrorContains "validateDag-slice4D-not-live"
    "slice4D input value 99 is not live"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1
      (.slice4D 99 2 inDimsSl outDimsSl 0 2 0 1 1) taskSlView [])
  expectErrorContains "validateDag-slice4D-dims-mismatch"
    "slice4D input value 1 dims mismatch"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNode taskSlView
      [(1, inRegSl, { c := 2, h := 6, w := 8 }, true)])
  expectErrorContains "validateDag-slice4D-unnormed"
    "slice4D requires neNorm-normalized input 1"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNode taskSlView
      [(1, inRegSl, inDimsSl, false)])
  let hcwReg : Machine.MemRegion := {
    target := .scratch 0
    port := { layout := .hcw, base := 0, chanStride := 64, rowStride := 256 }
  }
  expectErrorContains "validateDag-slice4D-non-chw"
    "slice4D source must have CHW layout"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNode taskSlView
      [(1, hcwReg, inDimsSl, true)])
  let l2ChwReg : Machine.MemRegion := {
    target := .l2
    port := { layout := .chw, base := 0, chanStride := surfPlane inDimsSl, rowStride := surfRow inDimsSl }
  }
  expectErrorContains "validateDag-slice4D-l2-src"
    "slice4D source cannot be L2-resident"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNode taskSlView
      [(1, l2ChwReg, inDimsSl, true)])
  let badStrideReg : Machine.MemRegion := {
    target := inRegSl.target
    port := { layout := .chw, base := 0, chanStride := surfPlane inDimsSl + 64, rowStride := surfRow inDimsSl }
  }
  expectErrorContains "validateDag-slice4D-stride-mismatch"
    "slice4D source strides do not match packed CHW layout"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNode taskSlView
      [(1, badStrideReg, inDimsSl, true)])
  expectErrorContains "validateDag-slice4D-non-neView-task"
    "expected NE view task for slice4D"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 0 slNode taskPeSl
      [(1, inRegSl, inDimsSl, true)])
  -- Source region mismatch (wrong h0=1 vs compiled task h0=2)
  let slNodeBadOff : DagAneNode := .slice4D 1 2 inDimsSl outDimsSl 0 1 0 1 1
  let locAfterPe ← validateDagStep cmSl.hwx cmSl.info out0Sl tasksSl.size (fun _ => 99) 0 0
    (.unary 0 1 inDimsSl .peAbs) taskPeSl [(0, inRegSl, inDimsSl, false)]
  expectErrorContains "validateDag-slice4D-src-region-mismatch"
    "NE view source port region mismatch"
    (validateDagNodeTask cmSl.hwx cmSl.info out0Sl tasksSl.size 1 slNodeBadOff taskSlView locAfterPe)
  -- `forbidOutputSurf = true` on `.slice4D` writing directly to outputSurf
  expectErrorContains "validateDag-slice4D-forbidOutputSurf"
    "output surface destination forbidden in this context"
    (validateDagStep cmSl.hwx cmSl.info out0Sl tasksSl.size (fun _ => 99) 1 1
      slNode taskSlView locAfterPe (forbidOutputSurf := true))

  -- Setup 2: valid compiled `.hwConcat` programs (H-concat and W-concat)
  let gHCat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 3 8)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 3 8)] },
      { name := "cat_h", op := .concat 2, inputs := #[2, 3], outputs := #[(4, mkTy 4 5 8)] }
    ]
    outputs := #[4]
  }
  let (aneHC, _, cmHC) ← checkStrictE2E "neg-setup-hwconcat-h" gHCat 4502 (checkRun := false)
  let textHC ← readSlice cmHC.hwx cmHC.info.textSection.offset.toNat cmHC.info.textSection.size.toNat
  let tasksHC ← decodeTaskStream cmHC.info.target textHC
  let some tPeA := tasksHC[0]? | throw "neg-setup-hwconcat-h: missing task 0"
  let some tPeB := tasksHC[1]? | throw "neg-setup-hwconcat-h: missing task 1"
  let some tCatH0 := tasksHC[2]? | throw "neg-setup-hwconcat-h: missing task 2"
  let some tCatH1 := tasksHC[3]? | throw "neg-setup-hwconcat-h: missing task 3"
  let some out0HC := (cmHC.info.surfaces.filter (·.direction == .output))[0]? | throw "neg-setup-hwconcat-h: missing out0"
  let insHC := cmHC.info.surfaces.filter (·.direction == .input)
  let some in0HC := insHC[0]? | throw "neg-setup-hwconcat-h: missing in0"
  let some in1HC := insHC[1]? | throw "neg-setup-hwconcat-h: missing in1"
  let dA : TensorDims := { c := 4, h := 2, w := 8 }
  let dB : TensorDims := { c := 4, h := 3, w := 8 }
  let dOutH : TensorDims := { c := 4, h := 5, w := 8 }
  let loc0HC : LiveLocMap := [(0, inputSurfRegion in0HC dA, dA, false), (1, inputSurfRegion in1HC dB, dB, false)]
  let loc1HC ← validateDagStep cmHC.hwx cmHC.info out0HC tasksHC.size (fun _ => 99) 0 0 (.unary 0 2 dA .peAbs) tPeA loc0HC
  let loc2HC ← validateDagStep cmHC.hwx cmHC.info out0HC tasksHC.size (fun _ => 99) 1 1 (.unary 1 3 dB .peAbs) tPeB loc1HC
  let some (regA, _, _) := lookupLoc loc2HC 2 | throw "neg-setup-hwconcat-h: missing regA"
  let some (regB, _, _) := lookupLoc loc2HC 3 | throw "neg-setup-hwconcat-h: missing regB"
  let locCatOnly : LiveLocMap := [(2, regA, dA, true), (3, regB, dB, true)]

  -- (2) ValidateDag `.hwConcat` rejection rules
  expectErrorContains "validateDag-hwConcat-first-not-live"
    "hwConcat input value 99 is not live"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [99, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-not-live"
    "hwConcat input value 98 is not live"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 98] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-first-dims-mismatch"
    "hwConcat first input dims mismatch"
    (validateDagMatHwConcat cmHC.info out0HC [(2, regA, { c := 2, h := 2, w := 8 }, true), (3, regB, dB, true)]
      [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-dims-mismatch"
    "hwConcat input value 3 dims mismatch"
    (validateDagMatHwConcat cmHC.info out0HC [(2, regA, dA, true), (3, regB, { c := 2, h := 3, w := 8 }, true)]
      [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-first-unnormed"
    "hwConcat requires neNorm-normalized input 2"
    (validateDagMatHwConcat cmHC.info out0HC [(2, regA, dA, false), (3, regB, dB, true)]
      [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-unnormed"
    "hwConcat requires neNorm-normalized input 3"
    (validateDagMatHwConcat cmHC.info out0HC [(2, regA, dA, true), (3, regB, dB, false)]
      [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-first-non-neView"
    "expected NE view task for hwConcat"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] dOutH 2 2 [tPeA, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-non-neView"
    "expected NE view task for hwConcat"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tPeB])
  -- Duplicate register write rejection on first slice (ValidateDag.lean:1401) and rest slice (:1363)
  let some w0Dup := tCatH0.writes[0]? | throw "neg-setup-hwconcat-h: empty tCatH0.writes"
  let some w1Dup := tCatH1.writes[0]? | throw "neg-setup-hwconcat-h: empty tCatH1.writes"
  let tCatH0Dup : DecodedTask := { tCatH0 with writes := tCatH0.writes.push w0Dup }
  let tCatH1Dup : DecodedTask := { tCatH1 with writes := tCatH1.writes.push w1Dup }
  expectErrorContains "validateDag-hwConcat-first-dup-reg-write"
    "DAG validator (task 2): duplicate register write"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] dOutH 2 2 [tCatH0Dup, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-dup-reg-write"
    "DAG validator (task 3): duplicate register write"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1Dup])
  expectErrorContains "validateDag-hwConcat-task-count-mismatch"
    "hwConcat task count mismatch"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] dOutH 2 2 [tCatH0])
  expectErrorContains "validateDag-hwConcat-empty"
    "hwConcat requires >= 2 inputs and matching tasks"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [] [] dOutH 2 2 [])
  -- H-concat slice destination mismatch (wrong outDims.h=6 so chanStride disagrees on slice 0, and wrong slice 1 task!)
  expectErrorContains "validateDag-hwConcat-first-dst-mismatch"
    "hwConcat first slice destination mismatch"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 3] [dA, dB] { c := 4, h := 6, w := 8 } 2 2 [tCatH0, tCatH1])
  expectErrorContains "validateDag-hwConcat-rest-dst-mismatch-h"
    "hwConcat slice destination mismatch"
    (validateDagMatHwConcat cmHC.info out0HC locCatOnly [2, 2] [dA, dA] dOutH 2 2 [tCatH0, tCatH0])
  -- W-concat slice destination mismatch
  let gWCat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 3 2 32), (1, "b", mkTy 3 2 16)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 3 2 32)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 3 2 16)] },
      { name := "cat_w", op := .concat 3, inputs := #[2, 3], outputs := #[(4, mkTy 3 2 48)] }
    ]
    outputs := #[4]
  }
  let (aneWC, _, cmWC) ← checkStrictE2E "neg-setup-hwconcat-w" gWCat 4504 (checkRun := false)
  let textWC ← readSlice cmWC.hwx cmWC.info.textSection.offset.toNat cmWC.info.textSection.size.toNat
  let tasksWC ← decodeTaskStream cmWC.info.target textWC
  let some tWPeA := tasksWC[0]? | throw "neg-setup-hwconcat-w: missing task 0"
  let some tWPeB := tasksWC[1]? | throw "neg-setup-hwconcat-w: missing task 1"
  let some tCatW0 := tasksWC[2]? | throw "neg-setup-hwconcat-w: missing task 2"
  let some out0WC := (cmWC.info.surfaces.filter (·.direction == .output))[0]? | throw "neg-setup-hwconcat-w: missing out0"
  let insWC := cmWC.info.surfaces.filter (·.direction == .input)
  let some in0WC := insWC[0]? | throw "neg-setup-hwconcat-w: missing in0"
  let some in1WC := insWC[1]? | throw "neg-setup-hwconcat-w: missing in1"
  let dWA : TensorDims := { c := 3, h := 2, w := 32 }
  let dWB : TensorDims := { c := 3, h := 2, w := 16 }
  let dOutW : TensorDims := { c := 3, h := 2, w := 48 }
  let loc0WC : LiveLocMap := [(0, inputSurfRegion in0WC dWA, dWA, false), (1, inputSurfRegion in1WC dWB, dWB, false)]
  let loc1WC ← validateDagStep cmWC.hwx cmWC.info out0WC tasksWC.size (fun _ => 99) 0 0 (.unary 0 2 dWA .peAbs) tWPeA loc0WC
  let loc2WC ← validateDagStep cmWC.hwx cmWC.info out0WC tasksWC.size (fun _ => 99) 1 1 (.unary 1 3 dWB .peAbs) tWPeB loc1WC
  let some (regWA, _, _) := lookupLoc loc2WC 2 | throw "neg-setup-hwconcat-w: missing regWA"
  let some (regWB, _, _) := lookupLoc loc2WC 3 | throw "neg-setup-hwconcat-w: missing regWB"
  let locWCat : LiveLocMap := [(2, regWA, dWA, true), (3, regWB, dWB, true)]
  -- Swap `tCatW1` with `tCatW0` (wrong base offset for W-concat second slice) -> slice destination mismatch
  expectErrorContains "validateDag-hwConcat-rest-dst-mismatch-w"
    "hwConcat slice destination mismatch"
    (validateDagMatHwConcat cmWC.info out0WC locWCat [2, 2] [dWA, dWA] dOutW 3 2 [tCatW0, tCatW0])
  -- Non-CHW / L2 destination check on hwConcat: compile a genuine L2-dst `.neView` (`w_slice`) task!
  let sh4A : Shape4D := { n := 1, c := 4, h := 2, w := 8 }
  let vpWSl ← planSlice sh4A #[0, 0, 0, 0] #[1, 4, 2, 8] #[1, 1, 1, 1]
  let aneWSlL2 : AneProgram := {
    graph := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 2 8)]
      nodes := #[
        { name := "wsl", op := .dmaView (dmaViewSpecFromPlan sh4A vpWSl (aliasable := false)) "w_slice",
          inputs := #[0], outputs := #[(1, mkTy 4 2 8)] },
        { name := "abs", op := .pe (.unary .abs),
          inputs := #[1], outputs := #[(2, mkTy 4 2 8)] }
      ]
      outputs := #[2]
    }
    nodeMeta := #[{ logicalId := "wsl" }, { logicalId := "abs" }]
  }
  let mpL2 ← Vane.Backend.MemoryPlan.planMemory aneWSlL2
  let cmL2 ← syncAndEmit mpL2
  let textL2 ← readSlice cmL2.hwx cmL2.info.textSection.offset.toNat cmL2.info.textSection.size.toNat
  let tasksL2 ← decodeTaskStream cmL2.info.target textL2
  let some tWSlL2 := tasksL2[0]? | throw "neg-setup-l2-neview: missing task 0"
  let some out0L2 := (cmL2.info.surfaces.filter (·.direction == .output))[0]? | throw "neg-setup-l2-neview: missing out0"
  let some in0L2 := (cmL2.info.surfaces.filter (·.direction == .input))[0]? | throw "neg-setup-l2-neview: missing in0"
  let locL2 : LiveLocMap := [(0, inputSurfRegion in0L2 dA, dA, true)]
  -- `tWSlL2` is a compiler-emitted `.neView` copy writing to L2 (`.hcw`, `.l2`) -> rejected by CHW layout check!
  expectErrorContains "validateDag-hwConcat-non-chw-l2-dst"
    "hwConcat destination must have CHW layout"
    (validateDagMatHwConcat cmL2.info out0L2 locL2 [0, 0] [dA, dA] { c := 4, h := 4, w := 8 } 2 0 [tWSlL2, tWSlL2])
  -- Disjointness / live overlap: put output surface region in live map so `checkDisjointAll parentReg` rejects!
  let overlapLoc : LiveLocMap := (77, outputSurfRegionAt out0HC dOutH 0, dOutH, true) :: locCatOnly
  expectErrorContains "validateDag-hwConcat-live-overlap"
    "overlaps live value 77"
    (validateDagMatHwConcat cmHC.info out0HC overlapLoc [2, 3] [dA, dB] dOutH 2 2 [tCatH0, tCatH1])
  -- `forbidOutputSurf = true` on `.hwConcat` in `validateDagStepsWithCont`
  expectErrorContains "validateDag-hwConcat-forbidOutputSurf"
    "hwConcat output surface destination forbidden in this context"
    (validateDagStepsWithCont cmHC.hwx cmHC.info out0HC tasksHC.size (fun _ => 99)
      (fun _ _ locF => .ok locF) 2 2 [.hwConcat [2, 3] 4 [dA, dB] dOutH 2] [tCatH0, tCatH1] locCatOnly
      (forbidOutputSurf := true))
  -- Also verify `validateDagNodeTask` rejects standalone `.hwConcat`
  expectErrorContains "validateDag-hwConcat-standalone-internal"
    "internal error: cSlice/cConcat/hwConcat/matmulJoin handled directly in validateDagSteps"
    (validateDagNodeTask cmHC.hwx cmHC.info out0HC tasksHC.size 2
      (.hwConcat [2, 3] 4 [dA, dB] dOutH 2) tCatH0 locCatOnly)

  -- (3) ValidateCoreToAne: missing matching CoreIR `.slice4D` and `.hwConcat`
  expectErrorContains "validateCoreToAne-slice4D-missing"
    "no matching CoreIR slice4D"
    (findMatchingCoreNodes [.slice4D 0 1 inDimsSl outDimsSl 0 1 0 1 1]
      (.slice4D 0 1 inDimsSl outDimsSl 0 2 0 1 1) [(0, 0)])
  expectErrorContains "validateCoreToAne-hwConcat-missing"
    "no matching CoreIR hwConcat"
    (findMatchingCoreNodes [.hwConcat [0, 1] 2 [dA, dB] dOutH 2]
      (.hwConcat [0, 1] 2 [dA, dB] dOutH 3) [(0, 0), (1, 1)])
  expectErrorContains "validateCoreToAne-slice4D-wrong-graph"
    "no matching CoreIR slice4D"
    (validateCoreToAne gSlice { aneSl with graph := { aneSl.graph with nodes := aneSl.graph.nodes.map fun n =>
      if n.name == "sl_h" then
        match n.op with
        | .dmaView desc lbl => { n with op := .dmaView { desc with srcBaseOff := surfRow inDimsSl } lbl }
        | _ => n
      else n } })

  -- (4) ValidateStripDag (H-strip): both `dagNodeStripRadius` (direct & via `validateMultiStripDagHwx`)
  --     AND `validateStripNodeTask` reject `.slice4D` and `.hwConcat`
  expectErrorContains "validateStripDag-slice4D-radius-direct"
    "strip DAG validator: slice4D is not eligible for H-strip"
    (dagNodeStripRadius 6 8 slNode)
  let gSlCStrH4 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
      { name := "sl_c", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 2, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 2 4 8)] }
    ]
    outputs := #[2]
  }
  let (aneSlC, _, cmSlC) ← checkStrictE2E "neg-setup-hstrip-slice4d" gSlCStrH4 4507 (checkRun := false)
  expectErrorContains "validateStripDag-slice4D-radius"
    "strip DAG validator: slice4D is not eligible for H-strip"
    (validateMultiStripDagHwx aneSlC { aneSlC with stripAxis := 2, stripCount := 2, stripHeight := 2 }
      cmSlC.hwx cmSlC.info true)
  expectErrorContains "validateStripDag-slice4D-step"
    "slice4D is not eligible for H-strip"
    (validateStripNodeTask cmSl.hwx cmSl.info out0Sl [] 6 8 tasksSl.size 1 slNode taskSlView 0 2 0 2 [])
  expectErrorContains "validateStripDag-hwConcat-radius"
    "strip DAG validator: hwConcat is not eligible for H-strip"
    (dagNodeStripRadius 5 8 (.hwConcat [2, 3] 4 [dA, dB] dOutH 2))
  expectErrorContains "validateStripDag-hwConcat-step"
    "hwConcat is not eligible for H-strip"
    (validateStripNodeTask cmHC.hwx cmHC.info out0HC [] 5 8 tasksHC.size 2
      (.hwConcat [2, 3] 4 [dA, dB] dOutH 2) tCatH0 0 2 0 2 [])

  -- (5) ValidateWStripDag (W-strip): `checkWStripNodeEligible` rejects `.slice4D` and `.hwConcat`
  expectErrorContains "validateWStripDag-slice4D-ineligible"
    "W-strip DAG validator: slice4D is not eligible for W-strip"
    (checkWStripNodeEligible 64 slNode)
  expectErrorContains "validateWStripDag-hwConcat-ineligible"
    "W-strip DAG validator: hwConcat is not eligible for W-strip"
    (checkWStripNodeEligible 48 (.hwConcat [2, 3] 4 [dWA, dWB] dOutW 3))
  -- Also exercise end-to-end `validateWStripDagHwx` on H=1 strided-C `.slice4D` (uniform W=64)
  let gWSlH1 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 64)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 1 64)] },
      { name := "sl", op := .slice #[0, 0, 0, 0] #[1, 4, 1, 64] #[1, 2, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 2 1 64)] }
    ]
    outputs := #[2]
  }
  let (aneWSl, _, cmWSl) ← checkStrictE2E "neg-setup-wstrip-slice4d" gWSlH1 4506 (checkRun := false)
  expectErrorContains "validateWStripDag-slice4D-e2e"
    "W-strip DAG validator: slice4D is not eligible for W-strip"
    (validateWStripDagHwx aneWSl { aneWSl with stripAxis := 3, stripCount := 2, stripHeight := 32 }
      cmWSl.hwx cmWSl.info true)
  let _ := aneHC
  let _ := aneWC

  -- (6) Strict E2E fail-closed rejections (pinned messages)
  -- 6a. Unaligned W-slice (`w0 = 16`, not multiple of 32)
  let gUnalignedWSl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 64)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 2 2 64)] },
      { name := "sl_badw", op := .slice #[0, 0, 0, 16] #[1, 2, 2, 48] #[1, 1, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 2 2 32)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "strict-reject-unaligned-w-slice"
    "Slice along W: start offset 16 is not a multiple of 32 (64-byte DMA alignment)"
    (lowerCoreToAne gUnalignedWSl {})

  -- 6b. Strided W-slice (`step[3] = 2`)
  let gStridedWSl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 64)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 2 2 64)] },
      { name := "sl_strw", op := .slice #[0, 0, 0, 0] #[1, 2, 2, 64] #[1, 1, 1, 2],
        inputs := #[1], outputs := #[(2, mkTy 2 2 32)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "strict-reject-strided-w-slice"
    "slice: W-axis step must be 1 (got step[3]=2)"
    (lowerCoreToAne gStridedWSl {})

  -- 6c. Unaligned W-concat (`start = 16`, not multiple of 32)
  let gUnalignedWCat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 2 16), (1, "b", mkTy 2 2 16)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 2 16)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 2 16)] },
      { name := "cat_badw", op := .concat 3, inputs := #[2, 3], outputs := #[(4, mkTy 2 2 32)] }
    ]
    outputs := #[4]
  }
  expectErrorContains "strict-reject-unaligned-w-concat"
    "concat along W: input[1] start offset 16 is not a multiple of 32 (64-byte DMA alignment)"
    (lowerCoreToAne gUnalignedWCat {})

  -- 6d. Raw graph input into `.slice4D` now compiles, verifies, and matches bit-exact under EnvNeNorm
  let gRawSlice4D : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 6 8)]
    nodes := #[
      { name := "sl_raw", op := .slice #[0, 0, 2, 0] #[1, 4, 5, 8] #[1, 1, 1, 1],
        inputs := #[0], outputs := #[(1, mkTy 4 3 8)] }
    ]
    outputs := #[1]
  }
  let _ ← checkStrictE2E "h16/raw-input-slice4d-positive" gRawSlice4D 4510

  -- 6e. Raw graph inputs into `.hwConcat` now compile, verify, and match bit-exact under EnvNeNorm
  let gRawHwConcat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 3 8)]
    nodes := #[
      { name := "cat_raw", op := .concat 2, inputs := #[0, 1], outputs := #[(2, mkTy 4 5 8)] }
    ]
    outputs := #[2]
  }
  let _ ← checkStrictE2E "h16/raw-input-hwconcat-positive" gRawHwConcat 4511

  -- (7) Direct `extractDagAne?` / `extractMultiDagAne?` negative unit tests for `extractDagSliceNode`
  --     (Vane/Spec/DagAneDesc.lean:722,749) and `extractDagHwConcatNode` (:701)
  let expectNone {α : Type} (label : String) (o : Option α) : Except String Unit :=
    match o with
    | none => pure ()
    | some _ => throw s!"{label}: expected none, got some"
  let expectSome {α : Type} (label : String) (o : Option α) : Except String Unit :=
    match o with
    | some _ => pure ()
    | none => throw s!"{label}: expected some, got none"

  -- 7a. Baseline valid slice4D AneProgram extracts cleanly, then malformed `DmaViewSpec` variants return `none`
  expectSome "extractDag-slice4D-baseline" (extractDagAne? aneSl)
  expectSome "extractMultiDag-slice4D-baseline" (extractMultiDagAne? aneSl)
  let mutateSlAne (prog : AneProgram) (ndName : String) (f : DmaViewSpec → DmaViewSpec) : AneProgram :=
    { prog with graph := { prog.graph with nodes := prog.graph.nodes.map fun n =>
        if n.name == ndName then
          match n.op with
          | .dmaView desc lbl => { n with op := .dmaView (f desc) lbl }
          | _ => n
        else n } }
  -- Odd `srcBaseOff` (`rem2 % 2 != 0`)
  let aneSlOddOff := mutateSlAne aneSl "sl_h" fun d => { d with srcBaseOff := d.srcBaseOff + 1 }
  expectNone "extractDag-slice4D-odd-srcBaseOff" (extractDagAne? aneSlOddOff)
  expectNone "extractMultiDag-slice4D-odd-srcBaseOff" (extractMultiDagAne? aneSlOddOff)
  -- Invalid `cStepOk` (non-multiple of `surfPlane` and 0 when `outDims.c > 1`)
  let aneSlBadCStepMod := mutateSlAne aneSl "sl_h" fun d =>
    { d with srcStrides := d.srcStrides.set! 1 (surfPlane inDimsSl + 2) }
  expectNone "extractDag-slice4D-bad-cStep-mod" (extractDagAne? aneSlBadCStepMod)
  expectNone "extractMultiDag-slice4D-bad-cStep-mod" (extractMultiDagAne? aneSlBadCStepMod)
  let aneSlBadCStepZero := mutateSlAne aneSl "sl_h" fun d =>
    { d with srcStrides := d.srcStrides.set! 1 0 }
  expectNone "extractDag-slice4D-bad-cStep-zero" (extractDagAne? aneSlBadCStepZero)
  expectNone "extractMultiDag-slice4D-bad-cStep-zero" (extractMultiDagAne? aneSlBadCStepZero)
  -- Invalid `hStepOk` (non-multiple of `surfRow` and 0 when `outDims.h > 1`)
  let aneSlBadHStepMod := mutateSlAne aneSl "sl_h" fun d =>
    { d with srcStrides := d.srcStrides.set! 2 (surfRow inDimsSl + 2) }
  expectNone "extractDag-slice4D-bad-hStep-mod" (extractDagAne? aneSlBadHStepMod)
  expectNone "extractMultiDag-slice4D-bad-hStep-mod" (extractMultiDagAne? aneSlBadHStepMod)
  let aneSlBadHStepZero := mutateSlAne aneSl "sl_h" fun d =>
    { d with srcStrides := d.srcStrides.set! 2 0 }
  expectNone "extractDag-slice4D-bad-hStep-zero" (extractDagAne? aneSlBadHStepZero)
  expectNone "extractMultiDag-slice4D-bad-hStep-zero" (extractMultiDagAne? aneSlBadHStepZero)
  -- Out-of-bounds slice end (H end OOB and C end OOB)
  let aneSlHOob := mutateSlAne aneSl "sl_h" fun d => { d with srcBaseOff := 4 * surfRow inDimsSl }
  expectNone "extractDag-slice4D-h-end-oob" (extractDagAne? aneSlHOob)
  expectNone "extractMultiDag-slice4D-h-end-oob" (extractMultiDagAne? aneSlHOob)
  let aneSlCOob := mutateSlAne aneSl "sl_h" fun d => { d with srcBaseOff := 2 * surfPlane inDimsSl }
  expectNone "extractDag-slice4D-c-end-oob" (extractDagAne? aneSlCOob)
  expectNone "extractMultiDag-slice4D-c-end-oob" (extractMultiDagAne? aneSlCOob)
  -- Mismatched `inShape` and `outShape`
  let aneSlBadInSh := mutateSlAne aneSl "sl_h" fun d =>
    { d with inShape := { n := 1, c := 2, h := 6, w := 8 } }
  expectNone "extractDag-slice4D-mismatch-inShape" (extractDagAne? aneSlBadInSh)
  expectNone "extractMultiDag-slice4D-mismatch-inShape" (extractMultiDagAne? aneSlBadInSh)
  let aneSlBadOutSh := mutateSlAne aneSl "sl_h" fun d =>
    { d with outShape := { n := 1, c := 4, h := 2, w := 8 } }
  expectNone "extractDag-slice4D-mismatch-outShape" (extractDagAne? aneSlBadOutSh)
  expectNone "extractMultiDag-slice4D-mismatch-outShape" (extractMultiDagAne? aneSlBadOutSh)
  -- Unaligned `w0 % 32 != 0` and W-end OOB on a wider `[1, 2, 2, 64] -> [1, 2, 2, 32]` slice
  let gWideSlBase : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 64)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 2 2 64)] },
      { name := "sl_w", op := .slice #[0, 0, 0, 32] #[1, 2, 2, 64] #[1, 1, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 2 2 32)] }
    ]
    outputs := #[2]
  }
  let aneWideSl ← lowerCoreToAne gWideSlBase {}
  expectSome "extractDag-slice4D-wide-baseline" (extractDagAne? aneWideSl)
  let aneSlUnalignedW := mutateSlAne aneWideSl "sl_w" fun d => { d with srcBaseOff := 2 * 16 }
  expectNone "extractDag-slice4D-unaligned-w0" (extractDagAne? aneSlUnalignedW)
  expectNone "extractMultiDag-slice4D-unaligned-w0" (extractMultiDagAne? aneSlUnalignedW)
  let aneSlWOob := mutateSlAne aneWideSl "sl_w" fun d => { d with srcBaseOff := 2 * 64 }
  expectNone "extractDag-slice4D-w-end-oob" (extractDagAne? aneSlWOob)
  expectNone "extractMultiDag-slice4D-w-end-oob" (extractMultiDagAne? aneSlWOob)

  -- 7b. Baseline valid `hwConcat` AnePrograms extract cleanly, then malformed `hwConcat` nodes return `none`
  expectSome "extractDag-hwConcat-h-baseline" (extractDagAne? aneHC)
  expectSome "extractMultiDag-hwConcat-h-baseline" (extractMultiDagAne? aneHC)
  expectSome "extractDag-hwConcat-w-baseline" (extractDagAne? aneWC)
  expectSome "extractMultiDag-hwConcat-w-baseline" (extractMultiDagAne? aneWC)
  -- Mismatched `concatInShapes` (element shape mismatch and array length mismatch)
  let aneHCBadInSh := mutateSlAne aneHC "cat_h" fun d =>
    { d with concatInShapes := #[{ n := 1, c := 4, h := 9, w := 8 }, { n := 1, c := 4, h := 3, w := 8 }] }
  expectNone "extractDag-hwConcat-mismatch-inShape" (extractDagAne? aneHCBadInSh)
  expectNone "extractMultiDag-hwConcat-mismatch-inShape" (extractMultiDagAne? aneHCBadInSh)
  let aneHCBadInLen := mutateSlAne aneHC "cat_h" fun d =>
    { d with concatInShapes := #[{ n := 1, c := 4, h := 2, w := 8 }] }
  expectNone "extractDag-hwConcat-mismatch-inShape-len" (extractDagAne? aneHCBadInLen)
  expectNone "extractMultiDag-hwConcat-mismatch-inShape-len" (extractMultiDagAne? aneHCBadInLen)
  -- Mismatched `outShape`
  let aneHCBadOutSh := mutateSlAne aneHC "cat_h" fun d =>
    { d with outShape := { n := 1, c := 4, h := 6, w := 8 } }
  expectNone "extractDag-hwConcat-mismatch-outShape" (extractDagAne? aneHCBadOutSh)
  expectNone "extractMultiDag-hwConcat-mismatch-outShape" (extractMultiDagAne? aneHCBadOutSh)
  -- Helper to synthesize a malformed `hwConcat` `AneProgram` (with PE-normalized inputs so norm passes)
  let mkMalformedHwCatAne (in0Sh in1Sh outSh : Shape4D) (ax : Nat) : AneProgram :=
    let desc : DmaViewSpec := {
      inShape := in0Sh, outShape := outSh
      batchN := 1, d := 1, transposeCW := false
      srcBaseOff := 0, dstBaseOff := 0
      srcStrides := #[0, 0, 0, 2], dstStrides := #[0, 0, 0, 2]
      concatAxis? := some ax
      concatInShapes := #[in0Sh, in1Sh]
      aliasable := false
    }
    {
      graph := {
        target := .h16
        inputs := #[(0, "a", mkTy in0Sh.c in0Sh.h in0Sh.w), (1, "b", mkTy in1Sh.c in1Sh.h in1Sh.w)]
        nodes := #[
          { name := "na", op := .pe (.unary .abs), inputs := #[0], outputs := #[(2, mkTy in0Sh.c in0Sh.h in0Sh.w)] },
          { name := "nb", op := .pe (.unary .abs), inputs := #[1], outputs := #[(3, mkTy in1Sh.c in1Sh.h in1Sh.w)] },
          { name := "cat", op := .dmaView desc "concat", inputs := #[2, 3], outputs := #[(4, mkTy outSh.c outSh.h outSh.w)] }
        ]
        outputs := #[4]
      }
      nodeMeta := #[{ logicalId := "na" }, { logicalId := "nb" }, { logicalId := "cat" }]
    }
  -- Incompatible non-concat dims (H-concat with mismatched W, W-concat with mismatched H)
  let aneHCIncompatW := mkMalformedHwCatAne { n := 1, c := 4, h := 2, w := 8 }
    { n := 1, c := 4, h := 3, w := 16 } { n := 1, c := 4, h := 5, w := 8 } 2
  expectNone "extractDag-hwConcat-h-incompat-w" (extractDagAne? aneHCIncompatW)
  expectNone "extractMultiDag-hwConcat-h-incompat-w" (extractMultiDagAne? aneHCIncompatW)
  let aneWCIncompatH := mkMalformedHwCatAne { n := 1, c := 3, h := 2, w := 32 }
    { n := 1, c := 3, h := 4, w := 16 } { n := 1, c := 3, h := 2, w := 48 } 3
  expectNone "extractDag-hwConcat-w-incompat-h" (extractDagAne? aneWCIncompatH)
  expectNone "extractMultiDag-hwConcat-w-incompat-h" (extractMultiDagAne? aneWCIncompatH)
  -- Concat sum mismatch (H: 2 + 3 != 6, W: 32 + 16 != 64)
  let aneHCSumBad := mkMalformedHwCatAne { n := 1, c := 4, h := 2, w := 8 }
    { n := 1, c := 4, h := 3, w := 8 } { n := 1, c := 4, h := 6, w := 8 } 2
  expectNone "extractDag-hwConcat-h-sum-mismatch" (extractDagAne? aneHCSumBad)
  expectNone "extractMultiDag-hwConcat-h-sum-mismatch" (extractMultiDagAne? aneHCSumBad)
  let aneWCSumBad := mkMalformedHwCatAne { n := 1, c := 3, h := 2, w := 32 }
    { n := 1, c := 3, h := 2, w := 16 } { n := 1, c := 3, h := 2, w := 64 } 3
  expectNone "extractDag-hwConcat-w-sum-mismatch" (extractDagAne? aneWCSumBad)
  expectNone "extractMultiDag-hwConcat-w-sum-mismatch" (extractMultiDagAne? aneWCSumBad)
  -- Unaligned W-concat prefix (`w0 = 16`, not a multiple of 32)
  let aneWCUnaligned := mkMalformedHwCatAne { n := 1, c := 3, h := 2, w := 16 }
    { n := 1, c := 3, h := 2, w := 16 } { n := 1, c := 3, h := 2, w := 32 } 3
  expectNone "extractDag-hwConcat-w-unaligned-prefix" (extractDagAne? aneWCUnaligned)
  expectNone "extractMultiDag-hwConcat-w-unaligned-prefix" (extractMultiDagAne? aneWCUnaligned)

  -- (8) Direct `extractMultiCoreDag?` negative unit tests bypassing `LayoutSelect`
  --     (Vane/Spec/CoreFp16Sem.lean:1345 slice rejection & :1373 concat rejection)
  expectSome "extractMultiCoreDag-slice4D-baseline" (extractMultiCoreDag? gSlice)
  expectSome "extractMultiCoreDag-hwConcat-h-baseline" (extractMultiCoreDag? gHCat)
  expectSome "extractMultiCoreDag-hwConcat-w-baseline" (extractMultiCoreDag? gWCat)
  -- Slice rejections (:1345): w0 % 32 != 0, wStep != 1, out-of-bounds end, zero step, outDims mismatch
  expectNone "extractMultiCoreDag-slice-unaligned-w0" (extractMultiCoreDag? gUnalignedWSl)
  expectNone "extractMultiCoreDag-slice-strided-w" (extractMultiCoreDag? gStridedWSl)
  let gCoreSlOobH : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 6 8)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
      { name := "sl_oob", op := .slice #[0, 0, 4, 0] #[1, 4, 7, 8] #[1, 1, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 4 3 8)] }
    ]
    outputs := #[2]
  }
  expectNone "extractMultiCoreDag-slice-oob-h" (extractMultiCoreDag? gCoreSlOobH)
  let gCoreSlOobW : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 64)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 2 2 64)] },
      { name := "sl_oobw", op := .slice #[0, 0, 0, 32] #[1, 2, 2, 80] #[1, 1, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 2 2 48)] }
    ]
    outputs := #[2]
  }
  expectNone "extractMultiCoreDag-slice-oob-w" (extractMultiCoreDag? gCoreSlOobW)
  let gCoreSlStep0 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 6 8)]
    nodes := #[
      { name := "norm", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
      { name := "sl_st0", op := .slice #[0, 0, 0, 0] #[1, 4, 6, 8] #[1, 0, 1, 1],
        inputs := #[1], outputs := #[(2, mkTy 4 6 8)] }
    ]
    outputs := #[2]
  }
  expectNone "extractMultiCoreDag-slice-step-zero" (extractMultiCoreDag? gCoreSlStep0)
  -- Concat rejections (:1373): invalid axis 0 / 4, unaligned W prefix, incompatible shapes, sum mismatch
  let gCoreCatAx0 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 2 8)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 2 8)] },
      { name := "cat0", op := .concat 0, inputs := #[2, 3], outputs := #[(4, mkTy 4 4 8)] }
    ]
    outputs := #[4]
  }
  expectNone "extractMultiCoreDag-concat-axis-0" (extractMultiCoreDag? gCoreCatAx0)
  let gCoreCatAx4 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 2 8)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 2 8)] },
      { name := "cat4", op := .concat 4, inputs := #[2, 3], outputs := #[(4, mkTy 4 4 8)] }
    ]
    outputs := #[4]
  }
  expectNone "extractMultiCoreDag-concat-axis-4" (extractMultiCoreDag? gCoreCatAx4)
  expectNone "extractMultiCoreDag-concat-w-unaligned-prefix" (extractMultiCoreDag? gUnalignedWCat)
  let gCoreCatIncompat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 3 16)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 3 16)] },
      { name := "cat_inc", op := .concat 2, inputs := #[2, 3], outputs := #[(4, mkTy 4 5 8)] }
    ]
    outputs := #[4]
  }
  expectNone "extractMultiCoreDag-concat-h-incompat-w" (extractMultiCoreDag? gCoreCatIncompat)
  let gCoreCatSumBad : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 4 2 8), (1, "b", mkTy 4 3 8)]
    nodes := #[
      { name := "na", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 4 2 8)] },
      { name := "nb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 4 3 8)] },
      { name := "cat_sum", op := .concat 2, inputs := #[2, 3], outputs := #[(4, mkTy 4 6 8)] }
    ]
    outputs := #[4]
  }
  expectNone "extractMultiCoreDag-concat-h-sum-mismatch" (extractMultiCoreDag? gCoreCatSumBad)

  -- (9) Direct `dagNodesNormOk` & non-strict `AneProgram` tests verifying raw (unnormalized)
  --     inputs into `.slice4D` and `.hwConcat` specifically fail the normalization gate
  let expectBool (label : String) (got want : Bool) : Except String Unit :=
    if got == want then pure ()
    else throw s!"{label}: expected {want}, got {got}"
  let rawSlNode : DagAneNode := .slice4D 0 1 inDimsSl outDimsSl 0 2 0 1 1
  expectBool "dagNodesNormOk-slice4D-raw-rejected" (dagNodesNormOk [] [rawSlNode]) false
  expectBool "dagNodesNormOk-slice4D-normed-accepted" (dagNodesNormOk [0] [rawSlNode]) true
  let rawCatNode : DagAneNode := .hwConcat [0, 1] 2 [dA, dB] dOutH 2
  expectBool "dagNodesNormOk-hwConcat-both-raw-rejected" (dagNodesNormOk [] [rawCatNode]) false
  expectBool "dagNodesNormOk-hwConcat-second-raw-rejected" (dagNodesNormOk [0] [rawCatNode]) false
  expectBool "dagNodesNormOk-hwConcat-first-raw-rejected" (dagNodesNormOk [1] [rawCatNode]) false
  expectBool "dagNodesNormOk-hwConcat-both-normed-accepted" (dagNodesNormOk [0, 1] [rawCatNode]) true
  -- Verify `extractDagNodes` succeeds on raw-input slice4D/hwConcat, `dagNodesNormOk []` returns `false`,
  -- `extractDagAne?` (legacy single-output without EnvNeNorm) returns `none`, while `extractMultiCoreDag?`,
  -- `extractMultiDagAne?`, and `compileAneProgram` accept them with `needsInputNeNorm = true`.
  match extractMultiCoreDag? gRawSlice4D with
  | some d => expectBool "extractMultiCoreDag-raw-slice4D-needsInputNeNorm" d.needsInputNeNorm true
  | none => throw "extractMultiCoreDag-raw-slice4D: expected some with needsInputNeNorm = true"
  match extractMultiCoreDag? gRawHwConcat with
  | some d => expectBool "extractMultiCoreDag-raw-hwConcat-needsInputNeNorm" d.needsInputNeNorm true
  | none => throw "extractMultiCoreDag-raw-hwConcat: expected some with needsInputNeNorm = true"
  let aneRawSl ← lowerCoreToAne gRawSlice4D {}
  match extractDagNodes [(0, inDimsSl)] aneRawSl.graph.nodes.toList with
  | some (dNodesRawSl, _) =>
    expectBool "extractDagNodes-raw-slice4D-fails-dagNodesNormOk" (dagNodesNormOk [] dNodesRawSl) false
  | none => throw "extractDagNodes-raw-slice4D: expected node extraction to succeed before dagNodesNormOk"
  expectNone "extractDag-raw-slice4D-legacy-single-none" (extractDagAne? aneRawSl)
  match extractMultiDagAne? aneRawSl with
  | some d => expectBool "extractMultiDag-raw-slice4D-needsInputNeNorm" d.needsInputNeNorm true
  | none => throw "extractMultiDag-raw-slice4D: expected some with needsInputNeNorm = true"
  let _ ← compileAneProgram aneRawSl .off false
  let aneRawCat ← lowerCoreToAne gRawHwConcat {}
  match extractDagNodes [(0, dA), (1, dB)] aneRawCat.graph.nodes.toList with
  | some (dNodesRawCat, _) =>
    expectBool "extractDagNodes-raw-hwConcat-fails-dagNodesNormOk" (dagNodesNormOk [] dNodesRawCat) false
  | none => throw "extractDagNodes-raw-hwConcat: expected node extraction to succeed before dagNodesNormOk"
  expectNone "extractDag-raw-hwConcat-legacy-single-none" (extractDagAne? aneRawCat)
  match extractMultiDagAne? aneRawCat with
  | some d => expectBool "extractMultiDag-raw-hwConcat-needsInputNeNorm" d.needsInputNeNorm true
  | none => throw "extractMultiDag-raw-hwConcat: expected some with needsInputNeNorm = true"
  let _ ← compileAneProgram aneRawCat .off false

/-- Regression: non-trivial `Transpose -> Conv 1x1` and `Reshape -> Conv 1x1` directly consuming a
    graph input must emit `dmaView` with `aliasable == false` (so `MemoryPlan` never elides the
    data-reordering copy as a zero-copy C-slice subview) and compile + verify bit-exact. -/
private def checkNonAliasableViewToConv1x1 (parallel : Bool) : Except String Unit := do
  let assertNonAliasableView (label viewName : String) (prog : AneProgram) : Except String Unit := do
    let some nd := prog.graph.nodes.find? (·.name == viewName)
      | throw s!"{label}: expected dmaView node '{viewName}' in lowered AneProgram"
    match nd.op with
    | .dmaView desc _ =>
      if desc.aliasable then
        throw s!"{label}: dmaView node '{viewName}' unexpectedly has aliasable=true"
    | _ =>
      throw s!"{label}: expected node '{viewName}' to be dmaView"
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 1. Graph input [1, 4, 3, 6] -> Transpose(perm=[0, 2, 1, 3]) -> [1, 3, 4, 6] -> Conv 1x1 (sole consumer)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 6)]
        nodes := #[
          { name := "tr", op := .transpose #[0, 2, 1, 3], inputs := #[0], outputs := #[(1, mkTy 3 4 6)] },
          { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 3) 4601)),
            inputs := #[], outputs := #[(2, { shape := #[4, 3, 1, 1], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 (mkF16Bytes 4 4602)),
            inputs := #[], outputs := #[(3, { shape := #[4], dtype := .fp16 })] },
          { name := "c1x1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
            inputs := #[1, 2, 3], outputs := #[(4, mkTy 4 4 6)] }
        ]
        outputs := #[4]
      }
      let lbl := s!"{tgt.name}/raw-transpose-0213-to-conv1x1"
      let aneProg ← lowerCoreToAne g { allowViewOps := true }
      assertNonAliasableView lbl "tr" aneProg
      let _ ← checkStrictE2E lbl g 4603
      pure ()

    -- 2. Graph input [1, 4, 2, 4] -> Reshape([1, 8, 1, 4]) -> Conv 1x1 (sole consumer)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4)]
        nodes := #[
          { name := "rs", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] },
          { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 8) 4604)),
            inputs := #[], outputs := #[(2, { shape := #[4, 8, 1, 1], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 (mkF16Bytes 4 4605)),
            inputs := #[], outputs := #[(3, { shape := #[4], dtype := .fp16 })] },
          { name := "c1x1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
            inputs := #[1, 2, 3], outputs := #[(4, mkTy 4 1 4)] }
        ]
        outputs := #[4]
      }
      let lbl := s!"{tgt.name}/raw-reshape-to-conv1x1"
      let aneProg ← lowerCoreToAne g { allowViewOps := true }
      assertNonAliasableView lbl "rs" aneProg
      let _ ← checkStrictE2E lbl g 4606
      pure ()
  runChecks parallel checks

public def generalViewStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict slice4: general 4D slice (H contig/strided, W 32/64B aligned + odd width, C strided + singleton canonical step, combined C+H+W) bit-exact on H16 & H17"
    (checkGeneralSlice4D parallel),
  fun () => checkOk "v2-strict slice4: general 4D concat along H (2/3-way) and W (2/3-way, 32+32+13=77, H=1) bit-exact on H16 & H17"
    (checkGeneralHwConcat parallel),
  fun () => checkOk "v2-strict slice4: wide (W > 128) materialized 4D constants (W=135,140,160,192,256 in add/mul/div + cache reuse) bit-exact on H16 & H17"
    (checkWideMaterializedConst parallel),
  fun () => checkOk "v2-strict slice4: composed graphs (W-slice+op+W-concat, H-slice+conv+H-concat) bit-exact on H16 & H17"
    (checkComposedGeneralViews parallel),
  fun () => checkOk "v2-strict slice4: non-aliasable raw-input Transpose/Reshape -> Conv 1x1 regression bit-exact on H16 & H17"
    (checkNonAliasableViewToConv1x1 parallel),
  fun () => checkOk "v2-strict slice4 negative: pinned fail-closed rejections (ValidateDag/CoreToAne/H-strip/W-strip rules & strict E2E unaligned/strided/raw-input)"
    checkGeneralViewNegative
]

end VerifiedTests
