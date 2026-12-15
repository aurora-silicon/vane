module

public import Test.Harness
import Test.Verified.Common
import Vane.IR.Passes.CoreFuse
import Vane.Backend.LayoutSelect

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 6 Strict Verified Tests — Native 2D `[1, C]` & 3D `[H, M, K]` Logical Shapes

Exercises bit-exact end-to-end `--strict-verified` compilation and execution (`Machine.runProgram`,
`runProgramConcurrent`, `runProgramConcurrentDonated`) on H16 & H17 against `coreFp16Sem`:
1. Native 2D `[1, C]`:
   - `Linear`/`Gemm` (`conv 1x1` with & without bias & fused activation),
   - `elemUnary` (incl. `.log`, `.softplus`), `lut`,
   - `elemBinary` (runtime-runtime, scalar broadcast, `[C]`/`[1, C]`/scalar constants, uniform & materialized),
   - `reduce` axis `#[1]`,
   - `slice` (full-span no-op, contiguous `.cSlice`, strided `.slice4D`, `outC = 1`),
   - `concat` axis `1`,
   - identity `transpose #[0, 1]`,
   - cross-rank `reshape [1, C] <-> [1, C, 1, 1]` (zero-copy no-op without `viewSimplify`),
   - multi-output mixing 2D + 4D outputs.
2. Native 3D `[H, M, K]`:
   - 3D `matmul` (`H=1` and `H>1`, all 4 `trA`/`trB` combos, `M<=16` and `M>16` multi-slice, non-trivial `scaleBits`),
   - 3D `transpose #[0, 2, 1]` (`H=1` and `H>1`, including `R=1` and `C=1` edge cases) + identity `#[0, 1, 2]`,
   - 3D `elemUnary` (incl. `.log`, `.softplus`), `lut`, `elemBinary` (runtime, `(1,1,K)` broadcast, `[K]`/`[1,1,K]`/`[H,M,K]`/scalar constants),
   - 3D `reduce` axis `#[2]` (including Softmax and RMSNorm patterns),
   - 3D `slice` (full-span, axis 0 head slice, axis 2 W-aligned slice),
   - 3D `concat` axis 2 (W-aligned),
   - cross-rank `reshape [H, M, K] <-> [1, H, M, K]` and zero-copy `[H, M, K] <-> [1, H*M, 1, K]`,
   - multi-output mixing 2D + 3D + 4D outputs.
3. Dedicated negative tests (direct on `extractMultiCoreDag?` AND `--strict-verified`).
-/

namespace VerifiedTests

private def mkF16ConstBytes (ws : Array UInt16) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
    for w in ws do
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def mkQ15SafeBytes (count seed : Nat) : ByteArray :=
  let pal : Array UInt16 := #[
    0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
    0x3000, 0xb000, 0x0000, 0x2c00, 0xac00, 0x4000
  ]
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * count)
    for i in [:count] do
      let w := pal.getD ((i * 5 + seed * 3 + 1) % pal.size) 0x3800
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

/-- Compile `g` directly WITHOUT `dce`/`viewSimplify` (matching `--no-fuse`) through the verified pipeline
    and verify bit-exact equivalence against `coreFp16Sem`. -/
private def checkStrictLogicalNoSimplify (label : String) (g : SSAGraph CoreOp) (seed : Nat)
    (checkConc : Bool := false) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g
  let aneProg ← lowerCoreToAne g {}
  let (aneOut, cm) ← compileAneProgram aneProg .off true
  verifyMultiRunExact label g g cm #[] seed checkConc
  pure (aneProg, aneOut, cm)

/-- Assert BOTH `extractMultiCoreDag? g == none` AND `lowerCoreToAne g` /
    `compileAneProgram` reject `g` with an error containing `expectedSubstr`. -/
private def expectLogicalRejected (label expectedSubstr : String) (g : SSAGraph CoreOp) :
    Except String Unit := do
  if (extractMultiCoreDag? g).isSome then
    throw s!"{label}: expected extractMultiCoreDag? = none, but got some"
  let res : Except String Unit := do
    let aneProg ← lowerCoreToAne g {}
    let _ ← compileAneProgram aneProg .off true
    pure ()
  expectErrorContains label expectedSubstr res

/-- Group 1: Native 2D `[1, C]` positive E2E tests on H16 & H17. -/
private def checkLogical2DPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 1a. 2D Linear/Gemm (`conv 1x1`) without bias, with bias + relu, and with bias + silu
    checks := checks.push fun () => do
      let gNoBias : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy2D 8)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkF16Bytes (6 * 8) 6101)),
            inputs := #[], outputs := #[(1, { shape := #[6, 8, 1, 1], dtype := .fp16 })] },
          { name := "lin", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
            inputs := #[0, 1], outputs := #[(2, mkTy2D 6)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-linear-nobias" gNoBias 6101 (checkConc := true)
      let gBiasAct : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy2D 8)]
        nodes := #[
          { name := "w1", op := .const (.fp16 (mkF16Bytes (12 * 8) 6103)),
            inputs := #[], outputs := #[(1, { shape := #[12, 8, 1, 1], dtype := .fp16 })] },
          { name := "b1", op := .const (.fp16 (mkF16Bytes 12 6104)),
            inputs := #[], outputs := #[(2, { shape := #[12], dtype := .fp16 })] },
          { name := "lin1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .relu,
            inputs := #[0, 1, 2], outputs := #[(3, mkTy2D 12)] },
          { name := "w2", op := .const (.fp16 (mkF16Bytes (6 * 12) 6105)),
            inputs := #[], outputs := #[(4, { shape := #[6, 12, 1, 1], dtype := .fp16 })] },
          { name := "b2", op := .const (.fp16 (mkF16Bytes 6 6106)),
            inputs := #[], outputs := #[(5, { shape := #[6], dtype := .fp16 })] },
          { name := "lin2", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .silu),
            inputs := #[3, 4, 5], outputs := #[(6, mkTy2D 6)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-linear-bias-act" gBiasAct 6107 (checkConc := true)
      pure ()

    -- 1b. 2D elemUnary (incl. .log and .softplus) + lut
    checks := checks.push fun () => do
      let ty := mkTy2D 12
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(1, ty)] },
          { name := "lg", op := .elemUnary .log, inputs := #[1], outputs := #[(2, ty)] },
          { name := "ab", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, ty)] },
          { name := "ge", op := .lut (.lut .gelu), inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-unary-lut" g 6111
      pure ()

    -- 1c. 2D elemBinary: runtime-runtime, scalar broadcast, [C], [1,C], scalar constants
    -- 1c. 2D binary ops: 3-runtime-input broadcast + scalar uniform consts, AND
    --     2-runtime-input + bundled 1D/2D static consts (leaving >3 packed runtime inputs to M7.1c)
    checks := checks.push fun () => do
      let ty := mkTy2D 8
      let gRt : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "y", ty), (2, "s", mkTy2D 1)]
        nodes := #[
          { name := "add_rt", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(3, ty)] },
          { name := "mul_sc_rt", op := .elemBinary .mul, inputs := #[3, 2], outputs := #[(4, ty)] },
          { name := "csc", op := .const (.fp16 (mkF16ConstBytes #[0x3800])),
            inputs := #[], outputs := #[(5, { shape := #[1], dtype := .fp16 })] },
          { name := "mul_csc", op := .elemBinary .mul, inputs := #[4, 5], outputs := #[(6, ty)] },
          { name := "csc2", op := .const (.fp16 (mkF16ConstBytes #[0x3c00])),
            inputs := #[], outputs := #[(7, mkTy2D 1)] },
          { name := "add_csc2", op := .elemBinary .add, inputs := #[6, 7], outputs := #[(8, ty)] }
        ]
        outputs := #[8]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-binary-rt3" gRt 6118
      let gConst : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "add_rt", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "c1d", op := .const (.fp16 (mkQ15SafeBytes 8 6113)),
            inputs := #[], outputs := #[(3, { shape := #[8], dtype := .fp16 })] },
          { name := "add_c1d", op := .elemBinary .add, inputs := #[2, 3], outputs := #[(4, ty)] },
          { name := "c2d", op := .const (.fp16 (mkQ15SafeBytes 8 6115)),
            inputs := #[], outputs := #[(5, mkTy2D 8)] },
          { name := "sub_c2d_lhs", op := .elemBinary .sub, inputs := #[5, 4], outputs := #[(6, ty)] },
          { name := "csc", op := .const (.fp16 (mkF16ConstBytes #[0x3800])),
            inputs := #[], outputs := #[(7, { shape := #[1], dtype := .fp16 })] },
          { name := "mul_csc", op := .elemBinary .mul, inputs := #[6, 7], outputs := #[(8, ty)] },
          { name := "csc2", op := .const (.fp16 (mkF16ConstBytes #[0x3c00])),
            inputs := #[], outputs := #[(9, mkTy2D 1)] },
          { name := "add_csc2", op := .elemBinary .add, inputs := #[8, 9], outputs := #[(10, ty)] }
        ]
        outputs := #[10]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-binary-all" gConst 6119
      pure ()

    -- 1d. 2D reduce axis #[1] (sum, mean, max, rsqrtMeanSquare)
    checks := checks.push fun () => do
      let ty := mkTy2D 8
      let ty1 := mkTy2D 1
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r_sum", op := .reduce .sum #[1] true 0, inputs := #[0], outputs := #[(1, ty1)] },
          { name := "r_mean", op := .reduce .mean #[1] true 0, inputs := #[0], outputs := #[(2, ty1)] },
          { name := "r_max", op := .reduce .max #[1] true 0, inputs := #[0], outputs := #[(3, ty1)] },
          { name := "r_rms", op := .reduce .rsqrtMeanSquare #[1] true 0x2000, inputs := #[0], outputs := #[(4, ty1)] }
        ]
        outputs := #[1, 2, 3, 4]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/2d-reduce-ax1" g 6123
      pure ()

    -- 1e. 2D slice (full-span no-op, contiguous cSlice, strided slice4D, outC=1) + concat axis 1 + identity transpose
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy2D 8)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy2D 8)] },
          { name := "tr_id", op := .transpose #[0, 1], inputs := #[1], outputs := #[(2, mkTy2D 8)] },
          { name := "sl_id", op := .slice #[0, 0] #[1, 8] #[1, 1], inputs := #[2], outputs := #[(3, mkTy2D 8)] },
          { name := "sl_c", op := .slice #[0, 2] #[1, 6] #[1, 1], inputs := #[3], outputs := #[(4, mkTy2D 4)] },
          { name := "sl_str", op := .slice #[0, 1] #[1, 8] #[1, 2], inputs := #[3], outputs := #[(5, mkTy2D 4)] },
          { name := "sl_one", op := .slice #[0, 3] #[1, 4] #[1, 2], inputs := #[3], outputs := #[(6, mkTy2D 1)] },
          { name := "cat", op := .concat 1, inputs := #[4, 5, 6], outputs := #[(7, mkTy2D 9)] }
        ]
        outputs := #[7]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/2d-slice-concat-tr" g 6127
      pure ()

    -- 1f. Cross-rank zero-copy reshape [1, C] <-> [1, C, 1, 1] (0 extra tasks) + multi-output 2D + 4D
    checks := checks.push fun () => do
      let gNoOp : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x2d", mkTy2D 8)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy2D 8)] },
          { name := "to4d", op := .reshape #[1, 8, 1, 1], inputs := #[1], outputs := #[(2, mkTy 8 1 1)] },
          { name := "neg4d", op := .elemUnary .neg, inputs := #[2], outputs := #[(3, mkTy 8 1 1)] },
          { name := "back2d", op := .reshape #[1, 8], inputs := #[3], outputs := #[(4, mkTy2D 8)] }
        ]
        outputs := #[4]
      }
      let (_, _, cmNoOp) ← checkStrictLogicalNoSimplify s!"{tgt.name}/2d-4d-crossrank-noop" gNoOp 6131 (checkConc := true)
      if cmNoOp.verifySummary.total != 2 then
        throw s!"{tgt.name}/2d-4d-crossrank-noop: expected 2 tasks (0 for cross-rank no-op reshapes), got {cmNoOp.verifySummary.total}"
      let gMulti : SSAGraph CoreOp := { gNoOp with outputs := #[4, 3] }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/2d-4d-crossrank-noop-multiout" gMulti 6133 (checkConc := true)
      pure ()
  runChecks parallel checks

/-- Group 2: Native 3D `[H, M, K]` positive E2E tests on H16 & H17. -/
private def checkLogical3DPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 2a. 3D matmul: H=1 & H>1, all 4 trA/trB combos, M<=16 & M>16 multi-slice, non-trivial scaleBits
    checks := checks.push fun () => do
      let mmCases : Array (String × Nat × Nat × Nat × Nat × Bool × Bool × UInt16) := #[
        ("h1-nn-s1",    1,  4,  8,  6, false, false, 0x3c00),
        ("h1-nt-s05",   1,  4,  8,  6, false, true,  0x3800),
        ("h1-tn-s1",    1,  4,  8,  6, true,  false, 0x3c00),
        ("h1-tt-s025",  1,  4,  8,  6, true,  true,  0x3400),
        ("h2-nn-s05",   2,  6,  8, 10, false, false, 0x3800),
        ("h2-nt-s05",   2,  6,  8, 10, false, true,  0x3800),
        ("h2-tn-s1",    2,  6,  8, 10, true,  false, 0x3c00),
        ("h2-tt-s025",  2,  6,  8, 10, true,  true,  0x3400),
        ("h2-m20-slice",2, 20,  8,  6, false, true,  0x3800)
      ]
      for (lbl, h, m, k, n, trA, trB, sc) in mmCases do
        let tyA := if trA then mkTy3D h k m else mkTy3D h m k
        let tyB := if trB then mkTy3D h n k else mkTy3D h k n
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "a", tyA), (1, "b", tyB)]
          nodes := #[
            { name := "mm", op := .matmul trA trB sc, inputs := #[0, 1], outputs := #[(2, mkTy3D h m n)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-matmul-{lbl}" g (6201 + m + n)
      pure ()

    -- 2b. 3D transpose #[0, 2, 1]: H=1, H>1, R=1, C=1 edge cases + identity #[0, 1, 2]
    checks := checks.push fun () => do
      let trCases : Array (String × Nat × Nat × Nat) := #[
        ("h1-4x6",  1, 4, 6),
        ("h2-4x6",  2, 4, 6),
        ("h3-1x8",  3, 1, 8),
        ("h3-8x1",  3, 8, 1),
        ("h2-1x1",  2, 1, 1)
      ]
      for (lbl, h, r, c) in trCases do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy3D h r c)]
          nodes := #[
            { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D h r c)] },
            { name := "id", op := .transpose #[0, 1, 2], inputs := #[1], outputs := #[(2, mkTy3D h r c)] },
            { name := "tr", op := .transpose #[0, 2, 1], inputs := #[2], outputs := #[(3, mkTy3D h c r)] }
          ]
          outputs := #[3]
        }
        let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-tr-{lbl}" g (6221 + h * 11 + r * 3 + c)
      pure ()

    -- 2c. 3D elemUnary (.log/.softplus), lut, elemBinary (runtime, (1,1,K) bcast, [K]/[1,1,K]/[H,M,K]/scalar consts)
    checks := checks.push fun () => do
      let ty := mkTy3D 2 4 8
      let gRt : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "b", mkTy3D 1 1 8), (2, "s", mkTy3D 1 1 1)]
        nodes := #[
          { name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(3, ty)] },
          { name := "lg", op := .elemUnary .log, inputs := #[3], outputs := #[(4, ty)] },
          { name := "si", op := .lut (.lut .silu), inputs := #[4], outputs := #[(5, ty)] },
          { name := "add_11k", op := .elemBinary .add, inputs := #[5, 1], outputs := #[(6, ty)] },
          { name := "mul_111", op := .elemBinary .mul, inputs := #[6, 2], outputs := #[(7, ty)] },
          { name := "csc", op := .const (.fp16 (mkF16ConstBytes #[0x3800])),
            inputs := #[], outputs := #[(8, { shape := #[1], dtype := .fp16 })] },
          { name := "add_csc", op := .elemBinary .add, inputs := #[7, 8], outputs := #[(9, ty)] }
        ]
        outputs := #[9]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-unary-lut-binary-rt3" gRt 6238
      let gConst : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "b", mkTy3D 1 1 8)]
        nodes := #[
          { name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(2, ty)] },
          { name := "lg", op := .elemUnary .log, inputs := #[2], outputs := #[(3, ty)] },
          { name := "si", op := .lut (.lut .silu), inputs := #[3], outputs := #[(4, ty)] },
          { name := "add_11k", op := .elemBinary .add, inputs := #[4, 1], outputs := #[(5, ty)] },
          { name := "ck", op := .const (.fp16 (mkQ15SafeBytes 8 6231)),
            inputs := #[], outputs := #[(6, { shape := #[8], dtype := .fp16 })] },
          { name := "add_ck", op := .elemBinary .add, inputs := #[5, 6], outputs := #[(7, ty)] },
          { name := "c11k", op := .const (.fp16 (mkQ15SafeBytes 8 6233)),
            inputs := #[], outputs := #[(8, mkTy3D 1 1 8)] },
          { name := "mul_c11k", op := .elemBinary .mul, inputs := #[7, 8], outputs := #[(9, ty)] },
          { name := "chmk", op := .const (.fp16 (mkQ15SafeBytes (2 * 4 * 8) 6235)),
            inputs := #[], outputs := #[(10, ty)] },
          { name := "sub_chmk", op := .elemBinary .sub, inputs := #[10, 9], outputs := #[(11, ty)] },
          { name := "csc", op := .const (.fp16 (mkF16ConstBytes #[0x3800])),
            inputs := #[], outputs := #[(12, { shape := #[1], dtype := .fp16 })] },
          { name := "add_csc", op := .elemBinary .add, inputs := #[11, 12], outputs := #[(13, ty)] }
        ]
        outputs := #[13]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-unary-lut-binary" gConst 6239
      pure ()

    -- 2d. 3D reduce axis #[2]: Softmax + RMSNorm transformer patterns
    checks := checks.push fun () => do
      let ty := mkTy3D 2 4 8
      let tyR := mkTy3D 2 4 1
      -- Softmax: max -> sub -> exp -> sum -> div
      let gSoft : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "mx", op := .reduce .max #[2] true 0, inputs := #[0], outputs := #[(1, tyR)] },
          { name := "sub", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "ex", op := .lut (.lut .exp), inputs := #[2], outputs := #[(3, ty)] },
          { name := "sm", op := .reduce .sum #[2] true 0, inputs := #[3], outputs := #[(4, tyR)] },
          { name := "dv", op := .elemBinary .div, inputs := #[3, 4], outputs := #[(5, ty)] }
        ]
        outputs := #[5]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-softmax" gSoft 6241 (checkConc := true)
      -- RMSNorm: rsqrtMeanSquare -> mul(x, invRms) -> mul(..., gamma [K])
      let gRms : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "rms", op := .reduce .rsqrtMeanSquare #[2] true 0x2000, inputs := #[0], outputs := #[(1, tyR)] },
          { name := "norm", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "gamma", op := .const (.fp16 (mkQ15SafeBytes 8 6245)),
            inputs := #[], outputs := #[(3, { shape := #[8], dtype := .fp16 })] },
          { name := "scaled", op := .elemBinary .mul, inputs := #[2, 3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-rmsnorm" gRms 6247 (checkConc := true)
      pure ()

    -- 2e. 3D slice (full-span, axis 0 head slice, axis 2 W-aligned slice) + 3D concat axis 2 (W-aligned)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy3D 4 3 64)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 4 3 64)] },
          { name := "sl_full", op := .slice #[0, 0, 0] #[4, 3, 64] #[1, 1, 1], inputs := #[1], outputs := #[(2, mkTy3D 4 3 64)] },
          { name := "sl_head", op := .slice #[1, 0, 0] #[3, 3, 64] #[1, 1, 1], inputs := #[2], outputs := #[(3, mkTy3D 2 3 64)] },
          { name := "sl_w0", op := .slice #[0, 0, 0] #[2, 3, 32] #[1, 1, 1], inputs := #[3], outputs := #[(4, mkTy3D 2 3 32)] },
          { name := "sl_w1", op := .slice #[0, 0, 32] #[2, 3, 48] #[1, 1, 1], inputs := #[3], outputs := #[(5, mkTy3D 2 3 16)] },
          { name := "cat_w", op := .concat 2, inputs := #[4, 5], outputs := #[(6, mkTy3D 2 3 48)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-slice-concat" g 6251
      pure ()

    -- 2e2. 3D H=1 Concat(axis=1) & Slice(axis=1): ViT CLS-token prepend, middle slice, and CLS extraction
    checks := checks.push fun () => do
      -- Small 3D H=1 concat(axis=1) [1,1,64] ++ [1,10,64] -> [1,11,64], CLS slice [1,1,64], middle slice [1,4,64]
      let gSmall : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "cls", mkTy3D 1 1 64), (1, "patches", mkTy3D 1 10 64)]
        nodes := #[
          { name := "r_cls", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy3D 1 1 64)] },
          { name := "r_pat", op := .lut .relu, inputs := #[1], outputs := #[(3, mkTy3D 1 10 64)] },
          { name := "cat_m", op := .concat 1, inputs := #[2, 3], outputs := #[(4, mkTy3D 1 11 64)] },
          { name := "abs_all", op := .elemUnary .abs, inputs := #[4], outputs := #[(5, mkTy3D 1 11 64)] },
          { name := "sl_cls", op := .slice #[0, 0, 0] #[1, 1, 64] #[1, 1, 1], inputs := #[5], outputs := #[(6, mkTy3D 1 1 64)] },
          { name := "sl_mid", op := .slice #[0, 3, 0] #[1, 7, 64] #[1, 1, 1], inputs := #[3], outputs := #[(7, mkTy3D 1 4 64)] }
        ]
        outputs := #[6, 7]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-h1-concat-slice-ax1" gSmall 6253 (checkConc := true)
      -- 3-way 3D H=1 concat(axis=1): [1,1,32] ++ [1,3,32] ++ [1,2,32] -> [1,6,32] + tail slice [1,2,32]
      let g3Way : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy3D 1 1 32), (1, "b", mkTy3D 1 3 32), (2, "c", mkTy3D 1 2 32)]
        nodes := #[
          { name := "ra", op := .lut .relu, inputs := #[0], outputs := #[(3, mkTy3D 1 1 32)] },
          { name := "rb", op := .lut .relu, inputs := #[1], outputs := #[(4, mkTy3D 1 3 32)] },
          { name := "rc", op := .lut .relu, inputs := #[2], outputs := #[(5, mkTy3D 1 2 32)] },
          { name := "cat3", op := .concat 1, inputs := #[3, 4, 5], outputs := #[(6, mkTy3D 1 6 32)] },
          { name := "sl_tail", op := .slice #[0, 4, 0] #[1, 6, 32] #[1, 1, 1], inputs := #[6], outputs := #[(7, mkTy3D 1 2 32)] }
        ]
        outputs := #[6, 7]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-h1-concat3-slice-ax1" g3Way 6254
      -- Exact ViT-Tiny CLS prepend & extract shapes: [1,1,192] ++ [1,196,192] -> [1,197,192] -> [1,1,192]
      let gVit : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "cls", mkTy3D 1 1 192), (1, "patches", mkTy3D 1 196 192)]
        nodes := #[
          { name := "r_cls", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy3D 1 1 192)] },
          { name := "r_pat", op := .lut .relu, inputs := #[1], outputs := #[(3, mkTy3D 1 196 192)] },
          { name := "cat_vit", op := .concat 1, inputs := #[2, 3], outputs := #[(4, mkTy3D 1 197 192)] },
          { name := "neg_vit", op := .elemUnary .neg, inputs := #[4], outputs := #[(5, mkTy3D 1 197 192)] },
          { name := "sl_vit_cls", op := .slice #[0, 0, 0] #[1, 1, 192] #[1, 1, 1], inputs := #[5], outputs := #[(6, mkTy3D 1 1 192)] }
        ]
        outputs := #[6]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-h1-vit-cls-prepend-extract" gVit 6255
      -- 3D H=1 single-slice MatMul (M<=16, m0=0) producers feeding user Concat(axis=1):
      -- must materialize cleanly via cConcat (not alias at offset m0*rowBN = 0!)
      let gMmCat : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a0", mkTy3D 1 4 8), (1, "a1", mkTy3D 1 6 8), (2, "b", mkTy3D 1 8 64)]
        nodes := #[
          { name := "mm0", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, mkTy3D 1 4 64)] },
          { name := "mm1", op := .matmul false false 0x3c00, inputs := #[1, 2], outputs := #[(4, mkTy3D 1 6 64)] },
          { name := "cat_mm", op := .concat 1, inputs := #[3, 4], outputs := #[(5, mkTy3D 1 10 64)] }
        ]
        outputs := #[5]
      }
      let _ ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-h1-matmul-concat-ax1" gMmCat 6256 (checkConc := true)
      -- Zero-copy cSlice subview path on 3D H=1 Slice(axis=1):
      -- graph input [1,6,32] -> Slice(axis=1, b1=1..5) -> zero-copy Reshape [1,4,1,32] -> Conv1x1 (1 task total!)
      let gZeroCopySlice : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy3D 1 6 32)]
        nodes := #[
          { name := "sl_zc", op := .slice #[0, 1, 0] #[1, 5, 32] #[1, 1, 1], inputs := #[0], outputs := #[(1, mkTy3D 1 4 32)] },
          { name := "to4d", op := .reshape #[1, 4, 1, 32], inputs := #[1], outputs := #[(2, mkTy 4 1 32)] },
          { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 4) 6258)),
            inputs := #[], outputs := #[(3, { shape := #[8, 4, 1, 1], dtype := .fp16 })] },
          { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
            inputs := #[2, 3], outputs := #[(4, mkTy 8 1 32)] }
        ]
        outputs := #[4]
      }
      let (_, _, cmZc) ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-h1-cslice-zerocopy" gZeroCopySlice 6259 (checkConc := true)
      if cmZc.verifySummary.total != 1 then
        throw s!"{tgt.name}/3d-h1-cslice-zerocopy: expected 1 task (0 for zero-copy 3D H=1 cSlice & reshape), got {cmZc.verifySummary.total}"
      pure ()

    -- 2f. Cross-rank reshape [H,M,K] <-> [1,H,M,K] and zero-copy [H,M,K] <-> [1,H*M,1,K], plus mixed 2D+3D+4D multi-output!
    checks := checks.push fun () => do
      -- Zero-copy [2,4,8] <-> [1,8,1,8] without viewSimplify: 0 extra tasks for reshapes!
      let gNoOp : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy3D 2 4 8)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 2 4 8)] },
          { name := "to4d", op := .reshape #[1, 8, 1, 8], inputs := #[1], outputs := #[(2, mkTy 8 1 8)] },
          { name := "ab", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy 8 1 8)] },
          { name := "to3d", op := .reshape #[2, 4, 8], inputs := #[3], outputs := #[(4, mkTy3D 2 4 8)] }
        ]
        outputs := #[4]
      }
      let (_, _, cmNoOp) ← checkStrictLogicalNoSimplify s!"{tgt.name}/3d-4d-noop-reshape" gNoOp 6257
      if cmNoOp.verifySummary.total != 2 then
        throw s!"{tgt.name}/3d-4d-noop-reshape: expected 2 tasks (0 for cross-rank no-op reshapes), got {cmNoOp.verifySummary.total}"
      -- Layout-changing [2,4,8] <-> [1,2,4,8] + mixed 2D + 3D + 4D multi-output graph!
      let gMixed : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x2d", mkTy2D 8), (1, "x3d", mkTy3D 2 4 8)]
        nodes := #[
          -- 2D output
          { name := "w2", op := .const (.fp16 (mkF16Bytes (4 * 8) 6261)),
            inputs := #[], outputs := #[(2, { shape := #[4, 8, 1, 1], dtype := .fp16 })] },
          { name := "y2d", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
            inputs := #[0, 2], outputs := #[(3, mkTy2D 4)] },
          -- 3D -> 4D [1,2,4,8] -> relu -> 3D [2,4,8]
          { name := "n3", op := .lut .relu, inputs := #[1], outputs := #[(4, mkTy3D 2 4 8)] },
          { name := "rs4", op := .reshape #[1, 2, 4, 8], inputs := #[4], outputs := #[(5, mkTy 2 4 8)] },
          { name := "y4d", op := .elemUnary .neg, inputs := #[5], outputs := #[(6, mkTy 2 4 8)] },
          { name := "y3d", op := .reshape #[2, 4, 8], inputs := #[6], outputs := #[(7, mkTy3D 2 4 8)] }
        ]
        outputs := #[3, 7, 6]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/mixed-2d-3d-4d-multiout" gMixed 6263 (checkConc := true)
      pure ()

    -- 2g. 3D coreFuse (transpose [0,2,1] + matmul) -> strict-verified matches fused coreFp16Sem bit-for-bit
    checks := checks.push fun () => do
      let gUnfused : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy3D 2 6 8), (1, "b", mkTy3D 2 10 8)]
        nodes := #[
          { name := "trB", op := .transpose #[0, 2, 1], inputs := #[1], outputs := #[(2, mkTy3D 2 8 10)] },
          { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 2], outputs := #[(3, mkTy3D 2 6 10)] }
        ]
        outputs := #[3]
      }
      let (gFused, _, mmFused) ← coreFuse gUnfused
      if mmFused == 0 then
        throw s!"{tgt.name}/3d-coreFuse-mm-tr: expected coreFuse to fold 3D transpose [0,2,1] + matmul, got mmFused=0"
      let _ ← checkStrictMultiE2E s!"{tgt.name}/3d-coreFuse-mm-tr" gFused 6271 (checkConc := true)
      pure ()

    -- 2h. 3D W-stripped graph (physical H=1, W=96 split into stripW=32 -> 3 W-strips) bit-exact verified
    checks := checks.push fun () => do
      let ty := mkTy3D 2 4 96
      let gStrip : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(2, ty)] },
          { name := "add", op := .elemBinary .add, inputs := #[2, 1], outputs := #[(3, ty)] },
          { name := "si", op := .lut (.lut .silu), inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictWStripFixed s!"{tgt.name}/3d-wstrip" gStrip 32 6277
      pure ()
  runChecks parallel checks

/-- Group 3: Dedicated negative fail-closed rejection tests (direct on `extractMultiCoreDag?` AND `--strict-verified`). -/
private def checkLogical2D3DNegative : Except String Unit := do
  let tgt := Target.h16
  -- 3a. Unsupported rank: 1D [8]
  expectLogicalRejected "neg-1d-rank" "unsupported logical tensor rank 1" {
    target := tgt
    inputs := #[(0, "x", { shape := #[8], dtype := .fp16 })]
    nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, { shape := #[8], dtype := .fp16 })] }]
    outputs := #[1]
  }
  -- 3b. Unsupported rank: 5D [1, 1, 2, 2, 2]
  expectLogicalRejected "neg-5d-rank" "unsupported logical tensor rank 5" {
    target := tgt
    inputs := #[(0, "x", { shape := #[1, 1, 2, 2, 2], dtype := .fp16 })]
    nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, { shape := #[1, 1, 2, 2, 2], dtype := .fp16 })] }]
    outputs := #[1]
  }
  -- 3c. 2D batch N != 1: [2, 8]
  expectLogicalRejected "neg-2d-batch2" "batch dimension N=2 != 1" {
    target := tgt
    inputs := #[(0, "x", { shape := #[2, 8], dtype := .fp16 })]
    nodes := #[{ name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, { shape := #[2, 8], dtype := .fp16 })] }]
    outputs := #[1]
  }
  -- 3c2. Mixed-rank runtime binary: [1, 8] + [1, 8, 1, 1] -> [1, 8, 1, 1]
  expectLogicalRejected "neg-mixed-rank-2d-4d-binary" "incompatible with ANE physical layout" {
    target := tgt
    inputs := #[(0, "a", mkTy2D 8), (1, "b", mkTy 8 1 1)]
    nodes := #[{ name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 8 1 1)] }]
    outputs := #[2]
  }
  -- 3d. 3D invalid broadcast: [2, 1, 8] + [2, 4, 8]
  expectLogicalRejected "neg-3d-bcast-218" "C=2 cannot broadcast to output C=8" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 2 1 8), (1, "b", mkTy3D 2 4 8)]
    nodes := #[{ name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy3D 2 4 8)] }]
    outputs := #[2]
  }
  -- 3e. 3D invalid broadcast: [1, 4, 8] + [2, 4, 8]
  expectLogicalRejected "neg-3d-bcast-148" "C=4 cannot broadcast to output C=8" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 1 4 8), (1, "b", mkTy3D 2 4 8)]
    nodes := #[{ name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy3D 2 4 8)] }]
    outputs := #[2]
  }
  -- 3f. 3D unsupported transpose perms: #[1, 0, 2] and #[2, 1, 0]
  expectLogicalRejected "neg-3d-tr-102" "unsupported 3D Transpose perm" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[
      { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 2 4 8)] },
      { name := "tr", op := .transpose #[1, 0, 2], inputs := #[1], outputs := #[(2, mkTy3D 4 2 8)] }
    ]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-tr-210" "unsupported 3D Transpose perm" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[
      { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 2 4 8)] },
      { name := "tr", op := .transpose #[2, 1, 0], inputs := #[1], outputs := #[(2, mkTy3D 8 4 2)] }
    ]
    outputs := #[2]
  }
  -- 3g. 3D unsupported reduce axes: #[0] and #[1]
  expectLogicalRejected "neg-3d-red-ax0" "3D reduce axis 0 not supported" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[{ name := "rd", op := .reduce .sum #[0] true 0, inputs := #[0], outputs := #[(1, mkTy3D 1 4 8)] }]
    outputs := #[1]
  }
  expectLogicalRejected "neg-3d-red-ax1" "3D reduce axis 1 not supported" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[{ name := "rd", op := .reduce .sum #[1] true 0, inputs := #[0], outputs := #[(1, mkTy3D 2 1 8)] }]
    outputs := #[1]
  }
  -- 3h. 2D unsupported reduce axis: #[0]
  expectLogicalRejected "neg-2d-red-ax0" "2D reduce axis 0 not supported" {
    target := tgt
    inputs := #[(0, "x", mkTy2D 8)]
    nodes := #[{ name := "rd", op := .reduce .sum #[0] true 0, inputs := #[0], outputs := #[(1, mkTy2D 8)] }]
    outputs := #[1]
  }
  -- 3i. 3D unsupported slice: axis 1 (when H>1) and unaligned axis 2
  expectLogicalRejected "neg-3d-slice-ax1" "3D Slice only supports slicing along axis 0, axis 1 (when H=1), or last axis 2/-1" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[
      { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 2 4 8)] },
      { name := "sl", op := .slice #[0, 1, 0] #[2, 3, 8] #[1, 1, 1], inputs := #[1], outputs := #[(2, mkTy3D 2 2 8)] }
    ]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-slice-ax1-step2" "3D Slice only supports slicing along axis 0, axis 1 (when H=1), or last axis 2/-1" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 1 6 8)]
    nodes := #[
      { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 1 6 8)] },
      { name := "sl", op := .slice #[0, 0, 0] #[1, 6, 8] #[1, 2, 1], inputs := #[1], outputs := #[(2, mkTy3D 1 3 8)] }
    ]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-slice-ax2-unaligned" "start offset 4 is not a multiple of 32" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 64)]
    nodes := #[
      { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy3D 2 4 64)] },
      { name := "sl", op := .slice #[0, 0, 4] #[2, 4, 36] #[1, 1, 1], inputs := #[1], outputs := #[(2, mkTy3D 2 4 32)] }
    ]
    outputs := #[2]
  }
  -- 3j. 3D unsupported concat: axis 0, axis 1 (H>1), axis 1 (mismatched H/K), mismatched (H, M)
  expectLogicalRejected "neg-3d-concat-ax0" "3D Concat axis 0 not supported" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 2 4 8), (1, "b", mkTy3D 2 4 8)]
    nodes := #[{ name := "c", op := .concat 0, inputs := #[0, 1], outputs := #[(2, mkTy3D 4 4 8)] }]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-concat-ax1" "3D Concat axis 1 not supported" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 2 4 8), (1, "b", mkTy3D 2 4 8)]
    nodes := #[{ name := "c", op := .concat 1, inputs := #[0, 1], outputs := #[(2, mkTy3D 2 8 8)] }]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-concat-ax1-mismatch-hk" "mismatched (H,K)" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 1 4 8), (1, "b", mkTy3D 1 4 16)]
    nodes := #[{ name := "c", op := .concat 1, inputs := #[0, 1], outputs := #[(2, mkTy3D 1 8 8)] }]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-concat-ax1-mismatch-h" "mismatched (H,K)" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 1 4 8), (1, "b", mkTy3D 2 4 8)]
    nodes := #[{ name := "c", op := .concat 1, inputs := #[0, 1], outputs := #[(2, mkTy3D 1 8 8)] }]
    outputs := #[2]
  }
  expectLogicalRejected "neg-3d-concat-mismatch-hm" "mismatched (H,M)" {
    target := tgt
    inputs := #[(0, "a", mkTy3D 2 4 32), (1, "b", mkTy3D 4 2 32)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy3D 2 4 32)] },
      { name := "r1", op := .lut .relu, inputs := #[1], outputs := #[(3, mkTy3D 4 2 32)] },
      { name := "c", op := .concat 2, inputs := #[2, 3], outputs := #[(4, mkTy3D 2 4 64)] }
    ]
    outputs := #[4]
  }
  -- 3k. 2D unsupported concat: axis 0
  expectLogicalRejected "neg-2d-concat-ax0" "2D Concat axis 0 not supported" {
    target := tgt
    inputs := #[(0, "a", mkTy2D 8), (1, "b", mkTy2D 8)]
    nodes := #[{ name := "c", op := .concat 0, inputs := #[0, 1], outputs := #[(2, { shape := #[2, 8], dtype := .fp16 })] }]
    outputs := #[2]
  }
  -- 3l. 2D and 3D pool rejected
  expectLogicalRejected "neg-2d-pool" "pool requires 4D [1,C,H,W] input" {
    target := tgt
    inputs := #[(0, "x", mkTy2D 8)]
    nodes := #[{ name := "p", op := .pool .max 1 1 1 1 (.custom 0 0 0 0) true, inputs := #[0], outputs := #[(1, mkTy2D 8)] }]
    outputs := #[1]
  }
  expectLogicalRejected "neg-3d-pool" "pool requires 4D [1,C,H,W] input" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[{ name := "p", op := .pool .max 1 1 1 1 (.custom 0 0 0 0) true, inputs := #[0], outputs := #[(1, mkTy3D 2 4 8)] }]
    outputs := #[1]
  }
  -- 3m. 3D conv rejected, and 2D non-1x1 conv rejected
  expectLogicalRejected "neg-3d-conv" "conv requires 4D [1,C,H,W] or 2D [1,C] input" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[
      { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 8) 6301)),
        inputs := #[], outputs := #[(1, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
      { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
        inputs := #[0, 1], outputs := #[(2, mkTy3D 2 4 8)] }
    ]
    outputs := #[2]
  }
  expectLogicalRejected "neg-2d-conv-3x3" "outside the formally verified fp16 DAG subset" {
    target := tgt
    inputs := #[(0, "x", mkTy2D 8)]
    nodes := #[
      { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 8 * 9) 6303)),
        inputs := #[], outputs := #[(1, { shape := #[8, 8, 3, 3], dtype := .fp16 })] },
      { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .none,
        inputs := #[0, 1], outputs := #[(2, mkTy2D 8)] }
    ]
    outputs := #[2]
  }
  -- 3n. Raw-input cross-rank no-op reshape to graph output rejected
  expectLogicalRejected "neg-raw-input-2d-to-4d-noop" "outside the formally verified fp16 DAG subset" {
    target := tgt
    inputs := #[(0, "x", mkTy2D 8)]
    nodes := #[{ name := "rs", op := .reshape #[1, 8, 1, 1], inputs := #[0], outputs := #[(1, mkTy 8 1 1)] }]
    outputs := #[1]
  }
  expectLogicalRejected "neg-raw-input-3d-to-4d-noop" "outside the formally verified fp16 DAG subset" {
    target := tgt
    inputs := #[(0, "x", mkTy3D 2 4 8)]
    nodes := #[{ name := "rs", op := .reshape #[1, 8, 1, 8], inputs := #[0], outputs := #[(1, mkTy 8 1 8)] }]
    outputs := #[1]
  }
  pure ()

public def logical2D3DStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict slice6 positive: native 2D [1, C] (Linear/Gemm, unary/log/softplus, lut, binary+const, reduce, slice, concat, id-tr, cross-rank reshape, 2D+4D multi-out) bit-exact on H16 & H17"
    (checkLogical2DPositive parallel),
  fun () => checkOk "v2-strict slice6 positive: native 3D [H, M, K] (matmul, transpose [0,2,1], unary/lut/binary+const, Softmax/RMSNorm reduce, slice, concat, cross-rank reshape, 2D+3D+4D multi-out) bit-exact on H16 & H17"
    (checkLogical3DPositive parallel),
  fun () => checkOk "v2-strict slice6 negative: unsupported ranks, batch!=1, 3D invalid bcast, invalid tr/reduce/slice/concat/pool/conv, and raw-input cross-rank no-op rejected"
    checkLogical2D3DNegative
]

end VerifiedTests
