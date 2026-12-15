module

public import Test.Harness
import Test.Verified.Common
import Vane.Backend.LayoutSelect
import Vane.Backend.ValidateStripDag
import Vane.Backend.ValidateWStripDag

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Float16
open Vane.Hwx
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 3 & M7.1b: Verified Constant-Operand Binary Ops, Runtime/Scalar `div`, & Bundled Static Constant Surfaces (`constants.bin`)

Exercises under `--strict-verified` (0-ULP bit-exact against `coreFp16Sem` and `Machine.runProgram`):
1. `CoreOp.elemUnary (.scalarDiv c)` (non-power-of-2 & negative divisors, edge inputs `±0.0`,
   `±Inf`, subnormals, NaNs).
2. Runtime `CoreOp.elemBinary .div` (same shape + broadcast shapes, edge inputs).
3. Scalar & uniform constant `add`, `sub`, `mul`, `div` — BOTH `x op c` and `c op x`
   (including `c - x`, `c / x`, non-power-of-2 `x / c`, and mixed `+0.0`/`-0.0` uniform constants).
4. Bundled static constants (packed into ONE physical HWX input surface, 0 `const_gen` tasks, 0 Q15 loss):
   - Per-channel `[1, C, 1, 1]` and `[C]` constant `add`/`sub`/`mul`/`div`/`max`/`min` with edge
     inputs `x = ±40000.0`, subnormals, `-0.0` (proving true PE RNA16, zero Q15.16 distortion!).
   - Spatial/width `[1, 1, 1, W]` and `[W]` constant `mul`/`add` (RMSNorm/LayerNorm weights).
   - 2D `[1, 1, H, W]` causal masks with both f32 `-10000.0` AND fp16 `-inf` (`0xfc00`).
   - 4D `[1, C, H, W]` RoPE `cos`/`sin` constants with cache reuse across multiple binary ops.
   - ViT `pos_embed [1, 192, 1, 197]` add in **1 single task** (including small weights, `50000.0`, `-0.0`, `-inf`).
   - ViT `LayerNorm γ/β [1, 192, 1, 1]` mul+add in **2 tasks** (including small weights, `50000.0`, NaN).
   - ViT `cls_token` `CoreOp.concat` (both 3D `[1, 1, 192] + [1, 196, 192]` and 4D `[1, 192, 1, 1] + [1, 192, 1, 196]`) in **1 single task**, plus `concat(cls_token, relu(x))` verifying `needsInputNeNorm == false`.
5. Negative fail-closed tests under `--strict-verified`:
   - Scalar division by zero (`x / 0.0`).
   - Non-`neNorm` constant (`-0.0`, NaN) in `div` RHS and `concat`.
   - Tampered static-const values / HWX rejected by `validateCoreToAne` and `validateMultiDagHwx`.
   - `constAnchor` validator rejection rules (`ValidateCoreToAne`, `ValidateStripDag`, `ValidateWStripDag`).
-/

namespace VerifiedTests

private def f16WordsToBytesTest (ws : Array UInt16) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 * ws.size)
  for w in ws do
    out := out.push (w &&& 0xff).toUInt8
    out := out.push ((w >>> 8) &&& 0xff).toUInt8
  return out

private def edgeInputEnv (vid : ValueId) (d : TensorDims) : Env UInt16 :=
  -- Covers +0.0, -0.0, min/max subnormals, +/-0.5, +/-1.0, +/-3.0, +/-40000.0 (exceeds Q15.16!),
  -- +/-max finite (65504), +/-Inf, and qNaN.
  let edgeWords : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x3800, 0xb800,
    0x3c00, 0xbc00, 0x4200, 0xc200, 0x78e2, 0xf8e2, 0x7bff, 0xfbff,
    0x7c00, 0xfc00, 0x7e00, 0xfe00
  ]
  let t : Tensor UInt16 d := fun ch r col =>
    let idx := (ch.val * 7 + r.val * 5 + col.val * 3) % edgeWords.size
    edgeWords.getD idx 0x3c00
  Env.set Env.empty vid (tensorToTensorVal d t)

/-- Group 1 & 2: `CoreOp.elemUnary (.scalarDiv c)` and runtime `CoreOp.elemBinary .div`. -/
private def checkScalarAndRuntimeDiv (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let d : TensorDims := { c := 2, h := 2, w := 5 }
  let envEdge := edgeInputEnv 0 d
  for tgt in #[Target.h16, Target.h17] do
    -- 1. CoreOp.elemUnary (.scalarDiv c): pow2, non-pow2, negative, small divisor
    for (lbl, cBits) in #[("div2", (0x4000 : UInt16)), ("div3", 0x4200), ("div-neg-0.3", 0xb4cd), ("div7.5", 0x4780)] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy d.c d.h d.w)]
          nodes := #[{ name := "sd", op := .elemUnary (.scalarDiv cBits), inputs := #[0], outputs := #[(1, mkTy d.c d.h d.w)] }]
          outputs := #[1]
        }
        let (_, _, cm) ← checkStrictE2EWithEnv s!"{tgt.name}/scalarDiv-{lbl}" g envEdge
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}/scalarDiv-{lbl}: expected 1 task, got {cm.verifySummary.total}"
        pure ()

    -- 2a. Runtime CoreOp.elemBinary .div (same shape, edge inputs)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4), (1, "y", mkTy 4 2 4)]
        nodes := #[{ name := "rdiv", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/runtime-div-same" g 3101
      pure ()

    -- 2b. Runtime CoreOp.elemBinary .div (broadcast `[1,4,2,4] / [1,4,1,1]` and `[1,1,2,4] / [1,4,2,1]`)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4), (1, "y", mkTy 4 1 1)]
        nodes := #[{ name := "rdiv_bc", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/runtime-div-bcast-c" g 3102
      pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 1 2 4), (1, "y", mkTy 4 2 1)]
        nodes := #[{ name := "rdiv_bc2", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/runtime-div-bcast-2d" g 3103
      pure ()
  runChecks parallel checks

/-- Group 3: Scalar & uniform constant `add`, `sub`, `mul`, `div` (both `x op c` and `c op x`),
    exercised on edge fp16 inputs including `±0.0`, subnormals, `±40000`, `±Inf`, and NaNs. -/
private def checkScalarUniformConstBinary (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let d : TensorDims := { c := 2, h := 2, w := 5 }
  let envEdge := edgeInputEnv 0 d
  for tgt in #[Target.h16, Target.h17] do
    for (opName, bop) in #[("add", ElemBinaryOp.add), ("sub", .sub), ("mul", .mul), ("div", .div)] do
      for constOnLeft in #[false, true] do
        -- Non-power-of-2 constant 3.0 (0x4200), scalar shape []
        checks := checks.push fun () => do
          let side := if constOnLeft then "lhs" else "rhs"
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy d.c d.h d.w)]
            nodes := #[
              { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[0x4200])),
                inputs := #[], outputs := #[(1, { shape := #[], dtype := .fp16 })] },
              { name := "op", op := .elemBinary bop,
                inputs := if constOnLeft then #[1, 0] else #[0, 1],
                outputs := #[(2, mkTy d.c d.h d.w)] }
            ]
            outputs := #[2]
          }
          let _ ← checkStrictE2EWithEnv s!"{tgt.name}/scalar-{opName}-{side}-3.0" g envEdge
          pure ()
    -- Mixed +0.0 / -0.0 uniform constant `[1, 2, 1, 1]` for add, sub (both sides), mul
    for (opName, bop, constOnLeft) in #[
      ("add-rhs", ElemBinaryOp.add, false), ("add-lhs", .add, true),
      ("sub-rhs", .sub, false), ("sub-lhs", .sub, true),
      ("mul-rhs", .mul, false), ("mul-lhs", .mul, true)
    ] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy d.c d.h d.w)]
          nodes := #[
            { name := "c0", op := .const (.fp16 (f16WordsToBytesTest #[0x0000, 0x8000])),
              inputs := #[], outputs := #[(1, { shape := #[1, 2, 1, 1], dtype := .fp16 })] },
            { name := "op", op := .elemBinary bop,
              inputs := if constOnLeft then #[1, 0] else #[0, 1],
              outputs := #[(2, mkTy d.c d.h d.w)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/unif-signedzero-{opName}" g envEdge
        pure ()
    -- Mutant B guard: divisors where hardware inverse LUT (`invAct.eval c`) disagrees with
    -- exact fp16 reciprocal (`PeOp.scalarDiv c`), tested as both scalar `[]` and uniform `[1,2,1,1]`.
    for (lbl, divBits) in #[("0x4567", (0x4567 : UInt16)), ("0x5555", (0x5555 : UInt16))] do
      checks := checks.push fun () => do
        let gScalar : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy d.c d.h d.w)]
          nodes := #[
            { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[divBits])),
              inputs := #[], outputs := #[(1, { shape := #[], dtype := .fp16 })] },
            { name := "div", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy d.c d.h d.w)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/scalar-div-invlut-diff-{lbl}" gScalar envEdge
        let gUnif : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy d.c d.h d.w)]
          nodes := #[
            { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[divBits, divBits])),
              inputs := #[], outputs := #[(1, { shape := #[1, 2, 1, 1], dtype := .fp16 })] },
            { name := "div", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy d.c d.h d.w)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2EWithEnv s!"{tgt.name}/unif-div-invlut-diff-{lbl}" gUnif envEdge
        pure ()
  runChecks parallel checks

/-- Group 4: Non-scalar materialized constants (`W ≤ 128`): per-channel `[1,C,1,1]` & `[C]`,
    width `[1,1,1,W]` & `[W]`, causal mask `[1,1,H,W]` (f32 `-10000.0` AND fp16 `-inf`),
    4D RoPE `[1,C,H,W]` + constant caching across multiple binary ops. -/
private def checkMaterializedConstBinary (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let dEdge : TensorDims := { c := 4, h := 2, w := 5 }
  let envEdge := edgeInputEnv 0 dEdge
  let chanWords : Array UInt16 := #[0x3c00, 0xc000, 0x3800, 0x4200] -- [1.0, -2.0, 0.5, 3.0]
  for tgt in #[Target.h16, Target.h17] do
    -- 4a. Per-channel `[1, 4, 1, 1]` constant add/sub/mul/div/max/min (both sides) with edge inputs
    --     including ±40000.0 and subnormals (proving true PE RNA16, no Q15.16 distortion!).
    for (opName, bop) in #[
      ("add", ElemBinaryOp.add), ("sub", .sub), ("mul", .mul),
      ("div", .div), ("max", .max), ("min", .min)
    ] do
      for constOnLeft in #[false, true] do
        checks := checks.push fun () => do
          let side := if constOnLeft then "lhs" else "rhs"
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "x", mkTy dEdge.c dEdge.h dEdge.w)]
            nodes := #[
              { name := "c", op := .const (.fp16 (f16WordsToBytesTest chanWords)),
                inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
              { name := "op", op := .elemBinary bop,
                inputs := if constOnLeft then #[1, 0] else #[0, 1],
                outputs := #[(2, mkTy dEdge.c dEdge.h dEdge.w)] }
            ]
            outputs := #[2]
          }
          let (_, _, cm) ← checkStrictE2EWithEnv s!"{tgt.name}/mat-chan-{opName}-{side}" g envEdge
          let expTasks := if bop == .div then 2 else 1
          if cm.verifySummary.total != expTasks then
            throw s!"{tgt.name}/mat-chan-{opName}-{side}: expected {expTasks} task(s), got {cm.verifySummary.total}"
          pure ()

    -- 4b. 1D `[W]` and 4D `[1, 1, 1, W]` width-axis scale & bias (RMSNorm/LayerNorm pattern)
    checks := checks.push fun () => do
      let wWords : Array UInt16 := #[0x3c00, 0x3e00, 0x3800, 0x4000, 0xbc00]
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy dEdge.c dEdge.h dEdge.w)]
        nodes := #[
          { name := "gamma", op := .const (.fp16 (f16WordsToBytesTest wWords)),
            inputs := #[], outputs := #[(1, { shape := #[5], dtype := .fp16 })] },
          { name := "beta", op := .const (.fp16 (f16WordsToBytesTest #[0x3400, 0xb400, 0x0000, 0x3800, 0xb800])),
            inputs := #[], outputs := #[(2, { shape := #[1, 1, 1, 5], dtype := .fp16 })] },
          { name := "m", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, mkTy dEdge.c dEdge.h dEdge.w)] },
          { name := "a", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, mkTy dEdge.c dEdge.h dEdge.w)] }
        ]
        outputs := #[4]
      }
      let (_, _, cm) ← checkStrictE2EWithEnv s!"{tgt.name}/mat-w-scale-bias" g envEdge
      if cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/mat-w-scale-bias: expected 2 tasks, got {cm.verifySummary.total}"
      pure ()

    -- 4c. Causal attention mask `[1, 1, 4, 4]` with BOTH f32 `-10000.0` AND fp16 `-inf` (`0xfc00`)!
    checks := checks.push fun () => do
      let maskF32 : Array Float := Array.ofFn (n := 16) fun idx =>
        let r := idx.val / 4
        let c := idx.val % 4
        if c > r then -10000.0 else 0.0
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "scores", mkTy 2 4 4)]
        nodes := #[
          { name := "mask", op := .const (.f32 maskF32),
            inputs := #[], outputs := #[(1, { shape := #[1, 1, 4, 4], dtype := .f32 })] },
          { name := "add_m", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }
        ]
        outputs := #[2]
      }
      let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/mat-causal-mask-f32-neg10k" g 3201
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/mat-causal-mask-f32-neg10k: expected 1 task, got {cm.verifySummary.total}"
      pure ()

    checks := checks.push fun () => do
      let maskF16 : Array UInt16 := Array.ofFn (n := 16) fun idx =>
        let r := idx.val / 4
        let c := idx.val % 4
        if c > r then 0xfc00 else 0x0000
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "scores", mkTy 2 4 4)]
        nodes := #[
          { name := "mask_inf", op := .const (.fp16 (f16WordsToBytesTest maskF16)),
            inputs := #[], outputs := #[(1, { shape := #[1, 1, 4, 4], dtype := .fp16 })] },
          { name := "add_m", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }
        ]
        outputs := #[2]
      }
      let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/mat-causal-mask-fp16-neginf" g 3202
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/mat-causal-mask-fp16-neginf: expected 1 task, got {cm.verifySummary.total}"
      pure ()

    -- 4d. 4D `[1, 2, 3, 4]` RoPE cos/sin with cache reuse (same cos tensor used in two ops)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 3 4), (1, "y", mkTy 2 3 4)]
        nodes := #[
          { name := "cos", op := .const (.fp16 (mkF16Bytes (2 * 3 * 4) 321)),
            inputs := #[], outputs := #[(2, { shape := #[1, 2, 3, 4], dtype := .fp16 })] },
          { name := "sin", op := .const (.fp16 (mkF16Bytes (2 * 3 * 4) 322)),
            inputs := #[], outputs := #[(3, { shape := #[1, 2, 3, 4], dtype := .fp16 })] },
          { name := "xc", op := .elemBinary .mul, inputs := #[0, 2], outputs := #[(4, mkTy 2 3 4)] },
          { name := "ys", op := .elemBinary .mul, inputs := #[1, 3], outputs := #[(5, mkTy 2 3 4)] },
          { name := "yc", op := .elemBinary .mul, inputs := #[1, 2], outputs := #[(6, mkTy 2 3 4)] },
          { name := "r0", op := .elemBinary .add, inputs := #[4, 5], outputs := #[(7, mkTy 2 3 4)] },
          { name := "out", op := .elemBinary .sub, inputs := #[7, 6], outputs := #[(8, mkTy 2 3 4)] }
        ]
        outputs := #[8]
      }
      let (ane, _, cm) ← checkStrictE2E s!"{tgt.name}/mat-4d-rope-cached" g 3203
      if cm.verifySummary.total != 5 then
        throw s!"{tgt.name}/mat-4d-rope-cached: expected 5 tasks (0 const_gen), got {cm.verifySummary.total}"
      if ane.staticConsts.size != 2 then
        throw s!"{tgt.name}/mat-4d-rope-cached: expected 2 deduplicated staticConsts, got {ane.staticConsts.size}"
      pure ()

    -- 4e. Non-unit H with W = 1: `[1, 2, 3, 1]` materialized constant (`wc == 1, hc > 1` branch)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 2 3 4)]
        nodes := #[
          { name := "ch_h", op := .const (.fp16 (mkF16Bytes (2 * 3) 325)),
            inputs := #[], outputs := #[(1, { shape := #[1, 2, 3, 1], dtype := .fp16 })] },
          { name := "op", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 3 4)] }
        ]
        outputs := #[2]
      }
      let (_, _, cm) ← checkStrictE2E s!"{tgt.name}/mat-h3-w1" g 3205
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/mat-h3-w1: expected 1 task, got {cm.verifySummary.total}"
      pure ()

    -- 4f. M7.1b: ViT `pos_embed [1, 192, 1, 197]` add in 1 single task (`W = 197 > 128`,
    --     arbitrary fp16 words incl. small pretrained 0.00123, -0.0, subnormals, 50000.0, -inf)!
    checks := checks.push fun () => do
      let specialWords : Array UInt16 := #[
        0x150a, 0x950a, 0x0001, 0x8000, 0x7a1a, 0xfc00, 0x3c00, 0xbc00, 0x3800, 0x2c00
      ]
      let posWords : Array UInt16 := Array.ofFn (n := 192 * 197) fun i =>
        specialWords.getD ((i.val * 13 + 7) % specialWords.size) 0x3c00
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 192 1 197)]
        nodes := #[
          { name := "pos_embed", op := .const (.fp16 (f16WordsToBytesTest posWords)),
            inputs := #[], outputs := #[(1, { shape := #[1, 192, 1, 197], dtype := .fp16 })] },
          { name := "add_pos", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 192 1 197)] }
        ]
        outputs := #[2]
      }
      let (ane, _, cm) ← checkStrictE2E s!"{tgt.name}/vit-pos-embed-192x197" g 3210
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/vit-pos-embed-192x197: expected 1 task (0 const_gen), got {cm.verifySummary.total}"
      if ane.staticConsts.size != 1 then
        throw s!"{tgt.name}/vit-pos-embed-192x197: expected 1 staticConst, got {ane.staticConsts.size}"
      pure ()

    -- 4g. M7.1b: ViT LayerNorm γ/β `[1, 192, 1, 1]` mul+add in 2 tasks, packing BOTH constants
    --     into ONE physical input surface (total 2 physical inputs: 1 runtime + 1 static const),
    --     with arbitrary fp16 weights incl. small pretrained 0.00123, 50000.0 (Q15 overflow), -0.0, and NaN!
    checks := checks.push fun () => do
      let gammaPal : Array UInt16 := #[0x150a, 0x3c00, 0x7a1a, 0x8000, 0x0001, 0x7e01, 0x3e00, 0xbc00]
      let betaPal : Array UInt16 := #[0x950a, 0x0000, 0xf8e2, 0x8000, 0x0002, 0x3800, 0xb800, 0xfc00]
      let gammaWords : Array UInt16 := Array.ofFn (n := 192) fun i => gammaPal.getD (i.val % gammaPal.size) 0x3c00
      let betaWords : Array UInt16 := Array.ofFn (n := 192) fun i => betaPal.getD (i.val % betaPal.size) 0x0000
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 192 1 16)]
        nodes := #[
          { name := "gamma", op := .const (.fp16 (f16WordsToBytesTest gammaWords)),
            inputs := #[], outputs := #[(1, { shape := #[1, 192, 1, 1], dtype := .fp16 })] },
          { name := "beta", op := .const (.fp16 (f16WordsToBytesTest betaWords)),
            inputs := #[], outputs := #[(2, { shape := #[1, 192, 1, 1], dtype := .fp16 })] },
          { name := "mul_g", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(3, mkTy 192 1 16)] },
          { name := "add_b", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, mkTy 192 1 16)] }
        ]
        outputs := #[4]
      }
      let (ane, _, cm) ← checkStrictE2E s!"{tgt.name}/vit-ln-gamma-beta-192" g 3211
      if cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/vit-ln-gamma-beta-192: expected 2 tasks, got {cm.verifySummary.total}"
      if ane.staticConsts.size != 2 then
        throw s!"{tgt.name}/vit-ln-gamma-beta-192: expected 2 staticConsts, got {ane.staticConsts.size}"
      let physInCount := (cm.info.surfaces.filter (·.direction == .input)).size
      if physInCount != 2 then
        throw s!"{tgt.name}/vit-ln-gamma-beta-192: expected 2 physical input surfaces (1 runtime + 1 packed const), got {physInCount}"
      pure ()

    -- 4h. M7.1b: ViT `cls_token` `CoreOp.concat` (2 DMA copy tasks, 0 `const_gen` tasks):
    --     - 3D `[1, 1, 192] + [1, 196, 192] -> [1, 197, 192]` (`Concat(axis=1)` -> C-concat)
    --     - 4D `[1, 1, 1, 192] + [1, 1, 196, 192] -> [1, 1, 197, 192]` (`Concat(axis=2)` H-concat)
    --     - 4D `[1, 1, 1, 192] + [1, 196, 1, 192] -> [1, 197, 1, 192]` (`Concat(axis=1)` C-concat)
    --     - `concat(cls_token, relu(x))` confirming `needsInputNeNorm == false` when runtime input is normalized!
    checks := checks.push fun () => do
      let clsWords : Array UInt16 := Array.ofFn (n := 192) fun i =>
        let pal : Array UInt16 := #[0x150a, 0x950a, 0x3c00, 0xbc00, 0x3800, 0x0000, 0x7a1a, 0x0001]
        pal.getD (i.val % pal.size) 0x3c00
      let g3d : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "patches", { shape := #[1, 196, 192], dtype := .fp16 })]
        nodes := #[
          { name := "cls", op := .const (.fp16 (f16WordsToBytesTest clsWords)),
            inputs := #[], outputs := #[(1, { shape := #[1, 1, 192], dtype := .fp16 })] },
          { name := "cat", op := .concat 1, inputs := #[1, 0],
            outputs := #[(2, { shape := #[1, 197, 192], dtype := .fp16 })] }
        ]
        outputs := #[2]
      }
      let (_, _, cm3d) ← checkStrictMultiE2E s!"{tgt.name}/vit-cls-token-concat-3d" g3d 3212
      if cm3d.verifySummary.total != 2 then
        throw s!"{tgt.name}/vit-cls-token-concat-3d: expected 2 DMA tasks (0 const_gen), got {cm3d.verifySummary.total}"

      let g4dH : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "patches", mkTy 1 196 192)]
        nodes := #[
          { name := "cls", op := .const (.fp16 (f16WordsToBytesTest clsWords)),
            inputs := #[], outputs := #[(1, mkTy 1 1 192)] },
          { name := "cat", op := .concat 2, inputs := #[1, 0],
            outputs := #[(2, mkTy 1 197 192)] }
        ]
        outputs := #[2]
      }
      let (_, _, cm4dH) ← checkStrictE2E s!"{tgt.name}/vit-cls-token-concat-4d-h" g4dH 3213
      if cm4dH.verifySummary.total != 2 then
        throw s!"{tgt.name}/vit-cls-token-concat-4d-h: expected 2 DMA tasks (0 const_gen), got {cm4dH.verifySummary.total}"

      let g4dC : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "patches", mkTy 196 1 192)]
        nodes := #[
          { name := "cls", op := .const (.fp16 (f16WordsToBytesTest clsWords)),
            inputs := #[], outputs := #[(1, mkTy 1 1 192)] },
          { name := "cat", op := .concat 1, inputs := #[1, 0],
            outputs := #[(2, mkTy 197 1 192)] }
        ]
        outputs := #[2]
      }
      let (_, _, cm4dC) ← checkStrictE2E s!"{tgt.name}/vit-cls-token-concat-4d-c" g4dC 3214
      if cm4dC.verifySummary.total != 2 then
        throw s!"{tgt.name}/vit-cls-token-concat-4d-c: expected 2 DMA tasks (0 const_gen), got {cm4dC.verifySummary.total}"

      -- Static cls_token + relu(x): runtime input is normalized by relu, static cls_token is neNorm-invariant,
      -- so `needsInputNeNorm` MUST be false (passes even with raw `-0.0` in `edgeInputEnv`)!
      let clsSmall : Array UInt16 := #[0x150a, 0x950a, 0x3c00, 0xbc00, 0x3800, 0x0000, 0x7a1a, 0x0001]
      let gReluCat : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 1 7 8)]
        nodes := #[
          { name := "cls", op := .const (.fp16 (f16WordsToBytesTest clsSmall)),
            inputs := #[], outputs := #[(1, mkTy 1 1 8)] },
          { name := "r", op := .lut .relu, inputs := #[0], outputs := #[(2, mkTy 1 7 8)] },
          { name := "cat", op := .concat 2, inputs := #[1, 2], outputs := #[(3, mkTy 1 8 8)] }
        ]
        outputs := #[3]
      }
      let (aneRC, _, cmRC) ← checkStrictE2EWithEnv s!"{tgt.name}/vit-cls-token-concat-after-relu"
        gReluCat (edgeInputEnv 0 { c := 1, h := 7, w := 8 })
      match extractMultiDagAne? aneRC with
      | none => throw s!"{tgt.name}/vit-cls-token-concat-after-relu: extractMultiDagAne? failed"
      | some descRC =>
        if descRC.needsInputNeNorm then
          throw s!"{tgt.name}/vit-cls-token-concat-after-relu: expected needsInputNeNorm = false"
      if cmRC.verifySummary.total != 3 then
        throw s!"{tgt.name}/vit-cls-token-concat-after-relu: expected 3 tasks (1 relu + 2 concat DMA, 0 const_gen), got {cmRC.verifySummary.total}"
      pure ()
  runChecks parallel checks

/-- Group 6: Negative fail-closed tests (div-by-0, non-neNorm const in div/concat, tampered static
    const values/HWX, and `constAnchor` validator rejection rules). -/
private def checkConstBinaryNegative : Except String Unit := do
  -- 6a. Scalar division by zero (`x / 0.0`)
  let gDivZero : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[
      { name := "z", op := .const (.fp16 (f16WordsToBytesTest #[0x0000])),
        inputs := #[], outputs := #[(1, { shape := #[], dtype := .fp16 })] },
      { name := "div0", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 4)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "strict-reject-scalar-div-zero"
    "scalar-constant div requires non-zero divisor"
    (lowerCoreToAne gDivZero {})

  -- 6b. Non-neNorm constant divisor in `div` (`-0.0` and NaN rejected)
  for (lbl, badW) in #[("neg-zero", (0x8000 : UInt16)), ("nan", 0x7e01)] do
    let gBadDiv : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 2 2 4)]
      nodes := #[
        { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[badW, 0x3c00])),
          inputs := #[], outputs := #[(1, mkTy 2 1 1)] },
        { name := "div", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 4)] }
      ]
      outputs := #[2]
    }
    expectErrorContains s!"strict-reject-const-div-{lbl}"
      "constant divisor for div must be neNorm-invariant"
      (lowerCoreToAne gBadDiv {})

  -- 6c. Non-neNorm constant operand in `concat` (`-0.0` and NaN rejected)
  for (lbl, badW) in #[("neg-zero", (0x8000 : UInt16)), ("nan", 0x7e01)] do
    let gBadCat : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 2 1 4)]
      nodes := #[
        { name := "cls", op := .const (.fp16 (f16WordsToBytesTest #[badW, 0x3c00])),
          inputs := #[], outputs := #[(1, mkTy 2 1 1)] },
        { name := "cat", op := .concat 3, inputs := #[1, 0], outputs := #[(2, mkTy 2 1 5)] }
      ]
      outputs := #[2]
    }
    expectErrorContains s!"strict-reject-const-concat-{lbl}"
      "must be neNorm-invariant"
      (lowerCoreToAne gBadCat {})

  -- 6d. Tamper tests on bundled static constants:
  --     (i) `validateCoreToAne` rejects tampered `staticConsts` words vs CoreIR graph
  --     (ii) `validateMultiDagHwx` rejects HWX with wrong input surface count (missing packed const surface)
  let gMatA : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[0x3c00, 0xc000, 0x3800, 0x4200])),
        inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
      { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }
    ]
    outputs := #[2]
  }
  let gMatB : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[0x3c00, 0xc000, 0x3800, 0x4400])),
        inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
      { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }
    ]
    outputs := #[2]
  }
  let gScalar1 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "c1", op := .const (.fp16 (f16WordsToBytesTest #[0x3c00])),
        inputs := #[], outputs := #[(1, { shape := #[], dtype := .fp16 })] },
      { name := "add1", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }
    ]
    outputs := #[2]
  }
  let (aneA, _, cmA) ← checkStrictE2E "tamper-setup-matA" gMatA 3401 (checkRun := false)
  let (aneB, _, _) ← checkStrictE2E "tamper-setup-matB" gMatB 3401 (checkRun := false)
  let (_, _, cmScalar) ← checkStrictE2E "tamper-setup-scalar" gScalar1 3402 (checkRun := false)
  expectErrorContains "tamper-static-const-words" "static constant layout mismatch"
    (validateCoreToAne gMatA aneB)
  expectErrorContains "tamper-missing-const-surface" "expected 2 physical input surface(s), got 1"
    (validateMultiDagHwx aneA cmScalar.hwx cmScalar.info true)

  -- 6e. Dedicated negative tests for `constAnchor` validator rejection rules
  let inDimsA : TensorDims := { c := 4, h := 2, w := 4 }
  let ancNodeA : DagAneNode := .constAnchor 0 10 inDimsA
  let textA ← readSlice cmA.hwx cmA.info.textSection.offset.toNat cmA.info.textSection.size.toNat
  let tasksA ← decodeTaskStream cmA.info.target textA
  let some taskPe0 := tasksA[0]? | throw "constAnchor-neg-setup: missing task 0"
  let outsA := cmA.info.surfaces.filter (·.direction == .output)
  let insA := cmA.info.surfaces.filter (·.direction == .input)
  let some out0A := outsA[0]? | throw "constAnchor-neg-setup: missing output surface 0"
  let some in0A := insA[0]? | throw "constAnchor-neg-setup: missing input surface 0"
  let inRegA : Machine.MemRegion := inputSurfRegion in0A inDimsA

  -- (1) ValidateDag: constAnchor input not live
  expectErrorContains "validateDag-constAnchor-not-live"
    "constAnchor input value 99 is not live"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 0 (.constAnchor 99 10 inDimsA) taskPe0 [])

  -- (2) ValidateDag: constAnchor input dims mismatch
  expectErrorContains "validateDag-constAnchor-dims-mismatch"
    "constAnchor input value 0 dims mismatch"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 0 ancNodeA taskPe0
      [(0, inRegA, { c := 2, h := 2, w := 4 }, true)])

  -- (3) ValidateDag: constAnchor mapped to non-neView task (task 0 is PE add)
  expectErrorContains "validateDag-constAnchor-non-neView-task"
    "expected NE view task for constAnchor"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 0 ancNodeA taskPe0
      [(0, inRegA, inDimsA, true)])

  -- (4) ValidateCoreToAne: constAnchor dims mismatch
  expectErrorContains "validateCoreToAne-constAnchor-dims-mismatch"
    "no matching CoreIR constAnchor"
    (findMatchingCoreNodes [.constAnchor 0 10 inDimsA] (.constAnchor 0 1 { c := 2, h := 2, w := 4 }) [(0, 0)])

  -- (5) ValidateStripDag (H-strip): validateStripNodeTask rejects constAnchor
  expectErrorContains "validateStripDag-constAnchor-step"
    "constAnchor is not eligible for H-strip"
    (validateStripNodeTask cmA.hwx cmA.info out0A [] 2 4 tasksA.size 0 ancNodeA taskPe0 0 1 0 1 [])

public def constBinaryStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict slice3: CoreOp.elemUnary (.scalarDiv c) and runtime CoreOp.elemBinary .div (same & broadcast) bit-exact on H16 & H17"
    (checkScalarAndRuntimeDiv parallel),
  fun () => checkOk "v2-strict slice3: scalar & uniform constant add/sub/mul/div (both x op c and c op x, incl. ±0.0/subnormals/±40000/±Inf/NaN & invLUT-diff divisors) bit-exact on H16 & H17"
    (checkScalarUniformConstBinary parallel),
  fun () => checkOk "v2-strict slice3 + M7.1b: bundled static constants (per-channel, [W], causal mask f32/-inf, 4D RoPE cached, W=1, ViT pos_embed 192x197 1-task, LN gamma/beta 2-task, cls_token 3D/4D concat 2-DMA-task) bit-exact on H16 & H17"
    (checkMaterializedConstBinary parallel),
  fun () => checkOk "v2-strict slice3 + M7.1b negative: fail-closed rejections (div-by-0, non-neNorm const div/concat, tampered staticConst/surface, and constAnchor ValidateDag/CoreToAne/H-strip rules)"
    checkConstBinaryNegative
]

end VerifiedTests
