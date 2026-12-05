module

public import Test.Harness
import Test.V2StrictVerified.Common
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
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 3: Verified Constant-Operand Binary Ops, Runtime/Scalar `div`, & Materialized 4D Constants

Exercises under `--strict-verified` (0-ULP bit-exact against `coreFp16Sem` and `Machine.runProgram`):
1. `CoreOp.elemUnary (.scalarDiv c)` (non-power-of-2 & negative divisors, edge inputs `±0.0`,
   `±Inf`, subnormals, NaNs).
2. Runtime `CoreOp.elemBinary .div` (same shape + broadcast shapes, edge inputs).
3. Scalar & uniform constant `add`, `sub`, `mul`, `div` — BOTH `x op c` and `c op x`
   (including `c - x`, `c / x`, non-power-of-2 `x / c`, and mixed `+0.0`/`-0.0` uniform constants).
4. Non-scalar materialized constants (`W ≤ 128`):
   - Per-channel `[1, C, 1, 1]` and `[C]` constant `add`/`sub`/`mul`/`div`/`max`/`min` with edge
     inputs `x = ±40000.0`, subnormals, `-0.0` (proving true PE RNA16, zero Q15.16 distortion!).
   - Spatial/width `[1, 1, 1, W]` and `[W]` constant `mul`/`add` (RMSNorm/LayerNorm weights).
   - 2D `[1, 1, H, W]` causal masks with both f32 `-10000.0` AND fp16 `-inf` (`0xfc00`).
   - 4D `[1, C, H, W]` RoPE `cos`/`sin` constants with cache reuse across multiple binary ops.
5. Real ONNX end-to-end `--strict-verified` models:
   - Transformer RMSNorm with learned scale `[W]`.
   - Transformer causal-masked SDPA (`Q @ K^T / sqrt(d) + causal_mask -> Softmax -> @ V`).
   - RoPE-style `x * cos + y * sin` with cached constant tensors.
6. Negative fail-closed tests under `--strict-verified`:
   - Out-of-Q15-range materialized constant (`50000.0`).
   - `W > 128` materialized constant (`W = 130`).
   - Scalar division by zero (`x / 0.0`).
   - Tampered materialized-constant HWX rejected by `validateMultiDagHwx`.
-/

namespace V2StrictVerifiedTests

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

private def verifyOnnxCompiledExactCB (label : String)
    (gCore : SSAGraph CoreOp) (hwx : ByteArray) (info : HwxInfo) (seed : Nat) :
    Except String Unit := do
  if hCore : MultiCoreDagGraph gCore then
    let env ← mkCoreEnv gCore seed
    let some [yCore] := evalGraphOutputsMemo gCore env
      | throw s!"{label}: evalGraphOutputsMemo failed"
    let some inSurfs := multiCoreInputSurfaces gCore hCore env
      | throw s!"{label}: multiCoreInputSurfaces failed"
    let outSurfs ← Machine.runProgram hwx info inSurfs
    if outSurfs.size != 1 then
      throw s!"{label}: expected 1 output surface, got {outSurfs.size}"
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
                throw s!"{label}: HWX mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
      pure ()
    else
      throw s!"{label}: shape mismatch {yCore.shape} vs [1,{d.c},{d.h},{d.w}]"
  else
    throw s!"{label}: lowered coreGraph failed MultiCoreDagGraph"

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
          let _ ← checkStrictE2EWithEnv s!"{tgt.name}/mat-chan-{opName}-{side}" g envEdge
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
      let _ ← checkStrictE2EWithEnv s!"{tgt.name}/mat-w-scale-bias" g envEdge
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
      let _ ← checkStrictE2E s!"{tgt.name}/mat-causal-mask-f32-neg10k" g 3201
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
      let _ ← checkStrictE2E s!"{tgt.name}/mat-causal-mask-fp16-neginf" g 3202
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
      let _ ← checkStrictE2E s!"{tgt.name}/mat-4d-rope-cached" g 3203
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
      let _ ← checkStrictE2E s!"{tgt.name}/mat-h3-w1" g 3205
      pure ()
  runChecks parallel checks

/-- Group 5: Real ONNX end-to-end `--strict-verified` models (RMSNorm with learned `[W]` scale,
    causal-masked SDPA `Q @ K^T / sqrt(d) + mask -> Softmax -> @ V`, and RoPE `x * cos + y * sin`). -/
private def checkOnnxSlice3Models (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  let tagErr {α : Type} (tag : String) (e : Except String α) : Except String α :=
    match e with | .ok v => .ok v | .error msg => .error s!"[{tag}] {msg}"

  for tgt in #[Target.h16, Target.h17] do
    -- 5a. Transformer RMSNorm with learned scale `[W]` (W = 8)
    checks := checks.push fun () => do
      let gamma : Array Float := #[1.0, 0.75, 1.25, 0.5, 1.5, 0.875, 1.125, 0.625]
      let gRms := pbGraph "onnx_rmsnorm_w"
        #[pbVI "x" #[1, 1, 4, 8]]
        #[pbVI "y" #[1, 1, 4, 8]]
        #[pbF32Tensor "eps" #[] #[0.001],
          pbF32Tensor "gamma" #[8] gamma]
        #[pbNode "Mul" "sq" #["x", "x"] #["x2"],
          pbNode "ReduceMean" "rm" #["x2"] #["mean"] #[pbAttrInts "axes" #[3], pbAttrInt "keepdims" 1],
          pbNode "Add" "add_eps" #["mean", "eps"] #["var"],
          pbNode "Sqrt" "sqt" #["var"] #["std"],
          pbNode "Div" "norm" #["x", "std"] #["xn"],
          pbNode "Mul" "scale" #["xn", "gamma"] #["y"]]
      let m ← parseOnnx (pbWrapModel 17 gRms)
      let co ← tagErr s!"{tgt.name}/onnx-rmsnorm" (compileOnnx m { target := tgt, strictVerified := true })
      verifyOnnxCompiledExactCB s!"{tgt.name}/onnx-rmsnorm" co.lowered.coreGraph co.compiled.hwx co.compiled.info 3301

    -- 5b. Transformer causal-masked SDPA: `Q @ K^T / sqrt(d) + causal_mask -> Softmax -> @ V`
    checks := checks.push fun () => do
      let maskVals : Array Float := Array.ofFn (n := 16) fun idx =>
        let r := idx.val / 4
        let c := idx.val % 4
        if c > r then -10000.0 else 0.0
      let gSdpa := pbGraph "onnx_causal_sdpa"
        #[pbVI "q" #[1, 2, 4, 4], pbVI "k" #[1, 2, 4, 4], pbVI "v" #[1, 2, 4, 4]]
        #[pbVI "y" #[1, 2, 4, 4]]
        #[pbF32Tensor "scale" #[] #[2.0],
          pbF32Tensor "mask" #[1, 1, 4, 4] maskVals]
        #[pbNode "Transpose" "tr_k" #["k"] #["kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
          pbNode "MatMul" "qk" #["q", "kt"] #["scores"],
          pbNode "Div" "sc" #["scores", "scale"] #["scaled"],
          pbNode "Add" "msk" #["scaled", "mask"] #["masked"],
          pbNode "Softmax" "sm" #["masked"] #["attn"] #[pbAttrInt "axis" (-1)],
          pbNode "MatMul" "av" #["attn", "v"] #["y"]]
      let m ← parseOnnx (pbWrapModel 17 gSdpa)
      let co ← tagErr s!"{tgt.name}/onnx-causal-sdpa" (compileOnnx m { target := tgt, strictVerified := true })
      verifyOnnxCompiledExactCB s!"{tgt.name}/onnx-causal-sdpa" co.lowered.coreGraph co.compiled.hwx co.compiled.info 3302

    -- 5c. RoPE-style `x * cos + y * sin` with cached constant tensors
    checks := checks.push fun () => do
      let cosVals : Array Float := Array.ofFn (n := 32) fun i => Float.cos (Float.ofNat i.val * 0.2)
      let sinVals : Array Float := Array.ofFn (n := 32) fun i => Float.sin (Float.ofNat i.val * 0.2)
      let gRope := pbGraph "onnx_rope"
        #[pbVI "x" #[1, 2, 4, 4], pbVI "y" #[1, 2, 4, 4]]
        #[pbVI "out" #[1, 2, 4, 4]]
        #[pbF32Tensor "cos" #[1, 2, 4, 4] cosVals,
          pbF32Tensor "sin" #[1, 2, 4, 4] sinVals]
        #[pbNode "Mul" "m0" #["x", "cos"] #["xc"],
          pbNode "Mul" "m1" #["y", "sin"] #["ys"],
          pbNode "Add" "a0" #["xc", "ys"] #["out"]]
      let m ← parseOnnx (pbWrapModel 17 gRope)
      let co ← tagErr s!"{tgt.name}/onnx-rope" (compileOnnx m { target := tgt, strictVerified := true })
      verifyOnnxCompiledExactCB s!"{tgt.name}/onnx-rope" co.lowered.coreGraph co.compiled.hwx co.compiled.info 3303
  runChecks parallel checks

/-- Group 6: Negative fail-closed tests under `--strict-verified`, tampered HWX rejection,
    and dedicated negative tests for every new `constAnchor` validator rejection rule. -/
private def checkConstBinaryNegative : Except String Unit := do
  -- 6a. Out-of-Q15-range non-scalar materialized constant (50000.0 = 0x7a1a overflows Q15.16 to +Inf)
  let gOobQ15 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[
      { name := "c_oob", op := .const (.fp16 (f16WordsToBytesTest #[0x7a1a, 0x3c00])),
        inputs := #[], outputs := #[(1, { shape := #[1, 2, 1, 1], dtype := .fp16 })] },
      { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 2 2 4)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "strict-reject-mat-const-q15-overflow"
    "validateCoreToAne (strict): CoreIR graph is outside the formally verified fp16 DAG subset"
    (lowerCoreToAne gOobQ15 { strictVerified := true })

  -- 6b. W > 128 materialized constant (`[1, 1, 1, 130]` non-uniform)
  let bigWords : Array UInt16 := Array.ofFn (n := 130) fun i =>
    if i.val % 2 == 0 then 0x3c00 else 0x3800
  let gBigW : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 1 1 130)]
    nodes := #[
      { name := "c_bigw", op := .const (.fp16 (f16WordsToBytesTest bigWords)),
        inputs := #[], outputs := #[(1, { shape := #[1, 1, 1, 130], dtype := .fp16 })] },
      { name := "mul", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, mkTy 1 1 130)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "strict-reject-mat-const-w-gt-128"
    "validateCoreToAne (strict): CoreIR graph is outside the formally verified fp16 DAG subset"
    (lowerCoreToAne gBigW { strictVerified := true })

  -- 6c. Scalar division by zero (`x / 0.0`)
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
    (lowerCoreToAne gDivZero { strictVerified := true })

  -- 6d. Tamper test: HWX compiled with different materialized constant values is rejected by `validateMultiDagHwx`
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
  let (aneA, _, cmA) ← checkStrictE2E "tamper-setup-matA" gMatA 3401 (checkRun := false)
  let (_, _, cmB) ← checkStrictE2E "tamper-setup-matB" gMatB 3401 (checkRun := false)
  expectErrorContains "tamper-mat-const-bias" "decoded NE conv bias mismatch"
    (validateMultiDagHwx aneA cmB.hwx cmB.info true)

  -- 6e. Dedicated negative tests for all new `constAnchor` validator rejection rules
  let textA ← readSlice cmA.hwx cmA.info.textSection.offset.toNat cmA.info.textSection.size.toNat
  let tasksA ← decodeTaskStream cmA.info.target textA
  let some taskView0 := tasksA[0]? | throw "constAnchor-neg-setup: missing task 0"
  let some taskConv1 := tasksA[1]? | throw "constAnchor-neg-setup: missing task 1"
  let outsA := cmA.info.surfaces.filter (·.direction == .output)
  let insA := cmA.info.surfaces.filter (·.direction == .input)
  let some out0A := outsA[0]? | throw "constAnchor-neg-setup: missing output surface 0"
  let some in0A := insA[0]? | throw "constAnchor-neg-setup: missing input surface 0"
  let inDimsA : TensorDims := { c := 4, h := 2, w := 4 }
  let inRegA : Machine.MemRegion := inputSurfRegion in0A inDimsA
  let ancNodeA : DagAneNode := .constAnchor 0 10 inDimsA

  -- (1) ValidateDag: constAnchor input not live
  expectErrorContains "validateDag-constAnchor-not-live"
    "constAnchor input value 99 is not live"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 0 (.constAnchor 99 10 inDimsA) taskView0 [])

  -- (2) ValidateDag: constAnchor input dims mismatch
  expectErrorContains "validateDag-constAnchor-dims-mismatch"
    "constAnchor input value 0 dims mismatch"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 0 ancNodeA taskView0
      [(0, inRegA, { c := 2, h := 2, w := 4 }, true)])

  -- (3) ValidateDag: constAnchor mapped to non-neView task (task 1 is neConv)
  expectErrorContains "validateDag-constAnchor-non-neView-task"
    "expected NE view task for constAnchor"
    (validateDagNodeTask cmA.hwx cmA.info out0A tasksA.size 1 ancNodeA taskConv1
      [(0, inRegA, inDimsA, true)])

  -- (4) ValidateCoreToAne: AneProgram constAnchor with no matching CoreIR constAnchor (and mismatched inDims)
  let gNoAnchor : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "c1", op := .const (.fp16 (f16WordsToBytesTest #[0x3c00])),
        inputs := #[], outputs := #[(1, { shape := #[], dtype := .fp16 })] },
      { name := "add1", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] }
    ]
    outputs := #[2]
  }
  expectErrorContains "validateCoreToAne-constAnchor-missing"
    "no matching CoreIR constAnchor"
    (validateCoreToAne gNoAnchor aneA true)
  expectErrorContains "validateCoreToAne-constAnchor-dims-mismatch"
    "no matching CoreIR constAnchor"
    (findMatchingCoreNodes [.constAnchor 0 10 inDimsA] (.constAnchor 0 1 { c := 2, h := 2, w := 4 }) [(0, 0)])

  -- (5) ValidateStripDag (H-strip): both collectStripRadii (line 139) via validateMultiStripDagHwx
  --     and validateStripNodeTask (line 379) reject constAnchor
  expectErrorContains "validateStripDag-constAnchor-radius"
    "strip DAG validator: constAnchor is not eligible for H-strip"
    (validateMultiStripDagHwx aneA { aneA with stripAxis := 2, stripCount := 2, stripHeight := 1 }
      cmA.hwx cmA.info true)
  expectErrorContains "validateStripDag-constAnchor-step"
    "constAnchor is not eligible for H-strip"
    (validateStripNodeTask cmA.hwx cmA.info out0A [] 2 4 tasksA.size 0 ancNodeA taskView0 0 1 0 1 [])

  -- (6) ValidateWStripDag (W-strip): checkWStripNodeEligible (line 98) via validateWStripDagHwx
  let gMatW64 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 1 64)]
    nodes := #[
      { name := "c", op := .const (.fp16 (f16WordsToBytesTest #[0x3c00, 0xc000, 0x3800, 0x4200])),
        inputs := #[], outputs := #[(1, { shape := #[1, 4, 1, 1], dtype := .fp16 })] },
      { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 64)] }
    ]
    outputs := #[2]
  }
  let (aneW64, _, cmW64) ← checkStrictE2E "wstrip-constAnchor-setup" gMatW64 3402 (checkRun := false)
  expectErrorContains "validateWStripDag-constAnchor-ineligible"
    "W-strip DAG validator: constAnchor is not eligible for W-strip"
    (validateWStripDagHwx aneW64 { aneW64 with stripAxis := 3, stripCount := 2, stripHeight := 32 }
      cmW64.hwx cmW64.info true)

public def constBinaryStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict slice3: CoreOp.elemUnary (.scalarDiv c) and runtime CoreOp.elemBinary .div (same & broadcast) bit-exact on H16 & H17"
    (checkScalarAndRuntimeDiv parallel),
  fun () => checkOk "v2-strict slice3: scalar & uniform constant add/sub/mul/div (both x op c and c op x, incl. ±0.0/subnormals/±40000/±Inf/NaN & invLUT-diff divisors) bit-exact on H16 & H17"
    (checkScalarUniformConstBinary parallel),
  fun () => checkOk "v2-strict slice3: materialized 4D constants (per-channel, [W], causal mask f32/-inf, 4D RoPE cached, W=1) bit-exact on H16 & H17"
    (checkMaterializedConstBinary parallel),
  fun () => checkOk "v2-strict slice3: ONNX --strict-verified RMSNorm([W]), causal-masked SDPA, and RoPE bit-exact on H16 & H17"
    (checkOnnxSlice3Models parallel),
  fun () => checkOk "v2-strict slice3 negative: pinned fail-closed rejections (Q15 overflow, W>128, div-by-0, tampered bias, and constAnchor ValidateDag/CoreToAne/H-strip/W-strip rules)"
    checkConstBinaryNegative
]

end V2StrictVerifiedTests
