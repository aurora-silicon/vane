module

public import Test.Harness
import Test.Verified.Common
import Vane.IR.Validate
import Vane.Backend.LayoutSelect

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 5 Strict Verified Tests — Composite Unary Ops (`.log`, `.softplus`),
# Physical No-Op 4D Views + Oversized-Transpose Output Copy (`needsCopy`)

Exercises:
1. `f16Ln2 == floatToF16CanonicalZero 0.6931471805599453` (`0x398c`).
2. Positive E2E `--strict-verified` CoreIR → HWX → `Machine.runProgram` / `Machine.runBytes`
   bit-exact tests for `CoreOp.elemUnary .log` and `.softplus` (standalone & composed,
   including edge fp16 values: `+0`, `-0`, negative, `1`, `2`, `±Inf`, subnormals, NaN)
   on both H16 and H17.
3. Positive E2E `--strict-verified` tests WITHOUT `viewSimplify` (direct `lowerCoreToAne` +
   `compileAneProgram`, matching `--no-fuse`) for zero-copy physical no-op 4D views
   (`reshape` with `outDims == inDims`, identity `transpose #[0, 1, 2, 3]`, and full-span
   `slice #[0,0,0,0] #[1,c,h,w] #[1,1,1,1]`):
   - mid-graph, chained, at graph output, feeding `slice4D` and `hwConcat`, and in multi-output
     graphs (including two distinct outputs aliasing the same producer through no-op views).
   - oversized `planTransposeScratch` followed by physical no-op view(s) at graph output
     (exercising `needsCopy` trailing `neAct .copy`).
4. Negative tests with pinned error substrings / `none` on spec extractors:
   - raw input aliased to graph output via physical no-op view rejected (`extractCoreDag?` /
     `extractMultiCoreDag? == none` and strict compile rejected).
   - raw input passed through physical no-op view into `slice4D` / `hwConcat` rejected.
   - invalid `reshape` / `transpose` / `slice` params rejected directly by `extractMultiCoreDag?`.
   - tampered `.log` / `.softplus` `AneProgram` (wrong `ln2` or `+1` constant) rejected by
     `validateCoreToAne` with pinned error substring.
-/

namespace VerifiedTests

private def edgeLogSoftplusPalette : Array UInt16 := #[
  0x0000, -- +0.0
  0x8000, -- -0.0
  0x0001, -- smallest positive subnormal
  0x8001, -- smallest negative subnormal
  0x03ff, -- largest positive subnormal
  0x83ff, -- largest negative subnormal
  0x0400, -- smallest positive normal
  0x3800, -- 0.5
  0xb800, -- -0.5
  0x3c00, -- 1.0
  0xbc00, -- -1.0
  0x4000, -- 2.0
  0xc000, -- -2.0
  0x4200, -- 3.0
  0xc200, -- -3.0
  0x4900, -- 10.0
  0xc900, -- -10.0
  0x7bff, -- +65504.0 (max finite)
  0xfbff, -- -65504.0
  0x7c00, -- +Inf
  0xfc00, -- -Inf
  0x7e00, -- canonical qNaN
  0x7e01, -- non-canonical qNaN
  0xfe00  -- negative qNaN
]

private def mkEdgeLogEnv (inId : ValueId) (d : TensorDims) : Env UInt16 :=
  let t : Tensor UInt16 d := fun ch r col =>
    let idx := (ch.val * d.h * d.w + r.val * d.w + col.val) % edgeLogSoftplusPalette.size
    edgeLogSoftplusPalette.getD idx 0x3c00
  Env.set Env.empty inId (tensorToTensorVal d t)

/-- Compile `g` directly (WITHOUT `dce` or `viewSimplify`, matching `--no-fuse`) under
    the verified pipeline and verify `Machine.runProgram` (plus `runProgramConcurrent` when
    `checkConc = true`) bit-for-bit against `evalGraphOutputsMemo g`. -/
private def checkStrictNoSimplifyMultiE2E (label : String) (g : SSAGraph CoreOp) (seed : Nat)
    (checkConc : Bool := false) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram) := do
  validateGraph g
  let aneProg ← lowerCoreToAne g {}
  let (aneOut, cm) ← compileAneProgram aneProg .off true
  verifyMultiRunExact label g g cm #[] seed checkConc
  pure (aneProg, aneOut, cm)

/-- Group 1: `f16Ln2` bit check + `.log` and `.softplus` standalone & composed with edge fp16 values. -/
private def checkCompositeUnaryOps (parallel : Bool) : Except String Unit := do
  let wantLn2 := floatToF16CanonicalZero 0.6931471805599453
  if f16Ln2 != 0x398c || f16Ln2 != wantLn2 then
    throw s!"f16Ln2 mismatch: got={toHex f16Ln2.toNat}, want={toHex wantLn2.toNat}"
  let mut checks : Array (Unit → Except String Unit) := #[]
  let dEdge : TensorDims := { c := 4, h := 2, w := 3 }
  let envEdge := mkEdgeLogEnv 0 dEdge
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 1a. Standalone `.log` with edge fp16 values (+0, -0, neg, 1, 2, Inf, subnormals, NaN)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy dEdge.c dEdge.h dEdge.w)]
        nodes := #[
          { name := "lg", op := .elemUnary .log, inputs := #[0], outputs := #[(1, mkTy dEdge.c dEdge.h dEdge.w)] }
        ]
        outputs := #[1]
      }
      let (_, _, cm) ← checkStrictE2EWithEnv s!"{tgt.name}/log-edge" g envEdge
      if cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/log-edge: expected 2 tasks (log2 + mul ln2), got {cm.verifySummary.total}"
      pure ()

    -- 1b. Standalone `.softplus` with edge fp16 values
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy dEdge.c dEdge.h dEdge.w)]
        nodes := #[
          { name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(1, mkTy dEdge.c dEdge.h dEdge.w)] }
        ]
        outputs := #[1]
      }
      let (_, _, cm) ← checkStrictE2EWithEnv s!"{tgt.name}/softplus-edge" g envEdge
      if cm.verifySummary.total != 4 then
        throw s!"{tgt.name}/softplus-edge: expected 4 tasks (exp + add1 + log2 + mul ln2), got {cm.verifySummary.total}"
      pure ()

    -- 1c. Composed: `softplus(x) -> log -> add(x)` (tests synthetic ID hygiene across chained composite ops)
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(1, ty)] },
          { name := "lg", op := .elemUnary .log, inputs := #[1], outputs := #[(2, ty)] },
          { name := "add", op := .elemBinary .add, inputs := #[2, 0], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/softplus-log-add" g 5101
      pure ()

    -- 1d. Composed: `1x1 conv -> softplus -> log` (multi-op pipeline)
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 1) 5107)),
            inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
          { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
            inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "sp", op := .elemUnary .softplus, inputs := #[2], outputs := #[(3, ty)] },
          { name := "lg", op := .elemUnary .log, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/conv-softplus-log" g 5109
      pure ()
  runChecks parallel checks

/-- Group 2: Zero-copy physical no-op 4D views (`reshape`, `transpose [0,1,2,3]`, full-span `slice`)
    compiled WITHOUT `viewSimplify` (direct `lowerCoreToAne` + `compileAneProgram`), verifying 0
    extra tasks and 0-ULP bit-exact equivalence across mid-graph, chained, graph-output,
    `slice4D`/`hwConcat` consumers, and multi-output graphs (including shared producer aliasing). -/
private def checkPhysicalNoOpViews (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 2a. Mid-graph chained no-op views: `relu -> no-op reshape -> id transpose -> full slice -> abs` (2 tasks)
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
          { name := "rs_id", op := .reshape #[1, 4, 4, 8], inputs := #[1], outputs := #[(2, ty)] },
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[2], outputs := #[(3, ty)] },
          { name := "sl_id", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[3], outputs := #[(4, ty)] },
          { name := "a1", op := .elemUnary .abs, inputs := #[4], outputs := #[(5, ty)] }
        ]
        outputs := #[5]
      }
      let (_, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-mid-chained" g 5201 (checkConc := true)
      if cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/noop-mid-chained: expected 2 tasks (0 for no-op views), got {cm.verifySummary.total}"
      pure ()

    -- 2b. Chained physical no-op views directly at graph output (1 task total)
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
          { name := "rs_id", op := .reshape #[1, 4, 4, 8], inputs := #[1], outputs := #[(2, ty)] },
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[2], outputs := #[(3, ty)] },
          { name := "sl_id", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let (_, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-at-output-chained" g 5203
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/noop-at-output-chained: expected 1 task, got {cm.verifySummary.total}"
      pure ()

    -- 2c. Physical no-op view on raw input feeding compute op (`no-op reshape(x) -> relu`, 1 task)
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "rs_in", op := .reshape #[1, 4, 4, 8], inputs := #[0], outputs := #[(1, ty)] },
          { name := "tr_in", op := .transpose #[0, 1, 2, 3], inputs := #[1], outputs := #[(2, ty)] },
          { name := "sl_in", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[2], outputs := #[(3, ty)] },
          { name := "r0", op := .lut .relu, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let (_, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-on-raw-input-to-relu" g 5205
      if cm.verifySummary.total != 1 then
        throw s!"{tgt.name}/noop-on-raw-input-to-relu: expected 1 task, got {cm.verifySummary.total}"
      pure ()

    -- 2d. Physical no-op views feeding `slice4D` and `hwConcat` (H-concat and W-concat)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 6 64)]
        nodes := #[
          { name := "n0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 6 64)] },
          { name := "rs_id", op := .reshape #[1, 4, 6, 64], inputs := #[1], outputs := #[(2, mkTy 4 6 64)] },
          { name := "sl_h", op := .slice #[0, 0, 1, 0] #[1, 4, 4, 32] #[1, 1, 1, 1], inputs := #[2], outputs := #[(3, mkTy 4 3 32)] },
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[3], outputs := #[(4, mkTy 4 3 32)] },
          { name := "sl_w", op := .slice #[0, 0, 1, 32] #[1, 4, 4, 48] #[1, 1, 1, 1], inputs := #[2], outputs := #[(5, mkTy 4 3 16)] },
          { name := "sl_id", op := .slice #[0, 0, 0, 0] #[1, 4, 3, 16] #[1, 1, 1, 1], inputs := #[5], outputs := #[(6, mkTy 4 3 16)] },
          { name := "wcat", op := .concat 3, inputs := #[4, 6], outputs := #[(7, mkTy 4 3 48)] },
          { name := "hcat", op := .concat 2, inputs := #[7, 7], outputs := #[(8, mkTy 4 6 48)] },
          { name := "out_id", op := .reshape #[1, 4, 6, 48], inputs := #[8], outputs := #[(9, mkTy 4 6 48)] }
        ]
        outputs := #[9]
      }
      let _ ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-feeding-slice4d-hwconcat" g 5207
      pure ()

    -- 2e. Multi-output graph with outputs aliased through physical no-op views,
    --     including two outputs resolving to the SAME producer ValueId!
    checks := checks.push fun () => do
      let ty := mkTy 4 4 8
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
          { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] },
          { name := "rs1", op := .reshape #[1, 4, 4, 8], inputs := #[1], outputs := #[(3, ty)] },
          { name := "tr1", op := .transpose #[0, 1, 2, 3], inputs := #[1], outputs := #[(4, ty)] },
          { name := "sl2", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[2], outputs := #[(5, ty)] }
        ]
        outputs := #[3, 4, 5]
      }
      let _ ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-multi-output-dup-producer" g 5209 (checkConc := true)
      pure ()

    -- 2f. Non-identity W-preserving transpose #[0, 2, 1, 3] after physical no-op view (NOT elided; 2 tasks)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 8)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 2 8)] },
          { name := "rs_id", op := .reshape #[1, 4, 2, 8], inputs := #[1], outputs := #[(2, mkTy 4 2 8)] },
          { name := "tr_ch", op := .transpose #[0, 2, 1, 3], inputs := #[2], outputs := #[(3, mkTy 2 4 8)] }
        ]
        outputs := #[3]
      }
      let (aneProg, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/noop-then-nonid-wpres-transpose" g 5211
      if aneProg.graph.nodes.size != 2 || cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/noop-then-nonid-wpres-transpose: expected 2 tasks (relu + dmaView transpose), got ane={aneProg.graph.nodes.size}, hwx={cm.verifySummary.total}"
      pure ()
  runChecks parallel checks

/-- Group 3: Oversized `planTransposeScratch` followed by physical no-op view(s) at graph output
    (exercising `producerHasOversizedScratch` / `needsCopy` trailing `neAct .copy`), plus the
    exact boundary `kernelOutEnd == y.span` where `needsCopy` must NOT be emitted. -/
private def checkOversizedTransposeNeedsCopy (parallel : Bool) : Except String Unit := do
  -- Confirm our test shape `[1, 12, 1, 6] --transpose [0,3,2,1]--> [1, 6, 1, 12]` indeed triggers oversized scratch
  let inDims : TensorDims := { c := 12, h := 1, w := 6 }
  if !isOversizedTranspose inDims #[0, 3, 2, 1] then
    throw "expected isOversizedTranspose {c:=12,h:=1,w:=6} #[0,3,2,1] = true"
  -- Confirm exact boundary `[1, 6, 1, 6] --transpose [0,3,2,1]--> [1, 6, 1, 6]` has kernelOutEnd == y.span (384 == 384)
  let bndDims : TensorDims := { c := 6, h := 1, w := 6 }
  if isOversizedTranspose bndDims #[0, 3, 2, 1] then
    throw "expected isOversizedTranspose {c:=6,h:=1,w:=6} #[0,3,2,1] = false"
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in (#[Target.h16, Target.h17] : Array Target) do
    -- 3a. Single-output: `relu -> oversized transpose [0,3,2,1] -> no-op reshape` (needsCopy!)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 12 1 6)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 12 1 6)] },
          { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 6 1 12)] },
          { name := "rs_id", op := .reshape #[1, 6, 1, 12], inputs := #[2], outputs := #[(3, mkTy 6 1 12)] }
        ]
        outputs := #[3]
      }
      let (aneProg, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/oversized-tr-noop-reshape" g 5301 (checkConc := true)
      -- Must have 3 tasks: relu + oversized transpose (scratch) + trailing neAct .copy (needsCopy)
      if aneProg.graph.nodes.size != 3 || cm.verifySummary.total != 3 then
        throw s!"{tgt.name}/oversized-tr-noop-reshape: expected 3 tasks (relu + tr + needsCopy), got ane={aneProg.graph.nodes.size}, hwx={cm.verifySummary.total}"
      pure ()

    -- 3b. Chained no-op views after oversized transpose at graph output + multi-output
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 12 1 6)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 12 1 6)] },
          { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 6 1 12)] },
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[2], outputs := #[(3, mkTy 6 1 12)] },
          { name := "sl_id", op := .slice #[0, 0, 0, 0] #[1, 6, 1, 12] #[1, 1, 1, 1], inputs := #[3], outputs := #[(4, mkTy 6 1 12)] },
          { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(5, mkTy 12 1 6)] }
        ]
        outputs := #[4, 5]
      }
      let _ ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/oversized-tr-chained-multi" g 5303 (checkConc := true)
      pure ()

    -- 3c. Boundary `kernelOutEnd == y.span` (`[1, 6, 1, 6] --transpose [0,3,2,1]--> [1, 6, 1, 6] -> no-op reshape`):
    --     NO trailing needsCopy (exact 2 tasks: relu + transpose)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 6 1 6)]
        nodes := #[
          { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 6 1 6)] },
          { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 6 1 6)] },
          { name := "rs_id", op := .reshape #[1, 6, 1, 6], inputs := #[2], outputs := #[(3, mkTy 6 1 6)] }
        ]
        outputs := #[3]
      }
      let (aneProg, _, cm) ← checkStrictNoSimplifyMultiE2E s!"{tgt.name}/exact-boundary-tr-no-needscopy" g 5305
      if aneProg.graph.nodes.size != 2 || cm.verifySummary.total != 2 then
        throw s!"{tgt.name}/exact-boundary-tr-no-needscopy: expected 2 tasks (relu + transpose, no needsCopy), got ane={aneProg.graph.nodes.size}, hwx={cm.verifySummary.total}"
      pure ()
  runChecks parallel checks

/-- Group 4: Dedicated negative tests with pinned error substrings / `none` on spec extractors
    for every Slice 5 rejection rule. -/
private def checkSlice5NegativeTests : Except String Unit := do
  let ty := mkTy 4 4 8
  -- 4a. Raw input aliased to graph output via each physical no-op view kind (+ chained)
  let rawNoOpCases : Array (String × Array (IRNode CoreOp) × ValueId) := #[
    ("raw-noop-reshape-out", #[{ name := "rs", op := .reshape #[1, 4, 4, 8], inputs := #[0], outputs := #[(1, ty)] }], 1),
    ("raw-noop-transpose-out", #[{ name := "tr", op := .transpose #[0, 1, 2, 3], inputs := #[0], outputs := #[(1, ty)] }], 1),
    ("raw-noop-slice-out", #[{ name := "sl", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, ty)] }], 1),
    ("raw-noop-chained-out", #[
      { name := "rs", op := .reshape #[1, 4, 4, 8], inputs := #[0], outputs := #[(1, ty)] },
      { name := "tr", op := .transpose #[0, 1, 2, 3], inputs := #[1], outputs := #[(2, ty)] }
    ], 2)
  ]
  for (lbl, nds, outId) in rawNoOpCases do
    let g : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", ty)]
      nodes := nds
      outputs := #[outId]
    }
    if (extractCoreDag? g).isSome then
      throw s!"{lbl}: expected extractCoreDag? = none"
    if (extractMultiCoreDag? g).isSome then
      throw s!"{lbl}: expected extractMultiCoreDag? = none"
    expectErrorContains lbl "outside the formally verified fp16 DAG subset"
      (lowerCoreToAne g {})

  -- 4a'. Direct tests of `resolveCoreOutputs` raw-input guard with NON-EMPTY compute nodes
  --      (ensuring `cNodes.isEmpty` does NOT shadow the `lookupShape env0 rOut` guard):
  --      Multi-output: `[relu(x) -> %1, no-op reshape(x) -> %2]`, outputs = #[1, 2]
  let gNonEmptyMultiRaw : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", ty)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
      { name := "rs_raw", op := .reshape #[1, 4, 4, 8], inputs := #[0], outputs := #[(2, ty)] }
    ]
    outputs := #[1, 2]
  }
  if (extractMultiCoreDag? gNonEmptyMultiRaw).isSome then
    throw "raw-noop-out-nonempty-multi: expected extractMultiCoreDag? = none"
  expectErrorContains "raw-noop-out-nonempty-multi" "outside the formally verified fp16 DAG subset"
    (lowerCoreToAne gNonEmptyMultiRaw {})

  --      Single-output: `[relu(x) -> %1, no-op reshape(x) -> %2]`, outputs = #[2]
  let gNonEmptySingleRaw : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", ty)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
      { name := "rs_raw", op := .reshape #[1, 4, 4, 8], inputs := #[0], outputs := #[(2, ty)] }
    ]
    outputs := #[2]
  }
  if (extractCoreDag? gNonEmptySingleRaw).isSome then
    throw "raw-noop-out-nonempty-single: expected extractCoreDag? = none"
  if (extractMultiCoreDag? gNonEmptySingleRaw).isSome then
    throw "raw-noop-out-nonempty-single: expected extractMultiCoreDag? = none"
  expectErrorContains "raw-noop-out-nonempty-single" "outside the formally verified fp16 DAG subset"
    (lowerCoreToAne gNonEmptySingleRaw {})

  -- 4b. Raw input passed through physical no-op view into `slice4D` / `hwConcat`:
  --     rejected by legacy `extractCoreDag?` (no EnvNeNorm), accepted & bit-exact under `MultiCoreDagGraph` (`needsInputNeNorm = true`)
  let gRawNoOpSlice4D : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 6 8)]
    nodes := #[
      { name := "rs_id", op := .reshape #[1, 4, 6, 8], inputs := #[0], outputs := #[(1, mkTy 4 6 8)] },
      { name := "sl_h", op := .slice #[0, 0, 1, 0] #[1, 4, 4, 8] #[1, 1, 1, 1], inputs := #[1], outputs := #[(2, mkTy 4 3 8)] }
    ]
    outputs := #[2]
  }
  if (extractCoreDag? gRawNoOpSlice4D).isSome then
    throw "raw-noop-into-slice4d: expected legacy extractCoreDag? = none"
  match extractMultiCoreDag? gRawNoOpSlice4D with
  | some d =>
    if !d.needsInputNeNorm then
      throw "raw-noop-into-slice4d: expected needsInputNeNorm = true"
  | none => throw "raw-noop-into-slice4d: expected extractMultiCoreDag? = some"
  let _ ← checkStrictNoSimplifyMultiE2E "h16/raw-noop-into-slice4d" gRawNoOpSlice4D 5220

  let gRawNoOpHwConcat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 8)]
    nodes := #[
      { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[0], outputs := #[(1, mkTy 4 3 8)] },
      { name := "hcat", op := .concat 2, inputs := #[1, 1], outputs := #[(2, mkTy 4 6 8)] }
    ]
    outputs := #[2]
  }
  if (extractCoreDag? gRawNoOpHwConcat).isSome then
    throw "raw-noop-into-hwconcat: expected legacy extractCoreDag? = none"
  match extractMultiCoreDag? gRawNoOpHwConcat with
  | some d =>
    if !d.needsInputNeNorm then
      throw "raw-noop-into-hwconcat: expected needsInputNeNorm = true"
  | none => throw "raw-noop-into-hwconcat: expected extractMultiCoreDag? = some"
  let _ ← checkStrictNoSimplifyMultiE2E "h16/raw-noop-into-hwconcat" gRawNoOpHwConcat 5221

  -- 4c. Invalid `reshape` / `transpose` / `slice` params rejected directly by `extractMultiCoreDag?`
  let gBadReshape : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
      { name := "bad_rs", op := .reshape #[1, 4, 4, 7], inputs := #[1], outputs := #[(2, mkTy 4 4 7)] }
    ]
    outputs := #[2]
  }
  if (extractMultiCoreDag? gBadReshape).isSome then
    throw "bad-reshape: expected extractMultiCoreDag? = none"

  let gBadTranspose : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
      { name := "bad_tr", op := .transpose #[1, 0, 2, 3], inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
    ]
    outputs := #[2]
  }
  if (extractMultiCoreDag? gBadTranspose).isSome then
    throw "bad-transpose: expected extractMultiCoreDag? = none"

  let gBadSlice : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 4 8)]
    nodes := #[
      { name := "r0", op := .lut .relu, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
      { name := "bad_sl", op := .slice #[0, 0, 0, 0] #[1, 4, 4, 8] #[1, 1, 1, 2], inputs := #[1], outputs := #[(2, mkTy 4 4 4)] }
    ]
    outputs := #[2]
  }
  if (extractMultiCoreDag? gBadSlice).isSome then
    throw "bad-slice: expected extractMultiCoreDag? = none"

  -- 4d. Tampered `.log` AneProgram (wrong ln2 constant) rejected by `validateCoreToAne`
  let gLog : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", ty)]
    nodes := #[{ name := "lg", op := .elemUnary .log, inputs := #[0], outputs := #[(1, ty)] }]
    outputs := #[1]
  }
  let aneLog ← lowerCoreToAne gLog {}
  let badLogNodes := aneLog.graph.nodes.map fun nd =>
    match nd.op with
    | .pe (.unary (.chain none none (some _))) plan? =>
      { nd with op := .pe (.unary (.chain none none (some 0x3c00))) plan? }
    | _ => nd
  let aneLogTampered : AneProgram := { aneLog with graph := { aneLog.graph with nodes := badLogNodes } }
  expectErrorContains "tamper-log-ln2" "no matching CoreIR unary node"
    (validateCoreToAne gLog aneLogTampered)

  -- 4e. Tampered `.softplus` AneProgram (wrong +1 constant) rejected by `validateCoreToAne`
  let gSp : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", ty)]
    nodes := #[{ name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(1, ty)] }]
    outputs := #[1]
  }
  let aneSp ← lowerCoreToAne gSp {}
  let badSpNodes := aneSp.graph.nodes.map fun nd =>
    match nd.op with
    | .pe (.unary (.chain none (some _) none)) plan? =>
      { nd with op := .pe (.unary (.chain none (some 0x4000) none)) plan? }
    | _ => nd
  let aneSpTampered : AneProgram := { aneSp with graph := { aneSp.graph with nodes := badSpNodes } }
  expectErrorContains "tamper-softplus-plus1" "no matching CoreIR unary node"
    (validateCoreToAne gSp aneSpTampered)

public def compositeUnaryAndNoOpStrictTasks (parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict slice5: f16Ln2 + elemUnary .log & .softplus (standalone, edge fp16, composed) bit-exact on H16 & H17"
    (checkCompositeUnaryOps parallel),
  fun () => checkOk "v2-strict slice5: zero-copy physical no-op 4D views (reshape, transpose [0,1,2,3], full slice) without viewSimplify on H16 & H17"
    (checkPhysicalNoOpViews parallel),
  fun () => checkOk "v2-strict slice5: oversized planTransposeScratch + physical no-op view at graph output (needsCopy) on H16 & H17"
    (checkOversizedTransposeNeedsCopy parallel),
  fun () => checkOk "v2-strict slice5 negative: raw-input no-op output/view rejection, invalid view params, and log/softplus tamper"
    checkSlice5NegativeTests
]

end VerifiedTests
