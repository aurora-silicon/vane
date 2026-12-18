module

public import Test.Harness
import Test.Verified.Common
import Vane.Backend.ValidateDag
import Vane.IR.Passes.Decompose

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
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Spec
open Vane.Spec.Machine


/-!
# Strict Verified View, MatMul, SDPA, & Transformer Block Tests
-/

namespace VerifiedTests

private def checkVerifiedViewPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. Identity zero-copy reshape `[1, 4, 2, 4] -> [1, 4, 2, 4]` (both fuel=0 zero-copy & fuel=2 viewSimplify)
    for fuel in #[0, 2] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 2 4)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 2 4)] },
            { name := "r_id", op := .reshape #[1, 4, 2, 4], inputs := #[1], outputs := #[(2, mkTy 4 2 4)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/reshape-id-f{fuel}" g 2102 (fuel := fuel)
        pure ()
    -- Also raw input -> identity reshape -> abs (fuel=0 keeps zero-copy identity reshape on raw input!)
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4)]
        nodes := #[
          { name := "r_id", op := .reshape #[1, 4, 2, 4], inputs := #[0], outputs := #[(1, mkTy 4 2 4)] },
          { name := "a", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 2 4)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/reshape-id-raw-to-abs" g 2101 (fuel := 0)
      pure ()

    -- 2. Non-identity reshape after normed op (`add` and `silu`):
    --    `[1, 4, 2, 4] -> [1, 8, 1, 4]` and `[1, 8, 1, 4] -> [1, 2, 4, 4]`
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 2 4), (1, "y", mkTy 4 2 4)]
        nodes := #[
          { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 2 4)] },
          { name := "r1", op := .reshape #[1, 8, 1, 4], inputs := #[2], outputs := #[(3, mkTy 8 1 4)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/add-reshape-4x2x4-to-8x1x4" g 2103
      pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 4)]
        nodes := #[
          { name := "s", op := .lut (.lut .silu), inputs := #[0], outputs := #[(1, mkTy 8 1 4)] },
          { name := "r2", op := .reshape #[1, 2, 4, 4], inputs := #[1], outputs := #[(2, mkTy 2 4 4)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/silu-reshape-8x1x4-to-2x4x4" g 2104
      pure ()

    -- 3. Identity transpose `#[0, 1, 2, 3]` (both fuel=0 zero-copy & fuel=2, and on raw input -> abs)
    for fuel in #[0, 2] do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 6)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
            { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[1], outputs := #[(2, mkTy 4 3 6)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/transpose-id-f{fuel}" g 2105 (fuel := fuel)
        pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 6)]
        nodes := #[
          { name := "tr_id", op := .transpose #[0, 1, 2, 3], inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
          { name := "a", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, mkTy 4 3 6)] }
        ]
        outputs := #[2]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-id-raw-to-abs" g 2106 (fuel := 0)
      pure ()

    -- 4. All 5 non-identity 4D transpose permutations after normed op (`abs`) on `[1, 4, 3, 6]`
    let trCases : Array (String × Array Nat × Nat × Nat × Nat) := #[
      ("perm-0132", #[0, 1, 3, 2], 4, 6, 3),
      ("perm-0213", #[0, 2, 1, 3], 3, 4, 6),
      ("perm-0231", #[0, 2, 3, 1], 3, 6, 4),
      ("perm-0312", #[0, 3, 1, 2], 6, 4, 3),
      ("perm-0321", #[0, 3, 2, 1], 6, 3, 4)
    ]
    for (tag, perm, oc, oh, ow) in trCases do
      checks := checks.push fun () => do
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 3 6)]
          nodes := #[
            { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
            { name := "tr", op := .transpose perm, inputs := #[1], outputs := #[(2, mkTy oc oh ow)] }
          ]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/transpose-{tag}" g 2110
        pure ()

    -- 5. `C > W` intermediate T-mode transpose triggering `planTransposeScratch`:
    --    `[1, 16, 2, 4]` -> `#[0, 3, 2, 1]` -> `[1, 4, 2, 16]` -> `relu`
    --    `[1, 12, 3, 4]` -> `#[0, 3, 1, 2]` -> `[1, 4, 12, 3]` -> `abs`
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 16 2 4)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 16 2 4)] },
          { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 4 2 16)] },
          { name := "r", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 2 16)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-scratch-16x2x4-0321" g 2120
      pure ()
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 12 3 4)]
        nodes := #[
          { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 12 3 4)] },
          { name := "tr", op := .transpose #[0, 3, 1, 2], inputs := #[1], outputs := #[(2, mkTy 4 12 3)] },
          { name := "b", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy 4 12 3)] }
        ]
        outputs := #[3]
      }
      let _ ← checkStrictE2E s!"{tgt.name}/transpose-scratch-12x3x4-0312" g 2121
      pure ()

  runChecks parallel checks

private def checkVerifiedMatmulPositive (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. 4D matmul matrix: H=1/2/4, M=1/4/16/20(2-slice)/35(3-slice), non-1.0 scaleBits
    let mm4dCases : Array (String × Nat × Nat × Nat × Nat × Bool × Bool × UInt16) := #[
      ("h1-m1-k8-n4",         1,  1,  8,  4, false, false, 0x3c00),
      ("h1-m4-k8-n4",         1,  4,  8,  4, false, false, 0x3c00),
      ("h2-m16-k16-n8-sc025", 2, 16, 16,  8, false, false, 0x3400),
      ("h2-m20-k8-n6-2slice", 2, 20,  8,  6, false, false, 0x3800),
      ("h2-m35-k4-n4-3slice", 2, 35,  4,  4, false, false, 0x3c00),
      ("h4-m4-k8-n6-sc025",   4,  4,  8,  6, false, true,  0x3400),
      -- All 4 (trA, trB) combinations with H=2
      ("h2-trFF",             2,  5,  7,  6, false, false, 0x3c00),
      ("h2-trFT",             2,  5,  7,  6, false, true,  0x3c00),
      ("h2-trTF",             2,  5,  7,  6, true,  false, 0x3c00),
      ("h2-trTT",             2,  5,  7,  6, true,  true,  0x3c00)
    ]
    for (tag, heads, m, k, n, trA, trB, sc) in mm4dCases do
      checks := checks.push fun () => do
        let aTy := if trA then mkTy heads k m else mkTy heads m k
        let bTy := if trB then mkTy heads n k else mkTy heads k n
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "a", aTy), (1, "b", bTy)]
          nodes := #[{ name := "mm", op := .matmul trA trB sc, inputs := #[0, 1], outputs := #[(2, mkTy heads m n)] }]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mm4d-{tag}" g (2200 + m + heads * 3) (checkUnmemo := (m <= 16))
        pure ()

    -- 2. Head-stacked matmul (`[1, H * rows, 1, cols]`): H=1 & H=2, all 4 (trA, trB), and M=20 (multi-slice)
    let mmHsCases : Array (String × Nat × Nat × Nat × Nat × Bool × Bool × UInt16) := #[
      ("h1-m4-trFF",  1,  4, 6, 5, false, false, 0x3c00),
      ("h2-m4-trFF",  2,  4, 6, 5, false, false, 0x3c00),
      ("h1-m4-trFT",  1,  4, 6, 5, false, true,  0x3800),
      ("h1-m4-trTF",  1,  4, 6, 5, true,  false, 0x3c00),
      ("h1-m4-trTT",  1,  4, 6, 5, true,  true,  0x3400),
      ("h2-m20-trFF", 2, 20, 6, 5, false, false, 0x3800),
      ("h1-m20-trFT", 1, 20, 6, 5, false, true,  0x3800)
    ]
    for (tag, heads, m, k, n, trA, trB, sc) in mmHsCases do
      checks := checks.push fun () => do
        let aTy := if trA then mkTy (heads * k) 1 m else mkTy (heads * m) 1 k
        let bTy := if trB then mkTy (heads * n) 1 k else mkTy (heads * k) 1 n
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "a", aTy), (1, "b", bTy)]
          nodes := #[{ name := "mm", op := .matmul trA trB sc, inputs := #[0, 1], outputs := #[(2, mkTy (heads * m) 1 n)] }]
          outputs := #[2]
        }
        let _ ← checkStrictE2E s!"{tgt.name}/mmhs-{tag}" g (2250 + m + heads * 7) (checkUnmemo := (m <= 16))
        pure ()

    -- 3. keepLive / multi-output where A and B are consumed by BOTH matmul AND another op
    checks := checks.push fun () => do
      let g : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 2 4 6), (1, "b", mkTy 2 6 5)]
        nodes := #[
          { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 5)] },
          { name := "aa", op := .elemUnary .abs, inputs := #[0], outputs := #[(3, mkTy 2 4 6)] },
          { name := "bb", op := .elemUnary .abs, inputs := #[1], outputs := #[(4, mkTy 2 6 5)] }
        ]
        outputs := #[2, 3, 4]
      }
      let _ ← checkStrictMultiE2E s!"{tgt.name}/mm4d-keeplive-multi-out" g 2280 .off true #[] .auto 2 true true
      pure ()

    -- 4. L2-staged vs DRAM intermediate B/Y paths (single-slice & multi-slice M=20)
    for (pTag, pMode) in #[("l2-auto", EdgePlacementMode.auto), ("dram", EdgePlacementMode.dram)] do
      for m in #[4, 20] do
        checks := checks.push fun () => do
          let g : SSAGraph CoreOp := {
            target := tgt
            inputs := #[(0, "a", mkTy 2 m 6), (1, "b", mkTy 2 6 5)]
            nodes := #[
              { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 m 6)] },
              { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
              { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 m 5)] },
              { name := "out", op := .lut .relu, inputs := #[4], outputs := #[(5, mkTy 2 m 5)] }
            ]
            outputs := #[5]
          }
          let _ ← checkStrictMultiE2E s!"{tgt.name}/mm4d-dag-m{m}/{pTag}" g (2290 + m) .off true #[] pMode 2 true true
          pure ()

  -- 5. Raw un-normed inputs containing NaNs, subnormals, and `-0.0` across all 4 (trA, trB) combinations
  let nanPal : Array UInt16 := #[
    0x7e00, 0x7c01, 0xfe00, 0x7fff, 0x8000, 0x0001, 0x8001, 0x3c00, 0xbc00, 0x3800, 0xb400, 0x0000
  ]
  for (tag, trA, trB) in #[("FF", false, false), ("FT", false, true), ("TF", true, false), ("TT", true, true)] do
    checks := checks.push fun () => do
      let heads := 2; let m := 4; let k := 4; let n := 4
      let aDims : TensorDims := if trA then { c := heads, h := k, w := m } else { c := heads, h := m, w := k }
      let bDims : TensorDims := if trB then { c := heads, h := n, w := k } else { c := heads, h := k, w := n }
      let mkNanTensor (d : TensorDims) (off : Nat) : Tensor UInt16 d :=
        fun ch r col => nanPal.getD ((ch.val * 11 + r.val * 5 + col.val * 3 + off) % nanPal.size) 0x7e00
      let g : SSAGraph CoreOp := {
        target := .h16
        inputs := #[(0, "a", mkTy aDims.c aDims.h aDims.w), (1, "b", mkTy bDims.c bDims.h bDims.w)]
        nodes := #[{ name := "mm", op := .matmul trA trB 0x3800, inputs := #[0, 1], outputs := #[(2, mkTy heads m n)] }]
        outputs := #[2]
      }
      let env := Env.set (Env.set Env.empty 0 (tensorToTensorVal aDims (mkNanTensor aDims 1)))
        1 (tensorToTensorVal bDims (mkNanTensor bDims 7))
      let _ ← checkStrictE2EWithEnv s!"h16/mm4d-raw-nan-{tag}" g env
      pure ()

  runChecks parallel checks

private def mkSdpaHighGraph (tgt : Target) : SSAGraph HighOp := {
  target := tgt
  inputs := #[(0, "x", mkTy 8 1 6)]
  nodes := #[
    { name := "wq", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2301))),
      inputs := #[], outputs := #[(1, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wk", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2302))),
      inputs := #[], outputs := #[(2, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wv", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2303))),
      inputs := #[], outputs := #[(3, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "wo", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2304))),
      inputs := #[], outputs := #[(4, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
    { name := "q_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 1], outputs := #[(5, mkTy 8 1 6)] },
    { name := "k_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 2], outputs := #[(6, mkTy 8 1 6)] },
    { name := "v_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[0, 3], outputs := #[(7, mkTy 8 1 6)] },
    { name := "q_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[5], outputs := #[(8, mkTy 2 4 6)] },
    { name := "k_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[6], outputs := #[(9, mkTy 2 4 6)] },
    { name := "v_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[7], outputs := #[(10, mkTy 2 4 6)] },
    { name := "q_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[8], outputs := #[(11, mkTy 2 6 4)] },
    { name := "k_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[9], outputs := #[(12, mkTy 2 6 4)] },
    { name := "v_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[10], outputs := #[(13, mkTy 2 6 4)] },
    { name := "qk", op := .core (.matmul false true 0x3800), inputs := #[11, 12], outputs := #[(14, mkTy 2 6 6)] },
    { name := "probs", op := .softmax 3 false, inputs := #[14], outputs := #[(15, mkTy 2 6 6)] },
    { name := "ctx", op := .core (.matmul false false 0x3c00), inputs := #[15, 13], outputs := #[(16, mkTy 2 6 4)] },
    { name := "ctx_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[16], outputs := #[(17, mkTy 2 4 6)] },
    { name := "ctx_r", op := .core (.reshape #[1, 8, 1, 6]), inputs := #[17], outputs := #[(18, mkTy 8 1 6)] },
    { name := "out_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
      inputs := #[18, 4], outputs := #[(19, mkTy 8 1 6)] }
  ]
  outputs := #[19]
}

/-- Verify that for every task `i` in `cm.hwx` reading BAR 3 scratch:
    - `src1Dma` (`regSrc1Dep = 0x4d00`): decoded `depDist` satisfies `dist < i` and
      `i - 1 - dist >= latestScratchWriter`;
    - `src2Dma` (`regSrc2Dep = 0x4d04`): decoded `depDist` satisfies `dist < i` and
      `i - 1 - dist >= latestScratchWriter`;
    - `.kernel`: `extProducerTask = some p` with `p < i` covering `latestScratchWriter` (`p >= latestW`).
    Also checks `validateScratchDepDistFresh` and `validateNeMatmulKeepLive`.
    Returns `(checkedSrc1, reusedNeNonRaw, checkedSrc2, checkedKernel)`. -/
private def checkScratchDepDistFreshAll (label : String) (cm : CompiledMachineProgram) :
    Except String (Nat × Nat × Nat × Nat) := do
  validateScratchDepDistFresh cm.hwx cm.info
  validateNeMatmulKeepLive cm.hwx cm.info
  let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let rawTasks ← decodeTaskStream cm.info.target text
  if rawTasks.size != fps.size then
    throw s!"{label}: rawTasks.size ({rawTasks.size}) != fps.size ({fps.size})"
  let mut checkedSrc1 : Nat := 0
  let mut reusedNeNonRaw : Nat := 0
  let mut checkedSrc2 : Nat := 0
  let mut checkedKernel : Nat := 0
  for hI : i in [:fps.size] do
    let ti := fps[i]
    let rawTask := rawTasks[i]!
    for b in ti.dramAccesses do
      if b.resource == .scratch && !b.isWrite then
        let mut earlierWriters : Array Nat := #[]
        for j in [:i] do
          if fps[j]!.dramAccesses.any (fun a =>
              a.resource == .scratch && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
            earlierWriters := earlierWriters.push j
        if b.port == .src1Dma then
          let some wDep := rawTask.writes.find? (·.byteAddr == regSrc1Dep)
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via src1Dma without regSrc1Dep (0x4d00)"
          let dk := (← decodeFieldChecked (srcDepMultiLayout "src1Dep") wDep.value "depKind").toNat
          let dist := (← decodeFieldChecked (srcDepMultiLayout "src1Dep") wDep.value "depDist").toNat
          if dk != ti.sync.src1DepKind || dist != ti.sync.src1DepDist then
            throw s!"{label}: task {i} regSrc1Dep (kind={dk}, dist={dist}) != verified sync ({ti.sync.src1DepKind}, {ti.sync.src1DepDist})"
          if dk != 0 then
            if let some latestW := earlierWriters.back? then
              checkedSrc1 := checkedSrc1 + 1
              if earlierWriters.size >= 2 && ti.engine == .ne && i > 0 && !vSrc1DramReadsFromWrite fps[i - 1]! ti then
                reusedNeNonRaw := reusedNeNonRaw + 1
              if dist >= i || i - 1 - dist < latestW then
                throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch [{b.lo},{b.hi}) has stale src1DepDist={dist} (targets task {i - 1 - dist} < latestScratchWriter={latestW}; writers={earlierWriters.toList})"
        else if b.port == .src2Dma then
          let some wDep := rawTask.writes.find? (·.byteAddr == regSrc2Dep)
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via src2Dma without regSrc2Dep (0x4d04)"
          let dk := (← decodeFieldChecked (srcDepMultiLayout "src2Dep") wDep.value "depKind").toNat
          let dist := (← decodeFieldChecked (srcDepMultiLayout "src2Dep") wDep.value "depDist").toNat
          if dk != ti.sync.src2DepKind || dist != ti.sync.src2DepDist then
            throw s!"{label}: task {i} regSrc2Dep (kind={dk}, dist={dist}) != verified sync ({ti.sync.src2DepKind}, {ti.sync.src2DepDist})"
          if dk != 0 then
            if let some latestW := earlierWriters.back? then
              checkedSrc2 := checkedSrc2 + 1
              if dist >= i || i - 1 - dist < latestW then
                throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch [{b.lo},{b.hi}) has stale src2DepDist={dist} (targets task {i - 1 - dist} < latestScratchWriter={latestW}; writers={earlierWriters.toList})"
        else if b.port == .kernel then
          let some p := ti.extProducerTask
            | throw s!"{label}: task {i} ({repr ti.kind}) reads BAR 3 scratch via .kernel without extProducerTask"
          if p >= i then
            throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch .kernel extProducerTask={p} >= task {i}"
          if let some latestW := earlierWriters.back? then
            checkedKernel := checkedKernel + 1
            if p < latestW then
              throw s!"{label}: task {i} ({repr ti.kind}) BAR 3 scratch .kernel [{b.lo},{b.hi}) extProducerTask={p} < latestScratchWriter={latestW}"
  pure (checkedSrc1, reusedNeNonRaw, checkedSrc2, checkedKernel)

/-- PE 2-input scratch-reuse graph exercising `src2Dma` reading a reused BAR 3 scratch slot
    (slot 0 written by `t0` and overwritten by `t2`, then consumed by `t4 = add(t3, t2)` on `src2Dma`). -/
private def mkPe2ScratchReuseGraph (tgt : Target) : SSAGraph CoreOp := {
  target := tgt
  inputs := #[(0, "x", mkTy 4 4 8)]
  nodes := #[
    { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
    { name := "a1", op := .elemUnary .square, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] },
    { name := "a2", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy 4 4 8)] },
    { name := "a3", op := .elemUnary .abs, inputs := #[2], outputs := #[(4, mkTy 4 4 8)] },
    { name := "out", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, mkTy 4 4 8)] }
  ]
  outputs := #[5]
}

private def checkSdpaScratchReuseSrc1DepDist : Except String Unit := do
  for tgt in #[Target.h16, Target.h17] do
    let (gCore, _) ← decomposeGraph (mkSdpaHighGraph tgt)
    let (_, _, cmAuto) ← checkStrictMultiE2E s!"{tgt.name}/sdpa-scratch-depdist-auto" gCore 2310
      .off true #[] .auto 2 false false
    let _ ← checkScratchDepDistFreshAll s!"{tgt.name}/sdpa-scratch-depdist-auto" cmAuto
    let (_, _, cmDram) ← checkStrictMultiE2E s!"{tgt.name}/sdpa-scratch-depdist-dram" gCore 2310
      .off true #[] .dram 2 false false
    let (checkedSrc1, reusedNeNonRaw, _, checkedKernel) ←
      checkScratchDepDistFreshAll s!"{tgt.name}/sdpa-scratch-depdist-dram" cmDram
    if checkedSrc1 == 0 || reusedNeNonRaw == 0 || checkedKernel == 0 then
      throw s!"{tgt.name}/sdpa-scratch-depdist-dram: expected non-vacuous BAR 3 scratch checks (src1={checkedSrc1}, reusedNeNonRaw={reusedNeNonRaw}, kernel={checkedKernel})"

    -- 2-slice scratch-kernel matmul confirming `.kernel` extProducerTask & keepLive across both slices
    let g2Slice : SSAGraph CoreOp := {
      target := tgt
      inputs := #[(0, "a", mkTy 2 20 6), (1, "b", mkTy 2 6 5)]
      nodes := #[
        { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 20 6)] },
        { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
        { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 20 5)] }
      ]
      outputs := #[4]
    }
    let (_, _, cm2Slice) ← checkStrictMultiE2E s!"{tgt.name}/mm-2slice-scratch-kernel" g2Slice 2315
      .off true #[] .dram 2 true false
    let (_, _, _, k2Slice) ← checkScratchDepDistFreshAll s!"{tgt.name}/mm-2slice-scratch-kernel" cm2Slice
    if k2Slice < 2 then
      throw s!"{tgt.name}/mm-2slice-scratch-kernel: expected >= 2 scratch-kernel checks across 2 slices, got {k2Slice}"

    -- PE 2-input scratch-reuse graph exercising `src2Dma` depDist freshness
    let gPe2 := mkPe2ScratchReuseGraph tgt
    let (_, _, cmPe2) ← checkStrictMultiE2E s!"{tgt.name}/pe2-scratch-reuse-src2" gPe2 2318
      .off true #[] .dram 2 true false
    let (s1Pe2, _, s2Pe2, _) ← checkScratchDepDistFreshAll s!"{tgt.name}/pe2-scratch-reuse-src2" cmPe2
    if s1Pe2 == 0 || s2Pe2 == 0 then
      throw s!"{tgt.name}/pe2-scratch-reuse-src2: expected non-vacuous PE src1/src2 scratch checks (src1={s1Pe2}, src2={s2Pe2})"
  pure ()

private def checkVerifiedAttentionAndTransformer (parallel : Bool) : Except String Unit := do
  let mut checks : Array (Unit → Except String Unit) := #[]
  for tgt in #[Target.h16, Target.h17] do
    -- 1. Full `--strict-verified` Multi-Head Self-Attention (SDPA) DAG:
    --    X : [1, 8, 1, 6] (H=2 heads, dh=4, D=8, S=6)
    --    Q,K,V = 1x1 conv -> reshape [1,2,4,6] -> transpose [0,1,3,2] -> [1,2,6,4]
    --    Scores = Q @ K^T (scale = 0.5 = 1/sqrt(4)) -> [1,2,6,6]
    --    P = softmax(axis=3) -> [1,2,6,6]
    --    Ctx = P @ V -> [1,2,6,4]
    --    Out = transpose [0,1,3,2] -> reshape [1,8,1,6] -> 1x1 conv proj -> [1,8,1,6]
    checks := checks.push fun () => do
      let gHi := mkSdpaHighGraph tgt
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/sdpa-mha-dag" gCore 2310 (checkUnmemo := false)
      pure ()

    -- 2. Full `--strict-verified` Transformer Block DAG:
    --    RMSNorm -> SDPA + residual -> RMSNorm -> FFN (1x1 conv + SiLU + 1x1 conv) + residual
    checks := checks.push fun () => do
      let gHi : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 8 1 6)]
        nodes := #[
          { name := "norm1", op := .rmsNorm 1 1e-3 false, inputs := #[0], outputs := #[(1, mkTy 8 1 6)] },
          { name := "wq", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2321))),
            inputs := #[], outputs := #[(2, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wk", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2322))),
            inputs := #[], outputs := #[(3, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wv", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2323))),
            inputs := #[], outputs := #[(4, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "wo", op := .core (.const (.fp16 (mkF16Bytes (8 * 8) 2324))),
            inputs := #[], outputs := #[(5, { shape := #[8, 8, 1, 1], dtype := .fp16 })] },
          { name := "q_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 2], outputs := #[(6, mkTy 8 1 6)] },
          { name := "k_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 3], outputs := #[(7, mkTy 8 1 6)] },
          { name := "v_proj", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[1, 4], outputs := #[(8, mkTy 8 1 6)] },
          { name := "q_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[6], outputs := #[(9, mkTy 2 4 6)] },
          { name := "k_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[7], outputs := #[(10, mkTy 2 4 6)] },
          { name := "v_r", op := .core (.reshape #[1, 2, 4, 6]), inputs := #[8], outputs := #[(11, mkTy 2 4 6)] },
          { name := "q_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[9], outputs := #[(12, mkTy 2 6 4)] },
          { name := "k_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[10], outputs := #[(13, mkTy 2 6 4)] },
          { name := "v_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[11], outputs := #[(14, mkTy 2 6 4)] },
          { name := "qk", op := .core (.matmul false true 0x3800), inputs := #[12, 13], outputs := #[(15, mkTy 2 6 6)] },
          { name := "probs", op := .softmax 3 false, inputs := #[15], outputs := #[(16, mkTy 2 6 6)] },
          { name := "ctx", op := .core (.matmul false false 0x3c00), inputs := #[16, 14], outputs := #[(17, mkTy 2 6 4)] },
          { name := "ctx_t", op := .core (.transpose #[0, 1, 3, 2]), inputs := #[17], outputs := #[(18, mkTy 2 4 6)] },
          { name := "ctx_r", op := .core (.reshape #[1, 8, 1, 6]), inputs := #[18], outputs := #[(19, mkTy 8 1 6)] },
          { name := "attn_out", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[19, 5], outputs := #[(20, mkTy 8 1 6)] },
          { name := "res1", op := .core (.elemBinary .add), inputs := #[0, 20], outputs := #[(21, mkTy 8 1 6)] },
          { name := "norm2", op := .rmsNorm 1 1e-3 false, inputs := #[21], outputs := #[(22, mkTy 8 1 6)] },
          { name := "w1", op := .core (.const (.fp16 (mkF16Bytes (16 * 8) 2325))),
            inputs := #[], outputs := #[(23, { shape := #[16, 8, 1, 1], dtype := .fp16 })] },
          { name := "w2", op := .core (.const (.fp16 (mkF16Bytes (8 * 16) 2326))),
            inputs := #[], outputs := #[(24, { shape := #[8, 16, 1, 1], dtype := .fp16 })] },
          { name := "ffn1", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[22, 23], outputs := #[(25, mkTy 16 1 6)] },
          { name := "act", op := .core (.lut (.lut .silu)), inputs := #[25], outputs := #[(26, mkTy 16 1 6)] },
          { name := "ffn2", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none),
            inputs := #[26, 24], outputs := #[(27, mkTy 8 1 6)] },
          { name := "res2", op := .core (.elemBinary .add), inputs := #[21, 27], outputs := #[(28, mkTy 8 1 6)] }
        ]
        outputs := #[28]
      }
      let (gCore, _) ← decomposeGraph gHi
      let _ ← checkStrictE2E s!"{tgt.name}/transformer-block-dag" gCore 2330 (checkUnmemo := false)
      pure ()

  runChecks parallel checks


private def checkVerifiedMatmulViewNegativeAndTamper : Except String Unit := do
  -- 1. Raw graph input directly to non-identity reshape / transpose compiles and verifies bit-exact under EnvNeNorm
  let gRawReshape : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[{ name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] }]
    outputs := #[1]
  }
  let _ ← checkStrictE2E "strict-raw-nonid-reshape" gRawReshape 2391

  let gRawTranspose : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 6)]
    nodes := #[{ name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[0], outputs := #[(1, mkTy 4 6 3)] }]
    outputs := #[1]
  }
  let _ ← checkStrictE2E "strict-raw-nonid-transpose" gRawTranspose 2392

  -- 2. Invalid matmul scaleBits (NaN, +Inf, -Inf, +0.0, -0.0) MUST fail closed
  for (lbl, badSc) in #[
      ("nan", (0x7e00 : UInt16)),
      ("pos-inf", (0x7c00 : UInt16)),
      ("neg-inf", (0xfc00 : UInt16)),
      ("pos-zero", (0x0000 : UInt16)),
      ("neg-zero", (0x8000 : UInt16))] do
    let gBadSc : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "a", mkTy 2 4 8), (1, "b", mkTy 2 8 4)]
      nodes := #[{ name := "mm", op := .matmul false false badSc, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }]
      outputs := #[2]
    }
    expectStrictRejected s!"strict-reject-matmul-scale-{lbl}" gBadSc

  -- 3. Direct HWX tamper tests on verified `neMatmul` (`H=2, M=4, K=8, N=4, DMA`)
  let gMmTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 4 8), (1, "b", mkTy 2 8 4)]
    nodes := #[{ name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, mkTy 2 4 4)] }]
    outputs := #[2]
  }
  let (aneMm, _, cmMm) ← checkStrictMultiE2E "tamper-setup-nematmul" gMmTamper 2401 .off true #[] .dram 2 false
  let mmIdx ← findTaskIdxByKind cmMm.hwx cmMm.info .neMatmul

  -- 3a. Flip `regNeScale` (`0x3c00 -> 0x3800`)
  let mmScOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regNeScale
  let badMmScHwx ← putU32LE cmMm.hwx mmScOff 0x3800
  let badMmScInfo ← validateHwx badMmScHwx
  expectErrorContains "tamper-nematmul-scaleBits" "neMatmul scale"
    (validateMultiDagHwx aneMm badMmScHwx badMmScInfo true)

  -- 3b. Flip `regChunkOffset 0` (`0 -> 64`, stays in-bounds so `validateHwx` passes and `validateMultiDagHwx` catches it)
  let mmChkOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx (regChunkOffset 0)
  let origChk ← readU32LE cmMm.hwx mmChkOff
  let badMmChkHwx ← putU32LE cmMm.hwx mmChkOff (origChk + 64)
  let badMmChkInfo ← validateHwx badMmChkHwx
  expectErrorContains "tamper-nematmul-chunkOffset" "chunkOffset"
    (validateMultiDagHwx aneMm badMmChkHwx badMmChkInfo true)

  -- 3c. Flip `regKernelBatchStride` (`kBatchSt` on `heads = 2 > 1`: `256 -> 64`, in-bounds)
  let mmKbOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regKernelBatchStride
  let badMmKbHwx ← putU32LE cmMm.hwx mmKbOff 64
  let badMmKbInfo ← validateHwx badMmKbHwx
  expectErrorContains "tamper-nematmul-kBatchSt" "kernelBatchStride"
    (validateMultiDagHwx aneMm badMmKbHwx badMmKbInfo true)

  -- 3d. Flip `regResDmaNStride` (`outNSt` on `heads = 2 > 1`: `256 -> 64`, in-bounds)
  let mmOutNOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regResDmaNStride
  let badMmOutNHwx ← putU32LE cmMm.hwx mmOutNOff 64
  let badMmOutNInfo ← validateHwx badMmOutNHwx
  expectErrorContains "tamper-nematmul-outNSt" "resDmaNStride"
    (validateMultiDagHwx aneMm badMmOutNHwx badMmOutNInfo true)

  -- 3e. Flip `regResDmaPlaneStride` (`outPlaneSt` on `m = 4 > 1`: `64 -> 0`)
  let mmOutPOff ← findRegFileOffsetAt cmMm.hwx cmMm.info mmIdx regResDmaPlaneStride
  let badMmOutPHwx ← putU32LE cmMm.hwx mmOutPOff 0
  let badMmOutPInfo ← validateHwx badMmOutPHwx
  expectErrorContains "tamper-nematmul-outPlaneSt" "resDmaPlaneStride"
    (validateMultiDagHwx aneMm badMmOutPHwx badMmOutPInfo true)

  -- 4. Direct HWX tamper tests on verified `neView` (reshape plain mode & transpose T-mode)
  let gReshTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 4)]
    nodes := #[
      { name := "r", op := .reshape #[1, 8, 1, 4], inputs := #[0], outputs := #[(1, mkTy 8 1 4)] }
    ]
    outputs := #[1]
  }
  let (aneResh, _, cmResh) ← checkStrictMultiE2E "tamper-setup-neview-reshape" gReshTamper 2402 .off true #[] .dram 2 false
  let reshIdx ← findTaskIdxByKind cmResh.hwx cmResh.info .neView

  -- 4a. Flip `regSrc1DmaPlaneStride` on reshape `.neView` (`64 -> 0`, in-bounds)
  let rPlOff ← findRegFileOffsetAt cmResh.hwx cmResh.info reshIdx regSrc1DmaPlaneStride
  let badRPlHwx ← putU32LE cmResh.hwx rPlOff 0
  let badRPlInfo ← validateHwx badRPlHwx
  expectErrorContains "tamper-neview-reshape-planeStride" "src1DmaPlaneStride"
    (validateMultiDagHwx aneResh badRPlHwx badRPlInfo true)

  -- 4b. Flip `transposeOut` bit 28 in `regNeCommon` on plain-mode reshape `.neView`
  let rComOff ← findRegFileOffsetAt cmResh.hwx cmResh.info reshIdx regNeCommon
  let origRCom ← readU32LE cmResh.hwx rComOff
  let badRComHwx ← putU32LE cmResh.hwx rComOff (origRCom ^^^ ((1 : UInt32) <<< 28))
  let badRComInfo ← validateHwx badRComHwx
  expectErrorContains "tamper-neview-reshape-transposeOut" "T-mode"
    (validateMultiDagHwx aneResh badRComHwx badRComInfo true)

  let gTrTamper : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 3 6)]
    nodes := #[
      { name := "a", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 6)] },
      { name := "tr", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 6 3 4)] }
    ]
    outputs := #[2]
  }
  let (aneTr, _, cmTr) ← checkStrictMultiE2E "tamper-setup-neview-transpose" gTrTamper 2403 .off true #[] .dram 2 false
  let trIdx ← findTaskIdxByKind cmTr.hwx cmTr.info .neView

  -- 4c. Flip `regSrc1DmaRowStride` on transpose `.neView` (`64 -> 0`, in-bounds)
  let tRowOff ← findRegFileOffsetAt cmTr.hwx cmTr.info trIdx regSrc1DmaRowStride
  let badTRowHwx ← putU32LE cmTr.hwx tRowOff 0
  let badTRowInfo ← validateHwx badTRowHwx
  expectErrorContains "tamper-neview-transpose-rowStride" "src1DmaRowStride"
    (validateMultiDagHwx aneTr badTRowHwx badTRowInfo true)

  -- 4d. Flip `transposeOut` bit 28 in `regNeCommon` on T-mode transpose `.neView`
  let tComOff ← findRegFileOffsetAt cmTr.hwx cmTr.info trIdx regNeCommon
  let origTCom ← readU32LE cmTr.hwx tComOff
  let badTComHwx ← putU32LE cmTr.hwx tComOff (origTCom ^^^ ((1 : UInt32) <<< 28))
  let badTComInfo ← validateHwx badTComHwx
  expectErrorContains "tamper-neview-transpose-transposeOut" "plain transpose"
    (validateMultiDagHwx aneTr badTComHwx badTComInfo true)

  -- 5. Direct HWX tamper tests for H1 (`validateScratchDepDistFresh`) and M2 (`validateNeMatmulKeepLive`)
  -- 5a. Stale `src1DepDist` on SDPA (.dram): patch `regSrc1Dep` on a reused scratch read to point to an earlier writer
  let (gSdpaCore, _) ← decomposeGraph (mkSdpaHighGraph .h16)
  let (_, _, cmSdpaDram) ← checkStrictMultiE2E "tamper-setup-sdpa-dram" gSdpaCore 2410 .off true #[] .dram 2 false false
  let (_, fpsSdpa) ← verifyHwxTasksWithFootprints cmSdpaDram.hwx cmSdpaDram.info true
  let mut sdpaTarget? : Option (Nat × Nat) := none
  for i in [:fpsSdpa.size] do
    if sdpaTarget?.isNone && fpsSdpa[i]!.engine == .pe then
      for b in fpsSdpa[i]!.dramAccesses do
        if sdpaTarget?.isNone && b.resource == .scratch && !b.isWrite && b.port == .src1Dma then
          let mut ws : Array Nat := #[]
          for j in [:i] do
            if fpsSdpa[j]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push j
          if ws.size >= 2 then
            let latestW := ws.back!
            if i - latestW <= 15 then
              sdpaTarget? := some (i, i - latestW)
  let some (sdpaTid, sdpaStaleDist) := sdpaTarget?
    | throw "tamper-5a-sdpa-src1DepDist: could not locate reused BAR 3 scratch src1Dma task"
  let sdpaDepOff ← findRegFileOffsetAt cmSdpaDram.hwx cmSdpaDram.info sdpaTid regSrc1Dep
  let origSdpaDep ← readU32LE cmSdpaDram.hwx sdpaDepOff
  let sdpaDepCode ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "code"
  let sdpaDepTask ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "task"
  let sdpaDepKind ← decodeFieldChecked (srcDepMultiLayout "src1Dep") origSdpaDep "depKind"
  let badSdpaDepWord ← encodeWord (srcDepMultiLayout "src1Dep") #[
    ("code", sdpaDepCode), ("task", sdpaDepTask),
    ("depDist", sdpaStaleDist.toUInt32), ("depKind", sdpaDepKind)
  ]
  let badSdpaDepHwx ← putU32LE cmSdpaDram.hwx sdpaDepOff badSdpaDepWord
  let badSdpaDepInfo ← validateHwx badSdpaDepHwx
  expectErrorContains "tamper-5a-sdpa-stale-src1DepDist" "stale src1DepDist"
    (validateScratchDepDistFresh badSdpaDepHwx badSdpaDepInfo)

  -- 5b. Stale `src2DepDist` on PE 2-input scratch-reuse graph
  let (_, _, cmPe2Dram) ← checkStrictMultiE2E "tamper-setup-pe2-dram" (mkPe2ScratchReuseGraph .h16) 2411
    .off true #[] .dram 2 false false
  let (_, fpsPe2) ← verifyHwxTasksWithFootprints cmPe2Dram.hwx cmPe2Dram.info true
  let mut pe2Target? : Option (Nat × Nat) := none
  for i in [:fpsPe2.size] do
    if pe2Target?.isNone then
      for b in fpsPe2[i]!.dramAccesses do
        if pe2Target?.isNone && b.resource == .scratch && !b.isWrite && b.port == .src2Dma then
          let mut ws : Array Nat := #[]
          for j in [:i] do
            if fpsPe2[j]!.dramAccesses.any (fun a =>
                a.resource == .scratch && a.port == .resDma && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi) then
              ws := ws.push j
          if ws.size >= 2 then
            let latestW := ws.back!
            if i - latestW <= 15 then
              pe2Target? := some (i, i - latestW)
  let some (pe2Tid, pe2StaleDist) := pe2Target?
    | throw "tamper-5b-pe2-src2DepDist: could not locate reused BAR 3 scratch src2Dma task"
  let pe2DepOff ← findRegFileOffsetAt cmPe2Dram.hwx cmPe2Dram.info pe2Tid regSrc2Dep
  let origPe2Dep ← readU32LE cmPe2Dram.hwx pe2DepOff
  let pe2DepCode ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "code"
  let pe2DepTask ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "task"
  let pe2DepKind ← decodeFieldChecked (srcDepMultiLayout "src2Dep") origPe2Dep "depKind"
  let badPe2DepWord ← encodeWord (srcDepMultiLayout "src2Dep") #[
    ("code", pe2DepCode), ("task", pe2DepTask),
    ("depDist", pe2StaleDist.toUInt32), ("depKind", pe2DepKind)
  ]
  let badPe2DepHwx ← putU32LE cmPe2Dram.hwx pe2DepOff badPe2DepWord
  let badPe2DepInfo ← validateHwx badPe2DepHwx
  expectErrorContains "tamper-5b-pe2-stale-src2DepDist" "stale src2DepDist"
    (validateScratchDepDistFresh badPe2DepHwx badPe2DepInfo)

  -- 5c. Cleared `keepLive` bit (bit 7 of `0x5520`) on slice 0 of a 2-slice scratch-kernel `neMatmul`
  let g2SliceKl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 20 6), (1, "b", mkTy 2 6 5)]
    nodes := #[
      { name := "pa", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, mkTy 2 20 6)] },
      { name := "pb", op := .elemUnary .abs, inputs := #[1], outputs := #[(3, mkTy 2 6 5)] },
      { name := "mm", op := .matmul false false 0x3800, inputs := #[2, 3], outputs := #[(4, mkTy 2 20 5)] }
    ]
    outputs := #[4]
  }
  let (_, _, cm2SliceKl) ← checkStrictMultiE2E "tamper-setup-2slice-keeplive" g2SliceKl 2412
    .off true #[] .dram 2 false false
  let mmSlice0Idx ← findTaskIdxByKind cm2SliceKl.hwx cm2SliceKl.info .neMatmul
  let slot0Off ← findRegFileOffsetAt cm2SliceKl.hwx cm2SliceKl.info mmSlice0Idx (regChunkSlot 0)
  let origSlot0 ← readU32LE cm2SliceKl.hwx slot0Off
  let origKl ← decodeFieldChecked chunkSlotDynLayout origSlot0 "keepLive"
  if origKl != 1 then
    throw s!"tamper-5c-keeplive: expected keepLive=1 on slice 0 chunkSlot[0], got {toHex origSlot0.toNat}"
  let badKlHwx ← putU32LE cm2SliceKl.hwx slot0Off (origSlot0 &&& (~~~((1 : UInt32) <<< 7)))
  let badKlInfo ← validateHwx badKlHwx
  expectErrorContains "tamper-5c-cleared-keeplive" "clears keepLive"
    (validateNeMatmulKeepLive badKlHwx badKlInfo)

  -- 6. Direct `Machine.runBytes` negative tests for tightened `decodeNeMatmulCtrl` (`F > ceilLog2 M` and `shMax > 1`)
  let gMmCtrl : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 1 4 8), (1, "b", mkTy 1 8 4)]
    nodes := #[{ name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, mkTy 1 4 4)] }]
    outputs := #[2]
  }
  let (_, _, cmMmCtrl) ← checkStrictMultiE2E "tamper-setup-nematmul-ctrl" gMmCtrl 2415 .off true #[] .dram 2 false false
  let dCtrlA : TensorDims := { c := 1, h := 4, w := 8 }
  let dCtrlB : TensorDims := { c := 1, h := 8, w := 4 }
  let mmCtrlInBytes : Array ByteArray := #[
    bytesOfSurface (surfaceOf dCtrlA (mkTensor dCtrlA 2415)),
    bytesOfSurface (surfaceOf dCtrlB (mkTensor dCtrlB 2416))
  ]
  -- Baseline succeeds before tampering
  let _ ← Machine.runBytes cmMmCtrl.hwx mmCtrlInBytes
  let mmCtrlIdx ← findTaskIdxByKind cmMmCtrl.hwx cmMmCtrl.info .neMatmul
  let mmComOff ← findRegFileOffsetAt cmMmCtrl.hwx cmMmCtrl.info mmCtrlIdx regNeCommon
  let origMmCom ← readU32LE cmMmCtrl.hwx mmComOff
  let origLo2 ← decodeFieldChecked neMatmulCommonLayout origMmCom "lo2"
  let origShPref ← decodeFieldChecked neMatmulCommonLayout origMmCom "shPref"
  let origShMin ← decodeFieldChecked neMatmulCommonLayout origMmCom "shMin"
  let origShMax ← decodeFieldChecked neMatmulCommonLayout origMmCom "shMax"
  let origF ← decodeFieldChecked neMatmulCommonLayout origMmCom "F"
  let origDyn ← decodeFieldChecked neMatmulCommonLayout origMmCom "dynKern"
  -- 6a. Tamper `F` from `ceilLog2 4 = 2` up to `3` (`F > ceilLog2 M`)
  let badFWord ← encodeWord neMatmulCommonLayout #[
    ("lo2", origLo2), ("shPref", origShPref), ("shMin", origShMin),
    ("shMax", origShMax), ("F", 3), ("dynKern", origDyn)
  ]
  let badFHwx ← putU32LE cmMmCtrl.hwx mmComOff badFWord
  expectErrorContains "tamper-6a-runBytes-F-gt-ceilLog2-M" "invalid F=3 for M=4"
    (Machine.runBytes badFHwx mmCtrlInBytes)
  -- 6b. Tamper `shMax` to `2` (above verified bound `1`)
  let badShMaxWord ← encodeWord neMatmulCommonLayout #[
    ("lo2", origLo2), ("shPref", origShPref), ("shMin", origShMin),
    ("shMax", 2), ("F", origF), ("dynKern", origDyn)
  ]
  let badShMaxHwx ← putU32LE cmMmCtrl.hwx mmComOff badShMaxWord
  expectErrorContains "tamper-6b-runBytes-shMax-gt-1" "invalid shifts"
    (Machine.runBytes badShMaxHwx mmCtrlInBytes)

  -- 7. Direct HWX tamper & negative tests for zero-copy Reshape, hSlice, strided-output Transpose,
  --    `checkStridedDisjointAll`, and zero-copy `wConcat` in `ValidateDag.lean`

  -- 7a. `validateDagZeroCopyReshape` HWX tamper: zero-copy `abs -> reshape -> abs` (0 neView tasks);
  --     tampering consumer's `src1BaseLo` (+64B) rejects both zero-copy and materialized fallback!
  let gZcResh : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 4 2 16)]
    nodes := #[
      { name := "a0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 2 16)] },
      { name := "r",  op := .reshape #[1, 8, 1, 16], inputs := #[1], outputs := #[(2, mkTy 8 1 16)] },
      { name := "a1", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy 8 1 16)] }
    ]
    outputs := #[3]
  }
  let (aneZcResh, _, cmZcResh) ← checkStrictMultiE2E "tamper-7a-setup-zc-reshape" gZcResh 2420
    .off true #[] .dram 2 false false
  if cmZcResh.verifySummary.neView != 0 || cmZcResh.verifySummary.total != 2 then
    throw s!"tamper-7a-setup-zc-reshape: expected 0 neView / 2 total tasks, got {repr cmZcResh.verifySummary}"
  let zcReshS1Off ← findRegFileOffsetAt cmZcResh.hwx cmZcResh.info 1 regSrc1BaseLo
  let badZcReshHwx ← putU32LE cmZcResh.hwx zcReshS1Off 64
  let badZcReshInfo ← validateHwx badZcReshHwx
  expectErrorContains "tamper-7a-zc-reshape-src1Base" "DAG validator"
    (validateMultiDagHwx aneZcResh badZcReshHwx badZcReshInfo true)
  -- 7b. `validateDagZeroCopyReshape` direct negative check: rejects `matmul_pack` (`applyNorm = true`)
  --     on unnormalized (`srcNorm = false`) input and rejects mismatched `W`!
  let fakeSrcReg : Machine.MemRegion := {
    target := .scratch 512
    port := { layout := .chw, base := 0, chanStride := 128, rowStride := 64 }
  }
  expectErrorContains "tamper-7b-zc-reshape-unnorm-matmul-pack" "zero-copy matmul_pack requires neNorm-normalized input"
    (validateDagZeroCopyReshape [(0, fakeSrcReg, { c := 4, h := 2, w := 16 }, false)]
      0 { c := 4, h := 2, w := 16 } { c := 8, h := 1, w := 16 } true 0)
  expectErrorContains "tamper-7b-zc-reshape-w-mismatch" "identical W and C*H"
    (validateDagZeroCopyReshape [(0, fakeSrcReg, { c := 4, h := 2, w := 16 }, true)]
      0 { c := 4, h := 2, w := 16 } { c := 4, h := 1, w := 32 } false 0)

  -- 7c. `validateDagHSliceSubview` HWX tamper: 3-chunk 4D HW chunked transpose
  --     `[1, 1, 192, 128] -> [1, 1, 128, 192]` (3 zero-copy `hSlice` + 3 strided `transpose` + zero-copy `wConcat` = 3 tasks);
  --     tampering chunk 1's `src1BaseLo` (-256B, staying in-bounds) rejects the `hSlice` subview!
  let gHwSlice : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 1 192 128)]
    nodes := #[
      { name := "sl0", op := .slice #[0, 0, 0, 0] #[1, 1, 64, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, mkTy 1 64 128)] },
      { name := "tr0", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, mkTy 1 128 64)] },
      { name := "sl1", op := .slice #[0, 0, 64, 0] #[1, 1, 128, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(3, mkTy 1 64 128)] },
      { name := "tr1", op := .transpose #[0, 1, 3, 2], inputs := #[3], outputs := #[(4, mkTy 1 128 64)] },
      { name := "sl2", op := .slice #[0, 0, 128, 0] #[1, 1, 192, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(5, mkTy 1 64 128)] },
      { name := "tr2", op := .transpose #[0, 1, 3, 2], inputs := #[5], outputs := #[(6, mkTy 1 128 64)] },
      { name := "cat", op := .concat 3, inputs := #[2, 4, 6], outputs := #[(7, mkTy 1 128 192)] }
    ]
    outputs := #[7]
  }
  let (aneHwSlice, _, cmHwSlice) ← checkStrictMultiE2E "tamper-7c-setup-zc-hslice" gHwSlice 2421
    .off true #[] .dram 0 false false
  if cmHwSlice.verifySummary.neView != 3 || cmHwSlice.verifySummary.total != 3 then
    throw s!"tamper-7c-setup-zc-hslice: expected 3 neView / 3 total tasks, got {repr cmHwSlice.verifySummary}"
  let hwS1Off ← findRegFileOffsetAt cmHwSlice.hwx cmHwSlice.info 1 regSrc1BaseLo
  let origHwS1 ← readU32LE cmHwSlice.hwx hwS1Off
  let badHwS1Hwx ← putU32LE cmHwSlice.hwx hwS1Off (origHwS1 - 256)
  let badHwS1Info ← validateHwx badHwS1Hwx
  expectErrorContains "tamper-7c-zc-hslice-src1Base" "DAG validator"
    (validateMultiDagHwx aneHwSlice badHwS1Hwx badHwS1Info true)

  -- 7d–7g. Strided-output `validateDagTranspose`, `checkStridedDisjointAll` (exact & partial overlap),
  --        and `validateDagZeroCopyWConcat` (offset-swap) HWX tamper tests on 3-chunk C-to-W transpose
  --        `[1, 192, 1, 128] -> [1, 128, 1, 192]` (3 tasks, 0 B scratch, outRowSt = 384, offsets 0 / 128 / 256)!
  let gWcat : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 192 1 128)]
    nodes := #[
      { name := "sl0", op := .slice #[0, 0, 0, 0] #[1, 64, 1, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, mkTy 64 1 128)] },
      { name := "tr0", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 128 1 64)] },
      { name := "sl1", op := .slice #[0, 64, 0, 0] #[1, 128, 1, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(3, mkTy 64 1 128)] },
      { name := "tr1", op := .transpose #[0, 3, 2, 1], inputs := #[3], outputs := #[(4, mkTy 128 1 64)] },
      { name := "sl2", op := .slice #[0, 128, 0, 0] #[1, 192, 1, 128] #[1, 1, 1, 1], inputs := #[0], outputs := #[(5, mkTy 64 1 128)] },
      { name := "tr2", op := .transpose #[0, 3, 2, 1], inputs := #[5], outputs := #[(6, mkTy 128 1 64)] },
      { name := "cat", op := .concat 3, inputs := #[2, 4, 6], outputs := #[(7, mkTy 128 1 192)] }
    ]
    outputs := #[7]
  }
  let (aneWcat, _, cmWcat) ← checkStrictMultiE2E "tamper-7d-setup-zc-wcat" gWcat 2422
    .off true #[] .dram 0 false false
  if cmWcat.verifySummary.neView != 3 || cmWcat.verifySummary.total != 3 then
    throw s!"tamper-7d-setup-zc-wcat: expected 3 neView / 3 total tasks, got {repr cmWcat.verifySummary}"
  -- 7d. Strided-output `validateDagTranspose` tamper: on a 2-chunk H=2 C-to-W transpose
  --     `[1, 128, 2, 64] -> [1, 64, 2, 128]` (2 zero-copy tasks, outRowSt=256, outPlaneSt=512),
  --     patch task 0's `resDmaRowStride` (256 -> 128) and `resDmaPlaneStride` (512 -> 320) so
  --     `decodeNeViewResPort` succeeds (non-overlapping, in-bounds) while `recRowSt = 320 / 2 = 160`
  --     trips `validateDagTranspose`'s `recRowSt % 64 == 0` guard directly!
  let gWcatH2 : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 128 2 64)]
    nodes := #[
      { name := "sl0", op := .slice #[0, 0, 0, 0] #[1, 64, 2, 64] #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, mkTy 64 2 64)] },
      { name := "tr0", op := .transpose #[0, 3, 2, 1], inputs := #[1], outputs := #[(2, mkTy 64 2 64)] },
      { name := "sl1", op := .slice #[0, 64, 0, 0] #[1, 128, 2, 64] #[1, 1, 1, 1], inputs := #[0], outputs := #[(3, mkTy 64 2 64)] },
      { name := "tr1", op := .transpose #[0, 3, 2, 1], inputs := #[3], outputs := #[(4, mkTy 64 2 64)] },
      { name := "cat", op := .concat 3, inputs := #[2, 4], outputs := #[(5, mkTy 64 2 128)] }
    ]
    outputs := #[5]
  }
  let (aneWcatH2, _, cmWcatH2) ← checkStrictMultiE2E "tamper-7d-setup-zc-wcat-h2" gWcatH2 2423
    .off true #[] .dram 0 false false
  if cmWcatH2.verifySummary.neView != 2 || cmWcatH2.verifySummary.total != 2 then
    throw s!"tamper-7d-setup-zc-wcat-h2: expected 2 neView / 2 total tasks, got {repr cmWcatH2.verifySummary}"
  let wcH2RowOff ← findRegFileOffsetAt cmWcatH2.hwx cmWcatH2.info 0 regResDmaRowStride
  let wcH2PlOff ← findRegFileOffsetAt cmWcatH2.hwx cmWcatH2.info 0 regResDmaPlaneStride
  let badWcH2Row ← putU32LE cmWcatH2.hwx wcH2RowOff 128
  let badWcH2Hwx ← putU32LE badWcH2Row wcH2PlOff 320
  let badWcH2Info ← validateHwx badWcH2Hwx
  expectErrorContains "tamper-7d-strided-transpose-planeStride" "invalid output row stride"
    (validateMultiDagHwx aneWcatH2 badWcH2Hwx badWcH2Info true)
  -- 7e. `checkStridedDisjointAll` exact-overlap tamper: patch task 1's `resBaseLo` (128 -> 0, collides with chunk 0)
  let wc1BaseOff ← findRegFileOffsetAt cmWcat.hwx cmWcat.info 1 regResBaseLo
  let badWcExactHwx ← putU32LE cmWcat.hwx wc1BaseOff 0
  let badWcExactInfo ← validateHwx badWcExactHwx
  expectErrorContains "tamper-7e-strided-disjoint-exact-overlap" "strided result region overlaps live value"
    (validateMultiDagHwx aneWcat badWcExactHwx badWcExactInfo true)
  -- 7f. `checkStridedDisjointAll` partial cyclic-overlap tamper: patch task 1's `resBaseLo` (128 -> 64, overlaps chunk 0's [0,128))
  let badWcPartHwx ← putU32LE cmWcat.hwx wc1BaseOff 64
  let badWcPartInfo ← validateHwx badWcPartHwx
  expectErrorContains "tamper-7f-strided-disjoint-partial-overlap" "strided result region overlaps live value"
    (validateMultiDagHwx aneWcat badWcPartHwx badWcPartInfo true)
  -- 7g. `validateDagZeroCopyWConcat` wrong-offset tamper: swap task 1 (128 -> 256) and task 2 (256 -> 128)
  --     so all 3 chunks remain pairwise strided-disjoint (`checkStridedDisjointAll` passes) while violating wConcat's `w0` order!
  let wc2BaseOff ← findRegFileOffsetAt cmWcat.hwx cmWcat.info 2 regResBaseLo
  let badWcSwap1 ← putU32LE cmWcat.hwx wc1BaseOff 256
  let badWcSwapHwx ← putU32LE badWcSwap1 wc2BaseOff 128
  let badWcSwapInfo ← validateHwx badWcSwapHwx
  expectErrorContains "tamper-7g-zc-wconcat-swapped-offsets" "hwConcat"
    (validateMultiDagHwx aneWcat badWcSwapHwx badWcSwapInfo true)
  pure ()


public def matmulViewStrictTasks (parallel : Bool := true) : Array (Unit → TestResult) := Id.run do
  let mut tasks : Array (Unit → TestResult) := #[]
  -- 11. Verified Matmul + Reshape + Transpose (Pass 2b):
  --     reshape (id & non-id), all 5 transpose perms incl. planTransposeScratch (C>W),
  --     4D & head-stacked matmul (H=1/2/4, M=1..35 multi-slice, all trA/trB, scaleBits, NaN-exact raw inputs, keepLive, L2/DRAM),
  --     full SDPA & Transformer Block DAGs, negative rejections & HWX tamper tests
  tasks := tasks.push (fun () => checkOk "v2-strict view positive: reshape (id & non-id) and transpose (id, all 5 perms, C>W planTransposeScratch) bit-exact on H16 & H17"
    (checkVerifiedViewPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict matmul positive: 4D & head-stacked (H=1/2/4, M=1..35 multi-slice, all trA/trB, scaleBits, NaN-exact raw inputs, keepLive, L2/DRAM) bit-exact on H16 & H17"
    (checkVerifiedMatmulPositive parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict attention & transformer: full SDPA and Transformer Block DAGs bit-exact vs coreFp16Sem on H16 & H17"
    (checkVerifiedAttentionAndTransformer parallel))
  tasks := tasks.push (fun () => checkOk "v2-strict regression: SDPA BAR 3 scratch reuse sets fresh src1DepDist (i - 1 - dist >= latestScratchWriter)"
    checkSdpaScratchReuseSrc1DepDist)
  tasks := tasks.push (fun () => checkOk "v2-strict matmul/view raw-input, negative & tamper: raw non-id views verified, bad scaleBits rejected, plus neMatmul & neView HWX tamper tests"
    checkVerifiedMatmulViewNegativeAndTamper)


  return tasks

end VerifiedTests
