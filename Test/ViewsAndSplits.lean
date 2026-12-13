module

public import Test.Harness

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

-- ===========================================================================
-- Milestone 5C Tests: Views, Large-Channel Output-Split Conv1x1/Linear, S5 Multi-Writer
-- ===========================================================================

public def runViewsAndSplitsTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: transpose W-preserving (C<->H, N<->H, N<->C) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: transpose W-preserving (C<->H, N<->H, N<->C) on H16 & H17" (do
    let cases : Array (Shape4D × Array Nat) := #[
      ({ n := 1, c := 16, h := 8, w := 32 }, #[0, 2, 1, 3]),
      ({ n := 1, c := 13, h := 7, w := 19 }, #[0, 2, 1, 3]),
      ({ n := 2, c := 8, h := 6, w := 32 }, #[2, 1, 0, 3]),
      ({ n := 2, c := 8, h := 6, w := 32 }, #[1, 0, 2, 3]),
      ({ n := 1, c := 8, h := 8, w := 16 }, #[0, 1, 2, 3])
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (sh, perm) in cases do
        let vp ← planTranspose sh perm
        let c ← compileView tgt vp
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
    pure ()
  ))

  -- 2. Positive: transpose T-mode (C<->W, c <= min(w, 128)) across direct & staged shapes checking F=4, logNE=4, wu=0, c <= 2^(F+ocg), shMax >= coverMin on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: transpose T-mode C<->W (direct c=4..128 & staged c=12 w=16, F=4/logNE=4/WU=0/coverMin) on H16 & H17" (do
    let cases : Array (Shape4D × Array Nat × Bool) := #[
      ({ n := 1, c := 4,   h := 4, w := 32  }, #[0, 3, 2, 1], true),  -- groupCode=1, direct=true
      ({ n := 1, c := 12,  h := 4, w := 16  }, #[0, 3, 2, 1], false), -- groupCode=1, 9<=c<=16 & w<32 -> staged direct=false
      ({ n := 1, c := 16,  h := 4, w := 32  }, #[0, 3, 2, 1], true),  -- groupCode=1, direct=true
      ({ n := 1, c := 24,  h := 4, w := 32  }, #[0, 3, 2, 1], true),  -- groupCode=2, wideGroup=1
      ({ n := 1, c := 32,  h := 4, w := 32  }, #[0, 3, 2, 1], true),  -- groupCode=2, square 32x32
      ({ n := 1, c := 48,  h := 4, w := 64  }, #[0, 3, 2, 1], true),  -- groupCode=4, wideGroup=1
      ({ n := 1, c := 64,  h := 4, w := 64  }, #[0, 3, 2, 1], true),  -- groupCode=4, square 64x64
      ({ n := 1, c := 80,  h := 2, w := 96  }, #[0, 3, 2, 1], true),  -- groupCode=8, ocg=3 (must classify as neView!)
      ({ n := 1, c := 128, h := 2, w := 128 }, #[0, 3, 2, 1], true),  -- groupCode=8, max 128-channel T-mode
      ({ n := 2, c := 16,  h := 4, w := 32  }, #[0, 3, 2, 1], true)   -- 4D batch N=2 T-mode
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (sh, perm, expDirect) in cases do
        let vp ← planTranspose sh perm
        let c ← compileView tgt vp
        let tp := c.taskPlans[0]!
        let t := tp.tiling
        if t.f != 4 || t.logNE != 4 || t.fat != 0 || t.wu != 0 then
          throw s!"{tgt.name} T-mode C={sh.c} W={sh.w}: expected F=4,logNE=4,fat=0,WU=0, got F={t.f},logNE={t.logNE},fat={t.fat},WU={t.wu}"
        if sh.c > ((1 : Nat) <<< (t.f + t.ocg)) then
          throw s!"{tgt.name} T-mode C={sh.c}: violates C <= 2^(F+ocg)={((1 : Nat) <<< (t.f + t.ocg))}"
        let minSh := coverMin sh.w (stripWidth t) t.fat
        if t.shMax < minSh then
          throw s!"{tgt.name} T-mode C={sh.c} W={sh.w}: shMax={t.shMax} < coverMin={minSh}"
        if tp.direct != expDirect then
          throw s!"{tgt.name} T-mode C={sh.c} W={sh.w}: direct={tp.direct} != expected {expDirect}"
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
    pure ()
  ))

  -- 3. Positive: slice (N/C/H/32-aligned W + strided H) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: slice (N, C, H, 32-aligned W, strided H) on H16 & H17" (do
    let cases : Array (Shape4D × Array Nat × Array Nat × Array Nat) := #[
      ({ n := 1, c := 32, h := 8, w := 32 }, #[0, 8, 0, 0],  #[1, 24, 8, 32], #[1, 1, 1, 1]),
      ({ n := 1, c := 16, h := 16, w := 32 }, #[0, 0, 4, 0], #[1, 16, 12, 32], #[1, 1, 1, 1]),
      ({ n := 1, c := 8,  h := 8, w := 96 }, #[0, 0, 0, 32], #[1, 8, 8, 64],  #[1, 1, 1, 1]),
      ({ n := 1, c := 16, h := 16, w := 32 }, #[0, 0, 1, 0], #[1, 16, 15, 32], #[1, 1, 2, 1]),
      ({ n := 4, c := 8,  h := 6, w := 32 }, #[1, 0, 0, 0],  #[3, 8, 6, 32],  #[1, 1, 1, 1])
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (sh, beg, en, st) in cases do
        let vp ← planSlice sh beg en st
        let c ← compileView tgt vp
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
    pure ()
  ))

  -- 4. Positive: concat (C 2-input & 3-input, H, 32-aligned W) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: concat (C 2/3-input, H, 32-aligned W) on H16 & H17" (do
    let cases : Array (Array Shape4D × Nat) := #[
      (#[( { n := 1, c := 16, h := 8, w := 32 } ), ( { n := 1, c := 24, h := 8, w := 32 } )], 1),
      (#[( { n := 1, c := 8, h := 6, w := 16 } ), ( { n := 1, c := 12, h := 6, w := 16 } ), ( { n := 1, c := 4, h := 6, w := 16 } )], 1),
      (#[( { n := 1, c := 8, h := 4, w := 32 } ), ( { n := 1, c := 8, h := 6, w := 32 } )], 2),
      (#[( { n := 1, c := 8, h := 4, w := 32 } ), ( { n := 1, c := 8, h := 4, w := 64 } )], 3)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (shs, ax) in cases do
        let vp ← planConcat shs ax
        let c ← compileView tgt vp
        matrixVerify tgt c.hwx c.sections { total := shs.size, neConv := 0, neAct := 0, peOp := 0, neView := shs.size }
    pure ()
  ))

  -- 5. Positive: split (C, H, 32-aligned W) & reshape (viewStrides) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: split (C, H, 32-aligned W) & reshape (viewStrides) on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      for part in [:3] do
        let vp ← planSplitPart { n := 1, c := 24, h := 8, w := 32 } 1 #[8, 8, 8] part
        let c ← compileView tgt vp
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
      let vpH ← planSplitPart { n := 1, c := 8, h := 12, w := 32 } 2 #[4, 8] 1
      let cH ← compileView tgt vpH
      matrixVerify tgt cH.hwx cH.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
      let vpW ← planSplitPart { n := 1, c := 8, h := 4, w := 96 } 3 #[32, 64] 1
      let cW ← compileView tgt vpW
      matrixVerify tgt cW.hwx cW.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }

      let reshapes : Array (Shape4D × Shape4D) := #[
        ({ n := 1, c := 16, h := 8, w := 32 }, { n := 1, c := 32, h := 4, w := 32 }),
        ({ n := 1, c := 4,  h := 4, w := 64 }, { n := 1, c := 4,  h := 8, w := 32 }),
        ({ n := 1, c := 8,  h := 4, w := 16 }, { n := 1, c := 32, h := 1, w := 16 }),
        ({ n := 2, c := 8,  h := 4, w := 32 }, { n := 4, c := 4,  h := 4, w := 32 })
      ]
      for (xSh, ySh) in reshapes do
        let vpR ← planReshape xSh ySh
        let cR ← compileView tgt vpR
        matrixVerify tgt cR.hwx cR.sections { total := 1, neConv := 0, neAct := 0, peOp := 0, neView := 1 }
    pure ()
  ))

  -- 6. Positive: single-task conv1x1 bit-for-bit parity (chooseConv1x1OutputSlices == #[cout])
  tasks := tasks.push (fun () => checkOk "m5c: small conv1x1 preserves single-task bit-for-bit parity with compileConv" (do
    for tgt in #[Target.h16, Target.h17] do
      let sh : Conv1x1Shape := { h := 8, w := 16, cin := 32, cout := 64 }
      let slices ← chooseConv1x1OutputSlices tgt sh.h sh.w sh.cin sh.cout 0 true
      if slices != #[64] then
        throw s!"{tgt.name}: expected single slice #[64], got {slices}"
      let w := mkM5aW1x1 32 64 5
      let b := mkM5aBias 64
      let cNew ← compileConv1x1 tgt sh w (some b) true
      let cRef ← compileConv tgt sh.toConvSpec w (some b) true
      if cNew.hwx != cRef.hwx then
        throw s!"{tgt.name}: single-task conv1x1 HWX diverged from compileConv!"
    pure ()
  ))

  -- 7. Positive: large-channel auto-split conv1x1 & linear on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: large-channel auto-split conv1x1 & linear (256->512, 512->512, 1024->512, 512->2048) on H16 & H17" (do
    let cases : Array (Nat × Nat × Nat × Nat × ConvActivation × Bool) := #[
      (4, 16, 256, 512, .relu, true),
      (4, 16, 512, 512, .lut .gelu, true),
      (4, 16, 1024, 512, .lut .gelu, true), -- > 64 KiB/chunk on both H16 & H17
      (1, 16, 512, 2048, .none, false)      -- > 512 Cout on both H16 & H17
    ]
    let mut subChecks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (h, w, cin, cout, act, withBias) in cases do
        subChecks := subChecks.push fun () => do
          let wts := mkM5aW1x1 cin cout 3
          let bias? := if withBias then some (mkM5aBias cout) else none
          let c ← compileLinear tgt w cin cout wts bias? h false act
          if c.slices.foldl (· + ·) 0 != cout then
            throw s!"{tgt.name} ({cin}->{cout}): slice sum != {cout}"
          if ((cin == 1024 && cout == 512) || cout == 2048) && c.slices.size < 2 then
            throw s!"{tgt.name} ({cin}->{cout}): expected multi-task split (>= 2 slices), got {c.slices}"
          if tgt == .h16 && cout == 512 && c.slices.size < 2 then
            throw s!"h16 ({cin}->512): expected multi-task split (> 256 Cout cap), got {c.slices}"
          matrixVerify tgt c.hwx c.sections { total := c.slices.size, neConv := c.slices.size, neAct := 0, peOp := 0 }
    runChecks parallel subChecks
  ))

  -- 8. Positive: U-Net skip-connection graph (conv3x3 -> conv1x1 -> concat(C) -> conv1x1) on H16 & H17
  let mkUnetSkipGraph := fun (tgt : Target) => ({
    target := tgt
    defaultPlacement := .auto
    inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 32 } }]
    nodes := #[
      { id := "enc", inputs := #["x"], op := .conv3x3 .dense 16 16 1 .same (mkM5aW3x3 16 16 false) (some (mkM5aBias 16)) .relu },
      { id := "mid", inputs := #["enc"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 2) none .relu },
      { id := "cat", inputs := #["mid", "enc"], op := .concat 1 },
      { id := "dec", inputs := #["cat"], op := .conv1x1 32 16 (mkM5aW1x1 32 16 9) (some (mkM5aBias 16)) .none }
    ]
  } : Vane.Graph.GraphSpec)

  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5c: {tgt.name} U-Net skip-concat graph (conv3x3 -> conv1x1 -> concat -> conv1x1) verifies S1-S5" (do
      let g ← Vane.Graph.compileGraph (mkUnetSkipGraph tgt)
      if g.taskCount != 5 then
        throw s!"expected 5 tasks (conv3x3 + conv1x1 + 2 concat copies + conv1x1), got {g.taskCount}"
      matrixVerify tgt g.hwx g.sections { total := 5, neConv := 3, neAct := 0, peOp := 0, neView := 2 }
    ))

  -- 9. Positive: Large-hidden Transformer FFN graph (RMSNorm -> linear(256->1024)+GELU -> linear(1024->256) + residual) on H16 & H17
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5c: {tgt.name} large-hidden Transformer FFN graph (RMSNorm -> linear 256->1024 GELU -> linear 1024->256 + add) verifies S1-S5" (do
      let g ← Vane.Graph.compileGraph {
        target := tgt
        defaultPlacement := .auto
        inputs := #[{ name := "x", shape := { c := 256, h := 1, w := 32 } }]
        nodes := #[
          { id := "sq",      inputs := #["x"], op := .pe1 .square },
          { id := "ms",      inputs := #["sq"], op := .reduce .mean { reduceC := true } 0 },
          { id := "ms_eps",  inputs := #["ms"], op := .pe1 (.scalarAdd (floatToF16 0.001)) },
          { id := "inv_rms", inputs := #["ms_eps"], op := .lut (.lut .rsqrt) },
          { id := "norm",    inputs := #["x", "inv_rms"], op := .pe2 .mul false },
          { id := "up",      inputs := #["norm"], op := .linear 256 1024 (mkM5aW1x1 256 1024 1) (some (mkM5aBias 1024)) (.lut .gelu) },
          { id := "down",    inputs := #["up"],   op := .linear 1024 256 (mkM5aW1x1 1024 256 2) (some (mkM5aBias 256)) .none },
          { id := "out",     inputs := #["down", "x"], op := .pe2 .add false }
        ]
      }
      if g.taskCount < 9 then
        throw s!"expected >= 9 tasks due to output-split linear(256->1024), got {g.taskCount}"
      let s ← verifyM5aGraph g g.taskCount
      if s.neConv < 3 || s.neChannelReduce != 1 || s.neAct != 1 || s.peOp != 4 then
        throw s!"unexpected task mix: {repr s}"
      pure ()
    ))

  -- 10. Positive: View-chained graphs (transpose -> slice -> reshape -> conv1x1, plus H/W concat -> conv1x1) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: view-chained graphs (transpose->slice->reshape->conv1x1 & H/W concat->conv1x1) on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let g1 ← Vane.Graph.compileGraph {
        target := tgt
        inputs := #[{ name := "x", shape := { c := 8, h := 16, w := 32 } }]
        nodes := #[
          { id := "tr", inputs := #["x"], op := .transpose #[0, 2, 1, 3] },
          { id := "sl", inputs := #["tr"], op := .slice #[0, 0, 0, 0] #[1, 8, 8, 32] #[1, 1, 1, 1] },
          { id := "rs", inputs := #["sl"], op := .reshape { c := 16, h := 4, w := 32 } },
          { id := "c0", inputs := #["rs"], op := .conv1x1 16 8 (mkM5aW1x1 16 8 3) none .relu }
        ]
      }
      matrixVerify tgt g1.hwx g1.sections { total := 4, neConv := 1, neAct := 0, peOp := 0, neView := 3 }

      let gH ← Vane.Graph.compileGraph {
        target := tgt
        inputs := #[
          { name := "a", shape := { c := 8, h := 4, w := 32 } },
          { name := "b", shape := { c := 8, h := 4, w := 32 } }
        ]
        nodes := #[
          { id := "cat", inputs := #["a", "b"], op := .concat 2 },
          { id := "c0",  inputs := #["cat"], op := .conv1x1 8 8 (mkM5aW1x1 8 8 4) none .none }
        ]
      }
      matrixVerify tgt gH.hwx gH.sections { total := 3, neConv := 1, neAct := 0, peOp := 0, neView := 2 }

      let gW ← Vane.Graph.compileGraph {
        target := tgt
        inputs := #[
          { name := "a", shape := { c := 8, h := 4, w := 32 } },
          { name := "b", shape := { c := 8, h := 4, w := 32 } }
        ]
        nodes := #[
          { id := "cat", inputs := #["a", "b"], op := .concat 3 },
          { id := "c0",  inputs := #["cat"], op := .conv1x1 8 8 (mkM5aW1x1 8 8 5) none .none }
        ]
      }
      matrixVerify tgt gW.hwx gW.sections { total := 3, neConv := 1, neAct := 0, peOp := 0, neView := 2 }
    pure ()
  ))

  -- 11. Negative compiler checks: unsupported T-mode C > 128, C > W, non-32-aligned W views, non-contiguous reshape
  tasks := tasks.push (fun () => checkErr "m5c neg: T-mode transpose C=129 (> 128) rejected by planTranspose" (do
    let _ ← planTranspose { n := 1, c := 129, h := 2, w := 129 } #[0, 3, 2, 1]
    pure ()
  ) "128")

  tasks := tasks.push (fun () => checkErr "m5c neg: T-mode transpose C=192 (> 128) rejected by planTranspose" (do
    let _ ← planTranspose { n := 1, c := 192, h := 2, w := 192 } #[0, 3, 2, 1]
    pure ()
  ) "128")

  tasks := tasks.push (fun () => checkErr "m5c neg: T-mode chooseViewTaskPlan rejects C=129 (> 128)" (do
    let cp : ViewCopy := { n := 1, c := 129, h := 2, w := 129, transposeCW := true }
    let _ ← chooseViewTaskPlan .h17 cp []
    pure ()
  ) "128")

  tasks := tasks.push (fun () => checkErr "m5c neg: T-mode transpose C > W exceeding ane_hx_dma_tile rejected by planTranspose" (do
    let _ ← planTranspose { n := 1, c := 64, h := 8, w := 16 } #[0, 3, 2, 1]
    pure ()
  ) "ane_hx_dma_tile")

  tasks := tasks.push (fun () => checkErr "m5c neg: slice with non-32-aligned W begin rejected" (do
    let _ ← planSlice { n := 1, c := 8, h := 8, w := 64 } #[0, 0, 0, 16] #[1, 8, 8, 48] #[1, 1, 1, 1]
    pure ()
  ) "multiple of 32")

  tasks := tasks.push (fun () => checkErr "m5c neg: concat along W with non-32-aligned input width rejected" (do
    let _ ← planConcat #[{ n := 1, c := 8, h := 4, w := 16 }, { n := 1, c := 8, h := 4, w := 32 }] 3
    pure ()
  ) "multiple of 32")

  tasks := tasks.push (fun () => checkErr "m5c neg: split along W with non-32-aligned part start rejected" (do
    let _ ← planSplitPart { n := 1, c := 8, h := 4, w := 48 } 3 #[16, 32] 1
    pure ()
  ) "multiple of 32")

  tasks := tasks.push (fun () => checkErr "m5c neg: reshape crossing 64B padded W boundary rejected" (do
    let _ ← planReshape { n := 1, c := 4, h := 4, w := 24 } { n := 1, c := 4, h := 2, w := 48 }
    pure ()
  ) "non-contiguous")

  -- 12. Negative verifier tamper tests: unmodelled DMA registers (0x4d84, 0x5150, 0x5104)
  let baseViewCopy ← match (do
      let vp ← planTranspose { n := 1, c := 8, h := 8, w := 32 } #[0, 2, 1, 3]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseViewCopy setup failed: {e}")

  for (regAddr, regName) in #[(regSrc1DmaCrop, "0x4d84"), (regResDmaViewOff, "0x5150"), (regResDmaWarWait, "0x5104")] do
    tasks := tasks.push (fun () => checkErr s!"m5c neg tamper: unmodelled DMA register {regName} rejected by verifier" (do
      let textBytes ← readSlice baseViewCopy.hwx baseViewCopy.info.textSection.offset.toNat baseViewCopy.info.textSection.size.toNat
      let decoded ← decodeTaskStream .h17 textBytes
      let td ← rebuildTaskWithExtraWrites decoded[0]! 1 #[{ byteAddr := regAddr, value := 0x00000040 }]
      let inSurf ← makeFp16Surface .h17 "x" "input_x" .input 8 8 32
      let outSurf ← makeFp16Surface .h17 "y" "output_y" .output 8 8 32
      let em ← emitProgram {
        target := .h17, surfaces := #[inSurf, outSurf], tasks := #[td],
        kernel := none, scratch := none, constants := zeroBytes textConstBytes, ident := some "vane"
      }
      let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
      pure ()
    ) "unmodelled DMA register")

  -- 13. Negative verifier tamper tests on neView: out-of-bounds inOff/outOff, groupCode, transposeWideGroup, ocg, neScale, T-mode tile overflow
  let baseTModeView ← match (do
      let vp ← planTranspose { n := 1, c := 24, h := 4, w := 32 } #[0, 3, 2, 1]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseTModeView setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView out-of-bounds src1BaseLo (0x4d10) rejected by verifier" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regSrc1BaseLo 0x1000
  ) "ane_hx_dma_tile bound")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView out-of-bounds resBaseLo (0x5108) rejected by verifier" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regResBaseLo 0x1000
  ) "ane_hx_dma_tile bound")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView wrong dwGroups/groupCode rejected by verifier" (do
    let badDw ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
    tamperM5aTaskReg baseTModeView.hwx baseTModeView.info 0 regDwGroups badDw
  ) "groupCode=1 != expected 2")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView missing transposeWideGroup bit 29 for C=24 rejected by verifier" (do
    let fNc ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regNeCommon
    let orig ← readU32LE baseTModeView.hwx fNc
    tamperM5aTaskReg baseTModeView.hwx baseTModeView.info 0 regNeCommon (orig &&& (~~~((1 : UInt32) <<< 29)))
  ) "transposeWideGroup")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView wrong neTile.ocg for T-mode rejected by verifier" (do
    let fNt ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regNeTile
    let orig ← readU32LE baseTModeView.hwx fNt
    -- clear ocg bits [2:0] to 0 instead of 1
    tamperM5aTaskReg baseTModeView.hwx baseTModeView.info 0 regNeTile (orig &&& (~~~(0x7 : UInt32)))
  ) "neTile ocg")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: neView wrong neScale (!= 0x3c00) rejected by verifier" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regNeScale 0x00004000
  ) "neScale")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: T-mode neView inflated resDmaPlaneStride exceeding ane_hx_dma_tile rejected" (do
    let fPs ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regResDmaPlaneStride
    let orig ← readU32LE baseTModeView.hwx fPs
    tamperM5aTaskReg baseTModeView.hwx baseTModeView.info 0 regResDmaPlaneStride (orig + 0x400)
  ) "ane_hx_dma_tile bound")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: T-mode neView F tampered down (C > 2^(F+ocg)) rejected by verifier" (do
    -- baseTModeView has C=24, W=32, ocg=1, F=4, logNE=4, fat=0, WU=0.
    -- Tamper F from 4 to 2 and WU from 0 to 2 (preserving WU+F+fat == logNE=4), so 2^(2+1)=8 < 24.
    let fNc ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regNeCommon
    let fNt ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regNeTile
    let origNc ← readU32LE baseTModeView.hwx fNc
    let origNt ← readU32LE baseTModeView.hwx fNt
    let badNc := (origNc &&& (~~~((0x7 : UInt32) <<< 19))) ||| ((2 : UInt32) <<< 19)
    let badNt := (origNt &&& (~~~((0x3 : UInt32) <<< 4))) ||| ((2 : UInt32) <<< 4)
    let h1 ← putU32LE baseTModeView.hwx fNc badNc
    let h2 ← putU32LE h1 fNt badNt
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasksSummary h2 badInfo (requireKnownTask := true)
    pure ()
  ) "channel-group coverage")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: T-mode neView shMax tampered below coverMin rejected by verifier" (do
    -- baseTModeView has C=24, W=32, fat=0, shPref=0, shMin=0, shMax=1 (coverMin(32, 128, 0) = 1).
    -- Tamper shMax bits [18:16] from 1 down to 0.
    let fNc ← findM5aTaskRegOffset baseTModeView.hwx baseTModeView.info 0 regNeCommon
    let origNc ← readU32LE baseTModeView.hwx fNc
    let badNc := origNc &&& (~~~((0x7 : UInt32) <<< 16))
    tamperM5aTaskReg baseTModeView.hwx baseTModeView.info 0 regNeCommon badNc
  ) "coverMin")

  -- 14. Negative verifier tamper: out-of-bounds resBaseLo on split conv1x1
  let baseSplitConv ← match compileLinear .h16 16 256 512 (mkM5aW1x1 256 512 1) none 4 false .none with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseSplitConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: split conv1x1 out-of-bounds resBaseLo (0x5108) rejected by verifier" (do
    let fRes ← findM5aTaskRegOffset baseSplitConv.hwx baseSplitConv.info 1 regResBaseLo
    let orig ← readU32LE baseSplitConv.hwx fRes
    tamperM5aTaskReg baseSplitConv.hwx baseSplitConv.info 1 regResBaseLo (orig + 0x1000)
  ) "exceeds")

  -- 15. Negative verifier tamper (S5 multi-writer): scratch read with gap between two writers rejected
  let baseUnetH17 ← match Vane.Graph.compileGraph (mkUnetSkipGraph .h17) with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseUnetH17 setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: S5 multi-writer scratch read with gap between concat writers rejected" (do
    -- In mkUnetSkipGraph: task 2 writes concat slice 0 ([0, 16*512)), task 3 writes slice 1 ([16*512, 32*512)),
    -- task 4 (dec) reads [0, 32*512). Shrink task 2's Cin/Cout from 16 to 15 so [15*512, 16*512) is an unwritten gap!
    let fCin ← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regCin
    let fCout ← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regCout
    let fRow ← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regSrc1RowStride
    let fRowA ← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regSrc1RowBytesA
    let fRowB ← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regSrc1RowBytesB
    let chs := (← readU32LE baseUnetH17.hwx (← findM5aTaskRegOffset baseUnetH17.hwx baseUnetH17.info 2 regSrc1ChanStride)).toNat
    let newU := (15 * chs).toUInt32
    let h1 ← putU32LE baseUnetH17.hwx fCin 15
    let h2 ← putU32LE h1 fCout 15
    let h3 ← putU32LE h2 fRow newU
    let h4 ← putU32LE h3 fRowA newU
    let h5 ← putU32LE h4 fRowB newU
    let badInfo ← validateHwx h5
    let _ ← verifyHwxTasksSummary h5 badInfo (requireKnownTask := true)
    pure ()
  ) "partially covered")

  -- 16. Negative verifier tamper (S5 multi-writer): unordered overlapping H-concat writers rejected
  let baseConcatH ← match (do
      let vp ← planConcat #[{ n := 1, c := 8, h := 4, w := 32 }, { n := 1, c := 8, h := 4, w := 32 }] 2
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseConcatH setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c neg tamper: clearing waitNe5 on overlapping multi-writer H-concat rejected by S5" (do
    let fCfg1 ← findM5aTaskRegOffset baseConcatH.hwx baseConcatH.info 1 regSrc1Cfg
    let orig ← readU32LE baseConcatH.hwx fCfg1
    tamperM5aTaskReg baseConcatH.hwx baseConcatH.info 1 regSrc1Cfg (orig &&& (~~~cfgBitWaitNe5))
  ) "S5 ")

  -- 17. Positive multi-task graph with T-mode transpose (C<->W, perm #[0, 3, 2, 1]) on H16 & H17
  tasks := tasks.push (fun () => checkOk "m5c: multi-task graph conv1x1 -> T-mode transpose [0,3,2,1] -> conv1x1 on H16 & H17 (auto & dram)" (do
    for tgt in #[Target.h16, Target.h17] do
      for pl in #[Vane.Graph.EdgePlacementMode.auto, Vane.Graph.EdgePlacementMode.dram] do
        let g ← Vane.Graph.compileGraph {
          target := tgt
          defaultPlacement := pl
          inputs := #[{ name := "x", shape := { c := 16, h := 4, w := 32 } }]
          nodes := #[
            { id := "c0", inputs := #["x"],  op := .conv1x1 16 32 (mkM5aW1x1 16 32 11) none .none },
            { id := "tr", inputs := #["c0"], op := .transpose #[0, 3, 2, 1] },
            { id := "c1", inputs := #["tr"], op := .conv1x1 32 16 (mkM5aW1x1 32 16 12) none .none }
          ]
        }
        matrixVerify tgt g.hwx g.sections { total := 3, neConv := 2, neAct := 0, peOp := 0, neView := 1 }
    pure ()
  ))

  -- 18. [M2] Regression: multi-task NodeOp.lut .copy under tight L2 budget uses 64B src1ChanStride floor matching verifyNeViewTaskMulti
  tasks := tasks.push (fun () => checkOk "m5c [M2]: multi-task lut .copy under tight L2 budget compiles & verifies on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let g ← Vane.Graph.compileGraph {
        target := tgt
        defaultPlacement := .auto
        inputs := #[{ name := "x", shape := { c := 12288, h := 1, w := 64 } }]
        nodes := #[
          { id := "cp", inputs := #["x"],  op := .lut .copy },
          { id := "ab", inputs := #["cp"], op := .pe1 .abs }
        ]
      }
      matrixVerify tgt g.hwx g.sections { total := 2, neConv := 0, neAct := 0, peOp := 1, neView := 1 }
    pure ()
  ))

  -- 19. [B1] Negative tamper (a): single strided-hole scratch write with full bounding box rejected
  let baseSingleViewGraph ← match Vane.Graph.compileGraph {
      target := .h17
      defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 4, h := 4, w := 32 } }]
      nodes := #[
        { id := "v0", inputs := #["x"],  op := .transpose #[0, 1, 2, 3] },
        { id := "c0", inputs := #["v0"], op := .conv1x1 4 4 (mkM5aW1x1 4 4 13) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseSingleViewGraph setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c [B1] neg tamper: single strided-hole scratch write with full bounding box rejected" (do
    -- Task 0 originally writes C=4, H=4, W=32, outRowSt=64, outPlaneSt=256 (dense [0, 1024)).
    -- Tamper to C=3, outPlaneSt=384: bounding box is still [0, 2*384+256) = [0, 1024),
    -- yet [256, 384) and [640, 768) are unwritten holes!
    let fCin ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regCin
    let fCout ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regCout
    let fRow ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regSrc1RowStride
    let fRowA ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regSrc1RowBytesA
    let fRowB ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regSrc1RowBytesB
    let fPl ← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regResDmaPlaneStride
    let chs := (← readU32LE baseSingleViewGraph.hwx (← findM5aTaskRegOffset baseSingleViewGraph.hwx baseSingleViewGraph.info 0 regSrc1ChanStride)).toNat
    let newU := (3 * chs).toUInt32
    let h1 ← putU32LE baseSingleViewGraph.hwx fCin 3
    let h2 ← putU32LE h1 fCout 3
    let h3 ← putU32LE h2 fRow newU
    let h4 ← putU32LE h3 fRowA newU
    let h5 ← putU32LE h4 fRowB newU
    let h6 ← putU32LE h5 fPl 384
    let badInfo ← validateHwx h6
    let _ ← verifyHwxTasksSummary h6 badInfo (requireKnownTask := true)
    pure ()
  ) "partially covered")

  -- 20. [B1] Negative tamper (b): partial H-concat leaving interior per-channel row gaps despite full bounding-box union
  let baseConcatHGraph ← match Vane.Graph.compileGraph {
      target := .h17
      defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 4, w := 32 } },
        { name := "b", shape := { c := 8, h := 4, w := 32 } }
      ]
      nodes := #[
        { id := "cat", inputs := #["a", "b"], op := .concat 2 },
        { id := "c0",  inputs := #["cat"], op := .conv1x1 8 8 (mkM5aW1x1 8 8 14) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseConcatHGraph setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c [B1] neg tamper: partial H-concat with interior channel gaps (full bbox union) rejected" (do
    -- Shrink task 0 Hin/Hout/TH from 4 to 3: bounding boxes [0, 3776) U [256, 4096) == [0, 4096),
    -- yet row 3 ([192, 256)) of every channel is unwritten!
    let fHin ← findM5aTaskRegOffset baseConcatHGraph.hwx baseConcatHGraph.info 0 regHin
    let fHout ← findM5aTaskRegOffset baseConcatHGraph.hwx baseConcatHGraph.info 0 regHout
    let fTh ← findM5aTaskRegOffset baseConcatHGraph.hwx baseConcatHGraph.info 0 regTH
    let h1 ← putU32LE baseConcatHGraph.hwx fHin 3
    let h2 ← putU32LE h1 fHout 3
    let h3 ← putU32LE h2 fTh 3
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasksSummary h3 badInfo (requireKnownTask := true)
    pure ()
  ) "partially covered")

  -- 21. [B1+M3] Multi-writer [multiBatchRaw] superseding: full dense supersede passes, partial dense & strided bbox-full rejected
  let baseMbSupersede ← match Vane.Graph.compileGraph {
      target := .h17
      defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 4, h := 4, w := 16 } }]
      nodes := #[
        { id := "red", inputs := #["x"],          op := .reduce .sum { reduceW := true } },
        { id := "cpy", inputs := #["x"],          op := .transpose #[0, 1, 2, 3] },
        { id := "out", inputs := #["cpy", "red"], op := .pe2 .add false }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseMbSupersede setup failed: {e}")

  let mkMbSupersedeHwx := fun (cpyMode : Nat) => do
    -- Task 0 (red, PE, BatchN=4) writes scratch [0, 1024).
    -- Task 1 (cpy, NE, BatchN=1) originally writes [1024, 2048); move its resBaseLo -> 0 and add waitPe22 (task 0 -> task 1 WAW).
    -- Task 2 (out, PE2) reads [0, 1024) on both src1 (depKind=2) and src2 (tampered depKind 1 -> 2).
    -- cpyMode = 0: full dense [0, 1024) (completely supersedes task 0 -> MUST PASS)
    -- cpyMode = 1: partial dense [0, 512) (Cin=Cout=2 -> MUST FAIL [multiBatchRaw])
    -- cpyMode = 2: strided holes C=3, outPlaneSt=384, bbox [0, 1024) -> MUST FAIL [multiBatchRaw]
    let fCfg1 ← findM5aTaskRegOffset baseMbSupersede.hwx baseMbSupersede.info 1 regSrc1Cfg
    let origCfg1 ← readU32LE baseMbSupersede.hwx fCfg1
    let fRes1 ← findM5aTaskRegOffset baseMbSupersede.hwx baseMbSupersede.info 1 regResBaseLo
    let fSrc12 ← findM5aTaskRegOffset baseMbSupersede.hwx baseMbSupersede.info 2 regSrc1BaseLo
    let fDep22 ← findM5aTaskRegOffset baseMbSupersede.hwx baseMbSupersede.info 2 regSrc2Dep
    let origDep22 ← readU32LE baseMbSupersede.hwx fDep22
    -- Task 1 now overwrites [0, 1024) at taskId=1, so task 2's src2Dep must also refresh depDist=0 (latest writer = task 1).
    let badDep22 := (origDep22 &&& (~~~(((0x3 : UInt32) <<< 28) ||| ((0xf : UInt32) <<< 24)))) ||| ((2 : UInt32) <<< 28)
    let mut h ← putU32LE baseMbSupersede.hwx fCfg1 (origCfg1 ||| cfgBitWaitPe22)
    h ← putU32LE h fRes1 0
    h ← putU32LE h fSrc12 0
    h ← putU32LE h fDep22 badDep22
    if cpyMode == 1 || cpyMode == 2 then
      let newC : Nat := if cpyMode == 1 then 2 else 3
      let fCin ← findM5aTaskRegOffset h baseMbSupersede.info 1 regCin
      let fCout ← findM5aTaskRegOffset h baseMbSupersede.info 1 regCout
      let fRow ← findM5aTaskRegOffset h baseMbSupersede.info 1 regSrc1RowStride
      let fRowA ← findM5aTaskRegOffset h baseMbSupersede.info 1 regSrc1RowBytesA
      let fRowB ← findM5aTaskRegOffset h baseMbSupersede.info 1 regSrc1RowBytesB
      let chs := (← readU32LE h (← findM5aTaskRegOffset h baseMbSupersede.info 1 regSrc1ChanStride)).toNat
      let newU := (newC * chs).toUInt32
      h ← putU32LE h fCin newC.toUInt32
      h ← putU32LE h fCout newC.toUInt32
      h ← putU32LE h fRow newU
      h ← putU32LE h fRowA newU
      h ← putU32LE h fRowB newU
      if cpyMode == 2 then
        let fPl ← findM5aTaskRegOffset h baseMbSupersede.info 1 regResDmaPlaneStride
        h ← putU32LE h fPl 384
    let info ← validateHwx h
    let _ ← verifyHwxTasksSummary h info (requireKnownTask := true)
    pure ()

  tasks := tasks.push (fun () => checkOk "m5c [B1] pos: full dense BatchN=1 overwrite supersedes prior BatchN>1 scratch writer" (mkMbSupersedeHwx 0))
  tasks := tasks.push (fun () => checkErr "m5c [B1+M3] neg tamper: partial dense overwrite fails to supersede BatchN>1 scratch writer ([multiBatchRaw])" (mkMbSupersedeHwx 1) "[multiBatchRaw]")
  tasks := tasks.push (fun () => checkErr "m5c [B1+M3] neg tamper: strided-hole overwrite (full bbox) fails to supersede BatchN>1 scratch writer ([multiBatchRaw])" (mkMbSupersedeHwx 2) "[multiBatchRaw]")

  -- 22. [M3] Negative tamper: T-mode alignedActualOutEnd > cap while alignedKernelOutEnd <= cap
  let baseTModeSmallC ← match (do
      let vp ← planTranspose { n := 1, c := 8, h := 4, w := 32 } #[0, 3, 2, 1]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseTModeSmallC setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: T-mode actual output write range > cap while kernel ane_hx_dma_tile <= cap rejected" (do
    -- Output surface cap = 32*4*64 = 8192. Kernel bound = 64 + 2048 = 2112 <= 8192,
    -- actual hardware write bound = alignUp(64 + 8144, 64) = 8256 > 8192.
    tamperM5aTaskReg baseTModeSmallC.hwx baseTModeSmallC.info 0 regResBaseLo 64
  ) "output DMA write range")

  -- 23. [M3] Negative tamper: neView resCfg.direct mismatch (T-mode staged rule 9<=C<=16, shMin==0, W<32)
  let baseTModeStaged ← match (do
      let vp ← planTranspose { n := 1, c := 12, h := 4, w := 16 } #[0, 3, 2, 1]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseTModeStaged setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: T-mode staged neView resCfg/resDep direct=1 rejected by verifier" (do
    let fCfg ← findM5aTaskRegOffset baseTModeStaged.hwx baseTModeStaged.info 0 regResCfg
    let fDep ← findM5aTaskRegOffset baseTModeStaged.hwx baseTModeStaged.info 0 regResDep
    let origCfg ← readU32LE baseTModeStaged.hwx fCfg
    let origDep ← readU32LE baseTModeStaged.hwx fDep
    let h1 ← putU32LE baseTModeStaged.hwx fCfg (origCfg ||| ((1 : UInt32) <<< 3))
    let h2 ← putU32LE h1 fDep (origDep ||| ((1 : UInt32) <<< 24))
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasksSummary h2 badInfo (requireKnownTask := true)
    pure ()
  ) "resCfg direct=true disagrees with expected direct=false")

  -- 24. [M3] Negative tamper: neView unaligned src1BaseLo/resBaseLo & unaligned DMA strides (% 64 != 0)
  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: neView unaligned src1BaseLo (32 % 64 != 0) rejected" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regSrc1BaseLo 32
  ) "not 64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: neView unaligned resBaseLo (32 % 64 != 0) rejected" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regResBaseLo 32
  ) "not 64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: neView unaligned src1DmaRowStride (% 64 != 0) rejected" (do
    let fSt ← findM5aTaskRegOffset baseViewCopy.hwx baseViewCopy.info 0 regSrc1DmaRowStride
    let orig ← readU32LE baseViewCopy.hwx fSt
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regSrc1DmaRowStride (orig + 32)
  ) "not 64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: neView unaligned resDmaRowStride (% 64 != 0) rejected" (do
    let fSt ← findM5aTaskRegOffset baseViewCopy.hwx baseViewCopy.info 0 regResDmaRowStride
    let orig ← readU32LE baseViewCopy.hwx fSt
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regResDmaRowStride (orig + 32)
  ) "not 64-byte aligned")

  -- 25. [M3] Negative tamper: neView L2 staging overflow (> 2 MiB)
  tasks := tasks.push (fun () => checkErr "m5c [M3] neg tamper: neView L2 resBase past 2 MiB rejected" (do
    tamperM5aTaskReg baseViewCopy.hwx baseViewCopy.info 0 regResBase 0x001fffc0
  ) "exceeds 2 MiB")

  -- 26. [Q1] Staged neView with D > 1 rejected by both compiler (viewStageBasesForTh) and verifier
  tasks := tasks.push (fun () => checkOk "m5c [Q1]: chooseViewTaskPlan uses staged shPref=0 for D=1 but forbids staged for D=2 (promotes shPref=1 direct=true)" (do
    let cp1 : ViewCopy := { n := 1, c := 12, h := 4, d := 1, w := 16, transposeCW := true }
    let p1 ← chooseViewTaskPlan .h17 cp1 []
    if p1.direct || p1.tiling.shPref != 0 then
      throw s!"expected D=1 to choose staged shPref=0, got direct={p1.direct} shPref={p1.tiling.shPref}"
    let cp2 : ViewCopy := { cp1 with d := 2 }
    let p2 ← chooseViewTaskPlan .h17 cp2 []
    if !p2.direct || p2.tiling.shPref == 0 then
      throw s!"expected D=2 to reject staged shPref=0 and promote to direct=true, got direct={p2.direct} shPref={p2.tiling.shPref}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m5c [Q1] neg tamper: staged neView with D=2 rejected by verifier" (do
    let fRow ← findM5aTaskRegOffset baseTModeStaged.hwx baseTModeStaged.info 0 regSrc1RowStride
    let fRowB ← findM5aTaskRegOffset baseTModeStaged.hwx baseTModeStaged.info 0 regSrc1RowBytesB
    let origRowA := (← readU32LE baseTModeStaged.hwx (← findM5aTaskRegOffset baseTModeStaged.hwx baseTModeStaged.info 0 regSrc1RowBytesA)).toNat
    let newDU := (2 * origRowA).toUInt32
    let h1 ← putU32LE baseTModeStaged.hwx fRow newDU
    let h2 ← putU32LE h1 fRowB newDU
    let textBytes ← readSlice h2 baseTModeStaged.info.textSection.offset.toNat baseTModeStaged.info.textSection.size.toNat
    let decoded ← decodeTaskStream .h17 textBytes
    let td ← rebuildTaskWithExtraWrites decoded[0]! 1 #[
      { byteAddr := regDin, value := 2 },
      { byteAddr := regDout, value := 2 }
    ]
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input 12 4 16
    let outSurf ← makeFp16Surface .h17 "y" "output_y" .output 16 4 12
    let em ← emitProgram {
      target := .h17, surfaces := #[inSurf, outSurf], tasks := #[td],
      kernel := none, scratch := none, constants := zeroBytes textConstBytes, ident := some "vane"
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "NE view requires D=1")

  runTasks parallel tasks

