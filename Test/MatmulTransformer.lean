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
-- Milestone 5D Tests: Dynamic MatMul, Multi-Head SDPA, Full Transformer Block,
-- and Dedicated Negative Verifier Tamper Tests
-- ===========================================================================

private def rebuildDynTask
    (t : DecodedTask) (totalTasks : Nat)
    (extProdOverride : Option (Option Nat) := none)
    (transformWrites : Array DecodedWrite → Array DecodedWrite := id) : Except String TaskDesc := do
  let ws := transformWrites t.writes
  let ene ←
    if t.header.size == 10 then
      decodeFieldChecked taskHeader8ExtLayout t.header[8]! "ene"
    else
      decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let origExt : Option Nat := if t.header.size == 10 then some t.header[9]!.toNat else none
  let effExt := extProdOverride.getD origExt
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut i := 0
  while i < ws.size do
    let w := ws[i]!
    match w.barSlot with
    | none =>
      plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if slot != barSlotConfigZero && i + 1 < ws.size && ws[i + 1]!.barSlot == some slot && ws[i + 1]!.byteAddr == w.byteAddr + 4 then
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, ws[i + 1]!.value] }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  pure {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    extProducerTask := effExt
    plainWrites := plain
    barWrites := bars
    kernelRelocs := #[]
  }

/-- Build a complete Multi-Head Scaled Dot-Product Attention graph (`H=4, L=32, S=32, D=32`):
    `Q @ K^T * (1/sqrt(D)) -> Softmax(axes=w) -> P @ V`. -/
private def mkMultiHeadSdpaGraph (target : Target) (heads l s d : Nat) : Vane.Graph.GraphSpec :=
  let scaleBits := floatToF16CanonicalZero (1.0 / Float.sqrt (Float.ofNat d))
  {
    target := target
    defaultPlacement := .auto
    inputs := #[
      { name := "q", shape := { c := heads * l, h := 1, w := d }, shortName := "q" },
      { name := "k", shape := { c := heads * s, h := 1, w := d }, shortName := "k" },
      { name := "v", shape := { c := heads * s, h := 1, w := d }, shortName := "v" }
    ]
    nodes := #[
      { id := "scores", inputs := #["q", "k"], op := .matmul heads false true scaleBits },
      { id := "rmax",   inputs := #["scores"], op := .reduce .max { reduceW := true } },
      { id := "shift",  inputs := #["scores", "rmax"], op := .pe2 .sub false },
      { id := "exps",   inputs := #["shift"],  op := .lut (.lut .exp) },
      { id := "rsum",   inputs := #["exps"],   op := .reduce .sum { reduceW := true } },
      { id := "inv",    inputs := #["rsum"],   op := .lut (.lut .inverse) },
      { id := "probs",  inputs := #["exps", "inv"], op := .pe2 .mul false },
      { id := "out",    inputs := #["probs", "v"], op := .matmul heads false false f16PosOne }
    ]
  }

/-- Build a complete Transformer Block graph on `[1, D, 1, L]` (`L=32, D=64, H=2, Dh=32, FFN=256`):
    `RMSNorm -> Q/K/V linear -> transpose to [1, H*L, 1, Dh] -> Multi-Head SDPA -> transpose back ->
     O linear + residual -> RMSNorm -> wide FFN (linear + GELU -> linear) + residual`. -/
private def mkTransformerBlockGraph (target : Target) : Vane.Graph.GraphSpec :=
  let l := 32
  let d := 64
  let heads := 2
  let dh := 32
  let ffn := 256
  let scaleBits := floatToF16CanonicalZero (1.0 / Float.sqrt (Float.ofNat dh))
  {
    target := target
    defaultPlacement := .auto
    inputs := #[
      { name := "x", shape := { c := d, h := 1, w := l }, shortName := "x" }
    ]
    nodes := #[
      -- 1. Pre-Attention RMSNorm over channels C (`axes = c`)
      { id := "sq1",    inputs := #["x"], op := .pe1 .square },
      { id := "ms1",    inputs := #["sq1"], op := .reduce .mean { reduceC := true } },
      { id := "ms1_e",  inputs := #["ms1"], op := .pe1 (.chain none (some (floatToF16CanonicalZero 1e-3)) none) },
      { id := "rms1",   inputs := #["ms1_e"], op := .lut (.lut (.rsqrt 0.0)) },
      { id := "norm1",  inputs := #["x", "rms1"], op := .pe2 .mul false },
      -- 2. Q, K, V linear projections: `[1, D, 1, L] -> [1, D, 1, L]`
      { id := "q_proj", inputs := #["norm1"], op := .linear d d (mkM5aW1x1 d d 1) none .none },
      { id := "k_proj", inputs := #["norm1"], op := .linear d d (mkM5aW1x1 d d 2) none .none },
      { id := "v_proj", inputs := #["norm1"], op := .linear d d (mkM5aW1x1 d d 3) none .none },
      -- 3. Reshape `[1, H*Dh, 1, L] -> [1, H, Dh, L]` then transpose `[0, 1, 3, 2]` -> `[1, H, L, Dh]` -> reshape `[1, H*L, 1, Dh]`
      --    (Here using 1-head or C<->W transpose directly: `[1, D=64, 1, L=32]` -> split per head `[1, 32, 1, 32]` -> T-mode transpose -> concat!)
      { id := "q_h0",   inputs := #["q_proj"], op := .slice #[0, 0, 0, 0] #[1, dh, 1, l] #[1, 1, 1, 1] },
      { id := "q_h1",   inputs := #["q_proj"], op := .slice #[0, dh, 0, 0] #[1, d, 1, l] #[1, 1, 1, 1] },
      { id := "q_h0_t", inputs := #["q_h0"],   op := .transpose #[0, 3, 2, 1] },
      { id := "q_h1_t", inputs := #["q_h1"],   op := .transpose #[0, 3, 2, 1] },
      { id := "q_mh",   inputs := #["q_h0_t", "q_h1_t"], op := .concat 1 },

      { id := "k_h0",   inputs := #["k_proj"], op := .slice #[0, 0, 0, 0] #[1, dh, 1, l] #[1, 1, 1, 1] },
      { id := "k_h1",   inputs := #["k_proj"], op := .slice #[0, dh, 0, 0] #[1, d, 1, l] #[1, 1, 1, 1] },
      { id := "k_h0_t", inputs := #["k_h0"],   op := .transpose #[0, 3, 2, 1] },
      { id := "k_h1_t", inputs := #["k_h1"],   op := .transpose #[0, 3, 2, 1] },
      { id := "k_mh",   inputs := #["k_h0_t", "k_h1_t"], op := .concat 1 },

      { id := "v_h0",   inputs := #["v_proj"], op := .slice #[0, 0, 0, 0] #[1, dh, 1, l] #[1, 1, 1, 1] },
      { id := "v_h1",   inputs := #["v_proj"], op := .slice #[0, dh, 0, 0] #[1, d, 1, l] #[1, 1, 1, 1] },
      { id := "v_h0_t", inputs := #["v_h0"],   op := .transpose #[0, 3, 2, 1] },
      { id := "v_h1_t", inputs := #["v_h1"],   op := .transpose #[0, 3, 2, 1] },
      { id := "v_mh",   inputs := #["v_h0_t", "v_h1_t"], op := .concat 1 },

      -- 4. Multi-Head Scaled Dot-Product Attention (`heads = 2`, `Q @ K^T * scale -> Softmax -> P @ V`)
      { id := "scores", inputs := #["q_mh", "k_mh"], op := .matmul heads false true scaleBits },
      { id := "rmax",   inputs := #["scores"], op := .reduce .max { reduceW := true } },
      { id := "shift",  inputs := #["scores", "rmax"], op := .pe2 .sub false },
      { id := "exps",   inputs := #["shift"],  op := .lut (.lut .exp) },
      { id := "rsum",   inputs := #["exps"],   op := .reduce .sum { reduceW := true } },
      { id := "inv",    inputs := #["rsum"],   op := .lut (.lut .inverse) },
      { id := "probs",  inputs := #["exps", "inv"], op := .pe2 .mul false },
      { id := "attn",   inputs := #["probs", "v_mh"], op := .matmul heads false false f16PosOne },

      -- 5. Merge heads back to `[1, D, 1, L]`
      { id := "a_h0",   inputs := #["attn"], op := .slice #[0, 0, 0, 0] #[1, l, 1, dh] #[1, 1, 1, 1] },
      { id := "a_h1",   inputs := #["attn"], op := .slice #[0, l, 0, 0] #[1, heads * l, 1, dh] #[1, 1, 1, 1] },
      { id := "a_h0_t", inputs := #["a_h0"], op := .transpose #[0, 3, 2, 1] },
      { id := "a_h1_t", inputs := #["a_h1"], op := .transpose #[0, 3, 2, 1] },
      { id := "a_cat",  inputs := #["a_h0_t", "a_h1_t"], op := .concat 1 },

      -- 6. Output projection + residual
      { id := "o_proj", inputs := #["a_cat"], op := .linear d d (mkM5aW1x1 d d 4) none .none },
      { id := "res1",   inputs := #["x", "o_proj"], op := .pe2 .add false },

      -- 7. Post-Attention RMSNorm + wide FFN (GELU) + residual
      { id := "sq2",    inputs := #["res1"], op := .pe1 .square },
      { id := "ms2",    inputs := #["sq2"], op := .reduce .mean { reduceC := true } },
      { id := "ms2_e",  inputs := #["ms2"], op := .pe1 (.chain none (some (floatToF16CanonicalZero 1e-3)) none) },
      { id := "rms2",   inputs := #["ms2_e"], op := .lut (.lut (.rsqrt 0.0)) },
      { id := "norm2",  inputs := #["res1", "rms2"], op := .pe2 .mul false },
      { id := "ffn1",   inputs := #["norm2"], op := .linear d ffn (mkM5aW1x1 d ffn 5) (some (mkM5aBias ffn)) (.lut .gelu) },
      { id := "ffn2",   inputs := #["ffn1"], op := .linear ffn d (mkM5aW1x1 ffn d 6) (some (mkM5aBias d)) .none },
      { id := "out",    inputs := #["res1", "ffn2"], op := .pe2 .add false }
    ]
  }

public def runMatmulTransformerTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: standalone compileMatmul across H16 & H17 covering all modes (including Mi <= 16 row-slicing for M > 16)
  for tgt in allTargets do
    tasks := tasks.push (fun () => checkOk s!"m5d ({tgt.name}): standalone compileMatmul matrix (B=1/4, M=1/8/16/20/32, trA/trB/both, scale)" (do
      let scaleInvSqrt32 := floatToF16CanonicalZero (1.0 / Float.sqrt 32.0)
      let cases : Array (MatmulSpec × Nat × Nat) := #[
        ({ b := 1, m := 1,  k := 16, n := 16, transposeA := false, transposeB := false, scaleBits := f16PosOne }, 1, 0),
        ({ b := 1, m := 8,  k := 32, n := 32, transposeA := false, transposeB := false, scaleBits := f16PosOne }, 1, 0),
        ({ b := 1, m := 32, k := 32, n := 128, transposeA := false, transposeB := false, scaleBits := scaleInvSqrt32 }, 2, 0),
        ({ b := 4, m := 16, k := 32, n := 32, transposeA := false, transposeB := false, scaleBits := f16PosOne }, 1, 0),
        ({ b := 4, m := 32, k := 32, n := 32, transposeA := false, transposeB := false, scaleBits := scaleInvSqrt32 }, 2, 0),
        ({ b := 1, m := 32, k := 32, n := 64, transposeA := false, transposeB := true,  scaleBits := scaleInvSqrt32 }, 2, 1),
        ({ b := 4, m := 16, k := 32, n := 32, transposeA := false, transposeB := true,  scaleBits := scaleInvSqrt32 }, 1, 1),
        ({ b := 4, m := 32, k := 32, n := 32, transposeA := false, transposeB := true,  scaleBits := scaleInvSqrt32 }, 2, 1),
        ({ b := 1, m := 16, k := 32, n := 32, transposeA := true,  transposeB := false, scaleBits := f16PosOne }, 1, 1),
        ({ b := 4, m := 20, k := 32, n := 32, transposeA := true,  transposeB := true,  scaleBits := scaleInvSqrt32 }, 2, 2)
      ]
      runChecks parallel (cases.map fun (sp, expMm, expView) => fun () => do
        let expTasks := expMm + expView
        let c ← compileMatmul tgt sp
        if c.taskCount != expTasks then
          throw s!"{tgt.name} {repr sp}: taskCount={c.taskCount} != {expTasks}"
        if c.info.kernelSection.isSome then
          throw s!"{tgt.name} {repr sp}: dynamic matmul should not emit __KERN_0"
        let info ← validateHwx c.hwx
        validateSectionsWithInfo info c.sections
        let s ← verifyHwxTasksSummary c.hwx info (requireKnownTask := true)
        if s.neMatmul != expMm || s.neView != expView || s.total != expTasks then
          throw s!"{tgt.name} {repr sp}: summary mismatch {repr s} (expected mm={expMm}, view={expView})")
    ))

  -- 2. Positive: Multi-Head Scaled Dot-Product Attention graph (`H=4, L=32, S=32, D=32`) on H16 & H17
  for tgt in allTargets do
    tasks := tasks.push (fun () => checkOk s!"m5d ({tgt.name}): Multi-Head SDPA graph (H=4, L=32, S=32, D=32) compiles & passes S1-S5" (do
      let g ← Vane.Graph.compileGraph (mkMultiHeadSdpaGraph tgt 4 32 32 32)
      let info ← validateHwx g.hwx
      validateSectionsWithInfo info g.sections
      let s ← verifyHwxTasksSummary g.hwx info (requireKnownTask := true)
      if s.neMatmul != 4 || s.neView != 1 || s.peReduce != 2 || s.neAct != 2 || s.peOp != 2 || s.total != 11 then
        throw s!"{tgt.name} SDPA summary mismatch: {repr s}"
      -- Verify both P @ V slices use 10-word extended headers and slice 0 sets keepLive=1 (0xc1)
      let textBytes ← readSlice g.hwx info.textSection.offset.toNat info.textSection.size.toNat
      let tasks ← decodeTaskStream tgt textBytes
      let prevTask := tasks[tasks.size - 2]!
      let lastTask := tasks[tasks.size - 1]!
      if prevTask.header.size != 10 || lastTask.header.size != 10 then
        throw s!"expected 10-word extended headers on P @ V slices, got {prevTask.header.size} and {lastTask.header.size} words"
      match prevTask.writes.find? (fun w => w.byteAddr == regChunkSlot 0) with
      | some w0 =>
        let kl ← decodeFieldChecked chunkSlotDynLayout w0.value "keepLive"
        if kl != 1 then
          throw s!"expected keepLive=1 on P @ V slice 0 chunkSlot[0], got {toHex w0.value.toNat}"
      | none => throw "missing chunkSlot[0] on P @ V slice 0"
      pure ()
    ))

  -- 3. Positive: Full Transformer Block graph (RMSNorm + QKV + Multi-Head SDPA + O + Residual + RMSNorm + Wide FFN + Residual) on H16 & H17
  for tgt in allTargets do
    tasks := tasks.push (fun () => checkOk s!"m5d ({tgt.name}): Full Transformer Block graph compiles & passes S1-S5" (do
      let g ← Vane.Graph.compileGraph (mkTransformerBlockGraph tgt)
      let info ← validateHwx g.hwx
      validateSectionsWithInfo info g.sections
      let s ← verifyHwxTasksSummary g.hwx info (requireKnownTask := true)
      if s.neMatmul != 4 || s.total != g.taskCount then
        throw s!"{tgt.name} Transformer block summary mismatch: {repr s} (expected {g.taskCount} tasks, 4 neMatmul)"
      pure ()
    ))

  -- 4. Positive: single-head matmul in graph IR with L2-resident B & Y (auto) and DRAM mode, plus multi-slice linear -> matmul A
  for tgt in allTargets do
    tasks := tasks.push (fun () => checkOk s!"m5d ({tgt.name}): single-head matmul L2/DRAM graph & multi-slice linear -> matmul kernel" (do
      for pl in #[Vane.Graph.EdgePlacementMode.auto, Vane.Graph.EdgePlacementMode.dram] do
        let g1 ← Vane.Graph.compileGraph {
          target := tgt
          defaultPlacement := pl
          inputs := #[
            { name := "a", shape := { c := 16, h := 1, w := 32 }, shortName := "a" },
            { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
          ]
          nodes := #[
            { id := "b_abs", inputs := #["b"], op := .pe1 .abs },
            { id := "mm",    inputs := #["a", "b_abs"], op := .matmul 1 false false f16PosOne },
            { id := "out",   inputs := #["mm"], op := .pe1 .abs }
          ]
        }
        let s1 ← verifyHwxTasksSummary g1.hwx g1.info (requireKnownTask := true)
        if s1.neMatmul != 1 || s1.peOp != 2 || s1.total != 3 then
          throw s!"{tgt.name} ({pl.name}) summary mismatch: {repr s1}"
      -- Multi-slice output-split linear (512 channels on H16 splits into 2 tasks) feeding 32-slice matmul kernel A (512 / 16)
      let gSplit ← Vane.Graph.compileGraph {
        target := tgt
        defaultPlacement := .auto
        inputs := #[
          { name := "x", shape := { c := 32, h := 1, w := 32 }, shortName := "x" },
          { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
        ]
        nodes := #[
          { id := "lin", inputs := #["x"], op := .linear 32 512 (mkM5aW1x1 32 512 9) none .none },
          { id := "mm",  inputs := #["lin", "b"], op := .matmul 1 false false f16PosOne }
        ]
      }
      let s2 ← verifyHwxTasksSummary gSplit.hwx gSplit.info (requireKnownTask := true)
      if s2.neMatmul != 32 || s2.total != gSplit.taskCount then
        throw s!"{tgt.name} multi-slice linear->matmul summary mismatch: {repr s2}"
      pure ()
    ))

  -- 5. Negative compiler rejections: StripMode with matmul, M > 2048, K > 32768, non-finite scale, transposeA K > 128, transposeB N > 128
  tasks := tasks.push (fun () => checkErr "m5d neg compiler: StripMode rejected on graph containing matmul" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17
      stripMode := .fixed 1
      inputs := #[
        { name := "a", shape := { c := 16, h := 1, w := 16 }, shortName := "a" },
        { name := "b", shape := { c := 16, h := 1, w := 16 }, shortName := "b" }
      ]
      nodes := #[
        { id := "mm", inputs := #["a", "b"], op := .matmul 1 false false f16PosOne }
      ]
    }
    pure ()
  ) "spatial strip fusion ineligible")

  tasks := tasks.push (fun () => checkErr "m5d neg compiler: M > 2048 rejected" (do
    let _ ← compileMatmul .h17 { b := 1, m := 2049, k := 16, n := 16 }
    pure ()
  ) "1..2048")

  tasks := tasks.push (fun () => checkErr "m5d neg compiler: chunkSize > 65536 (K=32769) rejected" (do
    let _ ← compileMatmul .h17 { b := 1, m := 16, k := 32769, n := 16 }
    pure ()
  ) "64 KiB")

  tasks := tasks.push (fun () => checkErr "m5d neg compiler: non-finite scale (+Inf) rejected" (do
    let _ ← compileMatmul .h17 { b := 1, m := 16, k := 16, n := 16, scaleBits := f16PosInf }
    pure ()
  ) "finite")

  tasks := tasks.push (fun () => checkErr "m5d neg compiler: transposeA with K=129 > 128 rejected" (do
    let _ ← compileMatmul .h17 { b := 1, m := 16, k := 129, n := 16, transposeA := true }
    pure ()
  ) "128")

  tasks := tasks.push (fun () => checkErr "m5d neg compiler: transposeB with N=129 > 128 rejected" (do
    let _ ← compileMatmul .h17 { b := 1, m := 16, k := 16, n := 129, transposeB := true }
    pure ()
  ) "128")

  -- =========================================================================
  -- Dedicated Negative Verifier Tamper Tests for EVERY New Verifier Rule
  -- =========================================================================
  let baseExtH16T ← spawnFixture parallel "baseExtH16" fun () => compileMatmul .h16 { b := 4, m := 16, k := 32, n := 32 }
  let baseExtH17T ← spawnFixture parallel "baseExtH17" fun () => compileMatmul .h17 { b := 4, m := 16, k := 32, n := 32 }
  let baseProdH17T ← spawnFixture parallel "baseProdH17" fun () => compileMatmul .h17 { b := 1, m := 8, k := 32, n := 32, transposeA := true }
  let baseExtH16 ← awaitFixture baseExtH16T
  let baseExtH17 ← awaitFixture baseExtH17T
  let baseProdH17 ← awaitFixture baseProdH17T

  -- Tamper 1: Bad neCfg (H17 bit set on H16)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #1: H17 neCfg (0x10010082) on H16 rejected" (do
    tamperM5aTaskReg baseExtH16.hwx baseExtH16.info 0 regNeCfg 0x10010082
  ) "neMatmulCfg")

  -- Tamper 2: Bad neCfg low bit (0x00010083)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #2: corrupted neCfg (0x00010083) rejected" (do
    tamperM5aTaskReg baseExtH16.hwx baseExtH16.info 0 regNeCfg 0x00010083
  ) "neMatmulCfg")

  -- Tamper 3: Missing H17 0x400 (h17Dyn) bit in kernelStage when M*B > 1
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #3: missing H17 0x400 bit in kernelStage (0x5500) rejected" (do
    let fKs ← findM5aTaskRegOffset baseExtH17.hwx baseExtH17.info 0 regKernelStage
    let orig ← readU32LE baseExtH17.hwx fKs
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regKernelStage (orig &&& (~~~kernelStageH17DynBit))
  ) "h17Dyn")

  -- Tamper 4: Spurious H17 0x400 bit on H16 kernelStage
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #4: spurious H17 0x400 bit on H16 kernelStage rejected" (do
    let fKs ← findM5aTaskRegOffset baseExtH16.hwx baseExtH16.info 0 regKernelStage
    let orig ← readU32LE baseExtH16.hwx fKs
    tamperM5aTaskReg baseExtH16.hwx baseExtH16.info 0 regKernelStage (orig ||| kernelStageH17DynBit)
  ) "h17Dyn")

  -- Tamper 5: Wrong common bit 29 (dynKern cleared when M*B > 1)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #5: clearing common bit 29 (dynKern) when M*B > 1 rejected" (do
    let fNc ← findM5aTaskRegOffset baseExtH17.hwx baseExtH17.info 0 regNeCommon
    let orig ← readU32LE baseExtH17.hwx fNc
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeCommon (orig &&& (~~~((1 : UInt32) <<< 29)))
  ) "dynKern")

  -- Tamper 6: Wrong common bit 2 (lo2 cleared when alignUp(N, 8) <= 64)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #6: wrong common lo2 bit rejected" (do
    let fNc ← findM5aTaskRegOffset baseExtH17.hwx baseExtH17.info 0 regNeCommon
    let orig ← readU32LE baseExtH17.hwx fNc
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeCommon (orig &&& (~~~((1 : UInt32) <<< 2)))
  ) "lo2")

  -- Tamper 7: Missing BAR slot-4 relocation on external-input chunkSlot[0] (plain 0x21 instead of slot-4)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #7: external-input chunkSlot[0] without BAR slot-4 relocation rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td ← rebuildDynTask tasks[0]! 1 none fun ws =>
      ws.map fun w => if w.byteAddr == regChunkSlot 0 then { w with barSlot := none } else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram { target := .h17, surfaces := #[sA, sB, sY], tasks := #[td] }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "BAR slot 4 config relocation")

  -- Tamper 8: Spurious BAR slot-4 relocation on scratch-produced chunkSlot[0] (0x41 with slot 4)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #8: scratch-produced chunkSlot[0] with BAR slot-4 relocation rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 none fun ws =>
      ws.map fun w => if w.byteAddr == regChunkSlot 0 then { w with barSlot := some barSlotConfigZero } else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let scSec := baseProdH17.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "plain register write")

  -- Tamper 9: Missing 10-word extended header on scratch-produced kernel (9-word header with 0x41)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #9: scratch-produced kernel missing 10-word extended header rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 (extProdOverride := some none)
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let scSec := baseProdH17.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "10-word extended header")

  -- Tamper 10: Spurious 10-word extended header on external-input kernel
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #10: external-input kernel with spurious 10-word extended header rejected" (do
    let g2 ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "b_abs", inputs := #["b"], op := .pe1 .abs },
        { id := "mm",    inputs := #["a", "b_abs"], op := .matmul 1 false false f16PosOne }
      ]
    }
    let textBytes ← readSlice g2.hwx g2.info.textSection.offset.toNat g2.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 (extProdOverride := some (some 0))
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 8 1 32 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_mm" .output 8 1 32 1
    let scSec := g2.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "forbids 10-word extended header")

  -- Tamper 11: Spurious 10-word extended header on non-matmul task (neView)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #11: 10-word extended header on non-matmul (neView) task rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2 (extProdOverride := some (some 0))
    let td1 ← rebuildDynTask tasks[1]! 2
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let scSec := baseProdH17.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "expected 9-word header")

  -- Tamper 12: Invalid producerTaskId >= taskId in 10-word extended header (`hdr[9] = taskId`)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #12: extended header producerTaskId >= taskId rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let fHdr9 := baseProdH17.info.textSection.offset.toNat + tasks[1]!.startOffset + 4 * 9
    let badHwx ← putU32LE baseProdH17.hwx fHdr9 1
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasksSummary badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "must be < taskId")

  -- Tamper 13: Extended header producerTaskId pointing to a non-ordering earlier task (S5 [kernelRaw] hazard)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #13: wrong producerTaskId in extended header rejected by S5 [kernelRaw]" (do
    -- Task 0: pe1 abs on B (writes scratch slot 0), Task 1: pe1 abs on A (writes scratch slot 1),
    -- Task 2: matmul reads A from slot 1 (producer=1) and B from slot 0.
    -- Tamper task 2's extProducerTask from 1 down to 0: task 1 writes slot 1 AFTER task 0, so hbEq 1 0 is false!
    let g3 ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "b1", inputs := #["b"], op := .pe1 .abs },
        { id := "a1", inputs := #["a"], op := .pe1 .abs },
        { id := "mm", inputs := #["a1", "b1"], op := .matmul 1 false false f16PosOne }
      ]
    }
    let textBytes ← readSlice g3.hwx g3.info.textSection.offset.toNat g3.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let fHdr9 := g3.info.textSection.offset.toNat + tasks[2]!.startOffset + 4 * 9
    let badHwx ← putU32LE g3.hwx fHdr9 0
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasksSummary badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "[kernelRaw]")

  -- Tamper 14: Kernel DMA out-of-bounds (kernelBaseLo shifted past surface span)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #14: kernel DMA out-of-bounds (kernelBaseLo shifted) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regKernelBaseLo 64
  ) "kernel DMA range")

  -- Tamper 15: Uninitialized BAR 3 scratch kernel read (kernelBaseLo pointed to unwritten scratch region)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #15: uninitialized BAR 3 scratch kernel read rejected by S5" (do
    -- In g3 (b1 writes [0, 2048), a1 writes [2048, 2560)): compile a 3-task graph with an extra unused
    -- tail in scratch by shifting mm's kernelBaseLo to a region never written by any task!
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let scSec := baseProdH17.info.scratchSection.get!
    -- Grow scratch by 0x1000 and point task 1 kernelBaseLo to scSec.size (unwritten!)
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 none fun ws =>
      ws.map fun w => if w.byteAddr == regKernelBaseLo then { w with value := scSec.size.toUInt32 } else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let bigSc := scSec.size + 0x1000
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := bigSc, usable := bigSc.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "uninitialized scratch")

  -- Tamper 16: Partially covered BAR 3 scratch kernel read (uninitialized gap in scratch kernel)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #16: partially covered BAR 3 scratch kernel read rejected by S5" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let scSec := baseProdH17.info.scratchSection.get!
    -- Shift kernelBaseLo by +64B inside larger scratch so tail 64B is unwritten!
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 none fun ws =>
      ws.map fun w => if w.byteAddr == regKernelBaseLo then { w with value := 64 } else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let bigSc := scSec.size + 0x1000
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := bigSc, usable := bigSc.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "partially covered")

  -- Tamper 17: chunkSize > 65536 (64 KiB cap) rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #17: chunkSize > 65536 (Cin=32769) rejected by verifier" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regCin 32769
  ) "exceeds hardware limit 65536B")

  -- Tamper 18: Non-finite neScale (+Inf and NaN) rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #18a: non-finite neScale (+Inf 0x7c00) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeScale 0x7c00
  ) "finite fp16")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #18b: non-finite neScale (NaN 0x7e00) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeScale 0x7e00
  ) "finite fp16")

  -- Tamper 19: Wrong kernelBatchStride (0x5518) and kernelRoundStride (0x551c)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #19a: wrong kernelBatchStride (0x5518) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regKernelBatchStride 64
  ) "kernelBatchStride")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #19b: wrong kernelRoundStride (0x551c) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regKernelRoundStride 64
  ) "kernelRoundStride")

  -- Tamper 20: Missing disabled chunkSlot[15] (0x20) on taskId > 0 (carry-over check)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #20: omitted disabled chunkSlot[15] on matmul taskId > 0 rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 none fun ws =>
      ws.filter fun w => w.byteAddr != regChunkSlot 15
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let scSec := baseProdH17.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "carry-over")

  -- Tamper 21: kernelBase pointing to output surface rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #21: kernelBase pointing to output surface rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    -- Output surface y is BAR slot 8 (barSlotFirstSurface + 2)
    let td ← rebuildDynTask tasks[0]! 1 none fun ws =>
      ws.map fun w =>
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regKernelBaseHi then
          { w with barSlot := some 8 }
        else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram { target := .h17, surfaces := #[sA, sB, sY], tasks := #[td] }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "non-input surface")

  -- Tamper 22: Wrong chunkSlot encoding (0x41 on external input)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #22: chunkSlot 0x41 on external-input kernel rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 (regChunkSlot 0) 0x0041
  ) "must encode 0x21")

  -- Tamper 23: Cout > 16 on ocg = 0 neMatmul rejected (silicon 16-slot limit)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #23a: ocg=0 neMatmul Cout=17 (> 16) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regCout 17
  ) "exceeds 16 chunk slots")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #23b: ocg=0 neMatmul Cout=32 (> 16) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regCout 32
  ) "exceeds 16 chunk slots")

  -- Tamper 24: Bad neOp rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #24: bad neOp (0x00103c01) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeOp 0x00103c01
  ) "neOp")

  -- Tamper 25: Invalid neTile (ocg != 0, fat != 0, WU != 0) rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #25a: neTile ocg=1 rejected" (do
    let w ← encodeWord neTileLayout #[("ocg", 1), ("fat", 0), ("WU", 0)]
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeTile w
  ) "ocg=0, fat=0, WU=0")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #25b: neTile fat=1 rejected" (do
    let w ← encodeWord neTileLayout #[("ocg", 0), ("fat", 1), ("WU", 0)]
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeTile w
  ) "ocg=0, fat=0, WU=0")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #25c: neTile WU=1 rejected" (do
    let w ← encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 1)]
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regNeTile w
  ) "ocg=0, fat=0, WU=0")

  -- Tamper 26: Under-provisioned 2^F < Mi rejected (M=16 with F=3, logNE=3 => 2^3=8 < 16)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #26: under-provisioned 2^F < Mi (F=3, M=16) rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 1 none fun ws =>
      ws.map fun w =>
        if w.byteAddr == regNeCommon then
          let cleared := w.value &&& (~~~((7 : UInt32) <<< 19))
          { w with value := cleared ||| ((3 : UInt32) <<< 19) }
        else w
    let td := { td0 with eneOverride := some 4 }
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram { target := .h17, surfaces := #[sA, sB, sY], tasks := #[td] }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "2^F=")

  -- Tamper 27: kernelBase targeting static __KERN_0 rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #27: kernelBase targeting __KERN_0 rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    -- With 3 surfaces (BAR slots 6, 7, 8) and a static kernel section, __KERN_0 gets BAR slot 9.
    let td ← rebuildDynTask tasks[0]! 1 none fun ws =>
      ws.map fun w =>
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regKernelBaseHi then
          { w with barSlot := some 9 }
        else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td],
      kernel := some (zeroBytes 64)
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "static __KERN_0")

  -- Tamper 28a & 28b: Mach-O __KERN_0 relocation on neMatmul (kernelBaseLo and non-kernelBaseLo reg)
  -- Use a 2-task conv1x1 -> matmul graph so __KERN_0 is legitimately present & referenced by task 0,
  -- then attach a spurious Mach-O __KERN_0 reloc onto task 1 (neMatmul).
  let baseConvMm ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "x", shape := { c := 8, h := 1, w := 32 }, shortName := "x" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 8 8 (mkM5aW1x1 8 8 1) none .none },
        { id := "mm", inputs := #["c0", "b"], op := .matmul 1 false false f16PosOne }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseConvMm setup failed: {e}")

  let rebuildConvMmWithMmReloc (targetReg : Nat) : Except String Unit := do
    let textBytes ← readSlice baseConvMm.hwx baseConvMm.info.textSection.offset.toNat baseConvMm.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0Base ← rebuildDynTask tasks[0]! 2
    let some c0KernIdx := td0Base.barWrites.findIdx? (fun br => br.baseByteAddr == regKernelBaseLo)
      | throw "missing conv task kernelBaseLo bar write"
    let td0 := { td0Base with kernelRelocs := #[{ barRecIndex := c0KernIdx, payloadWordIndex := 0 }] }
    let td1Base ← rebuildDynTask tasks[1]! 2
    let some relIdx := td1Base.barWrites.findIdx? (fun br => br.baseByteAddr == targetReg)
      | throw s!"missing matmul target reg {toHex targetReg} bar write"
    let td1 := { td1Base with kernelRelocs := #[{ barRecIndex := relIdx, payloadWordIndex := 0 }] }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 8 1 32 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_mm" .output 8 1 32 1
    let kSec := baseConvMm.info.kernelSection.get!
    let kBytes ← readSlice baseConvMm.hwx kSec.offset.toNat kSec.size.toNat
    let scSec := baseConvMm.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sX, sB, sY], tasks := #[td0, td1],
      kernel := some kBytes,
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #28a: Mach-O __KERN_0 reloc on neMatmul kernelBaseLo rejected" (
    rebuildConvMmWithMmReloc regKernelBaseLo
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #28b: Mach-O __KERN_0 reloc on neMatmul non-kernelBaseLo reg rejected" (
    rebuildConvMmWithMmReloc regSrc1BaseLo
  ) "Mach-O __KERN_0 relocation")

  -- Tamper 29: Misaligned kernelBaseLo % 64 != 0 rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #29: misaligned kernelBaseLo (32 % 64 != 0) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regKernelBaseLo 32
  ) "not 64-byte aligned")

  -- Tamper 30: Spurious barSlot on non-BAR register rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #30: spurious barSlot on non-BAR reg (neScale) rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td ← rebuildDynTask tasks[0]! 1 none fun ws =>
      ws.map fun w => if w.byteAddr == regNeScale then { w with barSlot := some barSlotConfigZero } else w
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram { target := .h17, surfaces := #[sA, sB, sY], tasks := #[td] }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "unexpected BAR slot")

  -- Tamper 31: keepLive=1 (0xc1) on final task rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #31: keepLive=1 (0xc1) on final scratch-produced task rejected" (do
    let fSlot ← findM5aTaskRegOffset baseProdH17.hwx baseProdH17.info 1 (regChunkSlot 0)
    let orig ← readU32LE baseProdH17.hwx fSlot
    tamperM5aTaskReg baseProdH17.hwx baseProdH17.info 1 (regChunkSlot 0) (orig ||| ((1 : UInt32) <<< 7))
  ) "cannot set keepLive")

  -- Tamper 32a & 32b: Wrong chunkOffset[s] and wrong chunkSize[s]
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #32a: wrong chunkOffset[1] rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 (regChunkOffset 1) 128
  ) "chunkOffset[1]")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #32b: wrong chunkSize[0] rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 (regChunkSize 0) 128
  ) "chunkSize[0]")

  -- Tamper 33: Offset/size written on inactive chunk slot (slot 8 when M=8) rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #33: chunkOffset on inactive slot 8 (M=8) rejected" (do
    let textBytes ← readSlice baseProdH17.hwx baseProdH17.info.textSection.offset.toNat baseProdH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 2
    let td1 ← rebuildDynTask tasks[1]! 2 none fun ws =>
      ws.push { byteAddr := regChunkOffset 8, value := 512, barSlot := none, payloadOffset := 0 }
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 32 1 8 1
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 1 32 1
    let scSec := baseProdH17.info.scratchSection.get!
    let em ← emitProgram {
      target := .h17, surfaces := #[sA, sB, sY], tasks := #[td0, td1],
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "inactive chunk slot 8")

  -- Tamper 34: neMatmul L2 overflow (> 2 MiB) rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #34: neMatmul L2 resBase past 2 MiB rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regResBase 0x001fffc0
  ) "exceeds 2 MiB")

  -- Tamper 35a & 35b: src1 DMA OOB and res DMA OOB rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #35a: neMatmul src1 DMA out-of-bounds rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regSrc1BaseLo 64
  ) "input DMA range")

  tasks := tasks.push (fun () => checkErr "m5d neg tamper #35b: neMatmul res DMA out-of-bounds rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regResBaseLo 64
  ) "output DMA range")

  -- Tamper 36: Intra-task BAR 3 scratch read/write overlap rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #36: intra-task BAR 3 scratch kernel/res overlap rejected" (do
    let gIntra ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "a1",  inputs := #["a"], op := .pe1 .abs },
        { id := "mm",  inputs := #["a1", "b"], op := .matmul 1 false false f16PosOne },
        { id := "out", inputs := #["mm"], op := .pe1 .abs }
      ]
    }
    let fKern ← findM5aTaskRegOffset gIntra.hwx gIntra.info 1 regKernelBaseLo
    let kernOff ← readU32LE gIntra.hwx fKern
    tamperM5aTaskReg gIntra.hwx gIntra.info 1 regResBaseLo kernOff
  ) "intra-task BAR 3 scratch overlap")

  -- Tamper 37: Multi-batch matmul consumer reading single-batch scratch producer with depKind=2 rejected
  -- (rejected by Phase 2 NE compute src1Dma barrier and also by Phase 3 [multiBatchRaw] directly)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #37: multi-batch matmul consumer depKind=2 rejected by S5" (do
    let gMbCons ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 32, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 128, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "b1", inputs := #["b"], op := .pe1 .abs },
        { id := "mm", inputs := #["a", "b1"], op := .matmul 4 false false f16PosOne }
      ]
    }
    let (_, fps) ← verifyHwxTasksWithFootprints gMbCons.hwx gMbCons.info (requireKnownTask := true)
    let badFps := fps.modify 1 fun fp => { fp with sync := { fp.sync with src1DepKind := 2 } }
    match verifyScratchReadIntegrity badFps with
    | .ok () => throw "expected verifyScratchReadIntegrity to reject depKind=2 on multi-batch matmul"
    | .error e =>
      if (e.splitOn "[multiBatchRaw]").length <= 1 then
        throw s!"expected [multiBatchRaw] from verifyScratchReadIntegrity, got: {e}"
    let wBadDep ← encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 1), ("depDist", 0), ("depKind", 2)
    ]
    tamperM5aTaskReg gMbCons.hwx gMbCons.info 1 regSrc1Dep wBadDep
  ) "S5")

  -- Tamper 38: Coalesced 2-word BAR-4 record for chunkSlot[0..1] rejected (single-word granularity)
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #38: multi-word BAR-4 chunkSlot[0..1] record rejected" (do
    let textBytes ← readSlice baseExtH17.hwx baseExtH17.info.textSection.offset.toNat baseExtH17.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let td0 ← rebuildDynTask tasks[0]! 1
    let some w0 := td0.barWrites.find? (fun br => br.baseByteAddr == regChunkSlot 0)
      | throw "missing chunkSlot[0]"
    let some w1 := td0.barWrites.find? (fun br => br.baseByteAddr == regChunkSlot 1)
      | throw "missing chunkSlot[1]"
    let filtered := td0.barWrites.filter fun br =>
      br.baseByteAddr != regChunkSlot 0 && br.baseByteAddr != regChunkSlot 1
    let coalesced : BarRegWrite := {
      baseByteAddr := regChunkSlot 0
      barSlot := barSlotConfigZero
      values := #[w0.values[0]!, w1.values[0]!]
    }
    let td := { td0 with barWrites := filtered.push coalesced }
    let sA ← makeFp16Surface .h17 "a" "input_a" .input 16 1 32 4
    let sB ← makeFp16Surface .h17 "b" "input_b" .input 32 1 32 4
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 16 1 32 4
    let em ← emitProgram { target := .h17, surfaces := #[sA, sB, sY], tasks := #[td] }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "single-word BAR slot 4")

  -- Tamper 39: Invalid resDmaNStride (< M * rowBN) rejected
  tasks := tasks.push (fun () => checkErr "m5d neg tamper #39: invalid resDmaNStride (< M * rowBN) rejected" (do
    tamperM5aTaskReg baseExtH17.hwx baseExtH17.info 0 regResDmaNStride 64
  ) "resDmaNStride")

  runTasks parallel tasks

