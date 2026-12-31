module

public import Test.Harness
import Vane.IR.Passes.ViewSimplify
import Vane.Backend.LayoutSelect
import Vane.Backend.MemoryPlan
import Vane.Backend.ValidateStripDag
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Pe
open Vane.Lut
open Vane.Conv
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Spatial H-Strip Splitting End-to-End Tests (`ValidateStripDag` & `FrozenStripE2E`)

Exercises multi-channel (`C ≥ 4`) H-stripped compilation (`StripMode.fixed` and
`StripMode.auto`) across PE, NE Act (relu & PWL LUT), 1x1/3x3 dense & depthwise Conv
chains, skip/residual DAGs, and CoreIR → HWX pipelines, verifying bit-for-bit equality
against `multiDagAneSem` / `evalCoreFp16Outputs` across every channel and row, plus negative tamper
tests on `validateMultiStripDagHwx`.
-/

namespace BackendStripDagTests

private def stripEdgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00, 0xfe00
]

private def mkU16Tensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % stripEdgePalette.size
    stripEdgePalette.getD idx 0x3c00

private def mkDagInputs (aneIn : AneProgram) (h : MultiDagAneProgram aneIn) (seed : Nat) :
    MultiDagAneInputs aneIn h :=
  fun i => mkU16Tensor (multiDagAneDesc aneIn h).runtimeInputs[i].dims (seed + i.val * 11)

private def mkTy (d : TensorDims) : TensorType :=
  { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }

private def mkF16Bytes (count seed : Nat) : ByteArray :=
  let pal : Array UInt16 := #[
    0x3c00, 0xbc00, 0x3800, 0xb800, 0x3400, 0xb400,
    0x4000, 0xc000, 0x0000, 0x8000, 0x3e00, 0xbe00
  ]
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * count)
    for i in [:count] do
      let w := pal.getD ((i * 7 + seed * 3) % pal.size) 0x3c00
      out := out.push (w &&& 0xff).toUInt8
      out := out.push ((w >>> 8) &&& 0xff).toUInt8
    return out

private def expectedDagBytes (aneIn : AneProgram) (h : MultiDagAneProgram aneIn)
    (hOut : 0 < (multiDagAneOuts aneIn h).size)
    (xs : MultiDagAneInputs aneIn h) : ByteArray :=
  let oi : Fin (multiDagAneOuts aneIn h).size := ⟨0, hOut⟩
  let d := (multiDagAneOuts aneIn h)[oi].dims
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (multiDagAneSem aneIn h xs oi ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

/-- Compile `aneIn` with `stripMode`, assert `stripAxis = 2`, `stripCount > 1`,
    `total = stripCount * nodes.size`, and cross-check both `Machine.runProgram` and
    `Machine.runBytes` bit-for-bit against `multiDagAneSem` across all channels and rows. -/
private def checkStripDagEndToEnd (label : String) (aneIn : AneProgram)
    (stripMode : StripMode) (seed : Nat) (checkRun : Bool := true) :
    Except String (AneProgram × CompiledMachineProgram) := do
  let (aneOut, cm) ← compileAneProgram aneIn stripMode true
  if aneOut.stripAxis != 2 then
    throw s!"{label}: expected stripAxis=2, got {aneOut.stripAxis}"
  if aneOut.stripCount <= 1 then
    throw s!"{label}: expected stripCount > 1, got {aneOut.stripCount}"
  let wantTotal := aneOut.stripCount * aneIn.graph.nodes.size
  if cm.verifySummary.total != wantTotal then
    throw s!"{label}: expected total={wantTotal} ({aneOut.stripCount}*{aneIn.graph.nodes.size}), got {cm.verifySummary.total}"
  -- Explicitly re-run validateMultiStripDagHwx as a sanity check
  validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true
  if h : MultiDagAneProgram aneIn then
    if hOut : (multiDagAneOuts aneIn h).size = 1 then
      if checkRun then
        let oi : Fin (multiDagAneOuts aneIn h).size := ⟨0, by omega⟩
        let xs := mkDagInputs aneIn h seed
        let inSurfs := multiDagAneHwxInputSurfaces aneIn h xs
        let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
        if outSurfs.size != 1 then
          throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
        let y := outSurfs[0]!
        let d := (multiDagAneOuts aneIn h)[oi].dims
        for ch in [:d.c] do
          for r in [:d.h] do
            for col in [:d.w] do
              if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                let got := elem d y ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
                let want := some (multiDagAneSem aneIn h xs oi ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩)
                if got != want then
                  throw s!"{label}: runProgram mismatch at (c={ch}, r={r}, w={col}): got={repr got}, want={repr want}"
        let inBytes := inSurfs.map bytesOfSurface
        let outBytesArr ← Machine.runBytes cm.hwx inBytes
        if outBytesArr.size != 1 then
          throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
        let wantBytes := expectedDagBytes aneIn h (by omega) xs
        if outBytesArr[0]! != wantBytes then
          throw s!"{label}: Machine.runBytes mismatch vs multiDagAneSem (got {outBytesArr[0]!.size}B, want {wantBytes.size}B)"
      pure (aneOut, cm)
    else
      throw s!"{label}: expected 1 output in MultiDagAneProgram, got {(multiDagAneOuts aneIn h).size}"
  else
    throw s!"{label}: input aneIn does not satisfy MultiDagAneProgram"

private def mkCoreEnv (g : SSAGraph CoreOp) (seed : Nat) : Except String (Env UInt16) := do
  let mut env : Env UInt16 := Env.empty
  for h : i in [:g.inputs.size] do
    let (vid, _, ty) := g.inputs[i]
    let some d := parseDims4D? ty.shape
      | throw s!"mkCoreEnv: input %{vid} does not have positive 4D shape {ty.shape.toList}"
    let t := mkU16Tensor d (seed + i * 17)
    env := Env.set env vid (tensorToTensorVal d t)
  pure env

/-- Full CoreIR -> CoreFuse -> LayoutSelect -> compileAneProgram (with H-strip) ->
    verifyHwxTasksWithFootprints -> Machine.runProgram / Machine.runBytes check. -/
private def checkStripCoreE2E (label : String) (g0 : SSAGraph CoreOp)
    (stripMode : StripMode) (seed : Nat) (opts : LayoutSelectOptions := {})
    (checkRun : Bool := true) : Except String (AneProgram × CompiledMachineProgram) := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) 0
  if hCore : MultiCoreDagGraph g2 then
    if hOut : (multiCoreDagOuts g2 hCore).size = 1 then
      let aneProg ← lowerCoreToAne g2 opts
      let (aneOut, cm) ← compileAneProgram aneProg stripMode true
      if aneOut.stripAxis != 2 then
        throw s!"{label}: expected stripAxis=2, got {aneOut.stripAxis}"
      if aneOut.stripCount <= 1 then
        throw s!"{label}: expected stripCount > 1, got {aneOut.stripCount}"
      let wantTotal := aneOut.stripCount * aneProg.graph.nodes.size
      if cm.verifySummary.total != wantTotal then
        throw s!"{label}: expected total={wantTotal}, got {cm.verifySummary.total}"
      let (_, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
      if fps.size != cm.verifySummary.total then
        throw s!"{label}: expected fps.size={cm.verifySummary.total}, got {fps.size}"
      if checkRun then
        let env ← mkCoreEnv g0 seed
        let some [yCore] := evalGraphOutputs coreFp16Sem g0 env
          | throw s!"{label}: evalGraphOutputs coreFp16Sem failed"
        let some inSurfs := multiCoreHwxInputSurfaces g2 hCore env
          | throw s!"{label}: multiCoreHwxInputSurfaces failed"
        let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
        if outSurfs.size != 1 then
          throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
        let yHwx := outSurfs[0]!
        let d := (multiCoreDagOuts g2 hCore)[0].dims
        if hsh : yCore.shape = [1, d.c, d.h, d.w] then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let chF : Fin d.c := ⟨ch, hc.1⟩
                  let rF : Fin d.h := ⟨r, hc.2.1⟩
                  let colF : Fin d.w := ⟨col, hc.2.2⟩
                  let got := elem d yHwx chF rF colF
                  let want := yCore.data ⟨flatIdx4D d ch r col, hsh ▸ flatIdx4D_lt d chF rF colF⟩
                  if got != some want then
                    throw s!"{label}: runProgram mismatch at ({ch},{r},{col}): got={repr got}, want={repr (some want)}"
        else
          throw s!"{label}: yCore shape {yCore.shape} != [1, {d.c}, {d.h}, {d.w}]"
      pure (aneOut, cm)
    else
      throw s!"{label}: expected 1 output in MultiCoreDagGraph, got {(multiCoreDagOuts g2 hCore).size}"
  else
    throw s!"{label}: post-pass graph g2 does not satisfy MultiCoreDagGraph"

private def findRegFileOffsetAt (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

private def expectStripRejectedWith (label wantSubstr : String)
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo) : Except String Unit :=
  match validateMultiStripDagHwx aneIn aneOut hwx info true with
  | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
  | .error msg =>
    if (msg.splitOn wantSubstr).length <= 1 then
      throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

public def runBackendStripDagTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Multi-channel (C=4 & C=8) StripMode.fixed PE + NE Act (relu & LUT) chains
  --    across dividing & non-dividing H (regression test for writeRegion multi-channel clobbering!)
  tasks := tasks.push (fun () => checkOk "v2-strip-dag positive: multi-channel (C=4,8) StripMode.fixed PE + NE Act chains (dividing & non-dividing H) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let d4 : TensorDims := { c := 4, h := 6, w := 9 }
      let ty4 := mkTy d4
      let peLutProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty4)]
          nodes := #[
            { name := "abs", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty4)] },
            { name := "relu6", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty4)] },
            { name := "chain", op := .pe (.unary (.chain (some 0x3800) (some 0xbc00) none)) none,
              inputs := #[2], outputs := #[(3, ty4)] },
            { name := "relu", op := .neAct (.act .relu) none 0, inputs := #[3], outputs := #[(4, ty4)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/c4-h6-fixed2" peLutProg (.fixed 2) 3
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/c4-h6-fixed4-nondiv" peLutProg (.fixed 4) 5
        pure ()

      -- C=8, H=7, hOut=3 -> 3 strips: [0,3), [3,6), [6,7)
      let d8 : TensorDims := { c := 8, h := 7, w := 11 }
      let ty8 := mkTy d8
      let c8Prog : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty8)]
          nodes := #[
            { name := "sq", op := .pe (.unary .square) none, inputs := #[0], outputs := #[(1, ty8)] },
            { name := "clip", op := .neAct (.act (.lut (.clip (-1.0) 2.0))) none 0, inputs := #[1], outputs := #[(2, ty8)] }
          ]
          outputs := #[2]
        }
      }
      checks := checks.push fun () => do
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/c8-h7-fixed3" c8Prog (.fixed 3) 9
        pure ()
    runChecks parallel checks
  ))

  -- 2. Multi-channel (C=4 & C=6) 1x1 & 3x3 dense/depthwise Conv cascades under StripMode.fixed
  --    (tests halo radius 0 & 1, stripPadTop top=1 / interior=0 / bottom=0, multi-layer halo propagation)
  tasks := tasks.push (fun () => checkOk "v2-strip-dag positive: multi-channel 1x1 + 3x3 dense & depthwise Conv cascades under StripMode.fixed on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let dIn : TensorDims := { c := 4, h := 9, w := 8 }
      let dMid : TensorDims := { c := 6, h := 9, w := 8 }
      let dOut : TensorDims := { c := 4, h := 9, w := 8 }
      let w0 := mkF16Bytes (6 * 4 * 9) 11
      let b0 := mkF16Bytes 6 12
      let w1 := mkF16Bytes (6 * 1 * 9) 13
      let b1 := mkF16Bytes 6 14
      let w2 := mkF16Bytes (4 * 6 * 1) 15
      let b2 := mkF16Bytes 4 16
      let convChainProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", mkTy dIn)]
          nodes := #[
            { name := "c3x3_dense",
              op := .neConv 3 3 1 1 .same .dense 4 6 (.fp16 w0) (some b0) .relu none 0 "c0",
              inputs := #[0], outputs := #[(1, mkTy dMid)] },
            { name := "c3x3_dw",
              op := .neConv 3 3 1 1 .same .depthwise 6 6 (.fp16 w1) (some b1) (.lut .relu6) none 0 "c1",
              inputs := #[1], outputs := #[(2, mkTy dMid)] },
            { name := "c1x1_proj",
              op := .neConv 1 1 1 1 .same .dense 6 4 (.fp16 w2) (some b2) .none none 0 "c2",
              inputs := #[2], outputs := #[(3, mkTy dOut)] }
          ]
          outputs := #[3]
        }
      }
      checks := checks.push fun () => do
        -- hOut=3 -> 3 strips ([0,3), [3,6), [6,9)): top, interior, bottom!
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/conv-3x3-dw-1x1-fixed3" convChainProg (.fixed 3) 21
        -- hOut=4 -> 3 strips ([0,4), [4,8), [8,9)): non-dividing tail of height 1!
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/conv-3x3-dw-1x1-fixed4" convChainProg (.fixed 4) 23
        pure ()
    runChecks parallel checks
  ))

  -- 3. Multi-channel skip/residual DAGs & 2-input DAGs under StripMode.fixed
  tasks := tasks.push (fun () => checkOk "v2-strip-dag positive: multi-channel skip/residual & 2-input DAGs under StripMode.fixed on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let d : TensorDims := { c := 4, h := 8, w := 8 }
      let ty := mkTy d
      let w3 := mkF16Bytes (4 * 4 * 9) 31
      let b3 := mkF16Bytes 4 32
      let w1 := mkF16Bytes (4 * 4 * 1) 33
      -- Residual skip around 3x3 conv + 1x1 conv + PE add + NE Act (matching halo intervals via input skip!)
      let resSkipProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "conv3",
              op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w3) (some b3) .relu none 0 "r0",
              inputs := #[0], outputs := #[(1, ty)] },
            { name := "conv1",
              op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 w1) none .none none 0 "r1",
              inputs := #[1], outputs := #[(2, ty)] },
            { name := "res_add", op := .pe (.binary .add false) none, inputs := #[2, 0], outputs := #[(3, ty)] },
            { name := "out_act", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/res-skip-3x3-fixed3" resSkipProg (.fixed 3) 41
        pure ()

      -- 2-input DAG with parallel branches merging via rev=true sub
      let twoInSkipProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty), (1, "y", ty)]
          nodes := #[
            { name := "bx", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
            { name := "by",
              op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 w1) (some b3) .relu none 0 "by",
              inputs := #[1], outputs := #[(3, ty)] },
            { name := "diff", op := .pe (.binary .sub true) none, inputs := #[2, 3], outputs := #[(4, ty)] },
            { name := "fin", op := .pe (.binary .add false) none, inputs := #[4, 0], outputs := #[(5, ty)] }
          ]
          outputs := #[5]
        }
      }
      checks := checks.push fun () => do
        let _ ← checkStripDagEndToEnd s!"{tgt.name}/two-in-dag-fixed3" twoInSkipProg (.fixed 3) 43
        pure ()
    runChecks parallel checks
  ))

  -- 4. StripMode.auto triggering automatic H-strip splitting (L2 > 2 MiB) on multi-channel DAGs
  tasks := tasks.push (fun () => checkOk "v2-strip-dag positive: StripMode.auto triggers H-strip splitting (stripAxis=2, stripCount>1) on multi-channel DAGs" (do
    -- Shape [1, 48, 32, 256]: each intermediate is 48 * 32 * 512 = 786,432 B (768 KiB).
    -- With 3 simultaneously live intermediate branches (2.25 MiB > 2 MiB L2),
    -- Cascade.cascadePass (.auto) automatically selects H-stripping with stripAxis=2, stripCount>1!
    let dAuto : TensorDims := { c := 48, h := 32, w := 256 }
    let tyAuto := mkTy dAuto
    let autoProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", tyAuto)]
        nodes := #[
          { name := "b0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, tyAuto)] },
          { name := "b1", op := .pe (.unary .square) none, inputs := #[0], outputs := #[(2, tyAuto)] },
          { name := "b2", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(3, tyAuto)] },
          { name := "m0", op := .pe (.binary .add false) none, inputs := #[1, 2], outputs := #[(4, tyAuto)] },
          { name := "m1", op := .pe (.binary .add false) none, inputs := #[4, 3], outputs := #[(5, tyAuto)] },
          { name := "out", op := .pe (.binary .add false) none, inputs := #[5, 0], outputs := #[(6, tyAuto)] }
        ]
        outputs := #[6]
      }
    }
    -- Compile & validate via finalizeAneCompile + validateMultiStripDagHwx (checkRun=true verifies every element!)
    let (aneOut, _) ← checkStripDagEndToEnd "h17/auto-48x32x256" autoProg .auto 51 (checkRun := true)
    if aneOut.stripHeight == 0 || aneOut.stripHeight >= dAuto.h then
      throw s!"h17/auto-48x32x256: unexpected stripHeight={aneOut.stripHeight}"
    pure ()
  ))

  -- 5. End-to-end CoreIR -> CoreFuse -> LayoutSelect -> compileAneProgram (StripMode.fixed & StripMode.auto) -> HWX
  tasks := tasks.push (fun () => checkOk "v2-strip-dag positive: CoreIR -> LayoutSelect -> compileAneProgram (StripMode.fixed & StripMode.auto) bit-for-bit vs coreFp16Sem on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let d : TensorDims := { c := 4, h := 7, w := 8 }
      let ty := mkTy d
      let w3 := mkF16Bytes (4 * 4 * 9) 61
      let b3 := mkF16Bytes 4 62
      let gCore : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "w", op := .const (.fp16 w3), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 b3), inputs := #[],
            outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
          { name := "conv", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu, inputs := #[0, 1, 2],
            outputs := #[(3, ty)] },
          { name := "res", op := .elemBinary .add, inputs := #[3, 0], outputs := #[(4, ty)] },
          { name := "act", op := .lut (.lut .relu6), inputs := #[4], outputs := #[(5, ty)] }
        ]
        outputs := #[5]
      }
      checks := checks.push fun () => do
        let _ ← checkStripCoreE2E s!"{tgt.name}/core-e2e-fixed3" gCore (.fixed 3) 67
        pure ()

    -- CoreIR -> StripMode.auto test on H17 (large enough to trigger automatic H-strip)
    let tyBig := mkTy { c := 48, h := 32, w := 256 }
    let gCoreAuto : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", tyBig)]
      nodes := #[
        { name := "b0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, tyBig)] },
        { name := "b1", op := .elemUnary .square, inputs := #[0], outputs := #[(2, tyBig)] },
        { name := "b2", op := .lut .relu, inputs := #[0], outputs := #[(3, tyBig)] },
        { name := "m0", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(4, tyBig)] },
        { name := "m1", op := .elemBinary .add, inputs := #[4, 3], outputs := #[(5, tyBig)] },
        { name := "out", op := .elemBinary .add, inputs := #[5, 0], outputs := #[(6, tyBig)] }
      ]
      outputs := #[6]
    }
    checks := checks.push fun () => do
      let _ ← checkStripCoreE2E "h17/core-e2e-auto" gCoreAuto .auto 71 (checkRun := false)
      pure ()
    runChecks parallel checks
  ))

  -- 6. Negative tamper tests on `validateMultiStripDagHwx`
  tasks := tasks.push (fun () => checkOk "v2-strip-dag negative: validateMultiStripDagHwx rejects corrupted strip padding, input/output strip offsets, non-output targeting outputSurf, and strip metadata mismatch" (do
    let d : TensorDims := { c := 4, h := 9, w := 8 }
    let ty := mkTy d
    let w3 := mkF16Bytes (4 * 4 * 9) 81
    let b3 := mkF16Bytes 4 82
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "conv0",
            op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w3) (some b3) .relu none 0 "c0",
            inputs := #[0], outputs := #[(1, ty)] },
          { name := "pe_out", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    -- hOut=3 -> 3 strips (s=0,1,2), 2 nodes/strip -> 6 tasks (strip 0: tasks 0,1; strip 1: tasks 2,3; strip 2: tasks 4,5)
    let (aneOut, cm) ← compileAneProgram prog (.fixed 3) true

    -- (a) Corrupted 3x3 strip `pt` padding on interior strip 1 (task 2: flip padTop from 0 to 1, bits [27:22])
    let convCfgOff ← findRegFileOffsetAt cm.hwx cm.info 2 regConvCfg
    let origConvCfg ← readU32LE cm.hwx convCfgOff
    let badPtWord := origConvCfg ||| ((1 : UInt32) <<< 22) -- pt[27:22] in convCfgLayout
    let badPtHwx ← putU32LE cm.hwx convCfgOff badPtWord
    expectStripRejectedWith "corrupted interior strip padTop" "convCfg"
      prog aneOut badPtHwx cm.info

    -- (b) Corrupted 3x3 strip `pt` padding on top strip 0 (task 0: flip padTop from 1 to 0, bits [27:22])
    let convCfgOff0 ← findRegFileOffsetAt cm.hwx cm.info 0 regConvCfg
    let origConvCfg0 ← readU32LE cm.hwx convCfgOff0
    let badPtWord0 := origConvCfg0 &&& (~~~((0x3f : UInt32) <<< 22))
    let badPtHwx0 ← putU32LE cm.hwx convCfgOff0 badPtWord0
    expectStripRejectedWith "corrupted top strip padTop" "convCfg"
      prog aneOut badPtHwx0 cm.info

    -- (c) Corrupted input strip base offset on strip 1 (task 2: shift regSrc1BaseLo by +64)
    let src1Off ← findRegFileOffsetAt cm.hwx cm.info 2 regSrc1BaseLo
    let origSrc1 ← readU32LE cm.hwx src1Off
    let badSrc1Hwx ← putU32LE cm.hwx src1Off (origSrc1 + 64)
    expectStripRejectedWith "corrupted input strip base offset" "source port region mismatch"
      prog aneOut badSrc1Hwx cm.info

    -- (d) Corrupted output strip base offset on strip 1 (task 3: shift regResBaseLo by +64)
    let res1Off ← findRegFileOffsetAt cm.hwx cm.info 3 regResBaseLo
    let origRes1 ← readU32LE cm.hwx res1Off
    let badRes1Hwx ← putU32LE cm.hwx res1Off (origRes1 + 64)
    expectStripRejectedWith "corrupted output strip base offset" "wrong output surface region"
      prog aneOut badRes1Hwx cm.info

    -- (e) Non-output node targeting `.outputSurf` (DRAM-placed prog: retarget strip 1 task 2's
    --     BAR 3 scratch result BAR record header + base to output surface BAR slot -> decodes as `.outputSurf`!)
    let progDram : AneProgram := { prog with defaultPlacement := .dram }
    let (aneOutDram, cmDram) ← compileAneProgram progDram (.fixed 3) true
    let t2ResLoOff ← findRegFileOffsetAt cmDram.hwx cmDram.info 2 regResBaseLo
    let t3ResLoOff ← findRegFileOffsetAt cmDram.hwx cmDram.info 3 regResBaseLo
    let t3BarHdr ← readU32LE cmDram.hwx (t3ResLoOff - 4)
    let badNonOutHwx ← putU32LE cmDram.hwx (t2ResLoOff - 4) t3BarHdr
    let badNonOutHwx ← putU32LE badNonOutHwx t2ResLoOff 0
    expectStripRejectedWith "non-output node targeting outputSurf" "non-output node writes to output surface"
      progDram aneOutDram badNonOutHwx cmDram.info

    -- (f) Mismatched stripCount / stripAxis metadata in `aneOut`
    expectStripRejectedWith "bad stripAxis=3" "stripAxis"
      prog { aneOut with stripAxis := 3 } cm.hwx cm.info
    expectStripRejectedWith "bad stripCount=2" "stripCount"
      prog { aneOut with stripCount := 2 } cm.hwx cm.info

    -- (g) Corrupted strip output height (task 3 `regHin`/`regHout`: bump H by 1)
    let hinOff3 ← findRegFileOffsetAt cm.hwx cm.info 3 regHin
    let houtOff3 ← findRegFileOffsetAt cm.hwx cm.info 3 regHout
    let origHin3 ← readU32LE cm.hwx hinOff3
    let origHout3 ← readU32LE cm.hwx houtOff3
    let badHeightHwx ← putU32LE cm.hwx hinOff3 (origHin3 + 1)
    let badHeightHwx ← putU32LE badHeightHwx houtOff3 (origHout3 + 1)
    expectStripRejectedWith "corrupted strip output height" "dims"
      prog aneOut badHeightHwx cm.info
  ))

  -- 7. Positive 2D (W x H) strip cascade E2E tests (3x3 dense + 3x3 dw + 1x1 & PE/skip/NE-Act) on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-2d-strip-dag positive: multi-channel 2D (W x H) strip cascades (conv3x3+dw+1x1 & residual skip) bit-for-bit vs multiDagAneSem on H16 & H17" (do
    let check2D (label : String) (aneIn : AneProgram) (wStep hOut seed : Nat) :
        Except String (AneProgram × CompiledMachineProgram) := do
      let (hFull, wFull, radii, maxTasks) ← Vane.Backend.Cascade.checkHStripEligible aneIn
      let aneCasc ← Vane.Backend.Cascade.unroll2DStripCascade aneIn hFull wFull radii maxTasks wStep hOut
      let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
      if mp.scratchBytes != 0 then
        throw s!"{label}: expected 0 B scratch, got {mp.scratchBytes} B"
      let cm ← syncAndEmit mp
      let (aneOut, cm) ← finalizeAneCompile aneIn aneCasc cm
      if aneOut.stripAxis != 2 || aneOut.stripWidth != wStep || aneOut.stripHeight != hOut then
        throw s!"{label}: unexpected strip metadata axis={aneOut.stripAxis} w={aneOut.stripWidth} h={aneOut.stripHeight}"
      validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true
      if h : MultiDagAneProgram aneIn then
        if hOut : (multiDagAneOuts aneIn h).size = 1 then
          let oi : Fin (multiDagAneOuts aneIn h).size := ⟨0, by omega⟩
          let xs := mkDagInputs aneIn h seed
          let inSurfs := multiDagAneHwxInputSurfaces aneIn h xs
          let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
          if outSurfs.size != 1 then
            throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
          let y := outSurfs[0]!
          let d := (multiDagAneOuts aneIn h)[oi].dims
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let got := elem d y ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
                  let want := some (multiDagAneSem aneIn h xs oi ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩)
                  if got != want then
                    throw s!"{label}: runProgram mismatch at (c={ch}, r={r}, w={col}): got={repr got}, want={repr want}"
          let inBytes := inSurfs.map bytesOfSurface
          let outBytesArr ← Machine.runBytes cm.hwx inBytes
          if outBytesArr.size != 1 then
            throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
          let wantBytes := expectedDagBytes aneIn h (by omega) xs
          if outBytesArr[0]! != wantBytes then
            throw s!"{label}: Machine.runBytes mismatch vs multiDagAneSem"
          pure (aneOut, cm)
        else
          throw s!"{label}: expected 1 output in MultiDagAneProgram, got {(multiDagAneOuts aneIn h).size}"
      else
        throw s!"{label}: input aneIn does not satisfy MultiDagAneProgram"
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let dIn : TensorDims := { c := 4, h := 9, w := 80 }
      let dMid : TensorDims := { c := 6, h := 9, w := 80 }
      let dOut : TensorDims := { c := 4, h := 9, w := 80 }
      let w0 := mkF16Bytes (6 * 4 * 9) 91
      let b0 := mkF16Bytes 6 92
      let w1 := mkF16Bytes (6 * 1 * 9) 93
      let b1 := mkF16Bytes 6 94
      let w2 := mkF16Bytes (4 * 6 * 1) 95
      let b2 := mkF16Bytes 4 96
      let conv2dProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", mkTy dIn)]
          nodes := #[
            { name := "c3x3_dense",
              op := .neConv 3 3 1 1 .same .dense 4 6 (.fp16 w0) (some b0) .relu none 0 "c0",
              inputs := #[0], outputs := #[(1, mkTy dMid)] },
            { name := "c3x3_dw",
              op := .neConv 3 3 1 1 .same .depthwise 6 6 (.fp16 w1) (some b1) (.lut .relu6) none 0 "c1",
              inputs := #[1], outputs := #[(2, mkTy dMid)] },
            { name := "c1x1_proj",
              op := .neConv 1 1 1 1 .same .dense 6 4 (.fp16 w2) (some b2) .none none 0 "c2",
              inputs := #[2], outputs := #[(3, mkTy dOut)] }
          ]
          outputs := #[3]
        }
      }
      checks := checks.push fun () => do
        let (aneOut, cm) ← check2D s!"{tgt.name}/2d-conv-w64-h4" conv2dProg 64 4 101
        if aneOut.stripCount != 6 || cm.verifySummary.total != 18 then
          throw s!"{tgt.name}/2d-conv-w64-h4: expected stripCount=6 total=18, got {aneOut.stripCount}/{cm.verifySummary.total}"
        -- 3-column interior-column test (both leftCrop > 0 and right halo) + 1px odd right-tail test
        let mkConvW (w : Nat) : AneProgram := {
          graph := {
            target := tgt
            inputs := #[(0, "x", mkTy { c := 4, h := 5, w := w })]
            nodes := #[
              { name := "c3x3_dense",
                op := .neConv 3 3 1 1 .same .dense 4 6 (.fp16 w0) (some b0) .relu none 0 "c0",
                inputs := #[0], outputs := #[(1, mkTy { c := 6, h := 5, w := w })] },
              { name := "c1x1_proj",
                op := .neConv 1 1 1 1 .valid .dense 6 4 (.fp16 w2) (some b2) .none none 0 "c2",
                inputs := #[1], outputs := #[(2, mkTy { c := 4, h := 5, w := w })] }
            ]
            outputs := #[2]
          }
        }
        let (ane3c, cm3c) ← check2D s!"{tgt.name}/2d-conv-3col-w144" (mkConvW 144) 64 3 102
        if ane3c.stripCount != 6 || cm3c.verifySummary.total != 12 then
          throw s!"{tgt.name}/2d-conv-3col-w144: expected stripCount=6 total=12, got {ane3c.stripCount}/{cm3c.verifySummary.total}"
        let (ane1px, cm1px) ← check2D s!"{tgt.name}/2d-conv-1px-tail-w65" (mkConvW 65) 64 3 103
        if ane1px.stripCount != 4 || cm1px.verifySummary.total != 8 then
          throw s!"{tgt.name}/2d-conv-1px-tail-w65: expected stripCount=4 total=8, got {ane1px.stripCount}/{cm1px.verifySummary.total}"
        pure ()

      -- Residual skip + PE + NE Act + 1x1 output under 2D strip (non-dividing W=80, H=7)
      let dSkip : TensorDims := { c := 4, h := 7, w := 80 }
      let tySkip := mkTy dSkip
      let w3s := mkF16Bytes (4 * 4 * 9) 103
      let b3s := mkF16Bytes 4 104
      let w1s := mkF16Bytes (4 * 4 * 1) 105
      let skip2dProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", tySkip)]
          nodes := #[
            { name := "c3",
              op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w3s) (some b3s) .relu none 0 "s0",
              inputs := #[0], outputs := #[(1, tySkip)] },
            { name := "pe_abs", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, tySkip)] },
            { name := "res_add", op := .pe (.binary .add false) none, inputs := #[2, 0], outputs := #[(3, tySkip)] },
            { name := "out_1x1",
              op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 w1s) (some b3s) (.lut .relu6) none 0 "s3",
              inputs := #[3], outputs := #[(4, tySkip)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do
        let (aneOut, cm) ← check2D s!"{tgt.name}/2d-skip-w64-h3" skip2dProg 64 3 107
        if aneOut.stripCount != 6 || cm.verifySummary.total != 24 then
          throw s!"{tgt.name}/2d-skip-w64-h3: expected stripCount=6 total=24, got {aneOut.stripCount}/{cm.verifySummary.total}"
        pure ()
    runChecks parallel checks
  ))

  -- 8. Positive: StripMode.auto automatically selects 0-scratch 2D strip cascade on 1080p camera-denoise topology
  tasks := tasks.push (fun () => checkOk "v2-2d-strip-dag positive: StripMode.auto selects 0 B scratch 2D strip cascade on 1080p (540x960) 6-layer denoise CNN (H16 & H17)" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    let dIn : TensorDims := { c := 4, h := 540, w := 960 }
    let dMid : TensorDims := { c := 32, h := 540, w := 960 }
    let dOut : TensorDims := { c := 16, h := 540, w := 960 }
    let w0 := mkF16Bytes (32 * 4 * 1) 111
    let wDw := mkF16Bytes (32 * 1 * 9) 112
    let w1x1 := mkF16Bytes (32 * 32 * 1) 113
    let w3x3 := mkF16Bytes (32 * 32 * 9) 114
    let wOut := mkF16Bytes (16 * 32 * 1) 115
    let bMid := mkF16Bytes 32 116
    let bOut := mkF16Bytes 16 117
    for tgt in #[Target.h16, Target.h17] do
      let denoise1080 : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", mkTy dIn)]
          nodes := #[
            { name := "c0", op := .neConv 1 1 1 1 .same .dense 4 32 (.fp16 w0) (some bMid) .relu none 0 "c0",
              inputs := #[0], outputs := #[(1, mkTy dMid)] },
            { name := "c1", op := .neConv 3 3 1 1 .same .depthwise 32 32 (.fp16 wDw) (some bMid) .relu none 0 "c1",
              inputs := #[1], outputs := #[(2, mkTy dMid)] },
            { name := "c2", op := .neConv 1 1 1 1 .same .dense 32 32 (.fp16 w1x1) (some bMid) .relu none 0 "c2",
              inputs := #[2], outputs := #[(3, mkTy dMid)] },
            { name := "c3", op := .neConv 3 3 1 1 .same .dense 32 32 (.fp16 w3x3) (some bMid) .relu none 0 "c3",
              inputs := #[3], outputs := #[(4, mkTy dMid)] },
            { name := "c4", op := .neConv 3 3 1 1 .same .depthwise 32 32 (.fp16 wDw) (some bMid) .relu none 0 "c4",
              inputs := #[4], outputs := #[(5, mkTy dMid)] },
            { name := "c5", op := .neConv 1 1 1 1 .same .dense 32 16 (.fp16 wOut) (some bOut) .none none 0 "c5",
              inputs := #[5], outputs := #[(6, mkTy dOut)] }
          ]
          outputs := #[6]
        }
      }
      checks := checks.push fun () => do
        let (aneOut, cm) ← compileAneProgram denoise1080 .auto true
        if aneOut.stripAxis != 2 || aneOut.stripWidth == 0 || aneOut.stripCount <= 1 then
          throw s!"{tgt.name}/1080p-auto: expected 2D strip (axis=2, stripWidth>0, stripCount>1), got axis={aneOut.stripAxis} w={aneOut.stripWidth} count={aneOut.stripCount}"
        if cm.machine.scratchBytes != 0 then
          throw s!"{tgt.name}/1080p-auto: expected 0 B scratch, got {cm.machine.scratchBytes} B"
        if cm.verifySummary.total != aneOut.stripCount * 6 || cm.verifySummary.total > 255 then
          throw s!"{tgt.name}/1080p-auto: unexpected total tasks {cm.verifySummary.total} (stripCount={aneOut.stripCount})"
        validateMultiStripDagHwx denoise1080 aneOut cm.hwx cm.info true
        pure ()
    runChecks parallel checks
  ))

  -- 9. Negative tamper tests: 2D verifier bounds (row bleed, plane bleed, Win>sfw, cropped L2 readEnd) & Validate2DStripDag
  tasks := tasks.push (fun () => checkOk "v2-2d-strip-dag negative: verifier rejects 2D row/plane bleed, Win>sfw, and cropped L2 overrun; validator rejects tampered 2D offsets and stripWidth" (do
    let dIn : TensorDims := { c := 4, h := 9, w := 80 }
    let dMid : TensorDims := { c := 6, h := 9, w := 80 }
    let dOut : TensorDims := { c := 4, h := 9, w := 80 }
    let w0 := mkF16Bytes (6 * 4 * 9) 121
    let b0 := mkF16Bytes 6 122
    let w1 := mkF16Bytes (6 * 1 * 9) 123
    let b1 := mkF16Bytes 6 124
    let w2 := mkF16Bytes (4 * 6 * 1) 125
    let b2 := mkF16Bytes 4 126
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", mkTy dIn)]
        nodes := #[
          { name := "c0", op := .neConv 3 3 1 1 .same .dense 4 6 (.fp16 w0) (some b0) .relu none 0 "c0",
            inputs := #[0], outputs := #[(1, mkTy dMid)] },
          { name := "c1", op := .neConv 3 3 1 1 .same .depthwise 6 6 (.fp16 w1) (some b1) .relu none 0 "c1",
            inputs := #[1], outputs := #[(2, mkTy dMid)] },
          { name := "c2", op := .neConv 1 1 1 1 .same .dense 6 4 (.fp16 w2) (some b2) .none none 0 "c2",
            inputs := #[2], outputs := #[(3, mkTy dOut)] }
        ]
        outputs := #[3]
      }
    }
    -- wStep=64, hOut=4 -> 2 cols x 3 strips = 6 tiles x 3 nodes = 18 tasks.
    -- Col 0 strip 0: tasks 0,1,2 (output w=64, colOff=0, rowStride=192, planeStride=9*192=1728).
    -- Col 1 strip 0: tasks 9,10,11 (task 11 is cropped 1x1 L2 read at colOff=32, output w=16 at colOff=64).
    let (hFull, wFull, radii, maxTasks) ← Vane.Backend.Cascade.checkHStripEligible prog
    let aneCasc ← Vane.Backend.Cascade.unroll2DStripCascade prog hFull wFull radii maxTasks 64 4
    let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
    let cm ← syncAndEmit mp
    let (aneOut, cm) ← finalizeAneCompile prog aneCasc cm

    let expectVerifyErr (label wantSubstr : String) (badHwx : ByteArray) : Except String Unit := do
      let badInfo ← validateHwx badHwx
      match verifyHwxTasks badHwx badInfo (requireKnownTask := true) with
      | .ok _ => throw s!"{label}: expected verifyHwxTasks rejection containing '{wantSubstr}', got .ok"
      | .error msg =>
        if (msg.splitOn wantSubstr).length <= 1 then
          throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
        else pure ()

    -- (a) Verifier: 2D row bleed on task 2 (w=64 -> rowBytes=128, rowStride=192; shift resBaseLo +128 -> 128+128=256 > 192)
    let t2ResLoOff ← findRegFileOffsetAt cm.hwx cm.info 2 regResBaseLo
    let origT2ResLo ← readU32LE cm.hwx t2ResLoOff
    let badRowBleedHwx ← putU32LE cm.hwx t2ResLoOff (origT2ResLo + 128)
    expectVerifyErr "2D surface row bleed" "row bleed" badRowBleedHwx

    -- (b) Verifier: 2D plane bleed on task 2 (shrink planeStride to 4*192=768 and shift resBaseLo +192 -> 192+3*192+128=896 > 768)
    let t2PlaneOff ← findRegFileOffsetAt cm.hwx cm.info 2 regResDmaPlaneStride
    let badPlaneHwx ← putU32LE cm.hwx t2PlaneOff (4 * 192)
    let badPlaneHwx ← putU32LE badPlaneHwx t2ResLoOff (origT2ResLo + 192)
    expectVerifyErr "2D surface plane bleed" "plane bleed" badPlaneHwx

    -- (c) Verifier: Win > surface width on task 0 (sfw=80; bump Win to 81)
    let t0WinOff ← findRegFileOffsetAt cm.hwx cm.info 0 regWin
    let badWinHwx ← putU32LE cm.hwx t0WinOff 81
    expectVerifyErr "Win > surface width" "exceeds bound input surface width" badWinHwx

    -- (d) Verifier: cropped L2 readEnd overrun on task 11 (col 1 strip 0 final 1x1 task:
    --     bump src1Base by +64 past producer hi; shift task 11 resStage base out of the way so S5 catches readEnd > a.hi)
    let t11Src1Off ← findRegFileOffsetAt cm.hwx cm.info 11 regSrc1Base
    let origT11Src1 ← readU32LE cm.hwx t11Src1Off
    let t11ResStageOff ← findRegFileOffsetAt cm.hwx cm.info 11 regResBase
    let origT11ResStage ← readU32LE cm.hwx t11ResStageOff
    let badL2OverrunHwx ← putU32LE cm.hwx t11Src1Off (origT11Src1 + 64)
    let badL2OverrunHwx ← putU32LE badL2OverrunHwx t11ResStageOff (origT11ResStage + 256)
    expectVerifyErr "cropped L2 readEnd overrun" "S5 L2 integrity" badL2OverrunHwx

    let expect2DRejectedWith (label wantSubstr : String)
        (aneIn' aneOut' : AneProgram) (hwx' : ByteArray) (info' : HwxInfo) : Except String Unit :=
      match validateMultiStripDagHwx aneIn' aneOut' hwx' info' true with
      | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
      | .error msg =>
        if (msg.splitOn wantSubstr).length <= 1 then
          throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
        else
          pure ()

    -- (e) Validator: tampered 2D output column offset on task 11 (shift resBaseLo from +128 to 0 — still valid in-bounds DMA!)
    let t11ResLoOff ← findRegFileOffsetAt cm.hwx cm.info 11 regResBaseLo
    let origT11ResLo ← readU32LE cm.hwx t11ResLoOff
    let badColOutHwx ← putU32LE cm.hwx t11ResLoOff (origT11ResLo - 128)
    let badColOutInfo ← validateHwx badColOutHwx
    let _ ← verifyHwxTasks badColOutHwx badColOutInfo (requireKnownTask := true)
    expect2DRejectedWith "tampered 2D output col offset" "does not match 2D output tile"
      prog aneOut badColOutHwx badColOutInfo

    -- (f) Validator: tampered cropped L2 src1Base on task 11 (shift src1Base from +64 down to 0 — still valid L2!)
    let badCropSrcHwx ← putU32LE cm.hwx t11Src1Off (origT11Src1 - 64)
    let badCropSrcInfo ← validateHwx badCropSrcHwx
    let _ ← verifyHwxTasks badCropSrcHwx badCropSrcInfo (requireKnownTask := true)
    expect2DRejectedWith "tampered cropped L2 src1Base" "source port region mismatch"
      prog aneOut badCropSrcHwx badCropSrcInfo

    -- (g) Validator: bad stripWidth metadata (non-32-aligned and mismatched stripCount)
    expect2DRejectedWith "unaligned stripWidth=48" "stripWidth"
      prog { aneOut with stripWidth := 48 } cm.hwx cm.info
    expect2DRejectedWith "mismatched stripWidth=32" "stripCount"
      prog { aneOut with stripWidth := 32 } cm.hwx cm.info
  ))

  -- 10. Multi-scale H-strip bit-exact end-to-end tests:
  --     (a) Encoder stage: conv2x2 s=2 valid + ResBlock (conv3x3->conv1x1->pe_add with internal L2 row crop)
  --     (b) 2-input Decoder stage: phase_conv1x1 (hx=2,vy=2) + pe_add(skip, up) + conv3x3->pe_add + output phase_conv1x1 (hx=2,vy=2)
  tasks := tasks.push (fun () => checkOk "v2-strip-dag: multi-scale H-strip encoder (conv2x2 s=2 + L2-cropped residual skip) bit-exact vs multiDagAneSem" (do
    let mkDimTy (d : TensorDims) : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }
    let dIn : TensorDims := { c := 4, h := 16, w := 16 }
    let dMid : TensorDims := { c := 8, h := 8, w := 8 }
    let wDown := mkF16Bytes (8 * 4 * 4) 201
    let bDown := mkF16Bytes 8 202
    let wC3a := mkF16Bytes (8 * 8 * 9) 203
    let bC3a := mkF16Bytes 8 204
    let wC1a := mkF16Bytes (8 * 8 * 1) 205
    let bC1a := mkF16Bytes 8 206
    let wC3b := mkF16Bytes (8 * 8 * 9) 207
    let bC3b := mkF16Bytes 8 208
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", mkDimTy dIn)]
        nodes := #[
          { name := "down", op := .neConv 2 2 2 2 .valid .dense 4 8 (.fp16 wDown) (some bDown) .relu none 0 "down" 1 1 false,
            inputs := #[0], outputs := #[(1, mkDimTy dMid)] },
          { name := "c3a", op := .neConv 3 3 1 1 .same .dense 8 8 (.fp16 wC3a) (some bC3a) .relu none 0 "c3a" 1 1 false,
            inputs := #[1], outputs := #[(2, mkDimTy dMid)] },
          { name := "c1a", op := .neConv 1 1 1 1 .same .dense 8 8 (.fp16 wC1a) (some bC1a) .none none 0 "c1a" 1 1 false,
            inputs := #[2], outputs := #[(3, mkDimTy dMid)] },
          { name := "add1", op := .pe (.binary .add false) none,
            inputs := #[3, 1], outputs := #[(4, mkDimTy dMid)] },
          { name := "c3b", op := .neConv 3 3 1 1 .same .dense 8 8 (.fp16 wC3b) (some bC3b) .relu none 0 "c3b" 1 1 false,
            inputs := #[4], outputs := #[(5, mkDimTy dMid)] },
          { name := "add2", op := .pe (.binary .add false) none,
            inputs := #[5, 4], outputs := #[(6, mkDimTy dMid)] }
        ]
        outputs := #[6]
      }
    }
    let (aneOut, cm) ← checkStripDagEndToEnd "multiscale-enc" prog (.fixed 3) 41 true
    if cm.machine.scratchBytes != 0 then
      throw s!"multiscale-enc: expected 0B scratch, got {cm.machine.scratchBytes}B"
    if aneOut.stripCount != 3 then
      throw s!"multiscale-enc: expected 3 strips for H=8, hOut=3, got {aneOut.stripCount}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v2-strip-dag: 2-input multi-scale H-strip decoder (internal & output phase_conv1x1 + L2-cropped skip) bit-exact vs multiDagAneSem" (do
    let mkDimTy (d : TensorDims) : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }
    let dLow : TensorDims := { c := 4, h := 4, w := 8 }
    let dSkip : TensorDims := { c := 8, h := 8, w := 16 }
    let dOut : TensorDims := { c := 4, h := 16, w := 32 }
    let wUp1 := mkF16Bytes (8 * 4 * 4) 211
    let bUp1 := mkF16Bytes (8 * 4) 212
    let wC3 := mkF16Bytes (8 * 8 * 9) 213
    let bC3 := mkF16Bytes 8 214
    let wUp2 := mkF16Bytes (4 * 4 * 8) 215
    let bUp2 := mkF16Bytes (4 * 4) 216
    let prog : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "p11", mkDimTy dLow), (1, "p2", mkDimTy dSkip)]
        nodes := #[
          { name := "up1", op := .neConv 1 1 1 1 .same .dense 4 8 (.fp16 wUp1) (some bUp1) .none none 0 "up1" 2 2 false,
            inputs := #[0], outputs := #[(2, mkDimTy dSkip)] },
          { name := "fuse", op := .pe (.binary .add false) none,
            inputs := #[1, 2], outputs := #[(3, mkDimTy dSkip)] },
          { name := "c3", op := .neConv 3 3 1 1 .same .dense 8 8 (.fp16 wC3) (some bC3) .relu none 0 "c3" 1 1 false,
            inputs := #[3], outputs := #[(4, mkDimTy dSkip)] },
          { name := "res", op := .pe (.binary .add false) none,
            inputs := #[4, 3], outputs := #[(5, mkDimTy dSkip)] },
          { name := "up_out", op := .neConv 1 1 1 1 .same .dense 8 4 (.fp16 wUp2) (some bUp2) .none none 0 "up_out" 2 2 false,
            inputs := #[5], outputs := #[(6, mkDimTy dOut)] }
        ]
        outputs := #[6]
      }
    }
    let (aneOut, cm) ← checkStripDagEndToEnd "multiscale-dec" prog (.fixed 6) 53 true
    if cm.machine.scratchBytes != 0 then
      throw s!"multiscale-dec: expected 0B scratch, got {cm.machine.scratchBytes}B"
    if aneOut.stripCount != 3 then
      throw s!"multiscale-dec: expected 3 strips for H=16, hOut=6, got {aneOut.stripCount}"
    pure ()
  ))

  runTasks parallel tasks

end BackendStripDagTests
