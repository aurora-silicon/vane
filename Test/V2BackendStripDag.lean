module

public import Test.Harness
public import Vane.IR.Ops
public import Vane.IR.Graph
public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Passes.DCE
public import Vane.IR.Passes.ViewSimplify
public import Vane.IR.Passes.CoreFuse
public import Vane.Ane.Types
public import Vane.Verify
public import Vane.Backend.LayoutSelect
public import Vane.Backend.ValidateDag
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.SyncAndEmit
public import Vane.Spec.Machine
public import Vane.Spec.DagAneDesc
public import Vane.Spec.CoreFp16Sem
public import Vane.Spec.FrozenStripE2E

@[expose] public section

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
against `dagAneSem` / `coreFp16Sem` across every channel and row, plus negative tamper
tests on `validateStripDagHwx`.
-/

namespace V2BackendStripDagTests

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

private def mkDagInputs (aneIn : AneProgram) (h : DagAneProgram aneIn) (seed : Nat) :
    DagAneInputs aneIn h :=
  fun i => mkU16Tensor (dagAneDesc aneIn h).inputs[i].dims (seed + i.val * 11)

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

private def expectedDagBytes (aneIn : AneProgram) (h : DagAneProgram aneIn)
    (xs : DagAneInputs aneIn h) : ByteArray :=
  let d := dagAneOutDims aneIn h
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (dagAneSem aneIn h xs ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

/-- Compile `aneIn` with `stripMode`, assert `stripAxis = 2`, `stripCount > 1`,
    `total = stripCount * nodes.size`, and cross-check both `Machine.runProgram` and
    `Machine.runBytes` bit-for-bit against `dagAneSem` across all channels and rows. -/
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
  -- Explicitly re-run validateStripDagHwx as a sanity check
  validateStripDagHwx aneIn aneOut cm.hwx cm.info
  if h : DagAneProgram aneIn then
    if checkRun then
      let xs := mkDagInputs aneIn h seed
      let inSurfs := dagAneInputSurfaces aneIn h xs
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let y := outSurfs[0]!
      let d := dagAneOutDims aneIn h
      for ch in [:d.c] do
        for r in [:d.h] do
          for col in [:d.w] do
            if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
              let got := elem d y ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
              let want := some (dagAneSem aneIn h xs ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩)
              if got != want then
                throw s!"{label}: runProgram mismatch at (c={ch}, r={r}, w={col}): got={repr got}, want={repr want}"
      let inBytes := inSurfs.map bytesOfSurface
      let outBytesArr ← Machine.runBytes cm.hwx inBytes
      if outBytesArr.size != 1 then
        throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
      let wantBytes := expectedDagBytes aneIn h xs
      if outBytesArr[0]! != wantBytes then
        throw s!"{label}: Machine.runBytes mismatch vs dagAneSem (got {outBytesArr[0]!.size}B, want {wantBytes.size}B)"
    pure (aneOut, cm)
  else
    throw s!"{label}: input aneIn does not satisfy DagAneProgram"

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
  if hCore : CoreDagGraph g2 then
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
      let some inSurfs := coreInputSurfaces g2 hCore env
        | throw s!"{label}: coreInputSurfaces failed"
      let outSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if outSurfs.size != 1 then
        throw s!"{label}: Machine.runProgram returned {outSurfs.size} surfaces, expected 1"
      let yHwx := outSurfs[0]!
      let d := coreDagOutDims g2 hCore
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
    throw s!"{label}: post-pass graph g2 does not satisfy CoreDagGraph"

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
  match validateStripDagHwx aneIn aneOut hwx info with
  | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
  | .error msg =>
    if (msg.splitOn wantSubstr).length <= 1 then
      throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

def runV2BackendStripDagTests (parallel : Bool := true) : IO (Array TestResult) := do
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
    -- Compile & validate via finalizeAneCompile + validateStripDagHwx (checkRun=true verifies every element!)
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

  -- 6. Negative tamper tests on `validateStripDagHwx`
  tasks := tasks.push (fun () => checkOk "v2-strip-dag negative: validateStripDagHwx rejects corrupted strip padding, input/output strip offsets, non-output targeting outputSurf, and strip metadata mismatch" (do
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
    expectStripRejectedWith "corrupted output strip base offset" "does not match output strip"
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

  runTasks parallel tasks

end V2BackendStripDagTests
