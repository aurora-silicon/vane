module

public import Test.Harness
import Vane.Backend.LayoutSelect
import Vane.IR.Pipeline
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Target 4 Tests — End-to-End CoreIR → CoreFuse → LayoutSelect → compileAneProgram → HWX
-/

namespace CoreToHwxTests

/-- Edge-value fp16 palette covering ±0, ±subnormals, normals, ±Inf, and ±NaN payloads. -/
private def edgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x0002, 0x8002, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0xfc01,
  0x7e00, 0xfe00, 0x7fff, 0xffff
]

private def mkTy (c h w : Nat) (dt : DType := .fp16) : TensorType :=
  { shape := #[1, c, h, w], dtype := dt }

private def mkTensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % edgePalette.size
    edgePalette.getD idx 0x3c00

private def mkCoreEnv (g : SSAGraph CoreOp) (seed : Nat) : Except String (Env UInt16) := do
  let mut env : Env UInt16 := Env.empty
  for h : i in [:g.inputs.size] do
    let (vid, _, ty) := g.inputs[i]
    let some d := parseDims4D? ty.shape
      | throw s!"mkCoreEnv: input %{vid} does not have positive 4D shape {ty.shape.toList}"
    let t := mkTensor d (seed + i * 17)
    env := Env.set env vid (tensorToTensorVal d t)
  pure env

private def checkContains (label msg wantSubstr : String) : Except String Unit :=
  if (msg.splitOn wantSubstr).length <= 1 then
    throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
  else
    pure ()

private def expectValidateRejected (label wantSubstr : String)
    (g : SSAGraph CoreOp) (ane : AneProgram) : Except String Unit :=
  match validateCoreToAne g ane with
  | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
  | .error msg => checkContains label msg wantSubstr

/-- Full Target 4 end-to-end check on `g0`:
    1. `validateGraph g0`
    2. `g2 := viewSimplify (dce g0) fuel`
    3. Assert `MultiCoreDagGraph g2` (with 1 output)
    4. `lowerCoreToAne g2 opts = .ok aneProg`
    5. `compileAneProgram aneProg .off true = .ok (_, cm)` with `total == nodes.size`
    6. Cross-check `evalGraphOutputs coreFp16Sem g0 env` bit-for-bit against BOTH
       `Machine.runProgram cm.hwx cm.info inSurfs` AND `Machine.runBytes cm.hwx inBytes`! -/
private def checkE2E (label : String) (g0 : SSAGraph CoreOp) (seed : Nat)
    (opts : LayoutSelectOptions := {}) (fuel : Nat := 0) :
    Except String CompiledMachineProgram := do
  validateGraph g0
  let g2 := viewSimplify (dce g0) fuel
  if hCore : MultiCoreDagGraph g2 then
    if hOut : (multiCoreDagOuts g2 hCore).size = 1 then
      let aneProg ← lowerCoreToAne g2 opts
      let (_, cm) ← compileAneProgram aneProg .off true
      if cm.verifySummary.total != aneProg.graph.nodes.size then
        throw s!"{label}: expected total={aneProg.graph.nodes.size}, got {cm.verifySummary.total}"
      let env ← mkCoreEnv g0 seed
      let some [yCore] := evalGraphOutputs coreFp16Sem g0 env
        | throw s!"{label}: evalGraphOutputs coreFp16Sem g0 failed"
      let some inSurfs := multiCoreHwxInputSurfaces g2 hCore env
        | throw s!"{label}: multiCoreHwxInputSurfaces g2 failed"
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
        -- Also verify raw byte execution (`Machine.runBytes`) matches `surfaceOf d yCore`!
        let inBytes := inSurfs.map bytesOfSurface
        let outBytesArr ← Machine.runBytes cm.hwx inBytes
        if outBytesArr.size != 1 then
          throw s!"{label}: Machine.runBytes returned {outBytesArr.size} buffers, expected 1"
        let wantBytes := bytesOfSurface (surfaceOf d (tensorValToTensor d yCore hsh))
        if outBytesArr[0]! != wantBytes then
          throw s!"{label}: Machine.runBytes mismatch vs coreFp16Sem (got {outBytesArr[0]!.size}B, want {wantBytes.size}B)"
        pure cm
      else
        throw s!"{label}: yCore shape {yCore.shape} != [1, {d.c}, {d.h}, {d.w}]"
    else
      throw s!"{label}: expected 1 output in MultiCoreDagGraph, got {(multiCoreDagOuts g2 hCore).size}"
  else
    throw s!"{label}: post-pass graph g2 does not satisfy MultiCoreDagGraph"

public def runCoreToHwxTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Full L1b pipeline (dce + viewSimplify + fuseSiluCore + lowerCoreToAne + compileAneProgram)
  --    with dead nodes, redundant transpose pair, identity reshape, identity slice on BOTH H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: dead nodes + transpose pair + id reshape + id slice + PE/NE DAG on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let ty := mkTy 4 3 8
      let tyTr := mkTy 3 8 4 -- after perm [0, 2, 3, 1] on [1, 4, 3, 8]
      let g0 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "z", mkTy 4 1 1)]
        nodes := #[
          -- Dead branch eliminated by dce
          { name := "dead_abs", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] },
          { name := "dead_mul", op := .elemUnary (.scalarMul 0x4000), inputs := #[2], outputs := #[(3, ty)] },
          -- Redundant transpose pair: [0,2,3,1] followed by [0,3,1,2] == id
          { name := "tr1", op := .transpose #[0, 2, 3, 1], inputs := #[0], outputs := #[(4, tyTr)] },
          { name := "tr2", op := .transpose #[0, 3, 1, 2], inputs := #[4], outputs := #[(5, ty)] },
          -- Identity reshape & identity slice eliminated by viewSimplify
          { name := "id_rsh", op := .reshape #[1, 4, 3, 8], inputs := #[5], outputs := #[(6, ty)] },
          { name := "id_slc", op := .slice #[0, 0, 0, 0] #[1, 4, 3, 8] #[1, 1, 1, 1], inputs := #[6], outputs := #[(7, ty)] },
          -- Live PE + NE Act compute DAG
          { name := "neg_x", op := .elemUnary .neg, inputs := #[7], outputs := #[(8, ty)] },
          { name := "add_bcast", op := .elemBinary .add, inputs := #[8, 1], outputs := #[(9, ty)] },
          { name := "relu_out", op := .lut .relu, inputs := #[9], outputs := #[(10, ty)] }
        ]
        outputs := #[10]
      }
      let _ ← checkE2E s!"{tgt.name} views+dce" g0 11
    pure ()
  ))

  -- 2. All 8 modelled PE unary ops (`abs`, `neg`, `square`, `scalarAdd`, `scalarSub`, `scalarRSub`,
  --    `scalarMul`, `linearAct`) chained end-to-end on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: all 8 PE unary ops end-to-end on H16 & H17" (do
    let unaryOps : Array (String × ElemUnaryOp) := #[
      ("abs", .abs),
      ("neg", .neg),
      ("square", .square),
      ("sadd", .scalarAdd 0x3e00),   -- +1.5
      ("ssub", .scalarSub 0x3800),   -- -0.5
      ("srsub", .scalarRSub 0x4000), -- 2.0 - x
      ("smul", .scalarMul 0xbc00),   -- * -1.0
      ("linact", .linearAct 0x3800 0xbe00) -- 0.5*x - 1.5
    ]
    for tgt in #[Target.h16, Target.h17] do
      let ty := mkTy 3 4 12
      -- Individual single-op check for every unary op (catches any scalar constant / chain slot mismatch)
      for h : idx in [:unaryOps.size] do
        let (nm, uop) := unaryOps[idx]
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[{ name := nm, op := .elemUnary uop, inputs := #[0], outputs := #[(1, ty)] }]
          outputs := #[1]
        }
        let _ ← checkE2E s!"{tgt.name} unary-{nm}" g (idx * 7 + 3)
      -- Full 8-op chain in one graph
      let mut nodes : Array (IRNode CoreOp) := #[]
      for h : idx in [:unaryOps.size] do
        let (nm, uop) := unaryOps[idx]
        nodes := nodes.push {
          name := nm, op := .elemUnary uop, inputs := #[idx], outputs := #[(idx + 1, ty)]
        }
      let gChain : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := nodes
        outputs := #[unaryOps.size]
      }
      let _ ← checkE2E s!"{tgt.name} unary-chain8" gChain 41
    pure ()
  ))

  -- 3. All 5 modelled PE binary ops (`add`, `sub`, `mul`, `max`, `min`) with broadcast on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: all 5 PE binary ops with broadcast on H16 & H17" (do
    let binOps : Array (String × ElemBinaryOp) := #[
      ("add", .add), ("sub", .sub), ("mul", .mul), ("max", .max), ("min", .min)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for h : idx in [:binOps.size] do
        let (nm, bop) := binOps[idx]
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", mkTy 4 1 10), (1, "z", mkTy 1 3 10)]
          nodes := #[
            { name := nm, op := .elemBinary bop, inputs := #[0, 1], outputs := #[(2, mkTy 4 3 10)] }
          ]
          outputs := #[2]
        }
        let _ ← checkE2E s!"{tgt.name} bin-{nm}" g (idx * 13 + 5)
    pure ()
  ))

  -- 4. All 10 modelled NE Act LUT ops on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: all 10 NE Act LUT ops end-to-end on H16 & H17" (do
    let acts : Array (String × NeActSpec) := #[
      ("copy", .copy),
      ("relu", .relu),
      ("relu6", .lut .relu6),
      ("clip", .lut (.clip (-1.5) 2.5)),
      ("abs", .lut .abs),
      ("sign", .lut .sign),
      ("threshold", .lut (.threshold 0.5)),
      ("thresh_relu", .lut (.thresholdedRelu 1.0)),
      ("clamp_max", .lut (.clampMax (-0.5))),
      ("clamp_min", .lut (.clampMin 1.5))
    ]
    for tgt in #[Target.h16, Target.h17] do
      let ty := mkTy 4 3 8
      for h : idx in [:acts.size] do
        let (nm, act) := acts[idx]
        let g : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[{ name := nm, op := .lut act, inputs := #[0], outputs := #[(1, ty)] }]
          outputs := #[1]
        }
        let _ ← checkE2E s!"{tgt.name} neact-{nm}" g (idx * 9 + 1)
    pure ()
  ))

  -- 5. Placement modes (forced L2, forced BAR 3 scratch, auto) + multi-hop buffer reuse + diamond/residual
  --    + 3-input broadcast on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: forced L2, forced BAR3, auto, multi-hop reuse, diamond, 3-input bcast on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let ty := mkTy 4 3 8
      -- Diamond + multi-hop reuse (6 compute nodes) across .l2, .dram, .auto
      let gDiamond : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n1", op := .elemUnary (.scalarAdd 0x3c00), inputs := #[0], outputs := #[(1, ty)] },
          { name := "n2", op := .lut .relu, inputs := #[1], outputs := #[(2, ty)] },
          { name := "n3", op := .elemUnary .square, inputs := #[2], outputs := #[(3, ty)] },
          { name := "n4", op := .elemUnary .neg, inputs := #[1], outputs := #[(4, ty)] },
          { name := "n5", op := .elemBinary .sub, inputs := #[3, 4], outputs := #[(5, ty)] },
          { name := "n6", op := .lut (.lut .relu6), inputs := #[5], outputs := #[(6, ty)] }
        ]
        outputs := #[6]
      }
      for mode in #[EdgePlacementMode.l2, EdgePlacementMode.dram, EdgePlacementMode.auto] do
        let _ ← checkE2E s!"{tgt.name} diamond-{reprStr mode}" gDiamond 29 { placement := mode }

      -- 3-input broadcast DAG: (a[1,4,1,8] + b[1,1,3,8]) * c[1,4,3,1] -> clip
      let g3 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "a", mkTy 4 1 8), (1, "b", mkTy 1 3 8), (2, "c", mkTy 4 3 1)]
        nodes := #[
          { name := "sum", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(3, mkTy 4 3 8)] },
          { name := "prod", op := .elemBinary .mul, inputs := #[3, 2], outputs := #[(4, mkTy 4 3 8)] },
          { name := "clip", op := .lut (.lut (.clip (-2.0) 2.0)), inputs := #[4], outputs := #[(5, mkTy 4 3 8)] }
        ]
        outputs := #[5]
      }
      for mode in #[EdgePlacementMode.l2, EdgePlacementMode.dram, EdgePlacementMode.auto] do
        let _ ← checkE2E s!"{tgt.name} bcast3-{reprStr mode}" g3 53 { placement := mode }
    pure ()
  ))

  -- 6. Out-of-scope CoreIR passthrough (non-fp16 dtype, 9x9 conv, zero-scale matmul)
  --    has zero regressions (while `silu`, `div`, `log`, `softplus`, multi-output are modelled)
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: out-of-scope CoreIR passthrough (9x9 conv, non-fp16) and silu/div/log/softplus/multi-out modelled" (do
    let ty := mkTy 4 3 8
    let gSilu : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "silu", op := .lut (.lut .silu), inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    }
    if (extractMultiCoreDag? gSilu).isNone then throw "expected extractMultiCoreDag? gSilu = some"
    let aneSilu ← lowerCoreToAne gSilu
    let _ ← compileAneProgram aneSilu .off true

    let gDiv : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", ty), (1, "b", ty)]
      nodes := #[{ name := "div", op := .elemBinary .div, inputs := #[0, 1], outputs := #[(2, ty)] }]
      outputs := #[2]
    }
    if (extractMultiCoreDag? gDiv).isNone then throw "expected extractMultiCoreDag? gDiv = some"
    let aneDiv ← lowerCoreToAne gDiv
    let _ ← compileAneProgram aneDiv .off true

    let gLog : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "log", op := .elemUnary .log, inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    }
    if (extractMultiCoreDag? gLog).isNone then throw "expected extractMultiCoreDag? gLog = some"
    let aneLog ← lowerCoreToAne gLog
    let _ ← compileAneProgram aneLog .off true

    let gSoftplus : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "sp", op := .elemUnary .softplus, inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    }
    if (extractMultiCoreDag? gSoftplus).isNone then throw "expected extractMultiCoreDag? gSoftplus = some"
    let aneSp ← lowerCoreToAne gSoftplus
    let _ ← compileAneProgram aneSp .off true

    -- Fused conv+gelu is now modelled; 9x9 non-native kernel remains out-of-scope
    let wBytes := ByteArray.mk (Array.replicate (4 * 4 * 2) 0)
    let gConvGelu : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "w", op := .const (.fp16 wBytes), inputs := #[], outputs := #[(1, { shape := #[4, 4, 1, 1], dtype := .fp16 })] },
        { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut .gelu), inputs := #[0, 1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    if (extractMultiCoreDag? gConvGelu).isNone then throw "expected extractMultiCoreDag? gConvGelu = some"
    let aneConvGelu ← lowerCoreToAne gConvGelu
    let _ ← compileAneProgram aneConvGelu .off true

    let wBytes9 := ByteArray.mk (Array.replicate (4 * 4 * 9 * 9 * 2) 0)
    let gConv9x9 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 10 10)]
      nodes := #[
        { name := "w", op := .const (.fp16 wBytes9), inputs := #[], outputs := #[(1, { shape := #[4, 4, 9, 9], dtype := .fp16 })] },
        { name := "conv", op := .conv 9 9 1 1 #[4, 4, 4, 4] 1 false .none, inputs := #[0, 1], outputs := #[(2, mkTy 4 10 10)] }
      ]
      outputs := #[2]
    }
    if (extractMultiCoreDag? gConv9x9).isSome then throw "expected extractMultiCoreDag? gConv9x9 = none"
    match validateCoreToAne gConv9x9 aneConvGelu with
    | .error _ => pure ()
    | .ok () => throw "expected validateCoreToAne to fail closed on 9x9 conv"

    -- MatMul is now modelled when scaleBits is finite & non-zero; zero scaleBits is out-of-scope passthrough
    let gMatmul : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", mkTy 4 1 8), (1, "b", mkTy 8 1 6)]
      nodes := #[
        { name := "mm", op := .matmul false false f16PosOne, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 6)] }
      ]
      outputs := #[2]
    }
    if (extractMultiCoreDag? gMatmul).isNone then throw "expected extractMultiCoreDag? gMatmul = some"
    let aneMatmul ← lowerCoreToAne gMatmul
    let _ ← compileAneProgram aneMatmul .off true
    let gMatmulZero : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", mkTy 4 1 8), (1, "b", mkTy 8 1 6)]
      nodes := #[
        { name := "mm", op := .matmul false false 0x0000, inputs := #[0, 1], outputs := #[(2, mkTy 4 1 6)] }
      ]
      outputs := #[2]
    }
    if (extractMultiCoreDag? gMatmulZero).isSome then throw "expected extractMultiCoreDag? gMatmulZero = none"

    -- Multi-output graph accepted by `extractMultiCoreDag?` with 2 outputs
    let gMulti : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "y0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
        { name := "y1", op := .elemUnary .square, inputs := #[0], outputs := #[(2, ty)] }
      ]
      outputs := #[1, 2]
    }
    match extractMultiCoreDag? gMulti with
    | some d => if d.outputs.size != 2 then throw s!"expected 2 outputs in MultiCoreDagDesc, got {d.outputs.size}"
    | none => throw "expected extractMultiCoreDag? gMulti = some"
    let aneMulti ← lowerCoreToAne gMulti
    let _ ← compileAneProgram aneMulti .off true

    -- Non-fp16 CoreIR graph rejected by `extractMultiCoreDag?` (out-of-scope passthrough)
    let gF32 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", mkTy 4 3 8 .f32)]
      nodes := #[{ name := "abs", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy 4 3 8 .f32)] }]
      outputs := #[1]
    }
    if (extractMultiCoreDag? gF32).isSome then throw "expected extractMultiCoreDag? gF32 = none"
    match validateCoreToAne gF32 aneSilu with
    | .error _ => pure ()
    | .ok () => throw "expected validateCoreToAne to fail closed on f32 CoreIR graph"
  ))

  -- 7. Negative tamper tests on `validateCoreToAne`
  tasks := tasks.push (fun () => checkOk "v2-core2hwx negative: wrong op, swapped operands, rev=true, wrong const, wrong shape, input/output wiring, out-of-scope AneOp, non-fp16 dtype" (do
    let ty := mkTy 4 3 8
    -- Base binary graph: sub(a, b)
    let gSub : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", ty), (1, "b", ty)]
      nodes := #[{ name := "sub", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(2, ty)] }]
      outputs := #[2]
    }
    let aneSub ← lowerCoreToAne gSub

    -- (a) Wrong op lowered (`sub` -> `mul`)
    let aneWrongOp : AneProgram := {
      aneSub with
      graph := {
        aneSub.graph with
        nodes := aneSub.graph.nodes.map fun nd => { nd with op := .pe (.binary .mul false) }
      }
    }
    expectValidateRejected "wrong-op" "no matching CoreIR binary node" gSub aneWrongOp

    -- (b) Swapped binary operands (`sub(a, b)` -> `sub(b, a)`)
    let aneSwapped : AneProgram := {
      aneSub with
      graph := {
        aneSub.graph with
        nodes := aneSub.graph.nodes.map fun nd => { nd with inputs := #[nd.inputs[1]!, nd.inputs[0]!] }
      }
    }
    expectValidateRejected "swapped-operands" "no matching CoreIR binary node" gSub aneSwapped

    -- (c) Wrong `rev = true` flag
    let aneRev : AneProgram := {
      aneSub with
      graph := {
        aneSub.graph with
        nodes := aneSub.graph.nodes.map fun nd => { nd with op := .pe (.binary .sub true) }
      }
    }
    expectValidateRejected "rev-true" "unexpected rev=true" gSub aneRev

    -- (d) Wrong scalar constant (`neg` lowered with `+1.0` instead of `-1.0`)
    let gNeg : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "neg", op := .elemUnary .neg, inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    }
    let aneNeg ← lowerCoreToAne gNeg
    let aneWrongConst : AneProgram := {
      aneNeg with
      graph := {
        aneNeg.graph with
        nodes := aneNeg.graph.nodes.map fun nd => { nd with op := .pe (.unary (.scalarMul f16PosOne)) }
      }
    }
    expectValidateRejected "wrong-const" "no matching CoreIR unary node" gNeg aneWrongConst

    -- (e) Wrong output shape on node (and graph)
    let tyWrong := mkTy 8 3 8
    let aneWrongShape : AneProgram := {
      aneNeg with
      graph := {
        aneNeg.graph with
        inputs := #[(0, "x", tyWrong)]
        nodes := aneNeg.graph.nodes.map fun nd =>
          { nd with outputs := #[(nd.outputs[0]!.1, tyWrong)] }
      }
    }
    expectValidateRejected "wrong-input-dims" "input dims mismatch" gNeg aneWrongShape

    -- (f) Wrong output shape on binary broadcast node (different output shape than CoreIR)
    let gBcast : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", mkTy 4 1 8), (1, "b", mkTy 1 3 8)]
      nodes := #[{ name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy 4 3 8)] }]
      outputs := #[2]
    }
    let aneBcast ← lowerCoreToAne gBcast
    let aneBadOutShape : AneProgram := {
      aneBcast with
      graph := {
        aneBcast.graph with
        nodes := aneBcast.graph.nodes.map fun nd =>
          { nd with outputs := #[(nd.outputs[0]!.1, mkTy 4 4 8)] }
      }
    }
    expectValidateRejected "wrong-out-shape" "not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG" gBcast aneBadOutShape

    -- (g) Mismatched input count
    expectValidateRejected "input-count-mismatch" "input count mismatch" gSub aneNeg

    -- (h) Wrong output ValueId wiring (2-node chain pointing output to intermediate node 1 instead of node 2)
    let gChain2 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "n1", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
        { name := "n2", op := .elemUnary .square, inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    let aneChain2 ← lowerCoreToAne gChain2
    let firstOutVid := aneChain2.graph.nodes[0]!.outputs[0]!.1
    let aneBadOutVid : AneProgram := {
      aneChain2 with
      graph := { aneChain2.graph with outputs := #[firstOutVid] }
    }
    expectValidateRejected "wrong-out-vid" "output ValueId mismatch" gChain2 aneBadOutVid

    -- (i) Out-of-scope AneOp injected (`neMatmul`)
    let aneOutOfScope : AneProgram := {
      aneNeg with
      graph := {
        aneNeg.graph with
        nodes := aneNeg.graph.nodes.map fun nd => { nd with op := .neMatmul 1 4 4 4 }
      }
    }
    expectValidateRejected "out-of-scope-op" "not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG" gNeg aneOutOfScope

    -- (j) Non-fp16 dtype injected on AneProgram input and on AneProgram node output
    let aneF32In : AneProgram := {
      aneNeg with
      graph := {
        aneNeg.graph with
        inputs := #[(0, "x", mkTy 4 3 8 .f32)]
      }
    }
    expectValidateRejected "non-fp16-input" "not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG" gNeg aneF32In

    let aneF32Out : AneProgram := {
      aneNeg with
      graph := {
        aneNeg.graph with
        nodes := aneNeg.graph.nodes.map fun nd =>
          { nd with outputs := #[(nd.outputs[0]!.1, mkTy 4 3 8 .f32)] }
      }
    }
    expectValidateRejected "non-fp16-output" "not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG" gNeg aneF32Out

    -- (k) Non-empty donations on in-scope `MultiCoreDagGraph` now pass through `lowerCoreToAne`
    --     (BO aliasing safety is verified downstream by `MemoryPlan` and `validateDonationsHwx`)
    match lowerCoreToAne gNeg { donations := #[(0, 0)] } with
    | .ok aneDon =>
      if aneDon.donations != #[(0, 0)] then
        throw s!"donations-in-scope: expected donations #[(0, 0)], got {repr aneDon.donations}"
    | .error msg => throw s!"donations-in-scope: expected .ok, got error: {msg}"
  ))

  -- 8. Positive: live duplicate nodes, identical-lowering CoreOps, direct dead-before-live without dce,
  --    HighOp `Add(Relu(x), Relu(x))` via `runStandardPipeline`, self-edges, and unused graph inputs
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: live duplicate nodes, identical lowerings, dead-before-live, HighOp pipeline, self-edges, unused inputs on H16 & H17" (do
    let ty := mkTy 4 3 8
    for tgt in #[Target.h16, Target.h17] do
      -- (1) `add(abs₁(x), abs₂(x))`
      let gDupAbs : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "a1", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
          { name := "a2", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] },
          { name := "y", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      let _ ← checkE2E s!"{tgt.name} dup-abs-add" gDupAbs 101

      -- (2) `mul(relu₂(x), relu₁(x))`
      let gDupRelu : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r1", op := .lut .relu, inputs := #[0], outputs := #[(1, ty)] },
          { name := "r2", op := .lut .relu, inputs := #[0], outputs := #[(2, ty)] },
          { name := "y", op := .elemBinary .mul, inputs := #[2, 1], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      let _ ← checkE2E s!"{tgt.name} dup-relu-mul" gDupRelu 103

      -- (3) `sub(square(abs₁(x)), abs₂(x))`
      let gDupChain1 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "a1", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
          { name := "a2", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] },
          { name := "sq1", op := .elemUnary .square, inputs := #[1], outputs := #[(3, ty)] },
          { name := "y", op := .elemBinary .sub, inputs := #[3, 2], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkE2E s!"{tgt.name} dup-sq-abs-sub" gDupChain1 107

      -- (4) `sub(square(abs₁(x)), square(abs₂(x)))`
      let gDupChain2 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "a1", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
          { name := "a2", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] },
          { name := "sq1", op := .elemUnary .square, inputs := #[1], outputs := #[(3, ty)] },
          { name := "sq2", op := .elemUnary .square, inputs := #[2], outputs := #[(4, ty)] },
          { name := "y", op := .elemBinary .sub, inputs := #[3, 4], outputs := #[(5, ty)] }
        ]
        outputs := #[5]
      }
      let _ ← checkE2E s!"{tgt.name} dup-sq1-sq2-sub" gDupChain2 109

      -- (5) `add(neg(x), scalarMul(-1.0)(x))` (different CoreOps with identical PE chain lowering)
      let gNegSmul : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n1", op := .elemUnary .neg, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n2", op := .elemUnary (.scalarMul f16NegOne), inputs := #[0], outputs := #[(2, ty)] },
          { name := "y", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      let _ ← checkE2E s!"{tgt.name} neg-vs-smul-neg1" gNegSmul 113

      -- (6) Direct caller skipping `dce`: dead `abs(x)` before live `abs(x)` passed directly to `lowerCoreToAne`
      let gDeadBeforeLive : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "dead_abs", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
          { name := "live_abs", op := .elemUnary .abs, inputs := #[0], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      if hCoreDirect : MultiCoreDagGraph gDeadBeforeLive then
        if hOut : (multiCoreDagOuts gDeadBeforeLive hCoreDirect).size = 1 then
          let aneDirect ← lowerCoreToAne gDeadBeforeLive
          let (_, cmDirect) ← compileAneProgram aneDirect .off true
          let envDirect ← mkCoreEnv gDeadBeforeLive 127
          let some [yCoreDirect] := evalGraphOutputs coreFp16Sem gDeadBeforeLive envDirect
            | throw s!"{tgt.name} dead-before-live: evalGraphOutputs failed"
          let some inSurfsDirect := multiCoreHwxInputSurfaces gDeadBeforeLive hCoreDirect envDirect
            | throw s!"{tgt.name} dead-before-live: multiCoreHwxInputSurfaces failed"
          let outSurfsDirect ← Machine.runProgram cmDirect.hwx cmDirect.info inSurfsDirect
          let outBytesDirect ← Machine.runBytes cmDirect.hwx (inSurfsDirect.map bytesOfSurface)
          let d := (multiCoreDagOuts gDeadBeforeLive hCoreDirect)[0].dims
          if hsh : yCoreDirect.shape = [1, d.c, d.h, d.w] then
            let wantBytes := bytesOfSurface (surfaceOf d (tensorValToTensor d yCoreDirect hsh))
            if outSurfsDirect.size != 1 || outBytesDirect.size != 1 || outBytesDirect[0]! != wantBytes then
              throw s!"{tgt.name} dead-before-live: HWX output mismatch"
          else
            throw s!"{tgt.name} dead-before-live: unexpected shape {yCoreDirect.shape}"
        else
          throw s!"{tgt.name} dead-before-live: expected 1 output in MultiCoreDagGraph"
      else
        throw s!"{tgt.name} dead-before-live: expected MultiCoreDagGraph"

      -- (7) HighOp `Add(Relu(x), Relu(x))` through `runStandardPipeline` -> `lowerCoreToAne` -> `compileAneProgram`
      let gHigh : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "r1", op := .core (.lut .relu), inputs := #[0], outputs := #[(1, ty)] },
          { name := "r2", op := .core (.lut .relu), inputs := #[0], outputs := #[(2, ty)] },
          { name := "y", op := .core (.elemBinary .add), inputs := #[1, 2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      let pipeRes ← runStandardPipeline gHigh
      let _ ← checkE2E s!"{tgt.name} high-add-relu-relu" pipeRes.coreGraph 131

      -- (8) Self-edge `mul(abs(x), abs(x))` and `add(x, x)` + unused graph input `unused_z`
      let gSelfUnused : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", ty), (1, "unused_z", mkTy 2 2 8)]
        nodes := #[
          { name := "sum_xx", op := .elemBinary .add, inputs := #[0, 0], outputs := #[(2, ty)] },
          { name := "a", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, ty)] },
          { name := "sq_mul", op := .elemBinary .mul, inputs := #[3, 3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      let _ ← checkE2E s!"{tgt.name} self-edge+unused-in" gSelfUnused 137
    pure ()
  ))

  let mkCoreF16Bytes (count seed : Nat) (sparseZeros : Bool := false) : ByteArray :=
    let pal : Array UInt16 :=
      if sparseZeros then
        #[0x0000, 0x8000, 0x3c00, 0x0000, 0xbc00, 0x3800, 0x0000, 0xb800, 0x3400]
      else
        #[0x3c00, 0xbc00, 0x3800, 0xb800, 0x3400, 0xb400, 0x4000, 0xc000, 0x0000, 0x8000]
    Id.run do
      let mut out := ByteArray.emptyWithCapacity (2 * count)
      for i in [:count] do
        let w := pal.getD ((i * 7 + seed * 5) % pal.size) 0x3c00
        out := out.push (w &&& 0xff).toUInt8
        out := out.push ((w >>> 8) &&& 0xff).toUInt8
      return out

  let mkCoreF32Floats (count seed : Nat) : Array Float :=
    let pal : Array Float := #[1.0, -1.0, 0.5, -0.5, 0.25, 2.0, 0.0]
    Array.ofFn (n := count) fun i => pal.getD ((i.val * 5 + seed * 3) % pal.size) 1.0

  -- 9. Positive: End-to-end CoreIR -> HWX with native fp16 NE convs on H16 & H17
  --    (ResNet residual block, MobileNet dw-sep, 7x7 stem, 5x5, 1x7, asym stride, cropped 2x2 s=2,
  --     Cout=1, f32 const weights/bias, duplicate live convs)
  tasks := tasks.push (fun () => checkOk "v2-core2hwx positive: ResNet residual, MobileNet dw-sep, 7x7 stem, 5x5, 1x7, asym/cropped conv, Cout=1, f32 consts, duplicate live convs on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let tname := tgt.name
      -- (1) ResNet-style residual block: x -> Conv 3x3 (bias, relu) -> Conv 3x3 (bias) -> Add(., x) -> ReLU6
      let tyR := mkTy 4 6 8
      let gResNet : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", tyR)]
        nodes := #[
          { name := "w1", op := .const (.fp16 (mkCoreF16Bytes (4 * 4 * 9) 1)), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b1", op := .const (.fp16 (mkCoreF16Bytes 4 2)), inputs := #[],
            outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
          { name := "c1", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu, inputs := #[0, 1, 2],
            outputs := #[(3, tyR)] },
          { name := "w2", op := .const (.fp16 (mkCoreF16Bytes (4 * 4 * 9) 3)), inputs := #[],
            outputs := #[(4, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b2", op := .const (.fp16 (mkCoreF16Bytes 4 4)), inputs := #[],
            outputs := #[(5, { shape := #[4], dtype := .fp16 })] },
          { name := "c2", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none, inputs := #[3, 4, 5],
            outputs := #[(6, tyR)] },
          { name := "add", op := .elemBinary .add, inputs := #[6, 0], outputs := #[(7, tyR)] },
          { name := "act", op := .lut (.lut .relu6), inputs := #[7], outputs := #[(8, tyR)] }
        ]
        outputs := #[8]
      }
      let _ ← checkE2E s!"{tname} resnet-block-l2" gResNet 151 { placement := .l2 }
      let _ ← checkE2E s!"{tname} resnet-block-dram" gResNet 152 { placement := .dram }

      -- (2) MobileNet-style depthwise-separable block: Conv 3x3 dw (relu) -> Conv 1x1 (bias, lut relu6)
      let tyM := mkTy 4 6 8
      let tyMOut := mkTy 6 6 8
      let gMob : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", tyM)]
        nodes := #[
          { name := "wdw", op := .const (.fp16 (mkCoreF16Bytes (4 * 1 * 9) 11)), inputs := #[],
            outputs := #[(1, { shape := #[4, 1, 3, 3], dtype := .fp16 })] },
          { name := "bdw", op := .const (.fp16 (mkCoreF16Bytes 4 12)), inputs := #[],
            outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
          { name := "dw", op := .conv 3 3 1 1 #[1, 1, 1, 1] 4 true .relu, inputs := #[0, 1, 2],
            outputs := #[(3, tyM)] },
          { name := "wpw", op := .const (.fp16 (mkCoreF16Bytes (6 * 4 * 1) 13)), inputs := #[],
            outputs := #[(4, { shape := #[6, 4, 1, 1], dtype := .fp16 })] },
          { name := "bpw", op := .const (.fp16 (mkCoreF16Bytes 6 14)), inputs := #[],
            outputs := #[(5, { shape := #[6], dtype := .fp16 })] },
          { name := "pw", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true (.lut .relu6), inputs := #[3, 4, 5],
            outputs := #[(6, tyMOut)] }
        ]
        outputs := #[6]
      }
      let _ ← checkE2E s!"{tname} mobilenet-dwsep" gMob 153

      -- (3) Rectangular convs: 7x7 s=2 p=3 stem, 5x5 same, 1x7 same, 3x3 s=(2,1), cropped 2x2 s=(2,2)
      let gStem : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 3 16 16)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkCoreF16Bytes (8 * 3 * 49) 21)), inputs := #[],
            outputs := #[(1, { shape := #[8, 3, 7, 7], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 (mkCoreF16Bytes 8 22)), inputs := #[],
            outputs := #[(2, { shape := #[8], dtype := .fp16 })] },
          { name := "c", op := .conv 7 7 2 2 #[3, 3, 3, 3] 1 true .relu, inputs := #[0, 1, 2],
            outputs := #[(3, mkTy 8 8 8)] }
        ]
        outputs := #[3]
      }
      let _ ← checkE2E s!"{tname} conv7x7-stem" gStem 155

      let g5x5 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 3 7 8)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkCoreF16Bytes (4 * 3 * 25) 23)), inputs := #[],
            outputs := #[(1, { shape := #[4, 3, 5, 5], dtype := .fp16 })] },
          { name := "c", op := .conv 5 5 1 1 #[2, 2, 2, 2] 1 false .none, inputs := #[0, 1],
            outputs := #[(2, mkTy 4 7 8)] }
        ]
        outputs := #[2]
      }
      let _ ← checkE2E s!"{tname} conv5x5" g5x5 157

      let g1x7 : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 5 9)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkCoreF16Bytes (4 * 4 * 7) 25)), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 1, 7], dtype := .fp16 })] },
          { name := "c", op := .conv 1 7 1 1 #[0, 3, 0, 3] 1 false (.lut .abs), inputs := #[0, 1],
            outputs := #[(2, mkTy 4 5 9)] }
        ]
        outputs := #[2]
      }
      let _ ← checkE2E s!"{tname} conv1x7" g1x7 159

      let gAsym : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 8 7)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkCoreF16Bytes (4 * 4 * 9) 27)), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "c", op := .conv 3 3 2 1 #[1, 1, 1, 1] 1 false .none, inputs := #[0, 1],
            outputs := #[(2, mkTy 4 4 7)] }
        ]
        outputs := #[2]
      }
      let _ ← checkE2E s!"{tname} conv3x3-s2x1" gAsym 161

      let gCrop : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 9 9)]
        nodes := #[
          { name := "w", op := .const (.fp16 (mkCoreF16Bytes (4 * 4 * 4) 29)), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 2, 2], dtype := .fp16 })] },
          { name := "c", op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 false .relu, inputs := #[0, 1],
            outputs := #[(2, mkTy 4 4 4)] }
        ]
        outputs := #[2]
      }
      let _ ← checkE2E s!"{tname} conv2x2-valid-s2-cropped" gCrop 163

      -- (4) Cout=1 (scalarBias) + f32 const weight/bias payloads + sparse 3x3 s=2
      let gF32Const : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 6 8)]
        nodes := #[
          { name := "w", op := .const (.f32 (mkCoreF32Floats (1 * 4 * 9) 31)), inputs := #[],
            outputs := #[(1, { shape := #[1, 4, 3, 3], dtype := .f32 })] },
          { name := "b", op := .const (.f32 (mkCoreF32Floats 1 32)), inputs := #[],
            outputs := #[(2, { shape := #[1], dtype := .f32 })] },
          { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .none, inputs := #[0, 1, 2],
            outputs := #[(3, mkTy 1 6 8)] }
        ]
        outputs := #[3]
      }
      let _ ← checkE2E s!"{tname} conv3x3-cout1-f32const" gF32Const 165

      -- (5) Duplicate live convs: Add(Conv₁(x), Conv₂(x)) exercising relational validator!
      let wDup := mkCoreF16Bytes (4 * 4 * 9) 35 true
      let bDup := mkCoreF16Bytes 4 36
      let gDupConv : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 8 8)]
        nodes := #[
          { name := "w1", op := .const (.fp16 wDup), inputs := #[],
            outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b1", op := .const (.fp16 bDup), inputs := #[],
            outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
          { name := "c1", op := .conv 3 3 2 2 #[1, 1, 1, 1] 1 true .none, inputs := #[0, 1, 2],
            outputs := #[(3, mkTy 4 4 4)] },
          { name := "w2", op := .const (.fp16 wDup), inputs := #[],
            outputs := #[(4, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b2", op := .const (.fp16 bDup), inputs := #[],
            outputs := #[(5, { shape := #[4], dtype := .fp16 })] },
          { name := "c2", op := .conv 3 3 2 2 #[1, 1, 1, 1] 1 true .none, inputs := #[0, 4, 5],
            outputs := #[(6, mkTy 4 4 4)] },
          { name := "sum", op := .elemBinary .add, inputs := #[3, 6],
            outputs := #[(7, mkTy 4 4 4)] }
        ]
        outputs := #[7]
      }
      let _ ← checkE2E s!"{tname} dup-live-conv-add" gDupConv 167
    pure ()
  ))

  -- 10. Negative tamper tests on `validateCoreToAne` for NE Conv (weight, bias, pad, stride, act)
  tasks := tasks.push (fun () => checkOk "v2-core2hwx negative: validateCoreToAne rejects tampered NE conv weight, bias, pad, stride, and activation" (do
    let ty := mkTy 4 6 8
    let wBs := mkCoreF16Bytes (4 * 4 * 9) 41
    let bBs := mkCoreF16Bytes 4 42
    let gConvBase : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "w", op := .const (.fp16 wBs), inputs := #[],
          outputs := #[(1, { shape := #[4, 4, 3, 3], dtype := .fp16 })] },
        { name := "b", op := .const (.fp16 bBs), inputs := #[],
          outputs := #[(2, { shape := #[4], dtype := .fp16 })] },
        { name := "c", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 true .relu, inputs := #[0, 1, 2],
          outputs := #[(3, ty)] }
      ]
      outputs := #[3]
    }
    let aneBase ← lowerCoreToAne gConvBase
    let mapConv (f : AneOp → AneOp) : AneProgram := {
      aneBase with
      graph := { aneBase.graph with nodes := aneBase.graph.nodes.map fun nd => { nd with op := f nd.op } }
    }
    -- (a) Tampered weight byte
    let aneBadW := mapConv fun op => match op with
      | .neConv kh kw sh sw pad mode cin cout (.fp16 wb) b? act tl wg lbl hx vy ep =>
        .neConv kh kw sh sw pad mode cin cout (.fp16 (wb.set! 0 (wb.get! 0 ^^^ 0x3c))) b? act tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-bad-weight" "no matching CoreIR neConv node" gConvBase aneBadW
    -- (b) Tampered bias byte
    let aneBadB := mapConv fun op => match op with
      | .neConv kh kw sh sw pad mode cin cout wd (some bb) act tl wg lbl hx vy ep =>
        .neConv kh kw sh sw pad mode cin cout wd (some (bb.set! 0 (bb.get! 0 ^^^ 0x3c))) act tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-bad-bias" "no matching CoreIR neConv node" gConvBase aneBadB
    -- (c) Dropped bias
    let aneDropB := mapConv fun op => match op with
      | .neConv kh kw sh sw pad mode cin cout wd _ act tl wg lbl hx vy ep =>
        .neConv kh kw sh sw pad mode cin cout wd none act tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-drop-bias" "no matching CoreIR neConv node" gConvBase aneDropB
    -- (d) Tampered padding (explicit 0 1 2 1 instead of 1 1 1 1: same outH/outW but wrong pt!)
    let aneBadPad := mapConv fun op => match op with
      | .neConv kh kw sh sw _ mode cin cout wd b? act tl wg lbl hx vy ep =>
        .neConv kh kw sh sw (.explicit 0 1 2 1) mode cin cout wd b? act tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-bad-pad" "no matching CoreIR neConv node" gConvBase aneBadPad
    -- (e) Tampered activation (.relu -> .none)
    let aneBadAct := mapConv fun op => match op with
      | .neConv kh kw sh sw pad mode cin cout wd b? _ tl wg lbl hx vy ep =>
        .neConv kh kw sh sw pad mode cin cout wd b? .none tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-bad-act" "no matching CoreIR neConv node" gConvBase aneBadAct
    -- (f) Tampered stride (1 -> 2)
    let aneBadStride := mapConv fun op => match op with
      | .neConv kh kw _ sw pad mode cin cout wd b? act tl wg lbl hx vy ep =>
        .neConv kh kw 2 sw pad mode cin cout wd b? act tl wg lbl hx vy ep
      | other => other
    expectValidateRejected "neConv-bad-stride" "not a modelled fp16" gConvBase aneBadStride
  ))

  runTasks parallel tasks

end CoreToHwxTests
