module

public import Test.Harness
import Vane.IR.Pipeline
import Vane.Backend.LayoutSelect
import Vane.Backend.SyncAndEmit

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

-- ============================================================================
-- Milestone C1: Parameterized SSA TensorIR (HighOp -> CoreOp), Rewriter & PTQ
-- ============================================================================

namespace TensorIRTests

open Vane.IR
open Vane.Quant

private def mkTestIntTensor (sh : List Nat) (f : Nat → Int) : TensorVal Int :=
  { shape := sh, data := fun idx => f idx.val }

private def evalTensorToList (t : TensorVal Int) : List Int :=
  (List.range (shapeProd t.shape)).map fun i =>
    if h : i < shapeProd t.shape then t.data ⟨i, h⟩ else 0

public def runTensorIRTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "c1 validate: valid multi-input multi-output SSAGraph CoreOp & HighOp" (do
    let ty : TensorType := { shape := #[1, 8, 4, 4], dtype := .fp16 }
    let gCore : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", ty), (1, "b", ty)]
      nodes := #[
        { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, ty)] },
        { name := "sub", op := .elemBinary .sub, inputs := #[0, 1], outputs := #[(3, ty)] }
      ]
      outputs := #[2, 3]
    }
    validateGraph gCore
    let gHigh : SSAGraph HighOp := {
      target := .h16
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "sp", op := .split 1 #[4, 4], inputs := #[0],
          outputs := #[(1, { shape := #[1, 4, 4, 4], dtype := .fp16 }),
                       (2, { shape := #[1, 4, 4, 4], dtype := .fp16 })] }
      ]
      outputs := #[1, 2]
    }
    validateGraph gHigh
  ))


  tasks := tasks.push (fun () => checkErr "c1 validate neg: non-dense input ValueIds rejected" (do
    let ty : TensorType := { shape := #[1, 4, 4, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(1, "x", ty)]
      nodes := #[]
      outputs := #[1]
    }
    validateGraph g
  ) "dense")


  tasks := tasks.push (fun () => checkErr "c1 validate neg: zero dimension in input shape rejected" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", { shape := #[1, 0, 4, 4], dtype := .fp16 })]
      nodes := #[]
      outputs := #[0]
    }
    validateGraph g
  ) "positive")


  tasks := tasks.push (fun () => checkErr "c1 validate neg: duplicate output ValueId rejected" (do
    let ty : TensorType := { shape := #[1, 4, 4, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "n0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
        { name := "n1", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] }
      ]
      outputs := #[1]
    }
    validateGraph g
  ) "duplicate")


  tasks := tasks.push (fun () => checkErr "c1 validate neg: use-before-def / cycle rejected" (do
    let ty : TensorType := { shape := #[1, 4, 4, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "bad", op := .elemBinary .add, inputs := #[0, 2], outputs := #[(1, ty)] },
        { name := "late", op := .elemUnary .abs, inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    validateGraph g
  ) "not defined before node")


  tasks := tasks.push (fun () => checkErr "c1 validate neg: undefined graph output rejected" (do
    let ty : TensorType := { shape := #[1, 4, 4, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[]
      outputs := #[99]
    }
    validateGraph g
  ) "not defined in graph")


  tasks := tasks.push (fun () => checkOk "c1 dce: multi-output SSA graph drops dead branches and preserves live outputs" (do
    let ty : TensorType := { shape := #[1, 8, 4, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "shared", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, ty)] },
        { name := "dead1", op := .elemUnary .square, inputs := #[1], outputs := #[(2, ty)] },
        { name := "dead2", op := .elemBinary .add, inputs := #[2, 0], outputs := #[(3, ty)] },
        { name := "liveA", op := .lut .relu, inputs := #[1], outputs := #[(4, ty)] },
        { name := "liveB", op := .elemBinary .mul, inputs := #[1, 0], outputs := #[(5, ty)] }
      ]
      outputs := #[4, 5]
    }
    validateGraph g
    let gDce := dce g
    validateGraph gDce
    if gDce.nodes.size != 3 then
      throw s!"expected 3 live nodes after DCE, got {gDce.nodes.size}"
    if gDce.outputs != #[4, 5] then
      throw s!"unexpected outputs after DCE: {repr gDce.outputs}"
    let names := gDce.nodes.map (·.name)
    if names != #["shared", "liveA", "liveB"] then
      throw s!"unexpected kept node names: {repr names}"
  ))


  tasks := tasks.push (fun () => checkOk "c1 viewSimplify: non-identity Transpose(Transpose(x, p1), p2) composes to single Transpose" (do
    let t0 : TensorType := { shape := #[1, 8, 4, 6], dtype := .fp16 }
    let t1 : TensorType := { shape := #[1, 4, 6, 8], dtype := .fp16 }
    let t2 : TensorType := { shape := #[1, 6, 8, 4], dtype := .fp16 }
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", t0)]
      nodes := #[
        { name := "tr1", op := .transpose #[0, 2, 3, 1], inputs := #[0], outputs := #[(1, t1)] },
        { name := "tr2", op := .transpose #[0, 2, 3, 1], inputs := #[1], outputs := #[(2, t2)] }
      ]
      outputs := #[2]
    }
    validateGraph g
    let gSimp := viewSimplify g
    validateGraph gSimp
    if gSimp.nodes.size != 1 then
      throw s!"expected 1 composed transpose node, got {gSimp.nodes.size}"
    match gSimp.nodes[0]!.op with
    | .transpose perm =>
      if perm != #[0, 3, 1, 2] then
        throw s!"expected composed perm #[0, 3, 1, 2], got {repr perm}"
    | other => throw s!"expected transpose op, got {other.pretty}"
  ))


  tasks := tasks.push (fun () => checkOk "c1 constFold: Transpose(const), Reshape(const), scalar math & fallback dequantize" (do
    let vals : Array Float := #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
    let g1 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[]
      nodes := #[
        { name := "c", op := .const (.f32 vals), inputs := #[],
          outputs := #[(0, { shape := #[2, 3], dtype := .f32 })] },
        { name := "tr", op := .transpose #[1, 0], inputs := #[0],
          outputs := #[(1, { shape := #[3, 2], dtype := .f32 })] },
        { name := "rs", op := .reshape #[1, 6], inputs := #[1],
          outputs := #[(2, { shape := #[1, 6], dtype := .f32 })] }
      ]
      outputs := #[2]
    }
    validateGraph g1
    let g1f ← constFold g1
    let g1d := dce g1f
    validateGraph g1d
    if g1d.nodes.size != 1 then
      throw s!"expected 1 folded const node, got {g1d.nodes.size}"
    match g1d.nodes[0]!.op with
    | .const (.f32 folded) =>
      let expected : Array Float := #[1.0, 4.0, 2.0, 5.0, 3.0, 6.0]
      if folded != expected then
        throw s!"unexpected folded transpose/reshape values: {repr folded}"
    | other => throw s!"expected folded f32 const, got {other.pretty}"

    -- Scalar binary + unary constant folding
    let sTy : TensorType := { shape := #[1], dtype := .f32 }
    let g2 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[]
      nodes := #[
        { name := "a", op := .const (.f32 #[1.5]), inputs := #[], outputs := #[(0, sTy)] },
        { name := "b", op := .const (.f32 #[2.5]), inputs := #[], outputs := #[(1, sTy)] },
        { name := "sum", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, sTy)] },
        { name := "neg", op := .elemUnary .neg, inputs := #[2], outputs := #[(3, sTy)] }
      ]
      outputs := #[3]
    }
    let g2d := dce (← constFold g2)
    validateGraph g2d
    if g2d.nodes.size != 1 then
      throw s!"expected 1 scalar folded const node, got {g2d.nodes.size}"
    match g2d.nodes[0]!.op with
    | .const (.f32 #[v]) =>
      if Float.abs (v - (-4.0)) > 1.0e-5 then
        throw s!"expected folded scalar -4.0, got {v}"
    | other => throw s!"expected folded scalar -4.0, got {other.pretty}"

    -- Fallback dequantize(const quant) feeding non-quant-capable op folds into fp16 const
    let qSpec : QuantWeightSpec := {
      format := .int8
      codes := ByteArray.mk #[2, 254, 4, 0] -- signed: [2, -2, 4, 0]
      scales := #[0.5, 0.25]
    }
    let xTy : TensorType := { shape := #[2, 1, 1, 2], dtype := .fp16 }
    let g3 : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", xTy)]
      nodes := #[
        { name := "qw", op := .const (.quant qSpec), inputs := #[],
          outputs := #[(1, { shape := #[2, 1, 1, 2], dtype := .i8 })] },
        { name := "dq", op := .dequantize .int8, inputs := #[1],
          outputs := #[(2, xTy)] },
        { name := "add", op := .elemBinary .add, inputs := #[0, 2], outputs := #[(3, xTy)] }
      ]
      outputs := #[3]
    }
    let g3d := dce (← constFold g3)
    validateGraph g3d
    if g3d.nodes.any (fun nd => match nd.op with | .dequantize _ => true | _ => false) then
      throw "expected fallback dequantize feeding elemBinary.add to fold into fp16 const"
    match g3d.nodes[0]!.op with
    | .const (.fp16 bs) =>
      let got := (List.range 4).map fun i =>
        f16ToFloat ((bs.get! (2 * i)).toUInt16 ||| ((bs.get! (2 * i + 1)).toUInt16 <<< 8))
      if got != [1.0, -1.0, 1.0, 0.0] then
        throw s!"unexpected fallback dequantized fp16 values: {repr got}"
    | other => throw s!"expected folded fp16 const, got {other.pretty}"
  ))


  tasks := tasks.push (fun () => checkOk "c1 pipeline: HighOp.rmsNorm decomposes cleanly and compiles to verified HWX on H16 & H17" (do
    let ty : TensorType := { shape := #[1, 8, 4, 32], dtype := .fp16 }
    let scaleTy : TensorType := { shape := #[1, 1, 1, 32], dtype := .fp16 }
    let scaleVals : Array Float := Array.replicate 32 1.25
    for tgt in #[Target.h16, Target.h17] do
      let gHigh : SSAGraph HighOp := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "gamma", op := .core (.const (.f32 scaleVals)), inputs := #[], outputs := #[(1, scaleTy)] },
          { name := "rms", op := .rmsNorm (-1) 1.0e-5 true, inputs := #[0, 1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      let pr ← runStandardPipeline gHigh {}
      validateGraph pr.coreGraph
      let aneProg ← Vane.Backend.LayoutSelect.lowerCoreToAne pr.coreGraph
      let (finalAne, cm) ← Vane.Backend.SyncAndEmit.compileAneProgram aneProg .off false
      let compiled := Vane.Graph.compiledMachineToGraph cm (some finalAne)
      validateSections compiled.hwx compiled.sections
      let s ← verifyHwxTasksSummary compiled.hwx compiled.info (requireKnownTask := true)
      if s.peReduce != 1 || s.total != compiled.taskCount then
        throw s!"{tgt.name} HighOp.rmsNorm unexpected verified summary={repr s}"
  ))


  tasks := tasks.push (fun () => checkOk "c1 reg: 4D Conv + 1D/2D Add constant is never misfolded into Conv bias (while [1,C,1,1] and 2D [C] do fold)" (do
    let wTy : TensorType := { shape := #[16, 16, 1, 1], dtype := .f32 }
    let wPay := ConstPayload.f32 (mkDetF32 (16 * 16) 0.05)
    let bPay := ConstPayload.f32 (mkDetF32 16 0.01)
    let x4Ty : TensorType := { shape := #[1, 16, 4, 16], dtype := .fp16 }
    -- (a) 4D Conv + 1D [16] must NOT fold
    let g4d1d : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", x4Ty)]
      nodes := #[
        { name := "w", op := .const wPay, inputs := #[], outputs := #[(1, wTy)] },
        { name := "b", op := .const bPay, inputs := #[], outputs := #[(2, { shape := #[16], dtype := .f32 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(3, x4Ty)] },
        { name := "a", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, x4Ty)] }
      ]
      outputs := #[4]
    }
    let (g4d1dF, _, _) ← coreFuse g4d1d
    if !g4d1dF.nodes.any (fun nd => nd.op == .elemBinary .add) then
      throw "4D Conv + 1D [16] Add was erroneously folded into Conv bias!"

    -- (b) 4D Conv + 2D [1, 16] must NOT fold
    let g4d2d : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", x4Ty)]
      nodes := #[
        { name := "w", op := .const wPay, inputs := #[], outputs := #[(1, wTy)] },
        { name := "b", op := .const bPay, inputs := #[], outputs := #[(2, { shape := #[1, 16], dtype := .f32 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(3, x4Ty)] },
        { name := "a", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, x4Ty)] }
      ]
      outputs := #[4]
    }
    let (g4d2dF, _, _) ← coreFuse g4d2d
    if !g4d2dF.nodes.any (fun nd => nd.op == .elemBinary .add) then
      throw "4D Conv + 2D [1, 16] Add was erroneously folded into Conv bias!"

    -- (c) 4D Conv + [1, 16, 1, 1] DOES fold; 2D Conv [1, 16] + [16] DOES fold
    let g4dOk : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", x4Ty)]
      nodes := #[
        { name := "w", op := .const wPay, inputs := #[], outputs := #[(1, wTy)] },
        { name := "b", op := .const bPay, inputs := #[], outputs := #[(2, { shape := #[1, 16, 1, 1], dtype := .f32 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(3, x4Ty)] },
        { name := "a", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, x4Ty)] }
      ]
      outputs := #[4]
    }
    let (g4dOkF, _, _) ← coreFuse g4dOk
    if g4dOkF.nodes.any (fun nd => nd.op == .elemBinary .add) then
      throw "4D Conv + [1, 16, 1, 1] Add should have folded into Conv bias"

    let x2Ty : TensorType := { shape := #[1, 16], dtype := .fp16 }
    let g2dOk : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", x2Ty)]
      nodes := #[
        { name := "w", op := .const wPay, inputs := #[], outputs := #[(1, wTy)] },
        { name := "b", op := .const bPay, inputs := #[], outputs := #[(2, { shape := #[16], dtype := .f32 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(3, x2Ty)] },
        { name := "a", op := .elemBinary .add, inputs := #[3, 2], outputs := #[(4, x2Ty)] }
      ]
      outputs := #[4]
    }
    let (g2dOkF, _, _) ← coreFuse g2dOk
    if g2dOkF.nodes.any (fun nd => nd.op == .elemBinary .add) then
      throw "2D Conv [1, 16] + [16] Add should have folded into Conv bias"
  ))


  tasks := tasks.push (fun () => checkErr "c1 reg neg: rank-increasing scalar-constant elemBinary layout desync rejected" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", { shape := #[1, 8], dtype := .fp16 })]
      nodes := #[
        { name := "c", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, { shape := #[1, 1, 1, 1], dtype := .f32 })] },
        { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, { shape := #[1, 1, 1, 8], dtype := .fp16 })] }
      ]
      outputs := #[2]
    }
    Vane.Backend.LayoutSelect.lowerCoreToAne g
  ) "changes physical layout")


  tasks := tasks.push (fun () => checkOk "c1 reg: CoreFuse skips overflowing MatMul scale & continues; ViewSimplify preserves rank-mismatched Transpose" (do
    let mTy : TensorType := { shape := #[2, 4, 4], dtype := .fp16 }
    let g2Mm : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "a", mTy), (1, "b", mTy)]
      nodes := #[
        { name := "mm1", op := .matmul false false f16PosOne, inputs := #[0, 1], outputs := #[(2, mTy)] },
        { name := "c_ovf", op := .const (.f32 #[1.0e10]), inputs := #[], outputs := #[(3, { shape := #[1], dtype := .f32 })] },
        { name := "mul1", op := .elemBinary .mul, inputs := #[2, 3], outputs := #[(4, mTy)] },
        { name := "mm2", op := .matmul false false f16PosOne, inputs := #[0, 1], outputs := #[(5, mTy)] },
        { name := "c_ok", op := .const (.f32 #[0.25]), inputs := #[], outputs := #[(6, { shape := #[1], dtype := .f32 })] },
        { name := "mul2", op := .elemBinary .mul, inputs := #[5, 6], outputs := #[(7, mTy)] },
        { name := "sum", op := .elemBinary .add, inputs := #[4, 7], outputs := #[(8, mTy)] }
      ]
      outputs := #[8]
    }
    let (_, _, mmCnt) ← coreFuse g2Mm
    if mmCnt != 1 then
      throw s!"expected second MatMul to fold after skipping overflowing first MatMul scale, got mmCnt={mmCnt}"

    -- ruleTransposeId must NOT fire when perm rank != input rank
    let gBadRank : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", { shape := #[1, 8, 4, 4], dtype := .fp16 })]
      nodes := #[
        { name := "tr_bad", op := .transpose #[0, 1], inputs := #[0], outputs := #[(1, { shape := #[1, 8, 4, 4], dtype := .fp16 })] }
      ]
      outputs := #[1]
    }
    if (ruleTransposeId.apply gBadRank).isSome then
      throw "ruleTransposeId must not fire when perm.size != input rank"
  ))


  tasks := tasks.push (fun () => checkErr "c1 reg neg: HighOp.rmsNorm rejects incompatible constant Scale shape" (do
    let ty : TensorType := { shape := #[1, 8, 4, 32], dtype := .fp16 }
    let gHigh : SSAGraph HighOp := {
      target := .h17
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "bad_gamma", op := .core (.const (.f32 (Array.replicate 16 1.0))), inputs := #[],
          outputs := #[(1, { shape := #[16], dtype := .fp16 })] },
        { name := "rms", op := .rmsNorm (-1) 1.0e-5 true, inputs := #[0, 1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    runStandardPipeline gHigh {}
  ) "RMSNorm Scale shape")


  tasks := tasks.push (fun () => checkErr "c1 reg neg: LayoutSelect rejects rank-3 input on CoreOp.conv" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", { shape := #[4, 4, 16], dtype := .fp16 })]
      nodes := #[
        { name := "w", op := .const (.f32 (mkDetF32 (16 * 16) 0.05)), inputs := #[],
          outputs := #[(1, { shape := #[16, 16, 1, 1], dtype := .f32 })] },
        { name := "c", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1],
          outputs := #[(2, { shape := #[4, 4, 16], dtype := .fp16 })] }
      ]
      outputs := #[2]
    }
    Vane.Backend.LayoutSelect.lowerCoreToAne g
  ) "conv requires 4D")


  tasks := tasks.push (fun () => checkErr "c1 reg neg: LayoutSelect rejects CoreOp.slice with mismatched param length" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", { shape := #[1, 8, 4, 4], dtype := .fp16 })]
      nodes := #[
        { name := "sl", op := .slice #[0, 0] #[1, 4] #[1, 1], inputs := #[0],
          outputs := #[(1, { shape := #[1, 4, 4, 4], dtype := .fp16 })] }
      ]
      outputs := #[1]
    }
    Vane.Backend.LayoutSelect.lowerCoreToAne g
  ) "slice params length mismatch")


  runTasks parallel tasks

end TensorIRTests
