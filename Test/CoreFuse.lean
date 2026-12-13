module

public import Test.Harness
import Vane.IR.Passes.CoreFuse

-- ============================================================================
-- V2 CoreFuse Declarative Rewrite & Soundness Guard Tests
-- ============================================================================

namespace CoreFuseTests

open Vane.IR
open Vane.Conv
open Vane.Lut
open Vane.Quant

private def dummyFp16Const (n : Nat) : ConstPayload :=
  .fp16 (ByteArray.mk (Array.replicate (2 * n) 0))

private def dummyQuantSpec (cout cin : Nat) : QuantWeightSpec :=
  { format := .int8
    codes := ByteArray.mk (Array.replicate (cout * cin) 0)
    scales := Array.replicate cout 1.0 }

public def runCoreFuseTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  let ty4d : TensorType := { shape := #[1, 16, 4, 4], dtype := .fp16 }
  let ty4dDiffShape : TensorType := { shape := #[1, 16, 2, 8], dtype := .fp16 }
  let ty4dF32 : TensorType := { shape := #[1, 16, 4, 4], dtype := .f32 }
  let wTy : TensorType := { shape := #[16, 16, 1, 1], dtype := .fp16 }
  let wQuantTy : TensorType := { shape := #[16, 16, 1, 1], dtype := .i8 }

  -- 1. SiLU fusion: Mul(x, Sigmoid(x)) -> lut (.lut .silu)
  tasks := tasks.push (fun () => checkOk "v2 corefuse: SiLU fuses Mul(x, Sigmoid(x))" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "sig", op := .lut (.lut .sigmoid), inputs := #[0], outputs := #[(1, ty4d)] },
        { name := "mul", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, ty4d)] }
      ]
      outputs := #[2]
    }
    validateGraph g
    let g' := fuseSiluCore g
    validateGraph g'
    if g'.nodes.size != 1 then
      throw s!"expected 1 node after SiLU fusion, got {g'.nodes.size}"
    if g'.nodes[0]!.op != .lut (.lut .silu) || g'.nodes[0]!.inputs != #[0] then
      throw s!"expected lut(silu)(0), got {g'.nodes[0]!.op.pretty}({g'.nodes[0]!.inputs.toList})"
  ))

  -- 2. SiLU fusion: swapped operand order Mul(Sigmoid(x), x) -> lut (.lut .silu)
  tasks := tasks.push (fun () => checkOk "v2 corefuse: SiLU fuses Mul(Sigmoid(x), x) (swapped operands)" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "sig", op := .lut (.lut .sigmoid), inputs := #[0], outputs := #[(1, ty4d)] },
        { name := "mul", op := .elemBinary .mul, inputs := #[1, 0], outputs := #[(2, ty4d)] }
      ]
      outputs := #[2]
    }
    validateGraph g
    let g' := fuseSiluCore g
    validateGraph g'
    if g'.nodes.size != 1 then
      throw s!"expected 1 node after swapped SiLU fusion, got {g'.nodes.size}"
    if g'.nodes[0]!.op != .lut (.lut .silu) || g'.nodes[0]!.inputs != #[0] then
      throw s!"expected lut(silu)(0), got {g'.nodes[0]!.op.pretty}({g'.nodes[0]!.inputs.toList})"
  ))

  -- 3. SiLU negative: multi-consumer Sigmoid must NOT fuse
  tasks := tasks.push (fun () => checkOk "v2 corefuse: SiLU rejects multi-consumer Sigmoid" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "sig", op := .lut (.lut .sigmoid), inputs := #[0], outputs := #[(1, ty4d)] },
        { name := "mul", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "add", op := .elemBinary .add, inputs := #[1, 2], outputs := #[(3, ty4d)] }
      ]
      outputs := #[3]
    }
    validateGraph g
    let g' := fuseSiluCore g
    validateGraph g'
    if g'.nodes.size != 3 then
      throw s!"expected 3 nodes (no SiLU fusion on multi-consumer sigmoid), got {g'.nodes.size}"
    if g'.nodes[1]!.op != .elemBinary .mul then
      throw s!"expected mul preserved, got {g'.nodes[1]!.op.pretty}"
  ))

  -- 4. SiLU negative: type/shape mismatch guard (sigTy != outTy)
  tasks := tasks.push (fun () => checkOk "v2 corefuse: SiLU rejects mismatched sig/mul types" (do
    let gShape : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "sig", op := .lut (.lut .sigmoid), inputs := #[0], outputs := #[(1, ty4d)] },
        { name := "mul", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, ty4dDiffShape)] }
      ]
      outputs := #[2]
    }
    validateGraph gShape
    let gShape' := fuseSiluCore gShape
    validateGraph gShape'
    if gShape'.nodes.size != 2 || gShape'.nodes[1]!.op != .elemBinary .mul then
      throw s!"expected shape-mismatched SiLU not fused, got {gShape'.nodes.size} nodes"

    let gDtype : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "sig", op := .lut (.lut .sigmoid), inputs := #[0], outputs := #[(1, ty4dF32)] },
        { name := "mul", op := .elemBinary .mul, inputs := #[0, 1], outputs := #[(2, ty4d)] }
      ]
      outputs := #[2]
    }
    validateGraph gDtype
    let gDtype' := fuseSiluCore gDtype
    validateGraph gDtype'
    if gDtype'.nodes.size != 2 || gDtype'.nodes[1]!.op != .elemBinary .mul then
      throw s!"expected dtype-mismatched SiLU not fused, got {gDtype'.nodes.size} nodes"
  ))

  -- 5. Conv+Act fusion: Conv + ReLU and Conv + LUT (.silu)
  tasks := tasks.push (fun () => checkOk "v2 corefuse: Conv+ReLU and Conv+LUT fuse with exact count" (do
    let gRelu : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "w", op := .const (dummyFp16Const 256), inputs := #[], outputs := #[(1, wTy)] },
        { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "r0", op := .lut .relu, inputs := #[2], outputs := #[(3, ty4d)] }
      ]
      outputs := #[3]
    }
    validateGraph gRelu
    let (gRelu', cntRelu) := fuseConvActCore gRelu
    validateGraph gRelu'
    if cntRelu != 1 then
      throw s!"expected Conv+ReLU fused count 1, got {cntRelu}"
    if gRelu'.nodes.size != 2 then
      throw s!"expected 2 nodes after Conv+ReLU fusion, got {gRelu'.nodes.size}"
    if gRelu'.nodes[1]!.op != .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu then
      throw s!"expected fused conv(..., .relu), got {gRelu'.nodes[1]!.op.pretty}"

    let gLut : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "w", op := .const (dummyFp16Const 256), inputs := #[], outputs := #[(1, wTy)] },
        { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "s0", op := .lut (.lut .silu), inputs := #[2], outputs := #[(3, ty4d)] }
      ]
      outputs := #[3]
    }
    validateGraph gLut
    let (gLut', cntLut) := fuseConvActCore gLut
    validateGraph gLut'
    if cntLut != 1 then
      throw s!"expected Conv+LUT(silu) fused count 1, got {cntLut}"
    if gLut'.nodes.size != 2 then
      throw s!"expected 2 nodes after Conv+LUT(silu) fusion, got {gLut'.nodes.size}"
    if gLut'.nodes[1]!.op != .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut .silu) then
      throw s!"expected fused conv(..., .lut .silu), got {gLut'.nodes[1]!.op.pretty}"
  ))

  -- 6. Conv+Act M8A guard: int8+silu/relu & pal4+exp fuse; int8+exp, int8+rsqrt(0.001), pal4+rsqrt(0.001) stay unfused
  tasks := tasks.push (fun () => checkOk "v2 corefuse: Conv+Act M8A guard fuses legal quant/pal LUTs and blocks pre-scaled int8 & shifted LUTs" (do
    let qSpec := dummyQuantSpec 16 16
    let qPalSpec : QuantWeightSpec := {
      format := .pal 4
      codes := ByteArray.mk (Array.replicate 256 0)
      scales := #[]
      scalePexp := 0
      storedScales := #[]
      zeroPoints := none
      palette := Array.replicate 16 0x3c00
    }
    let wPalTy : TensorType := { shape := #[16, 16, 1, 1], dtype := .pal 4 }
    let mkQuantActGraph (q : QuantWeightSpec) (qTy : TensorType) (actSpec : NeActSpec) : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "wq", op := .const (.quant q), inputs := #[], outputs := #[(1, qTy)] },
        { name := "wdq", op := .dequantize q.format, inputs := #[1], outputs := #[(2, wTy)] },
        { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 2], outputs := #[(3, ty4d)] },
        { name := "a0", op := .lut actSpec, inputs := #[3], outputs := #[(4, ty4d)] }
      ]
      outputs := #[4]
    }
    -- int8 + silu fuses
    let gI8Silu := mkQuantActGraph qSpec wQuantTy (.lut .silu)
    validateGraph gI8Silu
    let (gI8Silu', cntI8Silu) := fuseConvActCore gI8Silu
    validateGraph gI8Silu'
    if cntI8Silu != 1 || gI8Silu'.nodes.size != 3 ||
        gI8Silu'.nodes[2]!.op != .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut .silu) then
      throw s!"expected int8+silu to fuse, got count={cntI8Silu} nodes={gI8Silu'.nodes.size}"

    -- int8 + exp (preScaleBits != 0x3c00) blocked
    let gI8Exp := mkQuantActGraph qSpec wQuantTy (.lut .exp)
    validateGraph gI8Exp
    let (gI8Exp', cntI8Exp) := fuseConvActCore gI8Exp
    validateGraph gI8Exp'
    if cntI8Exp != 0 || gI8Exp'.nodes.size != 4 then
      throw s!"expected int8+exp to stay unfused, got count={cntI8Exp} nodes={gI8Exp'.nodes.size}"

    -- int8 + rsqrt(0.001) (shifted LUT) blocked
    let gI8Rsqrt := mkQuantActGraph qSpec wQuantTy (.lut (.rsqrt 0.001))
    validateGraph gI8Rsqrt
    let (gI8Rsqrt', cntI8Rsqrt) := fuseConvActCore gI8Rsqrt
    validateGraph gI8Rsqrt'
    if cntI8Rsqrt != 0 || gI8Rsqrt'.nodes.size != 4 then
      throw s!"expected int8+rsqrt(0.001) to stay unfused, got count={cntI8Rsqrt} nodes={gI8Rsqrt'.nodes.size}"

    -- pal4 + exp (preScaleBits = 0x3dc5, unshifted) fuses
    let gPalExp := mkQuantActGraph qPalSpec wPalTy (.lut .exp)
    validateGraph gPalExp
    let (gPalExp', cntPalExp) := fuseConvActCore gPalExp
    validateGraph gPalExp'
    if cntPalExp != 1 || gPalExp'.nodes.size != 3 ||
        gPalExp'.nodes[2]!.op != .conv 1 1 1 1 #[0, 0, 0, 0] 1 false (.lut .exp) then
      throw s!"expected pal4+exp to fuse, got count={cntPalExp} nodes={gPalExp'.nodes.size}"

    -- pal4 + rsqrt(0.001) (shifted LUT) blocked
    let gPalRsqrt := mkQuantActGraph qPalSpec wPalTy (.lut (.rsqrt 0.001))
    validateGraph gPalRsqrt
    let (gPalRsqrt', cntPalRsqrt) := fuseConvActCore gPalRsqrt
    validateGraph gPalRsqrt'
    if cntPalRsqrt != 0 || gPalRsqrt'.nodes.size != 4 then
      throw s!"expected pal4+rsqrt(0.001) to stay unfused, got count={cntPalRsqrt} nodes={gPalRsqrt'.nodes.size}"

    -- int8 + relu fuses
    let gQuantRelu := mkQuantActGraph qSpec wQuantTy .relu
    validateGraph gQuantRelu
    let (gQR', cntQR) := fuseConvActCore gQuantRelu
    validateGraph gQR'
    if cntQR != 1 || gQR'.nodes.size != 3 then
      throw s!"expected dequantize+ReLU to fuse, got count={cntQR} nodes={gQR'.nodes.size}"
    if gQR'.nodes[2]!.op != .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu then
      throw s!"expected fused conv(..., .relu), got {gQR'.nodes[2]!.op.pretty}"
  ))

  -- 7. Conv+Act negative: convOutTy != actOutTy (shape mismatch & dtype mismatch) must NOT fuse
  tasks := tasks.push (fun () => checkOk "v2 corefuse: Conv+Act rejects convOutTy != actOutTy" (do
    let gShape : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "w", op := .const (dummyFp16Const 256), inputs := #[], outputs := #[(1, wTy)] },
        { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "r0", op := .lut .relu, inputs := #[2], outputs := #[(3, ty4dDiffShape)] }
      ]
      outputs := #[3]
    }
    validateGraph gShape
    let (gShape', cntShape) := fuseConvActCore gShape
    validateGraph gShape'
    if cntShape != 0 || gShape'.nodes.size != 3 then
      throw s!"expected shape-mismatched Conv+ReLU not fused, got count={cntShape} nodes={gShape'.nodes.size}"

    let gDtype : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "w", op := .const (dummyFp16Const 256), inputs := #[], outputs := #[(1, wTy)] },
        { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "r0", op := .lut .relu, inputs := #[2], outputs := #[(3, ty4dF32)] }
      ]
      outputs := #[3]
    }
    validateGraph gDtype
    let (gDtype', cntDtype) := fuseConvActCore gDtype
    validateGraph gDtype'
    if cntDtype != 0 || gDtype'.nodes.size != 3 then
      throw s!"expected dtype-mismatched Conv+ReLU not fused, got count={cntDtype} nodes={gDtype'.nodes.size}"
  ))

  -- 8. Conv+Act negative & multi-layer exact count: .copy rejected, multi-consumer rejected, 2/3 fuse
  tasks := tasks.push (fun () => checkOk "v2 corefuse: Conv+Act exact fusion count across mixed chain" (do
    let g : SSAGraph CoreOp := {
      target := .h17
      inputs := #[(0, "x", ty4d)]
      nodes := #[
        { name := "w", op := .const (dummyFp16Const 256), inputs := #[], outputs := #[(1, wTy)] },
        -- Layer 1: Conv + ReLU -> fuses (#1)
        { name := "c1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, ty4d)] },
        { name := "r1", op := .lut .relu, inputs := #[2], outputs := #[(3, ty4d)] },
        -- Layer 2: Conv + copy -> must NOT fuse
        { name := "c2", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[3, 1], outputs := #[(4, ty4d)] },
        { name := "cp2", op := .lut .copy, inputs := #[4], outputs := #[(5, ty4d)] },
        -- Layer 3: Conv + gelu -> fuses (#2), followed by extra relu which must NOT fuse onto already-fused conv
        { name := "c3", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[5, 1], outputs := #[(6, ty4d)] },
        { name := "g3", op := .lut (.lut .gelu), inputs := #[6], outputs := #[(7, ty4d)] },
        { name := "r3", op := .lut .relu, inputs := #[7], outputs := #[(8, ty4d)] }
      ]
      outputs := #[8]
    }
    validateGraph g
    let (g', cnt) := fuseConvActCore g
    validateGraph g'
    if cnt != 2 then
      throw s!"expected exact fused count 2, got {cnt}"
    if g'.nodes.size != 6 then
      throw s!"expected 6 nodes after fusing 2 of 3 layers, got {g'.nodes.size}"
  ))

  runTasks parallel tasks

end CoreFuseTests
