module

public import Test.Harness
import Test.V2StrictVerified.Common
import Vane.Spec.FrozenFusion

open Vane.Float16
open Vane.Hwx
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Graph
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# Slice 2: Verified Full L1 Fusion Tests under `--strict-verified`

Exercises:
1. Bit-exact `Conv + Act` fusion (`relu`, PWL `relu6`/`abs`/`clip`, `generalLut`
   `gelu`/`silu`/`sigmoid`/`tanh`/`exp`/`rsqrt(0)`) on edge inputs including `±Inf`,
   `-0.0`, and subnormals: `unfused coreFp16Sem == fused coreFp16Sem == Machine.runProgram HWX`
   bit-for-bit.
2. Bit-exact 4D `MatMul + Transpose [0, 1, 3, 2]` fusion (both RHS and LHS folds, including NaN,
   `±Inf`, `-0.0`, and subnormals): `unfused coreFp16Sem == fused coreFp16Sem == Machine.runProgram HWX`
   bit-for-bit.
3. End-to-end ONNX `--strict-verified` v1-parity fusion suite (C1–C5):
   - C1: `Conv + BatchNorm + ReLU` → 1 task (matching v1), bit-exact vs post-fusion `coreFp16Sem`,
     matching finiteness and within 2 ULP of unfused `--no-fuse`;
   - C2: `Conv + Add(const [1, C, 1, 1]) + Gelu` → 1 task (verifying 1D bias normalization),
     bit-exact vs post-fusion `coreFp16Sem`;
   - C3: `Conv + x * Sigmoid(x)` → 1 task (`Conv` with `.lut .silu`), matching v1;
   - C4: SDPA `Q @ K^T / sqrt(d)` (4D `Transpose [0, 1, 3, 2]` + `MatMul` + scalar `Div 2.0`) →
     1 `CoreOp.matmul` node and 1 task, matching v1, PLUS numeric pre-fusion vs fused check
     against unfused `Transpose + MatMul + Div(2.0)` (non-zero, finiteness agreement, ≤ 1 ULP);
   - C5: ONNX `--strict-verified` vs `--strict-verified --no-fuse` 0-ULP bit-exact check on
     (a) `Conv + Gelu` and (b) `Conv + Gelu -> HardSigmoid(0.2, 0.0)` (standalone shifted LUT);
   - `--strict-verified --no-fuse` disables fusion on all of the above.
-/

namespace V2StrictVerifiedTests

private def f16UlpDist (a b : UInt16) : Nat :=
  (f16Ord a - f16Ord b).natAbs

private def verifyOnnxCompiledBitExact (label : String)
    (gCore : SSAGraph CoreOp) (hwx : ByteArray) (info : HwxInfo) (seed : Nat) :
    Except String (TensorVal UInt16) := do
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
      pure yCore
    else
      throw s!"{label}: shape mismatch {yCore.shape} vs [1,{d.c},{d.h},{d.w}]"
  else
    throw s!"{label}: lowered coreGraph failed MultiCoreDagGraph"

/-- Suite A: Bit-exact `Conv + Act` fusion (`relu`, PWL, generalLut) over edge fp16 inputs
    including `±Inf`, `-0.0`, and subnormals. -/
private def checkBitExactConvActFusionSuite : Except String Unit := do
  let edgeWords : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x3800, 0xb800,
    0x3c00, 0xbc00, 0x4200, 0xc200, 0x7bff, 0xfbff, 0x7c00, 0xfc00
  ]
  let d : TensorDims := { c := 2, h := 2, w := 4 }
  let tEdge : Tensor UInt16 d := fun ch r col =>
    edgeWords.getD (ch.val * 8 + r.val * 4 + col.val) 0x0000
  let envEdge : Env UInt16 := Env.set Env.empty 0 (tensorToTensorVal d tEdge)
  -- Weights that preserve edge values including ±Inf, -0.0, subnormals, and large magnitudes
  let wBytes := u16ArrayToBytes #[0x3c00, 0x0000, 0x0000, 0x4000]
  let bBytes := u16ArrayToBytes #[0x0000, 0x8000]
  let acts : Array (String × NeActSpec) := #[
    ("relu", .relu),
    ("relu6", .lut .relu6),
    ("abs", .lut .abs),
    ("clip", .lut (.clip (-1.5) 2.5)),
    ("gelu", .lut .gelu),
    ("silu", .lut .silu),
    ("sigmoid", .lut .sigmoid),
    ("tanh", .lut .tanh),
    ("exp", .lut .exp),
    ("rsqrt0", .lut (.rsqrt 0.0))
  ]
  -- Negative checks: shifted LUTs and sub-1.0 preScale LUTs must NOT be classified as bit-exact
  let nonBitExactActs : Array (String × NeActSpec) := #[
    ("hard_sigmoid(0.2, 0.0)", .lut (.hardSigmoid 0.2 0.0)),
    ("rsqrt(1e-3)", .lut (.rsqrt 1e-3)),
    ("scaled_tanh(1.0, 1e-6)", .lut (.scaledTanh 1.0 1e-6))
  ]
  for (actName, neAct) in nonBitExactActs do
    if isBitExactConvAct neAct then
      throw s!"convAct suite: expected isBitExactConvAct {actName} = false"

  for (actName, neAct) in acts do
    if !isBitExactConvAct neAct then
      throw s!"convAct suite: expected isBitExactConvAct {actName} = true"
    for hasBias in #[false, true] do
      let nodes : Array (IRNode CoreOp) :=
        if hasBias then #[
          { name := "w", op := .const (.fp16 wBytes), inputs := #[],
            outputs := #[(1, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 bBytes), inputs := #[],
            outputs := #[(2, { shape := #[2], dtype := .fp16 })] },
          { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
            inputs := #[0, 1, 2], outputs := #[(3, mkTy 2 2 4)] },
          { name := "act", op := .lut neAct,
            inputs := #[3], outputs := #[(4, mkTy 2 2 4)] }
        ] else #[
          { name := "w", op := .const (.fp16 wBytes), inputs := #[],
            outputs := #[(1, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
          { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
            inputs := #[0, 1], outputs := #[(3, mkTy 2 2 4)] },
          { name := "act", op := .lut neAct,
            inputs := #[3], outputs := #[(4, mkTy 2 2 4)] }
        ]
      let gUnfused : SSAGraph CoreOp := {
        target := .h16
        inputs := #[(0, "x", mkTy 2 2 4)]
        nodes := nodes
        outputs := #[4]
      }
      let (gFused, fusedCnt) := fuseConvActCore gUnfused
      if fusedCnt != 1 then
        throw s!"convAct/{actName}/bias={hasBias}: expected fusedCnt=1, got {fusedCnt}"
      let some [yUnfused] := evalGraphOutputs coreFp16Sem gUnfused envEdge
        | throw s!"convAct/{actName}/bias={hasBias}: unfused evalGraphOutputs failed"
      let some [yFused] := evalGraphOutputs coreFp16Sem gFused envEdge
        | throw s!"convAct/{actName}/bias={hasBias}: fused evalGraphOutputs failed"
      if hEq : yUnfused.shape = yFused.shape then
        for hIdx : i in [:shapeProd yUnfused.shape] do
          let u := yUnfused.data ⟨i, hIdx.upper⟩
          let f := yFused.data ⟨i, hEq ▸ hIdx.upper⟩
          if u != f then
            throw s!"convAct/{actName}/bias={hasBias}: coreFp16Sem mismatch at {i}: unfused={u}, fused={f}"
      else
        throw s!"convAct/{actName}/bias={hasBias}: shape mismatch"
      let (_, _, cm) ← checkStrictE2EWithEnv s!"convAct/{actName}/bias={hasBias}" gFused envEdge
      if cm.verifySummary.total != 1 then
        throw s!"convAct/{actName}/bias={hasBias}: expected 1 fused HWX task, got {cm.verifySummary.total}"

  -- Narrowed `GraphBitExactConvActs`: `Conv + Gelu` followed by standalone shifted `rsqrt(1e-3)`
  -- (standalone shifted LUT is NOT fed by an unfused Conv, so pre-fusion == fused == HWX 0-ULP)
  let gConvGeluPlusRsqrt : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "x", mkTy 2 2 4)]
    nodes := #[
      { name := "w", op := .const (.fp16 wBytes), inputs := #[],
        outputs := #[(1, { shape := #[2, 2, 1, 1], dtype := .fp16 })] },
      { name := "b", op := .const (.fp16 bBytes), inputs := #[],
        outputs := #[(2, { shape := #[2], dtype := .fp16 })] },
      { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
        inputs := #[0, 1, 2], outputs := #[(3, mkTy 2 2 4)] },
      { name := "gelu", op := .lut (.lut .gelu),
        inputs := #[3], outputs := #[(4, mkTy 2 2 4)] },
      { name := "rsqrt_standalone", op := .lut (.lut (.rsqrt 1e-3)),
        inputs := #[4], outputs := #[(5, mkTy 2 2 4)] }
    ]
    outputs := #[5]
  }
  let (gCgrFused, cgrCnt) := fuseConvActCore gConvGeluPlusRsqrt
  if cgrCnt != 1 then
    throw s!"convAct/gelu+standalone-rsqrt(1e-3): expected fusedCnt=1, got {cgrCnt}"
  let some [yCgrUnf] := evalGraphOutputs coreFp16Sem gConvGeluPlusRsqrt envEdge
    | throw "convAct/gelu+standalone-rsqrt(1e-3): unfused evalGraphOutputs failed"
  let some [yCgrFus] := evalGraphOutputs coreFp16Sem gCgrFused envEdge
    | throw "convAct/gelu+standalone-rsqrt(1e-3): fused evalGraphOutputs failed"
  if hEq : yCgrUnf.shape = yCgrFus.shape then
    for hIdx : i in [:shapeProd yCgrUnf.shape] do
      let u := yCgrUnf.data ⟨i, hIdx.upper⟩
      let f := yCgrFus.data ⟨i, hEq ▸ hIdx.upper⟩
      if u != f then
        throw s!"convAct/gelu+standalone-rsqrt(1e-3): coreFp16Sem mismatch at {i}: unfused={u}, fused={f}"
  else
    throw "convAct/gelu+standalone-rsqrt(1e-3): shape mismatch"
  let (_, _, cmCgr) ← checkStrictMultiE2E "convAct/gelu+standalone-rsqrt(1e-3)" gCgrFused 935
  if cmCgr.verifySummary.total != 2 then
    throw s!"convAct/gelu+standalone-rsqrt(1e-3): expected 2 HWX tasks (fused conv+gelu + standalone rsqrt), got {cmCgr.verifySummary.total}"

/-- Suite B: Bit-exact 4D `MatMul + Transpose [0, 1, 3, 2]` fusion (RHS and LHS folds, including
    NaN, `±Inf`, `-0.0`, and subnormals). -/
private def checkBitExactMatmulTranspose4DSuite : Except String Unit := do
  let edgeWords : Array UInt16 := #[
    0x0000, 0x8000, 0x0001, 0x8001, 0x3800, 0xb800, 0x3c00, 0xbc00,
    0x4000, 0xc000, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00, 0x7c01
  ]
  -- 1. RHS fold: a:[1, 2, 2, 4] @ transpose(b:[1, 2, 3, 4], [0,1,3,2]) -> [1, 2, 2, 3]
  let dA : TensorDims := { c := 2, h := 2, w := 4 }
  let dBOrig : TensorDims := { c := 2, h := 3, w := 4 }
  let tA : Tensor UInt16 dA := fun ch r col =>
    edgeWords.getD ((ch.val * 8 + r.val * 4 + col.val) % edgeWords.size) 0x3c00
  let tBOrig : Tensor UInt16 dBOrig := fun ch r col =>
    edgeWords.getD ((ch.val * 12 + r.val * 4 + col.val + 5) % edgeWords.size) 0x3800
  let envRhs : Env UInt16 :=
    Env.set (Env.set Env.empty 0 (tensorToTensorVal dA tA)) 1 (tensorToTensorVal dBOrig tBOrig)
  let gRhsUnfused : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 2 4), (1, "b", mkTy 2 3 4)]
    nodes := #[
      { name := "tr_b", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, mkTy 2 4 3)] },
      { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, mkTy 2 2 3)] }
    ]
    outputs := #[3]
  }
  let (gRhsFused, rhsCnt) ← fuseMatmulCore gRhsUnfused
  if rhsCnt != 1 || gRhsFused.nodes.size != 1 then
    throw s!"matmul4d-rhs: expected 1 fold & 1 node, got cnt={rhsCnt}, nodes={gRhsFused.nodes.size}"
  let some [yRhsUnf] := evalGraphOutputs coreFp16Sem gRhsUnfused envRhs
    | throw "matmul4d-rhs: unfused evalGraphOutputs failed"
  let some [yRhsFus] := evalGraphOutputs coreFp16Sem gRhsFused envRhs
    | throw "matmul4d-rhs: fused evalGraphOutputs failed"
  if hEq : yRhsUnf.shape = yRhsFus.shape then
    for hIdx : i in [:shapeProd yRhsUnf.shape] do
      let u := yRhsUnf.data ⟨i, hIdx.upper⟩
      let f := yRhsFus.data ⟨i, hEq ▸ hIdx.upper⟩
      if u != f then
        throw s!"matmul4d-rhs: coreFp16Sem mismatch at {i}: unfused={u}, fused={f}"
  else
    throw "matmul4d-rhs: shape mismatch"
  let (_, _, cmRhs) ← checkStrictE2EWithEnv "matmul4d-rhs-fused" gRhsFused envRhs
  if cmRhs.verifySummary.total == 0 then
    throw "matmul4d-rhs: expected >0 HWX tasks"

  -- 2. LHS fold: transpose(a:[1, 2, 4, 2], [0,1,3,2]) @ b:[1, 2, 4, 3] -> [1, 2, 2, 3]
  let dAOrig : TensorDims := { c := 2, h := 4, w := 2 }
  let dB : TensorDims := { c := 2, h := 4, w := 3 }
  let tAOrig : Tensor UInt16 dAOrig := fun ch r col =>
    edgeWords.getD ((ch.val * 8 + r.val * 2 + col.val + 3) % edgeWords.size) 0x3c00
  let tB : Tensor UInt16 dB := fun ch r col =>
    edgeWords.getD ((ch.val * 12 + r.val * 3 + col.val + 7) % edgeWords.size) 0x3800
  let envLhs : Env UInt16 :=
    Env.set (Env.set Env.empty 0 (tensorToTensorVal dAOrig tAOrig)) 1 (tensorToTensorVal dB tB)
  let gLhsUnfused : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(0, "a", mkTy 2 4 2), (1, "b", mkTy 2 4 3)]
    nodes := #[
      { name := "tr_a", op := .transpose #[0, 1, 3, 2], inputs := #[0], outputs := #[(2, mkTy 2 2 4)] },
      { name := "mm", op := .matmul false false 0x3c00, inputs := #[2, 1], outputs := #[(3, mkTy 2 2 3)] }
    ]
    outputs := #[3]
  }
  let (gLhsFused, lhsCnt) ← fuseMatmulCore gLhsUnfused
  if lhsCnt != 1 || gLhsFused.nodes.size != 1 then
    throw s!"matmul4d-lhs: expected 1 fold & 1 node, got cnt={lhsCnt}, nodes={gLhsFused.nodes.size}"
  let some [yLhsUnf] := evalGraphOutputs coreFp16Sem gLhsUnfused envLhs
    | throw "matmul4d-lhs: unfused evalGraphOutputs failed"
  let some [yLhsFus] := evalGraphOutputs coreFp16Sem gLhsFused envLhs
    | throw "matmul4d-lhs: fused evalGraphOutputs failed"
  if hEq : yLhsUnf.shape = yLhsFus.shape then
    for hIdx : i in [:shapeProd yLhsUnf.shape] do
      let u := yLhsUnf.data ⟨i, hIdx.upper⟩
      let f := yLhsFus.data ⟨i, hEq ▸ hIdx.upper⟩
      if u != f then
        throw s!"matmul4d-lhs: coreFp16Sem mismatch at {i}: unfused={u}, fused={f}"
  else
    throw "matmul4d-lhs: shape mismatch"
  let (_, _, cmLhs) ← checkStrictE2EWithEnv "matmul4d-lhs-fused" gLhsFused envLhs
  if cmLhs.verifySummary.total == 0 then
    throw "matmul4d-lhs: expected >0 HWX tasks"

/-- Suite C: End-to-end ONNX `--strict-verified` v1-parity fusion suite. -/
private def checkOnnxStrictVerifiedFusionParitySuite : Except String Unit := do
  let wConv : Array Float := Array.ofFn (n := 16) fun i =>
    if i.val % 2 == 0 then 0.25 else -0.125
  let bConv : Array Float := #[0.1, -0.2, 0.3, 0.05]

  -- C1. `Conv + BatchNorm + ReLU` -> 1 task under `--strict-verified` (matching v1).
  --     Note: Conv+BN f64 affine folding intentionally alters intermediate fp16 rounding in general;
  --     post-fusion `coreFp16Sem == HWX` is 0-ULP bit-exact, `--no-fuse` is verified 0-ULP bit-exact
  --     against unfused `coreFp16Sem` separately, and the <= 2 ULP check below is empirical here.
  let gBnRelu := pbGraph "onnx_conv_bn_relu"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv,
      pbF32Tensor "scale" #[4] #[1.2, 0.8, 1.5, 0.5],
      pbF32Tensor "bn_b" #[4] #[0.05, -0.1, 0.2, -0.05],
      pbF32Tensor "mean" #[4] #[0.1, -0.05, 0.0, 0.2],
      pbF32Tensor "var" #[4] #[1.0, 0.75, 1.25, 0.5]]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "BatchNormalization" "bn0" #["c0", "scale", "bn_b", "mean", "var"] #["bn_out"]
        #[pbAttrFloat "epsilon" 1e-5],
      pbNode "Relu" "relu0" #["bn_out"] #["y"]]
  let mBnRelu ← parseOnnx (pbWrapModel 17 gBnRelu)
  let tagErr {α : Type} (tag : String) (e : Except String α) : Except String α :=
    match e with | .ok v => .ok v | .error msg => .error s!"[{tag}] {msg}"
  let coBnV1 ← tagErr "C1-v1" (compileOnnx mBnRelu { target := .h16, strictVerified := false })
  let coBnStrict ← tagErr "C1-strict" (compileOnnx mBnRelu { target := .h16, strictVerified := true })
  if coBnStrict.compiled.taskCount != 1 || coBnStrict.compiled.taskCount != coBnV1.compiled.taskCount then
    throw s!"C1 Conv+BN+ReLU: expected 1 task (v1={coBnV1.compiled.taskCount}), got {coBnStrict.compiled.taskCount}"
  let yBnFused ← verifyOnnxCompiledBitExact "C1-strict-conv-bn-relu"
    coBnStrict.lowered.coreGraph coBnStrict.compiled.hwx coBnStrict.compiled.info 931
  let coBnNoFuse ← tagErr "C1-strict-nofuse" (compileOnnx mBnRelu { target := .h16, strictVerified := true, noFuse := true })
  if coBnNoFuse.lowered.summary.fusedBnCount != 0 || coBnNoFuse.compiled.taskCount <= 1 then
    throw s!"C1 Conv+BN+ReLU --no-fuse: expected 0 BN fusions & >1 tasks, got bn={coBnNoFuse.lowered.summary.fusedBnCount}, tasks={coBnNoFuse.compiled.taskCount}"
  let yBnUnfused ← verifyOnnxCompiledBitExact "C1-strict-nofuse-conv-bn-relu"
    coBnNoFuse.lowered.coreGraph coBnNoFuse.compiled.hwx coBnNoFuse.compiled.info 931
  if hEq : yBnFused.shape = yBnUnfused.shape then
    for hIdx : i in [:shapeProd yBnFused.shape] do
      let vf := yBnFused.data ⟨i, hIdx.upper⟩
      let vu := yBnUnfused.data ⟨i, hEq ▸ hIdx.upper⟩
      if f16IsFinite vf != f16IsFinite vu then
        throw s!"C1 Conv+BN+ReLU: finiteness mismatch at idx {i} (fused={vf}, unfused={vu})"
      if f16IsFinite vf then
        let ulp := f16UlpDist vf vu
        if ulp > 2 then
          throw s!"C1 Conv+BN+ReLU: fused vs unfused ULP={ulp} > 2 at idx {i} (fused={vf}, unfused={vu})"
  else
    throw "C1 Conv+BN+ReLU: fused vs unfused shape mismatch"

  -- C2. `Conv + Add(const [1, C, 1, 1]) + Gelu` -> 1 task under `--strict-verified` (1D bias normalization!)
  let gAddGelu := pbGraph "onnx_conv_add4d_gelu"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b4d" #[1, 4, 1, 1] bConv]
    #[pbNode "Conv" "conv0" #["x", "w"] #["c0"],
      pbNode "Add" "add0" #["c0", "b4d"] #["c1"],
      pbNode "Gelu" "gelu0" #["c1"] #["y"]]
  let mAddGelu ← parseOnnx (pbWrapModel 20 gAddGelu)
  let coAgV1 ← tagErr "C2-v1" (compileOnnx mAddGelu { target := .h16, strictVerified := false })
  let coAgStrict ← tagErr "C2-strict" (compileOnnx mAddGelu { target := .h16, strictVerified := true })
  if coAgStrict.compiled.taskCount != 1 || coAgStrict.compiled.taskCount != coAgV1.compiled.taskCount then
    throw s!"C2 Conv+Add([1,C,1,1])+Gelu: expected 1 task (v1={coAgV1.compiled.taskCount}), got {coAgStrict.compiled.taskCount}"
  let _ ← verifyOnnxCompiledBitExact "C2-strict-conv-add4d-gelu"
    coAgStrict.lowered.coreGraph coAgStrict.compiled.hwx coAgStrict.compiled.info 932
  -- `--strict-verified --no-fuse` disables Conv+Add([1,C,1,1]) fusion and runs unfused const-Add bit-exact (Slice 3!)
  let coAgNoFuseStrict ← tagErr "C2-strict-nofuse" (compileOnnx mAddGelu { target := .h16, strictVerified := true, noFuse := true })
  if coAgNoFuseStrict.lowered.summary.fusedActCount != 0 || coAgNoFuseStrict.compiled.taskCount <= 1 then
    throw s!"C2 Conv+Add([1,C,1,1])+Gelu --strict-verified --no-fuse: expected unfused >1 tasks, got fusedAct={coAgNoFuseStrict.lowered.summary.fusedActCount}, tasks={coAgNoFuseStrict.compiled.taskCount}"
  let _ ← verifyOnnxCompiledBitExact "C2-strict-nofuse-conv-add4d-gelu"
    coAgNoFuseStrict.lowered.coreGraph coAgNoFuseStrict.compiled.hwx coAgNoFuseStrict.compiled.info 932
  let coAgNoFuseV1 ← tagErr "C2-v1-nofuse" (compileOnnx mAddGelu { target := .h16, strictVerified := false, noFuse := true })
  if coAgNoFuseV1.lowered.summary.fusedActCount != 0 || coAgNoFuseV1.compiled.taskCount <= 1 then
    throw s!"C2 Conv+Add([1,C,1,1])+Gelu --no-fuse: expected unfused >1 tasks, got fusedAct={coAgNoFuseV1.lowered.summary.fusedActCount}, tasks={coAgNoFuseV1.compiled.taskCount}"

  -- C3. `Conv + x * Sigmoid(x)` -> 1 task (`Conv` with `.lut .silu`), matching v1
  let gConvSilu := pbGraph "onnx_conv_xsigmoid"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "Sigmoid" "sig0" #["c0"] #["s0"],
      pbNode "Mul" "mul0" #["c0", "s0"] #["y"]]
  let mConvSilu ← parseOnnx (pbWrapModel 17 gConvSilu)
  let coCsV1 ← tagErr "C3-v1" (compileOnnx mConvSilu { target := .h16, strictVerified := false })
  let coCsStrict ← tagErr "C3-strict" (compileOnnx mConvSilu { target := .h16, strictVerified := true })
  if coCsStrict.compiled.taskCount != 1 || coCsStrict.compiled.taskCount != coCsV1.compiled.taskCount then
    throw s!"C3 Conv+x*Sigmoid(x): expected 1 task (v1={coCsV1.compiled.taskCount}), got {coCsStrict.compiled.taskCount}"
  let _ ← verifyOnnxCompiledBitExact "C3-strict-conv-silu"
    coCsStrict.lowered.coreGraph coCsStrict.compiled.hwx coCsStrict.compiled.info 933
  let coCsNoFuse ← tagErr "C3-nofuse" (compileOnnx mConvSilu { target := .h16, strictVerified := true, noFuse := true })
  if coCsNoFuse.compiled.taskCount <= 1 then
    throw s!"C3 Conv+x*Sigmoid(x) --no-fuse: expected >1 tasks, got {coCsNoFuse.compiled.taskCount}"
  let _ ← verifyOnnxCompiledBitExact "C3-nofuse-conv-silu"
    coCsNoFuse.lowered.coreGraph coCsNoFuse.compiled.hwx coCsNoFuse.compiled.info 933

  -- C4. SDPA `Q @ K^T / sqrt(d)` -> 1 `CoreOp.matmul` node under `--strict-verified`, matching v1 task count
  let gSdpa := pbGraph "onnx_sdpa_qkt_scale"
    #[pbVI "q" #[1, 2, 4, 4], pbVI "k" #[1, 2, 4, 4]]
    #[pbVI "y" #[1, 2, 4, 4]]
    #[pbF32Tensor "scale" #[] #[2.0]]
    #[pbNode "Transpose" "tr_k" #["k"] #["kt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
      pbNode "MatMul" "mm0" #["q", "kt"] #["scores"],
      pbNode "Div" "div0" #["scores", "scale"] #["y"]]
  let mSdpa ← parseOnnx (pbWrapModel 17 gSdpa)
  let coSdpaV1 ← tagErr "C4-v1" (compileOnnx mSdpa { target := .h16, strictVerified := false })
  let coSdpaStrict ← tagErr "C4-strict" (compileOnnx mSdpa { target := .h16, strictVerified := true })
  if coSdpaStrict.lowered.coreGraph.nodes.size != 1 ||
     coSdpaStrict.compiled.taskCount != coSdpaV1.compiled.taskCount then
    throw s!"C4 SDPA Q@K^T/sqrt(d): expected 1 core node & taskCount={coSdpaV1.compiled.taskCount}, got nodes={coSdpaStrict.lowered.coreGraph.nodes.size}, tasks={coSdpaStrict.compiled.taskCount}"
  let ySdpaFused ← verifyOnnxCompiledBitExact "C4-strict-sdpa"
    coSdpaStrict.lowered.coreGraph coSdpaStrict.compiled.hwx coSdpaStrict.compiled.info 934
  -- Numeric pre-fusion vs fused check on SDPA `Q @ K^T / 2.0`:
  -- Evaluate unfused `Transpose #[0, 1, 3, 2] + MatMul(scaleBits = 1.0)` under `coreFp16Sem`
  -- on the exact same inputs `(q, k)` as `verifyOnnxCompiledBitExact ... 934`, divide by `2.0`,
  -- and verify non-zero output, finiteness agreement, and <= 1 ULP agreement (catches e.g. Mul vs Div).
  let envSdpa ← mkCoreEnv coSdpaStrict.lowered.coreGraph 934
  if coSdpaStrict.lowered.coreGraph.inputs.size != 2 then
    throw s!"C4 SDPA: expected 2 core graph inputs, got {coSdpaStrict.lowered.coreGraph.inputs.size}"
  let (qId, _, qTy) := coSdpaStrict.lowered.coreGraph.inputs[0]!
  let (kId, _, kTy) := coSdpaStrict.lowered.coreGraph.inputs[1]!
  let ktId := max qId kId + 1
  let mmOutId := ktId + 1
  let gSdpaUnfusedRef : SSAGraph CoreOp := {
    target := .h16
    inputs := #[(qId, "q", qTy), (kId, "k", kTy)]
    nodes := #[
      { name := "tr_k", op := .transpose #[0, 1, 3, 2], inputs := #[kId], outputs := #[(ktId, kTy)] },
      { name := "mm0", op := .matmul false false 0x3c00, inputs := #[qId, ktId], outputs := #[(mmOutId, mkTy 2 4 4)] }
    ]
    outputs := #[mmOutId]
  }
  let some [ySdpaUnfRaw] := evalGraphOutputsMemo gSdpaUnfusedRef envSdpa
    | throw "C4 SDPA: unfused Transpose+MatMul reference evaluation failed"
  if hEq : ySdpaFused.shape = ySdpaUnfRaw.shape then
    let mut nonZeroCnt : Nat := 0
    for hIdx : i in [:shapeProd ySdpaFused.shape] do
      let vf := ySdpaFused.data ⟨i, hIdx.upper⟩
      let raw := ySdpaUnfRaw.data ⟨i, hEq ▸ hIdx.upper⟩
      let vu := floatToF16CanonicalZero (f16ToFloat raw / 2.0)
      if f16IsFinite vf != f16IsFinite vu then
        throw s!"C4 SDPA: fused vs pre-fusion finiteness mismatch at idx {i} (fused={vf}, ref={vu})"
      if f16IsFinite vf then
        if (vf &&& 0x7fff) != 0 then
          nonZeroCnt := nonZeroCnt + 1
        let ulp := f16UlpDist vf vu
        if ulp > 1 then
          throw s!"C4 SDPA: fused vs pre-fusion ULP={ulp} > 1 at idx {i} (fused={vf}, ref={vu})"
    if nonZeroCnt == 0 then
      throw "C4 SDPA: expected non-zero finite outputs in pre-fusion vs fused check"
  else
    throw s!"C4 SDPA: fused vs pre-fusion shape mismatch ({ySdpaFused.shape} vs {ySdpaUnfRaw.shape})"
  -- `--strict-verified --no-fuse` disables MatMul transpose+scale fusion (unfused raw-input Transpose + const Div rejected fail-closed)
  expectErrorContains "C4-strict-nofuse-rejected" "outside the formally verified"
    (compileOnnx mSdpa { target := .h16, strictVerified := true, noFuse := true })
  let coSdpaNoFuseV1 ← tagErr "C4-v1-nofuse" (compileOnnx mSdpa { target := .h16, strictVerified := false, noFuse := true })
  if coSdpaNoFuseV1.lowered.coreGraph.nodes.size <= 1 || coSdpaNoFuseV1.lowered.summary.fusedMatmulCount != 0 then
    throw s!"C4 SDPA --no-fuse: expected unfused graph, got nodes={coSdpaNoFuseV1.lowered.coreGraph.nodes.size}, fusedMm={coSdpaNoFuseV1.lowered.summary.fusedMatmulCount}"

  -- C5. ONNX `--strict-verified` vs `--strict-verified --no-fuse` 0-ULP bit-exact comparison on:
  --     (a) `Conv + Gelu` (pure bit-exact fusion);
  --     (b) `Conv + Gelu -> HardSigmoid(0.2, 0.0)` (bit-exact Conv+Gelu + standalone shifted LUT).
  let gConvGelu := pbGraph "onnx_conv_gelu_bitexact"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "Gelu" "gelu0" #["c0"] #["y"]]
  let mConvGelu ← parseOnnx (pbWrapModel 20 gConvGelu)
  let coCgStrict ← tagErr "C5a-strict" (compileOnnx mConvGelu { target := .h16, strictVerified := true })
  let coCgNoFuse ← tagErr "C5a-strict-nofuse" (compileOnnx mConvGelu { target := .h16, strictVerified := true, noFuse := true })
  if coCgStrict.compiled.taskCount != 1 || coCgNoFuse.compiled.taskCount <= 1 then
    throw s!"C5a Conv+Gelu: expected 1 fused task & >1 unfused tasks, got fused={coCgStrict.compiled.taskCount}, nofuse={coCgNoFuse.compiled.taskCount}"
  let yCgFused ← verifyOnnxCompiledBitExact "C5a-strict-conv-gelu"
    coCgStrict.lowered.coreGraph coCgStrict.compiled.hwx coCgStrict.compiled.info 936
  let yCgNoFuse ← verifyOnnxCompiledBitExact "C5a-strict-nofuse-conv-gelu"
    coCgNoFuse.lowered.coreGraph coCgNoFuse.compiled.hwx coCgNoFuse.compiled.info 936
  if hEq : yCgFused.shape = yCgNoFuse.shape then
    for hIdx : i in [:shapeProd yCgFused.shape] do
      let vf := yCgFused.data ⟨i, hIdx.upper⟩
      let vu := yCgNoFuse.data ⟨i, hEq ▸ hIdx.upper⟩
      if vf != vu then
        throw s!"C5a Conv+Gelu: expected 0-ULP fused vs --no-fuse bit-exact match, got fused={vf} != nofuse={vu} at idx {i}"
  else
    throw "C5a Conv+Gelu: fused vs --no-fuse shape mismatch"

  let gConvGeluHs := pbGraph "onnx_conv_gelu_standalone_hs"
    #[pbVI "x" #[1, 4, 4, 8]]
    #[pbVI "y" #[1, 4, 4, 8]]
    #[pbF32Tensor "w" #[4, 4, 1, 1] wConv,
      pbF32Tensor "b" #[4] bConv]
    #[pbNode "Conv" "conv0" #["x", "w", "b"] #["c0"],
      pbNode "Gelu" "gelu0" #["c0"] #["g0"],
      pbNode "HardSigmoid" "hs0" #["g0"] #["y"] #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.0]]
  let mConvGeluHs ← parseOnnx (pbWrapModel 20 gConvGeluHs)
  let coCghStrict ← tagErr "C5b-strict" (compileOnnx mConvGeluHs { target := .h16, strictVerified := true })
  let coCghNoFuse ← tagErr "C5b-strict-nofuse" (compileOnnx mConvGeluHs { target := .h16, strictVerified := true, noFuse := true })
  if coCghStrict.compiled.taskCount != 2 || coCghNoFuse.compiled.taskCount != 3 then
    throw s!"C5b Conv+Gelu+HardSigmoid: expected 2 fused & 3 unfused tasks, got fused={coCghStrict.compiled.taskCount}, nofuse={coCghNoFuse.compiled.taskCount}"
  let yCghFused ← verifyOnnxCompiledBitExact "C5b-strict-conv-gelu-hs"
    coCghStrict.lowered.coreGraph coCghStrict.compiled.hwx coCghStrict.compiled.info 937
  let yCghNoFuse ← verifyOnnxCompiledBitExact "C5b-strict-nofuse-conv-gelu-hs"
    coCghNoFuse.lowered.coreGraph coCghNoFuse.compiled.hwx coCghNoFuse.compiled.info 937
  if hEq : yCghFused.shape = yCghNoFuse.shape then
    for hIdx : i in [:shapeProd yCghFused.shape] do
      let vf := yCghFused.data ⟨i, hIdx.upper⟩
      let vu := yCghNoFuse.data ⟨i, hEq ▸ hIdx.upper⟩
      if vf != vu then
        throw s!"C5b Conv+Gelu+HardSigmoid: expected 0-ULP fused vs --no-fuse bit-exact match, got fused={vf} != nofuse={vu} at idx {i}"
  else
    throw "C5b Conv+Gelu+HardSigmoid: fused vs --no-fuse shape mismatch"

public def fusionStrictTasks (_parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict Slice 2: bit-exact Conv+Act fusion (relu/PWL/generalLut on ±Inf, -0.0, subnormals)"
    checkBitExactConvActFusionSuite,
  fun () => checkOk "v2-strict Slice 2: bit-exact 4D MatMul+Transpose [0,1,3,2] fusion (LHS & RHS incl. NaN)"
    checkBitExactMatmulTranspose4DSuite,
  fun () => checkOk "v2-strict Slice 2: ONNX --strict-verified v1-parity fusion (Conv+BN+ReLU, Conv+Add([1,C,1,1])+Gelu, Conv+x*Sigmoid(x), SDPA Q@K^T/sqrt(d), plus --no-fuse)"
    checkOnnxStrictVerifiedFusionParitySuite
]

end V2StrictVerifiedTests
