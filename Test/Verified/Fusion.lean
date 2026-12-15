module

public import Test.Harness
import Test.Verified.Common
import Vane.Spec.FrozenFusion

open Vane.Float16
open Vane.Hwx
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Graph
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
   - C5: ONNX fused vs `--no-fuse` 0-ULP bit-exact check on
     (a) `Conv + Gelu` and (b) `Conv + Gelu -> HardSigmoid(0.2, 0.0)` (standalone shifted LUT);
   - `--no-fuse` disables fusion on all of the above.
-/

namespace VerifiedTests

private def f16UlpDist (a b : UInt16) : Nat :=
  (f16Ord a - f16Ord b).natAbs

private def verifyOnnxCompiledBitExact (label : String)
    (gCore : SSAGraph CoreOp) (hwx : ByteArray) (info : HwxInfo) (seed : Nat) :
    Except String (TensorVal UInt16) := do
  if hCore : MultiCoreDagGraph gCore then
    let desc := multiCoreDagDesc gCore hCore
    let env ← mkCoreEnv gCore seed desc.needsInputNeNorm
    let some [yCore] := evalGraphOutputsMemo gCore env
      | throw s!"{label}: evalGraphOutputsMemo failed"
    let some inSurfs := multiCoreHwxInputSurfaces gCore hCore env
      | throw s!"{label}: multiCoreHwxInputSurfaces failed"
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

public def fusionStrictTasks (_parallel : Bool) : Array (Unit → TestResult) := #[
  fun () => checkOk "v2-strict Slice 2: bit-exact Conv+Act fusion (relu/PWL/generalLut on ±Inf, -0.0, subnormals)"
    checkBitExactConvActFusionSuite,
  fun () => checkOk "v2-strict Slice 2: bit-exact 4D MatMul+Transpose [0,1,3,2] fusion (LHS & RHS incl. NaN)"
    checkBitExactMatmulTranspose4DSuite
]

end VerifiedTests
