module

public import Vane.Frontend.VerifiedOpWave4
public import Vane.Spec.FrozenVerifiedOpWave3
public import Vane.IR.Passes.Decompose

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering — Wave 4 (`FrozenVerifiedOpWave4`)

Spec-owned frozen definitions and statement signatures for Phase 3 (`VerifiedOpWave4`, 11 ops):
- Multi-shape typed CoreIR sub-DAG graph builder (`mkWave4CoreGraph`);
- Independent ANE-hardware-exact FP16 operator semantics for all 4 Wave 4 families:
  1. Reductions (7): `ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`,
     `ReduceSumSquare` (covering both `noop_with_empty_axes` 0-step passthrough and `keepdims=1`
     `CoreOp.reduce` lowering);
  2. Softmax (1): `Softmax` (`HighOp.softmax` semantics `wave4HighFp16Sem` plus exact 5-step PE
     `invSum` and 6-step NE channel-sum + LUT `inverse` CoreIR decompositions matching
     `Vane.IR.decomposeGraph` bit-for-bit);
  3. LogSoftmax (1): `LogSoftmax` (non-legacy size-1 exact-zero `linearAct 0 0`, direct 6-step
     CoreIR pipeline, and 4D H-axis `W > 1` C↔H transpose-wrapped 8-step CoreIR pipeline);
  4. ArgMax / ArgMin (2): `ArgMax`, `ArgMin` (size-1 exact-zero, direct 10-step tie-breaking
     CoreIR DAG, and 4D H-axis `W > 1` 11/12-step C↔H transpose-wrapped CoreIR DAGs);
- Proof-carrying per-op Wave 4 certificate (`VerifiedOpWave4Proof`);
- All 13 frozen `Prop` specifications:
  - 8 lowering/registry/non-vacuity specs (`S_wave4_reduce_sound`, `S_wave4_softmax_sound`,
    `S_wave4_logSoftmax_sound`, `S_wave4_argMaxMin_sound`, `S_verifiedOnnxOpsWave4_nodup`,
    `S_verifiedOnnxOpsWave4_disjoint`, `S_verifiedOnnxOpsWave4_complete`, `S_wave4_nonvacuous`);
  - 5 independent mathematical & decomposition-equivalence specs (`S_wave4_natToF16Exact_math`,
    `S_wave4_argMaxMin_math`, `S_wave4_size1_zero_math`, `S_wave4_softmax_decompose_eq`,
    `S_wave4_reduce_axes_shape_math`), pinned in `spec-pins.sha256` and `Test/Audit.lean`.

## Scope & Honest Framing (ANE-Exact Semantics vs. IEEE-754 ONNX Conformance)

**What is proven:** ANE-hardware-exact FP16 lowering soundness of all Wave 4 **runtime** CoreIR/HighIR
lowering templates and fail-closed attribute/shape validators (`lowerVerifiedReduceOp?`,
`lowerVerifiedSoftmaxOp?`, `decomposeWave4SoftmaxSteps?`, `lowerVerifiedLogSoftmaxOp?`,
`lowerVerifiedArgExtremumOp?`, `validateArgExtremumAttrs?`) against `Vane.Spec.coreFp16Sem` and
`wave4HighFp16Sem` bit-for-bit — **NOT** strict IEEE-754 ONNX specification conformance on numerical
rounding, accumulation order, or non-finite edge cases.

**Boundary with compile-time constant folding:** Host-side constant folding in
`Vane/Frontend/Lower.lean` — specifically `ArgMax` / `ArgMin` constant-input evaluation via
`evalConstArgExtremum` (producing inline INT64 constant payloads) and opset-18 `Reduce*` constant
`axes` tensor extraction (`ConstTensor.int64s`) — executes in `Vane/Frontend/Lower.lean` outside
the frozen runtime CoreIR/HighIR template proofs and is covered by concrete value/payload assertions
in `Test/VerifiedOpWave4.lean`.

**Known per-op divergences from strict IEEE-754 ONNX semantics:**
- Reductions (`ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`,
  `ReduceSumSquare`) execute on ANE in FP16: W-reducing and `W = 1` paths use the PE 24-bit
  floating-point accumulator (`evalPeReduceCell`, left-to-right channel/height/width order with
  PE scaling/sqrt post-ops), whereas 4D channel-only reductions with `W > 1` execute on the NE
  channel reducer (`evalNeChannelReducePixel`), which accumulates sums in signed Q15.16
  fixed-point (saturating partial sums at `±32768` / `±Inf` and flushing sub-`2⁻¹⁶` terms to
  zero) and applies ANE LUT `sqrt` for `ReduceL2`. `keepdims = 0` is rejected fail-closed;
- `Softmax` and `LogSoftmax` execute in FP16 using compiled 128-byte ANE LUT approximations for
  `exp`, `inverse`, and `log2` (with `ln(x) = log2_lut(x) * f16Ln2`), plus PE `invSum` or NE
  Q15.16 channel `sum` reduction. Rounding, underflow, and `NaN` / `±Inf` behavior follow ANE
  FP16 LUT and reducer arithmetic rather than IEEE-754 binary32/binary64 ONNX reference math;
- `ArgMax` and `ArgMin` execute in FP16 on ANE (requiring `keepdims = 1`, `axisDim ∈ 1..2048` so
  every index `0..2048` is represented with zero rounding error in FP16, and returning FP16-encoded
  integer indices rather than INT64). Tie-breaking compares `work - extremum` via ANE `Sign` /
  `Abs` / `1 - x` and sentinel reduction; on finite FP16 inputs this selects the exact first
  (`select_last_index = 0`) or last (`select_last_index = 1`) extremum index, whereas `±Inf`
  (`±Inf - ±Inf = NaN`) and `NaN` inputs follow ANE FP16 arithmetic (`Sign(NaN) = ±1`) rather
  than strict IEEE-754 unordered comparison semantics.

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.TaskStream
open Vane.IR
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4

-- ============================================================================
-- 1. Multi-Shape CoreIR Sub-DAG Graph Builder
-- ============================================================================

/-- Canonical single-input, multi-shape CoreIR sub-DAG graph built from input type `inTy`
    (bound to `%0`) and a `TypedCoreStep` sequence `steps`.
    Step `k` (`0 ≤ k < steps.size`) reads from `steps[k].inputRefs` (`0` = input `%0`,
    `j + 1` = output of step `j` with `j < k`) and binds output `%(k + 1)` with type
    `steps[k].outTy`. The graph output is `%steps.size` (`%0` when `steps.size = 0`, modeling
    0-step passthrough such as `Reduce*` with `noop_with_empty_axes != 0`). -/
def mkWave4CoreGraph (target : Target) (inTy : TensorType) (steps : Array TypedCoreStep) :
    SSAGraph CoreOp where
  target := target
  inputs := #[(0, "x", inTy)]
  nodes := Array.ofFn (n := steps.size) fun k =>
    let st := steps[k.val]
    {
      name := st.nodeName "op"
      op := st.op
      inputs := st.inputRefs
      outputs := #[(k.val + 1, st.outTy)]
    }
  outputs := #[steps.size]

-- ============================================================================
-- 2. Shared ANE-Exact FP16 Tensor Combinators & Wave 4 Semantics
-- ============================================================================

/-- Apply an ANE-exact `keepDims = true` FP16 reduction (`eps = 0`) to `x : TensorVal UInt16`
    producing a tensor of type `redTy`. -/
def evalFp16ReduceTensorWith (redOp : ReduceOp) (axes : Array Nat)
    (x : TensorVal UInt16) (redTy : TensorType) : Option (TensorVal UInt16) :=
  if redTy.dtype != .fp16 then none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? redTy.shape.toList,
             parseCoreReduceAxesLogical? x.shape.length axes with
    | some inD, some outD, some (rc, rh, rw) =>
      if expectedReduceLogicalShape? x.shape rc rh rw == some redTy.shape.toList then
        (evalCoreReduceTensor? redOp rc rh rw 0 inD outD
          (tensorValToTensorLogical inD x hIn)).map
          (tensorToTensorValLogical redTy.shape.toList outD hOut)
      else none
    | _, _, _ => none

/-- Independent ANE-exact FP16 semantics for all 7 Wave 4 reduction operators (`ReduceL1`,
    `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`, `ReduceSumSquare`),
    covering both `noop_with_empty_axes` identity passthrough and `keepdims = 1` reduction. -/
def evalWave4ReduceFp16 (opType : String) (attrs : Array OnnxAttribute)
    (optAxesInput? : Option (Array Int)) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match parseReduceOp? opType with
  | none => none
  | some redOp =>
    if attrIntWave4 attrs "keepdims" 1 != 1 then none
    else
      let rawAxes := match attrIntsWave4? attrs "axes" with
        | some ax => ax
        | none => optAxesInput?.getD #[]
      if rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0 then
        if outTy.dtype != .fp16 then none
        else match logicalToDims? outTy.shape.toList with
          | some _ => if x.shape == outTy.shape.toList then some x else none
          | none => none
      else
        let inShape := x.shape.toArray
        let rank := inShape.size
        let effRaw : Array Int :=
          if rawAxes.isEmpty then
            if rank == 3 then #[0, 1, 2]
            else if rank == 2 then #[1]
            else #[1, 2, 3]
          else rawAxes
        match normalizeReduceAxesAux rank effRaw.toList #[] inShape with
        | .error _ => none
        | .ok (axes, outShape) =>
          if outTy.shape != outShape then none
          else evalFp16ReduceTensorWith redOp axes x outTy

/-- Independent ANE-exact FP16 semantics for Softmax along resolved reduction axes `redAxes`:
    `m = reduceMax(x)`, `shifted = x - m`, `ex = exp_lut(shifted)`,
    `invSum = (if 4D C-only with W > 1 then inv_lut(reduceSum(ex)) else reduceInvSum(ex))`,
    `out = ex * invSum`. -/
def evalWave4SoftmaxCoreFp16 (redAxes : Array Nat) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) := do
  if outTy.dtype != .fp16 || x.shape != outTy.shape.toList then none
  let expAct ← extractNeActOp? (.lut .exp)
  let redTy : TensorType := { shape := softmaxRedShapeWave4 outTy.shape redAxes, dtype := .fp16 }
  let m ← evalFp16ReduceTensorWith .max redAxes x redTy
  let shifted ← evalFp16BinaryTensorWith (peF16Binary .sub) x m outTy
  let ex ← evalFp16UnaryTensorWith expAct.eval shifted outTy
  let isChannelOnlyWithW := outTy.shape.size == 4 && redAxes == #[1] && outTy.shape.getD 3 0 > 1
  let invSum ←
    if isChannelOnlyWithW then
      let invAct ← extractNeActOp? (.lut .inverse)
      let s ← evalFp16ReduceTensorWith .sum redAxes ex redTy
      evalFp16UnaryTensorWith invAct.eval s redTy
    else
      evalFp16ReduceTensorWith .invSum redAxes ex redTy
  evalFp16BinaryTensorWith (peF16Binary .mul) ex invSum outTy

/-- Tensor-level ANE-exact FP16 semantics for ONNX `Softmax`. -/
def evalWave4SoftmaxFp16 (opType : String) (attrs : Array OnnxAttribute) (legacySoftmax : Bool)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if !isVerifiedSoftmaxOp opType then none
  else
    let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
    match resolveSoftmaxRedAxesWave4 outTy.shape.size axis legacySoftmax with
    | .error _ => none
    | .ok redAxes => evalWave4SoftmaxCoreFp16 redAxes x outTy

/-- Pure ANE-exact FP16 `HighOp` compute evaluator extending `wave2HighFp16Sem` with Wave 4's
    `HighOp.softmax`, matching `Vane.IR.decomposeGraph` bit-for-bit. -/
def evalWave4HighOpFp16 :
    HighOp → List (TensorVal UInt16) → List TensorType → Option (List (TensorVal UInt16))
  | .softmax axis legacyOpset, [x], [outTy] =>
    match resolveSoftmaxRedAxesWave4 outTy.shape.size axis legacyOpset with
    | .error _ => none
    | .ok redAxes => (evalWave4SoftmaxCoreFp16 redAxes x outTy).map (fun r => [r])
  | op, ins, outTys => evalWave2HighOpFp16 op ins outTys

theorem evalWave4HighOpFp16_len :
    ∀ op ins outTys outs, evalWave4HighOpFp16 op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  cases op with
  | softmax axis legacyOpset =>
    cases ins with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | cons _ _ => cases h
      | nil =>
        cases outTys with
        | nil => cases h
        | cons ty tys =>
          cases tys with
          | cons _ _ => cases h
          | nil =>
            simp only [evalWave4HighOpFp16] at h
            split at h
            · cases h
            · simp only [Option.map_eq_some_iff] at h
              obtain ⟨_, _, rfl⟩ := h
              rfl
  | core _ | batchNorm _ | layerNorm _ _ _ _ | rmsNorm _ _ _ | gelu _ | split _ _ | pow _ =>
    simp only [evalWave4HighOpFp16] at h
    exact evalWave2HighOpFp16_len _ ins outTys outs h

/-- Concrete ANE-exact FP16 `OpSemantics HighOp UInt16` extending Wave 2 with `HighOp.softmax`. -/
def wave4HighFp16Sem : OpSemantics HighOp UInt16 where
  evalOp := evalWave4HighOpFp16
  evalOp_len := evalWave4HighOpFp16_len

/-- Independent ANE-exact scalar FP16 `log(u) = log2_lut(u) * ln(2)`. -/
def evalWave4LogScalarFp16 (log2Act : NeActOpDesc) (u : UInt16) : UInt16 :=
  evalDagUnaryOp (.peChain none none (some f16Ln2)) (evalDagUnaryOp (.neAct log2Act) u)

/-- Independent ANE-exact FP16 LogSoftmax body along `workRedAxes` on `workVal` of type `workTy`:
    `m = reduceMax(work)`, `shifted = work - m`, `ex = exp_lut(shifted)`,
    `s = reduceSum(ex)`, `ls = log(s)`, `out = shifted - ls`. -/
def evalWave4LogSoftmaxBodyFp16 (workRedAxes : Array Nat) (workVal : TensorVal UInt16)
    (workTy : TensorType) : Option (TensorVal UInt16) := do
  if workTy.dtype != .fp16 || workVal.shape != workTy.shape.toList then none
  let expAct ← extractNeActOp? (.lut .exp)
  let log2Act ← extractNeActOp? (.lut .log2)
  let redTy : TensorType := { shape := softmaxRedShapeWave4 workTy.shape workRedAxes, dtype := .fp16 }
  let m ← evalFp16ReduceTensorWith .max workRedAxes workVal redTy
  let shifted ← evalFp16BinaryTensorWith (peF16Binary .sub) workVal m workTy
  let ex ← evalFp16UnaryTensorWith expAct.eval shifted workTy
  let s ← evalFp16ReduceTensorWith .sum workRedAxes ex redTy
  let ls ← evalFp16UnaryTensorWith (evalWave4LogScalarFp16 log2Act) s redTy
  evalFp16BinaryTensorWith (peF16Binary .sub) shifted ls workTy

/-- Tensor-level ANE-exact FP16 semantics for ONNX `LogSoftmax`, covering non-legacy size-1
    exact-zero, direct 6-step lowering, and 4D H-axis `W > 1` C↔H transpose-wrapped lowering. -/
def evalWave4LogSoftmaxFp16 (opType : String) (attrs : Array OnnxAttribute)
    (legacySoftmax allowViewOps : Bool) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) := do
  if !isVerifiedLogSoftmaxOp opType then none
  if outTy.dtype != .fp16 || x.shape != outTy.shape.toList then none
  let rank := outTy.shape.size
  let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
  let axInt := if axis < 0 then axis + (rank : Int) else axis
  if axInt < 0 || axInt >= (rank : Int) then none
  let axNat := axInt.toNat
  if !legacySoftmax && outTy.shape.getD axNat 0 == 1 then
    evalFp16UnaryTensorWith
      (evalDagUnaryOp (.peChain (some f16PosZero) (some f16PosZero) none)) x outTy
  else
    match resolveSoftmaxRedAxesWave4 rank axis legacySoftmax with
    | .error _ => none
    | .ok redAxes =>
      let needSwapCH := rank == 4 && redAxes == #[2] && outTy.shape.getD 3 0 > 1
      if needSwapCH && !allowViewOps then none
      else if needSwapCH then
        let swShape : Array Nat :=
          #[outTy.shape.getD 0 0, outTy.shape.getD 2 0, outTy.shape.getD 1 0, outTy.shape.getD 3 0]
        let swTy : TensorType := { shape := swShape, dtype := .fp16 }
        let xTr ← evalTranspose #[0, 2, 1, 3] x
        let yTr ← evalWave4LogSoftmaxBodyFp16 #[1] xTr swTy
        evalTranspose #[0, 2, 1, 3] yTr
      else
        evalWave4LogSoftmaxBodyFp16 redAxes x outTy

/-- Independent pure zero-`Float` FP16 index ramp tensor `[0, 1, ..., axisDim - 1]` along
    `workAxis` of rank `rank`. -/
def evalWave4ArgIndexRamp (rank workAxis axisDim : Nat) : TensorVal UInt16 where
  shape := ((Array.replicate rank 1).set! workAxis axisDim).toList
  data := fun idx =>
    let words := Array.ofFn (n := axisDim) fun i => natToF16Exact i.val
    words.getD idx.val 0x0000

/-- Independent ANE-exact FP16 body for `ArgMax` / `ArgMin` along `workAxis` (`axisDim ≥ 2`):
    `ext = reduce(max/min)`, `diff = work - ext`, `neq = abs(sign(diff))`, `mask = 1 - neq`,
    `cand = mask * idxRamp + neq * sentinel`, `res = reduce(max/min, cand)`. -/
def evalWave4ArgExtremumBodyFp16 (kind : ArgExtremumKind) (selectLast : Bool)
    (workAxis axisDim : Nat) (workVal : TensorVal UInt16) (workTy : TensorType) :
    Option (TensorVal UInt16) := do
  if workTy.dtype != .fp16 || workVal.shape != workTy.shape.toList then none
  let redTy : TensorType := { shape := workTy.shape.set! workAxis 1, dtype := .fp16 }
  let extOp : ReduceOp := if kind == .argMax then .max else .min
  let tieOp : ReduceOp := if selectLast then .max else .min
  let sentinelBits : UInt16 := if selectLast then f16NegOne else natToF16Exact axisDim
  let ext ← evalFp16ReduceTensorWith extOp #[workAxis] workVal redTy
  let diff ← evalFp16BinaryTensorWith (peF16Binary .sub) workVal ext workTy
  let sgn ← evalFp16UnaryTensorWith (NeActOpDesc.eval .sign) diff workTy
  let neq ← evalFp16UnaryTensorWith (peF16Unary .abs) sgn workTy
  let mask ← evalFp16UnaryTensorWith evalWave3OneMinusScalarFp16 neq workTy
  let idxVal := evalWave4ArgIndexRamp workTy.shape.size workAxis axisDim
  if !(idxVal.shape.all (· > 0)) then none
  let sel ← evalFp16BinaryTensorWith (peF16Binary .mul) mask idxVal workTy
  let pen ← evalFp16UnaryTensorWith (evalDagUnaryOp (.peChain none none (some sentinelBits))) neq workTy
  let cand ← evalFp16BinaryTensorWith (peF16Binary .add) sel pen workTy
  evalFp16ReduceTensorWith tieOp #[workAxis] cand redTy

/-- Tensor-level ANE-exact FP16 semantics for runtime ONNX `ArgMax` and `ArgMin`, covering
    size-1 exact-zero, direct 10-step tie-breaking, and 4D H-axis `W > 1` C↔H transpose-wrapped
    lowering (both `C = 1` and `C > 1`). -/
def evalWave4ArgExtremumFp16 (opType : String) (attrs : Array OnnxAttribute)
    (allowViewOps : Bool) (x : TensorVal UInt16) (inTy : TensorType) :
    Option (TensorVal UInt16) := do
  if inTy.dtype != .fp16 || x.shape != inTy.shape.toList then none
  let va ← (validateArgExtremumAttrs? opType attrs).toOption.join
  let sh := inTy.shape
  let rank := sh.size
  let axInt := if va.axisRaw < 0 then va.axisRaw + (rank : Int) else va.axisRaw
  if axInt < 0 || axInt >= (rank : Int) then none
  let axis := axInt.toNat
  if rank != 4 && rank != 3 && rank != 2 then none
  if (rank == 4 || rank == 2) && sh.getD 0 0 != 1 then none
  let axisDim := sh.getD axis 0
  if axisDim == 0 || axisDim > 2048 then none
  if rank == 3 && axis != 2 && axisDim > 1 then none
  if axisDim == 1 then
    evalFp16UnaryTensorWith
      (evalDagUnaryOp (.peChain (some f16PosZero) (some f16PosZero) none)) x inTy
  else
    let needSwapCH := rank == 4 && axis == 2 && sh.getD 3 0 > 1
    if needSwapCH && !allowViewOps then none
    else if !needSwapCH then
      evalWave4ArgExtremumBodyFp16 va.kind va.selectLast axis axisDim x inTy
    else
      let swShape : Array Nat := #[sh.getD 0 0, sh.getD 2 0, sh.getD 1 0, sh.getD 3 0]
      let swTy : TensorType := { shape := swShape, dtype := .fp16 }
      let xTr ← evalTranspose #[0, 2, 1, 3] x
      let resTr ← evalWave4ArgExtremumBodyFp16 va.kind va.selectLast 1 axisDim xTr swTy
      if sh.getD 1 0 > 1 then
        evalTranspose #[0, 2, 1, 3] resTr
      else
        some resTr

-- ============================================================================
-- 3. Proof-Carrying Per-Op Wave 4 Certificate
-- ============================================================================

/-- Unified proof-carrying soundness certificate witnessing that `opType` belongs to one of the
    four Wave 4 verified lowering families with a kernel-checked ANE-exact FP16 proof. -/
inductive VerifiedOpWave4Proof (opType : String) : Prop where
  | reduce (rop : ReduceOp)
      (hParse : parseReduceOp? opType = some rop)
      (hSound : ∀ attrs optAxes? inShape plan,
        lowerVerifiedReduceOp? opType attrs optAxes? inShape = .ok (some plan) →
        match plan with
        | .noop outTy =>
          outTy = { shape := inShape, dtype := .fp16 } ∧
          ∀ target x y env,
            evalWave4ReduceFp16 opType attrs optAxes? x outTy = some y →
            env 0 = some x →
            evalCoreFp16Outputs (mkWave4CoreGraph target outTy #[]) env = some [y]
        | .reduce cop outTy =>
          ∀ target x y inTy env,
            inTy.shape = inShape →
            x.shape = inShape.toList →
            evalWave4ReduceFp16 opType attrs optAxes? x outTy = some y →
            env 0 = some x →
            coreFp16Sem.evalOp cop [x] [outTy] = some [y] ∧
            evalCoreFp16Outputs
              (mkWave4CoreGraph target inTy
                #[{ suffix := "", op := cop, inputRefs := #[0], outTy := outTy }]) env =
              some [y])
  | softmax
      (hIs : isVerifiedSoftmaxOp opType = true)
      (hSound : ∀ attrs legacySoftmax inShape hop,
        lowerVerifiedSoftmaxOp? opType attrs legacySoftmax inShape = .ok (some hop) →
        ∀ outTy, outTy.shape = inShape →
          (∀ x,
            wave4HighFp16Sem.evalOp hop [x] [outTy] =
              (evalWave4SoftmaxFp16 opType attrs legacySoftmax x outTy).map (fun r => [r])) ∧
          ∃ steps, decomposeWave4SoftmaxSteps? hop outTy = some steps ∧
            steps.size > 0 ∧
            (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
            ∀ target x y env,
              evalWave4SoftmaxFp16 opType attrs legacySoftmax x outTy = some y →
              env 0 = some x →
              evalGraphOutputs wave4HighFp16Sem (mkSingleHighUnaryGraph target hop outTy) env = some [y] ∧
              evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y])
  | logSoftmax
      (hIs : isVerifiedLogSoftmaxOp opType = true)
      (hSound : ∀ attrs legacySoftmax allowViewOps inShape steps,
        lowerVerifiedLogSoftmaxOp? opType attrs legacySoftmax allowViewOps inShape = .ok (some steps) →
        steps.size > 0 ∧
        (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
        ∀ target x y outTy env,
          outTy.shape = inShape →
          evalWave4LogSoftmaxFp16 opType attrs legacySoftmax allowViewOps x outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y])
  | argExtremum (k : ArgExtremumKind)
      (hParse : parseArgExtremumOp? opType = some k)
      (hSound : ∀ attrs allowViewOps inShape steps,
        lowerVerifiedArgExtremumOp? opType attrs allowViewOps inShape = .ok (some steps) →
        steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r ≤ idx) ∧
        ∀ target x y inTy env,
          inTy.shape = inShape →
          evalWave4ArgExtremumFp16 opType attrs allowViewOps x inTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave4CoreGraph target inTy steps) env = some [y])

-- ============================================================================
-- 4. Frozen Top-Level Wave 4 Theorem Specifications (8 Pinned Specs)
-- ============================================================================

/-- 1. Reductions (`ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`,
       `ReduceSumSquare`): soundness of both `noop_with_empty_axes` 0-step passthrough and
       `keepdims = 1` `CoreOp.reduce` lowering, plus fail-closed rejection of `keepdims = 0`,
       invalid `keepdims`, and out-of-range axes. -/
def S_wave4_reduce_sound : Prop :=
  (∀ (opType : String) (attrs : Array OnnxAttribute) (optAxes? : Option (Array Int))
      (inShape : Array Nat) (plan : VerifiedReducePlan),
    lowerVerifiedReduceOp? opType attrs optAxes? inShape = .ok (some plan) →
    (parseReduceOp? opType).isSome = true ∧
    match plan with
    | .noop outTy =>
      outTy = { shape := inShape, dtype := .fp16 } ∧
      ∀ (target : Target) (x y : TensorVal UInt16) (env : Env UInt16),
        evalWave4ReduceFp16 opType attrs optAxes? x outTy = some y →
        env 0 = some x →
        evalCoreFp16Outputs (mkWave4CoreGraph target outTy #[]) env = some [y]
    | .reduce cop outTy =>
      ∀ (target : Target) (x y : TensorVal UInt16) (inTy : TensorType) (env : Env UInt16),
        inTy.shape = inShape →
        x.shape = inShape.toList →
        evalWave4ReduceFp16 opType attrs optAxes? x outTy = some y →
        env 0 = some x →
        coreFp16Sem.evalOp cop [x] [outTy] = some [y] ∧
        evalCoreFp16Outputs
          (mkWave4CoreGraph target inTy
            #[{ suffix := "", op := cop, inputRefs := #[0], outTy := outTy }]) env =
          some [y]) ∧
  (lowerVerifiedReduceOp? "ReduceMean" #[{ name := "keepdims", attrType := 2, i := 0 }] none #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedReduceOp? "ReduceSum" #[{ name := "keepdims", attrType := 2, i := 2 }] none #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedReduceOp? "ReduceMax" #[{ name := "axes", attrType := 7, ints := #[4] }] none #[1, 2, 2, 2]).isOk = false

/-- 2. `Softmax`: HighIR soundness under `wave4HighFp16Sem` AND bit-exact CoreIR decomposition
       soundness (both 5-step PE `invSum` and 6-step NE channel-sum + LUT `inverse`) under
       `evalCoreFp16Outputs`, plus fail-closed rejection of invalid axes/ranks. -/
def S_wave4_softmax_sound : Prop :=
  (∀ (opType : String) (attrs : Array OnnxAttribute) (legacySoftmax : Bool)
      (inShape : Array Nat) (hop : HighOp),
    lowerVerifiedSoftmaxOp? opType attrs legacySoftmax inShape = .ok (some hop) →
    isVerifiedSoftmaxOp opType = true ∧
    ∀ (outTy : TensorType), outTy.shape = inShape →
      (∀ (x : TensorVal UInt16),
        wave4HighFp16Sem.evalOp hop [x] [outTy] =
          (evalWave4SoftmaxFp16 opType attrs legacySoftmax x outTy).map (fun r => [r])) ∧
      ∃ steps, decomposeWave4SoftmaxSteps? hop outTy = some steps ∧
        steps.size > 0 ∧
        (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
        ∀ (target : Target) (x y : TensorVal UInt16) (env : Env UInt16),
          evalWave4SoftmaxFp16 opType attrs legacySoftmax x outTy = some y →
          env 0 = some x →
          evalGraphOutputs wave4HighFp16Sem (mkSingleHighUnaryGraph target hop outTy) env = some [y] ∧
          evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y]) ∧
  (lowerVerifiedSoftmaxOp? "Softmax" #[{ name := "axis", attrType := 2, i := 0 }] false #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedSoftmaxOp? "Softmax" #[{ name := "axis", attrType := 2, i := 1 }] false #[2, 3, 4]).isOk = false ∧
  (lowerVerifiedSoftmaxOp? "Softmax" #[{ name := "axis", attrType := 2, i := 0 }] false #[1, 4]).isOk = false ∧
  (lowerVerifiedSoftmaxOp? "Softmax" #[] false #[1, 1, 1, 1, 1]).isOk = false

/-- 3. `LogSoftmax`: non-emptiness, strict topological SSA scoping (`r ≤ k`), and CoreIR DAG
       soundness across all 3 lowering branches (non-legacy size-1 exact-zero, 6-step direct,
       8-step C↔H transpose-wrapped), plus fail-closed rejection of out-of-range axes and
       `allowViewOps = false` on 4D H-axis with `W > 1`. -/
def S_wave4_logSoftmax_sound : Prop :=
  (∀ (opType : String) (attrs : Array OnnxAttribute) (legacySoftmax allowViewOps : Bool)
      (inShape : Array Nat) (steps : Array TypedCoreStep),
    lowerVerifiedLogSoftmaxOp? opType attrs legacySoftmax allowViewOps inShape = .ok (some steps) →
    isVerifiedLogSoftmaxOp opType = true ∧
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
    ∀ (target : Target) (x y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
      outTy.shape = inShape →
      evalWave4LogSoftmaxFp16 opType attrs legacySoftmax allowViewOps x outTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave4CoreGraph target outTy steps) env = some [y]) ∧
  (lowerVerifiedLogSoftmaxOp? "LogSoftmax" #[{ name := "axis", attrType := 2, i := 4 }] false true #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedLogSoftmaxOp? "LogSoftmax" #[{ name := "axis", attrType := 2, i := 2 }] false false #[1, 2, 3, 2]).isOk = false

/-- 4. `ArgMax` / `ArgMin`: non-emptiness, strict topological SSA scoping (`r ≤ k`), and CoreIR
       DAG soundness across all 4 lowering branches (size-1 exact-zero, direct 10-step, H-axis
       `W > 1` 11-step `C = 1`, and 12-step `C > 1`), plus fail-closed rejection of `keepdims ≠ 1`,
       invalid `select_last_index`, `axisDim > 2048`, out-of-range axis, and `allowViewOps = false`
       on 4D H-axis with `W > 1`. -/
def S_wave4_argMaxMin_sound : Prop :=
  (∀ (opType : String) (attrs : Array OnnxAttribute) (allowViewOps : Bool)
      (inShape : Array Nat) (steps : Array TypedCoreStep),
    lowerVerifiedArgExtremumOp? opType attrs allowViewOps inShape = .ok (some steps) →
    (parseArgExtremumOp? opType).isSome = true ∧
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
    ∀ (target : Target) (x y : TensorVal UInt16) (inTy : TensorType) (env : Env UInt16),
      inTy.shape = inShape →
      evalWave4ArgExtremumFp16 opType attrs allowViewOps x inTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave4CoreGraph target inTy steps) env = some [y]) ∧
  (lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "keepdims", attrType := 2, i := 0 }] true #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedArgExtremumOp? "ArgMin" #[{ name := "keepdims", attrType := 2, i := 2 }] true #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "select_last_index", attrType := 2, i := 2 }] true #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "axis", attrType := 2, i := 3 }] true #[1, 1, 1, 2049]).isOk = false ∧
  (lowerVerifiedArgExtremumOp? "ArgMin" #[{ name := "axis", attrType := 2, i := 4 }] true #[1, 2, 2, 2]).isOk = false ∧
  (lowerVerifiedArgExtremumOp? "ArgMax" #[{ name := "axis", attrType := 2, i := 2 }] false #[1, 2, 3, 2]).isOk = false

/-- 5. `verifiedOnnxOpsWave4` has no duplicate opType names. -/
def S_verifiedOnnxOpsWave4_nodup : Prop :=
  verifiedOnnxOpsWave4.toList.Nodup

/-- 6. `verifiedOnnxOpsWave4` is strictly disjoint from Wave 1 (`verifiedOnnxOps`),
       Wave 2 (`verifiedOnnxOpsWave2`), and Wave 3 (`verifiedOnnxOpsWave3`). -/
def S_verifiedOnnxOpsWave4_disjoint : Prop :=
  ∀ opType ∈ verifiedOnnxOpsWave4.toList,
    opType ∉ verifiedOnnxOps.toList ∧
    opType ∉ verifiedOnnxOpsWave2.toList ∧
    opType ∉ verifiedOnnxOpsWave3.toList

/-- 7. Completeness, mutual family disjointness, and per-op soundness across all 11 Wave 4 ops:
       every op accepted by any Wave 4 family parser/predicate is in `verifiedOnnxOpsWave4`,
       every op in `verifiedOnnxOpsWave4` belongs to exactly one Wave 4 family, and
       every op in `verifiedOnnxOpsWave4` carries a `VerifiedOpWave4Proof`. -/
def S_verifiedOnnxOpsWave4_complete : Prop :=
  (∀ opType,
    (parseReduceOp? opType).isSome ∨
    isVerifiedSoftmaxOp opType = true ∨
    isVerifiedLogSoftmaxOp opType = true ∨
    (parseArgExtremumOp? opType).isSome →
    opType ∈ verifiedOnnxOpsWave4.toList) ∧
  (∀ opType ∈ verifiedOnnxOpsWave4.toList,
    ((if (parseReduceOp? opType).isSome then 1 else 0) +
     (if isVerifiedSoftmaxOp opType then 1 else 0) +
     (if isVerifiedLogSoftmaxOp opType then 1 else 0) +
     (if (parseArgExtremumOp? opType).isSome then 1 else 0)) = 1 ∧
    VerifiedOpWave4Proof opType)

/-- Concrete 4D FP16 tensor type `[1, 1, 1, 2]` for Wave 4 concrete non-vacuity checks. -/
def nonvacuousW2Ty : TensorType :=
  { shape := #[1, 1, 1, 2], dtype := .fp16 }

/-- Concrete 4D FP16 tensor type `[1, 2, 2, 2]` for Wave 4 transpose-wrapped non-vacuity checks. -/
def nonvacuous4D222Ty : TensorType :=
  { shape := #[1, 2, 2, 2], dtype := .fp16 }

/-- Concrete 4D FP16 `[1, 1, 1, 2]` `TensorVal UInt16`. -/
def nonvacuousW2Val (w0 w1 : UInt16) : TensorVal UInt16 :=
  { shape := [1, 1, 1, 2], data := fun i => if i.val == 0 then w0 else w1 }

/-- Concrete 4D FP16 `[1, 2, 2, 2]` `TensorVal UInt16`. -/
def nonvacuous4D222Val : TensorVal UInt16 :=
  { shape := [1, 2, 2, 2], data := fun i => natToF16Exact i.val }

/-- 8. Tensor-level non-vacuity across ALL 11 Wave 4 ops:
       - Unconditional (zero `GeneralLutOpsReady` / zero `Float`): all 7 `Reduce*` ops (plus
         `noop_with_empty_axes`), `LogSoftmax` size-1 exact-zero, and `ArgMax`/`ArgMin` (size-1,
         direct `select_last_index = 0/1`, and 4D H-axis `W > 1` 12-step C↔H transpose-wrapped);
       - Conditional on `GeneralLutOpsReady` (same pattern as Wave 1): `Softmax` (5-step PE
         `invSum` and 6-step NE channel-sum + LUT `inverse`, both HighIR and decomposed CoreIR)
         and `LogSoftmax` (6-step direct and 8-step transpose-wrapped). -/
def S_wave4_nonvacuous : Prop :=
  let vW2 := nonvacuousW2Val 0x3c00 0x4000 -- [1.0, 2.0]
  let envW2 := Env.set Env.empty 0 vW2
  let env1 := Env.set Env.empty 0 (nonvacuousFp16TensorVal 0x3c00)
  let env222 := Env.set Env.empty 0 nonvacuous4D222Val
  let axW : Array OnnxAttribute := #[{ name := "axes", attrType := 7, ints := #[3] }]
  let noopAttr : Array OnnxAttribute := #[{ name := "noop_with_empty_axes", attrType := 2, i := 1 }]
  let ax3Attr : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := 3 }]
  let ax3LastAttr : Array OnnxAttribute :=
    #[{ name := "axis", attrType := 2, i := 3 }, { name := "select_last_index", attrType := 2, i := 1 }]
  let ax2Attr : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := 2 }]
  let ax1Attr : Array OnnxAttribute := #[{ name := "axis", attrType := 2, i := 1 }]
  -- Unconditional: all 7 Reduce* ops + noop_with_empty_axes
  (evalWave4ReduceFp16 "ReduceL1" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceL2" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceMax" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceMean" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceMin" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceSum" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceSumSquare" axW none vW2 nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ReduceFp16 "ReduceSum" noopAttr none vW2 nonvacuousW2Ty).isSome = true ∧
  (evalCoreFp16Outputs (mkWave4CoreGraph .h17 nonvacuousW2Ty
    #[{ suffix := "", op := .reduce .mean #[3] true 0, inputRefs := #[0], outTy := nonvacuousFp16TensorTy }]) envW2).isSome = true ∧
  -- Unconditional: LogSoftmax non-legacy size-1 axis
  (evalWave4LogSoftmaxFp16 "LogSoftmax" ax3Attr false true (nonvacuousFp16TensorVal 0x3c00) nonvacuousFp16TensorTy).isSome = true ∧
  (evalCoreFp16Outputs (mkWave4CoreGraph .h17 nonvacuousFp16TensorTy
    #[{ suffix := "", op := .elemUnary (.linearAct f16PosZero f16PosZero), inputRefs := #[0], outTy := nonvacuousFp16TensorTy }]) env1).isSome = true ∧
  -- Unconditional: ArgMax & ArgMin (size-1, direct select_last=0/1, 4D H-axis W>1 transpose-wrapped)
  (evalWave4ArgExtremumFp16 "ArgMax" ax3Attr true (nonvacuousFp16TensorVal 0x3c00) nonvacuousFp16TensorTy).isSome = true ∧
  (evalWave4ArgExtremumFp16 "ArgMax" ax3Attr true vW2 nonvacuousW2Ty).isSome = true ∧
  (evalWave4ArgExtremumFp16 "ArgMin" ax3LastAttr true vW2 nonvacuousW2Ty).isSome = true ∧
  (evalWave4ArgExtremumFp16 "ArgMax" ax2Attr true nonvacuous4D222Val nonvacuous4D222Ty).isSome = true ∧
  (match lowerVerifiedArgExtremumOp? "ArgMax" ax2Attr true #[1, 2, 2, 2] with
   | .ok (some steps) => (evalCoreFp16Outputs (mkWave4CoreGraph .h17 nonvacuous4D222Ty steps) env222).isSome
   | _ => false) = true ∧
  -- GeneralLutOpsReady-guarded: Softmax (5-step & 6-step) and LogSoftmax (6-step & 8-step)
  (GeneralLutOpsReady →
    (evalWave4SoftmaxFp16 "Softmax" ax3Attr false vW2 nonvacuousW2Ty).isSome = true ∧
    (evalWave4SoftmaxFp16 "Softmax" ax1Attr false nonvacuous4D222Val nonvacuous4D222Ty).isSome = true ∧
    (evalWave4LogSoftmaxFp16 "LogSoftmax" ax3Attr false true vW2 nonvacuousW2Ty).isSome = true ∧
    (evalWave4LogSoftmaxFp16 "LogSoftmax" ax2Attr false true nonvacuous4D222Val nonvacuous4D222Ty).isSome = true)

-- ============================================================================
-- 5. Independent Mathematical & Decomposition-Equivalence Specs (Specs 9–13)
-- ============================================================================

/-- 9. Independent bit-decoding exactness, finiteness, non-negativity, strict monotonicity under
       `f16FiniteCmp`, and sentinel ordering for `natToF16Exact` across the full `0..2048` index
       domain (pure `Nat` arithmetic, zero `Float`). -/
def S_wave4_natToF16Exact_math : Prop :=
  (∀ n : Nat, n ≤ 2048 →
    f16IsFinite (natToF16Exact n) = true ∧
    (((natToF16Exact n) &&& 0x8000) == 0) = true) ∧
  natToF16Exact 0 = f16PosZero ∧
  (∀ n : Nat, 1 ≤ n → n ≤ 2048 →
    let w := natToF16Exact n
    let exp := ((w >>> 10) &&& 0x1f).toNat
    let frac := (w &&& 0x3ff).toNat
    15 ≤ exp ∧ (1024 + frac) * 2 ^ (exp - 15) = n * 1024) ∧
  (∀ m n : Nat, m < n → n ≤ 2048 →
    f16FiniteCmp (natToF16Exact m) (natToF16Exact n) = .lt) ∧
  f16FiniteCmp f16NegOne (natToF16Exact 0) = .lt ∧
  (∀ n : Nat, n < 2048 →
    f16FiniteCmp (natToF16Exact n) (natToF16Exact 2048) = .lt)

/-- Scalar tie-breaking candidate gadget emitted by `ArgMax`/`ArgMin`:
    `add (mul (1 - abs(sign(v - ext))) (natToF16Exact idx)) (sentinel * abs(sign(v - ext)))`. -/
def evalWave4ArgCandidateFp16 (selectLast : Bool) (axisDim : Nat)
    (v ext : UInt16) (idx : Nat) : UInt16 :=
  let diff := peF16Binary .sub v ext
  let sgn := NeActOpDesc.eval .sign diff
  let neq := peF16Unary .abs sgn
  let mask := evalWave3OneMinusScalarFp16 neq
  let sel := peF16Binary .mul mask (natToF16Exact idx)
  let sentinelBits := if selectLast then f16NegOne else natToF16Exact axisDim
  let pen := evalDagUnaryOp (.peChain none none (some sentinelBits)) neq
  peF16Binary .add sel pen

/-- Hardware PE max/min reduction of a 1D FP16 slice `xs` via `evalPeReduceCell`. -/
def evalWave4PeSliceExt (isMax : Bool) (xs : List UInt16) : UInt16 :=
  evalPeReduceCell 1 1 xs.length
    (peReduceKindOf (if isMax then .max else .min) xs.length 0)
    (fun _ _ i => xs.getD i 0x0000)

/-- Hardware NE channel max/min reduction of a 1D FP16 slice `xs` via `evalNeChannelReducePixel`. -/
def evalWave4NeSliceExt (isMax : Bool) (xs : List UInt16) : UInt16 :=
  evalNeChannelReducePixel xs.length (if isMax then .max else .min)
    (fun i _ _ => xs.getD i 0x0000) 0 0

/-- Independent mathematical specification of `bestIdx` being the exact first (`selectLast = false`)
    or last (`selectLast = true`) extremum (`isMax = true` for `ArgMax`, `false` for `ArgMin`) of
    `xs` under the independent finite-FP16 total order `f16FiniteCmp`. -/
def IsMathArgExtremumIdx (isMax selectLast : Bool) (xs : List UInt16) (bestIdx : Nat) : Prop :=
  ∃ hBest : bestIdx < xs.length,
    (∀ (j : Nat) (hj : j < xs.length),
      if isMax then f16FiniteCmp xs[j] xs[bestIdx] ≠ .gt
      else f16FiniteCmp xs[j] xs[bestIdx] ≠ .lt) ∧
    (selectLast = false → ∀ (j : Nat) (hj : j < xs.length), j < bestIdx →
      f16FiniteCmp xs[j] xs[bestIdx] ≠ .eq) ∧
    (selectLast = true → ∀ (j : Nat) (hj : j < xs.length), bestIdx < j →
      f16FiniteCmp xs[j] xs[bestIdx] ≠ .eq)

/-- 10. Independent finite-FP16 mathematical correctness of the `ArgMax`/`ArgMin` candidate gadget
        and full-slice extremum + tie-breaking reduction over BOTH hardware reducers (`evalPeReduceCell`
        and `evalNeChannelReducePixel`) for all finite slices of length `1 ≤ xs.length ≤ 2048`
        (handling `-0.0`/`+0.0`, subnormals, opposite-sign overflow deltas, and first/last ties). -/
def S_wave4_argMaxMin_math : Prop :=
  (∀ (selectLast : Bool) (axisDim idx : Nat) (v ext : UInt16),
    idx < axisDim → axisDim ≤ 2048 →
    f16IsFinite v = true → f16IsFinite ext = true →
    evalWave4ArgCandidateFp16 selectLast axisDim v ext idx =
      if f16FiniteCmp v ext == .eq then natToF16Exact idx
      else if selectLast then f16NegOne else natToF16Exact axisDim) ∧
  (∀ (isMax selectLast : Bool) (xs : List UInt16),
    1 ≤ xs.length → xs.length ≤ 2048 →
    (∀ v ∈ xs, f16IsFinite v = true) →
    ∃ bestIdx : Nat,
      IsMathArgExtremumIdx isMax selectLast xs bestIdx ∧
      (let extPe := evalWave4PeSliceExt isMax xs
       let candsPe := (List.range xs.length).map fun i =>
         evalWave4ArgCandidateFp16 selectLast xs.length (xs.getD i 0x0000) extPe i
       evalWave4PeSliceExt selectLast candsPe = natToF16Exact bestIdx) ∧
      (let extNe := evalWave4NeSliceExt isMax xs
       let candsNe := (List.range xs.length).map fun i =>
         evalWave4ArgCandidateFp16 selectLast xs.length (xs.getD i 0x0000) extNe i
       evalWave4NeSliceExt selectLast candsNe = natToF16Exact bestIdx))

/-- 11. Size-1 exact-zero mathematical correctness for `LogSoftmax` and `ArgMax`/`ArgMin`:
        `linearAct 0 0` (`peChain (some +0.0) (some +0.0) none`) maps every finite FP16 word
        to exact `+0.0` (`f16PosZero`). -/
def S_wave4_size1_zero_math : Prop :=
  ∀ u : UInt16, f16IsFinite u = true →
    evalDagUnaryOp (.peChain (some f16PosZero) (some f16PosZero) none) u = f16PosZero

/-- Instantiate a Wave 4 `TypedCoreStep` template slice as `IRNode CoreOp` nodes matching
    `Vane.IR.decomposeNode`'s naming, intermediate `nextId` allocation, and final output binding. -/
def instantiateWave4DecomposeSteps (baseName : String) (xId : ValueId) (baseId : ValueId)
    (finalOut : ValueId × TensorType) (steps : Array TypedCoreStep) : Array (IRNode CoreOp) :=
  Array.ofFn (n := steps.size) fun k =>
    let st := steps[k.val]
    let inps := st.inputRefs.map fun r => if r == 0 then xId else baseId + (r - 1)
    let outBind := if k.val + 1 == steps.size then finalOut else (baseId + k.val, st.outTy)
    {
      name := st.nodeName baseName
      op := st.op
      inputs := inps
      outputs := #[outBind]
    }

/-- 12. Exact equivalence between Wave 4's pure Softmax helpers (`softmaxRedShapeWave4`,
        `resolveSoftmaxRedAxesWave4`, `decomposeWave4SoftmaxSteps?`) and `Vane/IR/Passes/Decompose.lean`
        (`Vane.IR.softmaxRedShape`, `Vane.IR.resolveSoftmaxRedAxes`, and `Vane.IR.decomposeNode`
        on `HighOp.softmax`, covering both 5-step PE `invSum` and 6-step NE channel-sum + LUT
        `inverse` branches). -/
def S_wave4_softmax_decompose_eq : Prop :=
  (∀ shape redAxes, softmaxRedShapeWave4 shape redAxes = Vane.IR.softmaxRedShape shape redAxes) ∧
  (∀ rank axis legacyOpset ctx,
    (resolveSoftmaxRedAxesWave4 rank axis legacyOpset).toOption =
      (Vane.IR.resolveSoftmaxRedAxes rank axis legacyOpset ctx).toOption) ∧
  (∀ (gInputs : Array (ValueId × String × TensorType)) (allowViewOps : Bool)
      (st : DecomposeState) (lbl : String) (axis : Int) (legacyOpset : Bool)
      (xId outId : ValueId) (xTy outTy : TensorType) (steps : Array TypedCoreStep),
    let xId' := lookupAlias st.aliases xId
    lookupTypeInCore gInputs st.outNodes xId' = some xTy →
    decomposeWave4SoftmaxSteps? (.softmax axis legacyOpset) xTy = some steps →
    let nd : IRNode HighOp := {
      name := lbl
      op := .softmax axis legacyOpset
      inputs := #[xId]
      outputs := #[(outId, outTy)]
    }
    Vane.IR.decomposeNode gInputs allowViewOps st nd =
      .ok {
        outNodes := st.outNodes ++ instantiateWave4DecomposeSteps lbl xId' st.nextId (outId, outTy) steps
        aliases := st.aliases
        nextId := st.nextId + (steps.size - 1)
        elidedCount := st.elidedCount
      })

/-- 13. Independent shape & axis invariants for `normalizeReduceAxesAux` and `lowerVerifiedReduceOp?`:
        rank preservation (`outTy.shape.size = inShape.size`), axis deduplication (`axes.toList.Nodup`),
        in-bounds axes (`∀ a ∈ axes.toList, a < inShape.size`), and exact `keepdims=1` dimension
        mapping (`outTy.shape[j]! = if axes.contains j then 1 else inShape[j]!`). -/
def S_wave4_reduce_axes_shape_math : Prop :=
  (∀ (rank : Nat) (raw : List Int) (axesIn outIn axesOut outOut : Array Nat),
    outIn.size = rank →
    axesIn.toList.Nodup →
    (∀ a ∈ axesIn.toList, a < rank) →
    normalizeReduceAxesAux rank raw axesIn outIn = .ok (axesOut, outOut) →
    outOut.size = rank ∧
    axesOut.toList.Nodup ∧
    (∀ a ∈ axesOut.toList, a < rank) ∧
    (∀ j : Nat, j < rank →
      outOut[j]! = if axesOut.contains j then (if axesIn.contains j then outIn[j]! else 1) else outIn[j]!)) ∧
  (∀ (opType : String) (attrs : Array OnnxAttribute) (optAxes? : Option (Array Int))
      (inShape : Array Nat) (plan : VerifiedReducePlan),
    lowerVerifiedReduceOp? opType attrs optAxes? inShape = .ok (some plan) →
    match plan with
    | .noop outTy =>
      outTy.shape.size = inShape.size ∧
      ∀ j : Nat, j < inShape.size → outTy.shape[j]! = inShape[j]!
    | .reduce cop outTy =>
      ∃ redOp axes,
        cop = .reduce redOp axes true 0 ∧
        outTy.shape.size = inShape.size ∧
        axes.toList.Nodup ∧
        (∀ a ∈ axes.toList, a < inShape.size) ∧
        (∀ j : Nat, j < inShape.size →
          outTy.shape[j]! = if axes.contains j then 1 else inShape[j]!))

end Vane.Spec
