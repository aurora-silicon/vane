module

public import Vane.Frontend.VerifiedOpWave2

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry — Wave 4 (`VerifiedOpWave4`)

Extends the Wave 1 (`Vane/Frontend/VerifiedOp.lean`, 20 ops), Wave 2
(`Vane/Frontend/VerifiedOpWave2.lean`, 14 ops), and Wave 3
(`Vane/Frontend/VerifiedOpWave3.lean`, 12 ops) verified ONNX lowering registries with
11 reduction, softmax, log-softmax, and arg-extremum ONNX operators backed by machine-checked
ANE-exact FP16 soundness proofs in `Vane/Proofs/VerifiedOpWave4.lean`:

1. Reductions (7): `ReduceL1`, `ReduceL2`, `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`,
   `ReduceSumSquare` (with `keepdims=1` validation, `noop_with_empty_axes`, and axes normalization);
2. Softmax (1): `Softmax` (legacy opset `< 13` vs opset `13+` default axis, axis/rank validation,
   lowering to `HighOp.softmax` and bit-exact CoreIR decomposition);
3. LogSoftmax (1): `LogSoftmax` (legacy vs opset `13+`, non-legacy size-1 axis exact-zero,
   direct 6-step pipeline, and W-preserving C↔H transpose-wrapped 8-step pipeline when reducing H
   with `W > 1` under `allowViewOps = true`);
4. ArgMax / ArgMin (2): `ArgMax`, `ArgMin` (`keepdims=1`, `select_last_index ∈ {0, 1}`,
   `axisDim ∈ 1..2048`, size-1 exact-zero, tie-breaking via pure zero-`Float` FP16 index ramp and
   sentinel, and W-preserving C↔H transpose when reducing H with `W > 1`).

Enforced structurally by `lean-guard legacy-ratchet` and formally by the frozen specifications in
`Vane/Spec/FrozenVerifiedOpWave4.lean` and `Vane/Spec/FrozenVerifiedOpWave4Math.lean` and theorems
in `Vane/Proofs/VerifiedOpWave4.lean`.

## Semantic Caveats & Hardware Edge Cases
- **`Reduce*` legacy default axes (`axes` omitted and `noop_with_empty_axes = 0`)**: follows Vane's
  batch-1 layout convention (`#[1, 2, 3]` for rank 4, `#[1]` for rank 2, `#[0, 1, 2]` for rank 3).
  On rank-2 or rank-4 tensors with batch `N > 1`, this intentionally omits axis `0` and diverges
  from strict ONNX all-axes reduction (runtime ANE tensors require `N = 1`).
- **Finite-input scope & exponent-31 (`±Inf` / `NaN`) words**: all Wave 4 mathematical proofs
  (`wave4_argMaxMin_math`, `wave4_argMaxMin_tensor_bridge`, `wave4_size1_zero_math`,
  `wave4_softmax_math`, `wave4_logSoftmax_math`) in `Vane/Spec/FrozenVerifiedOpWave4.lean` and
  `Vane/Spec/FrozenVerifiedOpWave4Math.lean` are scoped strictly to **finite FP16 inputs**
  (`f16IsFinite`, exponent `< 31`). Under the pinned PE machine model (`Vane/Spec/Machine.lean`,
  `F16Exact.ofBits`, backed by 136/136 H16 PE arithmetic checks in `Vane/Spec/EVIDENCE.md`),
  exponent-31 patterns decode as the finite extended dyadic binade `±(1 + frac/1024) * 2^16`, so
  `0x7c00 - 0x7c00 = 0x0000` (giving the winning index for `ArgMax(+Inf)` / `ArgMin(-Inf)`, pinned
  in `Test/VerifiedOpWave4.lean`), `0 * 0x7c00 = 0x0000` for size-1 `linearAct 0 0`
  (`peChain (some +0.0) (some +0.0) none`), and NaN bit patterns such as `0x7e00` decode as
  `1.5 * 2^16 > 0x7c00` (non-finite / NaN `ArgMax`/`ArgMin` behavior is outside the finite-input
  theorem scope and unspecified). End-to-end ANE silicon behavior on exponent-31 inputs for these
  `ArgMax`/`ArgMin`/size-1 lowering paths has not been measured on device.
-/

namespace Vane.Frontend.VerifiedOpWave4

open Vane.Float16
open Vane.Lut
open Vane.Pool
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOpWave2

-- ============================================================================
-- 1. Pure Attribute, Multi-Shape CoreIR Template & Zero-Float FP16 Helpers
-- ============================================================================

/-- Look up an integer attribute with default value in an ONNX attribute array. -/
def attrIntWave4 (attrs : Array OnnxAttribute) (name : String) (defaultVal : Int) : Int :=
  match attrWave2? attrs name with
  | some a => a.i
  | none => defaultVal

/-- Look up an optional integer-list attribute in an ONNX attribute array. -/
def attrIntsWave4? (attrs : Array OnnxAttribute) (name : String) : Option (Array Int) :=
  (attrWave2? attrs name).map fun a => a.ints

/-- One node in a pure multi-shape Wave 4 CoreIR DAG template:
    - `suffix`: empty string emits base label `lbl`; non-empty emits `s!"{lbl}_{suffix}"`.
    - `op`: closed `CoreOp` executed at this step.
    - `inputRefs`: relative SSA value references (`0` = primary input `x`, `k + 1` = output of
      template step `k` with `k < currentStepIdx`).
    - `outTy`: explicit output `TensorType` of this step (supporting reduced/transposed/index
      intermediate shapes). -/
structure TypedCoreStep where
  suffix : String
  op : CoreOp
  inputRefs : Array Nat
  outTy : TensorType
  deriving BEq, Inhabited

/-- Format the concrete SSA node name for a `TypedCoreStep` from base label `lbl`. -/
def TypedCoreStep.nodeName (step : TypedCoreStep) (lbl : String) : String :=
  if step.suffix.isEmpty then lbl else s!"{lbl}_{step.suffix}"

/-- Pure zero-`Float` exact IEEE-754 binary16 encoding for integers `n ∈ [0, 2048]`
    (every integer in `0..2048` is represented with zero rounding error in FP16). -/
def natToF16Exact (n : Nat) : UInt16 :=
  if n == 0 then f16PosZero
  else
    let e := Nat.log2 n
    let biasedExp := 15 + e
    let frac := if e <= 10 then (n - (1 <<< e)) <<< (10 - e) else 0
    ((biasedExp <<< 10) ||| frac).toUInt16

/-- Pack an `Array UInt16` of FP16 words into little-endian `ByteArray` (`2 * words.size` bytes). -/
def f16WordsToBytes (words : Array UInt16) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 2 * words.size) fun i =>
    let w := words[i.val / 2]'(by omega)
    if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)

/-- Pure helper computing the reduced shape for Softmax / LogSoftmax (setting each axis in
    `redAxes` to `1`), matching `Vane.IR.softmaxRedShape` bit-for-bit. -/
def softmaxRedShapeWave4 (shape : Array Nat) (redAxes : Array Nat) : Array Nat :=
  redAxes.foldl (fun sh a => if a < sh.size then sh.set! a 1 else sh) shape

/-- Pure helper resolving the reduction axes for `Softmax` and `LogSoftmax`, matching
    `Vane.IR.resolveSoftmaxRedAxes` bit-for-bit. -/
def resolveSoftmaxRedAxesWave4 (rank : Nat) (axis : Int) (legacyOpset : Bool) :
    Except String (Array Nat) := do
  let ax := if axis < 0 then axis + (rank : Int) else axis
  if legacyOpset then
    if rank == 3 then
      if ax == 2 then pure #[2]
      else throw s!"3D Softmax (legacy opset) axis {axis} not supported (expected -1 or 2)"
    else if rank == 4 then
      match ax with
      | 0 | 1 => pure #[1, 2, 3]
      | 2 => pure #[2, 3]
      | 3 => pure #[3]
      | _ => throw s!"Softmax (legacy opset) axis {axis} out of range [0,3]"
    else if rank == 2 then
      if ax == 1 then pure #[1]
      else throw s!"2D Softmax axis {axis} not supported"
    else
      throw s!"Softmax unsupported rank {rank}"
  else
    if rank == 3 then
      if ax == 2 then pure #[2]
      else throw s!"3D Softmax axis {axis} not supported (expected -1 or 2)"
    else if rank == 4 then
      match ax with
      | 1 => pure #[1]
      | 2 => pure #[2]
      | 3 => pure #[3]
      | _ => throw s!"Softmax axis {axis} not in \{1,2,3}"
    else if rank == 2 then
      if ax == 1 then pure #[1]
      else throw s!"2D Softmax axis {axis} not supported"
    else
      throw s!"Softmax unsupported rank {rank}"

-- ============================================================================
-- 2. Family 1: Reductions (ReduceL1, ReduceL2, ReduceMax, ReduceMean,
--                          ReduceMin, ReduceSum, ReduceSumSquare)
-- ============================================================================

/-- Parse an ONNX `op_type` into one of the 7 Wave 4 reduction operators (`ReduceOp`), if supported. -/
def parseReduceOp? : String → Option ReduceOp
  | "ReduceL1"        => some .l1
  | "ReduceL2"        => some .l2
  | "ReduceMax"       => some .max
  | "ReduceMean"      => some .mean
  | "ReduceMin"       => some .min
  | "ReduceSum"       => some .sum
  | "ReduceSumSquare" => some .sumSquare
  | _                 => none

/-- Validated lowering decision for a Wave 4 reduction operator:
    - `.noop outTy`: `noop_with_empty_axes != 0` with empty axes (0-step identity passthrough);
    - `.reduce op outTy`: single `CoreOp.reduce` node with `keepDims = true` and `eps = 0`. -/
inductive VerifiedReducePlan where
  | noop (outTy : TensorType)
  | reduce (op : CoreOp) (outTy : TensorType)
  deriving BEq, Inhabited

/-- Pure structural-recursion helper normalizing signed ONNX reduction axes against `rank`,
    deduplicating while preserving order, and computing the `keepdims=1` output shape. -/
def normalizeReduceAxesAux (rank : Nat) :
    List Int → Array Nat → Array Nat → Except String (Array Nat × Array Nat)
  | [], axes, outShape => .ok (axes, outShape)
  | ax0 :: rest, axes, outShape =>
    let ax := if ax0 < 0 then ax0 + (rank : Int) else ax0
    if ax < 0 || ax >= (rank : Int) then
      .error s!"reduce axis {ax0} out of range for rank {rank}"
    else
      let aNat := ax.toNat
      if axes.contains aNat then
        normalizeReduceAxesAux rank rest axes outShape
      else
        normalizeReduceAxesAux rank rest (axes.push aNat) (outShape.set! aNat 1)

/-- Pure computable lowering for all 7 Wave 4 reduction operators (`ReduceL1`, `ReduceL2`,
    `ReduceMax`, `ReduceMean`, `ReduceMin`, `ReduceSum`, `ReduceSumSquare`) with fail-closed
    `keepdims`, `noop_with_empty_axes`, and axis-range validation matching `Vane/Frontend/Lower.lean`
    bit-for-bit. -/
def lowerVerifiedReduceOp? (opType : String) (attrs : Array OnnxAttribute)
    (optAxesInput? : Option (Array Int)) (inShape : Array Nat) :
    Except String (Option VerifiedReducePlan) :=
  match parseReduceOp? opType with
  | none => .ok none
  | some redOp => do
    let kd := attrIntWave4 attrs "keepdims" 1
    if kd == 0 then
      throw "keepdims=0 is not supported (Vane reduce preserves 4D rank with keepdims=1)"
    if kd != 1 then
      throw s!"invalid keepdims={kd} (expected 0 or 1)"
    let rawAxes := match attrIntsWave4? attrs "axes" with
      | some ax => ax
      | none => optAxesInput?.getD #[]
    if rawAxes.isEmpty && attrIntWave4 attrs "noop_with_empty_axes" 0 != 0 then
      pure (some (.noop { shape := inShape, dtype := .fp16 }))
    else
      let rank := inShape.size
      let effRaw : Array Int :=
        if rawAxes.isEmpty then
          if rank == 3 then #[0, 1, 2]
          else if rank == 2 then #[1]
          else #[1, 2, 3]
        else rawAxes
      let (axes, outShape) ← normalizeReduceAxesAux rank effRaw.toList #[] inShape
      pure (some (.reduce (.reduce redOp axes true 0) { shape := outShape, dtype := .fp16 }))

-- ============================================================================
-- 3. Family 2: Softmax (`HighOp.softmax` + Exact CoreIR Decomposition)
-- ============================================================================

/-- Pure predicate identifying ONNX `Softmax`. -/
def isVerifiedSoftmaxOp (opType : String) : Bool :=
  opType == "Softmax"

/-- Pure computable lowering for ONNX `Softmax`: handles legacy (`opset < 13`, default `axis = 1`)
    vs opset `13+` (default `axis = -1`), validates rank/axis via `resolveSoftmaxRedAxesWave4`,
    and emits `HighOp.softmax axis legacySoftmax`. -/
def lowerVerifiedSoftmaxOp? (opType : String) (attrs : Array OnnxAttribute)
    (legacySoftmax : Bool) (inShape : Array Nat) : Except String (Option HighOp) :=
  if !isVerifiedSoftmaxOp opType then .ok none
  else do
    let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
    let _ ← resolveSoftmaxRedAxesWave4 inShape.size axis legacySoftmax
    pure (some (.softmax axis legacySoftmax))

/-- Pure multi-shape CoreIR template decomposition of `HighOp.softmax`, matching
    `Vane.IR.decomposeNode`'s `.softmax` arm bit-for-bit:
    - 4D channel-only (`redAxes = #[1]`) with `W > 1`: 6 steps (`max`, `sub`, `exp`, `sum`,
      `invsum` LUT inverse, `mul`);
    - All other legal shapes/axes: 5 steps (`max`, `sub`, `exp`, `invsum` PE `reduce .invSum`,
      `mul`). -/
def decomposeWave4SoftmaxSteps? (hop : HighOp) (xTy : TensorType) :
    Option (Array TypedCoreStep) :=
  match hop with
  | .softmax axis legacyOpset =>
    match resolveSoftmaxRedAxesWave4 xTy.shape.size axis legacyOpset with
    | .error _ => none
    | .ok redAxes =>
      let redTy : TensorType := { shape := softmaxRedShapeWave4 xTy.shape redAxes, dtype := xTy.dtype }
      let isChannelOnlyWithW := xTy.shape.size == 4 && redAxes == #[1] && xTy.shape.getD 3 0 > 1
      if isChannelOnlyWithW then
        some #[
          { suffix := "max",    op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := redTy },
          { suffix := "sub",    op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := xTy },
          { suffix := "exp",    op := .lut (.lut .exp),            inputRefs := #[2],    outTy := xTy },
          { suffix := "sum",    op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := redTy },
          { suffix := "invsum", op := .lut (.lut .inverse),        inputRefs := #[4],    outTy := redTy },
          { suffix := "",       op := .elemBinary .mul,            inputRefs := #[3, 5], outTy := xTy }
        ]
      else
        some #[
          { suffix := "max",    op := .reduce .max redAxes true 0,    inputRefs := #[0],    outTy := redTy },
          { suffix := "sub",    op := .elemBinary .sub,               inputRefs := #[0, 1], outTy := xTy },
          { suffix := "exp",    op := .lut (.lut .exp),               inputRefs := #[2],    outTy := xTy },
          { suffix := "invsum", op := .reduce .invSum redAxes true 0, inputRefs := #[3],    outTy := redTy },
          { suffix := "",       op := .elemBinary .mul,               inputRefs := #[3, 4], outTy := xTy }
        ]
  | _ => none

-- ============================================================================
-- 4. Family 3: LogSoftmax (`decodeLogSoftmaxNodeIR` Exact CoreIR Plan)
-- ============================================================================

/-- Pure predicate identifying ONNX `LogSoftmax`. -/
def isVerifiedLogSoftmaxOp (opType : String) : Bool :=
  opType == "LogSoftmax"

/-- Pure computable lowering for ONNX `LogSoftmax` matching `decodeLogSoftmaxNodeIR` bit-for-bit:
    - Non-legacy single-axis size-1: 1-step exact `0.0` (`linearAct 0 0`);
    - 4D H-axis (`redAxes = #[2]`) with `W > 1`: requires `allowViewOps = true` (fail-closed
      otherwise) and emits 8 steps wrapped in C↔H `[0, 2, 1, 3]` transposes;
    - All other legal shapes/axes: emits 6 direct CoreIR steps (`max`, `shift`, `exp`, `sum`,
      `log`, `sub`). -/
def lowerVerifiedLogSoftmaxOp? (opType : String) (attrs : Array OnnxAttribute)
    (legacySoftmax allowViewOps : Bool) (inShape : Array Nat) :
    Except String (Option (Array TypedCoreStep)) :=
  if !isVerifiedLogSoftmaxOp opType then .ok none
  else do
    let rank := inShape.size
    let axis := if legacySoftmax then attrIntWave4 attrs "axis" 1 else attrIntWave4 attrs "axis" (-1)
    let axInt := if axis < 0 then axis + (rank : Int) else axis
    if axInt < 0 || axInt >= (rank : Int) then
      throw s!"LogSoftmax axis {axis} out of range [{-(rank : Int)}, {rank - 1}] for rank {rank}"
    let axNat := axInt.toNat
    let xTy : TensorType := { shape := inShape, dtype := .fp16 }
    if !legacySoftmax && inShape.getD axNat 0 == 1 then
      pure (some #[
        { suffix := "", op := .elemUnary (.linearAct f16PosZero f16PosZero), inputRefs := #[0], outTy := xTy }
      ])
    else
      let redAxes ← resolveSoftmaxRedAxesWave4 rank axis legacySoftmax
      let needSwapCH := rank == 4 && redAxes == #[2] && inShape.getD 3 0 > 1
      if needSwapCH && !allowViewOps then
        throw s!"LogSoftmax along H (axis=2) with W={inShape.getD 3 0} > 1 requires --allow-view-ops=true"
      if needSwapCH then
        let swShape : Array Nat :=
          #[inShape.getD 0 0, inShape.getD 2 0, inShape.getD 1 0, inShape.getD 3 0]
        let workTy : TensorType := { shape := swShape, dtype := .fp16 }
        let redTy : TensorType := { shape := softmaxRedShapeWave4 swShape #[1], dtype := .fp16 }
        pure (some #[
          { suffix := "tr_in", op := .transpose #[0, 2, 1, 3], inputRefs := #[0],    outTy := workTy },
          { suffix := "max",   op := .reduce .max #[1] true 0, inputRefs := #[1],    outTy := redTy },
          { suffix := "shift", op := .elemBinary .sub,         inputRefs := #[1, 2], outTy := workTy },
          { suffix := "exp",   op := .lut (.lut .exp),         inputRefs := #[3],    outTy := workTy },
          { suffix := "sum",   op := .reduce .sum #[1] true 0, inputRefs := #[4],    outTy := redTy },
          { suffix := "log",   op := .elemUnary .log,          inputRefs := #[5],    outTy := redTy },
          { suffix := "sub",   op := .elemBinary .sub,         inputRefs := #[3, 6], outTy := workTy },
          { suffix := "",      op := .transpose #[0, 2, 1, 3], inputRefs := #[7],    outTy := xTy }
        ])
      else
        let redTy : TensorType := { shape := softmaxRedShapeWave4 inShape redAxes, dtype := .fp16 }
        pure (some #[
          { suffix := "max",   op := .reduce .max redAxes true 0, inputRefs := #[0],    outTy := redTy },
          { suffix := "shift", op := .elemBinary .sub,            inputRefs := #[0, 1], outTy := xTy },
          { suffix := "exp",   op := .lut (.lut .exp),            inputRefs := #[2],    outTy := xTy },
          { suffix := "sum",   op := .reduce .sum redAxes true 0, inputRefs := #[3],    outTy := redTy },
          { suffix := "log",   op := .elemUnary .log,             inputRefs := #[4],    outTy := redTy },
          { suffix := "",      op := .elemBinary .sub,            inputRefs := #[2, 5], outTy := xTy }
        ])

-- ============================================================================
-- 5. Family 4: ArgMax / ArgMin (Exact Pure FP16 CoreIR Plan)
-- ============================================================================

/-- Semantic taxonomy of Wave 4 arg-extremum ONNX operators (`ArgMax`, `ArgMin`). -/
inductive ArgExtremumKind where
  | argMax
  | argMin
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 4 arg-extremum operator, if supported. -/
def parseArgExtremumOp? : String → Option ArgExtremumKind
  | "ArgMax" => some .argMax
  | "ArgMin" => some .argMin
  | _        => none

/-- Validated ONNX attributes for `ArgMax` / `ArgMin`. -/
structure ValidatedArgExtremumAttrs where
  kind : ArgExtremumKind
  axisRaw : Int
  selectLast : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Validate ONNX `ArgMax` / `ArgMin` attributes fail-closed (`keepdims = 1`,
    `select_last_index ∈ {0, 1}`, default `axis = 0`). -/
def validateArgExtremumAttrs? (opType : String) (attrs : Array OnnxAttribute) :
    Except String (Option ValidatedArgExtremumAttrs) :=
  match parseArgExtremumOp? opType with
  | none => .ok none
  | some k => do
    let keepDimsInt := attrIntWave4 attrs "keepdims" 1
    if keepDimsInt == 0 then
      throw s!"keepdims=0 is not supported (Vane {opType} preserves tensor rank with keepdims=1)"
    if keepDimsInt != 1 then
      throw s!"invalid keepdims={keepDimsInt} (expected 0 or 1)"
    let selLastInt := attrIntWave4 attrs "select_last_index" 0
    if selLastInt != 0 && selLastInt != 1 then
      throw s!"invalid select_last_index={selLastInt} (expected 0 or 1)"
    pure (some {
      kind := k
      axisRaw := attrIntWave4 attrs "axis" 0
      selectLast := selLastInt == 1
    })

/-- Little-endian packed FP16 byte buffer for exact index ramp `[0, 1, ..., axisDim - 1]`
    (`axisDim ≤ 2048`), pure zero-`Float`. -/
def argExtremumIndexBytes (axisDim : Nat) : ByteArray :=
  f16WordsToBytes (Array.ofFn (n := axisDim) fun i => natToF16Exact i.val)

/-- Pure computable runtime lowering for ONNX `ArgMax` and `ArgMin` matching
    `decodeArgExtremumNodeIR` / `emitArgExtremumIR` bit-for-bit:
    - Validates `keepdims = 1`, `select_last_index ∈ {0, 1}`, rank `∈ {2, 3, 4}`, `N = 1`,
      `axisDim ∈ 1..2048`, 3D last-axis constraint, and `allowViewOps` for 4D H-axis with `W > 1`;
    - `axisDim = 1`: 1-step exact `0.0` (`linearAct 0 0`);
    - Direct (`!needSwapCH`): 10-step pure FP16 DAG (`ext`, `diff`, `sgn`, `neq`, `mask`, `idx`,
      `sel`, `pen`, `cand`, tie-breaking `reduce`);
    - 4D H-axis with `W > 1`: 11 steps when `C = 1` (no post-transpose needed) or 12 steps when
      `C > 1` (wrapped in C↔H `[0, 2, 1, 3]` transposes). -/
def lowerVerifiedArgExtremumOp? (opType : String) (attrs : Array OnnxAttribute)
    (allowViewOps : Bool) (inShape : Array Nat) :
    Except String (Option (Array TypedCoreStep)) := do
  let some va ← validateArgExtremumAttrs? opType attrs | return none
  let rank := inShape.size
  let axInt := if va.axisRaw < 0 then va.axisRaw + (rank : Int) else va.axisRaw
  if axInt < 0 || axInt >= (rank : Int) then
    throw s!"{opType} axis {va.axisRaw} out of range [{-(rank : Int)}, {rank - 1}] for rank {rank}"
  let axis := axInt.toNat
  if rank != 4 && rank != 3 && rank != 2 then
    throw s!"requires 4D, 3D, or 2D input, got rank {rank} ({inShape.toList})"
  if (rank == 4 || rank == 2) && inShape.getD 0 0 != 1 then
    throw s!"batch dimension N={inShape.getD 0 0} != 1"
  let axisDim := inShape.getD axis 0
  if axisDim == 0 || axisDim > 2048 then
    throw s!"axis {axis} dimension {axisDim} must be in 1..2048 (exact FP16 integer limit)"
  if rank == 3 && axis != 2 && axisDim > 1 then
    throw s!"3D ArgMax/ArgMin axis {axis} not supported (expected last axis 2/-1)"
  if axisDim == 1 then
    let outTy : TensorType := { shape := inShape, dtype := .fp16 }
    return some #[
      { suffix := "", op := .elemUnary (.linearAct f16PosZero f16PosZero), inputRefs := #[0], outTy := outTy }
    ]
  let needSwapCH := rank == 4 && axis == 2 && inShape.getD 3 0 > 1
  if needSwapCH && !allowViewOps then
    throw s!"ArgMax/ArgMin along H (axis=2) with W={inShape.getD 3 0} > 1 requires --allow-view-ops=true"
  let extOp : ReduceOp := if va.kind == .argMax then .max else .min
  let tieOp : ReduceOp := if va.selectLast then .max else .min
  let sentinelBits : UInt16 := if va.selectLast then f16NegOne else natToF16Exact axisDim
  let idxBytes := argExtremumIndexBytes axisDim
  if !needSwapCH then
    let workTy : TensorType := { shape := inShape, dtype := .fp16 }
    let redTy : TensorType := { shape := inShape.set! axis 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := (Array.replicate rank 1).set! axis axisDim, dtype := .fp16 }
    return some #[
      { suffix := "ext",  op := .reduce extOp #[axis] true 0,          inputRefs := #[0],    outTy := redTy },
      { suffix := "diff", op := .elemBinary .sub,                      inputRefs := #[0, 1], outTy := workTy },
      { suffix := "sgn",  op := .lut (.lut .sign),                     inputRefs := #[2],    outTy := workTy },
      { suffix := "neq",  op := .elemUnary .abs,                       inputRefs := #[3],    outTy := workTy },
      { suffix := "mask", op := .elemUnary (.scalarRSub f16PosOne),    inputRefs := #[4],    outTy := workTy },
      { suffix := "idx",  op := .const (.fp16 idxBytes),               inputRefs := #[],     outTy := idxTy },
      { suffix := "sel",  op := .elemBinary .mul,                      inputRefs := #[5, 6], outTy := workTy },
      { suffix := "pen",  op := .elemUnary (.scalarMul sentinelBits),  inputRefs := #[4],    outTy := workTy },
      { suffix := "cand", op := .elemBinary .add,                      inputRefs := #[7, 8], outTy := workTy },
      { suffix := "",     op := .reduce tieOp #[axis] true 0,          inputRefs := #[9],    outTy := redTy }
    ]
  else
    let swShape : Array Nat :=
      #[inShape.getD 0 0, inShape.getD 2 0, inShape.getD 1 0, inShape.getD 3 0]
    let workTy : TensorType := { shape := swShape, dtype := .fp16 }
    let redTy : TensorType := { shape := swShape.set! 1 1, dtype := .fp16 }
    let idxTy : TensorType := { shape := #[1, axisDim, 1, 1], dtype := .fp16 }
    let needsPostTr := inShape.getD 1 0 > 1
    if !needsPostTr then
      return some #[
        { suffix := "tr_in", op := .transpose #[0, 2, 1, 3],              inputRefs := #[0],    outTy := workTy },
        { suffix := "ext",   op := .reduce extOp #[1] true 0,             inputRefs := #[1],    outTy := redTy },
        { suffix := "diff",  op := .elemBinary .sub,                      inputRefs := #[1, 2], outTy := workTy },
        { suffix := "sgn",   op := .lut (.lut .sign),                     inputRefs := #[3],    outTy := workTy },
        { suffix := "neq",   op := .elemUnary .abs,                       inputRefs := #[4],    outTy := workTy },
        { suffix := "mask",  op := .elemUnary (.scalarRSub f16PosOne),    inputRefs := #[5],    outTy := workTy },
        { suffix := "idx",   op := .const (.fp16 idxBytes),               inputRefs := #[],     outTy := idxTy },
        { suffix := "sel",   op := .elemBinary .mul,                      inputRefs := #[6, 7], outTy := workTy },
        { suffix := "pen",   op := .elemUnary (.scalarMul sentinelBits),  inputRefs := #[5],    outTy := workTy },
        { suffix := "cand",  op := .elemBinary .add,                      inputRefs := #[8, 9], outTy := workTy },
        { suffix := "",      op := .reduce tieOp #[1] true 0,             inputRefs := #[10],   outTy := redTy }
      ]
    else
      let outTy : TensorType := { shape := inShape.set! 2 1, dtype := .fp16 }
      return some #[
        { suffix := "tr_in", op := .transpose #[0, 2, 1, 3],              inputRefs := #[0],    outTy := workTy },
        { suffix := "ext",   op := .reduce extOp #[1] true 0,             inputRefs := #[1],    outTy := redTy },
        { suffix := "diff",  op := .elemBinary .sub,                      inputRefs := #[1, 2], outTy := workTy },
        { suffix := "sgn",   op := .lut (.lut .sign),                     inputRefs := #[3],    outTy := workTy },
        { suffix := "neq",   op := .elemUnary .abs,                       inputRefs := #[4],    outTy := workTy },
        { suffix := "mask",  op := .elemUnary (.scalarRSub f16PosOne),    inputRefs := #[5],    outTy := workTy },
        { suffix := "idx",   op := .const (.fp16 idxBytes),               inputRefs := #[],     outTy := idxTy },
        { suffix := "sel",   op := .elemBinary .mul,                      inputRefs := #[6, 7], outTy := workTy },
        { suffix := "pen",   op := .elemUnary (.scalarMul sentinelBits),  inputRefs := #[5],    outTy := workTy },
        { suffix := "cand",  op := .elemBinary .add,                      inputRefs := #[8, 9], outTy := workTy },
        { suffix := "red",   op := .reduce tieOp #[1] true 0,             inputRefs := #[10],   outTy := redTy },
        { suffix := "",      op := .transpose #[0, 2, 1, 3],              inputRefs := #[11],   outTy := outTy }
      ]

-- ============================================================================
-- 6. Canonical Sorted Wave 4 Registry List
-- ============================================================================

/-- Strictly sorted canonical list of all 11 Wave 4 ONNX `op_type`s dispatched through the
    proof-gated Wave 4 verified lowering registry. Strictly disjoint from Wave 1's
    `verifiedOnnxOps`, Wave 2's `verifiedOnnxOpsWave2`, Wave 3's `verifiedOnnxOpsWave3`, and
    `Vane/Frontend/legacy-onnx-ops.txt`. -/
def verifiedOnnxOpsWave4 : Array String := #[
  "ArgMax",
  "ArgMin",
  "LogSoftmax",
  "ReduceL1",
  "ReduceL2",
  "ReduceMax",
  "ReduceMean",
  "ReduceMin",
  "ReduceSum",
  "ReduceSumSquare",
  "Softmax"
]

end Vane.Frontend.VerifiedOpWave4
