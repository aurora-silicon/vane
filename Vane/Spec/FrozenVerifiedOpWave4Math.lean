module

public import Vane.Spec.FrozenVerifiedOpWave4

@[expose] public section

/-!
# Frozen Follow-Up Mathematical & Tensor-Bridge Specifications — Wave 4 (`FrozenVerifiedOpWave4Math`)

Strictly append-only extension of `Vane/Spec/FrozenVerifiedOpWave4.lean` (which remains frozen at
its `main` SHA-256 pin). Adds 3 frozen specifications (Specs 14–16) and their supporting
spec-owned definitions:
14. `S_wave4_argMaxMin_tensor_bridge`: end-to-end 4D tensor-to-slice mathematical bridge for
    `ArgMax` and `ArgMin`, connecting tensor-level `evalWave4ArgExtremumFp16` (across ALL 4D axes
    `0, 1, 2, 3`, including size-1 exact-zero, direct W/C/H paths, and 11-step `C = 1` / 12-step
    `C > 1` C↔H transpose-wrapped H-axis `W > 1` paths) to per-slice `IsMathArgExtremumIdx` +
    `natToF16Exact bestIdx`;
15. `S_wave4_softmax_math`: independent finite-FP16 mathematical properties of `Softmax`
    (unconditional max-shift `≤ 0` with `0` attained at max, unconditional PE `invSum ∈ [0, 1]`
    over `peRedInvTable`, unconditional PE `mul` closure on `[0, 1]`, and slice-level `[0, 1]`
    output bounds for both PE 5-step and NE 6-step paths under `Wave4SoftmaxLutBounds`);
16. `S_wave4_logSoftmax_math`: independent finite-FP16 mathematical properties of `LogSoftmax`
    (unconditional PE `sum ≥ 1` and NE Q15.16 `sum ≥ 1`, unconditional `ln(2)` scaling and final
    subtraction `[-Inf, 0] - [0, +Inf] ⊆ [-Inf, 0]`, and slice-level `≤ 0` output bounds for both
    PE and NE paths under `Wave4LogSoftmaxLutBounds`).

## Scope & Honest Framing Notes (Follow-Up Clarifications)

- **Reductions (`Reduce*`) legacy default axes**: when `axes` is omitted with
  `noop_with_empty_axes = 0`, Vane uses legacy batch-1 default axes (`[1, 2, 3]` for rank 4,
  `[1]` for rank 2, `[0, 1, 2]` for rank 3), which diverges from strict ONNX all-axes reduction
  if `N > 1` on rank 2 or rank 4 (runtime ANE shapes require `N = 1`, and zero-size input dims
  such as `[1, 0, 2, 2]` are rejected fail-closed at ONNX shape loading).
- **`Softmax` / `LogSoftmax` LUT boundary**: because `Vane.Lut.buildLutTable` uses opaque `Float`
  primitives, the max-shift, PE `invSum`/`sum`, NE Q15.16 `sum`, and PE `mul`/`sub` steps are
  proven unconditionally in the Lean kernel, while the slice-level range bounds (`[0, 1]` for
  `Softmax`, `≤ 0` for `LogSoftmax`) are parameterized over the explicit LUT range contracts
  `Wave4SoftmaxLutBounds` / `Wave4LogSoftmaxLutBounds`, which are exhaustively checked across all
  65,536 FP16 words against the production `.exp`, `.inverse`, and `.log2` ANE LUT tables in
  `Test/VerifiedOpWave4.lean`.
- **Finite-input scope & exponent-31 (`±Inf` / `NaN`) words**: all Wave 4 mathematical proofs
  (`wave4_argMaxMin_math`, `wave4_argMaxMin_tensor_bridge`, `wave4_size1_zero_math`,
  `wave4_softmax_math`, `wave4_logSoftmax_math`) are scoped strictly to **finite FP16 inputs**
  (`f16IsFinite`, exponent `< 31`). Under the pinned PE machine model (`Vane/Spec/Machine.lean`,
  `F16Exact.ofBits`, backed by 136/136 H16 PE arithmetic checks in `Vane/Spec/EVIDENCE.md`),
  exponent-31 patterns decode as the finite extended dyadic binade `±(1 + frac/1024) * 2^16`, so
  `0x7c00 - 0x7c00 = 0x0000` (giving the winning index for `ArgMax(+Inf)` / `ArgMin(-Inf)`, pinned
  in `Test/VerifiedOpWave4.lean`), `0 * 0x7c00 = 0x0000` for size-1 `linearAct 0 0`
  (`peChain (some +0.0) (some +0.0) none`), and NaN bit patterns such as `0x7e00` decode as
  `1.5 * 2^16 > 0x7c00` (non-finite / NaN `ArgMax`/`ArgMin` behavior is outside the finite-input
  theorem scope and unspecified). End-to-end ANE silicon behavior on exponent-31 inputs for these
  `ArgMax`/`ArgMin`/size-1 lowering paths has not been measured on device.

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.TaskStream
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOpWave4
open Vane.Spec.Machine

/-- Extract the 1D FP16 slice along 4D `axis ∈ {0, 1, 2, 3}` of a `[1, c, h, w]` tensor `x`
    anchored at output coordinates `(ch, r, col)` (the coordinate along `axis` is swept across
    `0 .. axisDim - 1`). -/
def wave4Slice4D (c h w axis ch r col : Nat) (x : TensorVal UInt16) : List UInt16 :=
  let d : TensorDims := { c := c, h := h, w := w }
  let get (ci ri wi : Nat) : UInt16 :=
    let idx := flatIdx4D d ci ri wi
    if hlt : idx < shapeProd x.shape then x.data ⟨idx, hlt⟩ else 0x0000
  match axis with
  | 0 => [get ch r col]
  | 1 => (List.range c).map fun ci => get ci r col
  | 2 => (List.range h).map fun ri => get ch ri col
  | 3 => (List.range w).map fun wi => get ch r wi
  | _ => []

/-- 14. End-to-end 4D tensor-to-slice mathematical bridge for `ArgMax` and `ArgMin`:
        connects tensor-level `evalWave4ArgExtremumFp16` (across ALL 4D axes `0, 1, 2, 3`:
        size-1 exact-zero, direct W-axis PE, direct C-axis PE (`W = 1`) and NE (`W > 1`),
        direct H-axis PE (`W = 1`), and C↔H transpose-wrapped 11-step `C = 1` / 12-step `C > 1`
        H-axis `W > 1` paths) to per-slice `IsMathArgExtremumIdx` + `natToF16Exact bestIdx`,
        proving that the index ramp broadcasts along the exact reduced axis and C↔H transposes
        round-trip back to the expected `[1, oc, oh, ow]` output layout. -/
def S_wave4_argMaxMin_tensor_bridge : Prop :=
  ∀ (opType : String) (attrs : Array OnnxAttribute) (allowViewOps : Bool)
    (c h w : Nat) (x y : TensorVal UInt16),
    let inTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
    0 < c → 0 < h → 0 < w →
    x.shape = [1, c, h, w] →
    (∀ i : Fin (shapeProd x.shape), f16IsFinite (x.data i) = true) →
    evalWave4ArgExtremumFp16 opType attrs allowViewOps x inTy = some y →
    ∃ va : ValidatedArgExtremumAttrs,
      validateArgExtremumAttrs? opType attrs = .ok (some va) ∧
      let axInt : Int := if va.axisRaw < 0 then va.axisRaw + 4 else va.axisRaw
      let axis := axInt.toNat
      let oc := if axis == 1 then 1 else c
      let oh := if axis == 2 then 1 else h
      let ow := if axis == 3 then 1 else w
      0 ≤ axInt ∧ axInt < 4 ∧
      y.shape = [1, oc, oh, ow] ∧
      ∀ (ch : Fin oc) (r : Fin oh) (col : Fin ow),
        ∃ (hlt : flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val < shapeProd y.shape)
          (bestIdx : Nat),
          IsMathArgExtremumIdx (va.kind == .argMax) va.selectLast
            (wave4Slice4D c h w axis ch.val r.val col.val x) bestIdx ∧
          y.data ⟨flatIdx4D { c := oc, h := oh, w := ow } ch.val r.val col.val, hlt⟩ =
            natToF16Exact bestIdx

/-- Independent FP16 predicate: `u` is non-positive (`+0.0`, `-0.0`, finite negative, or `-Inf`,
    which can arise when subtracting a large positive maximum from a large negative finite FP16
    value). -/
def f16IsNonPosOrNegInf (u : UInt16) : Bool :=
  u == f16PosZero || ((u &&& 0x8000) != 0 && u.toNat % 32768 ≤ 31744)

/-- Independent FP16 predicate: `u` is finite and lies in `[0.0, 1.0]` (sign bit `0` and
    `0x0000 ≤ u ≤ 0x3c00`). -/
def f16InUnitInterval (u : UInt16) : Bool :=
  (u &&& 0x8000) == 0 && u.toNat ≤ 0x3c00

/-- Independent FP16 predicate: `u` lies in `[1.0, +Inf]` (sign bit `0` and
    `0x3c00 ≤ u ≤ 0x7c00`). -/
def f16GeOneOrPosInf (u : UInt16) : Bool :=
  (u &&& 0x8000) == 0 && 0x3c00 ≤ u.toNat && u.toNat ≤ 0x7c00

/-- Independent FP16 predicate: `u` is non-negative (`+0.0`, finite positive, or `+Inf`:
    sign bit `0` and `u ≤ 0x7c00`). -/
def f16IsNonNegOrPosInf (u : UInt16) : Bool :=
  (u &&& 0x8000) == 0 && u.toNat ≤ 0x7c00

/-- Hardware PE `sum` reduction of a 1D FP16 slice `xs` via `evalPeReduceCell`. -/
def evalWave4PeSliceSum (xs : List UInt16) : UInt16 :=
  evalPeReduceCell 1 1 xs.length (peReduceKindOf .sum xs.length 0)
    (fun _ _ i => xs.getD i 0x0000)

/-- Hardware PE `invSum` reduction of a 1D FP16 slice `xs` via `evalPeReduceCell`. -/
def evalWave4PeSliceInvSum (xs : List UInt16) : UInt16 :=
  evalPeReduceCell 1 1 xs.length (peReduceKindOf .invSum xs.length 0)
    (fun _ _ i => xs.getD i 0x0000)

/-- Hardware NE channel `sum` reduction of a 1D FP16 slice `xs` via `evalNeChannelReducePixel`. -/
def evalWave4NeSliceSum (xs : List UInt16) : UInt16 :=
  evalNeChannelReducePixel xs.length (.sum 0x3c00)
    (fun i _ _ => xs.getD i 0x0000) 0 0

/-- Explicit ANE LUT range contract for `Softmax` (`.exp` and `.inverse` LUTs), verified
    exhaustively over all 65,536 FP16 words in `Test/VerifiedOpWave4.lean`:
    - `exp(+0.0) = 1.0` (`0x3c00`);
    - `exp(u) ∈ [0.0, 1.0]` for every `u ∈ [-Inf, 0.0]`;
    - `inverse(s) ∈ [0.0, 1.0]` for every `s ∈ [1.0, +Inf]`. -/
def Wave4SoftmaxLutBounds (expAct invAct : NeActOpDesc) : Prop :=
  expAct.eval f16PosZero = f16PosOne ∧
  (∀ u : UInt16, f16IsNonPosOrNegInf u = true → f16InUnitInterval (expAct.eval u) = true) ∧
  (∀ s : UInt16, f16GeOneOrPosInf s = true → f16InUnitInterval (invAct.eval s) = true)

/-- Explicit ANE LUT range contract for `LogSoftmax` (`.exp` and `.log2` LUTs), verified
    exhaustively over all 65,536 FP16 words in `Test/VerifiedOpWave4.lean`:
    - `exp(+0.0) = 1.0` (`0x3c00`);
    - `exp(u) ∈ [0.0, 1.0]` for every `u ∈ [-Inf, 0.0]`;
    - `log2(1.0) = +0.0` (`0x0000`);
    - `log2(s) ∈ [0.0, +Inf]` for every `s ∈ [1.0, +Inf]`. -/
def Wave4LogSoftmaxLutBounds (expAct log2Act : NeActOpDesc) : Prop :=
  expAct.eval f16PosZero = f16PosOne ∧
  (∀ u : UInt16, f16IsNonPosOrNegInf u = true → f16InUnitInterval (expAct.eval u) = true) ∧
  log2Act.eval f16PosOne = f16PosZero ∧
  (∀ s : UInt16, f16GeOneOrPosInf s = true → f16IsNonNegOrPosInf (log2Act.eval s) = true)

/-- 15. Independent finite-FP16 mathematical properties of `Softmax`:
        (a) Unconditional max-shift: for every finite FP16 `x ≤ m`, `peF16Binary .sub x m` lies in
            `[-Inf, 0.0]`, and at any maximum position (`f16FiniteCmp x m = .eq`), `x - m = +0.0`;
        (b) Unconditional PE `invSum` range: for any slice `ex` in `[0.0, 1.0]` containing `1.0`,
            `evalWave4PeSliceInvSum ex ∈ [0.0, 1.0]` (using pure zero-`Float` `peRedInvTable`);
        (c) Unconditional PE `mul` closure: `[0.0, 1.0] * [0.0, 1.0] ⊆ [0.0, 1.0]`;
        (d) Slice-level Softmax `[0.0, 1.0]` range (both PE `invSum` 5-step path and NE
            channel-sum + `inverse` LUT 6-step path) for every non-empty finite FP16 slice under
            `Wave4SoftmaxLutBounds`. -/
def S_wave4_softmax_math : Prop :=
  (∀ x m : UInt16, f16IsFinite x = true → f16IsFinite m = true → f16FiniteCmp x m ≠ .gt →
    f16IsNonPosOrNegInf (peF16Binary .sub x m) = true ∧
    (f16FiniteCmp x m = .eq → peF16Binary .sub x m = f16PosZero)) ∧
  (∀ ex : List UInt16, 1 ≤ ex.length →
    (∀ e ∈ ex, f16InUnitInterval e = true) → f16PosOne ∈ ex →
    f16InUnitInterval (evalWave4PeSliceInvSum ex) = true) ∧
  (∀ a b : UInt16, f16InUnitInterval a = true → f16InUnitInterval b = true →
    f16InUnitInterval (peF16Binary .mul a b) = true) ∧
  (∀ (expAct invAct : NeActOpDesc) (xs : List UInt16),
    Wave4SoftmaxLutBounds expAct invAct →
    1 ≤ xs.length →
    (∀ v ∈ xs, f16IsFinite v = true) →
    (let mPe := evalWave4PeSliceExt true xs
     let shiftedPe := xs.map fun v => peF16Binary .sub v mPe
     let exPe := shiftedPe.map expAct.eval
     let invPe := evalWave4PeSliceInvSum exPe
     (f16PosZero ∈ shiftedPe) ∧
     (f16PosOne ∈ exPe) ∧
     (∀ y ∈ exPe.map (fun e => peF16Binary .mul e invPe), f16InUnitInterval y = true)) ∧
    (let mNe := evalWave4NeSliceExt true xs
     let shiftedNe := xs.map fun v => peF16Binary .sub v mNe
     let exNe := shiftedNe.map expAct.eval
     let sumNe := evalWave4NeSliceSum exNe
     let invNe := invAct.eval sumNe
     (f16PosZero ∈ shiftedNe) ∧
     (f16PosOne ∈ exNe) ∧
     f16GeOneOrPosInf sumNe = true ∧
     (∀ y ∈ exNe.map (fun e => peF16Binary .mul e invNe), f16InUnitInterval y = true)))

/-- 16. Independent finite-FP16 mathematical properties of `LogSoftmax`:
        (a) Unconditional PE `sum` & NE Q15.16 `sum` lower bound: for any slice `ex` in `[0.0, 1.0]`
            containing `1.0`, both `evalWave4PeSliceSum ex` and `evalWave4NeSliceSum ex` lie in
            `[1.0, +Inf]`;
        (b) Unconditional `ln(2)` scaling and final subtraction: `peChain(none, none, f16Ln2)` maps
            `+0.0` to `+0.0` and preserves `[0.0, +Inf]`, and `peF16Binary .sub` of `[-Inf, 0.0]`
            minus `[0.0, +Inf]` stays in `[-Inf, 0.0]` (`≤ 0.0`);
        (c) Slice-level LogSoftmax `≤ 0.0` upper bound (both PE `sum` and NE channel `sum`
            paths) for every non-empty finite FP16 slice under `Wave4LogSoftmaxLutBounds`. -/
def S_wave4_logSoftmax_math : Prop :=
  (∀ ex : List UInt16, 1 ≤ ex.length →
    (∀ e ∈ ex, f16InUnitInterval e = true) → f16PosOne ∈ ex →
    f16GeOneOrPosInf (evalWave4PeSliceSum ex) = true ∧
    f16GeOneOrPosInf (evalWave4NeSliceSum ex) = true) ∧
  (evalDagUnaryOp (.peChain none none (some f16Ln2)) f16PosZero = f16PosZero ∧
   (∀ u : UInt16, f16IsNonNegOrPosInf u = true →
     f16IsNonNegOrPosInf (evalDagUnaryOp (.peChain none none (some f16Ln2)) u) = true) ∧
   (∀ a b : UInt16, f16IsNonPosOrNegInf a = true → f16IsNonNegOrPosInf b = true →
     f16IsNonPosOrNegInf (peF16Binary .sub a b) = true)) ∧
  (∀ (expAct log2Act : NeActOpDesc) (xs : List UInt16),
    Wave4LogSoftmaxLutBounds expAct log2Act →
    1 ≤ xs.length →
    (∀ v ∈ xs, f16IsFinite v = true) →
    (let mPe := evalWave4PeSliceExt true xs
     let shiftedPe := xs.map fun v => peF16Binary .sub v mPe
     let exPe := shiftedPe.map expAct.eval
     let sumPe := evalWave4PeSliceSum exPe
     let lsPe := evalWave4LogScalarFp16 log2Act sumPe
     f16GeOneOrPosInf sumPe = true ∧
     f16IsNonNegOrPosInf lsPe = true ∧
     (∀ y ∈ shiftedPe.map (fun s => peF16Binary .sub s lsPe), f16IsNonPosOrNegInf y = true)) ∧
    (let mNe := evalWave4NeSliceExt true xs
     let shiftedNe := xs.map fun v => peF16Binary .sub v mNe
     let exNe := shiftedNe.map expAct.eval
     let sumNe := evalWave4NeSliceSum exNe
     let lsNe := evalWave4LogScalarFp16 log2Act sumNe
     f16GeOneOrPosInf sumNe = true ∧
     f16IsNonNegOrPosInf lsNe = true ∧
     (∀ y ∈ shiftedNe.map (fun s => peF16Binary .sub s lsNe), f16IsNonPosOrNegInf y = true)))

end Vane.Spec
