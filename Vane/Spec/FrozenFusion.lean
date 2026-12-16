module

public import Vane.Backend.LayoutSelect
public import Vane.Backend.SyncAndEmit
public import Vane.IR.Passes.HighFuse
public import Vane.IR.Passes.ViewSimplify
public import Vane.Spec.FrozenCoreFuse
public import Vane.Spec.MachineMicroOp

@[expose] public section

/-!
# Frozen Specifications for Full L1 Fusion (Slice 2)

## Two-Tier `--strict-verified` Verification Guarantee

`--strict-verified` runs full L1 fusion (`enableFusion := !opts.noFuse`) by default and
enforces fail-closed translation validation on the lowered CoreIR graph:

1. **Tier 1 — Post-Fusion `coreFp16Sem → HWX` (0-ULP bit-exact for ALL `--strict-verified` graphs):**
   Every graph accepted by `--strict-verified` (whether fused or compiled with `--no-fuse`)
   satisfies `S_e2e_strict_verified_core_direct_concurrent`: concrete 4-micro-op concurrent HWX
   execution (`runProgramConcurrent` and `runProgramConcurrentDonated`) is 0-ULP bit-identical
   to `evalGraphOutputs coreFp16Sem` on the lowered CoreIR graph across every valid trace.
2. **Tier 2a — Pre-Fusion `coreFp16Sem → HWX` (0-ULP bit-exact for bit-exact L1 fusions):**
   - `Conv(..., .none) + Act` where `isBitExactConvAct neAct = true` (`relu`, all 8 PWL LUTs,
     and unshifted `generalLut` ops with `preScale = 1.0` or finite normalized `|preScale| ≥ 1.0`),
     lifted to whole graphs via `GraphBitExactConvActs` (constraining only `.lut` nodes fed by
     a `Conv(..., .none)` sole producer; standalone shifted LUTs elsewhere in the graph do not
     disqualify the theorem);
   - Bounded true-4D `MatMul + Transpose [0, 1, 3, 2]` (`m > 1 ∧ k ≤ 128` for LHS;
     `k > 1 ∧ n ≤ 128` for RHS), lifted to whole graphs via `GraphBitExactMatmul4D`;
   - Composed end-to-end into `S_e2e_strict_verified_fused_concurrent` (pre-fusion CoreIR →
     `fuseConvActCore` → `fuseMatmulTransposeLoop` → `dce` → `viewSimplify` →
     `lowerCoreToAne` → `compileAneProgram` →
     `runProgramConcurrent` / `runProgramConcurrentDonated`).
3. **Tier 2b — Value-Changing L1 Fusions (unconditional `WellFormed` preservation + exact `Rat`
   algebraic soundness with genuinely non-degenerate witnesses):**
   `Conv + BatchNorm` (f64 affine fold), `Conv + Add(channel bias)`, `x * Sigmoid(x) → SiLU`,
   `MatMul + scalar Mul/Div`, and shifted-LUT `Conv + Act` intentionally alter intermediate fp16
   rounding vs unfused fp16 execution. They unconditionally preserve `WellFormed` for ALL
   `WellFormed` graphs and satisfy exact rational (`Rat`) algebraic soundness (under exact
   dyadic scale/BN predicates `GraphExactMatmulScales` / `GraphExactBnFolds` for scale/BN folds,
   and unconditionally for `fuseConvAddBiasCore`, `fuseMatmulTransposeLoop`, and
   `fuseConvGeluPass`). Pass `--no-fuse` to disable all L1 fusions.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

-- ============================================================================
-- Exact IEEE-754 Bit-to-Rat & Rational Square-Root Helpers
-- ============================================================================

/-- Exact dyadic rational value of an IEEE-754 binary16 bit pattern (`none` for NaN/Inf). -/
def f16ToRat? (bits : UInt16) : Option Rat :=
  let sign := (bits >>> 15) != 0
  let exp := ((bits >>> 10) &&& 0x1f).toNat
  let frac := (bits &&& 0x3ff).toNat
  if exp == 31 then none
  else
    let mag : Rat :=
      if exp == 0 then
        if frac == 0 then 0 else mkRat (frac : Int) (2 ^ 24)
      else
        let mant := 1024 + frac
        if exp ≥ 25 then
          mkRat ((mant * 2 ^ (exp - 25)) : Int) 1
        else
          mkRat (mant : Int) (2 ^ (25 - exp))
    some (if sign then -mag else mag)

/-- Exact dyadic rational value of an IEEE-754 binary64 `Float` via `f.toBits`
    (`none` for NaN/Inf). -/
def f64ToRat? (f : Float) : Option Rat :=
  let bits := f.toBits
  let sign := (bits >>> 63) != 0
  let exp := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if exp == 2047 then none
  else
    let mag : Rat :=
      if exp == 0 then
        if frac == 0 then 0 else mkRat (frac : Int) (2 ^ 1074)
      else
        let mant := 4503599627370496 + frac
        if exp ≥ 1075 then
          mkRat ((mant * 2 ^ (exp - 1075)) : Int) 1
        else
          mkRat (mant : Int) (2 ^ (1075 - exp))
    some (if sign then -mag else mag)

/-- Decode a list of finite `Float` values into exact `Rat` values. -/
def f64ListToRat? : List Float → Option (List Rat)
  | [] => some []
  | f :: rest =>
    match f64ToRat? f, f64ListToRat? rest with
    | some q, some qs => some (q :: qs)
    | _, _ => none

/-- Decode an array of finite `Float` values into exact `Rat` values. -/
def f64ArrayToRat? (fs : Array Float) : Option (Array Rat) :=
  (f64ListToRat? fs.toList).map List.toArray

/-- Exact rational square root via `Nat.sqrt` on the reduced numerator and denominator.
    Returns `some r` (with `r ≥ 0` and `r * r = q`) iff `q ≥ 0` and both reduced numerator
    and denominator are perfect squares. -/
def ratSqrt? (q : Rat) : Option Rat :=
  if q.num < 0 then none
  else
    let n := q.num.toNat
    let d := q.den
    let rn := Nat.sqrt n
    let rd := Nat.sqrt d
    if rn * rn == n && rd * rd == d then
      some (mkRat (rn : Int) rd)
    else none

-- ============================================================================
-- Part A: Pure Mathematical Fusion Laws, Non-Degenerate Witnesses & Soundness
-- ============================================================================

/-- Algebraic law for `Conv + Add(const channel bias)` fusion under any `CoreOp` semantics `sem`.
    Handles both canonical 1D `[Cout]` bias constants (reused directly) and broadcast channel
    bias shapes such as `[1, Cout, 1, 1]` (normalized to a fresh 1D `[Cout]` constant). -/
def ConvAddBiasFusionLaw {α : Type} (sem : OpSemantics CoreOp α) : Prop :=
  ∀ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (bPay : ConstPayload) (bTy convOutTy : TensorType)
    (x w bOrig c y : TensorVal α),
    isChannelBiasShapeCore bTy.shape convOutTy.shape = true →
    bPay.toFloat64?.isSome = true →
    sem.evalOp (.const bPay) [] [bTy] = some [bOrig] →
    sem.evalOp (.conv kh kw sh sw pads groups false .none) [x, w] [convOutTy] = some [c] →
    (sem.evalOp (.elemBinary .add) [c, bOrig] [convOutTy] = some [y] ∨
     sem.evalOp (.elemBinary .add) [bOrig, c] [convOutTy] = some [y]) →
    if bTy.shape == #[convOutTy.shape[1]!] then
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x, w, bOrig] [convOutTy] = some [y]
    else
      ∃ b1D : TensorVal α,
        b1D.shape = [convOutTy.shape[1]!] ∧
        sem.evalOp (.const bPay) [] [{ shape := #[convOutTy.shape[1]!], dtype := bTy.dtype }] = some [b1D] ∧
        sem.evalOp (.conv kh kw sh sw pads groups true .none) [x, w, b1D] [convOutTy] = some [y]

/-- Algebraic law for `MatMul + Transpose` operand folding (LHS and RHS) under any `CoreOp`
    semantics `sem`, binding BOTH operand shapes cleanly to the graph's declared types. -/
def MatmulTransposeFusionLaw {α : Type} (sem : OpSemantics CoreOp α) : Prop :=
  (∀ (trB : Bool) (scaleBits : UInt16) (perm : Array Nat)
     (aTy bTy outTy : TensorType) (origA aT b y : TensorVal α),
    aT.shape = aTy.shape.toList →
    b.shape = bTy.shape.toList →
    isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true →
    sem.evalOp (.transpose perm) [origA] [aTy] = some [aT] →
    sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
    sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y]) ∧
  (∀ (trA : Bool) (scaleBits : UInt16) (perm : Array Nat)
     (aTy bTy outTy : TensorType) (a origB bT y : TensorVal α),
    a.shape = aTy.shape.toList →
    bT.shape = bTy.shape.toList →
    isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true →
    sem.evalOp (.transpose perm) [origB] [bTy] = some [bT] →
    sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
    sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])

/-- Pure mathematical algebraic law for post-`MatMul` scalar `Mul`/`Div` folding into
    `CoreOp.matmul.scaleBits` across all 4 scalar forms (`scalarMul`, `scalarDiv`,
    `elemBinary .div`, `elemBinary .mul` on either side), stated purely in exact `Rat`
    arithmetic (completely decoupled from production `computeFoldedScale`). -/
def MatmulScaleFusionLaw {α : Type} (sem : OpSemantics CoreOp α) : Prop :=
  (∀ (trA trB : Bool) (oldBits scBits newBits : UInt16)
     (qOld qSc qNew : Rat)
     (a b m y : TensorVal α) (outTy : TensorType),
    f16ToRat? oldBits = some qOld →
    f16ToRat? scBits = some qSc →
    f16ToRat? newBits = some qNew →
    qNew = qOld * qSc →
    sem.evalOp (.matmul trA trB oldBits) [a, b] [outTy] = some [m] →
    sem.evalOp (.elemUnary (.scalarMul scBits)) [m] [outTy] = some [y] →
    sem.evalOp (.matmul trA trB newBits) [a, b] [outTy] = some [y]) ∧
  (∀ (trA trB : Bool) (oldBits scBits newBits : UInt16)
     (qOld qSc qNew : Rat)
     (a b m y : TensorVal α) (outTy : TensorType),
    f16ToRat? oldBits = some qOld →
    f16ToRat? scBits = some qSc →
    f16ToRat? newBits = some qNew →
    qSc ≠ 0 →
    qNew = qOld / qSc →
    sem.evalOp (.matmul trA trB oldBits) [a, b] [outTy] = some [m] →
    sem.evalOp (.elemUnary (.scalarDiv scBits)) [m] [outTy] = some [y] →
    sem.evalOp (.matmul trA trB newBits) [a, b] [outTy] = some [y]) ∧
  (∀ (trA trB : Bool) (oldBits newBits : UInt16)
     (qOld qSc qNew : Rat)
     (cPay : ConstPayload) (vs : Array Float) (cTy outTy : TensorType)
     (a b m c y : TensorVal α),
    cTy.numElems = 1 →
    cPay.toFloat64? = some vs →
    vs.size = 1 →
    f16ToRat? oldBits = some qOld →
    f64ToRat? vs[0]! = some qSc →
    f16ToRat? newBits = some qNew →
    qSc ≠ 0 →
    qNew = qOld / qSc →
    sem.evalOp (.const cPay) [] [cTy] = some [c] →
    sem.evalOp (.matmul trA trB oldBits) [a, b] [outTy] = some [m] →
    sem.evalOp (.elemBinary .div) [m, c] [outTy] = some [y] →
    sem.evalOp (.matmul trA trB newBits) [a, b] [outTy] = some [y]) ∧
  (∀ (trA trB : Bool) (oldBits newBits : UInt16)
     (qOld qSc qNew : Rat)
     (cPay : ConstPayload) (vs : Array Float) (cTy outTy : TensorType)
     (a b m c y : TensorVal α),
    cTy.numElems = 1 →
    cPay.toFloat64? = some vs →
    vs.size = 1 →
    f16ToRat? oldBits = some qOld →
    f64ToRat? vs[0]! = some qSc →
    f16ToRat? newBits = some qNew →
    qNew = qOld * qSc →
    sem.evalOp (.const cPay) [] [cTy] = some [c] →
    sem.evalOp (.matmul trA trB oldBits) [a, b] [outTy] = some [m] →
    (sem.evalOp (.elemBinary .mul) [m, c] [outTy] = some [y] ∨
     sem.evalOp (.elemBinary .mul) [c, m] [outTy] = some [y]) →
    sem.evalOp (.matmul trA trB newBits) [a, b] [outTy] = some [y])

/-- Algebraic law for `Conv(..., .none) -> Gelu(.exact)` epilogue fusion under any `HighOp`
    semantics `sem`. -/
def ConvGeluFusionLaw {α : Type} (sem : OpSemantics HighOp α) : Prop :=
  ∀ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
    (convIns : List (TensorVal α)) (c y : TensorVal α) (convTy outTy : TensorType),
    convTy = outTy →
    sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias .none)) convIns [convTy] = some [c] →
    sem.evalOp (.gelu .exact) [c] [outTy] = some [y] →
    sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) convIns [outTy] = some [y]

/-- Pure exact rational specification of per-channel `Conv + BatchNorm` affine weight/bias folding. -/
def ExactBnAffineRat (cout perOut : Nat) (qEps : Rat)
    (wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat) : Prop :=
  cout > 0 ∧
  perOut > 0 ∧
  wOrig.size = cout * perOut ∧
  bOrig.size = cout ∧
  scale.size = cout ∧
  bnB.size = cout ∧
  mean.size = cout ∧
  var.size = cout ∧
  invStd.size = cout ∧
  factor.size = cout ∧
  bnShift.size = cout ∧
  wNew.size = cout * perOut ∧
  bNew.size = cout ∧
  ∀ oc, oc < cout →
    let qInv := invStd.getD oc 0
    let qVar := var.getD oc 0
    let qSc := scale.getD oc 0
    let qBnB := bnB.getD oc 0
    let qMean := mean.getD oc 0
    let qFac := factor.getD oc 0
    let qSh := bnShift.getD oc 0
    let qBOrig := bOrig.getD oc 0
    let qBNew := bNew.getD oc 0
    qInv > 0 ∧
    qInv * qInv * (qVar + qEps) = 1 ∧
    qFac = qSc * qInv ∧
    qSh = qBnB - qMean * qFac ∧
    qBNew = qBOrig * qFac + qSh ∧
    ∀ k, k < perOut →
      wNew.getD (oc * perOut + k) 0 = wOrig.getD (oc * perOut + k) 0 * qFac

/-- Pure mathematical algebraic law for `Conv(x, w, b?) -> BatchNormalization(eps, scale, B, mean, var)`
    affine folding under any `HighOp` semantics `sem`, stated purely in exact `Rat` math
    (completely decoupled from production `computeBNAffineF64` / `foldBNAffineWeights`). -/
def ConvBatchNormFusionLaw {α : Type} (sem : OpSemantics HighOp α) : Prop :=
  ∀ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (eps : Float)
    (wPay scalePay bnBPay meanPay varPay : ConstPayload)
    (wTy scaleTy bnBTy meanTy varTy outTy : TensorType)
    (wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New : Array Float)
    (qEps : Rat)
    (wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat)
    (x wVal scaleVal bnBVal meanVal varVal c y : TensorVal α)
    (convIns : List (TensorVal α)),
    wTy.shape.size = 4 →
    let cout := wTy.shape[0]!
    let perOut := wF64Orig.size / cout
    f64ToRat? eps = some qEps →
    wPay.toFloat64? = some wF64Orig →
    f64ArrayToRat? wF64Orig = some wOrig →
    f64ArrayToRat? convBiasOrig = some bOrig →
    sem.evalOp (.core (.const wPay)) [] [wTy] = some [wVal] →
    (convIns = [x, wVal] ∧ (∀ oc, oc < cout → bOrig.getD oc 0 = 0) ∨
      ∃ (bPay : ConstPayload) (bTy : TensorType) (bVal : TensorVal α),
        bPay.toFloat64? = some convBiasOrig ∧
        convBiasOrig.size = cout ∧
        sem.evalOp (.core (.const bPay)) [] [bTy] = some [bVal] ∧
        convIns = [x, wVal, bVal]) →
    scalePay.toFloat64? = some scaleF64 →
    bnBPay.toFloat64? = some bVecF64 →
    meanPay.toFloat64? = some meanF64 →
    varPay.toFloat64? = some varF64 →
    f64ArrayToRat? scaleF64 = some scale →
    f64ArrayToRat? bVecF64 = some bnB →
    f64ArrayToRat? meanF64 = some mean →
    f64ArrayToRat? varF64 = some var →
    f64ArrayToRat? wF64New = some wNew →
    f64ArrayToRat? bF64New = some bNew →
    ExactBnAffineRat cout perOut qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew →
    sem.evalOp (.core (.const scalePay)) [] [scaleTy] = some [scaleVal] →
    sem.evalOp (.core (.const bnBPay)) [] [bnBTy] = some [bnBVal] →
    sem.evalOp (.core (.const meanPay)) [] [meanTy] = some [meanVal] →
    sem.evalOp (.core (.const varPay)) [] [varTy] = some [varVal] →
    sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias .none)) convIns [outTy] = some [c] →
    sem.evalOp (.batchNorm eps) [c, scaleVal, bnBVal, meanVal, varVal] [outTy] = some [y] →
    ∃ (wNewVal bNewVal : TensorVal α),
      wNewVal.shape = wTy.shape.toList ∧
      bNewVal.shape = [cout] ∧
      sem.evalOp (.core (.const (.f32 wF64New))) [] [{ shape := wTy.shape, dtype := .f32 }] = some [wNewVal] ∧
      sem.evalOp (.core (.const (.f32 bF64New))) [] [{ shape := #[cout], dtype := .f32 }] = some [bNewVal] ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x, wNewVal, bNewVal] [outTy] = some [y]

-- ============================================================================
-- Exactness Predicates for Rational Scale / BatchNorm Folding
-- ============================================================================

/-- Exact rational scale-fold equation: `oldBits`, `newBits` decode to finite rationals `qOld`,
    `qNew` satisfying `qNew = qOld * qSc` (mul) or `qSc ≠ 0 ∧ qNew = qOld / qSc` (div).
    Holds for exact dyadic scales such as `1 / sqrt(d_k)` with `d_k ∈ {4, 16, 64, 256}`. -/
def ExactMatmulScaleFold (oldBits newBits : UInt16) (qSc : Rat) (isDiv : Bool) : Prop :=
  ∃ qOld qNew : Rat,
    f16ToRat? oldBits = some qOld ∧
    f16ToRat? newBits = some qNew ∧
    if isDiv then qSc ≠ 0 ∧ qNew = qOld / qSc else qNew = qOld * qSc

/-- Local exactness predicate: every immediately foldable post-`MatMul` scalar `Mul`/`Div` step
    in `g` satisfies `ExactMatmulScaleFold`. -/
def GraphStepExactMatmulScale (g : SSAGraph CoreOp) : Prop :=
  ∀ (idx : Nat) (hidx : idx < g.nodes.size),
    (∀ (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
       (mmNd : IRNode CoreOp) (trA trB : Bool) (oldBits newBits : UInt16)
       (aId bId mmOutId : ValueId) (mmOutTy : TensorType),
      g.nodes[idx].op = .elemUnary (.scalarMul scBits) →
      g.nodes[idx].inputs.toList = [mmId] →
      g.nodes[idx].outputs.toList = [(outId, scOutTy)] →
      findSoleProducerBefore g.nodes.toList idx mmId = some mmNd →
      mmNd.op = .matmul trA trB oldBits →
      mmNd.inputs.toList = [aId, bId] →
      mmNd.outputs.toList = [(mmOutId, mmOutTy)] →
      computeFoldedScale g.nodes[idx].name oldBits (f16ToFloat scBits) false = .ok (some newBits) →
      ∃ qSc : Rat, f16ToRat? scBits = some qSc ∧ ExactMatmulScaleFold oldBits newBits qSc false) ∧
    (∀ (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
       (mmNd : IRNode CoreOp) (trA trB : Bool) (oldBits newBits : UInt16)
       (aId bId mmOutId : ValueId) (mmOutTy : TensorType),
      g.nodes[idx].op = .elemUnary (.scalarDiv scBits) →
      g.nodes[idx].inputs.toList = [mmId] →
      g.nodes[idx].outputs.toList = [(outId, scOutTy)] →
      findSoleProducerBefore g.nodes.toList idx mmId = some mmNd →
      mmNd.op = .matmul trA trB oldBits →
      mmNd.inputs.toList = [aId, bId] →
      mmNd.outputs.toList = [(mmOutId, mmOutTy)] →
      computeFoldedScale g.nodes[idx].name oldBits (f16ToFloat scBits) true = .ok (some newBits) →
      ∃ qSc : Rat, f16ToRat? scBits = some qSc ∧ ExactMatmulScaleFold oldBits newBits qSc true) ∧
    (∀ (mmId cId outId : ValueId) (scOutTy : TensorType)
       (mmNd cNd : IRNode CoreOp) (trA trB : Bool) (oldBits newBits : UInt16)
       (aId bId mmOutId cOutId : ValueId) (mmOutTy cTy : TensorType)
       (cPay : ConstPayload) (vs : Array Float),
      g.nodes[idx].op = .elemBinary .div →
      g.nodes[idx].inputs.toList = [mmId, cId] →
      g.nodes[idx].outputs.toList = [(outId, scOutTy)] →
      findSoleProducerBefore g.nodes.toList idx mmId = some mmNd →
      findSoleProducerBefore g.nodes.toList idx cId = some cNd →
      mmNd.op = .matmul trA trB oldBits →
      mmNd.inputs.toList = [aId, bId] →
      mmNd.outputs.toList = [(mmOutId, mmOutTy)] →
      cNd.op = .const cPay →
      cNd.inputs.toList = [] →
      cNd.outputs.toList = [(cOutId, cTy)] →
      cPay.toFloat64? = some vs →
      vs.size = 1 →
      computeFoldedScale g.nodes[idx].name oldBits vs[0]! true = .ok (some newBits) →
      ∃ qSc : Rat, f64ToRat? vs[0]! = some qSc ∧ ExactMatmulScaleFold oldBits newBits qSc true) ∧
    (∀ (mmId cId outId : ValueId) (scOutTy : TensorType)
       (mmNd cNd : IRNode CoreOp) (trA trB : Bool) (oldBits newBits : UInt16)
       (aId bId mmOutId cOutId : ValueId) (mmOutTy cTy : TensorType)
       (cPay : ConstPayload) (vs : Array Float),
      g.nodes[idx].op = .elemBinary .mul →
      (g.nodes[idx].inputs.toList = [mmId, cId] ∨ g.nodes[idx].inputs.toList = [cId, mmId]) →
      g.nodes[idx].outputs.toList = [(outId, scOutTy)] →
      findSoleProducerBefore g.nodes.toList idx mmId = some mmNd →
      findSoleProducerBefore g.nodes.toList idx cId = some cNd →
      mmNd.op = .matmul trA trB oldBits →
      mmNd.inputs.toList = [aId, bId] →
      mmNd.outputs.toList = [(mmOutId, mmOutTy)] →
      cNd.op = .const cPay →
      cNd.inputs.toList = [] →
      cNd.outputs.toList = [(cOutId, cTy)] →
      cPay.toFloat64? = some vs →
      vs.size = 1 →
      computeFoldedScale g.nodes[idx].name oldBits vs[0]! false = .ok (some newBits) →
      ∃ qSc : Rat, f64ToRat? vs[0]! = some qSc ∧ ExactMatmulScaleFold oldBits newBits qSc false)

/-- Inductive exactness predicate across all steps of `fuseMatmulScaleLoop`. -/
def GraphExactMatmulScalesAux : Nat → SSAGraph CoreOp → Prop
  | 0, _ => True
  | fuel + 1, g =>
    GraphStepExactMatmulScale g ∧
    ∀ g', fuseMatmulScaleStep g = .ok (some g') → GraphExactMatmulScalesAux fuel g'

/-- Exactness predicate for `fuseMatmulCore` asserting that every folded scale step after
    transpose folding satisfies the exact rational scale equation (holding for exact dyadic
    scales such as `1 / sqrt(d_k)` with `d_k ∈ {4, 16, 64, 256}`). -/
def GraphExactMatmulScales (g : SSAGraph CoreOp) : Prop :=
  ∀ (g1 : SSAGraph CoreOp) (cnt1 : Nat),
    fuseMatmulTransposeLoop (g.nodes.size + 1) g 0 = .ok (g1, cnt1) →
    GraphExactMatmulScalesAux (g1.nodes.size + 1) g1

/-- Local exactness predicate: every immediately foldable `Conv + BatchNorm` step in `g`
    satisfies `ExactBnAffineRat` (holding for exact dyadic BN parameters with perfect-square
    `var + eps`). -/
def GraphStepExactBnFold (g : SSAGraph HighOp) : Prop :=
  ∀ (idx : Nat) (hidx : idx < g.nodes.size)
    (eps : Float) (xId scaleId bId meanId varId bnOutId : ValueId) (bnOutTy : TensorType)
    (convNd wNd : IRNode HighOp)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
    (convOutId : ValueId) (convOutTy : TensorType)
    (inXId wId : ValueId) (biasId? : Option ValueId)
    (wPay : ConstPayload) (wOutId : ValueId) (wTy : TensorType)
    (wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 factorF64 bnShiftF64 : Array Float)
    (scalePay bnBPay meanPay varPay : ConstPayload),
    g.nodes[idx].op = .batchNorm eps →
    g.nodes[idx].inputs.toList = [xId, scaleId, bId, meanId, varId] →
    g.nodes[idx].outputs.toList = [(bnOutId, bnOutTy)] →
    g.consumerCount xId = 1 →
    findSoleProducerBefore g.nodes.toList idx xId = some convNd →
    convNd.op = .core (.conv kh kw sh sw pads groups hasBias .none) →
    convNd.outputs.toList = [(convOutId, convOutTy)] →
    convOutTy = bnOutTy →
    (match convNd.inputs.toList with
     | [a, b] => (a, b, none) = (inXId, wId, biasId?)
     | [a, b, c] => (a, b, some c) = (inXId, wId, biasId?)
     | _ => False) →
    findSoleProducerBefore g.nodes.toList idx wId = some wNd →
    wNd.op = .core (.const wPay) →
    wNd.inputs.toList = [] →
    wNd.outputs.toList = [(wOutId, wTy)] →
    wTy.shape.size = 4 →
    let cout := wTy.shape[0]!
    cout > 0 →
    wPay.toFloat64? = some wF64Orig →
    wF64Orig.size > 0 →
    wF64Orig.size % cout = 0 →
    (biasId? = none ∧ convBiasOrig = Array.replicate cout 0.0 ∨
      ∃ (bid : ValueId) (biasNd : IRNode HighOp) (bPay : ConstPayload) (bOutId : ValueId) (bTy : TensorType),
        biasId? = some bid ∧
        findSoleProducerBefore g.nodes.toList idx bid = some biasNd ∧
        biasNd.op = .core (.const bPay) ∧
        biasNd.inputs.toList = [] ∧
        biasNd.outputs.toList = [(bOutId, bTy)] ∧
        bPay.toFloat64? = some convBiasOrig ∧
        convBiasOrig.size = cout) →
    (∃ (sNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
      findSoleProducerBefore g.nodes.toList idx scaleId = some sNd ∧
      sNd.op = .core (.const scalePay) ∧ sNd.inputs.toList = [] ∧
      sNd.outputs.toList = [(oId, oTy)] ∧ scalePay.toFloat64? = some scaleF64) →
    (∃ (bNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
      findSoleProducerBefore g.nodes.toList idx bId = some bNd ∧
      bNd.op = .core (.const bnBPay) ∧ bNd.inputs.toList = [] ∧
      bNd.outputs.toList = [(oId, oTy)] ∧ bnBPay.toFloat64? = some bVecF64) →
    (∃ (mNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
      findSoleProducerBefore g.nodes.toList idx meanId = some mNd ∧
      mNd.op = .core (.const meanPay) ∧ mNd.inputs.toList = [] ∧
      mNd.outputs.toList = [(oId, oTy)] ∧ meanPay.toFloat64? = some meanF64) →
    (∃ (vNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
      findSoleProducerBefore g.nodes.toList idx varId = some vNd ∧
      vNd.op = .core (.const varPay) ∧ vNd.inputs.toList = [] ∧
      vNd.outputs.toList = [(oId, oTy)] ∧ varPay.toFloat64? = some varF64) →
    computeBNAffineF64 scaleF64 bVecF64 meanF64 varF64 eps cout
      s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" = .ok (factorF64, bnShiftF64) →
    let folded := foldBNAffineWeights wF64Orig convBiasOrig factorF64 bnShiftF64 cout
    ∃ (qEps : Rat) (wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat),
      f64ToRat? eps = some qEps ∧
      f64ArrayToRat? wF64Orig = some wOrig ∧
      f64ArrayToRat? convBiasOrig = some bOrig ∧
      f64ArrayToRat? scaleF64 = some scale ∧
      f64ArrayToRat? bVecF64 = some bnB ∧
      f64ArrayToRat? meanF64 = some mean ∧
      f64ArrayToRat? varF64 = some var ∧
      f64ArrayToRat? folded.1 = some wNew ∧
      f64ArrayToRat? folded.2 = some bNew ∧
      ExactBnAffineRat cout (wF64Orig.size / cout) qEps
        wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew

/-- Inductive exactness predicate across all steps of `fuseConvBatchNormLoop`. -/
def GraphExactBnFoldsAux : Nat → SSAGraph HighOp → Prop
  | 0, _ => True
  | fuel + 1, g =>
    GraphStepExactBnFold g ∧
    ∀ g', fuseConvBatchNormStep g = .ok (some g') → GraphExactBnFoldsAux fuel g'

/-- Exactness predicate for `highFuse` asserting that every folded `Conv + BatchNorm` step
    satisfies the exact rational affine BN equations. -/
def GraphExactBnFolds (g : SSAGraph HighOp) : Prop :=
  GraphExactBnFoldsAux (g.nodes.size + 1) g

-- ============================================================================
-- Genuine Non-Degenerate Rational Witnesses
-- ============================================================================

/-- Non-vacuity & non-degeneracy witness: there exists a concrete `OpSemantics CoreOp Rat`
    simultaneously satisfying all 5 `CoreFuse` laws (`Silu`, `ConvAct`, `ConvAddBias`,
    `MatmulTranspose`, `MatmulScale`) with concrete witness inputs firing every law AND
    explicit non-degeneracy conjuncts ruling out trivial constant/identity evaluators:
    (a) `const` depends on payload (`.f32 #[1.0]` ≠ `.f32 #[2.0]`);
    (b) `scalarMul 0x4000` (×2) and `scalarDiv 0x4000` (÷2) change a non-zero tensor;
    (c) `transpose #[0, 1, 3, 2]` permutes a non-symmetric `[1, 1, 2, 2]` tensor;
    (d) `matmul` genuinely depends on `trA`, `trB`, and `scaleBits`;
    (e) `conv` genuinely depends on `x`, `w`, AND `b`. -/
def CoreFusionAllLawsInhabited : Prop :=
  ∃ (sem : OpSemantics CoreOp Rat),
    SiluFusionLaw sem ∧
    ConvActFusionLaw sem ∧
    ConvAddBiasFusionLaw sem ∧
    MatmulTransposeFusionLaw sem ∧
    MatmulScaleFusionLaw sem ∧
    -- Concrete law-firing witnesses
    (∃ (x s y : TensorVal Rat) (ty : TensorType),
      sem.evalOp (.lut (.lut .sigmoid)) [x] [ty] = some [s] ∧
      sem.evalOp (.elemBinary .mul) [x, s] [ty] = some [y]) ∧
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
       (convIns : List (TensorVal Rat)) (c y : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) convIns [cty] = some [c] ∧
      sem.evalOp (.lut .relu) [c] [cty] = some [y]) ∧
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
       (bPay : ConstPayload) (bTy cty : TensorType)
       (x w bOrig c y : TensorVal Rat),
      isChannelBiasShapeCore bTy.shape cty.shape = true ∧
      bPay.toFloat64?.isSome = true ∧
      sem.evalOp (.const bPay) [] [bTy] = some [bOrig] ∧
      sem.evalOp (.conv kh kw sh sw pads groups false .none) [x, w] [cty] = some [c] ∧
      sem.evalOp (.elemBinary .add) [c, bOrig] [cty] = some [y]) ∧
    (∃ (scaleBits : UInt16) (perm : Array Nat)
       (aTy bTy outTy : TensorType) (origA aT b y : TensorVal Rat),
      aT.shape = aTy.shape.toList ∧
      b.shape = bTy.shape.toList ∧
      isValidMatmulTrPerm aTy.shape bTy.shape perm false false = true ∧
      sem.evalOp (.transpose perm) [origA] [aTy] = some [aT] ∧
      sem.evalOp (.matmul false false scaleBits) [aT, b] [outTy] = some [y]) ∧
    (∃ (oldBits scBits newBits : UInt16) (qOld qSc qNew : Rat)
       (a b m y : TensorVal Rat) (outTy : TensorType),
      f16ToRat? oldBits = some qOld ∧
      f16ToRat? scBits = some qSc ∧
      f16ToRat? newBits = some qNew ∧
      qNew = qOld * qSc ∧
      sem.evalOp (.matmul false false oldBits) [a, b] [outTy] = some [m] ∧
      sem.evalOp (.elemUnary (.scalarMul scBits)) [m] [outTy] = some [y]) ∧
    -- (a) `const` depends on payload
    (∃ (t1 t2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (.const (.f32 #[1.0])) [] [ty] = some [t1] ∧
      sem.evalOp (.const (.f32 #[2.0])) [] [ty] = some [t2] ∧
      t1 ≠ t2) ∧
    -- (b) `scalarMul 0x4000` (×2) and `scalarDiv 0x4000` (÷2) change a non-zero tensor
    (∃ (x y1 y2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (.elemUnary (.scalarMul 0x4000)) [x] [ty] = some [y1] ∧
      sem.evalOp (.elemUnary (.scalarDiv 0x4000)) [x] [ty] = some [y2] ∧
      y1 ≠ x ∧ y2 ≠ x) ∧
    -- (c) `transpose #[0, 1, 3, 2]` permutes a non-symmetric `[1, 1, 2, 2]` tensor
    (∃ (x y : TensorVal Rat),
      x.shape = [1, 1, 2, 2] ∧
      sem.evalOp (.transpose #[0, 1, 3, 2]) [x] [{ shape := #[1, 1, 2, 2], dtype := .fp16 }] = some [y] ∧
      y ≠ x) ∧
    -- (d) `matmul` depends on `trA`, `trB`, and `scaleBits` (and `trA` ≠ `trB`)
    (∃ (a b yFF yTF yFT ySc : TensorVal Rat) (outTy : TensorType),
      sem.evalOp (.matmul false false 0x3c00) [a, b] [outTy] = some [yFF] ∧
      sem.evalOp (.matmul true false 0x3c00) [a, b] [outTy] = some [yTF] ∧
      sem.evalOp (.matmul false true 0x3c00) [a, b] [outTy] = some [yFT] ∧
      sem.evalOp (.matmul false false 0x4000) [a, b] [outTy] = some [ySc] ∧
      yFF ≠ yTF ∧ yFF ≠ yFT ∧ yTF ≠ yFT ∧ yFF ≠ ySc) ∧
    -- (e) `conv` depends on `x`, `w`, AND `b`
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
       (x1 x2 w1 w2 b1 b2 cx1 cx2 cw1 cw2 cb1 cb2 : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x1, w1, b1] [cty] = some [cx1] ∧
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x2, w1, b1] [cty] = some [cx2] ∧
      cx1 ≠ cx2 ∧
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x1, w1, b1] [cty] = some [cw1] ∧
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x1, w2, b1] [cty] = some [cw2] ∧
      cw1 ≠ cw2 ∧
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x1, w1, b1] [cty] = some [cb1] ∧
      sem.evalOp (.conv kh kw sh sw pads groups true .none) [x1, w1, b2] [cty] = some [cb2] ∧
      cb1 ≠ cb2)

/-- Non-vacuity & non-degeneracy witness: there exists a concrete `OpSemantics HighOp Rat`
    simultaneously satisfying `ConvGeluFusionLaw` and `ConvBatchNormFusionLaw` with concrete
    witness inputs firing both laws AND explicit non-degeneracy conjuncts:
    (a) `const` depends on payload;
    (b) `conv` depends on `x`, `w`, AND `b`;
    (c) `batchNorm` is genuinely non-identity on concrete `[1, 1, 1, 1]` input with
        `scale=2.0, bnB=3.0, mean=1.0, var=4.0, eps=0.0`. -/
def HighFusionLawsInhabited : Prop :=
  ∃ (sem : OpSemantics HighOp Rat),
    ConvGeluFusionLaw sem ∧
    ConvBatchNormFusionLaw sem ∧
    -- Concrete law-firing witnesses
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
       (convIns : List (TensorVal Rat)) (c y : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias .none)) convIns [cty] = some [c] ∧
      sem.evalOp (.gelu .exact) [c] [cty] = some [y]) ∧
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
       (wPay scalePay bnBPay meanPay varPay : ConstPayload)
       (wTy scaleTy bnBTy meanTy varTy outTy : TensorType)
       (wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New : Array Float)
       (qEps : Rat)
       (wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat)
       (x wVal scVal bVal mVal vVal c y : TensorVal Rat),
      wTy.shape.size = 4 ∧
      f64ToRat? (0.0 : Float) = some qEps ∧
      wPay = .f32 #[1.0] ∧
      scalePay = .f32 #[2.0] ∧
      bnBPay = .f32 #[3.0] ∧
      meanPay = .f32 #[1.0] ∧
      varPay = .f32 #[4.0] ∧
      wPay.toFloat64? = some wF64Orig ∧
      scalePay.toFloat64? = some scaleF64 ∧
      bnBPay.toFloat64? = some bVecF64 ∧
      meanPay.toFloat64? = some meanF64 ∧
      varPay.toFloat64? = some varF64 ∧
      wF64New = #[1.0] ∧
      bF64New = #[2.0] ∧
      f64ArrayToRat? wF64Orig = some wOrig ∧
      f64ArrayToRat? convBiasOrig = some bOrig ∧
      (∀ oc, oc < wTy.shape[0]! → bOrig.getD oc 0 = 0) ∧
      f64ArrayToRat? scaleF64 = some scale ∧
      f64ArrayToRat? bVecF64 = some bnB ∧
      f64ArrayToRat? meanF64 = some mean ∧
      f64ArrayToRat? varF64 = some var ∧
      f64ArrayToRat? wF64New = some wNew ∧
      f64ArrayToRat? bF64New = some bNew ∧
      ExactBnAffineRat wTy.shape[0]! (wF64Orig.size / wTy.shape[0]!) qEps
        wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew ∧
      sem.evalOp (.core (.const wPay)) [] [wTy] = some [wVal] ∧
      sem.evalOp (.core (.const scalePay)) [] [scaleTy] = some [scVal] ∧
      sem.evalOp (.core (.const bnBPay)) [] [bnBTy] = some [bVal] ∧
      sem.evalOp (.core (.const meanPay)) [] [meanTy] = some [mVal] ∧
      sem.evalOp (.core (.const varPay)) [] [varTy] = some [vVal] ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups false .none)) [x, wVal] [outTy] = some [c] ∧
      sem.evalOp (.batchNorm 0.0) [c, scVal, bVal, mVal, vVal] [outTy] = some [y]) ∧
    -- (a) `const` depends on payload
    (∃ (t1 t2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (.core (.const (.f32 #[1.0]))) [] [ty] = some [t1] ∧
      sem.evalOp (.core (.const (.f32 #[2.0]))) [] [ty] = some [t2] ∧
      t1 ≠ t2) ∧
    -- (b) `conv` depends on `x`, `w`, AND `b`
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
       (x1 x2 w1 w2 b1 b2 cx1 cx2 cw1 cw2 cb1 cb2 : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x1, w1, b1] [cty] = some [cx1] ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x2, w1, b1] [cty] = some [cx2] ∧
      cx1 ≠ cx2 ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x1, w1, b1] [cty] = some [cw1] ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x1, w2, b1] [cty] = some [cw2] ∧
      cw1 ≠ cw2 ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x1, w1, b1] [cty] = some [cb1] ∧
      sem.evalOp (.core (.conv kh kw sh sw pads groups true .none)) [x1, w1, b2] [cty] = some [cb2] ∧
      cb1 ≠ cb2) ∧
    -- (c) `batchNorm` is genuinely non-identity
    (∃ (c sc b m v y : TensorVal Rat),
      c.shape = [1, 1, 1, 1] ∧
      sem.evalOp (.core (.const (.f32 #[2.0]))) [] [{ shape := #[1], dtype := .f32 }] = some [sc] ∧
      sem.evalOp (.core (.const (.f32 #[3.0]))) [] [{ shape := #[1], dtype := .f32 }] = some [b] ∧
      sem.evalOp (.core (.const (.f32 #[1.0]))) [] [{ shape := #[1], dtype := .f32 }] = some [m] ∧
      sem.evalOp (.core (.const (.f32 #[4.0]))) [] [{ shape := #[1], dtype := .f32 }] = some [v] ∧
      sem.evalOp (.batchNorm 0.0) [c, sc, b, m, v] [{ shape := #[1, 1, 1, 1], dtype := .fp16 }] = some [y] ∧
      y ≠ c)

-- ============================================================================
-- Whole-Graph WF Preservation & Algebraic Soundness Statements
-- ============================================================================

/-- Unconditional well-formedness preservation of production `Vane.IR.fuseConvAddBiasCore`. -/
def WF_fuseConvAddBiasCore : Prop :=
  ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseConvAddBiasCore g)

/-- Whole-graph semantic soundness of production `Vane.IR.fuseConvAddBiasCore`. -/
def S_fuseConvAddBiasCore : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    ConvAddBiasFusionLaw sem →
    ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseConvAddBiasCore g)

/-- Unconditional whole-graph semantic soundness of `Vane.IR.fuseMatmulTransposeLoop`
    (needing no scale-exactness predicate). -/
def S_fuseMatmulTransposeLoop : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    MatmulTransposeFusionLaw sem →
    ∀ (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat),
      WellFormed g →
      fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt) →
      SemRefines sem g g'

/-- Unconditional well-formedness preservation of production `Vane.IR.fuseMatmulCore`. -/
def WF_fuseMatmulCore : Prop :=
  ∀ (g g' : SSAGraph CoreOp) (cnt : Nat),
    WellFormed g → fuseMatmulCore g = .ok (g', cnt) → WellFormed g'

/-- Whole-graph semantic soundness of production `Vane.IR.fuseMatmulCore` under exact rational
    scale folding (`GraphExactMatmulScales`). -/
def S_fuseMatmulCore : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    MatmulTransposeFusionLaw sem →
    MatmulScaleFusionLaw sem →
    ∀ (g g' : SSAGraph CoreOp) (cnt : Nat),
      WellFormed g →
      GraphExactMatmulScales g →
      fuseMatmulCore g = .ok (g', cnt) →
      SemRefines sem g g'

/-- Unconditional well-formedness preservation of full production `Vane.IR.coreFuse` (all 4 passes). -/
def WF_coreFuse : Prop :=
  ∀ (g g' : SSAGraph CoreOp) (actCnt mmCnt : Nat),
    WellFormed g → coreFuse g = .ok (g', actCnt, mmCnt) → WellFormed g'

/-- Whole-graph semantic soundness of full production `Vane.IR.coreFuse` (composing SiLU,
    Conv+AddBias, Conv+Act, and MatMul+Transpose+Scale) under `GraphExactMatmulScales`. -/
def S_coreFuse : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    SiluFusionLaw sem →
    ConvAddBiasFusionLaw sem →
    ConvActFusionLaw sem →
    MatmulTransposeFusionLaw sem →
    MatmulScaleFusionLaw sem →
    ∀ (g g' : SSAGraph CoreOp) (actCnt mmCnt : Nat),
      WellFormed g →
      GraphExactMatmulScales (fuseConvActCore (fuseConvAddBiasCore (fuseSiluCore g))).1 →
      coreFuse g = .ok (g', actCnt, mmCnt) →
      SemRefines sem g g'

/-- Unconditional whole-graph semantic soundness of `Vane.IR.fuseConvGeluPass`
    (needing no BN-exactness predicate). -/
def S_fuseConvGeluPass : Prop :=
  ∀ {α : Type} (sem : OpSemantics HighOp α),
    ConvGeluFusionLaw sem →
    ∀ (g : SSAGraph HighOp),
      WellFormed g →
      SemRefines sem g (fuseConvGeluPass g).1

/-- Unconditional well-formedness preservation of full production `Vane.IR.highFuse`
    (Conv+BN + Conv+Gelu). -/
def WF_highFuse : Prop :=
  ∀ (g g' : SSAGraph HighOp) (bnCnt geluCnt : Nat),
    WellFormed g → highFuse g = .ok (g', bnCnt, geluCnt) → WellFormed g'

/-- Whole-graph semantic soundness of full production `Vane.IR.highFuse` (composing Conv+BN
    and Conv+Gelu) under `GraphExactBnFolds`. -/
def S_highFuse : Prop :=
  ∀ {α : Type} (sem : OpSemantics HighOp α),
    ConvBatchNormFusionLaw sem →
    ConvGeluFusionLaw sem →
    ∀ (g g' : SSAGraph HighOp) (bnCnt geluCnt : Nat),
      WellFormed g →
      GraphExactBnFolds g →
      highFuse g = .ok (g', bnCnt, geluCnt) →
      SemRefines sem g g'

-- ============================================================================
-- Part B: Bit-Exact `coreFp16Sem` Proofs & End-to-End Concurrent HWX Composition
-- ============================================================================

/-- Decidable predicate identifying `NeActSpec` activations whose fused post-convolution
    evaluation is 0-ULP bit-identical under `coreFp16Sem` (hardware correspondence comes from
    `Vane/Spec/EVIDENCE.md`) to standalone `Conv(..., .none) -> lut neAct` over ALL fp16 inputs
    (including `±Inf`, `-0.0`, and subnormals):
    - `.relu` and all 8 closed-form PWL LUTs;
    - `.generalLut` ops with `inputShift? = none` and either `preScale = 1.0` (`0x3c00`) or
      finite normalized `|preScale| ≥ 1.0` (`(preScale &&& 0x7fff) ≥ 0x3c00`). -/
def isBitExactConvAct (neAct : NeActSpec) : Bool :=
  match extractNeActOp? neAct with
  | some .relu
  | some .relu6
  | some (.clip _ _)
  | some .abs
  | some .sign
  | some (.threshold _)
  | some (.thresholdedRelu _)
  | some (.clampMax _)
  | some (.clampMin _) => true
  | some (.generalLut _ preScale none) =>
    preScale == 0x3c00 || (isFiniteNormF16 preScale && (preScale &&& 0x7fff) >= 0x3c00)
  | _ => false

/-- Single-node bit-exact 0-ULP `Conv + Act` fusion theorem under concrete `coreFp16Sem`
    (over all fp16 inputs, weights, and biases). -/
def S_convAct_bitExact_coreFp16Sem : Prop :=
  ∀ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (convIns : List (TensorVal UInt16)) (c y : TensorVal UInt16) (convTy outTy : TensorType),
    neActToConvAct neAct = some convAct →
    isBitExactConvAct neAct = true →
    convTy = outTy →
    coreFp16Sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] →
    coreFp16Sem.evalOp (.lut neAct) [c] [outTy] = some [y] →
    coreFp16Sem.evalOp (.conv kh kw sh sw pads groups hasBias convAct) convIns [outTy] = some [y]

/-- Predicate asserting that every fusible `.lut neAct` epilogue node in `g` whose single input
    `inId` has a preceding `Conv(..., act = .none)` sole producer satisfies `isBitExactConvAct`.
    Standalone shifted LUTs elsewhere in `g` (not fed by an unfused `Conv`) do NOT disqualify
    this predicate. -/
def GraphBitExactConvActs (g : SSAGraph CoreOp) : Prop :=
  ∀ (idx : Nat) (hidx : idx < g.nodes.size) (neAct : NeActSpec) (inId : ValueId)
    (convNd : IRNode CoreOp) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool),
    g.nodes[idx].op = .lut neAct →
    g.nodes[idx].inputs.toList = [inId] →
    neActToConvAct neAct ≠ none →
    findSoleProducerBefore g.nodes.toList idx inId = some convNd →
    convNd.op = .conv kh kw sh sw pads groups hasBias .none →
    isBitExactConvAct neAct = true

/-- Whole-graph bit-exact 0-ULP soundness of production `Vane.IR.fuseConvActCore` under concrete
    `coreFp16Sem` for any `WellFormed` graph whose fusible `Conv + Act` epilogues satisfy
    `isBitExactConvAct`. -/
def S_fuseConvActCore_bitExact_coreFp16Sem : Prop :=
  ∀ (g : SSAGraph CoreOp),
    WellFormed g →
    GraphBitExactConvActs g →
    SemRefines coreFp16Sem g (fuseConvActCore g).1

/-- Single-step bit-exact 0-ULP 4D `MatMul + Transpose [0, 1, 3, 2]` fusion theorem under concrete
    `coreFp16Sem` (both RHS `trB = false → true` and LHS `trA = false → true`, exact on ALL fp16
    inputs including NaN). -/
def S_matmulTranspose4D_bitExact_coreFp16Sem : Prop :=
  (∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat)
     (a origB bT : TensorVal UInt16) (outTy : TensorType),
    k > 1 → n ≤ 128 →
    a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
    origB.shape = [1, h, n, k] →
    outTy.shape = #[1, h, m, n] →
    coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [{ shape := #[1, h, k, n], dtype := .fp16 }] = some [bT] →
    coreFp16Sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] =
      coreFp16Sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy]) ∧
  (∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat)
     (origA aT b : TensorVal UInt16) (outTy : TensorType),
    m > 1 → k ≤ 128 →
    origA.shape = [1, h, k, m] →
    b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) →
    outTy.shape = #[1, h, m, n] →
    coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [{ shape := #[1, h, m, k], dtype := .fp16 }] = some [aT] →
    coreFp16Sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] =
      coreFp16Sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy])

/-- Predicate characterizing graphs whose foldable `MatMul + Transpose` inputs are true 4D
    `[0, 1, 3, 2]` folds within the proven bit-exact bounds (`m > 1 ∧ k ≤ 128` for LHS;
    `k > 1 ∧ n ≤ 128` for RHS; matching 4D `[1, h, _, _]` shapes). -/
def GraphBitExactMatmul4D (g : SSAGraph CoreOp) : Prop :=
  ∀ (idx : Nat) (hidx : idx < g.nodes.size)
    (trA trB : Bool) (scaleBits : UInt16) (aId bId outId : ValueId) (outTy aTy bTy : TensorType),
    g.nodes[idx].op = .matmul trA trB scaleBits →
    g.nodes[idx].inputs.toList = [aId, bId] →
    g.nodes[idx].outputs.toList = [(outId, outTy)] →
    g.valueType? aId = some aTy →
    g.valueType? bId = some bTy →
    (∀ (trNd : IRNode CoreOp) (perm : Array Nat) (origAId : ValueId) (origATy : TensorType),
      trA = false →
      findSoleProducerBefore g.nodes.toList idx aId = some trNd →
      trNd.op = .transpose perm →
      trNd.inputs.toList = [origAId] →
      g.valueType? origAId = some origATy →
      perm = #[0, 1, 3, 2] ∧
      ∃ h m k n,
        m > 1 ∧ k ≤ 128 ∧
        origATy.shape = #[1, h, k, m] ∧
        aTy.shape = #[1, h, m, k] ∧
        bTy.shape = (if trB then #[1, h, n, k] else #[1, h, k, n]) ∧
        outTy.shape = #[1, h, m, n]) ∧
    (∀ (trNd : IRNode CoreOp) (perm : Array Nat) (origBId : ValueId) (origBTy : TensorType),
      trB = false →
      findSoleProducerBefore g.nodes.toList idx bId = some trNd →
      trNd.op = .transpose perm →
      trNd.inputs.toList = [origBId] →
      g.valueType? origBId = some origBTy →
      perm = #[0, 1, 3, 2] ∧
      ∃ h m k n,
        k > 1 ∧ n ≤ 128 ∧
        aTy.shape = (if trA then #[1, h, k, m] else #[1, h, m, k]) ∧
        origBTy.shape = #[1, h, n, k] ∧
        bTy.shape = #[1, h, k, n] ∧
        outTy.shape = #[1, h, m, n])

/-- Whole-graph bit-exact 0-ULP soundness of `Vane.IR.fuseMatmulTransposeLoop` under concrete
    `coreFp16Sem` for any `WellFormed` graph satisfying `GraphBitExactMatmul4D`. -/
def S_fuseMatmulTranspose4D_bitExact_coreFp16Sem : Prop :=
  ∀ (g g' : SSAGraph CoreOp) (cnt : Nat),
    WellFormed g →
    GraphBitExactMatmul4D g →
    fuseMatmulTransposeLoop (g.nodes.size + 1) g 0 = .ok (g', cnt) →
    SemRefines coreFp16Sem g g'

/-- Unbroken end-to-end pre-fusion CoreIR → `fuseConvActCore` → `fuseMatmulTransposeLoop` →
    `dce` → `viewSimplify` → `lowerCoreToAne` →
    `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution (`runProgramConcurrent` and `runProgramConcurrentDonated`), bit-identical
    (0 ULP) to the **pre-fusion** `evalGraphOutputs coreFp16Sem g0 env` across EVERY valid
    concurrent micro-op trace. -/
def S_e2e_strict_verified_fused_concurrent : Prop :=
  ∀ (g0 g1 : SSAGraph CoreOp) (mmTrCnt fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    GraphBitExactConvActs g0 →
    GraphBitExactMatmul4D g0 →
    let gConv := (fuseConvActCore g0).1
    fuseMatmulTransposeLoop (gConv.nodes.size + 1) gConv 0 = .ok (g1, mmTrCnt) →
    let g2 := viewSimplify (dce g1) fuel
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreHwxInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

/-- Concrete kernel-checked firing witnesses proving non-vacuity and non-buggy production
    execution across all four Slice 2 graph predicates:
    1. `MatMul(0x3c00) + scalarDiv(0x4000)` fires in `fuseMatmulCore` with `scaleBits = 0x3800`
       (`0.5`) AND satisfies `GraphExactMatmulScales`;
    2. `Conv(w=#[1.0], b=#[1.0]) + BatchNorm(eps=0.0, scale=#[2.0], B=#[3.0], mean=#[1.0], var=#[4.0])`
       fires in `highFuse` with folded `wNew=#[1.0]`, `bNew=#[3.0]` AND satisfies `GraphExactBnFolds`;
    3. `Conv(.none) + lut .relu` fires in `fuseConvActCore` AND satisfies `GraphBitExactConvActs`;
    4. `[1, 1, 2, 2]` `Transpose #[0, 1, 3, 2] + MatMul` (`k = 2 > 1`, `n = 2 ≤ 128`) fires in
       `fuseMatmulTransposeLoop` AND satisfies `GraphBitExactMatmul4D`. -/
def S_fusion_concrete_firing_witnesses : Prop :=
  -- 1. MatMul + scalarDiv scale fold fires AND satisfies `GraphExactMatmulScales`
  (∃ (g g' : SSAGraph CoreOp) (cnt : Nat),
    WellFormed g ∧
    GraphExactMatmulScales g ∧
    (∃ nd ∈ g.nodes.toList, nd.op = .matmul false false 0x3c00) ∧
    (∃ nd ∈ g.nodes.toList, nd.op = .elemUnary (.scalarDiv 0x4000)) ∧
    fuseMatmulCore g = .ok (g', cnt) ∧
    cnt ≥ 1 ∧
    (∃ nd ∈ g'.nodes.toList, nd.op = .matmul false false 0x3800)) ∧
  -- 2. Conv + BatchNorm fold fires AND satisfies `GraphExactBnFolds`
  (∃ (g g' : SSAGraph HighOp) (bnCnt geluCnt : Nat),
    WellFormed g ∧
    GraphExactBnFolds g ∧
    (∃ nd ∈ g.nodes.toList, nd.op = .batchNorm 0.0) ∧
    highFuse g = .ok (g', bnCnt, geluCnt) ∧
    bnCnt ≥ 1 ∧
    (∃ nd ∈ g'.nodes.toList, nd.op = .core (.const (.f32 #[1.0]))) ∧
    (∃ nd ∈ g'.nodes.toList, nd.op = .core (.const (.f32 #[3.0])))) ∧
  -- 3. Conv + Act bit-exact fold fires AND satisfies `GraphBitExactConvActs`
  (∃ (g : SSAGraph CoreOp),
    WellFormed g ∧
    GraphBitExactConvActs g ∧
    (fuseConvActCore g).2 ≥ 1) ∧
  -- 4. MatMul + 4D Transpose fold fires AND satisfies `GraphBitExactMatmul4D`
  (∃ (g g' : SSAGraph CoreOp) (cnt : Nat),
    WellFormed g ∧
    GraphBitExactMatmul4D g ∧
    fuseMatmulTransposeLoop (g.nodes.size + 1) g 0 = .ok (g', cnt) ∧
    cnt ≥ 1)

end Vane.Spec
