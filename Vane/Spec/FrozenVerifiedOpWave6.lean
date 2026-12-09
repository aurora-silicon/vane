module

public import Vane.Frontend.VerifiedOpWave6
public import Vane.Frontend.VerifiedOpWave4
public import Vane.Spec.FrozenVerifiedOpWave3

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering — Wave 6 (`FrozenVerifiedOpWave6`)

Spec-owned frozen definitions and statement signatures for Phase 3 (`VerifiedOpWave6`, the FINAL
16 ONNX ops bringing total verified ops to 89/89 once Waves 4+5+6 merge):

1. **Convolution (2)**: `Conv`, `ConvTranspose`
   - Exact spatial output shape, effective dilated kernel, `VALID`/`SAME_UPPER`/`SAME_LOWER`/
     `NOTSET` padding equations, group divisibility, `ConvTranspose` output-dim equations,
     polyphase axis geometry invariants (`pk ≥ 1`, `pt < pk`, `convDim ≥ gridDim`, H16 2×2
     overhang guard, active tap bounds), bit-exact `evalCoreFp16Outputs` soundness for 2D `Conv`
     against `evalCoreConvVal`, and fail-closed rejection of invalid attributes/shapes;
2. **Spatial & Global Pooling (4)**: `AveragePool`, `GlobalAveragePool`, `GlobalMaxPool`, `MaxPool`
   - Exact output shapes matching `resolvePoolBackend` and `[1, C, 1, 1]`, bit-exact
     `evalCoreFp16Outputs` soundness against independent ANE-exact FP16 semantics, and fail-closed
     rejection of `ceil_mode != 0`, unsupported `dilations`, invalid `kernel_shape`/`strides`/
     `pads`/`auto_pad`, and non-4D inputs;
3. **Linear Algebra (2)**: `Gemm`, `MatMul`
   - Exact weight shape `[Cout, Cin, 1, 1]` and output shape equations for `Gemm` (`transB = 0/1`,
     optional bias), static-weight `MatMul`, and dynamic 3D/4D `MatMul`, bit-exact
     `evalCoreFp16Outputs` soundness against `evalCoreConvVal` / `evalCoreMatmulVal`, and
     fail-closed rejection of `transA != 0`, inner-K/rank/spatial/bias mismatches;
4. **Normalization (6)**: `BatchNormalization`, `LayerNormalization`, `RMSNormalization`,
   `SimplifiedLayerNormalization`, `InstanceNormalization`, `GroupNormalization`
   - Direct `Vane.IR.decomposeNode` equivalence for `BatchNormalization` (affine 1×1 conv folding),
     `LayerNormalization` (6-node mean/var/rsqrt prefix + `decomposeLayerNormTail`), and
     `RMSNormalization` / `SimplifiedLayerNormalization` (`rsqrtMeanSquare` + scale tail);
   - Bit-exact `evalCoreFp16Outputs` soundness of the 6- or 7-step 4D spatial normalization CoreIR
     DAG (`spatialNormCoreTemplates`) shared by `InstanceNormalization` and `GroupNormalization`;
   - Exact `GroupNormalization` element-count preservation `shapeProd [1, G, (C/G)*H, W] =
     shapeProd [1, C, H, W]` justifying reshape round-trips, plus fail-closed rejection of invalid
     `training_mode`, `epsilon < 0`/non-finite/overflowing, `num_groups` non-divisibility,
     `allowViewOps = false`, invalid axes, scale/bias shape mismatches, and extra outputs;
5. **Indexed Gathering (1)**: `Gather`
   - Exact ONNX output shape length & element-product formula, non-circular inductive proof that
     `expandRunsList (coalesceContiguousRunsList idxs) = idxs` with strictly positive in-bounds
     runs, bit-exact `evalCoreFp16Outputs` soundness for identity, single-run `CoreOp.slice`, and
     multi-run `CoreOp.slice` + `CoreOp.concat` against independent 4D mathematical `Gather`
     semantics, and fail-closed rejection of out-of-range axis/indices, empty indices, and
     `allowViewOps = false`;
6. **Quantized Dequantization (1)**: `DequantizeLinear`
   - Exact INT8/UINT8 format mapping, per-tensor vs axis-0 per-channel scale validation,
     zero-point expansion & all-zero INT8 elision invariants, exact 2-node CoreIR lowering
     (`_qconst` + `dequantize`), and fail-closed rejection of `block_size != 0`, scalar `x`,
     unsupported dtypes, non-zero per-channel axis, and scale/zero_point shape/dtype mismatches.

## Scope & Honest Framing

**What is formally proven (kernel-checked, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):**
1. Exact output shapes, padding/stride/dilation/group/polyphase/gather-run arithmetic invariants,
   and fail-closed attribute & shape validation across all 16 Wave 6 operators;
2. Bit-exact ANE-hardware FP16 `evalCoreFp16Outputs` soundness against independent tensor semantics
   for 2D `Conv`, `MaxPool`, `AveragePool`, `GlobalAveragePool`, `GlobalMaxPool`, `Gemm` (CoreIR
   1×1 conv stage), static `MatMul` (CoreIR 1×1 conv stage), dynamic `MatMul` (`CoreOp.matmul`),
   the 6/7-step spatial normalization DAG of `InstanceNormalization` / `GroupNormalization`, and
   runtime 4D `Gather` (identity, single-run slice, and multi-run slice+concat);
3. Direct structural equivalence with `Vane.IR.decomposeNode` for `BatchNormalization`,
   `LayerNormalization`, `RMSNormalization`, and `SimplifiedLayerNormalization`;
4. Registry integrity (`Nodup`, mutual disjointness across Waves 1/2/3/4/6, exact 1-family partition,
   per-op proof certificates `VerifiedOpWave6Proof`, and concrete non-vacuity across all 16 ops
   modulo Lean kernel opacity of `Float` predicates and LUT table `extractNeActOp?`).

**What is outside this formal boundary (host-side preprocessing & hardware FP16 arithmetic):**
- Host-side FP64 constant folding (e.g., constant-data `Gather`), FP64 weight transposition /
  alpha-beta scaling (`Gemm`, static `MatMul`), dilated weight zero-expansion (`Conv` with
  `dilations > 1`), polyphase weight/bias repacking & rectangular `DepthToSpace` view tiling
  (`ConvTranspose`), and `QuantWeightSpec.materializeExactScales` (`DequantizeLinear`) execute on
  host FP64/bytes prior to FP16 hardware lowering and are covered by concrete runtime/E2E tests in
  `Test/VerifiedOpWave6.lean` rather than bit-exact FP64 proofs;
- Hardware execution uses ANE FP16 arithmetic (`Vane.Spec.coreFp16Sem`, PE 24-bit accumulation, NE
  Q15.16 conv/reduce accumulation, 128-byte LUT approximations for `rsqrt`, and extended-binade
  exponent-31 handling) rather than strict IEEE-754 FP32 ONNX reference arithmetic;
- `ConvTranspose` spatial upsampling (`strides > 1`) and unaligned axis-3 `Gather` emit composed
  verified `CoreOp` view ops (`slice`/`concat`/`reshape`/`transpose`) checked by `Vane.IR.Validate`
  and `Vane.Verify` downstream.

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.Quant
open Vane.TaskStream
open Vane.IR
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave6

-- ============================================================================
-- 1. Independent Mathematical Specs & CoreIR Graph Builders for Wave 6
-- ============================================================================

/-- Independent ANE-exact FP16 semantics for 2D `Conv` (`dh = dw = 1`) via `evalCoreConvVal`. -/
def evalWave6Conv2dFp16 (plan : ConvPlan) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outTy : TensorType) : Option (TensorVal UInt16) :=
  if plan.isConv1d || plan.dh != 1 || plan.dw != 1 || plan.hasBias != b?.isSome then none
  else match evalCoreConvVal plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group .none
      x w b? outTy with
    | some [y] => some y
    | _ => none

/-- Independent ANE-exact FP16 semantics for local 2D pooling (`MaxPool`, `AveragePool`). -/
def evalWave6LocalPoolFp16 (plan : LocalPoolPlan) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalCorePoolVal plan.kind plan.kh plan.kw plan.sh plan.sw plan.padMode plan.excludePad
      x outTy with
  | some [y] => some y
  | _ => none

/-- Independent ANE-exact FP16 semantics for global 2D spatial pooling (`GlobalAveragePool`,
    `GlobalMaxPool`) on 4D `[1, C, H, W]` -> `[1, C, 1, 1]`. -/
def evalWave6GlobalPoolFp16 (isMax : Bool) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? outTy.shape.toList with
    | some inD, some outD =>
      if x.shape == [1, inD.c, inD.h, inD.w] &&
         outTy.shape.toList == [1, inD.c, 1, 1] &&
         outD.c == inD.c && outD.h == 1 && outD.w == 1 &&
         inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 then
        let redOp : ReduceOp := if isMax then .max else .mean
        let tx := tensorValToTensorLogical inD x hIn
        let rKind := peReduceKindOf redOp (inD.h * inD.w) 0
        some (tensorToTensorValLogical outTy.shape.toList outD hOut
          (peReduceEvalTensor inD outD false true rKind tx))
      else none
    | _, _ => none

/-- Independent ANE-exact FP16 semantics for `Gemm` CoreIR `1×1` dense conv stage. -/
def evalWave6GemmCoreFp16 (plan : GemmPlan) (x w : TensorVal UInt16)
    (b? : Option (TensorVal UInt16)) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if plan.hasBias != b?.isSome then none
  else match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x w b? outTy with
    | some [y] => some y
    | _ => none

/-- Independent ANE-exact FP16 semantics for static-weight `MatMul` CoreIR `1×1` conv stage. -/
def evalWave6StaticMatMulCoreFp16 (x w : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x w none outTy with
  | some [y] => some y
  | _ => none

/-- Independent ANE-exact FP16 semantics for dynamic `MatMul(A, B)` (`CoreOp.matmul`). -/
def evalWave6DynamicMatMulFp16 (a b : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalCoreMatmulVal false false f16PosOne a b outTy with
  | some [y] => some y
  | _ => none

/-- Canonical 6- or 7-node CoreIR graph for 4D spatial normalization (`InstanceNormalization` /
    `GroupNormalization`) built from `spatialNormCoreTemplates epsBits`. -/
def mkWave6SpatialNormGraph (target : Target) (xTy : TensorType) (epsBits : UInt16) :
    SSAGraph CoreOp :=
  let steps := spatialNormCoreTemplates epsBits
  let redTy : TensorType := { shape := #[1, xTy.shape.getD 1 1, 1, 1], dtype := .fp16 }
  {
    target := target
    inputs := #[(0, "x", xTy)]
    nodes := Array.ofFn (n := steps.size) fun k =>
      let (st, isRed) := steps[k.val]
      {
        name := st.nodeName "op"
        op := st.op
        inputs := st.inputRefs
        outputs := #[(k.val + 1, if isRed then redTy else xTy)]
      }
    outputs := #[steps.size]
  }

/-- Independent ANE-exact FP16 tensor semantics for 4D spatial normalization over `[H, W]`
    (`mean`, `diff = x - mean`, `sq = diff * diff`, `var`, optional `+ epsBits`,
    `invStd = rsqrt(0)`, `norm = diff * invStd`) on `[1, C, H, W]`. -/
def evalWave6SpatialNormFp16 (x : TensorVal UInt16) (epsBits : UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList with
    | none => none
    | some outD =>
      if outTy.shape.toList = [1, outD.c, outD.h, outD.w] then
        if hsh : x.shape = outTy.shape.toList then
          if outD.c <= 65535 && outD.h <= 65535 && outD.w <= 65535 then
            match extractNeActOp? (.lut (.rsqrt 0.0)) with
            | none => none
            | some rsqrtAct =>
              let redD : TensorDims := { c := outD.c, h := 1, w := 1 }
              let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
              let rKind := peReduceKindOf .mean (outD.h * outD.w) 0
              let tMean : Tensor UInt16 redD := peReduceEvalTensor outD redD false true rKind tx
              let tDiff : Tensor UInt16 outD := fun ch r col =>
                peF16Binary .sub (tx ch r col) (tMean ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
              let tSq : Tensor UInt16 outD := fun ch r col =>
                peF16Binary .mul (tDiff ch r col) (tDiff ch r col)
              let tVar : Tensor UInt16 redD := peReduceEvalTensor outD redD false true rKind tSq
              let tVarEps : Tensor UInt16 redD :=
                if (epsBits &&& 0x7fff) == 0 then tVar
                else fun ch r col => evalDagUnaryOp (.peChain none (some epsBits) none) (tVar ch r col)
              let tInvStd : Tensor UInt16 redD := fun ch r col =>
                rsqrtAct.eval (tVarEps ch r col)
              let tNorm : Tensor UInt16 outD := fun ch r col =>
                peF16Binary .mul (tDiff ch r col) (tInvStd ch ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
              some (tensorToTensorValLogical outTy.shape.toList outD hOut tNorm)
          else none
        else none
      else none

/-- Independent mathematical run expander: expands `[(s₀, l₀), ...]` back into the flat list of
    gathered indices `[s₀, s₀+1, ..., s₀+l₀-1, ...]`. -/
def expandRunsList : List (Nat × Nat) → List Nat
  | [] => []
  | (s, len) :: rest => List.range' s len ++ expandRunsList rest

/-- Independent mathematical 4D `Gather(x, normIdx, axis)` semantics over `TensorVal UInt16`:
    for `axis < 4`, `normIdx` non-empty with every entry `< x.shape[axis]`, produces a 4D tensor
    with axis `axis` replaced by `normIdx.length` whose element at coordinate `outCoords` reads
    from `x` with coordinate `axis` replaced by `normIdx[outCoords[axis]]`. -/
def evalWave6Gather4DFp16 (axis : Nat) (normIdx : List Nat) (x : TensorVal UInt16) :
    Option (TensorVal UInt16) :=
  if x.shape.length != 4 || axis >= 4 || normIdx.isEmpty || !x.shape.all (· > 0) then none
  else
    let axisDim := x.shape.getD axis 0
    if !normIdx.all (· < axisDim) then none
    else
      let outShape := (List.range 4).map fun i =>
        if i == axis then normIdx.length else x.shape.getD i 0
      let nIn := shapeProd x.shape
      if hn : 0 < nIn then
        some {
          shape := outShape
          data := fun outIdx =>
            let outCoords := unflatten outShape outIdx.val
            let idxPos := outCoords.getD axis 0
            let srcAx := normIdx.getD idxPos 0
            let inCoords := (List.range 4).map fun i =>
              if i == axis then srcAx else outCoords.getD i 0
            let fIdx := flatIndex x.shape inCoords
            if hlt : fIdx < nIn then x.data ⟨fIdx, hlt⟩ else x.data ⟨0, hn⟩
        }
      else none

/-- Canonical CoreIR graph for direct runtime 4D `Gather` along `axis ∈ {1, 2, 3}` from coalesced
    contiguous runs `runs`:
    - `[(0, axisDim)]` -> 0-node identity elision;
    - `[(start, len)]` -> 1-node `CoreOp.slice`;
    - `≥ 2` runs -> `runs.length` `CoreOp.slice` nodes followed by 1 `CoreOp.concat axis` node. -/
def mkWave6GatherGraph (target : Target) (xTy : TensorType) (axis : Nat)
    (runs : List (Nat × Nat)) (outLen : Nat) : SSAGraph CoreOp :=
  let axisDim := xTy.shape.getD axis 0
  match runs with
  | [(0, len)] =>
    if len == axisDim then
      { target := target, inputs := #[(0, "x", xTy)], nodes := #[], outputs := #[0] }
    else
      let beg := (#[0, 0, 0, 0] : Array Nat).set! axis 0
      let en := xTy.shape.set! axis len
      let outTy : TensorType := { shape := xTy.shape.set! axis len, dtype := xTy.dtype }
      {
        target := target
        inputs := #[(0, "x", xTy)]
        nodes := #[{ name := "op", op := .slice beg en #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, outTy)] }]
        outputs := #[1]
      }
  | [(start, len)] =>
    let beg := (#[0, 0, 0, 0] : Array Nat).set! axis start
    let en := xTy.shape.set! axis (start + len)
    let outTy : TensorType := { shape := xTy.shape.set! axis len, dtype := xTy.dtype }
    {
      target := target
      inputs := #[(0, "x", xTy)]
      nodes := #[{ name := "op", op := .slice beg en #[1, 1, 1, 1], inputs := #[0], outputs := #[(1, outTy)] }]
      outputs := #[1]
    }
  | _ =>
    let runsArr := runs.toArray
    let sliceNodes : Array (IRNode CoreOp) := Array.ofFn (n := runsArr.size) fun i =>
      let (start, len) := runsArr[i.val]
      let beg := (#[0, 0, 0, 0] : Array Nat).set! axis start
      let en := xTy.shape.set! axis (start + len)
      let slTy : TensorType := { shape := xTy.shape.set! axis len, dtype := xTy.dtype }
      { name := s!"op_sl{i.val}", op := .slice beg en #[1, 1, 1, 1], inputs := #[0], outputs := #[(i.val + 1, slTy)] }
    let catInps : Array ValueId := Array.ofFn (n := runsArr.size) fun i => i.val + 1
    let outTy : TensorType := { shape := xTy.shape.set! axis outLen, dtype := xTy.dtype }
    let catNode : IRNode CoreOp := {
      name := "op"
      op := .concat axis
      inputs := catInps
      outputs := #[(runsArr.size + 1, outTy)]
    }
    {
      target := target
      inputs := #[(0, "x", xTy)]
      nodes := sliceNodes.push catNode
      outputs := #[runsArr.size + 1]
    }

-- ============================================================================
-- 2. Proof-Carrying Per-Op Wave 6 Certificate
-- ============================================================================

/-- Unified proof-carrying soundness certificate witnessing that `opType` belongs to one of the
    6 Wave 6 verified lowering families with kernel-checked mathematical, structural, and
    CoreIR/HighIR soundness proofs. -/
inductive VerifiedOpWave6Proof (opType : String) : Prop where
  | conv
      (hParse : parseConvOp? opType = some .conv)
      (hSound : ∀ attrs xShape wShape bShape? plan,
        planConvWave6 attrs xShape wShape bShape? = .ok plan →
        plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cout % plan.group = 0 ∧
        plan.cin / plan.group = plan.cinPerG ∧
        plan.effKH = (plan.kh0 - 1) * plan.dh + 1 ∧
        plan.effKW = (plan.kw0 - 1) * plan.dw + 1 ∧
        plan.pads.size = 4 ∧
        plan.coreOp = .conv plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group plan.hasBias .none ∧
        plan.outShape = (if plan.isConv1d then #[1, plan.cout, plan.wo] else #[1, plan.cout, plan.ho, plan.wo]))
  | convTranspose
      (hParse : parseConvOp? opType = some .convTranspose)
      (hSound : ∀ attrs xShape wShape bShape? allowViewOps plan,
        planConvTransposeWave6 attrs xShape wShape bShape? allowViewOps = .ok plan →
        plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cinPerG = plan.cin / plan.group ∧
        plan.cout = plan.coutPerG * plan.group ∧
        plan.pads.size = 4 ∧ plan.ho > 0 ∧ plan.wo > 0 ∧
        plan.outShape = #[1, plan.cout, plan.ho, plan.wo])
  | localPool (k : PoolKind)
      (hParse : parsePoolOp? opType = some (match k with | .max => .maxPool | .avg => .averagePool))
      (hSound : ∀ target attrs xShape plan,
        planLocalPoolWave6 target k attrs xShape = .ok plan →
        plan.kind = k ∧ plan.outShape.size = 4 ∧
        plan.coreOp = .pool k plan.kh plan.kw plan.sh plan.sw plan.padMode plan.excludePad ∧
        ∀ t x y xTy outTy env,
          evalWave6LocalPoolFp16 plan x outTy = some y →
          x.shape = xTy.shape.toList →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave3CoreGraph t #[xTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }] outTy) env = some [y])
  | globalPool (isMax : Bool)
      (hParse : parsePoolOp? opType = some (if isMax then .globalMaxPool else .globalAveragePool))
      (hSound : ∀ xShape plan,
        planGlobalPoolWave6 isMax xShape = .ok plan →
        plan.redOp = (if isMax then .max else .mean) ∧
        plan.outShape = #[1, xShape.getD 1 0, 1, 1] ∧
        plan.coreOp = .reduce plan.redOp #[2, 3] true 0 ∧
        ∀ target x y xTy outTy env,
          evalWave6GlobalPoolFp16 isMax x outTy = some y →
          x.shape = xTy.shape.toList →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }] outTy) env = some [y])
  | gemm
      (hParse : parseLinearOp? opType = some .gemm)
      (hSound : ∀ attrs xShape wShape bElems? plan,
        planGemmWave6 attrs xShape wShape bElems? = .ok plan →
        plan.cin > 0 ∧ plan.cout > 0 ∧
        plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
        plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 plan.hasBias .none ∧
        plan.outShape = (if xShape.size == 2 then #[1, plan.cout] else #[1, plan.cout, 1, 1]))
  | matMul
      (hParse : parseLinearOp? opType = some .matMul)
      (hSound :
        (∀ xShape wShape plan,
          planStaticMatMulWave6 xShape wShape = .ok plan →
          plan.cin > 0 ∧ plan.cout > 0 ∧ plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
          plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) ∧
        (∀ aShape bShape plan,
          planDynamicMatMulWave6 aShape bShape = .ok plan →
          plan.coreOp = .matmul false false f16PosOne ∧
          ∀ target a b y aTy bTy outTy env,
            evalWave6DynamicMatMulFp16 a b outTy = some y →
            a.shape = aTy.shape.toList → b.shape = bTy.shape.toList →
            env 0 = some a → env 1 = some b →
            evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }] outTy) env = some [y]))
  | batchNorm
      (hParse : parseNormOp? opType = some .batchNorm)
      (hSound : ∀ attrs xShape nInps plan,
        planBatchNormWave6 attrs xShape nInps = .ok plan →
        nInps ≥ 5 ∧ plan.channels > 0 ∧ plan.highOp = .batchNorm plan.eps ∧ plan.outShape = xShape)
  | layerNorm
      (hParse : parseNormOp? opType = some .layerNorm)
      (hSound : ∀ attrs xShape nInps hasBias plan,
        planLayerNormWave6 attrs xShape nInps hasBias = .ok plan →
        nInps ≥ 2 ∧
        resolveLayerNormConfig xShape plan.axis "LayerNormalization" =
          .ok (plan.redAxes, plan.redShape, plan.normAxis, plan.normDim) ∧
        plan.highOp = .layerNorm plan.axis plan.eps true hasBias ∧
        plan.outShape = xShape)
  | rmsNorm (isSimp : Bool)
      (hParse : parseNormOp? opType = some (if isSimp then .simplifiedLayerNorm else .rmsNorm))
      (hSound : ∀ attrs xShape scShape outs plan,
        planRmsNormWave6 isSimp attrs xShape scShape outs = .ok plan →
        plan.isSimplified = isSimp ∧
        resolveRmsNormAxis xShape.size plan.axis
          (if isSimp then "SimplifiedLayerNormalization" else "RMSNormalization") = .ok plan.axNat ∧
        isValidRmsNormScaleShape scShape plan.axNat plan.normDim xShape.size = true ∧
        plan.redShape = xShape.set! plan.axNat 1 ∧
        plan.highOp = .rmsNorm plan.axis plan.eps true)
  | instanceNorm
      (hParse : parseNormOp? opType = some .instanceNorm)
      (hSound : ∀ attrs xShape scShape bShape plan,
        planInstanceNormWave6 attrs xShape scShape bShape = .ok plan →
        plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧
        isValidChannelParamShapeWave6 scShape plan.c = true ∧
        isValidChannelParamShapeWave6 bShape plan.c = true ∧
        plan.outShape = #[1, plan.c, plan.h, plan.w] ∧
        ∀ target x y outTy env,
          evalWave6SpatialNormFp16 x plan.epsBits outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave6SpatialNormGraph target outTy plan.epsBits) env = some [y])
  | groupNorm
      (hParse : parseNormOp? opType = some .groupNorm)
      (hSound : ∀ attrs xShape scShape bShape allowViewOps plan,
        planGroupNormWave6 attrs xShape scShape bShape allowViewOps = .ok plan →
        plan.numGroups ≥ 1 ∧ plan.c % plan.numGroups = 0 ∧
        plan.cpg = plan.c / plan.numGroups ∧ plan.gh = plan.cpg * plan.h ∧
        shapeProd [1, plan.numGroups, plan.gh, plan.w] = shapeProd [1, plan.c, plan.h, plan.w] ∧
        (plan.degenerateToIN = false → allowViewOps = true ∧ plan.gh ≤ 65535) ∧
        plan.outShape = #[1, plan.c, plan.h, plan.w])
  | gather
      (hIs : isVerifiedGatherOp opType = true)
      (hSound : ∀ attrs xShape idxShape rawIdx allowViewOps plan,
        planRuntimeGatherWave6 attrs xShape idxShape rawIdx allowViewOps = .ok plan →
        plan.axis < 4 ∧
        plan.runs.toList ≠ [] ∧
        expandRunsList plan.runs.toList = plan.normIdx.toList ∧
        (∀ p ∈ plan.runs.toList, 0 < p.2 ∧ p.1 + p.2 ≤ plan.axisDim) ∧
        plan.outShape = xShape.set! plan.axis plan.normIdx.size)
  | dequantizeLinear
      (hIs : isVerifiedDequantizeLinearOp opType = true)
      (hSound : ∀ attrs xDims xDt sDims sLen zpInfo? plan,
        planDequantizeLinearWave6 attrs xDims xDt sDims sLen zpInfo? = .ok plan →
        (plan.fmt = .int8 ∨ plan.fmt = .uint8) ∧
        plan.qDType = DType.ofQuantFormat plan.fmt ∧
        plan.outShape = xDims ∧ plan.outShape.size ≥ 1)

-- ============================================================================
-- 3. Frozen Top-Level Wave 6 Theorem Specifications (12 Pinned Specs)
-- ============================================================================

/-- 1. Convolution (`Conv` & `ConvTranspose`):
       - Exact `Conv` spatial output/padding/dilation/group/bias equations + bit-exact 2D `Conv`
         `evalCoreFp16Outputs` soundness (no-bias and with-bias);
       - Exact `ConvTranspose` geometry equations + `computePolyphaseAxisGeometryWave6` bounds
         (including H16 `2×2` overhang guard and active tap bounds `0 ≤ d + pt < pk`);
       - Fail-closed rejection of invalid `group`, `dilations`, `strides`, `pads`, `auto_pad`,
         `kernel_shape`, `output_padding`, `output_shape`, and ranks. -/
def S_wave6_conv_sound : Prop :=
  -- Conv padding equations
  (∀ h w kh kw sh sw autoPad rawPads pads ho wo,
    computeConcreteConvPadsWave6 h w kh kw sh sw autoPad rawPads = .ok (pads, ho, wo) →
    sh > 0 ∧ sw > 0 ∧ kh > 0 ∧ kw > 0 ∧ pads.size = 4 ∧
    (autoPad = "VALID" → pads = #[0, 0, 0, 0] ∧ h ≥ kh ∧ w ≥ kw ∧
      ho = (h - kh) / sh + 1 ∧ wo = (w - kw) / sw + 1) ∧
    (autoPad = "SAME_UPPER" → ho = ceilDiv h sh ∧ wo = ceilDiv w sw ∧
      pads[0]! ≤ pads[2]! ∧ pads[2]! ≤ pads[0]! + 1 ∧
      pads[1]! ≤ pads[3]! ∧ pads[3]! ≤ pads[1]! + 1) ∧
    (autoPad = "SAME_LOWER" → ho = ceilDiv h sh ∧ wo = ceilDiv w sw ∧
      pads[2]! ≤ pads[0]! ∧ pads[0]! ≤ pads[2]! + 1 ∧
      pads[3]! ≤ pads[1]! ∧ pads[1]! ≤ pads[3]! + 1) ∧
    ((autoPad = "" ∨ autoPad = "NOTSET") →
      h + pads[0]! + pads[2]! ≥ kh ∧ w + pads[1]! + pads[3]! ≥ kw ∧
      ho = (h + pads[0]! + pads[2]! - kh) / sh + 1 ∧
      wo = (w + pads[1]! + pads[3]! - kw) / sw + 1)) ∧
  -- Conv plan + bit-exact 2D CoreIR soundness
  (∀ attrs xShape wShape bShape? plan,
    planConvWave6 attrs xShape wShape bShape? = .ok plan →
    plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cout % plan.group = 0 ∧
    plan.cin / plan.group = plan.cinPerG ∧
    plan.effKH = (plan.kh0 - 1) * plan.dh + 1 ∧
    plan.effKW = (plan.kw0 - 1) * plan.dw + 1 ∧
    plan.pads.size = 4 ∧
    plan.coreOp = .conv plan.effKH plan.effKW plan.sh plan.sw plan.pads plan.group plan.hasBias .none ∧
    plan.outShape = (if plan.isConv1d then #[1, plan.cout, plan.wo] else #[1, plan.cout, plan.ho, plan.wo]) ∧
    plan.isConv1d = (xShape.size == 3) ∧
    plan.hasBias = bShape?.isSome ∧
    plan.sh > 0 ∧ plan.sw > 0 ∧ plan.dh > 0 ∧ plan.dw > 0 ∧
    (plan.isConv1d = true → xShape = #[1, plan.cin, plan.w] ∧ wShape = #[plan.cout, plan.cinPerG, plan.kw0] ∧ plan.h = 1 ∧ plan.kh0 = 1) ∧
    (plan.isConv1d = false → xShape = #[1, plan.cin, plan.h, plan.w] ∧ wShape = #[plan.cout, plan.cinPerG, plan.kh0, plan.kw0]) ∧
    (∃ apRaw rawPads, attrStringCheckedWave2 attrs "auto_pad" "NOTSET" = .ok apRaw ∧
      computeConcreteConvPadsWave6 plan.h plan.w plan.effKH plan.effKW plan.sh plan.sw (normalizeAutoPadWave6 apRaw) rawPads = .ok (plan.pads, plan.ho, plan.wo)) ∧
    (∀ target x w y xTy wTy outTy env,
      plan.hasBias = false →
      evalWave6Conv2dFp16 plan x w none outTy = some y →
      x.shape = xTy.shape.toList → w.shape = wTy.shape.toList →
      env 0 = some x → env 1 = some w →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy, wTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }] outTy) env = some [y]) ∧
    (∀ target x w b y xTy wTy bTy outTy env,
      plan.hasBias = true →
      evalWave6Conv2dFp16 plan x w (some b) outTy = some y →
      x.shape = xTy.shape.toList → w.shape = wTy.shape.toList → b.shape = bTy.shape.toList →
      env 0 = some x → env 1 = some w → env 2 = some b →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy, wTy, bTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1, 2] }] outTy) env = some [y])) ∧
  -- ConvTranspose padding & output-dim equations
  (∀ h w kh kw sh sw dh dw opH opW autoPad rawPads? outShape? pads ho wo,
    computeConvTransposePadsWave6 h w kh kw sh sw dh dw opH opW autoPad rawPads? outShape? = .ok (pads, ho, wo) →
    let ekH := (kh - 1) * dh + 1
    let ekW := (kw - 1) * dw + 1
    pads.size = 4 ∧ ho > 0 ∧ wo > 0 ∧
    (outShape? = none → autoPad = "VALID" →
      pads = #[0, 0, 0, 0] ∧ ho = sh * (h - 1) + ekH + opH ∧ wo = sw * (w - 1) + ekW + opW) ∧
    (outShape? = none → (autoPad = "SAME_UPPER" ∨ autoPad = "SAME_LOWER") →
      ho = h * sh ∧ wo = w * sw) ∧
    (outShape? = none → (autoPad = "" ∨ autoPad = "NOTSET") →
      ho = sh * (h - 1) + ekH + opH - pads[0]! - pads[2]! ∧
      wo = sw * (w - 1) + ekW + opW - pads[1]! - pads[3]!) ∧
    (∀ os, outShape? = some os →
      ho + pads[0]! + pads[2]! ≥ opH + ekH ∧ wo + pads[1]! + pads[3]! ≥ opW + ekW ∧
      (ho + pads[0]! + pads[2]! - opH - ekH) / sh + 1 = h ∧
      (wo + pads[1]! + pads[3]! - opW - ekW) / sw + 1 = w)) ∧
  -- ConvTranspose plan invariants
  (∀ attrs xShape wShape bShape? allowViewOps plan,
    planConvTransposeWave6 attrs xShape wShape bShape? allowViewOps = .ok plan →
    plan.group ≥ 1 ∧ plan.cin % plan.group = 0 ∧ plan.cinPerG = plan.cin / plan.group ∧
    plan.cout = plan.coutPerG * plan.group ∧ plan.pads.size = 4 ∧
    plan.ho > 0 ∧ plan.wo > 0 ∧ plan.outShape = #[1, plan.cout, plan.ho, plan.wo] ∧
    plan.sh > 0 ∧ plan.sw > 0 ∧ plan.dh > 0 ∧ plan.dw > 0 ∧
    plan.opH < Nat.max plan.sh plan.dh ∧ plan.opW < Nat.max plan.sw plan.dw ∧
    (plan.sh > 1 ∨ plan.sw > 1 → allowViewOps = true) ∧
    xShape = #[1, plan.cin, plan.h, plan.w] ∧
    wShape = #[plan.cin, plan.coutPerG, plan.kh, plan.kw] ∧
    plan.hasBias = bShape?.isSome ∧
    (∃ apRaw, attrStringCheckedWave2 attrs "auto_pad" "NOTSET" = .ok apRaw ∧
      computeConvTransposePadsWave6 plan.h plan.w plan.kh plan.kw plan.sh plan.sw plan.dh plan.dw plan.opH plan.opW
        (normalizeAutoPadWave6 apRaw) (attrIntsWave6? attrs "pads") (attrIntsWave6? attrs "output_shape") = .ok (plan.pads, plan.ho, plan.wo))) ∧
  -- Polyphase axis geometry mathematical invariants (incl. H16 2×2 overhang guard)
  (∀ dim gridDim minD maxD,
    dim ≥ 1 → gridDim ≥ 1 → minD ≤ maxD →
    let (pt, pb, pk, convDim) := computePolyphaseAxisGeometryWave6 dim gridDim minD maxD
    pk ≥ 1 ∧ pt < pk ∧ convDim ≥ gridDim ∧ convDim = dim + pt + pb - pk + 1 ∧
    ¬(pk = 2 ∧ pt = 0 ∧ pb > 0) ∧
    (∀ d : Int, minD ≤ d → d ≤ maxD → 0 ≤ d + (pt : Int) ∧ d + (pt : Int) < (pk : Int))) ∧
  -- Fail-closed attribute/shape rejections
  (planConvWave6 #[{ name := "group", attrType := 2, i := 0 }] #[1, 4, 4, 4] #[4, 4, 3, 3] none).isOk = false ∧
  (planConvWave6 #[{ name := "group", attrType := 2, i := 3 }] #[1, 4, 4, 4] #[4, 2, 3, 3] none).isOk = false ∧
  (planConvWave6 #[{ name := "dilations", attrType := 7, ints := #[0, 1] }] #[1, 4, 4, 4] #[4, 4, 3, 3] none).isOk = false ∧
  (planConvWave6 #[{ name := "strides", attrType := 7, ints := #[1, 0] }] #[1, 4, 4, 4] #[4, 4, 3, 3] none).isOk = false ∧
  (planConvWave6 #[{ name := "pads", attrType := 7, ints := #[-1, 0, 0, 0] }] #[1, 4, 4, 4] #[4, 4, 3, 3] none).isOk = false ∧
  (computeConcreteConvPadsWave6 4 4 3 3 1 1 "BOGUS" #[0, 0, 0, 0]).isOk = false ∧
  (planConvTransposeWave6 #[{ name := "output_padding", attrType := 7, ints := #[2, 0] },
    { name := "strides", attrType := 7, ints := #[2, 2] }] #[1, 4, 4, 4] #[4, 4, 3, 3] none true).isOk = false

/-- 2. Spatial & Global Pooling (`MaxPool`, `AveragePool`, `GlobalAveragePool`, `GlobalMaxPool`):
       bit-exact `evalCoreFp16Outputs` soundness, exact output shapes, `count_include_pad`
       handling, and fail-closed rejection of invalid attributes & ranks. -/
def S_wave6_pool_sound : Prop :=
  (∀ target k attrs xShape plan,
    planLocalPoolWave6 target k attrs xShape = .ok plan →
    plan.kind = k ∧ plan.outShape.size = 4 ∧ plan.kh > 0 ∧ plan.kw > 0 ∧ plan.sh > 0 ∧ plan.sw > 0 ∧
    plan.coreOp = .pool k plan.kh plan.kw plan.sh plan.sw plan.padMode plan.excludePad ∧
    (k = .max → plan.excludePad = true) ∧
    (k = .avg → plan.excludePad = (attrIntWave6 attrs "count_include_pad" 0 == 0)) ∧
    (∃ c h w be gh gw, xShape = #[1, c, h, w] ∧
      resolvePoolBackend ({
        target := target, op := k, dims := { c := c, h := h, w := w },
        kh := plan.kh, kw := plan.kw, sh := plan.sh, sw := plan.sw,
        pad := plan.padMode, excludePad := plan.excludePad
      } : PoolSpec) = .ok (be, gh, gw) ∧
      plan.outShape = #[1, c, gh.out, gw.out]) ∧
    ∀ t x y xTy outTy env,
      evalWave6LocalPoolFp16 plan x outTy = some y →
      x.shape = xTy.shape.toList →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave3CoreGraph t #[xTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }] outTy) env = some [y]) ∧
  (∀ isMax xShape plan,
    planGlobalPoolWave6 isMax xShape = .ok plan →
    plan.redOp = (if isMax then .max else .mean) ∧
    plan.outShape = #[1, xShape.getD 1 0, 1, 1] ∧
    plan.coreOp = .reduce plan.redOp #[2, 3] true 0 ∧
    ∀ target x y xTy outTy env,
      evalWave6GlobalPoolFp16 isMax x outTy = some y →
      x.shape = xTy.shape.toList →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }] outTy) env = some [y]) ∧
  -- Fail-closed rejections
  (planLocalPoolWave6 .h17 .max #[] #[1, 4, 4, 4]).isOk = false ∧
  (planLocalPoolWave6 .h17 .max #[{ name := "kernel_shape", attrType := 7, ints := #[2, 2] },
    { name := "ceil_mode", attrType := 2, i := 1 }] #[1, 4, 4, 4]).isOk = false ∧
  (planLocalPoolWave6 .h17 .avg #[{ name := "kernel_shape", attrType := 7, ints := #[2, 2] },
    { name := "dilations", attrType := 7, ints := #[2, 1] }] #[1, 4, 4, 4]).isOk = false ∧
  (planLocalPoolWave6 .h17 .max #[{ name := "kernel_shape", attrType := 7, ints := #[2, 2] }] #[1, 4, 4]).isOk = false ∧
  (planGlobalPoolWave6 false #[1, 4, 4]).isOk = false ∧
  (planGlobalPoolWave6 true #[2, 4, 4, 4]).isOk = false

/-- 3. Linear Algebra (`Gemm`, static `MatMul`, dynamic `MatMul`):
       exact weight/output shape invariants, bit-exact `evalCoreFp16Outputs` soundness across
       `CoreOp.conv 1×1` and `CoreOp.matmul`, and fail-closed rejection of `transA != 0`,
       inner-K/rank/bias mismatches. -/
def S_wave6_linear_sound : Prop :=
  (∀ attrs xShape wShape bElems? plan,
    planGemmWave6 attrs xShape wShape bElems? = .ok plan →
    plan.cin > 0 ∧ plan.cout > 0 ∧
    plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
    plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 plan.hasBias .none ∧
    plan.outShape = (if xShape.size == 2 then #[1, plan.cout] else #[1, plan.cout, 1, 1]) ∧
    plan.hasBias = bElems?.isSome ∧
    (plan.transB = true → wShape = #[plan.cout, plan.cin]) ∧
    (plan.transB = false → wShape = #[plan.cin, plan.cout]) ∧
    (xShape = #[1, plan.cin] ∨ xShape = #[1, plan.cin, 1, 1]) ∧
    (∀ target x w y xTy wTy outTy env,
      plan.hasBias = false →
      evalWave6GemmCoreFp16 plan x w none outTy = some y →
      x.shape = xTy.shape.toList → w.shape = wTy.shape.toList →
      env 0 = some x → env 1 = some w →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy, wTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }] outTy) env = some [y]) ∧
    (∀ target x w b y xTy wTy bTy outTy env,
      plan.hasBias = true →
      evalWave6GemmCoreFp16 plan x w (some b) outTy = some y →
      x.shape = xTy.shape.toList → w.shape = wTy.shape.toList → b.shape = bTy.shape.toList →
      env 0 = some x → env 1 = some w → env 2 = some b →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy, wTy, bTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1, 2] }] outTy) env = some [y])) ∧
  (∀ xShape wShape plan,
    planStaticMatMulWave6 xShape wShape = .ok plan →
    plan.cin > 0 ∧ plan.cout > 0 ∧ plan.wShape = #[plan.cout, plan.cin, 1, 1] ∧
    plan.coreOp = .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none ∧
    wShape = #[plan.cin, plan.cout] ∧
    ((xShape = #[1, plan.cin] ∧ plan.outShape = #[1, plan.cout]) ∨
      (∃ h w, h > 0 ∧ w > 0 ∧ xShape = #[1, plan.cin, h, w] ∧ plan.outShape = #[1, plan.cout, h, w])) ∧
    ∀ target x w y xTy wTy outTy env,
      evalWave6StaticMatMulCoreFp16 x w outTy = some y →
      x.shape = xTy.shape.toList → w.shape = wTy.shape.toList →
      env 0 = some x → env 1 = some w →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[xTy, wTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }] outTy) env = some [y]) ∧
  (∀ aShape bShape plan,
    planDynamicMatMulWave6 aShape bShape = .ok plan →
    plan.coreOp = .matmul false false f16PosOne ∧
    ((∃ ha ma ka hb kb nb, ha > 0 ∧ ma > 0 ∧ ka > 0 ∧ hb > 0 ∧ kb > 0 ∧ nb > 0 ∧
      aShape = #[ha, ma, ka] ∧ bShape = #[hb, kb, nb] ∧ plan.outShape = #[ha, ma, nb]) ∨
     (∃ ca ha wa cb hb wb, ca > 0 ∧ ha > 0 ∧ wa > 0 ∧ cb > 0 ∧ hb > 0 ∧ wb > 0 ∧
      aShape = #[1, ca, ha, wa] ∧ bShape = #[1, cb, hb, wb] ∧
      plan.outShape = (if ha > 1 || hb > 1 then #[1, ca, ha, wb] else #[1, ca, 1, wb]))) ∧
    ∀ target a b y aTy bTy outTy env,
      evalWave6DynamicMatMulFp16 a b outTy = some y →
      a.shape = aTy.shape.toList → b.shape = bTy.shape.toList →
      env 0 = some a → env 1 = some b →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }] outTy) env = some [y]) ∧
  -- Fail-closed rejections
  (planGemmWave6 #[{ name := "transA", attrType := 2, i := 1 }] #[1, 4] #[4, 8] none).isOk = false ∧
  (planGemmWave6 #[] #[1, 4] #[6, 8] none).isOk = false ∧
  (planGemmWave6 #[{ name := "transB", attrType := 2, i := 1 }] #[1, 4] #[8, 6] none).isOk = false ∧
  (planGemmWave6 #[] #[1, 4, 2, 2] #[4, 8] none).isOk = false ∧
  (planGemmWave6 #[] #[1, 4] #[4, 8] (some 5)).isOk = false ∧
  (planStaticMatMulWave6 #[2, 4, 8] #[8, 4]).isOk = false ∧
  (planStaticMatMulWave6 #[1, 4] #[6, 8]).isOk = false ∧
  (planDynamicMatMulWave6 #[1, 4] #[4, 8]).isOk = false

/-- 4. `BatchNormalization`:
       exact shape planning (4D/3D/2D), direct `Vane.IR.decomposeNode` equivalence producing the
       3-node affine `1×1` conv folding sequence, and fail-closed rejection of `training_mode != 0`,
       negative epsilon, missing inputs, and invalid ranks. -/
def S_wave6_batchNorm_sound : Prop :=
  (∀ attrs xShape nInps plan,
    planBatchNormWave6 attrs xShape nInps = .ok plan →
    nInps ≥ 5 ∧ plan.channels > 0 ∧ plan.highOp = .batchNorm plan.eps ∧ plan.outShape = xShape ∧
    (plan.is3D = true → xShape.size = 3 ∧ plan.x4Shape = #[1, plan.channels, 1, xShape.getD 2 0])) ∧
  -- Direct Vane.IR.decomposeNode equivalence for 4D BatchNormalization
  (∀ (c h w : Nat) (eps : Float) (scale bVec mean variance factor biasF64 : Array Float),
    let xTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
    let pTy : TensorType := { shape := #[c], dtype := .f32 }
    let inputs : Array (ValueId × String × TensorType) := #[(0, "x", xTy)]
    let preNodes : Array (IRNode CoreOp) := #[
      { name := "s", op := .const (.f32 scale),    inputs := #[], outputs := #[(1, pTy)] },
      { name := "b", op := .const (.f32 bVec),     inputs := #[], outputs := #[(2, pTy)] },
      { name := "m", op := .const (.f32 mean),     inputs := #[], outputs := #[(3, pTy)] },
      { name := "v", op := .const (.f32 variance), inputs := #[], outputs := #[(4, pTy)] }
    ]
    let st0 : DecomposeState := { outNodes := preNodes, aliases := #[], nextId := 6, elidedCount := 0 }
    let nd : IRNode HighOp := {
      name := "bn", op := .batchNorm eps, inputs := #[0, 1, 2, 3, 4], outputs := #[(5, xTy)]
    }
    computeBNAffineF64 scale bVec mean variance eps c "node 'bn'" = .ok (factor, biasF64) →
    decomposeNode inputs true st0 nd = .ok {
      outNodes := preNodes
        |>.push { name := "bn_w", op := .const (.f32 (buildDiagWeights c factor)), inputs := #[],
                  outputs := #[(6, { shape := #[c, c, 1, 1], dtype := .f32 })] }
        |>.push { name := "bn_b", op := .const (.f32 biasF64), inputs := #[],
                  outputs := #[(7, { shape := #[c], dtype := .f32 })] }
        |>.push { name := "bn", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none,
                  inputs := #[0, 6, 7], outputs := #[(5, xTy)] }
      aliases := #[], nextId := 8, elidedCount := 0
    }) ∧
  -- Fail-closed rejections
  (planBatchNormWave6 #[] #[1, 4, 4, 4] 4).isOk = false ∧
  (planBatchNormWave6 #[{ name := "training_mode", attrType := 2, i := 1 }] #[1, 4, 4, 4] 5).isOk = false ∧
  (∀ eps, (eps.isNaN || eps.isInf || eps < 0.0) = true →
    (planBatchNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 4, 4, 4] 5).isOk = false) ∧
  (planBatchNormWave6 #[] #[2, 4, 8] 5).isOk = false ∧
  (planBatchNormWave6 #[] #[4] 5).isOk = false

/-- 5. `LayerNormalization`, `RMSNormalization`, `SimplifiedLayerNormalization`:
       agreement with `Vane.IR.resolveLayerNormConfig`, `Vane.IR.resolveRmsNormAxis`, and
       `Vane.IR.isValidRmsNormScaleShape`, direct `Vane.IR.decomposeNode` equivalence for
       `HighOp.layerNorm` and `HighOp.rmsNorm`, and fail-closed rejection of invalid axes,
       negative epsilon, incompatible scale shapes, and excess outputs. -/
def S_wave6_layerRmsNorm_sound : Prop :=
  (∀ attrs xShape nInps hasBias plan,
    planLayerNormWave6 attrs xShape nInps hasBias = .ok plan →
    nInps ≥ 2 ∧
    resolveLayerNormConfig xShape plan.axis "LayerNormalization" =
      .ok (plan.redAxes, plan.redShape, plan.normAxis, plan.normDim) ∧
    plan.highOp = .layerNorm plan.axis plan.eps true hasBias ∧
    plan.outShape = xShape) ∧
  (∀ isSimp attrs xShape scShape outs plan,
    planRmsNormWave6 isSimp attrs xShape scShape outs = .ok plan →
    plan.isSimplified = isSimp ∧
    resolveRmsNormAxis xShape.size plan.axis
      (if isSimp then "SimplifiedLayerNormalization" else "RMSNormalization") = .ok plan.axNat ∧
    isValidRmsNormScaleShape scShape plan.axNat plan.normDim xShape.size = true ∧
    plan.redShape = xShape.set! plan.axNat 1 ∧
    plan.highOp = .rmsNorm plan.axis plan.eps true ∧
    (isSimp = false → plan.hasInvStdOut = false)) ∧
  -- Direct Vane.IR.decomposeNode equivalence for runtime-scale 4D W-axis RMSNorm
  (∀ (c h w : Nat) (eps : Float) (epsBits : UInt16),
    let xTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
    let scTy : TensorType := { shape := #[1, 1, 1, w], dtype := .fp16 }
    let redTy : TensorType := { shape := #[1, c, h, 1], dtype := .fp16 }
    let inputs : Array (ValueId × String × TensorType) := #[(0, "x", xTy), (1, "g", scTy)]
    let st0 : DecomposeState := { outNodes := #[], aliases := #[], nextId := 3, elidedCount := 0 }
    let nd : IRNode HighOp := {
      name := "rn", op := .rmsNorm (-1) eps true, inputs := #[0, 1], outputs := #[(2, xTy)]
    }
    (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarIR eps "node 'rn'" = .ok epsBits →
    decomposeNode inputs true st0 nd = .ok {
      outNodes := #[
        { name := "rn_invrms", op := .reduce .rsqrtMeanSquare #[3] true epsBits, inputs := #[0], outputs := #[(3, redTy)] },
        { name := "rn_norm",   op := .elemBinary .mul, inputs := #[0, 3], outputs := #[(4, xTy)] },
        { name := "rn",        op := .elemBinary .mul, inputs := #[4, 1], outputs := #[(2, xTy)] }
      ]
      aliases := #[], nextId := 5, elidedCount := 0
    }) ∧
  -- Direct Vane.IR.decomposeNode equivalence for runtime-scale 4D W-axis LayerNorm (no bias)
  (∀ (c h w : Nat) (eps : Float) (epsBits : UInt16),
    let xTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
    let scTy : TensorType := { shape := #[1, 1, 1, w], dtype := .fp16 }
    let redTy : TensorType := { shape := #[1, c, h, 1], dtype := .fp16 }
    let inputs : Array (ValueId × String × TensorType) := #[(0, "x", xTy), (1, "g", scTy)]
    let st0 : DecomposeState := { outNodes := #[], aliases := #[], nextId := 3, elidedCount := 0 }
    let nd : IRNode HighOp := {
      name := "ln", op := .layerNorm (-1) eps true false, inputs := #[0, 1], outputs := #[(2, xTy)]
    }
    (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarIR eps "node 'ln'" = .ok epsBits →
    decomposeNode inputs true st0 nd = .ok {
      outNodes := #[
        { name := "ln_mean",   op := .reduce .mean #[3] true 0,          inputs := #[0],    outputs := #[(3, redTy)] },
        { name := "ln_diff",   op := .elemBinary .sub,                   inputs := #[0, 3], outputs := #[(4, xTy)] },
        { name := "ln_sq",     op := .elemBinary .mul,                   inputs := #[4, 4], outputs := #[(5, xTy)] },
        { name := "ln_var",    op := .reduce .mean #[3] true 0,          inputs := #[5],    outputs := #[(6, redTy)] },
        { name := "ln_vareps", op := .elemUnary (.scalarAdd epsBits),    inputs := #[6],    outputs := #[(7, redTy)] },
        { name := "ln_invstd", op := .lut (.lut (.rsqrt 0.0)),           inputs := #[7],    outputs := #[(8, redTy)] },
        { name := "ln_norm",   op := .elemBinary .mul,                   inputs := #[4, 8], outputs := #[(9, xTy)] },
        { name := "ln",        op := .elemBinary .mul,                   inputs := #[9, 1], outputs := #[(2, xTy)] }
      ]
      aliases := #[], nextId := 10, elidedCount := 0
    }) ∧
  -- Fail-closed rejections
  (planLayerNormWave6 #[{ name := "axis", attrType := 2, i := 2 }] #[1, 4, 4, 4] 2 false).isOk = false ∧
  (∀ eps, (eps.isNaN || eps.isInf || eps < 0.0) = true →
    (planLayerNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 4, 1, 4] 2 false).isOk = false) ∧
  (planRmsNormWave6 false #[{ name := "axis", attrType := 2, i := 2 }] #[1, 4, 4, 4] #[4] #[true]).isOk = false ∧
  (planRmsNormWave6 false #[{ name := "axis", attrType := 2, i := 1 }] #[1, 4, 2, 2] #[4] #[true]).isOk = false ∧
  (planRmsNormWave6 false #[] #[1, 4, 1, 8] #[4] #[true]).isOk = false ∧
  (planRmsNormWave6 false #[] #[1, 4, 1, 8] #[8] #[true, true]).isOk = false ∧
  (planRmsNormWave6 true #[] #[1, 4, 1, 8] #[8] #[true, true, true]).isOk = false

/-- 6. `InstanceNormalization` & `GroupNormalization`:
       bit-exact `evalCoreFp16Outputs` soundness of the 6- and 7-step spatial normalization DAG
       (`spatialNormCoreTemplates`), exact `GroupNormalization` reshape element-count preservation
       `shapeProd [1, G, (C/G)*H, W] = shapeProd [1, C, H, W]`, and fail-closed rejections. -/
def S_wave6_instanceGroupNorm_sound : Prop :=
  -- Bit-exact 6/7-step spatial normalization CoreIR DAG soundness
  (∀ (target : Target) (epsBits : UInt16) (x y : TensorVal UInt16) (outTy : TensorType)
     (env : Env UInt16),
    evalWave6SpatialNormFp16 x epsBits outTy = some y →
    env 0 = some x →
    evalCoreFp16Outputs (mkWave6SpatialNormGraph target outTy epsBits) env = some [y]) ∧
  -- InstanceNormalization plan invariants
  (∀ attrs xShape scShape bShape plan,
    planInstanceNormWave6 attrs xShape scShape bShape = .ok plan →
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧
    isValidChannelParamShapeWave6 scShape plan.c = true ∧
    isValidChannelParamShapeWave6 bShape plan.c = true ∧
    plan.outShape = #[1, plan.c, plan.h, plan.w]) ∧
  -- GroupNormalization plan invariants + reshape element-count preservation
  (∀ attrs xShape scShape bShape allowViewOps plan,
    planGroupNormWave6 attrs xShape scShape bShape allowViewOps = .ok plan →
    plan.numGroups ≥ 1 ∧ plan.c % plan.numGroups = 0 ∧
    plan.cpg = plan.c / plan.numGroups ∧ plan.gh = plan.cpg * plan.h ∧
    shapeProd [1, plan.numGroups, plan.gh, plan.w] = shapeProd [1, plan.c, plan.h, plan.w] ∧
    (plan.degenerateToIN = false → allowViewOps = true ∧ plan.gh ≤ 65535) ∧
    plan.outShape = #[1, plan.c, plan.h, plan.w]) ∧
  -- Fail-closed rejections
  (planInstanceNormWave6 #[] #[1, 4, 4] #[4] #[4]).isOk = false ∧
  (planInstanceNormWave6 #[] #[1, 4, 4, 4] #[3] #[4]).isOk = false ∧
  (∀ eps, (eps.isNaN || eps.isInf || eps < 0.0) = true →
    (planInstanceNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 4, 4, 4] #[4] #[4]).isOk = false) ∧
  (planGroupNormWave6 #[] #[1, 6, 4, 4] #[6] #[6] true).isOk = false ∧
  (planGroupNormWave6 #[{ name := "num_groups", attrType := 2, i := 0 }] #[1, 6, 4, 4] #[6] #[6] true).isOk = false ∧
  (planGroupNormWave6 #[{ name := "num_groups", attrType := 2, i := 4 }] #[1, 6, 4, 4] #[6] #[6] true).isOk = false ∧
  (planGroupNormWave6 #[{ name := "num_groups", attrType := 2, i := 2 }] #[1, 6, 4, 4] #[6] #[6] false).isOk = false

/-- 7. `Gather`:
       exact ONNX output shape length & element-product formula, non-circular inductive proof of
       `expandRunsList (coalesceContiguousRunsList idxs) = idxs` with strictly positive in-bounds
       runs, bit-exact `evalCoreFp16Outputs` soundness of `mkWave6GatherGraph` (identity, single
       `slice`, and multi-run `slice` + `concat`) against independent `evalWave6Gather4DFp16`, and
       fail-closed rejection of invalid axes/indices/ranks/`allowViewOps`. -/
def S_wave6_gather_sound : Prop :=
  -- Exact Gather output shape length & product
  (∀ (dataShape idxShape : Array Nat) (axis : Nat),
    axis < dataShape.size →
    let outSh := computeGatherOutShapeWave6 dataShape idxShape axis
    outSh.size = dataShape.size - 1 + idxShape.size ∧
    shapeProd outSh.toList * dataShape[axis]! = shapeProd dataShape.toList * shapeProd idxShape.toList) ∧
  -- Non-circular contiguous-run coalescing soundness
  (∀ (idxs : List Nat) (axisDim : Nat),
    expandRunsList (coalesceContiguousRunsList idxs) = idxs ∧
    ((∀ k ∈ idxs, k < axisDim) →
      ∀ p ∈ coalesceContiguousRunsList idxs, 0 < p.2 ∧ p.1 + p.2 ≤ axisDim)) ∧
  -- Runtime 4D Gather plan invariants (non-empty in-bounds runs matching normIdx)
  (∀ attrs xShape idxShape rawIdx allowViewOps plan,
    planRuntimeGatherWave6 attrs xShape idxShape rawIdx allowViewOps = .ok plan →
    plan.axis < 4 ∧
    plan.runs.toList ≠ [] ∧
    expandRunsList plan.runs.toList = plan.normIdx.toList ∧
    (∀ p ∈ plan.runs.toList, 0 < p.2 ∧ p.1 + p.2 ≤ plan.axisDim) ∧
    plan.outShape = xShape.set! plan.axis plan.normIdx.size) ∧
  -- Bit-exact runtime 4D CoreIR Gather soundness (identity, 1-run slice, multi-run slice+concat)
  (∀ (target : Target) (x y : TensorVal UInt16) (xTy : TensorType) (axis : Nat)
     (runs : List (Nat × Nat)) (env : Env UInt16),
    axis < 4 →
    runs ≠ [] →
    x.shape = xTy.shape.toList →
    (∀ p ∈ runs, 0 < p.2 ∧ p.1 + p.2 ≤ x.shape.getD axis 0) →
    evalWave6Gather4DFp16 axis (expandRunsList runs) x = some y →
    env 0 = some x →
    evalCoreFp16Outputs (mkWave6GatherGraph target xTy axis runs (expandRunsList runs).length) env = some [y]) ∧
  -- Fail-closed rejections
  (normalizeGatherAxisWave6 4 4).isOk = false ∧
  (normalizeGatherAxisWave6 (-5) 4).isOk = false ∧
  (normalizeGatherIndicesWave6 #[4] 4 1).isOk = false ∧
  (normalizeGatherIndicesWave6 #[-5] 4 1).isOk = false ∧
  (planRuntimeGatherWave6 #[{ name := "axis", attrType := 2, i := 1 }] #[1, 4, 2, 2] #[2] #[0, 2] false).isOk = false ∧
  (planRuntimeGatherWave6 #[{ name := "axis", attrType := 2, i := 0 }] #[1, 4, 2, 2] #[2] #[0, 0] true).isOk = false

/-- 8. `DequantizeLinear`:
       exact INT8/UINT8 plan invariants, zero-point expansion & all-zero INT8 elision invariants,
       exact 2-node CoreIR lowering (`_qconst` + `dequantize`), and fail-closed rejections. -/
def S_wave6_dequantizeLinear_sound : Prop :=
  (∀ attrs xDims xDt sDims sLen zpInfo? plan,
    planDequantizeLinearWave6 attrs xDims xDt sDims sLen zpInfo? = .ok plan →
    (plan.fmt = .int8 ∨ plan.fmt = .uint8) ∧
    plan.qDType = DType.ofQuantFormat plan.fmt ∧
    plan.outShape = xDims ∧ plan.outShape.size ≥ 1 ∧
    (plan.isPerTensor = true → (sDims = #[] ∨ sDims = #[1]) ∧ sLen = 1) ∧
    (plan.isPerTensor = false → sDims = #[plan.cout] ∧ sLen = plan.cout)) ∧
  (∀ fmt zb cout res,
    expandZeroPointsWave6 fmt zb cout = .ok res →
    (∀ arr, res = some arr → arr.size = cout) ∧
    (res = none → fmt = .int8 ∧ (cout > 0 → zb.all (· == 0) = true))) ∧
  (∀ plan qSpec baseId,
    qSpec.format = plan.fmt →
    let steps := dequantizeLinearStepsWave6 plan qSpec baseId
    steps.size = 2 ∧
    steps[0]!.suffix = "qconst" ∧ steps[0]!.op = .core (.const (.quant qSpec)) ∧
    steps[1]!.suffix = "" ∧ steps[1]!.op = .core (.dequantize plan.fmt) ∧
    steps[1]!.inputs = #[baseId] ∧
    steps[1]!.outputs = #[(baseId + 1, { shape := plan.outShape, dtype := .fp16 })]) ∧
  -- Fail-closed rejections
  (planDequantizeLinearWave6 #[{ name := "block_size", attrType := 2, i := 32 }] #[4, 4, 1, 1] onnxInt8 #[] 1 none).isOk = false ∧
  (planDequantizeLinearWave6 #[] #[] onnxInt8 #[] 1 none).isOk = false ∧
  (planDequantizeLinearWave6 #[] #[4, 4, 1, 1] 1 #[] 1 none).isOk = false ∧
  (planDequantizeLinearWave6 #[{ name := "axis", attrType := 2, i := 1 }] #[4, 4, 1, 1] onnxInt8 #[4] 4 none).isOk = false ∧
  (planDequantizeLinearWave6 #[{ name := "axis", attrType := 2, i := 0 }] #[4, 4, 1, 1] onnxInt8 #[3] 3 none).isOk = false ∧
  (planDequantizeLinearWave6 #[] #[4, 4, 1, 1] onnxInt8 #[] 1 (some (onnxUint8, #[], 1))).isOk = false ∧
  (planDequantizeLinearWave6 #[] #[4, 4, 1, 1] onnxInt8 #[] 1 (some (onnxInt8, #[4], 4))).isOk = false

/-- 9. `verifiedOnnxOpsWave6` has no duplicate opType names. -/
def S_verifiedOnnxOpsWave6_nodup : Prop :=
  verifiedOnnxOpsWave6.toList.Nodup

/-- 10. `verifiedOnnxOpsWave6` is strictly disjoint from Waves 1, 2, 3, and 4. -/
def S_verifiedOnnxOpsWave6_disjoint : Prop :=
  ∀ opType ∈ verifiedOnnxOpsWave6.toList,
    opType ∉ verifiedOnnxOps.toList ∧
    opType ∉ verifiedOnnxOpsWave2.toList ∧
    opType ∉ verifiedOnnxOpsWave3.toList ∧
    opType ∉ verifiedOnnxOpsWave4.toList

/-- 11. Completeness, mutual family disjointness, and per-op soundness across all 16 Wave 6 ops. -/
def S_verifiedOnnxOpsWave6_complete : Prop :=
  (∀ opType,
    (parseConvOp? opType).isSome ∨
    (parsePoolOp? opType).isSome ∨
    (parseLinearOp? opType).isSome ∨
    (parseNormOp? opType).isSome ∨
    isVerifiedGatherOp opType = true ∨
    isVerifiedDequantizeLinearOp opType = true →
    opType ∈ verifiedOnnxOpsWave6.toList) ∧
  (∀ opType ∈ verifiedOnnxOpsWave6.toList,
    ((if (parseConvOp? opType).isSome then 1 else 0) +
     (if (parsePoolOp? opType).isSome then 1 else 0) +
     (if (parseLinearOp? opType).isSome then 1 else 0) +
     (if (parseNormOp? opType).isSome then 1 else 0) +
     (if isVerifiedGatherOp opType then 1 else 0) +
     (if isVerifiedDequantizeLinearOp opType then 1 else 0)) = 1 ∧
    VerifiedOpWave6Proof opType)

/-- 12. Concrete non-vacuity across ALL 16 Wave 6 ops, wiring each planner directly into
        `evalCoreFp16Outputs` where applicable. Conjunctions involving runtime `Float`
        comparisons (`BatchNormalization`, `LayerNormalization`, `RMSNormalization`,
        `SimplifiedLayerNormalization`, `InstanceNormalization`, `GroupNormalization`) or
        `extractNeActOp?` (`rsqrt` LUT) state explicit finite/non-negative/`some` hypotheses
        because Lean's kernel treats `Float` arithmetic and LUT construction as opaque. -/
def S_wave6_nonvacuous : Prop :=
  let ty1 : TensorType := { shape := #[1, 2, 2, 2], dtype := .fp16 }
  let tyW1x1 : TensorType := { shape := #[2, 2, 1, 1], dtype := .fp16 }
  let ty2D : TensorType := { shape := #[1, 2], dtype := .fp16 }
  let vX : TensorVal UInt16 := { shape := [1, 2, 2, 2], data := fun i => if i.val % 2 == 0 then 0x3c00 else 0x4000 }
  let vW : TensorVal UInt16 := { shape := [2, 2, 1, 1], data := fun _ => 0x3c00 }
  let v2D : TensorVal UInt16 := { shape := [1, 2], data := fun _ => 0x3c00 }
  let env1 := Env.set Env.empty 0 vX
  let env2 := Env.set (Env.set Env.empty 0 vX) 1 vW
  let env2D := Env.set (Env.set Env.empty 0 v2D) 1 vW
  let envMM := Env.set (Env.set Env.empty 0 vX) 1 vX
  -- 1. Conv & ConvTranspose
  (∃ plan, planConvWave6 #[] #[1, 2, 2, 2] #[2, 2, 1, 1] none = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1, tyW1x1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }]
      { shape := plan.outShape, dtype := .fp16 }) env2).isSome = true) ∧
  (planConvTransposeWave6 #[{ name := "strides", attrType := 7, ints := #[2, 2] }] #[1, 2, 2, 2] #[2, 2, 2, 2] none true).isOk = true ∧
  -- 2. MaxPool, AveragePool, GlobalAveragePool, GlobalMaxPool
  (∃ plan, planLocalPoolWave6 .h17 .max #[{ name := "kernel_shape", attrType := 7, ints := #[2, 2] }] #[1, 2, 2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }]
      { shape := plan.outShape, dtype := .fp16 }) env1).isSome = true) ∧
  (∃ plan, planLocalPoolWave6 .h17 .avg #[{ name := "kernel_shape", attrType := 7, ints := #[2, 2] }] #[1, 2, 2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }]
      { shape := plan.outShape, dtype := .fp16 }) env1).isSome = true) ∧
  (∃ plan, planGlobalPoolWave6 false #[1, 2, 2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }]
      { shape := plan.outShape, dtype := .fp16 }) env1).isSome = true) ∧
  (∃ plan, planGlobalPoolWave6 true #[1, 2, 2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0] }]
      { shape := plan.outShape, dtype := .fp16 }) env1).isSome = true) ∧
  -- 3. Gemm & MatMul (static + dynamic)
  (∃ plan, planGemmWave6 #[] #[1, 2] #[2, 2] none = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty2D, tyW1x1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }]
      { shape := plan.outShape, dtype := .fp16 }) env2D).isSome = true) ∧
  (∃ plan, planStaticMatMulWave6 #[1, 2, 2, 2] #[2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1, tyW1x1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }]
      { shape := plan.outShape, dtype := .fp16 }) env2).isSome = true) ∧
  (∃ plan, planDynamicMatMulWave6 #[1, 2, 2, 2] #[1, 2, 2, 2] = .ok plan ∧
    (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[ty1, ty1]
      #[{ suffix := "", op := plan.coreOp, inputRefs := #[0, 1] }]
      { shape := plan.outShape, dtype := .fp16 }) envMM).isSome = true) ∧
  -- 4. Normalization (all 6 planners wired directly, with explicit Float/LUT kernel guards)
  (∀ eps, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    (planBatchNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 2, 2, 2] 5).isOk = true) ∧
  (∀ eps epsBits, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarWave2 eps "LayerNormalization epsilon" = .ok epsBits →
    (planLayerNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 2, 2, 2] 2 false).isOk = true) ∧
  (∀ eps epsBits, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarWave2 eps "RMSNormalization epsilon" = .ok epsBits →
    (planRmsNormWave6 false #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 2, 2, 2] #[2] #[true]).isOk = true) ∧
  (∀ eps epsBits, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarWave2 eps "SimplifiedLayerNormalization epsilon" = .ok epsBits →
    (planRmsNormWave6 true #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 2, 2, 2] #[2] #[true, true]).isOk = true) ∧
  (∀ eps epsBits rsqrtAct, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarWave2 eps "InstanceNormalization epsilon" = .ok epsBits →
    extractNeActOp? (.lut (.rsqrt 0.0)) = some rsqrtAct →
    ∃ plan, planInstanceNormWave6 #[{ name := "epsilon", attrType := 1, f := eps }] #[1, 2, 2, 2] #[2] #[2] = .ok plan ∧
      (evalCoreFp16Outputs (mkWave6SpatialNormGraph .h17 { shape := plan.outShape, dtype := .fp16 } plan.epsBits) env1).isSome = true) ∧
  (∀ eps epsBits, (eps.isNaN || eps.isInf || eps < 0.0) = false →
    validateFiniteFp16ScalarWave2 eps "GroupNormalization epsilon" = .ok epsBits →
    (planGroupNormWave6 #[{ name := "num_groups", attrType := 2, i := 2 },
      { name := "epsilon", attrType := 1, f := eps }] #[1, 4, 2, 2] #[4] #[4] true).isOk = true) ∧
  -- 5. Gather
  (∃ plan, planRuntimeGatherWave6 #[{ name := "axis", attrType := 2, i := 1 }] #[1, 2, 2, 2] #[2] #[1, 0] true = .ok plan ∧
    (evalCoreFp16Outputs (mkWave6GatherGraph .h17 ty1 plan.axis plan.runs.toList plan.normIdx.size) env1).isSome = true) ∧
  -- 6. DequantizeLinear
  (planDequantizeLinearWave6 #[] #[2, 2, 1, 1] onnxInt8 #[] 1 none).isOk = true

end Vane.Spec
