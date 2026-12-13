module

public import Vane.Frontend.VerifiedOpWave5
public import Vane.IR.Passes.Decompose
public import Vane.Spec.FrozenVerifiedOpWave3

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering — Wave 5 (`FrozenVerifiedOpWave5`)

Spec-owned frozen definitions and statement signatures for Phase 3 (`VerifiedOpWave5`, 16 ops):
1. Constant materialization (1): `Constant`
2. Shape-preserving & core view ops (5): `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`, `Transpose`
3. Slicing, concatenation & splitting (3): `Concat`, `Split`, `Slice`
4. Replication & spatial padding (3): `Expand`, `Tile`, `Pad`
5. Spatial layout & resampling (4): `DepthToSpace`, `SpaceToDepth`, `Resize`, `Upsample`

## Scope & Honest Framing (What Is Formally Proven vs. Outside Formal Proof Scope)

**Formally proven (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
1. **Constant extraction & fail-closed validation (`S_wave5_constant_sound`)**:
   Exact output-name and payload extraction across `value`, `value_float`, `value_int`,
   `value_floats`, and `value_ints`, plus fail-closed rejection of invalid output arity, empty
   output names, nodes carrying more than one value attribute (per ONNX spec), and missing value
   attributes.
2. **Shape, element-count conservation, and exact polymorphic CoreIR coordinate/data soundness
   for all `CoreViewLawful` semantics on `UInt16` (including `Vane.Spec.coreFp16Sem`)**:
   - `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze` (`S_wave5_view_reshape_family_sound`):
     exact element-count preservation (`shapeProd outShape = shapeProd inShape`), positivity
     preservation, output rank/batch invariants, and exact flat row-major data identity through
     `evalGraphOutputs` on the emitted CoreIR `reshape` graph;
   - `Transpose` (`S_wave5_transpose_sound`):
     `ValidPerm perm`, default reverse permutation, exact output shape `transposeShape`,
     element-count preservation, and independent coordinate bijection
     `y[perm(inCoords)] = x[inCoords]` through `evalGraphOutputs`;
   - `Concat` (`S_wave5_concat_sound`):
     exact output shape (sum along `axis`, matching non-concat dims), additive element-count
     conservation, and `evalConcat` / `concatLookup` coordinate soundness through
     `evalGraphOutputs` (note: `Concat` and `Slice` connect to `evalConcat`/`evalSlice` semantics,
     whereas `Transpose`, `Expand`, `Tile`, `Pad`, `DepthToSpace`, `SpaceToDepth`, and nearest
     `Resize` are proven against independent coordinate/bijection specifications);
   - `Split` (`S_wave5_split_sound`):
     exact positive partition sizes summing to `inShape[axis]`, additive element-count
     conservation across outputs, direct bridge to `Vane.IR.decomposeNode` /
     `Vane.IR.decomposeSplitSlicesAux` (`HighOp.split` decomposition path emitted by `Lower.lean`),
     `evalSlice` coordinate soundness (`y_i[coords] = x[coords + prefixSum_i * e_axis]`), and
     exact left-inverse round-trip `evalConcat axis ys = some x`;
   - `Slice` (`S_wave5_slice_sound`):
     `validSliceParams`, exact `sliceShape`, positivity, and `evalSlice` strided coordinate
     soundness `y[outCoords] = x[beg + outCoords * step]` through `evalGraphOutputs`;
   - `Expand` (`S_wave5_expand_sound`):
     NumPy right-aligned broadcasting rule at every axis, strict topological SSA scoping, and
     independent multi-step CoreIR (`reshape` lift + `concat` chain) coordinate soundness
     `y[outCoords] = x[broadcastCoord(inShape, outCoords)]`;
   - `Tile` (`S_wave5_tile_sound`):
     exact multiplicative output shape (`inShape[i] * reps[i]`) and element-count scaling, strict
     topological SSA scoping, and independent multi-step CoreIR (`concat` chain) periodic tiling
     coordinate soundness `y[outCoords] = x[outCoords % inShape]`;
   - `Pad` (`S_wave5_pad_sound`):
     exact 4D spatial output shape `[1, C, H + pT + pB, W + pL + pR]`, reflect bounds
     (`pT, pB < H`, `pL, pR < W`), finite-FP16 constant fill validation, strict topological SSA
     scoping, H-only reduction `pL = pR = 0 → lowerSpatialPadSteps ... = lowerAxis2PadSteps ...`,
     independent 1D axis-2 (`lowerAxis2PadSteps`) AND untiled 2D H+W (`lowerSpatialPadSteps`,
     `h1 ≤ 128 ∧ w1 ≤ 128`, `needsFinalCopyGuard = false`) CoreIR coordinate semantics for all 3
     modes (`constant`, `edge`, `reflect`) under `coreFp16Sem`, and exact finite-FP16 scalar
     constant-fill theorem `evalDagUnaryOp (.peChain (some 0) (some c) none) x = f16CanonZero c`;
   - `DepthToSpace` & `SpaceToDepth` (`S_wave5_depth_space_sound`):
     exact output shapes and element-count conservation, strict topological SSA scoping, and
     independent untiled CoreIR multi-step coordinate bijections for both `DepthToSpace` (`DCR`
     and `CRD`) and `SpaceToDepth`;
   - `Resize` & `Upsample` (`S_wave5_resize_upsample_sound`):
     exact output shape `[1, C, H * sh, W * sw]` and element-count scaling, strict topological
     SSA scoping, independent untiled CoreIR nearest-neighbor pixel-duplication theorem
     `y[ch, yOut, xOut] = x[ch, yOut / sh, xOut / sw]`, and exact dyadic partition-of-unity
     invariant (weights non-negative and summing to `16/16 = 1`) for `bilinear2xPhaseSixteenths`;
   - Registry integrity & unconditional concrete tensor-level non-vacuity across all 16 ops
     (`S_verifiedOnnxOpsWave5_nodup`, `S_verifiedOnnxOpsWave5_disjoint`,
     `S_verifiedOnnxOpsWave5_complete`, `S_wave5_nonvacuous`).
3. **Fail-closed attribute/shape validation soundness**:
   Proven on concrete counterexamples for every Wave 5 family (invalid permutation, mismatched
   element count, `allowzero=1` with `0`, multiple `-1`, duplicate/out-of-bounds/non-unit axes,
   unsupported pad or resize modes, non-divisible blocksize for `DepthToSpace`/`SpaceToDepth`,
   incompatible broadcast shapes, negative/zero repeats or steps, invalid reflect bounds, etc.),
   plus universal rejection of `Constant` nodes carrying more than one value attribute.

**Explicitly outside the formal CoreIR coordinate proofs (covered by unit and parity tests in
`Test/VerifiedOpWave5.lean` and `Test/PadResizeE2E.lean`):**
- Tiled W-axis/H-axis padding (`h1 > 128 || w1 > 128`) and `.lut .copy` guards
  (`needsFinalCopyGuard = true`) in `Pad`, as well as large-tensor (`> 128` spatial or `> 16384`
  channel-spatial) 64B-aligned T-mode tiled branches of `DepthToSpace`, `SpaceToDepth`, and
  nearest `Resize` (shape/validation invariants are proven unconditionally; multi-step coordinate
  bijections are proven for the untiled CoreIR pipelines);
- The bilinear 2× lowering builder (`lowerBilinearResize2xSteps`: edge pad, per-phase conv
  weights, concat, DCR `DepthToSpace`) and its depthwise convolution arithmetic are outside the
  formal CoreIR soundness proofs (only `planResizeOp` shape planning and `bilinear2xPhaseSixteenths`
  dyadic partition-of-unity `= 16` are formally proven; hardware execution uses NE convolution with
  Q15.16 fixed-point accumulation (`Vane/Spec/Machine.lean`));
- Virtual 5D GQA `Unsqueeze -> Expand -> Reshape` multi-node alias tracking (`planGqa5DReshape`,
  `planExpandVirt5D`, `lowerGqa5DReshapeSteps`) and SafeTensors override checks inside
  `decodeOnnxToHighGraph` (covered by unit and parity tests).

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.Float16
open Vane.TaskStream
open Vane.IR
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5

-- ============================================================================
-- 1. Wave 5 CoreIR Graph Builders & Independent Coordinate Specifications
-- ============================================================================

/-- Canonical single-input multi-step CoreIR sub-DAG graph built from a `TypedCoreStep` sequence
    on input `%0` (`inTy`). Step `k` (`0 ≤ k < steps.size`) reads from `steps[k].inputRefs`
    (`0` = input `%0`, `j + 1` = output of step `j` with `j < k`) and binds output `%(k + 1)`
    with type `steps[k].outTy`. Output is `%steps.size` (`%0` when `steps` is empty). -/
def mkWave5CoreGraph (target : Target) (inTy : TensorType) (steps : Array TypedCoreStep) :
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

/-- Canonical multi-input single-node CoreIR `concat` graph. -/
def mkWave5ConcatGraph (target : Target) (inTys : Array TensorType) (axis : Nat)
    (outTy : TensorType) : SSAGraph CoreOp where
  target := target
  inputs := Array.ofFn (n := inTys.size) fun i => (i.val, s!"x{i.val}", inTys[i.val])
  nodes := #[{
    name := "op"
    op := .concat axis
    inputs := Array.ofFn (n := inTys.size) fun i => i.val
    outputs := #[(inTys.size, outTy)]
  }]
  outputs := #[inTys.size]

/-- Prefix sums of a list of split sizes (`prefixSumsAux [s0, s1, ...] off = [off, off+s0, ...]`). -/
def prefixSumsAux : List Nat → Nat → List Nat
  | [], _ => []
  | s :: rest, off => off :: prefixSumsAux rest (off + s)

/-- Canonical CoreIR slice-decomposition graph for `HighOp.split axis sizes`:
    emits `sizes.size` parallel `CoreOp.slice` nodes covering contiguous ranges
    `[prefixSum_i, prefixSum_i + sizes[i])` along `axis` with step `1`. -/
def mkWave5SplitSliceGraph (target : Target) (inTy : TensorType) (axis : Nat)
    (sizes : Array Nat) : SSAGraph CoreOp :=
  let rank := inTy.shape.size
  let offs := (prefixSumsAux sizes.toList 0).toArray
  {
    target := target
    inputs := #[(0, "x", inTy)]
    nodes := Array.ofFn (n := sizes.size) fun k =>
      let off := offs.getD k.val 0
      let sz := sizes[k.val]
      let beg := (Array.replicate rank 0).set! axis off
      let en := inTy.shape.set! axis (off + sz)
      let st := Array.replicate rank 1
      let oTy : TensorType := { shape := inTy.shape.set! axis sz, dtype := inTy.dtype }
      {
        name := s!"split_{k.val}"
        op := .slice beg en st
        inputs := #[0]
        outputs := #[(k.val + 1, oTy)]
      }
    outputs := Array.ofFn (n := sizes.size) fun k => k.val + 1
  }

/-- Coordinate validity predicate: `coords` has the same length as `shape` and each component is
    strictly below the corresponding shape dimension. -/
def ValidCoords (shape coords : List Nat) : Prop :=
  coords.length = shape.length ∧
  ∀ i, i < shape.length → coords.getD i 0 < shape.getD i 0

/-- Independent coordinate lookup helper for a `TensorVal α` at `coords` (returning `some` iff
    `flatIndex shape coords < shapeProd shape`). -/
def tensorAtCoords? {α : Type} (t : TensorVal α) (coords : List Nat) : Option α :=
  let fIdx := flatIndex t.shape coords
  if hlt : fIdx < shapeProd t.shape then some (t.data ⟨fIdx, hlt⟩) else none

/-- Independent NumPy right-aligned broadcast coordinate map from output `outCoords` to input
    shape `inShape` (assuming `inShape.length ≤ outCoords.length`). -/
def broadcastSrcCoords (inShape outCoords : List Nat) : List Nat :=
  let offset := outCoords.length - inShape.length
  (List.range inShape.length).map fun j =>
    let d := inShape.getD j 0
    if d == 1 then 0 else outCoords.getD (offset + j) 0

/-- Independent periodic tiling coordinate map: `inCoords[i] = outCoords[i] % inShape[i]`. -/
def tileSrcCoords (inShape outCoords : List Nat) : List Nat :=
  (List.range inShape.length).map fun i =>
    outCoords.getD i 0 % inShape.getD i 0

/-- Topological SSA scoping predicate for a 1-input `TypedCoreStep` sequence:
    every `inputRefs` entry at step `k` strictly precedes output `k + 1`. -/
def Wave5StepsScoped (steps : Array TypedCoreStep) : Prop :=
  ∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < 1 + k

/-- Independent 1D axis-2 padding output element specification for a 4D `[1, C, D, W]` FP16 tensor
    padded by `(pBefore, pAfter)` under `mode ∈ {.constant, .edge, .reflect}`. -/
def padAxis2SpecElem (x : TensorVal UInt16) (d pBefore : Nat) (mode : PadMode)
    (constValBits : UInt16) (ch row col : Nat) : Option UInt16 :=
  if row < pBefore then
    match mode with
    | .constant =>
      (tensorAtCoords? x [0, ch, 0, col]).map fun x0 =>
        evalDagUnaryOp (.peChain (some f16PosZero) (some constValBits) none) x0
    | .edge => tensorAtCoords? x [0, ch, 0, col]
    | .reflect => tensorAtCoords? x [0, ch, pBefore - row, col]
  else if row < pBefore + d then
    tensorAtCoords? x [0, ch, row - pBefore, col]
  else
    match mode with
    | .constant =>
      (tensorAtCoords? x [0, ch, 0, col]).map fun x0 =>
        evalDagUnaryOp (.peChain (some f16PosZero) (some constValBits) none) x0
    | .edge => tensorAtCoords? x [0, ch, d - 1, col]
    | .reflect => tensorAtCoords? x [0, ch, d - 2 - (row - (pBefore + d)), col]

/-- Independent 2D spatial padding output element specification for a 4D `[1, C, H, W]` FP16 tensor
    padded by `(pT, pL, pB, pR)` under `mode ∈ {.constant, .edge, .reflect}`. -/
def padSpatial2DSpecElem (x : TensorVal UInt16) (h w pT pL : Nat) (mode : PadMode)
    (constValBits : UInt16) (ch row col : Nat) : Option UInt16 :=
  match mode with
  | .constant =>
    if pT ≤ row ∧ row < pT + h ∧ pL ≤ col ∧ col < pL + w then
      tensorAtCoords? x [0, ch, row - pT, col - pL]
    else
      some (evalDagUnaryOp (.peChain (some f16PosZero) (some constValBits) none) f16PosZero)
  | .edge =>
    let srcRow := if row < pT then 0 else if row < pT + h then row - pT else h - 1
    let srcCol := if col < pL then 0 else if col < pL + w then col - pL else w - 1
    tensorAtCoords? x [0, ch, srcRow, srcCol]
  | .reflect =>
    let srcRow := if row < pT then pT - row else if row < pT + h then row - pT else h - 2 - (row - (pT + h))
    let srcCol := if col < pL then pL - col else if col < pL + w then col - pL else w - 2 - (col - (pL + w))
    tensorAtCoords? x [0, ch, srcRow, srcCol]

-- ============================================================================
-- 2. Proof-Carrying Per-Op Wave 5 Certificate
-- ============================================================================

/-- Unified proof-carrying soundness certificate witnessing that `opType` belongs to one of the
    Wave 5 verified lowering families with a kernel-checked structural & semantic proof. -/
inductive VerifiedOpWave5Proof (opType : String) : Prop where
  | constant
      (hIs : isVerifiedConstantOp opType = true)
      (hExtract : ∀ attrs outputs nodeName outName payload,
        extractVerifiedConstant? opType attrs outputs nodeName = .ok (some (outName, payload)) →
        outputs.size = 1 ∧ outName = outputs[0]! ∧ !outName.isEmpty)
  | viewCore (k : ViewCoreOpKind)
      (hParse : parseViewCoreOp? opType = some k)
      (hShapeSound :
        match k with
        | .reshape =>
          ∀ inDims raw allowZero outShape,
            inDims.all (· > 0) = true →
            planReshapeShape inDims raw allowZero = .ok outShape →
            shapeProd outShape.toList = shapeProd inDims.toList ∧ outShape.all (· > 0) = true
        | .flatten =>
          ∀ inDims ax0 outShape,
            inDims.all (· > 0) = true →
            planFlattenShape inDims ax0 = .ok outShape →
            shapeProd outShape.toList = shapeProd inDims.toList ∧ outShape.all (· > 0) = true
        | .squeeze =>
          ∀ inDims rawAxes outShape,
            inDims.all (· > 0) = true →
            planSqueezeShape inDims rawAxes = .ok outShape →
            shapeProd outShape.toList = shapeProd inDims.toList ∧ outShape.all (· > 0) = true
        | .unsqueeze =>
          ∀ inDims rawAxes plan,
            inDims.all (· > 0) = true →
            planUnsqueezeShape inDims rawAxes = .ok plan →
            shapeProd plan.outShape.toList = shapeProd inDims.toList ∧ plan.outShape.all (· > 0) = true
        | .transpose =>
          ∀ inDims permAttr? perm outShape,
            inDims.all (· > 0) = true →
            planTransposeOp inDims permAttr? = .ok (perm, outShape) →
            ValidPerm perm ∧ outShape.toList = transposeShape inDims.toList perm ∧
            shapeProd outShape.toList = shapeProd inDims.toList)
  | partition (k : PartitionOpKind)
      (hParse : parsePartitionOp? opType = some k)
      (hPartSound :
        match k with
        | .concat =>
          ∀ inShapes axisAttr? axis outShape,
            inShapes.all (fun s => s.all (· > 0)) = true →
            planConcatOp inShapes axisAttr? = .ok (axis, outShape) →
            inShapes.size ≥ 2 ∧ axis < outShape.size ∧
            shapeProd outShape.toList = inShapes.toList.foldl (fun acc s => acc + shapeProd s.toList) 0
        | .split =>
          ∀ inShape axisAttr numOutAttr? explicitSizes? numOutputs axis sizes outShapes,
            inShape.all (· > 0) = true →
            planSplitOp inShape axisAttr numOutAttr? explicitSizes? numOutputs = .ok (axis, sizes, outShapes) →
            sizes.size = numOutputs ∧ outShapes.size = numOutputs ∧
            sizes.foldl (· + ·) 0 = inShape.getD axis 0 ∧
            outShapes.toList.foldl (fun acc s => acc + shapeProd s.toList) 0 = shapeProd inShape.toList
        | .slice =>
          ∀ inShape starts ends axes0 steps0 beg en st outShape,
            inShape.all (· > 0) = true →
            planSliceOp inShape starts ends axes0 steps0 = .ok (beg, en, st, outShape) →
            validSliceParams inShape.toList beg en st = true ∧
            outShape.toList = sliceShape inShape.toList beg en st ∧
            outShape.all (· > 0) = true)
  | repPad (k : RepPadOpKind)
      (hParse : parseRepPadOp? opType = some k)
      (hRepPadSound :
        match k with
        | .expand =>
          ∀ inShape rawTarget plan,
            inShape.all (· > 0) = true →
            planExpandOp inShape rawTarget = .ok plan →
            plan.outShape.all (· > 0) = true ∧
            Wave5StepsScoped (lowerExpandSteps .fp16 plan)
        | .tile =>
          ∀ inShape rawReps plan,
            inShape.all (· > 0) = true →
            planTileOp inShape rawReps = .ok plan →
            shapeProd plan.outShape.toList = shapeProd inShape.toList * shapeProd plan.reps.toList ∧
            Wave5StepsScoped (lowerTileSteps .fp16 plan)
        | .pad =>
          ∀ inShape modeStr rawPads rawAxes? constVal plan,
            planPadOp inShape modeStr rawPads rawAxes? constVal = .ok plan →
            plan.outShape = #[1, plan.c, plan.h + plan.pT + plan.pB, plan.w + plan.pL + plan.pR] ∧
            (plan.mode = .reflect → plan.pT < plan.h ∧ plan.pB < plan.h ∧ plan.pL < plan.w ∧ plan.pR < plan.w) ∧
            Wave5StepsScoped (lowerAxis2PadSteps .fp16 plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits))
  | spatialLayout (k : SpatialLayoutOpKind)
      (hParse : parseSpatialLayoutOp? opType = some k)
      (hLayoutSound :
        match k with
        | .depthToSpace =>
          ∀ inShape bs? modeStr plan,
            planDepthToSpaceOp inShape bs? modeStr = .ok plan →
            plan.outShape = #[1, plan.c / (plan.b * plan.b), plan.h * plan.b, plan.w * plan.b] ∧
            shapeProd plan.outShape.toList = shapeProd inShape.toList
        | .spaceToDepth =>
          ∀ inShape bs? plan,
            planSpaceToDepthOp inShape bs? = .ok plan →
            plan.outShape = #[1, plan.b * plan.b * plan.c, plan.h / plan.b, plan.w / plan.b] ∧
            shapeProd plan.outShape.toList = shapeProd inShape.toList
        | .resize =>
          ∀ inShape attrs hasRoi scales? sizes? plan,
            planResizeOp false inShape attrs hasRoi scales? sizes? = .ok plan →
            plan.outShape = #[1, plan.c, plan.h * plan.sh, plan.w * plan.sw] ∧
            shapeProd plan.outShape.toList = shapeProd inShape.toList * (plan.sh * plan.sw)
        | .upsample =>
          ∀ inShape attrs hasRoi scales? sizes? plan,
            planResizeOp true inShape attrs hasRoi scales? sizes? = .ok plan →
            plan.outShape = #[1, plan.c, plan.h * plan.sh, plan.w * plan.sw] ∧
            shapeProd plan.outShape.toList = shapeProd inShape.toList * (plan.sh * plan.sw))

-- ============================================================================
-- 3. Frozen Top-Level Wave 5 Theorem Specifications (15 Pinned Specs)
-- ============================================================================

/-- 1. `Constant`: exact output-name and `value` / `value_*` attribute extraction (including
       unnamed `OnnxTensor` backfill to `outName`), plus fail-closed rejection of
       missing/empty/extra outputs, multiple value attributes, and missing value attributes. -/
def S_wave5_constant_sound : Prop :=
  (∀ attrs outputs nodeName outName payload,
    extractVerifiedConstant? "Constant" attrs outputs nodeName = .ok (some (outName, payload)) →
    outputs.size = 1 ∧ outName = outputs[0]! ∧ !outName.isEmpty) ∧
  (∀ attrs outputs nodeName,
    countConstantValueAttrs attrs > 1 →
    (extractVerifiedConstant? "Constant" attrs outputs nodeName).isOk = false) ∧
  (∀ (nd : OnnxNode) (t : OnnxTensor) (dims : Array Nat),
    nd.outputs.size = 1 →
    !nd.outputs[0]!.isEmpty →
    countConstantValueAttrs nd.attributes = 1 →
    nd.attrTensor? "value" = some t →
    let outName := nd.outputs[0]!
    let tNamed := if t.name.isEmpty then { t with name := outName } else t
    tNamed.dimsToNat = .ok dims →
    extractVerifiedConstant? "Constant" nd.attributes nd.outputs nd.name =
      .ok (some (outName, .onnxTensor tNamed dims)) ∧
    tNamed.name = (if t.name.isEmpty then outName else t.name)) ∧
  (∀ v outName nodeName, !outName.isEmpty →
    extractVerifiedConstant? "Constant" #[{ name := "value_float", attrType := 1, f := v }] #[outName] nodeName =
      .ok (some (outName, .inlineF64 #[] #[v]))) ∧
  (∀ v outName nodeName, !outName.isEmpty →
    extractVerifiedConstant? "Constant" #[{ name := "value_int", attrType := 2, i := v }] #[outName] nodeName =
      .ok (some (outName, .inlineI64 #[] #[v]))) ∧
  (∀ fs outName nodeName, !outName.isEmpty →
    extractVerifiedConstant? "Constant" #[{ name := "value_floats", attrType := 6, floats := fs }] #[outName] nodeName =
      .ok (some (outName, .inlineF64 #[fs.size] fs))) ∧
  (∀ is outName nodeName, !outName.isEmpty →
    extractVerifiedConstant? "Constant" #[{ name := "value_ints", attrType := 7, ints := is }] #[outName] nodeName =
      .ok (some (outName, .inlineI64 #[is.size] is))) ∧
  (extractVerifiedConstant? "Constant" #[] #[] "c0").isOk = false ∧
  (extractVerifiedConstant? "Constant" #[] #[""] "c0").isOk = false ∧
  (extractVerifiedConstant? "Constant" #[] #["a", "b"] "c0").isOk = false ∧
  (extractVerifiedConstant? "Constant" #[] #["y"] "c0").isOk = false ∧
  (extractVerifiedConstant? "Constant"
    #[{ name := "value_float", attrType := 1, f := 1.0 }, { name := "value_int", attrType := 2, i := 2 }]
    #["y"] "c0").isOk = false

/-- 2. Reshape-family ops (`Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`):
       exact element-count preservation, input-to-output shape parameter tying, positivity
       preservation, exact CoreIR flat row-major data identity across every `CoreViewLawful`
       semantics on `UInt16`, and fail-closed rejections. -/
def S_wave5_view_reshape_family_sound : Prop :=
  -- Reshape
  (∀ (inDims : Array Nat) (raw : Array Int) (allowZero : Bool) (outShape : Array Nat),
    inDims.all (· > 0) = true →
    planReshapeShape inDims raw allowZero = .ok outShape →
    outShape.size = raw.size ∧
    (∀ i (hi : i < raw.size),
      (raw[i] > 0 → outShape.getD i 0 = raw[i].toNat) ∧
      (raw[i] = 0 → !allowZero = true → i < inDims.size ∧ outShape.getD i 0 = inDims.getD i 0)) ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true ∧
    (outShape.size = 2 ∨ outShape.size = 3 ∨ outShape.size = 4) ∧
    ((outShape.size = 2 ∨ outShape.size = 4) → outShape[0]! = 1) ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inDims.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inDims, dtype := .fp16 }
            #[{ suffix := "", op := .reshape outShape, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (idx : Fin (shapeProd y.shape)), ∃ hlt : idx.val < shapeProd x.shape, y.data idx = x.data ⟨idx.val, hlt⟩) ∧
  -- Flatten
  (∀ (inDims : Array Nat) (ax0 : Int) (outShape : Array Nat),
    inDims.all (· > 0) = true →
    planFlattenShape inDims ax0 = .ok outShape →
    let axInt := if ax0 < 0 then ax0 + (inDims.size : Int) else ax0
    0 ≤ axInt ∧ axInt ≤ (inDims.size : Int) ∧
    shapeProd (inDims.toList.take axInt.toNat) = 1 ∧
    outShape = #[1, shapeProd (inDims.toList.drop axInt.toNat)] ∧
    outShape.size = 2 ∧ outShape[0]! = 1 ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inDims.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inDims, dtype := .fp16 }
            #[{ suffix := "", op := .reshape outShape, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (idx : Fin (shapeProd y.shape)), ∃ hlt : idx.val < shapeProd x.shape, y.data idx = x.data ⟨idx.val, hlt⟩) ∧
  -- Squeeze
  (∀ (inDims : Array Nat) (rawAxes : Array Int) (outShape : Array Nat),
    inDims.all (· > 0) = true →
    planSqueezeShape inDims rawAxes = .ok outShape →
    (rawAxes.isEmpty = true → outShape.toList = inDims.toList.filter (· != 1)) ∧
    (rawAxes.isEmpty = false →
      outShape.size + rawAxes.size = inDims.size ∧
      ∀ a0 ∈ rawAxes.toList,
        let aInt := if a0 < 0 then a0 + (inDims.size : Int) else a0
        0 ≤ aInt ∧ aInt < (inDims.size : Int) ∧ inDims.getD aInt.toNat 0 = 1) ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true ∧
    outShape.size ≤ inDims.size ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inDims.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inDims, dtype := .fp16 }
            #[{ suffix := "", op := .reshape outShape, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (idx : Fin (shapeProd y.shape)), ∃ hlt : idx.val < shapeProd x.shape, y.data idx = x.data ⟨idx.val, hlt⟩) ∧
  -- Unsqueeze
  (∀ (inDims : Array Nat) (rawAxes : Array Int) (plan : UnsqueezePlan),
    inDims.all (· > 0) = true →
    planUnsqueezeShape inDims rawAxes = .ok plan →
    (∀ a0 ∈ rawAxes.toList,
      let outR := inDims.size + rawAxes.size
      let aInt := if a0 < 0 then a0 + (outR : Int) else a0
      0 ≤ aInt ∧ aInt < (outR : Int) ∧ plan.outShape.getD aInt.toNat 0 = 1) ∧
    shapeProd plan.outShape.toList = shapeProd inDims.toList ∧
    plan.outShape.size = inDims.size + rawAxes.size ∧
    plan.outShape.all (· > 0) = true ∧
    ∀ outShape, plan = .reshape outShape →
      ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
        ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
          x.shape = inDims.toList → env 0 = some x →
          ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inDims, dtype := .fp16 }
              #[{ suffix := "", op := .reshape outShape, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
            y.shape = outShape.toList ∧
            ∀ (idx : Fin (shapeProd y.shape)), ∃ hlt : idx.val < shapeProd x.shape, y.data idx = x.data ⟨idx.val, hlt⟩) ∧
  -- Fail-closed rejections across Reshape, Flatten, Squeeze, Unsqueeze
  (planReshapeShape #[1, 2, 2, 2] #[] false).isOk = false ∧
  (planReshapeShape #[1, 2, 2, 2] #[1, -1, -1] false).isOk = false ∧
  (planReshapeShape #[1, 2, 2, 2] #[1, 0, 4] true).isOk = false ∧
  (planReshapeShape #[1, 2, 2, 2] #[1, 3, 3] false).isOk = false ∧
  (planReshapeShape #[1, 2, 2, 2] #[2, 4] false).isOk = false ∧
  (planFlattenShape #[1, 2, 2, 2] 5).isOk = false ∧
  (planFlattenShape #[2, 2, 2] 1).isOk = false ∧
  (planSqueezeShape #[1, 1, 2, 2] #[1, 1]).isOk = false ∧
  (planSqueezeShape #[1, 2, 2, 2] #[1]).isOk = false ∧
  (planUnsqueezeShape #[1, 2, 2] #[0, 0]).isOk = false ∧
  (planUnsqueezeShape #[1, 2, 2, 2] #[0, 1]).isOk = false

/-- 3. `Transpose`: `ValidPerm`, default reverse perm, exact `transposeShape`, element-count
       preservation, independent coordinate bijection `y[perm(inCoords)] = x[inCoords]` across
       every `CoreViewLawful` semantics on `UInt16`, and fail-closed rejections. -/
def S_wave5_transpose_sound : Prop :=
  (∀ (inShape : Array Nat) (permAttr? : Option (Array Int)) (perm outShape : Array Nat),
    inShape.all (· > 0) = true →
    planTransposeOp inShape permAttr? = .ok (perm, outShape) →
    ValidPerm perm ∧ perm.size = inShape.size ∧
    outShape.toList = transposeShape inShape.toList perm ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape.toList = shapeProd inShape.toList ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inShape.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
            #[{ suffix := "", op := .transpose perm, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (inCoords : List Nat), ValidCoords inShape.toList inCoords →
            let outCoords := perm.toList.map fun a => inCoords.getD a 0
            tensorAtCoords? y outCoords = tensorAtCoords? x inCoords) ∧
  -- Default perm is reverse [rank - 1, ..., 0]
  (∀ (inShape : Array Nat) (perm outShape : Array Nat),
    planTransposeOp inShape none = .ok (perm, outShape) →
    perm = Array.ofFn (n := inShape.size) fun i => inShape.size - 1 - i.val) ∧
  -- Fail-closed rejections
  (planTransposeOp #[1, 2, 3, 4] (some #[0, 1, 2])).isOk = false ∧
  (planTransposeOp #[1, 2, 3, 4] (some #[0, 1, 1, 3])).isOk = false ∧
  (planTransposeOp #[1, 2, 3, 4] (some #[0, 1, 2, 4])).isOk = false ∧
  (planTransposeOp #[1, 2, 3, 4] (some #[-1, 1, 2, 3])).isOk = false

/-- 4. `Concat`: exact axis normalization, additive element-count conservation, `evalConcat` /
       `concatLookup` coordinate semantics across every `CoreViewLawful` semantics on `UInt16`,
       and fail-closed rejections (including 3D mismatched `(H,M)` and unsupported 3D axis). -/
def S_wave5_concat_sound : Prop :=
  (∀ (inShapes : Array (Array Nat)) (axisAttr? : Option Int) (axis : Nat) (outShape : Array Nat),
    inShapes.all (fun s => s.all (· > 0)) = true →
    planConcatOp inShapes axisAttr? = .ok (axis, outShape) →
    inShapes.size ≥ 2 ∧ axis < outShape.size ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape.toList = inShapes.toList.foldl (fun acc s => acc + shapeProd s.toList) 0 ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (ts : Array (TensorVal UInt16)) (env : Env UInt16),
        ts.size = inShapes.size →
        (∀ i (hi : i < ts.size), ts[i].shape = (inShapes.getD i #[]).toList ∧ env i = some ts[i]) →
        let inTys := inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType)
        ∃ y, evalGraphOutputs sem (mkWave5ConcatGraph target inTys axis { shape := outShape, dtype := .fp16 }) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (outCoords : List Nat), ValidCoords outShape.toList outCoords →
            ∃ srcT localAx,
              concatLookup axis ts.toList (outCoords.getD axis 0) = some (srcT, localAx) ∧
              let inCoords := (List.range outShape.size).map fun i =>
                if i == axis then localAx else outCoords.getD i 0
              tensorAtCoords? y outCoords = tensorAtCoords? srcT inCoords) ∧
  -- Fail-closed rejections
  (planConcatOp #[#[1, 2, 2, 2]] (some 1)).isOk = false ∧
  (planConcatOp #[#[1, 2, 2, 2], #[1, 2, 2, 2]] none).isOk = false ∧
  (planConcatOp #[#[1, 2, 2, 2], #[1, 2, 2]] (some 1)).isOk = false ∧
  (planConcatOp #[#[1, 2, 2, 2], #[1, 2, 3, 2]] (some 1)).isOk = false ∧
  (planConcatOp #[#[2, 4, 8], #[2, 4, 8]] (some 1)).isOk = false ∧
  (planConcatOp #[#[2, 6, 8], #[3, 4, 8]] (some 2)).isOk = false

/-- 5. `Split`: exact positive partition sizes summing to `inShape[axis]`, element-count
       conservation, direct bridge to `Vane.IR.decomposeNode` / `decomposeSplitSlicesAux`
       (`HighOp.split` lowering path), `evalSlice` coordinate soundness AND exact left-inverse
       round-trip `evalConcat axis ys = some x`, plus fail-closed rejections. -/
def S_wave5_split_sound : Prop :=
  (∀ (inShape : Array Nat) (axisAttr : Int) (numOutAttr? : Option Int)
      (explicitSizes? : Option (Array Int)) (numOutputs axis : Nat)
      (sizes : Array Nat) (outShapes : Array (Array Nat)),
    inShape.all (· > 0) = true →
    planSplitOp inShape axisAttr numOutAttr? explicitSizes? numOutputs = .ok (axis, sizes, outShapes) →
    numOutputs ≥ 1 ∧ sizes.size = numOutputs ∧ outShapes.size = numOutputs ∧
    axis < inShape.size ∧
    sizes.all (· > 0) = true ∧
    sizes.foldl (· + ·) 0 = inShape.getD axis 0 ∧
    outShapes.toList.foldl (fun acc s => acc + shapeProd s.toList) 0 = shapeProd inShape.toList ∧
    (∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inShape.toList → env 0 = some x →
        ∃ ys, evalGraphOutputs sem (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } axis sizes) env = some ys ∧
          ys.length = numOutputs ∧
          (∀ k (hk : k < ys.length),
            let y := ys[k]
            let off := (prefixSumsAux sizes.toList 0).getD k 0
            y.shape = (outShapes.getD k #[]).toList ∧
            ∀ (coords : List Nat), ValidCoords y.shape coords →
              let inCoords := (List.range inShape.size).map fun i =>
                if i == axis then off + coords.getD i 0 else coords.getD i 0
              tensorAtCoords? y coords = tensorAtCoords? x inCoords) ∧
          evalConcat axis ys = some x) ∧
    (∀ (target : Target) (nodeName : String),
      let inTy : TensorType := { shape := inShape, dtype := .fp16 }
      let spOuts : Array (ValueId × TensorType) :=
        Array.ofFn (n := sizes.size) fun k => (k.val + 1, { shape := outShapes.getD k.val #[], dtype := .fp16 })
      let decompNodes := decomposeSplitSlicesAux nodeName 0 inShape axis sizes spOuts 0 0 #[]
      let specNodes := (mkWave5SplitSliceGraph target inTy axis sizes).nodes
      decompNodes.size = specNodes.size ∧
      (∀ k, k < sizes.size →
        ∃ d s, decompNodes[k]? = some d ∧ specNodes[k]? = some s ∧
          d.op = s.op ∧ d.inputs = s.inputs ∧ d.outputs = s.outputs) ∧
      let st0 : DecomposeState := { outNodes := #[], aliases := #[], nextId := sizes.size + 1, elidedCount := 0 }
      let spNode : IRNode HighOp := { name := nodeName, op := .split axis sizes, inputs := #[0], outputs := spOuts }
      (numOutputs ≥ 2 →
        decomposeNode #[(0, "x", inTy)] true st0 spNode =
          .ok { outNodes := decompNodes, aliases := #[], nextId := sizes.size + 1, elidedCount := 0 } ∧
        ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
          ∀ (x : TensorVal UInt16) (env : Env UInt16),
            x.shape = inShape.toList → env 0 = some x →
            let decompGraph : SSAGraph CoreOp := {
              target := target, inputs := #[(0, "x", inTy)], nodes := decompNodes,
              outputs := Array.ofFn (n := sizes.size) fun k => k.val + 1
            }
            evalGraphOutputs sem decompGraph env =
              evalGraphOutputs sem (mkWave5SplitSliceGraph target inTy axis sizes) env) ∧
      (numOutputs = 1 →
        decomposeNode #[(0, "x", inTy)] true st0 spNode =
          .ok { outNodes := #[], aliases := #[(1, 0)], nextId := 2, elidedCount := 1 }))) ∧
  -- Fail-closed rejections
  (planSplitOp #[1, 4, 2, 2] 1 none none 0).isOk = false ∧
  (planSplitOp #[1, 4, 2, 2] 1 none (some #[2, 0, 2]) 3).isOk = false ∧
  (planSplitOp #[1, 4, 2, 2] 1 none (some #[2, 3]) 2).isOk = false ∧
  (planSplitOp #[1, 4, 2, 2] 1 (some 3) none 2).isOk = false ∧
  (planSplitOp #[1, 4, 2, 2] 0 none none 2).isOk = false ∧
  (planSplitOp #[2, 4, 8] 1 none none 2).isOk = false

/-- 6. `Slice`: `validSliceParams`, exact `sliceShape`, positivity, exact parameter tying of
       `(beg, en, st)` to `(starts, ends, axes0, steps0)` via `clampSliceBound` (with untouched
       axes fixed at `(0, inShape[a], 1)`), `evalSlice` strided coordinate soundness
       `y[outCoords] = x[beg + outCoords * step]` across every `CoreViewLawful` semantics on
       `UInt16`, and fail-closed rejections. -/
def S_wave5_slice_sound : Prop :=
  (∀ (inShape : Array Nat) (starts ends axes0 steps0 : Array Int) (beg en st outShape : Array Nat),
    inShape.all (· > 0) = true →
    planSliceOp inShape starts ends axes0 steps0 = .ok (beg, en, st, outShape) →
    let axes := if axes0.isEmpty then Array.ofFn (n := starts.size) (fun i => (i.val : Int)) else axes0
    let steps := if steps0.isEmpty then Array.replicate starts.size (1 : Int) else steps0
    starts.size = ends.size ∧ starts.size > 0 ∧ axes.size = starts.size ∧ steps.size = starts.size ∧
    (∀ j (hj : j < starts.size),
      let axRaw := axes[j]!
      let axInt := if axRaw < 0 then axRaw + (inShape.size : Int) else axRaw
      0 ≤ axInt ∧ axInt < (inShape.size : Int) ∧ steps[j]! > 0 ∧
      let a := axInt.toNat
      beg.getD a 0 = clampSliceBound starts[j]! (inShape.getD a 0) ∧
      en.getD a 0 = clampSliceBound ends[j]! (inShape.getD a 0) ∧
      st.getD a 0 = steps[j]!.toNat ∧
      beg.getD a 0 < en.getD a 0) ∧
    (∀ a (ha : a < inShape.size),
      (∀ j (hj : j < starts.size),
        let axRaw := axes[j]!
        let axInt := if axRaw < 0 then axRaw + (inShape.size : Int) else axRaw
        axInt.toNat ≠ a) →
      beg.getD a 0 = 0 ∧ en.getD a 0 = inShape[a] ∧ st.getD a 0 = 1) ∧
    validSliceParams inShape.toList beg en st = true ∧
    outShape.toList = sliceShape inShape.toList beg en st ∧
    outShape.all (· > 0) = true ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inShape.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
            #[{ suffix := "", op := .slice beg en st, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
          y.shape = outShape.toList ∧
          ∀ (outCoords : List Nat), ValidCoords outShape.toList outCoords →
            let inCoords := (List.range inShape.size).map fun i =>
              beg.getD i 0 + outCoords.getD i 0 * st.getD i 0
            tensorAtCoords? y outCoords = tensorAtCoords? x inCoords) ∧
  -- Fail-closed rejections
  (planSliceOp #[1, 4, 4, 4] #[] #[] #[] #[]).isOk = false ∧
  (planSliceOp #[1, 4, 4, 4] #[0] #[2, 3] #[1] #[1]).isOk = false ∧
  (planSliceOp #[1, 4, 4, 4] #[0] #[2] #[1] #[0]).isOk = false ∧
  (planSliceOp #[1, 4, 4, 4] #[0] #[2] #[1] #[-1]).isOk = false ∧
  (planSliceOp #[1, 4, 4, 4] #[0, 0] #[2, 2] #[1, 1] #[1, 1]).isOk = false ∧
  (planSliceOp #[1, 4, 4, 4] #[3] #[1] #[1] #[1]).isOk = false ∧
  (planSliceOp #[2, 4, 8] #[0] #[2] #[1] #[1]).isOk = false

/-- 7. `Expand`: NumPy right-aligned broadcast rule at every axis, strict topological SSA scoping,
       independent multi-step CoreIR broadcast coordinate soundness across every `CoreViewLawful`
       semantics on `UInt16`, and fail-closed rejections. -/
def S_wave5_expand_sound : Prop :=
  (∀ (inShape : Array Nat) (rawTarget : Array Int) (plan : ExpandPlan),
    inShape.all (· > 0) = true →
    planExpandOp inShape rawTarget = .ok plan →
    let steps := lowerExpandSteps .fp16 plan
    plan.outShape.all (· > 0) = true ∧
    plan.outShape.size = max inShape.size rawTarget.size ∧
    (∀ i (hi : i < plan.outShape.size),
      let outR := plan.outShape.size
      let da := if i + inShape.size >= outR then inShape.getD (i + inShape.size - outR) 1 else 1
      let db := if i + rawTarget.size >= outR then (rawTarget.getD (i + rawTarget.size - outR) 1).toNat else 1
      (da = db ∨ da = 1 ∨ db = 1) ∧ plan.outShape[i] = max da db) ∧
    Wave5StepsScoped steps ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inShape.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
          y.shape = plan.outShape.toList ∧
          ∀ (outCoords : List Nat), ValidCoords plan.outShape.toList outCoords →
            tensorAtCoords? y outCoords = tensorAtCoords? x (broadcastSrcCoords inShape.toList outCoords)) ∧
  -- Fail-closed rejections
  (planExpandOp #[1, 1, 2, 2] #[1, 0, 2, 2]).isOk = false ∧
  (planExpandOp #[1, 2, 2, 2] #[1, 3, 2, 2]).isOk = false ∧
  (planExpandOp #[1, 1, 2, 2] #[2, 1, 2, 2]).isOk = false ∧
  (planExpandOp #[1, 1, 2, 2] #[1, 1, 1, 2, 2]).isOk = false

/-- 8. `Tile`: exact multiplicative output shape and element-count scaling, strict topological SSA
       scoping, independent multi-step CoreIR periodic tiling coordinate soundness
       `y[outCoords] = x[outCoords % inShape]` across every `CoreViewLawful` semantics on `UInt16`,
       and fail-closed rejections. -/
def S_wave5_tile_sound : Prop :=
  (∀ (inShape : Array Nat) (rawReps : Array Int) (plan : TilePlan),
    inShape.all (· > 0) = true →
    planTileOp inShape rawReps = .ok plan →
    let steps := lowerTileSteps .fp16 plan
    plan.reps.size = inShape.size ∧ plan.outShape.size = inShape.size ∧
    plan.reps.all (· > 0) = true ∧ plan.outShape.all (· > 0) = true ∧
    (∀ i (hi : i < inShape.size), plan.outShape.getD i 0 = inShape[i] * plan.reps.getD i 0) ∧
    shapeProd plan.outShape.toList = shapeProd inShape.toList * shapeProd plan.reps.toList ∧
    Wave5StepsScoped steps ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = inShape.toList → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
          y.shape = plan.outShape.toList ∧
          ∀ (outCoords : List Nat), ValidCoords plan.outShape.toList outCoords →
            tensorAtCoords? y outCoords = tensorAtCoords? x (tileSrcCoords inShape.toList outCoords)) ∧
  -- Fail-closed rejections
  (planTileOp #[1, 2, 2, 2] #[1, 2, 2]).isOk = false ∧
  (planTileOp #[1, 2, 2, 2] #[1, 0, 1, 1]).isOk = false ∧
  (planTileOp #[1, 2, 2, 2] #[2, 1, 1, 1]).isOk = false

/-- 9. `Pad`: exact mode parsing (`parsePadMode?`), exact parameter tying of `(pT, pL, pB, pR)`
       to `rawPads`/`rawAxes?`, exact 4D spatial shape, reflect bounds, finite-FP16 constant fill
       validation, strict topological SSA scoping, H-only `pL = pR = 0` reduction of
       `lowerSpatialPadSteps` to `lowerAxis2PadSteps`, independent 1D axis-2 (`lowerAxis2PadSteps`)
       AND full untiled 2D H+W (`lowerSpatialPadSteps`, `h1 ≤ 128 ∧ w1 ≤ 128`,
       `needsFinalCopyGuard = false`) CoreIR coordinate soundness across all 3 modes (`constant`,
       `edge`, `reflect`) under `coreFp16Sem`, exact finite-FP16 constant fill theorem
       (`linearAct 0 c = f16CanonZero c`), and fail-closed rejections. -/
def S_wave5_pad_sound : Prop :=
  (∀ (inShape : Array Nat) (modeStr : String) (rawPads : Array Int)
      (rawAxes? : Option (Array Int)) (constVal : Float) (plan : PadPlan),
    planPadOp inShape modeStr rawPads rawAxes? constVal = .ok plan →
    parsePadMode? modeStr = .ok plan.mode ∧
    (match rawAxes? with
     | none =>
       rawPads.size = 8 ∧
       (∀ i (hi : i < 8), rawPads.getD i 0 ≥ 0) ∧
       rawPads.getD 0 0 = 0 ∧ rawPads.getD 1 0 = 0 ∧ rawPads.getD 4 0 = 0 ∧ rawPads.getD 5 0 = 0 ∧
       plan.pT = (rawPads.getD 2 0).toNat ∧ plan.pL = (rawPads.getD 3 0).toNat ∧
       plan.pB = (rawPads.getD 6 0).toNat ∧ plan.pR = (rawPads.getD 7 0).toNat
     | some rawAxes =>
       rawPads.size = 2 * rawAxes.size ∧
       (∀ j (hj : j < rawAxes.size),
         let a0 := rawAxes[j]
         let aInt := if a0 < 0 then a0 + 4 else a0
         0 ≤ aInt ∧ aInt < 4 ∧
         rawPads.getD j 0 ≥ 0 ∧ rawPads.getD (rawAxes.size + j) 0 ≥ 0 ∧
         ((aInt.toNat = 0 ∨ aInt.toNat = 1) →
           rawPads.getD j 0 = 0 ∧ rawPads.getD (rawAxes.size + j) 0 = 0) ∧
         (aInt.toNat = 2 →
           plan.pT = (rawPads.getD j 0).toNat ∧ plan.pB = (rawPads.getD (rawAxes.size + j) 0).toNat) ∧
         (aInt.toNat = 3 →
           plan.pL = (rawPads.getD j 0).toNat ∧ plan.pR = (rawPads.getD (rawAxes.size + j) 0).toNat)) ∧
       ((∀ j (hj : j < rawAxes.size), (if rawAxes[j] < 0 then rawAxes[j] + 4 else rawAxes[j]).toNat ≠ 2) →
         plan.pT = 0 ∧ plan.pB = 0) ∧
       ((∀ j (hj : j < rawAxes.size), (if rawAxes[j] < 0 then rawAxes[j] + 4 else rawAxes[j]).toNat ≠ 3) →
         plan.pL = 0 ∧ plan.pR = 0)) ∧
    inShape = #[1, plan.c, plan.h, plan.w] ∧
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧
    plan.outShape = #[1, plan.c, plan.h + plan.pT + plan.pB, plan.w + plan.pL + plan.pR] ∧
    plan.h + plan.pT + plan.pB ≤ 65535 ∧ plan.w + plan.pL + plan.pR ≤ 65535 ∧
    (plan.mode = .reflect → plan.pT < plan.h ∧ plan.pB < plan.h ∧ plan.pL < plan.w ∧ plan.pR < plan.w) ∧
    (plan.mode = .constant → f16IsFinite plan.constValBits = true) ∧
    -- H-only reduction: when pL = pR = 0, lowerSpatialPadSteps coincides identically with lowerAxis2PadSteps
    (∀ (dtype : DType) (needsGuard : Bool),
      plan.pL = 0 → plan.pR = 0 →
      lowerSpatialPadSteps dtype plan needsGuard =
        lowerAxis2PadSteps dtype plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits) ∧
    -- Full untiled 2D H+W lowerSpatialPadSteps CoreIR coordinate soundness (h1 ≤ 128 ∧ w1 ≤ 128, no copy guard)
    (plan.pT + plan.h + plan.pB ≤ 128 →
     plan.pL + plan.w + plan.pR ≤ 128 →
     let steps := lowerSpatialPadSteps .fp16 plan false
     Wave5StepsScoped steps ∧
     ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
       x.shape = inShape.toList → env 0 = some x →
       ∃ y, evalCoreFp16Outputs (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
         y.shape = plan.outShape.toList ∧
         ∀ ch row col, ch < plan.c → row < plan.pT + plan.h + plan.pB → col < plan.pL + plan.w + plan.pR →
           tensorAtCoords? y [0, ch, row, col] =
             padSpatial2DSpecElem x plan.h plan.w plan.pT plan.pL plan.mode plan.constValBits ch row col)) ∧
  -- 1D axis-2 padding CoreIR coordinate soundness across all 3 modes under coreFp16Sem
  (∀ (c d w pBefore pAfter : Nat) (mode : PadMode) (constValBits : UInt16),
    c > 0 → d > 0 → w > 0 →
    (mode = .reflect → pBefore < d ∧ pAfter < d) →
    let steps := lowerAxis2PadSteps .fp16 c d w pBefore pAfter mode constValBits
    Wave5StepsScoped steps ∧
    ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
      x.shape = [1, c, d, w] → env 0 = some x →
      ∃ y, evalCoreFp16Outputs (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 } steps) env = some [y] ∧
        y.shape = [1, c, pBefore + d + pAfter, w] ∧
        ∀ ch row col, ch < c → row < pBefore + d + pAfter → col < w →
          tensorAtCoords? y [0, ch, row, col] =
            padAxis2SpecElem x d pBefore mode constValBits ch row col) ∧
  -- Exact finite-FP16 constant fill scalar theorem: 0 * x + c = f16CanonZero c
  (∀ (x cBits : UInt16), f16IsFinite cBits = true →
    f32ToF16 (f16ToF32Bits cBits) = cBits →
    evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none) x = f16CanonZero cBits) ∧
  -- Fail-closed rejections
  (planPadOp #[1, 2, 4] "constant" #[0, 0, 1, 1, 0, 0, 1, 1] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "wrap" #[0, 0, 1, 1, 0, 0, 1, 1] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "constant" #[0, 0, -1, 0, 0, 0, 0, 0] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "constant" #[0, 1, 0, 0, 0, 1, 0, 0] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "reflect" #[0, 0, 4, 0, 0, 0, 0, 0] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "constant" #[1, 1, 1, 1] none 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "constant" #[1, 0, 1, 0] (some #[2, -2]) 0.0).isOk = false ∧
  (planPadOp #[1, 2, 4, 4] "constant" #[0, 0, 100000, 0, 0, 0, 0, 0] none 0.0).isOk = false

/-- 10. `DepthToSpace` & `SpaceToDepth`: exact shape & element-count conservation, strict
        topological SSA scoping, independent untiled CoreIR coordinate bijections for BOTH
        `DepthToSpace` (`DCR` & `CRD`) and `SpaceToDepth` across every `CoreViewLawful` semantics
        on `UInt16`, plus fail-closed rejections. -/
def S_wave5_depth_space_sound : Prop :=
  -- DepthToSpace shape + untiled DCR/CRD coordinate bijection
  (∀ (inShape : Array Nat) (bs? : Option Int) (modeStr : String) (plan : DepthToSpacePlan),
    planDepthToSpaceOp inShape bs? modeStr = .ok plan →
    inShape = #[1, plan.c, plan.h, plan.w] ∧
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧ plan.b ≥ 1 ∧
    plan.c % (plan.b * plan.b) = 0 ∧
    plan.outShape = #[1, plan.c / (plan.b * plan.b), plan.h * plan.b, plan.w * plan.b] ∧
    shapeProd plan.outShape.toList = shapeProd inShape.toList ∧
    (plan.b ≥ 2 → plan.h ≤ 128 → plan.w * plan.b ≤ 128 →
      (plan.b * (plan.c / (plan.b * plan.b))) * plan.w ≤ 16384 →
      (plan.c / (plan.b * plan.b)) * plan.h ≤ 16384 →
      ∃ steps, lowerDepthToSpaceSteps .fp16 plan = .ok steps ∧
        Wave5StepsScoped steps ∧
        ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
          ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
            x.shape = inShape.toList → env 0 = some x →
            ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
              y.shape = plan.outShape.toList ∧
              let cOut := plan.c / (plan.b * plan.b)
              ∀ co yo xo, co < cOut → yo < plan.h * plan.b → xo < plan.w * plan.b →
                let yIn := yo / plan.b; let byIdx := yo % plan.b
                let xIn := xo / plan.b; let bxIdx := xo % plan.b
                let cIn := match plan.mode with
                  | .dcr => (byIdx * plan.b + bxIdx) * cOut + co
                  | .crd => (co * plan.b + byIdx) * plan.b + bxIdx
                tensorAtCoords? y [0, co, yo, xo] = tensorAtCoords? x [0, cIn, yIn, xIn])) ∧
  -- SpaceToDepth shape + untiled coordinate bijection
  (∀ (inShape : Array Nat) (bs? : Option Int) (plan : SpaceToDepthPlan),
    planSpaceToDepthOp inShape bs? = .ok plan →
    inShape = #[1, plan.c, plan.h, plan.w] ∧
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧ plan.b ≥ 1 ∧
    plan.h % plan.b = 0 ∧ plan.w % plan.b = 0 ∧
    plan.outShape = #[1, plan.b * plan.b * plan.c, plan.h / plan.b, plan.w / plan.b] ∧
    shapeProd plan.outShape.toList = shapeProd inShape.toList ∧
    (plan.b ≥ 2 → plan.h ≤ 128 → plan.w / plan.b ≤ 128 →
      plan.c * (plan.w / plan.b) ≤ 16384 →
      (plan.b * plan.c) * (plan.h / plan.b) ≤ 16384 →
      let steps := lowerSpaceToDepthSteps .fp16 plan
      Wave5StepsScoped steps ∧
      ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
        ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
          x.shape = inShape.toList → env 0 = some x →
          ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
            y.shape = plan.outShape.toList ∧
            ∀ co yo xo, co < plan.b * plan.b * plan.c → yo < plan.h / plan.b → xo < plan.w / plan.b →
              let byIdx := co / (plan.b * plan.c)
              let rem := co % (plan.b * plan.c)
              let bxIdx := rem / plan.c
              let cIn := rem % plan.c
              tensorAtCoords? y [0, co, yo, xo] =
                tensorAtCoords? x [0, cIn, yo * plan.b + byIdx, xo * plan.b + bxIdx])) ∧
  -- Fail-closed rejections
  (planDepthToSpaceOp #[1, 4, 2, 2] none "DCR").isOk = false ∧
  (planDepthToSpaceOp #[1, 4, 2, 2] (some 0) "DCR").isOk = false ∧
  (planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "BAD").isOk = false ∧
  (planDepthToSpaceOp #[1, 6, 2, 2] (some 2) "DCR").isOk = false ∧
  (planSpaceToDepthOp #[1, 2, 4, 4] none).isOk = false ∧
  (planSpaceToDepthOp #[1, 2, 4, 4] (some 0)).isOk = false ∧
  (planSpaceToDepthOp #[1, 2, 5, 4] (some 2)).isOk = false ∧
  (planSpaceToDepthOp #[1, 2, 4, 5] (some 2)).isOk = false

/-- 11. `Resize` & `Upsample`: exact shape & element-count scaling, untiled CoreIR nearest-neighbor
        exact pixel-duplication theorem `y[ch, yOut, xOut] = x[ch, yOut / sh, xOut / sw]`,
        bilinear 2× exact dyadic partition-of-unity invariant (weights sum to `16/16 = 1`),
        and fail-closed rejections. -/
def S_wave5_resize_upsample_sound : Prop :=
  (∀ (isUpsample : Bool) (inShape : Array Nat) (attrs : Array OnnxAttribute)
      (hasRoi : Bool) (scales? : Option (Array Float)) (sizes? : Option (Array Int))
      (plan : ResizePlan),
    planResizeOp isUpsample inShape attrs hasRoi scales? sizes? = .ok plan →
    inShape = #[1, plan.c, plan.h, plan.w] ∧
    plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧ plan.sh ≥ 1 ∧ plan.sw ≥ 1 ∧
    plan.h * plan.sh ≤ 65535 ∧ plan.w * plan.sw ≤ 65535 ∧
    plan.outShape = #[1, plan.c, plan.h * plan.sh, plan.w * plan.sw] ∧
    shapeProd plan.outShape.toList = shapeProd inShape.toList * (plan.sh * plan.sw) ∧
    (plan.mode = .linear → plan.isElided = false →
      (plan.sh = 2 ∧ plan.sw = 2) ∨ (plan.sh = 2 ∧ plan.sw = 1) ∨ (plan.sh = 1 ∧ plan.sw = 2)) ∧
    -- Untiled nearest-neighbor pixel duplication theorem
    (plan.mode = .nearest → plan.h ≤ 128 → plan.sw * plan.w ≤ 128 →
      ∃ steps, lowerNearestResizeSteps .fp16 plan = .ok steps ∧
        Wave5StepsScoped steps ∧
        ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
          ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
            x.shape = inShape.toList → env 0 = some x →
            ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
              y.shape = plan.outShape.toList ∧
              ∀ ch yo xo, ch < plan.c → yo < plan.h * plan.sh → xo < plan.w * plan.sw →
                tensorAtCoords? y [0, ch, yo, xo] = tensorAtCoords? x [0, ch, yo / plan.sh, xo / plan.sw])) ∧
  -- Bilinear 2x exact dyadic partition-of-unity: every phase's 2D weights sum to 16/16 = 1
  (∀ (cm : ResizeCoordMode) (sh sw : Nat),
    ((sh = 2 ∧ sw = 2) ∨ (sh = 2 ∧ sw = 1) ∨ (sh = 1 ∧ sw = 2)) →
    ∀ byIdx bxIdx, byIdx < sh → bxIdx < sw →
      (bilinear2xPhaseSixteenths cm sh sw byIdx bxIdx).foldl (· + ·) 0 = 16) ∧
  -- Fail-closed rejections
  (planResizeOp false #[1, 2, 4, 4] #[{ name := "mode", attrType := 3, s := "cubic".toUTF8 }] false (some #[1.0, 1.0, 2.0, 2.0]) none).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[] true (some #[1.0, 1.0, 2.0, 2.0]) none).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[{ name := "antialias", attrType := 2, i := 1 }] false (some #[1.0, 1.0, 2.0, 2.0]) none).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[] false (some #[1.0, 1.0, 2.0, 2.0]) (some #[1, 2, 8, 8])).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[] false none none).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[] false none (some #[1, 2, 6, 8])).isOk = false ∧
  (planResizeOp false #[1, 2, 4, 4] #[{ name := "mode", attrType := 3, s := "linear".toUTF8 }] false none (some #[1, 2, 12, 12])).isOk = false ∧
  (planResizeOp true #[1, 2, 4, 4] #[] false none none).isOk = false

/-- 12. `verifiedOnnxOpsWave5` has no duplicate opType names. -/
def S_verifiedOnnxOpsWave5_nodup : Prop :=
  verifiedOnnxOpsWave5.toList.Nodup

/-- 13. `verifiedOnnxOpsWave5` is strictly disjoint from Wave 1 (`verifiedOnnxOps`),
        Wave 2 (`verifiedOnnxOpsWave2`), Wave 3 (`verifiedOnnxOpsWave3`), and
        Wave 4 (`verifiedOnnxOpsWave4`). -/
def S_verifiedOnnxOpsWave5_disjoint : Prop :=
  ∀ opType ∈ verifiedOnnxOpsWave5.toList,
    opType ∉ verifiedOnnxOps.toList ∧
    opType ∉ verifiedOnnxOpsWave2.toList ∧
    opType ∉ verifiedOnnxOpsWave3.toList ∧
    opType ∉ verifiedOnnxOpsWave4.toList

/-- 14. Completeness, mutual family disjointness, and per-op soundness across all 16 Wave 5 ops:
        every op accepted by any Wave 5 family parser/predicate is in `verifiedOnnxOpsWave5`,
        every op in `verifiedOnnxOpsWave5` belongs to exactly one Wave 5 family, and
        every op in `verifiedOnnxOpsWave5` carries a `VerifiedOpWave5Proof`. -/
def S_verifiedOnnxOpsWave5_complete : Prop :=
  (∀ opType,
    isVerifiedConstantOp opType = true ∨
    (parseViewCoreOp? opType).isSome ∨
    (parsePartitionOp? opType).isSome ∨
    (parseRepPadOp? opType).isSome ∨
    (parseSpatialLayoutOp? opType).isSome →
    opType ∈ verifiedOnnxOpsWave5.toList) ∧
  (∀ opType ∈ verifiedOnnxOpsWave5.toList,
    ((if isVerifiedConstantOp opType then 1 else 0) +
     (if (parseViewCoreOp? opType).isSome then 1 else 0) +
     (if (parsePartitionOp? opType).isSome then 1 else 0) +
     (if (parseRepPadOp? opType).isSome then 1 else 0) +
     (if (parseSpatialLayoutOp? opType).isSome then 1 else 0)) = 1 ∧
    (parseWave5Op? opType).isSome = true ∧
    VerifiedOpWave5Proof opType)

/-- Concrete 4D FP16 4-channel `TensorVal UInt16` `[1, 4, 2, 2]` for unconditional Wave 5
    non-vacuity witnesses (16 distinct finite FP16 words). -/
def nonvacuousWave5Tensor4x2x2 : TensorVal UInt16 :=
  { shape := [1, 4, 2, 2], data := fun i => (0x3c00 + i.val * 0x0100).toUInt16 }

/-- Concrete 4D FP16 1-channel `TensorVal UInt16` `[1, 1, 2, 2]` for Expand/Tile/Pad/Resize. -/
def nonvacuousWave5Tensor1x2x2 : TensorVal UInt16 :=
  { shape := [1, 1, 2, 2], data := fun i => (0x3c00 + i.val * 0x0100).toUInt16 }

/-- 15. Unconditional concrete tensor-level non-vacuity across ALL 16 Wave 5 ops (zero opaque
        assumptions):
        - Every float-free Wave 5 planner (`Constant`, `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`,
          `Transpose`, `Concat`, `Split`, `Slice`, `Expand`, `Tile`, `Pad` `.edge`/`.reflect`,
          `DepthToSpace` `DCR`/`CRD`, `SpaceToDepth`, and `Resize` via `sizes`) is invoked
          directly and its lowered CoreIR graph is witnessed to evaluate cleanly to `some [...]`
          under `coreFp16Sem`.
        - For the two paths whose planners inspect opaque `Float` attributes/inputs (`Pad`
          `.constant` `constant_value` and `Upsample` `scales`), Lean's kernel does not reduce
          `Float` operations; their planner non-vacuity is validated by runtime E2E tests in
          `Test/VerifiedOpWave5.lean`, while `S_wave5_nonvacuous` directly witnesses their
          lowered CoreIR graphs (`lowerAxis2PadSteps ... .constant` and
          `lowerNearestResizeSteps ... .asymmetric`) evaluating to `some [...]`. -/
def S_wave5_nonvacuous : Prop :=
  let x4 := nonvacuousWave5Tensor4x2x2
  let x1 := nonvacuousWave5Tensor1x2x2
  let ty4 : TensorType := { shape := #[1, 4, 2, 2], dtype := .fp16 }
  let ty1 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
  let env4 := Env.set Env.empty 0 x4
  let env1 := Env.set Env.empty 0 x1
  let envCat := Env.set (Env.set Env.empty 0 x1) 1 x1
  -- 1. Constant
  (extractVerifiedConstant? "Constant" #[{ name := "value_int", attrType := 2, i := 7 }] #["c"] "c0").isOk = true ∧
  -- 2. Reshape (via planReshapeShape with -1 inference)
  (match planReshapeShape #[1, 4, 2, 2] #[1, 2, -1, 4] false with
   | .ok sh =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 #[{ suffix := "", op := .reshape sh, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) env4).isSome
   | .error _ => false) = true ∧
  -- 3. Flatten (via planFlattenShape)
  (match planFlattenShape #[1, 4, 2, 2] 1 with
   | .ok sh =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 #[{ suffix := "", op := .reshape sh, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) env4).isSome
   | .error _ => false) = true ∧
  -- 4. Squeeze (via planSqueezeShape)
  (match planSqueezeShape #[1, 1, 2, 2] #[1] with
   | .ok sh =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 #[{ suffix := "", op := .reshape sh, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) env1).isSome
   | .error _ => false) = true ∧
  -- 5. Unsqueeze (via planUnsqueezeShape)
  (match planUnsqueezeShape #[1, 4] #[2, 3] with
   | .ok (.reshape sh) =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 { shape := #[1, 4], dtype := .fp16 } #[{ suffix := "", op := .reshape sh, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) (Env.set Env.empty 0 { shape := [1, 4], data := fun i => (0x3c00 + i.val).toUInt16 })).isSome
   | _ => false) = true ∧
  -- 6. Transpose (via planTransposeOp)
  (match planTransposeOp #[1, 4, 2, 2] (some #[0, 1, 3, 2]) with
   | .ok (perm, sh) =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 #[{ suffix := "", op := .transpose perm, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) env4).isSome
   | .error _ => false) = true ∧
  -- 7. Concat (via planConcatOp)
  (match planConcatOp #[#[1, 1, 2, 2], #[1, 1, 2, 2]] (some 1) with
   | .ok (ax, sh) =>
     (evalCoreFp16Outputs (mkWave5ConcatGraph .h17 #[ty1, ty1] ax { shape := sh, dtype := .fp16 }) envCat).isSome
   | .error _ => false) = true ∧
  -- 8. Split (via planSplitOp)
  (match planSplitOp #[1, 4, 2, 2] 1 none (some #[2, 2]) 2 with
   | .ok (ax, szs, _) =>
     (evalCoreFp16Outputs (mkWave5SplitSliceGraph .h17 ty4 ax szs) env4).isSome
   | .error _ => false) = true ∧
  -- 9. Slice (via planSliceOp)
  (match planSliceOp #[1, 4, 2, 2] #[0] #[2] #[1] #[1] with
   | .ok (beg, en, st, sh) =>
     (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 #[{ suffix := "", op := .slice beg en st, inputRefs := #[0], outTy := { shape := sh, dtype := .fp16 } }]) env4).isSome
   | .error _ => false) = true ∧
  -- 10. Expand (via planExpandOp)
  (match planExpandOp #[1, 1, 2, 2] #[1, 2, 2, 2] with
   | .ok plan => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 (lowerExpandSteps .fp16 plan)) env1).isSome
   | .error _ => false) = true ∧
  -- 11. Tile (via planTileOp)
  (match planTileOp #[1, 1, 2, 2] #[1, 2, 1, 1] with
   | .ok plan => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 (lowerTileSteps .fp16 plan)) env1).isSome
   | .error _ => false) = true ∧
  -- 12. Pad (constant CoreIR + edge/reflect via planPadOp)
  (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 (lowerAxis2PadSteps .fp16 1 2 2 1 1 .constant f16PosOne)) env1).isSome = true ∧
  (match planPadOp #[1, 1, 2, 2] "edge" #[0, 0, 1, 0, 0, 0, 1, 0] none 0.0 with
   | .ok plan => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 (lowerAxis2PadSteps .fp16 plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits)) env1).isSome
   | .error _ => false) = true ∧
  (match planPadOp #[1, 1, 2, 2] "reflect" #[0, 0, 1, 0, 0, 0, 1, 0] none 0.0 with
   | .ok plan => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 (lowerAxis2PadSteps .fp16 plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits)) env1).isSome
   | .error _ => false) = true ∧
  -- 13. DepthToSpace (DCR & CRD via planDepthToSpaceOp)
  (match planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "DCR" with
   | .ok plan => match lowerDepthToSpaceSteps .fp16 plan with
     | .ok steps => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 steps) env4).isSome
     | .error _ => false
   | .error _ => false) = true ∧
  (match planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "CRD" with
   | .ok plan => match lowerDepthToSpaceSteps .fp16 plan with
     | .ok steps => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 steps) env4).isSome
     | .error _ => false
   | .error _ => false) = true ∧
  -- 14. SpaceToDepth (via planSpaceToDepthOp)
  (match planSpaceToDepthOp #[1, 4, 2, 2] (some 2) with
   | .ok plan => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty4 (lowerSpaceToDepthSteps .fp16 plan)) env4).isSome
   | .error _ => false) = true ∧
  -- 15. Resize (nearest 2x2 via planResizeOp with sizes)
  (match planResizeOp false #[1, 1, 2, 2] #[] false none (some #[1, 1, 4, 4]) with
   | .ok plan => match lowerNearestResizeSteps .fp16 plan with
     | .ok steps => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 steps) env1).isSome
     | .error _ => false
   | .error _ => false) = true ∧
  -- 16. Upsample (nearest 2x2 lowered CoreIR witness; float-scale planner tested in Test/VerifiedOpWave5.lean)
  (match lowerNearestResizeSteps .fp16 { mode := .nearest, coordMode := .asymmetric, c := 1, h := 2, w := 2, sh := 2, sw := 2, outShape := #[1, 1, 4, 4], isElided := false } with
   | .ok steps => (evalCoreFp16Outputs (mkWave5CoreGraph .h17 ty1 steps) env1).isSome
   | .error _ => false) = true

end Vane.Spec
