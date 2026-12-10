module

public import Vane.Frontend.VerifiedOpWave4
public import Vane.IR.Semantics

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry — Wave 5 (`VerifiedOpWave5`)

Extends the Wave 1 (`Vane/Frontend/VerifiedOp.lean`, 20 ops), Wave 2
(`Vane/Frontend/VerifiedOpWave2.lean`, 14 ops), Wave 3
(`Vane/Frontend/VerifiedOpWave3.lean`, 12 ops), and Wave 4
(`Vane/Frontend/VerifiedOpWave4.lean`, 11 ops) verified ONNX lowering registries with
16 structural, view, layout, and spatial resampling ONNX operators backed by machine-checked
shape, element-count, coordinate-bijection, and fail-closed validation proofs in
`Vane/Proofs/VerifiedOpWave5.lean`:

1. Constant materialization (1): `Constant`
2. Shape-preserving & core view ops (5): `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`, `Transpose`
3. Slicing, concatenation & splitting (3): `Concat`, `Split`, `Slice`
4. Replication & spatial padding (3): `Expand`, `Tile`, `Pad`
5. Spatial layout & resampling (4): `DepthToSpace`, `SpaceToDepth`, `Resize`, `Upsample`

Enforced structurally by `lean-guard legacy-ratchet` and formally by the frozen specifications in
`Vane/Spec/FrozenVerifiedOpWave5.lean` and theorems in `Vane/Proofs/VerifiedOpWave5.lean`.

## Scope & Honest Framing

- **Formally proven (in `Vane/Spec/FrozenVerifiedOpWave5.lean` + `Vane/Proofs/VerifiedOpWave5.lean`)**:
  - Attribute/shape planning and fail-closed rejection (proven on concrete counterexamples for every
    Wave 5 family, plus universal rejection of multi-value `Constant` nodes) across all 16 ops
    (batch=1, positive dims, element-count conservation, valid permutations, partition sums, NumPy
    right-aligned broadcast, finite-FP16 pad constants, reflect bounds, blocksize divisibility,
    integer spatial resize scales).
  - Exact polymorphic CoreIR coordinate/data soundness (`evalGraphOutputs`) for `Reshape`, `Flatten`,
    `Squeeze`, `Unsqueeze`, `Transpose`, `Concat` (connecting to `evalConcat`), `Split` (bridging
    `Vane.IR.decomposeNode` / `decomposeSplitSlicesAux` to `evalSlice` coordinates and left-inverse
    `evalConcat`), `Slice` (connecting to `evalSlice`), `Expand`, `Tile`, untiled `DepthToSpace`
    (`DCR` & `CRD`), untiled `SpaceToDepth`, untiled nearest `Resize`/`Upsample`, `Pad` (`pL = pR = 0`
    reduction of `lowerSpatialPadSteps` to `lowerAxis2PadSteps`, 1D axis-2 `lowerAxis2PadSteps`, and
    full untiled 2D H+W `lowerSpatialPadSteps` for `h1 ≤ 128 ∧ w1 ≤ 128` with
    `needsFinalCopyGuard = false` across `constant`/`edge`/`reflect` under `coreFp16Sem`), and exact
    dyadic 16ths partition-of-unity (`= 16`) for `bilinear2xPhaseSixteenths` plus `planResizeOp`
    shape planning for bilinear 2× `Resize`/`Upsample`.
- **Outside formal CoreIR coordinate proofs (covered by `Test/VerifiedOpWave5.lean` & E2E tests)**:
  - Host-side constant folding of compile-time constant tensors inside `Vane/Frontend/Lower.lean`
    and virtual 5D GQA `Unsqueeze -> Expand -> Reshape` alias tracking (`planGqa5DReshape`,
    `planExpandVirt5D`, `lowerGqa5DReshapeSteps`; covered by unit and parity tests).
  - Large-tensor (`> 128` spatial or `> 16384` channel-spatial) 64B-aligned T-mode tiled branches
    of `Pad` (`h1 > 128 || w1 > 128`), `DepthToSpace`, `SpaceToDepth`, and nearest `Resize`, as well
    as `.lut .copy` copy-guard steps (`needsFinalCopyGuard = true`) in `Pad`.
  - The bilinear 2× lowering builder (`lowerBilinearResize2xSteps`: edge pad, per-phase conv weights,
    concat, DCR `DepthToSpace`) and its depthwise convolution arithmetic (only `planResizeOp` shape
    planning and `bilinear2xPhaseSixteenths` dyadic partition-of-unity `= 16` are formally proven;
    hardware execution uses NE convolution with Q15.16 fixed-point accumulation
    (`Vane/Spec/Machine.lean`)).
  - ONNX edge-case divergences enforced fail-closed by design: zero-sized dimensions (`dim = 0`),
    batch sizes `N != 1`, non-spatial `Pad`, non-integer `Resize`/`Upsample` scale factors, and
    non-2× linear `Resize` are explicitly rejected rather than silently miscompiled.
-/

namespace Vane.Frontend.VerifiedOpWave5

open Vane.Binary
open Vane.Float16
open Vane.Tiling
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave4

-- ============================================================================
-- 1. Pure Attribute Helpers for Wave 5
-- ============================================================================

def attrIntWave5 (attrs : Array OnnxAttribute) (name : String) (defaultVal : Int) : Int :=
  match attrWave2? attrs name with
  | some a => a.i
  | none => defaultVal

def attrIntsWave5? (attrs : Array OnnxAttribute) (name : String) : Option (Array Int) :=
  (attrWave2? attrs name).map fun a => a.ints

def attrFloatsWave5? (attrs : Array OnnxAttribute) (name : String) : Option (Array Float) :=
  (attrWave2? attrs name).map fun a => a.floats

def attrTensorWave5? (attrs : Array OnnxAttribute) (name : String) : Option OnnxTensor :=
  match attrWave2? attrs name with
  | some a => a.t
  | none => none

-- ============================================================================
-- 3. Family 1: Constant Materialization (`Constant`)
-- ============================================================================

/-- Pure predicate identifying ONNX `Constant`. -/
def isVerifiedConstantOp (opType : String) : Bool :=
  opType == "Constant"

/-- Validated constant payload extracted from an ONNX `Constant` node. -/
inductive VerifiedConstPayload where
  | onnxTensor (t : OnnxTensor) (dims : Array Nat)
  | inlineF64 (dims : Array Nat) (vals : Array Float)
  | inlineI64 (dims : Array Nat) (vals : Array Int)
  deriving BEq, Inhabited

/-- Supported ONNX `Constant` value attribute names (at most one may be present per ONNX spec). -/
def isConstantValueAttrName (name : String) : Bool :=
  name == "value" || name == "value_float" || name == "value_int" ||
  name == "value_floats" || name == "value_ints"

/-- Recursive count of supported `Constant` value attributes in an attribute list. -/
def countConstantValueAttrsAux : List OnnxAttribute → Nat
  | [] => 0
  | a :: rest => (if isConstantValueAttrName a.name then 1 else 0) + countConstantValueAttrsAux rest

/-- Count of supported `Constant` value attributes (`value`, `value_float`, `value_int`,
    `value_floats`, `value_ints`) carried by a node. -/
def countConstantValueAttrs (attrs : Array OnnxAttribute) : Nat :=
  countConstantValueAttrsAux attrs.toList

/-- Pure fail-closed extractor for ONNX `Constant` (`value`, `value_float`, `value_int`,
    `value_floats`, `value_ints`). Rejects missing/empty/multiple outputs, nodes carrying
    more than one value attribute (per ONNX spec), and missing supported value attributes.
    Returns `.ok none` for non-`Constant` opTypes. -/
def extractVerifiedConstant? (opType : String) (attrs : Array OnnxAttribute)
    (outputs : Array String) (nodeName : String) :
    Except String (Option (String × VerifiedConstPayload)) :=
  if !isVerifiedConstantOp opType then .ok none
  else do
    if outputs.size != 1 || outputs[0]!.isEmpty then
      throw s!"Constant node '{nodeName}': expected 1 non-empty output"
    if countConstantValueAttrs attrs > 1 then
      throw s!"Constant node '{nodeName}': multiple value attributes specified"
    let outName := outputs[0]!
    if let some t := attrTensorWave5? attrs "value" then
      let tNamed := if t.name.isEmpty then { t with name := outName } else t
      let dims ← tNamed.dimsToNat
      return some (outName, .onnxTensor tNamed dims)
    if let some a := attrWave2? attrs "value_float" then
      return some (outName, .inlineF64 #[] #[a.f])
    if let some a := attrWave2? attrs "value_int" then
      return some (outName, .inlineI64 #[] #[a.i])
    if let some fs := attrFloatsWave5? attrs "value_floats" then
      return some (outName, .inlineF64 #[fs.size] fs)
    if let some is := attrIntsWave5? attrs "value_ints" then
      return some (outName, .inlineI64 #[is.size] is)
    throw s!"Constant node '{nodeName}': missing supported value attribute"

-- ============================================================================
-- 4. Family 2: Shape-Preserving & Core View Ops
--    (`Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`, `Transpose`)
-- ============================================================================

/-- Semantic taxonomy of Wave 5 shape-preserving and core view ONNX operators. -/
inductive ViewCoreOpKind where
  | reshape
  | flatten
  | squeeze
  | unsqueeze
  | transpose
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 5 core view operator, if supported. -/
def parseViewCoreOp? : String → Option ViewCoreOpKind
  | "Reshape"   => some .reshape
  | "Flatten"   => some .flatten
  | "Squeeze"   => some .squeeze
  | "Unsqueeze" => some .unsqueeze
  | "Transpose" => some .transpose
  | _           => none

/-- Proof-friendly recursive resolver for `Reshape` target dimensions:
    resolves `0` (copy from `inDims` when `!allowZero`) and tracks at most one `-1` slot,
    accumulating `knownProd` (the exact product of all resolved non-`-1` dimensions). -/
def resolveReshapeListAux (inDims : Array Nat) (allowZero : Bool) (rawFull : List Int) :
    Nat → List Int → Option Nat → Nat → Except String (List Nat × Option Nat × Nat)
  | _, [], negIdx, knownProd => .ok ([], negIdx, knownProd)
  | idx, d0 :: rest, negIdx, knownProd => do
    if d0 == -1 then
      if negIdx.isSome then
        throw s!"Reshape target {rawFull} has multiple -1 dimensions"
      let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest (some idx) knownProd
      pure (0 :: tail, neg', kp')
    else
      let d ←
        if d0 == 0 && !allowZero then
          if h : idx < inDims.size then pure inDims[idx]
          else throw s!"Reshape dim 0 at index {idx} out of range for input rank {inDims.size}"
        else if d0 <= 0 then
          throw s!"Reshape target {rawFull} has non-positive dim[{idx}]={d0}"
        else
          pure d0.toNat
      let nextProd := knownProd * d
      if nextProd > maxU64Nat then
        throw "Reshape element count overflow"
      let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest negIdx nextProd
      pure (d :: tail, neg', kp')

/-- Replace list element at index `idx` with `v`. -/
def listSetAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSetAt xs i v

/-- Pure fail-closed ONNX `Reshape` shape resolver supporting `-1` inference, `0` copy-dim,
    and `allowzero`. Rejects empty target, multiple `-1`, non-positive dims, mismatched element
    counts, unsupported ranks (only 2D/3D/4D), and non-unit batch on 2D/4D. -/
def planReshapeShape (inDims : Array Nat) (raw : Array Int) (allowZero : Bool) :
    Except String (Array Nat) := do
  if raw.isEmpty then
    throw "empty Reshape target shape"
  let total := shapeProd inDims.toList
  let (resolved0, negIdx, knownProd) ←
    resolveReshapeListAux inDims allowZero raw.toList 0 raw.toList none 1
  let resolvedList ←
    match negIdx with
    | some ni =>
      if knownProd == 0 || total % knownProd != 0 then
        throw s!"cannot infer -1 in Reshape target {raw.toList} for input size {total}"
      let inferred := total / knownProd
      if inferred == 0 then
        throw s!"cannot infer -1 in Reshape target {raw.toList} for input size {total}"
      pure (listSetAt resolved0 ni inferred)
    | none =>
      if knownProd != total then
        throw s!"Reshape target {resolved0} element count {knownProd} != input element count {total}"
      pure resolved0
  let resolved := resolvedList.toArray
  if resolved.size == 4 then
    if resolved[0]! != 1 then
      throw s!"Reshape output batch dimension N must be 1, got {resolved[0]!}"
  else if resolved.size == 2 then
    if resolved[0]! != 1 then
      throw s!"2D Reshape output batch dimension N must be 1, got {resolved[0]!}"
  else if resolved.size != 3 then
    throw s!"Reshape target rank {resolved.size} not supported (expected 4D [1,C,H,W], 3D [H,M,K], or 2D [1,C])"
  pure resolved

/-- Plan for lowering a virtual 5D GQA `Unsqueeze -> Expand -> Reshape` sequence back to 4D. -/
inductive GqaReshapePlan where
  | elide
  | concatOnly (outShape : Array Nat) (rep : Nat)
  | sliceAndConcat (outShape : Array Nat) (nKv lDim dDim rep : Nat)
  deriving BEq, Inhabited

/-- Validate and plan a 5D GQA `Reshape` lowering. -/
def planGqa5DReshape (base4DShape shape5D : Array Nat) (rep : Nat)
    (rawTarget : Array Int) (allowZero : Bool) : Except String GqaReshapePlan := do
  let outShape ← planReshapeShape shape5D rawTarget allowZero
  let nKv := base4DShape[1]!; let lDim := base4DShape[2]!; let dDim := base4DShape[3]!
  if outShape != #[1, nKv * rep, lDim, dDim] then
    throw s!"5D GQA Reshape target {outShape.toList} != expected [1,{nKv * rep},{lDim},{dDim}]"
  if rep == 1 then
    pure .elide
  else if nKv == 1 then
    pure (.concatOnly outShape rep)
  else
    pure (.sliceAndConcat outShape nKv lDim dDim rep)

/-- Lower a `GqaReshapePlan` into `TypedCoreStep`s preserving `{lbl}_kv{hi}` and `{lbl}` naming. -/
def lowerGqa5DReshapeSteps : GqaReshapePlan → Array TypedCoreStep
  | .elide => #[]
  | .concatOnly outShape rep =>
    #[{
      suffix := ""
      op := .concat 1
      inputRefs := Array.replicate rep 0
      outTy := { shape := outShape, dtype := .fp16 }
    }]
  | .sliceAndConcat outShape nKv lDim dDim rep => Id.run do
    let mut steps : Array TypedCoreStep := Array.mkEmpty (nKv + 1)
    let mut catInps : Array Nat := Array.mkEmpty (nKv * rep)
    let headTy : TensorType := { shape := #[1, 1, lDim, dDim], dtype := .fp16 }
    for hi in [:nKv] do
      let hRef := hi + 1
      steps := steps.push {
        suffix := s!"kv{hi}"
        op := .slice #[0, hi, 0, 0] #[1, hi + 1, lDim, dDim] #[1, 1, 1, 1]
        inputRefs := #[0]
        outTy := headTy
      }
      for _ in [:rep] do
        catInps := catInps.push hRef
    steps := steps.push {
      suffix := ""
      op := .concat 1
      inputRefs := catInps
      outTy := { shape := outShape, dtype := .fp16 }
    }
    return steps

/-- Compute the ONNX 2D output shape `(d0, d1)` of `Flatten(dims, axis=ax0)`. -/
def computeFlattenShapeWave5 (dims : Array Nat) (ax0 : Int) : Except String (Nat × Nat) := do
  let rank := dims.size
  let axInt := if ax0 < 0 then ax0 + (rank : Int) else ax0
  if axInt < 0 || axInt > (rank : Int) then
    throw s!"Flatten axis {ax0} out of range [{-(rank : Int)},{rank}]"
  let ax := axInt.toNat
  let d0 := shapeProd (dims.toList.take ax)
  let d1 := shapeProd (dims.toList.drop ax)
  pure (d0, d1)

/-- Pure fail-closed ONNX `Flatten` shape planner (`[1, d1]`). -/
def planFlattenShape (dims : Array Nat) (ax0 : Int) : Except String (Array Nat) := do
  let (d0, d1) ← computeFlattenShapeWave5 dims ax0
  if d0 != 1 then
    throw s!"Flatten on {dims.toList} with axis={ax0} produces batch dimension {d0} != 1 (only [1, C] output is supported)"
  pure #[1, d1]

/-- Pure recursive normalizer for `Squeeze` axes: checks bounds, deduplication, and unit dim. -/
def normalizeSqueezeAxesAux (inShape : Array Nat) : List Int → List Nat → Except String (List Nat)
  | [], acc => .ok acc
  | a0 :: rest, acc => do
    let rank := inShape.size
    let aInt := if a0 < 0 then a0 + (rank : Int) else a0
    if aInt < 0 || aInt >= (rank : Int) then
      throw s!"Squeeze axis {a0} out of range for rank {rank}"
    let aNat := aInt.toNat
    if acc.contains aNat then
      throw s!"Squeeze duplicate axis {aNat}"
    if inShape.getD aNat 0 != 1 then
      throw s!"Squeeze axis {aNat} has dim {inShape.getD aNat 0} != 1"
    normalizeSqueezeAxesAux inShape rest (acc ++ [aNat])

/-- Collect all indices in `dims` whose value is `1` (default when `Squeeze` axes are omitted). -/
def unitAxisIndicesAux : Nat → List Nat → List Nat
  | _, [] => []
  | i, d :: ds => if d == 1 then i :: unitAxisIndicesAux (i + 1) ds else unitAxisIndicesAux (i + 1) ds

/-- Drop axes in `dropSet` from `dims`. -/
def filterOutAxesAux (dropSet : List Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, d :: ds => if dropSet.contains i then filterOutAxesAux dropSet (i + 1) ds else d :: filterOutAxesAux dropSet (i + 1) ds

/-- Pure fail-closed ONNX `Squeeze` shape planner. -/
def planSqueezeShape (inShape : Array Nat) (rawAxes : Array Int) : Except String (Array Nat) := do
  let sqAxes ←
    if rawAxes.isEmpty then
      pure (unitAxisIndicesAux 0 inShape.toList)
    else
      normalizeSqueezeAxesAux inShape rawAxes.toList []
  let outShape := (filterOutAxesAux sqAxes 0 inShape.toList).toArray
  if outShape.size != 2 && outShape.size != 3 && outShape.size != 4 then
    throw s!"Squeeze output rank {outShape.size} ({outShape.toList}) not supported"
  if (outShape.size == 2 || outShape.size == 4) && outShape[0]! != 1 then
    throw s!"Squeeze output batch dimension N={outShape[0]!} != 1"
  pure outShape

/-- Pure recursive normalizer for `Unsqueeze` axes: checks bounds and deduplication. -/
def normalizeUnsqueezeAxesAux (outRank : Nat) : List Int → List Nat → Except String (List Nat)
  | [], acc => .ok acc
  | a0 :: rest, acc => do
    let aInt := if a0 < 0 then a0 + (outRank : Int) else a0
    if aInt < 0 || aInt >= (outRank : Int) then
      throw s!"Unsqueeze axis {a0} out of range for output rank {outRank}"
    let aNat := aInt.toNat
    if acc.contains aNat then
      throw s!"Unsqueeze duplicate axis {aNat}"
    normalizeUnsqueezeAxesAux outRank rest (acc ++ [aNat])

/-- Insert `1` at every position `i ∈ normAxes` across `0 .. outRank - 1`, consuming `xs` in order. -/
def insertUnitAxesAux (normAxes : List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | rem + 1, i, xs =>
    if normAxes.contains i then
      1 :: insertUnitAxesAux normAxes rem (i + 1) xs
    else
      match xs with
      | [] => []
      | d :: ds => d :: insertUnitAxesAux normAxes rem (i + 1) ds

/-- Plan for ONNX `Unsqueeze`: either virtual 5D GQA tracking or a CoreIR `reshape`. -/
inductive UnsqueezePlan where
  | virt5DGqa (outShape : Array Nat)
  | reshape (outShape : Array Nat)
  deriving BEq, Inhabited

def UnsqueezePlan.outShape : UnsqueezePlan → Array Nat
  | .virt5DGqa s => s
  | .reshape s => s

/-- Pure fail-closed ONNX `Unsqueeze` shape planner. -/
def planUnsqueezeShape (inShape : Array Nat) (rawAxes : Array Int) : Except String UnsqueezePlan := do
  let outRank := inShape.size + rawAxes.size
  let normAxes ← normalizeUnsqueezeAxesAux outRank rawAxes.toList []
  let outShape := (insertUnitAxesAux normAxes outRank 0 inShape.toList).toArray
  if outRank == 5 && inShape.size == 4 && inShape[0]! == 1 && normAxes == [2] then
    pure (.virt5DGqa outShape)
  else if outRank == 2 || outRank == 3 || outRank == 4 then
    if (outRank == 2 || outRank == 4) && outShape[0]! != 1 then
      throw s!"Unsqueeze batch dimension N={outShape[0]!} != 1"
    pure (.reshape outShape)
  else
    throw s!"Unsqueeze to rank {outRank} ({outShape.toList}) is not supported"

/-- Parse raw `perm` ints into `List Nat`, rejecting negative or out-of-range entries. -/
def parsePermEntriesAux (rank : Nat) (rawFull : List Int) : List Int → Except String (List Nat)
  | [] => .ok []
  | p :: rest => do
    if p < 0 || p >= (rank : Int) then
      throw s!"invalid permutation {rawFull}"
    let tail ← parsePermEntriesAux rank rawFull rest
    pure (p.toNat :: tail)

/-- Pure fail-closed ONNX `Transpose` planner.
    Defaults to reverse permutation `[rank - 1, ..., 0]` when `perm` attribute is absent.
    Verifies `perm.size == rank` and `isValidPerm perm` (bijection on `[0, rank)`). -/
def planTransposeOp (inShape : Array Nat) (permAttr? : Option (Array Int)) :
    Except String (Array Nat × Array Nat) := do
  let rank := inShape.size
  let defaultPerm : Array Int := Array.ofFn (n := rank) fun i => ((rank - 1 - i.val) : Int)
  let perm64 := permAttr?.getD defaultPerm
  if perm64.size != rank then
    throw s!"perm must have length {rank}, got {perm64.toList}"
  let permList ← parsePermEntriesAux rank perm64.toList perm64.toList
  let perm := permList.toArray
  if !isValidPerm perm then
    throw s!"invalid permutation {perm64.toList}"
  let outShape := (transposeShape inShape.toList perm).toArray
  pure (perm, outShape)

-- ============================================================================
-- 5. Family 3: Slicing, Concatenation & Splitting (`Concat`, `Split`, `Slice`)
-- ============================================================================

/-- Semantic taxonomy of Wave 5 partition/slicing ONNX operators. -/
inductive PartitionOpKind where
  | concat
  | split
  | slice
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 5 partition/slicing operator, if supported. -/
def parsePartitionOp? : String → Option PartitionOpKind
  | "Concat" => some .concat
  | "Split"  => some .split
  | "Slice"  => some .slice
  | _        => none

/-- Pure recursive checker verifying all Concat input shapes share `rank` and match `sh0`
    on every non-concat axis `i ≠ axis`. -/
def checkConcatShapesAux (sh0 : Array Nat) (rank axis : Nat) :
    Nat → List (Array Nat) → Except String Nat
  | _, [] => .ok 0
  | idx, sh :: rest => do
    if sh.size != rank then
      throw s!"Concat input[{idx}] rank {sh.size} != input[0] rank {rank}"
    if !sh.all (· > 0) then
      throw s!"Concat input[{idx}] shape {sh.toList} must have all dims > 0"
    let nonAxisOk := (List.range rank).all fun i => i == axis || sh.getD i 0 == sh0.getD i 0
    if !nonAxisOk then
      if rank == 3 then
        throw s!"Concat input[{idx}] shape {sh.toList} has mismatched (H,M) against input[0] {sh0.toList}"
      else
        throw s!"Concat input[{idx}] shape {sh.toList} has mismatched non-concat dim against input[0] {sh0.toList}"
    let tailSum ← checkConcatShapesAux sh0 rank axis (idx + 1) rest
    pure (sh.getD axis 0 + tailSum)

/-- Pure recursive checker verifying all Concat input shapes have rank `rank`. -/
def checkConcatRanksAux (rank : Nat) : Nat → List (Array Nat) → Except String Unit
  | _, [] => .ok ()
  | idx, sh :: rest => do
    if sh.size != rank then
      throw s!"Concat input[{idx}] rank {sh.size} != input[0] rank {rank}"
    checkConcatRanksAux rank (idx + 1) rest

/-- Pure fail-closed ONNX `Concat` planner returning `(normalizedAxis, outShape)`. -/
def planConcatOp (inShapes : Array (Array Nat)) (axisAttr? : Option Int) :
    Except String (Nat × Array Nat) := do
  if inShapes.size < 2 then
    throw s!"Concat requires at least 2 inputs, got {inShapes.size}"
  let some axRaw := axisAttr?
    | throw "Concat missing required axis attribute"
  let sh0 := inShapes[0]!
  let rank := sh0.size
  -- Validate ranks match first (matching legacy error precedence)
  checkConcatRanksAux rank 0 inShapes.toList
  if rank != 4 && rank != 3 && rank != 2 then
    throw s!"Concat requires 4D, 3D, or 2D inputs, got rank {rank}"
  let axInt := if axRaw < 0 then axRaw + (rank : Int) else axRaw
  if axInt < 0 || axInt >= (rank : Int) then
    throw s!"Concat axis {axRaw} out of range for rank {rank}"
  let axis := axInt.toNat
  if rank == 3 && axis != 2 then
    throw s!"3D Concat axis {axRaw} not supported (only last axis 2/-1 is supported on 3D [H,M,K])"
  let sumDim ← checkConcatShapesAux sh0 rank axis 0 inShapes.toList
  let outShape := ((List.range rank).map fun i => if i == axis then sumDim else sh0.getD i 0).toArray
  pure (axis, outShape)

/-- Pure default ONNX `Split` partition sizes for `dim` across `numOutputs` outputs
    (equal chunks when divisible, otherwise opset-18 `ceilDiv dim numOutputs` chunks with
    positive remainder). -/
def computeDefaultSplitSizesWave5 (dim numOutputs : Nat) : Except String (List Nat) :=
  if numOutputs == 0 then
    .error "Split: num_outputs must be >= 1"
  else if dim < numOutputs then
    .error s!"Split: cannot split dimension {dim} into {numOutputs} non-empty outputs"
  else if dim % numOutputs == 0 then
    .ok (List.replicate numOutputs (dim / numOutputs))
  else
    let chunk := ceilDiv dim numOutputs
    let prefixSum := chunk * (numOutputs - 1)
    if prefixSum < dim then
      .ok (List.replicate (numOutputs - 1) chunk ++ [dim - prefixSum])
    else
      .error s!"Split: cannot split dimension {dim} into {numOutputs} non-empty chunks using chunk size {chunk}"

/-- Validate positive explicit split sizes into `List Nat`. -/
def parseSplitSizesAux : List Int → Except String (List Nat)
  | [] => .ok []
  | v :: rest => do
    if v <= 0 then
      throw s!"Split size {v} must be >= 1"
    let tail ← parseSplitSizesAux rest
    pure (v.toNat :: tail)

/-- Pure fail-closed ONNX `Split` planner returning `(axis, sizes, outShapes)`. -/
def planSplitOp (inShape : Array Nat) (axisAttr : Int) (numOutputsAttr? : Option Int)
    (explicitSizes? : Option (Array Int)) (numOutputs : Nat) :
    Except String (Nat × Array Nat × Array (Array Nat)) := do
  if numOutputs == 0 then
    throw "Split requires at least 1 output"
  let rank := inShape.size
  if rank != 4 && rank != 3 then
    throw s!"Split requires 4D or 3D input, got rank {rank}"
  let axNorm := if axisAttr < 0 then axisAttr + (rank : Int) else axisAttr
  let axis : Nat ←
    if rank == 3 then
      if axNorm == 2 then pure 2
      else throw s!"3D Split axis {axisAttr} not supported (expected -1 or 2)"
    else
      if axNorm == 1 || axNorm == 2 || axNorm == 3 then pure axNorm.toNat
      else throw s!"Split axis {axisAttr} must be in \{1,2,3}"
  let dim := inShape.getD axis 0
  if let some nOut := numOutputsAttr? then
    if nOut <= 0 || nOut.toNat != numOutputs then
      throw s!"Split num_outputs={nOut} != node outputs count {numOutputs}"
  let sizesList ←
    match explicitSizes? with
    | some raw => parseSplitSizesAux raw.toList
    | none => computeDefaultSplitSizesWave5 dim numOutputs
  let sizes := sizesList.toArray
  if sizes.size != numOutputs then
    throw s!"Split sizes length {sizes.size} != outputs count {numOutputs}"
  let total := sizesList.foldl (· + ·) 0
  if total != dim then
    throw s!"Split sum(sizes)={total} != axis {axis} dim {dim}"
  let outShapes := sizes.map fun sz => inShape.set! axis sz
  pure (axis, sizes, outShapes)

/-- Clamp a normalized ONNX slice coordinate to `[0, dim]`. -/
def clampSliceBound (v : Int) (dim : Nat) : Nat :=
  let d : Int := (dim : Int)
  let v1 := if v < 0 then v + d else v
  if v1 < 0 then 0 else if v1 > d then dim else v1.toNat

/-- Proof-friendly recursive processor for `Slice` per-axis `(starts, ends, axes, steps)` entries. -/
def applySliceAxesAux (inShape : Array Nat) (starts ends axes steps : Array Int) :
    Nat → Nat → Array Nat → Array Nat → Array Nat → Array Bool →
    Except String (Array Nat × Array Nat × Array Nat × Array Bool)
  | 0, _, beg, en, st, seen => .ok (beg, en, st, seen)
  | rem + 1, i, beg, en, st, seen => do
    let rank := inShape.size
    let axRaw := axes[i]!
    let axInt := if axRaw < 0 then axRaw + (rank : Int) else axRaw
    if axInt < 0 || axInt >= (rank : Int) then
      throw s!"Slice axis {axRaw} out of range [0,{rank - 1}] for rank-{rank} input"
    let onnxAx := axInt.toNat
    if seen[onnxAx]! then
      throw s!"Slice duplicate axis {onnxAx}"
    let seen' := seen.set! onnxAx true
    if rank == 3 && onnxAx != 2 && onnxAx != 0 then
      throw s!"3D Slice axis {axRaw} not supported (only axis 0 or last axis 2/-1 is supported on 3D [H,M,K])"
    let stInt := steps[i]!
    if stInt <= 0 then
      throw s!"Slice step {stInt} must be > 0"
    let dim := inShape[onnxAx]!
    let s := clampSliceBound starts[i]! dim
    let e := clampSliceBound ends[i]! dim
    if e <= s then
      throw s!"Slice on axis {onnxAx} produces empty range [{s},{e})"
    applySliceAxesAux inShape starts ends axes steps rem (i + 1)
      (beg.set! onnxAx s) (en.set! onnxAx e) (st.set! onnxAx stInt.toNat) seen'

/-- Pure fail-closed ONNX `Slice` planner returning `(beg, en, st, outShape)`.
    Handles both opset <10 attributes and opset >=10 inputs once resolved to `Array Int`. -/
def planSliceOp (inShape : Array Nat) (starts ends axes0 steps0 : Array Int) :
    Except String (Array Nat × Array Nat × Array Nat × Array Nat) := do
  let rank := inShape.size
  if rank != 4 && rank != 3 && rank != 2 then
    throw s!"Slice requires 4D, 3D, or 2D input, got rank {rank}"
  if starts.size != ends.size || starts.isEmpty then
    throw s!"Slice starts ({starts.size}) and ends ({ends.size}) length mismatch"
  let axes : Array Int ←
    if axes0.isEmpty then pure (Array.ofFn (n := starts.size) fun i => (i.val : Int))
    else if axes0.size != starts.size then
      throw s!"Slice axes length {axes0.size} != starts length {starts.size}"
    else pure axes0
  let steps : Array Int ←
    if steps0.isEmpty then pure (Array.replicate starts.size (1 : Int))
    else if steps0.size != starts.size then
      throw s!"Slice steps length {steps0.size} != starts length {starts.size}"
    else pure steps0
  let (beg, en, st, _) ←
    applySliceAxesAux inShape starts ends axes steps starts.size 0
      (Array.replicate rank 0) inShape (Array.replicate rank 1) (Array.replicate rank false)
  if !validSliceParams inShape.toList beg en st then
    throw s!"Slice invalid slice parameters beg={beg.toList} end={en.toList} step={st.toList} for shape {inShape.toList}"
  let outShape := (sliceShape inShape.toList beg en st).toArray
  pure (beg, en, st, outShape)

-- ============================================================================
-- 6. Family 4: Replication & Spatial Padding (`Expand`, `Tile`, `Pad`)
-- ============================================================================

/-- Semantic taxonomy of Wave 5 replication and padding ONNX operators. -/
inductive RepPadOpKind where
  | expand
  | tile
  | pad
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 5 replication/padding operator, if supported. -/
def parseRepPadOp? : String → Option RepPadOpKind
  | "Expand" => some .expand
  | "Tile"   => some .tile
  | "Pad"    => some .pad
  | _        => none

/-- Pure recursive right-aligned ONNX NumPy broadcast shape computation. -/
def broadcastShapesListAux (a b : Array Nat) (outRank : Nat) :
    Nat → Nat → Except String (List Nat)
  | 0, _ => .ok []
  | rem + 1, i => do
    let da := if i + a.size >= outRank then a.getD (i + a.size - outRank) 1 else 1
    let db := if i + b.size >= outRank then b.getD (i + b.size - outRank) 1 else 1
    if da != db && da != 1 && db != 1 then
      throw s!"incompatible ONNX broadcast shapes {a.toList} and {b.toList} at axis {i} ({da} vs {db})"
    let tail ← broadcastShapesListAux a b outRank rem (i + 1)
    pure (max da db :: tail)

/-- Pure NumPy right-aligned broadcast shape of `a` and `b`. -/
def broadcastShapesWave5 (a b : Array Nat) : Except String (Array Nat) := do
  let outRank := max a.size b.size
  let ls ← broadcastShapesListAux a b outRank outRank 0
  pure ls.toArray

/-- Validate positive `Int` shape dimensions into `List Nat`. -/
def parsePositiveDimsAux (ctxLabel : String) : List Int → Except String (List Nat)
  | [] => .ok []
  | d :: rest => do
    if d <= 0 then
      throw s!"{ctxLabel} has non-positive dim {d}"
    let tail ← parsePositiveDimsAux ctxLabel rest
    pure (d.toNat :: tail)

/-- Pure lowering plan for ONNX `Expand`. -/
structure ExpandPlan where
  outShape : Array Nat
  isElided : Bool
  liftShape? : Option (Array Nat)
  /-- Sequence of `(axis, repeatCount, nextShape)` concat steps. -/
  concatSteps : Array (Nat × Nat × Array Nat)
  deriving BEq, Inhabited

/-- Pure recursive builder for `Expand` per-axis concat steps. -/
def buildExpandConcatStepsAux (outShape : Array Nat) :
    Nat → Nat → Array Nat → Except String (List (Nat × Nat × Array Nat))
  | 0, _, _ => .ok []
  | rem + 1, ax, curShape => do
    let curD := curShape.getD ax 0
    let outD := outShape.getD ax 0
    if curD == outD then
      buildExpandConcatStepsAux outShape rem (ax + 1) curShape
    else if curD != 1 then
      throw s!"Expand cannot broadcast axis {ax} from {curD} to {outD}"
    else
      let nextShape := curShape.set! ax outD
      let tail ← buildExpandConcatStepsAux outShape rem (ax + 1) nextShape
      pure ((ax, outD, nextShape) :: tail)

/-- Pure fail-closed ONNX `Expand` planner (runtime 2D/3D/4D path). -/
def planExpandOp (inShape : Array Nat) (rawTarget : Array Int) : Except String ExpandPlan := do
  let targetList ← parsePositiveDimsAux "Expand target shape" rawTarget.toList
  let targetShape := targetList.toArray
  let outShape ← broadcastShapesWave5 inShape targetShape
  if outShape.size != 2 && outShape.size != 3 && outShape.size != 4 then
    throw s!"Expand output rank {outShape.size} ({outShape.toList}) not supported (expected 2D/3D/4D)"
  if (outShape.size == 2 || outShape.size == 4) && outShape[0]! != 1 then
    throw s!"Expand output batch dimension N={outShape[0]!} != 1"
  if outShape == inShape then
    pure { outShape := outShape, isElided := true, liftShape? := none, concatSteps := #[] }
  else
    let (liftShape?, startShape) :=
      if inShape.size < outShape.size then
        let lifted := Array.replicate (outShape.size - inShape.size) 1 ++ inShape
        (some lifted, lifted)
      else
        (none, inShape)
    let stepsList ← buildExpandConcatStepsAux outShape outShape.size 0 startShape
    pure {
      outShape := outShape
      isElided := false
      liftShape? := liftShape?
      concatSteps := stepsList.toArray
    }

/-- Pure fail-closed ONNX `Expand` planner for the virtual 5D GQA path. -/
def planExpandVirt5D (shape5D : Array Nat) (unsqAx : Nat) (rawTarget : Array Int) :
    Except String (Array Nat × Nat) := do
  let targetList ← parsePositiveDimsAux "Expand target shape" rawTarget.toList
  let out5D ← broadcastShapesWave5 shape5D targetList.toArray
  if out5D.size != 5 then
    throw s!"5D GQA Expand output rank {out5D.size} != 5"
  for i in [:5] do
    if i != unsqAx && out5D[i]! != shape5D[i]! then
      throw s!"5D GQA Expand only supports expanding the unsqueezed repeat axis {unsqAx} (got {shape5D.toList} -> {out5D.toList})"
  pure (out5D, out5D[unsqAx]!)

/-- Proof-friendly recursive builder for chained per-axis `concat` replication steps
    (shared by `Expand` and `Tile`, preserving `{lbl}` / `{lbl}_ax{ax}` naming). -/
def lowerConcatChainStepsAux (dtype : DType) (curRef : Nat) (isFirst : Bool) :
    List (Nat × Nat × Array Nat) → List TypedCoreStep
  | [] => []
  | (ax, rep, nextShape) :: rest =>
    let st : TypedCoreStep := {
      suffix := if isFirst then "" else s!"ax{ax}"
      op := .concat ax
      inputRefs := Array.replicate rep curRef
      outTy := { shape := nextShape, dtype := dtype }
    }
    st :: lowerConcatChainStepsAux dtype (curRef + 1) false rest

/-- Lower a validated `ExpandPlan` into `TypedCoreStep`s preserving `{lbl}_lift`, `{lbl}`,
    and `{lbl}_ax{ax}` naming bit-for-bit. -/
def lowerExpandSteps (dtype : DType) (plan : ExpandPlan) : Array TypedCoreStep :=
  if plan.isElided then #[]
  else
    match plan.liftShape? with
    | some liftedShape =>
      let liftStep : TypedCoreStep := {
        suffix := "lift"
        op := .reshape liftedShape
        inputRefs := #[0]
        outTy := { shape := liftedShape, dtype := dtype }
      }
      (liftStep :: lowerConcatChainStepsAux dtype 1 true plan.concatSteps.toList).toArray
    | none =>
      (lowerConcatChainStepsAux dtype 0 true plan.concatSteps.toList).toArray

/-- Pure lowering plan for ONNX `Tile`. -/
structure TilePlan where
  reps : Array Nat
  outShape : Array Nat
  isElided : Bool
  /-- Sequence of `(axis, repeatCount, nextShape)` concat steps. -/
  concatSteps : Array (Nat × Nat × Array Nat)
  deriving BEq, Inhabited

/-- Pure recursive builder for `Tile` per-axis concat steps. -/
def buildTileConcatStepsAux (rank : Nat) :
    Nat → List Nat → Array Nat → Except String (List (Nat × Nat × Array Nat) × Array Nat)
  | _, [], curShape => .ok ([], curShape)
  | ax, r :: rest, curShape => do
    if r == 1 then
      buildTileConcatStepsAux rank (ax + 1) rest curShape
    else
      if (rank == 2 || rank == 4) && ax == 0 then
        throw "Tile cannot repeat batch axis 0 (N must stay 1)"
      let nextShape := curShape.set! ax (curShape.getD ax 0 * r)
      let (tail, finalShape) ← buildTileConcatStepsAux rank (ax + 1) rest nextShape
      pure ((ax, r, nextShape) :: tail, finalShape)

/-- Pure fail-closed ONNX `Tile` planner. -/
def planTileOp (inShape : Array Nat) (rawReps : Array Int) : Except String TilePlan := do
  if rawReps.size != inShape.size then
    throw s!"Tile repeats length {rawReps.size} != input rank {inShape.size}"
  let repsList ← parsePositiveDimsAux "Tile repeat" rawReps.toList
  let reps := repsList.toArray
  if reps.all (· == 1) then
    pure { reps := reps, outShape := inShape, isElided := true, concatSteps := #[] }
  else
    let (stepsList, outShape) ← buildTileConcatStepsAux inShape.size 0 repsList inShape
    pure {
      reps := reps
      outShape := outShape
      isElided := false
      concatSteps := stepsList.toArray
    }

/-- Lower a validated `TilePlan` into `TypedCoreStep`s preserving `{lbl}` and `{lbl}_ax{ax}` naming. -/
def lowerTileSteps (dtype : DType) (plan : TilePlan) : Array TypedCoreStep :=
  if plan.isElided then #[]
  else (lowerConcatChainStepsAux dtype 0 true plan.concatSteps.toList).toArray

/-- Validated ONNX `Pad` mode. -/
inductive PadMode where
  | constant
  | edge
  | reflect
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pure validated plan for 2D spatial ONNX `Pad`. -/
structure PadPlan where
  mode : PadMode
  c : Nat
  h : Nat
  w : Nat
  pT : Nat
  pL : Nat
  pB : Nat
  pR : Nat
  constValBits : UInt16
  outShape : Array Nat
  isElided : Bool
  deriving BEq, Inhabited

/-- Pure kernel-reducible ASCII lowercase conversion for ONNX attribute mode strings. -/
def asciiToLower (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    let n := c.toNat
    if 65 ≤ n && n ≤ 90 then Char.ofNat (n + 32) else c)

/-- Parse an ONNX `Pad` mode string fail-closed. -/
def parsePadMode? (modeStr : String) : Except String PadMode :=
  match asciiToLower modeStr with
  | "constant" => .ok .constant
  | "edge"     => .ok .edge
  | "reflect"  => .ok .reflect
  | other      => .error s!"Pad unsupported mode '{other}' (supported: 'constant', 'edge', 'reflect')"

/-- Proof-friendly recursive scatter of opset-18 `(rawPads, rawAxes)` into an 8-element 4D pad array. -/
def scatterPadAxesAux (rawPads rawAxes : Array Int) :
    Nat → Nat → Array Bool → Array Int → Except String (Array Bool × Array Int)
  | 0, _, seen, full => .ok (seen, full)
  | rem + 1, i, seen, full => do
    let a0 := rawAxes[i]!
    let aInt := if a0 < 0 then a0 + 4 else a0
    if aInt < 0 || aInt >= 4 then
      throw s!"Pad axis {a0} out of range [-4, 3] for 4D input"
    let ax := aInt.toNat
    if seen[ax]! then
      throw s!"Pad duplicate axis {ax}"
    let seen' := seen.set! ax true
    let full1 := full.set! ax rawPads[i]!
    let full2 := full1.set! (4 + ax) rawPads[rawAxes.size + i]!
    scatterPadAxesAux rawPads rawAxes rem (i + 1) seen' full2

/-- Proof-friendly recursive check that all pad amounts are non-negative. -/
def checkNonNegPadsAux : List Int → Except String Unit
  | [] => .ok ()
  | p :: rest => do
    if p < 0 then
      throw s!"Pad negative pad {p} is not supported"
    checkNonNegPadsAux rest

/-- Pure fail-closed ONNX `Pad` planner (opset 10/11/18). -/
def planPadOp (inShape : Array Nat) (modeStr : String) (rawPads : Array Int)
    (rawAxes? : Option (Array Int)) (constVal : Float) : Except String PadPlan := do
  if inShape.size != 4 || inShape[0]! != 1 then
    throw s!"Pad requires 4D [1,C,H,W] input, got {inShape.toList}"
  let c := inShape[1]!; let h := inShape[2]!; let w := inShape[3]!
  if c == 0 || h == 0 || w == 0 then
    throw s!"Pad input dims [1,{c},{h},{w}] must all be > 0"
  let mode ← parsePadMode? modeStr
  let pads8 ←
    match rawAxes? with
    | some rawAxes => do
      if rawPads.size != 2 * rawAxes.size then
        throw s!"Pad pads length {rawPads.size} != 2 * axes length ({2 * rawAxes.size})"
      let (_, full) ← scatterPadAxesAux rawPads rawAxes rawAxes.size 0
        (Array.replicate 4 false) (Array.replicate 8 (0 : Int))
      pure full
    | none =>
      if rawPads.size != 8 then
        throw s!"Pad pads must have length 8 for 4D input, got {rawPads.size}"
      pure rawPads
  checkNonNegPadsAux pads8.toList
  if pads8[0]! != 0 || pads8[4]! != 0 || pads8[1]! != 0 || pads8[5]! != 0 then
    throw s!"Pad only supports spatial (H, W) padding (got N=[{pads8[0]!},{pads8[4]!}], C=[{pads8[1]!},{pads8[5]!}] )"
  let pT := pads8[2]!.toNat; let pL := pads8[3]!.toNat
  let pB := pads8[6]!.toNat; let pR := pads8[7]!.toNat
  if mode == .reflect then
    if pT >= h || pB >= h || pL >= w || pR >= w then
      throw s!"Pad reflect requires pad < dim (got pT={pT}, pB={pB} for H={h}; pL={pL}, pR={pR} for W={w})"
  if h + pT + pB > 65535 || w + pL + pR > 65535 then
    throw s!"Pad output spatial dims ({h + pT + pB}x{w + pL + pR}) exceed maximum 65535"
  let constValBits ←
    match mode with
    | .constant => validateFiniteFp16ScalarWave2 constVal
    | .edge | .reflect => pure f16PosZero
  let isElided := pT == 0 && pB == 0 && pL == 0 && pR == 0
  pure {
    mode := mode
    c := c, h := h, w := w
    pT := pT, pL := pL, pB := pB, pR := pR
    constValBits := constValBits
    outShape := #[1, c, h + pT + pB, w + pL + pR]
    isElided := isElided
  }

/-- Helper to join optional suffix tag with sub-suffix, matching legacy `{lbl}`/`{lbl}_{tag}` naming. -/
def joinSuffix (tag sub : String) : String :=
  if tag.isEmpty then sub
  else if sub.isEmpty then tag
  else s!"{tag}_{sub}"

/-- Pure 1D axis-2 padding `TypedCoreStep` builder starting from `inRef` and appending to `steps0`.
    Returns `(outRef, steps')`. Exact step-for-step match to legacy `emitAxis2PadIR`. -/
def appendAxis2PadSteps (inRef : Nat) (dtype : DType) (c d w pBefore pAfter : Nat)
    (mode : PadMode) (constValBits : UInt16) (tag : String) (steps0 : Array TypedCoreStep) :
    Nat × Array TypedCoreStep :=
  if pBefore == 0 && pAfter == 0 then
    (inRef, steps0)
  else
    let dOut := pBefore + d + pAfter
    let rowTy : TensorType := { shape := #[1, c, 1, w], dtype := dtype }
    let (stepsMid, catInps) :=
      match mode with
      | .constant =>
        let (steps1, baseRowRef) :=
          if d > 1 then
            let s1 := steps0.push {
              suffix := joinSuffix tag "r0"
              op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1]
              inputRefs := #[inRef]
              outTy := rowTy
            }
            (s1, s1.size)
          else (steps0, inRef)
        let steps2 := steps1.push {
          suffix := joinSuffix tag "cfill"
          op := .elemUnary (.linearAct f16PosZero constValBits)
          inputRefs := #[baseRowRef]
          outTy := rowTy
        }
        let cRowRef := steps2.size
        (steps2, Array.replicate pBefore cRowRef ++ #[inRef] ++ Array.replicate pAfter cRowRef)
      | .edge =>
        let (steps1, preInps) :=
          if pBefore > 0 then
            let (s1, topRef) :=
              if d > 1 then
                let s := steps0.push {
                  suffix := joinSuffix tag "top"
                  op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1]
                  inputRefs := #[inRef]
                  outTy := rowTy
                }
                (s, s.size)
              else (steps0, inRef)
            (s1, Array.replicate pBefore topRef)
          else (steps0, #[])
        let (steps2, postInps) :=
          if pAfter > 0 then
            let (s2, botRef) :=
              if d > 1 then
                let s := steps1.push {
                  suffix := joinSuffix tag "bot"
                  op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1]
                  inputRefs := #[inRef]
                  outTy := rowTy
                }
                (s, s.size)
              else (steps1, inRef)
            (s2, Array.replicate pAfter botRef)
          else (steps1, #[])
        (steps2, preInps ++ #[inRef] ++ postInps)
      | .reflect =>
        let baseB := steps0.size
        let bSteps : Array TypedCoreStep := Array.ofFn (n := pBefore) fun i =>
          let ry := pBefore - i.val
          {
            suffix := joinSuffix tag s!"rfb_{i.val}"
            op := .slice #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1]
            inputRefs := #[inRef]
            outTy := rowTy
          }
        let bRefs : Array Nat := Array.ofFn (n := pBefore) fun i => baseB + i.val + 1
        let baseA := baseB + pBefore
        let aSteps : Array TypedCoreStep := Array.ofFn (n := pAfter) fun i =>
          let ry := d - 2 - i.val
          {
            suffix := joinSuffix tag s!"rfa_{i.val}"
            op := .slice #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1]
            inputRefs := #[inRef]
            outTy := rowTy
          }
        let aRefs : Array Nat := Array.ofFn (n := pAfter) fun i => baseA + i.val + 1
        (steps0 ++ bSteps ++ aSteps, bRefs ++ #[inRef] ++ aRefs)
    let stepsFinal := stepsMid.push {
      suffix := tag
      op := .concat 2
      inputRefs := catInps
      outTy := { shape := #[1, c, dOut, w], dtype := dtype }
    }
    (stepsFinal.size, stepsFinal)

/-- Pure standalone 1D axis-2 padding `TypedCoreStep` builder (from `%0`, empty suffix). -/
def lowerAxis2PadSteps (dtype : DType) (c d w pBefore pAfter : Nat)
    (mode : PadMode) (constValBits : UInt16) : Array TypedCoreStep :=
  (appendAxis2PadSteps 0 dtype c d w pBefore pAfter mode constValBits "" #[]).2

/-- Pure 2D spatial `Pad` `TypedCoreStep` builder matching legacy `emitSpatialPadIR` bit-for-bit.
    `needsFinalCopyGuard` is precomputed by the caller when `nH == 1 && w1 <= 128`. -/
def appendSpatialPadSteps (inRef : Nat) (dtype : DType) (c h w pT pL pB pR : Nat)
    (mode : PadMode) (constValBits : UInt16) (tagPrefix : String)
    (needsFinalCopyGuard : Bool) (steps0 : Array TypedCoreStep) :
    Nat × Array TypedCoreStep := Id.run do
  let h1 := pT + h + pB
  let w1 := pL + w + pR
  let hTag := if pL == 0 && pR == 0 then tagPrefix else joinSuffix tagPrefix "h"
  let (hRef, steps1) := appendAxis2PadSteps inRef dtype c h w pT pB mode constValBits hTag steps0
  if pL == 0 && pR == 0 then
    return (hRef, steps1)
  if h1 > 0 && h1 <= 128 && w1 <= 128 then
    let tag := joinSuffix tagPrefix "w"
    let stepsTr1 := steps1.push {
      suffix := joinSuffix tag "tr1"
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[hRef]
      outTy := { shape := #[1, c, w, h1], dtype := dtype }
    }
    let trInRef := stepsTr1.size
    let (padTrRef, steps2) := appendAxis2PadSteps trInRef dtype c w h1 pL pR mode constValBits
      (joinSuffix tag "pad") stepsTr1
    let tTy : TensorType := { shape := #[1, c, h1, w1], dtype := dtype }
    let stepsTr2 := steps2.push {
      suffix := if !needsFinalCopyGuard then tagPrefix else joinSuffix tag "tr2"
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[padTrRef]
      outTy := tTy
    }
    let tvRef := stepsTr2.size
    if needsFinalCopyGuard then
      let stepsGuard := stepsTr2.push {
        suffix := tagPrefix
        op := .lut .copy
        inputRefs := #[tvRef]
        outTy := tTy
      }
      return (stepsGuard.size, stepsGuard)
    else
      return (tvRef, stepsTr2)
  let mut steps := steps1
  let hStep := min h1 128
  let nH := ceilDiv h1 hStep
  let mut hBandRefs : Array Nat := Array.mkEmpty nH
  for hi in [:nH] do
    let y0 := hi * hStep; let y1 := min h1 (y0 + hStep); let bh := y1 - y0
    let tag := if nH == 1 then joinSuffix tagPrefix "w" else joinSuffix tagPrefix s!"hb{hi}"
    let mut bandInRef := hRef
    if nH > 1 then
      steps := steps.push {
        suffix := joinSuffix tag "hsl"
        op := .slice #[0, 0, y0, 0] #[1, c, y1, w] #[1, 1, 1, 1]
        inputRefs := #[hRef]
        outTy := { shape := #[1, c, bh, w], dtype := dtype }
      }
      bandInRef := steps.size
    let mut trInRef := bandInRef
    if w <= 128 then
      steps := steps.push {
        suffix := joinSuffix tag "tr1"
        op := .transpose #[0, 1, 3, 2]
        inputRefs := #[bandInRef]
        outTy := { shape := #[1, c, w, bh], dtype := dtype }
      }
      trInRef := steps.size
    else
      let nWIn := ceilDiv w 128
      let mut inChunks : Array Nat := Array.mkEmpty nWIn
      for wi in [:nWIn] do
        let x0 := wi * 128; let x1 := min w (x0 + 128); let bw := x1 - x0
        steps := steps.push {
          suffix := joinSuffix tag s!"wsl_{wi}"
          op := .slice #[0, 0, 0, x0] #[1, c, bh, x1] #[1, 1, 1, 1]
          inputRefs := #[bandInRef]
          outTy := { shape := #[1, c, bh, bw], dtype := dtype }
        }
        let sRef := steps.size
        steps := steps.push {
          suffix := joinSuffix tag s!"tr1_{wi}"
          op := .transpose #[0, 1, 3, 2]
          inputRefs := #[sRef]
          outTy := { shape := #[1, c, bw, bh], dtype := dtype }
        }
        inChunks := inChunks.push steps.size
      steps := steps.push {
        suffix := joinSuffix tag "in_cat"
        op := .concat 2
        inputRefs := inChunks
        outTy := { shape := #[1, c, w, bh], dtype := dtype }
      }
      trInRef := steps.size
    let (padTrRef, steps2) := appendAxis2PadSteps trInRef dtype c w bh pL pR mode constValBits
      (joinSuffix tag "pad") steps
    steps := steps2
    let mut bandOutRef := padTrRef
    if w1 <= 128 then
      let needsGuard := needsFinalCopyGuard && nH == 1
      let tTy : TensorType := { shape := #[1, c, bh, w1], dtype := dtype }
      steps := steps.push {
        suffix := if nH == 1 && !needsGuard then tagPrefix else joinSuffix tag "tr2"
        op := .transpose #[0, 1, 3, 2]
        inputRefs := #[padTrRef]
        outTy := tTy
      }
      let tvRef := steps.size
      if needsGuard then
        steps := steps.push {
          suffix := tagPrefix
          op := .lut .copy
          inputRefs := #[tvRef]
          outTy := tTy
        }
        bandOutRef := steps.size
      else
        bandOutRef := tvRef
    else
      let nWOut := ceilDiv w1 128
      let mut outChunks : Array Nat := Array.mkEmpty nWOut
      for wi in [:nWOut] do
        let x0 := wi * 128; let x1 := min w1 (x0 + 128); let bwOut := x1 - x0
        steps := steps.push {
          suffix := joinSuffix tag s!"osl_{wi}"
          op := .slice #[0, 0, x0, 0] #[1, c, x1, bh] #[1, 1, 1, 1]
          inputRefs := #[padTrRef]
          outTy := { shape := #[1, c, bwOut, bh], dtype := dtype }
        }
        let sRef := steps.size
        steps := steps.push {
          suffix := joinSuffix tag s!"tr2_{wi}"
          op := .transpose #[0, 1, 3, 2]
          inputRefs := #[sRef]
          outTy := { shape := #[1, c, bh, bwOut], dtype := dtype }
        }
        outChunks := outChunks.push steps.size
      steps := steps.push {
        suffix := if nH == 1 then tagPrefix else joinSuffix tag "wcat"
        op := .concat 3
        inputRefs := outChunks
        outTy := { shape := #[1, c, bh, w1], dtype := dtype }
      }
      bandOutRef := steps.size
    hBandRefs := hBandRefs.push bandOutRef
  if hBandRefs.size == 1 then
    return (hBandRefs[0]!, steps)
  else
    steps := steps.push {
      suffix := tagPrefix
      op := .concat 2
      inputRefs := hBandRefs
      outTy := { shape := #[1, c, h1, w1], dtype := dtype }
    }
    return (steps.size, steps)

def lowerSpatialPadSteps (dtype : DType) (plan : PadPlan) (needsFinalCopyGuard : Bool) :
    Array TypedCoreStep :=
  if plan.isElided then #[]
  else
    (appendSpatialPadSteps 0 dtype plan.c plan.h plan.w plan.pT plan.pL plan.pB plan.pR
      plan.mode plan.constValBits "" needsFinalCopyGuard #[]).2

-- ============================================================================
-- 7. Family 5: Spatial Layout & Resampling
--    (`DepthToSpace`, `SpaceToDepth`, `Resize`, `Upsample`)
-- ============================================================================

/-- Semantic taxonomy of Wave 5 spatial layout and resampling ONNX operators. -/
inductive SpatialLayoutOpKind where
  | depthToSpace
  | spaceToDepth
  | resize
  | upsample
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 5 spatial layout/resampling operator, if supported. -/
def parseSpatialLayoutOp? : String → Option SpatialLayoutOpKind
  | "DepthToSpace" => some .depthToSpace
  | "SpaceToDepth" => some .spaceToDepth
  | "Resize"       => some .resize
  | "Upsample"     => some .upsample
  | _              => none

/-- Validated `DepthToSpace` channel ordering mode (`DCR` or `CRD`). -/
inductive DepthToSpaceMode where
  | dcr
  | crd
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pure validated plan for ONNX `DepthToSpace`. -/
structure DepthToSpacePlan where
  c : Nat
  h : Nat
  w : Nat
  b : Nat
  mode : DepthToSpaceMode
  outShape : Array Nat
  isElided : Bool
  deriving BEq, Inhabited

/-- Pure fail-closed ONNX `DepthToSpace` planner. -/
def planDepthToSpaceOp (inShape : Array Nat) (blocksizeAttr? : Option Int) (modeStr : String) :
    Except String DepthToSpacePlan := do
  if inShape.size != 4 || inShape[0]! != 1 then
    throw s!"DepthToSpace requires 4D [1,C,H,W] input, got {inShape.toList}"
  let c := inShape[1]!; let h := inShape[2]!; let w := inShape[3]!
  if c == 0 || h == 0 || w == 0 then
    throw s!"DepthToSpace input dims [1,{c},{h},{w}] must all be > 0"
  let some bs := blocksizeAttr?
    | throw "DepthToSpace missing required 'blocksize' attribute"
  if bs <= 0 then
    throw s!"DepthToSpace blocksize={bs} must be >= 1"
  let b := bs.toNat
  let mode ← match modeStr with
    | "DCR" => pure DepthToSpaceMode.dcr
    | "CRD" => pure DepthToSpaceMode.crd
    | other => throw s!"DepthToSpace unsupported mode '{other}' (expected 'DCR' or 'CRD')"
  let b2 := b * b
  if c % b2 != 0 then
    throw s!"DepthToSpace input channels C={c} not divisible by blocksize^2={b2}"
  pure {
    c := c, h := h, w := w, b := b, mode := mode
    outShape := #[1, c / b2, h * b, w * b]
    isElided := b == 1
  }

/-- Pure channel-reorder slice steps for `DepthToSpace` Step 0 (`DCR` or `CRD` -> `(bx, by, cOut)`). -/
def d2sReordSliceSteps (inRef : Nat) (dtype : DType) (c h w sH sW : Nat)
    (mode : DepthToSpaceMode) (tagPrefix : String) : Array TypedCoreStep :=
  let p := sH * sW
  let cOut := c / p
  let slChTy : TensorType := { shape := #[1, cOut, h, w], dtype := dtype }
  Array.ofFn (n := p) fun idx =>
    let bx := idx.val / sH
    let byIdx := idx.val % sH
    let (beg, en, st) :=
      match mode with
      | .dcr =>
        let c0 := (byIdx * sW + bx) * cOut
        (#[0, c0, 0, 0], #[1, c0 + cOut, h, w], #[1, 1, 1, 1])
      | .crd =>
        let c0 := byIdx * sW + bx
        (#[0, c0, 0, 0], #[1, c, h, w], #[1, p, 1, 1])
    {
      suffix := joinSuffix tagPrefix s!"ch_{bx}_{byIdx}"
      op := .slice beg en st
      inputRefs := #[inRef]
      outTy := slChTy
    }

/-- Pure rectangular `(sH, sW)` `DepthToSpace` `TypedCoreStep` builder starting from `inRef`,
    matching legacy `emitRectDepthToSpaceIR` bit-for-bit (including `{lbl}_...` suffixes and
    64B-aligned `<= 128` T-mode tiling). Shared by `DepthToSpace`, bilinear `Resize`, and
    `ConvTranspose`. -/
def appendRectDepthToSpaceSteps (inRef : Nat) (dtype : DType) (c h w sH sW : Nat)
    (mode : DepthToSpaceMode) (tagPrefix : String) (steps0 : Array TypedCoreStep) :
    Except String (Nat × Array TypedCoreStep) := do
  let p := sH * sW
  let cOut := c / p
  let c1 := sH * cOut
  let (reordRef, steps1) :=
    if mode == .dcr && (sH == 1 || sW == 1) then
      (inRef, steps0)
    else
      let base := steps0.size
      let slSteps := d2sReordSliceSteps inRef dtype c h w sH sW mode tagPrefix
      let chSlices : Array Nat := Array.ofFn (n := p) fun i => base + i.val + 1
      let s' := (steps0 ++ slSteps).push {
        suffix := joinSuffix tagPrefix "reord"
        op := .concat 1
        inputRefs := chSlices
        outTy := { shape := #[1, c, h, w], dtype := dtype }
      }
      (s'.size, s')
  let mut steps := steps1

  let appendD2SWBlock := fun (curInRef bh bw : Nat) (tag finalSuf : String) (sts : Array TypedCoreStep) =>
    let r1 := sts.size + 1; let r2 := sts.size + 2; let r3 := sts.size + 3
    let r4 := sts.size + 4; let r5 := sts.size + 5
    let sts' := sts
      |>.push { suffix := joinSuffix tag "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[curInRef], outTy := { shape := #[1, c, bw, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "rs1", op := .reshape #[1, sW, c1 * bw, bh], inputRefs := #[r1], outTy := { shape := #[1, sW, c1 * bw, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[r2], outTy := { shape := #[1, c1 * bw, sW, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "rs2", op := .reshape #[1, c1, bw * sW, bh], inputRefs := #[r3], outTy := { shape := #[1, c1, bw * sW, bh], dtype := dtype } }
      |>.push { suffix := finalSuf, op := .transpose #[0, 1, 3, 2], inputRefs := #[r4], outTy := { shape := #[1, c1, bh, bw * sW], dtype := dtype } }
    (r5, sts')

  let wOut := w * sW
  let hOut := h * sH
  let midRef ←
    if sW == 1 then
      pure reordRef
    else if h <= 128 && wOut <= 128 && c1 * w <= 16384 then
      let needsCopyGuard := sH == 1 && wOut > h
      let finalW := if sH == 1 && !needsCopyGuard then tagPrefix else joinSuffix tagPrefix "w_tr3"
      let (vW, sts') := appendD2SWBlock reordRef h w (joinSuffix tagPrefix "w") finalW steps
      steps := sts'
      if needsCopyGuard then
        steps := steps.push {
          suffix := tagPrefix
          op := .lut .copy
          inputRefs := #[vW]
          outTy := { shape := #[1, c1, h, wOut], dtype := dtype }
        }
        pure steps.size
      else
        pure vW
    else
      let hStep := min h 128
      let rawMaxW := min (128 / sW) (16384 / c1)
      let wStep := if wOut <= 128 && c1 * w <= 16384 then w else (rawMaxW / 32) * 32
      if wStep == 0 || wStep * sW > 128 || c1 * wStep > 16384 || (w > wStep && wStep % 32 != 0) then
        throw s!"DepthToSpace stride=({sH},{sW}) on [1,{c},{h},{w}] cannot be tiled into 64B-aligned <=128 chunks"
      let nH := ceilDiv h hStep
      let nW := ceilDiv w wStep
      let mut hBandRefs : Array Nat := Array.mkEmpty nH
      for hi in [:nH] do
        let y0 := hi * hStep; let y1 := min h (y0 + hStep); let bh := y1 - y0
        let mut wBandRefs : Array Nat := Array.mkEmpty nW
        for wi in [:nW] do
          let x0 := wi * wStep; let x1 := min w (x0 + wStep); let bw := x1 - x0
          steps := steps.push {
            suffix := joinSuffix tagPrefix s!"sl_{hi}_{wi}"
            op := .slice #[0, 0, y0, x0] #[1, c, y1, x1] #[1, 1, 1, 1]
            inputRefs := #[reordRef]
            outTy := { shape := #[1, c, bh, bw], dtype := dtype }
          }
          let slRef := steps.size
          let bTag := joinSuffix tagPrefix s!"w_{hi}_{wi}"
          let (vB, sts') := appendD2SWBlock slRef bh bw bTag (joinSuffix bTag "tr3") steps
          steps := sts'
          wBandRefs := wBandRefs.push vB
        let rowBandRef ←
          if wBandRefs.size == 1 then pure wBandRefs[0]!
          else
            steps := steps.push {
              suffix := joinSuffix tagPrefix s!"wcat_{hi}"
              op := .concat 3
              inputRefs := wBandRefs
              outTy := { shape := #[1, c1, bh, wOut], dtype := dtype }
            }
            pure steps.size
        hBandRefs := hBandRefs.push rowBandRef
      if hBandRefs.size == 1 then pure hBandRefs[0]!
      else
        steps := steps.push {
          suffix := if sH == 1 then tagPrefix else joinSuffix tagPrefix "hcat"
          op := .concat 2
          inputRefs := hBandRefs
          outTy := { shape := #[1, c1, h, wOut], dtype := dtype }
        }
        pure steps.size

  let appendD2SHBlock := fun (curInRef bh : Nat) (tag finalSuf : String) (sts : Array TypedCoreStep) =>
    let r1 := sts.size + 1; let r2 := sts.size + 2; let r3 := sts.size + 3
    let sts' := sts
      |>.push { suffix := joinSuffix tag "hrs1", op := .reshape #[1, sH, cOut * bh, wOut], inputRefs := #[curInRef], outTy := { shape := #[1, sH, cOut * bh, wOut], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[r1], outTy := { shape := #[1, cOut * bh, sH, wOut], dtype := dtype } }
      |>.push { suffix := finalSuf, op := .reshape #[1, cOut, bh * sH, wOut], inputRefs := #[r2], outTy := { shape := #[1, cOut, bh * sH, wOut], dtype := dtype } }
    (r3, sts')

  let outRef ←
    if sH == 1 then
      pure midRef
    else if cOut * h <= 16384 then
      let (ov, sts') := appendD2SHBlock midRef h tagPrefix tagPrefix steps
      steps := sts'
      pure ov
    else
      let hStep2 := max 1 (16384 / cOut)
      let nH2 := ceilDiv h hStep2
      let mut hOutBands : Array Nat := Array.mkEmpty nH2
      for hi in [:nH2] do
        let y0 := hi * hStep2; let y1 := min h (y0 + hStep2); let bh := y1 - y0
        steps := steps.push {
          suffix := joinSuffix tagPrefix s!"hsl_{hi}"
          op := .slice #[0, 0, y0, 0] #[1, c1, y1, wOut] #[1, 1, 1, 1]
          inputRefs := #[midRef]
          outTy := { shape := #[1, c1, bh, wOut], dtype := dtype }
        }
        let slRef := steps.size
        let hTag := joinSuffix tagPrefix s!"h_{hi}"
        let (ovB, sts') := appendD2SHBlock slRef bh hTag (joinSuffix hTag "out") steps
        steps := sts'
        hOutBands := hOutBands.push ovB
      steps := steps.push {
        suffix := tagPrefix
        op := .concat 2
        inputRefs := hOutBands
        outTy := { shape := #[1, cOut, hOut, wOut], dtype := dtype }
      }
      pure steps.size
  pure (outRef, steps)

/-- Standalone square `DepthToSpace` `TypedCoreStep` builder. -/
def lowerDepthToSpaceSteps (dtype : DType) (plan : DepthToSpacePlan) :
    Except String (Array TypedCoreStep) := do
  if plan.isElided then return #[]
  let (_, steps) ← appendRectDepthToSpaceSteps 0 dtype plan.c plan.h plan.w plan.b plan.b plan.mode "" #[]
  pure steps

/-- Standalone rectangular `DepthToSpace` `TypedCoreStep` builder (used by `ConvTranspose` too). -/
def lowerRectDepthToSpaceSteps (dtype : DType) (c h w sH sW : Nat) (mode : DepthToSpaceMode)
    (tagPrefix : String := "") : Except String (Array TypedCoreStep) := do
  let (_, steps) ← appendRectDepthToSpaceSteps 0 dtype c h w sH sW mode tagPrefix #[]
  pure steps

/-- Pure validated plan for ONNX `SpaceToDepth`. -/
structure SpaceToDepthPlan where
  c : Nat
  h : Nat
  w : Nat
  b : Nat
  outShape : Array Nat
  isElided : Bool
  deriving BEq, Inhabited

/-- Pure fail-closed ONNX `SpaceToDepth` planner. -/
def planSpaceToDepthOp (inShape : Array Nat) (blocksizeAttr? : Option Int) :
    Except String SpaceToDepthPlan := do
  if inShape.size != 4 || inShape[0]! != 1 then
    throw s!"SpaceToDepth requires 4D [1,C,H,W] input, got {inShape.toList}"
  let c := inShape[1]!; let h := inShape[2]!; let w := inShape[3]!
  if c == 0 || h == 0 || w == 0 then
    throw s!"SpaceToDepth input dims [1,{c},{h},{w}] must all be > 0"
  let some bs := blocksizeAttr?
    | throw "SpaceToDepth missing required 'blocksize' attribute"
  if bs <= 0 then
    throw s!"SpaceToDepth blocksize={bs} must be >= 1"
  let b := bs.toNat
  if h % b != 0 || w % b != 0 then
    throw s!"SpaceToDepth input spatial dims ({h}x{w}) not divisible by blocksize={b}"
  pure {
    c := c, h := h, w := w, b := b
    outShape := #[1, b * b * c, h / b, w / b]
    isElided := b == 1
  }

/-- Pure `SpaceToDepth` `TypedCoreStep` builder matching legacy `emitSpaceToDepthIR` bit-for-bit. -/
def lowerSpaceToDepthSteps (dtype : DType) (plan : SpaceToDepthPlan) : Array TypedCoreStep := Id.run do
  if plan.isElided then return #[]
  let c := plan.c; let h := plan.h; let w := plan.w; let b := plan.b
  let hOut := h / b
  let wOut := w / b
  let cMid := b * c
  let cOut := b * b * c
  let mut steps : Array TypedCoreStep := #[]

  let appendS2DWBlock := fun (curInRef bh bw : Nat) (tag : String) (sts0 : Array TypedCoreStep) => Id.run do
    let bwOut := bw / b
    let mut sts := sts0
    sts := sts.push {
      suffix := joinSuffix tag "tr1"
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[curInRef]
      outTy := { shape := #[1, c, bw, bh], dtype := dtype }
    }
    let r1 := sts.size
    let rMid ←
      if c * bwOut <= 16384 then
        let r2 := sts.size + 1; let r3 := sts.size + 2; let r4 := sts.size + 3
        sts := sts
          |>.push { suffix := joinSuffix tag "rs1", op := .reshape #[1, c * bwOut, b, bh], inputRefs := #[r1], outTy := { shape := #[1, c * bwOut, b, bh], dtype := dtype } }
          |>.push { suffix := joinSuffix tag "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[r2], outTy := { shape := #[1, b, c * bwOut, bh], dtype := dtype } }
          |>.push { suffix := joinSuffix tag "rs2", op := .reshape #[1, cMid, bwOut, bh], inputRefs := #[r3], outTy := { shape := #[1, cMid, bwOut, bh], dtype := dtype } }
        pure r4
      else
        let mut bxSlices : Array Nat := Array.mkEmpty b
        let slTy : TensorType := { shape := #[1, c, bwOut, bh], dtype := dtype }
        for bx in [:b] do
          sts := sts.push {
            suffix := joinSuffix tag s!"slx_{bx}"
            op := .slice #[0, 0, bx, 0] #[1, c, bw, bh] #[1, 1, b, 1]
            inputRefs := #[r1]
            outTy := slTy
          }
          bxSlices := bxSlices.push sts.size
        sts := sts.push {
          suffix := joinSuffix tag "catx"
          op := .concat 1
          inputRefs := bxSlices
          outTy := { shape := #[1, cMid, bwOut, bh], dtype := dtype }
        }
        pure sts.size
    sts := sts.push {
      suffix := joinSuffix tag "tr3"
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[rMid]
      outTy := { shape := #[1, cMid, bh, bwOut], dtype := dtype }
    }
    return (sts.size, sts)

  let mut midRef : Nat := 0
  if h <= 128 && wOut <= 128 then
    let (vW, sts') := appendS2DWBlock 0 h w "w" steps
    steps := sts'; midRef := vW
  else
    let hStep := min h 128
    let wStep := if wOut <= 128 then w else 128 * b
    let nH := ceilDiv h hStep
    let nW := ceilDiv w wStep
    let mut hBandRefs : Array Nat := Array.mkEmpty nH
    for hi in [:nH] do
      let y0 := hi * hStep; let y1 := min h (y0 + hStep); let bh := y1 - y0
      let mut wBandRefs : Array Nat := Array.mkEmpty nW
      for wi in [:nW] do
        let x0 := wi * wStep; let x1 := min w (x0 + wStep); let bw := x1 - x0
        steps := steps.push {
          suffix := s!"sl_{hi}_{wi}"
          op := .slice #[0, 0, y0, x0] #[1, c, y1, x1] #[1, 1, 1, 1]
          inputRefs := #[0]
          outTy := { shape := #[1, c, bh, bw], dtype := dtype }
        }
        let slRef := steps.size
        let (vB, sts') := appendS2DWBlock slRef bh bw s!"w_{hi}_{wi}" steps
        steps := sts'
        wBandRefs := wBandRefs.push vB
      let mut rowBandRef := wBandRefs[0]!
      if wBandRefs.size > 1 then
        steps := steps.push {
          suffix := s!"wcat_{hi}"
          op := .concat 3
          inputRefs := wBandRefs
          outTy := { shape := #[1, cMid, bh, wOut], dtype := dtype }
        }
        rowBandRef := steps.size
      hBandRefs := hBandRefs.push rowBandRef
    if hBandRefs.size == 1 then
      midRef := hBandRefs[0]!
    else
      steps := steps.push {
        suffix := "hcat"
        op := .concat 2
        inputRefs := hBandRefs
        outTy := { shape := #[1, cMid, h, wOut], dtype := dtype }
      }
      midRef := steps.size

  if cMid * hOut <= 16384 then
    let u1 := steps.size + 1; let u2 := steps.size + 2
    steps := steps
      |>.push { suffix := "hrs1", op := .reshape #[1, cMid * hOut, b, wOut], inputRefs := #[midRef], outTy := { shape := #[1, cMid * hOut, b, wOut], dtype := dtype } }
      |>.push { suffix := "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[u1], outTy := { shape := #[1, b, cMid * hOut, wOut], dtype := dtype } }
      |>.push { suffix := "", op := .reshape #[1, cOut, hOut, wOut], inputRefs := #[u2], outTy := { shape := #[1, cOut, hOut, wOut], dtype := dtype } }
  else
    let mut bySlices : Array Nat := Array.mkEmpty b
    let slTy : TensorType := { shape := #[1, cMid, hOut, wOut], dtype := dtype }
    for byIdx in [:b] do
      steps := steps.push {
        suffix := s!"sly_{byIdx}"
        op := .slice #[0, 0, byIdx, 0] #[1, cMid, h, wOut] #[1, 1, b, 1]
        inputRefs := #[midRef]
        outTy := slTy
      }
      bySlices := bySlices.push steps.size
    steps := steps.push {
      suffix := ""
      op := .concat 1
      inputRefs := bySlices
      outTy := { shape := #[1, cOut, hOut, wOut], dtype := dtype }
    }
  return steps

/-- Validated ONNX `Resize` / `Upsample` interpolation mode. -/
inductive ResizeMode where
  | nearest
  | linear
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Validated ONNX `Resize` / `Upsample` coordinate transformation mode. -/
inductive ResizeCoordMode where
  | halfPixel
  | pytorchHalfPixel
  | asymmetric
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pure validated plan for ONNX `Resize` and `Upsample`. -/
structure ResizePlan where
  mode : ResizeMode
  coordMode : ResizeCoordMode
  c : Nat
  h : Nat
  w : Nat
  sh : Nat
  sw : Nat
  outShape : Array Nat
  isElided : Bool
  deriving BEq, Inhabited

/-- Parse an exact positive integer scale factor in `[1, 65535]`. -/
def parseIntScaleWave5 (opName : String) (f : Float) (axLbl : String) : Except String Nat := do
  if f.isNaN || f.isInf || f < 1.0 || f > 65535.0 then
    throw s!"{opName} {axLbl} scale {f} must be an exact positive integer in [1, 65535]"
  let n := f.toUInt64.toNat
  if f != Float.ofNat n || n == 0 then
    throw s!"{opName} {axLbl} scale {f} must be an exact positive integer"
  pure n

/-- Pure fail-closed ONNX `Resize` / `Upsample` planner. -/
def planResizeOp (isUpsample : Bool) (inShape : Array Nat) (attrs : Array OnnxAttribute)
    (hasRoi : Bool) (scales? : Option (Array Float)) (sizes? : Option (Array Int)) :
    Except String ResizePlan := do
  let opName := if isUpsample then "Upsample" else "Resize"
  if inShape.size != 4 || inShape[0]! != 1 then
    throw s!"{opName} requires 4D [1,C,H,W] input, got {inShape.toList}"
  let c := inShape[1]!; let h := inShape[2]!; let w := inShape[3]!
  if c == 0 || h == 0 || w == 0 then
    throw s!"{opName} input dims [1,{c},{h},{w}] must all be > 0"
  let modeStr := asciiToLower (← attrStringCheckedWave2 attrs "mode" "nearest")
  let mode ← match modeStr with
    | "nearest" => pure ResizeMode.nearest
    | "linear"  => pure ResizeMode.linear
    | other     => throw s!"{opName} mode '{other}' is not supported (only mode='nearest' and mode='linear' are supported)"
  let coordMode ←
    if !isUpsample then
      if hasRoi then
        throw "Resize non-empty roi input is not supported"
      if let some axAttr := attrIntsWave5? attrs "axes" then
        if !axAttr.isEmpty then
          throw s!"Resize non-empty axes attribute {axAttr.toList} is not supported"
      if attrIntWave5 attrs "exclude_outside" 0 != 0 then
        throw "Resize exclude_outside != 0 is not supported"
      if attrIntWave5 attrs "antialias" 0 != 0 then
        throw "Resize antialias != 0 is not supported"
      let policy := asciiToLower (← attrStringCheckedWave2 attrs "keep_aspect_ratio_policy" "")
      if !policy.isEmpty && policy != "stretch" then
        throw s!"Resize keep_aspect_ratio_policy '{policy}' is not supported (only 'stretch' is supported)"
      let cmStr := asciiToLower (← attrStringCheckedWave2 attrs "coordinate_transformation_mode" "half_pixel")
      match mode with
      | .nearest =>
        let nearMode := asciiToLower (← attrStringCheckedWave2 attrs "nearest_mode" "round_prefer_floor")
        match cmStr with
        | "half_pixel" =>
          if nearMode == "round_prefer_floor" || nearMode == "round_prefer_ceil" then pure ResizeCoordMode.halfPixel
          else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
        | "pytorch_half_pixel" =>
          if nearMode == "round_prefer_floor" || nearMode == "round_prefer_ceil" then pure ResizeCoordMode.pytorchHalfPixel
          else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
        | "asymmetric" =>
          if nearMode == "floor" then pure ResizeCoordMode.asymmetric
          else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
        | _ =>
          throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
      | .linear =>
        match cmStr with
        | "half_pixel" => pure ResizeCoordMode.halfPixel
        | "pytorch_half_pixel" => pure ResizeCoordMode.pytorchHalfPixel
        | "asymmetric" => pure ResizeCoordMode.asymmetric
        | _ =>
          throw s!"Resize linear coordinate_transformation_mode='{cmStr}' is not supported (supported: 'half_pixel', 'pytorch_half_pixel', 'asymmetric')"
    else
      pure ResizeCoordMode.asymmetric
  let (sh, sw) ←
    if isUpsample then
      let some scVals := scales? <|> attrFloatsWave5? attrs "scales"
        | throw "Upsample missing scales"
      if scVals.size != 4 then throw s!"Upsample scales length {scVals.size} != 4"
      let sn ← parseIntScaleWave5 opName scVals[0]! "N"
      let sc ← parseIntScaleWave5 opName scVals[1]! "C"
      let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
      let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
      if sn != 1 || sc != 1 then
        throw s!"Upsample only supports spatial (H,W) scaling (got N={sn}, C={sc})"
      pure (sh1, sw1)
    else
      match scales?, sizes? with
      | some _, some _ =>
        throw "Resize cannot specify both 'scales' (input 2) and 'sizes' (input 3)"
      | none, some szs =>
        if szs.size != 4 then throw s!"Resize sizes length {szs.size} != 4"
        if szs[0]! != 1 || szs[1]! != (c : Int) || szs[2]! <= 0 || szs[3]! <= 0 then
          throw s!"Resize sizes {szs.toList} incompatible with input [1,{c},{h},{w}]"
        let oh := szs[2]!.toNat; let ow := szs[3]!.toNat
        if oh % h != 0 || ow % w != 0 then
          throw s!"Resize {modeStr} sizes ({oh}x{ow}) must be integer multiples of input ({h}x{w})"
        pure (oh / h, ow / w)
      | some scVals, none =>
        if scVals.size != 4 then throw s!"Resize scales length {scVals.size} != 4"
        let sn ← parseIntScaleWave5 opName scVals[0]! "N"
        let sc ← parseIntScaleWave5 opName scVals[1]! "C"
        let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
        let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
        if sn != 1 || sc != 1 then
          throw s!"Resize only supports spatial (H,W) scaling (got N={sn}, C={sc})"
        pure (sh1, sw1)
      | none, none =>
        throw "Resize requires either constant 'scales' (input 2) or 'sizes' (input 3)"
  if sh * h > 65535 || sw * w > 65535 then
    throw s!"{opName} output spatial dims ({sh * h}x{sw * w}) exceed maximum 65535"
  let isElided := sh == 1 && sw == 1
  if !isElided && mode == .linear then
    if !((sh == 2 && sw == 2) || (sh == 2 && sw == 1) || (sh == 1 && sw == 2)) then
      throw s!"{opName} mode='linear' only supports 2x spatial upsampling (scales (2,2), (2,1), or (1,2)), got ({sh},{sw})"
  pure {
    mode := mode
    coordMode := coordMode
    c := c, h := h, w := w
    sh := sh, sw := sw
    outShape := #[1, c, h * sh, w * sw]
    isElided := isElided
  }

/-- Exact dyadic 1D bilinear 2× tap weights scaled by 4 (quarters):
    - scale 1 -> `[[4]]` (`[1.0]`)
    - `asymmetric` scale 2 -> `[[4, 0], [2, 2]]` (`[1.0, 0.0]`, `[0.5, 0.5]`)
    - `halfPixel`/`pytorchHalfPixel` scale 2 -> `[[1, 3, 0], [0, 3, 1]]` (`[0.25, 0.75, 0.0]`, `[0.0, 0.75, 0.25]`). -/
def bilinear2xAxisQuarters (coordMode : ResizeCoordMode) (s : Nat) : Array (Array Nat) :=
  if s == 1 then #[#[4]]
  else match coordMode with
    | .asymmetric => #[#[4, 0], #[2, 2]]
    | .halfPixel | .pytorchHalfPixel => #[#[1, 3, 0], #[0, 3, 1]]

/-- Exact dyadic 2D bilinear 2× kernel weights scaled by 16 (sixteenths) for phase `(byIdx, bxIdx)`. -/
def bilinear2xPhaseSixteenths (coordMode : ResizeCoordMode) (sh sw byIdx bxIdx : Nat) : List Nat :=
  let wy := (bilinear2xAxisQuarters coordMode sh).getD byIdx #[4]
  let wx := (bilinear2xAxisQuarters coordMode sw).getD bxIdx #[4]
  wy.toList.flatMap fun qy => wx.toList.map fun qx => qy * qx

/-- Pure nearest-neighbor `Resize`/`Upsample` `TypedCoreStep` builder matching legacy
    `decodeResizeNodeIR` bit-for-bit (including `{lbl}_...` suffixes and `<= 128` T-mode tiling). -/
def lowerNearestResizeSteps (dtype : DType) (plan : ResizePlan) :
    Except String (Array TypedCoreStep) := do
  if plan.isElided then return #[]
  let c := plan.c; let h := plan.h; let w := plan.w
  let sh := plan.sh; let sw := plan.sw
  let mut steps : Array TypedCoreStep := #[]

  let appendWUpsampleBlock := fun (inRef bh bw : Nat) (tag : String) (sts : Array TypedCoreStep) =>
    let r1 := sts.size + 1; let r2 := sts.size + 2; let r3 := sts.size + 3
    let r4 := sts.size + 4; let r5 := sts.size + 5
    let sts' := sts
      |>.push { suffix := joinSuffix tag "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[inRef], outTy := { shape := #[1, c, bw, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "rs1", op := .reshape #[1, c * bw, 1, bh], inputRefs := #[r1], outTy := { shape := #[1, c * bw, 1, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "cat", op := .concat 2, inputRefs := Array.replicate sw r2, outTy := { shape := #[1, c * bw, sw, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "rs2", op := .reshape #[1, c, sw * bw, bh], inputRefs := #[r3], outTy := { shape := #[1, c, sw * bw, bh], dtype := dtype } }
      |>.push { suffix := joinSuffix tag "tr2", op := .transpose #[0, 1, 3, 2], inputRefs := #[r4], outTy := { shape := #[1, c, bh, sw * bw], dtype := dtype } }
    (r5, sts')

  let mut curRef : Nat := 0
  let mut curW := w
  if sw > 1 then
    if h <= 128 && sw * w <= 128 then
      let (vW, sts') := appendWUpsampleBlock curRef h w "w" steps
      curRef := vW; steps := sts'; curW := sw * w
    else
      let hStep := min h 128
      let rawMaxW := 128 / sw
      let wStep := if sw * w <= 128 then w else (rawMaxW / 32) * 32
      if wStep == 0 || sw * wStep > 128 || (w > wStep && wStep % 32 != 0) then
        throw s!"Resize W scale {sw} with W={w} cannot be tiled into 64B-aligned <=128 chunks"
      let nH := ceilDiv h hStep
      let nW := ceilDiv w wStep
      let mut hBandRefs : Array Nat := Array.mkEmpty nH
      for hi in [:nH] do
        let y0 := hi * hStep; let y1 := min h (y0 + hStep); let bh := y1 - y0
        let mut wBandRefs : Array Nat := Array.mkEmpty nW
        for wi in [:nW] do
          let x0 := wi * wStep; let x1 := min w (x0 + wStep); let bw := x1 - x0
          steps := steps.push {
            suffix := s!"sl_{hi}_{wi}"
            op := .slice #[0, 0, y0, x0] #[1, c, y1, x1] #[1, 1, 1, 1]
            inputRefs := #[curRef]
            outTy := { shape := #[1, c, bh, bw], dtype := dtype }
          }
          let slRef := steps.size
          let (vB, sts') := appendWUpsampleBlock slRef bh bw s!"w_{hi}_{wi}" steps
          steps := sts'
          wBandRefs := wBandRefs.push vB
        let rowBandRef ←
          if wBandRefs.size == 1 then pure wBandRefs[0]!
          else
            steps := steps.push {
              suffix := s!"wcat_{hi}"
              op := .concat 3
              inputRefs := wBandRefs
              outTy := { shape := #[1, c, bh, sw * w], dtype := dtype }
            }
            pure steps.size
        hBandRefs := hBandRefs.push rowBandRef
      curRef ←
        if hBandRefs.size == 1 then pure hBandRefs[0]!
        else
          steps := steps.push {
            suffix := "hcat"
            op := .concat 2
            inputRefs := hBandRefs
            outTy := { shape := #[1, c, h, sw * w], dtype := dtype }
          }
          pure steps.size
      curW := sw * w
  if sh > 1 then
    let u1 := steps.size + 1; let u2 := steps.size + 2
    steps := steps
      |>.push { suffix := "hrs1", op := .reshape #[1, c * h, 1, curW], inputRefs := #[curRef], outTy := { shape := #[1, c * h, 1, curW], dtype := dtype } }
      |>.push { suffix := "hdup", op := .concat 2, inputRefs := Array.replicate sh u1, outTy := { shape := #[1, c * h, sh, curW], dtype := dtype } }
      |>.push { suffix := "", op := .reshape #[1, c, sh * h, curW], inputRefs := #[u2], outTy := { shape := #[1, c, sh * h, curW], dtype := dtype } }
  pure steps

/-- Pure bilinear 2× `Resize`/`Upsample` `TypedCoreStep` builder matching legacy
    `emitBilinearResize2xIR` bit-for-bit (including `{lbl}_pad`, `{lbl}_w_{by}_{bx}`,
    `{lbl}_p_{by}_{bx}`, `{lbl}_pcat`, and DCR `DepthToSpace` suffixes). -/
def lowerBilinearResize2xSteps (dtype : DType) (plan : ResizePlan) :
    Except String (Array TypedCoreStep) := do
  if plan.isElided then return #[]
  let c := plan.c; let h := plan.h; let w := plan.w
  let sh := plan.sh; let sw := plan.sw
  let isAsym := plan.coordMode == .asymmetric
  let pT := if !isAsym && sh == 2 then 1 else 0
  let pB := if sh == 2 then 1 else 0
  let pL := if !isAsym && sw == 2 then 1 else 0
  let pR := if sw == 2 then 1 else 0
  let kh := if sh == 1 then 1 else if isAsym then 2 else 3
  let kw := if sw == 1 then 1 else if isAsym then 2 else 3
  let wyArr := bilinear2xAxisQuarters plan.coordMode sh
  let wxArr := bilinear2xAxisQuarters plan.coordMode sw

  let (padRef, steps1) := appendSpatialPadSteps 0 dtype c h w pT pL pB pR .edge f16PosZero
    "pad" false #[]
  let mut steps := steps1
  let groups := if c > 1 then c else 1
  let phaseTy : TensorType := { shape := #[1, c, h, w], dtype := dtype }
  let wTy : TensorType := { shape := #[c, 1, kh, kw], dtype := .f32 }
  let mut phaseRefs : Array Nat := Array.mkEmpty (sh * sw)

  for byIdx in [:sh] do
    let wy := wyArr[byIdx]!
    for bxIdx in [:sw] do
      if isAsym && byIdx == 0 && bxIdx == 0 then
        phaseRefs := phaseRefs.push 0
      else
        let wx := wxArr[bxIdx]!
        let wVals : Array Float := Id.run do
          let mut arr := Array.mkEmpty (c * kh * kw)
          for _ in [:c] do
            for ky in [:kh] do
              let qy := wy[ky]!
              for kx in [:kw] do
                let qx := wx[kx]!
                arr := arr.push (Float.ofNat (qy * qx) / 16.0)
          return arr
        steps := steps.push {
          suffix := s!"w_{byIdx}_{bxIdx}"
          op := .const (.f32 wVals)
          inputRefs := #[]
          outTy := wTy
        }
        let wRef := steps.size
        steps := steps.push {
          suffix := s!"p_{byIdx}_{bxIdx}"
          op := .conv kh kw 1 1 #[0, 0, 0, 0] groups false .none
          inputRefs := #[padRef, wRef]
          outTy := phaseTy
        }
        phaseRefs := phaseRefs.push steps.size

  let cPoly := sh * sw * c
  steps := steps.push {
    suffix := "pcat"
    op := .concat 1
    inputRefs := phaseRefs
    outTy := { shape := #[1, cPoly, h, w], dtype := dtype }
  }
  let catRef := steps.size
  let (_, stepsFinal) ← appendRectDepthToSpaceSteps catRef dtype cPoly h w sh sw .dcr "" steps
  pure stepsFinal

-- ============================================================================
-- 8. Unified Wave 5 Classifier & Canonical Sorted Registry List
-- ============================================================================

/-- Unified Wave 5 ONNX operator classifier across all 5 structural/view/layout families. -/
inductive Wave5Op where
  | constant
  | viewCore (k : ViewCoreOpKind)
  | partition (k : PartitionOpKind)
  | repPad (k : RepPadOpKind)
  | spatialLayout (k : SpatialLayoutOpKind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a unified `Wave5Op`, if supported. -/
def parseWave5Op? (opType : String) : Option Wave5Op :=
  if isVerifiedConstantOp opType then some .constant
  else if let some k := parseViewCoreOp? opType then some (.viewCore k)
  else if let some k := parsePartitionOp? opType then some (.partition k)
  else if let some k := parseRepPadOp? opType then some (.repPad k)
  else if let some k := parseSpatialLayoutOp? opType then some (.spatialLayout k)
  else none

/-- Strictly sorted canonical list of all 16 Wave 5 ONNX `op_type`s dispatched through the
    proof-gated Wave 5 verified lowering registry. Strictly disjoint from Wave 1's
    `verifiedOnnxOps`, Wave 2's `verifiedOnnxOpsWave2`, Wave 3's `verifiedOnnxOpsWave3`,
    Wave 4's `verifiedOnnxOpsWave4`, and `Vane/Frontend/legacy-onnx-ops.txt`. -/
def verifiedOnnxOpsWave5 : Array String := #[
  "Concat",
  "Constant",
  "DepthToSpace",
  "Expand",
  "Flatten",
  "Pad",
  "Reshape",
  "Resize",
  "Slice",
  "SpaceToDepth",
  "Split",
  "Squeeze",
  "Tile",
  "Transpose",
  "Unsqueeze",
  "Upsample"
]

end Vane.Frontend.VerifiedOpWave5
