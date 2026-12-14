module

public import Vane.Frontend.Onnx
public import Vane.Spec.CoreFp16Sem
public import Vane.Backend.Partition
public import Vane.Backend.SpatialTile

@[expose] public section

/-!
# Whole-Graph Static-Shape FP16 ONNX Semantics (`Vane.Spec.OnnxGraphSem`)

Defines the ground-truth static-shape FP16 ONNX graph semantics (`evalOnnxBytes` /
`evalOnnxGraph`), explicit input validity (`ValidOnnxInputs`), and explicit FP16 / ANE
`neNorm` input domain predicates (`InputsNonNaN`, `InputsNeNorm`) for the single unbroken
end-to-end ONNX → HWX soundness theorem `Vane.Spec.S_compileOnnxBytes_e2e_sound`.

Supported operators & features (added via Lane A spec commits):
- Static self-contained FP16 initializers (`raw_data` or `int32_data`, default data location).
- `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`: `NaN → NaN`, `-0.0`/negative → `+0.0`).
- `Clip`: exact IEEE-754 binary16 `Clip(X, min, max)` with rank-0 FP16 scalar bounds (`onnxFp16Clip`).
- `Sigmoid`: exact ANE NE LUT FP16 sigmoid (`evalCoreLutVal (.lut .sigmoid)` on 4D `[1, C, H, W]` or
  2D `[1, C]`).
- `HardSigmoid`: exact ANE NE LUT FP16 hard-sigmoid (`evalCoreLutVal (.lut (.hardSigmoid alpha 0.5))`,
  finite `alpha > 0` with non-zero FP16 `alpha / 0.2`, `beta = 0.5`, on 4D `[1, C, H, W]` or 2D `[1, C]`).
- `HardSwish`: exact 2-step composition `h = HardSigmoid(x; alpha = 1/6, beta = 0.5)` followed by
  `Mul(x, h)` (`evalCoreLutVal` + `evalCoreBinaryVal .mul` on 4D `[1, C, H, W]` or 2D `[1, C]`).
- `Sub` / `Add` / `Mul`: exact ANE PE FP16 elementwise subtraction/addition/multiplication
  (`evalCoreBinaryVal .sub/.add/.mul` / `peF16Binary` with NumPy right-aligned broadcasting).
- `Conv`: exact ANE NE Q15.16 FP16 2D convolution (`evalCoreConvVal`, dense & depthwise,
  optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, `dilations = [1, 1]`).
- `GlobalAveragePool`: exact ANE PE FP16 spatial mean reduction `[1, C, H, W] → [1, C, 1, 1]`
  (`evalCoreReduceVal .mean #[2, 3] true 0`).
- `MaxPool` / `AveragePool`: exact ANE FP16 2D spatial pooling (`evalCorePoolVal`,
  `1 ≤ kh ≤ 15, 1 ≤ kw ≤ 8`, `sh, sw ∈ {1, 2}`, `dilations = [1, 1]`, `ceil_mode ∈ {0, 1}`,
  `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding with `ceil_mode = 1` restricted to `NOTSET`,
  `storage_order = 0` for `MaxPool`, `count_include_pad ∈ {0, 1}` for `AveragePool` with
  `count_include_pad = 0` required whenever `ceil_mode = 1` adds extra trailing padding).
- `Concat`: exact 4D channel-axis concatenation (`Vane.IR.evalConcat 1`, `axis ∈ {1, -3}`,
  `≥ 2` inputs `[1, Ci, H, W]` with identical `H, W ≥ 1` and `1 ≤ Σ Ci ≤ 65535`).
- `Flatten`: exact zero-cost view reshape `[1, C, 1, 1] → [1, C]` (`axis ∈ {0, 1, -4, -3}`).
- `Gemm`: exact ANE NE Q15.16 FP16 linear projection `Y = A * B^T (+ C)` (`alpha = 1.0`,
  `beta = 1.0`, `transA = 0`, `transB = 1`, `A:[1, Cin]`, `B:[Cout, Cin]`, optional `C:[Cout]`)
  and general 2D dynamic matmul `Y = alpha * (A * B)` (`transA = 0`, `transB = 0`, `beta = 1.0`,
  no `C`, exact finite non-zero FP16 `alpha`, `2 ≤ M ≤ 2048, 2 ≤ K ≤ 32768, 1 ≤ N ≤ 65535`).
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.Frontend.Onnx
open Vane.Spec.Machine

-- ============================================================================
-- 1. Compilation Options (Visible to Both `compileOnnxBytes` and `evalOnnxBytes`)
-- ============================================================================

/-- Compilation options for `compileOnnxBytes`.
    Commit 1 restricts compilation to self-contained static-shape FP16 `.onnx` bytes
    (no external SafeTensors or shape overrides). -/
structure CompileOnnxOpts where
  target : Target := .h17
  placement : EdgePlacementMode := .auto
  stripMode : StripMode := .off
  partitionMode : PartitionMode := .off
  spatialTileMode : SpatialTileMode := .off
  allowWStrip : Bool := false
  deriving Repr, BEq, Inhabited

-- ============================================================================
-- 2. Exact IEEE-754 FP16 ONNX Scalar Semantics & Input Domain Predicates
-- ============================================================================

/-- Exact IEEE-754 binary16 ONNX `Relu(x) = max(+0.0, x)`:
    - `NaN → NaN` (preserves input NaN bit pattern; honest IEEE ONNX semantics,
      distinct from ANE `neRelu` which maps `NaN → ±Inf` via `neNorm`)
    - `-0.0` and all negative values (including `-Inf`) → `+0.0` (`0x0000`)
      (matches IEEE-754 `maximum(+0.0, x)` and ANE `neRelu`; note that ONNX Runtime's
      CPUExecutionProvider preserves `-0.0` (`0x8000`) on `-0.0`, a 0-ULP zero-sign
      difference checked explicitly in `tests/ort_diff_test.py`)
    - `+0.0` and all positive values (including `+Inf`) → `x` -/
def onnxFp16Relu (u : UInt16) : UInt16 :=
  if isF16NaN u then u
  else if (u &&& 0x8000) != 0 then 0x0000
  else u

/-- Exact IEEE-754 binary16 elementwise `Clip(u, lo, hi)` for finite normalized FP16 bounds
    `lo ≤ hi` (preserving NaNs as NaN, normalizing `-0.0` to `+0.0`, and agreeing bit-for-bit
    with ANE `f16Clamp (neNorm u) lo hi` on all non-NaN inputs). -/
def onnxFp16Clip (lo hi u : UInt16) : UInt16 :=
  if isF16NaN u then u
  else f16Clamp (neNorm u) lo hi

/-- Resolve and validate scalar FP16 `Clip` bounds `(loWord, hiWord)` into a supported
    `Lut.NeActSpec` (`.lut .relu6` for `[0.0, 6.0]`, or `.lut (.clip loF hiF)` for general
    finite normalized bounds `lo ≤ hi`) together with the normalized `(lo, hi)` words. -/
def resolveOnnxClip (loWord hiWord : UInt16) : Except String (Lut.NeActSpec × UInt16 × UInt16) := do
  if !Float16.f16IsFinite loWord || !Float16.f16IsFinite hiWord then
    throw s!"Clip: bounds must be finite FP16 (got min={loWord}, max={hiWord})"
  let lo := neNorm loWord
  let hi := neNorm hiWord
  if !isFiniteNormF16 lo || !isFiniteNormF16 hi then
    throw s!"Clip: normalized bounds must be finite FP16 (got min={lo}, max={hi})"
  if !(f16Ord lo ≤ f16Ord hi) then
    throw s!"Clip: min ({lo}) > max ({hi}) is unsupported"
  if lo == 0x0000 && hi == 0x4600 then
    pure (.lut .relu6, lo, hi)
  else
    let spec : Lut.NeActSpec := .lut (.clip (Float16.f16ToFloat lo) (Float16.f16ToFloat hi))
    match extractNeActOp? spec with
    | some (.clip lo' hi') =>
      if lo' == lo && hi' == hi then
        pure (spec, lo, hi)
      else
        throw s!"Clip: round-trip bound mismatch ({lo}, {hi}) vs ({lo'}, {hi'})"
    | _ =>
      throw s!"Clip: unsupported bounds ({lo}, {hi})"

/-- Every populated FP16 cell across all runtime input surfaces is non-NaN. -/
def InputsNonNaN (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∀ (i : Fin inputs.size) (j : Fin (inputs[i]'i.isLt).size) (u : UInt16),
    (inputs[i]'i.isLt)[j]'j.isLt = some u → isF16NaN u = false

/-- Every populated FP16 cell across all runtime input surfaces is a fixed point of `neNorm`
    (no NaN and no `-0.0`). -/
def InputsNeNorm (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∀ (i : Fin inputs.size) (j : Fin (inputs[i]'i.isLt).size) (u : UInt16),
    (inputs[i]'i.isLt)[j]'j.isLt = some u → neNorm u = u

-- ============================================================================
-- 3. Static-Shape FP16 ONNX Graph Validation & Surface <-> Tensor Bridges
-- ============================================================================

/-- Lift a general 2D matrix shape `[M, K]` (`M ≥ 2, K ≥ 1`) to the canonical single-head 3D
    CoreIR shape `[1, M, K]`, leaving all other shapes (including `[1, C]`, 3D `[H, M, K]`,
    and 4D `[1, C, H, W]`) unchanged. -/
def onnxShapeToCoreShape : List Nat → List Nat
  | [m, k] => if m >= 2 && k >= 1 then [1, m, k] else [m, k]
  | sh => sh

/-- Map a supported static ONNX tensor shape to its canonical physical 4D `TensorDims`, checking
    `logicalToDims?` first and falling back to `logicalToDims? (onnxShapeToCoreShape sh)` for
    general 2D matrices `[M, K]` (`M ≥ 2, K ≥ 1`). -/
def onnxShapeToDims? (sh : List Nat) : Option TensorDims :=
  match logicalToDims? sh with
  | some d => some d
  | none => logicalToDims? (onnxShapeToCoreShape sh)

@[simp] theorem onnxShapeToDims?_of_logicalToDims? {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : onnxShapeToDims? sh = some d := by
  simp [onnxShapeToDims?, h]

theorem shapeProd_onnxShapeToCoreShape (sh : List Nat) :
    shapeProd (onnxShapeToCoreShape sh) = shapeProd sh := by
  unfold onnxShapeToCoreShape
  split
  · split <;> simp [shapeProd]
  · rfl

theorem onnxShapeToCoreShape_of_logicalToDims? {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : onnxShapeToCoreShape sh = sh := by
  unfold logicalToDims? at h
  split at h
  · rfl
  · rfl
  · simp [onnxShapeToCoreShape]
  · cases h

theorem onnxShapeToDims?_eq_logicalToDims?_core (sh : List Nat) :
    onnxShapeToDims? sh = logicalToDims? (onnxShapeToCoreShape sh) := by
  unfold onnxShapeToDims?
  cases h : logicalToDims? sh with
  | none => rfl
  | some d =>
    rw [onnxShapeToCoreShape_of_logicalToDims? h, h]

/-- Validated static FP16 ONNX graph input descriptor. -/
structure OnnxInputSpec where
  name : String
  shape : List Nat
  dims : TensorDims
  shapeValid : onnxShapeToDims? shape = some dims

/-- Parse a static strictly-positive ONNX `TensorShapeProto` dimension list. -/
def parseStaticOnnxShape : List OnnxDim → Except String (List Nat)
  | [] => .ok []
  | d :: rest =>
    if !d.hasValue || !d.param.isEmpty then
      .error s!"dynamic ONNX dimension '{d.param}' is unsupported (static shapes required)"
    else if d.value <= 0 then
      .error s!"non-positive ONNX dimension {d.value} is unsupported"
    else
      match parseStaticOnnxShape rest with
      | .ok tail => .ok (d.value.toNat :: tail)
      | .error e => .error e

/-- Parse and validate one static-shape FP16 ONNX graph input `ValueInfoProto`. -/
def parseOnnxInputSpec (vi : OnnxValueInfo) : Except String OnnxInputSpec := do
  if vi.name.isEmpty then
    throw "ONNX graph input has empty name"
  if vi.elemType != onnxFloat16 then
    throw s!"ONNX input '{vi.name}' has elem_type {vi.elemType} (only FLOAT16=10 is supported)"
  if !vi.hasShape then
    throw s!"ONNX input '{vi.name}' is missing static shape"
  let sh ← parseStaticOnnxShape vi.dims.toList
  match hsh : onnxShapeToDims? sh with
  | some d => pure { name := vi.name, shape := sh, dims := d, shapeValid := hsh }
  | none => throw s!"ONNX input '{vi.name}' has unsupported static shape {sh}"

def extractOnnxInputSpecsAux :
    List OnnxValueInfo → List String → Except String (List OnnxInputSpec)
  | [], _ => .ok []
  | vi :: rest, seen => do
    let spec ← parseOnnxInputSpec vi
    if seen.contains spec.name then
      throw s!"duplicate ONNX graph input name '{spec.name}'"
    let tail ← extractOnnxInputSpecsAux rest (spec.name :: seen)
    pure (spec :: tail)

/-- Validated static FP16 ONNX initializer descriptor. -/
structure OnnxInitSpec where
  name : String
  shape : List Nat
  fp16Bytes : ByteArray
  posDims : shape.all (· > 0) = true
  bytesSize : fp16Bytes.size = 2 * shapeProd shape

/-- Parse a non-empty list of strictly-positive static ONNX initializer dimensions. -/
def parseStaticInitDims : List Int → Except String (List Nat)
  | [] => .ok []
  | d :: rest =>
    if d <= 0 then
      .error s!"non-positive ONNX initializer dimension {d} is unsupported"
    else
      match parseStaticInitDims rest with
      | .ok tail => .ok (d.toNat :: tail)
      | .error e => .error e

theorem parseStaticInitDims_pos {ds : List Int} {sh : List Nat}
    (h : parseStaticInitDims ds = .ok sh) : sh.all (· > 0) = true := by
  induction ds generalizing sh with
  | nil => unfold parseStaticInitDims at h; cases h; rfl
  | cons d rest ih =>
    unfold parseStaticInitDims at h
    split at h
    · cases h
    · rename_i hPos
      cases hR : parseStaticInitDims rest with
      | error e => rw [hR] at h; cases h
      | ok tail =>
        rw [hR] at h; cases h
        simp only [List.all_cons, decide_eq_true_eq, Bool.and_eq_true]
        exact ⟨by omega, ih hR⟩

/-- Decode ONNX `TensorProto.int32_data` FP16 bit patterns into little-endian raw FP16 bytes. -/
def decodeOnnxFp16Int32Data : List Int → ByteArray → Except String ByteArray
  | [], acc => .ok acc
  | v :: rest, acc =>
    if v < 0 || v >= 65536 then
      .error s!"ONNX FP16 int32_data value {v} out of uint16 range [0, 65535]"
    else
      let n := v.toNat
      let lo : UInt8 := (n &&& 0xff).toUInt8
      let hi : UInt8 := ((n >>> 8) &&& 0xff).toUInt8
      decodeOnnxFp16Int32Data rest ((acc.push lo).push hi)

/-- Parse and validate one self-contained static FP16 ONNX initializer `TensorProto`. -/
def parseOnnxInitSpec (t : OnnxTensor) : Except String OnnxInitSpec := do
  if t.name.isEmpty then
    throw "ONNX initializer has empty name"
  if t.dataLocation != onnxDataDefault then
    throw s!"ONNX initializer '{t.name}' uses external data_location {t.dataLocation} (unsupported)"
  if t.dataType != onnxFloat16 then
    throw s!"ONNX initializer '{t.name}' has data_type {t.dataType} (only FLOAT16=10 is supported)"
  if !t.floatData.isEmpty || !t.int64Data.isEmpty || !t.doubleData.isEmpty then
    throw s!"ONNX initializer '{t.name}' has non-FP16 typed data payload"
  if t.dims.size > 4 then
    throw s!"ONNX initializer '{t.name}' has unsupported rank {t.dims.size} (supported: 0..4)"
  match hSh : parseStaticInitDims t.dims.toList with
  | .error e => throw s!"ONNX initializer '{t.name}': {e}"
  | .ok sh =>
    let nElems := shapeProd sh
    let bytes ←
      if !t.rawData.isEmpty then
        if !t.int32Data.isEmpty then
          throw s!"ONNX initializer '{t.name}' specifies both raw_data and int32_data"
        else
          pure t.rawData
      else if !t.int32Data.isEmpty then
        if t.int32Data.size != nElems then
          throw s!"ONNX initializer '{t.name}' int32_data length {t.int32Data.size} != expected {nElems}"
        else
          decodeOnnxFp16Int32Data t.int32Data.toList ByteArray.empty
      else
        throw s!"ONNX initializer '{t.name}' has empty data payload"
    if hSz : bytes.size = 2 * nElems then
      pure {
        name := t.name
        shape := sh
        fp16Bytes := bytes
        posDims := parseStaticInitDims_pos hSh
        bytesSize := hSz
      }
    else
      throw s!"ONNX initializer '{t.name}' byte size {bytes.size} != expected {2 * nElems}"

def extractOnnxInitSpecsAux :
    List OnnxTensor → List String → Except String (List OnnxInitSpec)
  | [], _ => .ok []
  | t :: rest, seen => do
    let spec ← parseOnnxInitSpec t
    if seen.contains spec.name then
      throw s!"duplicate ONNX initializer name '{spec.name}'"
    let tail ← extractOnnxInitSpecsAux rest (spec.name :: seen)
    pure (spec :: tail)

/-- Extract validated static FP16 initializer descriptors from an `OnnxGraph`. -/
def extractOnnxInitSpecs (g : OnnxGraph) : Except String (Array OnnxInitSpec) := do
  let specs ← extractOnnxInitSpecsAux g.initializers.toList []
  pure specs.toArray

/-- Extract validated static FP16 runtime input descriptors from an `OnnxGraph` (1..3 inputs,
    disjoint from initializer names; also validates all self-contained FP16 initializers). -/
def extractOnnxInputSpecs (g : OnnxGraph) : Except String (Array OnnxInputSpec) := do
  let initSpecs ← extractOnnxInitSpecs g
  if g.inputs.isEmpty then
    throw "ONNX graph has 0 inputs"
  if g.inputs.size > 3 then
    throw s!"ONNX graph has {g.inputs.size} inputs (supported: 1..3)"
  let initNames := initSpecs.toList.map (·.name)
  let specs ← extractOnnxInputSpecsAux g.inputs.toList initNames
  pure specs.toArray

/-- Validate an optional output `ValueInfoProto` type and static shape declaration against `shape`. -/
def checkOnnxOutputInfo (vi : OnnxValueInfo) (shape : List Nat) : Except String Unit := do
  if vi.name.isEmpty then
    throw "ONNX graph output has empty name"
  if vi.elemType != 0 && vi.elemType != onnxFloat16 then
    throw s!"ONNX output '{vi.name}' has elem_type {vi.elemType} (only FLOAT16=10 is supported)"
  if vi.hasShape then
    let declSh ← parseStaticOnnxShape vi.dims.toList
    if declSh != shape then
      throw s!"ONNX output '{vi.name}' declared shape {declSh} != computed shape {shape}"
  pure ()

/-- Check that every active `(ch, r, col)` coordinate in `d` is populated (`some`) in `s`. -/
def surfaceAllActivePresent (d : TensorDims) (s : Machine.Surface UInt16) : Bool :=
  (List.range d.c).all fun ch =>
    (List.range d.h).all fun r =>
      (List.range d.w).all fun col =>
        (s.getD (surfOffset d ch r col / 2) none).isSome

/-- Read active coordinates `(ch, r, col)` of `s` into a 3D `Tensor UInt16 d`. -/
def surfaceReadTensor (d : TensorDims) (s : Machine.Surface UInt16) : Tensor UInt16 d :=
  fun ch r col => (elem d s ch r col).getD 0x0000

/-- Valid input surfaces for `rawOnnx` (under `opts`): `rawOnnx` parses to a valid static-shape
    FP16 ONNX graph and every runtime input surface `inputs[i]` is the canonical 64B-aligned
    `surfaceOf d t` encoding of a tensor matching input `i`'s declared shape. -/
def ValidOnnxInputs (rawOnnx : ByteArray) (_opts : CompileOnnxOpts)
    (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∃ (model : OnnxModel) (inSpecs : Array OnnxInputSpec),
    parseOnnx rawOnnx = .ok model ∧
    extractOnnxInputSpecs model.graph = .ok inSpecs ∧
    ∃ (hSz : inputs.size = inSpecs.size),
      ∀ (i : Fin inSpecs.size),
        ∃ (t : Tensor UInt16 (inSpecs[i]'i.isLt).dims),
          inputs[i.val]'(hSz.symm ▸ i.isLt) = surfaceOf (inSpecs[i]'i.isLt).dims t

-- ============================================================================
-- 4. Whole-Graph Executable ONNX FP16 Semantics (`evalOnnxGraph`, `evalOnnxBytes`)
-- ============================================================================

/-- Association-list environment mapping ONNX tensor names to evaluated FP16 `TensorVal`s. -/
abbrev OnnxValEnv := List (String × TensorVal UInt16)

/-- Look up tensor `name` in `env`. -/
def onnxValEnvLookup : OnnxValEnv → String → Option (TensorVal UInt16)
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxValEnvLookup rest name

/-- Populate initial `OnnxValEnv` from validated input specs and runtime surfaces. -/
def buildOnnxInputEnv :
    List OnnxInputSpec → List (Machine.Surface UInt16) → OnnxValEnv → Except String OnnxValEnv
  | [], [], acc => .ok acc
  | spec :: specs, surf :: surfs, acc =>
    if surfaceAllActivePresent spec.dims surf then
      let t := surfaceReadTensor spec.dims surf
      let tv : TensorVal UInt16 :=
        if hlog : logicalToDims? spec.shape = some spec.dims then
          tensorToTensorValLogical spec.shape spec.dims hlog t
        else
          have hcore : logicalToDims? (onnxShapeToCoreShape spec.shape) = some spec.dims :=
            (onnxShapeToDims?_eq_logicalToDims?_core spec.shape).symm.trans spec.shapeValid
          let tvCore := tensorToTensorValLogical (onnxShapeToCoreShape spec.shape) spec.dims hcore t
          {
            shape := spec.shape
            data := fun idx =>
              tvCore.data ⟨idx.val,
                Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩
          }
      buildOnnxInputEnv specs surfs ((spec.name, tv) :: acc)
    else
      .error s!"evalOnnxGraph: input '{spec.name}' surface has missing active elements"
  | _, _, _ => .error "evalOnnxGraph: input count mismatch"

/-- NumPy / ONNX right-aligned positive-dimension broadcast shape inference. -/
def onnxBroadcastShapeAux : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs =>
    if a == 0 || b == 0 then none
    else
      let d? :=
        if a == b then some a
        else if a == 1 then some b
        else if b == 1 then some a
        else none
      match d?, onnxBroadcastShapeAux as bs with
      | some d, some rest => some (d :: rest)
      | _, _ => none
  | _, _ => none

/-- Compute the ONNX right-aligned broadcast output shape of `a` and `b` (positive dims only). -/
def onnxBroadcastShape? (a b : List Nat) : Option (List Nat) :=
  let rank := max a.length b.length
  let a' := List.replicate (rank - a.length) 1 ++ a
  let b' := List.replicate (rank - b.length) 1 ++ b
  onnxBroadcastShapeAux a' b'

/-- Populate static FP16 initializers into `OnnxValEnv` using exact little-endian FP16 words
    (matching `coreFp16EvalCompute (.const (.fp16 bytes))`). -/
def buildOnnxInitEnv : List OnnxInitSpec → OnnxValEnv → OnnxValEnv
  | [], acc => acc
  | spec :: rest, acc =>
    let words := f16BytesToWords spec.fp16Bytes
    let tv : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    buildOnnxInitEnv rest ((spec.name, tv) :: acc)

/-- Parsed attributes for an ONNX 2D `Conv` node. -/
structure OnnxConvAttrs where
  autoPad : String := "NOTSET"
  hasAutoPad : Bool := false
  kernelShape? : Option (Nat × Nat) := none
  strides? : Option (Nat × Nat) := none
  pads? : Option (Nat × Nat × Nat × Nat) := none
  dilations? : Option (Nat × Nat) := none
  group? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Parse and validate all attributes of an ONNX 2D `Conv` node (rejecting unknown, duplicate,
    or unsupported attribute values such as non-unit dilations). -/
def parseOnnxConvAttrsAux : List OnnxAttribute → OnnxConvAttrs → Except String OnnxConvAttrs
  | [], acc => .ok acc
  | a :: rest, acc =>
    match a.name with
    | "auto_pad" =>
      if acc.hasAutoPad then .error "Conv: duplicate 'auto_pad' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Conv: 'auto_pad' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Conv: 'auto_pad' is not valid UTF-8"
        | some s =>
          if s != "NOTSET" && s != "VALID" && s != "SAME_UPPER" && s != "SAME_LOWER" then
            .error s!"Conv: unsupported auto_pad '{s}'"
          else
            parseOnnxConvAttrsAux rest { acc with autoPad := s, hasAutoPad := true }
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error "Conv: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv: 'kernel_shape' must have INTS type"
      else match a.ints.toList with
        | [kh, kw] =>
          if kh <= 0 || kw <= 0 then .error s!"Conv: non-positive kernel_shape [{kh}, {kw}]"
          else parseOnnxConvAttrsAux rest { acc with kernelShape? := some (kh.toNat, kw.toNat) }
        | _ => .error s!"Conv: 2D kernel_shape expected 2 ints, got {a.ints.size}"
    | "strides" =>
      if acc.strides?.isSome then .error "Conv: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv: 'strides' must have INTS type"
      else match a.ints.toList with
        | [sy, sx] =>
          if sy <= 0 || sx <= 0 then .error s!"Conv: non-positive strides [{sy}, {sx}]"
          else parseOnnxConvAttrsAux rest { acc with strides? := some (sy.toNat, sx.toNat) }
        | _ => .error s!"Conv: 2D strides expected 2 ints, got {a.ints.size}"
    | "pads" =>
      if acc.pads?.isSome then .error "Conv: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv: 'pads' must have INTS type"
      else match a.ints.toList with
        | [pt, pl, pb, pr] =>
          if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
            .error s!"Conv: negative pads [{pt}, {pl}, {pb}, {pr}]"
          else
            parseOnnxConvAttrsAux rest { acc with pads? := some (pt.toNat, pl.toNat, pb.toNat, pr.toNat) }
        | _ => .error s!"Conv: 2D pads expected 4 ints, got {a.ints.size}"
    | "dilations" =>
      if acc.dilations?.isSome then .error "Conv: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv: 'dilations' must have INTS type"
      else match a.ints.toList with
        | [dy, dx] =>
          if dy != 1 || dx != 1 then .error s!"Conv: unsupported dilations [{dy}, {dx}] (only [1, 1] supported)"
          else parseOnnxConvAttrsAux rest { acc with dilations? := some (1, 1) }
        | _ => .error s!"Conv: 2D dilations expected 2 ints, got {a.ints.size}"
    | "group" =>
      if acc.group?.isSome then .error "Conv: duplicate 'group' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Conv: 'group' must have INT type"
      else if a.i <= 0 then .error s!"Conv: non-positive group {a.i}"
      else parseOnnxConvAttrsAux rest { acc with group? := some a.i.toNat }
    | other => .error s!"Conv: unsupported attribute '{other}'"

/-- Parse ONNX 2D `Conv` attributes into a validated `OnnxConvAttrs`. -/
def parseOnnxConvAttrs (attrs : List OnnxAttribute) : Except String OnnxConvAttrs :=
  parseOnnxConvAttrsAux attrs {}

/-- Parse and validate ONNX `Flatten` attributes (optional INT `axis`, default `1`). -/
def parseOnnxFlattenAxisAux (seen : Bool) (axis : Int) : List OnnxAttribute → Except String Int
  | [] => .ok axis
  | a :: rest =>
    if a.name == "axis" then
      if seen then .error "Flatten: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Flatten: 'axis' must have INT type"
      else parseOnnxFlattenAxisAux true a.i rest
    else
      .error s!"Flatten: unsupported attribute '{a.name}'"

/-- Parse ONNX `Flatten` `axis` attribute (default `1`). -/
def parseOnnxFlattenAxis (attrs : List OnnxAttribute) : Except String Int :=
  parseOnnxFlattenAxisAux false 1 attrs

/-- Parsed attributes for an ONNX `Gemm` node. -/
structure OnnxGemmAttrs where
  alpha : Float := 1.0
  hasAlpha : Bool := false
  beta : Float := 1.0
  hasBeta : Bool := false
  transA : Int := 0
  hasTransA : Bool := false
  transB : Int := 0
  hasTransB : Bool := false
  deriving BEq, Inhabited

/-- Parse and validate ONNX `Gemm` attributes (`alpha=1.0`, `beta=1.0`, `transA=0`, `transB=1`). -/
def parseOnnxGemmAttrsAux (attrs : List OnnxAttribute) (acc : OnnxGemmAttrs) :
    Except String OnnxGemmAttrs :=
  match attrs with
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "alpha" =>
      if acc.hasAlpha then .error "Gemm: duplicate 'alpha' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "Gemm: 'alpha' must have FLOAT type"
      else parseOnnxGemmAttrsAux rest { acc with alpha := a.f, hasAlpha := true }
    | "beta" =>
      if acc.hasBeta then .error "Gemm: duplicate 'beta' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "Gemm: 'beta' must have FLOAT type"
      else parseOnnxGemmAttrsAux rest { acc with beta := a.f, hasBeta := true }
    | "transA" =>
      if acc.hasTransA then .error "Gemm: duplicate 'transA' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Gemm: 'transA' must have INT type"
      else parseOnnxGemmAttrsAux rest { acc with transA := a.i, hasTransA := true }
    | "transB" =>
      if acc.hasTransB then .error "Gemm: duplicate 'transB' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Gemm: 'transB' must have INT type"
      else parseOnnxGemmAttrsAux rest { acc with transB := a.i, hasTransB := true }
    | other => .error s!"Gemm: unsupported attribute '{other}'"

/-- Parse and validate ONNX `Gemm` attributes, enforcing `alpha=1.0, beta=1.0, transA=0, transB=1`. -/
def parseOnnxGemmAttrs (attrs : List OnnxAttribute) : Except String Unit := do
  let g ← parseOnnxGemmAttrsAux attrs {}
  if g.alpha != 1.0 then
    throw s!"Gemm: unsupported alpha={g.alpha} (only 1.0 supported)"
  if g.beta != 1.0 then
    throw s!"Gemm: unsupported beta={g.beta} (only 1.0 supported)"
  if g.transA != 0 then
    throw s!"Gemm: unsupported transA={g.transA} (only 0 supported)"
  if g.transB != 1 then
    throw s!"Gemm: unsupported transB={g.transB} (only 1 supported)"
  pure ()

/-- Convert an ONNX `Gemm` `alpha` attribute to an exact finite non-zero IEEE-754 binary16 word,
    returning `none` for zero, `-0.0`, `NaN`, `±Inf`, overflow/underflow, or any value that does
    not round-trip bit-exactly between IEEE-754 binary32 and binary16. -/
def onnxAlphaToF16Exact? (alpha : Float) : Option UInt16 :=
  let h := Float16.floatToF16 alpha
  if Float16.f16IsFinite h && (h &&& 0x7fff) != 0 &&
     Float16.floatToF32Bits alpha == Float16.f16ToF32Bits h then
    some h
  else
    none

/-- Supported ONNX `Gemm` execution modes:
    - `staticMatVec`: `[1, Cin] × [Cout, Cin]^T (+ [Cout])` with `alpha=1.0, beta=1.0, transA=0, transB=1`
    - `dynamicMatMul scaleBits`: general 2D `[M, K] × [K, N]` with `transA=0, transB=0, beta=1.0`,
      no bias `C`, and exact finite non-zero FP16 `alpha` (`scaleBits`). -/
inductive OnnxGemmMode where
  | staticMatVec
  | dynamicMatMul (scaleBits : UInt16)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse and validate ONNX `Gemm` attributes into a supported `OnnxGemmMode`.
    Fail-closed on unknown/duplicate attributes or unsupported attribute combinations. -/
def parseOnnxGemmMode (attrs : List OnnxAttribute) : Except String OnnxGemmMode := do
  let g ← parseOnnxGemmAttrsAux attrs {}
  if g.transA != 0 then
    throw s!"Gemm: unsupported transA={g.transA} (only 0 supported)"
  if g.beta != 1.0 then
    throw s!"Gemm: unsupported beta={g.beta} (only 1.0 supported)"
  if g.transB == 1 then
    if g.alpha != 1.0 then
      throw s!"Gemm: unsupported alpha={g.alpha} for transB=1 (only 1.0 supported)"
    pure .staticMatVec
  else if g.transB == 0 then
    match onnxAlphaToF16Exact? g.alpha with
    | some scaleBits => pure (.dynamicMatMul scaleBits)
    | none =>
      throw s!"Gemm: unsupported alpha={g.alpha} for dynamic 2D Gemm (must be exact finite non-zero FP16)"
  else
    throw s!"Gemm: unsupported transB={g.transB} (only 0 or 1 supported)"

/-- Resolved static geometry for a 2D ONNX `Conv` node. -/
structure ResolvedOnnxConv where
  kh : Nat
  kw : Nat
  sy : Nat
  sx : Nat
  pads : Array Nat
  groups : Nat
  outShape : List Nat
  deriving Repr, BEq, Inhabited

/-- Resolve and validate 2D ONNX `Conv` geometry (including `auto_pad` expansion, group/channel
    divisibility, weight/bias shapes, and ANE NE conv geometry legality). -/
def resolveOnnxConv (attrs : OnnxConvAttrs) (xSh wSh : List Nat) (bSh? : Option (List Nat)) :
    Except String ResolvedOnnxConv := do
  match xSh, wSh with
  | [1, cin, hin, win], [cout, cinW, kh, kw] =>
    if cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0 || kh == 0 || kw == 0 then
      throw s!"Conv: non-positive tensor dimensions x={xSh} w={wSh}"
    if let some (khA, kwA) := attrs.kernelShape? then
      if khA != kh || kwA != kw then
        throw s!"Conv: kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]"
    let groups := attrs.group?.getD 1
    if groups == 0 || cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
      throw s!"Conv: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
    if let some bSh := bSh? then
      if bSh != [cout] then
        throw s!"Conv: bias shape {bSh} != expected [{cout}]"
    let (sy, sx) := attrs.strides?.getD (1, 1)
    let (pt, pl, pb, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0, 0, 0))
      else if attrs.pads?.isSome then
        throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else if attrs.autoPad == "VALID" then
        pure (0, 0, 0, 0)
      else
        let oh := (hin + sy - 1) / sy
        let ow := (win + sx - 1) / sx
        let padH := ((oh - 1) * sy + kh) - hin
        let padW := ((ow - 1) * sx + kw) - win
        if attrs.autoPad == "SAME_UPPER" then
          let pt := padH / 2
          let pl := padW / 2
          pure (pt, pl, padH - pt, padW - pl)
        else
          let pb := padH / 2
          let pr := padW / 2
          pure (padH - pb, padW - pr, pb, pr)
    if hin + pt + pb < kh || win + pl + pr < kw then
      throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
    let hout := (hin + pt + pb - kh) / sy + 1
    let wout := (win + pl + pr - kw) / sx + 1
    let outSh := [1, cout, hout, wout]
    let pads := #[pt, pl, pb, pr]
    let some inD := logicalToDims? xSh
      | throw s!"Conv: unsupported input shape {xSh}"
    let some outD := logicalToDims? outSh
      | throw s!"Conv: unsupported output shape {outSh}"
    let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
      | throw s!"Conv: unsupported ANE NE conv geometry in={xSh} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
    let expectedCinW := if isDw then 1 else cin
    if cinW != expectedCinW then
      throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
    pure { kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh }
  | _, _ =>
    throw s!"Conv: expected 4D batch-1 input [1,C,H,W] and 4D weight [Cout,Cin/g,Kh,Kw], got x={xSh} w={wSh}"

/-- Evaluate one binary PE FP16 ONNX node (`Add`, `Sub`, or `Mul`) with NumPy right-aligned
    broadcasting. -/
def evalOnnxPeBinary (opName : String) (bop : ElemBinaryOp) (env : OnnxValEnv) (nd : OnnxNode) :
    Except String OnnxValEnv := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: {opName} expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: {opName} expects 0 attributes, got {nd.attributes.size}"
  let lhsName := nd.inputs[0]!
  let rhsName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw s!"evalOnnxNode: {opName} output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some lhs := onnxValEnvLookup env lhsName
    | throw s!"evalOnnxNode: unknown lhs input tensor '{lhsName}'"
  let some rhs := onnxValEnvLookup env rhsName
    | throw s!"evalOnnxNode: unknown rhs input tensor '{rhsName}'"
  let some outSh := onnxBroadcastShape? lhs.shape rhs.shape
    | throw s!"evalOnnxNode: {opName} incompatible broadcast shapes {lhs.shape} and {rhs.shape}"
  let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
  match evalCoreBinaryVal bop lhs rhs outTy with
  | some [y] => pure ((outName, y) :: env)
  | _ => throw s!"evalOnnxNode: {opName} unsupported broadcast geometry {lhs.shape} and {rhs.shape} -> {outSh}"

/-- Exact `alpha = 1/6` constant used by ONNX `HardSwish(x) = x * HardSigmoid(x; alpha=1/6, beta=0.5)`.
    Produces the exact same `preScale = 0x3aab` (`f16(5/6)`) and `inputShift? = none` in
    `Vane.Lut.buildLutTable` as PyTorch's float32 `1/6` (`0x3e2aaaab`). -/
def hardSwishAlpha : Float := 1.0 / 6.0

/-- Evaluate a single-input ANE NE LUT activation (`Sigmoid`, `HardSigmoid`, etc.) on an FP16
    tensor via `coreFp16EvalCompute (.lut act)`. -/
def evalCoreLutVal (act : Lut.NeActSpec) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (List (TensorVal UInt16)) :=
  coreFp16EvalCompute (.lut act) [x] [outTy]

/-- Validate that `sh` is a supported 4D `[1, C, H, W]` or 2D `[1, C]` activation tensor
    shape with `TensorDims` bounds in `1..65535`. -/
def validateOnnxActShape (opName : String) (sh : List Nat) : Except String TensorDims := do
  if sh.length != 4 && sh.length != 2 then
    throw s!"{opName}: expected 4D [1, C, H, W] or 2D [1, C] input, got {sh}"
  let some d := logicalToDims? sh
    | throw s!"{opName}: unsupported input shape {sh} (expected [1, C, H, W] or [1, C])"
  validateTensorDims d opName
  pure d

/-- Evaluate one ONNX `Sigmoid` node under Vane's ANE-exact NE LUT FP16 semantics. -/
def evalOnnxSigmoid (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Sigmoid expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Sigmoid expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Sigmoid output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Sigmoid input tensor '{inName}'"
  let _ ← validateOnnxActShape "Sigmoid" x.shape
  let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
  match evalCoreLutVal (.lut .sigmoid) x outTy with
  | some [y] => pure ((outName, y) :: env)
  | _ => throw s!"evalOnnxNode: Sigmoid evaluation failed for shape {x.shape}"

/-- Parsed attributes for an ONNX `HardSigmoid` node. -/
structure OnnxHardSigmoidAttrs where
  alpha : Float := 0.2
  hasAlpha : Bool := false
  beta : Float := 0.5
  hasBeta : Bool := false
  deriving BEq, Inhabited

/-- Parse raw ONNX `HardSigmoid` attributes (optional FLOAT `alpha`, optional FLOAT `beta`). -/
def parseOnnxHardSigmoidAttrsAux (attrs : List OnnxAttribute) (acc : OnnxHardSigmoidAttrs) :
    Except String OnnxHardSigmoidAttrs :=
  match attrs with
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "alpha" =>
      if acc.hasAlpha then .error "HardSigmoid: duplicate 'alpha' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "HardSigmoid: 'alpha' must have FLOAT type"
      else parseOnnxHardSigmoidAttrsAux rest { acc with alpha := a.f, hasAlpha := true }
    | "beta" =>
      if acc.hasBeta then .error "HardSigmoid: duplicate 'beta' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "HardSigmoid: 'beta' must have FLOAT type"
      else parseOnnxHardSigmoidAttrsAux rest { acc with beta := a.f, hasBeta := true }
    | other => .error s!"HardSigmoid: unsupported attribute '{other}'"

/-- Parse and validate ONNX `HardSigmoid` attributes, enforcing finite `alpha > 0`,
    `beta == 0.5`, and a valid ANE LUT descriptor (`f16(alpha / 0.2) ≠ 0`). -/
def parseOnnxHardSigmoidAttrs (attrs : List OnnxAttribute) : Except String OnnxHardSigmoidAttrs := do
  let hs ← parseOnnxHardSigmoidAttrsAux attrs {}
  if hs.alpha.isNaN || hs.alpha.isInf || hs.alpha <= 0.0 then
    throw s!"HardSigmoid: alpha ({hs.alpha}) must be finite and > 0"
  if hs.beta != 0.5 then
    throw s!"HardSigmoid: unsupported beta={hs.beta} (only 0.5 supported)"
  if (extractNeActOp? (.lut (.hardSigmoid hs.alpha 0.5))).isNone then
    throw s!"HardSigmoid: unsupported alpha={hs.alpha} (pre-LUT scale underflows or overflows FP16)"
  pure { hs with beta := 0.5 }

/-- Evaluate one ONNX `HardSigmoid` node under Vane's ANE-exact NE LUT FP16 semantics. -/
def evalOnnxHardSigmoid (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: HardSigmoid expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let hs ← parseOnnxHardSigmoidAttrs nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: HardSigmoid output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown HardSigmoid input tensor '{inName}'"
  let _ ← validateOnnxActShape "HardSigmoid" x.shape
  let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
  match evalCoreLutVal (.lut (.hardSigmoid hs.alpha 0.5)) x outTy with
  | some [y] => pure ((outName, y) :: env)
  | _ => throw s!"evalOnnxNode: HardSigmoid evaluation failed for shape {x.shape}"

/-- Evaluate one ONNX `HardSwish` node as the exact 2-step composition
    `h = HardSigmoid(x; alpha = 1/6, beta = 0.5)` followed by `y = Mul(x, h)`. -/
def evalOnnxHardSwish (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: HardSwish expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: HardSwish expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: HardSwish output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown HardSwish input tensor '{inName}'"
  let _ ← validateOnnxActShape "HardSwish" x.shape
  let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
  match evalCoreLutVal (.lut (.hardSigmoid hardSwishAlpha 0.5)) x outTy with
  | some [h] =>
    match evalCoreBinaryVal .mul x h outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: HardSwish mul step failed for shape {x.shape}"
  | _ => throw s!"evalOnnxNode: HardSwish hardSigmoid step failed for shape {x.shape}"

/-- Parse raw ONNX `Concat` attributes (required INT `axis`). -/
def parseOnnxConcatAxisAux (axis? : Option Int) : List OnnxAttribute → Except String Int
  | [] =>
    match axis? with
    | some ax => .ok ax
    | none => .error "Concat: missing required 'axis' attribute"
  | a :: rest =>
    if a.name == "axis" then
      if axis?.isSome then .error "Concat: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Concat: 'axis' must have INT type"
      else parseOnnxConcatAxisAux (some a.i) rest
    else
      .error s!"Concat: unsupported attribute '{a.name}'"

/-- Parse and validate ONNX `Concat` `axis` attribute (channel axis `1` or `-3` for 4D tensors). -/
def parseOnnxConcatAxis (attrs : List OnnxAttribute) : Except String Nat := do
  let ax ← parseOnnxConcatAxisAux none attrs
  if ax != 1 && ax != -3 then
    throw s!"Concat: unsupported axis={ax} (only channel axis 1 or -3 supported)"
  pure 1

/-- Validate a list of 4D `[1, Ci, H, W]` input shapes for channel-axis `Concat`, accumulating
    the total channel count `Σ Ci`. -/
def resolveOnnxConcatShapesAux (h w accC : Nat) : List (List Nat) → Except String Nat
  | [] => .ok accC
  | sh :: rest =>
    match sh with
    | [1, ci, hi, wi] =>
      if ci == 0 then
        .error s!"Concat: non-positive channel dim in input shape {sh}"
      else if hi != h || wi != w then
        .error s!"Concat: spatial shape mismatch {sh} vs expected [1, *, {h}, {w}]"
      else
        resolveOnnxConcatShapesAux h w (accC + ci) rest
    | _ =>
      .error s!"Concat: expected 4D [1, C, H, W] input, got {sh}"

/-- Resolve and validate 4D channel-axis `Concat` output shape `[1, Σ Ci, H, W]` for `≥ 2`
    inputs, verifying `H, W ≥ 1`, each `Ci ≥ 1`, and `validateTensorDims` on `[1, Σ Ci, H, W]`. -/
def resolveOnnxConcat (inShapes : List (List Nat)) : Except String (List Nat) := do
  match inShapes with
  | sh0 :: sh1 :: rest =>
    match sh0 with
    | [1, c0, h, w] =>
      if c0 == 0 || h == 0 || w == 0 then
        throw s!"Concat: non-positive input shape {sh0}"
      let totalC ← resolveOnnxConcatShapesAux h w c0 (sh1 :: rest)
      let outSh := [1, totalC, h, w]
      let some outD := logicalToDims? outSh
        | throw s!"Concat: unsupported output shape {outSh}"
      validateTensorDims outD "Concat"
      pure outSh
    | _ =>
      throw s!"Concat: expected 4D [1, C, H, W] input, got {sh0}"
  | _ =>
    throw s!"Concat: expects at least 2 inputs, got {inShapes.length}"

/-- Look up a list of ONNX tensor names in `env`. -/
def lookupOnnxInputs (opName : String) (env : OnnxValEnv) :
    List String → Except String (List (TensorVal UInt16))
  | [] => .ok []
  | name :: rest => do
    let some t := onnxValEnvLookup env name
      | throw s!"evalOnnxNode: unknown {opName} input tensor '{name}'"
    let tail ← lookupOnnxInputs opName env rest
    pure (t :: tail)

/-- Evaluate one 4D channel-axis ONNX `Concat` node via `Vane.IR.evalConcat 1`. -/
def evalOnnxConcat (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size < 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Concat expects >= 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let axis ← parseOnnxConcatAxis nd.attributes.toList
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Concat output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let ts ← lookupOnnxInputs "Concat" env nd.inputs.toList
  let _ ← resolveOnnxConcat (ts.map (·.shape))
  match evalConcat axis ts with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Concat evaluation failed for shapes {ts.map (·.shape)}"

/-- Parsed attributes for an ONNX 2D `MaxPool` or `AveragePool` node. -/
structure OnnxPoolAttrs where
  autoPad : String := "NOTSET"
  hasAutoPad : Bool := false
  kernelShape? : Option (Nat × Nat) := none
  strides? : Option (Nat × Nat) := none
  pads? : Option (Nat × Nat × Nat × Nat) := none
  dilations? : Option (Nat × Nat) := none
  ceilMode : Nat := 0
  hasCeilMode : Bool := false
  hasStorageOrder : Bool := false
  countIncludePad : Nat := 0
  hasCountIncludePad : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parse and validate all attributes of an ONNX 2D `MaxPool` or `AveragePool` node (rejecting
    unknown, duplicate, out-of-range, or unsupported attribute values). When `allowCeil` is
    `true`, `ceil_mode ∈ {0, 1}` is accepted; otherwise only `ceil_mode = 0` is accepted. -/
def parseOnnxPoolAttrsAux (allowCeil : Bool) (opName : String) (kind : PoolKind) :
    List OnnxAttribute → OnnxPoolAttrs → Except String OnnxPoolAttrs
  | [], acc => .ok acc
  | a :: rest, acc =>
    match a.name with
    | "auto_pad" =>
      if acc.hasAutoPad then .error s!"{opName}: duplicate 'auto_pad' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error s!"{opName}: 'auto_pad' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error s!"{opName}: 'auto_pad' is not valid UTF-8"
        | some s =>
          if s != "NOTSET" && s != "VALID" && s != "SAME_UPPER" && s != "SAME_LOWER" then
            .error s!"{opName}: unsupported auto_pad '{s}'"
          else
            parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with autoPad := s, hasAutoPad := true }
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error s!"{opName}: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'kernel_shape' must have INTS type"
      else match a.ints.toList with
        | [kh, kw] =>
          if kh <= 0 || kw <= 0 then .error s!"{opName}: non-positive kernel_shape [{kh}, {kw}]"
          else if kh > 15 || kw > 8 then
            .error s!"{opName}: kernel_shape [{kh}, {kw}] exceeds supported bounds (1..15 x 1..8)"
          else
            parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with kernelShape? := some (kh.toNat, kw.toNat) }
        | _ => .error s!"{opName}: 2D kernel_shape expected 2 ints, got {a.ints.size}"
    | "strides" =>
      if acc.strides?.isSome then .error s!"{opName}: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'strides' must have INTS type"
      else match a.ints.toList with
        | [sh, sw] =>
          if (sh != 1 && sh != 2) || (sw != 1 && sw != 2) then
            .error s!"{opName}: unsupported strides [{sh}, {sw}] (only 1 or 2 supported)"
          else
            parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with strides? := some (sh.toNat, sw.toNat) }
        | _ => .error s!"{opName}: 2D strides expected 2 ints, got {a.ints.size}"
    | "pads" =>
      if acc.pads?.isSome then .error s!"{opName}: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'pads' must have INTS type"
      else match a.ints.toList with
        | [pt, pl, pb, pr] =>
          if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
            .error s!"{opName}: negative pads [{pt}, {pl}, {pb}, {pr}]"
          else
            parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with pads? := some (pt.toNat, pl.toNat, pb.toNat, pr.toNat) }
        | _ => .error s!"{opName}: 2D pads expected 4 ints, got {a.ints.size}"
    | "dilations" =>
      if acc.dilations?.isSome then .error s!"{opName}: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'dilations' must have INTS type"
      else match a.ints.toList with
        | [dy, dx] =>
          if dy != 1 || dx != 1 then
            .error s!"{opName}: unsupported dilations [{dy}, {dx}] (only [1, 1] supported)"
          else
            parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with dilations? := some (1, 1) }
        | _ => .error s!"{opName}: 2D dilations expected 2 ints, got {a.ints.size}"
    | "ceil_mode" =>
      if acc.hasCeilMode then .error s!"{opName}: duplicate 'ceil_mode' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'ceil_mode' must have INT type"
      else if allowCeil then
        if a.i != 0 && a.i != 1 then
          .error s!"{opName}: unsupported ceil_mode={a.i} (expected 0 or 1)"
        else
          parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with ceilMode := a.i.toNat, hasCeilMode := true }
      else if a.i != 0 then
        .error s!"{opName}: unsupported ceil_mode={a.i} (only 0 supported)"
      else
        parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with ceilMode := 0, hasCeilMode := true }
    | "storage_order" =>
      match kind with
      | .max =>
        if acc.hasStorageOrder then .error s!"{opName}: duplicate 'storage_order' attribute"
        else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'storage_order' must have INT type"
        else if a.i != 0 then .error s!"{opName}: unsupported storage_order={a.i} (only 0 supported)"
        else parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with hasStorageOrder := true }
      | .avg => .error s!"{opName}: unsupported attribute 'storage_order'"
    | "count_include_pad" =>
      match kind with
      | .avg =>
        if acc.hasCountIncludePad then .error s!"{opName}: duplicate 'count_include_pad' attribute"
        else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'count_include_pad' must have INT type"
        else if a.i != 0 && a.i != 1 then
          .error s!"{opName}: unsupported count_include_pad={a.i} (expected 0 or 1)"
        else
          parseOnnxPoolAttrsAux allowCeil opName kind rest { acc with countIncludePad := a.i.toNat, hasCountIncludePad := true }
      | .max => .error s!"{opName}: unsupported attribute 'count_include_pad'"
    | other => .error s!"{opName}: unsupported attribute '{other}'"

/-- Parse ONNX 2D `MaxPool` or `AveragePool` attributes (`ceil_mode = 0` only). -/
def parseOnnxPoolAttrs (opName : String) (kind : PoolKind) (attrs : List OnnxAttribute) :
    Except String OnnxPoolAttrs :=
  parseOnnxPoolAttrsAux false opName kind attrs {}

/-- Parse ONNX 2D `MaxPool` or `AveragePool` attributes with `ceil_mode ∈ {0, 1}`. -/
def parseOnnxPoolAttrsWithCeil (opName : String) (kind : PoolKind) (attrs : List OnnxAttribute) :
    Except String OnnxPoolAttrs :=
  parseOnnxPoolAttrsAux true opName kind attrs {}

/-- Compute the effective trailing pad for one axis under ONNX `ceil_mode = 1` with ONNX's
    trailing-window clamp (`(oRaw - 1) * s >= inp + pBefore`). -/
def resolveOnnxPoolCeilAxis (opName axisLabel : String) (inp k s pBefore pAfter : Nat) :
    Except String Nat := do
  if inp + pBefore + pAfter < k then
    throw s!"{opName}: ceil_mode=1 {axisLabel} padded input ({inp}+{pBefore}+{pAfter}) < kernel ({k})"
  let num := inp + pBefore + pAfter - k
  let rem := num % s
  let oRaw := num / s + 1 + (if rem > 0 then 1 else 0)
  let o := if oRaw > 1 && (oRaw - 1) * s >= inp + pBefore then oRaw - 1 else oRaw
  let pAfterEff := max pAfter ((o - 1) * s + k - inp - pBefore)
  if pAfterEff >= k then
    throw s!"{opName}: ceil_mode=1 {axisLabel} effective trailing pad {pAfterEff} >= kernel ({k})"
  pure pAfterEff

/-- Resolve `PoolPad` for `auto_pad = "NOTSET"` under `ceil_mode ∈ {0, 1}`, enforcing
    `count_include_pad = 0` for `AveragePool` whenever `ceil_mode = 1` adds extra trailing pad. -/
def resolveOnnxPoolNotsetPad (opName : String) (kind : PoolKind) (attrs : OnnxPoolAttrs)
    (hin win kh kw sh sw : Nat) : Except String PoolPad := do
  let (pt, pl, pb, pr) := attrs.pads?.getD (0, 0, 0, 0)
  if attrs.ceilMode == 0 then
    pure (PoolPad.custom pt pb pl pr)
  else if attrs.ceilMode == 1 then
    let pbEff ← resolveOnnxPoolCeilAxis opName "H" hin kh sh pt pb
    let prEff ← resolveOnnxPoolCeilAxis opName "W" win kw sw pl pr
    if kind == .avg && (pbEff > pb || prEff > pr) && attrs.countIncludePad != 0 then
      throw s!"{opName}: ceil_mode=1 with extra trailing pad requires count_include_pad=0"
    pure (PoolPad.custom pt pbEff pl prEff)
  else
    throw s!"{opName}: unsupported ceil_mode={attrs.ceilMode} (expected 0 or 1)"

/-- Reject `ceil_mode != 0` when combined with non-`NOTSET` `auto_pad` modes (`VALID`,
    `SAME_UPPER`, `SAME_LOWER`) per ONNX specification. -/
def resolveOnnxPoolNoCeil (opName autoPad : String) (ceilMode : Nat) (pad : PoolPad) :
    Except String PoolPad :=
  if ceilMode != 0 then
    .error s!"{opName}: ceil_mode={ceilMode} cannot be combined with auto_pad='{autoPad}'"
  else
    .ok pad

/-- Resolved static geometry and backend-validated parameters for a 2D ONNX pooling node. -/
structure ResolvedOnnxPool where
  kh : Nat
  kw : Nat
  sh : Nat
  sw : Nat
  pad : PoolPad
  excludePad : Bool
  outShape : List Nat
  deriving Repr, BEq, Inhabited

/-- Resolve and validate 2D ONNX `MaxPool` / `AveragePool` geometry (including `auto_pad`
    expansion, `ceil_mode ∈ {0, 1}` trailing-pad expansion, ONNX `[pt, pl, pb, pr]` →
    `PoolPad.custom pt pb pl pr` reordering, and `resolvePoolBackend` legality). -/
def resolveOnnxPool (opName : String) (kind : PoolKind) (attrs : OnnxPoolAttrs) (xSh : List Nat) :
    Except String ResolvedOnnxPool := do
  match xSh with
  | [1, c, hin, win] =>
    if c == 0 || hin == 0 || win == 0 then
      throw s!"{opName}: non-positive input dimensions {xSh}"
    let some (kh, kw) := attrs.kernelShape?
      | throw s!"{opName}: missing required 'kernel_shape' attribute"
    if kh == 0 || kw == 0 || kh > 15 || kw > 8 then
      throw s!"{opName}: kernel_shape [{kh}, {kw}] exceeds supported bounds (1..15 x 1..8)"
    let (sh, sw) := attrs.strides?.getD (1, 1)
    if (sh != 1 && sh != 2) || (sw != 1 && sw != 2) then
      throw s!"{opName}: unsupported strides [{sh}, {sw}] (only 1 or 2 supported)"
    let pad ←
      if attrs.autoPad == "NOTSET" then
        resolveOnnxPoolNotsetPad opName kind attrs hin win kh kw sh sw
      else if attrs.pads?.isSome then
        throw s!"{opName}: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else if attrs.autoPad == "VALID" then
        resolveOnnxPoolNoCeil opName attrs.autoPad attrs.ceilMode PoolPad.valid
      else if attrs.autoPad == "SAME_UPPER" then
        resolveOnnxPoolNoCeil opName attrs.autoPad attrs.ceilMode PoolPad.same
      else if attrs.autoPad == "SAME_LOWER" then
        let oh := (hin + sh - 1) / sh
        let ow := (win + sw - 1) / sw
        let padH := ((oh - 1) * sh + kh) - hin
        let padW := ((ow - 1) * sw + kw) - win
        let pb := padH / 2
        let pr := padW / 2
        resolveOnnxPoolNoCeil opName attrs.autoPad attrs.ceilMode
          (PoolPad.custom (padH - pb) pb (padW - pr) pr)
      else
        throw s!"{opName}: unsupported auto_pad '{attrs.autoPad}'"
    let excl : Bool := match kind with
      | .max => true
      | .avg => attrs.countIncludePad == 0
    let some inD := logicalToDims? xSh
      | throw s!"{opName}: unsupported input shape {xSh}"
    let pspec : PoolSpec := {
      target := .h16, op := kind, dims := inD,
      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
    }
    let (_, gh, gw) ← resolvePoolBackend pspec
    let outSh := [1, c, gh.out, gw.out]
    let some _ := logicalToDims? outSh
      | throw s!"{opName}: unsupported output shape {outSh}"
    pure { kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl, outShape := outSh }
  | _ =>
    throw s!"{opName}: expects 4D [1, C, H, W] input, got {xSh}"

/-- Evaluate one 2D spatial pooling ONNX node (`MaxPool` or `AveragePool`) under Vane's
    hardware-exact ANE FP16 semantics (`evalCorePoolVal`), supporting `ceil_mode ∈ {0, 1}`. -/
def evalOnnxPool (opName : String) (kind : PoolKind) (env : OnnxValEnv) (nd : OnnxNode) :
    Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: {opName} expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw s!"evalOnnxNode: {opName} output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown {opName} input tensor '{inName}'"
  let attrs ←
    match parseOnnxPoolAttrs opName kind nd.attributes.toList with
    | .ok a => .ok a
    | .error _ => parseOnnxPoolAttrsWithCeil opName kind nd.attributes.toList
  let rp ← resolveOnnxPool opName kind attrs x.shape
  let outTy : TensorType := { shape := rp.outShape.toArray, dtype := .fp16 }
  match evalCorePoolVal kind rp.kh rp.kw rp.sh rp.sw rp.pad rp.excludePad x outTy with
  | some [y] => pure ((outName, y) :: env)
  | _ => throw s!"evalOnnxNode: {opName} evaluation failed for shape {x.shape} -> {rp.outShape}"

/-- Evaluate a single ONNX graph node under Vane's ANE-exact FP16 semantics:
    - `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`, agreeing bit-for-bit with ANE
      `neRelu` on all non-NaN inputs).
    - `Clip`: exact IEEE-754 binary16 `Clip(X, min, max)` with rank-0 FP16 scalar bounds
      (`onnxFp16Clip`, agreeing bit-for-bit with ANE `relu6` / `clip` on all non-NaN inputs).
    - `Sigmoid`: exact ANE NE LUT FP16 sigmoid (`evalCoreLutVal (.lut .sigmoid)` on 4D `[1, C, H, W]`
      or 2D `[1, C]`).
    - `HardSigmoid`: exact ANE NE LUT FP16 hard-sigmoid (`evalCoreLutVal (.lut (.hardSigmoid alpha 0.5))`,
      finite `alpha > 0` with non-zero FP16 `alpha / 0.2`, `beta = 0.5`, on 4D `[1, C, H, W]` or
      2D `[1, C]`).
    - `HardSwish`: exact 2-step composition `h = HardSigmoid(x; alpha = 1/6, beta = 0.5)` followed
      by `Mul(x, h)` (`evalCoreLutVal` + `evalCoreBinaryVal .mul` on 4D `[1, C, H, W]` or 2D `[1, C]`).
    - `Sub` / `Add` / `Mul`: exact ANE PE FP16 elementwise subtraction/addition/multiplication
      (`evalCoreBinaryVal`, i.e., `peF16Binary` with NumPy right-aligned broadcasting; agrees within
      `≤ 1 ULP` of IEEE-754 RNE ORT on finite values).
    - `Conv`: exact ANE NE Q15.16 FP16 2D convolution (`evalCoreConvVal`, dense & depthwise,
      optional bias, `dilations = [1, 1]`; cross-checked against ORT FP16 `Conv`).
    - `GlobalAveragePool`: exact ANE PE FP16 spatial mean reduction `[1, C, H, W] → [1, C, 1, 1]`
      (`evalCoreReduceVal .mean #[2, 3] true 0`; cross-checked against ORT FP16 `GlobalAveragePool`).
    - `MaxPool` / `AveragePool`: exact ANE FP16 2D spatial pooling (`evalCorePoolVal`,
      `1 ≤ kh ≤ 15, 1 ≤ kw ≤ 8`, `sh, sw ∈ {1, 2}`, `dilations = [1, 1]`, `ceil_mode ∈ {0, 1}`,
      `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding; cross-checked against ORT FP16).
    - `Concat`: exact 4D channel-axis concatenation (`Vane.IR.evalConcat 1`, `axis ∈ {1, -3}`,
      `≥ 2` inputs `[1, Ci, H, W]` with identical `H, W ≥ 1` and `1 ≤ Σ Ci ≤ 65535`).
    - `Flatten`: exact zero-cost view reshape `[1, C, 1, 1] → [1, C]` with `axis ∈ {0, 1, -4, -3}`
      (`evalReshape #[1, C]`; bit-exact with ORT FP16 `Flatten`).
    - `Gemm`: exact ANE NE Q15.16 FP16 linear projection `Y = A * B^T (+ C)` with `alpha=1.0`,
      `beta=1.0`, `transA=0`, `transB=1`, `A:[1, Cin]`, `B:[Cout, Cin]`, optional `C:[Cout]`
      (`evalCoreConvVal` 1×1 dense 2D→2D), or general 2D dynamic matmul `Y = alpha * (A * B)`
      with `transA=0`, `transB=0`, `beta=1.0`, no bias `C`, exact finite non-zero FP16 `alpha`,
      and `2 ≤ M ≤ 2048, 2 ≤ K ≤ 32768, 1 ≤ N ≤ 65535` (`evalCoreMatmulVal` via `[1, M, K] × [1, K, N]`). -/
def evalOnnxNode (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"evalOnnxNode: unsupported ONNX domain '{nd.domain}'"
  match nd.opType with
  | "Relu" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Relu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Relu expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Relu output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env inName
      | throw s!"evalOnnxNode: unknown input tensor '{inName}'"
    let y : TensorVal UInt16 := {
      shape := x.shape
      data := fun idx => onnxFp16Relu (x.data idx)
    }
    pure ((outName, y) :: env)
  | "Clip" =>
    if nd.inputs.size != 3 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Clip expects 3 inputs (X, min, max) and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Clip expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let minName := nd.inputs[1]!
    let maxName := nd.inputs[2]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Clip output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env inName
      | throw s!"evalOnnxNode: unknown Clip input tensor '{inName}'"
    let some minTv := onnxValEnvLookup env minName
      | throw s!"evalOnnxNode: unknown Clip min tensor '{minName}'"
    let some maxTv := onnxValEnvLookup env maxName
      | throw s!"evalOnnxNode: unknown Clip max tensor '{maxName}'"
    match hMinSh : minTv.shape, hMaxSh : maxTv.shape with
    | [], [] =>
      let loWord := minTv.data ⟨0, by simp [hMinSh, shapeProd]⟩
      let hiWord := maxTv.data ⟨0, by simp [hMaxSh, shapeProd]⟩
      let (_, lo, hi) ← resolveOnnxClip loWord hiWord
      let y : TensorVal UInt16 := {
        shape := x.shape
        data := fun idx => onnxFp16Clip lo hi (x.data idx)
      }
      pure ((outName, y) :: env)
    | _, _ =>
      throw s!"evalOnnxNode: Clip min/max must be rank-0 FP16 scalars, got {minTv.shape} and {maxTv.shape}"
  | "Sub" => evalOnnxPeBinary "Sub" .sub env nd
  | "Add" => evalOnnxPeBinary "Add" .add env nd
  | "Mul" => evalOnnxPeBinary "Mul" .mul env nd
  | "Sigmoid" => evalOnnxSigmoid env nd
  | "HardSigmoid" => evalOnnxHardSigmoid env nd
  | "HardSwish" => evalOnnxHardSwish env nd
  | "Concat" => evalOnnxConcat env nd
  | "Conv" =>
    if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Conv expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    let xName := nd.inputs[0]!
    let wName := nd.inputs[1]!
    let bName? : Option String :=
      if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Conv output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env xName
      | throw s!"evalOnnxNode: unknown Conv input tensor '{xName}'"
    let some w := onnxValEnvLookup env wName
      | throw s!"evalOnnxNode: unknown Conv weight tensor '{wName}'"
    let b? ← match bName? with
      | none => pure none
      | some bn =>
        match onnxValEnvLookup env bn with
        | some b => pure (some b)
        | none => throw s!"evalOnnxNode: unknown Conv bias tensor '{bn}'"
    let attrs ← parseOnnxConvAttrs nd.attributes.toList
    let rc ← resolveOnnxConv attrs x.shape w.shape (b?.map (·.shape))
    let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
    match evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b? outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: Conv evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}"
  | "GlobalAveragePool" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: GlobalAveragePool expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: GlobalAveragePool expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: GlobalAveragePool output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env inName
      | throw s!"evalOnnxNode: unknown GlobalAveragePool input tensor '{inName}'"
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || c > 65535 || h == 0 || h > 65535 || w == 0 || w > 65535 then
        throw s!"evalOnnxNode: GlobalAveragePool dims out of range [1, {c}, {h}, {w}]"
      let outSh := [1, c, 1, 1]
      let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
      match evalCoreReduceVal .mean #[2, 3] true 0 x outTy with
      | some [y] => pure ((outName, y) :: env)
      | _ => throw s!"evalOnnxNode: GlobalAveragePool evaluation failed for shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: GlobalAveragePool expects 4D [1, C, H, W] input, got {x.shape}"
  | "Flatten" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Flatten expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    let axis ← parseOnnxFlattenAxis nd.attributes.toList
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Flatten output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env inName
      | throw s!"evalOnnxNode: unknown Flatten input tensor '{inName}'"
    match x.shape with
    | [1, c, 1, 1] =>
      if c == 0 || c > 65535 then
        throw s!"evalOnnxNode: Flatten channel dim out of range [1, {c}, 1, 1]"
      let normAxis := if axis < 0 then axis + 4 else axis
      if normAxis != 0 && normAxis != 1 then
        throw s!"evalOnnxNode: Flatten on [1, {c}, 1, 1] requires axis in [0, 1, -4, -3], got {axis}"
      match evalReshape #[1, c] x with
      | some y => pure ((outName, y) :: env)
      | none => throw s!"evalOnnxNode: Flatten evaluation failed for shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: Flatten expects 4D [1, C, 1, 1] input, got {x.shape}"
  | "Gemm" =>
    if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Gemm expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    match parseOnnxGemmAttrs nd.attributes.toList with
    | .ok () =>
      let aName := nd.inputs[0]!
      let bName := nd.inputs[1]!
      let cName? : Option String :=
        if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
      let outName := nd.outputs[0]!
      if outName.isEmpty then
        throw "evalOnnxNode: Gemm output name is empty"
      if (onnxValEnvLookup env outName).isSome then
        throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
      let some a := onnxValEnvLookup env aName
        | throw s!"evalOnnxNode: unknown Gemm input A '{aName}'"
      let some b := onnxValEnvLookup env bName
        | throw s!"evalOnnxNode: unknown Gemm input B '{bName}'"
      let c? ← match cName? with
        | none => pure none
        | some cn =>
          match onnxValEnvLookup env cn with
          | some c => pure (some c)
          | none => throw s!"evalOnnxNode: unknown Gemm bias C '{cn}'"
      match hASh : a.shape, hBSh : b.shape with
      | [1, cin], [cout, cinB] =>
        if hCinEq : (cinB != cin) then
          throw s!"evalOnnxNode: Gemm inner dim mismatch A=[1, {cin}] vs B=[{cout}, {cinB}]"
        else
          if cin == 0 || cin > 65535 || cout == 0 || cout > 65535 then
            throw s!"evalOnnxNode: Gemm dims out of range cin={cin} cout={cout}"
          match c? with
          | none => pure ()
          | some c =>
            if c.shape != [cout] then
              throw s!"evalOnnxNode: Gemm bias shape {c.shape} != [{cout}]"
            else
              pure ()
          have hProd : shapeProd [cout, cin, 1, 1] = shapeProd b.shape := by
            have hCin : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinEq
            rw [hBSh, hCin]; simp [shapeProd]
          let w4D : TensorVal UInt16 := {
            shape := [cout, cin, 1, 1]
            data := fun idx => b.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
          }
          let outTy : TensorType := { shape := #[1, cout], dtype := .fp16 }
          match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none a w4D c? outTy with
          | some [y] => pure ((outName, y) :: env)
          | _ => throw s!"evalOnnxNode: Gemm evaluation failed for A=[1, {cin}] B=[{cout}, {cin}]"
      | _, _ =>
        throw s!"evalOnnxNode: Gemm expects A=[1, Cin] and B=[Cout, Cin], got A={a.shape} B={b.shape}"
    | .error _ =>
      match parseOnnxGemmMode nd.attributes.toList with
      | .ok (.dynamicMatMul scaleBits) =>
        if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then
          throw "evalOnnxNode: dynamic 2D Gemm does not support bias input C"
        let aName := nd.inputs[0]!
        let bName := nd.inputs[1]!
        let outName := nd.outputs[0]!
        if outName.isEmpty then
          throw "evalOnnxNode: Gemm output name is empty"
        if (onnxValEnvLookup env outName).isSome then
          throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
        let some a := onnxValEnvLookup env aName
          | throw s!"evalOnnxNode: unknown Gemm input A '{aName}'"
        let some b := onnxValEnvLookup env bName
          | throw s!"evalOnnxNode: unknown Gemm input B '{bName}'"
        match hASh : a.shape, hBSh : b.shape with
        | [m, k], [kB, n] =>
          if hGuard : k == kB && 2 ≤ m && m ≤ 2048 && 2 ≤ k && k ≤ 32768 && 1 ≤ n && n ≤ 65535 then
            have hKeq : k = kB := by
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
              exact hGuard.1.1.1.1.1.1
            have hProdA : shapeProd [1, m, k] = shapeProd a.shape := by
              rw [hASh]; simp [shapeProd]
            have hProdB : shapeProd [1, k, n] = shapeProd b.shape := by
              rw [hBSh, ← hKeq]; simp [shapeProd]
            let a3 : TensorVal UInt16 := {
              shape := [1, m, k]
              data := fun idx => a.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdA⟩
            }
            let b3 : TensorVal UInt16 := {
              shape := [1, k, n]
              data := fun idx => b.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdB⟩
            }
            let outTy : TensorType := { shape := #[1, m, n], dtype := .fp16 }
            match evalCoreMatmulVal false false scaleBits a3 b3 outTy with
            | some [y3] =>
              if hYSh : y3.shape = [1, m, n] then
                have hProdY : shapeProd [m, n] = shapeProd y3.shape := by
                  rw [hYSh]; simp [shapeProd]
                let y : TensorVal UInt16 := {
                  shape := [m, n]
                  data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
                }
                pure ((outName, y) :: env)
              else
                throw s!"evalOnnxNode: dynamic 2D Gemm output shape mismatch {y3.shape} != [1, {m}, {n}]"
            | _ =>
              throw s!"evalOnnxNode: dynamic 2D Gemm evaluation failed for A=[{m}, {k}] B=[{k}, {n}]"
          else
            throw s!"evalOnnxNode: dynamic 2D Gemm unsupported dims A=[{m}, {k}] B=[{kB}, {n}] (expected k=kB, 2<=M<=2048, 2<=K<=32768, 1<=N<=65535)"
        | _, _ =>
          throw s!"evalOnnxNode: dynamic 2D Gemm expects 2D inputs A=[M, K] and B=[K, N], got A={a.shape} B={b.shape}"
      | .ok .staticMatVec =>
        throw "evalOnnxNode: Gemm internal attribute mode mismatch"
      | .error e =>
        throw s!"evalOnnxNode: {e}"
  | "MaxPool" => evalOnnxPool "MaxPool" .max env nd
  | "AveragePool" => evalOnnxPool "AveragePool" .avg env nd
  | other =>
    throw s!"evalOnnxNode: unsupported ONNX op '{other}'"

/-- Evaluate a topological list of ONNX nodes sequentially. -/
def evalOnnxNodes (env : OnnxValEnv) : List OnnxNode → Except String OnnxValEnv
  | [] => .ok env
  | nd :: rest => do
    let env' ← evalOnnxNode env nd
    evalOnnxNodes env' rest

/-- Collect graph outputs from `env` as canonical 64B-aligned `Machine.Surface UInt16`s. -/
def collectOnnxOutputs (env : OnnxValEnv) :
    List OnnxValueInfo → Except String (List (Machine.Surface UInt16))
  | [] => .ok []
  | vi :: rest => do
    let some y := onnxValEnvLookup env vi.name
      | throw s!"evalOnnxGraph: missing output tensor '{vi.name}'"
    checkOnnxOutputInfo vi y.shape
    match hsh : logicalToDims? y.shape with
    | some d =>
      let surf := surfaceOf d (tensorValToTensorLogical d y hsh)
      let tail ← collectOnnxOutputs env rest
      pure (surf :: tail)
    | none =>
      match hcore : logicalToDims? (onnxShapeToCoreShape y.shape) with
      | some d =>
        let yCore : TensorVal UInt16 := {
          shape := onnxShapeToCoreShape y.shape
          data := fun idx =>
            y.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape y.shape)⟩
        }
        let surf := surfaceOf d (tensorValToTensorLogical d yCore hcore)
        let tail ← collectOnnxOutputs env rest
        pure (surf :: tail)
      | none =>
        throw s!"evalOnnxGraph: output '{vi.name}' has unsupported shape {y.shape}"

/-- Whole-graph FP16 ONNX semantics on a decoded `OnnxGraph`. -/
def evalOnnxGraph (g : OnnxGraph) (inputs : Array (Machine.Surface UInt16)) :
    Except String (Array (Machine.Surface UInt16)) := do
  let initSpecs ← extractOnnxInitSpecs g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "evalOnnxGraph: graph has 0 outputs"
  let envIn ← buildOnnxInputEnv inSpecs.toList inputs.toList []
  let env0 := buildOnnxInitEnv initSpecs.toList envIn
  let envFinal ← evalOnnxNodes env0 g.nodes.toList
  let outs ← collectOnnxOutputs envFinal g.outputs.toList
  pure outs.toArray

/-- Helper validating `ModelProto.opset_import` entries structurally. -/
def checkOnnxOpsetImportsGo (seenDefault : Bool) : List OnnxOpsetImport → Except String Unit
  | [] =>
    if seenDefault then .ok ()
    else .error "ONNX model missing default-domain opset_import (minimum supported: 7)"
  | op :: rest =>
    if op.domain.isEmpty || op.domain == "ai.onnx" then
      if seenDefault then
        .error "ONNX model declares duplicate default-domain opset_import"
      else if op.version < 7 then
        .error s!"unsupported ONNX default-domain opset version {op.version} (minimum supported: 7)"
      else
        checkOnnxOpsetImportsGo true rest
    else
      checkOnnxOpsetImportsGo seenDefault rest

/-- Validate ONNX `ModelProto.opset_import` versions: require exactly one default-domain
    (`""` / `"ai.onnx"`) entry with version `>= 7` (where binary ops like `Sub` use
    NumPy-style broadcasting semantics). -/
def checkOnnxOpsetImports (ops : List OnnxOpsetImport) : Except String Unit :=
  checkOnnxOpsetImportsGo false ops

/-- Top-level ground-truth FP16 ONNX semantics over raw `.onnx` bytes and runtime input surfaces. -/
def evalOnnxBytes (rawOnnx : ByteArray) (_opts : CompileOnnxOpts)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let model ← parseOnnx rawOnnx
  checkOnnxOpsetImports model.opsetImports.toList
  evalOnnxGraph model.graph inputs

end Vane.Spec
