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

Supported operators & features:
- Arbitrary `≥ 1` static-shape FP16 runtime graph inputs (`extractOnnxInputSpecs`), static
  self-contained FP16 initializers (`raw_data` or `int32_data`, default data location),
  static self-contained `INT64` (`data_type = 7`) initializers (`raw_data` little-endian signed
  64-bit two's-complement or `int64_data`, default data location) for shape/slice parameters, and
  static self-contained quantized weight/zero-point initializers (`UINT8 = 2`, `INT8 = 3`,
  `UINT4 = 21`, `INT4 = 22`; `raw_data` or `int32_data` with LSB-first 4-bit nibble unpacking,
  default data location).
- `DequantizeLinear` (opset ≥ 19 for FP16 scale/output, including per-channel `axis = 0`;
  opset ≥ 21 for `INT4`/`UINT4` and `block_size = 0`): pure zero-`Float` static weight
  dequantization into the quantized weight side-environment (`OnnxDeqWeightMap`) with exact FP16
  scale normalization (`normalizeFp16QuantScales`), consumed by native quantized `Conv`
  (`1×1` / `3×3`, dense stride-1, `groups = 1`, `dilations = [1, 1]`, optional FP16 bias) and
  static `Gemm` (`transA = 0`, `transB = 1`, `alpha = 1.0`, `beta = 1.0`, `A:[1, Cin]`,
  `B:[Cout, Cin]`, optional FP16 bias) via `evalCoreDeqVal` + `evalCoreConvQuantVal`.
- Static `Cast` (`UINT8` / `UINT4` → `INT64`, `to = 7`, optional `saturate ∈ {0, 1}` for
  opset ≥ 19, opset ≥ 21 for `UINT4`): promotes compact unsigned quantized weight index
  initializers into `OnnxInt64InitMap` for palettized `Gather`.
- Palettized `Gather` (`data` = 1D finite FP16 codebook of length `2^b` for `b ∈ {1, 2, 4, 6, 8}`,
  `indices` = static `INT64` initializer or static `Cast` output of shape `[Cout, Cin, kH, kW]`
  with `1×1`/`3×3` kernel or `[Cout, Cin]`, `axis ∈ {0, -1}`, every index in `[0, 2^b)`):
  pure zero-`Float` palettized weight lookup (`pal1`/`pal2`/`pal4`/`pal6`/`pal8`) into
  `OnnxDeqWeightMap`, consumed by native quantized `Conv` and static `Gemm`.
- `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`: `NaN → NaN`, `-0.0`/negative → `+0.0`).
- `Clip`: exact IEEE-754 binary16 `Clip(X, min, max)` with rank-0 FP16 scalar bounds (`onnxFp16Clip`).
- `Sigmoid`: exact ANE NE LUT FP16 sigmoid (`evalCoreLutVal (.lut .sigmoid)` on 4D `[1, C, H, W]`,
  3D `[H, M, K]`, and 2D `[M, K]`).
- `Tanh` (opset ≥ 6): exact ANE NE LUT FP16 hyperbolic tangent (`evalCoreLutVal (.lut .tanh)` on
  4D `[1, C, H, W]`, 3D `[H, M, K]`, and 2D `[M, K]`).
- `HardSigmoid`: exact ANE NE LUT FP16 hard-sigmoid (`evalCoreLutVal (.lut (.hardSigmoid alpha 0.5))`,
  finite `alpha > 0` with non-zero FP16 `alpha / 0.2`, `beta = 0.5`, on 4D `[1, C, H, W]` or 2D `[1, C]`).
- `HardSwish`: exact 2-step composition `h = HardSigmoid(x; alpha = 1/6, beta = 0.5)` followed by
  `Mul(x, h)` (`evalCoreLutVal` + `evalCoreBinaryVal .mul` on 4D `[1, C, H, W]` or 2D `[1, C]`).
- `Sub` / `Add` / `Mul` / `Div`: exact ANE PE FP16 elementwise subtraction/addition/multiplication/
  division (`evalCoreBinaryVal .sub/.add/.mul/.div` / `peF16Binary` with NumPy right-aligned
  broadcasting over activation-activation and constant-initializer operands, including 2D `[M, K]`,
  3D `[H, M, K]`, and 4D `[1, C, H, W]` shapes).
- `Conv`: exact ANE NE Q15.16 FP16 2D convolution (`evalCoreConvVal`, dense & depthwise,
  optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, `dilations = [1, 1]`).
- `GlobalAveragePool`: exact ANE PE FP16 spatial mean reduction `[1, C, H, W] → [1, C, 1, 1]`
  (`evalCoreReduceVal .mean #[2, 3] true 0`).
- `MaxPool` / `AveragePool`: exact ANE FP16 2D spatial pooling (`evalCorePoolVal`,
  `1 ≤ kh ≤ 15, 1 ≤ kw ≤ 8`, `sh, sw ∈ {1, 2}`, `dilations = [1, 1]`, `ceil_mode ∈ {0, 1}`,
  `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding with `ceil_mode = 1` restricted to `NOTSET`,
  `storage_order = 0` for `MaxPool`, `count_include_pad ∈ {0, 1}` for `AveragePool` with
  `count_include_pad = 0` required whenever `ceil_mode = 1` adds extra trailing padding).
- `Concat`: exact tensor concatenation (`Vane.IR.evalConcat`), supporting 4D channel-axis (`axis ∈ {1, -3}`)
  as well as general normalized `axis` across `≥ 1` activation and/or FP16 initializer inputs.
- `Reshape` (opset ≥ 5): exact bit-preserving reshape (`Vane.IR.evalReshape`) with 1D `INT64` shape
  initializer, `allowzero ∈ {0, 1}`, 0-copy (when `allowzero = 0`), and at most one inferred `-1` dim.
- `Transpose`: exact bit-preserving permutation (`Vane.IR.evalTranspose`) with optional `perm`
  (defaulting to reverse `[rank - 1, ..., 0]`).
- `Slice` (opset ≥ 10): exact bit-preserving strided slice (`Vane.IR.evalSlice`) with 1D `INT64`
  `starts`, `ends`, optional `axes`, and optional positive `steps` initializers (fails closed for
  opset < 10 or non-positive steps/empty output).
- `MatMul`: exact ANE NE Q15.16 FP16 dynamic batched matmul (`evalCoreMatmulVal false false 0x3c00`)
  supporting 2D `[M, K] × [K, N]`, 3D `[H, M, K] × [H, K, N]` / `[H, M, K] × [K, N]`, and 4D
  `[1, H, M, K] × [1, H, K, N]` / `[1, H, M, K] × [K, N]` over activation and/or FP16 initializer inputs.
- `Flatten`: exact zero-cost view reshape `[1, C, 1, 1] → [1, C]` (`axis ∈ {0, 1, -4, -3}`).
- `Gemm`: exact ANE NE Q15.16 FP16 linear projection `Y = A * B^T (+ C)` (`alpha = 1.0`,
  `beta = 1.0`, `transA = 0`, `transB = 1`, `A:[1, Cin]`, `B:[Cout, Cin]`, optional `C:[Cout]`)
  and general 2D dynamic matmul `Y = alpha * (A * B)` (`transA = 0`, `transB = 0`, `beta = 1.0`,
  no `C`, exact finite non-zero FP16 `alpha`, `2 ≤ M ≤ 2048, 2 ≤ K ≤ 32768, 1 ≤ N ≤ 65535`).
- `Gelu` (opset ≥ 20): exact ANE NE LUT FP16 GELU (`evalCoreLutVal (.lut .gelu)`,
  optional `approximate = "none"`, over 4D `[1, C, H, W]`, 3D `[H, M, K]`, and 2D `[M, K]`).
- `Reciprocal`: exact ANE NE LUT FP16 reciprocal (`evalCoreLutVal (.lut .inverse)`).
- `Sqrt`: exact ANE NE LUT FP16 square root (`evalCoreLutVal (.lut .sqrt)`).
- `ReduceMean` (opset ≥ 7): exact ANE FP16 mean reduction (`evalCoreReduceVal .mean`, supporting
  both opset `< 18` `axes` attribute and opset `≥ 18` optional `INT64` `axes` input +
  `noop_with_empty_axes`, `keepdims ∈ {0, 1}`, negative-axis normalization, and optional squeeze).
- `Softmax` (opset ≥ 13): exact ANE FP16 5-step softmax (`reduce .max → sub → lut .exp →
  reduce .invSum → mul`, optional `axis` default `-1`, uniform across spatial and channel axes).
- `LayerNormalization` (opset ≥ 17): exact ANE FP16 layer normalization (`reduce .mean → sub →
  elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) → lut (.rsqrt 0.0) → mul →
  mul scale → optional add bias`, `axis` default `-1`, `epsilon` default `1e-5`, `stash_type = 1`).
- `Neg` (opset ≥ 6): exact ANE PE FP16 negation (`evalCoreUnaryVal .neg`, over 4D `[1, C, H, W]`,
  3D `[H, M, K]`, and 2D `[M, K]`).
- `RMSNormalization` (opset ≥ 23): exact ANE FP16 RMS normalization (`elemUnary .square →
  reduce .mean → elemUnary (.scalarAdd epsBits) → lut (.rsqrt 0.0) → mul → mul scale`,
  2 inputs `[X, Scale]`, `axis` default `-1`, `epsilon` default `1e-5`, `stash_type = 1`).
- `GroupNormalization` (opset ≥ 21): exact ANE FP16 group normalization (`num_groups ≥ 1`,
  `epsilon` default `1e-5`, `stash_type = 1`, 3 inputs `[X, scale, bias]` with 4D `[1, C, H, W]`
  or 3D `[1, C, T]` input and 1D `[C]` static FP16 `scale`/`bias` initializers), evaluated via
  the exact 7-op `reduce .mean → sub → elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
  lut (.rsqrt 0.0) → mul` core over `[1, C, H, W]` with `axes = #[1, 2, 3]` (`num_groups = 1`) or
  reshaped `[1, G, (C/G)*H, W]` with `axes = #[2, 3]` (`num_groups = G > 1`), followed by
  channel-affine `mul scale → add bias`.
- 1D `Conv` (3D FP16 and quantized/palettized): exact ANE NE Q15.16 FP16 1D convolution on 3D
  `[1, Cin, Win]` input and 3D `[Cout, CinW, K]` (`1 ≤ K ≤ 16`) static FP16 weight (`strides = [S]`
  for `S ≥ 1`, `dilations = [1]`, `group ∈ {1, Cin}`, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER`
  padding, optional 1D bias `[Cout]`): direct `[1, Cin, 1, Win]` / `[Cout, CinW, 1, K]` lifting for
  `1 ≤ K ≤ 8, S ∈ {1, 2}`, and H-axis transposed `[1, Cin, Win, 1]` / `[Cout, CinW, K, 1]`
  evaluation (plus strided `evalSlice` for `S ≥ 3`) when `9 ≤ K ≤ 16` or `S ≥ 3`; plus pointwise
  `K = 1` (`[Cout, Cin, 1]`, `strides = [1]`, `group = 1`, `pads = [0, 0]`) dequantized/palettized
  1D `Conv` via `evalCoreConvQuantVal`.
- `Split` (opset ≥ 13): exact multi-output bit-preserving tensor split along normalized `axis`
  (default `0`) with static 1D `INT64` `split` input or equal splitting (opset `< 18` exact
  divisibility; opset `≥ 18` ceil-chunking requiring `num_outputs` when `split` is omitted),
  evaluating each output slice via `Vane.IR.evalSlice` over CoreIR-supported 4D/3D/2D shapes.
- `Unsqueeze` (opset ≥ 13) & `Squeeze` (opset ≥ 13): exact bit-preserving unit-dimension
  insertion/removal (`Vane.IR.evalReshape`) with static 1D non-empty `INT64` `axes` input
  (optional for `Squeeze`) over CoreIR-supported 4D/3D/2D shapes (`2 ≤ outRank ≤ 4`).
- `BatchNormalization` (opset ≥ 9, inference mode): exact zero-`Float` ANE FP16 batch
  normalization (`epsilon` default `1e-5`, optional `momentum` default `0.9` ignored at inference,
  `training_mode = 0`, 5 inputs `[X, scale, B, input_mean, input_var]` with 4D `[1, C, H, W]` or
  3D `[1, C, T]` input and 1D `[C]` static FP16 parameter initializers), evaluated via exact
  `CoreFp16Sem` primitives `fusedScale = scale * rsqrt(var + eps)` followed by channel-affine
  `sub input_mean → mul fusedScale → add B`.
- `Pad` (opset ≥ 11, constant mode): exact bit-preserving constant padding (`mode = "constant"`,
  2 or 3 inputs `[data, pads, constant_value?]` with 4D `[1, C, H, W]` or 3D `[1, C, T]` input,
  non-negative static 1D `INT64` `pads` with zero batch padding and 32-element W-axis DMA
  alignment, and optional non-NaN scalar FP16 `constant_value` defaulting to `+0.0` with `-0.0`
  canonicalized to `+0.0`), evaluated via identity for all-zero pads or sequential
  `Vane.IR.evalConcat` along C, H, and W axes (with zero-copy 3D↔4D lift/unlift).
- Static `FLOAT32` (`data_type = 1`) initializers (`OnnxF32InitMap`, raw IEEE-754 binary32 bits,
  consumable only by `Cast(to=FLOAT16)` or `Identity`), `Constant` (opset ≥ 9 `value` TensorProto;
  opset ≥ 12 `value_int`/`value_ints`/`value_float`/`value_floats`), `Shape` (opset ≥ 1, opset ≥ 15
  optional `start`/`end`), `Identity`, extended `Cast` (`INT64 → INT64`, `FP16 → FP16`, exact
  zero-`Float` IEEE-754 RNE `FLOAT32 → FP16`), static `INT64` shape-graph ops (`Gather`, `Slice`,
  `Unsqueeze`, `Squeeze`, `Reshape`, `Concat`, `Add`, `Sub`, `Mul`, `Div`, `ConstantOfShape`,
  `Expand`), `Erf` (opset ≥ 9), `Pow` (opset ≥ 7 for scalar FP16 exponents `{2, 1, 0.5, -0.5, -1, 3}`),
  FP16 `Expand` (opset ≥ 8), activation `Gather` (opset ≥ 1 with scalar/1D `INT64` indices),
  power-of-two patchify 2D `Conv` (`kh = kw = sy = sx = 2^m` for `m ∈ {2, 3, 4}` via `m`-stage
  `2×2 s=2` `evalCoreConvVal` composition), and arbitrary-rank pure-view intermediates in
  `Unsqueeze`, `Squeeze`, and `Split`.
- Dense/spatial unary, binary, normalization, upsampling, and transposed convolution operators
  (pure zero-`Float`): `LeakyRelu` (opset ≥ 6), `Elu` (opset ≥ 6), `Swish` (opset ≥ 24, `alpha = 1.0`),
  `Abs` (opset ≥ 6), `Exp` (opset ≥ 6), `PRelu` (opset ≥ 9, unidirectional broadcast),
  `InstanceNormalization` (opset ≥ 6, 4D/3D), `Resize` (opset ≥ 11, 4D/3D `"nearest"` exact
  bit-preserving power-of-two spatial replication like `Expand`/`Gather`/`Slice`/`Concat`, and
  `"linear"` `2×` edge-padded Q15.16 NE `phaseConv` upsampling under `"half_pixel"`,
  `"pytorch_half_pixel"`, or `"asymmetric"`), and `ConvTranspose` (opset ≥ 1, 2D and 1D polyphase
  transposed convolution via Q15.16 NE `evalCorePhaseConvVal` / `evalCoreConvVal`, consistent with
  `Conv`/`MatMul`).
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.Pe
open Vane.Pool
open Vane.Quant
open Vane.Register
open Vane.Float16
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
    Restricts compilation to self-contained static-shape FP16 `.onnx` bytes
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

/-- ONNX `TensorProto.DataType.INT64 = 7`. -/
def onnxInt64 : Nat := 7

/-- Signed 64-bit integer lower bound `-2^63` (`INT64_MIN`). -/
def onnxInt64Min : Int := -9223372036854775808

/-- Signed 64-bit integer upper bound `2^63 - 1` (`INT64_MAX`). -/
def onnxInt64Max : Int := 9223372036854775807

/-- Check whether an integer fits in signed 64-bit `INT64` (`[-2^63, 2^63 - 1]`). -/
def isValidOnnxInt64 (v : Int) : Bool :=
  onnxInt64Min ≤ v && v ≤ onnxInt64Max

/-- Validated static `INT64` ONNX initializer descriptor (used for `Reshape` / `Slice`
    shape and slice-bound tensors). -/
structure OnnxInt64InitSpec where
  name : String
  shape : List Nat
  values : Array Int
  valuesSize : values.size = shapeProd shape
  deriving Repr, BEq

/-- Association-list map from ONNX initializer name to validated `OnnxInt64InitSpec`. -/
abbrev OnnxInt64InitMap := List (String × OnnxInt64InitSpec)

/-- Look up an `INT64` initializer by `name`. -/
def onnxInt64EnvLookup : OnnxInt64InitMap → String → Option OnnxInt64InitSpec
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxInt64EnvLookup rest name

/-- Parse non-negative static ONNX `INT64` initializer dimensions. -/
def parseNonNegInitDims : List Int → Except String (List Nat)
  | [] => .ok []
  | d :: rest =>
    if d < 0 then
      .error s!"negative ONNX INT64 initializer dimension {d} is unsupported"
    else
      match parseNonNegInitDims rest with
      | .ok tail => .ok (d.toNat :: tail)
      | .error e => .error e

/-- Decode one little-endian signed 64-bit two's-complement integer at byte offset `off`. -/
def decodeOnnxInt64WordLE (raw : ByteArray) (off : Nat) : Int :=
  let b0 := (raw.get! off).toNat
  let b1 := (raw.get! (off + 1)).toNat
  let b2 := (raw.get! (off + 2)).toNat
  let b3 := (raw.get! (off + 3)).toNat
  let b4 := (raw.get! (off + 4)).toNat
  let b5 := (raw.get! (off + 5)).toNat
  let b6 := (raw.get! (off + 6)).toNat
  let b7 := (raw.get! (off + 7)).toNat
  let u : Nat :=
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)
  if u >= 0x8000000000000000 then (u : Int) - (0x10000000000000000 : Int)
  else (u : Int)

/-- Decode `rem` consecutive little-endian signed 64-bit integers starting at byte offset `off`. -/
def decodeOnnxInt64RawAux (raw : ByteArray) (off rem : Nat) (acc : Array Int) : Array Int :=
  match rem with
  | 0 => acc
  | k + 1 => decodeOnnxInt64RawAux raw (off + 8) k (acc.push (decodeOnnxInt64WordLE raw off))

/-- Decode and validate the shape and signed 64-bit integer elements of an ONNX `INT64`
    `TensorProto`, supporting both `int64_data` and little-endian two's-complement `raw_data`. -/
def parseOnnxInt64TensorPayload (t : OnnxTensor) : Except String (List Nat × Array Int) := do
  if t.dataLocation != onnxDataDefault then
    throw s!"ONNX INT64 initializer '{t.name}' uses external data_location {t.dataLocation} (unsupported)"
  if t.dataType != onnxInt64 then
    throw s!"ONNX INT64 initializer '{t.name}' has data_type {t.dataType} (expected INT64=7)"
  if !t.floatData.isEmpty || !t.int32Data.isEmpty || !t.doubleData.isEmpty then
    throw s!"ONNX INT64 initializer '{t.name}' has non-INT64 typed data payload"
  let sh ←
    match parseNonNegInitDims t.dims.toList with
    | .ok s => pure s
    | .error e => throw s!"ONNX INT64 initializer '{t.name}': {e}"
  let nElems := shapeProd sh
  if !t.rawData.isEmpty && !t.int64Data.isEmpty then
    throw s!"ONNX INT64 initializer '{t.name}' specifies both raw_data and int64_data"
  else if !t.rawData.isEmpty then
    if t.rawData.size != 8 * nElems then
      throw s!"ONNX INT64 initializer '{t.name}' raw_data byte size {t.rawData.size} != expected {8 * nElems}"
    pure (sh, decodeOnnxInt64RawAux t.rawData 0 nElems #[])
  else if !t.int64Data.isEmpty then
    if t.int64Data.size != nElems then
      throw s!"ONNX INT64 initializer '{t.name}' int64_data length {t.int64Data.size} != expected {nElems}"
    pure (sh, t.int64Data)
  else if nElems == 0 then
    pure (sh, #[])
  else
    throw s!"ONNX INT64 initializer '{t.name}' has empty data payload"

/-- Decode an ONNX `INT64` `TensorProto` into `(shape, values)` (returning `none` on any
    validation or payload error). -/
def decodeOnnxInt64Tensor? (t : OnnxTensor) : Option (List Nat × Array Int) :=
  match parseOnnxInt64TensorPayload t with
  | .ok v => some v
  | .error _ => none

/-- Parse and validate one self-contained static `INT64` ONNX initializer `TensorProto`. -/
def parseOnnxInt64InitSpec (t : OnnxTensor) : Except String OnnxInt64InitSpec := do
  if t.name.isEmpty then
    throw "ONNX initializer has empty name"
  let (sh, vals) ← parseOnnxInt64TensorPayload t
  if hSz : vals.size = shapeProd sh then
    pure { name := t.name, shape := sh, values := vals, valuesSize := hSz }
  else
    throw s!"ONNX INT64 initializer '{t.name}' element count {vals.size} != expected {shapeProd sh}"

/-- ONNX `TensorProto.DataType.UINT8 = 2`. -/
def onnxUint8 : Nat := 2

/-- ONNX `TensorProto.DataType.INT8 = 3`. -/
def onnxInt8 : Nat := 3

/-- ONNX `TensorProto.DataType.UINT4 = 21`. -/
def onnxUint4 : Nat := 21

/-- ONNX `TensorProto.DataType.INT4 = 22`. -/
def onnxInt4 : Nat := 22

/-- Validated static quantized ONNX initializer descriptor (`UINT8`, `INT8`, `UINT4`, `INT4`). -/
structure OnnxQuantInitSpec where
  name : String
  format : QuantFormat
  shape : List Nat
  codes : ByteArray
  posDims : shape.all (· > 0) = true
  codesSize : codes.size = shapeProd shape

/-- Association-list map from ONNX initializer name to validated `OnnxQuantInitSpec`. -/
abbrev OnnxQuantInitMap := List (String × OnnxQuantInitSpec)

/-- Look up a quantized initializer by `name`. -/
def onnxQuantInitLookup : OnnxQuantInitMap → String → Option OnnxQuantInitSpec
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxQuantInitLookup rest name

/-- Return `true` iff `dt` is a supported ONNX quantized integer `TensorProto.DataType`. -/
def isOnnxQuantDataType (dt : Nat) : Bool :=
  dt == onnxUint8 || dt == onnxInt8 || dt == onnxUint4 || dt == onnxInt4

/-- Decode ONNX `UINT8` or packed 4-bit `int32_data` entries in `[0, 255]` into raw bytes. -/
def decodeOnnxUint8Int32Data : List Int → ByteArray → Except String ByteArray
  | [], acc => .ok acc
  | v :: rest, acc =>
    if v < 0 || v > 255 then
      .error s!"ONNX unsigned byte int32_data value {v} out of range [0, 255]"
    else
      decodeOnnxUint8Int32Data rest (acc.push v.toNat.toUInt8)

/-- Decode ONNX `INT8` `int32_data` entries in `[-128, 127]` into two's-complement code bytes. -/
def decodeOnnxInt8Int32Data : List Int → ByteArray → Except String ByteArray
  | [], acc => .ok acc
  | v :: rest, acc =>
    if v < -128 || v > 127 then
      .error s!"ONNX INT8 int32_data value {v} out of range [-128, 127]"
    else
      let b : UInt8 := (if v < 0 then (v + 256).toNat else v.toNat).toUInt8
      decodeOnnxInt8Int32Data rest (acc.push b)

/-- Unpack `nElems` LSB-first 4-bit nibbles from packed `raw` bytes (2 nibbles/byte) into
    `nElems` low-nibble bytes (`0..15`). -/
def unpackOnnx4BitRaw (raw : ByteArray) (nElems : Nat) : ByteArray :=
  ⟨Array.ofFn (n := nElems) fun i =>
    let b := raw.get! (i.val / 2)
    let shift := 4 * (i.val % 2)
    ((b.toNat >>> shift) &&& 0x0f).toUInt8⟩

/-- Parse and validate one self-contained static quantized ONNX initializer `TensorProto`
    (`UINT8 = 2`, `INT8 = 3`, `UINT4 = 21`, `INT4 = 22`). -/
def parseOnnxQuantInitSpec (t : OnnxTensor) : Except String OnnxQuantInitSpec := do
  if t.name.isEmpty then
    throw "ONNX quantized initializer has empty name"
  if t.dataLocation != onnxDataDefault then
    throw s!"ONNX quantized initializer '{t.name}' uses external data_location {t.dataLocation} (unsupported)"
  if !t.floatData.isEmpty || !t.int64Data.isEmpty || !t.doubleData.isEmpty then
    throw s!"ONNX quantized initializer '{t.name}' has non-integer typed data payload"
  let fmt : QuantFormat ←
    if t.dataType == onnxUint8 then pure .uint8
    else if t.dataType == onnxInt8 then pure .int8
    else if t.dataType == onnxUint4 then pure .uint4
    else if t.dataType == onnxInt4 then pure .int4
    else
      throw s!"ONNX quantized initializer '{t.name}' has unsupported data_type {t.dataType} (supported: UINT8=2, INT8=3, UINT4=21, INT4=22)"
  if t.dims.size > 4 then
    throw s!"ONNX quantized initializer '{t.name}' has unsupported rank {t.dims.size} (supported: 0..4)"
  match hSh : parseStaticInitDims t.dims.toList with
  | .error e => throw s!"ONNX quantized initializer '{t.name}': {e}"
  | .ok sh =>
    let nElems := shapeProd sh
    let codes ←
      if !t.rawData.isEmpty && !t.int32Data.isEmpty then
        throw s!"ONNX quantized initializer '{t.name}' specifies both raw_data and int32_data"
      else if !t.rawData.isEmpty then
        match fmt with
        | .uint8 | .int8 =>
          if t.rawData.size != nElems then
            throw s!"ONNX quantized initializer '{t.name}' raw_data byte size {t.rawData.size} != expected {nElems}"
          else
            pure t.rawData
        | .uint4 | .int4 =>
          let expBytes := (nElems + 1) / 2
          if t.rawData.size != expBytes then
            throw s!"ONNX quantized initializer '{t.name}' 4-bit raw_data byte size {t.rawData.size} != expected {expBytes}"
          else
            pure (unpackOnnx4BitRaw t.rawData nElems)
        | .pal _ =>
          throw s!"ONNX quantized initializer '{t.name}': unexpected palette format"
      else if !t.int32Data.isEmpty then
        match fmt with
        | .uint8 =>
          if t.int32Data.size != nElems then
            throw s!"ONNX quantized initializer '{t.name}' int32_data length {t.int32Data.size} != expected {nElems}"
          else
            decodeOnnxUint8Int32Data t.int32Data.toList ByteArray.empty
        | .int8 =>
          if t.int32Data.size != nElems then
            throw s!"ONNX quantized initializer '{t.name}' int32_data length {t.int32Data.size} != expected {nElems}"
          else
            decodeOnnxInt8Int32Data t.int32Data.toList ByteArray.empty
        | .uint4 | .int4 =>
          let expBytes := (nElems + 1) / 2
          if t.int32Data.size != expBytes then
            throw s!"ONNX quantized initializer '{t.name}' 4-bit packed int32_data length {t.int32Data.size} != expected {expBytes}"
          else do
            let packed ← decodeOnnxUint8Int32Data t.int32Data.toList ByteArray.empty
            pure (unpackOnnx4BitRaw packed nElems)
        | .pal _ =>
          throw s!"ONNX quantized initializer '{t.name}': unexpected palette format"
      else
        throw s!"ONNX quantized initializer '{t.name}' has empty data payload"
    if hSz : codes.size = nElems then
      pure {
        name := t.name
        format := fmt
        shape := sh
        codes := codes
        posDims := parseStaticInitDims_pos hSh
        codesSize := hSz
      }
    else
      throw s!"ONNX quantized initializer '{t.name}' decoded code size {codes.size} != expected {nElems}"

/-- Extract FP16, `INT64`, and quantized (`UINT8`/`INT8`/`UINT4`/`INT4`) initializer descriptors
    from `ts`, enforcing global name uniqueness across all three tables and rejecting unsupported
    data types. -/
def extractOnnxAllInitSpecsWithQuantAux :
    List OnnxTensor → List String →
      Except String (List OnnxInitSpec × OnnxInt64InitMap × OnnxQuantInitMap)
  | [], _ => .ok ([], [], [])
  | t :: rest, seen => do
    if t.dataType == onnxFloat16 then
      let spec ← parseOnnxInitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail) ← extractOnnxAllInitSpecsWithQuantAux rest (spec.name :: seen)
      pure (spec :: fp16Tail, i64Tail, qTail)
    else if t.dataType == onnxInt64 then
      let spec ← parseOnnxInt64InitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail) ← extractOnnxAllInitSpecsWithQuantAux rest (spec.name :: seen)
      pure (fp16Tail, (spec.name, spec) :: i64Tail, qTail)
    else if isOnnxQuantDataType t.dataType then
      let spec ← parseOnnxQuantInitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail) ← extractOnnxAllInitSpecsWithQuantAux rest (spec.name :: seen)
      pure (fp16Tail, i64Tail, (spec.name, spec) :: qTail)
    else
      throw s!"ONNX initializer '{t.name}' has data_type {t.dataType} (only FLOAT16=10, INT64=7, UINT8=2, INT8=3, UINT4=21, and INT4=22 are supported)"

/-- Extract validated static FP16, `INT64`, and quantized initializer descriptors from an
    `OnnxGraph`. -/
def extractOnnxAllInitSpecsWithQuant (g : OnnxGraph) :
    Except String (Array OnnxInitSpec × OnnxInt64InitMap × OnnxQuantInitMap) := do
  let (fp16List, i64Map, qMap) ← extractOnnxAllInitSpecsWithQuantAux g.initializers.toList []
  pure (fp16List.toArray, i64Map, qMap)

/-- ONNX `TensorProto.DataType.FLOAT = 1` (IEEE-754 binary32). -/
def onnxFloat32 : Nat := 1

/-- Pure zero-`Float` IEEE-754 binary32-to-binary16 conversion using exact round-to-nearest-even.
    Handles normals, subnormals, `±0.0`, overflow to `±Inf`, and canonicalizes any `NaN` to
    `0x7e00`. -/
def f32BitsToF16 (u : UInt32) : UInt16 :=
  let sign : UInt16 := ((u >>> 16) &&& 0x8000).toUInt16
  let exp : Nat := ((u >>> 23) &&& 0xff).toNat
  let frac : Nat := (u &&& 0x7fffff).toNat
  if exp == 0xff then
    if frac == 0 then
      sign ||| 0x7c00
    else
      0x7e00
  else if exp == 0 then
    -- Binary32 zero or subnormal (|x| < 2^-126 << 2^-25) rounds to signed zero.
    sign
  else
    let e : Int := (exp : Int) - 127
    let sig : Nat := (1 <<< 23) ||| frac
    if e > 16 then
      sign ||| 0x7c00
    else if e >= -14 then
      let q0 := sig >>> 13
      let rem := sig &&& 0x1fff
      let half := 0x1000
      let roundUp := rem > half || (rem == half && (q0 &&& 1) == 1)
      let (q, eFin) :=
        if roundUp then
          let q1 := q0 + 1
          if q1 == 0x800 then (0x400, e + 1) else (q1, e)
        else
          (q0, e)
      if eFin > 15 then
        sign ||| 0x7c00
      else
        sign ||| (((eFin + 15).toNat.toUInt16) <<< 10) ||| (q.toUInt16 &&& 0x3ff)
    else
      -- Subnormal / underflow: target LSB is 2^-24, sig LSB is 2^(e - 23) -> shift = -1 - e.
      let shift : Nat := (-1 - e).toNat
      if shift > 24 then
        sign
      else if shift == 24 then
        if frac > 0 then sign ||| 0x0001 else sign
      else
        let q0 := sig >>> shift
        let rem := sig &&& ((1 <<< shift) - 1)
        let half := 1 <<< (shift - 1)
        let roundUp := rem > half || (rem == half && (q0 &&& 1) == 1)
        let q := if roundUp then q0 + 1 else q0
        if q == 0x400 then
          sign ||| 0x0400
        else
          sign ||| q.toUInt16

/-- Validated static `FLOAT32` ONNX initializer descriptor storing raw IEEE-754 binary32 bit
    patterns (zero `Float`, consumable only by `Cast(to=FLOAT16)` or `Identity`). -/
structure OnnxF32InitSpec where
  name : String
  shape : List Nat
  bits : Array UInt32
  bitsSize : bits.size = shapeProd shape
  deriving Repr, BEq

/-- Association-list map from ONNX tensor name to validated `OnnxF32InitSpec`. -/
abbrev OnnxF32InitMap := List (String × OnnxF32InitSpec)

/-- Look up a static `FLOAT32` tensor by `name`. -/
def onnxF32EnvLookup : OnnxF32InitMap → String → Option OnnxF32InitSpec
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxF32EnvLookup rest name

/-- Decode one little-endian 32-bit unsigned word at byte offset `off`. -/
def decodeOnnxF32WordLE (raw : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (raw.get! off).toUInt32
  let b1 := (raw.get! (off + 1)).toUInt32
  let b2 := (raw.get! (off + 2)).toUInt32
  let b3 := (raw.get! (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Decode and validate the shape and raw IEEE-754 binary32 bit payload of an ONNX `FLOAT32`
    `TensorProto`, supporting both little-endian `raw_data` and `float_data`. -/
def parseOnnxF32TensorPayload (t : OnnxTensor) : Except String (List Nat × Array UInt32) := do
  if t.dataLocation != onnxDataDefault then
    throw s!"ONNX FLOAT32 initializer '{t.name}' uses external data_location {t.dataLocation} (unsupported)"
  if t.dataType != onnxFloat32 then
    throw s!"ONNX FLOAT32 initializer '{t.name}' has data_type {t.dataType} (expected FLOAT=1)"
  if !t.int32Data.isEmpty || !t.int64Data.isEmpty || !t.doubleData.isEmpty then
    throw s!"ONNX FLOAT32 initializer '{t.name}' has non-FLOAT32 typed data payload"
  let sh ←
    match parseNonNegInitDims t.dims.toList with
    | .ok s => pure s
    | .error e => throw s!"ONNX FLOAT32 initializer '{t.name}': {e}"
  let nElems := shapeProd sh
  if !t.rawData.isEmpty && !t.floatDataBits.isEmpty then
    throw s!"ONNX FLOAT32 initializer '{t.name}' specifies both raw_data and float_data"
  else if !t.rawData.isEmpty then
    if t.rawData.size != 4 * nElems then
      throw s!"ONNX FLOAT32 initializer '{t.name}' raw_data byte size {t.rawData.size} != expected {4 * nElems}"
    pure (sh, Array.ofFn (n := nElems) fun i => decodeOnnxF32WordLE t.rawData (4 * i.val))
  else if !t.floatDataBits.isEmpty then
    if t.floatDataBits.size != nElems then
      throw s!"ONNX FLOAT32 initializer '{t.name}' float_data length {t.floatDataBits.size} != expected {nElems}"
    pure (sh, t.floatDataBits)
  else if nElems == 0 then
    pure (sh, #[])
  else
    throw s!"ONNX FLOAT32 initializer '{t.name}' has empty data payload"

/-- Parse and validate one self-contained static `FLOAT32` ONNX initializer `TensorProto`. -/
def parseOnnxF32InitSpec (t : OnnxTensor) : Except String OnnxF32InitSpec := do
  if t.name.isEmpty then
    throw "ONNX FLOAT32 initializer has empty name"
  let (sh, bits) ← parseOnnxF32TensorPayload t
  if hSz : bits.size = shapeProd sh then
    pure { name := t.name, shape := sh, bits := bits, bitsSize := hSz }
  else
    throw s!"ONNX FLOAT32 initializer '{t.name}' element count {bits.size} != expected {shapeProd sh}"

/-- Extract FP16, `INT64`, quantized (`UINT8`/`INT8`/`UINT4`/`INT4`), and `FLOAT32` initializer
    descriptors from `ts`, enforcing global name uniqueness across all four tables and rejecting
    unsupported data types. -/
def extractOnnxAllInitSpecsWithF32Aux :
    List OnnxTensor → List String →
      Except String (List OnnxInitSpec × OnnxInt64InitMap × OnnxQuantInitMap × OnnxF32InitMap)
  | [], _ => .ok ([], [], [], [])
  | t :: rest, seen => do
    if t.dataType == onnxFloat16 then
      let spec ← parseOnnxInitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail, f32Tail) ←
        extractOnnxAllInitSpecsWithF32Aux rest (spec.name :: seen)
      pure (spec :: fp16Tail, i64Tail, qTail, f32Tail)
    else if t.dataType == onnxInt64 then
      let spec ← parseOnnxInt64InitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail, f32Tail) ←
        extractOnnxAllInitSpecsWithF32Aux rest (spec.name :: seen)
      pure (fp16Tail, (spec.name, spec) :: i64Tail, qTail, f32Tail)
    else if isOnnxQuantDataType t.dataType then
      let spec ← parseOnnxQuantInitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail, f32Tail) ←
        extractOnnxAllInitSpecsWithF32Aux rest (spec.name :: seen)
      pure (fp16Tail, i64Tail, (spec.name, spec) :: qTail, f32Tail)
    else if t.dataType == onnxFloat32 then
      let spec ← parseOnnxF32InitSpec t
      if seen.contains spec.name then
        throw s!"duplicate ONNX initializer name '{spec.name}'"
      let (fp16Tail, i64Tail, qTail, f32Tail) ←
        extractOnnxAllInitSpecsWithF32Aux rest (spec.name :: seen)
      pure (fp16Tail, i64Tail, qTail, (spec.name, spec) :: f32Tail)
    else
      throw s!"ONNX initializer '{t.name}' has data_type {t.dataType} (only FLOAT16=10, FLOAT=1, INT64=7, UINT8=2, INT8=3, UINT4=21, and INT4=22 are supported)"

/-- Extract validated static FP16, `INT64`, quantized, and `FLOAT32` initializer descriptors from
    an `OnnxGraph`. -/
def extractOnnxAllInitSpecsWithF32 (g : OnnxGraph) :
    Except String (Array OnnxInitSpec × OnnxInt64InitMap × OnnxQuantInitMap × OnnxF32InitMap) := do
  let (fp16List, i64Map, qMap, f32Map) ← extractOnnxAllInitSpecsWithF32Aux g.initializers.toList []
  pure (fp16List.toArray, i64Map, qMap, f32Map)

/-- Extract validated static FP16 runtime input descriptors from an `OnnxGraph` (`≥ 1` inputs,
    disjoint from all FP16, `INT64`, quantized, and `FLOAT32` initializer names; also validates all
    self-contained initializers). -/
def extractOnnxInputSpecs (g : OnnxGraph) : Except String (Array OnnxInputSpec) := do
  let (fp16Inits, i64Inits, quantInits, f32Inits) ← extractOnnxAllInitSpecsWithF32 g
  if g.inputs.isEmpty then
    throw "ONNX graph has 0 inputs"
  let initNames :=
    fp16Inits.toList.map (·.name) ++ i64Inits.map (·.1) ++ quantInits.map (·.1) ++ f32Inits.map (·.1)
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

/-- Lift a 2D `[m, k]` tensor to 3D `[1, m, k]` preserving flat element order identically,
    leaving all other ranks unchanged (used for 2D `[M, K]` (`M ≥ 2`) PE binary fallback). -/
def liftOnnxTensorVal2DTo3D (t : TensorVal UInt16) : TensorVal UInt16 :=
  match hSh : t.shape with
  | [m, k] =>
    have hProd : shapeProd [1, m, k] = shapeProd t.shape := by
      rw [hSh]; simp [shapeProd]
    { shape := [1, m, k], data := fun idx => t.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }
  | _ => t

/-- Fallback PE binary evaluation for 2D `[M, K]` (`M ≥ 2, K ≥ 1`) output shapes by lifting
    rank-2 operands to `[1, M, K]` via `evalCoreBinaryVal` and unlifting the output back to
    `[M, K]`. -/
def evalOnnxPeBinary2DFallback (bop : ElemBinaryOp) (lhs rhs : TensorVal UInt16)
    (outSh : List Nat) : Option (TensorVal UInt16) :=
  match outSh with
  | [m, k] =>
    if m >= 2 && k >= 1 then
      let lhs3 := liftOnnxTensorVal2DTo3D lhs
      let rhs3 := liftOnnxTensorVal2DTo3D rhs
      let outTy3 : TensorType := { shape := #[1, m, k], dtype := .fp16 }
      match evalCoreBinaryVal bop lhs3 rhs3 outTy3 with
      | some [y3] =>
        if hY : y3.shape = [1, m, k] then
          have hProd : shapeProd [m, k] = shapeProd y3.shape := by
            rw [hY]; simp [shapeProd]
          some { shape := [m, k], data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }
        else none
      | _ => none
    else none
  | _ => none

/-- Evaluate one binary PE FP16 ONNX node (`Add`, `Sub`, `Mul`, or `Div`) with NumPy right-aligned
    broadcasting across activation and/or FP16 initializer operands. -/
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
  | _ =>
    match evalOnnxPeBinary2DFallback bop lhs rhs outSh with
    | some y => pure ((outName, y) :: env)
    | none =>
      throw s!"evalOnnxNode: {opName} unsupported broadcast geometry {lhs.shape} and {rhs.shape} -> {outSh}"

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

/-- Look up a list of ONNX tensor names in `env`. -/
def lookupOnnxInputs (opName : String) (env : OnnxValEnv) :
    List String → Except String (List (TensorVal UInt16))
  | [] => .ok []
  | name :: rest => do
    let some t := onnxValEnvLookup env name
      | throw s!"evalOnnxNode: unknown {opName} input tensor '{name}'"
    let tail ← lookupOnnxInputs opName env rest
    pure (t :: tail)

/-- Evaluate one ONNX `Concat` node over `≥ 1` activation and/or FP16 initializer inputs along
    any valid normalized `axis ∈ [-rank, rank - 1]` via `Vane.IR.evalConcat`. -/
def evalOnnxConcat (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.isEmpty || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Concat expects >= 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxConcatAxisAux none nd.attributes.toList
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Concat output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let ts ← lookupOnnxInputs "Concat" env nd.inputs.toList
  match ts with
  | [] => throw "evalOnnxNode: Concat expects >= 1 input"
  | t0 :: _ =>
    let rank := t0.shape.length
    if rank == 0 then
      throw "evalOnnxNode: Concat does not support rank-0 inputs"
    let normAxis := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
    if normAxis < 0 || normAxis >= (rank : Int) then
      throw s!"evalOnnxNode: Concat axis={rawAxis} out of range for rank {rank}"
    let ax := normAxis.toNat
    match evalConcat ax ts with
    | some y => pure ((outName, y) :: env)
    | none => throw s!"evalOnnxNode: Concat evaluation failed for axis={rawAxis} and shapes {ts.map (·.shape)}"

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
    unknown, duplicate, out-of-range, or unsupported attribute values, with `ceil_mode ∈ {0, 1}`). -/
def parseOnnxPoolAttrsAux (opName : String) (kind : PoolKind) :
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
            parseOnnxPoolAttrsAux opName kind rest { acc with autoPad := s, hasAutoPad := true }
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error s!"{opName}: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'kernel_shape' must have INTS type"
      else match a.ints.toList with
        | [kh, kw] =>
          if kh <= 0 || kw <= 0 then .error s!"{opName}: non-positive kernel_shape [{kh}, {kw}]"
          else if kh > 15 || kw > 8 then
            .error s!"{opName}: kernel_shape [{kh}, {kw}] exceeds supported bounds (1..15 x 1..8)"
          else
            parseOnnxPoolAttrsAux opName kind rest { acc with kernelShape? := some (kh.toNat, kw.toNat) }
        | _ => .error s!"{opName}: 2D kernel_shape expected 2 ints, got {a.ints.size}"
    | "strides" =>
      if acc.strides?.isSome then .error s!"{opName}: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'strides' must have INTS type"
      else match a.ints.toList with
        | [sh, sw] =>
          if (sh != 1 && sh != 2) || (sw != 1 && sw != 2) then
            .error s!"{opName}: unsupported strides [{sh}, {sw}] (only 1 or 2 supported)"
          else
            parseOnnxPoolAttrsAux opName kind rest { acc with strides? := some (sh.toNat, sw.toNat) }
        | _ => .error s!"{opName}: 2D strides expected 2 ints, got {a.ints.size}"
    | "pads" =>
      if acc.pads?.isSome then .error s!"{opName}: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'pads' must have INTS type"
      else match a.ints.toList with
        | [pt, pl, pb, pr] =>
          if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
            .error s!"{opName}: negative pads [{pt}, {pl}, {pb}, {pr}]"
          else
            parseOnnxPoolAttrsAux opName kind rest { acc with pads? := some (pt.toNat, pl.toNat, pb.toNat, pr.toNat) }
        | _ => .error s!"{opName}: 2D pads expected 4 ints, got {a.ints.size}"
    | "dilations" =>
      if acc.dilations?.isSome then .error s!"{opName}: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'dilations' must have INTS type"
      else match a.ints.toList with
        | [dy, dx] =>
          if dy != 1 || dx != 1 then
            .error s!"{opName}: unsupported dilations [{dy}, {dx}] (only [1, 1] supported)"
          else
            parseOnnxPoolAttrsAux opName kind rest { acc with dilations? := some (1, 1) }
        | _ => .error s!"{opName}: 2D dilations expected 2 ints, got {a.ints.size}"
    | "ceil_mode" =>
      if acc.hasCeilMode then .error s!"{opName}: duplicate 'ceil_mode' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'ceil_mode' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"{opName}: unsupported ceil_mode={a.i} (expected 0 or 1)"
      else
        parseOnnxPoolAttrsAux opName kind rest { acc with ceilMode := a.i.toNat, hasCeilMode := true }
    | "storage_order" =>
      match kind with
      | .max =>
        if acc.hasStorageOrder then .error s!"{opName}: duplicate 'storage_order' attribute"
        else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'storage_order' must have INT type"
        else if a.i != 0 then .error s!"{opName}: unsupported storage_order={a.i} (only 0 supported)"
        else parseOnnxPoolAttrsAux opName kind rest { acc with hasStorageOrder := true }
      | .avg => .error s!"{opName}: unsupported attribute 'storage_order'"
    | "count_include_pad" =>
      match kind with
      | .avg =>
        if acc.hasCountIncludePad then .error s!"{opName}: duplicate 'count_include_pad' attribute"
        else if a.attrType != 0 && a.attrType != 2 then .error s!"{opName}: 'count_include_pad' must have INT type"
        else if a.i != 0 && a.i != 1 then
          .error s!"{opName}: unsupported count_include_pad={a.i} (expected 0 or 1)"
        else
          parseOnnxPoolAttrsAux opName kind rest { acc with countIncludePad := a.i.toNat, hasCountIncludePad := true }
      | .max => .error s!"{opName}: unsupported attribute 'count_include_pad'"
    | other => .error s!"{opName}: unsupported attribute '{other}'"

/-- Parse ONNX 2D `MaxPool` or `AveragePool` attributes with `ceil_mode ∈ {0, 1}`. -/
def parseOnnxPoolAttrsWithCeil (opName : String) (kind : PoolKind) (attrs : List OnnxAttribute) :
    Except String OnnxPoolAttrs :=
  parseOnnxPoolAttrsAux opName kind attrs {}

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
  let attrs ← parseOnnxPoolAttrsWithCeil opName kind nd.attributes.toList
  let rp ← resolveOnnxPool opName kind attrs x.shape
  let outTy : TensorType := { shape := rp.outShape.toArray, dtype := .fp16 }
  match evalCorePoolVal kind rp.kh rp.kw rp.sh rp.sw rp.pad rp.excludePad x outTy with
  | some [y] => pure ((outName, y) :: env)
  | _ => throw s!"evalOnnxNode: {opName} evaluation failed for shape {x.shape} -> {rp.outShape}"

/-- Parse ONNX `Transpose` attributes (optional INTS `perm`). -/
def parseOnnxTransposePermAux (perm? : Option (Array Int)) :
    List OnnxAttribute → Except String (Option (Array Int))
  | [] => .ok perm?
  | a :: rest =>
    if a.name == "perm" then
      if perm?.isSome then .error "Transpose: duplicate 'perm' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Transpose: 'perm' must have INTS type"
      else parseOnnxTransposePermAux (some a.ints) rest
    else
      .error s!"Transpose: unsupported attribute '{a.name}'"

/-- Convert raw signed ONNX `perm` entries to `Nat`s after bounds checking `[0, rank)`. -/
def parseOnnxPermList (rank : Nat) : List Int → Except String (List Nat)
  | [] => .ok []
  | p :: rest =>
    if p < 0 || p >= (rank : Int) then
      .error s!"Transpose: perm entry {p} out of range [0, {rank})"
    else
      match parseOnnxPermList rank rest with
      | .ok tail => .ok (p.toNat :: tail)
      | .error e => .error e

/-- Resolve and validate the ONNX `Transpose` permutation for a tensor of rank `rank`
    (defaulting to reverse `[rank - 1, ..., 0]` when `perm` is omitted). -/
def resolveOnnxTransposePerm (rank : Nat) (perm? : Option (Array Int)) : Except String (Array Nat) := do
  let permNat : Array Nat ←
    match perm? with
    | none => pure (List.range rank).reverse.toArray
    | some raw =>
      if raw.size != rank then
        throw s!"Transpose: perm length {raw.size} != input rank {rank}"
      let ps ← parseOnnxPermList rank raw.toList
      pure ps.toArray
  if !isValidPerm permNat then
    throw s!"Transpose: invalid permutation {permNat.toList} for rank {rank}"
  pure permNat

/-- Evaluate one ONNX `Transpose` node via exact bit-preserving `Vane.IR.evalTranspose`. -/
def evalOnnxTranspose (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Transpose expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let perm? ← parseOnnxTransposePermAux none nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Transpose output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Transpose input tensor '{inName}'"
  let perm ← resolveOnnxTransposePerm x.shape.length perm?
  match evalTranspose perm x with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Transpose evaluation failed for shape {x.shape} perm {perm.toList}"

/-- Broadcast a 2D FP16 matrix `[k, n]` along a leading batch dimension `heads ≥ 1` into
    either `[heads, k, n]` (3D) or `[1, heads, k, n]` (4D) for batched `MatMul`. -/
def broadcastMatMulRhs2D (is4D : Bool) (heads k n : Nat) (b : TensorVal UInt16)
    (hB : b.shape = [k, n]) (hPos : 0 < k * n) : TensorVal UInt16 :=
  let sh := if is4D then [1, heads, k, n] else [heads, k, n]
  {
    shape := sh
    data := fun idx =>
      have hLt : idx.val % (k * n) < shapeProd b.shape := by
        rw [hB]
        simpa [shapeProd, Nat.mul_one] using Nat.mod_lt idx.val hPos
      b.data ⟨idx.val % (k * n), hLt⟩
  }

/-- Evaluate one ONNX `MatMul` node under Vane's ANE-exact FP16 semantics (`evalCoreMatmulVal`
    with `trA = false`, `trB = false`, `scale = 1.0 = 0x3c00`), supporting 2D `[M, K] × [K, N]`,
    3D `[H, M, K] × [H, K, N]` / `[H, M, K] × [K, N]`, and 4D `[1, H, M, K] × [1, H, K, N]` /
    `[1, H, M, K] × [K, N]` over activation and/or FP16 initializer inputs. -/
def evalOnnxMatMul (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: MatMul expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: MatMul expects 0 attributes, got {nd.attributes.size}"
  let aName := nd.inputs[0]!
  let bName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: MatMul output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some a := onnxValEnvLookup env aName
    | throw s!"evalOnnxNode: unknown MatMul input A '{aName}'"
  let some b := onnxValEnvLookup env bName
    | throw s!"evalOnnxNode: unknown MatMul input B '{bName}'"
  let scaleOne : UInt16 := 0x3c00
  match hASh : a.shape, hBSh : b.shape with
  | [m, k], [kB, n] =>
    if hKeq : k = kB then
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
      match evalCoreMatmulVal false false scaleOne a3 b3 outTy with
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
          throw s!"evalOnnxNode: MatMul output shape mismatch {y3.shape} != [1, {m}, {n}]"
      | _ =>
        throw s!"evalOnnxNode: MatMul evaluation failed for A=[{m}, {k}] B=[{k}, {n}]"
    else
      throw s!"evalOnnxNode: MatMul inner dim mismatch A=[{m}, {k}] vs B=[{kB}, {n}]"
  | [hA, m, k], [hB, kB, n] =>
    if hA != hB || k != kB then
      throw s!"evalOnnxNode: MatMul shape mismatch A=[{hA}, {m}, {k}] vs B=[{hB}, {kB}, {n}]"
    let outTy : TensorType := { shape := #[hA, m, n], dtype := .fp16 }
    match evalCoreMatmulVal false false scaleOne a b outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: MatMul evaluation failed for A=[{hA}, {m}, {k}] B=[{hB}, {kB}, {n}]"
  | [hA, m, k], [kB, n] =>
    if k != kB then
      throw s!"evalOnnxNode: MatMul inner dim mismatch A=[{hA}, {m}, {k}] vs B=[{kB}, {n}]"
    if hPos : 0 < kB * n then
      let b3 := broadcastMatMulRhs2D false hA kB n b hBSh hPos
      let outTy : TensorType := { shape := #[hA, m, n], dtype := .fp16 }
      match evalCoreMatmulVal false false scaleOne a b3 outTy with
      | some [y] => pure ((outName, y) :: env)
      | _ => throw s!"evalOnnxNode: MatMul evaluation failed for A=[{hA}, {m}, {k}] B=[{kB}, {n}]"
    else
      throw s!"evalOnnxNode: MatMul non-positive RHS shape [{kB}, {n}]"
  | [1, hA, m, k], [1, hB, kB, n] =>
    if hA != hB || k != kB then
      throw s!"evalOnnxNode: MatMul shape mismatch A=[1, {hA}, {m}, {k}] vs B=[1, {hB}, {kB}, {n}]"
    let outTy : TensorType := { shape := #[1, hA, m, n], dtype := .fp16 }
    match evalCoreMatmulVal false false scaleOne a b outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: MatMul evaluation failed for A=[1, {hA}, {m}, {k}] B=[1, {hB}, {kB}, {n}]"
  | [1, hA, m, k], [kB, n] =>
    if k != kB then
      throw s!"evalOnnxNode: MatMul inner dim mismatch A=[1, {hA}, {m}, {k}] vs B=[{kB}, {n}]"
    if hPos : 0 < kB * n then
      let b4 := broadcastMatMulRhs2D true hA kB n b hBSh hPos
      let outTy : TensorType := { shape := #[1, hA, m, n], dtype := .fp16 }
      match evalCoreMatmulVal false false scaleOne a b4 outTy with
      | some [y] => pure ((outName, y) :: env)
      | _ => throw s!"evalOnnxNode: MatMul evaluation failed for A=[1, {hA}, {m}, {k}] B=[{kB}, {n}]"
    else
      throw s!"evalOnnxNode: MatMul non-positive RHS shape [{kB}, {n}]"
  | _, _ =>
    throw s!"evalOnnxNode: MatMul unsupported input shapes A={a.shape} B={b.shape}"

/-- Parse ONNX `Reshape` attributes (optional INT `allowzero ∈ {0, 1}`). -/
def parseOnnxReshapeAllowZeroAux (seen : Bool) (allowZero : Nat) :
    List OnnxAttribute → Except String Nat
  | [] => .ok allowZero
  | a :: rest =>
    if a.name == "allowzero" then
      if seen then .error "Reshape: duplicate 'allowzero' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Reshape: 'allowzero' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"Reshape: unsupported allowzero={a.i} (expected 0 or 1)"
      else parseOnnxReshapeAllowZeroAux true a.i.toNat rest
    else
      .error s!"Reshape: unsupported attribute '{a.name}'"

/-- Resolve raw signed ONNX `Reshape` target dimensions (handling `0`-copy when `allowzero = 0`
    and tracking at most one `-1` inferred dimension). -/
def resolveOnnxReshapeDimsAux (allowZero : Nat) (inShape : List Nat) (idx : Nat)
    (negOneIdx? : Option Nat) (knownProd : Nat) (accRev : List Nat) :
    List Int → Except String (List Nat × Option Nat × Nat)
  | [] => .ok (accRev.reverse, negOneIdx?, knownProd)
  | d :: rest =>
    if d < -1 then
      .error s!"Reshape: invalid negative target dimension {d}"
    else if d == -1 then
      if negOneIdx?.isSome then
        .error "Reshape: at most one -1 dimension is allowed"
      else
        resolveOnnxReshapeDimsAux allowZero inShape (idx + 1) (some idx) knownProd (0 :: accRev) rest
    else if d == 0 then
      if allowZero == 0 then
        if idx < inShape.length then
          let cp := inShape.getD idx 0
          if cp == 0 then
            .error s!"Reshape: input dimension at index {idx} is 0"
          else
            resolveOnnxReshapeDimsAux allowZero inShape (idx + 1) negOneIdx? (knownProd * cp) (cp :: accRev) rest
        else
          .error s!"Reshape: 0-copy dimension at index {idx} out of bounds for input rank {inShape.length}"
      else
        .error "Reshape: zero-sized output dimension (allowzero=1) is unsupported"
    else
      let dn := d.toNat
      resolveOnnxReshapeDimsAux allowZero inShape (idx + 1) negOneIdx? (knownProd * dn) (dn :: accRev) rest

/-- Resolve and validate ONNX `Reshape` target shape against `inShape`, enforcing positive
    output dimensions and matching element product `shapeProd outShape == shapeProd inShape`. -/
def resolveOnnxReshapeShape (allowZero : Nat) (inShape : List Nat) (shapeVals : Array Int) :
    Except String (List Nat) := do
  let (rawResolved, negOneIdx?, knownProd) ←
    resolveOnnxReshapeDimsAux allowZero inShape 0 none 1 [] shapeVals.toList
  let totalIn := shapeProd inShape
  let outShape ←
    match negOneIdx? with
    | none => pure rawResolved
    | some p =>
      if knownProd == 0 || totalIn % knownProd != 0 then
        throw s!"Reshape: cannot infer -1 dimension (totalIn={totalIn}, knownProd={knownProd})"
      let inferred := totalIn / knownProd
      if inferred == 0 then
        throw s!"Reshape: inferred dimension is 0 (totalIn={totalIn}, knownProd={knownProd})"
      pure (rawResolved.set p inferred)
  if !outShape.all (· > 0) then
    throw s!"Reshape: non-positive resolved output shape {outShape}"
  if shapeProd outShape != totalIn then
    throw s!"Reshape: element count mismatch {inShape} ({totalIn}) -> {outShape} ({shapeProd outShape})"
  pure outShape

/-- Evaluate one ONNX `Reshape` node (opset ≥ 5) with a 1D `INT64` `shape` initializer via
    exact bit-preserving `Vane.IR.evalReshape`. -/
def evalOnnxReshape (opset : Int) (int64Inits : OnnxInt64InitMap) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 5 then
    throw s!"evalOnnxNode: Reshape requires opset >= 5, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Reshape expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let allowZero ← parseOnnxReshapeAllowZeroAux false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Reshape output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown Reshape data tensor '{dataName}'"
  let some shapeSpec := onnxInt64EnvLookup int64Inits shapeName
    | throw s!"evalOnnxNode: Reshape shape input '{shapeName}' must be a static INT64 initializer"
  if shapeSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Reshape shape initializer '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let outShape ← resolveOnnxReshapeShape allowZero x.shape shapeSpec.values
  match evalReshape outShape.toArray x with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Reshape evaluation failed for {x.shape} -> {outShape}"

/-- Clamp a signed integer `v` to `[0, d]`. -/
def clampSliceBound (v d : Int) : Int :=
  if v < 0 then 0 else if v > d then d else v

/-- Apply per-axis ONNX Slice-10 `(axis, start, end, step)` specifications onto full-rank
    `(beg, en, st)` arrays, enforcing unique normalized axes, positive steps, and positive
    sliced output dimensions. -/
def applyOnnxSliceSpecs (inShape : List Nat) (beg en st : Array Nat) (seenAxes : List Nat) :
    List Int → List Int → List Int → List Int → Except String (Array Nat × Array Nat × Array Nat)
  | [], [], [], [] => .ok (beg, en, st)
  | aRaw :: aRest, sRaw :: sRest, eRaw :: eRest, stepRaw :: stepRest => do
    let rank := inShape.length
    let aNorm := if aRaw < 0 then aRaw + (rank : Int) else aRaw
    if aNorm < 0 || aNorm >= (rank : Int) then
      throw s!"Slice: axis={aRaw} out of range for rank {rank}"
    let ax := aNorm.toNat
    if seenAxes.contains ax then
      throw s!"Slice: duplicate axis {ax}"
    if stepRaw <= 0 then
      throw s!"Slice: non-positive step {stepRaw} on axis {ax} is unsupported"
    let d : Int := (inShape.getD ax 0 : Int)
    let sNorm := if sRaw < 0 then sRaw + d else sRaw
    let eNorm := if eRaw < 0 then eRaw + d else eRaw
    let sClamped := clampSliceBound sNorm d
    let eClamped := clampSliceBound eNorm d
    if eClamped <= sClamped then
      throw s!"Slice: empty slice on axis {ax} (start={sClamped}, end={eClamped}, dim={d})"
    applyOnnxSliceSpecs inShape
      (beg.set! ax sClamped.toNat) (en.set! ax eClamped.toNat) (st.set! ax stepRaw.toNat)
      (ax :: seenAxes) aRest sRest eRest stepRest
  | _, _, _, _ =>
    .error "Slice: mismatched starts/ends/axes/steps lengths"

/-- Look up a required 1D `INT64` initializer parameter for ONNX `Slice`. -/
def lookupOnnxSliceInt64Param (paramLabel : String) (int64Inits : OnnxInt64InitMap)
    (name : String) : Except String (Array Int) := do
  let some spec := onnxInt64EnvLookup int64Inits name
    | throw s!"evalOnnxNode: Slice {paramLabel} '{name}' must be a static INT64 initializer"
  if spec.shape.length != 1 then
    throw s!"evalOnnxNode: Slice {paramLabel} '{name}' must be 1D, got shape {spec.shape}"
  pure spec.values

/-- Evaluate one ONNX `Slice` node (opset ≥ 10; fails closed for opset < 10) via exact
    bit-preserving `Vane.IR.evalSlice`. -/
def evalOnnxSlice (opset : Int) (int64Inits : OnnxInt64InitMap) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 10 then
    throw s!"evalOnnxNode: Slice requires opset >= 10, got {opset}"
  if nd.inputs.size < 3 || nd.inputs.size > 5 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Slice expects 3..5 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Slice (opset >= 10) expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let startsName := nd.inputs[1]!
  let endsName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Slice output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown Slice data tensor '{dataName}'"
  let starts ← lookupOnnxSliceInt64Param "starts" int64Inits startsName
  let ends ← lookupOnnxSliceInt64Param "ends" int64Inits endsName
  if starts.size != ends.size then
    throw s!"evalOnnxNode: Slice starts length {starts.size} != ends length {ends.size}"
  let m := starts.size
  if m > x.shape.length then
    throw s!"evalOnnxNode: Slice starts length {m} exceeds input rank {x.shape.length}"
  let axes ←
    if nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty then
      let a ← lookupOnnxSliceInt64Param "axes" int64Inits nd.inputs[3]!
      if a.size != m then
        throw s!"evalOnnxNode: Slice axes length {a.size} != starts length {m}"
      pure a
    else
      pure ((List.range m).map Int.ofNat).toArray
  let steps ←
    if nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty then
      let s ← lookupOnnxSliceInt64Param "steps" int64Inits nd.inputs[4]!
      if s.size != m then
        throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {m}"
      pure s
    else
      pure (Array.replicate m (1 : Int))
  let rank := x.shape.length
  let (beg, en, st) ←
    applyOnnxSliceSpecs x.shape (Array.replicate rank 0) x.shape.toArray (Array.replicate rank 1) []
      axes.toList starts.toList ends.toList steps.toList
  match evalSlice beg en st x with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}"

/-- Evaluate one FP16 4D ONNX 2D-`Conv` node under Vane's ANE-exact Q15.16 FP16 semantics. -/
def evalOnnxConv2D (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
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

/-- Evaluate one FP16 ONNX `Gemm` node (static `transB = 1` mat-vec via `evalCoreConvVal` or
    general 2D dynamic `transB = 0` matmul via `evalCoreMatmulVal`). -/
def evalOnnxGemm (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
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

/-- Check that none of `outs` collides with an `INT64` initializer name. -/
def checkOutputsDisjointFromInt64 (int64Inits : OnnxInt64InitMap) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if !name.isEmpty && (onnxInt64EnvLookup int64Inits name).isSome then
      .error s!"evalOnnxNode: duplicate SSA tensor name '{name}'"
    else
      checkOutputsDisjointFromInt64 int64Inits rest

-- ============================================================================
-- 5. Normalization, Reduction & Unary Activation Semantics (`Gelu`, `Reciprocal`,
--    `Sqrt`, `ReduceMean`, `Softmax`, `LayerNormalization`)
-- ============================================================================

/-- Unlift a canonical single-head 3D tensor `[1, m, k]` back to 2D `[m, k]` preserving
    flat element order identically. -/
def unliftOnnxTensorVal3DTo2D (m k : Nat) (y3 : TensorVal UInt16) : Option (TensorVal UInt16) :=
  if hY : y3.shape = [1, m, k] then
    have hProd : shapeProd [m, k] = shapeProd y3.shape := by
      rw [hY]; simp [shapeProd]
    some {
      shape := [m, k]
      data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
    }
  else
    none

/-- Evaluate a single-input ANE NE LUT op (`evalCoreLutVal`) on any supported 4D `[1, C, H, W]`,
    3D `[H, M, K]`, or 2D `[M, K]` FP16 tensor (lifting general 2D `[M, K]` with `M ≥ 2` to
    `[1, M, K]` and unlifting back to `[M, K]`). -/
def evalOnnxCoreLutTensor (opName : String) (act : Lut.NeActSpec) (x : TensorVal UInt16) :
    Except String (TensorVal UInt16) := do
  match logicalToDims? x.shape with
  | some d =>
    validateTensorDims d opName
    let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
    match evalCoreLutVal act x outTy with
    | some [y] => pure y
    | _ => throw s!"evalOnnxNode: {opName} evaluation failed for shape {x.shape}"
  | none =>
    match x.shape with
    | [m, k] =>
      if m >= 2 && k >= 1 then
        let x3 := liftOnnxTensorVal2DTo3D x
        let some d := logicalToDims? x3.shape
          | throw s!"evalOnnxNode: {opName} unsupported 2D shape {x.shape}"
        validateTensorDims d opName
        let outTy3 : TensorType := { shape := #[1, m, k], dtype := .fp16 }
        match evalCoreLutVal act x3 outTy3 with
        | some [y3] =>
          match unliftOnnxTensorVal3DTo2D m k y3 with
          | some y => pure y
          | none => throw s!"evalOnnxNode: {opName} 2D unlift shape mismatch {y3.shape}"
        | _ => throw s!"evalOnnxNode: {opName} evaluation failed for 2D shape {x.shape}"
      else
        throw s!"evalOnnxNode: {opName} unsupported input shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: {opName} unsupported input shape {x.shape}"

/-- Evaluate one ONNX `Sigmoid` node under Vane's ANE-exact NE LUT FP16 semantics,
    supporting 4D `[1, C, H, W]`, 3D `[H, M, K]`, and 2D `[M, K]` tensors. -/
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
  let validAct ← pure (validateOnnxActShape "Sigmoid" x.shape)
  match validAct with
  | .ok _ =>
    let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
    match evalCoreLutVal (.lut .sigmoid) x outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: Sigmoid evaluation failed for shape {x.shape}"
  | .error _ =>
    let y ← evalOnnxCoreLutTensor "Sigmoid" (.lut .sigmoid) x
    pure ((outName, y) :: env)

/-- Evaluate a single-input ANE PE unary op (`evalCoreUnaryVal`) on any supported 4D `[1, C, H, W]`,
    3D `[H, M, K]`, or 2D `[M, K]` FP16 tensor (lifting general 2D `[M, K]` with `M ≥ 2` to
    `[1, M, K]` and unlifting back to `[M, K]`). -/
def evalOnnxCoreUnaryTensor (opName : String) (uop : ElemUnaryOp) (x : TensorVal UInt16) :
    Except String (TensorVal UInt16) := do
  match logicalToDims? x.shape with
  | some d =>
    validateTensorDims d opName
    let outTy : TensorType := { shape := x.shape.toArray, dtype := .fp16 }
    match evalCoreUnaryVal uop x outTy with
    | some [y] => pure y
    | _ => throw s!"evalOnnxNode: {opName} unary evaluation failed for shape {x.shape}"
  | none =>
    match x.shape with
    | [m, k] =>
      if m >= 2 && k >= 1 then
        let x3 := liftOnnxTensorVal2DTo3D x
        let some d := logicalToDims? x3.shape
          | throw s!"evalOnnxNode: {opName} unsupported 2D shape {x.shape}"
        validateTensorDims d opName
        let outTy3 : TensorType := { shape := #[1, m, k], dtype := .fp16 }
        match evalCoreUnaryVal uop x3 outTy3 with
        | some [y3] =>
          match unliftOnnxTensorVal3DTo2D m k y3 with
          | some y => pure y
          | none => throw s!"evalOnnxNode: {opName} 2D unary unlift shape mismatch {y3.shape}"
        | _ => throw s!"evalOnnxNode: {opName} unary evaluation failed for 2D shape {x.shape}"
      else
        throw s!"evalOnnxNode: {opName} unsupported input shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: {opName} unsupported input shape {x.shape}"

/-- Evaluate a broadcast ANE PE binary op (`evalCoreBinaryVal` + 2D `[M, K]` fallback) on two
    FP16 tensors. -/
def evalOnnxCoreBinaryTensor (opName : String) (bop : ElemBinaryOp)
    (lhs rhs : TensorVal UInt16) : Except String (TensorVal UInt16) := do
  let some outSh := onnxBroadcastShape? lhs.shape rhs.shape
    | throw s!"evalOnnxNode: {opName} incompatible broadcast shapes {lhs.shape} and {rhs.shape}"
  let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
  match evalCoreBinaryVal bop lhs rhs outTy with
  | some [y] => pure y
  | _ =>
    match evalOnnxPeBinary2DFallback bop lhs rhs outSh with
    | some y => pure y
    | none =>
      throw s!"evalOnnxNode: {opName} unsupported binary broadcast geometry {lhs.shape} and {rhs.shape} -> {outSh}"

/-- Compute the `keepdims = true` output shape produced by replacing each axis in `axes` with `1`. -/
def onnxReduceKeepDimsShape (inShape : List Nat) (axes : Array Nat) : List Nat :=
  axes.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) inShape

/-- Evaluate a `keepdims = true` ANE FP16 reduction (`evalCoreReduceVal`) on any supported
    4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[M, K]` FP16 tensor (lifting general 2D `[M, K]`
    with `M ≥ 2` and `axes = #[1]` to 3D `[1, M, K]` with `axes = #[2]`). -/
def evalOnnxCoreReduceTensor (opName : String) (op : ReduceOp) (axes : Array Nat)
    (eps : UInt16) (x : TensorVal UInt16) : Except String (TensorVal UInt16) := do
  let redSh := onnxReduceKeepDimsShape x.shape axes
  match logicalToDims? x.shape with
  | some d =>
    validateTensorDims d opName
    let outTy : TensorType := { shape := redSh.toArray, dtype := .fp16 }
    match evalCoreReduceVal op axes true eps x outTy with
    | some [y] => pure y
    | _ =>
      throw s!"evalOnnxNode: {opName} reduction {op.name} failed for shape {x.shape} axes {axes.toList}"
  | none =>
    match x.shape with
    | [m, k] =>
      if m >= 2 && k >= 1 && !axes.isEmpty && axes.all (· == 1) then
        let x3 := liftOnnxTensorVal2DTo3D x
        let some d := logicalToDims? x3.shape
          | throw s!"evalOnnxNode: {opName} unsupported 2D reduction shape {x.shape}"
        validateTensorDims d opName
        let outTy3 : TensorType := { shape := #[1, m, 1], dtype := .fp16 }
        match evalCoreReduceVal op #[2] true eps x3 outTy3 with
        | some [y3] =>
          match unliftOnnxTensorVal3DTo2D m 1 y3 with
          | some y => pure y
          | none => throw s!"evalOnnxNode: {opName} 2D reduction unlift shape mismatch {y3.shape}"
        | _ =>
          throw s!"evalOnnxNode: {opName} 2D reduction {op.name} failed for shape {x.shape} axes {axes.toList}"
      else
        throw s!"evalOnnxNode: {opName} unsupported reduction shape {x.shape} axes {axes.toList}"
    | _ =>
      throw s!"evalOnnxNode: {opName} unsupported reduction shape {x.shape} axes {axes.toList}"

/-- Parse and validate ONNX `Gelu` attributes (optional STRING `approximate`, default `"none"`). -/
def parseOnnxGeluAttrsAux (seenApprox : Bool) : List OnnxAttribute → Except String Unit
  | [] => .ok ()
  | a :: rest =>
    if a.name == "approximate" then
      if seenApprox then .error "Gelu: duplicate 'approximate' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Gelu: 'approximate' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Gelu: 'approximate' is not valid UTF-8"
        | some s =>
          if s != "none" then
            .error s!"Gelu: unsupported approximate='{s}' (only 'none' supported)"
          else
            parseOnnxGeluAttrsAux true rest
    else
      .error s!"Gelu: unsupported attribute '{a.name}'"

/-- Evaluate one ONNX `Gelu` node (opset ≥ 20, `approximate = "none"`) under Vane's ANE-exact
    NE LUT FP16 semantics (`evalCoreLutVal (.lut .gelu)`). -/
def evalOnnxGelu (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 20 then
    throw s!"evalOnnxNode: Gelu requires opset >= 20, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Gelu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGeluAttrsAux false nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Gelu output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Gelu input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Gelu" (.lut .gelu) x
  pure ((outName, y) :: env)

/-- Evaluate one ONNX `Reciprocal` node under Vane's ANE-exact NE LUT FP16 semantics
    (`evalCoreLutVal (.lut .inverse)`). -/
def evalOnnxReciprocal (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Reciprocal expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Reciprocal expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Reciprocal output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Reciprocal input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Reciprocal" (.lut .inverse) x
  pure ((outName, y) :: env)

/-- Evaluate one ONNX `Sqrt` node under Vane's ANE-exact NE LUT FP16 semantics
    (`evalCoreLutVal (.lut .sqrt)`). -/
def evalOnnxSqrt (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Sqrt expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Sqrt expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Sqrt output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Sqrt input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Sqrt" (.lut .sqrt) x
  pure ((outName, y) :: env)

/-- Insert a `Nat` into a strictly ascending list. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSortedNat x ys

/-- Normalize, deduplicate, and sort ascending a list of signed ONNX axis indices against `rank`. -/
def normalizeSortUniqueAxesAux (opName : String) (rank : Nat) (seen : List Nat) :
    List Int → Except String (List Nat)
  | [] => .ok seen
  | aRaw :: rest =>
    let aNorm := if aRaw < 0 then aRaw + (rank : Int) else aRaw
    if aNorm < 0 || aNorm >= (rank : Int) then
      .error s!"{opName}: axis={aRaw} out of range for rank {rank}"
    else
      let ax := aNorm.toNat
      if seen.contains ax then
        .error s!"{opName}: duplicate axis {ax}"
      else
        normalizeSortUniqueAxesAux opName rank (insertSortedNat ax seen) rest

/-- Drop dimensions at indices belonging to `axes` from `shape` (for `keepdims = 0`). -/
def dropAxesFromShapeAux (idx : Nat) (axes : List Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    if axes.contains idx then
      dropAxesFromShapeAux (idx + 1) axes ds
    else
      d :: dropAxesFromShapeAux (idx + 1) axes ds

/-- Parsed attributes for an ONNX `ReduceMean` node. -/
structure OnnxReduceMeanAttrs where
  axes? : Option (Array Int) := none
  keepdims : Nat := 1
  hasKeepdims : Bool := false
  noopWithEmptyAxes : Nat := 0
  hasNoopWithEmptyAxes : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `ReduceMean` attributes according to opset (`< 18` vs `≥ 18`). -/
def parseOnnxReduceMeanAttrsAux (opset : Int) (acc : OnnxReduceMeanAttrs) :
    List OnnxAttribute → Except String OnnxReduceMeanAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "axes" =>
      if opset >= 18 then
        .error s!"ReduceMean: 'axes' attribute is forbidden in opset {opset} (>= 18; pass axes as input 1)"
      else if acc.axes?.isSome then
        .error "ReduceMean: duplicate 'axes' attribute"
      else if a.attrType != 0 && a.attrType != 7 then
        .error "ReduceMean: 'axes' must have INTS type"
      else
        parseOnnxReduceMeanAttrsAux opset { acc with axes? := some a.ints } rest
    | "keepdims" =>
      if acc.hasKeepdims then
        .error "ReduceMean: duplicate 'keepdims' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "ReduceMean: 'keepdims' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"ReduceMean: unsupported keepdims={a.i} (expected 0 or 1)"
      else
        parseOnnxReduceMeanAttrsAux opset { acc with keepdims := a.i.toNat, hasKeepdims := true } rest
    | "noop_with_empty_axes" =>
      if opset < 18 then
        .error s!"ReduceMean: 'noop_with_empty_axes' attribute requires opset >= 18, got {opset}"
      else if acc.hasNoopWithEmptyAxes then
        .error "ReduceMean: duplicate 'noop_with_empty_axes' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "ReduceMean: 'noop_with_empty_axes' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"ReduceMean: unsupported noop_with_empty_axes={a.i} (expected 0 or 1)"
      else
        parseOnnxReduceMeanAttrsAux opset
          { acc with noopWithEmptyAxes := a.i.toNat, hasNoopWithEmptyAxes := true } rest
    | other =>
      .error s!"ReduceMean: unsupported attribute '{other}'"

/-- Evaluate one ONNX `ReduceMean` node (opset ≥ 7, supporting both opset `< 18` `axes`
    attribute and opset `≥ 18` optional 1D `INT64` `axes` input + `noop_with_empty_axes`) via
    `CoreFp16Sem.evalCoreReduceVal .mean`. -/
def evalOnnxReduceMean (opset : Int) (int64Inits : OnnxInt64InitMap) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 7 then
    throw s!"evalOnnxNode: ReduceMean requires opset >= 7, got {opset}"
  if nd.outputs.size != 1 then
    throw s!"evalOnnxNode: ReduceMean expects 1 output, got {nd.outputs.size}"
  if opset < 18 then
    if nd.inputs.size != 1 then
      throw s!"evalOnnxNode: ReduceMean (opset {opset} < 18) expects 1 input, got {nd.inputs.size}"
  else
    if nd.inputs.size != 1 && nd.inputs.size != 2 then
      throw s!"evalOnnxNode: ReduceMean (opset {opset} >= 18) expects 1 or 2 inputs, got {nd.inputs.size}"
  let attrs ← parseOnnxReduceMeanAttrsAux opset {} nd.attributes.toList
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: ReduceMean output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown ReduceMean data tensor '{dataName}'"
  let rawAxes : Array Int ←
    if opset < 18 then
      pure (attrs.axes?.getD #[])
    else if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let axesName := nd.inputs[1]!
      let some axesSpec := onnxInt64EnvLookup int64Inits axesName
        | throw s!"evalOnnxNode: ReduceMean axes input '{axesName}' must be a static INT64 initializer"
      if axesSpec.shape.length != 1 then
        throw s!"evalOnnxNode: ReduceMean axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
      pure axesSpec.values
    else
      pure #[]
  if rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1 then
    pure ((outName, x) :: env)
  else
    let rank := x.shape.length
    let sortedAxes : List Nat ←
      if rawAxes.isEmpty then
        pure (List.range rank)
      else
        normalizeSortUniqueAxesAux "ReduceMean" rank [] rawAxes.toList
    if sortedAxes.isEmpty then
      throw s!"evalOnnxNode: ReduceMean resolved empty reduction axes for rank {rank}"
    -- Axis 0 with unit batch dimension (`x.shape[0] == 1`) is a mathematical no-op for mean.
    let coreAxes :=
      if x.shape.getD 0 0 == 1 then
        sortedAxes.filter (· != 0)
      else
        sortedAxes
    let yKeep ←
      if coreAxes.isEmpty then
        pure x
      else
        evalOnnxCoreReduceTensor "ReduceMean" .mean coreAxes.toArray 0 x
    if attrs.keepdims == 1 then
      pure ((outName, yKeep) :: env)
    else
      let squeezedSh := dropAxesFromShapeAux 0 sortedAxes x.shape
      match evalReshape squeezedSh.toArray yKeep with
      | some y => pure ((outName, y) :: env)
      | none =>
        throw s!"evalOnnxNode: ReduceMean keepdims=0 reshape failed {yKeep.shape} -> {squeezedSh}"

/-- Parse and validate ONNX `Softmax` attributes (optional INT `axis`, default `-1`). -/
def parseOnnxSoftmaxAxisAux (seen : Bool) (axis : Int) : List OnnxAttribute → Except String Int
  | [] => .ok axis
  | a :: rest =>
    if a.name == "axis" then
      if seen then .error "Softmax: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Softmax: 'axis' must have INT type"
      else parseOnnxSoftmaxAxisAux true a.i rest
    else
      .error s!"Softmax: unsupported attribute '{a.name}'"

/-- Evaluate one ONNX `Softmax` node (opset ≥ 13, optional `axis` default `-1`) via the uniform
    5-op ANE CoreIR composition `reduce .max → sub → lut (.lut .exp) → reduce .invSum → mul`,
    matching `CoreFp16Sem` and `LayoutSelect` bit-for-bit across spatial (4D W, 3D K, 2D) and
    channel (4D C with `W > 1`) axes. -/
def evalOnnxSoftmax (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 13 then
    throw s!"evalOnnxNode: Softmax requires opset >= 13, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Softmax expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxSoftmaxAxisAux false (-1) nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Softmax output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Softmax input tensor '{inName}'"
  let rank := x.shape.length
  let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: Softmax axis={rawAxis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let maxVal ← evalOnnxCoreReduceTensor "Softmax" .max #[ax] 0 x
  let diff ← evalOnnxCoreBinaryTensor "Softmax" .sub x maxVal
  let expVal ← evalOnnxCoreLutTensor "Softmax" (.lut .exp) diff
  let invSum ← evalOnnxCoreReduceTensor "Softmax" .invSum #[ax] 0 expVal
  let y ← evalOnnxCoreBinaryTensor "Softmax" .mul expVal invSum
  pure ((outName, y) :: env)

/-- Parsed attributes for an ONNX `LayerNormalization` node (opset ≥ 17). -/
structure OnnxLayerNormAttrs where
  axis : Int := -1
  hasAxis : Bool := false
  epsilon : Float := 1e-5
  hasEpsilon : Bool := false
  stashType : Int := 1
  hasStashType : Bool := false
  deriving BEq, Inhabited

/-- Parse and validate ONNX `LayerNormalization` attributes (`axis` default `-1`,
    `epsilon` default `1e-5`, `stash_type` default `1`). -/
def parseOnnxLayerNormAttrsAux (acc : OnnxLayerNormAttrs) :
    List OnnxAttribute → Except String OnnxLayerNormAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "axis" =>
      if acc.hasAxis then .error "LayerNormalization: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "LayerNormalization: 'axis' must have INT type"
      else parseOnnxLayerNormAttrsAux { acc with axis := a.i, hasAxis := true } rest
    | "epsilon" =>
      if acc.hasEpsilon then .error "LayerNormalization: duplicate 'epsilon' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "LayerNormalization: 'epsilon' must have FLOAT type"
      else parseOnnxLayerNormAttrsAux { acc with epsilon := a.f, hasEpsilon := true } rest
    | "stash_type" =>
      if acc.hasStashType then .error "LayerNormalization: duplicate 'stash_type' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "LayerNormalization: 'stash_type' must have INT type"
      else if a.i != 1 then
        .error s!"LayerNormalization: unsupported stash_type={a.i} (only 1 supported)"
      else
        parseOnnxLayerNormAttrsAux { acc with stashType := a.i, hasStashType := true } rest
    | other =>
      .error s!"LayerNormalization: unsupported attribute '{other}'"

/-- Validate that a `LayerNormalization` `Scale` or `B` tensor shape broadcasts cleanly onto
    `xShape[ax .. rank - 1]` (or onto full `xShape` with leading unit dims before `ax`). -/
def validOnnxLayerNormParamShape (xShape paramShape : List Nat) (ax : Nat) : Bool :=
  let rank := xShape.length
  let tailShape := xShape.drop ax
  (paramShape.length <= tailShape.length &&
   onnxBroadcastShape? tailShape paramShape == some tailShape) ||
  (paramShape.length <= rank &&
   onnxBroadcastShape? xShape paramShape == some xShape &&
   let aligned := List.replicate (rank - paramShape.length) 1 ++ paramShape
   (aligned.take ax).all (· == 1))

/-- Evaluate one ONNX `LayerNormalization` node (opset ≥ 17, 2 or 3 inputs `[X, Scale(, B)]`,
    1 output `[Y]`) via the exact ANE CoreIR composition:
    `reduce .mean → sub → elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul → mul scale → optional add bias`. -/
def evalOnnxLayerNorm (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 17 then
    throw s!"evalOnnxNode: LayerNormalization requires opset >= 17, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: LayerNormalization expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxLayerNormAttrsAux {} nd.attributes.toList
  if attrs.epsilon.isNaN || attrs.epsilon.isInf || attrs.epsilon < 0.0 then
    throw s!"evalOnnxNode: LayerNormalization invalid epsilon {attrs.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"evalOnnxNode: LayerNormalization epsilon {attrs.epsilon} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: LayerNormalization output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown LayerNormalization input X '{xName}'"
  let some scale := onnxValEnvLookup env scaleName
    | throw s!"evalOnnxNode: unknown LayerNormalization input Scale '{scaleName}'"
  let bias? : Option (TensorVal UInt16) ←
    match biasName? with
    | none => pure none
    | some bName =>
      match onnxValEnvLookup env bName with
      | some b => pure (some b)
      | none => throw s!"evalOnnxNode: unknown LayerNormalization input B '{bName}'"
  let rank := x.shape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: LayerNormalization axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  if !validOnnxLayerNormParamShape x.shape scale.shape ax then
    throw s!"evalOnnxNode: LayerNormalization Scale shape {scale.shape} incompatible with X={x.shape} axis={ax}"
  if let some b := bias? then
    if !validOnnxLayerNormParamShape x.shape b.shape ax then
      throw s!"evalOnnxNode: LayerNormalization B shape {b.shape} incompatible with X={x.shape} axis={ax}"
  let normAxes := (List.range (rank - ax)).map (· + ax)
  let coreAxes :=
    if x.shape.getD 0 0 == 1 then
      normAxes.filter (· != 0)
    else
      normAxes
  if coreAxes.isEmpty then
    throw s!"evalOnnxNode: LayerNormalization resolved empty reduction axes for X={x.shape} axis={ax}"
  let mean ← evalOnnxCoreReduceTensor "LayerNormalization" .mean coreAxes.toArray 0 x
  let diff ← evalOnnxCoreBinaryTensor "LayerNormalization" .sub x mean
  let sq ← evalOnnxCoreUnaryTensor "LayerNormalization" .square diff
  let var ← evalOnnxCoreReduceTensor "LayerNormalization" .mean coreAxes.toArray 0 sq
  let varEps ← evalOnnxCoreUnaryTensor "LayerNormalization" (.scalarAdd epsBits) var
  let invStd ← evalOnnxCoreLutTensor "LayerNormalization" (.lut (.rsqrt 0.0)) varEps
  let norm ← evalOnnxCoreBinaryTensor "LayerNormalization" .mul diff invStd
  let scaled ← evalOnnxCoreBinaryTensor "LayerNormalization" .mul norm scale
  let y ←
    match bias? with
    | none => pure scaled
    | some b => evalOnnxCoreBinaryTensor "LayerNormalization" .add scaled b
  pure ((outName, y) :: env)

-- ============================================================================
-- 6. Quantized Weight Semantics (`DequantizeLinear`, Quantized `Conv` / `Gemm`)
-- ============================================================================

/-- Check whether an IEEE-754 binary16 word is finite and strictly positive (`+normal` or
    `+subnormal`). Pure zero-`Float`. -/
def isFinitePosF16 (s : UInt16) : Bool :=
  f16IsFinite s && s != 0 && (s &&& 0x8000) == 0

/-- Minimum power-of-two shift `pexp ∈ [0..10]` needed to normalize a finite strictly positive
    IEEE-754 binary16 word into the normal range (`eRaw ≥ 1`). Pure zero-`Float`. -/
def f16MinNormShift (s : UInt16) : Nat :=
  let eRaw := ((s >>> 10) &&& 0x1f).toNat
  if eRaw >= 1 then 0
  else
    let frac := (s &&& 0x03ff).toNat
    if frac == 0 then 0 else 10 - Nat.log2 frac

/-- Exact multiplication of a finite strictly positive IEEE-754 binary16 word `s` by `2^pexp`
    using pure integer bit-math (zero `Float`). Returns `none` on overflow (`eNew ≥ 31`) or
    non-positive/non-finite input. -/
def f16MulPow2Exact? (s : UInt16) (pexp : Nat) : Option UInt16 :=
  if !isFinitePosF16 s then none
  else
    let eRaw := ((s >>> 10) &&& 0x1f).toNat
    let frac := (s &&& 0x03ff).toNat
    if eRaw >= 1 then
      let eNew := eRaw + pexp
      if eNew >= 31 then none
      else some (((eNew.toUInt16) <<< 10) ||| frac.toUInt16)
    else
      let need := 10 - Nat.log2 frac
      if pexp < need then
        some ((frac <<< pexp).toUInt16)
      else
        let eNew := 1 + (pexp - need)
        if eNew >= 31 then none
        else
          let newFrac := (frac <<< need) &&& 0x03ff
          some (((eNew.toUInt16) <<< 10) ||| newFrac.toUInt16)

/-- Scale a list of finite positive FP16 words by `2^pexp`, failing closed on overflow. -/
def scaleListMulPow2 (pexp : Nat) : List UInt16 → Except String (List UInt16)
  | [] => .ok []
  | s :: rest =>
    match f16MulPow2Exact? s pexp with
    | none =>
      .error s!"DequantizeLinear: FP16 scale word {s} overflows when scaled by 2^{pexp}"
    | some s' => do
      let tail ← scaleListMulPow2 pexp rest
      pure (s' :: tail)

/-- Pure zero-`Float` FP16 scale normalization for quantized weight `DequantizeLinear`.
    Verifies every input scale is finite and strictly positive; returns `(rawScales, 0)` if all
    scales are already normal (`eRaw ≥ 1`), or computes the minimal `pexp ∈ [1..10]` so every
    scale multiplied by `2^pexp` is a normal finite positive FP16 without overflow. -/
def normalizeFp16QuantScales (rawScales : Array UInt16) : Except String (Array UInt16 × Nat) := do
  if rawScales.isEmpty then
    throw "DequantizeLinear: x_scale must be non-empty"
  if !rawScales.all isFinitePosF16 then
    throw "DequantizeLinear: x_scale must contain only finite strictly positive FP16 values"
  if rawScales.all (fun s => ((s >>> 10) &&& 0x1f) >= 1) then
    pure (rawScales, 0)
  else
    let pexp := rawScales.foldl (fun acc s => max acc (f16MinNormShift s)) 0
    if pexp == 0 || pexp > maxQuantScalePexp then
      throw s!"DequantizeLinear: invalid scale normalization shift pexp={pexp}"
    let shiftedList ← scaleListMulPow2 pexp rawScales.toList
    let shifted := shiftedList.toArray
    if !shifted.all (fun s => isFinitePosF16 s && ((s >>> 10) &&& 0x1f) >= 1) then
      throw "DequantizeLinear: normalized FP16 scales failed positivity/normal check"
    pure (shifted, pexp)

/-- Validated dequantized weight entry produced by static ONNX `DequantizeLinear` for consumption
    by quantized `Conv` or static `Gemm`. -/
structure OnnxDeqWeightEntry where
  shape : List Nat
  qSpec : QuantWeightSpec
  qWeights : QuantConvWeights
  deriving BEq

/-- Association-list side-environment mapping ONNX tensor names to dequantized weight entries. -/
abbrev OnnxDeqWeightMap := List (String × OnnxDeqWeightEntry)

/-- Look up a dequantized weight entry by `name`. -/
def onnxDeqWeightLookup : OnnxDeqWeightMap → String → Option OnnxDeqWeightEntry
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxDeqWeightLookup rest name

/-- Look up a static FP16 initializer descriptor by `name`. -/
def onnxFp16InitLookup : List OnnxInitSpec → String → Option OnnxInitSpec
  | [], _ => none
  | spec :: rest, name => if spec.name == name then some spec else onnxFp16InitLookup rest name

/-- Parsed attributes for an ONNX `DequantizeLinear` node. -/
structure OnnxDeqAttrs where
  axis : Int := 1
  hasAxis : Bool := false
  blockSize : Int := 0
  hasBlockSize : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `DequantizeLinear` attributes (`axis` default `1`, optional
    `block_size = 0` for opset ≥ 21). Rejects unknown, duplicate, or unsupported attributes. -/
def parseOnnxDeqAttrsAux (opset : Int) (acc : OnnxDeqAttrs) :
    List OnnxAttribute → Except String OnnxDeqAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "axis" =>
      if acc.hasAxis then
        .error "DequantizeLinear: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "DequantizeLinear: 'axis' must have INT type"
      else
        parseOnnxDeqAttrsAux opset { acc with axis := a.i, hasAxis := true } rest
    | "block_size" =>
      if opset < 21 then
        .error s!"DequantizeLinear: 'block_size' attribute requires opset >= 21, got {opset}"
      else if acc.hasBlockSize then
        .error "DequantizeLinear: duplicate 'block_size' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "DequantizeLinear: 'block_size' must have INT type"
      else if a.i != 0 then
        .error s!"DequantizeLinear: unsupported block_size={a.i} (only 0 supported)"
      else
        parseOnnxDeqAttrsAux opset { acc with blockSize := 0, hasBlockSize := true } rest
    | other =>
      .error s!"DequantizeLinear: unsupported attribute '{other}'"

/-- Decode one quantized zero-point code byte into hardware representation:
    - `.int4`: sign-extend 4-bit two's-complement nibble (`n ≥ 8 → n + 240`) so `z ≤ 7 ∨ z ≥ 248`
    - `.uint4`: mask low nibble (`b &&& 0x0f`)
    - `.int8` / `.uint8`: pass raw byte unchanged. -/
def decodeOnnxQuantZpByte (fmt : QuantFormat) (b : UInt8) : UInt8 :=
  match fmt with
  | .int4 =>
    let n := (b &&& 0x0f).toNat
    if n >= 8 then (n + 240).toUInt8 else n.toUInt8
  | .uint4 => b &&& 0x0f
  | _ => b

/-- Evaluate one static ONNX `DequantizeLinear` node (`opset ≥ 19` for FP16 scale/output,
    including per-channel `axis = 0`; `opset ≥ 21` for `INT4`/`UINT4` and `block_size = 0`) into
    the dequantized weight side-environment `OnnxDeqWeightMap`. Pure zero-`Float`. -/
def evalOnnxDequantizeLinear (opset : Int) (fp16Inits : List OnnxInitSpec)
    (quantInits : OnnxQuantInitMap) (env : OnnxValEnv) (deqEnv : OnnxDeqWeightMap)
    (nd : OnnxNode) : Except String OnnxDeqWeightMap := do
  if opset < 19 then
    throw s!"evalOnnxNode: DequantizeLinear (FP16) requires opset >= 19, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: DequantizeLinear expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxDeqAttrsAux opset {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let zpName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: DequantizeLinear output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxQuantInitLookup quantInits outName).isSome ||
     (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some xSpec := onnxQuantInitLookup quantInits xName
    | throw s!"evalOnnxNode: DequantizeLinear input x '{xName}' must be a static quantized initializer"
  if (xSpec.format == .int4 || xSpec.format == .uint4) && opset < 21 then
    throw s!"evalOnnxNode: DequantizeLinear with {xSpec.format.name} weights requires opset >= 21, got {opset}"
  let (cout, cin, kh, kw) ←
    match xSpec.shape with
    | [cout, cin, kh, kw] =>
      if (kh == 1 && kw == 1) || (kh == 3 && kw == 3) then
        pure (cout, cin, kh, kw)
      else
        throw s!"evalOnnxNode: DequantizeLinear 4D weight kernel ({kh}x{kw}) unsupported (expected 1x1 or 3x3)"
    | [cout, cin, k] =>
      if k == 1 then
        pure (cout, cin, 1, 1)
      else
        throw s!"evalOnnxNode: DequantizeLinear 3D weight kernel size {k} unsupported (expected 1)"
    | [cout, cin] => pure (cout, cin, 1, 1)
    | other =>
      throw s!"evalOnnxNode: DequantizeLinear expects 4D [Cout, Cin, Kh, Kw], 3D [Cout, Cin, 1], or 2D [Cout, Cin] weight, got {other}"
  let rank := xSpec.shape.length
  let axNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if axNorm < 0 || axNorm >= (rank : Int) then
    throw s!"evalOnnxNode: DequantizeLinear axis={attrs.axis} out of range for rank {rank}"
  let some scaleSpec := onnxFp16InitLookup fp16Inits scaleName
    | throw s!"evalOnnxNode: DequantizeLinear x_scale '{scaleName}' must be a static FP16 initializer"
  let isPerTensor ←
    if scaleSpec.shape == [] || scaleSpec.shape == [1] then
      pure true
    else if scaleSpec.shape == [cout] then
      if axNorm != 0 then
        throw s!"evalOnnxNode: DequantizeLinear per-channel x_scale requires normalized axis=0, got {axNorm}"
      pure false
    else
      throw s!"evalOnnxNode: DequantizeLinear x_scale shape {scaleSpec.shape} incompatible with weight shape {xSpec.shape}"
  let rawScales := f16BytesToWords scaleSpec.fp16Bytes
  let (storedScales, scalePexp) ← normalizeFp16QuantScales rawScales
  let zpOpt : Option (Array UInt8) ←
    match zpName? with
    | none => pure none
    | some zpName =>
      let some zpSpec := onnxQuantInitLookup quantInits zpName
        | throw s!"evalOnnxNode: DequantizeLinear x_zero_point '{zpName}' must be a static quantized initializer"
      if zpSpec.format != xSpec.format then
        throw s!"evalOnnxNode: DequantizeLinear x_zero_point format '{zpSpec.format.name}' != x format '{xSpec.format.name}'"
      let zps : Array UInt8 ←
        if isPerTensor then
          if zpSpec.shape != [] && zpSpec.shape != [1] then
            throw s!"evalOnnxNode: DequantizeLinear per-tensor x_zero_point shape {zpSpec.shape} must be [] or [1]"
          let z := decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! 0)
          pure (Array.replicate cout z)
        else
          if zpSpec.shape != [cout] then
            throw s!"evalOnnxNode: DequantizeLinear per-channel x_zero_point shape {zpSpec.shape} != [{cout}]"
          pure (Array.ofFn (n := cout) fun i =>
            decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! i.val))
      if zps.all (· == 0) then pure none else pure (some zps)
  let qSpec : QuantWeightSpec := {
    format := xSpec.format
    codes := xSpec.codes
    scales := #[]
    zeroPoints := zpOpt
    palette := #[]
    scalePexp := scalePexp
    storedScales := storedScales
    forcedBiasShift? := none
  }
  let some qWeights := extractQuantConvWeights? qSpec cout cin (kh * kw)
    | throw s!"evalOnnxNode: DequantizeLinear weight extraction failed for '{outName}'"
  pure ((outName, { shape := xSpec.shape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv)

/-- Convert a validated `OnnxDeqWeightEntry` into the exact `CoreFp16Sem` dequantized weight
    `TensorVal CoreQuantScalar` produced by `CoreOp.const (.quant q)` → `CoreOp.dequantize fmt`. -/
def deqEntryToCoreTensorVal (cout cin kh kw : Nat) (entry : OnnxDeqWeightEntry) :
    Option (TensorVal CoreQuantScalar) :=
  let qVal := quantWeightsToTensorVal cout cin kh kw entry.qWeights
  let outTy : TensorType := { shape := #[cout, cin, kh, kw], dtype := .fp16 }
  match evalCoreDeqVal entry.qSpec.format qVal outTy with
  | some [wDeq] => some wDeq
  | _ => none

/-- Evaluate one ONNX `Conv` node whose weight input `nd.inputs[1]!` is a statically dequantized
    quantized weight in `deqEnv`, under Vane's hardware-exact quantized NE conv semantics
    (`evalCoreConvQuantVal`). -/
def evalOnnxConvQuant (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv)
    (deqEnv : OnnxDeqWeightMap) (nd : OnnxNode) : Except String OnnxValEnv := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: quantized Conv expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: quantized Conv output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown quantized Conv input tensor '{xName}'"
  let some wEntry := onnxDeqWeightLookup deqEnv wName
    | throw s!"evalOnnxNode: unknown quantized Conv weight tensor '{wName}'"
  match wEntry.shape with
  | [cout, cinW, kh, kw] =>
    if !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) then
      throw s!"evalOnnxNode: quantized Conv requires 1x1 or 3x3 kernel, got {kh}x{kw}"
    let (b?, bWords?) ← match bName? with
      | none => pure (none, none)
      | some bn =>
        let some bSpec := onnxFp16InitLookup fp16Inits bn
          | throw s!"evalOnnxNode: quantized Conv bias '{bn}' must be a static FP16 initializer"
        let some b := onnxValEnvLookup env bn
          | throw s!"evalOnnxNode: unknown quantized Conv bias tensor '{bn}'"
        pure (some b, some (f16BytesToWords bSpec.fp16Bytes))
    let attrs ← parseOnnxConvAttrs nd.attributes.toList
    let rc ← resolveOnnxConv attrs x.shape wEntry.shape (b?.map (·.shape))
    if rc.groups != 1 then
      throw s!"evalOnnxNode: quantized Conv requires group=1, got {rc.groups}"
    if rc.sy != 1 || rc.sx != 1 then
      throw s!"evalOnnxNode: quantized Conv requires strides=[1, 1], got [{rc.sy}, {rc.sx}]"
    if !neConvQuantBiasOk wEntry.qWeights cout bWords? then
      throw s!"evalOnnxNode: quantized Conv bias failed exact folding validation for '{outName}'"
    let some wDeq := deqEntryToCoreTensorVal cout cinW kh kw wEntry
      | throw s!"evalOnnxNode: quantized Conv failed to construct CoreIR dequantized weight '{wName}'"
    let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
    match evalCoreConvQuantVal rc.kh rc.kw 1 1 rc.pads 1 .none x wDeq b? outTy with
    | some [yQ] =>
      match unliftFp16Tensor? yQ with
      | some y => pure ((outName, y) :: env)
      | none => throw s!"evalOnnxNode: quantized Conv output unlift failed for '{outName}'"
    | _ =>
      throw s!"evalOnnxNode: quantized Conv evaluation failed for geometry {x.shape} * {wEntry.shape} -> {rc.outShape}"
  | _ =>
    throw s!"evalOnnxNode: quantized Conv expects 4D weight [Cout, Cin, Kh, Kw], got {wEntry.shape}"

/-- Evaluate one static ONNX `Gemm` node (`transA = 0`, `transB = 1`, `alpha = 1.0`, `beta = 1.0`)
    whose weight input `nd.inputs[1]!` is a statically dequantized 2D `[Cout, Cin]` weight in
    `deqEnv`, under Vane's hardware-exact quantized NE conv semantics (`evalCoreConvQuantVal`). -/
def evalOnnxGemmQuant (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv)
    (deqEnv : OnnxDeqWeightMap) (nd : OnnxNode) : Except String OnnxValEnv := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: quantized Gemm expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGemmAttrs nd.attributes.toList
  let aName := nd.inputs[0]!
  let bName := nd.inputs[1]!
  let cName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: quantized Gemm output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some a := onnxValEnvLookup env aName
    | throw s!"evalOnnxNode: unknown quantized Gemm input A '{aName}'"
  let some wEntry := onnxDeqWeightLookup deqEnv bName
    | throw s!"evalOnnxNode: unknown quantized Gemm weight B '{bName}'"
  let (c?, cWords?) ← match cName? with
    | none => pure (none, none)
    | some cn =>
      let some cSpec := onnxFp16InitLookup fp16Inits cn
        | throw s!"evalOnnxNode: quantized Gemm bias C '{cn}' must be a static FP16 initializer"
      let some c := onnxValEnvLookup env cn
        | throw s!"evalOnnxNode: unknown quantized Gemm bias C '{cn}'"
      pure (some c, some (f16BytesToWords cSpec.fp16Bytes))
  match a.shape, wEntry.shape with
  | [1, cin], [cout, cinB] =>
    if cinB != cin then
      throw s!"evalOnnxNode: quantized Gemm inner dim mismatch A=[1, {cin}] vs B=[{cout}, {cinB}]"
    if cin == 0 || cin > 65535 || cout == 0 || cout > 65535 then
      throw s!"evalOnnxNode: quantized Gemm dims out of range cin={cin} cout={cout}"
    match c? with
    | none => pure ()
    | some c =>
      if c.shape != [cout] then
        throw s!"evalOnnxNode: quantized Gemm bias shape {c.shape} != [{cout}]"
      else
        pure ()
    if !neConvQuantBiasOk wEntry.qWeights cout cWords? then
      throw s!"evalOnnxNode: quantized Gemm bias failed exact folding validation for '{outName}'"
    let some wDeq := deqEntryToCoreTensorVal cout cin 1 1 wEntry
      | throw s!"evalOnnxNode: quantized Gemm failed to construct CoreIR dequantized weight '{bName}'"
    let outTy : TensorType := { shape := #[1, cout], dtype := .fp16 }
    match evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none a wDeq c? outTy with
    | some [yQ] =>
      match unliftFp16Tensor? yQ with
      | some y => pure ((outName, y) :: env)
      | none => throw s!"evalOnnxNode: quantized Gemm output unlift failed for '{outName}'"
    | _ =>
      throw s!"evalOnnxNode: quantized Gemm evaluation failed for A=[1, {cin}] B=[{cout}, {cin}]"
  | _, _ =>
    throw s!"evalOnnxNode: quantized Gemm expects A=[1, Cin] and B=[Cout, Cin], got A={a.shape} B={wEntry.shape}"

/-- Check that none of `outs` collides with a quantized initializer name. -/
def checkOutputsDisjointFromQuant (quantInits : OnnxQuantInitMap) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if !name.isEmpty && (onnxQuantInitLookup quantInits name).isSome then
      .error s!"evalOnnxNode: duplicate SSA tensor name '{name}'"
    else
      checkOutputsDisjointFromQuant quantInits rest

/-- Check that none of `outs` collides with a dequantized weight side-environment name. -/
def checkOutputsDisjointFromDeq (deqEnv : OnnxDeqWeightMap) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if !name.isEmpty && (onnxDeqWeightLookup deqEnv name).isSome then
      .error s!"evalOnnxNode: duplicate SSA tensor name '{name}'"
    else
      checkOutputsDisjointFromDeq deqEnv rest

-- ============================================================================
-- 7. Palettized Weight Semantics (Static `Cast` `UINT8`/`UINT4` → `INT64` + `Gather`)
-- ============================================================================

/-- Parse and validate ONNX `Cast` attributes for static `UINT8`/`UINT4` → `INT64` conversion:
    required INT `to = 7` (`onnxInt64`) and optional INT `saturate ∈ {0, 1}` (allowed only when
    `opset >= 19`). Rejects missing, duplicate, or unknown attributes and other target dtypes. -/
def parseOnnxCastAttrsAux (opset : Int) (seenTo seenSat : Bool) :
    List OnnxAttribute → Except String Unit
  | [] =>
    if seenTo then .ok ()
    else .error "Cast: missing required 'to' attribute"
  | a :: rest =>
    match a.name with
    | "to" =>
      if seenTo then
        .error "Cast: duplicate 'to' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Cast: 'to' must have INT type"
      else if a.i != (onnxInt64 : Int) then
        .error s!"Cast: unsupported target dtype to={a.i} (only INT64=7 supported)"
      else
        parseOnnxCastAttrsAux opset true seenSat rest
    | "saturate" =>
      if opset < 19 then
        .error s!"Cast: 'saturate' attribute requires opset >= 19, got {opset}"
      else if seenSat then
        .error "Cast: duplicate 'saturate' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Cast: 'saturate' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"Cast: unsupported saturate={a.i} (expected 0 or 1)"
      else
        parseOnnxCastAttrsAux opset seenTo true rest
    | other =>
      .error s!"Cast: unsupported attribute '{other}'"

/-- Parse and validate ONNX `Cast` attributes (`to = INT64`, optional `saturate ∈ {0, 1}` for
    `opset >= 19`). -/
def parseOnnxCastAttrs (opset : Int) (attrs : List OnnxAttribute) : Except String Unit :=
  parseOnnxCastAttrsAux opset false false attrs

/-- Evaluate one static ONNX `Cast` node promoting a compact unsigned quantized initializer
    (`UINT8` or `UINT4`, requiring `opset >= 21` for `UINT4`) to an `INT64` index tensor in
    `OnnxInt64InitMap` for palettized `Gather`. Pure zero-`Float`. -/
def evalOnnxCastQuantToInt64 (opset : Int) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (env : OnnxValEnv) (deqEnv : OnnxDeqWeightMap)
    (nd : OnnxNode) : Except String OnnxInt64InitMap := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Cast expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxCastAttrs opset nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Cast output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome ||
     (onnxQuantInitLookup quantInits outName).isSome || (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some qInit := onnxQuantInitLookup quantInits inName
    | throw s!"evalOnnxNode: Cast input '{inName}' must be a static quantized UINT8/UINT4 initializer"
  if qInit.format != .uint8 && qInit.format != .uint4 then
    throw s!"evalOnnxNode: Cast to INT64 expects UINT8 or UINT4 input, got {qInit.format.name}"
  if qInit.format == .uint4 && opset < 21 then
    throw s!"evalOnnxNode: Cast from UINT4 requires opset >= 21, got {opset}"
  let vals : Array Int :=
    Array.ofFn (n := shapeProd qInit.shape) fun i => ((qInit.codes.data.getD i.val 0).toNat : Int)
  pure ((outName, {
    name := outName
    shape := qInit.shape
    values := vals
    valuesSize := Array.size_ofFn
  }) :: int64Inits)

/-- Parse and validate ONNX `Gather` attributes (optional INT `axis`, default `0`). Rejects
    duplicate or unknown attributes. -/
def parseOnnxGatherAxisAux (seen : Bool) (axis : Int) : List OnnxAttribute → Except String Int
  | [] => .ok axis
  | a :: rest =>
    if a.name == "axis" then
      if seen then .error "Gather: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Gather: 'axis' must have INT type"
      else parseOnnxGatherAxisAux true a.i rest
    else
      .error s!"Gather: unsupported attribute '{a.name}'"

/-- Parse and validate ONNX `Gather` `axis` attribute for a 1D codebook (`axis ∈ {0, -1}`). -/
def parseOnnxGatherAxis (attrs : List OnnxAttribute) : Except String Unit := do
  let axis ← parseOnnxGatherAxisAux false 0 attrs
  let axNorm := if axis < 0 then axis + 1 else axis
  if axNorm != 0 then
    throw s!"Gather: axis={axis} out of range for 1D codebook (expected 0 or -1)"
  pure ()

/-- Map a supported palettized codebook length (`2^b` for `b ∈ {1, 2, 4, 6, 8}`) to `some b`,
    returning `none` for any unsupported length. -/
def palBitsOfCodebookLen? : Nat → Option Nat
  | 2 => some 1
  | 4 => some 2
  | 16 => some 4
  | 64 => some 6
  | 256 => some 8
  | _ => none

/-- Evaluate one static palettized ONNX `Gather(data = FP16[2^b], indices = INT64[...], axis = 0)`
    node into the quantized weight side-environment `OnnxDeqWeightMap` (`pal1`/`pal2`/`pal4`/
    `pal6`/`pal8`). Pure zero-`Float`. -/
def evalOnnxGatherPal (fp16Inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (env : OnnxValEnv) (deqEnv : OnnxDeqWeightMap)
    (nd : OnnxNode) : Except String OnnxDeqWeightMap := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGatherAxis nd.attributes.toList
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Gather output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome ||
     (onnxQuantInitLookup quantInits outName).isSome || (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some dataSpec := onnxFp16InitLookup fp16Inits dataName
    | throw s!"evalOnnxNode: Gather codebook '{dataName}' must be a static FP16 initializer"
  let (numEntries, wBits) ←
    match dataSpec.shape with
    | [n] =>
      match palBitsOfCodebookLen? n with
      | some b => pure (n, b)
      | none =>
        throw s!"evalOnnxNode: Gather codebook length {n} unsupported (expected 2, 4, 16, 64, or 256)"
    | other =>
      throw s!"evalOnnxNode: Gather expects 1D FP16 codebook [2^b], got {other}"
  let palWords := f16BytesToWords dataSpec.fp16Bytes
  if palWords.size != numEntries then
    throw s!"evalOnnxNode: Gather codebook word count {palWords.size} != {numEntries}"
  if !palWords.all f16IsFinite then
    throw s!"evalOnnxNode: Gather codebook '{dataName}' contains non-finite FP16 entry"
  let some idxSpec := onnxInt64EnvLookup int64Inits idxName
    | throw s!"evalOnnxNode: Gather indices '{idxName}' must be a static INT64 initializer or Cast output"
  let (cout, cin, kh, kw) ←
    match idxSpec.shape with
    | [cout, cin, kh, kw] =>
      if cout == 0 || cin == 0 then
        throw s!"evalOnnxNode: Gather 4D indices shape {idxSpec.shape} must have positive dims"
      else if (kh == 1 && kw == 1) || (kh == 3 && kw == 3) then
        pure (cout, cin, kh, kw)
      else
        throw s!"evalOnnxNode: Gather 4D weight kernel ({kh}x{kw}) unsupported (expected 1x1 or 3x3)"
    | [cout, cin, k] =>
      if cout == 0 || cin == 0 then
        throw s!"evalOnnxNode: Gather 3D indices shape {idxSpec.shape} must have positive dims"
      else if k == 1 then
        pure (cout, cin, 1, 1)
      else
        throw s!"evalOnnxNode: Gather 3D weight kernel size {k} unsupported (expected 1)"
    | [cout, cin] =>
      if cout == 0 || cin == 0 then
        throw s!"evalOnnxNode: Gather 2D indices shape {idxSpec.shape} must have positive dims"
      else
        pure (cout, cin, 1, 1)
    | other =>
      throw s!"evalOnnxNode: Gather expects 4D [Cout, Cin, Kh, Kw], 3D [Cout, Cin, 1], or 2D [Cout, Cin] indices, got {other}"
  if !idxSpec.values.all (fun v => decide (0 ≤ v) && decide (v < (numEntries : Int))) then
    throw s!"evalOnnxNode: Gather indices '{idxName}' contain value out of codebook range [0, {numEntries})"
  let codes : ByteArray := ByteArray.mk (idxSpec.values.map fun v => v.toNat.toUInt8)
  let qSpec : QuantWeightSpec := {
    format := .pal wBits
    codes := codes
    scales := #[]
    zeroPoints := none
    palette := palWords
    scalePexp := 0
    storedScales := #[]
    forcedBiasShift? := none
  }
  let some qWeights := extractQuantConvWeights? qSpec cout cin (kh * kw)
    | throw s!"evalOnnxNode: Gather palettized weight extraction failed for '{outName}'"
  pure ((outName, { shape := idxSpec.shape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv)

-- ============================================================================
-- 8. Negation & RMS Normalization Semantics (`Neg`, `RMSNormalization`)
-- ============================================================================

/-- Evaluate one ONNX `Neg` node (opset ≥ 6, 1 input `[X]`, 1 output `[Y]`, 0 attributes)
    under Vane's ANE-exact PE unary FP16 semantics (`evalCoreUnaryVal .neg`). -/
def evalOnnxNeg (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 6 then
    throw s!"evalOnnxNode: Neg requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Neg expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Neg expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Neg output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Neg input tensor '{inName}'"
  let y ← evalOnnxCoreUnaryTensor "Neg" .neg x
  pure ((outName, y) :: env)

/-- Parsed attributes for an ONNX `RMSNormalization` node (opset ≥ 23). -/
structure OnnxRmsNormAttrs where
  axis : Int := -1
  hasAxis : Bool := false
  epsilon : Float := 1e-5
  hasEpsilon : Bool := false
  stashType : Int := 1
  hasStashType : Bool := false
  deriving BEq, Inhabited

/-- Parse and validate ONNX `RMSNormalization` attributes (`axis` default `-1`,
    `epsilon` default `1e-5`, `stash_type` default `1`). -/
def parseOnnxRmsNormAttrsAux (acc : OnnxRmsNormAttrs) :
    List OnnxAttribute → Except String OnnxRmsNormAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "axis" =>
      if acc.hasAxis then .error "RMSNormalization: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "RMSNormalization: 'axis' must have INT type"
      else parseOnnxRmsNormAttrsAux { acc with axis := a.i, hasAxis := true } rest
    | "epsilon" =>
      if acc.hasEpsilon then .error "RMSNormalization: duplicate 'epsilon' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "RMSNormalization: 'epsilon' must have FLOAT type"
      else parseOnnxRmsNormAttrsAux { acc with epsilon := a.f, hasEpsilon := true } rest
    | "stash_type" =>
      if acc.hasStashType then .error "RMSNormalization: duplicate 'stash_type' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "RMSNormalization: 'stash_type' must have INT type"
      else if a.i != 1 then
        .error s!"RMSNormalization: unsupported stash_type={a.i} (only 1 supported)"
      else
        parseOnnxRmsNormAttrsAux { acc with stashType := a.i, hasStashType := true } rest
    | other =>
      .error s!"RMSNormalization: unsupported attribute '{other}'"

/-- Evaluate one ONNX `RMSNormalization` node (opset ≥ 23, 2 inputs `[X, Scale]`, 1 output `[Y]`)
    via the exact ANE CoreIR composition:
    `elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul → mul scale`. -/
def evalOnnxRmsNorm (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 23 then
    throw s!"evalOnnxNode: RMSNormalization requires opset >= 23, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: RMSNormalization expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxRmsNormAttrsAux {} nd.attributes.toList
  if attrs.epsilon.isNaN || attrs.epsilon.isInf || attrs.epsilon < 0.0 then
    throw s!"evalOnnxNode: RMSNormalization invalid epsilon {attrs.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"evalOnnxNode: RMSNormalization epsilon {attrs.epsilon} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: RMSNormalization output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown RMSNormalization input X '{xName}'"
  let some scale := onnxValEnvLookup env scaleName
    | throw s!"evalOnnxNode: unknown RMSNormalization input Scale '{scaleName}'"
  let rank := x.shape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: RMSNormalization axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  if !validOnnxLayerNormParamShape x.shape scale.shape ax then
    throw s!"evalOnnxNode: RMSNormalization Scale shape {scale.shape} incompatible with X={x.shape} axis={ax}"
  let normAxes := (List.range (rank - ax)).map (· + ax)
  let coreAxes :=
    if x.shape.getD 0 0 == 1 then
      normAxes.filter (· != 0)
    else
      normAxes
  if coreAxes.isEmpty then
    throw s!"evalOnnxNode: RMSNormalization resolved empty reduction axes for X={x.shape} axis={ax}"
  let sq ← evalOnnxCoreUnaryTensor "RMSNormalization" .square x
  let meanSq ← evalOnnxCoreReduceTensor "RMSNormalization" .mean coreAxes.toArray 0 sq
  let meanSqEps ← evalOnnxCoreUnaryTensor "RMSNormalization" (.scalarAdd epsBits) meanSq
  let invRms ← evalOnnxCoreLutTensor "RMSNormalization" (.lut (.rsqrt 0.0)) meanSqEps
  let norm ← evalOnnxCoreBinaryTensor "RMSNormalization" .mul x invRms
  let y ← evalOnnxCoreBinaryTensor "RMSNormalization" .mul norm scale
  pure ((outName, y) :: env)

/-- Evaluate one ONNX `Tanh` node (opset ≥ 6, 1 input `[X]`, 1 output `[Y]`, 0 attributes)
    under Vane's ANE-exact NE LUT FP16 semantics (`evalCoreLutVal (.lut .tanh)`), supporting
    4D `[1, C, H, W]`, 3D `[H, M, K]`, and 2D `[M, K]` tensors. -/
def evalOnnxTanh (opset : Int) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 6 then
    throw s!"evalOnnxNode: Tanh requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Tanh expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Tanh expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Tanh output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env inName
    | throw s!"evalOnnxNode: unknown Tanh input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Tanh" (.lut .tanh) x
  pure ((outName, y) :: env)

/-- Parsed attributes for an ONNX `GroupNormalization` node (opset ≥ 21). -/
structure OnnxGroupNormAttrs where
  numGroups : Nat := 0
  hasNumGroups : Bool := false
  epsilon : Float := 1e-5
  hasEpsilon : Bool := false
  stashType : Int := 1
  hasStashType : Bool := false
  deriving BEq, Inhabited

/-- Parse and validate raw ONNX `GroupNormalization` attributes (required INT `num_groups ≥ 1`,
    optional FLOAT `epsilon` default `1e-5`, optional INT `stash_type` default `1`). -/
def parseOnnxGroupNormAttrsAux (acc : OnnxGroupNormAttrs) :
    List OnnxAttribute → Except String OnnxGroupNormAttrs
  | [] =>
    if acc.hasNumGroups then .ok acc
    else .error "GroupNormalization: missing required 'num_groups' attribute"
  | a :: rest =>
    match a.name with
    | "num_groups" =>
      if acc.hasNumGroups then .error "GroupNormalization: duplicate 'num_groups' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "GroupNormalization: 'num_groups' must have INT type"
      else if a.i < 1 then .error s!"GroupNormalization: num_groups must be >= 1, got {a.i}"
      else parseOnnxGroupNormAttrsAux { acc with numGroups := a.i.toNat, hasNumGroups := true } rest
    | "epsilon" =>
      if acc.hasEpsilon then .error "GroupNormalization: duplicate 'epsilon' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "GroupNormalization: 'epsilon' must have FLOAT type"
      else parseOnnxGroupNormAttrsAux { acc with epsilon := a.f, hasEpsilon := true } rest
    | "stash_type" =>
      if acc.hasStashType then .error "GroupNormalization: duplicate 'stash_type' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "GroupNormalization: 'stash_type' must have INT type"
      else if a.i != 1 then
        .error s!"GroupNormalization: unsupported stash_type={a.i} (only 1 supported)"
      else
        parseOnnxGroupNormAttrsAux { acc with stashType := a.i, hasStashType := true } rest
    | other =>
      .error s!"GroupNormalization: unsupported attribute '{other}'"

/-- Parse and validate ONNX `GroupNormalization` attributes, returning the parsed attributes
    together with the canonical finite non-negative FP16 `epsilon` bits. -/
def parseOnnxGroupNormAttrs (attrs : List OnnxAttribute) :
    Except String (OnnxGroupNormAttrs × UInt16) := do
  let gn ← parseOnnxGroupNormAttrsAux {} attrs
  if gn.epsilon.isNaN || gn.epsilon.isInf || gn.epsilon < 0.0 then
    throw s!"GroupNormalization: invalid epsilon {gn.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero gn.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"GroupNormalization: epsilon {gn.epsilon} overflows finite FP16"
  pure (gn, epsBits)

/-- Evaluate one ONNX `GroupNormalization` node (opset ≥ 21, 3 inputs `[X, scale, bias]`,
    1 output `[Y]`) over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs with static 1D `[C]` FP16
    `scale`/`bias` initializers via the exact ANE CoreIR 7-op normalization core followed by
    channel-affine `mul scale → add bias`. -/
def evalOnnxGroupNorm (opset : Int) (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 21 then
    throw s!"evalOnnxNode: GroupNormalization requires opset >= 21, got {opset}"
  if nd.inputs.size != 3 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: GroupNormalization expects 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let (attrs, epsBits) ← parseOnnxGroupNormAttrs nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: GroupNormalization output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown GroupNormalization input X '{xName}'"
  if (onnxFp16InitLookup fp16Inits scaleName).isNone then
    throw s!"evalOnnxNode: GroupNormalization scale '{scaleName}' must be a static FP16 initializer"
  let some scale := onnxValEnvLookup env scaleName
    | throw s!"evalOnnxNode: unknown GroupNormalization scale tensor '{scaleName}'"
  if (onnxFp16InitLookup fp16Inits biasName).isNone then
    throw s!"evalOnnxNode: GroupNormalization bias '{biasName}' must be a static FP16 initializer"
  let some bias := onnxValEnvLookup env biasName
    | throw s!"evalOnnxNode: unknown GroupNormalization bias tensor '{biasName}'"
  let (is3D, c, h, w, x4) ←
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"evalOnnxNode: GroupNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, h, w, x)
    | [1, c, t] =>
      if c == 0 || t == 0 || c > 65535 || t > 65535 then
        throw s!"evalOnnxNode: GroupNormalization 3D input dims out of range [1, {c}, {t}]"
      match evalReshape #[1, c, 1, t] x with
      | some x4 => pure (true, c, 1, t, x4)
      | none => throw s!"evalOnnxNode: GroupNormalization 3D lift failed for shape {x.shape}"
    | other =>
      throw s!"evalOnnxNode: GroupNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"
  if scale.shape != [c] then
    throw s!"evalOnnxNode: GroupNormalization scale shape {scale.shape} != expected [{c}]"
  if bias.shape != [c] then
    throw s!"evalOnnxNode: GroupNormalization bias shape {bias.shape} != expected [{c}]"
  let g := attrs.numGroups
  if c % g != 0 then
    throw s!"evalOnnxNode: GroupNormalization channel count {c} not divisible by num_groups={g}"
  let gSize := c / g
  if gSize == 0 then
    throw s!"evalOnnxNode: GroupNormalization invalid group size 0 for C={c} num_groups={g}"
  let norm ←
    if g == 1 then
      let mu ← evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 x4
      let diff ← evalOnnxCoreBinaryTensor "GroupNormalization" .sub x4 mu
      let sq ← evalOnnxCoreUnaryTensor "GroupNormalization" .square diff
      let var ← evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 sq
      let varEps ← evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var
      let invStd ← evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps
      let norm4 ← evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd
      if is3D then
        match evalReshape #[1, c, w] norm4 with
        | some n3 => pure n3
        | none => throw s!"evalOnnxNode: GroupNormalization unlift failed for {norm4.shape} -> [1, {c}, {w}]"
      else
        pure norm4
    else
      let gH := gSize * h
      if gH > 65535 then
        throw s!"evalOnnxNode: GroupNormalization grouped spatial dim gSize*H={gH} exceeds 65535"
      if !(g <= 384 || (gH == 1 && w <= 512)) then
        throw s!"evalOnnxNode: GroupNormalization num_groups={g} > 384 requires gSize*H=1 and W<=512, got gSize*H={gH} W={w}"
      let some xG := evalReshape #[1, g, gH, w] x4
        | throw s!"evalOnnxNode: GroupNormalization group reshape failed for {x4.shape} -> [1, {g}, {gH}, {w}]"
      let mu ← evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 xG
      let diff ← evalOnnxCoreBinaryTensor "GroupNormalization" .sub xG mu
      let sq ← evalOnnxCoreUnaryTensor "GroupNormalization" .square diff
      let var ← evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 sq
      let varEps ← evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var
      let invStd ← evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps
      let normG ← evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd
      match evalReshape x.shape.toArray normG with
      | some n => pure n
      | none => throw s!"evalOnnxNode: GroupNormalization ungroup reshape failed for {normG.shape} -> {x.shape}"
  let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
  let some scaleConst := evalReshape paramShape scale
    | throw s!"evalOnnxNode: GroupNormalization scale reshape failed for {scale.shape} -> {paramShape.toList}"
  let some biasConst := evalReshape paramShape bias
    | throw s!"evalOnnxNode: GroupNormalization bias reshape failed for {bias.shape} -> {paramShape.toList}"
  let scaled ← evalOnnxCoreBinaryTensor "GroupNormalization" .mul norm scaleConst
  let y ← evalOnnxCoreBinaryTensor "GroupNormalization" .add scaled biasConst
  pure ((outName, y) :: env)

/-- Parsed attributes for an ONNX `BatchNormalization` node (opset ≥ 9, inference mode). -/
structure OnnxBatchNormAttrs where
  epsilon : Float := 1e-5
  hasEpsilon : Bool := false
  momentum : Float := 0.9
  hasMomentum : Bool := false
  trainingMode : Int := 0
  hasTrainingMode : Bool := false
  deriving BEq, Inhabited

/-- Parse and validate raw ONNX `BatchNormalization` attributes (optional FLOAT `epsilon`
    default `1e-5`, optional FLOAT `momentum` default `0.9` ignored at inference, optional INT
    `training_mode` default `0`). Rejects unknown, duplicate, wrong-typed, or non-zero
    `training_mode` attributes. -/
def parseOnnxBatchNormAttrsAux (acc : OnnxBatchNormAttrs) :
    List OnnxAttribute → Except String OnnxBatchNormAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "epsilon" =>
      if acc.hasEpsilon then .error "BatchNormalization: duplicate 'epsilon' attribute"
      else if a.attrType != 0 && a.attrType != 1 then
        .error "BatchNormalization: 'epsilon' must have FLOAT type"
      else parseOnnxBatchNormAttrsAux { acc with epsilon := a.f, hasEpsilon := true } rest
    | "momentum" =>
      if acc.hasMomentum then .error "BatchNormalization: duplicate 'momentum' attribute"
      else if a.attrType != 0 && a.attrType != 1 then
        .error "BatchNormalization: 'momentum' must have FLOAT type"
      else parseOnnxBatchNormAttrsAux { acc with momentum := a.f, hasMomentum := true } rest
    | "training_mode" =>
      if acc.hasTrainingMode then .error "BatchNormalization: duplicate 'training_mode' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "BatchNormalization: 'training_mode' must have INT type"
      else if a.i != 0 then
        .error s!"BatchNormalization: unsupported training_mode={a.i} (only 0 supported)"
      else
        parseOnnxBatchNormAttrsAux { acc with trainingMode := a.i, hasTrainingMode := true } rest
    | other =>
      .error s!"BatchNormalization: unsupported attribute '{other}'"

/-- Parse and validate ONNX `BatchNormalization` attributes, returning the parsed attributes
    together with the canonical finite non-negative FP16 `epsilon` bits. -/
def parseOnnxBatchNormAttrs (attrs : List OnnxAttribute) :
    Except String (OnnxBatchNormAttrs × UInt16) := do
  let bn ← parseOnnxBatchNormAttrsAux {} attrs
  if bn.epsilon.isNaN || bn.epsilon.isInf || bn.epsilon < 0.0 then
    throw s!"BatchNormalization: invalid epsilon {bn.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero bn.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"BatchNormalization: epsilon {bn.epsilon} overflows finite FP16"
  pure (bn, epsBits)

/-- Evaluate one ONNX `BatchNormalization` node (opset ≥ 9, inference mode, 5 inputs
    `[X, scale, B, input_mean, input_var]`, 1 output `[Y]`) over 4D `[1, C, H, W]` or
    3D `[1, C, T]` inputs with static 1D `[C]` FP16 parameter initializers via pure
    `CoreFp16Sem` primitives:
    `fusedScale = scale * rsqrt(var + eps)`, followed by `(X - mean) * fusedScale + B`. -/
def evalOnnxBatchNorm (opset : Int) (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 9 then
    throw s!"evalOnnxNode: BatchNormalization requires opset >= 9, got {opset}"
  if nd.inputs.size != 5 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: BatchNormalization expects 5 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let (_, epsBits) ← parseOnnxBatchNormAttrs nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let bName := nd.inputs[2]!
  let meanName := nd.inputs[3]!
  let varName := nd.inputs[4]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: BatchNormalization output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown BatchNormalization input X '{xName}'"
  if (onnxFp16InitLookup fp16Inits scaleName).isNone then
    throw s!"evalOnnxNode: BatchNormalization scale '{scaleName}' must be a static FP16 initializer"
  let some scale := onnxValEnvLookup env scaleName
    | throw s!"evalOnnxNode: unknown BatchNormalization scale tensor '{scaleName}'"
  if (onnxFp16InitLookup fp16Inits bName).isNone then
    throw s!"evalOnnxNode: BatchNormalization B '{bName}' must be a static FP16 initializer"
  let some b := onnxValEnvLookup env bName
    | throw s!"evalOnnxNode: unknown BatchNormalization B tensor '{bName}'"
  if (onnxFp16InitLookup fp16Inits meanName).isNone then
    throw s!"evalOnnxNode: BatchNormalization input_mean '{meanName}' must be a static FP16 initializer"
  let some mean := onnxValEnvLookup env meanName
    | throw s!"evalOnnxNode: unknown BatchNormalization input_mean tensor '{meanName}'"
  if (onnxFp16InitLookup fp16Inits varName).isNone then
    throw s!"evalOnnxNode: BatchNormalization input_var '{varName}' must be a static FP16 initializer"
  let some var := onnxValEnvLookup env varName
    | throw s!"evalOnnxNode: unknown BatchNormalization input_var tensor '{varName}'"
  let (is3D, c) ←
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"evalOnnxNode: BatchNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c)
    | [1, c, t] =>
      if c == 0 || t == 0 || c > 65535 || t > 65535 then
        throw s!"evalOnnxNode: BatchNormalization 3D input dims out of range [1, {c}, {t}]"
      pure (true, c)
    | other =>
      throw s!"evalOnnxNode: BatchNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"
  if scale.shape != [c] then
    throw s!"evalOnnxNode: BatchNormalization scale shape {scale.shape} != expected [{c}]"
  if b.shape != [c] then
    throw s!"evalOnnxNode: BatchNormalization B shape {b.shape} != expected [{c}]"
  if mean.shape != [c] then
    throw s!"evalOnnxNode: BatchNormalization input_mean shape {mean.shape} != expected [{c}]"
  if var.shape != [c] then
    throw s!"evalOnnxNode: BatchNormalization input_var shape {var.shape} != expected [{c}]"
  let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
  let some scaleT := evalReshape paramShape scale
    | throw s!"evalOnnxNode: BatchNormalization scale reshape failed for {scale.shape} -> {paramShape.toList}"
  let some bT := evalReshape paramShape b
    | throw s!"evalOnnxNode: BatchNormalization B reshape failed for {b.shape} -> {paramShape.toList}"
  let some meanT := evalReshape paramShape mean
    | throw s!"evalOnnxNode: BatchNormalization input_mean reshape failed for {mean.shape} -> {paramShape.toList}"
  let some varT := evalReshape paramShape var
    | throw s!"evalOnnxNode: BatchNormalization input_var reshape failed for {var.shape} -> {paramShape.toList}"
  let varEps ← evalOnnxCoreUnaryTensor "BatchNormalization" (.scalarAdd epsBits) varT
  let invStd ← evalOnnxCoreLutTensor "BatchNormalization" (.lut (.rsqrt 0.0)) varEps
  let fusedScale ← evalOnnxCoreBinaryTensor "BatchNormalization" .mul scaleT invStd
  let diff ← evalOnnxCoreBinaryTensor "BatchNormalization" .sub x meanT
  let scaled ← evalOnnxCoreBinaryTensor "BatchNormalization" .mul diff fusedScale
  let y ← evalOnnxCoreBinaryTensor "BatchNormalization" .add scaled bT
  pure ((outName, y) :: env)

-- ============================================================================
-- 9. 1D Convolution & Shape/Split Operator Semantics (1D `Conv`, `Split`, `Unsqueeze`, `Squeeze`)
-- ============================================================================

/-- Parsed attributes for an ONNX 3D 1D-`Conv` node. -/
structure OnnxConv1DAttrs where
  autoPad : String := "NOTSET"
  hasAutoPad : Bool := false
  kernelShape? : Option Nat := none
  stride? : Option Nat := none
  pads? : Option (Nat × Nat) := none
  dilation? : Option Nat := none
  group? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Parse and validate all attributes of an ONNX 1D `Conv` node (rejecting unknown, duplicate,
    wrong-typed, or unsupported attribute values such as non-unit dilations or non-positive
    strides/kernel sizes/groups). -/
def parseOnnxConv1DAttrsAux : List OnnxAttribute → OnnxConv1DAttrs → Except String OnnxConv1DAttrs
  | [], acc => .ok acc
  | a :: rest, acc =>
    match a.name with
    | "auto_pad" =>
      if acc.hasAutoPad then .error "Conv1D: duplicate 'auto_pad' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Conv1D: 'auto_pad' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Conv1D: 'auto_pad' is not valid UTF-8"
        | some s =>
          if s != "NOTSET" && s != "VALID" && s != "SAME_UPPER" && s != "SAME_LOWER" then
            .error s!"Conv1D: unsupported auto_pad '{s}'"
          else
            parseOnnxConv1DAttrsAux rest { acc with autoPad := s, hasAutoPad := true }
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error "Conv1D: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'kernel_shape' must have INTS type"
      else match a.ints.toList with
        | [k] =>
          if k <= 0 then .error s!"Conv1D: non-positive kernel_shape [{k}]"
          else parseOnnxConv1DAttrsAux rest { acc with kernelShape? := some k.toNat }
        | _ => .error s!"Conv1D: 1D kernel_shape expected 1 int, got {a.ints.size}"
    | "strides" =>
      if acc.stride?.isSome then .error "Conv1D: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'strides' must have INTS type"
      else match a.ints.toList with
        | [s] =>
          if s <= 0 then .error s!"Conv1D: non-positive strides [{s}]"
          else parseOnnxConv1DAttrsAux rest { acc with stride? := some s.toNat }
        | _ => .error s!"Conv1D: 1D strides expected 1 int, got {a.ints.size}"
    | "pads" =>
      if acc.pads?.isSome then .error "Conv1D: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'pads' must have INTS type"
      else match a.ints.toList with
        | [pl, pr] =>
          if pl < 0 || pr < 0 then .error s!"Conv1D: negative pads [{pl}, {pr}]"
          else parseOnnxConv1DAttrsAux rest { acc with pads? := some (pl.toNat, pr.toNat) }
        | _ => .error s!"Conv1D: 1D pads expected 2 ints, got {a.ints.size}"
    | "dilations" =>
      if acc.dilation?.isSome then .error "Conv1D: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'dilations' must have INTS type"
      else match a.ints.toList with
        | [d] =>
          if d != 1 then .error s!"Conv1D: unsupported dilations [{d}] (only [1] supported)"
          else parseOnnxConv1DAttrsAux rest { acc with dilation? := some 1 }
        | _ => .error s!"Conv1D: 1D dilations expected 1 int, got {a.ints.size}"
    | "group" =>
      if acc.group?.isSome then .error "Conv1D: duplicate 'group' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Conv1D: 'group' must have INT type"
      else if a.i <= 0 then .error s!"Conv1D: non-positive group {a.i}"
      else parseOnnxConv1DAttrsAux rest { acc with group? := some a.i.toNat }
    | other => .error s!"Conv1D: unsupported attribute '{other}'"

/-- Parse ONNX 1D `Conv` attributes into a validated `OnnxConv1DAttrs`. -/
def parseOnnxConv1DAttrs (attrs : List OnnxAttribute) : Except String OnnxConv1DAttrs :=
  parseOnnxConv1DAttrsAux attrs {}

/-- Resolved static geometry for a 3D ONNX 1D-`Conv` node lifted to 4D `(kh = 1, kw = k)`. -/
structure ResolvedOnnxConv1D where
  k : Nat
  sx : Nat
  pads : Array Nat
  groups : Nat
  wout : Nat
  outShape : List Nat
  deriving Repr, BEq, Inhabited

/-- Resolve and validate 3D ONNX 1D-`Conv` geometry (`[1, Cin, Win] * [Cout, CinW, K] -> [1, Cout, Wout]`)
    by lifting to `[1, Cin, 1, Win]` / `[Cout, CinW, 1, K]` and validating `checkCoreConvGeom?`. -/
def resolveOnnxConv1D (attrs : OnnxConv1DAttrs) (xSh wSh : List Nat) (bSh? : Option (List Nat)) :
    Except String ResolvedOnnxConv1D := do
  match xSh, wSh with
  | [1, cin, win], [cout, cinW, k] =>
    if cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || k > 8 then
      throw s!"Conv1D: invalid tensor dimensions x={xSh} w={wSh} (require positive dims and 1 <= K <= 8)"
    if let some kA := attrs.kernelShape? then
      if kA != k then
        throw s!"Conv1D: kernel_shape [{kA}] != weight spatial dim [{k}]"
    let groups := attrs.group?.getD 1
    if groups == 0 || cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
      throw s!"Conv1D: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
    if let some bSh := bSh? then
      if bSh != [cout] then
        throw s!"Conv1D: bias shape {bSh} != expected [{cout}]"
    let sx := attrs.stride?.getD 1
    if sx != 1 && sx != 2 then
      throw s!"Conv1D: unsupported stride {sx} (only 1 or 2 supported)"
    let (pl, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0))
      else if attrs.pads?.isSome then
        throw s!"Conv1D: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else if attrs.autoPad == "VALID" then
        pure (0, 0)
      else
        let ow := (win + sx - 1) / sx
        let padW := ((ow - 1) * sx + k) - win
        if attrs.autoPad == "SAME_UPPER" then
          let pl := padW / 2
          pure (pl, padW - pl)
        else
          let pr := padW / 2
          pure (padW - pr, pr)
    if pl >= k || pr >= k then
      throw s!"Conv1D: pads [{pl}, {pr}] must be strictly less than kernel size {k}"
    if win + pl + pr < k then
      throw s!"Conv1D: padded input ({win}+{pl}+{pr}) smaller than kernel ({k})"
    let wout := (win + pl + pr - k) / sx + 1
    let xSh4 := [1, cin, 1, win]
    let outSh4 := [1, cout, 1, wout]
    let outSh3 := [1, cout, wout]
    let pads := #[0, pl, 0, pr]
    let some inD := logicalToDims? xSh4
      | throw s!"Conv1D: unsupported lifted input shape {xSh4}"
    let some outD := logicalToDims? outSh4
      | throw s!"Conv1D: unsupported lifted output shape {outSh4}"
    let some (_, _, isDw) := checkCoreConvGeom? inD outD 1 k 1 sx pads groups
      | throw s!"Conv1D: unsupported ANE NE conv geometry in={xSh} out={outSh3} k={k} s={sx} pads=[{pl},{pr}] group={groups}"
    let expectedCinW := if isDw then 1 else cin
    if cinW != expectedCinW then
      throw s!"Conv1D: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
    pure { k := k, sx := sx, pads := pads, groups := groups, wout := wout, outShape := outSh3 }
  | _, _ =>
    throw s!"Conv1D: expected 3D batch-1 input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={xSh} w={wSh}"

/-- Lift a 3D activation `[1, cin, win]` to 4D `[1, cin, 1, win]` preserving flat element order. -/
def liftOnnxTensorVal1DTo4D (cin win : Nat) (x : TensorVal UInt16)
    (hSh : x.shape = [1, cin, win]) : TensorVal UInt16 :=
  have hProd : shapeProd [1, cin, 1, win] = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  { shape := [1, cin, 1, win]
    data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }

/-- Lift a 3D 1D-conv weight `[cout, cinW, k]` to 4D `[cout, cinW, 1, k]` preserving flat element order. -/
def liftOnnxWeight1DTo4D (cout cinW k : Nat) (w : TensorVal UInt16)
    (hSh : w.shape = [cout, cinW, k]) : TensorVal UInt16 :=
  have hProd : shapeProd [cout, cinW, 1, k] = shapeProd w.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  { shape := [cout, cinW, 1, k]
    data := fun idx => w.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }

/-- Unlift a 4D `[1, cout, 1, wout]` conv output back to 3D `[1, cout, wout]`. -/
def unliftOnnxTensorVal4DTo1D (cout wout : Nat) (y4 : TensorVal UInt16) : Option (TensorVal UInt16) :=
  if hY : y4.shape = [1, cout, 1, wout] then
    have hProd : shapeProd [1, cout, wout] = shapeProd y4.shape := by
      rw [hY]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    some {
      shape := [1, cout, wout]
      data := fun idx => y4.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
    }
  else
    none

/-- Resolved static geometry for an extended 3D ONNX 1D-`Conv` node (`9 ≤ K ≤ 16` or `S ≥ 3`),
    evaluated along the H axis (`kh = K, kw = 1`) via `[0, 1, 3, 2]` transpose and optional
    strided slice when `S ≥ 3`. -/
structure ResolvedOnnxConv1DExtended where
  k : Nat
  stride : Nat
  pl : Nat
  pr : Nat
  groups : Nat
  hout : Nat
  hfull : Nat
  outShape : List Nat
  deriving Repr, BEq, Inhabited

/-- Resolve and validate extended 3D ONNX 1D-`Conv` geometry (`1 ≤ K ≤ 16`, `S ≥ 1`,
    `(9 ≤ K ≤ 16) ∨ S ≥ 3`, `group ∈ {1, Cin}`) by mapping the 1D spatial axis onto 4D H
    (`[1, Cin, Win, 1] * [Cout, CinW, K, 1]`) and validating `checkCoreConvGeom?`. -/
def resolveOnnxConv1DExtended (attrs : OnnxConv1DAttrs) (xSh wSh : List Nat)
    (bSh? : Option (List Nat)) : Except String ResolvedOnnxConv1DExtended := do
  match xSh, wSh with
  | [1, cin, win], [cout, cinW, k] =>
    if cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || k > 16 then
      throw s!"Conv1D: invalid tensor dimensions x={xSh} w={wSh} (require positive dims and 1 <= K <= 16)"
    if cin > 65535 || win > 65535 || cout > 65535 then
      throw s!"Conv1D: tensor dimensions exceed 65535 x={xSh} w={wSh}"
    if let some kA := attrs.kernelShape? then
      if kA != k then
        throw s!"Conv1D: kernel_shape [{kA}] != weight spatial dim [{k}]"
    let groups := attrs.group?.getD 1
    if !(groups == 1 || (groups == cin && cout == cin && cin > 1)) ||
       cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
      throw s!"Conv1D: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
    if let some bSh := bSh? then
      if bSh != [cout] then
        throw s!"Conv1D: bias shape {bSh} != expected [{cout}]"
    let s := attrs.stride?.getD 1
    if s == 0 then
      throw s!"Conv1D: non-positive stride {s}"
    if !((9 <= k && k <= 16) || s >= 3) then
      throw s!"Conv1D: extended path requires 9 <= K <= 16 or stride >= 3, got k={k} s={s}"
    let (pl, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0))
      else if attrs.pads?.isSome then
        throw s!"Conv1D: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else if attrs.autoPad == "VALID" then
        pure (0, 0)
      else
        let ow := (win + s - 1) / s
        let padW := ((ow - 1) * s + k) - win
        if attrs.autoPad == "SAME_UPPER" then
          let pl := padW / 2
          pure (pl, padW - pl)
        else
          let pr := padW / 2
          pure (padW - pr, pr)
    if pl >= k || pr >= k then
      throw s!"Conv1D: pads [{pl}, {pr}] must be strictly less than kernel size {k}"
    if win + pl + pr < k then
      throw s!"Conv1D: padded input ({win}+{pl}+{pr}) smaller than kernel ({k})"
    let hout := (win + pl + pr - k) / s + 1
    let hfull := win + pl + pr - k + 1
    if hout == 0 || hout > 65535 then
      throw s!"Conv1D: output length {hout} out of range [1, 65535]"
    if s >= 3 && (hfull == 0 || hfull > 65535) then
      throw s!"Conv1D: stride-1 intermediate length {hfull} out of range [1, 65535]"
    let convH := if s >= 3 then hfull else hout
    let convSy := if s >= 3 then 1 else s
    let inShT := [1, cin, win, 1]
    let outShT := [1, cout, convH, 1]
    let outSh3 := [1, cout, hout]
    let padsH := #[pl, 0, pr, 0]
    let some inDT := logicalToDims? inShT
      | throw s!"Conv1D: unsupported transposed input shape {inShT}"
    let some outDT := logicalToDims? outShT
      | throw s!"Conv1D: unsupported transposed output shape {outShT}"
    let some (_, _, isDw) := checkCoreConvGeom? inDT outDT k 1 convSy 1 padsH groups
      | throw s!"Conv1D: unsupported ANE NE extended conv geometry in={xSh} out={outSh3} k={k} s={s} pads=[{pl},{pr}] group={groups}"
    let expectedCinW := if isDw then 1 else cin
    if cinW != expectedCinW then
      throw s!"Conv1D: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
    pure {
      k := k
      stride := s
      pl := pl
      pr := pr
      groups := groups
      hout := hout
      hfull := hfull
      outShape := outSh3
    }
  | _, _ =>
    throw s!"Conv1D: expected 3D batch-1 input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={xSh} w={wSh}"

/-- Evaluate one extended FP16 3D ONNX 1D-`Conv` node (`9 ≤ K ≤ 16` or `S ≥ 3`) by lifting
    `[1, Cin, Win] → [1, Cin, 1, Win]`, transposing `[0, 1, 3, 2]` to `[1, Cin, Win, 1]`,
    evaluating `evalCoreConvVal` along H (`kh = K, kw = 1`, followed by strided `evalSlice` when
    `S ≥ 3`), and transposing/reshaping back to `[1, Cout, Hout]`. -/
def evalOnnxConv1DExtended (attrs : OnnxConv1DAttrs) (cin win cout cinW : Nat)
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16)) (outName : String)
    (env : OnnxValEnv) : Except String OnnxValEnv := do
  let rc ← resolveOnnxConv1DExtended attrs x.shape w.shape (b?.map (·.shape))
  let some x4 := evalReshape #[1, cin, 1, win] x
    | throw s!"evalOnnxNode: Conv1D extended lift failed for {x.shape} -> [1, {cin}, 1, {win}]"
  let some xT := evalTranspose #[0, 1, 3, 2] x4
    | throw s!"evalOnnxNode: Conv1D extended input transpose failed for {x4.shape}"
  let some w4 := evalReshape #[cout, cinW, rc.k, 1] w
    | throw s!"evalOnnxNode: Conv1D extended weight reshape failed for {w.shape} -> [{cout}, {cinW}, {rc.k}, 1]"
  let yT ←
    if rc.stride == 1 || rc.stride == 2 then
      let outTyT : TensorType := { shape := #[1, cout, rc.hout, 1], dtype := .fp16 }
      match evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? outTyT with
      | some [yt] => pure yt
      | _ => throw s!"evalOnnxNode: Conv1D extended evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}"
    else
      let outTyFull : TensorType := { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 }
      match evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? outTyFull with
      | some [yFull] =>
        let beg := #[0, 0, 0, 0]
        let en := #[1, cout, (rc.hout - 1) * rc.stride + 1, 1]
        let st := #[1, 1, rc.stride, 1]
        match evalSlice beg en st yFull with
        | some yt => pure yt
        | none => throw s!"evalOnnxNode: Conv1D extended strided slice failed for {yFull.shape} stride={rc.stride}"
      | _ => throw s!"evalOnnxNode: Conv1D extended stride-1 evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}"
  let some y4 := evalTranspose #[0, 1, 3, 2] yT
    | throw s!"evalOnnxNode: Conv1D extended output transpose failed for {yT.shape}"
  let some y := evalReshape #[1, cout, rc.hout] y4
    | throw s!"evalOnnxNode: Conv1D extended unlift failed for {y4.shape} -> [1, {cout}, {rc.hout}]"
  pure ((outName, y) :: env)

/-- Evaluate one FP16 3D ONNX 1D-`Conv` node (`[1, Cin, Win] * [Cout, CinW, K] -> [1, Cout, Wout]`)
    by lifting to `[1, Cin, 1, Win]` / `[Cout, CinW, 1, K]` for `1 ≤ K ≤ 8, S ∈ {1, 2}` and
    falling through to H-axis transposed evaluation (plus strided slice when `S ≥ 3`) for
    `9 ≤ K ≤ 16` or `S ≥ 3`. -/
def evalOnnxConv1D (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv) (nd : OnnxNode) :
    Except String OnnxValEnv := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Conv1D expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Conv1D output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown Conv1D input tensor '{xName}'"
  if (onnxFp16InitLookup fp16Inits wName).isNone then
    throw s!"evalOnnxNode: Conv1D weight '{wName}' must be a static FP16 initializer"
  let some w := onnxValEnvLookup env wName
    | throw s!"evalOnnxNode: unknown Conv1D weight tensor '{wName}'"
  let b? ← match bName? with
    | none => pure none
    | some bn =>
      if (onnxFp16InitLookup fp16Inits bn).isNone then
        throw s!"evalOnnxNode: Conv1D bias '{bn}' must be a static FP16 initializer"
      match onnxValEnvLookup env bn with
      | some b => pure (some b)
      | none => throw s!"evalOnnxNode: unknown Conv1D bias tensor '{bn}'"
  let attrs ← parseOnnxConv1DAttrs nd.attributes.toList
  match hX : x.shape, hW : w.shape with
  | [1, cin, win], [cout, cinW, k] =>
    match resolveOnnxConv1D attrs x.shape w.shape (b?.map (·.shape)) with
    | .ok rc =>
      let x4 := liftOnnxTensorVal1DTo4D cin win x hX
      let w4 := liftOnnxWeight1DTo4D cout cinW k w hW
      let outTy4 : TensorType := { shape := #[1, cout, 1, rc.wout], dtype := .fp16 }
      match evalCoreConvVal 1 rc.k 1 rc.sx rc.pads rc.groups .none x4 w4 b? outTy4 with
      | some [y4] =>
        match unliftOnnxTensorVal4DTo1D cout rc.wout y4 with
        | some y => pure ((outName, y) :: env)
        | none => throw s!"evalOnnxNode: Conv1D output unlift shape mismatch {y4.shape} != [1, {cout}, 1, {rc.wout}]"
      | _ =>
        throw s!"evalOnnxNode: Conv1D evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}"
    | .error fastErr =>
      let s := attrs.stride?.getD 1
      if (9 <= k && k <= 16) || s >= 3 then
        evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName env
      else
        throw fastErr
  | _, _ =>
    throw s!"evalOnnxNode: Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={x.shape} w={w.shape}"

/-- Evaluate one pointwise quantized/palettized 3D ONNX 1D-`Conv` node (`K = 1`, `strides = [1]`,
    `group = 1`, `pads = [0, 0]`) whose weight input `nd.inputs[1]!` is a statically dequantized/
    palettized 3D `[Cout, Cin, 1]` weight in `deqEnv`, by lifting to `[1, Cin, 1, Win]` /
    `[Cout, Cin, 1, 1]` and calling `evalCoreConvQuantVal`. -/
def evalOnnxConvQuant1D (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv)
    (deqEnv : OnnxDeqWeightMap) (nd : OnnxNode) : Except String OnnxValEnv := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: quantized Conv1D expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: quantized Conv1D output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxDeqWeightLookup deqEnv outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown quantized Conv1D input tensor '{xName}'"
  let some wEntry := onnxDeqWeightLookup deqEnv wName
    | throw s!"evalOnnxNode: unknown quantized Conv1D weight tensor '{wName}'"
  match hX : x.shape, wEntry.shape with
  | [1, cin, win], [cout, cinW, k] =>
    if k != 1 then
      throw s!"evalOnnxNode: quantized Conv1D requires kernel size 1, got {k}"
    let (b?, bWords?) ← match bName? with
      | none => pure (none, none)
      | some bn =>
        let some bSpec := onnxFp16InitLookup fp16Inits bn
          | throw s!"evalOnnxNode: quantized Conv1D bias '{bn}' must be a static FP16 initializer"
        let some b := onnxValEnvLookup env bn
          | throw s!"evalOnnxNode: unknown quantized Conv1D bias tensor '{bn}'"
        pure (some b, some (f16BytesToWords bSpec.fp16Bytes))
    let attrs ← parseOnnxConv1DAttrs nd.attributes.toList
    let rc ← resolveOnnxConv1D attrs x.shape wEntry.shape (b?.map (·.shape))
    if rc.groups != 1 then
      throw s!"evalOnnxNode: quantized Conv1D requires group=1, got {rc.groups}"
    if rc.sx != 1 then
      throw s!"evalOnnxNode: quantized Conv1D requires strides=[1], got [{rc.sx}]"
    if rc.pads != #[0, 0, 0, 0] then
      throw s!"evalOnnxNode: quantized Conv1D requires pads=[0, 0], got {rc.pads.toList}"
    if !neConvQuantBiasOk wEntry.qWeights cout bWords? then
      throw s!"evalOnnxNode: quantized Conv1D bias failed exact folding validation for '{outName}'"
    let some wDeq := deqEntryToCoreTensorVal cout cinW 1 1 wEntry
      | throw s!"evalOnnxNode: quantized Conv1D failed to construct CoreIR dequantized weight '{wName}'"
    let x4 := liftOnnxTensorVal1DTo4D cin win x hX
    let outTy4 : TensorType := { shape := #[1, cout, 1, rc.wout], dtype := .fp16 }
    match evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x4 wDeq b? outTy4 with
    | some [yQ] =>
      match unliftFp16Tensor? yQ with
      | some y4 =>
        match unliftOnnxTensorVal4DTo1D cout rc.wout y4 with
        | some y => pure ((outName, y) :: env)
        | none => throw s!"evalOnnxNode: quantized Conv1D output unlift shape mismatch {y4.shape}"
      | none => throw s!"evalOnnxNode: quantized Conv1D output unlift failed for '{outName}'"
    | _ =>
      throw s!"evalOnnxNode: quantized Conv1D evaluation failed for geometry {x.shape} * {wEntry.shape} -> {rc.outShape}"
  | _, _ =>
    throw s!"evalOnnxNode: quantized Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin,1], got x={x.shape} w={wEntry.shape}"

/-- Parsed attributes for an ONNX `Split` node (opset ≥ 13). -/
structure OnnxSplitAttrs where
  axis : Int := 0
  hasAxis : Bool := false
  numOutputs? : Option Int := none
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `Split` attributes (optional INT `axis` default `0`; optional INT
    `num_outputs` allowed only when `opset >= 18`). Rejects duplicate/unknown attributes
    (including legacy opset-11 `split` attribute). -/
def parseOnnxSplitAttrsAux (opset : Int) (acc : OnnxSplitAttrs) :
    List OnnxAttribute → Except String OnnxSplitAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "axis" =>
      if acc.hasAxis then .error "Split: duplicate 'axis' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Split: 'axis' must have INT type"
      else parseOnnxSplitAttrsAux opset { acc with axis := a.i, hasAxis := true } rest
    | "num_outputs" =>
      if opset < 18 then
        .error s!"Split: 'num_outputs' attribute requires opset >= 18, got {opset}"
      else if acc.numOutputs?.isSome then
        .error "Split: duplicate 'num_outputs' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Split: 'num_outputs' must have INT type"
      else
        parseOnnxSplitAttrsAux opset { acc with numOutputs? := some a.i } rest
    | other =>
      .error s!"Split: unsupported attribute '{other}'"

/-- Parse ONNX `Split` attributes into a validated `OnnxSplitAttrs`. -/
def parseOnnxSplitAttrs (opset : Int) (attrs : List OnnxAttribute) : Except String OnnxSplitAttrs :=
  parseOnnxSplitAttrsAux opset {} attrs

/-- Validate that every explicit `split` entry is strictly positive and convert to `Nat`. -/
def parsePositiveSplitSizes : List Int → Except String (List Nat)
  | [] => .ok []
  | v :: rest =>
    if v <= 0 then
      .error s!"Split: non-positive split size {v} is unsupported"
    else do
      let tail ← parsePositiveSplitSizes rest
      pure (v.toNat :: tail)

/-- Compute `remCount` equal-split chunk sizes under ONNX `Split` (opset ≥ 18) ceil-chunking:
    each output receives `min chunk rem`, rejecting any zero-sized trailing chunk. -/
def computeEqualSplitSizes18 (chunk rem : Nat) : Nat → Except String (List Nat)
  | 0 =>
    if rem == 0 then .ok []
    else .error s!"Split: internal remainder mismatch ({rem} elements left over)"
  | n + 1 =>
    let sz := min chunk rem
    if sz == 0 then
      .error "Split: equal split produces a zero-sized output"
    else do
      let tail ← computeEqualSplitSizes18 chunk (rem - sz) n
      pure (sz :: tail)

/-- Resolve and validate per-output sizes for an ONNX `Split` node (opset ≥ 13) given `opset`,
    target axis length `dim`, output count `k >= 1`, optional `num_outputs` attribute, and
    optional explicit `split` 1D `INT64` values. -/
def resolveOnnxSplitSizes (opset : Int) (dim k : Nat) (numOutputs? : Option Int)
    (splitVals? : Option (Array Int)) : Except String (List Nat) := do
  if k == 0 then
    throw "Split: expects at least 1 output"
  if let some nOut := numOutputs? then
    if splitVals?.isSome then
      throw "Split: cannot specify both 'num_outputs' attribute and 'split' input"
    if nOut < 1 || nOut != (k : Int) then
      throw s!"Split: num_outputs={nOut} != output count {k}"
  match splitVals? with
  | some vals =>
    if vals.size != k then
      throw s!"Split: split input length {vals.size} != output count {k}"
    let sizes ← parsePositiveSplitSizes vals.toList
    let total := sizes.foldl (· + ·) 0
    if total != dim then
      throw s!"Split: sum of split sizes ({total}) != axis dimension ({dim})"
    pure sizes
  | none =>
    if opset >= 18 then
      if numOutputs?.isNone then
        throw s!"Split (opset {opset} >= 18): requires either 'split' input or 'num_outputs' attribute"
      let chunk := (dim + k - 1) / k
      computeEqualSplitSizes18 chunk dim k
    else
      if dim % k != 0 then
        throw s!"Split (opset {opset} < 18): axis dimension {dim} is not evenly divisible by {k}"
      let sz := dim / k
      if sz == 0 then
        throw s!"Split: zero output size for dim={dim}, outputs={k}"
      pure (List.replicate k sz)

/-- Verify every `Split` output tensor name is non-empty, pairwise distinct, and disjoint from
    `env`, `int64Inits`, `quantInits`, and `deqEnv`. -/
def checkSplitOutputsFresh (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap)
    (deqEnv : OnnxDeqWeightMap) (env : OnnxValEnv) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "evalOnnxNode: Split output name is empty"
    else if seen.contains name || (onnxValEnvLookup env name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (onnxDeqWeightLookup deqEnv name).isSome then
      .error s!"evalOnnxNode: duplicate SSA tensor name '{name}'"
    else
      checkSplitOutputsFresh int64Inits quantInits deqEnv env (name :: seen) rest

/-- Sequentially slice `x` along `ax` for each `(outName, sz)` pair starting at `offset`,
    validating every output shape is in a CoreIR-supported shape family and inserting each
    result into `env`. -/
def evalOnnxSplitOutputsAux (x : TensorVal UInt16) (ax offset : Nat) (env : OnnxValEnv) :
    List String → List Nat → Except String OnnxValEnv
  | [], [] => .ok env
  | outName :: restNames, sz :: restSizes => do
    let rank := x.shape.length
    let beg := (Array.replicate rank 0).set! ax offset
    let en := x.shape.toArray.set! ax (offset + sz)
    let st := Array.replicate rank 1
    match evalSlice beg en st x with
    | some y =>
      if (onnxShapeToDims? y.shape).isNone then
        throw s!"evalOnnxNode: Split output '{outName}' has unsupported shape {y.shape}"
      evalOnnxSplitOutputsAux x ax (offset + sz) ((outName, y) :: env) restNames restSizes
    | none =>
      throw s!"evalOnnxNode: Split slice evaluation failed for '{outName}' on shape {x.shape} axis={ax} [{offset}, {offset + sz})"
  | _, _ =>
    .error "evalOnnxNode: Split output count mismatch"

/-- Evaluate one multi-output ONNX `Split` node (opset ≥ 13) via `Vane.IR.evalSlice`,
    supporting 1 input `[X]` or 2 inputs `[X, split]` (`split` static 1D `INT64` initializer
    or empty optional `""`), optional `axis` (default `0`), and opset ≥ 18 `num_outputs`. -/
def evalOnnxSplit (opset : Int) (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap)
    (deqEnv : OnnxDeqWeightMap) (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 13 then
    throw s!"evalOnnxNode: Split requires opset >= 13, got {opset}"
  if nd.inputs.size != 1 && nd.inputs.size != 2 then
    throw s!"evalOnnxNode: Split expects 1 or 2 inputs, got {nd.inputs.size}"
  if nd.outputs.isEmpty then
    throw "evalOnnxNode: Split expects at least 1 output, got 0"
  let attrs ← parseOnnxSplitAttrs opset nd.attributes.toList
  checkSplitOutputsFresh int64Inits quantInits deqEnv env [] nd.outputs.toList
  let xName := nd.inputs[0]!
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown Split input tensor '{xName}'"
  if (onnxShapeToDims? x.shape).isNone then
    throw s!"evalOnnxNode: Split unsupported input shape {x.shape}"
  let rank := x.shape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: Split axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let k := nd.outputs.size
  if rank == 4 && ax == 0 && k != 1 then
    throw s!"evalOnnxNode: Split cannot split 4D batch axis 0 into {k} outputs"
  let splitVals? : Option (Array Int) ←
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let splitName := nd.inputs[1]!
      let some splitSpec := onnxInt64EnvLookup int64Inits splitName
        | throw s!"evalOnnxNode: Split split input '{splitName}' must be a static INT64 initializer"
      if splitSpec.shape.length != 1 then
        throw s!"evalOnnxNode: Split split initializer '{splitName}' must be 1D, got shape {splitSpec.shape}"
      pure (some splitSpec.values)
    else
      pure none
  let dim := x.shape.getD ax 0
  let sizes ← resolveOnnxSplitSizes opset dim k attrs.numOutputs? splitVals?
  evalOnnxSplitOutputsAux x ax 0 env nd.outputs.toList sizes

/-- Build an `Unsqueeze` output shape of length `rem` by inserting `1` at every index in `axes`
    while preserving the relative order of `inDims`. -/
def insertUnitAxesAux (idx : Nat) (axes : List Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | rem + 1, inDims =>
    if axes.contains idx then
      1 :: insertUnitAxesAux (idx + 1) axes rem inDims
    else
      match inDims with
      | d :: ds => d :: insertUnitAxesAux (idx + 1) axes rem ds
      | [] => []

/-- Resolve and validate the ONNX `Unsqueeze` (opset ≥ 13) output shape from `inShape` and
    signed `INT64` `axesVals`, validating `2 ≤ outRank ≤ 4` and CoreIR shape support for both
    `inShape` and `outShape`. -/
def resolveOnnxUnsqueezeShape (inShape : List Nat) (axesVals : Array Int) :
    Except String (List Nat) := do
  if (onnxShapeToDims? inShape).isNone then
    throw s!"Unsqueeze: unsupported input shape {inShape}"
  if axesVals.isEmpty then
    throw "Unsqueeze: axes must be non-empty"
  let outRank := inShape.length + axesVals.size
  if outRank < 2 || outRank > 4 then
    throw s!"Unsqueeze: output rank {outRank} out of supported range [2, 4]"
  let sortedAxes ← normalizeSortUniqueAxesAux "Unsqueeze" outRank [] axesVals.toList
  let outShape := insertUnitAxesAux 0 sortedAxes outRank inShape
  if (onnxShapeToDims? outShape).isNone then
    throw s!"Unsqueeze: unsupported output shape {outShape}"
  pure outShape

/-- Evaluate one ONNX `Unsqueeze` node (opset ≥ 13, 2 inputs `[X, axes]`, 0 attributes,
    1 output `[Y]`) via exact bit-preserving `Vane.IR.evalReshape`. -/
def evalOnnxUnsqueeze (opset : Int) (int64Inits : OnnxInt64InitMap) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 13 then
    throw s!"evalOnnxNode: Unsqueeze requires opset >= 13, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Unsqueeze expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Unsqueeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let axesName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Unsqueeze output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown Unsqueeze input tensor '{dataName}'"
  let some axesSpec := onnxInt64EnvLookup int64Inits axesName
    | throw s!"evalOnnxNode: Unsqueeze axes input '{axesName}' must be a static INT64 initializer"
  if axesSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Unsqueeze axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
  let outShape ← resolveOnnxUnsqueezeShape x.shape axesSpec.values
  match evalReshape outShape.toArray x with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Unsqueeze evaluation failed for {x.shape} -> {outShape}"

/-- Resolve and validate the ONNX `Squeeze` (opset ≥ 13) output shape from `inShape` and
    optional signed `INT64` `axesVals?`, validating `2 ≤ outRank ≤ 4` and CoreIR shape support
    for both `inShape` and `outShape`. -/
def resolveOnnxSqueezeShape (inShape : List Nat) (axesVals? : Option (Array Int)) :
    Except String (List Nat) := do
  if (onnxShapeToDims? inShape).isNone then
    throw s!"Squeeze: unsupported input shape {inShape}"
  let outShape ←
    match axesVals? with
    | some axesVals =>
      if axesVals.isEmpty then
        throw "Squeeze: axes must be non-empty"
      let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
      if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
        throw s!"Squeeze: cannot squeeze non-unit axis in shape {inShape} with axes {sortedAxes}"
      pure (dropAxesFromShapeAux 0 sortedAxes inShape)
    | none =>
      pure (inShape.filter (· != 1))
  if outShape.length < 2 || outShape.length > 4 then
    throw s!"Squeeze: output rank {outShape.length} out of supported range [2, 4] for shape {outShape}"
  if (onnxShapeToDims? outShape).isNone then
    throw s!"Squeeze: unsupported output shape {outShape}"
  pure outShape

/-- Evaluate one ONNX `Squeeze` node (opset ≥ 13, 1 input `[X]` or 2 inputs `[X, axes]`,
    0 attributes, 1 output `[Y]`) via exact bit-preserving `Vane.IR.evalReshape`. -/
def evalOnnxSqueeze (opset : Int) (int64Inits : OnnxInt64InitMap) (env : OnnxValEnv)
    (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 13 then
    throw s!"evalOnnxNode: Squeeze requires opset >= 13, got {opset}"
  if (nd.inputs.size != 1 && nd.inputs.size != 2) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Squeeze expects 1 or 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Squeeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Squeeze output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown Squeeze input tensor '{dataName}'"
  let axesVals? : Option (Array Int) ←
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let axesName := nd.inputs[1]!
      let some axesSpec := onnxInt64EnvLookup int64Inits axesName
        | throw s!"evalOnnxNode: Squeeze axes input '{axesName}' must be a static INT64 initializer"
      if axesSpec.shape.length != 1 then
        throw s!"evalOnnxNode: Squeeze axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
      pure (some axesSpec.values)
    else
      pure none
  let outShape ← resolveOnnxSqueezeShape x.shape axesVals?
  match evalReshape outShape.toArray x with
  | some y => pure ((outName, y) :: env)
  | none => throw s!"evalOnnxNode: Squeeze evaluation failed for {x.shape} -> {outShape}"

/-- Parsed attributes for an ONNX `Pad` node (opset ≥ 11, constant mode). -/
structure OnnxPadAttrs where
  mode : String := "constant"
  hasMode : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `Pad` attributes (optional STRING `mode` defaulting to `"constant"`).
    Rejects non-`"constant"` modes, invalid UTF-8, duplicate, wrong-typed, or unknown attributes. -/
def parseOnnxPadAttrsAux (acc : OnnxPadAttrs) :
    List OnnxAttribute → Except String OnnxPadAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "mode" =>
      if acc.hasMode then .error "Pad: duplicate 'mode' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Pad: 'mode' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Pad: 'mode' is not valid UTF-8"
        | some s =>
          if s != "constant" then
            .error s!"Pad: unsupported mode '{s}' (only 'constant' supported)"
          else
            parseOnnxPadAttrsAux { acc with mode := s, hasMode := true } rest
    | other =>
      .error s!"Pad: unsupported attribute '{other}'"

/-- Parse ONNX `Pad` attributes into a validated `OnnxPadAttrs`. -/
def parseOnnxPadAttrs (attrs : List OnnxAttribute) : Except String OnnxPadAttrs :=
  parseOnnxPadAttrsAux {} attrs

/-- Validate that every explicit `pads` entry is non-negative and convert to `Nat`. -/
def parseNonNegPadList : List Int → Except String (List Nat)
  | [] => .ok []
  | v :: rest =>
    if v < 0 then
      .error s!"Pad: negative pad value {v} is unsupported"
    else do
      let tail ← parseNonNegPadList rest
      pure (v.toNat :: tail)

/-- Construct a constant-filled FP16 `TensorVal UInt16` of shape `sh` filled with `fillWord`. -/
def mkConstFp16TensorVal (sh : List Nat) (fillWord : UInt16) : TensorVal UInt16 :=
  { shape := sh, data := fun _ => fillWord }

/-- Evaluate one ONNX `Pad` node (opset ≥ 11, constant mode, 2 or 3 inputs
    `[data, pads, constant_value?]`, 1 output `[output]`) over 4D `[1, C, H, W]` or 3D
    `[1, C, T]` inputs via exact bit-preserving `Vane.IR.evalConcat` along C, H, and W axes
    (with identity fast-path for all-zero pads, zero-copy 3D↔4D lift/unlift, non-NaN
    canonical-zero `constant_value`, and 32-element W-axis DMA alignment). -/
def evalOnnxPad (opset : Int) (fp16Inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if opset < 11 then
    throw s!"evalOnnxNode: Pad requires opset >= 11, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Pad expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let _ ← parseOnnxPadAttrs nd.attributes.toList
  let dataName := nd.inputs[0]!
  let padsName := nd.inputs[1]!
  let constValName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: Pad output name is empty"
  if (onnxValEnvLookup env outName).isSome || (onnxInt64EnvLookup int64Inits outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env dataName
    | throw s!"evalOnnxNode: unknown Pad data tensor '{dataName}'"
  let some padsSpec := onnxInt64EnvLookup int64Inits padsName
    | throw s!"evalOnnxNode: Pad pads input '{padsName}' must be a static INT64 initializer"
  if padsSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Pad pads initializer '{padsName}' must be 1D, got shape {padsSpec.shape}"
  let (is3D, c, h, w) ←
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"evalOnnxNode: Pad 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, h, w)
    | [1, c, t] =>
      if c == 0 || t == 0 || c > 65535 || t > 65535 then
        throw s!"evalOnnxNode: Pad 3D input dims out of range [1, {c}, {t}]"
      pure (true, c, 1, t)
    | other =>
      throw s!"evalOnnxNode: Pad expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"
  let padsNat ← parseNonNegPadList padsSpec.values.toList
  let (pC0, pH0, pW0, pC1, pH1, pW1) ←
    if is3D then
      match padsNat with
      | [pN0, pC0, pT0, pN1, pC1, pT1] =>
        if pN0 != 0 || pN1 != 0 then
          throw s!"evalOnnxNode: Pad batch pads must be 0, got [{pN0}, {pN1}]"
        pure (pC0, 0, pT0, pC1, 0, pT1)
      | _ =>
        throw s!"evalOnnxNode: Pad 3D pads initializer '{padsName}' must have length 6, got {padsNat.length}"
    else
      match padsNat with
      | [pN0, pC0, pH0, pW0, pN1, pC1, pH1, pW1] =>
        if pN0 != 0 || pN1 != 0 then
          throw s!"evalOnnxNode: Pad batch pads must be 0, got [{pN0}, {pN1}]"
        pure (pC0, pH0, pW0, pC1, pH1, pW1)
      | _ =>
        throw s!"evalOnnxNode: Pad 4D pads initializer '{padsName}' must have length 8, got {padsNat.length}"
  let fillWord : UInt16 ←
    match constValName? with
    | none => pure 0x0000
    | some cvName =>
      if (onnxFp16InitLookup fp16Inits cvName).isNone then
        throw s!"evalOnnxNode: Pad constant_value '{cvName}' must be a static FP16 initializer"
      let some cv := onnxValEnvLookup env cvName
        | throw s!"evalOnnxNode: unknown Pad constant_value tensor '{cvName}'"
      match hCv : cv.shape with
      | [] =>
        let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
        if isF16NaN raw then
          throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
        pure (canonicalZeroF16 raw)
      | [1] =>
        let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
        if isF16NaN raw then
          throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
        pure (canonicalZeroF16 raw)
      | other =>
        throw s!"evalOnnxNode: Pad constant_value must be scalar ([] or [1]), got shape {other}"
  let cOut := c + pC0 + pC1
  let hOut := h + pH0 + pH1
  let wOut := w + pW0 + pW1
  if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
    throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
  if pW0 > 0 && pW0 % 32 != 0 then
    throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
  if pW1 > 0 && (pW0 + w) % 32 != 0 then
    throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
  if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
    pure ((outName, x) :: env)
  else
    let x4 ←
      if is3D then
        match evalReshape #[1, c, 1, w] x with
        | some t4 => pure t4
        | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]"
      else
        pure x
    let curC ←
      if pC0 > 0 || pC1 > 0 then
        let cChunks : List (TensorVal UInt16) :=
          (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++
          [x4] ++
          (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
        match evalConcat 1 cChunks with
        | some next => pure next
        | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
      else
        pure x4
    let curH ←
      if pH0 > 0 || pH1 > 0 then
        let hChunks : List (TensorVal UInt16) :=
          (if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++
          [curC] ++
          (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])
        match evalConcat 2 hChunks with
        | some next => pure next
        | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
      else
        pure curC
    let curW ←
      if pW0 > 0 || pW1 > 0 then
        let wChunks : List (TensorVal UInt16) :=
          (if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++
          [curH] ++
          (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])
        match evalConcat 3 wChunks with
        | some next => pure next
        | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
      else
        pure curH
    let y ←
      if is3D then
        match evalReshape #[1, cOut, wOut] curW with
        | some y3 => pure y3
        | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]"
      else
        pure curW
    pure ((outName, y) :: env)

-- ============================================================================
-- 10. Unified ONNX Node, Graph & Byte-Level Evaluator (`evalOnnxNode`,
--     `evalOnnxNodes`, `evalOnnxGraph`, `evalOnnxBytes`)
-- ============================================================================

/-- Evaluate a single ONNX graph node under Vane's unified ANE-exact FP16, quantized, and
    palettized semantics. Enforces ONNX default domain (`""` / `"ai.onnx"`) and SSA disjointness
    against `int64Inits`, `quantInits`, and `deqEnv` once at entry. -/
def evalOnnxNode (opset : Int) (fp16Inits : List OnnxInitSpec)
    (quantInits : OnnxQuantInitMap) (int64Inits : OnnxInt64InitMap)
    (deqEnv : OnnxDeqWeightMap) (env : OnnxValEnv) (nd : OnnxNode) :
    Except String (OnnxValEnv × OnnxInt64InitMap × OnnxDeqWeightMap) := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"evalOnnxNode: unsupported ONNX domain '{nd.domain}'"
  checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList
  checkOutputsDisjointFromQuant quantInits nd.outputs.toList
  checkOutputsDisjointFromDeq deqEnv nd.outputs.toList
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
    pure ((outName, y) :: env, int64Inits, deqEnv)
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
      pure ((outName, y) :: env, int64Inits, deqEnv)
    | _, _ =>
      throw s!"evalOnnxNode: Clip min/max must be rank-0 FP16 scalars, got {minTv.shape} and {maxTv.shape}"
  | "Sub" =>
    let env' ← evalOnnxPeBinary "Sub" .sub env nd
    pure (env', int64Inits, deqEnv)
  | "Add" =>
    let env' ← evalOnnxPeBinary "Add" .add env nd
    pure (env', int64Inits, deqEnv)
  | "Mul" =>
    let env' ← evalOnnxPeBinary "Mul" .mul env nd
    pure (env', int64Inits, deqEnv)
  | "Div" =>
    let env' ← evalOnnxPeBinary "Div" .div env nd
    pure (env', int64Inits, deqEnv)
  | "Sigmoid" =>
    let env' ← evalOnnxSigmoid env nd
    pure (env', int64Inits, deqEnv)
  | "Tanh" =>
    let env' ← evalOnnxTanh opset env nd
    pure (env', int64Inits, deqEnv)
  | "HardSigmoid" =>
    let env' ← evalOnnxHardSigmoid env nd
    pure (env', int64Inits, deqEnv)
  | "HardSwish" =>
    let env' ← evalOnnxHardSwish env nd
    pure (env', int64Inits, deqEnv)
  | "Gelu" =>
    let env' ← evalOnnxGelu opset env nd
    pure (env', int64Inits, deqEnv)
  | "Reciprocal" =>
    let env' ← evalOnnxReciprocal env nd
    pure (env', int64Inits, deqEnv)
  | "Sqrt" =>
    let env' ← evalOnnxSqrt env nd
    pure (env', int64Inits, deqEnv)
  | "Neg" =>
    let env' ← evalOnnxNeg opset env nd
    pure (env', int64Inits, deqEnv)
  | "DequantizeLinear" =>
    let deqEnv' ← evalOnnxDequantizeLinear opset fp16Inits quantInits env deqEnv nd
    pure (env, int64Inits, deqEnv')
  | "Cast" =>
    let int64Inits' ← evalOnnxCastQuantToInt64 opset int64Inits quantInits env deqEnv nd
    pure (env, int64Inits', deqEnv)
  | "Gather" =>
    let deqEnv' ← evalOnnxGatherPal fp16Inits int64Inits quantInits env deqEnv nd
    pure (env, int64Inits, deqEnv')
  | "Conv" =>
    let is3D :=
      if nd.inputs.size >= 1 then
        match onnxValEnvLookup env nd.inputs[0]! with
        | some x => x.shape.length == 3
        | none => false
      else false
    if is3D then
      if nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome then
        let env' ← evalOnnxConvQuant1D fp16Inits env deqEnv nd
        pure (env', int64Inits, deqEnv)
      else
        let env' ← evalOnnxConv1D fp16Inits env nd
        pure (env', int64Inits, deqEnv)
    else if nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome then
      let env' ← evalOnnxConvQuant fp16Inits env deqEnv nd
      pure (env', int64Inits, deqEnv)
    else
      let env' ← evalOnnxConv2D env nd
      pure (env', int64Inits, deqEnv)
  | "Gemm" =>
    if nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome then
      let env' ← evalOnnxGemmQuant fp16Inits env deqEnv nd
      pure (env', int64Inits, deqEnv)
    else
      let env' ← evalOnnxGemm env nd
      pure (env', int64Inits, deqEnv)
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
      | some [y] => pure ((outName, y) :: env, int64Inits, deqEnv)
      | _ => throw s!"evalOnnxNode: GlobalAveragePool evaluation failed for shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: GlobalAveragePool expects 4D [1, C, H, W] input, got {x.shape}"
  | "ReduceMean" =>
    let env' ← evalOnnxReduceMean opset int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "Softmax" =>
    let env' ← evalOnnxSoftmax opset env nd
    pure (env', int64Inits, deqEnv)
  | "LayerNormalization" =>
    let env' ← evalOnnxLayerNorm opset env nd
    pure (env', int64Inits, deqEnv)
  | "RMSNormalization" =>
    let env' ← evalOnnxRmsNorm opset env nd
    pure (env', int64Inits, deqEnv)
  | "GroupNormalization" =>
    let env' ← evalOnnxGroupNorm opset fp16Inits env nd
    pure (env', int64Inits, deqEnv)
  | "BatchNormalization" =>
    let env' ← evalOnnxBatchNorm opset fp16Inits env nd
    pure (env', int64Inits, deqEnv)
  | "MaxPool" =>
    let env' ← evalOnnxPool "MaxPool" .max env nd
    pure (env', int64Inits, deqEnv)
  | "AveragePool" =>
    let env' ← evalOnnxPool "AveragePool" .avg env nd
    pure (env', int64Inits, deqEnv)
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
      | some y => pure ((outName, y) :: env, int64Inits, deqEnv)
      | none => throw s!"evalOnnxNode: Flatten evaluation failed for shape {x.shape}"
    | _ =>
      throw s!"evalOnnxNode: Flatten expects 4D [1, C, 1, 1] input, got {x.shape}"
  | "Concat" =>
    let env' ← evalOnnxConcat env nd
    pure (env', int64Inits, deqEnv)
  | "Reshape" =>
    let env' ← evalOnnxReshape opset int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "Transpose" =>
    let env' ← evalOnnxTranspose env nd
    pure (env', int64Inits, deqEnv)
  | "Slice" =>
    let env' ← evalOnnxSlice opset int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "Split" =>
    let env' ← evalOnnxSplit opset int64Inits quantInits deqEnv env nd
    pure (env', int64Inits, deqEnv)
  | "Unsqueeze" =>
    let env' ← evalOnnxUnsqueeze opset int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "Squeeze" =>
    let env' ← evalOnnxSqueeze opset int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "Pad" =>
    let env' ← evalOnnxPad opset fp16Inits int64Inits env nd
    pure (env', int64Inits, deqEnv)
  | "MatMul" =>
    let env' ← evalOnnxMatMul env nd
    pure (env', int64Inits, deqEnv)
  | other =>
    throw s!"evalOnnxNode: unsupported ONNX op '{other}'"

/-- Evaluate a topological list of ONNX nodes sequentially under `evalOnnxNode`. -/
def evalOnnxNodes (opset : Int) (fp16Inits : List OnnxInitSpec)
    (quantInits : OnnxQuantInitMap) (int64Inits : OnnxInt64InitMap)
    (deqEnv : OnnxDeqWeightMap) (env : OnnxValEnv) :
    List OnnxNode → Except String (OnnxValEnv × OnnxInt64InitMap × OnnxDeqWeightMap)
  | [] => .ok (env, int64Inits, deqEnv)
  | nd :: rest => do
    let (env', int64Inits', deqEnv') ←
      evalOnnxNode opset fp16Inits quantInits int64Inits deqEnv env nd
    evalOnnxNodes opset fp16Inits quantInits int64Inits' deqEnv' env' rest

-- ============================================================================
-- 11. Extended Spec Operators (`Constant`, `Shape`, `Identity`, Extended `Cast`,
--     Static `INT64` Shape-Graph Ops, `Erf`, `Pow`, `Expand`, Activation `Gather`,
--     Power-of-Two Patchify 2D `Conv`, and Arbitrary-Rank View Intermediates)
-- ============================================================================

/-- Encode an array of FP16 words into little-endian raw bytes. -/
def f16WordsToBytesAux (words : Array UInt16) (idx rem : Nat) (acc : ByteArray) : ByteArray :=
  match rem with
  | 0 => acc
  | k + 1 =>
    let w := words.getD idx 0
    let lo : UInt8 := (w &&& 0xff).toUInt8
    let hi : UInt8 := ((w >>> 8) &&& 0xff).toUInt8
    f16WordsToBytesAux words (idx + 1) k ((acc.push lo).push hi)

/-- Encode `words` as little-endian raw FP16 bytes. -/
def f16WordsToBytes (words : Array UInt16) : ByteArray :=
  f16WordsToBytesAux words 0 words.size ByteArray.empty

/-- Unified SSA evaluation state for the extended whole-graph ONNX specification evaluator. -/
structure OnnxEvalState where
  fp16Inits : List OnnxInitSpec
  quantInits : OnnxQuantInitMap
  int64Inits : OnnxInt64InitMap
  f32Inits : OnnxF32InitMap
  deqEnv : OnnxDeqWeightMap
  env : OnnxValEnv

/-- Return `true` iff `name` is already bound in any value namespace of `st`. -/
def isNameBoundInState (st : OnnxEvalState) (name : String) : Bool :=
  (onnxValEnvLookup st.env name).isSome ||
  (onnxInt64EnvLookup st.int64Inits name).isSome ||
  (onnxQuantInitLookup st.quantInits name).isSome ||
  (onnxF32EnvLookup st.f32Inits name).isSome ||
  (onnxDeqWeightLookup st.deqEnv name).isSome

/-- Verify every output name in `outs` is non-empty, pairwise distinct, and fresh in `st`. -/
def checkOutputsFreshInState (st : OnnxEvalState) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "evalOnnxNode: output name is empty"
    else if seen.contains name || isNameBoundInState st name then
      .error s!"evalOnnxNode: duplicate SSA tensor name '{name}'"
    else
      checkOutputsFreshInState st (name :: seen) rest

/-- Optionally register a static FP16 tensor into `fp16Inits` when it has rank `0..4` and strictly
    positive dimensions, enabling downstream static-parameter ops (`Conv1D`, `BatchNormalization`,
    `GroupNormalization`, `Pad`, `DequantizeLinear`, palettized `Gather`). -/
def maybeRegisterFp16Init (name : String) (shape : List Nat) (words : Array UInt16)
    (fp16Inits : List OnnxInitSpec) : List OnnxInitSpec :=
  if shape.length <= 4 then
    if hPos : shape.all (· > 0) = true then
      let bytes := f16WordsToBytes words
      if hSz : bytes.size = 2 * shapeProd shape then
        { name := name, shape := shape, fp16Bytes := bytes, posDims := hPos, bytesSize := hSz } :: fp16Inits
      else
        fp16Inits
    else
      fp16Inits
  else
    fp16Inits

/-- Evaluate one ONNX `Constant` node (opset ≥ 9 `value` TensorProto; opset ≥ 12 `value_int`,
    `value_ints`, `value_float`, `value_floats`). Rejects `sparse_value`, `value_string`,
    `value_strings`, missing/multiple/unknown attributes, and unsupported tensor data types. -/
def evalOnnxConstant (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if !nd.inputs.isEmpty || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Constant expects 0 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if nd.attributes.size != 1 then
    throw s!"evalOnnxNode: Constant expects exactly 1 attribute, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  let a := nd.attributes[0]!
  match a.name with
  | "value" =>
    if opset < 9 then
      throw s!"evalOnnxNode: Constant 'value' requires opset >= 9, got {opset}"
    if a.attrType != 0 && a.attrType != 4 then
      throw "evalOnnxNode: Constant 'value' must have TENSOR type"
    let some t := a.t
      | throw "evalOnnxNode: Constant 'value' attribute is missing tensor payload"
    let tNamed : OnnxTensor := { t with name := outName }
    if t.dataType == onnxFloat16 then
      let spec ← parseOnnxInitSpec tNamed
      let words := f16BytesToWords spec.fp16Bytes
      let tv : TensorVal UInt16 := {
        shape := spec.shape
        data := fun idx => words.getD idx.val 0x0000
      }
      pure { st with env := (outName, tv) :: st.env, fp16Inits := spec :: st.fp16Inits }
    else if t.dataType == onnxInt64 then
      let spec ← parseOnnxInt64InitSpec tNamed
      pure { st with int64Inits := (outName, spec) :: st.int64Inits }
    else if t.dataType == onnxFloat32 then
      let spec ← parseOnnxF32InitSpec tNamed
      pure { st with f32Inits := (outName, spec) :: st.f32Inits }
    else if isOnnxQuantDataType t.dataType then
      let spec ← parseOnnxQuantInitSpec tNamed
      pure { st with quantInits := (outName, spec) :: st.quantInits }
    else
      throw s!"evalOnnxNode: Constant 'value' has unsupported data_type {t.dataType}"
  | "value_int" =>
    if opset < 12 then
      throw s!"evalOnnxNode: Constant 'value_int' requires opset >= 12, got {opset}"
    if a.attrType != 0 && a.attrType != 2 then
      throw "evalOnnxNode: Constant 'value_int' must have INT type"
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := []
      values := #[a.i]
      valuesSize := rfl
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  | "value_ints" =>
    if opset < 12 then
      throw s!"evalOnnxNode: Constant 'value_ints' requires opset >= 12, got {opset}"
    if a.attrType != 0 && a.attrType != 7 then
      throw "evalOnnxNode: Constant 'value_ints' must have INTS type"
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := [a.ints.size]
      values := a.ints
      valuesSize := by simp [shapeProd]
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  | "value_float" =>
    if opset < 12 then
      throw s!"evalOnnxNode: Constant 'value_float' requires opset >= 12, got {opset}"
    if a.attrType != 0 && a.attrType != 1 then
      throw "evalOnnxNode: Constant 'value_float' must have FLOAT type"
    let spec : OnnxF32InitSpec := {
      name := outName
      shape := []
      bits := #[a.fBits]
      bitsSize := rfl
    }
    pure { st with f32Inits := (outName, spec) :: st.f32Inits }
  | "value_floats" =>
    if opset < 12 then
      throw s!"evalOnnxNode: Constant 'value_floats' requires opset >= 12, got {opset}"
    if a.attrType != 0 && a.attrType != 6 then
      throw "evalOnnxNode: Constant 'value_floats' must have FLOATS type"
    if a.floatsBits.isEmpty then
      throw "evalOnnxNode: Constant 'value_floats' must be non-empty"
    let spec : OnnxF32InitSpec := {
      name := outName
      shape := [a.floatsBits.size]
      bits := a.floatsBits
      bitsSize := by simp [shapeProd]
    }
    pure { st with f32Inits := (outName, spec) :: st.f32Inits }
  | other =>
    throw s!"evalOnnxNode: Constant unsupported attribute '{other}'"

/-- Parsed attributes for an ONNX `Shape` node (opset ≥ 1; optional `start`/`end` in opset ≥ 15). -/
structure OnnxShapeAttrs where
  start? : Option Int := none
  end? : Option Int := none
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `Shape` attributes (`start` / `end` allowed only for `opset >= 15`). -/
def parseOnnxShapeAttrsAux (opset : Int) (acc : OnnxShapeAttrs) :
    List OnnxAttribute → Except String OnnxShapeAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "start" =>
      if opset < 15 then
        .error s!"Shape: 'start' attribute requires opset >= 15, got {opset}"
      else if acc.start?.isSome then
        .error "Shape: duplicate 'start' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Shape: 'start' must have INT type"
      else
        parseOnnxShapeAttrsAux opset { acc with start? := some a.i } rest
    | "end" =>
      if opset < 15 then
        .error s!"Shape: 'end' attribute requires opset >= 15, got {opset}"
      else if acc.end?.isSome then
        .error "Shape: duplicate 'end' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Shape: 'end' must have INT type"
      else
        parseOnnxShapeAttrsAux opset { acc with end? := some a.i } rest
    | other =>
      .error s!"Shape: unsupported attribute '{other}'"

/-- Look up the static logical shape of tensor `name` in whichever namespace of `st` holds it. -/
def lookupShapeInState (st : OnnxEvalState) (name : String) : Option (List Nat) :=
  match onnxValEnvLookup st.env name with
  | some tv => some tv.shape
  | none =>
    match onnxInt64EnvLookup st.int64Inits name with
    | some s => some s.shape
    | none =>
      match onnxQuantInitLookup st.quantInits name with
      | some q => some q.shape
      | none =>
        match onnxF32EnvLookup st.f32Inits name with
        | some f => some f.shape
        | none =>
          match onnxDeqWeightLookup st.deqEnv name with
          | some d => some d.shape
          | none => none

/-- Evaluate one ONNX `Shape` node (opset ≥ 1; opset ≥ 15 optional `start`/`end` attributes),
    producing a 1D `INT64` tensor in `st.int64Inits`. -/
def evalOnnxShape (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Shape expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxShapeAttrsAux opset {} nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some inShape := lookupShapeInState st inName
    | throw s!"evalOnnxNode: unknown Shape input tensor '{inName}'"
  let r : Int := (inShape.length : Int)
  let sRaw := attrs.start?.getD 0
  let sNorm := if sRaw < 0 then sRaw + r else sRaw
  let startIdx := (clampSliceBound sNorm r).toNat
  let eRaw := attrs.end?.getD r
  let eNorm := if eRaw < 0 then eRaw + r else eRaw
  let endIdx := (clampSliceBound eNorm r).toNat
  let sliced : List Nat :=
    if endIdx <= startIdx then []
    else (inShape.drop startIdx).take (endIdx - startIdx)
  let vals : Array Int := (sliced.map Int.ofNat).toArray
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := [vals.size]
    values := vals
    valuesSize := by simp [shapeProd]
  }
  pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Evaluate one ONNX `Identity` node (opset ≥ 1), passing through whichever namespace holds
    input 0 (`env`, `int64Inits`, `quantInits`, `f32Inits`, or `deqEnv`). -/
def evalOnnxIdentity (st : OnnxEvalState) (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Identity expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Identity expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if let some tv := onnxValEnvLookup st.env inName then
    let fp16Inits' :=
      match onnxFp16InitLookup st.fp16Inits inName with
      | some sp => { sp with name := outName } :: st.fp16Inits
      | none => st.fp16Inits
    pure { st with env := (outName, tv) :: st.env, fp16Inits := fp16Inits' }
  else if let some s := onnxInt64EnvLookup st.int64Inits inName then
    pure { st with int64Inits := (outName, { s with name := outName }) :: st.int64Inits }
  else if let some q := onnxQuantInitLookup st.quantInits inName then
    pure { st with quantInits := (outName, { q with name := outName }) :: st.quantInits }
  else if let some f := onnxF32EnvLookup st.f32Inits inName then
    pure { st with f32Inits := (outName, { f with name := outName }) :: st.f32Inits }
  else if let some d := onnxDeqWeightLookup st.deqEnv inName then
    pure { st with deqEnv := (outName, d) :: st.deqEnv }
  else
    throw s!"evalOnnxNode: unknown Identity input tensor '{inName}'"

/-- Parse and validate ONNX `Cast` attributes (`to` INT required; optional `saturate ∈ {0, 1}`
    allowed only when `opset >= 19`), returning the target `TensorProto.DataType`. -/
def parseOnnxCastTargetAttrAux (opset : Int) (to? : Option Int) (seenSat : Bool) :
    List OnnxAttribute → Except String Int
  | [] =>
    match to? with
    | some t => .ok t
    | none => .error "Cast: missing required 'to' attribute"
  | a :: rest =>
    match a.name with
    | "to" =>
      if to?.isSome then
        .error "Cast: duplicate 'to' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Cast: 'to' must have INT type"
      else
        parseOnnxCastTargetAttrAux opset (some a.i) seenSat rest
    | "saturate" =>
      if opset < 19 then
        .error s!"Cast: 'saturate' attribute requires opset >= 19, got {opset}"
      else if seenSat then
        .error "Cast: duplicate 'saturate' attribute"
      else if a.attrType != 0 && a.attrType != 2 then
        .error "Cast: 'saturate' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"Cast: unsupported saturate={a.i} (expected 0 or 1)"
      else
        parseOnnxCastTargetAttrAux opset to? true rest
    | other =>
      .error s!"Cast: unsupported attribute '{other}'"

/-- Evaluate one ONNX `Cast` node (opset ≥ 6), preserving `UINT8`/`UINT4 → INT64`
    (`evalOnnxCastQuantToInt64`) and adding `INT64 → INT64` no-op, `FP16 → FP16` no-op, and
    exact zero-`Float` IEEE-754 RNE `FLOAT32 → FP16` (`f32BitsToF16`). -/
def evalOnnxCastExtended (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: Cast requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Cast expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let toType ← parseOnnxCastTargetAttrAux opset none false nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if toType == (onnxInt64 : Int) then
    if (onnxQuantInitLookup st.quantInits inName).isSome then
      let int64Inits' ← evalOnnxCastQuantToInt64 opset st.int64Inits st.quantInits st.env st.deqEnv nd
      pure { st with int64Inits := int64Inits' }
    else if let some s := onnxInt64EnvLookup st.int64Inits inName then
      pure { st with int64Inits := (outName, { s with name := outName }) :: st.int64Inits }
    else
      throw s!"evalOnnxNode: Cast to INT64 expects UINT8, UINT4, or INT64 input '{inName}'"
  else if toType == (onnxFloat16 : Int) then
    if let some tv := onnxValEnvLookup st.env inName then
      let fp16Inits' :=
        match onnxFp16InitLookup st.fp16Inits inName with
        | some sp => { sp with name := outName } :: st.fp16Inits
        | none => st.fp16Inits
      pure { st with env := (outName, tv) :: st.env, fp16Inits := fp16Inits' }
    else if let some fSpec := onnxF32EnvLookup st.f32Inits inName then
      if !fSpec.shape.all (· > 0) then
        throw s!"evalOnnxNode: Cast FLOAT32->FLOAT16 requires positive dims, got {fSpec.shape}"
      let words := fSpec.bits.map f32BitsToF16
      let tv : TensorVal UInt16 := {
        shape := fSpec.shape
        data := fun idx => words.getD idx.val 0x0000
      }
      let fp16Inits' := maybeRegisterFp16Init outName fSpec.shape words st.fp16Inits
      pure { st with env := (outName, tv) :: st.env, fp16Inits := fp16Inits' }
    else
      throw s!"evalOnnxNode: Cast to FLOAT16 expects FLOAT32 or FLOAT16 input '{inName}'"
  else
    throw s!"evalOnnxNode: Cast unsupported target dtype to={toType} (only INT64=7 and FLOAT16=10 supported)"

/-- NumPy / ONNX right-aligned broadcast shape inference allowing non-negative (including 0) dims
    for static `INT64` shape tensors. -/
def onnxBroadcastShapeNonNegAux : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs =>
    let d? :=
      if a == b then some a
      else if a == 1 then some b
      else if b == 1 then some a
      else none
    match d?, onnxBroadcastShapeNonNegAux as bs with
    | some d, some rest => some (d :: rest)
    | _, _ => none
  | _, _ => none

/-- Compute right-aligned broadcast shape for two non-negative shapes. -/
def onnxBroadcastShapeNonNeg? (a b : List Nat) : Option (List Nat) :=
  let rank := max a.length b.length
  let a' := List.replicate (rank - a.length) 1 ++ a
  let b' := List.replicate (rank - b.length) 1 ++ b
  onnxBroadcastShapeNonNegAux a' b'

/-- Map output coordinates `outCoords` (of length `outRank`) to right-aligned input coordinates
    for `inShape` (`inShape.length ≤ outRank`), clamping broadcast unit axes to `0`. -/
def broadcastInCoords (inShape : List Nat) (outRank : Nat) (outCoords : List Nat) : List Nat :=
  let off := outRank - inShape.length
  (List.range inShape.length).map fun i =>
    if inShape.getD i 0 == 1 then 0 else outCoords.getD (off + i) 0

/-- Validate every signed index in `vals` against axis dimension `axDim` (allowing negative
    indices `v ∈ [-axDim, axDim - 1]`) and return normalized `Nat` indices. -/
def normalizeGatherIndicesAux (axDim : Nat) : List Int → Except String (List Nat)
  | [] => .ok []
  | v :: rest =>
    let d : Int := (axDim : Int)
    let vn := if v < 0 then v + d else v
    if vn < 0 || vn >= d then
      .error s!"Gather: index {v} out of range for axis dimension {axDim}"
    else do
      let tail ← normalizeGatherIndicesAux axDim rest
      pure (vn.toNat :: tail)

/-- Evaluate static `INT64` `Gather` (opset ≥ 1): arbitrary rank `≥ 1` `INT64` data and
    arbitrary-rank `INT64` indices with optional `axis` (default `0`). -/
def evalOnnxInt64Gather (st : OnnxEvalState) (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxGatherAxisAux false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName
    | throw s!"evalOnnxNode: unknown INT64 Gather data tensor '{dataName}'"
  let some idxSpec := onnxInt64EnvLookup st.int64Inits idxName
    | throw s!"evalOnnxNode: INT64 Gather indices '{idxName}' must be a static INT64 tensor"
  let rank := dataSpec.shape.length
  if rank == 0 then
    throw "evalOnnxNode: Gather does not support rank-0 data tensor"
  let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: Gather axis={rawAxis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let axDim := dataSpec.shape.getD ax 0
  let normIdxList ← normalizeGatherIndicesAux axDim idxSpec.values.toList
  let normIdx := normIdxList.toArray
  let preShape := dataSpec.shape.take ax
  let postShape := dataSpec.shape.drop (ax + 1)
  let outShape := preShape ++ idxSpec.shape ++ postShape
  let idxSize := shapeProd idxSpec.shape
  let postSize := shapeProd postShape
  let axPostSize := axDim * postSize
  let outVals : Array Int :=
    Array.ofFn (n := shapeProd outShape) fun outIdx =>
      if postSize == 0 || idxSize == 0 then 0
      else
        let postIdx := outIdx.val % postSize
        let rem1 := outIdx.val / postSize
        let idxFlat := rem1 % idxSize
        let preIdx := rem1 / idxSize
        let sel := normIdx.getD idxFlat 0
        let inFlat := preIdx * axPostSize + sel * postSize + postIdx
        dataSpec.values.getD inFlat 0
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := outShape
    values := outVals
    valuesSize := Array.size_ofFn
  }
  pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Clamp `v` into `[lo, hi]` (for ONNX Slice-10 general positive and negative step bounds). -/
def clampIntBounds (v lo hi : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

/-- Apply ONNX Slice-10 `(axis, start, end, step)` parameters with general non-zero steps
    (positive or negative) onto per-axis `(start, step, outLen)` arrays for static `INT64` tensors. -/
def applyOnnxInt64SliceSpecs (inShape : List Nat)
    (startsArr stepsArr : Array Int) (lensArr : Array Nat) (seenAxes : List Nat) :
    List Int → List Int → List Int → List Int →
      Except String (Array Int × Array Int × Array Nat)
  | [], [], [], [] => .ok (startsArr, stepsArr, lensArr)
  | aRaw :: aRest, sRaw :: sRest, eRaw :: eRest, stepRaw :: stepRest => do
    let rank := inShape.length
    let aNorm := if aRaw < 0 then aRaw + (rank : Int) else aRaw
    if aNorm < 0 || aNorm >= (rank : Int) then
      throw s!"Slice: axis={aRaw} out of range for rank {rank}"
    let ax := aNorm.toNat
    if seenAxes.contains ax then
      throw s!"Slice: duplicate axis {ax}"
    if stepRaw == 0 then
      throw s!"Slice: step=0 on axis {ax} is invalid"
    let d : Int := (inShape.getD ax 0 : Int)
    let s0 := if sRaw < 0 then sRaw + d else sRaw
    let e0 := if eRaw < 0 then eRaw + d else eRaw
    let (sClamped, outLen) :=
      if stepRaw > 0 then
        let s := clampIntBounds s0 0 d
        let e := clampIntBounds e0 0 d
        let len := if e <= s then 0 else ((e - s).toNat + stepRaw.toNat - 1) / stepRaw.toNat
        (s, len)
      else
        let s := clampIntBounds s0 (-1) (d - 1)
        let e := clampIntBounds e0 (-1) (d - 1)
        let stAbs := (-stepRaw).toNat
        let len := if s <= e then 0 else ((s - e).toNat + stAbs - 1) / stAbs
        (s, len)
    applyOnnxInt64SliceSpecs inShape
      (startsArr.set! ax sClamped) (stepsArr.set! ax stepRaw) (lensArr.set! ax outLen)
      (ax :: seenAxes) aRest sRest eRest stepRest
  | _, _, _, _ =>
    .error "Slice: mismatched starts/ends/axes/steps lengths"

/-- Evaluate static `INT64` `Slice` (opset ≥ 10), supporting arbitrary non-zero positive or
    negative steps. -/
def evalOnnxInt64Slice (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 10 then
    throw s!"evalOnnxNode: Slice requires opset >= 10, got {opset}"
  if nd.inputs.size < 3 || nd.inputs.size > 5 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Slice expects 3..5 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Slice (opset >= 10) expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let startsName := nd.inputs[1]!
  let endsName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName
    | throw s!"evalOnnxNode: unknown INT64 Slice data tensor '{dataName}'"
  let starts ← lookupOnnxSliceInt64Param "starts" st.int64Inits startsName
  let ends ← lookupOnnxSliceInt64Param "ends" st.int64Inits endsName
  if starts.size != ends.size then
    throw s!"evalOnnxNode: Slice starts length {starts.size} != ends length {ends.size}"
  let m := starts.size
  let rank := dataSpec.shape.length
  if m > rank then
    throw s!"evalOnnxNode: Slice starts length {m} exceeds input rank {rank}"
  let axes ←
    if nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty then
      let a ← lookupOnnxSliceInt64Param "axes" st.int64Inits nd.inputs[3]!
      if a.size != m then
        throw s!"evalOnnxNode: Slice axes length {a.size} != starts length {m}"
      pure a
    else
      pure ((List.range m).map Int.ofNat).toArray
  let steps ←
    if nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty then
      let s ← lookupOnnxSliceInt64Param "steps" st.int64Inits nd.inputs[4]!
      if s.size != m then
        throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {m}"
      pure s
    else
      pure (Array.replicate m (1 : Int))
  let (stArr, stepArr, lenArr) ←
    applyOnnxInt64SliceSpecs dataSpec.shape
      (Array.replicate rank (0 : Int)) (Array.replicate rank (1 : Int)) dataSpec.shape.toArray []
      axes.toList starts.toList ends.toList steps.toList
  let outShape := lenArr.toList
  let outVals : Array Int :=
    Array.ofFn (n := shapeProd outShape) fun outIdx =>
      let outCoords := unflatten outShape outIdx.val
      let inCoords := (List.range rank).map fun i =>
        let s := stArr.getD i 0
        let stp := stepArr.getD i 1
        let c := outCoords.getD i 0
        (s + (c : Int) * stp).toNat
      dataSpec.values.getD (flatIndex dataSpec.shape inCoords) 0
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := outShape
    values := outVals
    valuesSize := Array.size_ofFn
  }
  pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Parse optional INTS `axes` attribute for opset `< 13` `Unsqueeze` / `Squeeze`. -/
def parseOnnxAxesAttrAux (opName : String) (axes? : Option (Array Int)) :
    List OnnxAttribute → Except String (Option (Array Int))
  | [] => .ok axes?
  | a :: rest =>
    if a.name == "axes" then
      if axes?.isSome then .error s!"{opName}: duplicate 'axes' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error s!"{opName}: 'axes' must have INTS type"
      else parseOnnxAxesAttrAux opName (some a.ints) rest
    else
      .error s!"{opName}: unsupported attribute '{a.name}'"

/-- Resolve `Unsqueeze` `axes` across both opset `< 13` (`axes` attribute) and opset `≥ 13`
    (`axes` 1D `INT64` input). -/
def extractOnnxUnsqueezeAxes (opset : Int) (int64Inits : OnnxInt64InitMap) (nd : OnnxNode) :
    Except String (Array Int) := do
  if opset >= 13 then
    if nd.inputs.size != 2 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Unsqueeze (opset >= 13) expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Unsqueeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
    let axesName := nd.inputs[1]!
    let some axesSpec := onnxInt64EnvLookup int64Inits axesName
      | throw s!"evalOnnxNode: Unsqueeze axes input '{axesName}' must be a static INT64 tensor"
    if axesSpec.shape.length != 1 then
      throw s!"evalOnnxNode: Unsqueeze axes tensor '{axesName}' must be 1D, got shape {axesSpec.shape}"
    pure axesSpec.values
  else
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Unsqueeze (opset < 13) expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    match ← parseOnnxAxesAttrAux "Unsqueeze" none nd.attributes.toList with
    | some ax => pure ax
    | none => throw "evalOnnxNode: Unsqueeze (opset < 13) missing required 'axes' attribute"

/-- Resolve optional `Squeeze` `axes` across both opset `< 13` (optional `axes` attribute) and
    opset `≥ 13` (optional `axes` 1D `INT64` input). -/
def extractOnnxSqueezeAxes (opset : Int) (int64Inits : OnnxInt64InitMap) (nd : OnnxNode) :
    Except String (Option (Array Int)) := do
  if opset >= 13 then
    if (nd.inputs.size != 1 && nd.inputs.size != 2) || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Squeeze (opset >= 13) expects 1 or 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Squeeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let axesName := nd.inputs[1]!
      let some axesSpec := onnxInt64EnvLookup int64Inits axesName
        | throw s!"evalOnnxNode: Squeeze axes input '{axesName}' must be a static INT64 tensor"
      if axesSpec.shape.length != 1 then
        throw s!"evalOnnxNode: Squeeze axes tensor '{axesName}' must be 1D, got shape {axesSpec.shape}"
      pure (some axesSpec.values)
    else
      pure none
  else
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Squeeze (opset < 13) expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    parseOnnxAxesAttrAux "Squeeze" none nd.attributes.toList

/-- Evaluate static `INT64` `Unsqueeze` (opset ≥ 13 `axes` input or opset `< 13` `axes` attr). -/
def evalOnnxInt64Unsqueeze (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  let axesVals ← extractOnnxUnsqueezeAxes opset st.int64Inits nd
  if axesVals.isEmpty then
    throw "evalOnnxNode: Unsqueeze axes must be non-empty"
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName
    | throw s!"evalOnnxNode: unknown INT64 Unsqueeze input '{dataName}'"
  let outRank := dataSpec.shape.length + axesVals.size
  let sortedAxes ← normalizeSortUniqueAxesAux "Unsqueeze" outRank [] axesVals.toList
  let outShape := insertUnitAxesAux 0 sortedAxes outRank dataSpec.shape
  if hSz : dataSpec.values.size = shapeProd outShape then
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := outShape
      values := dataSpec.values
      valuesSize := hSz
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  else
    throw s!"evalOnnxNode: INT64 Unsqueeze element count mismatch {dataSpec.shape} -> {outShape}"

/-- Evaluate static `INT64` `Squeeze` (opset ≥ 13 optional `axes` input or opset `< 13` optional
    `axes` attr). -/
def evalOnnxInt64Squeeze (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  let axesVals? ← extractOnnxSqueezeAxes opset st.int64Inits nd
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName
    | throw s!"evalOnnxNode: unknown INT64 Squeeze input '{dataName}'"
  let outShape ←
    match axesVals? with
    | some axesVals =>
      if axesVals.isEmpty then
        throw "evalOnnxNode: Squeeze axes must be non-empty"
      let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" dataSpec.shape.length [] axesVals.toList
      if !sortedAxes.all (fun a => dataSpec.shape.getD a 0 == 1) then
        throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {dataSpec.shape} with axes {sortedAxes}"
      pure (dropAxesFromShapeAux 0 sortedAxes dataSpec.shape)
    | none =>
      pure (dataSpec.shape.filter (· != 1))
  if hSz : dataSpec.values.size = shapeProd outShape then
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := outShape
      values := dataSpec.values
      valuesSize := hSz
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  else
    throw s!"evalOnnxNode: INT64 Squeeze element count mismatch {dataSpec.shape} -> {outShape}"

/-- Resolve raw signed ONNX `Reshape` target dimensions for static `INT64` tensors (honoring
    `allowzero ∈ {0, 1}`, `0`-copy when `allowzero = 0`, and at most one `-1` inferred dim,
    including empty 0-element shape tensors). -/
def resolveOnnxInt64ReshapeDimsAux (allowZero : Nat) (inShape : List Nat) (idx : Nat)
    (negOneIdx? : Option Nat) (knownProd : Nat) (accRev : List Nat) :
    List Int → Except String (List Nat × Option Nat × Nat)
  | [] => .ok (accRev.reverse, negOneIdx?, knownProd)
  | d :: rest =>
    if d < -1 then
      .error s!"Reshape: invalid negative target dimension {d}"
    else if d == -1 then
      if negOneIdx?.isSome then
        .error "Reshape: at most one -1 dimension is allowed"
      else
        resolveOnnxInt64ReshapeDimsAux allowZero inShape (idx + 1) (some idx) knownProd (0 :: accRev) rest
    else if d == 0 then
      if allowZero == 0 then
        if idx < inShape.length then
          let cp := inShape.getD idx 0
          resolveOnnxInt64ReshapeDimsAux allowZero inShape (idx + 1) negOneIdx? (knownProd * cp) (cp :: accRev) rest
        else
          .error s!"Reshape: 0-copy dimension at index {idx} out of bounds for input rank {inShape.length}"
      else
        resolveOnnxInt64ReshapeDimsAux allowZero inShape (idx + 1) negOneIdx? 0 (0 :: accRev) rest
    else
      let dn := d.toNat
      resolveOnnxInt64ReshapeDimsAux allowZero inShape (idx + 1) negOneIdx? (knownProd * dn) (dn :: accRev) rest

/-- Fail-closed upper bound on elements materialized into static `Array`-backed tensors
    (`INT64` shape/arithmetic tensors, `FLOAT32` `ConstantOfShape`, and static FP16 init tables). -/
def maxStaticMaterializedElems : Nat := 16777216

/-- Parse opset-gated ONNX `Reshape` attributes (`allowzero ∈ {0, 1}`, permitted only for
    `opset >= 14`). -/
def parseOnnxReshapeAllowZeroOpsetAux (opset : Int) (seen : Bool) (allowZero : Nat) :
    List OnnxAttribute → Except String Nat
  | [] => .ok allowZero
  | a :: rest =>
    if a.name == "allowzero" then
      if opset < 14 then .error s!"Reshape: 'allowzero' attribute requires opset >= 14, got {opset}"
      else if seen then .error "Reshape: duplicate 'allowzero' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Reshape: 'allowzero' must have INT type"
      else if a.i != 0 && a.i != 1 then
        .error s!"Reshape: unsupported allowzero={a.i} (expected 0 or 1)"
      else parseOnnxReshapeAllowZeroOpsetAux opset true a.i.toNat rest
    else
      .error s!"Reshape: unsupported attribute '{a.name}'"

/-- Evaluate static `INT64` `Reshape` (opset ≥ 5), honoring `-1`, `0`, and opset `≥ 14` `allowzero`. -/
def evalOnnxInt64Reshape (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 5 then
    throw s!"evalOnnxNode: Reshape requires opset >= 5, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Reshape expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let allowZero ← parseOnnxReshapeAllowZeroOpsetAux opset false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName
    | throw s!"evalOnnxNode: unknown INT64 Reshape data tensor '{dataName}'"
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"evalOnnxNode: Reshape shape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Reshape shape tensor '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let (rawResolved, negOneIdx?, knownProd) ←
    resolveOnnxInt64ReshapeDimsAux allowZero dataSpec.shape 0 none 1 [] shapeSpec.values.toList
  let totalIn := shapeProd dataSpec.shape
  let outShape ←
    match negOneIdx? with
    | none => pure rawResolved
    | some p =>
      if knownProd == 0 || totalIn % knownProd != 0 then
        throw s!"evalOnnxNode: INT64 Reshape cannot infer -1 dimension (totalIn={totalIn}, knownProd={knownProd})"
      pure (rawResolved.set p (totalIn / knownProd))
  if hSz : dataSpec.values.size = shapeProd outShape then
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := outShape
      values := dataSpec.values
      valuesSize := hSz
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  else
    throw s!"evalOnnxNode: INT64 Reshape element count mismatch {dataSpec.shape} ({totalIn}) -> {outShape} ({shapeProd outShape})"

/-- Look up a list of static `INT64` tensors in `int64Inits`. -/
def lookupOnnxInt64Inputs (opName : String) (int64Inits : OnnxInt64InitMap) :
    List String → Except String (List OnnxInt64InitSpec)
  | [] => .ok []
  | name :: rest => do
    let some t := onnxInt64EnvLookup int64Inits name
      | throw s!"evalOnnxNode: unknown INT64 {opName} input tensor '{name}'"
    let tail ← lookupOnnxInt64Inputs opName int64Inits rest
    pure (t :: tail)

/-- Locate which `OnnxInt64InitSpec` chunk and local axis offset correspond to `coord` along `axis`. -/
def concatInt64Lookup (axis : Nat) : List OnnxInt64InitSpec → Nat → Option (OnnxInt64InitSpec × Nat)
  | [], _ => none
  | t :: ts, coord =>
    let d := t.shape.getD axis 0
    if coord < d then some (t, coord)
    else concatInt64Lookup axis ts (coord - d)

/-- Evaluate static `INT64` `Concat` across `≥ 1` `INT64` inputs along normalized `axis`. -/
def evalOnnxInt64Concat (st : OnnxEvalState) (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.isEmpty || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Concat expects >= 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxConcatAxisAux none nd.attributes.toList
  let outName := nd.outputs[0]!
  let ts ← lookupOnnxInt64Inputs "Concat" st.int64Inits nd.inputs.toList
  match ts with
  | [] => throw "evalOnnxNode: Concat expects >= 1 input"
  | t0 :: _ =>
    let rank := t0.shape.length
    if rank == 0 then
      throw "evalOnnxNode: Concat does not support rank-0 inputs"
    let normAxis := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
    if normAxis < 0 || normAxis >= (rank : Int) then
      throw s!"evalOnnxNode: Concat axis={rawAxis} out of range for rank {rank}"
    let ax := normAxis.toNat
    let compat := ts.all fun t =>
      t.shape.length == rank &&
      (List.range rank).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0
    if !compat then
      throw s!"evalOnnxNode: INT64 Concat incompatible shapes {ts.map (·.shape)} for axis={rawAxis}"
    let sumAxis : Nat := ts.foldl (fun acc t => acc + t.shape.getD ax 0) 0
    if !isValidOnnxInt64 (Int.ofNat sumAxis) then
      throw s!"evalOnnxNode: INT64 Concat output axis dimension {sumAxis} overflows signed 64-bit integer range"
    let outShape := (List.range rank).map fun i => if i == ax then sumAxis else t0.shape.getD i 0
    let outVals : Array Int :=
      Array.ofFn (n := shapeProd outShape) fun outIdx =>
        let outCoords := unflatten outShape outIdx.val
        let axCoord := outCoords.getD ax 0
        match concatInt64Lookup ax ts axCoord with
        | some (src, localAx) =>
          let inCoords := (List.range rank).map fun i =>
            if i == ax then localAx else outCoords.getD i 0
          src.values.getD (flatIndex src.shape inCoords) 0
        | none => 0
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := outShape
      values := outVals
      valuesSize := Array.size_ofFn
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Supported static `INT64` elementwise binary arithmetic operations. -/
inductive OnnxInt64BinOp where
  | add
  | sub
  | mul
  | div
  deriving Repr, BEq, DecidableEq

/-- Evaluate elementwise static `INT64` `Add`/`Sub`/`Mul`/`Div` with NumPy right-aligned
    broadcasting (`Div` uses truncating-toward-zero `Int.tdiv`, rejecting division by 0 and
    rejecting any intermediate outside signed 64-bit `INT64` `[-2^63, 2^63 - 1]`). -/
def evalOnnxInt64Binary (opName : String) (op : OnnxInt64BinOp) (st : OnnxEvalState)
    (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: {opName} expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: {opName} expects 0 attributes, got {nd.attributes.size}"
  let lhsName := nd.inputs[0]!
  let rhsName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some lhs := onnxInt64EnvLookup st.int64Inits lhsName
    | throw s!"evalOnnxNode: unknown INT64 {opName} lhs tensor '{lhsName}'"
  let some rhs := onnxInt64EnvLookup st.int64Inits rhsName
    | throw s!"evalOnnxNode: unknown INT64 {opName} rhs tensor '{rhsName}'"
  let some outShape := onnxBroadcastShapeNonNeg? lhs.shape rhs.shape
    | throw s!"evalOnnxNode: INT64 {opName} incompatible broadcast shapes {lhs.shape} and {rhs.shape}"
  let outRank := outShape.length
  let nOut := shapeProd outShape
  if nOut > maxStaticMaterializedElems then
    throw s!"evalOnnxNode: INT64 {opName} output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
  if op == .div && nOut > 0 then
    let hasZero := (List.range nOut).any fun i =>
      let outCoords := unflatten outShape i
      let rhsCoords := broadcastInCoords rhs.shape outRank outCoords
      rhs.values.getD (flatIndex rhs.shape rhsCoords) 0 == 0
    if hasZero then
      throw "evalOnnxNode: INT64 Div division by zero"
  let outVals : Array Int :=
    Array.ofFn (n := nOut) fun outIdx =>
      let outCoords := unflatten outShape outIdx.val
      let lhsCoords := broadcastInCoords lhs.shape outRank outCoords
      let rhsCoords := broadcastInCoords rhs.shape outRank outCoords
      let a := lhs.values.getD (flatIndex lhs.shape lhsCoords) 0
      let b := rhs.values.getD (flatIndex rhs.shape rhsCoords) 0
      match op with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b
      | .div => Int.tdiv a b
  if outVals.any (fun v => !isValidOnnxInt64 v) then
    throw s!"evalOnnxNode: INT64 {opName} result overflows signed 64-bit integer range"
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := outShape
    values := outVals
    valuesSize := Array.size_ofFn
  }
  pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Parse optional TENSOR `value` attribute for ONNX `ConstantOfShape`. -/
def parseOnnxConstOfShapeAttrAux (val? : Option OnnxTensor) :
    List OnnxAttribute → Except String (Option OnnxTensor)
  | [] => .ok val?
  | a :: rest =>
    if a.name == "value" then
      if val?.isSome then .error "ConstantOfShape: duplicate 'value' attribute"
      else if a.attrType != 0 && a.attrType != 4 then .error "ConstantOfShape: 'value' must have TENSOR type"
      else match a.t with
        | some t => parseOnnxConstOfShapeAttrAux (some t) rest
        | none => .error "ConstantOfShape: 'value' attribute missing tensor payload"
    else
      .error s!"ConstantOfShape: unsupported attribute '{a.name}'"

/-- Evaluate one ONNX `ConstantOfShape` node (opset ≥ 9, 1D non-negative `INT64` shape input,
    optional 1-element `value` TensorProto attr defaulting to scalar `FLOAT32` `0.0f` =
    `0x00000000 : UInt32`). Supports `INT64` fill → `int64Inits`, `FLOAT16` fill → `env`, and
    `FLOAT32` (including omitted default) fill → `f32Inits`. -/
def evalOnnxConstantOfShape (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 9 then
    throw s!"evalOnnxNode: ConstantOfShape requires opset >= 9, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: ConstantOfShape expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let valAttr? ← parseOnnxConstOfShapeAttrAux none nd.attributes.toList
  let shapeName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"evalOnnxNode: ConstantOfShape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"evalOnnxNode: ConstantOfShape input '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let outShape ←
    match parseNonNegInitDims shapeSpec.values.toList with
    | .ok s => pure s
    | .error e => throw s!"evalOnnxNode: ConstantOfShape invalid target shape: {e}"
  let nOut := shapeProd outShape
  match valAttr? with
  | none =>
    if !outShape.all (· > 0) then
      throw s!"evalOnnxNode: ConstantOfShape default FLOAT32 fill requires positive dims, got {outShape}"
    if nOut > maxStaticMaterializedElems then
      throw s!"evalOnnxNode: ConstantOfShape output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
    let outBits := Array.replicate nOut (0 : UInt32)
    let spec : OnnxF32InitSpec := {
      name := outName
      shape := outShape
      bits := outBits
      bitsSize := by simp [outBits, nOut]
    }
    pure { st with f32Inits := (outName, spec) :: st.f32Inits }
  | some t =>
    let tNamed : OnnxTensor := { t with name := outName }
    if t.dataType == onnxInt64 then
      let (vSh, vals) ← parseOnnxInt64TensorPayload tNamed
      if shapeProd vSh != 1 || vals.size != 1 then
        throw s!"evalOnnxNode: ConstantOfShape INT64 'value' must have 1 element, got shape {vSh}"
      if nOut > maxStaticMaterializedElems then
        throw s!"evalOnnxNode: ConstantOfShape output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
      let fillVal := vals.getD 0 0
      let outVals := Array.replicate nOut fillVal
      let spec : OnnxInt64InitSpec := {
        name := outName
        shape := outShape
        values := outVals
        valuesSize := by simp [outVals, nOut]
      }
      pure { st with int64Inits := (outName, spec) :: st.int64Inits }
    else if t.dataType == onnxFloat16 then
      if !outShape.all (· > 0) then
        throw s!"evalOnnxNode: ConstantOfShape FP16 fill requires positive dims, got {outShape}"
      let vSpec ← parseOnnxInitSpec tNamed
      if shapeProd vSpec.shape != 1 then
        throw s!"evalOnnxNode: ConstantOfShape FP16 'value' must have 1 element, got shape {vSpec.shape}"
      let fillWord := (f16BytesToWords vSpec.fp16Bytes).getD 0 0x0000
      let tv := mkConstFp16TensorVal outShape fillWord
      let fp16Inits' :=
        if outShape.length <= 4 && nOut <= maxStaticMaterializedElems then
          maybeRegisterFp16Init outName outShape (Array.replicate nOut fillWord) st.fp16Inits
        else
          st.fp16Inits
      pure { st with env := (outName, tv) :: st.env, fp16Inits := fp16Inits' }
    else if t.dataType == onnxFloat32 then
      if !outShape.all (· > 0) then
        throw s!"evalOnnxNode: ConstantOfShape FLOAT32 fill requires positive dims, got {outShape}"
      let (vSh, bits) ← parseOnnxF32TensorPayload tNamed
      if shapeProd vSh != 1 || bits.size != 1 then
        throw s!"evalOnnxNode: ConstantOfShape FLOAT32 'value' must have 1 element, got shape {vSh}"
      if nOut > maxStaticMaterializedElems then
        throw s!"evalOnnxNode: ConstantOfShape output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
      let fillBits := bits.getD 0 0
      let outBits := Array.replicate nOut fillBits
      let spec : OnnxF32InitSpec := {
        name := outName
        shape := outShape
        bits := outBits
        bitsSize := by simp [outBits, nOut]
      }
      pure { st with f32Inits := (outName, spec) :: st.f32Inits }
    else
      throw s!"evalOnnxNode: ConstantOfShape unsupported value data_type {t.dataType}"

/-- Evaluate one ONNX `Expand` node (opset ≥ 8) over either static `INT64` tensors (into
    `st.int64Inits`) or FP16 tensors of arbitrary rank (into `st.env`) via exact NumPy
    right-aligned broadcast expansion. -/
def evalOnnxExpand (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 8 then
    throw s!"evalOnnxNode: Expand requires opset >= 8, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Expand expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Expand expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"evalOnnxNode: Expand shape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Expand shape tensor '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  if let some dataSpec := onnxInt64EnvLookup st.int64Inits dataName then
    let targetShape ←
      match parseNonNegInitDims shapeSpec.values.toList with
      | .ok s => pure s
      | .error e => throw s!"evalOnnxNode: Expand invalid target shape: {e}"
    let some outShape := onnxBroadcastShapeNonNeg? dataSpec.shape targetShape
      | throw s!"evalOnnxNode: INT64 Expand incompatible shapes {dataSpec.shape} and {targetShape}"
    let nOut := shapeProd outShape
    if nOut > maxStaticMaterializedElems then
      throw s!"evalOnnxNode: INT64 Expand output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
    let outRank := outShape.length
    let outVals : Array Int :=
      Array.ofFn (n := nOut) fun outIdx =>
        let outCoords := unflatten outShape outIdx.val
        let inCoords := broadcastInCoords dataSpec.shape outRank outCoords
        dataSpec.values.getD (flatIndex dataSpec.shape inCoords) 0
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := outShape
      values := outVals
      valuesSize := Array.size_ofFn
    }
    pure { st with int64Inits := (outName, spec) :: st.int64Inits }
  else if let some x := onnxValEnvLookup st.env dataName then
    let targetShape ←
      match parseStaticInitDims shapeSpec.values.toList with
      | .ok s => pure s
      | .error e => throw s!"evalOnnxNode: Expand FP16 invalid target shape: {e}"
    let some outShape := onnxBroadcastShape? x.shape targetShape
      | throw s!"evalOnnxNode: Expand FP16 incompatible shapes {x.shape} and {targetShape}"
    if outShape.isEmpty then
      throw "evalOnnxNode: Expand FP16 requires output rank >= 1"
    let nIn := shapeProd x.shape
    if hPos : 0 < nIn then
      let outRank := outShape.length
      let y : TensorVal UInt16 := {
        shape := outShape
        data := fun outIdx =>
          let outCoords := unflatten outShape outIdx.val
          let inCoords := broadcastInCoords x.shape outRank outCoords
          let fIdx := flatIndex x.shape inCoords
          if hlt : fIdx < nIn then x.data ⟨fIdx, hlt⟩ else x.data ⟨0, hPos⟩
      }
      pure { st with env := (outName, y) :: st.env }
    else
      throw s!"evalOnnxNode: Expand FP16 empty input shape {x.shape}"
  else
    throw s!"evalOnnxNode: unknown Expand input tensor '{dataName}'"

/-- Evaluate one ONNX `Erf` node (opset ≥ 9, 1 input `[X]`, 1 output `[Y]`, 0 attributes) via
    exact ANE NE LUT FP16 semantics (`evalOnnxCoreLutTensor "Erf" (.lut .erf)`). -/
def evalOnnxErf (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 9 then
    throw s!"evalOnnxNode: Erf requires opset >= 9, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Erf expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Erf expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Erf input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Erf" (.lut .erf) x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Pow` node (opset ≥ 7, 2 inputs `[X, Y]`, 1 output `[Z]`, 0 attributes) for
    scalar (rank-0 or 1-element) FP16 exponents `Y ∈ {2.0, 1.0, 0.5, -0.5, -1.0, 3.0}`. -/
def evalOnnxPow (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 7 then
    throw s!"evalOnnxNode: Pow requires opset >= 7, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Pow expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Pow expects 0 attributes, got {nd.attributes.size}"
  let xName := nd.inputs[0]!
  let yName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown Pow input tensor '{xName}'"
  let some expTv := onnxValEnvLookup st.env yName
    | throw s!"evalOnnxNode: unknown Pow exponent tensor '{yName}'"
  if hProd : shapeProd expTv.shape = 1 then
    if onnxBroadcastShape? x.shape expTv.shape != some x.shape then
      throw s!"evalOnnxNode: Pow exponent shape {expTv.shape} does not broadcast onto {x.shape}"
    let expWord := expTv.data ⟨0, by rw [hProd]; exact Nat.zero_lt_one⟩
    let z ←
      if expWord == 0x4000 then -- 2.0
        evalOnnxCoreUnaryTensor "Pow" .square x
      else if expWord == 0x3c00 then -- 1.0
        pure x
      else if expWord == 0x3800 then -- 0.5
        evalOnnxCoreLutTensor "Pow" (.lut .sqrt) x
      else if expWord == 0xb800 then -- -0.5
        evalOnnxCoreLutTensor "Pow" (.lut (.rsqrt 0.0)) x
      else if expWord == 0xbc00 then -- -1.0
        evalOnnxCoreLutTensor "Pow" (.lut .inverse) x
      else if expWord == 0x4200 then -- 3.0
        let sq ← evalOnnxCoreUnaryTensor "Pow" .square x
        evalOnnxCoreBinaryTensor "Pow" .mul sq x
      else
        throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expWord}"
    pure { st with env := (outName, z) :: st.env }
  else
    throw s!"evalOnnxNode: Pow exponent '{yName}' must be a scalar or 1-element FP16 tensor, got shape {expTv.shape}"

/-- Evaluate one ONNX activation `Gather` node (opset ≥ 1) on an arbitrary-rank (`≥ 1`) FP16
    tensor `X` in `st.env` with scalar (`[]`) or 1D (`[K]`) static `INT64` `indices` in
    `st.int64Inits` and optional `axis` (default `0`, negative axis and negative index normalized). -/
def evalOnnxGatherAct (st : OnnxEvalState) (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxGatherAxisAux false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env dataName
    | throw s!"evalOnnxNode: unknown Gather data tensor '{dataName}'"
  let some idxSpec := onnxInt64EnvLookup st.int64Inits idxName
    | throw s!"evalOnnxNode: Gather indices '{idxName}' must be a static INT64 tensor"
  if idxSpec.shape.length > 1 then
    throw s!"evalOnnxNode: activation Gather expects scalar or 1D indices, got shape {idxSpec.shape}"
  let rank := x.shape.length
  if rank == 0 then
    throw "evalOnnxNode: Gather does not support rank-0 data tensor"
  let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: Gather axis={rawAxis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let axDim := x.shape.getD ax 0
  let normIdxList ← normalizeGatherIndicesAux axDim idxSpec.values.toList
  let normIdx := normIdxList.toArray
  let preShape := x.shape.take ax
  let postShape := x.shape.drop (ax + 1)
  let outShape := preShape ++ idxSpec.shape ++ postShape
  if !outShape.all (· > 0) then
    throw s!"evalOnnxNode: activation Gather produced non-positive output shape {outShape}"
  let idxSize := shapeProd idxSpec.shape
  let postSize := shapeProd postShape
  let axPostSize := axDim * postSize
  let nIn := shapeProd x.shape
  if hPos : 0 < nIn then
    let y : TensorVal UInt16 := {
      shape := outShape
      data := fun outIdx =>
        if postSize == 0 || idxSize == 0 then x.data ⟨0, hPos⟩
        else
          let postIdx := outIdx.val % postSize
          let rem1 := outIdx.val / postSize
          let idxFlat := rem1 % idxSize
          let preIdx := rem1 / idxSize
          let sel := normIdx.getD idxFlat 0
          let inFlat := preIdx * axPostSize + sel * postSize + postIdx
          if hlt : inFlat < nIn then x.data ⟨inFlat, hlt⟩ else x.data ⟨0, hPos⟩
    }
    pure { st with env := (outName, y) :: st.env }
  else
    throw s!"evalOnnxNode: activation Gather empty data shape {x.shape}"

/-- Unified extended `Gather` dispatch:
    1. `INT64` data in `int64Inits` → static `INT64` `Gather` into `int64Inits`.
    2. Scalar (`[]`) or 1D (`[K]`) `INT64` indices + FP16 data in `env` → activation `Gather`
       into `env`.
    3. Otherwise (2D/3D/4D `INT64` weight indices) → palettized `Gather` (`evalOnnxGatherPal`)
       into `deqEnv`. -/
def evalOnnxGatherExtended (st : OnnxEvalState) (nd : OnnxNode) : Except String OnnxEvalState := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  if (onnxInt64EnvLookup st.int64Inits dataName).isSome then
    evalOnnxInt64Gather st nd
  else if let some idxSpec := onnxInt64EnvLookup st.int64Inits idxName then
    if idxSpec.shape.length <= 1 then
      evalOnnxGatherAct st nd
    else
      let deqEnv' ← evalOnnxGatherPal st.fp16Inits st.int64Inits st.quantInits st.env st.deqEnv nd
      pure { st with deqEnv := deqEnv' }
  else
    let deqEnv' ← evalOnnxGatherPal st.fp16Inits st.int64Inits st.quantInits st.env st.deqEnv nd
    pure { st with deqEnv := deqEnv' }

/-- Map a supported power-of-two patchify kernel/stride size `2^m` (`m ∈ {2, 3, 4}`) to `some m`. -/
def patchifyStagesOfKernel? : Nat → Option Nat
  | 4 => some 2
  | 8 => some 3
  | 16 => some 4
  | _ => none

/-- Exact bit-exact one-hot `2×2` stride-2 channel-packing weight of shape `[4 * cIn, cIn, 2, 2]`:
    `P[co, ci, ky, kx] = 1.0 (0x3c00)` iff `co = ci * 4 + ky * 2 + kx`, else `+0.0 (0x0000)`. -/
def mkPatchifyPackWeight (cIn : Nat) : TensorVal UInt16 :=
  {
    shape := [4 * cIn, cIn, 2, 2]
    data := fun idx =>
      let kIdx := idx.val % 4
      let rem1 := idx.val / 4
      let ci := rem1 % cIn
      let co := rem1 / cIn
      if co == ci * 4 + kIdx then 0x3c00 else 0x0000
  }

/-- Run `remStages` sequential one-hot `2×2` stride-2 `evalCoreConvVal` channel-packing stages
    (`C_s → 4 * C_s`, `(H_s, W_s) → (H_s / 2, W_s / 2)`, `bias = none`). -/
def runPatchifyPackStages : Nat → TensorVal UInt16 → Except String (TensorVal UInt16)
  | 0, cur => .ok cur
  | s + 1, cur =>
    match cur.shape with
    | [1, c, h, w] =>
      if c == 0 || h < 2 || w < 2 || h % 2 != 0 || w % 2 != 0 then
        .error s!"evalOnnxNode: Conv patchify pack stage invalid shape {cur.shape}"
      else
        let cNext := 4 * c
        let hNext := h / 2
        let wNext := w / 2
        if cNext > 65535 then
          .error s!"evalOnnxNode: Conv patchify packed channels {cNext} exceed 65535"
        else
          let pW := mkPatchifyPackWeight c
          let outTy : TensorType := { shape := #[1, cNext, hNext, wNext], dtype := .fp16 }
          match evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none cur pW none outTy with
          | some [next] => runPatchifyPackStages s next
          | _ => .error s!"evalOnnxNode: Conv patchify pack stage failed for {cur.shape} -> [1, {cNext}, {hNext}, {wNext}]"
    | other =>
      .error s!"evalOnnxNode: Conv patchify pack stage expected 4D shape, got {other}"

/-- Decode `(packedCi, ky, kx)` after `packStages = m - 1` one-hot `2×2 s=2` packing stages into
    the exact original `(origCi, dy, dx)` coordinates of the `[Cout, Cin, 2^m, 2^m]` kernel. -/
def decodePatchifyWeightCoords : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, c, dy, dx => (c, dy, dx)
  | s + 1, c, dy, dx =>
    let q := c % 4
    let a := q / 2
    let b := q % 2
    decodePatchifyWeightCoords s (c / 4) (dy * 2 + a) (dx * 2 + b)

/-- Construct the exact bit-reversed `[Cout, Cin * 4^(m-1), 2, 2]` final-stage `2×2 s=2` kernel
    from a `[Cout, Cin, 2^m, 2^m]` patchify weight `w`. -/
def mkPatchifyFinalWeight (packStages cout cin k : Nat) (w : TensorVal UInt16)
    (hPos : 0 < shapeProd w.shape) : TensorVal UInt16 :=
  let cinPacked := cin * (4 ^ packStages)
  {
    shape := [cout, cinPacked, 2, 2]
    data := fun idx =>
      let kIdx := idx.val % 4
      let ky := kIdx / 2
      let kx := kIdx % 2
      let rem1 := idx.val / 4
      let cPacked := rem1 % cinPacked
      let co := rem1 / cinPacked
      let (ci, dy, dx) := decodePatchifyWeightCoords packStages cPacked ky kx
      let flatOrig := ((co * cin + ci) * k + dy) * k + dx
      if hlt : flatOrig < shapeProd w.shape then
        w.data ⟨flatOrig, hlt⟩
      else
        w.data ⟨0, hPos⟩
  }

/-- Evaluate one power-of-two patchify 2D `Conv` node (`[1, Cin, H, W] * [Cout, Cin, 2^m, 2^m]`
    with `m ∈ {2, 3, 4}`, `kh = kw = sy = sx = 2^m`, `group = 1`, `dilations = [1, 1]`,
    `pads = [0, 0, 0, 0]`, `H % 2^m == 0`, `W % 2^m == 0`, optional 1D bias `[Cout]`) via exact
    `m`-stage `2×2` stride-2 `evalCoreConvVal` composition. -/
def evalOnnxConv2DPatchify (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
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
  match x.shape, w.shape with
  | [1, cin, hin, win], [cout, cinW, kh, kw] =>
    if cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0 then
      throw s!"evalOnnxNode: Conv patchify non-positive dims x={x.shape} w={w.shape}"
    if let some (khA, kwA) := attrs.kernelShape? then
      if khA != kh || kwA != kw then
        throw s!"evalOnnxNode: Conv kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]"
    let groups := attrs.group?.getD 1
    if groups != 1 || cinW != cin then
      throw s!"evalOnnxNode: Conv patchify requires group=1 and cinW=cin, got group={groups} cinW={cinW} cin={cin}"
    if let some b := b? then
      if b.shape != [cout] then
        throw s!"evalOnnxNode: Conv bias shape {b.shape} != expected [{cout}]"
    let (sy, sx) := attrs.strides?.getD (1, 1)
    if kh != kw || sy != kh || sx != kh then
      throw s!"evalOnnxNode: Conv patchify requires kh=kw=sy=sx=2^m, got k=({kh},{kw}) s=({sy},{sx})"
    let some m := patchifyStagesOfKernel? kh
      | throw s!"evalOnnxNode: Conv patchify unsupported kernel/stride size {kh} (expected 4, 8, or 16)"
    if hin % kh != 0 || win % kw != 0 then
      throw s!"evalOnnxNode: Conv patchify requires H,W divisible by {kh}, got H={hin} W={win}"
    let (pt, pl, pb, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0, 0, 0))
      else if attrs.pads?.isSome then
        throw s!"evalOnnxNode: Conv cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else
        -- For VALID / SAME_UPPER / SAME_LOWER with kh=sy=2^m dividing H and W, effective pads are 0.
        pure (0, 0, 0, 0)
    if pt != 0 || pl != 0 || pb != 0 || pr != 0 then
      throw s!"evalOnnxNode: Conv patchify requires zero pads, got [{pt}, {pl}, {pb}, {pr}]"
    let packStages := m - 1
    let cinPacked := cin * (4 ^ packStages)
    if cinPacked > 65535 || cout > 65535 then
      throw s!"evalOnnxNode: Conv patchify channel count out of range cinPacked={cinPacked} cout={cout}"
    if hPos : 0 < shapeProd w.shape then
      let xPacked ← runPatchifyPackStages packStages x
      let wFinal := mkPatchifyFinalWeight packStages cout cin kh w hPos
      let hout := hin / kh
      let wout := win / kw
      let outTy : TensorType := { shape := #[1, cout, hout, wout], dtype := .fp16 }
      match evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none xPacked wFinal b? outTy with
      | some [y] => pure ((outName, y) :: env)
      | _ =>
        throw s!"evalOnnxNode: Conv patchify final stage failed for {x.shape} * {w.shape} -> [1, {cout}, {hout}, {wout}]"
    else
      throw s!"evalOnnxNode: Conv patchify empty weight shape {w.shape}"
  | _, _ =>
    throw s!"evalOnnxNode: Conv patchify expects 4D input and weight, got x={x.shape} w={w.shape}"

/-- Evaluate one FP16 ONNX `Unsqueeze` node supporting arbitrary rank (`≥ 1`) outputs as well as
    both opset `≥ 13` (`axes` input) and opset `< 13` (`axes` attribute). -/
def evalOnnxUnsqueezeExtended (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  let axesVals ← extractOnnxUnsqueezeAxes opset st.int64Inits nd
  if axesVals.isEmpty then
    throw "evalOnnxNode: Unsqueeze axes must be non-empty"
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env dataName
    | throw s!"evalOnnxNode: unknown Unsqueeze input tensor '{dataName}'"
  let outRank := x.shape.length + axesVals.size
  let sortedAxes ← normalizeSortUniqueAxesAux "Unsqueeze" outRank [] axesVals.toList
  let outShape := insertUnitAxesAux 0 sortedAxes outRank x.shape
  match evalReshape outShape.toArray x with
  | some y => pure { st with env := (outName, y) :: st.env }
  | none => throw s!"evalOnnxNode: Unsqueeze evaluation failed for {x.shape} -> {outShape}"

/-- Evaluate one FP16 ONNX `Squeeze` node supporting arbitrary rank (`≥ 0`) outputs as well as
    both opset `≥ 13` (optional `axes` input) and opset `< 13` (optional `axes` attribute). -/
def evalOnnxSqueezeExtended (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  let axesVals? ← extractOnnxSqueezeAxes opset st.int64Inits nd
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env dataName
    | throw s!"evalOnnxNode: unknown Squeeze input tensor '{dataName}'"
  let outShape ←
    match axesVals? with
    | some axesVals =>
      if axesVals.isEmpty then
        throw "evalOnnxNode: Squeeze axes must be non-empty"
      let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" x.shape.length [] axesVals.toList
      if !sortedAxes.all (fun a => x.shape.getD a 0 == 1) then
        throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {x.shape} with axes {sortedAxes}"
      pure (dropAxesFromShapeAux 0 sortedAxes x.shape)
    | none =>
      pure (x.shape.filter (· != 1))
  match evalReshape outShape.toArray x with
  | some y => pure { st with env := (outName, y) :: st.env }
  | none => throw s!"evalOnnxNode: Squeeze evaluation failed for {x.shape} -> {outShape}"

/-- Sequentially slice `x` (of arbitrary rank `≥ 1`) along `ax` for each `(outName, sz)` pair
    starting at `offset`, inserting each result into `env`. -/
def evalOnnxSplitOutputsExtendedAux (x : TensorVal UInt16) (ax offset : Nat) (env : OnnxValEnv) :
    List String → List Nat → Except String OnnxValEnv
  | [], [] => .ok env
  | outName :: restNames, sz :: restSizes => do
    let rank := x.shape.length
    let beg := (Array.replicate rank 0).set! ax offset
    let en := x.shape.toArray.set! ax (offset + sz)
    let st := Array.replicate rank 1
    match evalSlice beg en st x with
    | some y =>
      evalOnnxSplitOutputsExtendedAux x ax (offset + sz) ((outName, y) :: env) restNames restSizes
    | none =>
      throw s!"evalOnnxNode: Split slice evaluation failed for '{outName}' on shape {x.shape} axis={ax} [{offset}, {offset + sz})"
  | _, _ =>
    .error "evalOnnxNode: Split output count mismatch"

/-- Evaluate one multi-output FP16 ONNX `Split` node (opset ≥ 13) over arbitrary rank (`≥ 1`)
    pure-view tensors. -/
def evalOnnxSplitExtended (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 13 then
    throw s!"evalOnnxNode: Split requires opset >= 13, got {opset}"
  if nd.inputs.size != 1 && nd.inputs.size != 2 then
    throw s!"evalOnnxNode: Split expects 1 or 2 inputs, got {nd.inputs.size}"
  if nd.outputs.isEmpty then
    throw "evalOnnxNode: Split expects at least 1 output, got 0"
  let attrs ← parseOnnxSplitAttrs opset nd.attributes.toList
  let xName := nd.inputs[0]!
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown Split input tensor '{xName}'"
  let rank := x.shape.length
  if rank == 0 || !x.shape.all (· > 0) then
    throw s!"evalOnnxNode: Split unsupported input shape {x.shape}"
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"evalOnnxNode: Split axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let k := nd.outputs.size
  let splitVals? : Option (Array Int) ←
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let splitName := nd.inputs[1]!
      let some splitSpec := onnxInt64EnvLookup st.int64Inits splitName
        | throw s!"evalOnnxNode: Split split input '{splitName}' must be a static INT64 tensor"
      if splitSpec.shape.length != 1 then
        throw s!"evalOnnxNode: Split split tensor '{splitName}' must be 1D, got shape {splitSpec.shape}"
      pure (some splitSpec.values)
    else
      pure none
  let dim := x.shape.getD ax 0
  let sizes ← resolveOnnxSplitSizes opset dim k attrs.numOutputs? splitVals?
  let env' ← evalOnnxSplitOutputsExtendedAux x ax 0 st.env nd.outputs.toList sizes
  pure { st with env := env' }

-- ============================================================================
-- 12. Dense Spatial Activations, Normalization, Resize & ConvTranspose (Pure Zero-`Float`)
-- ============================================================================

/-- Check whether a raw IEEE-754 binary32 bit pattern is finite (`exp ≠ 0xff`). -/
def isF32BitsFinite (u : UInt32) : Bool :=
  ((u >>> 23) &&& 0xff) != 0xff

/-- Check whether a raw IEEE-754 binary32 bit pattern is finite and strictly positive. -/
def isF32BitsFinitePos (u : UInt32) : Bool :=
  isF32BitsFinite u && (u &&& 0x80000000) == 0 && (u &&& 0x7fffffff) != 0

/-- Decode an exact power-of-two integer `2^k` (`0 ≤ k ≤ 15`) from raw IEEE-754 binary32 bits,
    returning `some k` iff `u` represents `2^k` exactly. -/
def f32BitsExactPow2Log? (u : UInt32) : Option Nat :=
  if (u &&& 0x80000000) != 0 || (u &&& 0x7fffff) != 0 then none
  else
    let exp := ((u >>> 23) &&& 0xff).toNat
    if 127 <= exp && exp <= 142 then some (exp - 127) else none

/-- Decode an exact power-of-two integer `2^k` (`0 ≤ k ≤ 15`) from raw IEEE-754 binary16 bits,
    returning `some k` iff `h` represents `2^k` exactly. -/
def f16ExactPow2Log? (h : UInt16) : Option Nat :=
  if (h &&& 0x8000) != 0 || (h &&& 0x03ff) != 0 then none
  else
    let exp := ((h >>> 10) &&& 0x1f).toNat
    if 15 <= exp && exp <= 30 then some (exp - 15) else none

/-- Decode an exact power-of-two natural number `n = 2^k` (`n ≥ 1`), returning `some k`. -/
def natExactPow2Log? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let k := Nat.log2 n
    if n == (1 <<< k) then some k else none

/-- Parse one optional FLOAT attribute `attrName` as raw IEEE-754 binary32 bits (`a.fBits`),
    defaulting to `defaultBits` when omitted and rejecting duplicates, wrong types, or other attrs. -/
def parseOnnxSingleF32AttrAux (opName attrName : String) (seen : Bool) (valBits : UInt32) :
    List OnnxAttribute → Except String UInt32
  | [] => .ok valBits
  | a :: rest =>
    if a.name == attrName then
      if seen then .error s!"{opName}: duplicate '{attrName}' attribute"
      else if a.attrType != 0 && a.attrType != 1 then
        .error s!"{opName}: '{attrName}' must have FLOAT type"
      else parseOnnxSingleF32AttrAux opName attrName true a.fBits rest
    else
      .error s!"{opName}: unsupported attribute '{a.name}'"

/-- Evaluate one ONNX `LeakyRelu` node (opset ≥ 6, optional FLOAT `alpha` default `0.01f` =
    `0x3c23d70a`) via exact ANE NE LUT semantics (`LutSpec.leakyRelu`). -/
def evalOnnxLeakyRelu (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: LeakyRelu requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: LeakyRelu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "LeakyRelu" "alpha" false 0x3c23d70a nd.attributes.toList
  if !isF32BitsFinite alphaBits then
    throw s!"evalOnnxNode: LeakyRelu alpha bits {alphaBits} must be finite"
  let alphaH := canonicalZeroF16 (f32BitsToF16 alphaBits)
  if !Float16.f16IsFinite alphaH then
    throw s!"evalOnnxNode: LeakyRelu alpha bits {alphaBits} overflows finite FP16"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown LeakyRelu input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "LeakyRelu" (.lut (.leakyRelu (Float16.f16ToFloat alphaH))) x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Elu` node (opset ≥ 6, optional FLOAT `alpha` default `1.0f` = `0x3f800000`,
    finite strictly positive) via exact ANE NE LUT semantics (`LutSpec.elu`). -/
def evalOnnxElu (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: Elu requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Elu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "Elu" "alpha" false 0x3f800000 nd.attributes.toList
  if !isF32BitsFinitePos alphaBits then
    throw s!"evalOnnxNode: Elu alpha bits {alphaBits} must be finite and > 0"
  let alphaH := canonicalZeroF16 (f32BitsToF16 alphaBits)
  if !isFinitePosF16 alphaH then
    throw s!"evalOnnxNode: Elu alpha bits {alphaBits} is not finite strictly positive in FP16"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Elu input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Elu" (.lut (.elu (Float16.f16ToFloat alphaH))) x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Swish` node (opset ≥ 24, optional FLOAT `alpha` requiring exact `1.0f` =
    `0x3f800000`) via exact ANE NE LUT semantics (`LutSpec.silu`). -/
def evalOnnxSwish (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 24 then
    throw s!"evalOnnxNode: Swish requires opset >= 24, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Swish expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "Swish" "alpha" false 0x3f800000 nd.attributes.toList
  if alphaBits != 0x3f800000 then
    throw s!"evalOnnxNode: Swish unsupported alpha bits {alphaBits} (only 1.0f supported)"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Swish input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Swish" (.lut .silu) x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Abs` node (opset ≥ 6, 0 attributes) via exact ANE PE unary FP16 semantics
    (`evalCoreUnaryVal .abs`). -/
def evalOnnxAbs (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: Abs requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Abs expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Abs expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Abs input tensor '{inName}'"
  let y ← evalOnnxCoreUnaryTensor "Abs" .abs x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Exp` node (opset ≥ 6, 0 attributes) via exact ANE NE LUT FP16 semantics
    (`LutSpec.exp`). -/
def evalOnnxExp (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: Exp requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Exp expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Exp expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Exp input tensor '{inName}'"
  let y ← evalOnnxCoreLutTensor "Exp" (.lut .exp) x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `PRelu` node (opset ≥ 9, 2 inputs `[X, slope]`, 0 attributes, unidirectional
    NumPy broadcast of `slope` onto `X.shape`) via exact ANE FP16 composition:
    `Add(Relu(X), Mul(slope, Min(X, +0.0)))`. -/
def evalOnnxPReLU (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 9 then
    throw s!"evalOnnxNode: PReLU requires opset >= 9, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: PReLU expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: PReLU expects 0 attributes, got {nd.attributes.size}"
  let xName := nd.inputs[0]!
  let sName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown PReLU input X '{xName}'"
  let some slope := onnxValEnvLookup st.env sName
    | throw s!"evalOnnxNode: unknown PReLU input slope '{sName}'"
  if slope.shape.length > x.shape.length || onnxBroadcastShape? x.shape slope.shape != some x.shape then
    throw s!"evalOnnxNode: PReLU slope shape {slope.shape} is not unidirectionally broadcastable to {x.shape}"
  let zeroScalar : TensorVal UInt16 := mkConstFp16TensorVal [] 0x0000
  let pos ← evalOnnxCoreLutTensor "PReLU" .relu x
  let negPart ← evalOnnxCoreBinaryTensor "PReLU" .min x zeroScalar
  let negScaled ← evalOnnxCoreBinaryTensor "PReLU" .mul slope negPart
  let y ← evalOnnxCoreBinaryTensor "PReLU" .add pos negScaled
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `InstanceNormalization` node (opset ≥ 6, 3 inputs `[X, scale, B]`,
    optional FLOAT `epsilon` default `1e-5` = `0x3727c5ac`, finite `> 0`) over 4D `[1, C, H, W]`
    or 3D `[1, C, W]` inputs with `[C]` `scale`/`B`, matching per-channel spatial reduction
    (`GroupNormalization` with `num_groups = C`). -/
def evalOnnxInstanceNorm (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 6 then
    throw s!"evalOnnxNode: InstanceNormalization requires opset >= 6, got {opset}"
  if nd.inputs.size != 3 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: InstanceNormalization expects 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let epsBits32 ← parseOnnxSingleF32AttrAux "InstanceNormalization" "epsilon" false 0x3727c5ac nd.attributes.toList
  if !isF32BitsFinitePos epsBits32 then
    throw s!"evalOnnxNode: InstanceNormalization epsilon bits {epsBits32} must be finite and > 0"
  let epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)
  if !Float16.f16IsFinite epsBits then
    throw s!"evalOnnxNode: InstanceNormalization epsilon bits {epsBits32} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown InstanceNormalization input X '{xName}'"
  let some scale := onnxValEnvLookup st.env scaleName
    | throw s!"evalOnnxNode: unknown InstanceNormalization scale tensor '{scaleName}'"
  let some bias := onnxValEnvLookup st.env biasName
    | throw s!"evalOnnxNode: unknown InstanceNormalization B tensor '{biasName}'"
  let (is3D, c, w, x4) ←
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"evalOnnxNode: InstanceNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, w, x)
    | [1, c, w] =>
      if c == 0 || w == 0 || c > 65535 || w > 65535 then
        throw s!"evalOnnxNode: InstanceNormalization 3D input dims out of range [1, {c}, {w}]"
      match evalReshape #[1, c, 1, w] x with
      | some x4 => pure (true, c, w, x4)
      | none => throw s!"evalOnnxNode: InstanceNormalization 3D lift failed for shape {x.shape}"
    | other =>
      throw s!"evalOnnxNode: InstanceNormalization expects 4D [1, C, H, W] or 3D [1, C, W] input, got {other}"
  if scale.shape != [c] then
    throw s!"evalOnnxNode: InstanceNormalization scale shape {scale.shape} != expected [{c}]"
  if bias.shape != [c] then
    throw s!"evalOnnxNode: InstanceNormalization B shape {bias.shape} != expected [{c}]"
  let mu ← evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 x4
  let diff ← evalOnnxCoreBinaryTensor "InstanceNormalization" .sub x4 mu
  let sq ← evalOnnxCoreUnaryTensor "InstanceNormalization" .square diff
  let var ← evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 sq
  let varEps ← evalOnnxCoreUnaryTensor "InstanceNormalization" (.scalarAdd epsBits) var
  let invStd ← evalOnnxCoreLutTensor "InstanceNormalization" (.lut (.rsqrt 0.0)) varEps
  let norm4 ← evalOnnxCoreBinaryTensor "InstanceNormalization" .mul diff invStd
  let norm ←
    if is3D then
      match evalReshape #[1, c, w] norm4 with
      | some n3 => pure n3
      | none => throw s!"evalOnnxNode: InstanceNormalization unlift failed for {norm4.shape} -> [1, {c}, {w}]"
    else
      pure norm4
  let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
  let some scaleConst := evalReshape paramShape scale
    | throw s!"evalOnnxNode: InstanceNormalization scale reshape failed for {scale.shape} -> {paramShape.toList}"
  let some biasConst := evalReshape paramShape bias
    | throw s!"evalOnnxNode: InstanceNormalization B reshape failed for {bias.shape} -> {paramShape.toList}"
  let scaled ← evalOnnxCoreBinaryTensor "InstanceNormalization" .mul norm scaleConst
  let y ← evalOnnxCoreBinaryTensor "InstanceNormalization" .add scaled biasConst
  pure { st with env := (outName, y) :: st.env }

/-- Parsed attributes for an ONNX `Resize` node (opset ≥ 11). -/
structure OnnxResizeAttrs where
  mode : String := "nearest"
  hasMode : Bool := false
  coordMode : String := "half_pixel"
  hasCoordMode : Bool := false
  nearestMode : String := "round_prefer_floor"
  hasNearestMode : Bool := false
  hasAntialias : Bool := false
  hasExcludeOutside : Bool := false
  hasKeepAspectRatio : Bool := false
  hasCubicCoeffA : Bool := false
  hasExtrapolationValue : Bool := false
  deriving Repr, BEq, Inhabited

/-- Parse and validate ONNX `Resize` attributes (opset ≥ 11), accepting spec-ignored FLOAT
    `cubic_coeff_a` (only active for `mode = "cubic"`) and `extrapolation_value` (only active for
    `coordinate_transformation_mode = "tf_crop_and_resize"`), while rejecting unsupported modes,
    `axes`, non-zero `antialias`/`exclude_outside`, non-`"stretch"` `keep_aspect_ratio_policy`,
    duplicates, wrong types, or unknown attributes. -/
def parseOnnxResizeAttrsAux (acc : OnnxResizeAttrs) :
    List OnnxAttribute → Except String OnnxResizeAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "mode" =>
      if acc.hasMode then .error "Resize: duplicate 'mode' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Resize: 'mode' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Resize: 'mode' is not valid UTF-8"
        | some s =>
          if s != "nearest" && s != "linear" then
            .error s!"Resize: unsupported mode '{s}' (only 'nearest' and 'linear' supported)"
          else
            parseOnnxResizeAttrsAux { acc with mode := s, hasMode := true } rest
    | "coordinate_transformation_mode" =>
      if acc.hasCoordMode then .error "Resize: duplicate 'coordinate_transformation_mode' attribute"
      else if a.attrType != 0 && a.attrType != 3 then
        .error "Resize: 'coordinate_transformation_mode' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Resize: 'coordinate_transformation_mode' is not valid UTF-8"
        | some s =>
          if s != "half_pixel" && s != "pytorch_half_pixel" && s != "asymmetric" then
            .error s!"Resize: unsupported coordinate_transformation_mode '{s}'"
          else
            parseOnnxResizeAttrsAux { acc with coordMode := s, hasCoordMode := true } rest
    | "nearest_mode" =>
      if acc.hasNearestMode then .error "Resize: duplicate 'nearest_mode' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Resize: 'nearest_mode' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Resize: 'nearest_mode' is not valid UTF-8"
        | some s =>
          if s != "round_prefer_floor" && s != "round_prefer_ceil" && s != "floor" && s != "ceil" then
            .error s!"Resize: unsupported nearest_mode '{s}'"
          else
            parseOnnxResizeAttrsAux { acc with nearestMode := s, hasNearestMode := true } rest
    | "antialias" =>
      if acc.hasAntialias then .error "Resize: duplicate 'antialias' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Resize: 'antialias' must have INT type"
      else if a.i != 0 then .error s!"Resize: unsupported antialias={a.i} (only 0 supported)"
      else parseOnnxResizeAttrsAux { acc with hasAntialias := true } rest
    | "exclude_outside" =>
      if acc.hasExcludeOutside then .error "Resize: duplicate 'exclude_outside' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Resize: 'exclude_outside' must have INT type"
      else if a.i != 0 then .error s!"Resize: unsupported exclude_outside={a.i} (only 0 supported)"
      else parseOnnxResizeAttrsAux { acc with hasExcludeOutside := true } rest
    | "keep_aspect_ratio_policy" =>
      if acc.hasKeepAspectRatio then .error "Resize: duplicate 'keep_aspect_ratio_policy' attribute"
      else if a.attrType != 0 && a.attrType != 3 then
        .error "Resize: 'keep_aspect_ratio_policy' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Resize: 'keep_aspect_ratio_policy' is not valid UTF-8"
        | some s =>
          if s != "stretch" then
            .error s!"Resize: unsupported keep_aspect_ratio_policy '{s}' (only 'stretch' supported)"
          else
            parseOnnxResizeAttrsAux { acc with hasKeepAspectRatio := true } rest
    | "cubic_coeff_a" =>
      if acc.hasCubicCoeffA then .error "Resize: duplicate 'cubic_coeff_a' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "Resize: 'cubic_coeff_a' must have FLOAT type"
      else parseOnnxResizeAttrsAux { acc with hasCubicCoeffA := true } rest
    | "extrapolation_value" =>
      if acc.hasExtrapolationValue then .error "Resize: duplicate 'extrapolation_value' attribute"
      else if a.attrType != 0 && a.attrType != 1 then .error "Resize: 'extrapolation_value' must have FLOAT type"
      else parseOnnxResizeAttrsAux { acc with hasExtrapolationValue := true } rest
    | other =>
      .error s!"Resize: unsupported attribute '{other}'"

/-- Map an exact dyadic sixteenth numerator `n ∈ {0, 1, 3, 4, 8, 9, 12, 16}` (`n / 16`) to its
    exact IEEE-754 binary16 bit pattern (zero `Float`). -/
def dyadicSixteenthToF16 : Nat → UInt16
  | 0  => 0x0000
  | 1  => 0x2c00
  | 3  => 0x3200
  | 4  => 0x3400
  | 8  => 0x3800
  | 9  => 0x3880
  | 12 => 0x3a00
  | 16 => 0x3c00
  | _  => 0x0000

/-- 1D quarter-weight numerator (`w / 4 ∈ {0, 1, 2, 3, 4}`) for linear `2×` edge-padded phase-conv
    resizing along one axis (`scale = 1 → k = 1`, `scale = 2 → k = 3` with `pad = 1`). -/
def resizeLinear1DQuarterWeight (scale : Nat) (isAsymmetric : Bool) (phase tap : Nat) : Nat :=
  if scale == 1 then
    if tap == 0 then 4 else 0
  else if isAsymmetric then
    if phase == 0 then
      if tap == 1 then 4 else 0
    else
      if tap == 1 || tap == 2 then 2 else 0
  else
    -- half_pixel / pytorch_half_pixel
    if phase == 0 then
      if tap == 0 then 1 else if tap == 1 then 3 else 0
    else
      if tap == 1 then 3 else if tap == 2 then 1 else 0

/-- Construct the exact `[C * vy * hx, 1, kh, kw]` depthwise dyadic FP16 bilinear/linear phase-conv
    weight for `Resize(mode="linear")` with `vy, hx ∈ {1, 2}` and `edgePad = true`. -/
def mkResizeLinearWeight (c hx vy : Nat) (isAsymmetric : Bool) : TensorVal UInt16 :=
  let kh := if vy == 2 then 3 else 1
  let kw := if hx == 2 then 3 else 1
  let taps := kh * kw
  let phases := vy * hx
  {
    shape := [c * vy * hx, 1, kh, kw]
    data := fun idx =>
      let tp := idx.val % taps
      let ky := tp / kw
      let kx := tp % kw
      let lane := idx.val / taps
      let ph := lane % phases
      let py := ph / hx
      let px := ph % hx
      let wy := resizeLinear1DQuarterWeight vy isAsymmetric py ky
      let wx := resizeLinear1DQuarterWeight hx isAsymmetric px kx
      dyadicSixteenthToF16 (wy * wx)
  }

/-- Exact bit-preserving nearest-neighbor spatial replication for 4D `[1, c, h, w]` or
    3D `[1, c, w]` (`h = 1, sy = 1`) tensors with positive integer scale factors `(sy, sx)`:
    `y[0, ch, oy, ox] = x[0, ch, oy / sy, ox / sx]` (zero Q15.16 rounding or overflow). -/
def evalResizeNearestTensor (is3D : Bool) (c h w sy sx : Nat)
    (x : TensorVal UInt16) : TensorVal UInt16 :=
  let outH := h * sy
  let outW := w * sx
  let outSh : List Nat := if is3D then [1, c, outW] else [1, c, outH, outW]
  {
    shape := outSh
    data := fun idx =>
      let ox := idx.val % outW
      let rem := idx.val / outW
      let oy := if is3D then 0 else rem % outH
      let ch := if is3D then rem else rem / outH
      let iy := oy / sy
      let ix := ox / sx
      let inIdx := (ch * h + iy) * w + ix
      if hIn : inIdx < shapeProd x.shape then
        x.data ⟨inIdx, hIn⟩
      else
        0x0000
  }

/-- Decode power-of-two spatial scale exponents `(ky, kx)` from ONNX `Resize` `scales` (1D static
    `FLOAT32` or `FP16`) or `sizes` (1D static `INT64`), enforcing unit batch/channel scale. -/
def resolveOnnxResizeScaleExps (st : OnnxEvalState) (is3D : Bool) (c h w : Nat)
    (scalesName? sizesName? : Option String) : Except String (Nat × Nat) := do
  match scalesName?, sizesName? with
  | some sName, none =>
    if let some fSpec := onnxF32EnvLookup st.f32Inits sName then
      if fSpec.shape.length != 1 then
        throw s!"evalOnnxNode: Resize scales '{sName}' must be 1D, got shape {fSpec.shape}"
      if is3D then
        match fSpec.bits.toList with
        | [sN, sC, sW] =>
          match f32BitsExactPow2Log? sN, f32BitsExactPow2Log? sC, f32BitsExactPow2Log? sW with
          | some 0, some 0, some kx => pure (0, kx)
          | _, _, _ => throw s!"evalOnnxNode: Resize 3D FLOAT32 scales must be [1, 1, 2^k]"
        | _ => throw s!"evalOnnxNode: Resize 3D scales expected 3 entries, got {fSpec.bits.size}"
      else
        match fSpec.bits.toList with
        | [sN, sC, sH, sW] =>
          match f32BitsExactPow2Log? sN, f32BitsExactPow2Log? sC,
                f32BitsExactPow2Log? sH, f32BitsExactPow2Log? sW with
          | some 0, some 0, some ky, some kx => pure (ky, kx)
          | _, _, _, _ => throw s!"evalOnnxNode: Resize 4D FLOAT32 scales must be [1, 1, 2^ky, 2^kx]"
        | _ => throw s!"evalOnnxNode: Resize 4D scales expected 4 entries, got {fSpec.bits.size}"
    else if let some hTv := onnxValEnvLookup st.env sName then
      if hTv.shape.length != 1 then
        throw s!"evalOnnxNode: Resize scales '{sName}' must be 1D, got shape {hTv.shape}"
      let n := shapeProd hTv.shape
      let words : Array UInt16 := Array.ofFn (n := n) fun i => hTv.data i
      if is3D then
        match words.toList with
        | [sN, sC, sW] =>
          match f16ExactPow2Log? sN, f16ExactPow2Log? sC, f16ExactPow2Log? sW with
          | some 0, some 0, some kx => pure (0, kx)
          | _, _, _ => throw s!"evalOnnxNode: Resize 3D FP16 scales must be [1, 1, 2^k]"
        | _ => throw s!"evalOnnxNode: Resize 3D scales expected 3 entries, got {words.size}"
      else
        match words.toList with
        | [sN, sC, sH, sW] =>
          match f16ExactPow2Log? sN, f16ExactPow2Log? sC,
                f16ExactPow2Log? sH, f16ExactPow2Log? sW with
          | some 0, some 0, some ky, some kx => pure (ky, kx)
          | _, _, _, _ => throw s!"evalOnnxNode: Resize 4D FP16 scales must be [1, 1, 2^ky, 2^kx]"
        | _ => throw s!"evalOnnxNode: Resize 4D scales expected 4 entries, got {words.size}"
    else
      throw s!"evalOnnxNode: Resize scales '{sName}' must be a static FLOAT32 or FP16 tensor"
  | none, some szName =>
    let some szSpec := onnxInt64EnvLookup st.int64Inits szName
      | throw s!"evalOnnxNode: Resize sizes '{szName}' must be a static INT64 tensor"
    if szSpec.shape.length != 1 then
      throw s!"evalOnnxNode: Resize sizes '{szName}' must be 1D, got shape {szSpec.shape}"
    if is3D then
      match szSpec.values.toList with
      | [oN, oC, oW] =>
        if oN != 1 || oC != (c : Int) || oW <= 0 then
          throw s!"evalOnnxNode: Resize 3D sizes [{oN}, {oC}, {oW}] incompatible with [1, {c}, {w}]"
        let outW := oW.toNat
        if outW % w != 0 then
          throw s!"evalOnnxNode: Resize 3D output width {outW} not a power-of-two multiple of {w}"
        match natExactPow2Log? (outW / w) with
        | some kx => pure (0, kx)
        | none => throw s!"evalOnnxNode: Resize 3D scale {outW / w} is not a power of two"
      | _ => throw s!"evalOnnxNode: Resize 3D sizes expected 3 entries, got {szSpec.values.size}"
    else
      match szSpec.values.toList with
      | [oN, oC, oH, oW] =>
        if oN != 1 || oC != (c : Int) || oH <= 0 || oW <= 0 then
          throw s!"evalOnnxNode: Resize 4D sizes [{oN}, {oC}, {oH}, {oW}] incompatible with [1, {c}, {h}, {w}]"
        let outH := oH.toNat
        let outW := oW.toNat
        if outH % h != 0 || outW % w != 0 then
          throw s!"evalOnnxNode: Resize 4D output ({outH}, {outW}) not a power-of-two multiple of ({h}, {w})"
        match natExactPow2Log? (outH / h), natExactPow2Log? (outW / w) with
        | some ky, some kx => pure (ky, kx)
        | _, _ => throw s!"evalOnnxNode: Resize 4D scales ({outH / h}, {outW / w}) must be powers of two"
      | _ => throw s!"evalOnnxNode: Resize 4D sizes expected 4 entries, got {szSpec.values.size}"
  | _, _ =>
    throw "evalOnnxNode: Resize requires exactly one of 'scales' or 'sizes'"

/-- Return `true` iff `roiName` denotes an absent ONNX `Resize` `roi` input: either the empty
    optional input name `""` or a static empty `[0]` `FLOAT32` tensor in `f32Inits` (emitted by
    opset 11–18 exporters as a `Constant` node or initializer with `shape = [0]`). -/
def isEmptyResizeRoi (f32Inits : OnnxF32InitMap) (roiName : String) : Bool :=
  roiName.isEmpty ||
  match onnxF32EnvLookup f32Inits roiName with
  | some f => f.shape == [0]
  | none => false

/-- Evaluate one ONNX `Resize` node (opset ≥ 11, 4D `[1, C, H, W]` or 3D `[1, C, W]` FP16):
    - `mode = "nearest"`: exact bit-preserving power-of-two spatial replication
      (`evalResizeNearestTensor`, zero Q15.16 rounding or overflow, like
      `Expand`/`Gather`/`Slice`/`Concat`);
    - `mode = "linear"`: `2×` edge-padded dyadic Q15.16 NE `phaseConv` upsampling under
      `"half_pixel"`, `"pytorch_half_pixel"`, or `"asymmetric"` (consistent with `Conv`/`MatMul`). -/
def evalOnnxResize (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 11 then
    throw s!"evalOnnxNode: Resize requires opset >= 11, got {opset}"
  if (nd.inputs.size != 3 && nd.inputs.size != 4) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Resize expects 3 or 4 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxResizeAttrsAux {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let roiName := nd.inputs[1]!
  let scalesName := nd.inputs[2]!
  let sizesName := if nd.inputs.size == 4 then nd.inputs[3]! else ""
  let outName := nd.outputs[0]!
  if !isEmptyResizeRoi st.f32Inits roiName then
    throw s!"evalOnnxNode: Resize non-empty roi '{roiName}' is unsupported"
  let scalesName? : Option String := if scalesName.isEmpty then none else some scalesName
  let sizesName? : Option String := if sizesName.isEmpty then none else some sizesName
  if scalesName?.isSome == sizesName?.isSome then
    throw "evalOnnxNode: Resize requires exactly one of 'scales' or 'sizes'"
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown Resize input tensor '{xName}'"
  let (is3D, c, h, w) ←
    match x.shape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"evalOnnxNode: Resize 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, h, w)
    | [1, c, w] =>
      if c == 0 || w == 0 || c > 65535 || w > 65535 then
        throw s!"evalOnnxNode: Resize 3D input dims out of range [1, {c}, {w}]"
      pure (true, c, 1, w)
    | other =>
      throw s!"evalOnnxNode: Resize expects 4D [1, C, H, W] or 3D [1, C, W] input, got {other}"
  let (ky, kx) ← resolveOnnxResizeScaleExps st is3D c h w scalesName? sizesName?
  let sy := 1 <<< ky
  let sx := 1 <<< kx
  if h * sy > 65535 || w * sx > 65535 then
    throw s!"evalOnnxNode: Resize output spatial dims ({h * sy}, {w * sx}) exceed 65535"
  if ky == 0 && kx == 0 then
    pure { st with env := (outName, x) :: st.env }
  else if attrs.mode == "nearest" then
    let coordNearestOk : Bool :=
      ((attrs.coordMode == "half_pixel" || attrs.coordMode == "pytorch_half_pixel") &&
       (attrs.nearestMode == "round_prefer_floor" || attrs.nearestMode == "round_prefer_ceil")) ||
      (attrs.coordMode == "asymmetric" && attrs.nearestMode == "floor") ||
      (attrs.coordMode == "asymmetric" && attrs.nearestMode == "round_prefer_floor" && ky <= 1 && kx <= 1)
    if !coordNearestOk then
      throw s!"evalOnnxNode: Resize nearest unsupported combination coord='{attrs.coordMode}' nearest='{attrs.nearestMode}' scales=({sy}, {sx})"
    pure { st with env := (outName, evalResizeNearestTensor is3D c h w sy sx x) :: st.env }
  else
    -- mode == "linear"
    if ky > 1 || kx > 1 then
      throw s!"evalOnnxNode: Resize linear requires spatial scales in [1, 2], got ({sy}, {sx})"
    let isAsym := attrs.coordMode == "asymmetric"
    let kh := if sy == 2 then 3 else 1
    let pt := if sy == 2 then 1 else 0
    let kw := if sx == 2 then 3 else 1
    let pl := if sx == 2 then 1 else 0
    let wPhase := mkResizeLinearWeight c sx sy isAsym
    let outSh : List Nat := if is3D then [1, c, w * sx] else [1, c, h * sy, w * sx]
    let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
    match evalCorePhaseConvVal kh kw 1 1 #[pt, pl, pt, pl] c sx sy true .none x wPhase none outTy with
    | some [y] => pure { st with env := (outName, y) :: st.env }
    | _ =>
      throw s!"evalOnnxNode: Resize linear evaluation failed for {x.shape} -> {outSh}"

/-- Parsed attributes for an ONNX `ConvTranspose` node (2D or 1D). -/
structure OnnxConvTransposeAttrs where
  autoPad : String := "NOTSET"
  hasAutoPad : Bool := false
  kernelShape? : Option (Array Int) := none
  strides? : Option (Array Int) := none
  pads? : Option (Array Int) := none
  outputPadding? : Option (Array Int) := none
  outputShape? : Option (Array Int) := none
  dilations? : Option (Array Int) := none
  group? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Parse and validate raw ONNX `ConvTranspose` attributes (2D or 1D), rejecting duplicates,
    wrong types, non-unit dilations, or unknown attributes. -/
def parseOnnxConvTransposeAttrsAux (acc : OnnxConvTransposeAttrs) :
    List OnnxAttribute → Except String OnnxConvTransposeAttrs
  | [] => .ok acc
  | a :: rest =>
    match a.name with
    | "auto_pad" =>
      if acc.hasAutoPad then .error "ConvTranspose: duplicate 'auto_pad' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "ConvTranspose: 'auto_pad' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "ConvTranspose: 'auto_pad' is not valid UTF-8"
        | some s =>
          if s != "NOTSET" && s != "VALID" && s != "SAME_UPPER" && s != "SAME_LOWER" then
            .error s!"ConvTranspose: unsupported auto_pad '{s}'"
          else
            parseOnnxConvTransposeAttrsAux { acc with autoPad := s, hasAutoPad := true } rest
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error "ConvTranspose: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'kernel_shape' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with kernelShape? := some a.ints } rest
    | "strides" =>
      if acc.strides?.isSome then .error "ConvTranspose: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'strides' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with strides? := some a.ints } rest
    | "pads" =>
      if acc.pads?.isSome then .error "ConvTranspose: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'pads' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with pads? := some a.ints } rest
    | "output_padding" =>
      if acc.outputPadding?.isSome then .error "ConvTranspose: duplicate 'output_padding' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'output_padding' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with outputPadding? := some a.ints } rest
    | "output_shape" =>
      if acc.outputShape?.isSome then .error "ConvTranspose: duplicate 'output_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'output_shape' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with outputShape? := some a.ints } rest
    | "dilations" =>
      if acc.dilations?.isSome then .error "ConvTranspose: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "ConvTranspose: 'dilations' must have INTS type"
      else parseOnnxConvTransposeAttrsAux { acc with dilations? := some a.ints } rest
    | "group" =>
      if acc.group?.isSome then .error "ConvTranspose: duplicate 'group' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "ConvTranspose: 'group' must have INT type"
      else if a.i <= 0 then .error s!"ConvTranspose: non-positive group {a.i}"
      else parseOnnxConvTransposeAttrsAux { acc with group? := some a.i.toNat } rest
    | other =>
      .error s!"ConvTranspose: unsupported attribute '{other}'"

/-- Exact integer ceiling division `⌈a / s⌉` for signed `a : Int` and positive `s : Nat`. -/
def ceilDivIntNat (a : Int) (s : Nat) : Int :=
  if a >= 0 then ((a.toNat + s - 1) / s : Int)
  else -(((-a).toNat / s : Nat) : Int)

/-- Resolve one ONNX `ConvTranspose` spatial axis `(outDim, padBegin, padEnd)` from `autoPad`,
    explicit `pads?`, `outputShape?`, and `outputPadding`. -/
def resolveOnnxConvTransposeAxisGeom (axisLabel autoPad : String) (inDim k s outPad : Nat)
    (padPair? : Option (Nat × Nat)) (outShape? : Option Nat) :
    Except String (Nat × Nat × Nat) := do
  if inDim == 0 || k == 0 || s == 0 then
    throw s!"ConvTranspose: non-positive {axisLabel} dims in={inDim} k={k} s={s}"
  if outPad >= s then
    throw s!"ConvTranspose: {axisLabel} output_padding={outPad} must be < stride={s}"
  let fullSpan := s * (inDim - 1) + outPad + k
  match outShape? with
  | some oDim =>
    if padPair?.isSome then
      throw s!"ConvTranspose: cannot specify both 'output_shape' and 'pads'"
    if oDim == 0 || oDim > fullSpan then
      throw s!"ConvTranspose: {axisLabel} output_shape={oDim} invalid for span {fullSpan}"
    let totalPad := fullSpan - oDim
    if autoPad == "VALID" && totalPad != 0 then
      throw s!"ConvTranspose: {axisLabel} auto_pad='VALID' conflicts with output_shape={oDim}"
    if autoPad == "SAME_UPPER" then
      let pB := totalPad / 2
      pure (oDim, pB, totalPad - pB)
    else
      let pE := totalPad / 2
      pure (oDim, totalPad - pE, pE)
  | none =>
    if autoPad == "NOTSET" then
      let (pB, pE) := padPair?.getD (0, 0)
      if fullSpan <= pB + pE then
        throw s!"ConvTranspose: {axisLabel} pads ({pB}, {pE}) exceed span {fullSpan}"
      pure (fullSpan - pB - pE, pB, pE)
    else if padPair?.isSome then
      throw s!"ConvTranspose: cannot specify both auto_pad='{autoPad}' and explicit 'pads'"
    else if autoPad == "VALID" then
      pure (fullSpan, 0, 0)
    else
      -- SAME_UPPER / SAME_LOWER
      let oDim := inDim * s
      if oDim > fullSpan then
        throw s!"ConvTranspose: {axisLabel} auto_pad='{autoPad}' target {oDim} > span {fullSpan}"
      let totalPad := fullSpan - oDim
      if autoPad == "SAME_UPPER" then
        let pB := totalPad / 2
        pure (oDim, pB, totalPad - pB)
      else
        let pE := totalPad / 2
        pure (oDim, totalPad - pE, pE)

/-- Compute minimal forward polyphase conv axis parameters `(kF, pBeginF, pEndF, qConv)` for one
    ONNX `ConvTranspose` spatial axis `(inDim, k, s, padBegin, outDim)` within hardware kernel
    cap `maxK`, guaranteeing `qConv * s ≥ outDim` and H16 `kF = 2, pBeginF = 0` overhang safety. -/
def resolveConvTransposePolyphaseAxis (axisLabel : String) (inDim k s padBegin outDim maxK : Nat) :
    Except String (Nat × Nat × Nat × Nat) := do
  let qOut := (outDim + s - 1) / s
  let dMin : Int := ceilDivIntNat ((padBegin : Int) - ((k - 1 : Nat) : Int)) s
  let dMax : Nat := (padBegin + s - 1) / s
  let pB0 : Nat := if dMin < 0 then (-dMin).toNat else 0
  let kF0 : Nat := pB0 + dMax + 1
  let (pB1, kF1) : Nat × Nat :=
    if kF0 == 2 && pB0 == 0 && (qOut - 1) + 2 > inDim then (1, 3) else (pB0, kF0)
  let pE1Int : Int := ((qOut + kF1 - 1 : Nat) : Int) - ((inDim + pB1 : Nat) : Int)
  let pE1 : Nat := if pE1Int < 0 then 0 else pE1Int.toNat
  let qConv := inDim + pB1 + pE1 - kF1 + 1
  if kF1 == 0 || kF1 > maxK then
    throw s!"ConvTranspose: {axisLabel} polyphase kernel size {kF1} outside 1..{maxK}"
  if pB1 >= kF1 || pE1 >= kF1 || inDim + pB1 + pE1 < kF1 then
    throw s!"ConvTranspose: {axisLabel} polyphase padding ({pB1}, {pE1}) invalid for kF={kF1}, in={inDim}"
  if qConv == 0 || qConv * s > 65535 then
    throw s!"ConvTranspose: {axisLabel} polyphase output dim {qConv * s} out of range 1..65535"
  pure (kF1, pB1, pE1, qConv)

/-- Build the polyphase forward weight tensor `[Cout * vy * hx, cinW, kFy, kFx]` from ONNX 2D
    `ConvTranspose` weight `w` of shape `[Cin, Cout / groups, kH, kW]`. -/
def mkConvTranspose2DPhaseWeight (cout cinW kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF : Nat)
    (isDw : Bool) (w : TensorVal UInt16) : TensorVal UInt16 :=
  let coutLocal := if isDw then 1 else cout
  let tapsF := kFy * kFx
  let phases := sy * sx
  let nW := shapeProd w.shape
  {
    shape := [cout * sy * sx, cinW, kFy, kFx]
    data := fun idx =>
      let tp := idx.val % tapsF
      let ty := tp / kFx
      let tx := tp % kFx
      let rem1 := idx.val / tapsF
      let ci := rem1 % cinW
      let lane := rem1 / cinW
      let co := lane / phases
      let ph := lane % phases
      let py := ph / sx
      let px := ph % sx
      let dyInt : Int := (ty : Int) - (pTF : Int)
      let dxInt : Int := (tx : Int) - (pLF : Int)
      let kyInt : Int := (py : Int) + (pT_orig : Int) - dyInt * (sy : Int)
      let kxInt : Int := (px : Int) + (pL_orig : Int) - dxInt * (sx : Int)
      if 0 ≤ kyInt && kyInt < (kH : Int) && 0 ≤ kxInt && kxInt < (kW : Int) then
        let inCh := if isDw then co else ci
        let coLoc := if isDw then 0 else co
        let flatW := ((inCh * coutLocal + coLoc) * kH + kyInt.toNat) * kW + kxInt.toNat
        if hi : flatW < nW then w.data ⟨flatW, hi⟩ else 0x0000
      else
        0x0000
  }

/-- Build the polyphase forward weight tensor `[Cout * sx, cinW, kFy, kFx]` (either `1 × kF` or
    `kF × 1` when `transposeH = true`) from ONNX 1D `ConvTranspose` weight `w` of shape
    `[Cin, Cout / groups, kW]`. -/
def mkConvTranspose1DPhaseWeight (cout cinW kW sx pL_orig kF pLF : Nat)
    (isDw transposeH : Bool) (w : TensorVal UInt16) : TensorVal UInt16 :=
  let coutLocal := if isDw then 1 else cout
  let sh : List Nat := if transposeH then [cout * sx, cinW, kF, 1] else [cout * sx, cinW, 1, kF]
  let nW := shapeProd w.shape
  {
    shape := sh
    data := fun idx =>
      let tx := idx.val % kF
      let rem1 := idx.val / kF
      let ci := rem1 % cinW
      let lane := rem1 / cinW
      let co := lane / sx
      let px := lane % sx
      let dxInt : Int := (tx : Int) - (pLF : Int)
      let kxInt : Int := (px : Int) + (pL_orig : Int) - dxInt * (sx : Int)
      if 0 ≤ kxInt && kxInt < (kW : Int) then
        let inCh := if isDw then co else ci
        let coLoc := if isDw then 0 else co
        let flatW := (inCh * coutLocal + coLoc) * kW + kxInt.toNat
        if hi : flatW < nW then w.data ⟨flatW, hi⟩ else 0x0000
      else
        0x0000
  }

/-- Replicate per-channel bias `[Cout]` across `phases` into `[Cout * phases]`. -/
def expandConvTransposeBias (cout phases : Nat) (b : TensorVal UInt16) : TensorVal UInt16 :=
  let nB := shapeProd b.shape
  {
    shape := [cout * phases]
    data := fun idx =>
      let co := idx.val / phases
      if hi : co < nB then b.data ⟨co, hi⟩ else 0x0000
  }

/-- Evaluate one ONNX 2D `ConvTranspose` node (`[1, Cin, Hin, Win]`, weight `[Cin, Cout/g, kH, kW]`,
    optional bias `[Cout]`, strides `sy, sx ∈ {1, 2}`, `group ∈ {1, Cin}`) via exact polyphase
    `evalCorePhaseConvVal` (plus optional `evalSlice` when `qConv * s > outDim`). -/
def evalOnnxConvTranspose2D (attrs : OnnxConvTransposeAttrs) (x w : TensorVal UInt16)
    (b? : Option (TensorVal UInt16)) : Except String (TensorVal UInt16) := do
  match x.shape, w.shape with
  | [1, cin, hin, win], [cinW, coutPerG, kH, kW] =>
    if cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0 then
      throw s!"evalOnnxNode: ConvTranspose 2D non-positive dims x={x.shape} w={w.shape}"
    if cin > 65535 || hin > 65535 || win > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 2D input dims exceed 65535 x={x.shape}"
    if cinW != cin then
      throw s!"evalOnnxNode: ConvTranspose 2D weight dim 0 ({cinW}) != input channels ({cin})"
    if let some ks := attrs.kernelShape? then
      match ks.toList with
      | [khA, kwA] =>
        if khA != (kH : Int) || kwA != (kW : Int) then
          throw s!"evalOnnxNode: ConvTranspose 2D kernel_shape [{khA}, {kwA}] != [{kH}, {kW}]"
      | _ => throw s!"evalOnnxNode: ConvTranspose 2D kernel_shape expected 2 ints, got {ks.size}"
    if let some ds := attrs.dilations? then
      match ds.toList with
      | [1, 1] => pure ()
      | _ => throw s!"evalOnnxNode: ConvTranspose 2D unsupported dilations {ds.toList} (only [1, 1] supported)"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    if cout == 0 || cout > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 2D output channels {cout} out of range 1..65535"
    if !(groups == 1 || (groups == cin && cout == cin)) then
      throw s!"evalOnnxNode: ConvTranspose 2D unsupported group={groups} for cin={cin} cout={cout}"
    if let some b := b? then
      if b.shape != [cout] then
        throw s!"evalOnnxNode: ConvTranspose 2D bias shape {b.shape} != [{cout}]"
    let (sy, sx) ←
      match attrs.strides? with
      | none => pure (1, 1)
      | some st =>
        match st.toList with
        | [s0, s1] =>
          if (s0 != 1 && s0 != 2) || (s1 != 1 && s1 != 2) then
            throw s!"evalOnnxNode: ConvTranspose 2D unsupported strides [{s0}, {s1}] (only 1 or 2 supported)"
          pure (s0.toNat, s1.toNat)
        | _ => throw s!"evalOnnxNode: ConvTranspose 2D strides expected 2 ints, got {st.size}"
    let (opY, opX) ←
      match attrs.outputPadding? with
      | none => pure (0, 0)
      | some op =>
        match op.toList with
        | [o0, o1] =>
          if o0 < 0 || o1 < 0 then
            throw s!"evalOnnxNode: ConvTranspose 2D negative output_padding [{o0}, {o1}]"
          pure (o0.toNat, o1.toNat)
        | _ => throw s!"evalOnnxNode: ConvTranspose 2D output_padding expected 2 ints, got {op.size}"
    let (padY?, padX?) ←
      match attrs.pads? with
      | none => pure (none, none)
      | some ps =>
        match ps.toList with
        | [pt, pl, pb, pr] =>
          if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
            throw s!"evalOnnxNode: ConvTranspose 2D negative pads [{pt}, {pl}, {pb}, {pr}]"
          pure (some (pt.toNat, pb.toNat), some (pl.toNat, pr.toNat))
        | _ => throw s!"evalOnnxNode: ConvTranspose 2D pads expected 4 ints, got {ps.size}"
    let (outShapeY?, outShapeX?) ←
      match attrs.outputShape? with
      | none => pure (none, none)
      | some os =>
        match os.toList with
        | [oh, ow] =>
          if oh <= 0 || ow <= 0 then
            throw s!"evalOnnxNode: ConvTranspose 2D non-positive output_shape [{oh}, {ow}]"
          pure (some oh.toNat, some ow.toNat)
        | _ => throw s!"evalOnnxNode: ConvTranspose 2D output_shape expected 2 ints, got {os.size}"
    let (outH, pT_orig, _) ← resolveOnnxConvTransposeAxisGeom "H" attrs.autoPad hin kH sy opY padY? outShapeY?
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outH > 65535 || outW > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 2D output dims ({outH}, {outW}) exceed 65535"
    let (kFy, pTF, pBF, qConvY) ← resolveConvTransposePolyphaseAxis "H" hin kH sy pT_orig outH 16
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 8
    let isDw := groups == cin && cout == cin && cin > 1
    let (kFx, pLF, pRF) :=
      if isDw && kFy == 1 && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
    let cinWPhase := if isDw then 1 else cin
    let wPhase := mkConvTranspose2DPhaseWeight cout cinWPhase kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF isDw w
    let bPhase? := b?.map (expandConvTransposeBias cout (sy * sx))
    let phaseH := qConvY * sy
    let phaseW := qConvX * sx
    let outTyPhase : TensorType := { shape := #[1, cout, phaseH, phaseW], dtype := .fp16 }
    match evalCorePhaseConvVal kFy kFx 1 1 #[pTF, pLF, pBF, pRF] groups sx sy false .none x wPhase bPhase? outTyPhase with
    | some [yFull] =>
      if phaseH == outH && phaseW == outW then
        pure yFull
      else
        match evalSlice #[0, 0, 0, 0] #[1, cout, outH, outW] #[1, 1, 1, 1] yFull with
        | some y => pure y
        | none => throw s!"evalOnnxNode: ConvTranspose 2D output slice failed {yFull.shape} -> [1, {cout}, {outH}, {outW}]"
    | _ =>
      throw s!"evalOnnxNode: ConvTranspose 2D evaluation failed for {x.shape} * {w.shape} -> [1, {cout}, {outH}, {outW}]"
  | _, _ =>
    throw s!"evalOnnxNode: ConvTranspose 2D expects 4D input and weight, got x={x.shape} w={w.shape}"

/-- Evaluate one ONNX 1D `ConvTranspose` node (`[1, Cin, Win]`, weight `[Cin, Cout/g, kW]`,
    optional bias `[Cout]`, stride `sx ∈ {1, 2}` dense/depthwise via `evalCorePhaseConvVal`, or
    dense `3 ≤ sx ≤ 128` via `evalCoreConvVal` + reshape/transpose/reshape + optional slice). -/
def evalOnnxConvTranspose1D (attrs : OnnxConvTransposeAttrs) (x w : TensorVal UInt16)
    (b? : Option (TensorVal UInt16)) : Except String (TensorVal UInt16) := do
  match x.shape, w.shape with
  | [1, cin, win], [cinW, coutPerG, kW] =>
    if cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0 then
      throw s!"evalOnnxNode: ConvTranspose 1D non-positive dims x={x.shape} w={w.shape}"
    if cin > 65535 || win > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 1D input dims exceed 65535 x={x.shape}"
    if cinW != cin then
      throw s!"evalOnnxNode: ConvTranspose 1D weight dim 0 ({cinW}) != input channels ({cin})"
    if let some ks := attrs.kernelShape? then
      match ks.toList with
      | [kwA] =>
        if kwA != (kW : Int) then
          throw s!"evalOnnxNode: ConvTranspose 1D kernel_shape [{kwA}] != [{kW}]"
      | _ => throw s!"evalOnnxNode: ConvTranspose 1D kernel_shape expected 1 int, got {ks.size}"
    if let some ds := attrs.dilations? then
      match ds.toList with
      | [1] => pure ()
      | _ => throw s!"evalOnnxNode: ConvTranspose 1D unsupported dilations {ds.toList} (only [1] supported)"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    if cout == 0 || cout > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 1D output channels {cout} out of range 1..65535"
    if !(groups == 1 || (groups == cin && cout == cin)) then
      throw s!"evalOnnxNode: ConvTranspose 1D unsupported group={groups} for cin={cin} cout={cout}"
    if let some b := b? then
      if b.shape != [cout] then
        throw s!"evalOnnxNode: ConvTranspose 1D bias shape {b.shape} != [{cout}]"
    let sx ←
      match attrs.strides? with
      | none => pure 1
      | some st =>
        match st.toList with
        | [s0] =>
          if s0 <= 0 || s0 > 128 then
            throw s!"evalOnnxNode: ConvTranspose 1D unsupported stride [{s0}] (expected 1..128)"
          pure s0.toNat
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D strides expected 1 int, got {st.size}"
    let opX ←
      match attrs.outputPadding? with
      | none => pure 0
      | some op =>
        match op.toList with
        | [o0] =>
          if o0 < 0 then
            throw s!"evalOnnxNode: ConvTranspose 1D negative output_padding [{o0}]"
          pure o0.toNat
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D output_padding expected 1 int, got {op.size}"
    let padX? ←
      match attrs.pads? with
      | none => pure none
      | some ps =>
        match ps.toList with
        | [pl, pr] =>
          if pl < 0 || pr < 0 then
            throw s!"evalOnnxNode: ConvTranspose 1D negative pads [{pl}, {pr}]"
          pure (some (pl.toNat, pr.toNat))
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D pads expected 2 ints, got {ps.size}"
    let outShapeX? ←
      match attrs.outputShape? with
      | none => pure none
      | some os =>
        match os.toList with
        | [ow] =>
          if ow <= 0 then
            throw s!"evalOnnxNode: ConvTranspose 1D non-positive output_shape [{ow}]"
          pure (some ow.toNat)
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D output_shape expected 1 int, got {os.size}"
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outW > 65535 then
      throw s!"evalOnnxNode: ConvTranspose 1D output width {outW} exceeds 65535"
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16
    let isDw := groups == cin && cout == cin && cin > 1
    if sx == 1 || sx == 2 then
      let (kFx, pLF, pRF) := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let bPhase? := b?.map (expandConvTransposeBias cout sx)
      let phaseW := qConvX * sx
      if kFx <= 8 then
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false w
        let outTyPhase : TensorType := { shape := #[1, cout, phaseW], dtype := .fp16 }
        match evalCorePhaseConvVal 1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 false .none x wPhase bPhase? outTyPhase with
        | some [yFull] =>
          if phaseW == outW then pure yFull
          else match evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] yFull with
            | some y => pure y
            | none => throw s!"evalOnnxNode: ConvTranspose 1D slice failed {yFull.shape} -> [1, {cout}, {outW}]"
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D evaluation failed for {x.shape} * {w.shape}"
      else
        -- 9 ≤ kFx ≤ 16: H-axis transposed [1, Cin, Win, 1] with vy = sx, hx = 1
        let some x4 := evalReshape #[1, cin, 1, win] x
          | throw s!"evalOnnxNode: ConvTranspose 1D lift failed for {x.shape}"
        let some xT := evalTranspose #[0, 1, 3, 2] x4
          | throw s!"evalOnnxNode: ConvTranspose 1D input transpose failed for {x4.shape}"
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true w
        let outTyT : TensorType := { shape := #[1, cout, phaseW, 1], dtype := .fp16 }
        match evalCorePhaseConvVal kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx false .none xT wPhase bPhase? outTyT with
        | some [yTFull] =>
          let yTSliced ←
            if phaseW == outW then pure yTFull
            else match evalSlice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1] yTFull with
              | some ys => pure ys
              | none => throw s!"evalOnnxNode: ConvTranspose 1D H-slice failed {yTFull.shape}"
          let some y4 := evalTranspose #[0, 1, 3, 2] yTSliced
            | throw s!"evalOnnxNode: ConvTranspose 1D output transpose failed for {yTSliced.shape}"
          match evalReshape #[1, cout, outW] y4 with
          | some y => pure y
          | none => throw s!"evalOnnxNode: ConvTranspose 1D unlift failed for {y4.shape}"
        | _ => throw s!"evalOnnxNode: ConvTranspose 1D extended evaluation failed for {x.shape} * {w.shape}"
    else
      -- General 1D stride 3 ≤ sx ≤ 128 (dense only): [Cout*sx] forward conv + [1, Cout, sx, Q] -> [1, Cout, Q, sx] -> [1, Cout, Q*sx]
      if groups != 1 then
        throw s!"evalOnnxNode: ConvTranspose 1D stride={sx} > 2 requires group=1, got {groups}"
      let coutExp := cout * sx
      if coutExp > 65535 then
        throw s!"evalOnnxNode: ConvTranspose 1D expanded channels {coutExp} exceed 65535"
      let some x4 := evalReshape #[1, cin, 1, win] x
        | throw s!"evalOnnxNode: ConvTranspose 1D lift failed for {x.shape}"
      let bExp? := b?.map (expandConvTransposeBias cout sx)
      let yConv4 ←
        if kFx0 <= 8 then
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false w
          let outTy4 : TensorType := { shape := #[1, coutExp, 1, qConvX], dtype := .fp16 }
          match evalCoreConvVal 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 .none x4 wExp bExp? outTy4 with
          | some [yc] => pure yc
          | _ => throw s!"evalOnnxNode: ConvTranspose 1D stride-{sx} conv failed for {x.shape} * {w.shape}"
        else
          let some xT := evalTranspose #[0, 1, 3, 2] x4
            | throw s!"evalOnnxNode: ConvTranspose 1D input transpose failed for {x4.shape}"
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true w
          let outTyT : TensorType := { shape := #[1, coutExp, qConvX, 1], dtype := .fp16 }
          match evalCoreConvVal kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 .none xT wExp bExp? outTyT with
          | some [yT] =>
            match evalTranspose #[0, 1, 3, 2] yT with
            | some yc => pure yc
            | none => throw s!"evalOnnxNode: ConvTranspose 1D stride-{sx} conv transpose failed"
          | _ => throw s!"evalOnnxNode: ConvTranspose 1D stride-{sx} extended conv failed for {x.shape} * {w.shape}"
      let some y4Ph := evalReshape #[1, cout, sx, qConvX] yConv4
        | throw s!"evalOnnxNode: ConvTranspose 1D phase reshape failed {yConv4.shape}"
      let some y4Tr := evalTranspose #[0, 1, 3, 2] y4Ph
        | throw s!"evalOnnxNode: ConvTranspose 1D phase transpose failed {y4Ph.shape}"
      let phaseW := qConvX * sx
      let some y3Full := evalReshape #[1, cout, phaseW] y4Tr
        | throw s!"evalOnnxNode: ConvTranspose 1D phase unreshape failed {y4Tr.shape}"
      if phaseW == outW then
        pure y3Full
      else
        match evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full with
        | some y => pure y
        | none => throw s!"evalOnnxNode: ConvTranspose 1D final slice failed {y3Full.shape} -> [1, {cout}, {outW}]"
  | _, _ =>
    throw s!"evalOnnxNode: ConvTranspose 1D expects 3D input and weight, got x={x.shape} w={w.shape}"

/-- Evaluate one ONNX `ConvTranspose` node (opset ≥ 1, 2D `[1, C, H, W]` or 1D `[1, C, W]` FP16)
    with static FP16 weight and optional static FP16 bias using Q15.16 NE `phaseConv` / `conv`
    semantics (consistent with `Conv`/`MatMul`). -/
def evalOnnxConvTranspose (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: ConvTranspose expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxConvTransposeAttrsAux {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env xName
    | throw s!"evalOnnxNode: unknown ConvTranspose input tensor '{xName}'"
  let some w := onnxValEnvLookup st.env wName
    | throw s!"evalOnnxNode: unknown ConvTranspose weight tensor '{wName}'"
  let b? ← match bName? with
    | none => pure none
    | some bn =>
      match onnxValEnvLookup st.env bn with
      | some b => pure (some b)
      | none => throw s!"evalOnnxNode: unknown ConvTranspose bias tensor '{bn}'"
  let y ←
    if x.shape.length == 4 then
      evalOnnxConvTranspose2D attrs x w b?
    else if x.shape.length == 3 then
      evalOnnxConvTranspose1D attrs x w b?
    else
      throw s!"evalOnnxNode: ConvTranspose expects 4D [1, C, H, W] or 3D [1, C, W] input, got {x.shape}"
  pure { st with env := (outName, y) :: st.env }

/-- Exact FP16 binary16 constants for 4-fold tent reduction of `Cos` and `Sin`:
    `π/2 = 0x3e48 (1.5703125)`, `π = 0x4248 (3.140625)`,
    `2π = 0x4648 (6.28125)`, `4π = 0x4a48 (12.5625)` (all finite `neNorm`-invariant). -/
def f16HalfPiBits : UInt16 := 0x3e48
def f16PiBits : UInt16 := 0x4248
def f16TwoPiBits : UInt16 := 0x4648
def f16FourPiBits : UInt16 := 0x4a48

/-- Evaluate 4-fold tent-reduced cosine on `x` over `[-8π, +8π]` using exact ANE PE unary ops
    and the odd-symmetric `LutSpec.sinHalfPi` NE LUT:
    `a = |x|`, `b = |a - 4π|`, `c = |b - 2π|`, `d = |c - π|`, `e = d - π/2`, `y = sinHalfPi(e)`. -/
def evalOnnxCosTensor (opName : String) (x : TensorVal UInt16) :
    Except String (TensorVal UInt16) := do
  let a ← evalOnnxCoreUnaryTensor opName .abs x
  let b0 ← evalOnnxCoreUnaryTensor opName (.scalarSub f16FourPiBits) a
  let b ← evalOnnxCoreUnaryTensor opName .abs b0
  let c0 ← evalOnnxCoreUnaryTensor opName (.scalarSub f16TwoPiBits) b
  let c ← evalOnnxCoreUnaryTensor opName .abs c0
  let d0 ← evalOnnxCoreUnaryTensor opName (.scalarSub f16PiBits) c
  let d ← evalOnnxCoreUnaryTensor opName .abs d0
  let e ← evalOnnxCoreUnaryTensor opName (.scalarSub f16HalfPiBits) d
  evalOnnxCoreLutTensor opName (.lut .sinHalfPi) e

/-- Evaluate one ONNX `Cos` node (opset ≥ 7, 1 input `[X]`, 1 output `[Y]`, 0 attributes)
    over 4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[M, K]` FP16 tensors via exact zero-`Float`
    4-fold tent reduction over `[-8π, +8π]` followed by the `LutSpec.sinHalfPi` NE LUT. -/
def evalOnnxCos (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 7 then
    throw s!"evalOnnxNode: Cos requires opset >= 7, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Cos expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Cos expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Cos input tensor '{inName}'"
  let y ← evalOnnxCosTensor "Cos" x
  pure { st with env := (outName, y) :: st.env }

/-- Evaluate one ONNX `Sin` node (opset ≥ 7, 1 input `[X]`, 1 output `[Y]`, 0 attributes)
    over 4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[M, K]` FP16 tensors via phase shift
    `x' = x - π/2` followed by exact zero-`Float` 4-fold tent reduction (`Cos(x - π/2)`,
    exact over `[-7.5π, +8.5π]`) and the `LutSpec.sinHalfPi` NE LUT. -/
def evalOnnxSin (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 7 then
    throw s!"evalOnnxNode: Sin requires opset >= 7, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Sin expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"evalOnnxNode: Sin expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env inName
    | throw s!"evalOnnxNode: unknown Sin input tensor '{inName}'"
  let xShift ← evalOnnxCoreUnaryTensor "Sin" (.scalarSub f16HalfPiBits) x
  let y ← evalOnnxCosTensor "Sin" xShift
  pure { st with env := (outName, y) :: st.env }

/-- Parse and validate attributes of a dilated ONNX 1D `Conv` node (allowing any positive
    `dilations = [d]`, `d ≥ 1`, while preserving strict rejection of unknown, duplicate,
    wrong-typed, or non-positive attributes). -/
def parseOnnxConv1DDilatedAttrsAux : List OnnxAttribute → OnnxConv1DAttrs → Except String OnnxConv1DAttrs
  | [], acc => .ok acc
  | a :: rest, acc =>
    match a.name with
    | "auto_pad" =>
      if acc.hasAutoPad then .error "Conv1D: duplicate 'auto_pad' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Conv1D: 'auto_pad' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Conv1D: 'auto_pad' is not valid UTF-8"
        | some s =>
          if s != "NOTSET" && s != "VALID" && s != "SAME_UPPER" && s != "SAME_LOWER" then
            .error s!"Conv1D: unsupported auto_pad '{s}'"
          else
            parseOnnxConv1DDilatedAttrsAux rest { acc with autoPad := s, hasAutoPad := true }
    | "kernel_shape" =>
      if acc.kernelShape?.isSome then .error "Conv1D: duplicate 'kernel_shape' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'kernel_shape' must have INTS type"
      else match a.ints.toList with
        | [k] =>
          if k <= 0 then .error s!"Conv1D: non-positive kernel_shape [{k}]"
          else parseOnnxConv1DDilatedAttrsAux rest { acc with kernelShape? := some k.toNat }
        | _ => .error s!"Conv1D: 1D kernel_shape expected 1 int, got {a.ints.size}"
    | "strides" =>
      if acc.stride?.isSome then .error "Conv1D: duplicate 'strides' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'strides' must have INTS type"
      else match a.ints.toList with
        | [s] =>
          if s <= 0 then .error s!"Conv1D: non-positive strides [{s}]"
          else parseOnnxConv1DDilatedAttrsAux rest { acc with stride? := some s.toNat }
        | _ => .error s!"Conv1D: 1D strides expected 1 int, got {a.ints.size}"
    | "pads" =>
      if acc.pads?.isSome then .error "Conv1D: duplicate 'pads' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'pads' must have INTS type"
      else match a.ints.toList with
        | [pl, pr] =>
          if pl < 0 || pr < 0 then .error s!"Conv1D: negative pads [{pl}, {pr}]"
          else parseOnnxConv1DDilatedAttrsAux rest { acc with pads? := some (pl.toNat, pr.toNat) }
        | _ => .error s!"Conv1D: 1D pads expected 2 ints, got {a.ints.size}"
    | "dilations" =>
      if acc.dilation?.isSome then .error "Conv1D: duplicate 'dilations' attribute"
      else if a.attrType != 0 && a.attrType != 7 then .error "Conv1D: 'dilations' must have INTS type"
      else match a.ints.toList with
        | [d] =>
          if d <= 0 then .error s!"Conv1D: non-positive dilations [{d}]"
          else parseOnnxConv1DDilatedAttrsAux rest { acc with dilation? := some d.toNat }
        | _ => .error s!"Conv1D: 1D dilations expected 1 int, got {a.ints.size}"
    | "group" =>
      if acc.group?.isSome then .error "Conv1D: duplicate 'group' attribute"
      else if a.attrType != 0 && a.attrType != 2 then .error "Conv1D: 'group' must have INT type"
      else if a.i <= 0 then .error s!"Conv1D: non-positive group {a.i}"
      else parseOnnxConv1DDilatedAttrsAux rest { acc with group? := some a.i.toNat }
    | other => .error s!"Conv1D: unsupported attribute '{other}'"

/-- Parse dilated ONNX 1D `Conv` attributes into a validated `OnnxConv1DAttrs`. -/
def parseOnnxConv1DDilatedAttrs (attrs : List OnnxAttribute) : Except String OnnxConv1DAttrs :=
  parseOnnxConv1DDilatedAttrsAux attrs {}

/-- Evaluate one dilated FP16 3D ONNX 1D-`Conv` node (`dilations = [d]`, `d ≥ 2`, `1 ≤ K ≤ 16`,
    `group ∈ {1, Cin}`, `[1, Cin, Win] * [Cout, Cin/g, K] -> [1, Cout, Wout]`) using exact
    zero-`Float` Q15.16 `macProd`/`macAdd`/`biasToQ15`/`q15ToFp16` in `(ci, kx)` accumulation
    order matching `Machine.evalNeConvPixel` bit-for-bit. -/
def evalOnnxConv1DDilated (fp16Inits : List OnnxInitSpec) (env : OnnxValEnv) (nd : OnnxNode) :
    Except String OnnxValEnv := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: dilated Conv1D expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw "evalOnnxNode: dilated Conv1D output name is empty"
  if (onnxValEnvLookup env outName).isSome then
    throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
  let some x := onnxValEnvLookup env xName
    | throw s!"evalOnnxNode: unknown dilated Conv1D input tensor '{xName}'"
  if (onnxFp16InitLookup fp16Inits wName).isNone then
    throw s!"evalOnnxNode: dilated Conv1D weight '{wName}' must be a static FP16 initializer"
  let some w := onnxValEnvLookup env wName
    | throw s!"evalOnnxNode: unknown dilated Conv1D weight tensor '{wName}'"
  let b? ← match bName? with
    | none => pure none
    | some bn =>
      if (onnxFp16InitLookup fp16Inits bn).isNone then
        throw s!"evalOnnxNode: dilated Conv1D bias '{bn}' must be a static FP16 initializer"
      match onnxValEnvLookup env bn with
      | some b => pure (some b)
      | none => throw s!"evalOnnxNode: unknown dilated Conv1D bias tensor '{bn}'"
  let attrs ← parseOnnxConv1DDilatedAttrs nd.attributes.toList
  let d := attrs.dilation?.getD 1
  if d < 2 then
    throw s!"evalOnnxNode: dilated Conv1D requires dilation >= 2, got {d}"
  match x.shape, w.shape with
  | [1, cin, win], [cout, cinW, k] =>
    if cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || k > 16 then
      throw s!"evalOnnxNode: dilated Conv1D invalid dims x={x.shape} w={w.shape} (require 1 <= K <= 16)"
    if cin > 65535 || win > 65535 || cout > 65535 then
      throw s!"evalOnnxNode: dilated Conv1D dims exceed 65535 x={x.shape} w={w.shape}"
    if let some kA := attrs.kernelShape? then
      if kA != k then
        throw s!"evalOnnxNode: dilated Conv1D kernel_shape [{kA}] != [{k}]"
    let groups := attrs.group?.getD 1
    if !(groups == 1 || (groups == cin && cout == cin && cin > 1)) ||
       cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
      throw s!"evalOnnxNode: dilated Conv1D invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
    if let some b := b? then
      if b.shape != [cout] then
        throw s!"evalOnnxNode: dilated Conv1D bias shape {b.shape} != [{cout}]"
    let s := attrs.stride?.getD 1
    if s == 0 then
      throw s!"evalOnnxNode: dilated Conv1D non-positive stride {s}"
    let effK := (k - 1) * d + 1
    let (pl, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0))
      else if attrs.pads?.isSome then
        throw s!"evalOnnxNode: dilated Conv1D cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
      else if attrs.autoPad == "VALID" then
        pure (0, 0)
      else
        let ow := (win + s - 1) / s
        let needed := (ow - 1) * s + effK
        let padW := if needed > win then needed - win else 0
        if attrs.autoPad == "SAME_UPPER" then
          let pl := padW / 2
          pure (pl, padW - pl)
        else
          let pr := padW / 2
          pure (padW - pr, pr)
    if win + pl + pr < effK then
      throw s!"evalOnnxNode: dilated Conv1D padded input ({win}+{pl}+{pr}) smaller than effective kernel ({effK})"
    let wout := (win + pl + pr - effK) / s + 1
    if wout == 0 || wout > 65535 then
      throw s!"evalOnnxNode: dilated Conv1D output width {wout} out of range [1, 65535]"
    let isDw := groups == cin && cout == cin && cin > 1
    let readIn (ch ix : Nat) : UInt16 :=
      let flat := ch * win + ix
      if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
    let weightAt (oc ci kx : Nat) : UInt16 :=
      let flat := (oc * cinW + ci) * k + kx
      if hFlat : flat < shapeProd w.shape then w.data ⟨flat, hFlat⟩ else 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match b? with
      | none => 0x0000
      | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000
    let y : TensorVal UInt16 := {
      shape := [1, cout, wout]
      data := fun idx =>
        let oc := idx.val / wout
        let ox := idx.val % wout
        let acc0 := Machine.biasToQ15 (biasAt oc)
        let acc := (List.range cinW).foldl (fun accCi ci =>
          let inCh := if isDw then oc else ci
          (List.range k).foldl (fun accKx kx =>
            let ixSigned : Int := (ox * s + kx * d : Nat) - (pl : Int)
            let xv : UInt16 :=
              if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                readIn inCh ixSigned.toNat
              else
                0x0000
            Machine.macAdd accKx (Machine.macProd xv (weightAt oc ci kx))
          ) accCi
        ) acc0
        Machine.q15ToFp16 acc
    }
    pure ((outName, y) :: env)
  | _, _ =>
    throw s!"evalOnnxNode: dilated Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={x.shape} w={w.shape}"

/-- Parse and validate ONNX `Pad` attributes requiring `mode = "reflect"`. -/
def parseOnnxPadReflectAttrsAux (acc : OnnxPadAttrs) :
    List OnnxAttribute → Except String OnnxPadAttrs
  | [] =>
    if acc.hasMode && acc.mode == "reflect" then .ok acc
    else .error "Pad(reflect): missing required mode='reflect' attribute"
  | a :: rest =>
    match a.name with
    | "mode" =>
      if acc.hasMode then .error "Pad(reflect): duplicate 'mode' attribute"
      else if a.attrType != 0 && a.attrType != 3 then .error "Pad(reflect): 'mode' must have STRING type"
      else match String.fromUTF8? a.s with
        | none => .error "Pad(reflect): 'mode' is not valid UTF-8"
        | some s =>
          if s != "reflect" then
            .error s!"Pad(reflect): expected mode='reflect', got '{s}'"
          else
            parseOnnxPadReflectAttrsAux { acc with mode := s, hasMode := true } rest
    | other =>
      .error s!"Pad(reflect): unsupported attribute '{other}'"

/-- Parse ONNX reflect `Pad` attributes into a validated `OnnxPadAttrs`. -/
def parseOnnxPadReflectAttrs (attrs : List OnnxAttribute) : Except String OnnxPadAttrs :=
  parseOnnxPadReflectAttrsAux {} attrs

/-- Exact ONNX reflect-padding coordinate map along one axis of length `len` with left pad `p`
    (`0 ≤ p < len`, `0 ≤ pR < len`, `0 ≤ i < p + len + pR`). -/
def reflectIdx (len p i : Nat) : Nat :=
  if i < p then p - i
  else if i < p + len then i - p
  else 2 * len - 2 - (i - p)

/-- Evaluate one ONNX `Pad` node with `mode = "reflect"` (opset ≥ 11, 2 inputs `[data, pads]`
    or 3 inputs with empty `""` `constant_value`, optional `axes` unsupported) over 3D
    `[1, C, W]` (`pads = [0, 0, pL, 0, 0, pR]`, `pL < W`, `pR < W`) or 4D `[1, C, H, W]`
    (`pads = [0, 0, pT, pL, 0, 0, pB, pR]`, `pT < H`, `pB < H`, `pL < W`, `pR < W`),
    preserving raw FP16 bits identically across all 65,536 bit patterns. -/
def evalOnnxPadReflect (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if opset < 11 then
    throw s!"evalOnnxNode: Pad(reflect) requires opset >= 11, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"evalOnnxNode: Pad(reflect) expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then
    throw s!"evalOnnxNode: Pad(reflect) does not support non-empty constant_value '{nd.inputs[2]!}'"
  let _ ← parseOnnxPadReflectAttrs nd.attributes.toList
  let dataName := nd.inputs[0]!
  let padsName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some x := onnxValEnvLookup st.env dataName
    | throw s!"evalOnnxNode: unknown Pad(reflect) data tensor '{dataName}'"
  let some padsSpec := onnxInt64EnvLookup st.int64Inits padsName
    | throw s!"evalOnnxNode: Pad(reflect) pads input '{padsName}' must be a static INT64 initializer"
  if padsSpec.shape.length != 1 then
    throw s!"evalOnnxNode: Pad(reflect) pads initializer '{padsName}' must be 1D, got shape {padsSpec.shape}"
  let padsNat ← parseNonNegPadList padsSpec.values.toList
  match x.shape with
  | [1, c, w] =>
    if c == 0 || w == 0 || c > 65535 || w > 65535 then
      throw s!"evalOnnxNode: Pad(reflect) 3D input dims out of range [1, {c}, {w}]"
    match padsNat with
    | [pN0, pC0, pL, pN1, pC1, pR] =>
      if pN0 != 0 || pN1 != 0 || pC0 != 0 || pC1 != 0 then
        throw s!"evalOnnxNode: Pad(reflect) 3D non-spatial pads must be 0, got [{pN0}, {pC0}, {pN1}, {pC1}]"
      if pL >= w || pR >= w then
        throw s!"evalOnnxNode: Pad(reflect) 3D spatial pads [{pL}, {pR}] must be < W={w}"
      let wOut := w + pL + pR
      if wOut == 0 || wOut > 65535 then
        throw s!"evalOnnxNode: Pad(reflect) 3D output width {wOut} out of range [1, 65535]"
      let y : TensorVal UInt16 := {
        shape := [1, c, wOut]
        data := fun idx =>
          let ch := idx.val / wOut
          let ow := idx.val % wOut
          let iw := reflectIdx w pL ow
          let srcIdx := ch * w + iw
          if hSrc : srcIdx < shapeProd x.shape then x.data ⟨srcIdx, hSrc⟩ else 0x0000
      }
      pure { st with env := (outName, y) :: st.env }
    | _ =>
      throw s!"evalOnnxNode: Pad(reflect) 3D pads initializer '{padsName}' must have length 6, got {padsNat.length}"
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"evalOnnxNode: Pad(reflect) 4D input dims out of range [1, {c}, {h}, {w}]"
    match padsNat with
    | [pN0, pC0, pT, pL, pN1, pC1, pB, pR] =>
      if pN0 != 0 || pN1 != 0 || pC0 != 0 || pC1 != 0 then
        throw s!"evalOnnxNode: Pad(reflect) 4D non-spatial pads must be 0, got [{pN0}, {pC0}, {pN1}, {pC1}]"
      if pT >= h || pB >= h || pL >= w || pR >= w then
        throw s!"evalOnnxNode: Pad(reflect) 4D spatial pads [{pT}, {pL}, {pB}, {pR}] must be < (H={h}, W={w})"
      let hOut := h + pT + pB
      let wOut := w + pL + pR
      if hOut == 0 || wOut == 0 || hOut > 65535 || wOut > 65535 then
        throw s!"evalOnnxNode: Pad(reflect) 4D output dims out of range [1, {c}, {hOut}, {wOut}]"
      let hwOut := hOut * wOut
      let y : TensorVal UInt16 := {
        shape := [1, c, hOut, wOut]
        data := fun idx =>
          let ch := idx.val / hwOut
          let rem := idx.val % hwOut
          let oh := rem / wOut
          let ow := rem % wOut
          let ih := reflectIdx h pT oh
          let iw := reflectIdx w pL ow
          let srcIdx := (ch * h + ih) * w + iw
          if hSrc : srcIdx < shapeProd x.shape then x.data ⟨srcIdx, hSrc⟩ else 0x0000
      }
      pure { st with env := (outName, y) :: st.env }
    | _ =>
      throw s!"evalOnnxNode: Pad(reflect) 4D pads initializer '{padsName}' must have length 8, got {padsNat.length}"
  | other =>
    throw s!"evalOnnxNode: Pad(reflect) expects 3D [1, C, W] or 4D [1, C, H, W] input, got {other}"

/-- Extended dispatch for the 11 dense/spatial/trigonometric FP16 operators (`LeakyRelu`, `Elu`,
    `Swish`, `Abs`, `Exp`, `Sin`, `Cos`, `PRelu`, `InstanceNormalization`, `Resize`,
    `ConvTranspose`). -/
def evalOnnxNodeExtendedDense (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState :=
  match nd.opType with
  | "LeakyRelu" => evalOnnxLeakyRelu opset st nd
  | "Elu" => evalOnnxElu opset st nd
  | "Swish" => evalOnnxSwish opset st nd
  | "Abs" => evalOnnxAbs opset st nd
  | "Exp" => evalOnnxExp opset st nd
  | "Sin" => evalOnnxSin opset st nd
  | "Cos" => evalOnnxCos opset st nd
  | "PRelu" => evalOnnxPReLU opset st nd
  | "InstanceNormalization" => evalOnnxInstanceNorm opset st nd
  | "Resize" => evalOnnxResize opset st nd
  | "ConvTranspose" => evalOnnxConvTranspose st nd
  | other => .error s!"evalOnnxNode: unsupported ONNX op '{other}'"

/-- Evaluate one ONNX node under the full extended ONNX specification (`evalOnnxNode` plus
    `Constant`, `Shape`, `Identity`, extended `Cast`, static `INT64` shape-graph ops, `Erf`,
    `Pow`, `Expand`, activation `Gather`, power-of-two patchify 2D `Conv`, dilated 1D `Conv`,
    reflect-mode `Pad`, arbitrary-rank pure-view intermediates in `Unsqueeze`/`Squeeze`/`Split`,
    and `LeakyRelu`/`Elu`/`Swish`/`Abs`/`Exp`/`Sin`/`Cos`/`PRelu`/`InstanceNormalization`/
    `Resize`/`ConvTranspose`). -/
def evalOnnxNodeExtended (opset : Int) (st : OnnxEvalState) (nd : OnnxNode) :
    Except String OnnxEvalState := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"evalOnnxNode: unsupported ONNX domain '{nd.domain}'"
  checkOutputsFreshInState st [] nd.outputs.toList
  match nd.opType with
  | "Constant" => evalOnnxConstant opset st nd
  | "Shape" => evalOnnxShape opset st nd
  | "Identity" => evalOnnxIdentity st nd
  | "Cast" => evalOnnxCastExtended opset st nd
  | "ConstantOfShape" => evalOnnxConstantOfShape opset st nd
  | "Expand" => evalOnnxExpand opset st nd
  | "Erf" => evalOnnxErf opset st nd
  | "Pow" => evalOnnxPow opset st nd
  | "Gather" => evalOnnxGatherExtended st nd
  | "Add" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Binary "Add" .add st nd
    else
      let env' ← evalOnnxPeBinary "Add" .add st.env nd
      pure { st with env := env' }
  | "Sub" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Binary "Sub" .sub st nd
    else
      let env' ← evalOnnxPeBinary "Sub" .sub st.env nd
      pure { st with env := env' }
  | "Mul" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Binary "Mul" .mul st nd
    else
      let env' ← evalOnnxPeBinary "Mul" .mul st.env nd
      pure { st with env := env' }
  | "Div" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Binary "Div" .div st nd
    else
      let env' ← evalOnnxPeBinary "Div" .div st.env nd
      pure { st with env := env' }
  | "Concat" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Concat st nd
    else
      let env' ← evalOnnxConcat st.env nd
      pure { st with env := env' }
  | "Reshape" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Reshape opset st nd
    else
      let env' ← evalOnnxReshape opset st.int64Inits st.env nd
      pure { st with env := env' }
  | "Slice" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Slice opset st nd
    else
      let env' ← evalOnnxSlice opset st.int64Inits st.env nd
      pure { st with env := env' }
  | "Unsqueeze" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Unsqueeze opset st nd
    else
      evalOnnxUnsqueezeExtended opset st nd
  | "Squeeze" =>
    if nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome then
      evalOnnxInt64Squeeze opset st nd
    else
      evalOnnxSqueezeExtended opset st nd
  | "Split" => evalOnnxSplitExtended opset st nd
  | "Conv" =>
    let is3D :=
      if nd.inputs.size >= 1 then
        match onnxValEnvLookup st.env nd.inputs[0]! with
        | some x => x.shape.length == 3
        | none => false
      else false
    if is3D || (nd.inputs.size >= 2 && (onnxDeqWeightLookup st.deqEnv nd.inputs[1]!).isSome) then
      match evalOnnxNode opset st.fp16Inits st.quantInits st.int64Inits st.deqEnv st.env nd with
      | .ok (env', int64Inits', deqEnv') =>
        pure { st with env := env', int64Inits := int64Inits', deqEnv := deqEnv' }
      | .error baseErr =>
        if is3D && !(nd.inputs.size >= 2 && (onnxDeqWeightLookup st.deqEnv nd.inputs[1]!).isSome) then
          match evalOnnxConv1DDilated st.fp16Inits st.env nd with
          | .ok env' => pure { st with env := env' }
          | .error _ => throw baseErr
        else
          throw baseErr
    else
      match evalOnnxConv2D st.env nd with
      | .ok env' => pure { st with env := env' }
      | .error baseErr =>
        match evalOnnxConv2DPatchify st.env nd with
        | .ok env' => pure { st with env := env' }
        | .error _ => throw baseErr
  | "Pad" =>
    match evalOnnxNode opset st.fp16Inits st.quantInits st.int64Inits st.deqEnv st.env nd with
    | .ok (env', int64Inits', deqEnv') =>
      pure { st with env := env', int64Inits := int64Inits', deqEnv := deqEnv' }
    | .error baseErr =>
      match evalOnnxPadReflect opset st nd with
      | .ok st' => pure st'
      | .error _ => throw baseErr
  | "LeakyRelu" | "Elu" | "Swish" | "Abs" | "Exp" | "Sin" | "Cos" | "PRelu"
  | "InstanceNormalization" | "Resize" | "ConvTranspose" =>
    evalOnnxNodeExtendedDense opset st nd
  | _ =>
    let (env', int64Inits', deqEnv') ←
      evalOnnxNode opset st.fp16Inits st.quantInits st.int64Inits st.deqEnv st.env nd
    pure { st with env := env', int64Inits := int64Inits', deqEnv := deqEnv' }

/-- Evaluate a topological list of ONNX nodes sequentially under `evalOnnxNodeExtended`. -/
def evalOnnxNodesExtended (opset : Int) (st : OnnxEvalState) :
    List OnnxNode → Except String OnnxEvalState
  | [] => .ok st
  | nd :: rest => do
    let st' ← evalOnnxNodeExtended opset st nd
    evalOnnxNodesExtended opset st' rest

/-- Whole-graph extended ONNX semantics supporting `FLOAT32` initializers, static `INT64`
    shape-graph ops, `Constant`/`Shape`/`Identity`/`Cast`, `Erf`/`Pow`/`Expand`/activation `Gather`,
    power-of-two patchify 2D `Conv`, and arbitrary-rank pure-view intermediates. -/
def evalOnnxGraphExtended (opset : Int) (g : OnnxGraph)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let (fp16Inits, int64Inits, quantInits, f32Inits) ← extractOnnxAllInitSpecsWithF32 g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "evalOnnxGraph: graph has 0 outputs"
  let envIn ← buildOnnxInputEnv inSpecs.toList inputs.toList []
  let env0 := buildOnnxInitEnv fp16Inits.toList envIn
  let st0 : OnnxEvalState := {
    fp16Inits := fp16Inits.toList
    quantInits := quantInits
    int64Inits := int64Inits
    f32Inits := f32Inits
    deqEnv := []
    env := env0
  }
  let stFinal ← evalOnnxNodesExtended opset st0 g.nodes.toList
  let outs ← collectOnnxOutputs stFinal.env g.outputs.toList
  pure outs.toArray

/-- Whole-graph FP16, quantized, palettized, and extended static-shape ONNX semantics on a decoded
    `OnnxGraph`. -/
def evalOnnxGraph (opset : Int) (g : OnnxGraph)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) :=
  match extractOnnxAllInitSpecsWithQuant g with
  | .ok (fp16Inits, int64Inits, quantInits) => do
    let inSpecs ← extractOnnxInputSpecs g
    if g.outputs.isEmpty then
      throw "evalOnnxGraph: graph has 0 outputs"
    let envIn ← buildOnnxInputEnv inSpecs.toList inputs.toList []
    let env0 := buildOnnxInitEnv fp16Inits.toList envIn
    match evalOnnxNodes opset fp16Inits.toList quantInits int64Inits [] env0 g.nodes.toList with
    | .ok (envFinal, _, _) =>
      let outs ← collectOnnxOutputs envFinal g.outputs.toList
      pure outs.toArray
    | .error _ =>
      evalOnnxGraphExtended opset g inputs
  | .error _ =>
    evalOnnxGraphExtended opset g inputs

/-- Helper validating `ModelProto.opset_import` entries structurally and returning the single
    validated default-domain (`""` / `"ai.onnx"`) opset version (`>= 7`). -/
def extractDefaultOnnxOpsetGo (found? : Option Int) : List OnnxOpsetImport → Except String Int
  | [] =>
    match found? with
    | some v => .ok v
    | none => .error "ONNX model missing default-domain opset_import (minimum supported: 7)"
  | op :: rest =>
    if op.domain.isEmpty || op.domain == "ai.onnx" then
      if found?.isSome then
        .error "ONNX model declares duplicate default-domain opset_import"
      else if op.version < 7 then
        .error s!"unsupported ONNX default-domain opset version {op.version} (minimum supported: 7)"
      else
        extractDefaultOnnxOpsetGo (some op.version) rest
    else
      extractDefaultOnnxOpsetGo found? rest

/-- Validate `ModelProto.opset_import` entries and return the unique default-domain opset
    version (`>= 7`). -/
def extractDefaultOnnxOpset (ops : List OnnxOpsetImport) : Except String Int :=
  extractDefaultOnnxOpsetGo none ops

/-- Extract the validated default-domain (`""` / `"ai.onnx"`) opset version (`>= 7`), or `none`
    if missing, duplicate, or `< 7`. -/
def defaultOnnxOpsetVersion? (ops : List OnnxOpsetImport) : Option Int :=
  match extractDefaultOnnxOpset ops with
  | .ok v => some v
  | .error _ => none

/-- Top-level ground-truth FP16 ONNX semantics over raw `.onnx` bytes and runtime input surfaces. -/
def evalOnnxBytes (rawOnnx : ByteArray) (_opts : CompileOnnxOpts)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let model ← parseOnnx rawOnnx
  let opset ← extractDefaultOnnxOpset model.opsetImports.toList
  evalOnnxGraph opset model.graph inputs

end Vane.Spec
