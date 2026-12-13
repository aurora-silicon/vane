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

Supported operators & features (added one op at a time via Lane A spec commits):
- Static self-contained FP16 initializers (`raw_data` or `int32_data`, default data location).
- `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`: `NaN → NaN`, `-0.0`/negative → `+0.0`).
- `Sub`: exact ANE PE FP16 subtraction (`evalCoreBinaryVal .sub` / `peF16Binary .sub`).
- `Conv`: exact ANE NE Q15.16 FP16 2D convolution (`evalCoreConvVal`, dense & depthwise,
  optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, `dilations = [1, 1]`).
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.Pe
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

/-- Validated static FP16 ONNX graph input descriptor. -/
structure OnnxInputSpec where
  name : String
  shape : List Nat
  dims : TensorDims
  shapeValid : logicalToDims? shape = some dims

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
  match hsh : logicalToDims? sh with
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
  if t.dims.isEmpty || t.dims.size > 4 then
    throw s!"ONNX initializer '{t.name}' has unsupported rank {t.dims.size} (supported: 1..4)"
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
      let tv := tensorToTensorValLogical spec.shape spec.dims spec.shapeValid t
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

/-- Evaluate a single ONNX graph node under Vane's ANE-exact FP16 semantics:
    - `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`, agreeing bit-for-bit with ANE
      `neRelu` on all non-NaN inputs).
    - `Sub`: exact ANE PE FP16 subtraction (`evalCoreBinaryVal .sub`, i.e., `peF16Binary .sub`
      with NumPy right-aligned broadcasting; agrees within `≤ 1 ULP` of IEEE-754 RNE ORT `Sub`
      on finite values).
    - `Conv`: exact ANE NE Q15.16 FP16 2D convolution (`evalCoreConvVal`, dense & depthwise,
      optional bias, `dilations = [1, 1]`; cross-checked against ORT FP16 `Conv`). -/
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
  | "Sub" =>
    if nd.inputs.size != 2 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Sub expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Sub expects 0 attributes, got {nd.attributes.size}"
    let lhsName := nd.inputs[0]!
    let rhsName := nd.inputs[1]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Sub output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some lhs := onnxValEnvLookup env lhsName
      | throw s!"evalOnnxNode: unknown lhs input tensor '{lhsName}'"
    let some rhs := onnxValEnvLookup env rhsName
      | throw s!"evalOnnxNode: unknown rhs input tensor '{rhsName}'"
    let some outSh := onnxBroadcastShape? lhs.shape rhs.shape
      | throw s!"evalOnnxNode: Sub incompatible broadcast shapes {lhs.shape} and {rhs.shape}"
    let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
    match evalCoreBinaryVal .sub lhs rhs outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: Sub unsupported broadcast geometry {lhs.shape} - {rhs.shape} -> {outSh}"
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
    | none => throw s!"evalOnnxGraph: output '{vi.name}' has unsupported shape {y.shape}"
    | some d =>
      let surf := surfaceOf d (tensorValToTensorLogical d y hsh)
      let tail ← collectOnnxOutputs env rest
      pure (surf :: tail)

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
