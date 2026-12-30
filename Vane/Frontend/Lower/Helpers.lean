module

public import Vane.Spec.OnnxGraphSem

@[expose] public section

/-!
# Pure CoreIR lowering state, maps, shape guards, and static-tensor helpers.
-/

namespace Vane.Frontend.Lower

open Vane.Pe
open Vane.Quant
open Vane.IR
open Vane.Pool
open Vane.Spec

/-- Association-list map from ONNX tensor name to `(CoreIR ValueId, static logical shape, isConst)`. -/
abbrev OnnxLowerMap := List (String × ValueId × List Nat × Bool)

/-- Look up an ONNX tensor name in the lowering symbol table. -/
def lookupLowerMap : OnnxLowerMap → String → Option (ValueId × List Nat × Bool)
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupLowerMap rest name

/-- Lowered dequantized quantized-weight entry produced by `DequantizeLinear`, tracking the
    emitted `CoreOp.dequantize` output `ValueId`, original ONNX weight shape (`[Cout, Cin, Kh, Kw]`
    or `[Cout, Cin]`), `QuantWeightSpec`, and validated `QuantConvWeights`. -/
structure OnnxDeqLowerEntry where
  vid : ValueId
  shape : List Nat
  qSpec : QuantWeightSpec
  qWeights : QuantConvWeights

/-- Association-list map from ONNX tensor name to lowered dequantized weight entry. -/
abbrev OnnxDeqLowerMap := List (String × OnnxDeqLowerEntry)

/-- Look up a lowered dequantized weight entry by `name`. -/
def lookupDeqLowerMap : OnnxDeqLowerMap → String → Option OnnxDeqLowerEntry
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupDeqLowerMap rest name

/-- Check that none of `outs` collides with a lowered dequantized weight name in `deqMp`. -/
def checkOutputsDisjointFromDeqLower (deqMp : OnnxDeqLowerMap) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if !name.isEmpty && (lookupDeqLowerMap deqMp name).isSome then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkOutputsDisjointFromDeqLower deqMp rest

/-- Register validated static FP16 ONNX initializers as `CoreOp.const (.fp16 bytes)` nodes.
    Returns `(nextVid', mp', revInitNodes)` ready to pass as `acc` to `lowerOnnxNodes`. -/
def registerOnnxInitializers :
    List OnnxInitSpec → Nat → OnnxLowerMap → List (IRNode CoreOp) →
    (Nat × OnnxLowerMap × List (IRNode CoreOp))
  | [], nextVid, mp, acc => (nextVid, mp, acc)
  | spec :: rest, nextVid, mp, acc =>
    let outTy : TensorType := { shape := spec.shape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, outTy)]
    }
    registerOnnxInitializers rest (nextVid + 1)
      ((spec.name, nextVid, spec.shape, true) :: mp) (coreNode :: acc)

/-- Validate that an output tensor name is non-empty and not already bound in `mp`. -/
def checkOutFresh (opName : String) (mp : OnnxLowerMap) (outName : String) : Except String Unit := do
  if outName.isEmpty then
    throw s!"lowerOnnxToCore: {opName} output name is empty"
  if (lookupLowerMap mp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"

/-- Look up a non-constant activation tensor in `mp`. -/
def lookupActivation (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat) := do
  let some (vid, shape, isConst) := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} input tensor '{name}'"
  if isConst then
    throw s!"lowerOnnxToCore: {opName} on constant initializer '{name}' is unsupported"
  pure (vid, shape)

/-- Look up any FP16 tensor (activation or static FP16 initializer) in `mp`. -/
def lookupAnyTensor (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat × Bool) := do
  let some info := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} input tensor '{name}'"
  pure info

/-- Look up a list of FP16 tensors (activations and/or static FP16 initializers) in `mp`. -/
def lookupAnyTensors (opName : String) (mp : OnnxLowerMap) :
    List String → Except String (List (ValueId × List Nat × Bool))
  | [] => .ok []
  | name :: rest => do
    let info ← lookupAnyTensor opName mp name
    let tail ← lookupAnyTensors opName mp rest
    pure (info :: tail)

/-- Look up a static FP16 constant initializer tensor in `mp`. -/
def lookupConstTensor (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat) := do
  let some (vid, shape, isConst) := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} constant tensor '{name}'"
  if !isConst then
    throw s!"lowerOnnxToCore: {opName} tensor '{name}' must be a static FP16 initializer"
  pure (vid, shape)

/-- Resolve an optional static FP16 initializer tensor name (e.g. `Conv` or `Gemm` bias). -/
def lookupOptionalConstInit (opName : String) (mp : OnnxLowerMap) (name? : Option String) :
    Except String (Option (ValueId × List Nat)) :=
  match name? with
  | none => pure none
  | some nm => do
    let info ← lookupConstTensor opName mp nm
    pure (some info)

/-- Extract `[1, C, H, W]` dimensions from a 4D unit-batch shape. -/
def expectShape1CHW (opName : String) (sh : List Nat) : Except String (Nat × Nat × Nat) :=
  match sh with
  | [1, c, h, w] => pure (c, h, w)
  | _ => throw s!"lowerOnnxToCore: {opName} expects 4D [1, C, H, W] input, got {sh}"

/-- Extract `C` from a `[1, C, 1, 1]` shape. -/
def expectShape1C11 (opName : String) (sh : List Nat) : Except String Nat :=
  match sh with
  | [1, c, 1, 1] => pure c
  | _ => throw s!"lowerOnnxToCore: {opName} expects 4D [1, C, 1, 1] input, got {sh}"

/-- Extract `C` from a 2D `[1, C]` shape. -/
def expectShape1C (opName : String) (sh : List Nat) : Except String Nat :=
  match sh with
  | [1, c] => pure c
  | _ => throw s!"lowerOnnxToCore: {opName} expects 2D [1, C] input, got {sh}"

/-- Extract `(R, C)` from a 2D `[R, C]` shape. -/
def expectShape2D (opName : String) (sh : List Nat) : Except String (Nat × Nat) :=
  match sh with
  | [r, c] => pure (r, c)
  | _ => throw s!"lowerOnnxToCore: {opName} expects 2D [R, C] tensor, got {sh}"

/-- Look up a validated static FP16 ONNX initializer descriptor by name. -/
def lookupOnnxInitSpec : List OnnxInitSpec → String → Option OnnxInitSpec
  | [], _ => none
  | spec :: rest, name => if spec.name == name then some spec else lookupOnnxInitSpec rest name

/-- Encode an array of FP16 words as a little-endian `ByteArray` of length `2 * words.size`. -/
def wordsToFp16Bytes (words : Array UInt16) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 2 * words.size) fun j =>
    let w := words[j.val / 2]'(by omega)
    if j.val % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8)

/-- Encode `n` repeated copies of FP16 word `fillWord` as a little-endian `ByteArray` of length `2 * n`. -/
def repeatFillBytes (fillWord : UInt16) (n : Nat) : ByteArray :=
  let lo := fillWord.toUInt8
  let hi := (fillWord >>> 8).toUInt8
  ByteArray.mk (Array.ofFn (n := 2 * n) fun j =>
    if j.val % 2 == 0 then lo else hi)

/-- Validate optional ONNX `Gemm` bias shape `[cout]`. -/
def checkGemmBiasShape (cInfo? : Option (ValueId × List Nat)) (cout : Nat) : Except String Unit :=
  match cInfo? with
  | none => pure ()
  | some (_, cShape) =>
    if cShape != [cout] then
      throw s!"lowerOnnxToCore: Gemm bias shape {cShape} != [{cout}]"
    else
      pure ()

/-- Verify at lowering time that `lspec` builds an unshifted general ANE LUT descriptor
    (`.generalLut _ _ none`), keeping the proof kernel independent of opaque `Float` reduction. -/
def checkUnshiftedGeneralLut (opName : String) (lspec : Lut.LutSpec) : Except String Unit :=
  match extractNeActOp? (.lut lspec) with
  | some (.generalLut _ _ none) => pure ()
  | _ => throw s!"lowerOnnxToCore: {opName} failed to build unshifted ANE LUT descriptor"

/-- Explicit backend-legality guard matching `evalCorePoolVal` and `extractCoreDagNode`
    so `lowerPool` carries the exact per-backend preconditions without unfolding `Vane.Pool`. -/
def poolBackendGuardOk (kind : PoolKind) (inD : TensorDims) (kh kw : Nat) (excl : Bool)
    (backend : PoolBackend) (gh gw : PoolAxisGeom) : Bool :=
  match backend with
  | .pePool =>
    1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
    (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
    gh.padBefore < kh && gw.padBefore < kw
  | .nePool =>
    let avgPadOk : Bool := match kind with
      | .max => true
      | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                          gw.padBefore == 0 && gw.padAfter == 0)
    1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
    (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
    gh.padBefore < kh && gw.padBefore < kw && avgPadOk
  | .peReduceGlobal =>
    inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 &&
    gh.out == 1 && gw.out == 1

/-- Compile-time static FP16 constant tensor stored as raw IEEE-754 binary16 words
    (zero `Float`, arbitrary rank, zero emitted CoreIR nodes until lazily materialized). -/
structure OnnxStaticFp16Entry where
  name : String
  shape : List Nat
  words : Array UInt16
  wordsSize : words.size = shapeProd shape
  deriving Repr, BEq

/-- Association-list map from ONNX tensor name to compile-time static FP16 constant entry. -/
abbrev OnnxStaticFp16Map := List (String × OnnxStaticFp16Entry)

/-- Look up a compile-time static FP16 constant by name. -/
def lookupStaticFp16 : OnnxStaticFp16Map → String → Option OnnxStaticFp16Entry
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupStaticFp16 rest name

/-- Convert a compile-time static FP16 constant entry into a `TensorVal UInt16`. -/
def OnnxStaticFp16Entry.toTensorVal (e : OnnxStaticFp16Entry) : TensorVal UInt16 :=
  { shape := e.shape, data := fun idx => e.words.getD idx.val 0x0000 }

/-- Deferred rank-5 symbolic pure-view intermediate referencing a rank `≤ 4` CoreIR SSA value,
    collapsed back to 4D CoreIR ops on `Gather` / `Split+Squeeze` / `Slice+Squeeze` / `Reshape`
    with zero extra copies when 32-aligned. -/
inductive OnnxSymView where
  /-- 5D packed reshape `[1, s, k, h, dh]` of a `[1, s, k*h*dh]` or `[1, 1, s, k*h*dh]` tensor. -/
  | packedReshape (baseVid : ValueId) (baseShape : List Nat) (s k h dh : Nat)
  /-- Permuted 5D packed view:
      - `batchFirst = false, swapSH = true`  → `[k, 1, h, s, dh]` (perm `[2, 0, 3, 1, 4]`)
      - `batchFirst = false, swapSH = false` → `[k, 1, s, h, dh]` (perm `[2, 0, 1, 3, 4]`)
      - `batchFirst = true,  swapSH = true`  → `[1, k, h, s, dh]` (perm `[0, 2, 3, 1, 4]`)
      - `batchFirst = true,  swapSH = false` → `[1, k, s, h, dh]` (perm `[0, 2, 1, 3, 4]`) -/
  | packedPermuted (baseVid : ValueId) (baseShape : List Nat) (s k h dh : Nat)
      (batchFirst : Bool) (swapSH : Bool)
  /-- Single selected slice `idx < k` of `packedPermuted` with shape `[1, 1, h, s, dh]`
      (`swapSH = true`) or `[1, 1, s, h, dh]` (`swapSH = false`). -/
  | packedSliced (baseVid : ValueId) (baseShape : List Nat) (s k h dh idx : Nat)
      (swapSH : Bool)
  /-- Pure flat-order reshape/unsqueeze view of `baseVid` (`baseShape`) into `symShape`. -/
  | flatView (baseVid : ValueId) (baseShape : List Nat) (symShape : List Nat)
  deriving Repr, BEq

/-- Association-list map from ONNX tensor name to deferred symbolic view. -/
abbrev OnnxSymViewMap := List (String × OnnxSymView)

/-- Look up a deferred symbolic view by name. -/
def lookupSymView : OnnxSymViewMap → String → Option OnnxSymView
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupSymView rest name

/-- Logical shape of a deferred symbolic view. -/
def OnnxSymView.shape : OnnxSymView → List Nat
  | .packedReshape _ _ s k h dh => [1, s, k, h, dh]
  | .packedPermuted _ _ s k h dh false true => [k, 1, h, s, dh]
  | .packedPermuted _ _ s k h dh false false => [k, 1, s, h, dh]
  | .packedPermuted _ _ s k h dh true true => [1, k, h, s, dh]
  | .packedPermuted _ _ s k h dh true false => [1, k, s, h, dh]
  | .packedSliced _ _ s _ h dh _ true => [1, 1, h, s, dh]
  | .packedSliced _ _ s _ h dh _ false => [1, 1, s, h, dh]
  | .flatView _ _ symSh => symSh

/-- Unified state threaded through extended ONNX → CoreIR lowering, mirroring `OnnxEvalState`
    step-for-step with pure compile-time static FP16 constants and deferred rank-5 symbolic views. -/
structure LowerState where
  fp16Inits : List OnnxInitSpec
  constSpecs : List OnnxInitSpec
  quantInits : OnnxQuantInitMap
  int64Inits : OnnxInt64InitMap
  f32Inits : OnnxF32InitMap
  deqMp : OnnxDeqLowerMap
  nextVid : Nat
  mp : OnnxLowerMap
  staticFp16 : OnnxStaticFp16Map
  symViews : OnnxSymViewMap

/-- Return `true` iff `name` is already bound in any namespace of `st`. -/
def isNameBoundInLowerState (st : LowerState) (name : String) : Bool :=
  (lookupLowerMap st.mp name).isSome ||
  (lookupStaticFp16 st.staticFp16 name).isSome ||
  (lookupSymView st.symViews name).isSome ||
  (onnxInt64EnvLookup st.int64Inits name).isSome ||
  (onnxQuantInitLookup st.quantInits name).isSome ||
  (onnxF32EnvLookup st.f32Inits name).isSome ||
  (lookupDeqLowerMap st.deqMp name).isSome

/-- Verify every output name in `outs` is non-empty, pairwise distinct, and fresh in `st`. -/
def checkOutputsFreshInLowerState (st : LowerState) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "lowerOnnxToCore: output name is empty"
    else if seen.contains name || isNameBoundInLowerState st name then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkOutputsFreshInLowerState st (name :: seen) rest

/-- Look up the static logical shape of `name` in whichever namespace of `st` holds it. -/
def lookupShapeInLowerState (st : LowerState) (name : String) : Option (List Nat) :=
  match lookupLowerMap st.mp name with
  | some (_, sh, _) => some sh
  | none =>
    match lookupStaticFp16 st.staticFp16 name with
    | some e => some e.shape
    | none =>
      match lookupSymView st.symViews name with
      | some sv => some sv.shape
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
              match lookupDeqLowerMap st.deqMp name with
              | some d => some d.shape
              | none => none

/-- Look up `name` as a static FP16 `TensorVal UInt16` (from `staticFp16` or a const entry in `mp`). -/
def lookupStaticFp16TensorVal? (st : LowerState) (name : String) : Option (TensorVal UInt16) :=
  match lookupStaticFp16 st.staticFp16 name with
  | some e => some e.toTensorVal
  | none =>
    match lookupLowerMap st.mp name with
    | some (_, _, true) =>
      match lookupOnnxInitSpec (st.constSpecs ++ st.fp16Inits) name with
      | some spec =>
        let words := f16BytesToWords spec.fp16Bytes
        some { shape := spec.shape, data := fun idx => words.getD idx.val 0x0000 }
      | none => none
    | _ => none

/-- Lazily materialize a pure compile-time `staticFp16` entry (rank `≤ 4`, positive dims) into
    a single `CoreOp.const (.fp16 bytes)` node in `st.mp` and `st.constSpecs`. No-op if `name`
    is already in `st.mp` or not a rank `≤ 4` static FP16 constant. -/
def materializeStaticToMp (st : LowerState) (name : String) :
    LowerState × List (IRNode CoreOp) :=
  match lookupLowerMap st.mp name with
  | some _ => (st, [])
  | none =>
    match lookupStaticFp16 st.staticFp16 name with
    | some e =>
      if e.shape.length <= 4 then
        if hPos : e.shape.all (· > 0) = true then
          let bytes := f16WordsToBytes e.words
          if hSz : bytes.size = 2 * shapeProd e.shape then
            let vid := st.nextVid
            let constNd : IRNode CoreOp := {
              name := s!"init_{name}"
              op := .const (.fp16 bytes)
              inputs := #[]
              outputs := #[(vid, { shape := e.shape.toArray, dtype := .fp16 })]
            }
            let spec : OnnxInitSpec := {
              name := name
              shape := e.shape
              fp16Bytes := bytes
              posDims := hPos
              bytesSize := hSz
            }
            let st' : LowerState := {
              st with
              constSpecs := spec :: st.constSpecs
              nextVid := vid + 1
              mp := (name, vid, e.shape, true) :: st.mp
            }
            (st', [constNd])
          else (st, [])
        else (st, [])
      else (st, [])
    | none => (st, [])

/-- Lazily materialize every static FP16 constant in `names` into `st.mp`. -/
def materializeStaticListToMp (st : LowerState) :
    List String → LowerState × List (IRNode CoreOp)
  | [] => (st, [])
  | nm :: rest =>
    let (st1, nds1) := materializeStaticToMp st nm
    let (st2, nds2) := materializeStaticListToMp st1 rest
    (st2, nds1 ++ nds2)

/-- Build a minimal `OnnxEvalState` sharing the static metadata tables of `st` (with custom `env`). -/
def LowerState.toEvalState (st : LowerState) (env : OnnxValEnv := []) : OnnxEvalState :=
  {
    fp16Inits := st.fp16Inits
    quantInits := st.quantInits
    int64Inits := st.int64Inits
    f32Inits := st.f32Inits
    deqEnv := []
    env := env
  }

/-- Helper to copy FP16 init/const metadata when aliasing `inName` to `outName`. -/
def aliasFp16Metadata (st : LowerState) (inName outName : String) :
    List OnnxInitSpec × List OnnxInitSpec × OnnxStaticFp16Map :=
  let fp16Inits' :=
    match onnxFp16InitLookup st.fp16Inits inName with
    | some sp => { sp with name := outName } :: st.fp16Inits
    | none => st.fp16Inits
  let constSpecs' :=
    match lookupOnnxInitSpec st.constSpecs inName with
    | some sp => { sp with name := outName } :: st.constSpecs
    | none => st.constSpecs
  let staticFp16' :=
    match lookupStaticFp16 st.staticFp16 inName with
    | some e => (outName, { e with name := outName }) :: st.staticFp16
    | none => st.staticFp16
  (fp16Inits', constSpecs', staticFp16')

/-- Collect static FP16 `TensorVal UInt16` bindings for every name in `names`, returning `none` if
    any input is not a compile-time static FP16 constant. -/
def collectStaticFp16Env (st : LowerState) : List String → Option OnnxValEnv
  | [] => some []
  | nm :: rest =>
    match lookupStaticFp16TensorVal? st nm, collectStaticFp16Env st rest with
    | some tv, some tail => some ((nm, tv) :: tail)
    | _, _ => none

/-- Helper: build a deferred rank-5 symbolic view when reshaping a rank `≤ 4` activation into rank 5. -/
def mkRank5ReshapeSymView (inVid : ValueId) (inShape outShape : List Nat) : OnnxSymView :=
  match inShape, outShape with
  | [1, s0, d], [1, s, k, h, dh] =>
    if s0 == s && s > 0 && k > 0 && h > 0 && dh > 0 && d == k * h * dh then
      .packedReshape inVid inShape s k h dh
    else
      .flatView inVid inShape outShape
  | [1, 1, s0, d], [1, s, k, h, dh] =>
    if s0 == s && s > 0 && k > 0 && h > 0 && dh > 0 && d == k * h * dh then
      .packedReshape inVid inShape s k h dh
    else
      .flatView inVid inShape outShape
  | _, _ => .flatView inVid inShape outShape

/-- Bind `k` unit-width `packedSliced` symbolic views for `Split` on a `packedPermuted` rank-5 view. -/
def bindPackedSplitSymViews (baseVid : ValueId) (baseSh : List Nat) (s k h dh : Nat)
    (swapSH : Bool) (idx : Nat) (symViews : OnnxSymViewMap) :
    List String → List Nat → Except String OnnxSymViewMap
  | [], [] => .ok symViews
  | outName :: restNames, sz :: restSizes =>
    if sz != 1 then
      .error s!"lowerOnnxToCore: rank-5 Split requires unit split sizes, got {sz}"
    else
      bindPackedSplitSymViews baseVid baseSh s k h dh swapSH (idx + 1)
        ((outName, .packedSliced baseVid baseSh s k h dh idx swapSH) :: symViews)
        restNames restSizes
  | _, _ => .error "lowerOnnxToCore: rank-5 Split output count mismatch"

/-- Serialize an FP16 `TensorVal UInt16` to little-endian IEEE-754 binary16 bytes. -/
def tensorValToFp16Bytes (tv : TensorVal UInt16) : ByteArray :=
  wordsToFp16Bytes (Array.ofFn (n := shapeProd tv.shape) fun i => tv.data i)

/-- Check whether `f ⟨0, _⟩ .. f ⟨k - 1, _⟩` all equal `target`. -/
def finAllEqAux (n : Nat) (f : Fin n → UInt16) (target : UInt16) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then
      (f ⟨k, h⟩ == target) && finAllEqAux n f target k
    else
      finAllEqAux n f target k

/-- Return `true` iff every FP16 element of `tv` has exact raw bit pattern `target`. -/
def tensorValAllEq (tv : TensorVal UInt16) (target : UInt16) : Bool :=
  finAllEqAux (shapeProd tv.shape) tv.data target (shapeProd tv.shape)

/-- Restrict an `OnnxInitSpec` list to entries already present in `mp` so `lowerOnnxNode`
    only receives materialized specs matching the active CoreIR map. -/
def filterInitSpecsInMp (mp : OnnxLowerMap) (inits : List OnnxInitSpec) : List OnnxInitSpec :=
  inits.filter fun s => (lookupLowerMap mp s.name).isSome

end Vane.Frontend.Lower
