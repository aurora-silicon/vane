module

public import Vane.Ane.Types
public import Vane.Spec.PeAneDesc
public import Vane.Spec.NeActAneDesc
public import Vane.Matmul

@[expose] public section

/-!
# Shared multi-task PE + NE Act DAG `AneProgram` descriptor and semantics (spec-owned)

Leaf specification module defining `DagNodeOp`, `DagAneInput`, `DagAneNode`, `DagAneDesc`, the
decidable multi-task DAG extractor `extractDagAne?`, and the pure DAG evaluator `DagAneDesc.eval` /
`dagAneSem` (independent of HWX, L2 SRAM, and BAR 3 scratch). For NE LUT activations, the 10 PWL
ops (`copy`, `relu`, `relu6`, `clip`, `abs`, `sign`, `threshold`, `thresholdedRelu`, `clampMax`,
`clampMin`) have independent closed-form specifications, whereas the 15 `.generalLut` ops are
formally verified bit-exact against Vane's compiled 128-byte ANE LUT table
(`decodeLutBytes (buildLutTable spec)`).

Does not import `Vane.Backend.SyncAndEmit`, so `Vane.Backend.ValidateDag` and
`Vane.Spec.FrozenBackendDag` share the exact same descriptor and extractor with zero duplication.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.Quant
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Spec.Machine

/-- Pure exact fp16 reciprocal `1 / n` (zero `Float`), matching
    `floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all `1 ≤ n ≤ 16384`. -/
def invF16 (n : Nat) : UInt16 :=
  F16Exact.round16 (F16Exact.inv11 n)

/-- Pure exact 24-bit binary32 reciprocal `1 / n` as `F16Exact` (zero `Float`), matching
    `F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))` bit-for-bit for all `1 ≤ n < 2^24`
    (larger `n` can differ by 1 ULP from binary64→binary32 double-rounding, e.g. `n = 943201287`). -/
def invF32Exact (n : Nat) : F16Exact :=
  if n == 0 then ⟨false, 0, 0⟩
  else
    let b := Nat.log2 n
    if n == 2 ^ b then ⟨false, 8388608, -(b : Int) - 23⟩
    else
      let num := 2 ^ (b + 24)
      let q := (2 * num + n) / (2 * n)
      if q == 16777216 then ⟨false, 8388608, -(b : Int) - 23⟩
      else ⟨false, q, -(b : Int) - 24⟩

/-- Pure zero-`Float` `PeReduceKind` descriptor for `(op, count, eps)` matching
    `Vane.Pool.buildPeReduceTaskMulti` and `Machine.decodePeReduceKind`. -/
def peReduceKindOf (op : ReduceOp) (count : Nat) (eps : UInt16) : PeReduceKind :=
  let reducer : Nat := match op with
    | .max => 2
    | .min => 3
    | _ => 0
  let preOp : Nat := match op with
    | .l1 => 0x1c
    | .sumSquare | .l2 | .rsqrtSumSquare | .rsqrtMeanSquare => 0x01
    | _ => 0
  let postOp : Nat := match op with
    | .invSum => 1
    | .rsqrtSumSquare | .rsqrtMeanSquare => 2
    | .l2 => 3
    | _ => 0
  let scale? : Option F16Exact := if op.usesScale then some (invF32Exact count) else none
  let eps? : Option F16Exact :=
    if op.usesEps && (eps &&& 0x7fff) != 0 then
      (F16Exact.ofF32Bits (f16ToF32Bits eps)).toOption
    else none
  { reducer := reducer, preOp := preOp, postOp := postOp, scale? := scale?, eps? := eps? }

/-- Pure zero-`Float` tensor evaluator for `.peReduce` matching all 5 cases of
    `peReduceAxes inDims.c inDims.h rc rh`. -/
def peReduceEvalTensor (inDims outDims : TensorDims) (rc rh : Bool) (kind : PeReduceKind)
    (t : Tensor UInt16 inDims) : Tensor UInt16 outDims :=
  let ax := peReduceAxes inDims.c inDims.h rc rh
  fun ch r _ =>
    let readIn (h d x : Nat) : UInt16 :=
      let (inC, inH) : Nat × Nat :=
        match rc, rh with
        | false, false => (ch.val, r.val)
        | false, true => (ch.val, h)
        | true, false => (h, r.val)
        | true, true => if inDims.c > inDims.h then (h, d) else (d, h)
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ x < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalPeReduceCell ax.sH ax.sD inDims.w kind readIn

/-- Total channel count of a list of input tensor dimensions for C-axis concatenation. -/
def cConcatSumC : List TensorDims → Nat
  | [] => 0
  | d :: ds => d.c + cConcatSumC ds

/-- Total dimension along `axis` (`2` for H, `3` for W) of a list of input tensor dimensions. -/
def hwConcatSumAxis (axis : Nat) : List TensorDims → Nat
  | [] => 0
  | d :: ds => (if axis == 2 then d.h else d.w) + hwConcatSumAxis axis ds

/-- Check that every prefix start offset along W (`axis = 3`) is a multiple of 32
    (64-byte DMA alignment; the last input may have any positive width). -/
def wConcatPrefixAligned (wOff : Nat) : List TensorDims → Bool
  | [] => true
  | d :: ds => wOff % 32 == 0 && wConcatPrefixAligned (wOff + d.w) ds

/-- Axis dimension lookup for a batch-1 4D tensor `[1, d.c, d.h, d.w]`:
    `0 ↦ 1`, `1 ↦ d.c`, `2 ↦ d.h`, `3 ↦ d.w`. -/
def dimAt (d : TensorDims) : Nat → Nat
  | 1 => d.c
  | 2 => d.h
  | 3 => d.w
  | _ => 1

/-- Map output 3D coordinate `(ch, r, col)` back to input axis `inAx ∈ {1, 2, 3}` under a 4D
    permutation `perm` with `perm[0] = 0`. -/
def transposeReadCoord (perm : Array Nat) (ch r col : Nat) (inAx : Nat) : Nat :=
  if perm.getD 1 0 == inAx then ch
  else if perm.getD 2 0 == inAx then r
  else if perm.getD 3 0 == inAx then col
  else 0

/-- The 5 non-identity 4D permutations fixing batch axis 0. -/
def transposeCands : List (Array Nat) :=
  [#[0, 1, 3, 2], #[0, 2, 1, 3], #[0, 2, 3, 1], #[0, 3, 1, 2], #[0, 3, 2, 1]]

/-- Pure `ViewCopy` planner for a batch-1 4D transpose `perm` (`perm[0] = 0`), matching both
    `Vane.View.planTranspose` and `LayoutSelect.planTransposeScratch` bit-for-bit. -/
def planTransposeViewCopy (x : Shape4D) (perm : Array Nat) : Option (Shape4D × ViewCopy) :=
  if x.n != 1 || x.c == 0 || x.h == 0 || x.w == 0 ||
     x.c > maxU32Nat || x.h > 65535 || x.w > 65535 ||
     perm.size != 4 || perm[0]! != 0 || !isValidPerm perm then none
  else
    let xArr := x.toArray
    let p1 := perm[1]!
    let p2 := perm[2]!
    let p3 := perm[3]!
    let y : Shape4D := { n := 1, c := xArr[p1]!, h := xArr[p2]!, w := xArr[p3]! }
    if y.c == 0 || y.h == 0 || y.w == 0 || y.c > maxU32Nat || y.h > 65535 || y.w > 65535 then none
    else
      let xs := x.dramStrides
      let ys := y.dramStrides
      if p3 == 3 || (x.w == 1 && y.w == 1) then
        let cp : ViewCopy := {
          n := 1, c := y.c, h := y.h, w := y.w, d := 1
          inOff := 0
          inNStride := 0
          inPlaneStride := if y.c <= 1 then 0 else xs[p1]!
          inRowStride := if y.h <= 1 then 0 else xs[p2]!
          outOff := 0
          outNStride := 0
          outPlaneStride := if y.c > 1 then ys[1]! else 0
          outRowStride := if y.h > 1 then ys[2]! else 0
          transposeCW := false
          inBuf := 0, outBuf := 0
        }
        some (y, cp)
      else
        let aC := p3
        let aOther := 3 - aC
        let posOf (ax : Nat) : Nat :=
          if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
        let (aN, aH) :=
          if xArr[aOther]! > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
        let tn := xArr[aN]!
        let tc := xArr[aC]!
        let th := xArr[aH]!
        let tw := xArr[3]!
        if tc > 128 then none
        else
          let cp : ViewCopy := {
            n := tn, c := tc, h := th, w := tw, d := 1
            inOff := 0
            inNStride := if tn > 1 then xs[aN]! else 0
            inPlaneStride := if tc > 1 then xs[aC]! else 0
            inRowStride := if th > 1 then xs[aH]! else 0
            outOff := 0
            outNStride := if tn > 1 then ys[posOf aN]! else 0
            outPlaneStride := if tw > 1 then ys[posOf 3]! else 0
            outRowStride := if th > 1 then ys[posOf aH]! else 0
            transposeCW := true
            inBuf := 0, outBuf := 0
          }
          some (y, cp)

/-- Recover a matching non-identity 4D permutation (`perm[0] = 0`) whose `planTranspose` /
    `planTransposeScratch` `DmaViewSpec` matches `desc` field-for-field. -/
def matchTransposePerm? (inDims outDims : TensorDims) (desc : DmaViewSpec) : Option (Array Nat) :=
  let inSh : Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
  let outSh : Shape4D := { n := 1, c := outDims.c, h := outDims.h, w := outDims.w }
  transposeCands.find? fun perm =>
    match planTransposeViewCopy inSh perm with
    | some (y, cp) =>
      isValidPerm perm &&
      outDims.c == dimAt inDims perm[1]! &&
      outDims.h == dimAt inDims perm[2]! &&
      outDims.w == dimAt inDims perm[3]! &&
      y == outSh &&
      desc.transposeCW == cp.transposeCW &&
      desc.batchN == cp.n &&
      desc.srcStrides == #[cp.inNStride, cp.inPlaneStride, cp.inRowStride, 2] &&
      desc.dstStrides == #[cp.outNStride, cp.outPlaneStride, cp.outRowStride, 2] &&
      (desc.explicitCopy? == some cp || (desc.explicitCopy? == none && desc.toViewCopy == cp))
    | none => false

/-- Unpack a little-endian fp16 `ByteArray` into an `Array UInt16` of length `bs.size / 2`. -/
def f16BytesToWords (bs : ByteArray) : Array UInt16 :=
  Array.ofFn (n := bs.size / 2) fun i =>
    let lo := bs[2 * i.val]'(by omega)
    let hi := bs[2 * i.val + 1]'(by omega)
    lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- Spec-owned fused post-convolution activation descriptor (`none`, `relu`, or any modelled
    128-byte NE LUT: the 8 closed-form PWL LUT ops or the 15 `.generalLut` ops verified bit-exact
    against `decodeLutBytes (buildLutTable spec)`). -/
inductive ConvActDesc where
  | none
  | relu
  | lut (op : NeActOpDesc)
  deriving Repr, BEq, DecidableEq

/-- Parameter well-formedness for a `ConvActDesc`. -/
def ConvActDesc.Valid : ConvActDesc → Prop
  | .none => True
  | .relu => True
  | .lut op => op.Valid ∧ op ≠ .copy ∧ op ≠ .relu

/-- Pure mathematical fp16 semantics of a fused convolution post-op (using `evalPostConv`, so
    any LUT input shift is folded into the conv bias and not re-applied after MAC). -/
def ConvActDesc.eval : ConvActDesc → UInt16 → UInt16
  | .none, u => u
  | .relu, u => neRelu u
  | .lut op, u => op.evalPostConv u

/-- Optional pre-LUT input shift word for a fused convolution activation. -/
def ConvActDesc.inputShift? : ConvActDesc → Option UInt16
  | .none => Option.none
  | .relu => Option.none
  | .lut op => op.inputShift?

/-- Pre-LUT `neScale` fp16 word for a fused convolution activation (`0x3c00` unless `.lut (.generalLut ...)`). -/
def ConvActDesc.preScale : ConvActDesc → UInt16
  | .none => 0x3c00
  | .relu => 0x3c00
  | .lut op => op.preScale

/-- Pure zero-`Float` hardware legality predicate for fusing `act` into a quantized/palettized NE conv:
    - Palette (`isPal = true`): `.none`, `.relu`, or any unshifted LUT (`inputShift? = none`).
    - Scaled integer (`isPal = false`): `.none`, `.relu`, or any unscaled & unshifted LUT
      (`inputShift? = none ∧ preScale = 0x3c00`). -/
def ConvActDesc.quantSupported (isPal : Bool) : ConvActDesc → Bool
  | .none => true
  | .relu => true
  | .lut op => op.inputShift?.isNone && (isPal || op.preScale == 0x3c00)

/-- Shift one fp16 bias word by `shiftBits`, returning `none` if the sum overflows fp16 finite
    range (matching `Vane.Conv.resolveConvBias` bit-for-bit). -/
def shiftBiasWord? (shiftBits orig : UInt16) : Option UInt16 :=
  let updated := floatToF16CanonicalZero (f16ToFloat orig + f16ToFloat shiftBits)
  if (updated &&& 0x7c00) == 0x7c00 then none else some updated

/-- Shift a list of fp16 bias words elementwise by `shiftBits`. -/
def shiftBiasWordsList? (shiftBits : UInt16) : List UInt16 → Option (List UInt16)
  | [] => some []
  | w :: ws =>
    match shiftBiasWord? shiftBits w, shiftBiasWordsList? shiftBits ws with
    | some u, some us => some (u :: us)
    | _, _ => none

/-- Compute the effective post-shift convolution bias array (`Option (Array UInt16)`), matching
    `Vane.Conv.resolveConvBias` bit-for-bit:
    - When `act.inputShift? = none`: returns `some bias?` unchanged.
    - When `act.inputShift? = some shiftBits`: requires `f16IsFinite shiftBits`; if `bias? = none`,
      synthesizes `Array.replicate cout shiftBits`; if `bias? = some bs`, requires `bs.size = cout`
      and shifts every channel with `shiftBiasWord? shiftBits`. -/
def effectiveConvBias? (cout : Nat) (bias? : Option (Array UInt16)) (act : ConvActDesc) :
    Option (Option (Array UInt16)) :=
  match act.inputShift? with
  | none => some bias?
  | some shiftBits =>
    if !f16IsFinite shiftBits then none
    else match bias? with
      | none => some (some (Array.replicate cout shiftBits))
      | some bs =>
        if bs.size != cout then none
        else (shiftBiasWordsList? shiftBits bs.toList).map fun ws => some ws.toArray

/-- Extract a modelled `ConvActDesc` from a `ConvActivation` (`none`, `relu`, or any modelled
    128-byte NE LUT: closed-form PWL or `.generalLut`). -/
def extractConvAct? : ConvActivation → Option ConvActDesc
  | .none => some .none
  | .relu => some .relu
  | .lut lspec =>
    match extractNeActOp? (.lut lspec) with
    | some op =>
      match op with
      | .copy | .relu => none
      | _ => some (.lut op)
    | none => none

/-- Decidable instance for `BcastValid` so pure DAG evaluation can dispatch on broadcast legality. -/
instance instDecidableBcastValid (d out : TensorDims) : Decidable (BcastValid d out) := by
  unfold BcastValid
  infer_instance

/-- Spec-owned operation descriptor for unary nodes in a modelled multi-task PE + NE Act DAG. -/
inductive DagNodeOp where
  | peAbs
  | peSquare
  | peChain (inScale bias scale : Option UInt16)
  | neAct (op : NeActOpDesc)
  deriving Repr, BEq, DecidableEq

/-- Parameter well-formedness for a unary `DagNodeOp`. -/
def DagNodeOp.Valid : DagNodeOp → Prop
  | .peAbs => True
  | .peSquare => True
  | .peChain inScale bias scale => (inScale.isSome || bias.isSome || scale.isSome) = true
  | .neAct op => op.Valid

/-- Spec-owned descriptor of one graph input in a `DagAneDesc`.
    `staticData? = none` for runtime inputs; `staticData? = some words` for bundled static constants
    packed into the stage's single physical constant input surface (`constants.bin`). -/
structure DagAneInput where
  id : ValueId
  dims : TensorDims
  staticData? : Option (Array UInt16) := none
  deriving Repr, BEq, DecidableEq

/-- `true` iff `inp` is a bundled static constant input. -/
def DagAneInput.isStatic (inp : DagAneInput) : Bool :=
  inp.staticData?.isSome

/-- Filter runtime (non-static) inputs in order. -/
def runtimeDagInputs (inps : Array DagAneInput) : Array DagAneInput :=
  inps.filter (!·.isStatic)

/-- Filter bundled static constant inputs in order. -/
def staticDagInputs (inps : Array DagAneInput) : Array DagAneInput :=
  inps.filter (·.isStatic)

/-- Unpacked physical input surface count (1 per runtime input + 1 if static constants exist). -/
def rawPhysicalInputCount (inps : Array DagAneInput) : Nat :=
  (runtimeDagInputs inps).size + (if (staticDagInputs inps).isEmpty then 0 else 1)

/-- Number of physical HWX input surfaces required by `inps` (all static constants pack into 1;
    when runtime inputs exceed the remaining slots `avail = 3 - hasStatic`, excess runtime inputs
    pack into 1 shared runtime packed surface so the total is always `<= 3`). -/
def physicalInputCount (inps : Array DagAneInput) : Nat :=
  let rtCount := (runtimeDagInputs inps).size
  let hasStatic := !(staticDagInputs inps).isEmpty
  let avail := if hasStatic then 2 else 3
  if rtCount == 0 then (if hasStatic then 1 else 0)
  else min rtCount avail + (if hasStatic then 1 else 0)

/-- `true` iff `ws? = some ws` and every fp16 word in `ws` is a fixed point of `neNorm`. -/
def staticWordsNeNorm : Option (Array UInt16) → Bool
  | none => false
  | some ws => ws.all (fun w => neNorm w == w)

/-- `ValueId`s of static constant inputs whose payload words are all `neNorm`-invariant. -/
def staticNormedIds (inps : List DagAneInput) : List ValueId :=
  (inps.filter fun inp => staticWordsNeNorm inp.staticData?).map (·.id)

/-- Physical HWX input surface slot placement for one logical input of a stage/program. -/
structure PackedInputSlot where
  inputIdx : Nat
  physSurfIdx : Nat
  byteOff : Nat
  deriving Repr, BEq, DecidableEq

/-- Required byte alignment for a static constant tensor packed into a shared HWX surface
    (matching `Vane/Verify.lean` plane-bleed check: `surfPlane d` when `d.c > 1`, else `64`). -/
def staticSlotAlign (d : TensorDims) : Nat :=
  if d.c > 1 then surfPlane d else 64

/-- Insert one static input into a list sorted by descending `staticSlotAlign`. -/
def insertStaticByAlign (x : DagAneInput) : List DagAneInput → List DagAneInput
  | [] => [x]
  | y :: ys =>
    if staticSlotAlign x.dims >= staticSlotAlign y.dims then x :: y :: ys
    else y :: insertStaticByAlign x ys

/-- Sort static inputs by descending `staticSlotAlign` to minimize alignment padding. -/
def sortStaticByAlign : List DagAneInput → List DagAneInput
  | [] => []
  | x :: xs => insertStaticByAlign x (sortStaticByAlign xs)

/-- Sequentially place sorted static inputs starting at `curOff`, returning `(placed, totalBytes)`. -/
def layoutStaticSlotsAux (curOff : Nat) : List DagAneInput → List (DagAneInput × Nat) × Nat
  | [] => ([], alignUp curOff 64)
  | inp :: rest =>
    let off := alignUp curOff (staticSlotAlign inp.dims)
    let (restSlots, total) := layoutStaticSlotsAux (off + surfSpan inp.dims) rest
    ((inp, off) :: restSlots, total)

/-- Deterministic packed layout for all static constant inputs of a stage/program. -/
def layoutStaticSlots (staticInps : List DagAneInput) : List (DagAneInput × Nat) × Nat :=
  layoutStaticSlotsAux 0 (sortStaticByAlign staticInps)

/-- Physical HWX surface dimensions `[1, cPack, hPack, 32]` covering `totalBytes` (multiple of 64). -/
def packedConstSurfDims (totalBytes : Nat) : TensorDims :=
  let totalLines := max 1 (alignUp totalBytes 64 / 64)
  if totalLines <= 65535 then
    { c := totalLines, h := 1, w := 32 }
  else
    let hp := (totalLines + 65534) / 65535
    { c := (totalLines + hp - 1) / hp, h := hp, w := 32 }

/-- Convert flat row-major fp16 words into a 3D `Tensor UInt16 d`. -/
def wordsToTensor (d : TensorDims) (words : Array UInt16) : Tensor UInt16 d :=
  fun ch r col => words.getD (ch.val * (d.h * d.w) + r.val * d.w + col.val) 0x0000

/-- Read the fp16 word at even byte offset `byteOff` if it lies inside `inp` placed at `slotOff`. -/
def staticSlotWordAt (inp : DagAneInput) (slotOff byteOff : Nat) : Option UInt16 :=
  match inp.staticData? with
  | none => none
  | some ws =>
    let span := surfSpan inp.dims
    if slotOff <= byteOff && byteOff < slotOff + span then
      let rel := byteOff - slotOff
      let plane := surfPlane inp.dims
      let row := surfRow inp.dims
      let ch := rel / plane
      let rem1 := rel % plane
      let r := rem1 / row
      let rem2 := rem1 % row
      let col := rem2 / 2
      if ch < inp.dims.c && r < inp.dims.h && col < inp.dims.w then
        some (ws.getD (ch * (inp.dims.h * inp.dims.w) + r * inp.dims.w + col) 0x0000)
      else some 0x0000
    else none

/-- Read the fp16 word at even byte offset `byteOff` across a packed list of static constant slots. -/
def staticSlotsWordAt : List (DagAneInput × Nat) → Nat → UInt16
  | [], _ => 0x0000
  | (inp, off) :: rest, byteOff =>
    match staticSlotWordAt inp off byteOff with
    | some w => w
    | none => staticSlotsWordAt rest byteOff

/-- Encode all static constant inputs of a stage into the exact little-endian fp16 `ByteArray`
    for its single physical constant HWX input surface (zero-padded to `surfSpan (packedConstSurfDims totalBytes)`). -/
def encodeStaticConstSurfaceBytes (staticInps : List DagAneInput) : ByteArray :=
  let (slots, totalBytes) := layoutStaticSlots staticInps
  let dims := packedConstSurfDims totalBytes
  let nBytes := surfSpan dims
  ByteArray.mk (Array.ofFn (n := nBytes) fun i =>
    let w := staticSlotsWordAt slots ((i.val / 2) * 2)
    if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)

/-- Decode a little-endian fp16 `ByteArray` into a total `Machine.Surface UInt16` of length `bytes.size / 2`. -/
def decodeBytesToSurface (bytes : ByteArray) : Machine.Surface UInt16 :=
  Array.ofFn (n := bytes.size / 2) fun i =>
    let lo := bytes[2 * i.val]'(by omega)
    let hi := bytes[2 * i.val + 1]'(by omega)
    some (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

/-- Encode all static constant inputs of a stage into their packed `Machine.Surface UInt16`. -/
def packStaticConstSurface (staticInps : List DagAneInput) : Machine.Surface UInt16 :=
  decodeBytesToSurface (encodeStaticConstSurfaceBytes staticInps)

/-- Zero-initialized `Machine.Surface UInt16` covering `physBytes` bytes (`physBytes / 2` fp16 words). -/
def zeroSurface (physBytes : Nat) : Machine.Surface UInt16 :=
  Array.replicate (physBytes / 2) (some 0x0000)

/-- Blit `src` into `dst` starting at fp16 word offset `wordOff` (`byteOff / 2`), preserving
    `dst.size` and leaving all words outside `[wordOff, wordOff + src.size)` untouched. -/
def writeSurfaceSlice (dst : Machine.Surface UInt16) (wordOff : Nat)
    (src : Machine.Surface UInt16) : Machine.Surface UInt16 :=
  Array.ofFn (n := dst.size) fun i =>
    if wordOff ≤ i.val ∧ i.val < wordOff + src.size then
      src.getD (i.val - wordOff) none
    else
      dst[i]

/-- Sequentially blit `(byteOff, surf)` slots into `dst`. -/
def blitSurfaceSlots (dst : Machine.Surface UInt16) :
    List (Nat × Machine.Surface UInt16) → Machine.Surface UInt16
  | [] => dst
  | (byteOff, src) :: rest =>
    blitSurfaceSlots (writeSurfaceSlice dst (byteOff / 2) src) rest

/-- Look up the byte offset of static input `vid` in a `layoutStaticSlots` placement list. -/
def lookupStaticSlotOff : List (DagAneInput × Nat) → ValueId → Option Nat
  | [], _ => none
  | (inp, off) :: rest, vid => if inp.id == vid then some off else lookupStaticSlotOff rest vid

/-- Canonical `PackedInputSlot` assignment for every logical input in `inps`
    (runtime inputs at `(i, 0)`, static constant inputs packed into surface `runtimeDagInputs.size`). -/
def packedInputSlotsOf (inps : Array DagAneInput) : Array PackedInputSlot :=
  let rtCount := (runtimeDagInputs inps).size
  let (slots, _) := layoutStaticSlots (staticDagInputs inps).toList
  Array.ofFn (n := inps.size) fun i =>
    let inp := inps[i]
    if inp.isStatic then
      { inputIdx := i.val, physSurfIdx := rtCount,
        byteOff := (lookupStaticSlotOff slots inp.id).getD 0 }
    else
      { inputIdx := i.val, physSurfIdx := i.val, byteOff := 0 }

/-- Specification predicate asserting that physical HWX input surfaces `physSurfs` match all
    runtime inputs `rtInputs` at `(i, 0)` and (when non-empty) all static constant inputs packed
    into surface `rtCount`. -/
def PackedInputsMatch (inps : Array DagAneInput)
    (rtInputs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 (runtimeDagInputs inps)[i].dims)
    (physSurfs : Array (Machine.Surface UInt16)) : Prop :=
  physSurfs.size = physicalInputCount inps ∧
  (∀ i : Fin (runtimeDagInputs inps).size,
    physSurfs[i.val]? = some (surfaceOf (runtimeDagInputs inps)[i].dims (rtInputs i))) ∧
  (¬(staticDagInputs inps).isEmpty →
    physSurfs[(runtimeDagInputs inps).size]? =
      some (packStaticConstSurface (staticDagInputs inps).toList))

/-- Spec-owned zero-`Float` quantized/palettized weight descriptor for `DagAneNode.neConvQuant`. -/
inductive QuantConvWeights where
  | pal (wWidth : Nat) (palette : Array UInt16) (codes : Array UInt8)
  | int (wKind : UInt32) (codes : Array UInt8) (storedScales : Array UInt16)
        (scalePexp : Nat) (zeroPoints? : Option (Array UInt8))
        (forcedBiasShift? : Option Nat)
  deriving Repr, BEq, DecidableEq

/-- `true` iff `qWeights` is a palette weight descriptor (`pal1/2/4/6/8`). -/
def QuantConvWeights.isPalette : QuantConvWeights → Bool
  | .pal .. => true
  | .int .. => false

/-- Well-formedness of a `QuantConvWeights` descriptor against `(cout, cin, taps)`. -/
def QuantConvWeights.Valid (cout cin taps : Nat) : QuantConvWeights → Prop
  | .pal wWidth palette codes =>
    (wWidth = 1 ∨ wWidth = 2 ∨ wWidth = 4 ∨ wWidth = 6 ∨ wWidth = 8) ∧
    palette.size = (1 : Nat) <<< wWidth ∧
    palette.all f16IsFinite = true ∧
    codes.size = cout * cin * taps ∧
    codes.all (fun c => c.toNat < palette.size) = true
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    isIntegerWeightKind wKind = true ∧
    codes.size = cout * cin * taps ∧
    (storedScales.size = 1 ∨ storedScales.size = cout) ∧
    storedScales.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true ∧
    scalePexp ≤ maxQuantScalePexp ∧
    (∀ zps, zeroPoints? = some zps → zps.size = cout) ∧
    (∀ fbs, forcedBiasShift? = some fbs → fbs ≤ maxQuantBiasShift)

/-- Boolean validity condition for an integer `QuantWeightSpec` (`int8`/`uint8`/`int4`/`uint4`)
    with pre-materialized exact hardware `storedScales` (pure zero-`Float`). -/
def quantIntValidCond (q : QuantWeightSpec) (cout : Nat) : Bool :=
  let scalesOk :=
    q.palette.isEmpty &&
    q.scalePexp <= maxQuantScalePexp &&
    (q.storedScales.size == 1 || q.storedScales.size == cout) &&
    q.storedScales.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0)
  let fbsOk := match q.forcedBiasShift? with
    | none => true
    | some fbs => fbs <= maxQuantBiasShift
  let zpOk := match q.zeroPoints with
    | none => true
    | some zps =>
      zps.size == cout &&
      match q.format with
      | .int4 => zps.all (fun z => z.toNat <= 7 || z.toNat >= 248)
      | .uint4 => zps.all (fun z => z.toNat <= 15)
      | _ => true
  let codesOk := match q.format with
    | .int4 => q.codes.data.all (fun c => c.toNat <= 15 || c.toNat >= 248)
    | .uint4 => q.codes.data.all (fun c => c.toNat <= 15)
    | _ => true
  scalesOk && fbsOk && zpOk && codesOk

/-- Pure zero-`Float` extractor from `QuantWeightSpec` into `QuantConvWeights` (fails closed when
    integer `storedScales` are unpopulated or invalid). -/
def extractQuantConvWeights? (q : QuantWeightSpec) (cout cin taps : Nat) :
    Option QuantConvWeights :=
  if !q.format.isValid || q.codes.size != cout * cin * taps then
    none
  else if q.format.isPalette then
    let wWidth := q.format.wWidth
    let numEntries := (1 : Nat) <<< wWidth
    if q.zeroPoints.isNone && q.storedScales.isEmpty &&
       q.palette.size == numEntries && q.palette.all f16IsFinite &&
       q.codes.data.all (fun c => c.toNat < numEntries) then
      some (.pal wWidth q.palette q.codes.data)
    else
      none
  else if q.format.isInteger then
    if quantIntValidCond q cout then
      let normCodes := match q.format with
        | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f)
        | _ => q.codes.data
      some (.int q.format.wKind normCodes q.storedScales q.scalePexp q.zeroPoints q.forcedBiasShift?)
    else
      none
  else
    none

/-- Pure zero-`Float` bias check for `neConvQuant` (checks length, finiteness, and exact folding). -/
def neConvQuantBiasOk (qWeights : QuantConvWeights) (cout : Nat)
    (bias? : Option (Array UInt16)) : Bool :=
  match bias? with
  | none => true
  | some b =>
    b.size == cout && b.all f16IsFinite &&
    match qWeights with
    | .pal .. => true
    | .int _ _ storedScales scalePexp _ forcedBiasShift? =>
      (foldQuantBiasesExact storedScales scalePexp b forcedBiasShift?).isOk

/-- Pure zero-`Float` tensor evaluator for `DagAneNode.neConvQuant` matching `Machine.stepNeConv`
    bit-for-bit across all 9 formats (`int8`/`uint8`/`int4`/`uint4`/`pal1`/`pal2`/`pal4`/`pal6`/`pal8`)
    and optional fused ReLU / 128-byte NE LUT post-op (`act`). -/
def evalNeConvQuantTensor (inDims outDims : TensorDims) (kh kw pt pl : Nat)
    (qWeights : QuantConvWeights) (bias? : Option (Array UInt16)) (act : ConvActDesc)
    (t : Tensor UInt16 inDims) : Option (Tensor UInt16 outDims) :=
  let cin := inDims.c
  let taps := kh * kw
  let readIn (ch y x : Nat) : UInt16 :=
    if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
      t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
    else 0x0000
  match qWeights with
  | .pal _ palette codes =>
    let weightAt (oc ci tp : Nat) : UInt16 :=
      let c := codes.getD ((oc * cin + ci) * taps + tp) 0
      palette.getD c.toNat 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match bias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    some fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cin kh kw 1 1 pt pl false
        readIn weightAt biasAt ch.val r.val col.val)
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    let codeAt (oc ci tp : Nat) : UInt8 := codes.getD ((oc * cin + ci) * taps + tp) 0
    let zpAt (oc : Nat) : UInt8 :=
      match zeroPoints? with
      | none => 0
      | some zps => zps.getD oc 0
    let scaleAt (oc : Nat) : UInt16 :=
      if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
    match bias? with
    | none =>
      some fun ch r col =>
        act.eval (evalNeConvQuantIntPixel inDims.h inDims.w cin kh kw pt pl wKind zeroPoints?.isSome false
          scalePexp 0 false readIn codeAt zpAt scaleAt (fun _ => 0x0000) ch.val r.val col.val)
    | some b =>
      match foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | .error _ => none
      | .ok (bShift, folded) =>
        let biasAt (oc : Nat) : UInt16 := folded.getD oc 0x0000
        some fun ch r col =>
          act.eval (evalNeConvQuantIntPixel inDims.h inDims.w cin kh kw pt pl wKind zeroPoints?.isSome true
            scalePexp bShift false readIn codeAt zpAt scaleAt biasAt ch.val r.val col.val)

/-- Spec-owned descriptor of one node in a multi-task PE + NE Act + NE Conv + Pool + C-View DAG. -/
inductive DagAneNode where
  | unary (inId outId : ValueId) (dims : TensorDims) (op : DagNodeOp)
  | binary (xId zId outId : ValueId) (xDims zDims outDims : TensorDims) (op : PeBinOp) (rev : Bool)
  | neConv
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (isDw : Bool)
      (weights : Array UInt16)
      (bias? : Option (Array UInt16))
      (act : ConvActDesc)
      (hx : Nat := 1)
      (vy : Nat := 1)
      (edgePad : Bool := false)
  | neConvQuant
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw pt pl : Nat)
      (qWeights : QuantConvWeights)
      (bias? : Option (Array UInt16))
      (act : ConvActDesc)
  | pePool
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (kind : PePoolKind)
  | nePool
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (kind : NePoolKind)
  | cSlice
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (cStart : Nat)
  | cConcat
      (inIds : List ValueId)
      (outId : ValueId)
      (inDims : List TensorDims)
      (outDims : TensorDims)
  | peReduce
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (rc rh : Bool)
      (kind : PeReduceKind)
  | neChannelReduce
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kind : NeChannelReduceKind)
  | reshape
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (applyNorm : Bool)
  | transpose
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (perm : Array Nat)
  | matmulTr
      (inId outId : ValueId)
      (heads rows cols : Nat)
  | neMatmul
      (aId bId outId : ValueId)
      (heads m k n m0 totalM : Nat)
      (scaleBits : UInt16)
  | matmulJoin
      (inIds : List ValueId)
      (outId : ValueId)
      (heads totalM n : Nat)
      (sliceMs : List Nat)
  | constAnchor
      (inId outId : ValueId)
      (inDims : TensorDims)
  | slice4D
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (c0 h0 w0 cStep hStep : Nat)
  | hwConcat
      (inIds : List ValueId)
      (outId : ValueId)
      (inDims : List TensorDims)
      (outDims : TensorDims)
      (axis : Nat)
  deriving Repr, BEq, DecidableEq

/-- Output `ValueId` defined by a `DagAneNode`. -/
def DagAneNode.outId : DagAneNode → ValueId
  | .unary _ outId _ _ => outId
  | .binary _ _ outId _ _ _ _ _ => outId
  | .neConv _ outId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => outId
  | .neConvQuant _ outId _ _ _ _ _ _ _ _ _ => outId
  | .pePool _ outId _ _ _ _ _ _ _ _ _ => outId
  | .nePool _ outId _ _ _ _ _ _ _ _ _ => outId
  | .cSlice _ outId _ _ _ => outId
  | .cConcat _ outId _ _ => outId
  | .peReduce _ outId _ _ _ _ _ => outId
  | .neChannelReduce _ outId _ _ _ => outId
  | .reshape _ outId _ _ _ => outId
  | .transpose _ outId _ _ _ => outId
  | .matmulTr _ outId _ _ _ => outId
  | .neMatmul _ _ outId _ _ _ _ _ _ _ => outId
  | .matmulJoin _ outId _ _ _ _ => outId
  | .constAnchor _ outId _ => outId
  | .slice4D _ outId _ _ _ _ _ _ _ => outId
  | .hwConcat _ outId _ _ _ => outId

/-- Output 3D dimensions of a `DagAneNode`. -/
def DagAneNode.outDims : DagAneNode → TensorDims
  | .unary _ _ dims _ => dims
  | .binary _ _ _ _ _ outDims _ _ => outDims
  | .neConv _ _ _ outDims _ _ _ _ _ _ _ _ _ _ _ _ _ => outDims
  | .neConvQuant _ _ _ outDims _ _ _ _ _ _ _ => outDims
  | .pePool _ _ _ outDims _ _ _ _ _ _ _ => outDims
  | .nePool _ _ _ outDims _ _ _ _ _ _ _ => outDims
  | .cSlice _ _ _ outDims _ => outDims
  | .cConcat _ _ _ outDims => outDims
  | .peReduce _ _ _ outDims _ _ _ => outDims
  | .neChannelReduce _ _ _ outDims _ => outDims
  | .reshape _ _ _ outDims _ => outDims
  | .transpose _ _ _ outDims _ => outDims
  | .matmulTr _ _ heads rows cols => { c := heads * cols, h := 1, w := rows }
  | .neMatmul _ _ _ heads m _ n _ _ _ => { c := heads * m, h := 1, w := n }
  | .matmulJoin _ _ heads totalM n _ => { c := heads * totalM, h := 1, w := n }
  | .constAnchor _ _ _ => { c := 1, h := 1, w := 1 }
  | .slice4D _ _ _ outDims _ _ _ _ _ => outDims
  | .hwConcat _ _ _ outDims _ => outDims

/-- Consumer shape-sensitivity tier for runtime input `vid` on a single `DagAneNode`:
    - `2`: `pePool` / `peReduce` (prioritized first for dedicated physical surfaces)
    - `1`: `neConv` / `neConvQuant` / `nePool` / `neChannelReduce` / `neMatmul` operand B (`bId`)
    - `0`: `pe` unary/binary, `neAct`, `neMatmul` operand A (`aId`), views/slices/concats (directly packable). -/
def dagNodeInputTier (vid : ValueId) : DagAneNode → Nat
  | .pePool inId .. => if inId == vid then 2 else 0
  | .peReduce inId .. => if inId == vid then 2 else 0
  | .neConv inId .. => if inId == vid then 1 else 0
  | .neConvQuant inId .. => if inId == vid then 1 else 0
  | .nePool inId .. => if inId == vid then 1 else 0
  | .neChannelReduce inId .. => if inId == vid then 1 else 0
  | .neMatmul _ bId .. => if bId == vid then 1 else 0
  | _ => 0

/-- Maximum consumer shape-sensitivity tier of logical runtime input `vid` across `nodes`. -/
def classifyRuntimeInputTier (vid : ValueId) (nodes : List DagAneNode) : Nat :=
  nodes.foldl (fun acc nd => max acc (dagNodeInputTier vid nd)) 0

/-- Placement of one packed logical runtime input inside the shared packed runtime HWX input surface. -/
structure PackedRuntimeSlot where
  rtIdx : Nat
  inp : DagAneInput
  byteOff : Nat
  needsUnpack : Bool
  deriving Repr, BEq, DecidableEq

/-- Canonical deterministic runtime input packing plan for a `MultiDagAneDesc` / `MultiCoreDagDesc`.
    - Fast path (`rtInps.length ≤ avail`, where `avail = if hasStatic then 2 else 3`):
      `isPacked = false`, 1:1 dedicated surfaces `0 .. rtCount - 1`, optional static surface at `rtCount`.
    - Packed path (`rtInps.length > avail`):
      `isPacked = true`, `avail - 1` dedicated surfaces `0 .. avail - 2` (prioritizing highest consumer
      tier, then largest `surfSpan`, then lowest `rtIdx`, ordered by ascending `rtIdx`), 1 packed runtime
      surface at `avail - 1` (slots sorted by descending `staticSlotAlign`, descending `surfSpan`, ascending
      `rtIdx`, zero-padded to `packedConstSurfDims`), and optional static surface at `avail`. -/
structure RuntimeInputPackPlan where
  isPacked : Bool
  dedicatedRtIdxs : List Nat
  packedSlots : List PackedRuntimeSlot
  packedSurfDims : TensorDims
  packedPhysIdx : Nat
  staticPhysIdx : Nat
  unpackedInputIds : List ValueId
  deriving Repr, BEq, DecidableEq

def insertDedicatedCand (x : Nat × DagAneInput × Nat) :
    List (Nat × DagAneInput × Nat) → List (Nat × DagAneInput × Nat)
  | [] => [x]
  | y :: ys =>
    let (xi, xinp, xt) := x
    let (yi, yinp, yt) := y
    let xSpan := surfSpan xinp.dims
    let ySpan := surfSpan yinp.dims
    if xt > yt || (xt == yt && (xSpan > ySpan || (xSpan == ySpan && xi <= yi))) then
      x :: y :: ys
    else
      y :: insertDedicatedCand x ys

def sortDedicatedCands : List (Nat × DagAneInput × Nat) → List (Nat × DagAneInput × Nat)
  | [] => []
  | x :: xs => insertDedicatedCand x (sortDedicatedCands xs)

def insertNatAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertNatAsc x ys

def sortNatAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertNatAsc x (sortNatAsc xs)

def insertPackedCand (x : Nat × DagAneInput × Bool) :
    List (Nat × DagAneInput × Bool) → List (Nat × DagAneInput × Bool)
  | [] => [x]
  | y :: ys =>
    let (xi, xinp, _) := x
    let (yi, yinp, _) := y
    let xAl := staticSlotAlign xinp.dims
    let yAl := staticSlotAlign yinp.dims
    let xSpan := surfSpan xinp.dims
    let ySpan := surfSpan yinp.dims
    if xAl > yAl || (xAl == yAl && (xSpan > ySpan || (xSpan == ySpan && xi <= yi))) then
      x :: y :: ys
    else
      y :: insertPackedCand x ys

def sortPackedCands : List (Nat × DagAneInput × Bool) → List (Nat × DagAneInput × Bool)
  | [] => []
  | x :: xs => insertPackedCand x (sortPackedCands xs)

def layoutPackedRuntimeSlotsAux (curOff : Nat) :
    List (Nat × DagAneInput × Bool) → List PackedRuntimeSlot × Nat
  | [] => ([], alignUp curOff 64)
  | (rtIdx, inp, needsUnpack) :: rest =>
    let off := alignUp curOff (staticSlotAlign inp.dims)
    let (restSlots, total) := layoutPackedRuntimeSlotsAux (off + surfSpan inp.dims) rest
    ({ rtIdx := rtIdx, inp := inp, byteOff := off, needsUnpack := needsUnpack } :: restSlots, total)

/-- Compute the canonical `RuntimeInputPackPlan` from separated runtime inputs, static flag, and nodes. -/
def packRuntimeInputPlanList (rtInps : List DagAneInput) (hasStatic : Bool)
    (nodes : List DagAneNode) : RuntimeInputPackPlan :=
  let rtCount := rtInps.length
  let avail := if hasStatic then 2 else 3
  if rtCount <= avail then
    { isPacked := false
      dedicatedRtIdxs := List.range rtCount
      packedSlots := []
      packedSurfDims := { c := 1, h := 1, w := 32 }
      packedPhysIdx := rtCount
      staticPhysIdx := rtCount
      unpackedInputIds := [] }
  else
    let numDed := avail - 1
    let indexed : List (Nat × DagAneInput × Nat) :=
      (List.zipIdx rtInps).map fun (inp, idx) =>
        (idx, inp, classifyRuntimeInputTier inp.id nodes)
    let ranked := sortDedicatedCands indexed
    let dedIdxs := sortNatAsc ((ranked.take numDed).map Prod.fst)
    let packCands : List (Nat × DagAneInput × Bool) :=
      (ranked.drop numDed).map fun (idx, inp, tier) => (idx, inp, tier > 0)
    let sortedPack := sortPackedCands packCands
    let (slots, totalBytes) := layoutPackedRuntimeSlotsAux 0 sortedPack
    let unpackedIds := (slots.filter (·.needsUnpack)).map (·.inp.id)
    { isPacked := true
      dedicatedRtIdxs := dedIdxs
      packedSlots := slots
      packedSurfDims := packedConstSurfDims totalBytes
      packedPhysIdx := numDed
      staticPhysIdx := numDed + 1
      unpackedInputIds := unpackedIds }

/-- Compute the canonical `RuntimeInputPackPlan` for `inps` and `nodes`. -/
def packRuntimeInputPlan (inps : List DagAneInput) (nodes : List DagAneNode) :
    RuntimeInputPackPlan :=
  let rtInps := inps.filter (!·.isStatic)
  let hasStatic := !(inps.filter (·.isStatic)).isEmpty
  packRuntimeInputPlanList rtInps hasStatic nodes

/-- Pack the runtime input surfaces assigned to `plan.packedSlots` into one zero-padded
    `Machine.Surface UInt16` of size `surfSpan plan.packedSurfDims / 2`. -/
def packRuntimeInputSurface (plan : RuntimeInputPackPlan)
    (rtSurfs : Array (Machine.Surface UInt16)) : Machine.Surface UInt16 :=
  let physBytes := surfSpan plan.packedSurfDims
  blitSurfaceSlots (zeroSurface physBytes)
    (plan.packedSlots.map fun sl => (sl.byteOff, rtSurfs.getD sl.rtIdx #[]))

/-- Assemble physical HWX input surfaces from logical runtime surfaces `rtSurfs` and optional
    bundled static constant inputs according to `plan`. -/
def packPhysicalInputSurfaces (plan : RuntimeInputPackPlan)
    (staticInps : List DagAneInput)
    (rtSurfs : Array (Machine.Surface UInt16)) : Array (Machine.Surface UInt16) :=
  let ded : Array (Machine.Surface UInt16) :=
    if !plan.isPacked then rtSurfs
    else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
  let withPacked :=
    if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded
  if staticInps.isEmpty then withPacked
  else withPacked.push (packStaticConstSurface staticInps)

/-- Input `ValueId`s read by a `DagAneNode`. -/
def DagAneNode.inIds : DagAneNode → List ValueId
  | .unary inId _ _ _ => [inId]
  | .binary xId zId _ _ _ _ _ _ => [xId, zId]
  | .neConv inId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => [inId]
  | .neConvQuant inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .pePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .nePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .cSlice inId _ _ _ _ => [inId]
  | .cConcat inIds _ _ _ => inIds
  | .peReduce inId _ _ _ _ _ _ => [inId]
  | .neChannelReduce inId _ _ _ _ => [inId]
  | .reshape inId _ _ _ _ => [inId]
  | .transpose inId _ _ _ _ => [inId]
  | .matmulTr inId _ _ _ _ => [inId]
  | .neMatmul aId bId _ _ _ _ _ _ _ _ => [aId, bId]
  | .matmulJoin inIds _ _ _ _ _ => inIds
  | .constAnchor inId _ _ => [inId]
  | .slice4D inId _ _ _ _ _ _ _ _ => [inId]
  | .hwConcat inIds _ _ _ _ => inIds

/-- Spec-owned descriptor of an unstripped multi-task (`N ≥ 1`) PE + NE Act + NE Conv `AneProgram` DAG. -/
structure DagAneDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outId : ValueId
  outDims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Look up the shape bound to `v` in an association list. -/
def lookupShape (env : List (ValueId × TensorDims)) (v : ValueId) : Option TensorDims :=
  match env with
  | [] => none
  | (k, d) :: rest => if k == v then some d else lookupShape rest v

/-- Convert an input descriptor list into its initial shape environment. -/
def dagInputShapeEnv : List DagAneInput → List (ValueId × TensorDims)
  | [] => []
  | inp :: rest => (inp.id, inp.dims) :: dagInputShapeEnv rest

/-- Look up a list of `ValueId`s in a shape environment. -/
def lookupShapeList (env : List (ValueId × TensorDims)) : List ValueId → Option (List TensorDims)
  | [] => some []
  | v :: vs =>
    match lookupShape env v, lookupShapeList env vs with
    | some d, some ds => some (d :: ds)
    | _, _ => none

/-- Well-formedness of one `DagAneNode` relative to the shape environment of prior definitions. -/
def DagAneNode.Valid (env : List (ValueId × TensorDims)) : DagAneNode → Prop
  | .unary inId outId dims op =>
    0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some dims ∧
    op.Valid
  | .binary xId zId outId xDims zDims outDims _ _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env xId = some xDims ∧
    lookupShape env zId = some zDims ∧
    outDims = bcastDims xDims zDims ∧
    BcastValid xDims outDims ∧ BcastValid zDims outDims
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    1 ≤ kh ∧ kh ≤ 16 ∧ 1 ≤ kw ∧ kw ≤ 8 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    (hx = 1 ∨ hx = 2) ∧ (vy = 1 ∨ vy = 2) ∧
    outDims.h % vy = 0 ∧ outDims.w % hx = 0 ∧
    pt < kh ∧ pl < kw ∧
    (isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1)) ∧
    (kh = 2 → pt = 0 → (outDims.h / vy - 1) * sy + 2 ≤ inDims.h) ∧
    (kw = 2 → pl = 0 → (outDims.w / hx - 1) * sx + 2 ≤ inDims.w) ∧
    weights.size = outDims.c * (hx * vy) * (if isDw then 1 else inDims.c) * (kh * kw) ∧
    (∀ b, bias? = some b → b.size = outDims.c * (hx * vy)) ∧
    act.Valid ∧
    (effectiveConvBias? (outDims.c * (hx * vy)) bias? act).isSome = true
  | .neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3)) ∧
    pt < kh ∧ pl < kw ∧
    qWeights.Valid outDims.c inDims.c (kh * kw) ∧
    neConvQuantBiasOk qWeights outDims.c bias? = true ∧
    act.Valid ∧
    act.quantSupported qWeights.isPalette = true
  | .pePool inId outId inDims outDims kh kw sy sx pt pl _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.c = inDims.c ∧
    1 ≤ kh ∧ kh ≤ 5 ∧ 1 ≤ kw ∧ kw ≤ 5 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    pt < kh ∧ pl < kw
  | .nePool inId outId inDims outDims kh kw sy sx pt pl _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.c = inDims.c ∧
    1 ≤ kh ∧ kh ≤ 15 ∧ 1 ≤ kw ∧ kw ≤ 8 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    pt < kh ∧ pl < kw
  | .cSlice inId outId inDims outDims cStart =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.h = inDims.h ∧ outDims.w = inDims.w ∧
    cStart + outDims.c ≤ inDims.c
  | .cConcat inIds outId inDims outDims =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    inIds.length ≥ 2 ∧
    inIds.length = inDims.length ∧
    (∀ p ∈ inIds.zip inDims,
      lookupShape env p.1 = some p.2 ∧
      0 < p.2.c ∧ p.2.h = outDims.h ∧ p.2.w = outDims.w) ∧
    cConcatSumC inDims = outDims.c
  | .peReduce inId outId inDims outDims rc rh _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    inDims.c ≤ 65535 ∧ inDims.h ≤ 65535 ∧ inDims.w ≤ 65535 ∧
    outDims.c = (if rc then 1 else inDims.c) ∧
    outDims.h = (if rh then 1 else inDims.h) ∧
    outDims.w = 1
  | .neChannelReduce inId outId inDims outDims _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    inDims.c ≤ 65535 ∧
    outDims.c = 1 ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w
  | .reshape inId outId inDims outDims _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w
  | .transpose inId outId inDims outDims perm =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    perm.size = 4 ∧ perm[0]! = 0 ∧ isValidPerm perm = true ∧
    outDims.c = dimAt inDims perm[1]! ∧
    outDims.h = dimAt inDims perm[2]! ∧
    outDims.w = dimAt inDims perm[3]!
  | .matmulTr inId outId heads rows cols =>
    0 < heads ∧ 0 < rows ∧ 0 < cols ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some { c := heads * rows, h := 1, w := cols }
  | .neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    0 < heads ∧ 1 ≤ m ∧ m ≤ 16 ∧ 0 < k ∧ 0 < n ∧
    m0 + m ≤ totalM ∧ f16IsFinite scaleBits = true ∧
    lookupShape env outId = none ∧
    lookupShape env aId = some { c := heads * totalM, h := 1, w := k } ∧
    lookupShape env bId = some { c := heads * k, h := 1, w := n }
  | .matmulJoin inIds outId heads totalM n sliceMs =>
    0 < heads ∧ 0 < totalM ∧ 0 < n ∧
    lookupShape env outId = none ∧
    inIds.length ≥ 2 ∧
    inIds.length = sliceMs.length ∧
    sliceMs.all (fun mi => decide (1 ≤ mi ∧ mi ≤ 16)) = true ∧
    sliceMs.sum = totalM ∧
    (∀ p ∈ inIds.zip sliceMs, lookupShape env p.1 = some { c := heads * p.2, h := 1, w := n })
  | .constAnchor inId outId inDims =>
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims
  | .slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    1 ≤ cStep ∧ 1 ≤ hStep ∧
    (outDims.c = 1 → cStep = 1) ∧
    (outDims.h = 1 → hStep = 1) ∧
    w0 % 32 = 0 ∧
    c0 + (outDims.c - 1) * cStep < inDims.c ∧
    h0 + (outDims.h - 1) * hStep < inDims.h ∧
    w0 + outDims.w ≤ inDims.w
  | .hwConcat inIds outId inDims outDims axis =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    (axis = 2 ∨ axis = 3) ∧
    inIds.length ≥ 2 ∧
    inIds.length = inDims.length ∧
    (∀ p ∈ inIds.zip inDims,
      lookupShape env p.1 = some p.2 ∧
      0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w ∧
      p.2.c = outDims.c ∧
      (axis = 2 → p.2.w = outDims.w) ∧
      (axis = 3 → p.2.h = outDims.h)) ∧
    hwConcatSumAxis axis inDims = (if axis = 2 then outDims.h else outDims.w) ∧
    (axis = 3 → wConcatPrefixAligned 0 inDims = true)

/-- Structural well-formedness of a topological node list, threading `env` to `envOut`. -/
def DagNodesValid : List (ValueId × TensorDims) → List DagAneNode → List (ValueId × TensorDims) → Prop
  | env, [], envOut => envOut = env
  | env, nd :: rest, envOut =>
    nd.Valid env ∧ DagNodesValid ((nd.outId, nd.outDims) :: env) rest envOut

/-- `true` iff all runtime (`staticData? = none`) inputs precede all static inputs in `inps`. -/
def runtimeBeforeStaticAux (seenStatic : Bool) : List DagAneInput → Bool
  | [] => true
  | inp :: rest =>
    if inp.isStatic then runtimeBeforeStaticAux true rest
    else !seenStatic && runtimeBeforeStaticAux false rest

/-- `true` iff every runtime input appears before every bundled static constant input. -/
def runtimeBeforeStatic (inps : List DagAneInput) : Bool :=
  runtimeBeforeStaticAux false inps

/-- Decidable duplicate-free check on a list of `ValueId`s. -/
def hasNoDupIds : List ValueId → Bool
  | [] => true
  | v :: vs => !vs.contains v && hasNoDupIds vs

/-- Complete well-formedness invariant guaranteed by `extractDagAne?`. -/
def DagAneDesc.Valid (desc : DagAneDesc) : Prop :=
  physicalInputCount desc.inputs ≥ 1 ∧
  (physicalInputCount desc.inputs ≤ 3 ∧ runtimeBeforeStatic desc.inputs.toList = true) ∧
  desc.nodes.size ≥ 1 ∧
  (desc.inputs.toList.map (·.id)).Nodup ∧
  (∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
  ∃ envFinal,
    DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal ∧
    lookupShape (dagInputShapeEnv desc.inputs.toList) desc.outId = none ∧
    lookupShape envFinal desc.outId = some desc.outDims

/-- Check padding validity for a modelled NE convolution node. -/
def neConvPadValid (cs : ConvSpec) (cMode : Conv3x3Mode) (kh kw sh sw cin cout hin win : Nat)
    (pad : PadMode) : Bool :=
  if cs.is1x1 then
    cMode == .dense && (pad == .same || pad == .valid || pad == .explicit 0 0 0 0)
  else
    (cMode != .depthwise || cin == cout) &&
    match pad with
    | .same => true
    | .valid => hin >= kh && win >= kw
    | .strip pt pb =>
      kh == 3 && kw == 3 && sh == 1 && sw == 1 && pt <= 1 && pb <= 1 && hin + pt + pb >= 3
    | .explicit pt pl pb pr =>
      pt < kh && pl < kw && pb < kh && pr < kw &&
      hin + pt + pb >= kh && win + pl + pr >= kw

/-- Check bias byte buffer length for a modelled NE convolution node. -/
def neConvBiasBytesOk (bias? : Option ByteArray) (cout : Nat) (phases : Nat := 1) : Bool :=
  match bias? with
  | none => true
  | some b => b.size == 2 * (cout * phases)

/-- Check full geometry, padding, and buffer sizes for a modelled NE convolution node. -/
def neConvGeomOk (inDims outDims : TensorDims) (cMode : Conv3x3Mode)
    (kh kw sh sw cin cout : Nat) (pad : PadMode)
    (wBytes : ByteArray) (bias? : Option ByteArray)
    (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false) : Bool :=
  let cs : ConvSpec := {
    kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
    cin := cin, cout := cout, stride := max sh sw, pad := pad,
    kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
    hx := hx, vy := vy, edgePad := edgePad
  }
  let padValid := neConvPadValid cs cMode kh kw sh sw cin cout inDims.h inDims.w pad
  let hq := cs.outHq
  let wq := cs.outWq
  let ho := cs.outH
  let wo := cs.outW
  let pt := cs.padTop
  let pl := cs.padLeft
  let isDw := !(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1
  let cinW := if isDw then 1 else cin
  let phases := hx * vy
  let biasOk := neConvBiasBytesOk bias? cout phases
  inDims.c == cin && outDims.c == cout && outDims.h == ho && outDims.w == wo &&
  1 <= kh && kh <= 16 && 1 <= kw && kw <= 8 &&
  (sh == 1 || sh == 2) && (sw == 1 || sw == 2) &&
  (hx == 1 || hx == 2) && (vy == 1 || vy == 2) &&
  padValid && pt < kh && pl < kw &&
  !(kh == 2 && pt == 0 && (hq - 1) * sh + 2 > inDims.h) &&
  !(kw == 2 && pl == 0 && (wq - 1) * sw + 2 > inDims.w) &&
  wBytes.size == 2 * (cout * phases * cinW * (kh * kw)) &&
  biasOk

/-- Look up static constant words bound to `v` in `staticConsts`. -/
def lookupStaticConstWords (sc : List (ValueId × Array UInt16)) (v : ValueId) : Option (Array UInt16) :=
  match sc with
  | [] => none
  | (k, ws) :: rest => if k == v then some ws else lookupStaticConstWords rest v

/-- Extract distinct positive-4D fp16 graph inputs in graph-input order, attaching `staticData?`
    from `staticConsts` and verifying exact element count (`ws.size == d.c * (d.h * d.w)`). -/
def extractDagInputsWithStatic (sc : List (ValueId × Array UInt16)) :
    List (ValueId × String × TensorType) → Option (List DagAneInput)
  | [] => some []
  | (id, _, ty) :: rest =>
    if ty.dtype != .fp16 then none
    else match parseDims4D? ty.shape, extractDagInputsWithStatic sc rest with
    | some d, some inps =>
      if inps.any (fun inp => inp.id == id) then none
      else match lookupStaticConstWords sc id with
        | none => some ({ id := id, dims := d, staticData? := none } :: inps)
        | some ws =>
          if ws.size == d.c * (d.h * d.w) then
            some ({ id := id, dims := d, staticData? := some ws } :: inps)
          else none
    | _, _ => none

/-- Extract distinct positive-4D fp16 runtime graph inputs in graph-input order. -/
def extractDagInputs : List (ValueId × String × TensorType) → Option (List DagAneInput)
  | [] => some []
  | (id, _, ty) :: rest =>
    if ty.dtype != .fp16 then none
    else match parseDims4D? ty.shape, extractDagInputs rest with
    | some d, some inps =>
      if inps.any (fun inp => inp.id == id) then none
      else some ({ id := id, dims := d } :: inps)
    | _, _ => none

/-- Extract one H/W-axis `.hwConcat` `DagAneNode` from a `.dmaView` concat/const_cat op. -/
def extractDagHwConcatNode (env : List (ValueId × TensorDims)) (inputs : Array ValueId)
    (outId : ValueId) (outDims : TensorDims) (desc : DmaViewSpec) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  let ax := desc.concatAxis?.getD 0
  match lookupShapeList env inputs.toList with
  | some inDims =>
    let compatOk :=
      if ax == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
      else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
    let sumOk := hwConcatSumAxis ax inDims == (if ax == 2 then outDims.h else outDims.w)
    if (ax == 2 || ax == 3) && inputs.size >= 2 &&
       desc.concatInShapes.size == inputs.size &&
       (desc.concatInShapes.toList.zip inDims).all
         (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
       desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
       compatOk && sumOk then
      some (.hwConcat inputs.toList outId inDims outDims ax, (outId, outDims) :: env)
    else none
  | none => none

/-- Extract one `.cSlice` or general `.slice4D` `DagAneNode` from a `.dmaView` slice op. -/
def extractDagSliceNode (env : List (ValueId × TensorDims)) (inputs : Array ValueId)
    (outId : ValueId) (outDims : TensorDims) (desc : DmaViewSpec) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match inputs.toList with
  | [inId] =>
    match lookupShape env inId with
    | some inDims =>
      let plane := surfPlane inDims
      let row := surfRow inDims
      let srcPlane := desc.srcStrides.getD 1 0
      let srcRow := desc.srcStrides.getD 2 0
      if desc.inShape == { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } &&
         desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
         plane > 0 && row > 0 then
        let c0 := desc.srcBaseOff / plane
        let rem1 := desc.srcBaseOff % plane
        let h0 := rem1 / row
        let rem2 := rem1 % row
        let w0 := rem2 / 2
        let cStepOk :=
          if outDims.c == 1 then srcPlane == 0 || srcPlane % plane == 0
          else srcPlane > 0 && srcPlane % plane == 0
        let hStepOk :=
          if outDims.h == 1 then srcRow == 0 || srcRow % row == 0
          else srcRow > 0 && srcRow % row == 0
        let cStep := if outDims.c == 1 then 1 else srcPlane / plane
        let hStep := if outDims.h == 1 then 1 else srcRow / row
        if rem2 % 2 == 0 && w0 % 32 == 0 &&
           cStepOk && hStepOk && cStep >= 1 && hStep >= 1 &&
           c0 + (outDims.c - 1) * cStep < inDims.c &&
           h0 + (outDims.h - 1) * hStep < inDims.h &&
           w0 + outDims.w <= inDims.w then
          if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
             cStep == 1 && hStep == 1 then
            some (.cSlice inId outId inDims outDims c0, (outId, outDims) :: env)
          else
            some (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep, (outId, outDims) :: env)
        else none
      else none
    | none => none
  | _ => none

/-- Extract one `.dmaView` `AneOp` node (`cConcat`, `hwConcat`, `matmulJoin`, `cSlice`, `slice4D`,
    `reshape`, `transpose`, `matmulTr`, or `constAnchor`) against `env`. -/
def extractDagDmaViewNode (env : List (ValueId × TensorDims)) (inputs : Array ValueId)
    (outId : ValueId) (outDims : TensorDims) (desc : DmaViewSpec) (lbl : String) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match lbl with
  | "concat" =>
    if desc.concatAxis? == some 1 && inputs.size >= 2 && !desc.transposeCW && desc.batchN == 1 then
      match lookupShapeList env inputs.toList with
      | some inDims =>
        if desc.concatInShapes.size == inputs.size &&
           (desc.concatInShapes.toList.zip inDims).all
             (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
           desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
           inDims.all (fun d => d.h == outDims.h && d.w == outDims.w) &&
           cConcatSumC inDims == outDims.c then
          some (.cConcat inputs.toList outId inDims outDims, (outId, outDims) :: env)
        else none
      | none => none
    else if (desc.concatAxis? == some 2 || desc.concatAxis? == some 3) &&
            inputs.size >= 2 && !desc.transposeCW && desc.batchN == 1 then
      extractDagHwConcatNode env inputs outId outDims desc
    else none
  | "const_cat" =>
    if (desc.concatAxis? == some 2 || desc.concatAxis? == some 3) &&
       inputs.size >= 2 && !desc.transposeCW && desc.batchN == 1 then
      extractDagHwConcatNode env inputs outId outDims desc
    else none
  | "matmul_join" =>
    if desc.concatAxis? == some 1 && inputs.size >= 2 &&
       !desc.transposeCW && desc.batchN > 0 && outDims.h == 1 then
      match lookupShapeList env inputs.toList with
      | some inDims =>
        let heads := desc.batchN
        let n := outDims.w
        let totalM := outDims.c / heads
        let sliceMs := inDims.map (fun d => d.c / heads)
        if outDims.c % heads == 0 && totalM > 0 &&
           desc.concatInShapes.size == inputs.size &&
           (desc.concatInShapes.toList.zip inDims).all
             (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
           desc.outShape == { n := 1, c := outDims.c, h := 1, w := n } &&
           inDims.all (fun d => d.h == 1 && d.w == n && d.c % heads == 0 &&
             1 <= d.c / heads && d.c / heads <= 16) &&
           sliceMs.sum == totalM then
          some (.matmulJoin inputs.toList outId heads totalM n sliceMs, (outId, outDims) :: env)
        else none
      | none => none
    else none
  | "slice" =>
    if desc.concatAxis? == none && inputs.size == 1 && !desc.transposeCW &&
       desc.batchN == 1 && desc.d == 1 &&
       desc.inShape.n == 1 && desc.outShape.n == 1 && desc.dstBaseOff == 0 then
      extractDagSliceNode env inputs outId outDims desc
    else none
  | "reshape" | "matmul_pack" =>
    if desc.concatAxis? == none && inputs.size == 1 && !desc.transposeCW &&
       desc.batchN == 1 && desc.d == 1 && desc.srcBaseOff == 0 && desc.dstBaseOff == 0 then
      match inputs.toList with
      | [inId] =>
        match lookupShape env inId with
        | some inDims =>
          let inSh : Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
          let outSh : Shape4D := { n := 1, c := outDims.c, h := outDims.h, w := outDims.w }
          if desc.inShape == inSh && desc.outShape == outSh &&
             inDims.c * inDims.h * inDims.w == outDims.c * outDims.h * outDims.w then
            match planReshape inSh outSh with
            | .ok vp =>
              let cp := vp.copies.getD 0 default
              if desc.srcStrides == #[cp.inNStride, cp.inPlaneStride, cp.inRowStride, 2] &&
                 desc.dstStrides == #[cp.outNStride, cp.outPlaneStride, cp.outRowStride, 2] &&
                 (desc.explicitCopy? == some cp || (desc.explicitCopy? == none && desc.toViewCopy == cp)) then
                some (.reshape inId outId inDims outDims (lbl == "matmul_pack"), (outId, outDims) :: env)
              else none
            | .error _ => none
          else none
        | none => none
      | _ => none
    else none
  | "transpose" =>
    if desc.concatAxis? == none && inputs.size == 1 &&
       desc.d == 1 && desc.srcBaseOff == 0 && desc.dstBaseOff == 0 then
      match inputs.toList with
      | [inId] =>
        match lookupShape env inId with
        | some inDims =>
          let inSh : Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
          let outSh : Shape4D := { n := 1, c := outDims.c, h := outDims.h, w := outDims.w }
          if desc.inShape == inSh && desc.outShape == outSh then
            match matchTransposePerm? inDims outDims desc with
            | some perm => some (.transpose inId outId inDims outDims perm, (outId, outDims) :: env)
            | none => none
          else none
        | none => none
      | _ => none
    else none
  | "matmul_trA" | "matmul_trB" =>
    if desc.concatAxis? == none && inputs.size == 1 && desc.d == 1 &&
       desc.srcBaseOff == 0 && desc.dstBaseOff == 0 && outDims.h == 1 && desc.batchN > 0 then
      match inputs.toList with
      | [inId] =>
        match lookupShape env inId with
        | some inDims =>
          let heads := desc.batchN
          let rows := outDims.w
          let cols := inDims.w
          if inDims.h == 1 && inDims.c == heads * rows && outDims.c == heads * cols &&
             desc.inShape == { n := 1, c := inDims.c, h := 1, w := cols } &&
             desc.outShape == { n := 1, c := outDims.c, h := 1, w := rows } then
            match planMatmulScratchTranspose heads rows cols with
            | .ok (cp, _) =>
              if desc.transposeCW == cp.transposeCW && desc.explicitCopy? == some cp then
                some (.matmulTr inId outId heads rows cols, (outId, outDims) :: env)
              else none
            | .error _ => none
          else none
        | none => none
      | _ => none
    else none
  | "const_anchor" =>
    if desc.concatAxis? == none && inputs.size == 1 && !desc.transposeCW &&
       desc.batchN == 1 && desc.d == 1 && desc.srcBaseOff == 0 && desc.dstBaseOff == 0 &&
       outDims == { c := 1, h := 1, w := 1 } then
      match inputs.toList with
      | [inId] =>
        match lookupShape env inId with
        | some inDims =>
          let inSh : Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
          let oneSh : Shape4D := { n := 1, c := 1, h := 1, w := 1 }
          if desc.inShape == inSh && desc.outShape == oneSh then
            some (.constAnchor inId outId inDims, (outId, outDims) :: env)
          else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- Extract one modelled fp16 PE or standalone NE activation node against the current shape environment. -/
def extractDagNode (env : List (ValueId × TensorDims)) (nd : IRNode AneOp) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if outTy.dtype != .fp16 then none
    else if (lookupShape env outId).isSome then none
    else match parseDims4D? outTy.shape with
      | none => none
      | some outDims =>
        match nd.op with
        | .pe (.unary op) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match op with
                | .abs => some (.unary inId outId outDims .peAbs, (outId, outDims) :: env)
                | .square => some (.unary inId outId outDims .peSquare, (outId, outDims) :: env)
                | .chain inScale bias scale =>
                  if inScale.isSome || bias.isSome || scale.isSome then
                    some (.unary inId outId outDims (.peChain inScale bias scale), (outId, outDims) :: env)
                  else none
                | .binary .. => none
            | none => none
          | _ => none
        | .pe (.binary op rev) _ =>
          match nd.inputs.toList with
          | [xId, zId] =>
            match lookupShape env xId, lookupShape env zId with
            | some xDims, some zDims =>
              if bcastCompatible xDims zDims outDims then
                some (.binary xId zId outId xDims zDims outDims op rev, (outId, outDims) :: env)
              else none
            | _, _ => none
          | _ => none
        | .neAct (.act spec) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match extractNeActOp? spec with
                | some op => some (.unary inId outId outDims (.neAct op), (outId, outDims) :: env)
                | none => none
            | none => none
          | _ => none
        | .neConv kh kw sh sw pad mode cin cout (.fp16 wBytes) bias? act _ _ _ hx vy edgePad =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId, mode.toConv3x3Mode?, extractConvAct? act with
            | some inDims, some cMode, some actDesc =>
              let bWords? := bias?.map f16BytesToWords
              if neConvGeomOk inDims outDims cMode kh kw sh sw cin cout pad wBytes bias? hx vy edgePad &&
                 (effectiveConvBias? (cout * (hx * vy)) bWords? actDesc).isSome then
                let cs : ConvSpec := {
                  kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
                  cin := cin, cout := cout, stride := max sh sw, pad := pad,
                  kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
                  hx := hx, vy := vy, edgePad := edgePad
                }
                let pt := cs.padTop
                let pl := cs.padLeft
                let isDw := !(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1
                let wWords := f16BytesToWords wBytes
                some (.neConv inId outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad,
                  (outId, outDims) :: env)
              else none
            | _, _, _ => none
          | _ => none
        | .neConv kh kw sh sw pad mode cin cout (.quant q) bias? act _ _ _ hx vy edgePad =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId, extractConvAct? act with
            | some inDims, some actDesc =>
              if hx == 1 && vy == 1 && !edgePad &&
                 mode == .dense && sh == 1 && sw == 1 &&
                 ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) &&
                 inDims.c == cin && outDims.c == cout && neConvBiasBytesOk bias? cout then
                let cs : ConvSpec := {
                  kernelSize := max kh kw, mode := .dense, h := inDims.h, w := inDims.w,
                  cin := cin, cout := cout, stride := 1, pad := pad,
                  kh? := some kh, kw? := some kw, sy? := some 1, sx? := some 1
                }
                let pt := cs.padTop
                let pl := cs.padLeft
                if neConvPadValid cs .dense kh kw 1 1 cin cout inDims.h inDims.w pad &&
                   outDims.h == cs.outH && outDims.w == cs.outW && pt < kh && pl < kw then
                  match extractQuantConvWeights? q cout cin (kh * kw) with
                  | some qWeights =>
                    let bWords? := bias?.map f16BytesToWords
                    if neConvQuantBiasOk qWeights cout bWords? && actDesc.quantSupported qWeights.isPalette then
                      some (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bWords? actDesc,
                        (outId, outDims) :: env)
                    else none
                  | none => none
                else none
              else none
            | _, _ => none
          | _ => none
        | .pe (.pool op kh kw sh sw pad excl) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              match poolAxisGeom inDims.h kh sh pad true, poolAxisGeom inDims.w kw sw pad false with
              | .ok gh, .ok gw =>
                if 1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
                   (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                   gh.padBefore < kh && gw.padBefore < kw &&
                   outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out then
                  let kind : PePoolKind := match op with | .max => .max | .avg => .avg excl
                  some (.pePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore kind,
                    (outId, outDims) :: env)
                else none
              | _, _ => none
            | none => none
          | _ => none
        | .neAct (.nePool op kh kw sh sw pad excl) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              match poolAxisGeom inDims.h kh sh pad true, poolAxisGeom inDims.w kw sw pad false with
              | .ok gh, .ok gw =>
                let avgPadOk : Bool := match op with
                  | .max => true
                  | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                                      gw.padBefore == 0 && gw.padAfter == 0)
                if 1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
                   (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                   gh.padBefore < kh && gw.padBefore < kw &&
                   outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out &&
                   avgPadOk then
                  let kind : NePoolKind := match op with
                    | .max => .max
                    | .avg => .avg (invF16 (kh * kw))
                  some (.nePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore kind,
                    (outId, outDims) :: env)
                else none
              | _, _ => none
            | none => none
          | _ => none
        | .pe (.reduce op axes eps) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              let epsOk : Bool := !op.usesEps ||
                (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))
              let expOutC := if axes.reduceC then 1 else inDims.c
              let expOutH := if axes.reduceH then 1 else inDims.h
              if !axes.isEmpty && (axes.reduceW || inDims.w == 1) && epsOk &&
                 inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                 outDims.c == expOutC && outDims.h == expOutH && outDims.w == 1 then
                let count := (if axes.reduceC then inDims.c else 1) *
                  (if axes.reduceH then inDims.h else 1) * inDims.w
                let kind := peReduceKindOf op count eps
                some (.peReduce inId outId inDims outDims axes.reduceC axes.reduceH kind,
                  (outId, outDims) :: env)
              else none
            | none => none
          | _ => none
        | .neAct (.channelReduce op) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              let kind? : Option NeChannelReduceKind := match op with
                | .max => some .max
                | .min => some .min
                | .sum => some (.sum 0x3c00)
                | .mean => if inDims.c <= 16384 then some (.sum (invF16 inDims.c)) else none
                | _ => none
              match kind? with
              | some kind =>
                if inDims.c <= 65535 &&
                   outDims.c == 1 && outDims.h == inDims.h && outDims.w == inDims.w then
                  some (.neChannelReduce inId outId inDims outDims kind, (outId, outDims) :: env)
                else none
              | none => none
            | none => none
          | _ => none
        | .neMatmul heads m k n trA trB scaleBits m0 totalM =>
          match nd.inputs.toList with
          | [aId, bId] =>
            match lookupShape env aId, lookupShape env bId with
            | some aDims, some bDims =>
              let effTotalM := if totalM == 0 then m else totalM
              if !trA && !trB && heads > 0 && 1 <= m && m <= 16 && k > 0 && n > 0 &&
                 m0 + m <= effTotalM && f16IsFinite scaleBits &&
                 aDims == { c := heads * effTotalM, h := 1, w := k } &&
                 bDims == { c := heads * k, h := 1, w := n } &&
                 outDims == { c := heads * m, h := 1, w := n } then
                some (.neMatmul aId bId outId heads m k n m0 effTotalM scaleBits,
                  (outId, outDims) :: env)
              else none
            | _, _ => none
          | _ => none
        | .dmaView desc lbl =>
          extractDagDmaViewNode env nd.inputs outId outDims desc lbl
  | _ => none

/-- Extract a topological sequence of modelled DAG nodes. -/
def extractDagNodes (env : List (ValueId × TensorDims)) :
    List (IRNode AneOp) → Option (List DagAneNode × List (ValueId × TensorDims))
  | [] => some ([], env)
  | nd :: rest =>
    match extractDagNode env nd with
    | none => none
    | some (dNode, env') =>
      match extractDagNodes env' rest with
      | none => none
      | some (dNodes, envFinal) => some (dNode :: dNodes, envFinal)

/-- Check that every non-identity bit-preserving `.reshape (applyNorm = false)` and
    non-identity `.transpose` node in `nodes` consumes a value already known to be
    `neNorm`-normalized (i.e. produced by a normalizing op, not a raw graph input).
    Raw-input non-identity reshape/transpose is outside the formally verified bit-exact subset
    (hardware `neView` applies `neNorm` on reads), so non-strict mode passes it through while
    `--strict-verified` fails closed. -/
def dagNodesNormOk (normed : List ValueId) : List DagAneNode → Bool
  | [] => true
  | nd :: rest =>
    match nd with
    | .reshape inId outId inD outD false =>
      if inD == outD then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNodesNormOk normed' rest
      else
        normed.contains inId && dagNodesNormOk (outId :: normed) rest
    | .transpose inId outId _ _ perm =>
      if perm == #[0, 1, 2, 3] then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNodesNormOk normed' rest
      else
        normed.contains inId && dagNodesNormOk (outId :: normed) rest
    | .cSlice inId outId _ _ _ =>
      let normed' := if normed.contains inId then outId :: normed else normed
      dagNodesNormOk normed' rest
    | .cConcat inIds outId _ _ =>
      let normed' := if inIds.all (normed.contains ·) then outId :: normed else normed
      dagNodesNormOk normed' rest
    | .slice4D inId outId _ _ _ _ _ _ _ =>
      normed.contains inId && dagNodesNormOk (outId :: normed) rest
    | .hwConcat inIds outId _ _ _ =>
      inIds.all (normed.contains ·) && dagNodesNormOk (outId :: normed) rest
    | _ =>
      dagNodesNormOk (nd.outId :: normed) rest

/-- Check whether every view/slice/concat node in `nodes` and every graph output in `outIds`
    is guaranteed `neNorm`-normalized without assuming raw graph inputs are `neNorm`-normalized.
    Returns `true` iff NO raw graph input can reach any non-identity `reshape (applyNorm = false)`,
    non-identity `transpose`, `cSlice`, `cConcat`, `slice4D`, `hwConcat`, or unnormalized output
    `pack_out`. -/
def dagNormFreeAux (normed : List ValueId) (outIds : List ValueId) : List DagAneNode → Bool
  | [] => outIds.all (normed.contains ·)
  | nd :: rest =>
    match nd with
    | .reshape inId outId inD outD false =>
      if inD == outD then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNormFreeAux normed' outIds rest
      else
        normed.contains inId && dagNormFreeAux (outId :: normed) outIds rest
    | .transpose inId outId _ _ perm =>
      if perm == #[0, 1, 2, 3] then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNormFreeAux normed' outIds rest
      else
        normed.contains inId && dagNormFreeAux (outId :: normed) outIds rest
    | .cSlice inId outId _ _ _ =>
      normed.contains inId && dagNormFreeAux (outId :: normed) outIds rest
    | .cConcat inIds outId _ _ =>
      inIds.all (normed.contains ·) && dagNormFreeAux (outId :: normed) outIds rest
    | .slice4D inId outId _ _ _ _ _ _ _ =>
      normed.contains inId && dagNormFreeAux (outId :: normed) outIds rest
    | .hwConcat inIds outId _ _ _ =>
      inIds.all (normed.contains ·) && dagNormFreeAux (outId :: normed) outIds rest
    | _ =>
      dagNormFreeAux (nd.outId :: normed) outIds rest

/-- `true` iff every node in `nodes` consumes only `ValueId`s already in `normed` or produced by
    an earlier node in `nodes`. Always `true` for topologically well-formed DAGs when initialized
    with the graph input `ValueId`s. -/
def dagNodesAllCovered (normed : List ValueId) : List DagAneNode → Bool
  | [] => true
  | nd :: rest =>
    nd.inIds.all (normed.contains ·) && dagNodesAllCovered (nd.outId :: normed) rest

/-- `true` iff a raw graph input can reach a view (`reshape`/`transpose`/`slice4D`/`hwConcat`),
    `cSlice`/`cConcat`, or unnormalized output `pack_out`, requiring `neNorm`-normalized raw
    graph inputs (`EnvNeNorm` / `MultiDagInputsNeNorm`) for bit-exact hardware execution.
    `initNormed` seeds values already known to be `neNorm`-invariant (e.g. bundled static constants
    whose words satisfy `neNorm w == w`). -/
def dagNeedsInputNeNorm (nodes : List DagAneNode) (outIds : List ValueId)
    (initNormed : List ValueId := []) : Bool :=
  !dagNormFreeAux initNormed outIds nodes

/-- Spec-owned decidable extractor for multi-task (`N ≥ 1`) PE + NE Act `AneProgram` DAGs
    (`1..3` physical input surfaces, `1` output surface, no donations, positive 4D `[1, C, H, W]`
    shapes, fresh SSA outputs, and no raw-input views/slices/concats). -/
def extractDagAne? (prog : AneProgram) : Option DagAneDesc :=
  if !prog.donations.isEmpty then none
  else if prog.graph.nodes.size < 1 || !hasNoDupIds (prog.staticConsts.toList.map Prod.fst) then none
  else match prog.graph.outputs.toList with
    | [outId] =>
      match extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
      | none => none
      | some inps =>
        let inpsArr := inps.toArray
        let rawPhysIn := rawPhysicalInputCount inpsArr
        if (staticDagInputs inpsArr).size != prog.staticConsts.size ||
           !runtimeBeforeStatic inps || rawPhysIn < 1 || rawPhysIn > 3 then none
        else
          let env0 := dagInputShapeEnv inps
          match extractDagNodes env0 prog.graph.nodes.toList with
          | none => none
          | some (dNodes, envFinal) =>
            if dagNeedsInputNeNorm dNodes [outId] (staticNormedIds inps) then none
            else if (lookupShape env0 outId).isSome then none
            else match lookupShape envFinal outId with
              | none => none
              | some outDims =>
                some {
                  inputs := inpsArr
                  nodes := dNodes.toArray
                  outId := outId
                  outDims := outDims
                }
    | _ => none

/-- Spec-owned descriptor of one graph output in a `MultiDagAneDesc`. -/
structure DagAneOutput where
  id : ValueId
  dims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Spec-owned descriptor of a multi-output (`K ≥ 1`) multi-task (`N ≥ 1`) PE + NE Act + NE Conv +
    Pool + C-View `AneProgram` DAG. -/
structure MultiDagAneDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outputs : Array DagAneOutput
  deriving Repr, BEq, DecidableEq

/-- Runtime (non-static) inputs of a `DagAneDesc`. -/
def DagAneDesc.runtimeInputs (desc : DagAneDesc) : Array DagAneInput :=
  runtimeDagInputs desc.inputs

/-- Bundled static constant inputs of a `DagAneDesc`. -/
def DagAneDesc.staticInputs (desc : DagAneDesc) : Array DagAneInput :=
  staticDagInputs desc.inputs

/-- Runtime (non-static) inputs of a `MultiDagAneDesc`. -/
def MultiDagAneDesc.runtimeInputs (desc : MultiDagAneDesc) : Array DagAneInput :=
  runtimeDagInputs desc.inputs

/-- Bundled static constant inputs of a `MultiDagAneDesc`. -/
def MultiDagAneDesc.staticInputs (desc : MultiDagAneDesc) : Array DagAneInput :=
  staticDagInputs desc.inputs

/-- `true` iff a raw runtime graph input in `desc` can reach a view (`reshape`/`transpose`/`slice4D`/`hwConcat`),
    `cSlice`/`cConcat`, an unnormalized output `pack_out`, or a packed runtime input requiring `unpack_in`,
    requiring `MultiDagInputsNeNorm`.
    Static constant inputs whose payload words are `neNorm`-invariant do NOT trigger this flag. -/
def MultiDagAneDesc.needsInputNeNorm (desc : MultiDagAneDesc) : Bool :=
  dagNeedsInputNeNorm desc.nodes.toList (desc.outputs.toList.map (·.id))
    (staticNormedIds desc.inputs.toList) ||
  !(packRuntimeInputPlan desc.inputs.toList desc.nodes.toList).unpackedInputIds.isEmpty

/-- Extract graph outputs against initial and final shape environments, requiring every output
    to be produced by a graph node (not directly a graph input) and bound in `envFinal`. -/
def extractDagOutputs (env0 envFinal : List (ValueId × TensorDims)) :
    List ValueId → Option (List DagAneOutput)
  | [] => some []
  | outId :: rest =>
    if (lookupShape env0 outId).isSome then none
    else match lookupShape envFinal outId, extractDagOutputs env0 envFinal rest with
      | some d, some outs => some ({ id := outId, dims := d } :: outs)
      | _, _ => none

/-- Spec-owned decidable extractor for multi-output (`K ≥ 1`) multi-task (`N ≥ 1`) modelled
    `AneProgram` DAGs (`1..3` physical input surfaces, `≥ 1` outputs, any `prog.donations`, positive 4D
    `[1, C, H, W]` shapes, fresh SSA outputs). Accepts raw inputs feeding views/slices/concats
    (tracked via `MultiDagAneDesc.needsInputNeNorm`). -/
def extractMultiDagAne? (prog : AneProgram) : Option MultiDagAneDesc :=
  if prog.graph.nodes.size < 1 || prog.graph.outputs.size < 1 ||
     !hasNoDupIds (prog.staticConsts.toList.map Prod.fst) then none
  else match extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
    | none => none
    | some inps =>
      let inpsArr := inps.toArray
      let physIn := physicalInputCount inpsArr
      if (staticDagInputs inpsArr).size != prog.staticConsts.size ||
         !runtimeBeforeStatic inps || physIn < 1 || physIn > 3 then none
      else
        let env0 := dagInputShapeEnv inps
        match extractDagNodes env0 prog.graph.nodes.toList with
        | none => none
        | some (dNodes, envFinal) =>
          match extractDagOutputs env0 envFinal prog.graph.outputs.toList with
            | none => none
            | some outs =>
              some {
                inputs := inpsArr
                nodes := dNodes.toArray
                outputs := outs.toArray
              }

/-- Decidable predicate asserting `prog` is a modelled multi-output `AneProgram` DAG. -/
def MultiDagAneProgram (prog : AneProgram) : Prop :=
  (extractMultiDagAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (MultiDagAneProgram prog) :=
  inferInstanceAs (Decidable ((extractMultiDagAne? prog).isSome = true))

/-- Extract the `MultiDagAneDesc` witnessed by `h : MultiDagAneProgram prog`. -/
def multiDagAneDesc (prog : AneProgram) (h : MultiDagAneProgram prog) : MultiDagAneDesc :=
  (extractMultiDagAne? prog).get h

/-- Cumulative packed byte offset of logical output `oi` inside the single ABI v3 HWX output
    surface (sum of `surfSpan outs[j].dims` for `j < oi`, matching `MemoryPlan.packOutputSlots`). -/
def packedOutOffset (outs : Array DagAneOutput) (oi : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    if h : j < min oi outs.size then
      have hj : j < outs.size := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
      go (j + 1) (acc + surfSpan outs[j].dims)
    else acc
  termination_by min oi outs.size - j
  go 0 0

/-- Total packed byte size of all logical outputs in `outs`. -/
def packedOutTotalBytes (outs : Array DagAneOutput) : Nat :=
  packedOutOffset outs outs.size

/-- Read element `(ch, r, col)` from a `Machine.Surface UInt16` at 64B-aligned byte offset
    `byteOff`. Reduces definitionally to `elem d s ch r col` when `byteOff = 0`. -/
def elemAt (d : TensorDims) (byteOff : Nat) (s : Machine.Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) : Option UInt16 :=
  s.getD ((byteOff + surfOffset d ch.val r.val col.val) / 2) none

/-- Complete well-formedness invariant guaranteed by `extractMultiDagAne?`. -/
def MultiDagAneDesc.Valid (desc : MultiDagAneDesc) : Prop :=
  physicalInputCount desc.inputs ≥ 1 ∧
  (physicalInputCount desc.inputs ≤ 3 ∧ runtimeBeforeStatic desc.inputs.toList = true) ∧
  desc.nodes.size ≥ 1 ∧
  desc.outputs.size ≥ 1 ∧
  (desc.inputs.toList.map (·.id)).Nodup ∧
  (∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
  ∃ envFinal,
    DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal ∧
    ∀ out ∈ desc.outputs.toList,
      lookupShape (dagInputShapeEnv desc.inputs.toList) out.id = none ∧
      lookupShape envFinal out.id = some out.dims

/-- Decidable predicate asserting `prog` is a modelled multi-task PE + NE Act DAG `AneProgram`. -/
def DagAneProgram (prog : AneProgram) : Prop :=
  (extractDagAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (DagAneProgram prog) :=
  inferInstanceAs (Decidable ((extractDagAne? prog).isSome = true))

/-- Extract the `DagAneDesc` witnessed by `h : DagAneProgram prog`. -/
def dagAneDesc (prog : AneProgram) (h : DagAneProgram prog) : DagAneDesc :=
  (extractDagAne? prog).get h

-- ============================================================================
-- Pure DAG Evaluator (Independent of HWX, L2, and BAR 3)
-- ============================================================================

theorem filter_not_static_getElem_of_false :
    ∀ (l : List DagAneInput) (i : Nat) (hi : i < l.length),
      l[i].isStatic = false →
      ∃ hlt : ((l.take i).filter (!·.isStatic)).length < (l.filter (!·.isStatic)).length,
        (l.filter (!·.isStatic))[((l.take i).filter (!·.isStatic)).length]'hlt = l[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, hx => by
    have hx' : x.isStatic = false := hx
    refine ⟨by simp [List.filter, hx'], by simp [List.filter, hx']⟩
  | x :: xs, j + 1, hi, hx => by
    have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
    have hxj : xs[j].isStatic = false := hx
    obtain ⟨hlt, heq⟩ := filter_not_static_getElem_of_false xs j hj hxj
    cases hxs : x.isStatic with
    | true =>
      refine ⟨by simpa [List.take, List.filter, hxs] using hlt, ?_⟩
      simpa [List.take, List.filter, hxs] using heq
    | false =>
      refine ⟨by simpa [List.take, List.filter, hxs] using Nat.succ_lt_succ hlt, ?_⟩
      simpa [List.take, List.filter, hxs] using heq

/-- Resolve the fp16 tensor for logical input `i` of `inps` (from `wordsToTensor` if static,
    or from the corresponding runtime input in `xs` if non-static). -/
def dagInputTensor (inps : Array DagAneInput)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 (runtimeDagInputs inps)[i].dims)
    (i : Fin inps.size) : Tensor UInt16 inps[i].dims :=
  match hSt : inps[i].staticData? with
  | some ws => wordsToTensor inps[i].dims ws
  | none =>
    have hNotSt : inps.toList[i.val].isStatic = false := by
      have hSt' : inps.toList[i.val].staticData? = none := hSt
      rw [DagAneInput.isStatic, hSt']
      rfl
    have hEx := filter_not_static_getElem_of_false inps.toList i.val i.isLt hNotSt
    have hSizeEq : (runtimeDagInputs inps).size = (inps.toList.filter (!·.isStatic)).length := by
      rw [runtimeDagInputs, ← Array.length_toList, Array.toList_filter]
    have hLt : ((inps.toList.take i.val).filter (!·.isStatic)).length < (runtimeDagInputs inps).size :=
      hSizeEq ▸ hEx.1
    have hElemEq : (runtimeDagInputs inps)[((inps.toList.take i.val).filter (!·.isStatic)).length]'hLt = inps[i] := by
      have h1 : (runtimeDagInputs inps)[((inps.toList.take i.val).filter (!·.isStatic)).length]'hLt =
          (inps.toList.filter (!·.isStatic))[((inps.toList.take i.val).filter (!·.isStatic)).length]'hEx.1 := by
        rw [← Array.getElem_toList]
        simp only [runtimeDagInputs, Array.toList_filter]
      rw [h1, hEx.2]
      rfl
    hElemEq ▸ xs ⟨((inps.toList.take i.val).filter (!·.isStatic)).length, hLt⟩

/-- Dependent tuple of runtime input tensors indexed by runtime graph-input position. -/
def DagAneDesc.Inputs (desc : DagAneDesc) : Type :=
  (i : Fin desc.runtimeInputs.size) → Tensor UInt16 desc.runtimeInputs[i].dims

/-- Encode DAG runtime and bundled static constant inputs into physical HWX input surfaces. -/
def DagAneDesc.inputSurfaces (desc : DagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  let rt := Array.ofFn fun i : Fin desc.runtimeInputs.size =>
    surfaceOf desc.runtimeInputs[i].dims (xs i)
  if desc.staticInputs.isEmpty then rt
  else rt.push (packStaticConstSurface desc.staticInputs.toList)

/-- Value environment mapping `ValueId`s to shaped fp16 tensors during pure DAG evaluation. -/
abbrev DagVal := Sigma (Tensor UInt16)
abbrev DagEnv := List (ValueId × DagVal)

/-- Look up the shaped fp16 tensor bound to `v` in `env`. -/
def lookupDagVal (env : DagEnv) (v : ValueId) : Option DagVal :=
  match env with
  | [] => none
  | (k, val) :: rest => if k == v then some val else lookupDagVal rest v

/-- Initialize the pure DAG value environment from runtime graph inputs and bundled static constants. -/
def initDagEnv (desc : DagAneDesc) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, ⟨desc.inputs[i].dims, dagInputTensor desc.inputs xs i⟩)

/-- Pure mathematical scalar semantics of a unary `DagNodeOp` on an fp16 bit pattern. -/
def evalDagUnaryOp : DagNodeOp → UInt16 → UInt16
  | .peAbs, u => peF16Unary .abs u
  | .peSquare, u => peF16Unary .square u
  | .peChain inScale bias scale, u =>
    peF16Chain
      (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      u
  | .neAct op, u => op.eval u

/-- Look up all input tensors for a C-axis concatenation node, checking shape agreement. -/
def lookupDagConcatInputs (env : DagEnv) (hOut wOut : Nat) :
    List ValueId → List TensorDims → Option (List (Σ d : TensorDims, Tensor UInt16 d))
  | [], [] => some []
  | v :: vs, d :: ds =>
    match lookupDagVal env v, lookupDagConcatInputs env hOut wOut vs ds with
    | some ⟨d', t⟩, some rest =>
      if h : d' = d ∧ d.h = hOut ∧ d.w = wOut then
        some (⟨d, h.1 ▸ t⟩ :: rest)
      else none
    | _, _ => none
  | _, _ => none

/-- Look up channel `ch` across a list of C-axis concatenated tensors of uniform `(hOut, wOut)`. -/
def evalConcatPixel (hOut wOut : Nat) :
    List (Σ d : TensorDims, Tensor UInt16 d) → Nat → Fin hOut → Fin wOut → UInt16
  | [], _, _, _ => 0x0000
  | ⟨d, t⟩ :: rest, ch, r, col =>
    if h : ch < d.c ∧ d.h = hOut ∧ d.w = wOut then
      t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
    else
      evalConcatPixel hOut wOut rest (ch - d.c) r col

/-- Look up all input tensors for an H/W-axis concatenation node, checking shape agreement. -/
def lookupDagHwConcatInputs (env : DagEnv) (axis : Nat) (outDims : TensorDims) :
    List ValueId → List TensorDims → Option (List (Σ d : TensorDims, Tensor UInt16 d))
  | [], [] => some []
  | v :: vs, d :: ds =>
    match lookupDagVal env v, lookupDagHwConcatInputs env axis outDims vs ds with
    | some ⟨d', t⟩, some rest =>
      if h : d' = d ∧ d.c = outDims.c ∧
             (if axis = 2 then d.w = outDims.w else d.h = outDims.h) then
        some (⟨d, h.1 ▸ t⟩ :: rest)
      else none
    | _, _ => none
  | _, _ => none

/-- Look up element `(ch, r, col)` across a list of H-axis (`axis = 2`) or W-axis (`axis = 3`)
    concatenated tensors. `axCoord` is the remaining coordinate along `axis`. -/
def evalHwConcatPixel (axis : Nat) (outDims : TensorDims) :
    List (Σ d : TensorDims, Tensor UInt16 d) → Fin outDims.c → Fin outDims.h → Fin outDims.w → Nat → UInt16
  | [], _, _, _, _ => 0x0000
  | ⟨d, t⟩ :: rest, ch, r, col, axCoord =>
    if axis = 2 then
      if h : axCoord < d.h ∧ d.c = outDims.c ∧ d.w = outDims.w then
        t ⟨ch.val, h.2.1.symm ▸ ch.isLt⟩ ⟨axCoord, h.1⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
      else
        evalHwConcatPixel axis outDims rest ch r col (axCoord - d.h)
    else
      if h : axCoord < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h then
        t ⟨ch.val, h.2.1.symm ▸ ch.isLt⟩ ⟨r.val, h.2.2.symm ▸ r.isLt⟩ ⟨axCoord, h.1⟩
      else
        evalHwConcatPixel axis outDims rest ch r col (axCoord - d.w)

/-- Look up all slice tensors for a multi-slice `matmulJoin` node, checking head-stacked shapes. -/
def lookupDagMatmulJoinInputs (env : DagEnv) (heads n : Nat) :
    List ValueId → List Nat → Option (List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n }))
  | [], [] => some []
  | v :: vs, mi :: ms =>
    match lookupDagVal env v, lookupDagMatmulJoinInputs env heads n vs ms with
    | some ⟨d', t⟩, some rest =>
      if h : d' = { c := heads * mi, h := 1, w := n } then
        some (⟨mi, h ▸ t⟩ :: rest)
      else none
    | _, _ => none
  | _, _ => none

/-- Look up row `remM` of head `bi` and column `ni` across a list of matmul slice tensors. -/
def evalMatmulJoinPixel (heads n : Nat) :
    List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n }) → Nat → Nat → Fin n → UInt16
  | [], _, _, _ => 0x0000
  | ⟨mi, t⟩ :: rest, bi, remM, ni =>
    if h : remM < mi ∧ bi < heads then
      have hCh : bi * mi + remM < heads * mi :=
        calc bi * mi + remM < bi * mi + mi := Nat.add_lt_add_left h.1 _
          _ = (bi + 1) * mi := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * mi := Nat.mul_le_mul_right mi h.2
      t ⟨bi * mi + remM, hCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
    else
      evalMatmulJoinPixel heads n rest bi (remM - mi) ni

/-- Evaluate one `DagAneNode` in the pure mathematical value environment. -/
def evalDagNode (env : DagEnv) : DagAneNode → Option DagEnv
  | .unary inId outId dims op =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = dims then
        let t' : Tensor UInt16 dims := h ▸ t
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t' ch r col)⟩) :: env)
      else none
    | none => none
  | .binary xId zId outId xDims zDims outDims op rev =>
    match lookupDagVal env xId, lookupDagVal env zId with
    | some ⟨dx, tx⟩, some ⟨dz, tz⟩ =>
      if h : dx = xDims ∧ dz = zDims ∧ outDims = bcastDims xDims zDims then
        if hb : BcastValid xDims outDims ∧ BcastValid zDims outDims then
          let tx' : Tensor UInt16 xDims := h.1 ▸ tx
          let tz' : Tensor UInt16 zDims := h.2.1 ▸ tz
          let outT : Tensor UInt16 outDims := fun ch r col =>
            let a := tx'.bget hb.1 ch r col
            let b := tz'.bget hb.2 ch r col
            if rev then peF16Binary (peBinOpToMachine op) b a
            else peF16Binary (peBinOpToMachine op) a b
          some ((outId, ⟨outDims, outT⟩) :: env)
        else none
      else none
    | _, _ => none
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    match lookupDagVal env inId, effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | some ⟨d, t⟩, some effBias? =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let cinW := if isDw then 1 else inDims.c
        let taps := kh * kw
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let weightAt (lane ci tp : Nat) : UInt16 :=
          weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
        let biasAt (lane : Nat) : UInt16 :=
          match effBias? with
          | none => 0x0000
          | some b => b.getD lane 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          let qy := r.val / vy
          let py := r.val % vy
          let qx := col.val / hx
          let px := col.val % hx
          let lane := (ch.val * vy + py) * hx + px
          act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
            readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val qy qx edgePad)
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | _, _ => none
  | .neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        match evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act (h ▸ t) with
        | some outT => some ((outId, ⟨outDims, outT⟩) :: env)
        | none => none
      else none
    | none => none
  | .pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .cSlice inId outId inDims outDims cStart =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c then
        let t' : Tensor UInt16 inDims := h.1 ▸ t
        let outT : Tensor UInt16 outDims := fun ch r col =>
          t' ⟨cStart + ch.val, by omega⟩ ⟨r.val, h.2.1 ▸ r.isLt⟩ ⟨col.val, h.2.2.1 ▸ col.isLt⟩
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .cConcat inIds outId inDims outDims =>
    match lookupDagConcatInputs env outDims.h outDims.w inIds inDims with
    | some ts =>
      let outT : Tensor UInt16 outDims := fun ch r col =>
        evalConcatPixel outDims.h outDims.w ts ch.val r col
      some ((outId, ⟨outDims, outT⟩) :: env)
    | none => none
  | .peReduce inId outId inDims outDims rc rh kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let outT := peReduceEvalTensor inDims outDims rc rh kind t'
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .neChannelReduce inId outId inDims outDims kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun _ r col =>
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .reshape inId outId inDims outDims applyNorm =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
             inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w then
        let t' : Tensor UInt16 inDims := h.1 ▸ t
        let outT : Tensor UInt16 outDims := fun ch r col =>
          let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
          let inHw := inDims.h * inDims.w
          have hInWPos : 0 < inDims.w := h.2.2.2.1
          have hInHwPos : 0 < inHw := Nat.mul_pos h.2.2.1 hInWPos
          have hFlatLt : flat < inDims.c * inHw := by
            have hr : r.val + 1 ≤ outDims.h := r.isLt
            have hch : ch.val + 1 ≤ outDims.c := ch.isLt
            have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
              have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ hch
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
            have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
              Nat.mul_le_mul_right _ hA
            rw [Nat.add_mul, Nat.one_mul] at hB
            have hcol := col.isLt
            have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
            omega
          have hInC : flat / inHw < inDims.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hRem : flat % inHw < inHw := Nat.mod_lt _ hInHwPos
          have hInH : (flat % inHw) / inDims.w < inDims.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hInW : (flat % inHw) % inDims.w < inDims.w := Nat.mod_lt _ hInWPos
          let v := t' ⟨flat / inHw, hInC⟩ ⟨(flat % inHw) / inDims.w, hInH⟩ ⟨(flat % inHw) % inDims.w, hInW⟩
          if applyNorm then neNorm v else v
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .transpose inId outId inDims outDims perm =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let outT : Tensor UInt16 outDims := fun ch r col =>
          let inC := transposeReadCoord perm ch.val r.val col.val 1
          let inH := transposeReadCoord perm ch.val r.val col.val 2
          let inW := transposeReadCoord perm ch.val r.val col.val 3
          if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
            t' ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
          else 0x0000
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .matmulTr inId outId heads rows cols =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = { c := heads * rows, h := 1, w := cols } ∧ 0 < heads ∧ 0 < rows ∧ 0 < cols then
        let t' : Tensor UInt16 { c := heads * rows, h := 1, w := cols } := h.1 ▸ t
        let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
        let outT : Tensor UInt16 outDims := fun outCh _ outW =>
          let bi := outCh.val / cols
          let ci := outCh.val % cols
          let ri := outW.val
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hci : ci < cols := Nat.mod_lt _ h.2.2.2
          have hri : ri < rows := outW.isLt
          have hInCh : bi * rows + ri < heads * rows :=
            calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
              _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
          neNorm (t' ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    match lookupDagVal env aId, lookupDagVal env bId with
    | some ⟨da, ta⟩, some ⟨db, tb⟩ =>
      if h : da = { c := heads * totalM, h := 1, w := k } ∧
             db = { c := heads * k, h := 1, w := n } ∧
             0 < heads ∧ 0 < m ∧ m0 + m ≤ totalM then
        let ta' : Tensor UInt16 { c := heads * totalM, h := 1, w := k } := h.1 ▸ ta
        let tb' : Tensor UInt16 { c := heads * k, h := 1, w := n } := h.2.1 ▸ tb
        let outDims : TensorDims := { c := heads * m, h := 1, w := n }
        let outT : Tensor UInt16 outDims := fun outCh _ ni =>
          let bi := outCh.val / m
          let mi := outCh.val % m
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hmi : mi < m := Nat.mod_lt _ h.2.2.2.1
          have hm0mi : m0 + mi < totalM := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmi m0) h.2.2.2.2
          have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
            calc bi * totalM + (m0 + mi) < bi * totalM + totalM := Nat.add_lt_add_left hm0mi _
              _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
          evalNeMatmulCell k scaleBits
            (fun ki =>
              if hki : ki < k then ta' ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩
              else 0x0000)
            (fun ki =>
              if hki : ki < k then
                have hBCh : bi * k + ki < heads * k :=
                  calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                    _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * k := Nat.mul_le_mul_right k hbi
                tb' ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni.val, ni.isLt⟩
              else 0x0000)
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | _, _ => none
  | .matmulJoin inIds outId heads totalM n sliceMs =>
    match lookupDagMatmulJoinInputs env heads n inIds sliceMs with
    | some ts =>
      if h : 0 < totalM then
        let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
        let outT : Tensor UInt16 outDims := fun outCh _ ni =>
          evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .constAnchor inId outId inDims =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w then
        let t' : Tensor UInt16 inDims := h.1 ▸ t
        let outDims : TensorDims := { c := 1, h := 1, w := 1 }
        let outT : Tensor UInt16 outDims := fun _ _ _ =>
          neNorm (t' ⟨0, h.2.1⟩ ⟨0, h.2.2.1⟩ ⟨0, h.2.2.2⟩)
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims ∧
             c0 + (outDims.c - 1) * cStep < inDims.c ∧
             h0 + (outDims.h - 1) * hStep < inDims.h ∧
             w0 + outDims.w ≤ inDims.w then
        let t' : Tensor UInt16 inDims := h.1 ▸ t
        let outT : Tensor UInt16 outDims := fun ch r col =>
          have hch : c0 + ch.val * cStep < inDims.c := by
            have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep :=
              Nat.mul_le_mul_right cStep (by omega)
            omega
          have hr : h0 + r.val * hStep < inDims.h := by
            have hle : r.val * hStep ≤ (outDims.h - 1) * hStep :=
              Nat.mul_le_mul_right hStep (by omega)
            omega
          t' ⟨c0 + ch.val * cStep, hch⟩ ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .hwConcat inIds outId inDims outDims axis =>
    match lookupDagHwConcatInputs env axis outDims inIds inDims with
    | some ts =>
      let outT : Tensor UInt16 outDims := fun ch r col =>
        evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)
      some ((outId, ⟨outDims, outT⟩) :: env)
    | none => none

/-- Evaluate a list of `DagAneNode`s sequentially in `env`. -/
def evalDagNodes (env : DagEnv) : List DagAneNode → Option DagEnv
  | [] => some env
  | nd :: rest =>
    match evalDagNode env nd with
    | none => none
    | some env' => evalDagNodes env' rest

/-- Pure mathematical evaluation of a `DagAneDesc`, returning the output tensor if well-formed. -/
def DagAneDesc.evalTensor (desc : DagAneDesc) (xs : desc.Inputs) :
    Option (Tensor UInt16 desc.outDims) :=
  match evalDagNodes (initDagEnv desc xs) desc.nodes.toList with
  | none => none
  | some envFinal =>
    match lookupDagVal envFinal desc.outId with
    | some ⟨d, t⟩ => if h : d = desc.outDims then some (h ▸ t) else none
    | none => none

-- ============================================================================
-- Validity & Totality Proofs (Zero Float Reasoning)
-- ============================================================================

private theorem parseDims4D_pos_dag {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

private theorem extractDagInputsWithStatic_props {sc : List (ValueId × Array UInt16)} :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputsWithStatic sc raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
  | [], _, h => by cases h; exact ⟨rfl, List.nodup_nil, by intro _ hmem; cases hmem⟩
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputsWithStatic at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputsWithStatic sc rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            have ⟨hlen, hnd, hpos⟩ := extractDagInputsWithStatic_props hr
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            cases hsc : lookupStaticConstWords sc id with
            | none =>
              simp only [hsc, Option.some.injEq] at h
              subst h
              refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_⟩
              intro inp hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact parseDims4D_pos_dag hd
              · exact hpos inp hmem'
            | some ws =>
              simp only [hsc] at h
              split at h
              · cases h
                refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_⟩
                intro inp hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact parseDims4D_pos_dag hd
                · exact hpos inp hmem'
              · cases h

private theorem lookupShape_pos_of_all {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

private theorem dagInputShapeEnv_pos {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

theorem tensorDims_eq_of_beq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true] at h
  rcases h with ⟨hc, hh, hw⟩
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hh, Nat.eq_of_beq_eq_true hw]

private theorem tensorDims_eq_of_not_bne {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

private theorem extractConvAct_valid_dag {act : ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none => cases h; trivial
  | relu => cases h; trivial
  | lut lspec =>
    unfold extractConvAct? at h
    cases hop : extractNeActOp? (.lut lspec) with
    | none => simp [hop] at h
    | some op =>
      simp only [hop] at h
      have hv := extractNeActOp_valid hop
      cases op <;> simp at h <;> subst h <;> exact ⟨hv, by simp, by simp⟩

private theorem f16BytesToWords_size (bs : ByteArray) :
    (f16BytesToWords bs).size = bs.size / 2 := by
  simp [f16BytesToWords]

private theorem lookupShapeList_props {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) :
    ∀ {vs : List ValueId} {ds : List TensorDims},
      lookupShapeList env vs = some ds →
      vs.length = ds.length ∧
      (∀ p ∈ vs.zip ds, lookupShape env p.1 = some p.2 ∧ 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
  | [], _, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | v :: vs, _, h => by
    unfold lookupShapeList at h
    cases hv : lookupShape env v with
    | none => simp [hv] at h
    | some d =>
      cases hr : lookupShapeList env vs with
      | none => simp [hv, hr] at h
      | some ds' =>
        simp only [hv, hr, Option.some.injEq] at h
        subst h
        have ⟨hlen, hrest⟩ := lookupShapeList_props hall hr
        refine ⟨by simp [hlen], fun p hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hv, lookupShape_pos_of_all hall hv⟩
        · exact hrest p hm'

private theorem matchTransposePerm_props {inDims outDims : TensorDims} {desc : DmaViewSpec}
    {perm : Array Nat}
    (h : matchTransposePerm? inDims outDims desc = some perm) :
    perm.size = 4 ∧ perm[0]! = 0 ∧ isValidPerm perm = true ∧
    outDims.c = dimAt inDims perm[1]! ∧
    outDims.h = dimAt inDims perm[2]! ∧
    outDims.w = dimAt inDims perm[3]! := by
  unfold matchTransposePerm? at h
  have hMem : perm ∈ transposeCands := List.mem_of_find?_eq_some h
  have hSat := List.find?_some h
  let inSh : Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
  cases hPlan : planTransposeViewCopy inSh perm with
  | none => rw [hPlan] at hSat; cases hSat
  | some pair =>
    rcases pair with ⟨y, cp⟩
    rw [hPlan] at hSat
    simp only [Bool.and_eq_true, beq_iff_eq] at hSat
    have hVP := hSat.1.1.1.1.1.1.1.1.1
    have hC := hSat.1.1.1.1.1.1.1.1.2
    have hH := hSat.1.1.1.1.1.1.1.2
    have hW := hSat.1.1.1.1.1.1.2
    simp only [transposeCands, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, hVP, hC, hH, hW⟩

private theorem extractDagHwConcatNode_valid {env : List (ValueId × TensorDims)}
    {inputs : Array ValueId} {outId : ValueId} {outDims : TensorDims}
    {desc : DmaViewSpec} {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (hfreshNone : lookupShape env outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (h : extractDagHwConcatNode env inputs outId outDims desc = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagHwConcatNode at h
  dsimp only at h
  cases hluList : lookupShapeList env inputs.toList with
  | none => simp [hluList] at h
  | some inDims =>
    simp only [hluList] at h
    let ax := desc.concatAxis?.getD 0
    let compatOk :=
      if ax == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
      else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
    let sumOk := hwConcatSumAxis ax inDims == (if ax == 2 then outDims.h else outDims.w)
    change (if ((ax == 2 || ax == 3) && inputs.size >= 2 &&
         desc.concatInShapes.size == inputs.size &&
         (desc.concatInShapes.toList.zip inDims).all
           (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
         desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
         compatOk && sumOk) = true then _ else none) = some (dNode, env') at h
    by_cases hhwOk :
      ((ax == 2 || ax == 3) && inputs.size >= 2 &&
       desc.concatInShapes.size == inputs.size &&
       (desc.concatInShapes.toList.zip inDims).all
         (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
       desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
       compatOk && sumOk) = true
    · simp only [hhwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hhwOk
      rcases hhwOk with ⟨⟨⟨⟨⟨⟨hAxVal, hsz⟩, _⟩, _⟩, _⟩, hCompat⟩, hSum⟩
      have ⟨hlen, hzip⟩ := lookupShapeList_props hall hluList
      have hSum' : hwConcatSumAxis ax inDims = (if ax = 2 then outDims.h else outDims.w) := by
        rcases hAxVal with h2 | h3
        · simpa [sumOk, h2] using hSum
        · simpa [sumOk, h3] using hSum
      have hWAlign : ax = 3 → wConcatPrefixAligned 0 inDims = true := by
        intro h3
        simp only [compatOk, h3, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hCompat
        exact hCompat.2
      refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hAxVal,
        by simpa using hsz, hlen, ?_, hSum', hWAlign⟩, rfl, ?_⟩
      · intro p hp
        have ⟨hlu, hc, hh, hw⟩ := hzip p hp
        have hMemD : p.2 ∈ inDims := (List.of_mem_zip hp).2
        rcases hAxVal with h2 | h3
        · simp only [compatOk, h2, beq_self_eq_true, ↓reduceIte] at hCompat
          have hd := List.all_eq_true.mp hCompat p.2 hMemD
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          exact ⟨hlu, hc, hh, hw, hd.1, fun _ => hd.2, fun h => absurd (h2.symm.trans h) (by decide)⟩
        · simp only [compatOk, h3, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true] at hCompat
          have hd := List.all_eq_true.mp hCompat.1 p.2 hMemD
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          exact ⟨hlu, hc, hh, hw, hd.1, fun h => absurd (h3.symm.trans h) (by decide), fun _ => hd.2⟩
      · intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
        · exact houtPos
        · exact hall p hm'
    · simp only [hhwOk] at h; cases h

private theorem extractDagSliceNode_valid {env : List (ValueId × TensorDims)}
    {inputs : Array ValueId} {outId : ValueId} {outDims : TensorDims}
    {desc : DmaViewSpec} {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (hfreshNone : lookupShape env outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (h : extractDagSliceNode env inputs outId outDims desc = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagSliceNode at h
  cases hInL : inputs.toList with
  | nil => simp [hInL] at h
  | cons inId restIn =>
    cases restIn with
    | cons _ _ => simp [hInL] at h
    | nil =>
      simp only [hInL] at h
      cases hin : lookupShape env inId with
      | none => simp [hin] at h
      | some inDims =>
        simp only [hin] at h
        let plane := surfPlane inDims
        let row := surfRow inDims
        let srcPlane := desc.srcStrides.getD 1 0
        let srcRow := desc.srcStrides.getD 2 0
        change (if (desc.inShape == { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } &&
            desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
            plane > 0 && row > 0) = true then _ else none) = some (dNode, env') at h
        by_cases hShOk : (desc.inShape == { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } &&
            desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
            plane > 0 && row > 0) = true
        · simp only [hShOk, ↓reduceIte] at h
          let c0 := desc.srcBaseOff / plane
          let rem1 := desc.srcBaseOff % plane
          let h0 := rem1 / row
          let rem2 := rem1 % row
          let w0 := rem2 / 2
          let cStepOk :=
            if outDims.c == 1 then srcPlane == 0 || srcPlane % plane == 0
            else srcPlane > 0 && srcPlane % plane == 0
          let hStepOk :=
            if outDims.h == 1 then srcRow == 0 || srcRow % row == 0
            else srcRow > 0 && srcRow % row == 0
          let cStep := if outDims.c == 1 then 1 else srcPlane / plane
          let hStep := if outDims.h == 1 then 1 else srcRow / row
          change (if (rem2 % 2 == 0 && w0 % 32 == 0 &&
              cStepOk && hStepOk && cStep >= 1 && hStep >= 1 &&
              c0 + (outDims.c - 1) * cStep < inDims.c &&
              h0 + (outDims.h - 1) * hStep < inDims.h &&
              w0 + outDims.w <= inDims.w) = true then _ else none) = some (dNode, env') at h
          by_cases hslCond : (rem2 % 2 == 0 && w0 % 32 == 0 &&
              cStepOk && hStepOk && cStep >= 1 && hStep >= 1 &&
              c0 + (outDims.c - 1) * cStep < inDims.c &&
              h0 + (outDims.h - 1) * hStep < inDims.h &&
              w0 + outDims.w <= inDims.w) = true
          · simp only [hslCond, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hslCond
            rcases hslCond with ⟨⟨⟨⟨⟨⟨⟨⟨_, hW0Mod⟩, _⟩, _⟩, hCStepGe⟩, hHStepGe⟩, hCBound⟩, hHBound⟩, hWBound⟩
            have hinPos := lookupShape_pos_of_all hall hin
            change (if (h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                cStep == 1 && hStep == 1) = true then _ else _) = some (dNode, env') at h
            by_cases hIsCSlice : (h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                cStep == 1 && hStep == 1) = true
            · simp only [hIsCSlice, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hIsCSlice
              rcases hIsCSlice with ⟨⟨⟨⟨⟨_, _⟩, hHEq⟩, hWEq⟩, hCS1⟩, _⟩
              rw [hCS1, Nat.mul_one] at hCBound
              dsimp only [c0, plane] at hCBound
              refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                hinPos.1, hinPos.2.1, hinPos.2.2, hHEq, hWEq, by omega⟩, rfl, ?_⟩
              intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
              · exact houtPos
              · exact hall p hm'
            · simp only [hIsCSlice] at h
              cases h
              refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                hinPos.1, hinPos.2.1, hinPos.2.2, hCStepGe, hHStepGe,
                fun h1 => by simp [h1], fun h1 => by simp [h1],
                hW0Mod, hCBound, hHBound, hWBound⟩, rfl, ?_⟩
              intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
              · exact houtPos
              · exact hall p hm'
          · simp only [hslCond] at h; cases h
        · simp only [hShOk] at h; cases h

private theorem extractDagDmaViewNode_valid {env : List (ValueId × TensorDims)}
    {inputs : Array ValueId} {outId : ValueId} {outDims : TensorDims}
    {desc : DmaViewSpec} {lbl : String} {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (hfreshNone : lookupShape env outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (h : extractDagDmaViewNode env inputs outId outDims desc lbl = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagDmaViewNode at h
  split at h
  · -- "concat"
    split at h
    · rename_i hcatCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcatCond
      rcases hcatCond with ⟨⟨⟨_, hsz⟩, _⟩, _⟩
      split at h
      · rename_i inDims hluList
        split at h
        · rename_i hcatOk
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcatOk
          rcases hcatOk with ⟨⟨⟨⟨_, _⟩, _⟩, hallHW⟩, hsumC⟩
          have ⟨hlen, hzip⟩ := lookupShapeList_props hall hluList
          have hhw : ∀ d ∈ inDims, d.h = outDims.h ∧ d.w = outDims.w := by
            intro d hd
            have h1 := List.all_eq_true.mp hallHW d hd
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact h1
          refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone,
            by simpa using hsz, hlen, ?_, hsumC⟩, rfl, ?_⟩
          · intro p hp
            have ⟨hlu, hc, _, _⟩ := hzip p hp
            have ⟨hh, hw⟩ := hhw p.2 (List.of_mem_zip hp).2
            exact ⟨hlu, hc, hh, hw⟩
          · intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
            · exact houtPos
            · exact hall p hm'
        · cases h
      · cases h
    · split at h
      · exact extractDagHwConcatNode_valid hall hfreshNone houtPos h
      · cases h
  · -- "const_cat"
    split at h
    · exact extractDagHwConcatNode_valid hall hfreshNone houtPos h
    · cases h
  · -- "matmul_join"
    split at h
    · rename_i hmjCond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hmjCond
      rcases hmjCond with ⟨⟨⟨⟨_, hsz⟩, _⟩, hBatchPos⟩, hOutH1⟩
      split at h
      · rename_i inDims hluList
        dsimp only at h
        split at h
        · rename_i hmjOk
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmjOk
          rcases hmjOk with ⟨⟨⟨⟨⟨⟨hDivOut, hTotPos⟩, _⟩, _⟩, _⟩, hallIn⟩, hSum⟩
          have ⟨hlen, hzip⟩ := lookupShapeList_props hall hluList
          have hOutEq : outDims = { c := desc.batchN * (outDims.c / desc.batchN), h := 1, w := outDims.w } := by
            cases outDims with
            | mk oc oh ow =>
              dsimp only at hDivOut hOutH1 ⊢
              have hmul : desc.batchN * (oc / desc.batchN) = oc := by
                have := Nat.div_add_mod oc desc.batchN; omega
              exact congrArg (fun x => TensorDims.mk x _ _) hmul.symm |>.trans (by rw [hOutH1])
          have hallSliceMs : (inDims.map (fun d => d.c / desc.batchN)).all
              (fun mi => decide (1 ≤ mi ∧ mi ≤ 16)) = true := by
            rw [List.all_eq_true]
            intro mi hmi
            rw [List.mem_map] at hmi
            rcases hmi with ⟨d, hd, rfl⟩
            have h1 := List.all_eq_true.mp hallIn d hd
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
            exact decide_eq_true ⟨h1.1.2, h1.2⟩
          have hZipMap : ∀ p ∈ inputs.toList.zip (inDims.map (fun d => d.c / desc.batchN)),
              lookupShape env p.1 = some { c := desc.batchN * p.2, h := 1, w := outDims.w } := by
            intro p hp
            rw [List.mem_iff_getElem] at hp
            rcases hp with ⟨i, hi, hpEq⟩
            simp only [List.length_zip, List.length_map, Array.length_toList] at hi
            have hi1 : i < inputs.toList.length := by omega
            have hi2 : i < inDims.length := by omega
            have hMemOrig : (inputs.toList[i], inDims[i]) ∈ inputs.toList.zip inDims := by
              rw [List.mem_iff_getElem]
              exact ⟨i, by simp; omega, by simp⟩
            have ⟨hlu, _, _, _⟩ := hzip _ hMemOrig
            have hdProp := List.all_eq_true.mp hallIn inDims[i] (List.getElem_mem hi2)
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdProp
            have hdEq : inDims[i] = { c := desc.batchN * (inDims[i].c / desc.batchN), h := 1, w := outDims.w } := by
              have hmul : desc.batchN * (inDims[i].c / desc.batchN) = inDims[i].c := by
                have := Nat.div_add_mod inDims[i].c desc.batchN; omega
              cases hd' : inDims[i] with
              | mk dc dh dw =>
                rw [hd'] at hdProp hmul; dsimp only at hdProp hmul
                exact congrArg (fun x => TensorDims.mk x _ _) hmul.symm |>.trans
                  (by rw [hdProp.1.1.1.1, hdProp.1.1.1.2])
            have hp1 : p.1 = inputs.toList[i] := by rw [← hpEq]; simp
            have hp2 : p.2 = inDims[i].c / desc.batchN := by rw [← hpEq]; simp
            rw [hp1, hp2, hlu]
            exact congrArg some hdEq
          refine ⟨⟨hBatchPos, hTotPos, houtPos.2.2, hfreshNone,
            by simpa using hsz, by simp [hlen], hallSliceMs, hSum, hZipMap⟩,
            by dsimp only [DagAneNode.outId, DagAneNode.outDims]; exact congrArg (fun d => (outId, d) :: env) hOutEq, ?_⟩
          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
          · exact houtPos
          · exact hall p hm'
        · cases h
      · cases h
    · cases h
  · -- "slice"
    split at h
    · exact extractDagSliceNode_valid hall hfreshNone houtPos h
    · cases h
  · -- "reshape"
    split at h
    · split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · rename_i hrCond
            split at h
            · split at h
              · cases h
                have hinPos := lookupShape_pos_of_all hall hin
                simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
                refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                  hinPos.1, hinPos.2.1, hinPos.2.2, hrCond.2⟩, rfl, ?_⟩
                intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                · exact houtPos
                · exact hall p hm'
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · -- "matmul_pack"
    split at h
    · split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · rename_i hrCond
            split at h
            · split at h
              · cases h
                have hinPos := lookupShape_pos_of_all hall hin
                simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
                refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                  hinPos.1, hinPos.2.1, hinPos.2.2, hrCond.2⟩, rfl, ?_⟩
                intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                · exact houtPos
                · exact hall p hm'
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · -- "transpose"
    split at h
    · split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · split at h
            · rename_i perm hPerm
              cases h
              have hinPos := lookupShape_pos_of_all hall hin
              have ⟨hSz, hP0, hVP, hC, hH, hW⟩ := matchTransposePerm_props hPerm
              refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                hinPos.1, hinPos.2.1, hinPos.2.2, hSz, hP0, hVP, hC, hH, hW⟩, rfl, ?_⟩
              intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
              · exact houtPos
              · exact hall p hm'
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · -- "matmul_trA"
    split at h
    · rename_i htrCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htrCond
      rcases htrCond with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hOutH1⟩, hBatchPos⟩
      split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · rename_i htrOk
            split at h
            · split at h
              · cases h
                have hinPos := lookupShape_pos_of_all hall hin
                simp only [Bool.and_eq_true, beq_iff_eq] at htrOk
                rcases htrOk with ⟨⟨⟨⟨hInH1, hInC⟩, hOutC⟩, _⟩, _⟩
                have hInEq : inDims = { c := desc.batchN * outDims.w, h := 1, w := inDims.w } := by
                  cases inDims; dsimp only at hInH1 hInC ⊢; simp [hInH1, hInC]
                have hOutEq : outDims = { c := desc.batchN * inDims.w, h := 1, w := outDims.w } := by
                  cases outDims; dsimp only at hOutH1 hOutC ⊢; simp [hOutH1, hOutC]
                refine ⟨⟨hBatchPos, houtPos.2.2, hinPos.2.2, hfreshNone, hInEq ▸ hin⟩,
                  by dsimp only [DagAneNode.outId, DagAneNode.outDims]; exact congrArg (fun d => (outId, d) :: env) hOutEq, ?_⟩
                intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                · exact houtPos
                · exact hall p hm'
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · -- "matmul_trB"
    split at h
    · rename_i htrCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htrCond
      rcases htrCond with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hOutH1⟩, hBatchPos⟩
      split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · rename_i htrOk
            split at h
            · split at h
              · cases h
                have hinPos := lookupShape_pos_of_all hall hin
                simp only [Bool.and_eq_true, beq_iff_eq] at htrOk
                rcases htrOk with ⟨⟨⟨⟨hInH1, hInC⟩, hOutC⟩, _⟩, _⟩
                have hInEq : inDims = { c := desc.batchN * outDims.w, h := 1, w := inDims.w } := by
                  cases inDims; dsimp only at hInH1 hInC ⊢; simp [hInH1, hInC]
                have hOutEq : outDims = { c := desc.batchN * inDims.w, h := 1, w := outDims.w } := by
                  cases outDims; dsimp only at hOutH1 hOutC ⊢; simp [hOutH1, hOutC]
                refine ⟨⟨hBatchPos, houtPos.2.2, hinPos.2.2, hfreshNone, hInEq ▸ hin⟩,
                  by dsimp only [DagAneNode.outId, DagAneNode.outDims]; exact congrArg (fun d => (outId, d) :: env) hOutEq, ?_⟩
                intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                · exact houtPos
                · exact hall p hm'
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · -- "const_anchor"
    split at h
    · rename_i hcaCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcaCond
      have hOutOne : outDims = { c := 1, h := 1, w := 1 } := tensorDims_eq_of_beq hcaCond.2
      split at h
      · rename_i inId _
        split at h
        · rename_i inDims hin
          dsimp only at h
          split at h
          · cases h
            have hinPos := lookupShape_pos_of_all hall hin
            refine ⟨⟨hinPos.1, hinPos.2.1, hinPos.2.2, hfreshNone, hin⟩,
              by dsimp only [DagAneNode.outId, DagAneNode.outDims]; exact congrArg (fun d => (outId, d) :: env) hOutOne, ?_⟩
            intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
            · exact houtPos
            · exact hall p hm'
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Soundness of `extractQuantConvWeights?`: any extracted `QuantConvWeights` satisfies `Valid`. -/
theorem extractQuantConvWeights_valid {q : QuantWeightSpec} {cout cin taps : Nat}
    {qWeights : QuantConvWeights}
    (h : extractQuantConvWeights? q cout cin taps = some qWeights) :
    qWeights.Valid cout cin taps := by
  unfold extractQuantConvWeights? at h
  split at h
  · cases h
  · rename_i hPre
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hPre
    have hFmtValid : q.format.isValid = true := by
      cases hf : q.format.isValid with | true => rfl | false => exact absurd hf hPre.1
    have hCodeSz : q.codes.size = cout * cin * taps := by
      exact Decidable.byContradiction fun hne => hPre.2 hne
    split at h
    · rename_i hPal
      dsimp only at h
      split at h
      · rename_i hCond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨_, _⟩, hPalSz⟩, hPalFin⟩, hCodesLt⟩
        have hWidth : q.format.wWidth = 1 ∨ q.format.wWidth = 2 ∨ q.format.wWidth = 4 ∨
            q.format.wWidth = 6 ∨ q.format.wWidth = 8 := by
          cases hf : q.format with
          | int8 | uint8 | int4 | uint4 => simp [hf, QuantFormat.isPalette] at hPal
          | pal b =>
            simp only [hf, QuantFormat.isValid, Bool.or_eq_true, beq_iff_eq] at hFmtValid
            simp only [QuantFormat.wWidth]
            rcases hFmtValid with (((h1 | h2) | h4) | h6) | h8
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
        refine ⟨hWidth, hPalSz, hPalFin, ?_, ?_⟩
        · exact hCodeSz
        · rw [hPalSz]; exact hCodesLt
      · cases h
    · split at h
      · rename_i hInt
        cases hCond : quantIntValidCond q cout with
        | false =>
          rw [hCond] at h; cases h
        | true =>
          rw [hCond] at h
          cases h
          unfold quantIntValidCond at hCond
          dsimp only at hCond
          simp only [Bool.and_eq_true] at hCond
          rcases hCond with ⟨⟨⟨hScAll, hFbs⟩, hZp⟩, _⟩
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hScAll
          rcases hScAll with ⟨⟨⟨_, hPexp⟩, hScSz⟩, hScPos⟩
          have hWKind : isIntegerWeightKind q.format.wKind = true := by
            cases hf : q.format with
            | int8 | uint8 | int4 | uint4 =>
              simp [QuantFormat.wKind, isIntegerWeightKind, wKindUint8, wKindInt8, wKindUint4, wKindInt4]
            | pal _ => simp [hf, QuantFormat.isInteger] at hInt
          have hNormSz : (match q.format with | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f) | _ => q.codes.data).size =
              cout * cin * taps := by
            cases q.format <;> simp [Array.size_map, hCodeSz]
          have hZpSz : ∀ zps, q.zeroPoints = some zps → zps.size = cout := by
            intro zps hz; simp only [hz, Bool.and_eq_true, beq_iff_eq] at hZp; exact hZp.1
          have hFbsLe : ∀ fbs, q.forcedBiasShift? = some fbs → fbs ≤ maxQuantBiasShift := by
            intro fbs hf; simp only [hf, decide_eq_true_eq] at hFbs; exact hFbs
          exact ⟨hWKind, hNormSz, hScSz, hScPos, hPexp, hZpSz, hFbsLe⟩
      · cases h

/-- Total evaluation of `evalNeConvQuantTensor` whenever `neConvQuantBiasOk` holds. -/
theorem evalNeConvQuantTensor_isSome {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    (hb : neConvQuantBiasOk qWeights outDims.c bias? = true) (t : Tensor UInt16 inDims) :
    ∃ outT, evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT := by
  unfold evalNeConvQuantTensor
  cases qWeights with
  | pal wWidth palette codes => exact ⟨_, rfl⟩
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    cases bias? with
    | none => exact ⟨_, rfl⟩
    | some b =>
      unfold neConvQuantBiasOk at hb
      simp only [Bool.and_eq_true] at hb
      have hOk := hb.2
      cases hf : foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error e => simp [hf, Except.isOk, Except.toBool] at hOk
      | ok pair => exact ⟨_, by dsimp only; rw [hf]⟩

private theorem extractDagNode_valid {env : List (ValueId × TensorDims)} {nd : IRNode AneOp}
    {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (h : extractDagNode env nd = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagNode at h
  split at h
  · rename_i outId outTy _
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hfresh
        have hfreshNone : lookupShape env outId = none := by
          cases hl : lookupShape env outId with
          | none => rfl
          | some _ => simp [hl] at hfresh
        split at h
        · cases h
        · rename_i outDims hout
          have houtPos := parseDims4D_pos_dag hout
          split at h
          · -- pe unary
            rename_i op _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · rename_i inScale bias scale
                    split at h
                    · rename_i hany
                      cases h
                      refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, hany⟩, rfl, ?_⟩
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    · cases h
                  · cases h
              · cases h
            · cases h
          · -- pe binary
            rename_i op rev _ _
            split at h
            · rename_i xId zId _
              split at h
              · rename_i xDims zDims hx hz
                split at h
                · rename_i hbc
                  cases h
                  have hxp := lookupShape_pos_of_all hall hx
                  have hzp := lookupShape_pos_of_all hall hz
                  unfold bcastCompatible at hbc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
                  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
                  have houtEq : outDims = bcastDims xDims zDims := by
                    cases outDims; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hx, hz, houtEq,
                    ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩,
                    ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- neAct
            rename_i spec _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · rename_i actOp hact
                    cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      extractNeActOp_valid hact⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
              · cases h
            · cases h
          · -- neConv
            rename_i kh kw sh sw pad mode cin cout wBytes bias? act _ _ _ hx vy edgePad _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims cMode actDesc hin hmode hact
                dsimp only at h
                split at h
                · rename_i hgeomAll
                  cases h
                  simp only [Bool.and_eq_true] at hgeomAll
                  rcases hgeomAll with ⟨hgeom, heffBias⟩
                  unfold neConvGeomOk at hgeom
                  dsimp only at hgeom
                  have hinPos := lookupShape_pos_of_all hall hin
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    beq_iff_eq, decide_eq_true_eq] at hgeom
                  rcases hgeom with
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcin, hcout⟩, hho⟩, hwo⟩, hkh1⟩, hkh16⟩, hkw1⟩, hkw8⟩,
                      hsh⟩, hsw⟩, hhx⟩, hvy⟩, hpadV⟩, hpt⟩, hpl⟩, hkh2⟩, hkw2⟩, hwSz⟩, hbOk⟩
                  let cs : ConvSpec := {
                    kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
                    cin := cin, cout := cout, stride := max sh sw, pad := pad,
                    kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
                    hx := hx, vy := vy, edgePad := edgePad
                  }
                  have hhxPos : 0 < hx := by omega
                  have hvyPos : 0 < vy := by omega
                  have hModH : outDims.h % vy = 0 := by
                    rw [hho]; exact Nat.mul_mod_left cs.outHq vy
                  have hModW : outDims.w % hx = 0 := by
                    rw [hwo]; exact Nat.mul_mod_left cs.outWq hx
                  have hDivH : outDims.h / vy = cs.outHq := by
                    rw [hho]; exact Nat.mul_div_cancel cs.outHq hvyPos
                  have hDivW : outDims.w / hx = cs.outWq := by
                    rw [hwo]; exact Nat.mul_div_cancel cs.outWq hhxPos
                  have hDwProp :
                      ((!(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1) = true →
                        inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sh = 1 ∧ sw = 1)) := by
                    intro hdw
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdw
                    rcases hdw with ⟨⟨hnot1x1, hcm⟩, hcinGt1⟩
                    have hnotAll : ¬(kh = 1 ∧ kw = 1 ∧ sh = 1 ∧ sw = 1) := by
                      intro ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4; simp at hnot1x1
                    have hcc : cin = cout := by
                      have h1x1F : cs.is1x1 = false := by
                        simp only [cs, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx]
                        exact hnot1x1
                      dsimp only [cs] at h1x1F
                      unfold neConvPadValid at hpadV
                      rw [h1x1F] at hpadV
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                        beq_iff_eq] at hpadV
                      rcases hpadV.1 with hne | hEq
                      · simp [bne, hcm] at hne
                      · exact hEq
                    exact ⟨by omega, by omega, hnotAll⟩
                  have hkh2' : kh = 2 → cs.padTop = 0 → (outDims.h / vy - 1) * sh + 2 ≤ inDims.h := by
                    intro hk hp
                    rw [hDivH]
                    dsimp only [cs] at hp ⊢
                    subst hk
                    simp only [hp, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not,
                      Nat.not_lt] at hkh2
                    exact hkh2
                  have hkw2' : kw = 2 → cs.padLeft = 0 → (outDims.w / hx - 1) * sw + 2 ≤ inDims.w := by
                    intro hk hp
                    rw [hDivW]
                    dsimp only [cs] at hp ⊢
                    subst hk
                    simp only [hp, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not,
                      Nat.not_lt] at hkw2
                    exact hkw2
                  have hwWordsSz : (f16BytesToWords wBytes).size =
                      outDims.c * (hx * vy) * (if (!(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1)
                        then 1 else inDims.c) * (kh * kw) := by
                    rw [f16BytesToWords_size, hwSz, hcout, hcin]
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                    omega
                  have hbWordsSz : ∀ b, bias?.map f16BytesToWords = some b → b.size = outDims.c * (hx * vy) := by
                    intro b hb
                    cases hbi : bias? with
                    | none => simp [hbi] at hb
                    | some bs =>
                      simp only [hbi, Option.map_some, Option.some.injEq] at hb
                      simp only [neConvBiasBytesOk, hbi, beq_iff_eq] at hbOk
                      rw [← hb, f16BytesToWords_size, hbOk, hcout]; omega
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                    hinPos.1, hinPos.2.1, hinPos.2.2,
                    hkh1, hkh16, hkw1, hkw8, hsh, hsw, hhx, hvy, hModH, hModW, hpt, hpl, hDwProp, hkh2', hkw2',
                    hwWordsSz, hbWordsSz, extractConvAct_valid_dag hact,
                    by rw [hcout]; exact heffBias⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- neConvQuant
            rename_i kh kw sh sw pad mode cin cout q bias? act _ _ _ hx vy edgePad _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims actDesc hin hact
                split at h
                · rename_i hPre
                  dsimp only at h
                  split at h
                  · rename_i hPad
                    cases hq : extractQuantConvWeights? q cout cin (kh * kw) with
                    | none => simp [hq] at h
                    | some qWeights =>
                      simp only [hq] at h
                      split at h
                      · rename_i hbActOk
                        cases h
                        have hinPos := lookupShape_pos_of_all hall hin
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hPre hPad hbActOk
                        rcases hPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hK⟩, hCin⟩, hCout⟩, _⟩
                        rcases hPad with ⟨⟨⟨⟨_, _⟩, _⟩, hPt⟩, hPl⟩
                        rcases hbActOk with ⟨hbOk, hActSup⟩
                        have hqv := extractQuantConvWeights_valid hq
                        rw [← hCout, ← hCin] at hqv
                        rw [← hCout] at hbOk
                        refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                          hinPos.1, hinPos.2.1, hinPos.2.2, hK, hPt, hPl, hqv, hbOk,
                          extractConvAct_valid_dag hact, hActSup⟩, rfl, ?_⟩
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact houtPos
                        · exact hall p hm'
                      · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · -- pePool
            rename_i op kh kw sh sw pad excl _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · rename_i gh gw _ _
                  split at h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh5⟩, hkw1⟩, hkw5⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh5, hkw1, hkw5, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                · cases h
              · cases h
            · cases h
          · -- nePool
            rename_i op kh kw sh sw pad excl _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · rename_i gh gw _ _
                  cases op <;> dsimp only at h <;> split at h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh15⟩, hkw1⟩, hkw8⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh15, hkw1, hkw8, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh15⟩, hkw1⟩, hkw8⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh15, hkw1, hkw8, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                · cases h
              · cases h
            · cases h
          · -- peReduce
            rename_i op axes eps _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                dsimp only at h
                by_cases hcond :
                  (!axes.isEmpty && (axes.reduceW || inDims.w == 1) &&
                    (!op.usesEps || (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))) &&
                    inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                    outDims.c == (if axes.reduceC then 1 else inDims.c) &&
                    outDims.h == (if axes.reduceH then 1 else inDims.h) && outDims.w == 1) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hinPos := lookupShape_pos_of_all hall hin
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hcMax⟩, hhMax⟩, hwMax⟩, hoc⟩, hoh⟩, how⟩
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                    hinPos.1, hinPos.2.1, hinPos.2.2, hcMax, hhMax, hwMax, hoc, hoh, how⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · simp only [hcond] at h; cases h
              · cases h
            · cases h
          · -- neChannelReduce
            rename_i op _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                dsimp only at h
                split at h
                · rename_i kind
                  by_cases hcond :
                    (inDims.c <= 65535 &&
                     outDims.c == 1 && outDims.h == inDims.h && outDims.w == inDims.w) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨⟨hcMax, hoc⟩, hoh⟩, how⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hcMax, hoc, hoh, how⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · simp only [hcond] at h; cases h
                · cases h
              · cases h
            · cases h
          · -- neMatmul
            rename_i heads m k n trA trB scaleBits m0 totalM _
            split at h
            · rename_i aId bId _
              split at h
              · rename_i aDims bDims ha hb
                dsimp only at h
                generalize (if totalM == 0 then m else totalM) = effTotalM at h
                split at h
                · rename_i hcond
                  cases h
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                  rcases hcond with
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hHeads⟩, hm1⟩, hm16⟩, hk0⟩, hn0⟩, hm0Le⟩, hFin⟩, haEq⟩, hbEq⟩, houtEq⟩
                  have haEq' : aDims = { c := heads * effTotalM, h := 1, w := k } :=
                    tensorDims_eq_of_beq haEq
                  have hbEq' : bDims = { c := heads * k, h := 1, w := n } :=
                    tensorDims_eq_of_beq hbEq
                  have houtEq' : outDims = { c := heads * m, h := 1, w := n } :=
                    tensorDims_eq_of_beq houtEq
                  subst haEq'; subst hbEq'; subst houtEq'
                  refine ⟨⟨hHeads, hm1, hm16, hk0, hn0, hm0Le, hFin, hfreshNone, ha, hb⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- dmaView
            rename_i desc lbl _
            exact extractDagDmaViewNode_valid hall hfreshNone houtPos h
  · cases h

private theorem extractDagNodes_valid :
    ∀ {env : List (ValueId × TensorDims)} {raw : List (IRNode AneOp)}
      {dNodes : List DagAneNode} {envFinal : List (ValueId × TensorDims)},
      (∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      extractDagNodes env raw = some (dNodes, envFinal) →
      dNodes.length = raw.length ∧ DagNodesValid env dNodes envFinal
  | env, [], dNodes, envFinal, _, h => by
    cases h; exact ⟨rfl, rfl⟩
  | env, nd :: rest, dNodes, envFinal, hall, h => by
    unfold extractDagNodes at h
    cases h1 : extractDagNode env nd with
    | none => simp [h1] at h
    | some pair1 =>
      rcases pair1 with ⟨dNode, env'⟩
      simp only [h1] at h
      cases h2 : extractDagNodes env' rest with
      | none => simp [h2] at h
      | some pair2 =>
        rcases pair2 with ⟨dRest, envF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hndV, henv', hall'⟩ := extractDagNode_valid hall h1
        subst henv'
        have ⟨hlen, hrestV⟩ := extractDagNodes_valid hall' h2
        exact ⟨by simp [hlen], hndV, hrestV⟩

/-- Every `DagAneDesc` produced by `extractDagAne?` satisfies `DagAneDesc.Valid`. -/
theorem extractDagAne_valid {prog : AneProgram} {desc : DagAneDesc}
    (h : extractDagAne? prog = some desc) : desc.Valid := by
  unfold extractDagAne? at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hsz
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_lt] at hsz
      rcases hsz with ⟨hNodesGe, _⟩
      split at h
      · rename_i outId _
        cases hi : extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          simp only [hi] at h
          split at h
          · cases h
          · rename_i hPhys
            simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq,
              not_or, Nat.not_lt] at hPhys
            rcases hPhys with ⟨⟨⟨_, hOrdF⟩, hPhysGe⟩, hPhysLe⟩
            have hOrd : runtimeBeforeStatic inps = true := by
              cases ho : runtimeBeforeStatic inps with
              | true => rfl
              | false => exact absurd ho hOrdF
            cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
            | none => simp [hn] at h
            | some pair =>
              rcases pair with ⟨dNodes, envFinal⟩
              simp only [hn] at h
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i hnotIn0
                  have hnotIn0' : lookupShape (dagInputShapeEnv inps) outId = none := by
                    cases hl : lookupShape (dagInputShapeEnv inps) outId with
                    | none => rfl
                    | some _ => simp [hl] at hnotIn0
                  cases ho : lookupShape envFinal outId with
                  | none => simp [ho] at h
                  | some outDims =>
                    simp only [ho, Option.some.injEq] at h
                    subst h
                    have ⟨_, hInNd, hInPos⟩ := extractDagInputsWithStatic_props hi
                    have ⟨hNdLen, hNdV⟩ := extractDagNodes_valid (dagInputShapeEnv_pos hInPos) hn
                    have hNdSz : dNodes.toArray.size = prog.graph.nodes.size := by
                      simpa [Array.length_toList] using hNdLen
                    have hPhysEq : physicalInputCount inps.toArray = rawPhysicalInputCount inps.toArray := by
                      unfold physicalInputCount rawPhysicalInputCount
                      unfold rawPhysicalInputCount at hPhysGe hPhysLe
                      cases hStE : (staticDagInputs inps.toArray).isEmpty <;>
                      · simp only [hStE, Bool.false_eq_true, ↓reduceIte] at hPhysGe hPhysLe
                        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                        by_cases h0 : (runtimeDagInputs inps.toArray).size = 0 <;> simp [h0] <;> omega
                    refine ⟨by dsimp only; omega, ⟨by dsimp only; omega, by simpa using hOrd⟩,
                      by dsimp only; omega,
                      by simpa using hInNd, by simpa using hInPos,
                      envFinal, by simpa using hNdV, by simpa using hnotIn0', ho⟩
      · cases h

theorem dagAneDesc_valid (prog : AneProgram) (h : DagAneProgram prog) :
    (dagAneDesc prog h).Valid :=
  extractDagAne_valid (Option.some_get h).symm

/-- Agreement between the static shape environment and the dynamic value environment. -/
def EnvShapesMatch (sEnv : List (ValueId × TensorDims)) (vEnv : DagEnv) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩

private theorem lookupDagVal_ofFn {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims) :
    lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
    ∃ t : Tensor UInt16 d,
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
        some ⟨d, t⟩ := by
  induction n with
  | zero => intro hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
  | succ k ih =>
    intro hl
    rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
    rw [List.ofFn_succ, lookupDagVal]
    by_cases hEq : (f 0).id == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨g 0, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact ih (fun i => f i.succ) (fun i => g i.succ) hl

private theorem array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem initDagEnv_shapesMatch (desc : DagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initDagEnv desc xs) := by
  intro v d hl
  rw [array_toList_eq_ofFn desc.inputs] at hl
  exact lookupDagVal_ofFn (fun i : Fin desc.inputs.size => desc.inputs[i])
    (fun i => dagInputTensor desc.inputs xs i) v d hl

private theorem lookupDagConcatInputs_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {hOut wOut : Nat} (hm : EnvShapesMatch sEnv vEnv) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims},
      inIds.length = inDims.length →
      (∀ p ∈ inIds.zip inDims,
        lookupShape sEnv p.1 = some p.2 ∧ 0 < p.2.c ∧ p.2.h = hOut ∧ p.2.w = wOut) →
      ∃ ts, lookupDagConcatInputs vEnv hOut wOut inIds inDims = some ts
  | [], [], _, _ => ⟨[], rfl⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | v :: vs, d :: ds, hlen, hall => by
    have ⟨hl, _, hh, hw⟩ : lookupShape sEnv v = some d ∧ 0 < d.c ∧ d.h = hOut ∧ d.w = wOut :=
      hall (v, d) (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := hm v d hl
    obtain ⟨rest, hrest⟩ := lookupDagConcatInputs_valid hm (by simpa using hlen)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨d, t⟩ :: rest, ?_⟩
    unfold lookupDagConcatInputs
    rw [ht, hrest]
    have hCond : d.h = hOut ∧ d.w = wOut := ⟨hh, hw⟩
    simp [hCond]

private theorem lookupDagHwConcatInputs_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {axis : Nat} {outDims : TensorDims} (hm : EnvShapesMatch sEnv vEnv) (hAx : axis = 2 ∨ axis = 3) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims},
      inIds.length = inDims.length →
      (∀ p ∈ inIds.zip inDims,
        lookupShape sEnv p.1 = some p.2 ∧
        0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w ∧
        p.2.c = outDims.c ∧
        (axis = 2 → p.2.w = outDims.w) ∧
        (axis = 3 → p.2.h = outDims.h)) →
      ∃ ts, lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts
  | [], [], _, _ => ⟨[], rfl⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | v :: vs, d :: ds, hlen, hall => by
    have ⟨hl, _, _, _, hc, h2, h3⟩ := hall (v, d) (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := hm v d hl
    obtain ⟨rest, hrest⟩ := lookupDagHwConcatInputs_valid hm hAx (by simpa using hlen)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨d, t⟩ :: rest, ?_⟩
    unfold lookupDagHwConcatInputs
    rw [ht, hrest]
    have hCond : d = d ∧ d.c = outDims.c ∧ (if axis = 2 then d.w = outDims.w else d.h = outDims.h) := by
      rcases hAx with rfl | rfl
      · exact ⟨rfl, hc, by simp; exact h2 rfl⟩
      · exact ⟨rfl, hc, by simp; exact h3 rfl⟩
    simp [hCond]

private theorem lookupDagMatmulJoinInputs_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {heads n : Nat} (hm : EnvShapesMatch sEnv vEnv) :
    ∀ {inIds : List ValueId} {sliceMs : List Nat},
      inIds.length = sliceMs.length →
      (∀ p ∈ inIds.zip sliceMs, lookupShape sEnv p.1 = some { c := heads * p.2, h := 1, w := n }) →
      ∃ ts, lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs = some ts
  | [], [], _, _ => ⟨[], rfl⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | v :: vs, mi :: ms, hlen, hall => by
    have hl : lookupShape sEnv v = some { c := heads * mi, h := 1, w := n } :=
      hall (v, mi) (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := hm v { c := heads * mi, h := 1, w := n } hl
    obtain ⟨rest, hrest⟩ := lookupDagMatmulJoinInputs_valid hm (by simpa using hlen)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨mi, t⟩ :: rest, ?_⟩
    unfold lookupDagMatmulJoinInputs
    rw [ht, hrest]
    simp

theorem evalDagNode_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {nd : DagAneNode}
    (hm : EnvShapesMatch sEnv vEnv) (hv : nd.Valid sEnv) :
    ∃ vEnv', evalDagNode vEnv nd = some vEnv' ∧
      EnvShapesMatch ((nd.outId, nd.outDims) :: sEnv) vEnv' := by
  cases nd with
  | unary inId outId dims op =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId dims hin
    refine ⟨(outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv, ?_, ?_⟩
    · simp [evalDagNode, ht]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨fun ch r col => evalDagUnaryOp op (t ch r col), rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | binary xId zId outId xDims zDims outDims op rev =>
    rcases hv with ⟨_, _, _, _, hx, hz, houtEq, hbx, hbz⟩
    obtain ⟨tx, htx⟩ := hm xId xDims hx
    obtain ⟨tz, htz⟩ := hm zId zDims hz
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine op) b a
      else peF16Binary (peBinOpToMachine op) a b
    have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
    have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]
      rw [htx, htz]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heffSome⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => simp [heff] at heffSome
    | some effBias? =>
      let cinW := if isDw then 1 else inDims.c
      let taps := kh * kw
      let readIn (ch y x : Nat) : UInt16 :=
        if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
          t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
        else 0x0000
      let weightAt (lane ci tp : Nat) : UInt16 :=
        weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
      let biasAt (lane : Nat) : UInt16 :=
        match (generalizing := false) effBias? with
        | none => 0x0000
        | some b => b.getD lane 0x0000
      let outT : Tensor UInt16 outDims := fun ch r col =>
        let qy := r.val / vy
        let py := r.val % vy
        let qx := col.val / hx
        let px := col.val % hx
        let lane := (ch.val * vy + py) * hx + px
        act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
          readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val qy qx edgePad)
      refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
      · simp only [evalDagNode, ht, heff, ↓reduceDIte]; rfl
      · intro v d hl
        dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
        unfold lookupShape at hl
        unfold lookupDagVal
        by_cases hEq : outId == v
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨outT, rfl⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
          exact hm v d hl
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, _, _, _, _, hbOk, _, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    obtain ⟨outT, hout⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hbOk t
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte, hout]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | cSlice inId outId inDims outDims cStart =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, hh, hw, hcb⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hh ▸ r.isLt⟩ ⟨col.val, hw ▸ col.isLt⟩
    have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
      ⟨rfl, hh, hw, hcb⟩
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | cConcat inIds outId inDims outDims =>
    rcases hv with ⟨_, _, _, _, _, hlen, hall, _⟩
    obtain ⟨ts, hts⟩ := lookupDagConcatInputs_valid hm hlen hall
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalConcatPixel outDims.h outDims.w ts ch.val r col
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, hts]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let outT := peReduceEvalTensor inDims outDims rc rh kind t
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c kind readIn r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | reshape inId outId inDims outDims applyNorm =>
    rcases hv with ⟨_, _, _, _, hin, hic, hih, hiw, hprod⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    have hcond : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
        inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w :=
      ⟨rfl, hic, hih, hiw, hprod⟩
    have hev : ∃ outT : Tensor UInt16 outDims,
        evalDagNode vEnv (.reshape inId outId inDims outDims applyNorm) =
          some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | transpose inId outId inDims outDims perm =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    have hev : ∃ outT : Tensor UInt16 outDims,
        evalDagNode vEnv (.transpose inId outId inDims outDims perm) =
          some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [ht]; simp only [↓reduceDIte]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | matmulTr inId outId heads rows cols =>
    rcases hv with ⟨hHeads, hRows, hCols, _, hin⟩
    obtain ⟨t, ht⟩ := hm inId { c := heads * rows, h := 1, w := cols } hin
    have hcond : ({ c := heads * rows, h := 1, w := cols } : TensorDims) =
        { c := heads * rows, h := 1, w := cols } ∧ 0 < heads ∧ 0 < rows ∧ 0 < cols :=
      ⟨rfl, hHeads, hRows, hCols⟩
    have hev : ∃ outT : Tensor UInt16 { c := heads * cols, h := 1, w := rows },
        evalDagNode vEnv (.matmulTr inId outId heads rows cols) =
          some ((outId, ⟨{ c := heads * cols, h := 1, w := rows }, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨{ c := heads * cols, h := 1, w := rows }, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    rcases hv with ⟨hHeads, hm1, _, _, _, hm0Le, _, _, ha, hb⟩
    obtain ⟨ta, hta⟩ := hm aId { c := heads * totalM, h := 1, w := k } ha
    obtain ⟨tb, htb⟩ := hm bId { c := heads * k, h := 1, w := n } hb
    have hcond : ({ c := heads * totalM, h := 1, w := k } : TensorDims) =
        { c := heads * totalM, h := 1, w := k } ∧
        ({ c := heads * k, h := 1, w := n } : TensorDims) =
        { c := heads * k, h := 1, w := n } ∧
        0 < heads ∧ 0 < m ∧ m0 + m ≤ totalM :=
      ⟨rfl, rfl, hHeads, by omega, hm0Le⟩
    have hev : ∃ outT : Tensor UInt16 { c := heads * m, h := 1, w := n },
        evalDagNode vEnv (.neMatmul aId bId outId heads m k n m0 totalM scaleBits) =
          some ((outId, ⟨{ c := heads * m, h := 1, w := n }, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [hta, htb]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨{ c := heads * m, h := 1, w := n }, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | matmulJoin inIds outId heads totalM n sliceMs =>
    rcases hv with ⟨_, hTot, _, _, _, hlen, _, _, hall⟩
    obtain ⟨ts, hts⟩ := lookupDagMatmulJoinInputs_valid hm hlen hall
    have hev : ∃ outT : Tensor UInt16 { c := heads * totalM, h := 1, w := n },
        evalDagNode vEnv (.matmulJoin inIds outId heads totalM n sliceMs) =
          some ((outId, ⟨{ c := heads * totalM, h := 1, w := n }, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [hts]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hTot)]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨{ c := heads * totalM, h := 1, w := n }, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | constAnchor inId outId inDims =>
    rcases hv with ⟨hic, hih, hiw, _, hin⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    have hcond : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w :=
      ⟨rfl, hic, hih, hiw⟩
    let outDims : TensorDims := { c := 1, h := 1, w := 1 }
    let outT : Tensor UInt16 outDims := fun _ _ _ =>
      neNorm (t ⟨0, hic⟩ ⟨0, hih⟩ ⟨0, hiw⟩)
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, _, _, _, _, _, hcb, hhb, hwb⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    have hcond : inDims = inDims ∧
        c0 + (outDims.c - 1) * cStep < inDims.c ∧
        h0 + (outDims.h - 1) * hStep < inDims.h ∧
        w0 + outDims.w ≤ inDims.w := ⟨rfl, hcb, hhb, hwb⟩
    have hev : ∃ outT : Tensor UInt16 outDims,
        evalDagNode vEnv (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep) =
          some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      exact ⟨_, rfl⟩
    obtain ⟨outT, houtEv⟩ := hev
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, houtEv, ?_⟩
    intro v d hl
    dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
    unfold lookupShape at hl
    unfold lookupDagVal
    by_cases hEq : outId == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨outT, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact hm v d hl
  | hwConcat inIds outId inDims outDims axis =>
    rcases hv with ⟨_, _, _, _, hAx, _, hlen, hall, _, _⟩
    obtain ⟨ts, hts⟩ := lookupDagHwConcatInputs_valid hm hAx hlen hall
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, hts]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl

/-- Every valid `DagAneNode` defines a fresh `outId` not yet bound in `env`. -/
theorem DagAneNode.Valid.fresh {env : List (ValueId × TensorDims)} {nd : DagAneNode}
    (h : nd.Valid env) : lookupShape env nd.outId = none := by
  cases nd with
  | unary _ _ _ _ => exact h.2.2.2.1
  | binary _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | neConvQuant _ _ _ _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | pePool _ _ _ _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | nePool _ _ _ _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | cSlice _ _ _ _ _ => exact h.2.2.2.1
  | cConcat _ _ _ _ => exact h.2.2.2.1
  | peReduce _ _ _ _ _ _ _ => exact h.2.2.2.1
  | neChannelReduce _ _ _ _ _ => exact h.2.2.2.1
  | reshape _ _ _ _ _ => exact h.2.2.2.1
  | transpose _ _ _ _ _ => exact h.2.2.2.1
  | matmulTr _ _ _ _ _ => exact h.2.2.2.1
  | neMatmul _ _ _ _ _ _ _ _ _ _ => exact h.2.2.2.2.2.2.2.1
  | matmulJoin _ _ _ _ _ _ => exact h.2.2.2.1
  | constAnchor _ _ _ => exact h.2.2.2.1
  | slice4D _ _ _ _ _ _ _ _ _ => exact h.2.2.2.1
  | hwConcat _ _ _ _ _ => exact h.2.2.2.1

/-- Whenever `evalDagNode vEnv nd = some vEnv'`, `vEnv'` prepends `(nd.outId, val')` to `vEnv`. -/
theorem evalDagNode_eq_cons {vEnv vEnv' : DagEnv} {nd : DagAneNode}
    (h : evalDagNode vEnv nd = some vEnv') :
    ∃ val', vEnv' = (nd.outId, val') :: vEnv := by
  cases nd with
  | unary inId outId dims op =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | binary xId zId outId xDims zDims outDims op bcast =>
    simp only [evalDagNode] at h
    cases h1 : lookupDagVal vEnv xId <;> cases h2 : lookupDagVal vEnv zId <;> rw [h1, h2] at h
    · cases h
    · cases h
    · cases h
    · dsimp only at h
      split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h
  | neConv inId outId inDims outDims kh kw sh sw pt pl groups wWords bias? postAct _ _ _ =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h
      split at h
      · cases hev : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act _ <;>
          rw [hev] at h
        · cases h
        · cases h; exact ⟨_, rfl⟩
      · cases h
  | pePool inId outId inDims outDims kind kh kw sh sw pt pl =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | nePool inId outId inDims outDims kind kh kw sh sw pt pl =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | cSlice inId outId inDims outDims c0 =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | cConcat inIds outId inDims outDims =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims <;> rw [hlu] at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  | peReduce inId outId inDims outDims kind reduceH reduceW =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | neChannelReduce inId outId inDims outDims kind =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | reshape inId outId inDims outDims applyNorm =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | transpose inId outId inDims outDims perm =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | matmulTr inId outId heads rows cols =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    simp only [evalDagNode] at h
    cases h1 : lookupDagVal vEnv aId <;> cases h2 : lookupDagVal vEnv bId <;> rw [h1, h2] at h
    · cases h
    · cases h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | matmulJoin inIds outId heads totalM n sliceMs =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | constAnchor inId outId inDims =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagVal vEnv inId <;> rw [hlu] at h
    · cases h
    · dsimp only at h; split at h <;> cases h; exact ⟨_, rfl⟩
  | hwConcat inIds outId inDims outDims axis =>
    simp only [evalDagNode] at h
    cases hlu : lookupDagHwConcatInputs vEnv axis outDims inIds inDims <;> rw [hlu] at h
    · cases h
    · cases h; exact ⟨_, rfl⟩

theorem evalDagNodes_valid :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv} {nodes : List DagAneNode},
      EnvShapesMatch sEnv vEnv →
      DagNodesValid sEnv nodes sEnvOut →
      ∃ vEnvOut, evalDagNodes vEnv nodes = some vEnvOut ∧ EnvShapesMatch sEnvOut vEnvOut
  | sEnv, sEnvOut, vEnv, [], hm, hv => by
    subst hv; exact ⟨vEnv, rfl, hm⟩
  | sEnv, sEnvOut, vEnv, nd :: rest, hm, ⟨hnd, hrest⟩ => by
    obtain ⟨vEnv', hev, hm'⟩ := evalDagNode_valid hm hnd
    obtain ⟨vEnvOut, hrestEv, hmOut⟩ := evalDagNodes_valid hm' hrest
    exact ⟨vEnvOut, by simp [evalDagNodes, hev, hrestEv], hmOut⟩

/-- Pure DAG evaluation succeeds for every well-formed `DagAneDesc`. -/
theorem DagAneDesc.evalTensor_isSome (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    (desc.evalTensor xs).isSome = true := by
  rcases hv with ⟨_, _, _, _, _, envFinal, hNodesV, _, hOut⟩
  obtain ⟨vEnvOut, hEv, hmOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨t, ht⟩ := hmOut desc.outId desc.outDims hOut
  simp [DagAneDesc.evalTensor, hEv, ht]

/-- Pure mathematical fp16 tensor output of a validated `DagAneDesc`. -/
def DagAneDesc.eval (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    Tensor UInt16 desc.outDims :=
  (desc.evalTensor xs).get (desc.evalTensor_isSome hv xs)

/-- Output 3D `(C, H, W)` dimensions of a `DagAneProgram`. -/
def dagAneOutDims (prog : AneProgram) (h : DagAneProgram prog) : TensorDims :=
  (dagAneDesc prog h).outDims

/-- Input tensors (in graph-input order) for a `DagAneProgram`. -/
def DagAneInputs (prog : AneProgram) (h : DagAneProgram prog) : Type :=
  (dagAneDesc prog h).Inputs

/-- Input surfaces (in HWX input-surface order) for a `DagAneProgram`. -/
def dagAneInputSurfaces (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (dagAneDesc prog h).inputSurfaces xs

/-- Exact pure mathematical fp16 semantics of a `DagAneProgram` at coordinate `(ch, r, col)`. -/
def dagAneSem (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h)
    (ch : Fin (dagAneOutDims prog h).c) (r : Fin (dagAneOutDims prog h).h)
    (col : Fin (dagAneOutDims prog h).w) : UInt16 :=
  (dagAneDesc prog h).eval (dagAneDesc_valid prog h) xs ch r col

-- ============================================================================
-- Multi-Output DAG Validity & Pure Mathematical Evaluator (`MultiDagAneDesc`)
-- ============================================================================

private theorem extractDagOutputs_props :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧
      ∀ out ∈ outs, lookupShape env0 out.id = none ∧ lookupShape envFinal out.id = some out.dims
  | _, _, [], _, h => by cases h; exact ⟨rfl, by intro _ hm; cases hm⟩
  | env0, envFinal, outId :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · rename_i hnotIn0
      have hnotIn0' : lookupShape env0 outId = none := by
        cases hl : lookupShape env0 outId with
        | none => rfl
        | some _ => simp [hl] at hnotIn0
      cases ho : lookupShape envFinal outId with
      | none => simp [ho] at h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => simp [ho, hr] at h
        | some outs' =>
          simp only [ho, hr, Option.some.injEq] at h
          subst h
          have ⟨hlen, hall⟩ := extractDagOutputs_props hr
          refine ⟨by simp [hlen], ?_⟩
          intro out hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hnotIn0', ho⟩
          · exact hall out hm'

/-- Every `MultiDagAneDesc` produced by `extractMultiDagAne?` satisfies `MultiDagAneDesc.Valid`. -/
theorem extractMultiDagAne_valid {prog : AneProgram} {desc : MultiDagAneDesc}
    (h : extractMultiDagAne? prog = some desc) : desc.Valid := by
  unfold extractMultiDagAne? at h
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_lt] at hsz
    rcases hsz with ⟨⟨hNodesGe, hOutsGe⟩, _⟩
    cases hi : extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
    | none => simp [hi] at h
    | some inps =>
      simp only [hi] at h
      split at h
      · cases h
      · rename_i hPhys
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq,
          not_or, Nat.not_lt] at hPhys
        rcases hPhys with ⟨⟨⟨_, hOrdF⟩, hPhysGe⟩, hPhysLe⟩
        have hOrd : runtimeBeforeStatic inps = true := by
          cases ho : runtimeBeforeStatic inps with
          | true => rfl
          | false => exact absurd ho hOrdF
        cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
        | none => simp [hn] at h
        | some pair =>
          rcases pair with ⟨dNodes, envFinal⟩
          simp only [hn] at h
          cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList with
          | none => simp [ho] at h
          | some outs =>
            simp only [ho, Option.some.injEq] at h
            subst h
            have ⟨_, hInNd, hInPos⟩ := extractDagInputsWithStatic_props hi
            have ⟨hNdLen, hNdV⟩ := extractDagNodes_valid (dagInputShapeEnv_pos hInPos) hn
            have ⟨hOutLen, hOutProps⟩ := extractDagOutputs_props ho
            have hNdSz : dNodes.toArray.size = prog.graph.nodes.size := by
              simpa [Array.length_toList] using hNdLen
            have hOutSz : outs.toArray.size = prog.graph.outputs.size := by
              simpa [Array.length_toList] using hOutLen
            refine ⟨by dsimp only; omega, ⟨by dsimp only; omega, by simpa using hOrd⟩,
              by dsimp only; omega, by dsimp only; omega,
              by simpa using hInNd, by simpa using hInPos,
              envFinal, by simpa using hNdV, by simpa using hOutProps⟩

theorem multiDagAneDesc_valid (prog : AneProgram) (h : MultiDagAneProgram prog) :
    (multiDagAneDesc prog h).Valid :=
  extractMultiDagAne_valid (Option.some_get h).symm

/-- Dependent tuple of runtime input tensors indexed by runtime graph-input position for `MultiDagAneDesc`. -/
def MultiDagAneDesc.Inputs (desc : MultiDagAneDesc) : Type :=
  (i : Fin desc.runtimeInputs.size) → Tensor UInt16 desc.runtimeInputs[i].dims

/-- Encode multi-output DAG runtime input tensors into runtime input surfaces (no static surface). -/
def MultiDagAneDesc.inputSurfaces (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  Array.ofFn fun i : Fin desc.runtimeInputs.size => surfaceOf desc.runtimeInputs[i].dims (xs i)

/-- Encode multi-output DAG runtime and bundled static constant inputs into physical HWX input surfaces. -/
def MultiDagAneDesc.hwxInputSurfaces (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  let plan := packRuntimeInputPlan desc.inputs.toList desc.nodes.toList
  packPhysicalInputSurfaces plan desc.staticInputs.toList (desc.inputSurfaces xs)

/-- Initialize the pure DAG value environment from runtime graph inputs and bundled static constants. -/
def initMultiDagEnv (desc : MultiDagAneDesc) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, ⟨desc.inputs[i].dims, dagInputTensor desc.inputs xs i⟩)

private theorem initMultiDagEnv_shapesMatch (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  intro v d hl
  rw [array_toList_eq_ofFn] at hl
  exact lookupDagVal_ofFn (fun i : Fin desc.inputs.size => desc.inputs[i])
    (fun i => dagInputTensor desc.inputs xs i) v d hl

/-- Pure mathematical evaluation of output `oi` of a `MultiDagAneDesc`. -/
def MultiDagAneDesc.evalTensor (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (oi : Fin desc.outputs.size) : Option (Tensor UInt16 desc.outputs[oi].dims) :=
  match evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList with
  | none => none
  | some envFinal =>
    match lookupDagVal envFinal desc.outputs[oi].id with
    | some ⟨d, t⟩ => if h : d = desc.outputs[oi].dims then some (h ▸ t) else none
    | none => none

/-- Pure multi-output DAG evaluation succeeds on every output `oi` for well-formed `MultiDagAneDesc`. -/
theorem MultiDagAneDesc.evalTensor_isSome (desc : MultiDagAneDesc) (hv : desc.Valid)
    (xs : desc.Inputs) (oi : Fin desc.outputs.size) :
    (desc.evalTensor xs oi).isSome = true := by
  rcases hv with ⟨_, _, _, _, _, _, envFinal, hNodesV, hOuts⟩
  obtain ⟨vEnvOut, hEv, hmOut⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV
  have hMem : desc.outputs[oi.val] ∈ desc.outputs.toList := Array.getElem_mem_toList oi.isLt
  have hOut := (hOuts desc.outputs[oi.val] hMem).2
  obtain ⟨t, ht⟩ := hmOut desc.outputs[oi.val].id desc.outputs[oi.val].dims hOut
  simp [MultiDagAneDesc.evalTensor, hEv, ht]

/-- Pure mathematical fp16 tensor evaluation of all outputs of a validated `MultiDagAneDesc`. -/
def MultiDagAneDesc.eval (desc : MultiDagAneDesc) (hv : desc.Valid) (xs : desc.Inputs)
    (oi : Fin desc.outputs.size) : Tensor UInt16 desc.outputs[oi].dims :=
  (desc.evalTensor xs oi).get (desc.evalTensor_isSome hv xs oi)

/-- Logical output descriptors of a `MultiDagAneProgram`. -/
def multiDagAneOuts (prog : AneProgram) (h : MultiDagAneProgram prog) : Array DagAneOutput :=
  (multiDagAneDesc prog h).outputs

/-- Input tensors (in runtime graph-input order) for a `MultiDagAneProgram`. -/
def MultiDagAneInputs (prog : AneProgram) (h : MultiDagAneProgram prog) : Type :=
  (multiDagAneDesc prog h).Inputs

/-- Runtime input surfaces (for chain / external-input callers) for a `MultiDagAneProgram`. -/
def multiDagAneInputSurfaces (prog : AneProgram) (h : MultiDagAneProgram prog)
    (xs : MultiDagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (multiDagAneDesc prog h).inputSurfaces xs

/-- Physical HWX input surfaces (including packed static constant surface when present) for a `MultiDagAneProgram`. -/
def multiDagAneHwxInputSurfaces (prog : AneProgram) (h : MultiDagAneProgram prog)
    (xs : MultiDagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (multiDagAneDesc prog h).hwxInputSurfaces xs

/-- Exact pure mathematical fp16 semantics of a `MultiDagAneProgram` at output `oi` and
    coordinate `(ch, r, col)`. -/
def multiDagAneSem (prog : AneProgram) (h : MultiDagAneProgram prog)
    (xs : MultiDagAneInputs prog h)
    (oi : Fin (multiDagAneOuts prog h).size)
    (ch : Fin (multiDagAneOuts prog h)[oi].dims.c)
    (r : Fin (multiDagAneOuts prog h)[oi].dims.h)
    (col : Fin (multiDagAneOuts prog h)[oi].dims.w) : UInt16 :=
  (multiDagAneDesc prog h).eval (multiDagAneDesc_valid prog h) xs oi ch r col

end Vane.Spec