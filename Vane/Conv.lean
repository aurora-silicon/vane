module

public import Vane.Quant

public section

namespace Vane.Conv

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Lut

export Vane.Quant (KernelChunkSlot)

/-- Fused post-convolution activation (`none`, hardware `relu`, or any 128-byte NE LUT). -/
inductive ConvActivation where
  | none
  | relu
  | lut (spec : LutSpec)
  deriving Repr, BEq, Inhabited

namespace ConvActivation

def name : ConvActivation → String
  | .none => "none"
  | .relu => "relu"
  | .lut spec => spec.name

def isRelu : ConvActivation → Bool
  | .relu => true
  | _ => false

def isLut : ConvActivation → Bool
  | .lut _ => true
  | _ => false

end ConvActivation

/-- Packed `__KERN_0` buffer together with active hardware chunk descriptors. -/
structure PackedKernel where
  bytes : ByteArray
  slots : Array KernelChunkSlot
  biasInKernel : Bool
  scalarBiasBits : UInt16
  lutPayload : Option LutPayload := none
  deriving BEq

-- ============================================================================
-- Generalized phase-grouped tap-slot order & zero-skipping sparse stream encoder
-- ============================================================================

/-- Generalized phase-grouped tap-slot list for any `(kh, kw, sx, sy)` with `(sx, sy) ∈ {1, 2} × {1, 2}`.
    Total slots = `alignUp kh sy * alignUp kw sx`.
    For `sx = 1, sy = 1`, yields exact row-major `0, 1, ..., kh * kw - 1`. -/
def phaseTapSlots (kh kw sx sy : Nat) : Array (Option Nat) := Id.run do
  let rCnt := ceilDiv kh sy
  let cCnt := ceilDiv kw sx
  let mut out : Array (Option Nat) := Array.mkEmpty (sy * sx * rCnt * cCnt)
  for p in [:sy] do
    for q in [:sx] do
      for r in [:rCnt] do
        for c in [:cCnt] do
          let ky := r * sy + p
          let kx := c * sx + q
          if ky < kh && kx < kw then
            out := out.push (some (ky * kw + kx))
          else
            out := out.push none
  return out

/-- Return `true` iff fp16 bit pattern `w` is non-zero (skips both `+0.0 = 0x0000` and `-0.0 = 0x8000`). -/
def isNonZeroFp16 (w : UInt16) : Bool :=
  (w &&& 0x7fff) != 0

/-- Maximum byte length representable in the 3-byte little-endian `u24` sparse stream prefix. -/
def maxSparseBodyBytes : Nat := 0xffffff

/-- Append a zero-skipping sparse encoded stream directly onto `dst` (O(N), avoiding quadratic `++`). -/
def appendSparseStream (dst : ByteArray) (slots : Array (Option UInt16)) : Except String ByteArray := do
  let paddedLen := alignUp slots.size 16
  let numVecs := paddedLen / 16
  let mut bodyHalfwords : Array UInt16 := Array.mkEmpty (numVecs * 2)

  for v in [:numVecs] do
    let base := v * 16
    let mut mask : UInt16 := 0
    let mut kept : Array UInt16 := Array.mkEmpty 16
    for i in [:16] do
      let idx := base + i
      if h : idx < slots.size then
        match slots[idx] with
        | some w =>
          if isNonZeroFp16 w then
            mask := mask ||| ((1 : UInt16) <<< i.toUInt16)
            kept := kept.push w
        | none => pure ()
    bodyHalfwords := bodyHalfwords.push mask
    for w in kept do
      bodyHalfwords := bodyHalfwords.push w

  let bodyBytes := 2 * bodyHalfwords.size
  if bodyBytes > maxSparseBodyBytes then
    throw s!"sparse kernel body length {bodyBytes} exceeds 24-bit limit {maxSparseBodyBytes}"

  let mut out := dst
  out := out.push (bodyBytes &&& 0xff).toUInt8
  out := out.push ((bodyBytes >>> 8) &&& 0xff).toUInt8
  out := out.push ((bodyBytes >>> 16) &&& 0xff).toUInt8
  for hw in bodyHalfwords do
    out := pushU16LE out hw
  pure out

-- ============================================================================
-- Unified wide3x3 condition & kernel chunk packer
-- ============================================================================

/-- Compute `neCommon` bit 27 (`wide3x3`): `true` iff 3x3, target supports wide3x3, `effMode == dense`,
    `sx == 1 && sy == 1`, not phase-conv, not edge-pad, and `maxBlockSlots <= 32768 * rep`. -/
def computeWide3x3Conv (target : Target) (sh : ConvSpec) (t : Tiling) : Bool :=
  if sh.kh != 3 || sh.kw != 3 || !target.profile.supportsWide3x3 || sh.effMode != .dense ||
     sh.sx != 1 || sh.sy != 1 || sh.isPhaseConv || sh.edgePad then
    false
  else
    let rep := ((1 : Nat) <<< t.logNE) >>> t.f
    maxBlockSlotsConv sh t <= 32768 * rep

/-- Apply an optional LUT input shift (`rsqrt(eps)` / `hard_sigmoid(alpha, beta != 0.5)`)
    to convolution bias bytes, returning `(effectiveBias?, biasInKernel, scalarBiasBits)`. -/
private def resolveConvBias
    (sh : ConvSpec)
    (bias : Option ByteArray)
    (lutPayload? : Option LutPayload) : Except String (Option ByteArray × Bool × UInt16) := do
  let totalLanes := sh.cout * sh.phases
  if let some b := bias then
    let expectedBiasBytes := 2 * totalLanes
    if b.size != expectedBiasBytes then
      throw s!"bias byte size {b.size} != expected {expectedBiasBytes} (2 * Cout={sh.cout} * phases={sh.phases})"

  let scalarBiasMode := sh.effMode == .dense && sh.cout == 1 && !sh.isPhaseConv
  let shiftBits? := lutPayload?.bind (fun lp => lp.inputShiftBits)

  let effBias? ← match shiftBits? with
    | none => pure bias
    | some shiftBits =>
      if !f16IsFinite shiftBits then
        throw s!"fused LUT input shift {toHex shiftBits.toNat} is not finite fp16"
      let shiftF := f16ToFloat shiftBits
      match bias with
      | some b =>
        let mut shifted := ByteArray.emptyWithCapacity b.size
        for o in [:totalLanes] do
          let orig ← readU16LE b (2 * o)
          let updated := floatToF16CanonicalZero (f16ToFloat orig + shiftF)
          if (updated &&& 0x7c00) == 0x7c00 then
            throw s!"fused LUT input shift overflowed fp16 on bias[{o}] (orig={toHex orig.toNat}, shift={toHex shiftBits.toNat})"
          shifted := pushU16LE shifted updated
        pure (some shifted)
      | none =>
        -- Synthesize constant shift across all lanes (scalarBias if non-phase dense Cout=1, kernel bias otherwise)
        let mut synth := ByteArray.emptyWithCapacity (2 * totalLanes)
        for _ in [:totalLanes] do
          synth := pushU16LE synth shiftBits
        pure (some synth)

  let hasEffBias := effBias?.isSome
  let biasInKernel := hasEffBias && !scalarBiasMode
  let scalarBiasBits ←
    if scalarBiasMode then
      match effBias? with
      | some b => readU16LE b 0
      | none => pure (0 : UInt16)
    else
      pure (0 : UInt16)
  pure (effBias?, biasInKernel, scalarBiasBits)

/-- Unified fp16 kernel weight, optional bias, and optional fused 128-byte LUT packer
    for 1x1 dense, 3x3 dense stride-1, 3x3 depthwise stride-1, 3x3 stride-2 sparse,
    and NE phase-conv (`hx, vy ∈ {1, 2}`) convolutions.
    Enforces the hardware 64 KiB per-chunk size cap on every active chunk. -/
def packConvKernelChunks
    (target : Target)
    (sh : ConvSpec)
    (tiling : Tiling)
    (weights : ByteArray)
    (bias : Option ByteArray)
    (lutPayload? : Option LutPayload := none) : Except String PackedKernel := do
  if let some lp := lutPayload? then
    if lp.bytes.size != lutTableBytes then
      throw s!"fused LUT table byte size {lp.bytes.size} != expected {lutTableBytes}"

  let (effBias?, biasInKernel, scalarBiasBits) ← resolveConvBias sh bias lutPayload?
  let extraLutBytes := if lutPayload?.isSome then lutTableBytes else 0
  validateConvSafety target sh tiling extraLutBytes biasInKernel

  let cinW := sh.cinW
  let taps := sh.taps
  let phases := sh.phases
  let expectedWeightBytes := 2 * sh.cout * phases * cinW * taps
  if weights.size != expectedWeightBytes then
    throw s!"weights byte size {weights.size} != expected {expectedWeightBytes} (2 * Cout={sh.cout} * phases={phases} * cinW={cinW} * taps={taps})"

  let groups := (1 : Nat) <<< tiling.f
  let rep := ((1 : Nat) <<< tiling.logNE) >>> tiling.f
  if rep == 0 || groups * rep > 16 then
    throw s!"invalid chunk replication geometry: groups={groups}, rep={rep}"

  let sparse := sh.isSparse
  let tapSlots := phaseTapSlots sh.kh sh.kw sh.sx sh.sy
  let mut slotChunks : Array (Nat × ByteArray) := Array.mkEmpty 16
  let mut totalKernelBytes : Nat := 0

  for g in [:groups] do
    let blocks := groupOutputBlocksConv sh tiling g
    if !blocks.isEmpty then
      -- Prepend the exact 128-byte LUT table in front of every active kernel chunk when fused
      let mut chunk := match lutPayload? with
        | some lp => lp.bytes
        | none => ByteArray.empty
      if !sparse then
        -- Dense uncompressed kernel encoding (unified phase-grouped layout; lanes in (o, py, px) order)
        for (o0, n) in blocks do
          if biasInKernel then
            match effBias? with
            | some b =>
              for k in [:n] do
                for py in [:sh.vy] do
                  for px in [:sh.hx] do
                    let lane := ((o0 + k) * sh.vy + py) * sh.hx + px
                    let bOff := 2 * lane
                    chunk := chunk.push (← readU8 b bOff)
                    chunk := chunk.push (← readU8 b (bOff + 1))
            | none =>
              throw "internal error: biasInKernel set without bias bytes"
          for ci in [:cinW] do
            for tpOpt in tapSlots do
              match tpOpt with
              | some tp =>
                for k in [:n] do
                  for py in [:sh.vy] do
                    for px in [:sh.hx] do
                      let lane := ((o0 + k) * sh.vy + py) * sh.hx + px
                      let wOff := 2 * ((lane * cinW + ci) * taps + tp)
                      chunk := chunk.push (← readU8 weights wOff)
                      chunk := chunk.push (← readU8 weights (wOff + 1))
              | none =>
                for _ in [:n * phases] do
                  chunk := chunk.push 0
                  chunk := chunk.push 0
      else
        -- Stride-2 zero-skipping sparse kernel encoding (unified phase-grouped layout)
        for (o0, n) in blocks do
          if biasInKernel then
            match effBias? with
            | some b =>
              for k in [:n] do
                let bOff := 2 * (o0 + k)
                chunk := chunk.push (← readU8 b bOff)
                chunk := chunk.push (← readU8 b (bOff + 1))
            | none =>
              throw "internal error: biasInKernel set without bias bytes"
          let ev := alignUp n 2
          let mut slotStream : Array (Option UInt16) := Array.mkEmpty (cinW * tapSlots.size * ev)
          for ci in [:cinW] do
            for tpOpt in tapSlots do
              match tpOpt with
              | some tp =>
                for l in [:ev] do
                  if l < n then
                    let o := o0 + l
                    let wOff := 2 * ((o * cinW + ci) * taps + tp)
                    let w ← readU16LE weights wOff
                    slotStream := slotStream.push (some w)
                  else
                    slotStream := slotStream.push none
              | none =>
                for _ in [:ev] do
                  slotStream := slotStream.push none
          chunk ← appendSparseStream chunk slotStream

      chunk := padToAlign chunk dmaLineBytes
      if chunk.size > maxKernelChunkBytes then
        throw s!"{sh.kh}x{sh.kw} kernel group {g} chunk size {chunk.size}B exceeds maximum {maxKernelChunkBytes}B (64 KiB)"

      if target.profile.replicateKernelChunkSlots then
        for j in [:rep] do
          let s := g * rep + j
          if s >= 16 then
            throw s!"chunk slot index {s} exceeds 0..15"
          slotChunks := slotChunks.push (s, chunk)
          totalKernelBytes := totalKernelBytes + chunk.size
      else
        let s := g * rep
        if s >= 16 then
          throw s!"chunk slot index {s} exceeds 0..15"
        slotChunks := slotChunks.push (s, chunk)
        totalKernelBytes := totalKernelBytes + chunk.size

  if slotChunks.isEmpty || totalKernelBytes == 0 then
    throw "kernel packer produced 0 active chunk slots"

  let mut kernelBuf := ByteArray.emptyWithCapacity totalKernelBytes
  let mut slots : Array KernelChunkSlot := Array.mkEmpty slotChunks.size
  for (s, chunk) in slotChunks do
    let off := kernelBuf.size
    kernelBuf := kernelBuf ++ chunk
    slots := slots.push { slot := s, offset := off, size := chunk.size }

  pure {
    bytes := kernelBuf
    slots := slots
    biasInKernel := biasInKernel
    scalarBiasBits := scalarBiasBits
    lutPayload := lutPayload?
  }

/-- Count non-zero fp16 weights (`(w &&& 0x7fff) != 0`) per output channel as a prefix-sum array
    of length `cout + 1`, where `pfx[o + 1] - pfx[o]` is the exact non-zero count for channel `o`. -/
def fp16WeightNonZeroPrefix (weights : ByteArray) (cout cinW taps : Nat) : Except String (Array Nat) := do
  let elemsPerOut := cinW * taps
  let expectedBytes := 2 * cout * elemsPerOut
  if weights.size != expectedBytes then
    throw s!"weights byte size {weights.size} != expected {expectedBytes} (2 * Cout={cout} * CinW={cinW} * taps={taps})"
  let mut pfx : Array Nat := Array.mkEmpty (cout + 1)
  pfx := pfx.push 0
  let mut total : Nat := 0
  for o in [:cout] do
    let base := 2 * o * elemsPerOut
    for k in [:elemsPerOut] do
      let off := base + 2 * k
      let lo := weights.get! off
      let hi := weights.get! (off + 1)
      let w := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
      if isNonZeroFp16 w then
        total := total + 1
    pfx := pfx.push total
  pure pfx

/-- Exact 64B-aligned `__KERN_0` sparse chunk byte size for output group `g` matching
    `packConvKernelChunks` byte-for-byte, parameterized by per-block non-zero weight count
    `blockNz o0 n`. Returns `0` when group `g` has no output blocks. -/
def convSparseGroupChunkBytesWith
    (sh : ConvSpec) (t : Tiling) (blockNz : Nat → Nat → Nat)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false) (g : Nat) : Nat :=
  let blocks := groupOutputBlocksConv sh t g
  if blocks.isEmpty then 0
  else
    let phaseTaps := sh.phaseTaps
    let raw := blocks.foldl (fun acc (o0, n) =>
      let bBytes := if hasBiasInKernel then 2 * n else 0
      let ev := alignUp n 2
      let numVecs := alignUp (sh.cinW * phaseTaps * ev) 16 / 16
      let nz := blockNz o0 n
      let bodyBytes := 2 * (numVecs + nz)
      acc + bBytes + 3 + bodyBytes) extraChunkBytes
    alignUp raw dmaLineBytes

/-- Check sparse (`3x3 s=(2,2)`) per-group kernel chunk size cap (`<= 64 KiB`) against
    `blockNz o0 n` counts, matching `packConvKernelChunks` byte-for-byte. -/
def checkConvSparseChunks64KWith
    (sh : ConvSpec) (t : Tiling) (blockNz : Nat → Nat → Nat)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false) : Except String Unit := do
  if !sh.isSparse then return ()
  let groups := (1 : Nat) <<< t.f
  for g in [:groups] do
    let chunkBytes := convSparseGroupChunkBytesWith sh t blockNz extraChunkBytes hasBiasInKernel g
    if chunkBytes > maxKernelChunkBytes then
      throw s!"illegal tiling: sparse group {g} weight chunk {chunkBytes}B exceeds {maxKernelChunkBytes}B (64 KiB)"

/-- Check exact sparse (`3x3 s=(2,2)`) per-group kernel chunk size cap (`<= 64 KiB`) for
    slice `[c0, c0 + sh.cout)` using precomputed non-zero weight prefix sums `nzPrefix`. -/
def checkConvSparseChunks64K
    (sh : ConvSpec) (t : Tiling) (nzPrefix : Array Nat) (c0 : Nat := 0)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false) : Except String Unit := do
  if sh.isSparse && c0 + sh.cout + 1 > nzPrefix.size then
    throw s!"illegal tiling: sparse nzPrefix length {nzPrefix.size} < required {c0 + sh.cout + 1}"
  checkConvSparseChunks64KWith sh t
    (fun o0 n => nzPrefix.getD (c0 + o0 + n) 0 - nzPrefix.getD (c0 + o0) 0)
    extraChunkBytes hasBiasInKernel

-- ============================================================================
-- Large-Channel Output-Split 1x1 Convolution Slice Choosers
-- ============================================================================

/-- Choose contiguous output-channel slice widths partitioning `cout` for `conv1x1` / `linear`.
    Returns `#[cout]` whenever single-task `chooseConvTiling` succeeds. Otherwise finds the largest
    legal per-slice width (preferring multiples of 32, then 16, then 8, then any `1 <= s < cout`)
    such that every slice has a legal single-task tiling and `<= 64 KiB` kernel chunks, within the
    255-task kernel limit. -/
def chooseConv1x1OutputSlices
    (target : Target) (h w cin cout : Nat)
    (extraChunkBytes : Nat := 0) (hasBias : Bool := false) : Except String (Array Nat) := do
  let fullSpec : ConvSpec := { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout }
  validateConvShape fullSpec
  let canFit := fun (dc : Nat) =>
    let sh : ConvSpec := { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := dc }
    let biasInK := hasBias && dc > 1
    (chooseConvTiling target sh extraChunkBytes biasInK).isOk

  if canFit cout then
    return #[cout]

  let maxSingle := min (cout - 1) (target.profile.conv1x1MaxCout 4 4)
  if maxSingle == 0 then
    throw s!"no legal {target.name} output-channel split for conv1x1 ({h}x{w}, {cin}->{cout})"

  let tryWidth := fun (s : Nat) =>
    if s == 0 || s >= cout then none
    else
      let numSlices := ceilDiv cout s
      if numSlices > 255 then none
      else
        let rem := cout % s
        if canFit s && (rem == 0 || canFit rem) then
          let fullCount := cout / s
          let base := Array.replicate fullCount s
          some (if rem == 0 then base else base.push rem)
        else
          none

  -- Prefer multiples of 32, then 16, then 8, then any 1 <= s <= maxSingle
  let chosen? : Option (Array Nat) :=
    findFirstSome [32, 16, 8, 1] fun alignStep =>
      let top := (maxSingle / alignStep) * alignStep
      let count := top / alignStep
      findFirstSome (natRange 0 count) fun i =>
        let s := top - i * alignStep
        tryWidth s

  match chosen? with
  | some slices => pure slices
  | none => throw s!"no legal {target.name} output-channel split for conv1x1 ({h}x{w}, {cin}->{cout})"

/-- Choose contiguous output-channel slice widths partitioning `cout` for quantized `conv1x1` / `linear`. -/
def chooseConv1x1OutputSlicesQuant
    (target : Target) (h w cin cout : Nat)
    (quant : QuantWeightSpec) (hasBias : Bool := false)
    (hasLut : Bool := false) : Except String (Array Nat) := do
  let fullSpec : ConvSpec := { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout }
  validateConvShape fullSpec
  let canFit := fun (dc : Nat) =>
    let sh : ConvSpec := { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := dc }
    let qp := quantChunkParamsFor quant dc hasBias hasLut
    (chooseConvTilingQuant target sh qp).isOk

  if canFit cout then
    return #[cout]

  let maxSingle := min (cout - 1) (target.profile.conv1x1MaxCout 4 4)
  if maxSingle == 0 then
    throw s!"no legal {target.name} quantized output-channel split for conv1x1 ({h}x{w}, {cin}->{cout})"

  let tryWidth := fun (s : Nat) =>
    if s == 0 || s >= cout then none
    else
      let numSlices := ceilDiv cout s
      if numSlices > 255 then none
      else
        let rem := cout % s
        if canFit s && (rem == 0 || canFit rem) then
          let fullCount := cout / s
          let base := Array.replicate fullCount s
          some (if rem == 0 then base else base.push rem)
        else
          none

  for alignStep in #[32, 16, 8, 1] do
    let top := (maxSingle / alignStep) * alignStep
    let count := top / alignStep
    for i in [:count] do
      let s := top - i * alignStep
      if let some slices := tryWidth s then
        return slices

  throw s!"no legal {target.name} quantized output-channel split for conv1x1 ({h}x{w}, {cin}->{cout})"

end Vane.Conv
