module

public import Vane.Hwx
public import Vane.Register
import Vane.Reach

public section

namespace Vane.Verify

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach

-- ============================================================================
-- Independent TCB hardware constants & geometry helpers (no Vane.Tiling import)
-- ============================================================================

private def vL2CapacityBytes : Nat := 0x200000
private def vMaxKernelChunkBytes : Nat := 0x10000
private def vDmaLineBytes : Nat := 64
private def vLutBytes : Nat := 128
private def vMaxTasks : Nat := 256

private def vCeilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

private def vCeilLog2 (n : Nat) : Nat :=
  if n <= 1 then 0 else Nat.log2 (n - 1) + 1

private def vPeIsDirect (target : Target) (outW k : Nat) : Bool :=
  let stripW := (1 : Nat) <<< k
  if outW > stripW && stripW % 32 != 0 then
    false
  else if target.profile.peForbidK5LastStrip24 then
    let r := alignUp outW 8
    let lastStrip := if r == 0 then 0 else r - 32 * ((r - 1) / 32)
    !(k == 5 && r > 32 && lastStrip == 24)
  else
    true

private def vPeDirectResBytes (outC drow th : Nat) : Nat :=
  alignUp (max 2048 (min (outC * drow * th) (4 * drow * th))) vDmaLineBytes

private def vPePoolDirect (target : Target) (ow k : Nat) : Bool :=
  let stripW := (1 : Nat) <<< k
  let multi := ow > stripW
  !multi || stripW >= target.profile.poolMultiStripMinW

private def vPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat := Id.run do
  if th == 0 || oh == 0 then
    return 0
  let ke := if isNe then alignUp kh sh else max kh sh
  let nTiles := vCeilDiv oh th
  let mut best := 0
  for i in [:nTiles] do
    let o0 := i * th
    let o1 := min oh (o0 + th)
    if o1 > o0 then
      let lo := o0 * sh - pt
      let hi := min usedH ((o1 - 1) * sh + ke - pt)
      let rows := hi - lo
      if rows > best then
        best := rows
  return best

private def vPoolStripPx (usedW kw sw pl stripW ow : Nat) : Nat :=
  let r := alignUp usedW 8
  if ow <= stripW then r
  else
    let tin := stripW * sw
    let left := pl > 0
    let right := kw - pl > sw
    let extraL := if left then 8 else 0
    let l := max 24 (min 32 (r - 2 * tin))
    let extraR := if right then max l (32 - extraL) else 0
    min r (tin + extraL + extraR)

private def vVerifyPoolAxisGeom
    (fullExt k s padBefore usedExt outExt : Nat) (hasExactFull : Bool)
    (axisLabel prefixMsg : String) : Except String Unit := do
  if k == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} kernel size must be >= 1"
  if s != 1 && s != 2 then
    throw s!"{prefixMsg}: pool {axisLabel} stride {s} must be 1 or 2"
  if padBefore >= k then
    throw s!"{prefixMsg}: pool {axisLabel} padBefore ({padBefore}) >= kernel ({k})"
  if usedExt == 0 || outExt == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} used={usedExt}, out={outExt} must be >= 1"
  if hasExactFull then
    if usedExt > fullExt then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds input extent {fullExt}"
    if (outExt - 1) * s >= fullExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for input {fullExt}, stride {s}, pad {padBefore}"
    let expUsed := min fullExt ((outExt - 1) * s + k - padBefore)
    if usedExt != expUsed then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} != expected {expUsed}"
  else
    if usedExt > (outExt - 1) * s + k - padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds window reach {(outExt - 1) * s + k - padBefore}"
    if (outExt - 1) * s >= usedExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for used={usedExt}, stride={s}, pad={padBefore}"
  pure ()

private def vNeDirectResBytes (f fat wu effOcg : Nat) : Nat :=
  ((1 : Nat) <<< (f + fat + wu + effOcg)) * 512

private def vGroupCode (c : Nat) : Nat :=
  if c <= 16 then 1
  else if c <= 32 then 2
  else if c <= 64 then 4
  else 8

private def vGroupCodeLog2 (c : Nat) : Nat :=
  if c <= 16 then 0
  else if c <= 32 then 1
  else if c <= 64 then 2
  else 3

/-- Explicitly reject unmodelled Linux `accel/ane` DMA registers (`0x4d84`, `0x5150`, `0x5104`)
    that are rejected with `-ENOEXEC` by `ane_hx_dma_modelled`. -/
private def vCheckNoUnmodelledDmaRegs (writes : Array DecodedWrite) (prefixMsg : String) :
    Except String Unit := do
  for w in writes do
    if w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait then
      throw s!"{prefixMsg}: forbidden unmodelled DMA register {toHex w.byteAddr} (rejected by ane_hx_dma_modelled)"
  pure ()

private def vL2ResidentGeometry (c h w : Nat) : Nat × Nat × Nat :=
  let chs := 2 * alignUp w 8
  let row := c * chs
  let bytes := alignUp (h * row) vDmaLineBytes
  (chs, row, bytes)

/-- Enforce that every decoded register write falls inside the mode-conditional `allowed`
    register list, carries a BAR slot only when listed in `barAllowed`, and that the task's
    Mach-O `__KERN_0` relocations match `allowedRelocs` exactly. -/
private def vCheckAllowedRegsAndBars
    (info : HwxInfo) (writes : Array DecodedWrite)
    (allowed barAllowed : Array Nat) (allowedRelocs : Array UInt32) (prefixMsg : String) :
    Except String Unit := do
  vCheckNoUnmodelledDmaRegs writes prefixMsg
  for w in writes do
    if !allowed.contains w.byteAddr then
      throw s!"{prefixMsg}: disallowed register write at {toHex w.byteAddr}"
    if let some slot := w.barSlot then
      if !barAllowed.contains w.byteAddr then
        throw s!"{prefixMsg}: register {toHex w.byteAddr} has unexpected BAR slot {slot}"
    let off := w.payloadOffset.toUInt32
    if info.relocPatchOffsets.contains off && !allowedRelocs.contains off then
      throw s!"{prefixMsg}: register {toHex w.byteAddr} (payload offset {toHex w.payloadOffset}) must not carry a Mach-O __KERN_0 relocation"
  for off in allowedRelocs do
    if !info.relocPatchOffsets.contains off then
      throw s!"{prefixMsg}: missing Mach-O __KERN_0 relocation targeting payload offset {toHex off.toNat}"
  pure ()

private def vNeNorm (u : UInt16) : UInt16 :=
  if u == 0x8000 then 0x0000
  else if (u &&& 0x7c00) == 0x7c00 then u &&& 0xfc00
  else u

private def vNeIsFiniteNorm (u : UInt16) : Bool :=
  (u &&& 0x7c00) != 0x7c00 && vNeNorm u == u

private def vF16Ord (u : UInt16) : Int :=
  let mag : Int := (u &&& 0x7fff).toNat
  if (u &&& 0x8000) != 0 then -mag else mag

/-- Independently verify a 128-byte NE LUT table in `__KERN_0`: fits in bounds,
    words `0..40` are normalized fp16 (`vNeNorm w == w`, rejecting `-0.0` and NaNs while
    allowing `±Inf`), `lo <= hi`, `lo == hi → outLo == outHi`, control words 41 (`k`) and
    42 (`mode`) match per-base hardware rules (and `lo >= 0` on `sqrt`/`rsqrt`/`log` bases),
    and reserved words `43..63` (byte offsets `0x56..0x7f`) are all zero. -/
private def vVerifyLutBytes (kBytes : ByteArray) (lutStart : Nat) (label : String) : Except String Unit := do
  if lutStart + vLutBytes > kBytes.size then
    throw s!"{label}: 128-byte LUT range [{lutStart}, {lutStart + vLutBytes}) exceeds __KERN_0 size {kBytes.size}"
  let lo ← readU16LE kBytes (lutStart + 2 * 0)
  let hi ← readU16LE kBytes (lutStart + 2 * 1)
  let outLo ← readU16LE kBytes (lutStart + 2 * 2)
  let outHi ← readU16LE kBytes (lutStart + 2 * 3)
  for wi in [:41] do
    let w ← readU16LE kBytes (lutStart + 2 * wi)
    if vNeNorm w != w then
      throw s!"{label}: LUT word {wi} ({toHex w.toNat}) must be normalized fp16 (no -0.0 or NaN)"
  if vF16Ord lo > vF16Ord hi then
    throw s!"{label}: LUT lo ({toHex lo.toNat}) > hi ({toHex hi.toNat})"
  if lo == hi && outLo != outHi then
    throw s!"{label}: LUT lo == hi ({toHex lo.toNat}) with outLo ({toHex outLo.toNat}) != outHi ({toHex outHi.toNat})"
  let kWord ← readU16LE kBytes (lutStart + 2 * 41)
  let modeWord ← readU16LE kBytes (lutStart + 2 * 42)
  if (modeWord >>> 8) != 0 then
    throw s!"{label}: LUT mode word 42 ({toHex modeWord.toNat}) has non-zero high byte"
  let base := modeWord &&& 0x1f
  let validBase :=
    base == 0x00 || base == 0x01 || base == 0x02 || base == 0x05 ||
    base == 0x06 || base == 0x07 || base == 0x09 || base == 0x0a || base == 0x11
  if !validBase then
    throw s!"{label}: LUT mode word 42 ({toHex modeWord.toNat}) has unsupported base mode {toHex base.toNat}"
  let sym := modeWord &&& 0xe0
  let validSym :=
    sym == 0x00 || sym == 0x20 || sym == 0x60 ||
    sym == 0x80 || sym == 0xa0 || sym == 0xc0
  if !validSym then
    throw s!"{label}: LUT mode word 42 ({toHex modeWord.toNat}) has unsupported symmetry flag {toHex sym.toNat}"
  let validK :=
    if base == 0x01 then kWord == 0x0040
    else if base == 0x05 || base == 0x06 then kWord.toNat <= 4
    else if base == 0x07 || base == 0x09 then kWord.toNat <= 5
    else if base == 0x00 || base == 0x02 || base == 0x0a || base == 0x11 then kWord.toNat <= 15
    else false
  if !validK then
    throw s!"{label}: LUT scale word 41 (k={toHex kWord.toNat}) invalid for base mode {toHex base.toNat}"
  if (base == 0x05 || base == 0x06 || base == 0x09) && vF16Ord lo < vF16Ord 0x0000 then
    throw s!"{label}: LUT base mode {toHex base.toNat} requires lo >= 0 (got {toHex lo.toNat})"
  for wi in [43 : 64] do
    let w ← readU16LE kBytes (lutStart + 2 * wi)
    if w != 0 then
      throw s!"{label}: LUT reserved word {wi} (offset +{toHex (2 * wi)}) is non-zero ({toHex w.toNat})"
  pure ()

private def vStripW (fat shPref : Nat) : Nat :=
  (128 <<< fat) >>> shPref

private def vFirstDiv (wd base : Nat) : Nat := Id.run do
  for i in [:6] do
    let d := base >>> i
    if d > 0 && wd % d == 0 then
      return i
  return 6

private def vCover (wAligned stripW base : Nat) : Nat :=
  if stripW == 0 || wAligned == 0 then
    6
  else if wAligned <= stripW then
    min 4 (vFirstDiv wAligned base)
  else
    let fullDiv := vFirstDiv stripW base
    let rem := wAligned % stripW
    let mx := if rem == 0 then fullDiv else max fullDiv (vFirstDiv rem base)
    min 4 mx

private def vCoverMin (w stripW fat : Nat) : Nat :=
  let wuBase : Nat := (128 : Nat) <<< fat
  let c8 := vCover (alignUp w 8) stripW wuBase
  let c16 := vCover (alignUp w 16) stripW wuBase
  let c32 := vCover (alignUp w 32) stripW wuBase
  let c64 := vCover (alignUp w 64) stripW wuBase
  min (min c8 c16) (min c32 c64)

private def vSrcPx (kh kw sx sy winReg padLeft stripW : Nat) : Nat :=
  if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
    min (alignUp winReg 8) (max stripW 32)
  else
    let ti := sx * stripW
    let r := alignUp winReg 8
    let halo : Int := if padLeft > 0 then ((alignUp (padLeft + kw) 8 : Nat) : Int) else 0
    let flr : Int := if ti > 8 then ((min ti 32 : Nat) : Int) else 24
    let lookahead : Int := halo + min ((r : Int) - 2 * ((max ti 16 : Nat) : Int)) 32
    let extra : Nat := max (max flr lookahead).toNat (alignUp kw 8)
    min r (ti + extra)

private def vChs (kh kw sx sy winReg padLeft stripW : Nat) : Nat :=
  2 * vSrcPx kh kw sx sy winReg padLeft stripW

private def vDchs (wout stripW : Nat) : Nat :=
  2 * min (alignUp wout 8) (max stripW 32)

private def vIsDirect (target : Target) (fat shMax wout : Nat) : Bool :=
  target.profile.directThreshold fat shMax >= min 32 wout

/-- Independent linear tile scan for maximum input rows buffered per output row tile. -/
private def vInRows (kh kw h sy sx pt hout th : Nat) : Nat := Id.run do
  if th == 0 || hout == 0 then
    return 0
  if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
    return min th h
  let rk := alignUp kh sy
  let nTiles := vCeilDiv hout th
  let mut best := 0
  for i in [:nTiles] do
    let y0 := i * th
    let y1 := min hout (y0 + th)
    if y1 > y0 then
      let hi := min h ((y1 - 1) * sy + rk - pt)
      let lo := y0 * sy - pt
      let rows := hi - lo
      if rows > best then
        best := rows
  return best

/-- Independent output channel block assignment for group `g in 0..2^F-1`. -/
private def vGroupBlocks (isDepthwise : Bool) (cout f effOcg g : Nat) : Array (Nat × Nat) := Id.run do
  if isDepthwise && f == 4 then
    let mut blocks : Array (Nat × Nat) := #[]
    let mut o := g
    while o < cout do
      blocks := blocks.push (o, 1)
      o := o + 16
    return blocks
  let groups := (1 : Nat) <<< f
  let blk := (1 : Nat) <<< effOcg
  let round := groups * blk
  let full := cout / round
  let rem := cout % round
  let mut blocks : Array (Nat × Nat) := Array.mkEmpty (full + 1)
  for r in [:full] do
    blocks := blocks.push (r * round + g * blk, blk)
  if rem > 0 then
    let base := rem / groups
    let extra := rem % groups
    let lastSize := base + (if g < extra then 1 else 0)
    let lastStart := g * base + min g extra
    if lastSize > 0 then
      blocks := blocks.push (full * round + lastStart, lastSize)
  return blocks

private def vGroupOuts (blocks : Array (Nat × Nat)) : Nat :=
  blocks.foldl (fun acc (_, n) => acc + n) 0

private def vMaxBlockSlots (isDepthwise : Bool) (cin cout f effOcg : Nat) : Nat := Id.run do
  let groups := (1 : Nat) <<< f
  let mut best := 0
  for g in [:groups] do
    for (_, n) in vGroupBlocks isDepthwise cout f effOcg g do
      let slots := cin * 9 * alignUp n 2
      if slots > best then
        best := slots
  return best

/-- Independently verify general rectangular `kh × kw` `(same | valid | strip | explicit)` spatial geometry
    and return expected `(Win, Hin)`. -/
private def vVerifyConvGeometry
    (fullH fullW kh kw sy sx hout wout pt pl : Nat) (edgePad : Bool := false) : Except String (Nat × Nat) := do
  if hout == 0 || wout == 0 then
    throw s!"{kh}x{kw} spatial geometry mismatch: Hout={hout}, Wout={wout} must be >= 1"
  if pt >= kh || pl >= kw then
    throw s!"{kh}x{kw} spatial geometry mismatch: pad (pt={pt}, pl={pl}) must satisfy pt < {kh}, pl < {kw}"
  if kh == 2 && pt == 0 && (hout - 1) * sy + 2 > fullH then
    throw s!"{kh}x{kw} spatial geometry mismatch: kh=2 with pt=0 and bottom overhang ((Hout-1)*sy+2={(hout - 1) * sy + 2} > H={fullH}) is forbidden"
  if kw == 2 && pl == 0 && (wout - 1) * sx + 2 > fullW then
    throw s!"{kh}x{kw} spatial geometry mismatch: kw=2 with pl=0 and right overhang ((Wout-1)*sx+2={(wout - 1) * sx + 2} > W={fullW}) is forbidden"
  let mut hOk := false
  for pb in [:kh] do
    if fullH + pt + pb >= kh && (fullH + pt + pb - kh) / sy + 1 == hout then
      hOk := true
  let mut wOk := false
  for pr in [:kw] do
    if fullW + pl + pr >= kw && (fullW + pl + pr - kw) / sx + 1 == wout then
      wOk := true
  if !hOk || !wOk then
    throw s!"{kh}x{kw} spatial geometry mismatch: input=({fullH}x{fullW}), stride=({sy}x{sx}), output=({hout}x{wout}), pad=(pt={pt}, pl={pl}) has no valid pb < {kh}, pr < {kw}"
  let rkW := alignUp kw sx
  let rkH := alignUp kh sy
  let expWin := if sx == 1 || edgePad then fullW else min fullW ((wout - 1) * sx + rkW - pl)
  let expHin := if sy == 1 || edgePad then fullH else min fullH ((hout - 1) * sy + rkH - pt)
  pure (expWin, expHin)

private def vPopcount16 (m : UInt16) : Nat := Id.run do
  let mut cnt := 0
  for i in [:16] do
    if ((m.toNat >>> i) &&& 1) == 1 then
      cnt := cnt + 1
  return cnt

/-- Independently verify stride-2 sparse kernel chunk block headers and 16-slot vectors inside
    `__KERN_0` bytes `[chunkStart, chunkEnd)`. -/
private def vVerifySparseChunkBytes
    (kBytes : ByteArray)
    (chunkStart chunkEnd cinW phaseTaps : Nat)
    (blocks : Array (Nat × Nat))
    (biasInKernel : Bool)
    (label : String) : Except String Unit := do
  if chunkEnd > kBytes.size then
    throw s!"{label}: sparse chunk range [{chunkStart}, {chunkEnd}) exceeds __KERN_0 size {kBytes.size}"
  let mut pos := chunkStart
  let mut bi := 0
  for (_, n) in blocks do
    if biasInKernel then
      let biasBytes := 2 * n
      if pos + biasBytes > chunkEnd then
        throw s!"{label}: sparse block {bi} bias [{pos}, {pos + biasBytes}) exceeds chunk end {chunkEnd}"
      pos := pos + biasBytes
    if pos + 3 > chunkEnd then
      throw s!"{label}: sparse block {bi} u24 length header truncated at {pos} (chunkEnd={chunkEnd})"
    let b0 := (← readU8 kBytes pos).toNat
    let b1 := (← readU8 kBytes (pos + 1)).toNat
    let b2 := (← readU8 kBytes (pos + 2)).toNat
    let bodyBytes := b0 ||| (b1 <<< 8) ||| (b2 <<< 16)
    if bodyBytes % 2 != 0 then
      throw s!"{label}: sparse block {bi} body length {bodyBytes} is not a multiple of 2"
    let bodyEnd := pos + 3 + bodyBytes
    if bodyEnd > chunkEnd then
      throw s!"{label}: sparse block {bi} body [{pos + 3}, {bodyEnd}) exceeds chunk end {chunkEnd}"
    let mut vPos := pos + 3
    let mut vecCount := 0
    while vPos < bodyEnd do
      let mask ← readU16LE kBytes vPos
      let nextPos := vPos + 2 + 2 * vPopcount16 mask
      if nextPos > bodyEnd then
        throw s!"{label}: sparse block {bi} vector at {vPos} overruns body end {bodyEnd}"
      vPos := nextPos
      vecCount := vecCount + 1
    let expVecs := alignUp (cinW * phaseTaps * alignUp n 2) 16 / 16
    if vecCount != expVecs then
      throw s!"{label}: sparse block {bi} decoded {vecCount} 16-slot vectors != expected {expVecs}"
    pos := bodyEnd
    bi := bi + 1
  pure ()

/-- Independently verify quantized decode/palette table bytes, per-lane scale fp16 validity,
    64-byte table zero-padding, and trailing chunk zero-padding in `__KERN_0`. -/
private def vVerifyQuantChunkBytes
    (kBytes : ByteArray)
    (chunkStart chunkSize unpaddedBytes : Nat)
    (wKind : UInt32) (wWidth cin taps : Nat)
    (perLaneScale biasInKernel hasZeroPoint : Bool)
    (blocks : Array (Nat × Nat))
    (label : String) : Except String Unit := do
  if chunkStart + chunkSize > kBytes.size then
    throw s!"{label}: quantized chunk range [{chunkStart}, {chunkStart + chunkSize}) exceeds __KERN_0 size {kBytes.size}"
  if wKind == wKindInt4 || wKind == wKindUint4 then
    let expectedTbl := if wKind == wKindInt4 then int4DecodeTable else uint4DecodeTable
    let tblName := if wKind == wKindInt4 then "int4" else "uint4"
    if chunkSize < 64 then
      throw s!"{label}: {tblName} chunk size {chunkSize}B < 64B decode table"
    for i in [:16] do
      let b ← readU8 kBytes (chunkStart + i)
      let exp := expectedTbl[i]!
      if b != exp then
        throw s!"{label}: corrupted {tblName} decode table byte[{i}]={b.toNat} != expected {exp.toNat}"
    for i in [16 : 64] do
      let b ← readU8 kBytes (chunkStart + i)
      if b != 0 then
        throw s!"{label}: non-zero {tblName} decode table padding byte[{i}]={b.toNat}"
  else if wKind == wKindPal then
    let numEntries := (1 : Nat) <<< wWidth
    let rawTableBytes := 2 * numEntries
    let paddedTableBytes := alignUp rawTableBytes vDmaLineBytes
    if chunkSize < paddedTableBytes then
      throw s!"{label}: pal{wWidth} chunk size {chunkSize}B < {paddedTableBytes}B palette table"
    for ei in [:numEntries] do
      let h ← readU16LE kBytes (chunkStart + 2 * ei)
      if (h &&& 0x7c00) == 0x7c00 then
        throw s!"{label}: pal{wWidth} palette entry[{ei}] ({toHex h.toNat}) is non-finite (NaN/Inf)"
    for pi in [rawTableBytes : paddedTableBytes] do
      let b ← readU8 kBytes (chunkStart + pi)
      if b != 0 then
        throw s!"{label}: non-zero pal{wWidth} table padding byte[{pi}]={b.toNat}"
  if perLaneScale then
    let mut pos := chunkStart + quantTableBytes wKind wWidth
    let mut bi := 0
    for (_, n) in blocks do
      for k in [:n] do
        let h ← readU16LE kBytes (pos + 2 * k)
        let isFinPos := (h &&& 0x7c00) != 0x7c00 && (h &&& 0x8000) == 0 && h != 0
        if !isFinPos then
          throw s!"{label}: block {bi} per-lane scale[{k}] ({toHex h.toNat}) must be a finite positive fp16 value"
      pos := pos + quantBlockBytes wWidth cin taps perLaneScale biasInKernel hasZeroPoint n
      bi := bi + 1
  for pi in [unpaddedBytes : chunkSize] do
    let b ← readU8 kBytes (chunkStart + pi)
    if b != 0 then
      throw s!"{label}: non-zero quantized chunk tail padding byte[{pi}]={b.toNat}"
  pure ()

-- ============================================================================
-- Public task classification, BAR resolution, and multi-task footprint types
-- ============================================================================

@[expose] public section

/-- High-level task kind recognized by the static safety verifier. -/
inductive TaskKind where
  | neConv
  | neAct
  | neView
  | neMatmul
  | peOp
  | pePool
  | peReduce
  | nePool
  | neChannelReduce
  | unknown
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Hardware execution engine (`ne` = Neural Engine, `pe` = Planar Engine). -/
inductive Engine where
  | ne
  | pe
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Role of a decoded L2 SRAM access within a task. -/
inductive L2AccessRole where
  | src1Stage
  | src2Stage
  | src1L2
  | src2L2
  | resStage
  | resL2
  deriving Repr, BEq, DecidableEq, Inhabited

def L2AccessRole.name : L2AccessRole → String
  | .src1Stage => "src1Stage"
  | .src2Stage => "src2Stage"
  | .src1L2 => "src1L2"
  | .src2L2 => "src2L2"
  | .resStage => "resStage"
  | .resL2 => "resL2"

/-- A verified half-open L2 SRAM access `[lo, hi)` within `[0, 2 MiB)`. -/
structure VerifiedL2Access where
  lo : Nat
  hi : Nat
  isWrite : Bool
  role : L2AccessRole
  /-- Exact last-element byte end for strided/cropped L2 reads (`0` means use `hi`). -/
  readEnd : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Resolved DRAM resource identity behind a BAR slot. -/
inductive BarResource where
  | surface (index : Nat) (shortName : String)
  | scratch
  | kernel
  deriving Repr, BEq, DecidableEq, Inhabited

def BarResource.name : BarResource → String
  | .surface idx nm => s!"surface[{idx}]({nm})"
  | .scratch => "scratch(__DATA,__bss)"
  | .kernel => "kernel(__KERN_0)"

/-- Hardware DMA port associated with a DRAM access. -/
inductive DramAccessPort where
  | src1Dma
  | src2Dma
  | resDma
  | kernel
  | lut
  deriving Repr, BEq, DecidableEq, Inhabited

def DramAccessPort.name : DramAccessPort → String
  | .src1Dma => "src1Dma"
  | .src2Dma => "src2Dma"
  | .resDma => "resDma"
  | .kernel => "kernel"
  | .lut => "lut"

/-- Exact written-byte coverage descriptor for a DRAM `resDma` write, used by S5 scratch
    read coverage and `[multiBatchRaw]` superseding. Bounding box `[lo, hi)` remains on
    `VerifiedDramAccess` for conservative hazard detection. -/
inductive WriteCoverage where
  | dense (lo hi : Nat)
  | periodic (start innerLen outerCount outerStride : Nat)
  | sparse
  deriving Repr, BEq, DecidableEq, Inhabited

end

/-- Classify the exact written byte set of a 4D/5D strided fp16 `resDma` write
    `(batchN, dOut, rch, h, rw)` at `outOff` with strides `(outNSt, outDSt, outPlaneSt, outRowSt)`. -/
def classifyStridedWriteCoverage
    (batchN dOut rch h rw outOff outNSt outDSt outPlaneSt outRowSt : Nat) : WriteCoverage :=
  let rowBytes := alignUp (2 * rw) vDmaLineBytes
  let rowTight := h <= 1 || outRowSt == rowBytes
  let planeTight := rch <= 1 || outPlaneSt == h * rowBytes
  let dTight := dOut <= 1 || outDSt == rch * h * rowBytes
  let nTight := batchN <= 1 || outNSt == dOut * rch * h * rowBytes
  if batchN == 0 || dOut == 0 || rch == 0 || h == 0 || rw == 0 then
    .sparse
  else if rowTight && planeTight && dTight && nTight then
    let totalLen := batchN * dOut * rch * h * rowBytes
    .dense outOff (outOff + totalLen)
  else if batchN == 1 && dOut == 1 && rowTight &&
          outPlaneSt > 0 && h * rowBytes <= outPlaneSt then
    let innerLen := h * rowBytes
    if rch == 1 then .dense outOff (outOff + innerLen)
    else .periodic outOff innerLen rch outPlaneSt
  else if batchN == 1 && dOut == 1 && (rch <= 1 || outPlaneSt == h * outRowSt) &&
          outRowSt > 0 && rowBytes <= outRowSt then
    let outerCount := rch * h
    if outerCount == 1 then .dense outOff (outOff + rowBytes)
    else .periodic outOff rowBytes outerCount outRowSt
  else
    .sparse

/-- A verified half-open DRAM access `[lo, hi)` on a resolved `BarResource`. -/
structure VerifiedDramAccess where
  resource : BarResource
  lo : Nat
  hi : Nat
  isWrite : Bool
  port : DramAccessPort
  coverage : WriteCoverage := .sparse
  deriving Repr, BEq, Inhabited

/-- Decoded synchronization bits and DMA dependency fields for one task. -/
structure TaskSyncInfo where
  src1WaitNe5 : Bool := false
  src1WaitPe22 : Bool := false
  src1HandoffNe : Bool := false
  src1HandoffPe : Bool := false
  src2WaitNe5 : Bool := false
  src2WaitPe22 : Bool := false
  src2HandoffNe : Bool := false
  src2HandoffPe : Bool := false
  src1DepKind : Nat := 0
  src1DepDist : Nat := 0
  src2DepKind : Nat := 0
  src2DepDist : Nat := 0
  hasSrc1Dma : Bool := false
  hasSrc2Dma : Bool := false
  deriving Repr, BEq, Inhabited

/-- Decoded per-task memory footprint and synchronization metadata used by S5 hazard checking. -/
structure VerifiedTaskFootprint where
  taskIndex : Nat
  kind : TaskKind
  engine : Engine
  isNeCompute : Bool
  isMultiBatch : Bool := false
  liveL2Mask : UInt32 := 0
  extProducerTask : Option Nat := none
  scratchKernelKeepLive : Bool := false
  l2Accesses : Array VerifiedL2Access
  dramAccesses : Array VerifiedDramAccess
  sync : TaskSyncInfo
  authorizedRelocs : Array UInt32 := #[]
  deriving Repr, BEq, Inhabited

/-- Summary counts of verified tasks across all supported HWX task kinds. -/
structure TaskVerifySummary where
  total : Nat
  neConv : Nat
  neAct : Nat
  peOp : Nat
  pePool : Nat := 0
  peReduce : Nat := 0
  nePool : Nat := 0
  neChannelReduce : Nat := 0
  neView : Nat := 0
  neMatmul : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Resolved resource target referenced by a BAR slot in the HWX program descriptor. -/
inductive BarTarget where
  | surface (surf : ValidatedSurface)
  | kernel (sect : SectionInfo)
  | scratch (sect : SectionInfo)
  | configZero
  deriving Repr, BEq

private def findDecodedWrite (writes : Array DecodedWrite) (addr : Nat) : Option DecodedWrite :=
  writes.find? (fun w => w.byteAddr == addr)

private def requireDecodedWrite (writes : Array DecodedWrite) (addr : Nat) (label : String) : Except String DecodedWrite :=
  match findDecodedWrite writes addr with
  | some w => pure w
  | none => throw s!"missing required register {label} ({toHex addr})"

/-- Classify a decoded task unambiguously from its emitted machine registers. -/
def classifyTask (task : DecodedTask) : TaskKind :=
  let hasPeTile := (findDecodedWrite task.writes regPeTile).isSome
  let hasNeTile := (findDecodedWrite task.writes regNeTile).isSome
  let hasNeOp := (findDecodedWrite task.writes regNeOp).isSome
  let peCommon? := findDecodedWrite task.writes regPeCommon
  if hasPeTile || (!hasNeTile && !hasNeOp && match peCommon? with
      | some w => w.value == peCommonPoolValue || w.value == peCommonOneSrcValue ||
                  w.value == peCommonTwoSrcValue || w.value == peCommonReduceValue
      | none => false) then
    match peCommon? with
    | some w =>
      if w.value == peCommonPoolValue then .pePool
      else if w.value == peCommonReduceValue then .peReduce
      else .peOp
    | none => .peOp
  else if (findDecodedWrite task.writes regConvCfg).isSome then
    if (findDecodedWrite task.writes regKernelBaseLo).isSome ||
       (findDecodedWrite task.writes regNeCfg).isSome then
      let isDynMatmul := match findDecodedWrite task.writes regNeCfg with
        | some w => (w.value &&& neCfgDynKernBit) != 0
        | none => false
      if isDynMatmul then .neMatmul else .neConv
    else
      .nePool
  else if (findDecodedWrite task.writes regDwGroups).isSome || hasNeTile ||
          (peCommon?.isSome && hasNeOp) then
    let isViewCopyOp := match findDecodedWrite task.writes regNeOp with
      | some w => w.value == neOpViewCopy
      | none => false
    let noKernNeCfg := (findDecodedWrite task.writes regLutCfg).isNone &&
      (findDecodedWrite task.writes regNeCfg).isNone
    if isViewCopyOp && noKernNeCfg then
      let hasTransposeBits := match findDecodedWrite task.writes regNeCommon with
        | some w => (w.value &&& ((3 : UInt32) <<< 28)) != 0
        | none => false
      let has4dViewRegs :=
        (findDecodedWrite task.writes regDin).isSome ||
        (findDecodedWrite task.writes regDout).isSome ||
        (findDecodedWrite task.writes regSrc1DmaDStride).isSome ||
        (findDecodedWrite task.writes regSrc1DmaNStride).isSome ||
        (findDecodedWrite task.writes regResDmaDStride).isSome ||
        (findDecodedWrite task.writes regResDmaNStride).isSome ||
        (match findDecodedWrite task.writes regBatchN with
          | some w => w.value != 1
          | none => false)
      let isLegacyCopy :=
        task.header.getD 4 0 == taskHeaderWord4CopyConst && !hasTransposeBits && !has4dViewRegs
      if isLegacyCopy then .neAct else .neView
    else
      let dwLowZero := match findDecodedWrite task.writes regDwGroups with
        | some w => (w.value &&& 0xffff) == 0
        | none => false
      let isOcg3 := match findDecodedWrite task.writes regNeTile with
        | some w => (w.value &&& 7) == 3
        | none => false
      if dwLowZero || (isOcg3 && noKernNeCfg) then
        .neChannelReduce
      else
        .neAct
  else
    .unknown

private def resolveBarSlotVmBase (info : HwxInfo) (slot : UInt8) : Except String UInt64 := do
  if slot.toNat > 63 then
    throw s!"BAR slot {slot} out of range 0..63"
  readU64LE info.programDescBytes (0x10 * (slot.toNat + 1))

/-- Resolve a BAR slot index to its bound HWX resource (`surface`, `kernel`, `scratch`, or zero config slot). -/
def resolveBarTarget (info : HwxInfo) (slot : UInt8) : Except String BarTarget := do
  let vm ← resolveBarSlotVmBase info slot
  if vm == 0 then
    return .configZero
  if let some surf := info.surfaces.find? (fun s => s.sect.addr == vm) then
    return .surface surf
  if let some kSec := info.kernelSection then
    if kSec.addr == vm then
      return .kernel kSec
  if let some sSec := info.scratchSection then
    if sSec.addr == vm then
      return .scratch sSec
  throw s!"BAR slot {slot} VM base {toHex vm.toNat} matches no HWX surface, kernel, or scratch section"

private def findSurfaceIndex (info : HwxInfo) (surf : ValidatedSurface) : Nat := Id.run do
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.sect.addr == surf.sect.addr then
      return i
  return 0

/-- Require a `(BaseLo, BaseHi)` register pair with matching BAR slots and return
    `(barSlot, resolvedTarget, full64BitOffset, loPayloadOffset)`. -/
private def resolveBasePair
    (info : HwxInfo) (writes : Array DecodedWrite)
    (loAddr hiAddr : Nat) (loName hiName prefixMsg : String) :
    Except String (UInt8 × BarTarget × Nat × Nat) := do
  let wLo ← requireDecodedWrite writes loAddr loName
  let wHi ← requireDecodedWrite writes hiAddr hiName
  let some loSlot := wLo.barSlot
    | throw s!"{prefixMsg}: {loName} ({toHex loAddr}) must carry a BAR slot"
  let some hiSlot := wHi.barSlot
    | throw s!"{prefixMsg}: {hiName} ({toHex hiAddr}) must carry a BAR slot"
  if loSlot != hiSlot then
    throw s!"{prefixMsg}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
  let target ← resolveBarTarget info loSlot
  let fullOff : Nat := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  pure (loSlot, target, fullOff, wLo.payloadOffset)

-- ============================================================================
-- Shared multi-task header, port-config, DMA, L2, and stage verifiers (S1-S4)
-- ============================================================================

private def vCheckNoDuplicateWrites (writes : Array DecodedWrite) (prefixMsg : String) : Except String Unit := do
  let mut seen : Array Nat := #[]
  for w in writes do
    if seen.contains w.byteAddr then
      throw s!"{prefixMsg}: duplicate write to register {toHex w.byteAddr}"
    seen := seen.push w.byteAddr
  pure ()

/-- Verify a 9-word (or, when `allowExtended` is `true`, 9- or 10-word extended) task header
    and return `(taskId, ene, h7, extProducerTask?)`. -/
private def vVerifyTaskHeader
    (target : Target)
    (task : DecodedTask)
    (taskCount : Nat)
    (expectPe allowCopyH4 allowExtended : Bool)
    (prefixMsg : String) : Except String (Nat × Nat × UInt32 × Option Nat) := do
  if taskCount == 0 || taskCount > vMaxTasks then
    throw s!"{prefixMsg}: taskCount={taskCount} out of range 1..{vMaxTasks}"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount
  let isExtended := allowExtended && task.header.size == 10
  let (h0, h1, h2, h3, h4, h5, h6, h7, h8, h9?) ←
    if isExtended then
      match task.header.toList with
      | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] => pure (w0, w1, w2, w3, w4, w5, w6, w7, w8, some w9)
      | _ => throw s!"{prefixMsg}: expected 10-word extended header, got {task.header.size}"
    else
      match task.header.toList with
      | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => pure (w0, w1, w2, w3, w4, w5, w6, w7, w8, none)
      | _ =>
        let expLbl := if allowExtended then "9-word or 10-word" else "9-word"
        throw s!"{prefixMsg}: expected {expLbl} header, got {task.header.size}"

  let minWords := if isExtended then 10 else 9
  let taskId := (← decodeFieldChecked taskHeader0Layout h0 "taskId").toNat
  let taskWords := (← decodeFieldChecked taskHeader0Layout h0 "taskWords").toNat
  if taskId != task.taskIndex then
    throw s!"{prefixMsg}: header[0] taskId={taskId} != task index {task.taskIndex}"
  if taskWords < minWords || taskWords > 0x7ff then
    throw s!"{prefixMsg}: header[0] taskWords={taskWords} out of range {minWords}..{0x7ff}"
  if h1 != 0 then
    throw s!"{prefixMsg}: header[1] must be 0, got {toHex h1.toNat}"

  let h2First ← decodeFieldChecked taskHeader2Layout h2 "firstFlags"
  let h2Last ← decodeFieldChecked taskHeader2Layout h2 "lastFlag"
  let expFirstFlags : UInt32 := if isFirst then taskHeader2FirstFlags else 0
  let expLastFlag : UInt32 := if isLast then 1 else 0
  if h2First != expFirstFlags || h2Last != expLastFlag then
    throw s!"{prefixMsg}: header[2] {toHex h2.toNat} mismatches isFirst={isFirst}, isLast={isLast}"

  if h3 != 0 then
    throw s!"{prefixMsg}: header[3] must be 0, got {toHex h3.toNat}"

  let expH4 := taskHeaderWord4Multi target isFirst isLast
  let h4Ok := h4 == expH4 || (!isExtended && allowCopyH4 && isFirst && isLast && h4 == taskHeaderWord4CopyConst)
  if !h4Ok then
    throw s!"{prefixMsg}: header[4] {toHex h4.toNat} != expected {toHex expH4.toNat}"

  if h5 != 0 || h6 != 0 then
    throw s!"{prefixMsg}: header[5..7] reserved words header[5..6] must be 0 (got {toHex h5.toNat}, {toHex h6.toNat})"
  if isLast && h7 != 0 then
    throw s!"{prefixMsg}: header[7] liveL2Mask must be 0 on final task, got {toHex h7.toNat}"

  let (h8Last, ene) ←
    if isExtended then
      let a ← decodeFieldChecked taskHeader8ExtLayout h8 "active"
      let ext ← decodeFieldChecked taskHeader8ExtLayout h8 "hasExtHdr"
      let l ← decodeFieldChecked taskHeader8ExtLayout h8 "isLast"
      let e ← decodeFieldChecked taskHeader8ExtLayout h8 "ene"
      if a != 1 || ext != 1 then
        throw s!"{prefixMsg}: 10-word header[8] must set active=1 and hasExtHdr=1 (got {toHex h8.toNat})"
      pure (l, e)
    else
      let a ← decodeFieldChecked taskHeader8MultiLayout h8 "active"
      let l ← decodeFieldChecked taskHeader8MultiLayout h8 "isLast"
      let e ← decodeFieldChecked taskHeader8MultiLayout h8 "ene"
      if a != 1 then
        throw s!"{prefixMsg}: header[8] active bit must be 1, got {a}"
      pure (l, e)
  if h8Last != expLastFlag then
    throw s!"{prefixMsg}: header[8] isLast bit {h8Last} mismatches isLast={isLast}"
  if expectPe then
    if ene != 0 then
      throw s!"{prefixMsg}: PE task requires header[8] ene=0, got ene={ene}"
  else
    if ene < 1 || ene > 5 then
      throw s!"{prefixMsg}: header[8] ene={ene} out of range 1..5"

  let extProd? ← match h9? with
    | some h9 =>
      let prodTaskId := h9.toNat
      if prodTaskId >= taskId then
        throw s!"{prefixMsg}: extended header[9] producerTaskId={prodTaskId} must be < taskId={taskId}"
      pure (some prodTaskId)
    | none => pure none
  pure (taskId, ene.toNat, h7, extProd?)

structure DecodedSrcPortCfg where
  isL2 : Bool
  waitNe5 : Bool
  waitPe22 : Bool
  handoffNe : Bool
  handoffPe : Bool
  deriving Inhabited

/-- Decode and strictly validate `0x4104` (`src1Cfg`) or `0x4108` (`src2Cfg`) in single- or multi-task mode. -/
def vDecodeSrcPortCfg
    (regName : String) (word : UInt32)
    (isFirst hasPriorNe hasPriorPe : Bool)
    (prefixMsg : String) : Except String DecodedSrcPortCfg := do
  let layout := portCfgMultiLayout regName
  let mode ← decodeFieldChecked layout word "mode"
  let handoffNe ← decodeFieldChecked layout word "handoffNe"
  let handoffPe ← decodeFieldChecked layout word "handoffPe"
  let waitNe4 ← decodeFieldChecked layout word "waitNe4"
  let waitNe5 ← decodeFieldChecked layout word "waitNe5"
  let dmaFlag ← decodeFieldChecked layout word "dmaFlag"
  let p ← decodeFieldChecked layout word "P"
  let waitPe20 ← decodeFieldChecked layout word "waitPe20"
  let waitPe22 ← decodeFieldChecked layout word "waitPe22"
  if p != 1 then
    throw s!"{prefixMsg}: {regName} P={p} must be 1"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{prefixMsg}: {regName} mode={mode} must be 0 (L2) or 2 (DMA)"
  let isL2 := mode == portModeL2
  if isFirst then
    if isL2 then
      throw s!"{prefixMsg}: {regName} on first task cannot use L2-resident mode=0"
    if dmaFlag != 1 || waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 ||
       handoffNe != 0 || handoffPe != 0 then
      throw s!"{prefixMsg}: {regName} {toHex word.toNat} violates first-task DMA flags"
    pure { isL2 := false, waitNe5 := false, waitPe22 := false, handoffNe := false, handoffPe := false }
  else
    if waitNe4 != 0 || waitPe20 != 0 then
      throw s!"{prefixMsg}: {regName} on taskId > 0 must not set weak wait bits 4/20 ({toHex word.toNat})"
    if isL2 then
      if dmaFlag != 0 then
        throw s!"{prefixMsg}: {regName} in L2 mode=0 must have dmaFlag=0 ({toHex word.toNat})"
    else
      if dmaFlag != 1 then
        throw s!"{prefixMsg}: {regName} in DMA mode=2 must have dmaFlag=1 ({toHex word.toNat})"
      if handoffNe != 0 || handoffPe != 0 then
        throw s!"{prefixMsg}: {regName} in DMA mode=2 must not set L2 handoff bits ({toHex word.toNat})"
    if waitNe5 == 1 && !hasPriorNe then
      throw s!"{prefixMsg}: {regName} sets dangling wait bit 5 with no prior NE task"
    if waitPe22 == 1 && !hasPriorPe then
      throw s!"{prefixMsg}: {regName} sets dangling wait bit 22 with no prior PE task"
    if handoffNe == 1 && !hasPriorNe then
      throw s!"{prefixMsg}: {regName} sets dangling L2 handoff bit 2 with no prior NE task"
    if handoffPe == 1 && !hasPriorPe then
      throw s!"{prefixMsg}: {regName} sets dangling L2 handoff bit 3 with no prior PE task"
    pure {
      isL2 := isL2
      waitNe5 := waitNe5 == 1
      waitPe22 := waitPe22 == 1
      handoffNe := handoffNe == 1
      handoffPe := handoffPe == 1
    }

/-- Decode and validate `0x4148` (`resCfg`) in single- or multi-task mode. Returns `(isL2, direct, resP)`. -/
def vDecodeResPortCfg
    (word : UInt32) (isFirst isLast : Bool) (prefixMsg : String) : Except String (Bool × Bool × Nat) := do
  let mode ← decodeFieldChecked resCfgMultiLayout word "mode"
  let direct ← decodeFieldChecked resCfgMultiLayout word "direct"
  let waitNe4 ← decodeFieldChecked resCfgMultiLayout word "waitNe4"
  let waitNe5 ← decodeFieldChecked resCfgMultiLayout word "waitNe5"
  let dmaFlag ← decodeFieldChecked resCfgMultiLayout word "dmaFlag"
  let p ← decodeFieldChecked resCfgMultiLayout word "P"
  let waitPe20 ← decodeFieldChecked resCfgMultiLayout word "waitPe20"
  let waitPe22 ← decodeFieldChecked resCfgMultiLayout word "waitPe22"
  if p != 1 then
    throw s!"{prefixMsg}: resCfg P={p} must be 1"
  if dmaFlag != 1 then
    throw s!"{prefixMsg}: resCfg dmaFlag must be 1 ({toHex word.toNat})"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{prefixMsg}: resCfg mode={mode} must be 0 (L2) or 2 (DMA)"
  let isL2 := mode == portModeL2
  if isLast && isL2 then
    throw s!"{prefixMsg}: final task resCfg must use DMA mode=2 (cannot leave output L2-resident)"
  if isL2 && direct != 0 then
    throw s!"{prefixMsg}: resCfg in L2-resident mode=0 must have direct=0"
  if isFirst then
    if waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 then
      throw s!"{prefixMsg}: first-task resCfg {toHex word.toNat} missing first-task mask bits"
  else
    if waitNe4 != 0 || waitNe5 != 0 || waitPe20 != 0 || waitPe22 != 0 then
      throw s!"{prefixMsg}: resCfg on taskId > 0 must clear wait bits ({toHex word.toNat})"
  pure (isL2, direct == 1, p.toNat)

/-- `[DR]` NE direct multi-round guard: when DMA-backed direct output runs more than one
    channel round (`cout > (1 <<< (f + effOcg))`), the per-round channel count
    `1 <<< (f + effOcg)` must be divisible by `resP` (and `resP > 0`). Defense-in-depth
    guard complementing `vDecodeResPortCfg`'s current `P == 1` restriction. -/
def vCheckNeDirectMultiRound
    (resIsL2 direct : Bool) (f effOcg cout resP : Nat) (prefixMsg : String) :
    Except String Unit := do
  let roundCh := (1 : Nat) <<< (f + effOcg)
  if !resIsL2 && direct && cout > roundCh && (resP == 0 || roundCh % resP != 0) then
    throw s!"{prefixMsg}: [DR] NE direct multi-round illegal for Cout={cout} > 2^({f}+{effOcg})={roundCh} with resCfg P={resP} (round channels not divisible by P)"
  pure ()

/-- Decode and validate `0x4d00` (`src1Dep`) or `0x4d04` (`src2Dep`) and matching `dmaCfg`.
    Returns `(depKind, depDist)`. -/
private def vDecodeSrcDep
    (info : HwxInfo) (writes : Array DecodedWrite)
    (depAddr cfgAddr : Nat) (depName cfgName : String)
    (taskId : Nat) (isFirst : Bool) (prefixMsg : String) : Except String (Nat × Nat) := do
  match ← resolveBarTarget info barSlotConfigZero with
  | .configZero => pure ()
  | _ => throw s!"{prefixMsg}: BAR slot {barSlotConfigZero} must have VM base 0"
  let wDep ← requireDecodedWrite writes depAddr depName
  if wDep.barSlot != some barSlotConfigZero then
    throw s!"{prefixMsg}: {depName} ({toHex depAddr}) must use BAR slot {barSlotConfigZero}"
  let layout := srcDepMultiLayout depName
  let code ← decodeFieldChecked layout wDep.value "code"
  let depTask ← decodeFieldChecked layout wDep.value "task"
  let depDist := (← decodeFieldChecked layout wDep.value "depDist").toNat
  let depKind := (← decodeFieldChecked layout wDep.value "depKind").toNat
  if depTask.toNat != taskId then
    throw s!"{prefixMsg}: {depName} task={depTask} != header taskId={taskId}"
  if depKind > 2 then
    throw s!"{prefixMsg}: {depName} depKind={depKind} must be 0, 1, or 2"
  if isFirst && depKind != 0 then
    throw s!"{prefixMsg}: {depName} on first task must have depKind=0, got {depKind}"
  if isFirst && depDist != 0 then
    throw s!"{prefixMsg}: {depName} on first task must have depDist=0, got {depDist}"
  if depKind == 0 && depDist != 0 then
    throw s!"{prefixMsg}: {depName} with depKind=0 must have depDist=0, got {depDist}"
  if depKind != 0 && depDist >= taskId then
    throw s!"{prefixMsg}: {depName} with depKind={depKind} has out-of-range depDist={depDist} >= taskId={taskId}"
  let wCfg ← requireDecodedWrite writes cfgAddr cfgName
  if code != srcDepCodeDma then
    throw s!"{prefixMsg}: {depName} code {toHex code.toNat} invalid (expected {toHex srcDepCodeDma.toNat})"
  if wCfg.value != src1DmaCfgValue then
    throw s!"{prefixMsg}: {cfgName} {toHex wCfg.value.toNat} != expected {toHex src1DmaCfgValue.toNat}"
  pure (depKind, depDist)

/-- Verify a DMA stride pair `(rowStride, planeStride)` for shape `(c, h, w)` against a
    capacity bound `cap` and return the verified exact strided byte `(extent, coverage)`.
    When `isSurface` and `c > 1`, additionally enforces `(baseOff % planeStride) + h * rowStride <= planeStride`
    to prevent inter-channel plane bleed. -/
private def vVerifyDmaStridesAndBounds
    (writes : Array DecodedWrite)
    (c h w baseOff cap : Nat)
    (isSurface : Bool)
    (rowAddr planeAddr : Nat)
    (rowName planeName dirLabel targetLabel prefixMsg : String) : Except String (Nat × WriteCoverage) := do
  if baseOff % vDmaLineBytes != 0 then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {vDmaLineBytes}-byte aligned"
  let rowStride ← match findDecodedWrite writes rowAddr with
    | some wr =>
      let rs := wr.value.toNat
      if rs < 2 * w || rs % vDmaLineBytes != 0 then
        throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({rs}) must be >= {2 * w} and {vDmaLineBytes}-byte aligned"
      pure rs
    | none =>
      if h == 1 then pure (alignUp (2 * w) vDmaLineBytes)
      else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
  let planeStride ← match findDecodedWrite writes planeAddr with
    | some wp =>
      let ps := wp.value.toNat
      if ps < h * rowStride || ps % vDmaLineBytes != 0 then
        throw s!"{prefixMsg}: {dirLabel} plane stride {planeName} ({ps}) must be >= H * rowStride ({h * rowStride}) and {vDmaLineBytes}-byte aligned"
      pure ps
    | none =>
      if c == 1 then pure (h * rowStride)
      else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
  let rowBytes := alignUp (2 * w) vDmaLineBytes
  let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + (h - 1) * rowStride + rowBytes
  if extent == 0 || baseOff + extent > cap then
    throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
  if isSurface && rowStride > rowBytes && (baseOff % rowStride) + rowBytes > rowStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} row bleed: (baseOff % rowStride) ({toHex (baseOff % rowStride)}) + rowBytes ({rowBytes}) > rowStride ({rowStride})"
  if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + (h - 1) * rowStride + rowBytes > planeStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + (H-1)*rowStride + rowBytes ({(h - 1) * rowStride + rowBytes}) > planeStride ({planeStride})"
  let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
  pure (extent, cov)

/-- Verify that a set of register addresses are all absent (omitted). -/
private def vCheckOmitted (writes : Array DecodedWrite) (addrs : Array (Nat × String)) (reason prefixMsg : String) :
    Except String Unit := do
  for (addr, nm) in addrs do
    if (findDecodedWrite writes addr).isSome then
      throw s!"{prefixMsg}: {reason} must omit {nm} ({toHex addr})"
  pure ()

/-- Verify the shared output / cache stage block `0x5900..0x592c` (present iff `isLast`). -/
private def vVerifyOutputStageMulti
    (writes : Array DecodedWrite) (taskId : Nat) (isLast : Bool) (prefixMsg : String) : Except String Unit := do
  if !isLast then
    vCheckOmitted writes #[
      (regOut0, "out0"), (regOut1, "out1"), (regOut2, "out2"),
      (regOut3, "out3"), (regOut4, "out4"), (regOut5, "out5")
    ] "non-last task" prefixMsg
    return ()
  let wOut0 ← requireDecodedWrite writes regOut0 "out0"
  if wOut0.value != out0Value then
    throw s!"{prefixMsg}: out0 {toHex wOut0.value.toNat} != expected {toHex out0Value.toNat}"
  let wOut1 ← requireDecodedWrite writes regOut1 "out1"
  if wOut1.value != out1Value then
    throw s!"{prefixMsg}: out1 {toHex wOut1.value.toNat} != expected {toHex out1Value.toNat}"
  let wOut2 ← requireDecodedWrite writes regOut2 "out2"
  let out2Form ← decodeFieldChecked out2Layout wOut2.value "form"
  let out2Task ← decodeFieldChecked out2Layout wOut2.value "task"
  if out2Form != out2FormValue then
    throw s!"{prefixMsg}: out2 form {toHex out2Form.toNat} != expected {toHex out2FormValue.toNat}"
  if out2Task.toNat != taskId then
    throw s!"{prefixMsg}: out2 task={out2Task} != header taskId={taskId}"
  let wOut3 ← requireDecodedWrite writes regOut3 "out3"
  if wOut3.value != out3Value then
    throw s!"{prefixMsg}: out3 {toHex wOut3.value.toNat} != expected {toHex out3Value.toNat}"
  let wOut4 ← requireDecodedWrite writes regOut4 "out4"
  if wOut4.value != out4Value then
    throw s!"{prefixMsg}: out4 {toHex wOut4.value.toNat} != expected {toHex out4Value.toNat}"
  let wOut5 ← requireDecodedWrite writes regOut5 "out5"
  if wOut5.value != out5Value then
    throw s!"{prefixMsg}: out5 {toHex wOut5.value.toNat} != expected {toHex out5Value.toNat}"
  pure ()

/-- Verify `0x5500` (`kernelStage`) in single- or multi-task mode. -/
private def vVerifyKernelStageMulti
    (writes : Array DecodedWrite) (taskId : Nat) (isLast usesKernel isSparse : Bool)
    (prefixMsg : String) : Except String Unit := do
  if usesKernel then
    let wKs ← requireDecodedWrite writes regKernelStage "kernelStage"
    let sp ← decodeFieldChecked kernelStageMultiLayout wKs.value "sparse"
    let ke ← decodeFieldChecked kernelStageMultiLayout wKs.value "kernEn"
    let il ← decodeFieldChecked kernelStageMultiLayout wKs.value "isLast"
    let kc ← decodeFieldChecked kernelStageMultiLayout wKs.value "kernCfg"
    let st ← decodeFieldChecked kernelStageMultiLayout wKs.value "stage"
    let expSp : UInt32 := if isSparse then 1 else 0
    let expIl : UInt32 := if isLast then 1 else 0
    if ke != 1 || kc != 1 then
      throw s!"{prefixMsg}: kernelStage (0x5500) must set kernEn=1 and kernCfg=1 ({toHex wKs.value.toNat})"
    if sp != expSp then
      throw s!"{prefixMsg}: kernelStage sparse={sp} != expected {expSp}"
    if il != expIl then
      throw s!"{prefixMsg}: kernelStage isLast={il} != expected {expIl}"
    if taskId + 1 > 255 then
      throw s!"{prefixMsg}: kernel-bearing taskId={taskId} overflows 8-bit stage={taskId + 1}"
    if st.toNat != taskId + 1 then
      throw s!"{prefixMsg}: kernelStage stage={st} != expected {taskId + 1}"
  else
    if isLast then
      let wKs ← requireDecodedWrite writes regKernelStage "kernelStage"
      if wKs.value != kernelStageNoKernValue then
        throw s!"{prefixMsg}: non-kernel final task kernelStage (0x5500) must be {toHex kernelStageNoKernValue.toNat}, got {toHex wKs.value.toNat}"
    else
      vCheckOmitted writes #[(regKernelStage, "kernelStage")] "non-last weightless task" prefixMsg
  pure ()

/-- Verify intra-task L2 SRAM bounds (`[0, 2 MiB)`), 64-byte alignment, and disjointness.
    Every writing access (`src1Stage`, `src2Stage`, `resStage`, `resL2`) must be disjoint from
    every other L2 access in the same task. -/
private def vCheckTaskL2Accesses (accs : Array VerifiedL2Access) (prefixMsg : String) : Except String Unit := do
  for a in accs do
    if a.lo >= a.hi then
      throw s!"{prefixMsg}: L2 access {a.role.name} is empty ([{toHex a.lo}, {toHex a.hi}))"
    if a.hi > vL2CapacityBytes then
      throw s!"{prefixMsg}: L2 SRAM range '{a.role.name}' [{toHex a.lo}, {toHex a.hi}) exceeds 2 MiB (exceeds limit {vL2CapacityBytes})"
    if a.lo % vDmaLineBytes != 0 then
      let regLbl := match a.role with
        | .src1Stage | .src1L2 => "src1Base"
        | .src2Stage | .src2L2 => "src2Base"
        | .resStage | .resL2 => "resBase"
      throw s!"{prefixMsg}: L2 {regLbl} ({a.role.name}) {toHex a.lo} is not {vDmaLineBytes}-byte aligned"
  for i in [:accs.size] do
    let a := accs[i]!
    for j in [i + 1 : accs.size] do
      let b := accs[j]!
      if (a.isWrite || b.isWrite) && a.lo < b.hi && b.lo < a.hi then
        throw s!"{prefixMsg}: overlapping L2 ranges '{a.role.name}' [{toHex a.lo}, {toHex a.hi}) and '{b.role.name}' [{toHex b.lo}, {toHex b.hi})"
  pure ()

/-- Enforce that optional `0x0024` (`regBatchN`), if present, equals `1`. -/
private def vCheckSingleBatchN (writes : Array DecodedWrite) (prefixMsg : String) : Except String Unit := do
  if let some wN := findDecodedWrite writes regBatchN then
    if wN.value != 1 then
      throw s!"{prefixMsg}: batch N (0x0024) must be 1, got {wN.value}"

/-- Verify unused `0x4108` (`src2Cfg`) on 1-source tasks: required with `src2CfgValue`
    on the first task, and omitted on `taskId > 0`. -/
private def vCheckUnusedSrc2Cfg
    (writes : Array DecodedWrite) (isFirst : Bool) (taskLabel prefixMsg : String) :
    Except String Unit := do
  if isFirst then
    let wSrc2Cfg ← requireDecodedWrite writes regSrc2Cfg "src2Cfg"
    if wSrc2Cfg.value != src2CfgValue then
      throw s!"{prefixMsg}: src2Cfg {toHex wSrc2Cfg.value.toNat} != expected {toHex src2CfgValue.toNat}"
  else
    vCheckOmitted writes #[(regSrc2Cfg, "src2Cfg")] s!"{taskLabel} taskId > 0" prefixMsg

/-- Initialize `TaskSyncInfo` from a decoded `src1Cfg` (for 1-source tasks). -/
private def vInitSrc1Sync (src1Cfg : DecodedSrcPortCfg) : TaskSyncInfo := {
  src1WaitNe5 := src1Cfg.waitNe5
  src1WaitPe22 := src1Cfg.waitPe22
  src1HandoffNe := src1Cfg.handoffNe
  src1HandoffPe := src1Cfg.handoffPe
  hasSrc1Dma := !src1Cfg.isL2
}

private def vSrc1DmaOmittedRegs (hasDStride hasNStride : Bool := false) : Array (Nat × String) :=
  #[
    (regSrc1Dep, "src1Dep"), (regSrc1DmaCfg, "src1DmaCfg"),
    (regSrc1BaseLo, "src1BaseLo"), (regSrc1BaseHi, "src1BaseHi"),
    (regSrc1DmaRowStride, "src1DmaRowStride"), (regSrc1DmaPlaneStride, "src1DmaPlaneStride")
  ] ++
  (if hasDStride then #[(regSrc1DmaDStride, "src1DmaDStride")] else #[]) ++
  (if hasNStride then #[(regSrc1DmaNStride, "src1DmaNStride")] else #[]) ++
  #[(regSrc1Fmt, "src1Fmt")]

private def vResDmaOmittedRegs (hasDStride hasNStride : Bool := false) : Array (Nat × String) :=
  #[
    (regResDep, "resDep"), (regResBaseLo, "resBaseLo"), (regResBaseHi, "resBaseHi"),
    (regResDmaRowStride, "resDmaRowStride"), (regResDmaPlaneStride, "resDmaPlaneStride")
  ] ++
  (if hasDStride then #[(regResDmaDStride, "resDmaDStride")] else #[]) ++
  (if hasNStride then #[(regResDmaNStride, "resDmaNStride")] else #[]) ++
  #[(regResFmt, "resFmt")]

/-- Resolve a DMA port endpoint (`src1`, `src2`, or `res`): when `isL2`, enforces omission of all
    DMA registers in `omittedRegs` and returns `none`; otherwise resolves `(loAddr, hiAddr)` via
    `resolveBasePair`, validates surface direction / single-batch / `checkSurface` or scratch
    `barSlotScratch` / first-or-last prohibition, and returns `some (slot, target, baseOff)`. -/
def vResolveDmaPort
    (info : HwxInfo) (writes : Array DecodedWrite)
    (isL2 isOutput forbidScratch requireSingleBatch : Bool)
    (loAddr hiAddr : Nat) (loName hiName baseName l2Reason prefixMsg : String)
    (omittedRegs : Array (Nat × String))
    (checkSurface : UInt8 → ValidatedSurface → Except String Unit) :
    Except String (Option (UInt8 × BarTarget × Nat)) := do
  if isL2 then
    vCheckOmitted writes omittedRegs l2Reason prefixMsg
    pure none
  else
    let (slot, tgt, off, _) ← resolveBasePair info writes loAddr hiAddr loName hiName prefixMsg
    match tgt with
    | .surface s =>
      let expDir : SurfaceDirection := if isOutput then .output else .input
      let dirLbl := if isOutput then "output" else "input"
      if s.direction != expDir then
        throw s!"{prefixMsg}: {baseName} BAR slot {slot} bound to non-{dirLbl} surface '{s.shortName}'"
      if requireSingleBatch && s.n != 1 then
        throw s!"{prefixMsg}: single-batch {dirLbl} surface required (got n={s.n})"
      checkSurface slot s
      pure (some (slot, tgt, off))
    | .scratch _ =>
      if slot != barSlotScratch then
        throw s!"{prefixMsg}: scratch {baseName} must use BAR slot {barSlotScratch}, got {slot}"
      if forbidScratch then
        if isOutput then
          throw s!"{prefixMsg}: final task cannot write to DRAM scratch"
        else
          throw s!"{prefixMsg}: first task cannot read uninitialized DRAM scratch"
      pure (some (slot, tgt, off))
    | _ =>
      let dirLbl := if isOutput then "output" else "input"
      throw s!"{prefixMsg}: {baseName} BAR slot {slot} does not reference an {dirLbl} surface or scratch"

/-- Resolve a `src1` DMA port endpoint (input surface or BAR 3 scratch), or enforce L2 omission. -/
def vResolveSrc1Port
    (info : HwxInfo) (writes : Array DecodedWrite)
    (isL2 isFirst requireSingleBatch hasDStride hasNStride : Bool)
    (l2Reason prefixMsg : String)
    (checkSurface : UInt8 → ValidatedSurface → Except String Unit) :
    Except String (Option (UInt8 × BarTarget × Nat)) :=
  vResolveDmaPort info writes isL2 false isFirst requireSingleBatch
    regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" "src1Base" l2Reason prefixMsg
    (vSrc1DmaOmittedRegs hasDStride hasNStride) checkSurface

/-- Resolve a `src2` DMA port endpoint (input surface or BAR 3 scratch), or enforce L2 omission. -/
def vResolveSrc2Port
    (info : HwxInfo) (writes : Array DecodedWrite)
    (isL2 isFirst requireSingleBatch : Bool)
    (l2Reason prefixMsg : String)
    (checkSurface : UInt8 → ValidatedSurface → Except String Unit) :
    Except String (Option (UInt8 × BarTarget × Nat)) :=
  vResolveDmaPort info writes isL2 false isFirst requireSingleBatch
    regSrc2BaseLo regSrc2BaseHi "src2BaseLo" "src2BaseHi" "src2Base" l2Reason prefixMsg
    #[
      (regSrc2Dep, "src2Dep"), (regSrc2DmaCfg, "src2DmaCfg"),
      (regSrc2BaseLo, "src2BaseLo"), (regSrc2BaseHi, "src2BaseHi"),
      (regSrc2DmaRowStride, "src2DmaRowStride"), (regSrc2DmaPlaneStride, "src2DmaPlaneStride"),
      (regSrc2Fmt, "src2Fmt")
    ] checkSurface

/-- Resolve a `res` DMA port endpoint (output surface or BAR 3 scratch), or enforce L2 omission. -/
def vResolveResPort
    (info : HwxInfo) (writes : Array DecodedWrite)
    (isL2 isLast requireSingleBatch hasDStride hasNStride : Bool)
    (l2Reason prefixMsg : String)
    (checkSurface : UInt8 → ValidatedSurface → Except String Unit) :
    Except String (Option (UInt8 × BarTarget × Nat)) :=
  vResolveDmaPort info writes isL2 true isLast requireSingleBatch
    regResBaseLo regResBaseHi "resBaseLo" "resBaseHi" "resBase" l2Reason prefixMsg
    (vResDmaOmittedRegs hasDStride hasNStride) checkSurface

/-- Extract `(resource, capacityBytes, isSurface, label)` from a resolved surface/scratch `BarTarget`. -/
def vDmaTargetInfo (info : HwxInfo) (tgt : BarTarget) : BarResource × Nat × Bool × String :=
  match tgt with
  | .surface s => (BarResource.surface (findSurfaceIndex info s) s.shortName, min s.span.toNat s.sect.size.toNat, true, s!"surface '{s.shortName}'")
  | .scratch sc => (BarResource.scratch, sc.size.toNat, false, "scratch (__DATA,__bss)")
  | _ => (BarResource.scratch, 0, false, "invalid")

/-- Verify `src1Dep`/`src1DmaCfg`/`src1Fmt` (or `src2` equivalents) and resolve target resource & capacity.
    Returns `(depKind, depDist, resId, cap, isSurface, label)`. -/
def vVerifySrcDmaHeader
    (info : HwxInfo) (writes : Array DecodedWrite) (tgt : BarTarget)
    (depAddr cfgAddr fmtAddr : Nat) (depName cfgName fmtName : String)
    (taskId : Nat) (isFirst : Bool) (prefixMsg : String) :
    Except String (Nat × Nat × BarResource × Nat × Bool × String) := do
  let (dk, dd) ← vDecodeSrcDep info writes depAddr cfgAddr depName cfgName taskId isFirst prefixMsg
  let wFmt ← requireDecodedWrite writes fmtAddr fmtName
  if wFmt.value != srcFmtWordP1 then
    throw s!"{prefixMsg}: {fmtName} {toHex wFmt.value.toNat} != expected {toHex srcFmtWordP1.toNat}"
  let (resId, cap, isSurf, lbl) := vDmaTargetInfo info tgt
  pure (dk, dd, resId, cap, isSurf, lbl)

/-- Verify a standard 3D strided source DMA port (`src1` or `src2`), returning
    `(depKind, depDist, VerifiedDramAccess)`. -/
def vVerifySrcDma3D
    (info : HwxInfo) (writes : Array DecodedWrite) (tgt : BarTarget)
    (c h w off : Nat)
    (depAddr cfgAddr fmtAddr rowAddr planeAddr : Nat)
    (depName cfgName fmtName rowName planeName : String)
    (port : DramAccessPort) (taskId : Nat) (isFirst : Bool) (prefixMsg : String) :
    Except String (Nat × Nat × VerifiedDramAccess) := do
  let (dk, dd, resId, cap, isSurf, lbl) ←
    vVerifySrcDmaHeader info writes tgt depAddr cfgAddr fmtAddr depName cfgName fmtName taskId isFirst prefixMsg
  let (ext, _) ← vVerifyDmaStridesAndBounds writes c h w off cap isSurf
    rowAddr planeAddr rowName planeName "input DMA" lbl prefixMsg
  pure (dk, dd, { resource := resId, lo := off, hi := off + ext, isWrite := false, port := port })

/-- Verify `resDep` (BAR slot 4, code, taskId, direct bit), `resFmt`, and resolve
    output target `(resId, cap, isSurface, label)`. -/
def vVerifyResDmaHeader
    (info : HwxInfo) (writes : Array DecodedWrite) (tgt : BarTarget)
    (taskId : Nat) (direct : Bool) (prefixMsg : String) :
    Except String (BarResource × Nat × Bool × String) := do
  match ← resolveBarTarget info barSlotConfigZero with
  | .configZero => pure ()
  | _ => throw s!"{prefixMsg}: BAR slot {barSlotConfigZero} must have VM base 0"
  let wResDep ← requireDecodedWrite writes regResDep "resDep"
  if wResDep.barSlot != some barSlotConfigZero then
    throw s!"{prefixMsg}: resDep (0x5100) must use BAR slot {barSlotConfigZero}"
  let resDepC ← decodeFieldChecked resDepLayout wResDep.value "code"
  let resDepTask ← decodeFieldChecked resDepLayout wResDep.value "task"
  let resDepDirect ← decodeFieldChecked resDepLayout wResDep.value "direct"
  let expCode := match tgt with
    | .scratch _ => resDepCode info.target ||| resDepScratchFlags
    | _ => resDepCode info.target
  if resDepC != expCode then
    throw s!"{prefixMsg}: resDep code {toHex resDepC.toNat} != expected {toHex expCode.toNat}"
  if resDepTask.toNat != taskId then
    throw s!"{prefixMsg}: resDep task={resDepTask} != header taskId={taskId}"
  if (resDepDirect == 1) != direct then
    throw s!"{prefixMsg}: resDep direct bit {resDepDirect} != resCfg direct={direct}"
  let wResFmt ← requireDecodedWrite writes regResFmt "resFmt"
  if wResFmt.value != resFmtWordP1 then
    throw s!"{prefixMsg}: resFmt {toHex wResFmt.value.toNat} != expected {toHex resFmtWordP1.toNat}"
  pure (vDmaTargetInfo info tgt)

/-- Verify a standard 3D strided result DMA port (`resDma`), returning its `VerifiedDramAccess`. -/
def vVerifyResDma3D
    (info : HwxInfo) (writes : Array DecodedWrite) (tgt : BarTarget)
    (c h w off taskId : Nat) (direct : Bool) (prefixMsg : String) :
    Except String VerifiedDramAccess := do
  let (resId, cap, isSurf, lbl) ← vVerifyResDmaHeader info writes tgt taskId direct prefixMsg
  let (ext, outCov) ← vVerifyDmaStridesAndBounds writes c h w off cap isSurf
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" lbl prefixMsg
  pure { resource := resId, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := outCov }

private def vOutStageRegs : Array Nat :=
  #[regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

private def vResStagedL2Regs : Array Nat :=
  #[regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB]

private def vSrc1DmaAllowedRegs (hasDStride hasNStride : Bool := false) : Array Nat :=
  #[
    regSrc1RowBytesA, regSrc1RowBytesB,
    regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
    regSrc1DmaRowStride, regSrc1DmaPlaneStride
  ] ++
  (if hasDStride then #[regSrc1DmaDStride] else #[]) ++
  (if hasNStride then #[regSrc1DmaNStride] else #[]) ++
  #[regSrc1Fmt]

private def vResDmaAllowedRegs (hasDStride hasNStride : Bool := false) : Array Nat :=
  #[
    regResDep, regResBaseLo, regResBaseHi,
    regResDmaRowStride, regResDmaPlaneStride
  ] ++
  (if hasDStride then #[regResDmaDStride] else #[]) ++
  (if hasNStride then #[regResDmaNStride] else #[]) ++
  #[regResFmt]

/-- Standard port/output-stage register allowlist shared by `neConv`, `neAct`, `pePool`, `nePool`, `neView`. -/
private def vStdPortAllowedRegs
    (isFirst isLast src1IsL2 resIsL2 direct : Bool)
    (hasDmaDStride hasDmaNStride : Bool := false) : Array Nat :=
  (if isFirst then #[regSrc2Cfg] else #[]) ++
  (if !src1IsL2 then vSrc1DmaAllowedRegs hasDmaDStride hasDmaNStride else #[]) ++
  (if resIsL2 then #[regResChanStride, regResRowStride]
   else vResDmaAllowedRegs hasDmaDStride hasDmaNStride ++ (if !direct then vResStagedL2Regs else #[])) ++
  (if isLast then vOutStageRegs else #[])

/-- Standard BAR-relocated port registers (`src1`, optional `src2`, `res`). -/
private def vPortBarAllowed (src1IsL2 resIsL2 : Bool) (src2IsL2? : Option Bool := none) : Array Nat :=
  (if !src1IsL2 then #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] else #[]) ++
  (match src2IsL2? with
   | some false => #[regSrc2BaseLo, regSrc2BaseHi, regSrc2Dep]
   | _ => #[]) ++
  (if !resIsL2 then #[regResBaseLo, regResBaseHi, regResDep] else #[])

/-- Decoded common spatial/channel dimensions and tile height `(Win, Hin, Cin, Wout, Hout, Cout, TH)`. -/
structure DecodedCommonDims where
  win : Nat
  hin : Nat
  cin : Nat
  wout : Nat
  hout : Nat
  cout : Nat
  th : Nat
  deriving Inhabited

/-- Decode and validate the 7 common dimension registers (`Win`, `Hin`, `Cin`, `Wout`, `Hout`, `Cout`, `TH`). -/
def vDecodeCommonDims (writes : Array DecodedWrite) : Except String DecodedCommonDims := do
  let wWin ← requireDecodedWrite writes regWin "Win"
  let wHin ← requireDecodedWrite writes regHin "Hin"
  let wCin ← requireDecodedWrite writes regCin "Cin"
  let wWout ← requireDecodedWrite writes regWout "Wout"
  let wHout ← requireDecodedWrite writes regHout "Hout"
  let wCout ← requireDecodedWrite writes regCout "Cout"
  let wTH ← requireDecodedWrite writes regTH "TH"
  let win := (← decodeFieldChecked (dim16Layout "Win") wWin.value "val").toNat
  let hin := (← decodeFieldChecked (dim16Layout "Hin") wHin.value "val").toNat
  let cin := wCin.value.toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") wWout.value "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") wHout.value "val").toNat
  let cout := wCout.value.toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") wTH.value "val").toNat
  pure { win, hin, cin, wout, hout, cout, th }

/-- Decode an optional 16-bit dimension register (`Din`, `Dout`, `BatchN`), defaulting to `1` when omitted. -/
def vDecodeOptDim16 (writes : Array DecodedWrite) (addr : Nat) (name : String) : Except String Nat :=
  match findDecodedWrite writes addr with
  | some w => do pure (← decodeFieldChecked (dim16Layout name) w.value "val").toNat
  | none => pure 1

/-- Decoded `convCfg` (`0x0028`) kernel, stride, padding, and phase fields. -/
structure DecodedConvCfg where
  kw : Nat
  kh : Nat
  sx : Nat
  sy : Nat
  pl : Nat
  pt : Nat
  hx : Nat
  vy : Nat
  raw : UInt32
  deriving Inhabited

/-- Decode `0x0028` (`convCfg`) fields `(kw, kh, sx, sy, pl, pt, hx, vy)`. -/
def vDecodeConvCfg (writes : Array DecodedWrite) : Except String DecodedConvCfg := do
  let wConvCfg ← requireDecodedWrite writes regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wConvCfg.value "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wConvCfg.value "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wConvCfg.value "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wConvCfg.value "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wConvCfg.value "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wConvCfg.value "pt").toNat
  let hx := (← decodeFieldChecked convCfgLayout wConvCfg.value "hx").toNat
  let vy := (← decodeFieldChecked convCfgLayout wConvCfg.value "vy").toNat
  pure { kw, kh, sx, sy, pl, pt, hx, vy, raw := wConvCfg.value }

/-- Decode and validate `0x0028` (`convCfg`) for PE/NE window pooling tasks. -/
def vVerifyPoolConvCfg
    (writes : Array DecodedWrite) (maxKh maxKw : Nat) (label prefixMsg : String) :
    Except String DecodedConvCfg := do
  let cfg ← vDecodeConvCfg writes
  if cfg.hx != 1 || cfg.vy != 1 then
    throw s!"{prefixMsg}: convCfg hx={cfg.hx}, vy={cfg.vy} must both be 1"
  if cfg.kh == 0 || cfg.kh > maxKh || cfg.kw == 0 || cfg.kw > maxKw then
    throw s!"{prefixMsg}: {label} kernel ({cfg.kh}x{cfg.kw}) must be in 1..{maxKh} x 1..{maxKw}"
  if (cfg.sx != 1 && cfg.sx != 2) || (cfg.sy != 1 && cfg.sy != 2) then
    throw s!"{prefixMsg}: {label} strides (sy={cfg.sy}, sx={cfg.sx}) must be 1 or 2"
  if cfg.pl >= cfg.kw || cfg.pt >= cfg.kh then
    throw s!"{prefixMsg}: {label} padding (pt={cfg.pt}, pl={cfg.pl}) must be < kernel ({cfg.kh}, {cfg.kw})"
  pure cfg

/-- Decoded NE common/tile control fields validated against `logNE` and `targetCfg`. -/
structure DecodedNeCtrl where
  shPref : Nat
  shMin : Nat
  shMax : Nat
  f : Nat
  wide3x3 : Nat
  ocg : Nat
  fat : Nat
  wu : Nat
  stripW : Nat
  deriving Inhabited

/-- Decode and validate `targetCfg`, `neCommon`, `neTile`, and `stripW` for standard NE tasks
    (`neConv`, `neAct`, `nePool`, `neChannelReduce`). -/
def vDecodeNeCtrl
    (target : Target) (writes : Array DecodedWrite) (logNE maxShMax : Nat)
    (allowWide3x3 : Bool) (reqOcg? : Option Nat) (prefixMsg : String) :
    Except String DecodedNeCtrl := do
  let wTargetCfg ← requireDecodedWrite writes regTargetCfg "targetCfg"
  let wNeCommon ← requireDecodedWrite writes regNeCommon "neCommon"
  let wNeTile ← requireDecodedWrite writes regNeTile "neTile"
  if wTargetCfg.value != targetCfgValue target then
    throw s!"{prefixMsg}: targetCfg {toHex wTargetCfg.value.toNat} != expected {toHex (targetCfgValue target).toNat}"
  let kind := (← decodeFieldChecked neCommonLayout wNeCommon.value "kind").toNat
  let shPref := (← decodeFieldChecked neCommonLayout wNeCommon.value "shPref").toNat
  let shMin := (← decodeFieldChecked neCommonLayout wNeCommon.value "shMin").toNat
  let shMax := (← decodeFieldChecked neCommonLayout wNeCommon.value "shMax").toNat
  let f := (← decodeFieldChecked neCommonLayout wNeCommon.value "F").toNat
  let wide3x3 := (← decodeFieldChecked neCommonLayout wNeCommon.value "wide3x3").toNat
  if kind != 0 then
    throw s!"{prefixMsg}: neCommon kind={kind} != 0"
  if !allowWide3x3 && wide3x3 != 0 then
    throw s!"{prefixMsg}: neCommon wide3x3={wide3x3} must be 0"
  if shPref > shMin || shMin > shMax || shMax > maxShMax then
    throw s!"{prefixMsg}: neCommon invalid shifts shPref={shPref}, shMin={shMin}, shMax={shMax} (max {maxShMax})"
  let ocg := (← decodeFieldChecked neTileLayout wNeTile.value "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout wNeTile.value "WU").toNat
  if let some expOcg := reqOcg? then
    if ocg != expOcg then
      throw s!"{prefixMsg}: neTile ocg={ocg} != expected {expOcg}"
  if fat > 1 then
    throw s!"{prefixMsg}: fat={fat} must be 0 or 1"
  if wu > 3 then
    throw s!"{prefixMsg}: WU={wu} exceeds 3"
  if wu + f + fat != logNE then
    throw s!"{prefixMsg}: WU({wu}) + F({f}) + fat({fat}) != logNE({logNE})"
  let stripW := vStripW fat shPref
  if stripW < 8 || stripW > 256 then
    throw s!"{prefixMsg}: strip width T={stripW} outside [8, 256]"
  pure { shPref, shMin, shMax, f, wide3x3, ocg, fat, wu, stripW }

/-- Decode and validate `targetCfg == 0`, `peCommon` mode, and `peTile` `(k, m)` for PE tasks. -/
def vDecodePeCtrl
    (writes : Array DecodedWrite) (allowedModes : Array UInt32) (prefixMsg : String) :
    Except String (UInt32 × Nat × Nat) := do
  let wPeCommon ← requireDecodedWrite writes regPeCommon "peCommon"
  let wPeTile ← requireDecodedWrite writes regPeTile "peTile"
  let wTargetCfg ← requireDecodedWrite writes regTargetCfg "targetCfg"
  if wTargetCfg.value != 0 then
    throw s!"{prefixMsg}: PE targetCfg (0x004c) must be 0, got {toHex wTargetCfg.value.toNat}"
  let peMode ← decodeFieldChecked peCommonLayout wPeCommon.value "mode"
  if !allowedModes.contains peMode then
    throw s!"{prefixMsg}: illegal peCommon mode {toHex peMode.toNat}"
  let k := (← decodeFieldChecked peTileLayout wPeTile.value "k").toNat
  let m := (← decodeFieldChecked peTileLayout wPeTile.value "m").toNat
  pure (peMode, k, m)

/-- Decode and validate `(src1Cfg, resIsL2, direct, resP)` plus unused `src2Cfg` for 1-source tasks. -/
def vDecodeStdPortCfgs
    (writes : Array DecodedWrite) (isFirst isLast hasPriorNe hasPriorPe : Bool)
    (taskLabel prefixMsg : String) :
    Except String (DecodedSrcPortCfg × Bool × Bool × Nat) := do
  let wSrc1Cfg ← requireDecodedWrite writes regSrc1Cfg "src1Cfg"
  let src1Cfg ← vDecodeSrcPortCfg "src1Cfg" wSrc1Cfg.value isFirst hasPriorNe hasPriorPe prefixMsg
  vCheckUnusedSrc2Cfg writes isFirst taskLabel prefixMsg
  let wResCfg ← requireDecodedWrite writes regResCfg "resCfg"
  let (resIsL2, direct, resP) ← vDecodeResPortCfg wResCfg.value isFirst isLast prefixMsg
  pure (src1Cfg, resIsL2, direct, resP)

/-- Verify L2-resident or DMA-staged L2 geometry for a source port (`src1` or `src2`),
    returning its `VerifiedL2Access`. -/
def vVerifySrcL2Port
    (writes : Array DecodedWrite)
    (isL2 exactL2 alignStage64 : Bool)
    (c h w expStgChs expRowA expRowB stageRows : Nat)
    (baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat)
    (baseName chsName rowName rowAName rowBName l2Reason prefixMsg : String)
    (roleL2 roleStg : L2AccessRole)
    (minAntiHang? : Option Nat := none)
    (stgChsDetail : String := "(64B DMA line floor)") :
    Except String VerifiedL2Access := do
  let wBase ← requireDecodedWrite writes baseAddr baseName
  let wChs ← requireDecodedWrite writes chsAddr chsName
  let wRow ← requireDecodedWrite writes rowAddr rowName
  let l2Base := wBase.value.toNat
  let gotChs := wChs.value.toNat
  let gotRow := wRow.value.toNat
  if isL2 then
    vCheckOmitted writes #[(rowAAddr, rowAName), (rowBAddr, rowBName)] l2Reason prefixMsg
    if exactL2 then
      let (expChs, expRow, l2Bytes) := vL2ResidentGeometry c h w
      if gotChs != expChs then
        throw s!"{prefixMsg}: L2 {chsName} {gotChs} != expected {expChs}"
      if gotRow != expRow then
        throw s!"{prefixMsg}: L2 {rowName} {gotRow} != expected {expRow}"
      pure { lo := l2Base, hi := l2Base + l2Bytes, isWrite := false, role := roleL2 }
    else
      let minChs := 2 * alignUp w 8
      if gotChs < minChs || gotChs % 16 != 0 then
        throw s!"{prefixMsg}: L2 {chsName} {gotChs} invalid (must be >= {minChs} and multiple of 16)"
      let minRow := c * gotChs
      if gotRow < minRow || gotRow % 16 != 0 then
        throw s!"{prefixMsg}: L2 {rowName} {gotRow} invalid (must be >= {minRow} and multiple of 16)"
      let l2Bytes := alignUp (h * gotRow) vDmaLineBytes
      let exactReadBytes :=
        if c == 0 || h == 0 then 0
        else alignUp ((h - 1) * gotRow + (c - 1) * gotChs + 2 * w) vDmaLineBytes
      pure { lo := l2Base, hi := l2Base + l2Bytes, isWrite := false, role := roleL2, readEnd := l2Base + exactReadBytes }
  else
    let wRowA ← requireDecodedWrite writes rowAAddr rowAName
    let wRowB ← requireDecodedWrite writes rowBAddr rowBName
    if let some minAH := minAntiHang? then
      if gotChs < minAH then
        throw s!"{prefixMsg}: anti-hang / 64B DMA line floor violation: {chsName} ({gotChs}) < {minAH}"
    if gotChs != expStgChs then
      throw s!"{prefixMsg}: {chsName} ({gotChs}) != expected {expStgChs} {stgChsDetail}"
    if gotRow < expRowB || (gotRow - expRowB) % 16 != 0 then
      throw s!"{prefixMsg}: {rowName} ({gotRow}) incompatible with {expRowB} + 16*srcSkew"
    if wRowA.value.toNat != expRowA || wRowB.value.toNat != expRowB then
      throw s!"{prefixMsg}: {rowAName}/{rowBName} ({wRowA.value}, {wRowB.value}) != ({expRowA}, {expRowB})"
    let rawBytes := stageRows * gotRow
    let stgBytes := if alignStage64 then alignUp rawBytes vDmaLineBytes else rawBytes
    pure { lo := l2Base, hi := l2Base + stgBytes, isWrite := true, role := roleStg }

/-- Verify L2-resident or DMA-staged L2 geometry for `src1`. -/
private def vVerifySrc1L2Port
    (writes : Array DecodedWrite)
    (isL2 exactL2 alignStage64 : Bool)
    (c h w expStgChs expRowA expRowB stageRows : Nat)
    (l2Reason prefixMsg : String)
    (minAntiHang? : Option Nat := none)
    (stgChsDetail : String := "(64B DMA line floor)") :
    Except String VerifiedL2Access :=
  vVerifySrcL2Port writes isL2 exactL2 alignStage64 c h w expStgChs expRowA expRowB stageRows
    regSrc1Base regSrc1ChanStride regSrc1RowStride regSrc1RowBytesA regSrc1RowBytesB
    "src1Base" "src1ChanStride" "src1RowStride" "src1RowBytesA" "src1RowBytesB"
    l2Reason prefixMsg .src1L2 .src1Stage minAntiHang? stgChsDetail

/-- Verify L2-resident or DMA-staged L2 geometry for `src2`. -/
private def vVerifySrc2L2Port
    (writes : Array DecodedWrite)
    (isL2 exactL2 alignStage64 : Bool)
    (c h w expStgChs expRowA expRowB stageRows : Nat)
    (l2Reason prefixMsg : String)
    (minAntiHang? : Option Nat := none)
    (stgChsDetail : String := "(64B DMA line floor)") :
    Except String VerifiedL2Access :=
  vVerifySrcL2Port writes isL2 exactL2 alignStage64 c h w expStgChs expRowA expRowB stageRows
    regSrc2Base regSrc2ChanStride regSrc2RowStride regSrc2RowBytesA regSrc2RowBytesB
    "src2Base" "src2ChanStride" "src2RowStride" "src2RowBytesA" "src2RowBytesB"
    l2Reason prefixMsg .src2L2 .src2Stage minAntiHang? stgChsDetail

/-- Verify L2-resident or DMA-staged (direct / non-direct) L2 geometry for `res`,
    returning its `VerifiedL2Access`. -/
def vVerifyResL2Port
    (writes : Array DecodedWrite)
    (resIsL2 direct expDirect exactDirect exactL2 alignStage64 : Bool)
    (cL2 hL2 wL2 cStg expStgChs directBytes stageRows : Nat)
    (l2Reason prefixMsg : String)
    (checkDirectFloor : Bool := false)
    (directLabel : String := "resCfg direct") :
    Except String VerifiedL2Access := do
  let wResBase ← requireDecodedWrite writes regResBase "resBase"
  let resBase := wResBase.value.toNat
  if resIsL2 then
    vCheckOmitted writes #[
      (regResRowBytesA, "resRowBytesA"), (regResRowBytesB, "resRowBytesB")
    ] l2Reason prefixMsg
    let wResChs ← requireDecodedWrite writes regResChanStride "resChanStride"
    let wResRow ← requireDecodedWrite writes regResRowStride "resRowStride"
    let gotChs := wResChs.value.toNat
    let gotRow := wResRow.value.toNat
    if exactL2 then
      let (expChs, expRow, l2Bytes) := vL2ResidentGeometry cL2 hL2 wL2
      if gotChs != expChs then
        throw s!"{prefixMsg}: L2 resChanStride {gotChs} != expected {expChs}"
      if gotRow != expRow then
        throw s!"{prefixMsg}: L2 resRowStride {gotRow} != expected {expRow}"
      pure { lo := resBase, hi := resBase + l2Bytes, isWrite := true, role := .resL2 }
    else
      let minChs := 2 * alignUp wL2 8
      if gotChs < minChs || gotChs % 16 != 0 then
        throw s!"{prefixMsg}: L2 resChanStride {gotChs} invalid (must be >= {minChs} and multiple of 16)"
      let minRow := cL2 * gotChs
      if gotRow < minRow || gotRow % 16 != 0 then
        throw s!"{prefixMsg}: L2 resRowStride {gotRow} invalid (must be >= {minRow} and multiple of 16)"
      let l2Bytes := alignUp (hL2 * gotRow) vDmaLineBytes
      pure { lo := resBase, hi := resBase + l2Bytes, isWrite := true, role := .resL2 }
  else
    let badDirect := if exactDirect then direct != expDirect else direct && !expDirect
    if badDirect then
      throw s!"{prefixMsg}: {directLabel}={direct} disagrees with expected direct={expDirect}"
    if direct then
      vCheckOmitted writes #[
        (regResChanStride, "resChanStride"), (regResRowStride, "resRowStride"),
        (regResRowBytesA, "resRowBytesA"), (regResRowBytesB, "resRowBytesB")
      ] "direct mode" prefixMsg
      pure { lo := resBase, hi := resBase + directBytes, isWrite := true, role := .resStage }
    else
      let wResChs ← requireDecodedWrite writes regResChanStride "resChanStride"
      let wResRow ← requireDecodedWrite writes regResRowStride "resRowStride"
      let wResRowA ← requireDecodedWrite writes regResRowBytesA "resRowBytesA"
      let wResRowB ← requireDecodedWrite writes regResRowBytesB "resRowBytesB"
      let gotChs := wResChs.value.toNat
      if checkDirectFloor && gotChs < expStgChs then
        throw s!"{prefixMsg}: 64B DMA line floor violation: staged resChanStride ({gotChs}) < {expStgChs}"
      if gotChs != expStgChs then
        throw s!"{prefixMsg}: staged resChanStride {gotChs} != expected {expStgChs}"
      let minResRow := cStg * expStgChs
      let resRow := wResRow.value.toNat
      if resRow < minResRow || (resRow - minResRow) % 16 != 0 then
        throw s!"{prefixMsg}: staged resRowStride {resRow} incompatible with C*dchs={minResRow} + 16*resSkew"
      if wResRowA.value.toNat != minResRow || wResRowB.value.toNat != minResRow then
        throw s!"{prefixMsg}: staged resRowBytesA/B ({wResRowA.value}, {wResRowB.value}) != {minResRow}"
      let rawBytes := stageRows * resRow
      let stgBytes := if alignStage64 then alignUp rawBytes vDmaLineBytes else rawBytes
      pure { lo := resBase, hi := resBase + stgBytes, isWrite := true, role := .resStage }

/-- Verify an L2-resident `neMatmul` port (`src1` or `res`), where `ChanStride` is required iff
    `c > 1` and `RowStride` is optional, returning its `VerifiedL2Access`. -/
def vVerifyNeMatmulL2Resident
    (writes : Array DecodedWrite) (b c n : Nat)
    (baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat)
    (baseName chsName rowName rowAName rowBName dimName l2Reason prefixMsg : String)
    (isWrite : Bool) (role : L2AccessRole) : Except String VerifiedL2Access := do
  let wBase ← requireDecodedWrite writes baseAddr baseName
  let l2Base := wBase.value.toNat
  let expChs := 2 * alignUp n 8
  let expBatch := c * expChs
  let l2Bytes := alignUp (b * expBatch) vDmaLineBytes
  if let some wChs := findDecodedWrite writes chsAddr then
    if wChs.value.toNat != expChs then
      throw s!"{prefixMsg}: neMatmul L2 {chsName} {wChs.value} != expected {expChs}"
  else if c > 1 then
    throw s!"{prefixMsg}: neMatmul L2 missing {chsName} for {dimName}={c} > 1"
  if let some wRow := findDecodedWrite writes rowAddr then
    if wRow.value.toNat != expBatch then
      throw s!"{prefixMsg}: neMatmul L2 {rowName} {wRow.value} != expected {expBatch}"
  vCheckOmitted writes #[(rowAAddr, rowAName), (rowBAddr, rowBName)] l2Reason prefixMsg
  pure { lo := l2Base, hi := l2Base + l2Bytes, isWrite := isWrite, role := role }

/-- If `src1DmaTarget?` is `some (_, tgt, off)`, verify 3D `src1` DMA and update `(dramAccs, sync)`. -/
def vAppendSrc1Dma3D
    (info : HwxInfo) (writes : Array DecodedWrite)
    (src1DmaTarget? : Option (UInt8 × BarTarget × Nat))
    (c h w taskId : Nat) (isFirst : Bool) (prefixMsg : String)
    (dramAccs : Array VerifiedDramAccess) (sync : TaskSyncInfo) :
    Except String (Array VerifiedDramAccess × TaskSyncInfo) := do
  if let some (_, tgt, off) := src1DmaTarget? then
    let (dk, dd, acc) ← vVerifySrcDma3D info writes tgt c h w off
      regSrc1Dep regSrc1DmaCfg regSrc1Fmt regSrc1DmaRowStride regSrc1DmaPlaneStride
      "src1Dep" "src1DmaCfg" "src1Fmt" "src1DmaRowStride" "src1DmaPlaneStride"
      .src1Dma taskId isFirst prefixMsg
    pure (dramAccs.push acc, { sync with src1DepKind := dk, src1DepDist := dd })
  else
    pure (dramAccs, sync)

/-- If `src2DmaTarget?` is `some (_, tgt, off)`, verify 3D `src2` DMA and update `(dramAccs, sync)`. -/
def vAppendSrc2Dma3D
    (info : HwxInfo) (writes : Array DecodedWrite)
    (src2DmaTarget? : Option (UInt8 × BarTarget × Nat))
    (c h w taskId : Nat) (isFirst : Bool) (prefixMsg : String)
    (dramAccs : Array VerifiedDramAccess) (sync : TaskSyncInfo) :
    Except String (Array VerifiedDramAccess × TaskSyncInfo) := do
  if let some (_, tgt, off) := src2DmaTarget? then
    let (dk, dd, acc) ← vVerifySrcDma3D info writes tgt c h w off
      regSrc2Dep regSrc2DmaCfg regSrc2Fmt regSrc2DmaRowStride regSrc2DmaPlaneStride
      "src2Dep" "src2DmaCfg" "src2Fmt" "src2DmaRowStride" "src2DmaPlaneStride"
      .src2Dma taskId isFirst prefixMsg
    pure (dramAccs.push acc, { sync with src2DepKind := dk, src2DepDist := dd })
  else
    pure (dramAccs, sync)

/-- If `resDmaTarget?` is `some (_, tgt, off)`, verify 3D `res` DMA and push its `VerifiedDramAccess`. -/
def vAppendResDma3D
    (info : HwxInfo) (writes : Array DecodedWrite)
    (resDmaTarget? : Option (UInt8 × BarTarget × Nat))
    (c h w taskId : Nat) (direct : Bool) (prefixMsg : String)
    (dramAccs : Array VerifiedDramAccess) :
    Except String (Array VerifiedDramAccess) := do
  if let some (_, tgt, off) := resDmaTarget? then
    let acc ← vVerifyResDma3D info writes tgt c h w off taskId direct prefixMsg
    pure (dramAccs.push acc)
  else
    pure dramAccs

/-- Verify an extent-gated axis stride register: when `ext > 1`, require `addr` with value
    `>= minVal` and aligned to `align`; when `ext <= 1`, require `addr` to be omitted and return `0`. -/
def vCheckExtentAxisStride
    (writes : Array DecodedWrite) (ext minVal align addr : Nat)
    (nm omitReason prefixMsg : String) : Except String Nat := do
  if ext > 1 then
    let wr ← requireDecodedWrite writes addr nm
    let sv := wr.value.toNat
    if sv < minVal || sv % align != 0 then
      throw s!"{prefixMsg}: {nm} ({sv}) must be >= {minVal} and {align}-byte aligned"
    pure sv
  else
    vCheckOmitted writes #[(addr, nm)] omitReason prefixMsg
    pure 0

/-- Verify a 64B-aligned `neView` DMA stride register (required and `> 0` when `dim > 1`, optional `0` otherwise). -/
def vCheckNeViewDmaStride
    (writes : Array DecodedWrite) (dim addr : Nat) (nm dirLbl prefixMsg : String) :
    Except String Nat := do
  match findDecodedWrite writes addr with
  | some wr =>
    let sv := wr.value.toNat
    if sv % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: {dirLbl} {nm} ({sv}) is not {vDmaLineBytes}-byte aligned"
    if dim > 1 && sv == 0 then
      throw s!"{prefixMsg}: {dirLbl} {nm} must be > 0 for dim={dim} > 1"
    pure sv
  | none =>
    if dim > 1 then
      throw s!"{prefixMsg}: {dirLbl} missing required stride {nm} ({toHex addr}) for dim={dim} > 1"
    pure 0

/-- Verify `neMatmul` DMA strides and bounds (`rowStride`, `planeStride`, `nStride`) for shape
    `(b, outerDim, 1, n)`, returning `(planeSt, nSt, ext)`. -/
def vVerifyNeMatmulDmaStrides
    (writes : Array DecodedWrite) (b outerDim n off cap nAlign : Nat)
    (rowAddr planeAddr nAddr : Nat)
    (rowName planeName nName outerName dirLbl lbl prefixMsg : String) :
    Except String (Nat × Nat × Nat) := do
  if off % vDmaLineBytes != 0 then
    throw s!"{prefixMsg}: neMatmul {dirLbl} {lbl} base offset {toHex off} is not {vDmaLineBytes}-byte aligned"
  let rowBN := alignUp (2 * n) vDmaLineBytes
  if let some wr := findDecodedWrite writes rowAddr then
    if wr.value.toNat < 2 * n || wr.value.toNat % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: neMatmul {rowName} ({wr.value}) invalid for W={n}"
  let planeSt ← match findDecodedWrite writes planeAddr with
    | some wp =>
      let ps := wp.value.toNat
      if ps < rowBN || ps % vDmaLineBytes != 0 then
        throw s!"{prefixMsg}: neMatmul {planeName} ({ps}) must be >= {rowBN} and 64B-aligned"
      pure ps
    | none =>
      if outerDim > 1 then
        throw s!"{prefixMsg}: neMatmul missing {planeName} for {outerName}={outerDim} > 1"
      pure rowBN
  let nSt ← match findDecodedWrite writes nAddr with
    | some wn =>
      let ns := wn.value.toNat
      if ns < outerDim * planeSt || ns % nAlign != 0 then
        throw s!"{prefixMsg}: neMatmul {nName} ({ns}) must be >= {outerName}*planeStride ({outerDim * planeSt}) and a multiple of {nAlign}"
      pure ns
    | none =>
      if b > 1 then
        throw s!"{prefixMsg}: neMatmul missing {nName} for B={b} > 1"
      pure (outerDim * planeSt)
  let ext := (if b > 1 then (b - 1) * nSt else 0) + (outerDim - 1) * planeSt + rowBN
  if off + ext > cap then
    throw s!"{prefixMsg}: neMatmul {dirLbl} range [{toHex off}, {toHex (off + ext)}) exceeds {lbl} capacity {cap}"
  pure (planeSt, nSt, ext)

-- ============================================================================
-- Multi-Task NE Conv static safety verifier (S1-S4)
-- ============================================================================

/-- Independent static safety verifier for decoded NE conv tasks (`1x1` and `3x3`,
    dense and depthwise, stride 1 and 2) in both single-task and multi-task streams. -/
def verifyConvTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) (kernelBytes? : Option ByteArray := none) :
    Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex}"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  -- 1. Verify 9-word multi-task header
  let (taskId, ene, h7, _) ← vVerifyTaskHeader target task taskCount false false false prefixMsg
  let logNE := ene - 1

  -- 2. Reject duplicate register writes
  vCheckNoDuplicateWrites task.writes prefixMsg

  -- 3. Decode common shape & control registers
  let dims ← vDecodeCommonDims task.writes
  let (winReg, hinReg, cin, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)
  let cfg ← vDecodeConvCfg task.writes
  let (kw, kh, sx, sy, pl, pt, hx, vy) :=
    (cfg.kw, cfg.kh, cfg.sx, cfg.sy, cfg.pl, cfg.pt, cfg.hx, cfg.vy)
  if (hx != 1 && hx != 2) || (vy != 1 && vy != 2) then
    throw s!"{prefixMsg}: convCfg hx={hx}, vy={vy} must each be 1 or 2"
  let phases := hx * vy
  let isPhaseConv := phases > 1
  let outH := hout * vy
  let outW := wout * hx
  if outH > 65535 || outW > 65535 then
    throw s!"{prefixMsg}: phase-conv output dims ({outH}x{outW}) exceed 65535"

  let neCtrl ← vDecodeNeCtrl target task.writes logNE 4 true none prefixMsg
  let (shMax, f, wide3x3Bit, ocg, fat, wu, stripW) :=
    (neCtrl.shMax, neCtrl.f, neCtrl.wide3x3, neCtrl.ocg, neCtrl.fat, neCtrl.wu, neCtrl.stripW)

  if cin == 0 || cout == 0 || hout == 0 || wout == 0 || hinReg == 0 || winReg == 0 then
    throw s!"{prefixMsg}: conv dimensions must all be >= 1"

  -- 4. Decode L2/DMA port modes (`src1Cfg`, `src2Cfg`, `resCfg`)
  let (src1Cfg, resIsL2, direct, resP) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "NE conv" prefixMsg

  -- 5. Resolve DMA endpoints (when DMA-backed) and determine full input dims `(fullH, fullW)`
  let mut dramAccs : Array VerifiedDramAccess := #[]
  let mut sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident src1" prefixMsg fun _ s => do
      let sfh := s.height.toNat
      let sfw := s.width.toNat
      if sfh == 0 || sfh > 65535 || sfw == 0 || sfw > 65535 then
        throw s!"{prefixMsg}: bound input surface dims ({sfh}x{sfw}) outside 1..65535"
      if (kw == 1 || (kw == 3 && sx == 1)) && hinReg > sfh then
        throw s!"{prefixMsg}: Hin={hinReg} exceeds bound input surface height {sfh}"
      if (kw == 1 || (kw == 3 && sx == 1)) && winReg > sfw then
        throw s!"{prefixMsg}: Win={winReg} exceeds bound input surface width {sfw}"
  let (fullH, fullW) := match src1DmaTarget? with
    | some (_, .surface s, _) =>
      (if kw == 1 || (kw == 3 && sx == 1) then hinReg else s.height.toNat,
       if kw == 1 || (kw == 3 && sx == 1) then winReg else s.width.toNat)
    | _ => (hinReg, winReg)

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident res" prefixMsg fun _ _ => pure ()

  -- 5b. Decode `0x4900` (`neCfg`) early so weight format rules govern geometry, bit 27, and chunk checks
  let wNeCfg ← requireDecodedWrite task.writes regNeCfg "neCfg"
  let wKind ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "wKind"
  let wWidth ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "wWidth"
  let neCfgSparse ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "sparse"
  let neCfgDynKern ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "dynKern"
  let hasZPBit ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "hasZP"
  let h17FlagBit ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "h17Flag"
  if !isLegalNeWeightFormat wKind wWidth.toNat then
    throw s!"{prefixMsg}: illegal weight format in neCfg (wKind={wKind}, wWidth={wWidth})"
  if neCfgDynKern != 0 then
    throw s!"{prefixMsg}: neCfg dynKern={neCfgDynKern} must be 0 for static conv task"
  let isFp16 := wKind == wKindFp16
  let isPal := wKind == wKindPal
  let isInt := isIntegerWeightKind wKind
  let hasZeroPoint := hasZPBit == 1
  if !isFp16 && neCfgSparse != 0 then
    throw s!"{prefixMsg}: neCfg sparse=1 is forbidden for quantized weights (wKind={wKind})"
  if (isFp16 || isPal) && hasZeroPoint then
    throw s!"{prefixMsg}: neCfg hasZeroPoint=1 is forbidden for fp16 and palette weights (wKind={wKind})"
  match target with
  | .h16 =>
    if h17FlagBit != 0 then
      throw s!"{prefixMsg}: H16 neCfg bit 28 (h17Flag) must be 0, got {h17FlagBit}"
  | .h17 =>
    if isFp16 then
      if h17FlagBit != 1 then
        throw s!"{prefixMsg}: H17 fp16 neCfg bit 28 (h17Flag) must be 1, got {h17FlagBit}"
    else
      let expH17 : UInt32 := if neCfgSparse == 0 && !hasZeroPoint then 1 else 0
      if h17FlagBit != expH17 then
        throw s!"{prefixMsg}: H17 quantized neCfg bit 28 (h17Flag={h17FlagBit}) != expected {expH17} (must be 0 when hasZeroPoint=1)"

  -- 6. Kernel-specific geometry, dwGroups, ocg/coverage safety, and wide3x3 / bit 27 precondition
  let wNeOpEarly ← requireDecodedWrite task.writes regNeOp "neOp"
  let edgePadBit ← decodeFieldChecked neOpQuantLayout wNeOpEarly.value "edgePad"
  let edgePad := edgePadBit == 1
  if kh == 0 || kh > 16 || kw == 0 || kw > 8 then
    throw s!"{prefixMsg}: unsupported conv kernel size kh={kh}, kw={kw} (expected 1..16 x 1..8)"
  if (sx != 1 && sx != 2) || (sy != 1 && sy != 2) then
    throw s!"{prefixMsg}: convCfg strides sx={sx}, sy={sy} must be 1 or 2"
  let is1x1S1 := kw == 1 && kh == 1 && sx == 1 && sy == 1
  let isDepthwise ←
    if is1x1S1 then
      if pl != 0 || pt != 0 then
        throw s!"{prefixMsg}: convCfg {toHex cfg.raw.toNat} is not a stride-1 1x1 convolution"
      if wout != winReg || hout != hinReg || winReg != fullW || hinReg != fullH then
        throw s!"{prefixMsg}: output/input spatial dims ({hout}x{wout}, {hinReg}x{winReg}) != input ({fullH}x{fullW}) for 1x1 conv"
      if wide3x3Bit != 0 then
        throw s!"{prefixMsg}: neCommon wide3x3={wide3x3Bit} must be 0 for 1x1 conv"
      if (findDecodedWrite task.writes regDwGroups).isSome then
        throw s!"{prefixMsg}: dwGroups (0x0030) must not be written for 1x1 conv"
      if ocg > 4 then
        throw s!"{prefixMsg}: ocg={ocg} exceeds maximum 4"
      let maxCout := target.profile.conv1x1MaxCout f ocg
      if cout > maxCout then
        throw s!"{prefixMsg}: 1x1 Cout={cout} exceeds {target.name} coverage {maxCout} (F={f}, ocg={ocg})"
      pure false
    else
      let (expWin, expHin) ← vVerifyConvGeometry fullH fullW kh kw sy sx hout wout pt pl edgePad
      let isDw ← match findDecodedWrite task.writes regDwGroups with
        | none => pure false
        | some wDw =>
          let perGroupIn ← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn"
          if perGroupIn != 1 then
            throw s!"{prefixMsg}: dwGroups perGroupIn={perGroupIn} must be 1"
          if cin != cout || cin <= 1 then
            throw s!"{prefixMsg}: dwGroups (0x0030) requires Cin == Cout > 1 (got Cin={cin}, Cout={cout})"
          pure true
      if winReg != expWin then
        throw s!"{prefixMsg}: Win={winReg} != expected {expWin} (W={fullW}, sx={sx})"
      if hinReg != expHin then
        throw s!"{prefixMsg}: Hin={hinReg} != expected {expHin} (H={fullH}, sy={sy})"
      if isDw then
        if ocg != 0 then
          throw s!"{prefixMsg}: dwGroups (0x0030) depthwise mode requires ocg=0, got ocg={ocg}"
      else
        let prof := target.profile
        let maxOcg := if sx == 1 && sy == 1 then prof.dense3x3Stride1MaxOcg else 4
        if ocg > maxOcg then
          throw s!"{prefixMsg}: {prof.name} dense {kh}x{kw} stride-({sy},{sx}) ocg={ocg} exceeds maximum {maxOcg}"
        let singleCap := (1 : Nat) <<< (f + ocg)
        let multiRoundOk := kh == 3 && kw == 3 && sx == 1 && sy == 1 && prof.dense3x3Stride1MultiRoundF4Ocg3 && f == 4 && ocg == 3
        if cout > singleCap && !multiRoundOk then
          throw s!"{prefixMsg}: {prof.name} dense {kh}x{kw} stride-({sy},{sx}) Cout={cout} exceeds coverage {singleCap} (F={f}, ocg={ocg})"
      pure isDw

  let effOcg := if isDepthwise then 0 else ocg
  vCheckNeDirectMultiRound resIsL2 direct f effOcg cout resP prefixMsg
  let isSparse := neCfgSparse == 1
  if isSparse && (sx == 1 && sy == 1) then
    throw s!"{prefixMsg}: sparse flag {neCfgSparse} is forbidden for stride (1,1) convolution"

  if isPhaseConv then
    if !isFp16 then
      throw s!"{prefixMsg}: phase-conv (hx={hx}, vy={vy}) requires fp16 weights"
    if isSparse then
      throw s!"{prefixMsg}: phase-conv (hx={hx}, vy={vy}) forbids sparse=1"
    if wide3x3Bit != 0 then
      throw s!"{prefixMsg}: phase-conv (hx={hx}, vy={vy}) forbids wide3x3=1"
    if !isDepthwise && cout > ((1 : Nat) <<< (f + effOcg)) then
      throw s!"{prefixMsg}: phase-conv dense Cout={cout} exceeds single-round coverage {(1 : Nat) <<< (f + effOcg)} (F={f}, ocg={effOcg})"
    if ((1 : Nat) <<< effOcg) * phases > 16 then
      throw s!"{prefixMsg}: phase-conv lanes (1 << {effOcg}) * {phases} exceeds hardware cap 16"

  if !isFp16 then
    if isDepthwise then
      throw s!"{prefixMsg}: quantized weights (wKind={wKind}) are only supported for dense convolutions"
    if isSparse || sx != 1 || sy != 1 then
      throw s!"{prefixMsg}: quantized weights (wKind={wKind}) are not supported for stride-2 sparse convolutions (got {kh}x{kw} s={sy}x{sx})"
    if !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) then
      throw s!"{prefixMsg}: quantized weights (wKind={wKind}) are only supported for stride-1 1x1 and 3x3 convolutions (got {kh}x{kw})"
    if (hasZeroPoint || isUnsignedWeightKind wKind) && wide3x3Bit != 0 then
      throw s!"{prefixMsg}: neCommon bit 27 must be 0 when hasZeroPoint={hasZeroPoint} or unsigned weight kind (wKind={wKind})"
  if wide3x3Bit == 1 then
    if kh != 3 || kw != 3 then
      throw s!"{prefixMsg}: neCommon wide3x3=1 is only legal for 3x3 conv (got {kh}x{kw})"
    if !target.profile.supportsWide3x3 then
      throw s!"{prefixMsg}: neCommon wide3x3=1 is illegal on {target.name}"
    if isDepthwise then
      throw s!"{prefixMsg}: neCommon wide3x3=1 is illegal for depthwise 3x3 conv"
    if sx != 1 || sy != 1 then
      throw s!"{prefixMsg}: neCommon wide3x3=1 is illegal for stride-({sy},{sx}) 3x3 conv"
    let rep := ((1 : Nat) <<< logNE) >>> f
    let mbs := vMaxBlockSlots isDepthwise cin cout f effOcg
    if mbs > 32768 * rep then
      throw s!"{prefixMsg}: neCommon wide3x3=1 illegal because maxBlockSlots={mbs} > 32768*rep={32768 * rep}"

  if th == 0 || th > hout then
    throw s!"{prefixMsg}: tileHeight={th} outside 1..{hout}"

  -- 7. Verify L2 source & result geometry (L2-resident vs DMA-staged)
  let expectedChs := vChs kh kw sx sy winReg pl stripW
  let minSrcRow := cin * expectedChs
  let inRows := vInRows kh kw fullH sy sx pt hout th
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
    cin hinReg winReg expectedChs minSrcRow minSrcRow inRows "L2-resident src1" prefixMsg
    (stgChsDetail := "(srcPx, 64B DMA line floor)")
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vIsDirect target fat shMax outW) false false false
    cout outH outW cout (vDchs outW (stripW * hx)) (vNeDirectResBytes f fat wu effOcg * phases) (th * vy)
    "L2-resident res" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 8. Verify NE block, neOp, neScale, sparse consistency across 0x4900 and 0x5500, edgePad/cmpFlags coupling, and scalarBias/biasShift rules
  vVerifyKernelStageMulti task.writes taskId isLast true isSparse prefixMsg

  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  let biasInKernelBit ← decodeFieldChecked neOpQuantLayout wNeOp.value "biasInKernel"
  let unscaledBits ← decodeFieldChecked neOpQuantLayout wNeOp.value "unscaled"
  let perLaneScaleBit ← decodeFieldChecked neOpQuantLayout wNeOp.value "perLaneScale"
  let reluBit ← decodeFieldChecked neOpQuantLayout wNeOp.value "relu"
  let lutBit ← decodeFieldChecked neOpQuantLayout wNeOp.value "lut"
  let base20Bit ← decodeFieldChecked neOpQuantLayout wNeOp.value "base20"
  if base20Bit != 1 then
    throw s!"{prefixMsg}: neOp base20 (bit 20) must be 1 ({toHex wNeOp.value.toNat})"
  if reluBit == 1 && lutBit == 1 then
    throw s!"{prefixMsg}: neOp cannot enable both relu (bit 16) and lut (bit 17)"
  let biasInKernel := biasInKernelBit == 1
  let perLaneScale := perLaneScaleBit == 1
  let hasLut := lutBit == 1
  if edgePad then
    if !isFp16 then
      throw s!"{prefixMsg}: edgePad (neOp bit 18) requires fp16 weights"
    if isSparse then
      throw s!"{prefixMsg}: edgePad (neOp bit 18) requires sparse=0"
    if wide3x3Bit != 0 then
      throw s!"{prefixMsg}: edgePad (neOp bit 18) forbids wide3x3=1"
    let wCmp ← requireDecodedWrite task.writes regCmpFlags "cmpFlags"
    if wCmp.value != cmpFlagsEdgePad then
      throw s!"{prefixMsg}: edgePad requires cmpFlags (0x4100) = {cmpFlagsEdgePad}, got {toHex wCmp.value.toNat}"
  else
    if (findDecodedWrite task.writes regCmpFlags).isSome then
      throw s!"{prefixMsg}: cmpFlags (0x4100) must be omitted when edgePad=0"
  if isFp16 || isPal then
    if perLaneScale then
      throw s!"{prefixMsg}: neOp perLaneScale (bit 14) must be 0 for fp16 and palette weights"
    if unscaledBits != neOpUnscaledBits then
      throw s!"{prefixMsg}: neOp unscaledBits ({toHex unscaledBits.toNat}) must be 0xf (0x3c00) for fp16 and palette weights"
  else
    if unscaledBits != 0 then
      throw s!"{prefixMsg}: neOp unscaledBits ({toHex unscaledBits.toNat}) must be 0 for scaled integer weights (wKind={wKind})"
  if !isFp16 && cout == 1 && perLaneScale then
    throw s!"{prefixMsg}: Cout=1 requires perLaneScale=0 for quantized weights"

  let scalarBiasMode := isFp16 && !isDepthwise && cout == 1 && (!isPhaseConv || !biasInKernel)
  if isFp16 then
    if scalarBiasMode then
      let wScalarBias ← requireDecodedWrite task.writes regScalarBias "scalarBias"
      let sbVal ← decodeFieldChecked scalarBiasLayout wScalarBias.value "val"
      if biasInKernel then
        throw s!"{prefixMsg}: dense Cout=1 uses scalarBias (0x490c) and must have biasInKernel=0"
      if (sbVal.toUInt16 &&& 0x7c00) == 0x7c00 then
        throw s!"{prefixMsg}: scalarBias ({toHex sbVal.toNat}) must be finite fp16"
    else
      if (findDecodedWrite task.writes regScalarBias).isSome then
        throw s!"{prefixMsg}: scalarBias (0x490c) must only be written when effMode == dense && Cout == 1 (and biasInKernel=0)"
  else
    -- Palette or scaled integer format: require explicit 0x490c (val=0) to prevent carry-over across tasks
    let wScalarBias ← requireDecodedWrite task.writes regScalarBias "scalarBias"
    let sbVal ← decodeFieldChecked scalarBiasExtLayout wScalarBias.value "val"
    let sbShift ← decodeFieldChecked scalarBiasExtLayout wScalarBias.value "biasShift"
    if isPal then
      if sbShift != 0 then
        throw s!"{prefixMsg}: scalarBias biasShift ({sbShift}) must be 0 for palette weights"
    else
      if sbShift.toNat > maxQuantBiasShift then
        throw s!"{prefixMsg}: scalarBias biasShift ({sbShift}) exceeds maximum {maxQuantBiasShift}"
      if !biasInKernel && sbShift != 0 then
        throw s!"{prefixMsg}: scalarBias biasShift ({sbShift}) must be 0 when biasInKernel=0"
    if sbVal != 0 then
      let wLabel := if isPal then "palette" else "quantized"
      throw s!"{prefixMsg}: scalarBias low 16 bits ({toHex sbVal.toNat}) must be 0 for {wLabel} weights"

  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  let neScaleVal ← decodeFieldChecked neScaleExtLayout wNeScale.value "val"
  let neScalePexp ← decodeFieldChecked neScaleExtLayout wNeScale.value "pexp"
  if isFp16 || isPal then
    let wSuffix := if isPal then " for palette weights" else ""
    if neScalePexp != 0 then
      throw s!"{prefixMsg}: neScale pexp ({neScalePexp}) must be 0{if isPal then " for palette weights" else " for fp16 weights"}"
    if !hasLut then
      if neScaleVal != fp16OneBits then
        throw s!"{prefixMsg}: neScale {toHex neScaleVal.toNat} != expected fp16 1.0 ({toHex fp16OneBits.toNat}){wSuffix}"
    else
      if !vNeIsFiniteNorm neScaleVal.toUInt16 then
        throw s!"{prefixMsg}: neScale {toHex neScaleVal.toNat} must be finite normalized fp16{wSuffix} with fused LUT"
  else if isInt then
    if neScalePexp.toNat > maxQuantScalePexp then
      throw s!"{prefixMsg}: neScale pexp ({neScalePexp}) exceeds maximum {maxQuantScalePexp}"
    if perLaneScale then
      if neScaleVal != 0 then
        throw s!"{prefixMsg}: neScale low 16 bits ({toHex neScaleVal.toNat}) must be 0 when perLaneScale=1"
    else
      let h := neScaleVal.toUInt16
      let isFinPos := (h &&& 0x7c00) != 0x7c00 && (h &&& 0x8000) == 0 && h != 0
      if !isFinPos then
        throw s!"{prefixMsg}: per-tensor neScale ({toHex h.toNat}) must be a finite positive fp16 value"

  -- 9. Verify kernel BaseLo/Hi, relocation, active & disabled chunk slots (S1 carry-over on taskId > 0)
  let (kSlot, kTarget, kernBaseOff, kLoPayloadOff) ←
    resolveBasePair info task.writes regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" prefixMsg
  let kSec ← match kTarget with
    | .kernel s => pure s
    | _ => throw s!"{prefixMsg}: kernelBase BAR slot {kSlot} does not reference __KERN_0"
  if !info.relocPatchOffsets.contains kLoPayloadOff.toUInt32 then
    throw s!"{prefixMsg}: missing Mach-O relocation targeting kernelBaseLo payload offset {toHex kLoPayloadOff}"
  if kernBaseOff % vDmaLineBytes != 0 then
    throw s!"{prefixMsg}: kernelBaseLo offset {toHex kernBaseOff} is not {vDmaLineBytes}-byte aligned"

  let groups := (1 : Nat) <<< f
  let rep := ((1 : Nat) <<< logNE) >>> f
  if rep == 0 || groups * rep > 16 then
    throw s!"{prefixMsg}: invalid chunk replication geometry groups={groups}, rep={rep}"

  let mut expectedSlotMap : Array (Option (Array (Nat × Nat))) := Array.replicate 16 none
  for g in [:groups] do
    let blocks := vGroupBlocks isDepthwise cout f effOcg g
    if !blocks.isEmpty then
      if target.profile.replicateKernelChunkSlots then
        for j in [:rep] do
          let s := g * rep + j
          if s >= 16 then
            throw s!"{prefixMsg}: expected chunk slot {s} exceeds 0..15"
          expectedSlotMap := expectedSlotMap.set! s (some blocks)
      else
        let s := g * rep
        if s >= 16 then
          throw s!"{prefixMsg}: expected chunk slot {s} exceeds 0..15"
        expectedSlotMap := expectedSlotMap.set! s (some blocks)

  let cinW := if isDepthwise then 1 else cin
  let taps := kh * kw
  let phaseTaps := alignUp kh sy * alignUp kw sx
  let mut activeChunks := 0
  let mut primarySlots : Array (Option (Nat × Nat)) := Array.replicate 16 none
  let mut firstLutStart? : Option (Nat × Nat) := none

  for s in [:16] do
    let slotW? := findDecodedWrite task.writes (regChunkSlot s)
    let offW? := findDecodedWrite task.writes (regChunkOffset s)
    let sizeW? := findDecodedWrite task.writes (regChunkSize s)
    let expBlocks? := if h : s < expectedSlotMap.size then expectedSlotMap[s] else none

    let slotEnabled ← match slotW? with
      | none =>
        if !isFirst then
          throw s!"{prefixMsg}: NE conv taskId > 0 must explicitly write chunk slot {s} ({toHex (regChunkSlot s)}) to prevent carry-over"
        pure false
      | some sw =>
        let en ← decodeFieldChecked chunkSlotLayout sw.value "enable"
        let on20 ← decodeFieldChecked chunkSlotLayout sw.value "on20"
        let slotTask ← decodeFieldChecked chunkSlotLayout sw.value "task"
        if on20 != 1 then
          throw s!"{prefixMsg}: chunk slot {s} missing on20=1 control bit"
        if slotTask.toNat != taskId then
          throw s!"{prefixMsg}: chunk slot {s} task={slotTask} != header taskId={taskId}"
        pure (en == 1)

    if sizeW?.isSome && !slotEnabled then
      throw s!"{prefixMsg}: chunk slot {s} writes size ({toHex (regChunkSize s)}) without enable bit 0 in {toHex (regChunkSlot s)}"
    if slotEnabled then
      let some ow := offW?
        | throw s!"{prefixMsg}: enabled chunk slot {s} missing offset register {toHex (regChunkOffset s)}"
      let some szw := sizeW?
        | throw s!"{prefixMsg}: enabled chunk slot {s} missing size register {toHex (regChunkSize s)}"
      let some blocks := expBlocks?
        | throw s!"{prefixMsg}: spurious chunk slot {s} enabled (not in expected active slot set)"
      let cOff := ow.value.toNat
      let cSz := szw.value.toNat
      if cOff % vDmaLineBytes != 0 then
        throw s!"{prefixMsg}: chunk slot {s} offset {toHex cOff} is not {vDmaLineBytes}-byte aligned"
      if cSz == 0 || cSz % vDmaLineBytes != 0 then
        throw s!"{prefixMsg}: chunk slot {s} size {cSz} must be a positive multiple of {vDmaLineBytes}"
      if cSz > vMaxKernelChunkBytes then
        throw s!"{prefixMsg}: chunk slot {s} size {cSz}B exceeds maximum {vMaxKernelChunkBytes}B (64 KiB)"
      if kernBaseOff + cOff + cSz > kSec.size.toNat then
        throw s!"{prefixMsg}: chunk slot {s} range [{kernBaseOff + cOff}, {kernBaseOff + cOff + cSz}) exceeds kernel size {kSec.size}"

      if !isFp16 then
        let lutOverhead := if hasLut then vLutBytes else 0
        let unpaddedBytes := blocks.foldl
          (fun acc (_, n) => acc + quantBlockBytes wWidth.toNat cinW taps perLaneScale biasInKernel hasZeroPoint n)
          (lutOverhead + quantTableBytes wKind wWidth.toNat)
        let expBytes := alignUp unpaddedBytes vDmaLineBytes
        if cSz != expBytes then
          throw s!"{prefixMsg}: chunk slot {s} quantized size {cSz}B != expected {expBytes}B"
        if let some kBytes := kernelBytes? then
          if hasLut then
            vVerifyLutBytes kBytes (kernBaseOff + cOff) s!"{prefixMsg} chunk slot {s} fused LUT"
          vVerifyQuantChunkBytes kBytes (kernBaseOff + cOff + lutOverhead) (cSz - lutOverhead)
            (unpaddedBytes - lutOverhead) wKind wWidth.toNat
            cinW taps perLaneScale biasInKernel hasZeroPoint blocks
            s!"{prefixMsg} chunk slot {s}"
      else
        let lutOverhead := if hasLut then vLutBytes else 0
        if hasLut && cSz < vLutBytes then
          throw s!"{prefixMsg}: chunk slot {s} size {cSz}B < {vLutBytes}B required for fused LUT"
        if hasLut then
          if let some kBytes := kernelBytes? then
            vVerifyLutBytes kBytes (kernBaseOff + cOff) s!"{prefixMsg} chunk slot {s} fused LUT"

        let groupOuts := vGroupOuts blocks
        if !isSparse then
          let minBytes := alignUp (lutOverhead + 2 * groupOuts * phases * (cinW * phaseTaps + (if biasInKernel then 1 else 0))) vDmaLineBytes
          if cSz != minBytes then
            throw s!"{prefixMsg}: chunk slot {s} size {cSz}B != expected exact {minBytes}B (minimum required) for dense kernel"
        else
          let minBytes := alignUp (lutOverhead + 2 * (if biasInKernel then groupOuts else 0) + 3 * blocks.size) vDmaLineBytes
          if cSz < minBytes then
            throw s!"{prefixMsg}: chunk slot {s} size {cSz}B < minimum required {minBytes}B for sparse kernel"
          if let some kBytes := kernelBytes? then
            vVerifySparseChunkBytes kBytes (kernBaseOff + cOff + lutOverhead) (kernBaseOff + cOff + cSz)
              cinW phaseTaps blocks biasInKernel s!"{prefixMsg} chunk slot {s}"

      if hasLut then
        if let some kBytes := kernelBytes? then
          let lutStart := kernBaseOff + cOff
          match firstLutStart? with
          | none =>
            firstLutStart? := some (s, lutStart)
          | some (s0, lutStart0) =>
            if lutStart != lutStart0 then
              if lutStart + vLutBytes > kBytes.size || lutStart0 + vLutBytes > kBytes.size then
                throw s!"{prefixMsg}: chunk slot {s} fused LUT exceeds kernel byte buffer size {kBytes.size}"
              for k in [:vLutBytes] do
                if kBytes[lutStart + k]! != kBytes[lutStart0 + k]! then
                  throw s!"{prefixMsg}: chunk slot {s} fused LUT differs from chunk slot {s0} at byte offset +{k}"

      if target.profile.replicateKernelChunkSlots && rep > 1 then
        let g := s / rep
        if s % rep == 0 then
          primarySlots := primarySlots.set! g (some (cOff, cSz))
        else
          let some (cOff0, cSz0) := primarySlots.getD g none
            | throw s!"{prefixMsg}: replicated chunk slot {s} missing primary slot {g * rep}"
          if cSz != cSz0 then
            throw s!"{prefixMsg}: replicated chunk slot {s} size {cSz}B != primary slot {g * rep} size {cSz0}B"
          if cOff != cOff0 then
            if let some kBytes := kernelBytes? then
              if kernBaseOff + cOff + cSz > kBytes.size || kernBaseOff + cOff0 + cSz0 > kBytes.size then
                throw s!"{prefixMsg}: replicated chunk slot {s} exceeds kernel byte buffer size {kBytes.size}"
              for k in [:cSz] do
                if kBytes[kernBaseOff + cOff + k]! != kBytes[kernBaseOff + cOff0 + k]! then
                  throw s!"{prefixMsg}: replicated chunk slot {s} bytes differ from primary slot {g * rep} at offset +{k}"

      dramAccs := dramAccs.push {
        resource := .kernel
        lo := kernBaseOff + cOff
        hi := kernBaseOff + cOff + cSz
        isWrite := false
        port := .kernel
      }
      activeChunks := activeChunks + 1
    else
      if offW?.isSome then
        throw s!"{prefixMsg}: chunk slot {s} writes offset without enable bit 0 in {toHex (regChunkSlot s)}"
      if expBlocks?.isSome then
        throw s!"{prefixMsg}: missing required active chunk slot {s}"

  if activeChunks == 0 then
    throw s!"{prefixMsg}: no active kernel chunk slots enabled"

  -- 10. Verify DMA deps, formats, and bounds for DMA-backed src1 / res
  (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? cin fullH fullW taskId isFirst prefixMsg dramAccs sync
  dramAccs ← vAppendResDma3D info task.writes resDmaTarget? cout outH outW taskId direct prefixMsg dramAccs

  -- 11. Output stage block (only on final task)
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  -- 12. Strict mode-conditional register allowlist
  vCheckSingleBatchN task.writes prefixMsg
  let chunkRegs : Array Nat := Id.run do
    let mut r : Array Nat := #[]
    for s in [:16] do
      if h : s < expectedSlotMap.size then
        if expectedSlotMap[s].isSome then
          r := r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]
        else if !isFirst || (findDecodedWrite task.writes (regChunkSlot s)).isSome then
          r := r.push (regChunkSlot s)
    pure r
  let allowedConvRegs : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regConvCfg, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase,
      regNeCfg, regNeOp, regNeScale,
      regKernelStage, regKernelBaseLo, regKernelBaseHi
    ] ++
    vStdPortAllowedRegs isFirst isLast src1Cfg.isL2 resIsL2 direct ++
    (if isDepthwise then #[regDwGroups] else #[]) ++
    (if scalarBiasMode || !isFp16 then #[regScalarBias] else #[]) ++
    (if edgePad then #[regCmpFlags] else #[]) ++
    chunkRegs
  let barAllowed : Array Nat :=
    #[regKernelBaseLo, regKernelBaseHi] ++ vPortBarAllowed src1Cfg.isL2 resIsL2
  let allowedRelocs : Array UInt32 := #[kLoPayloadOff.toUInt32]
  vCheckAllowedRegsAndBars info task.writes allowedConvRegs barAllowed allowedRelocs prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .neConv
    engine := .ne
    isNeCompute := true
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
    authorizedRelocs := allowedRelocs
  }

-- ============================================================================
-- Multi-Task Planar Engine (PE) static safety verifier (S1-S4, [DL])
-- ============================================================================

/-- Independent static safety verifier for decoded Planar Engine (PE) tasks (1-source and 2-source)
    in single-task or multi-task streams. Enforces `[DL]`, anti-hang channel strides, broadcast flags,
    L2-resident & DRAM-scratch bounds, and strict allowlists. -/
def verifyPeTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (PE)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  -- 1. Verify 9-word header with ene == 0
  let (taskId, _, h7, _) ← vVerifyTaskHeader target task taskCount true false false prefixMsg

  -- 2. Reject duplicate register writes
  vCheckNoDuplicateWrites task.writes prefixMsg

  -- 3. Common block & PE control registers
  vCheckOmitted task.writes #[
    (regConvCfg, "convCfg"), (regDwGroups, "dwGroups"), (regNeTile, "neTile")
  ] "PE task" prefixMsg

  vCheckSingleBatchN task.writes prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (outW, outH, outC, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)

  if outW == 0 || outH == 0 || outC == 0 || outC > 65535 then
    throw s!"{prefixMsg}: invalid PE dims (C={outC}, H={outH}, W={outW})"
  if wout != outW || hout != outH || cout != outC then
    throw s!"{prefixMsg}: Win/Hin/Cin ({outC}x{outH}x{outW}) != Wout/Hout/Cout ({cout}x{hout}x{wout})"

  let (peMode, k, m) ← vDecodePeCtrl task.writes #[peCommonOneSrcValue, peCommonTwoSrcValue] prefixMsg
  let twoSource := peMode == peCommonTwoSrcValue

  let maxK := if twoSource then 8 else 9
  if k < 4 || k > maxK then
    throw s!"{prefixMsg}: peTile k={k} out of range 4..{maxK}"
  if th == 0 || th > outH then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{outH}"
  let expM := min (maxK - k) (vCeilLog2 th)
  if m != expM then
    throw s!"{prefixMsg}: peTile m={m} != expected min({maxK - k}, ceilLog2({th}))={expM}"
  let stripW := (1 : Nat) <<< k

  -- 4. Decode port configs (`src1Cfg`, `src2Cfg`, `resCfg`)
  let wSrc1Cfg ← requireDecodedWrite task.writes regSrc1Cfg "src1Cfg"
  let src1Cfg ← vDecodeSrcPortCfg "src1Cfg" wSrc1Cfg.value isFirst hasPriorNe hasPriorPe prefixMsg
  let src2Cfg? : Option DecodedSrcPortCfg ←
    if twoSource then
      let wSrc2Cfg ← requireDecodedWrite task.writes regSrc2Cfg "src2Cfg"
      some <$> vDecodeSrcPortCfg "src2Cfg" wSrc2Cfg.value isFirst hasPriorNe hasPriorPe prefixMsg
    else
      vCheckUnusedSrc2Cfg task.writes isFirst "1-source PE" prefixMsg
      pure none

  let wResCfg ← requireDecodedWrite task.writes regResCfg "resCfg"
  let (resIsL2, direct, _) ← vDecodeResPortCfg wResCfg.value isFirst isLast prefixMsg

  -- 5. Decode broadcast flags & derive operand shapes `(s1C, s1H, s1W)` and `(s2C, s2H, s2W)`
  let (s1C, s1H, s1W, s2Dims?) ←
    if twoSource then
      let bcastWord : UInt32 := match findDecodedWrite task.writes regPeBcast with
        | some wb => wb.value
        | none => 0
      let b1W ← decodeFieldChecked peBcastLayout bcastWord "src1W"
      let b1H ← decodeFieldChecked peBcastLayout bcastWord "src1H"
      let b1C ← decodeFieldChecked peBcastLayout bcastWord "src1C"
      let b2W ← decodeFieldChecked peBcastLayout bcastWord "src2W"
      let b2H ← decodeFieldChecked peBcastLayout bcastWord "src2H"
      let b2C ← decodeFieldChecked peBcastLayout bcastWord "src2C"
      if (b1W == 1 && outW == 1) || (b1H == 1 && outH == 1) || (b1C == 1 && outC == 1) ||
         (b2W == 1 && outW == 1) || (b2H == 1 && outH == 1) || (b2C == 1 && outC == 1) then
        throw s!"{prefixMsg}: peBcast {toHex bcastWord.toNat} sets broadcast flag on axis of size 1"
      if (b1W == 1 && b2W == 1) || (b1H == 1 && b2H == 1) || (b1C == 1 && b2C == 1) then
        throw s!"{prefixMsg}: peBcast {toHex bcastWord.toNat} broadcasts both sources on the same axis"
      let c1 := if b1C == 1 then 1 else outC
      let h1 := if b1H == 1 then 1 else outH
      let w1 := if b1W == 1 then 1 else outW
      let c2 := if b2C == 1 then 1 else outC
      let h2 := if b2H == 1 then 1 else outH
      let w2 := if b2W == 1 then 1 else outW
      if src1Cfg.isL2 && (b1W != 0 || b1H != 0 || b1C != 0) then
        if th != outH then
          throw s!"{prefixMsg}: L2-resident PE2 broadcast src1 requires th == outH (got th={th}, outH={outH})"
        if src1Cfg.handoffNe || src1Cfg.handoffPe then
          throw s!"{prefixMsg}: L2-resident PE2 broadcast src1 must use whole-task wait, not L2 handoff"
      if src2Cfg?.get!.isL2 && (b2W != 0 || b2H != 0 || b2C != 0) then
        if th != outH then
          throw s!"{prefixMsg}: L2-resident PE2 broadcast src2 requires th == outH (got th={th}, outH={outH})"
        if src2Cfg?.get!.handoffNe || src2Cfg?.get!.handoffPe then
          throw s!"{prefixMsg}: L2-resident PE2 broadcast src2 must use whole-task wait, not L2 handoff"
      pure (c1, h1, w1, some (c2, h2, w2))
    else
      if let some wb := findDecodedWrite task.writes regPeBcast then
        if wb.value != 0 then
          throw s!"{prefixMsg}: 1-source PE task must not set peBcast ({toHex wb.value.toNat})"
      vCheckOmitted task.writes #[
        (regSrc2Base, "src2Base"), (regSrc2ChanStride, "src2ChanStride"),
        (regSrc2RowStride, "src2RowStride"), (regSrc2RowBytesA, "src2RowBytesA"),
        (regSrc2RowBytesB, "src2RowBytesB"), (regSrc2Dep, "src2Dep"),
        (regSrc2DmaCfg, "src2DmaCfg"), (regSrc2BaseLo, "src2BaseLo"),
        (regSrc2BaseHi, "src2BaseHi"), (regSrc2DmaRowStride, "src2DmaRowStride"),
        (regSrc2DmaPlaneStride, "src2DmaPlaneStride"), (regSrc2Fmt, "src2Fmt")
      ] "1-source PE task" prefixMsg
      pure (outC, outH, outW, none)

  -- 6. Resolve DMA endpoints (checking surface shapes & broadcast consistency when surface-backed)
  let dramAccs : Array VerifiedDramAccess := #[]
  let sync : TaskSyncInfo := {
    src1WaitNe5 := src1Cfg.waitNe5
    src1WaitPe22 := src1Cfg.waitPe22
    src1HandoffNe := src1Cfg.handoffNe
    src1HandoffPe := src1Cfg.handoffPe
    src2WaitNe5 := match src2Cfg? with | some c => c.waitNe5 | none => false
    src2WaitPe22 := match src2Cfg? with | some c => c.waitPe22 | none => false
    src2HandoffNe := match src2Cfg? with | some c => c.handoffNe | none => false
    src2HandoffPe := match src2Cfg? with | some c => c.handoffPe | none => false
    hasSrc1Dma := !src1Cfg.isL2
    hasSrc2Dma := match src2Cfg? with | some c => !c.isL2 | none => false
  }

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident PE src1" prefixMsg fun _ _ => pure ()

  let src2DmaTarget? ←
    match s2Dims?, src2Cfg? with
    | some (_, _, _), some s2Cfg =>
      vResolveSrc2Port info task.writes s2Cfg.isL2 isFirst true
        "L2-resident PE src2" prefixMsg fun _ _ => pure ()
    | _, _ => pure none

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident PE res" prefixMsg fun slot _ => do
      if let some (s1Slot, .surface _, _) := src1DmaTarget? then
        if slot == s1Slot then throw s!"{prefixMsg}: output BAR slot {slot} aliases src1 BAR slot"
      if let some (s2Slot, .surface _, _) := src2DmaTarget? then
        if slot == s2Slot then throw s!"{prefixMsg}: output BAR slot {slot} aliases src2 BAR slot"

  -- 7. Verify PE arithmetic block (0x4500..0x4510)
  let peOpW? := findDecodedWrite task.writes regPeOp
  let peBiasW? := findDecodedWrite task.writes regPeBias
  let peScaleW? := findDecodedWrite task.writes regPeScale
  let peInScaleW? := findDecodedWrite task.writes regPeInScale
  if twoSource then
    let some wOp := peOpW?
      | throw s!"{prefixMsg}: 2-source PE task requires peOp (0x4500)"
    let v := wOp.value
    if v != peOpAddValue && v != peOpMulValue && v != peOpMaxValue && v != peOpMinValue && v != peOpSubValue then
      throw s!"{prefixMsg}: illegal 2-source peOp opcode {toHex v.toNat}"
    if peBiasW?.isSome || peScaleW?.isSome || peInScaleW?.isSome then
      throw s!"{prefixMsg}: 2-source PE task must not write chain constant registers (0x4504/0x4508/0x4510)"
  else
    match peOpW? with
    | some wOp =>
      if wOp.value != peOpAbsValue && wOp.value != peOpSquareValue then
        throw s!"{prefixMsg}: illegal 1-source peOp opcode {toHex wOp.value.toNat}"
      if peBiasW?.isSome || peScaleW?.isSome || peInScaleW?.isSome then
        throw s!"{prefixMsg}: 1-source unary peOp must not write chain constant registers (0x4504/0x4508/0x4510)"
    | none =>
      if peBiasW?.isNone && peScaleW?.isNone && peInScaleW?.isNone then
        throw s!"{prefixMsg}: 1-source PE chain without peOp (0x4500) must write at least one of 0x4504/0x4508/0x4510"

  -- 8. Verify L2 SRAM staging, anti-hang invariant, whole1/whole2, [DL] direct rule, and disjointness
  let effStripW := max stripW 32
  let minAntiHang1 := 2 * min (alignUp s1W 8) effStripW
  let whole1 := twoSource && s1C == 1 && s1H == 1 && s1W > 1 && outH > 1 && th < outH
  let expRow1 := 2 * (if whole1 then alignUp s1W 8 else min (alignUp s1W 8) effStripW)
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
    s1C s1H s1W expRow1 (s1C * expRow1) (s1C * expRow1) (if s1H > 1 then th else 1)
    "L2-resident PE src1" prefixMsg (some minAntiHang1) s!"(whole1={whole1}, 64B DMA line floor)"
  let mut l2Accs : Array VerifiedL2Access := #[src1L2Acc]

  if let (some (s2C, s2H, s2W), some s2Cfg) := (s2Dims?, src2Cfg?) then
    let minAntiHang2 := 2 * min (alignUp s2W 8) effStripW
    let whole2 := s2C == 1 && s2H == 1 && s2W > 1 && outH > 1 && th < outH
    let expRow2 := 2 * (if whole2 then alignUp s2W 8 else min (alignUp s2W 8) effStripW)
    let src2L2Acc ← vVerifySrc2L2Port task.writes s2Cfg.isL2 false false
      s2C s2H s2W expRow2 (s2C * expRow2) (s2C * expRow2) (if s2H > 1 then th else 1)
      "L2-resident PE src2" prefixMsg (some minAntiHang2) s!"(whole2={whole2}, 64B DMA line floor)"
    l2Accs := l2Accs.push src2L2Acc

  -- Enforce [DL] direct PE DRAM write line rule
  if !resIsL2 && direct && outW > stripW && stripW % 32 != 0 then
    throw s!"{prefixMsg}: [DL] direct PE DRAM write illegal for W={outW} > 2^{k}={stripW} (strip width not a multiple of 32 pixels)"
  let expDrow := 2 * min (alignUp outW 8) effStripW
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vPeIsDirect target outW k) false false false
    outC outH outW outC expDrow (vPeDirectResBytes outC expDrow th) th
    "L2-resident PE res" prefixMsg true
  l2Accs := l2Accs.push resL2Acc

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 9. Verify DMA deps, configs, formats, and bounds
  let (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? s1C s1H s1W taskId isFirst prefixMsg dramAccs sync
  let (dramAccs, sync) ← match s2Dims? with
    | some (s2C, s2H, s2W) => vAppendSrc2Dma3D info task.writes src2DmaTarget? s2C s2H s2W taskId isFirst prefixMsg dramAccs sync
    | none => pure (dramAccs, sync)
  let dramAccs ← vAppendResDma3D info task.writes resDmaTarget? outC outH outW taskId direct prefixMsg dramAccs

  -- 10. Kernel stage, output stage, and strict mode-conditional register allowlist
  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowedPeRegs : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regTH, regPeCommon, regPeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase
    ] ++
    (if !src1Cfg.isL2 then vSrc1DmaAllowedRegs else #[]) ++
    (if resIsL2 then #[regResChanStride, regResRowStride]
     else vResDmaAllowedRegs ++ (if !direct then vResStagedL2Regs else #[])) ++
    (if isLast then #[regKernelStage] ++ vOutStageRegs else #[]) ++
    (if twoSource then
       #[
         regPeBcast, regPeOp, regSrc2Cfg,
         regSrc2Base, regSrc2ChanStride, regSrc2RowStride
       ] ++
       (if !src2Cfg?.get!.isL2 then #[
         regSrc2RowBytesA, regSrc2RowBytesB,
         regSrc2Dep, regSrc2DmaCfg, regSrc2BaseLo, regSrc2BaseHi,
         regSrc2DmaRowStride, regSrc2DmaPlaneStride, regSrc2Fmt
       ] else #[])
     else
       (if isFirst then #[regSrc2Cfg] else #[]) ++
       (match peOpW? with
        | some _ => #[regPeOp]
        | none => #[regPeBias, regPeScale, regPeInScale]))
  let barAllowed : Array Nat :=
    vPortBarAllowed src1Cfg.isL2 resIsL2 (src2Cfg?.map (·.isL2))
  vCheckAllowedRegsAndBars info task.writes allowedPeRegs barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .peOp
    engine := .pe
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

-- ============================================================================
-- Multi-Task Standalone NE Activation / LUT static safety verifier (S1-S4)
-- ============================================================================

/-- Independent static safety verifier for decoded standalone NE activation / 128-byte LUT tasks
    in single-task or multi-task streams. -/
def verifyNeActTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) (kernelBytes? : Option ByteArray := none) :
    Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (NE act)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  -- 1. Verify 9-word header
  let (taskId, ene, h7, _) ← vVerifyTaskHeader target task taskCount false true false prefixMsg
  let logNE := ene - 1

  -- 2. Reject duplicate writes
  vCheckNoDuplicateWrites task.writes prefixMsg

  -- 3. Common block
  if (findDecodedWrite task.writes regConvCfg).isSome then
    throw s!"{prefixMsg}: standalone NE act must omit convCfg (0x0028)"
  let wDw ← requireDecodedWrite task.writes regDwGroups "dwGroups"
  let perGroupIn ← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn"
  if perGroupIn != 1 then
    throw s!"{prefixMsg}: dwGroups (0x0030) must be 0x00014000 (perGroupIn=1)"

  vCheckSingleBatchN task.writes prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (w, h, c, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)

  if w == 0 || h == 0 || c == 0 then
    throw s!"{prefixMsg}: invalid dims (C={c}, H={h}, W={w})"
  if wout != w || hout != h || cout != c then
    throw s!"{prefixMsg}: input dims ({c}x{h}x{w}) != output dims ({cout}x{hout}x{wout})"
  if th == 0 || th > h then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{h}"

  let neCtrl ← vDecodeNeCtrl target task.writes logNE 4 false (some 0) prefixMsg
  let (shMax, f, fat, wu, stripW) := (neCtrl.shMax, neCtrl.f, neCtrl.fat, neCtrl.wu, neCtrl.stripW)

  -- 4. Decode port configs (`src1Cfg`, `src2Cfg`, `resCfg`)
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "NE act" prefixMsg

  -- 5. Resolve DMA endpoints (when DMA-backed)
  let mut dramAccs : Array VerifiedDramAccess := #[]
  let mut sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident NE act src1" prefixMsg fun _ _ => pure ()

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident NE act res" prefixMsg fun _ _ => pure ()

  -- 6. NE activation mode, input shift, kernelStage, and standalone LUT descriptor
  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  let noShiftBit ← decodeFieldChecked neActOpLayout wNeOp.value "noShift"
  let reluBit ← decodeFieldChecked neActOpLayout wNeOp.value "relu"
  let lutBit ← decodeFieldChecked neActOpLayout wNeOp.value "lut"
  if reluBit == 1 && lutBit == 1 then
    throw s!"{prefixMsg}: neActOp cannot enable both relu (bit 16) and lut (bit 17)"
  let hasLut := lutBit == 1

  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  let neScaleVal ← decodeFieldChecked neScaleLayout wNeScale.value "val"
  if !hasLut then
    if neScaleVal != fp16OneBits then
      throw s!"{prefixMsg}: non-LUT neScale {toHex neScaleVal.toNat} != fp16 1.0 ({toHex fp16OneBits.toNat})"
  else
    if !vNeIsFiniteNorm neScaleVal.toUInt16 then
      throw s!"{prefixMsg}: LUT neScale {toHex neScaleVal.toNat} must be finite normalized fp16"

  if noShiftBit == 0 then
    if !hasLut then
      throw s!"{prefixMsg}: input shift (noShift=0) is only valid with lut=1"
    let wShiftEn ← requireDecodedWrite task.writes regNeActShiftEn "neActShiftEn"
    if (← decodeFieldChecked neActShiftEnLayout wShiftEn.value "enable") != 1 then
      throw s!"{prefixMsg}: neActShiftEn (0x0050) must be 1 when noShift=0"
    let wBias ← requireDecodedWrite task.writes regScalarBias "scalarBias"
    let sbVal ← decodeFieldChecked scalarBiasLayout wBias.value "val"
    if !vNeIsFiniteNorm sbVal.toUInt16 then
      throw s!"{prefixMsg}: scalarBias ({toHex sbVal.toNat}) must be finite normalized fp16"
  else
    vCheckOmitted task.writes #[
      (regNeActShiftEn, "neActShiftEn"), (regScalarBias, "scalarBias")
    ] "noShift=1" prefixMsg

  vVerifyKernelStageMulti task.writes taskId isLast hasLut false prefixMsg

  if hasLut then
    let wNeCfg ← requireDecodedWrite task.writes regNeCfg "neCfg"
    if wNeCfg.value != neActCfgValue then
      throw s!"{prefixMsg}: standalone LUT neCfg {toHex wNeCfg.value.toNat} != expected {toHex neActCfgValue.toNat}"
    let wLutCfg ← requireDecodedWrite task.writes regLutCfg "lutCfg"
    let lEn ← decodeFieldChecked chunkSlotLayout wLutCfg.value "enable"
    let lOn20 ← decodeFieldChecked chunkSlotLayout wLutCfg.value "on20"
    let lTask ← decodeFieldChecked chunkSlotLayout wLutCfg.value "task"
    if lEn != 1 || lOn20 != 1 || lTask.toNat != taskId then
      throw s!"{prefixMsg}: lutCfg (0x5610) invalid ({toHex wLutCfg.value.toNat})"
    let wLutSize ← requireDecodedWrite task.writes regLutSize "lutSize"
    if wLutSize.value.toNat != vLutBytes then
      throw s!"{prefixMsg}: lutSize (0x5614) = {wLutSize.value}, expected {vLutBytes}"
    let (lutSlot, lutTarget, lutOff, lutLoPayloadOff) ←
      resolveBasePair info task.writes regLutBaseLo regLutBaseHi "lutBaseLo" "lutBaseHi" prefixMsg
    let kSec ← match lutTarget with
      | .kernel s => pure s
      | _ => throw s!"{prefixMsg}: lutBase BAR slot {lutSlot} does not reference __KERN_0"
    if !info.relocPatchOffsets.contains lutLoPayloadOff.toUInt32 then
      throw s!"{prefixMsg}: missing Mach-O relocation targeting lutBaseLo payload offset {toHex lutLoPayloadOff}"
    if lutOff % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: lutBase offset {toHex lutOff} is not {vDmaLineBytes}-byte aligned"
    if lutOff + vLutBytes > kSec.size.toNat then
      throw s!"{prefixMsg}: LUT range [{lutOff}, {lutOff + vLutBytes}) exceeds __KERN_0 size {kSec.size}"
    if let some kBytes := kernelBytes? then
      vVerifyLutBytes kBytes lutOff s!"{prefixMsg} LUT"
    dramAccs := dramAccs.push {
      resource := .kernel
      lo := lutOff
      hi := lutOff + vLutBytes
      isWrite := false
      port := .lut
    }
  else
    vCheckOmitted task.writes #[
      (regNeCfg, "neCfg"), (regLutCfg, "lutCfg"), (regLutSize, "lutSize"),
      (regLutBaseLo, "lutBaseLo"), (regLutBaseHi, "lutBaseHi")
    ] "non-LUT NE act" prefixMsg

  -- 7. L2 staging / resident bounds
  let expRow := 2 * min (alignUp w 8) (max stripW 32)
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
    c h w expRow (c * expRow) (c * expRow) th "L2-resident NE act src1" prefixMsg
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vIsDirect target fat shMax w) false false false
    c h w c (vDchs w stripW) (vNeDirectResBytes f fat wu 0) th "L2-resident NE act res" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 8. DMA deps, formats, bounds, output stage, and allowlist
  (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? c h w taskId isFirst prefixMsg dramAccs sync
  dramAccs ← vAppendResDma3D info task.writes resDmaTarget? c h w taskId direct prefixMsg dramAccs

  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowedActRegs : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase,
      regNeOp, regNeScale
    ] ++
    vStdPortAllowedRegs isFirst isLast src1Cfg.isL2 resIsL2 direct ++
    (if hasLut then #[regNeCfg, regKernelStage, regLutCfg, regLutSize, regLutBaseLo, regLutBaseHi]
     else if isLast then #[regKernelStage] else #[]) ++
    (if noShiftBit == 0 then #[regNeActShiftEn, regScalarBias] else #[])
  let barAllowed : Array Nat :=
    (if hasLut then #[regLutBaseLo, regLutBaseHi] else #[]) ++
    vPortBarAllowed src1Cfg.isL2 resIsL2
  let lutRelocs : Array UInt32 :=
    if hasLut then
      match findDecodedWrite task.writes regLutBaseLo with
      | some w => #[w.payloadOffset.toUInt32]
      | none => #[]
    else #[]
  vCheckAllowedRegsAndBars info task.writes allowedActRegs barAllowed lutRelocs prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .neAct
    engine := .ne
    isNeCompute := hasLut
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
    authorizedRelocs := lutRelocs
  }

-- ============================================================================
-- Multi-Task PE Pool, PE Reduce, Weightless NE Pool & NE Channel Reduce (S1-S4)
-- ============================================================================

/-- Independent static safety verifier for PE Window Pooling tasks (`0x003c = 0x10`, `ene = 0`). -/
def verifyPePoolTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (PE pool)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  let (taskId, _, h7, _) ← vVerifyTaskHeader target task taskCount true false false prefixMsg
  vCheckNoDuplicateWrites task.writes prefixMsg

  vCheckOmitted task.writes #[
    (regDwGroups, "dwGroups"), (regNeTile, "neTile"), (regPeBcast, "peBcast")
  ] "PE pool task" prefixMsg

  vCheckSingleBatchN task.writes prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (winReg, hinReg, cin, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)

  if winReg == 0 || hinReg == 0 || cin == 0 || cin > 65535 || wout == 0 || hout == 0 || cout != cin then
    throw s!"{prefixMsg}: invalid PE pool dims (in={cin}x{hinReg}x{winReg}, out={cout}x{hout}x{wout})"
  let (_, k, m) ← vDecodePeCtrl task.writes #[peCommonPoolValue] prefixMsg

  let cfg ← vVerifyPoolConvCfg task.writes 5 5 "PE pool" prefixMsg
  let (kw, kh, sx, sy, pl, pt) := (cfg.kw, cfg.kh, cfg.sx, cfg.sy, cfg.pl, cfg.pt)

  if k < 5 || k > 9 then
    throw s!"{prefixMsg}: peTile k={k} out of range 5..9"
  if th == 0 || th > hout then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{hout}"
  let expM := min (9 - k) (vCeilLog2 th)
  if m != expM then
    throw s!"{prefixMsg}: peTile m={m} != expected {expM}"
  let stripW := (1 : Nat) <<< k

  -- Verify compare & PE pool op registers (0x4100, 0x4500)
  let peOpVal : UInt32 := match findDecodedWrite task.writes regPeOp with
    | some w => w.value
    | none => 0
  let cmpW? := findDecodedWrite task.writes regCmpFlags
  if peOpVal == 0x2 then
    let some wc := cmpW?
      | throw s!"{prefixMsg}: PE max_pool (0x4500=0x2) requires cmpFlags (0x4100=0x4)"
    if wc.value != cmpFlagMaxValue then
      throw s!"{prefixMsg}: PE max_pool cmpFlags {toHex wc.value.toNat} != expected 0x4"
  else if peOpVal == 0x0 || peOpVal == 0x1 then
    if let some wc := cmpW? then
      throw s!"{prefixMsg}: PE avg_pool (0x4500={toHex peOpVal.toNat}) must omit cmpFlags (0x4100), got {toHex wc.value.toNat}"
  else
    throw s!"{prefixMsg}: illegal PE pool 0x4500 opcode {toHex peOpVal.toNat}"

  -- Port configs
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "PE pool" prefixMsg

  let dramAccs : Array VerifiedDramAccess := #[]
  let sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident PE pool src1" prefixMsg fun _ _ => pure ()
  let (fullH, fullW, hasExactFull) := match src1DmaTarget? with
    | some (_, .surface s, _) => (s.height.toNat, s.width.toNat, true)
    | _ => (hinReg, winReg, false)

  vVerifyPoolAxisGeom fullH kh sy pt hinReg hout hasExactFull "H" prefixMsg
  vVerifyPoolAxisGeom fullW kw sx pl winReg wout hasExactFull "W" prefixMsg

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident PE pool res" prefixMsg fun _ _ => pure ()

  -- L2 bounds
  let expRow := 2 * vPoolStripPx winReg kw sx pl stripW wout
  let inRows := vPoolInRows hinReg kh sy pt hout th false
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false true
    cin hinReg winReg expRow (cin * expRow) (cin * expRow) inRows "L2-resident PE pool src1" prefixMsg
  let expDrow := 2 * min (alignUp wout 8) (max stripW 32)
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vPePoolDirect target wout k) false false true
    cout hout wout cout expDrow (vPeDirectResBytes cout expDrow th) th "L2-resident PE pool res" prefixMsg
    (directLabel := "PE pool direct")
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- DMA deps, formats, and bounds
  let (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? cin fullH fullW taskId isFirst prefixMsg dramAccs sync
  let dramAccs ← vAppendResDma3D info task.writes resDmaTarget? cout hout wout taskId direct prefixMsg dramAccs

  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regConvCfg, regTH, regPeCommon, regPeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase, regPeOp
    ] ++
    (if peOpVal == 0x2 then #[regCmpFlags] else #[]) ++
    vStdPortAllowedRegs isFirst isLast src1Cfg.isL2 resIsL2 direct ++
    (if isLast then #[regKernelStage] else #[])
  let barAllowed : Array Nat := vPortBarAllowed src1Cfg.isL2 resIsL2
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .pePool
    engine := .pe
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

/-- Independent static safety verifier for PE Tensor Reduction tasks (`0x003c = 0x50`, `ene = 0`). -/
def verifyPeReduceTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let prefixMsg := s!"task {task.taskIndex} (PE reduce)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  let (taskId, _, h7, _) ← vVerifyTaskHeader info.target task taskCount true false false prefixMsg
  vCheckNoDuplicateWrites task.writes prefixMsg

  vCheckOmitted task.writes #[
    (regConvCfg, "convCfg"), (regDwGroups, "dwGroups"), (regNeTile, "neTile"), (regPeBcast, "peBcast")
  ] "PE reduce task" prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (w, sH, sC, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)
  let wDin ← requireDecodedWrite task.writes regDin "Din"
  let wBatchN ← requireDecodedWrite task.writes regBatchN "BatchN"
  let wDout ← requireDecodedWrite task.writes regDout "Dout"
  let sD := (← decodeFieldChecked (dim16Layout "Din") wDin.value "val").toNat
  let sN := (← decodeFieldChecked (dim16Layout "BatchN") wBatchN.value "val").toNat
  let dout := (← decodeFieldChecked (dim16Layout "Dout") wDout.value "val").toNat

  if w == 0 || sH == 0 || sC == 0 || sC > 65535 || sD == 0 || sN == 0 then
    throw s!"{prefixMsg}: invalid PE reduce dims (N={sN}, C={sC}, H={sH}, D={sD}, W={w})"
  if wout != w || hout != sH || cout != sC || dout != sD then
    throw s!"{prefixMsg}: PE reduce output dims ({cout}x{hout}x{dout}x{wout}) != input dims ({sC}x{sH}x{sD}x{w})"
  let (_, k, m) ← vDecodePeCtrl task.writes #[peCommonReduceValue] prefixMsg

  if k < 5 || k > 9 then
    throw s!"{prefixMsg}: peTile k={k} out of range 5..9"
  if th == 0 || th > sH then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{sH}"
  if m != 0 then
    throw s!"{prefixMsg}: peTile m={m} != 0 (PE reduce requires m=0)"
  let stripW := (1 : Nat) <<< k
  if w > stripW && th > 1 then
    throw s!"{prefixMsg}: PE reduce multi-tile W={w} > 2^{k} requires TH=1, got TH={th}"
  if sC > 384 && (sH > 1 || sD > 1 || w > stripW) then
    throw s!"{prefixMsg}: PE reduce multi-pass sC={sC} > 384 (sH={sH}, sD={sD}, W={w}, k={k})"

  -- Verify 0x4500 reduction opcode, 0x4100 compare flags, 0x450c eps, 0x4514 scale
  let wPeOp ← requireDecodedWrite task.writes regPeOp "peOp"
  let opVal := wPeOp.value
  validateWordBits peReduceOpLayout opVal
  let legalOp :=
    opVal == 0x0000 || opVal == 0x0002 || opVal == 0x0003 || opVal == 0x0010 ||
    opVal == 0x01c0 || opVal == 0x1000 || opVal == 0x2010 || opVal == 0x3010
  if !legalOp then
    throw s!"{prefixMsg}: illegal PE reduce 0x4500 opcode {toHex opVal.toNat}"

  let cmpW? := findDecodedWrite task.writes regCmpFlags
  if opVal == 0x0002 then
    let some wc := cmpW? | throw s!"{prefixMsg}: PE reduce max requires cmpFlags (0x4100=0x4)"
    if wc.value != cmpFlagMaxValue then
      throw s!"{prefixMsg}: PE reduce max cmpFlags {toHex wc.value.toNat} != expected 0x4"
  else if opVal == 0x0003 then
    let some wc := cmpW? | throw s!"{prefixMsg}: PE reduce min requires cmpFlags (0x4100=0xc)"
    if wc.value != cmpFlagMinValue then
      throw s!"{prefixMsg}: PE reduce min cmpFlags {toHex wc.value.toNat} != expected 0xc"
  else
    if let some wc := cmpW? then
      throw s!"{prefixMsg}: PE reduce opcode {toHex opVal.toNat} must omit cmpFlags (0x4100), got {toHex wc.value.toNat}"

  if let some we := findDecodedWrite task.writes regPeEps then
    if opVal != 0x2010 then
      throw s!"{prefixMsg}: peEps (0x450c) is only allowed for rsqrt ops (0x4500=0x2010)"
    if (we.value &&& 0x80000000) != 0 || ((we.value >>> 23) &&& 0xff) == 0xff then
      throw s!"{prefixMsg}: peEps (0x450c={toHex we.value.toNat}) must be finite and non-negative"
  if let some wscl := findDecodedWrite task.writes regPeRedScale then
    if opVal != 0x0000 && opVal != 0x2010 then
      throw s!"{prefixMsg}: peRedScale (0x4514) is only allowed for mean / rsqrt_mean_square"
    if (wscl.value &&& 0x80000000) != 0 || (wscl.value &&& 0x7fffffff) == 0 || ((wscl.value >>> 23) &&& 0xff) == 0xff then
      throw s!"{prefixMsg}: peRedScale (0x4514={toHex wscl.value.toNat}) must be finite and positive"

  -- Port configs
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "PE reduce" prefixMsg

  let mut dramAccs : Array VerifiedDramAccess := #[]
  let mut sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true true true
    "L2-resident PE reduce src1" prefixMsg fun _ _ => pure ()

  if !resIsL2 && !direct then
    throw s!"{prefixMsg}: DRAM-backed PE reduce requires direct=1 in resCfg"
  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false true
    "L2-resident PE reduce res" prefixMsg fun _ _ => pure ()

  -- L2 bounds
  let mut l2Accs : Array VerifiedL2Access := #[]
  let wSrc1Base ← requireDecodedWrite task.writes regSrc1Base "src1Base"
  let srcBase := wSrc1Base.value.toNat
  if src1Cfg.isL2 then
    let inCh := 2 * alignUp w 8
    let strC ← vCheckExtentAxisStride task.writes sC inCh 16 regSrc1ChanStride "src1ChanStride" "L2 PE reduce extent=1" prefixMsg
    let strH ← vCheckExtentAxisStride task.writes sH inCh 16 regSrc1RowStride "src1RowStride" "L2 PE reduce extent=1" prefixMsg
    let strD ← vCheckExtentAxisStride task.writes sD inCh 16 regSrc1RowBytesA "src1RowBytesA" "L2 PE reduce extent=1" prefixMsg
    let strN ← vCheckExtentAxisStride task.writes sN inCh 16 regSrc1RowBytesB "src1RowBytesB" "L2 PE reduce extent=1" prefixMsg
    let rawSpan := (sC - 1) * strC + (sH - 1) * strH + (sD - 1) * strD + (sN - 1) * strN + inCh
    let l2Bytes := alignUp rawSpan vDmaLineBytes
    l2Accs := l2Accs.push { lo := srcBase, hi := srcBase + l2Bytes, isWrite := false, role := .src1L2 }
  else
    let wSrc1Chs ← requireDecodedWrite task.writes regSrc1ChanStride "src1ChanStride"
    let wSrc1Row ← requireDecodedWrite task.writes regSrc1RowStride "src1RowStride"
    let wSrc1RowA ← requireDecodedWrite task.writes regSrc1RowBytesA "src1RowBytesA"
    let wSrc1RowB ← requireDecodedWrite task.writes regSrc1RowBytesB "src1RowBytesB"
    let px := min (alignUp w 8) (max stripW 32)
    let expRow := 2 * px
    let expU := sC * sD * expRow
    let expD := if sD > 1 then sC * expRow else expU
    if wSrc1Chs.value.toNat != expRow then
      throw s!"{prefixMsg}: src1ChanStride {wSrc1Chs.value} != expected {expRow}"
    if wSrc1Row.value.toNat != expU then
      throw s!"{prefixMsg}: src1RowStride {wSrc1Row.value} != expected {expU}"
    if wSrc1RowA.value.toNat != expD then
      throw s!"{prefixMsg}: src1RowBytesA {wSrc1RowA.value} != expected {expD}"
    if wSrc1RowB.value.toNat != expU then
      throw s!"{prefixMsg}: src1RowBytesB {wSrc1RowB.value} != expected {expU}"
    let srcBytes := alignUp (th * expU) vDmaLineBytes
    l2Accs := l2Accs.push { lo := srcBase, hi := srcBase + srcBytes, isWrite := true, role := .src1Stage }

  let wResBase ← requireDecodedWrite task.writes regResBase "resBase"
  let resBase := wResBase.value.toNat
  if resIsL2 then
    vCheckOmitted task.writes #[
      (regResRowStride, "resRowStride"), (regResRowBytesA, "resRowBytesA")
    ] "L2-resident PE reduce res" prefixMsg
    if sC > 1 then
      let wRc ← requireDecodedWrite task.writes regResChanStride "resChanStride"
      if wRc.value.toNat != 16 then
        throw s!"{prefixMsg}: L2 resChanStride {wRc.value} != expected 16"
    else
      vCheckOmitted task.writes #[(regResChanStride, "resChanStride")] "L2 PE reduce sC=1" prefixMsg
    if sN > 1 then
      let wRn ← requireDecodedWrite task.writes regResRowBytesB "resRowBytesB"
      if wRn.value.toNat != sC * 16 then
        throw s!"{prefixMsg}: L2 resRowBytesB {wRn.value} != expected {sC * 16}"
    else
      vCheckOmitted task.writes #[(regResRowBytesB, "resRowBytesB")] "L2 PE reduce sN=1" prefixMsg
    let l2Bytes := alignUp (sN * sC * 16) vDmaLineBytes
    l2Accs := l2Accs.push { lo := resBase, hi := resBase + l2Bytes, isWrite := true, role := .resL2 }
  else
    vCheckOmitted task.writes #[
      (regResChanStride, "resChanStride"), (regResRowStride, "resRowStride"),
      (regResRowBytesA, "resRowBytesA"), (regResRowBytesB, "resRowBytesB")
    ] "direct PE reduce res" prefixMsg
    -- Direct PE reduce resStage is fixed at 2048 bytes (silicon-confirmed on H16/M4 and H17/M5 across sC=16, 384, 640, 1024).
    l2Accs := l2Accs.push { lo := resBase, hi := resBase + 2048, isWrite := true, role := .resStage }

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 4D strided DMA verification
  if let some (_, tgt, off) := src1DmaTarget? then
    let (dk, dd, resId, cap, _, lbl) ← vVerifySrcDmaHeader info task.writes tgt
      regSrc1Dep regSrc1DmaCfg regSrc1Fmt "src1Dep" "src1DmaCfg" "src1Fmt" taskId isFirst prefixMsg
    sync := { sync with src1DepKind := dk, src1DepDist := dd }
    if off % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: input DMA {lbl} base offset {toHex off} is not {vDmaLineBytes}-byte aligned"
    let rs := alignUp (2 * w) vDmaLineBytes
    let dH ← vCheckExtentAxisStride task.writes sH rs vDmaLineBytes regSrc1DmaRowStride "src1DmaRowStride" "PE reduce input DMA extent=1" prefixMsg
    let dC ← vCheckExtentAxisStride task.writes sC rs vDmaLineBytes regSrc1DmaPlaneStride "src1DmaPlaneStride" "PE reduce input DMA extent=1" prefixMsg
    let dD ← vCheckExtentAxisStride task.writes sD rs vDmaLineBytes regSrc1DmaDStride "src1DmaDStride" "PE reduce input DMA extent=1" prefixMsg
    let dN ← vCheckExtentAxisStride task.writes sN rs vDmaLineBytes regSrc1DmaNStride "src1DmaNStride" "PE reduce input DMA extent=1" prefixMsg
    let ext := (sH - 1) * dH + (sC - 1) * dC + (sD - 1) * dD + (sN - 1) * dN + rs
    if off + ext > cap then
      throw s!"{prefixMsg}: input DMA range [{toHex off}, {toHex (off + ext)}) exceeds {lbl} capacity {cap}"
    dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + ext, isWrite := false, port := .src1Dma }

  if let some (_, tgt, off) := resDmaTarget? then
    let (resId, cap, _, lbl) ← vVerifyResDmaHeader info task.writes tgt taskId true prefixMsg
    if off % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: output DMA {lbl} base offset {toHex off} is not {vDmaLineBytes}-byte aligned"
    vCheckOmitted task.writes #[(regResDmaRowStride, "resDmaRowStride")] "PE reduce output DMA" prefixMsg
    let outC ← vCheckExtentAxisStride task.writes sC vDmaLineBytes vDmaLineBytes regResDmaPlaneStride "resDmaPlaneStride" "PE reduce output sC=1" prefixMsg
    let outN ← vCheckExtentAxisStride task.writes sN vDmaLineBytes vDmaLineBytes regResDmaNStride "resDmaNStride" "PE reduce output sN=1" prefixMsg
    if sC > 1 && sN > 1 && !(outC >= sN * outN || outN >= sC * outC) then
      throw s!"{prefixMsg}: overlapping PE reduce output DMA strides (outC={outC}, outN={outN}) for {sN}x{sC}"
    let ext := (sC - 1) * outC + (sN - 1) * outN + vDmaLineBytes
    if off + ext > cap then
      throw s!"{prefixMsg}: output DMA range [{toHex off}, {toHex (off + ext)}) exceeds {lbl} capacity {cap}"
    let stdTight := (sC <= 1 || outC == vDmaLineBytes) && (sN <= 1 || outN == sC * vDmaLineBytes)
    let swapTight := (sN <= 1 || outN == vDmaLineBytes) && (sC <= 1 || outC == sN * vDmaLineBytes)
    let outCov : WriteCoverage :=
      if stdTight || swapTight then .dense off (off + sN * sC * vDmaLineBytes)
      else .sparse
    dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := outCov }

  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regDin, regWout, regHout, regCout, regDout, regBatchN,
      regTH, regPeCommon, regPeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regResCfg, regResBase, regPeOp
    ] ++
    (if opVal == 0x0002 || opVal == 0x0003 then #[regCmpFlags] else #[]) ++
    (if opVal == 0x2010 then #[regPeEps] else #[]) ++
    (if opVal == 0x0000 || opVal == 0x2010 then #[regPeRedScale] else #[]) ++
    (if isFirst then #[regSrc2Cfg] else #[]) ++
    (if src1Cfg.isL2 then
       (if sC > 1 then #[regSrc1ChanStride] else #[]) ++
       (if sH > 1 then #[regSrc1RowStride] else #[]) ++
       (if sD > 1 then #[regSrc1RowBytesA] else #[]) ++
       (if sN > 1 then #[regSrc1RowBytesB] else #[])
     else
       #[
         regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB,
         regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi, regSrc1Fmt
       ] ++
       (if sH > 1 then #[regSrc1DmaRowStride] else #[]) ++
       (if sC > 1 then #[regSrc1DmaPlaneStride] else #[]) ++
       (if sD > 1 then #[regSrc1DmaDStride] else #[]) ++
       (if sN > 1 then #[regSrc1DmaNStride] else #[])) ++
    (if resIsL2 then
       (if sC > 1 then #[regResChanStride] else #[]) ++
       (if sN > 1 then #[regResRowBytesB] else #[])
     else
       #[regResDep, regResBaseLo, regResBaseHi, regResFmt] ++
       (if sC > 1 then #[regResDmaPlaneStride] else #[]) ++
       (if sN > 1 then #[regResDmaNStride] else #[])) ++
    (if isLast then #[regKernelStage] ++ vOutStageRegs else #[])
  let barAllowed : Array Nat := vPortBarAllowed src1Cfg.isL2 resIsL2
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .peReduce
    engine := .pe
    isNeCompute := false
    isMultiBatch := sN > 1
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

/-- Independent static safety verifier for Weightless NE Window Pooling tasks (`ene in 1..5`, no `__KERN_0`). -/
def verifyNePoolTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (NE pool)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  let (taskId, ene, h7, _) ← vVerifyTaskHeader target task taskCount false false false prefixMsg
  let logNE := ene - 1
  vCheckNoDuplicateWrites task.writes prefixMsg

  vCheckOmitted task.writes #[
    (regNeCfg, "neCfg"), (regKernelBaseLo, "kernelBaseLo"), (regKernelBaseHi, "kernelBaseHi"),
    (regLutCfg, "lutCfg"), (regLutSize, "lutSize"), (regLutBaseLo, "lutBaseLo"), (regLutBaseHi, "lutBaseHi")
  ] "weightless NE pool" prefixMsg

  let wDw ← requireDecodedWrite task.writes regDwGroups "dwGroups"
  let perGroupIn ← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn"
  if perGroupIn != 1 then
    throw s!"{prefixMsg}: dwGroups (0x0030) must be 0x00014000 (perGroupIn=1)"

  vCheckSingleBatchN task.writes prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (winReg, hinReg, cin, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)

  if winReg == 0 || hinReg == 0 || cin == 0 || cin > 65535 || wout == 0 || hout == 0 || cout != cin then
    throw s!"{prefixMsg}: invalid NE pool dims (in={cin}x{hinReg}x{winReg}, out={cout}x{hout}x{wout})"
  if th == 0 || th > hout then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{hout}"

  let cfg ← vVerifyPoolConvCfg task.writes 15 8 "NE pool" prefixMsg
  let (kw, kh, sx, sy, pl, pt) := (cfg.kw, cfg.kh, cfg.sx, cfg.sy, cfg.pl, cfg.pt)

  let neCtrl ← vDecodeNeCtrl target task.writes logNE 5 false (some 3) prefixMsg
  let (shMax, f, fat, wu, stripW) := (neCtrl.shMax, neCtrl.f, neCtrl.fat, neCtrl.wu, neCtrl.stripW)

  -- Verify NE pool op registers and hardware window limits
  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  let neScaleVal ← decodeFieldChecked neScaleLayout wNeScale.value "val"
  let isMaxPool : Bool ←
    if wNeOp.value == nePoolMaxOpValue then
      let wCmp ← requireDecodedWrite task.writes regCmpFlags "cmpFlags"
      if wCmp.value != cmpFlagMaxValue then
        throw s!"{prefixMsg}: NE max_pool cmpFlags {toHex wCmp.value.toNat} != 0x4"
      vCheckOmitted task.writes #[(regNeActShiftEn, "neActShiftEn")] "NE max_pool" prefixMsg
      if neScaleVal != fp16OneBits then
        throw s!"{prefixMsg}: NE max_pool neScale {toHex neScaleVal.toNat} != fp16 1.0"
      if sx == 1 && sy == 1 && max kh kw >= 9 then
        throw s!"{prefixMsg}: weightless NE stride-1 max_pool unsupported for max(kh, kw)={max kh kw} >= 9"
      pure true
    else if wNeOp.value == nePoolSumOpValue then
      vCheckOmitted task.writes #[(regCmpFlags, "cmpFlags")] "NE avg_pool" prefixMsg
      let wEn ← requireDecodedWrite task.writes regNeActShiftEn "neActShiftEn"
      if (← decodeFieldChecked neActShiftEnLayout wEn.value "enable") != 1 then
        throw s!"{prefixMsg}: NE avg_pool requires 0x0050=1"
      if sx == 1 && sy == 1 && max kh kw >= 9 && max kh kw % 2 == 1 then
        throw s!"{prefixMsg}: weightless NE stride-1 avg_pool unsupported for odd max(kh, kw)={max kh kw} >= 9"
      pure false
    else
      throw s!"{prefixMsg}: illegal NE pool neOp (0x4904) {toHex wNeOp.value.toNat}"

  -- Port configs
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "NE pool" prefixMsg

  let dramAccs : Array VerifiedDramAccess := #[]
  let sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident NE pool src1" prefixMsg fun _ _ => pure ()
  let (fullH, fullW, hasExactFull) := match src1DmaTarget? with
    | some (_, .surface s, _) => (s.height.toNat, s.width.toNat, true)
    | _ => (hinReg, winReg, false)

  vVerifyPoolAxisGeom fullH kh sy pt hinReg hout hasExactFull "H" prefixMsg
  vVerifyPoolAxisGeom fullW kw sx pl winReg wout hasExactFull "W" prefixMsg

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident NE pool res" prefixMsg fun _ _ => pure ()

  -- L2 bounds
  let expRow := 2 * vPoolStripPx winReg kw sx pl stripW wout
  let inRows := vPoolInRows hinReg kh sy pt hout th true
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false true
    cin hinReg winReg expRow (cin * expRow) (cin * expRow) inRows "L2-resident NE pool src1" prefixMsg
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vIsDirect target fat shMax wout) false false true
    cout hout wout cout (vDchs wout stripW) (vNeDirectResBytes f fat wu 0) th "L2-resident NE pool res" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- DMA bounds
  let (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? cin fullH fullW taskId isFirst prefixMsg dramAccs sync
  let dramAccs ← vAppendResDma3D info task.writes resDmaTarget? cout hout wout taskId direct prefixMsg dramAccs

  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regConvCfg, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase, regNeOp, regNeScale
    ] ++
    (if isMaxPool then #[regCmpFlags] else #[regNeActShiftEn]) ++
    vStdPortAllowedRegs isFirst isLast src1Cfg.isL2 resIsL2 direct ++
    (if isLast then #[regKernelStage] else #[])
  let barAllowed : Array Nat := vPortBarAllowed src1Cfg.isL2 resIsL2
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .nePool
    engine := .ne
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

/-- Independent static safety verifier for Weightless NE Channel Reduction tasks (`Cout = 1`, `0x0030 = Cin << 16`). -/
def verifyNeChannelReduceTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (NE channel reduce)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  let (taskId, ene, h7, _) ← vVerifyTaskHeader target task taskCount false false false prefixMsg
  let logNE := ene - 1
  vCheckNoDuplicateWrites task.writes prefixMsg

  vCheckOmitted task.writes #[
    (regConvCfg, "convCfg"), (regNeCfg, "neCfg"),
    (regKernelBaseLo, "kernelBaseLo"), (regKernelBaseHi, "kernelBaseHi"),
    (regLutCfg, "lutCfg"), (regLutSize, "lutSize"), (regLutBaseLo, "lutBaseLo"), (regLutBaseHi, "lutBaseHi")
  ] "weightless NE channel reduce" prefixMsg

  vCheckSingleBatchN task.writes prefixMsg

  let dims ← vDecodeCommonDims task.writes
  let (w, h, cin, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)
  let wDw ← requireDecodedWrite task.writes regDwGroups "dwGroups"

  if w == 0 || h == 0 || cin == 0 || cin > 65535 then
    throw s!"{prefixMsg}: invalid NE channel reduce dims (C={cin}, H={h}, W={w})"
  if cout != 1 then
    throw s!"{prefixMsg}: NE channel reduce requires Cout=1, got Cout={cout}"
  if wout != w || hout != h then
    throw s!"{prefixMsg}: output spatial dims ({hout}x{wout}) != input ({h}x{w})"
  let chanCount := (← decodeFieldChecked neChanReduceGroupsLayout wDw.value "chanCount").toNat
  if chanCount != cin then
    throw s!"{prefixMsg}: dwGroups (0x0030) chanCount={chanCount} != Cin={cin}"
  if th == 0 || th > h then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{h}"

  let neCtrl ← vDecodeNeCtrl target task.writes logNE 5 false (some 3) prefixMsg
  let (shMax, f, fat, wu, stripW) := (neCtrl.shMax, neCtrl.f, neCtrl.fat, neCtrl.wu, neCtrl.stripW)

  -- Verify allowed (0x0050, 0x4100, 0x4904, 0x4910) tuples
  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  let neScaleVal ← decodeFieldChecked neScaleLayout wNeScale.value "val"
  let usesCmp : Bool ←
    if wNeOp.value == nePoolMaxOpValue then
      let wCmp ← requireDecodedWrite task.writes regCmpFlags "cmpFlags"
      if wCmp.value != cmpFlagMaxValue then
        throw s!"{prefixMsg}: NE channel reduce max cmpFlags {toHex wCmp.value.toNat} != 0x4"
      vCheckOmitted task.writes #[(regNeActShiftEn, "neActShiftEn")] "NE channel reduce max" prefixMsg
      if neScaleVal != fp16OneBits then
        throw s!"{prefixMsg}: NE channel reduce max neScale {toHex neScaleVal.toNat} != fp16 1.0"
      pure true
    else if wNeOp.value == nePoolMinOpValue then
      let wCmp ← requireDecodedWrite task.writes regCmpFlags "cmpFlags"
      if wCmp.value != cmpFlagMinValue then
        throw s!"{prefixMsg}: NE channel reduce min cmpFlags {toHex wCmp.value.toNat} != 0xc"
      vCheckOmitted task.writes #[(regNeActShiftEn, "neActShiftEn")] "NE channel reduce min" prefixMsg
      if neScaleVal != fp16OneBits then
        throw s!"{prefixMsg}: NE channel reduce min neScale {toHex neScaleVal.toNat} != fp16 1.0"
      pure true
    else if wNeOp.value == nePoolSumOpValue then
      vCheckOmitted task.writes #[(regCmpFlags, "cmpFlags")] "NE channel reduce sum/mean" prefixMsg
      let wEn ← requireDecodedWrite task.writes regNeActShiftEn "neActShiftEn"
      if (← decodeFieldChecked neActShiftEnLayout wEn.value "enable") != 1 then
        throw s!"{prefixMsg}: NE channel reduce sum/mean requires 0x0050=1"
      if !vNeIsFiniteNorm neScaleVal.toUInt16 then
        throw s!"{prefixMsg}: NE channel reduce sum/mean neScale {toHex neScaleVal.toNat} must be finite normalized fp16"
      pure false
    else
      throw s!"{prefixMsg}: unknown NE channel reduce neOp (0x4904) {toHex wNeOp.value.toNat}"

  -- Port configs
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "NE channel reduce" prefixMsg

  let dramAccs : Array VerifiedDramAccess := #[]
  let sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst true false false
    "L2-resident NE channel reduce src1" prefixMsg fun _ _ => pure ()

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast true false false
    "L2-resident NE channel reduce res" prefixMsg fun _ _ => pure ()

  -- L2 bounds
  let expRow := 2 * min (alignUp w 8) stripW
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 false true
    cin h w expRow (cin * expRow) (cin * expRow) th "L2-resident NE channel reduce src1" prefixMsg
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct (vIsDirect target fat shMax w) false false true
    1 h w 1 (vDchs w stripW) (vNeDirectResBytes f fat wu 0) th "L2-resident NE channel reduce res" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- DMA bounds
  let (dramAccs, sync) ← vAppendSrc1Dma3D info task.writes src1DmaTarget? cin h w taskId isFirst prefixMsg dramAccs sync
  let dramAccs ← vAppendResDma3D info task.writes resDmaTarget? 1 h w taskId direct prefixMsg dramAccs

  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase, regNeOp, regNeScale
    ] ++
    (if usesCmp then #[regCmpFlags] else #[regNeActShiftEn]) ++
    (if isFirst then #[regSrc2Cfg] else #[]) ++
    (if !src1Cfg.isL2 then
       #[
         regSrc1RowBytesA, regSrc1RowBytesB,
         regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi, regSrc1Fmt
       ] ++
       (if h > 1 then #[regSrc1DmaRowStride] else #[]) ++
       (if cin > 1 then #[regSrc1DmaPlaneStride] else #[])
     else #[]) ++
    (if resIsL2 then #[regResChanStride, regResRowStride]
     else
       #[regResDep, regResBaseLo, regResBaseHi, regResFmt] ++
       (if h > 1 then #[regResDmaRowStride] else #[]) ++
       (if !direct then vResStagedL2Regs else #[])) ++
    (if isLast then #[regKernelStage] ++ vOutStageRegs else #[])
  let barAllowed : Array Nat := vPortBarAllowed src1Cfg.isL2 resIsL2
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .neChannelReduce
    engine := .ne
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

private def vNeViewAxisOrderOk (rowW da sa db sb dc sc : Nat) : Bool :=
  let okA := da <= 1 || rowW <= sa
  let span1 := if da > 1 then da * sa else rowW
  let okB := db <= 1 || span1 <= sb
  let span2 := if db > 1 then db * sb else span1
  let okC := dc <= 1 || span2 <= sc
  okA && okB && okC

private def vNeViewDstNonOverlapping (rowW n nSt outC cSt h hSt : Nat) : Bool :=
  vNeViewAxisOrderOk rowW h hSt outC cSt n nSt ||
  vNeViewAxisOrderOk rowW outC cSt h hSt n nSt ||
  vNeViewAxisOrderOk rowW h hSt n nSt outC cSt ||
  vNeViewAxisOrderOk rowW n nSt h hSt outC cSt ||
  vNeViewAxisOrderOk rowW outC cSt n nSt h hSt ||
  vNeViewAxisOrderOk rowW n nSt outC cSt h hSt

/-- Independent static safety verifier for Weightless NE Copy / View tasks (`neView`:
    `transpose`, `slice`, `concat`, `split`, `reshape`).
    Enforces strict `ane_hx_dma_modelled` compliance (forbidding `0x4d84`, `0x5150`, `0x5104`),
    64-byte alignment, exact `ane_hx_dma_tile` bounds on both input and output BAR slots,
    `groupCode`/`ocg`/`transposeOut`/`transposeWideGroup` consistency, and `<= 2 MiB` L2 bounds. -/
def verifyNeViewTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex} (NE view)"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  -- 1. Verify 9-word header and reject duplicate writes
  let (taskId, ene, h7, _) ← vVerifyTaskHeader target task taskCount false false false prefixMsg
  let logNE := ene - 1
  vCheckNoDuplicateWrites task.writes prefixMsg

  vCheckOmitted task.writes #[
    (regConvCfg, "convCfg"), (regNeCfg, "neCfg"),
    (regKernelBaseLo, "kernelBaseLo"), (regKernelBaseHi, "kernelBaseHi"),
    (regLutCfg, "lutCfg"), (regLutSize, "lutSize"), (regLutBaseLo, "lutBaseLo"), (regLutBaseHi, "lutBaseHi")
  ] "weightless NE view" prefixMsg

  -- 2. Common block dims, groupCode, neViewCommon, neTile, targetCfg
  let dims ← vDecodeCommonDims task.writes
  let (w, h, c, wout, hout, cout, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)
  let dIn ← vDecodeOptDim16 task.writes regDin "Din"
  let dOut ← vDecodeOptDim16 task.writes regDout "Dout"
  let batchN ← vDecodeOptDim16 task.writes regBatchN "BatchN"
  let wDw ← requireDecodedWrite task.writes regDwGroups "dwGroups"
  let wNeCommon ← requireDecodedWrite task.writes regNeCommon "neCommon"
  let wNeTile ← requireDecodedWrite task.writes regNeTile "neTile"
  let wTargetCfg ← requireDecodedWrite task.writes regTargetCfg "targetCfg"

  if dIn != 1 || dOut != 1 then
    throw s!"{prefixMsg}: NE view requires D=1 (Din={dIn}, Dout={dOut})"
  if w == 0 || h == 0 || c == 0 || dIn == 0 || batchN == 0 then
    throw s!"{prefixMsg}: invalid view dims (N={batchN}, C={c}, H={h}, D={dIn}, W={w})"
  if wout != w || hout != h || cout != c || dOut != dIn then
    throw s!"{prefixMsg}: view output dims ({cout}x{hout}x{dOut}x{wout}) != input dims ({c}x{h}x{dIn}x{w})"
  if th == 0 || th > h then
    throw s!"{prefixMsg}: tileHeight={th} out of range 1..{h}"
  if wTargetCfg.value != targetCfgValue target then
    throw s!"{prefixMsg}: targetCfg {toHex wTargetCfg.value.toNat} != expected {toHex (targetCfgValue target).toNat}"

  let kind := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "kind").toNat
  let shPref := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "shPref").toNat
  let shMin := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "shMin").toNat
  let shMax := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "shMax").toNat
  let f := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "F").toNat
  let tOutBit := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "transposeOut").toNat
  let tWideBit := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "transposeWideGroup").toNat
  if kind != 0 then
    throw s!"{prefixMsg}: neViewCommon kind={kind} != 0"
  if shPref > shMin || shMin > shMax || shMax > 4 then
    throw s!"{prefixMsg}: invalid shifts shPref={shPref}, shMin={shMin}, shMax={shMax}"

  let transposeCW := tOutBit == 1
  let expCode := if transposeCW then vGroupCode c else 1
  let expOcg := if transposeCW then vGroupCodeLog2 c else 0
  let expWide : Nat := if transposeCW && expCode >= 2 then 1 else 0

  let gotCode := (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn").toNat
  if gotCode != expCode then
    throw s!"{prefixMsg}: dwGroups (0x0030) groupCode={gotCode} != expected {expCode} (transposeCW={transposeCW}, C={c})"
  if tWideBit != expWide then
    throw s!"{prefixMsg}: neViewCommon transposeWideGroup={tWideBit} != expected {expWide} (transposeCW={transposeCW}, groupCode={expCode})"

  let ocg := (← decodeFieldChecked neTileLayout wNeTile.value "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout wNeTile.value "WU").toNat
  if ocg != expOcg then
    throw s!"{prefixMsg}: neTile ocg={ocg} != expected {expOcg} (transposeCW={transposeCW}, C={c})"
  if fat > 1 || wu > 3 || wu + f + fat != logNE then
    throw s!"{prefixMsg}: invalid neTile (WU={wu}, F={f}, fat={fat}, logNE={logNE})"

  let stripW := vStripW fat shPref
  let tmin := vStripW fat shMin
  if stripW < 8 || stripW > 256 || tmin < 8 || tmin > 256 then
    throw s!"{prefixMsg}: strip width T={stripW}, tmin={tmin} outside [8, 256]"

  if transposeCW then
    if f > 4 then
      throw s!"{prefixMsg}: T-mode F={f} exceeds maximum 4"
    let maxCov := (1 : Nat) <<< (f + ocg)
    if c > maxCov then
      throw s!"{prefixMsg}: T-mode C={c} exceeds channel-group coverage 2^(F+ocg)={maxCov} (F={f}, ocg={ocg})"
    let minShMax := vCoverMin w stripW fat
    if shMax < minShMax then
      throw s!"{prefixMsg}: T-mode shMax={shMax} < required coverMin(W={w}, T={stripW}, fat={fat})={minShMax}"

  -- 3. NE copy op & scale
  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  if wNeOp.value != neOpViewCopy then
    throw s!"{prefixMsg}: neOp {toHex wNeOp.value.toNat} != expected neOpViewCopy ({toHex neOpViewCopy.toNat})"
  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  if wNeScale.value != neScaleOne then
    throw s!"{prefixMsg}: neScale {toHex wNeScale.value.toNat} != expected neScaleOne ({toHex neScaleOne.toNat})"

  -- 4. Port configs
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "NE view" prefixMsg

  -- 5. Resolve DMA endpoints
  let mut dramAccs : Array VerifiedDramAccess := #[]
  let mut sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  if src1Cfg.isL2 && (batchN != 1 || dIn != 1) then
    throw s!"{prefixMsg}: L2-resident view src1 requires BatchN=1 and Din=1"
  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst false true true
    "L2-resident NE view src1" prefixMsg fun _ _ => pure ()

  if resIsL2 && (transposeCW || batchN != 1 || dIn != 1) then
    throw s!"{prefixMsg}: L2-resident view res requires !transposeCW, BatchN=1, and Din=1"
  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast false true true
    "L2-resident NE view res" prefixMsg fun slot _ => do
      if let some (s1Slot, .surface _, _) := src1DmaTarget? then
        if slot == s1Slot then
          throw s!"{prefixMsg}: output BAR slot {slot} aliases src1 BAR slot"

  -- 6. L2 staging geometry & <= 2 MiB capacity check
  let effT := if transposeCW then tmin else stripW
  let expSrcChs := 2 * min (alignUp w 8) (max effT 32)
  let expU := c * expSrcChs
  let expDU := dIn * expU
  let src1L2Acc ← vVerifySrc1L2Port task.writes src1Cfg.isL2 true false
    c h w expSrcChs expU expDU th "L2-resident NE view src1" prefixMsg
  let expDirect :=
    if transposeCW then !(9 <= c && c <= 16 && shMin == 0 && w < 32)
    else vIsDirect target fat shMax w
  let (rwStg, rchStg) := if transposeCW then (c, w) else (w, c)
  let expResChs := 2 * min (alignUp rwStg 8) (max stripW 32)
  let resL2Acc ← vVerifyResL2Port task.writes resIsL2 direct expDirect true true false
    c h w rchStg expResChs (vNeDirectResBytes f fat wu ocg) th "L2-resident NE view res" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 7. Verify DMA deps, formats, 64B alignment, and exact ane_hx_dma_tile bounds
  if let some (_, tgt, off) := src1DmaTarget? then
    let (dk, dd, resId, cap, _, lbl) ← vVerifySrcDmaHeader info task.writes tgt
      regSrc1Dep regSrc1DmaCfg regSrc1Fmt "src1Dep" "src1DmaCfg" "src1Fmt" taskId isFirst prefixMsg
    sync := { sync with src1DepKind := dk, src1DepDist := dd }
    if off % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: input DMA {lbl} base offset {toHex off} is not {vDmaLineBytes}-byte aligned"
    let inRowSt ← vCheckNeViewDmaStride task.writes h regSrc1DmaRowStride "src1DmaRowStride" "input DMA" prefixMsg
    let inPlaneSt ← vCheckNeViewDmaStride task.writes c regSrc1DmaPlaneStride "src1DmaPlaneStride" "input DMA" prefixMsg
    let inDSt ← vCheckNeViewDmaStride task.writes dIn regSrc1DmaDStride "src1DmaDStride" "input DMA" prefixMsg
    let inNSt ← vCheckNeViewDmaStride task.writes batchN regSrc1DmaNStride "src1DmaNStride" "input DMA" prefixMsg
    let rawInExt := 2 * w + (h - 1) * inRowSt + (c - 1) * inPlaneSt + (dIn - 1) * inDSt + (batchN - 1) * inNSt
    let alignedInEnd := alignUp (off + rawInExt) vDmaLineBytes
    if alignedInEnd > cap then
      throw s!"{prefixMsg}: input DMA ane_hx_dma_tile bound [{toHex off}, {toHex alignedInEnd}) exceeds {lbl} capacity {cap}"
    dramAccs := dramAccs.push { resource := resId, lo := off, hi := alignedInEnd, isWrite := false, port := .src1Dma }

  if let some (_, tgt, off) := resDmaTarget? then
    let (resId, cap, _, lbl) ← vVerifyResDmaHeader info task.writes tgt taskId direct prefixMsg
    if off % vDmaLineBytes != 0 then
      throw s!"{prefixMsg}: output DMA {lbl} base offset {toHex off} is not {vDmaLineBytes}-byte aligned"
    let resPlaneDim := if transposeCW then w else c
    let outRowSt ← vCheckNeViewDmaStride task.writes h regResDmaRowStride "resDmaRowStride" "output DMA" prefixMsg
    let outPlaneSt ← vCheckNeViewDmaStride task.writes resPlaneDim regResDmaPlaneStride "resDmaPlaneStride" "output DMA" prefixMsg
    let outDSt ← vCheckNeViewDmaStride task.writes dOut regResDmaDStride "resDmaDStride" "output DMA" prefixMsg
    let outNSt ← vCheckNeViewDmaStride task.writes batchN regResDmaNStride "resDmaNStride" "output DMA" prefixMsg
    -- Exact kernel ane_hx_dma_tile bound (evaluates using 0x14=Wout, 0x18=Hout, 0x1c=Cout, 0x20=Dout, 0x24=BatchN)
    let rawKernelOutExt := 2 * w + (h - 1) * outRowSt + (c - 1) * outPlaneSt + (dOut - 1) * outDSt + (batchN - 1) * outNSt
    let alignedKernelOutEnd := alignUp (off + rawKernelOutExt) vDmaLineBytes
    if alignedKernelOutEnd > cap then
      throw s!"{prefixMsg}: output DMA ane_hx_dma_tile bound [{toHex off}, {toHex alignedKernelOutEnd}) exceeds {lbl} capacity {cap}"
    -- Actual hardware write bound (exchanges C and W when transposeCW == true)
    let (rw, rch) := if transposeCW then (c, w) else (w, c)
    let outRowW := alignUp (2 * rw) vDmaLineBytes
    if !vNeViewDstNonOverlapping outRowW batchN outNSt rch outPlaneSt h outRowSt then
      throw s!"{prefixMsg}: output DMA strides overlap or undercut rowW={outRowW} (N={batchN}:{outNSt}, C={rch}:{outPlaneSt}, H={h}:{outRowSt})"
    let rawActualOutExt := 2 * rw + (h - 1) * outRowSt + (rch - 1) * outPlaneSt + (dOut - 1) * outDSt + (batchN - 1) * outNSt
    let alignedActualOutEnd := alignUp (off + rawActualOutExt) vDmaLineBytes
    if alignedActualOutEnd > cap then
      throw s!"{prefixMsg}: output DMA write range [{toHex off}, {toHex alignedActualOutEnd}) exceeds {lbl} capacity {cap}"
    let outCov := classifyStridedWriteCoverage batchN dOut rch h rw off outNSt outDSt outPlaneSt outRowSt
    dramAccs := dramAccs.push { resource := resId, lo := off, hi := alignedActualOutEnd, isWrite := true, port := .resDma, coverage := outCov }

  -- 8. Kernel stage, output stage, and strict mode-conditional register allowlist
  vVerifyKernelStageMulti task.writes taskId isLast false false prefixMsg
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regDin, regWout, regHout, regCout, regDout, regBatchN,
      regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
      regResCfg, regResBase, regNeOp, regNeScale
    ] ++
    vStdPortAllowedRegs isFirst isLast src1Cfg.isL2 resIsL2 direct true true ++
    (if isLast then #[regKernelStage] else #[])
  let barAllowed : Array Nat := vPortBarAllowed src1Cfg.isL2 resIsL2
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .neView
    engine := .ne
    isNeCompute := false
    isMultiBatch := batchN > 1
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

-- ============================================================================
-- Multi-Task Dynamic Runtime-Kernel NE MatMul Static Safety Verifier (S1-S4)
-- ============================================================================

/-- Independent static safety verifier for dynamic runtime-kernel NE `MatMul` tasks
    (`0x4900` bit 16 = `1`, `0x4904 = 0x00103c00`) reading runtime kernel `A` from an
    input surface or `BAR 3` scratch and activation `B` from DRAM or L2. -/
def verifyNeMatmulTaskMulti
    (taskCount : Nat) (hasPriorNe hasPriorPe : Bool)
    (info : HwxInfo) (task : DecodedTask) : Except String VerifiedTaskFootprint := do
  let target := info.target
  let prefixMsg := s!"task {task.taskIndex}"
  let isFirst := task.taskIndex == 0
  let isLast := task.taskIndex + 1 == taskCount

  -- 1. Verify 9-word or 10-word extended task header
  let (taskId, ene, h7, extProd?) ← vVerifyTaskHeader target task taskCount false false true prefixMsg
  let logNE := ene - 1

  -- 2. Reject duplicate writes
  vCheckNoDuplicateWrites task.writes prefixMsg

  -- 3. Decode common dimensions, convCfg, TH, neCommon, neTile, targetCfg
  let dims ← vDecodeCommonDims task.writes
  let (n, hin, k, wout, hout, m, th) :=
    (dims.win, dims.hin, dims.cin, dims.wout, dims.hout, dims.cout, dims.th)
  let b ← vDecodeOptDim16 task.writes regBatchN "BatchN"
  let cfg ← vDecodeConvCfg task.writes
  let wNeCommon ← requireDecodedWrite task.writes regNeCommon "neCommon"
  let wNeTile ← requireDecodedWrite task.writes regNeTile "neTile"
  let wTargetCfg ← requireDecodedWrite task.writes regTargetCfg "targetCfg"

  if hin != 1 || hout != 1 then
    throw s!"{prefixMsg}: neMatmul requires Hin=1 and Hout=1, got Hin={hin}, Hout={hout}"
  if n == 0 || wout != n then
    throw s!"{prefixMsg}: neMatmul requires Win == Wout >= 1 (got Win={n}, Wout={wout})"
  if k == 0 || m == 0 || b == 0 then
    throw s!"{prefixMsg}: neMatmul requires B >= 1, M >= 1, K >= 1 (got B={b}, M={m}, K={k})"
  if m > 16 then
    throw s!"{prefixMsg}: neMatmul ocg=0 task Cout={m} exceeds 16 chunk slots (slice M > 16 into Mi <= 16 tasks)"
  if th != 1 then
    throw s!"{prefixMsg}: neMatmul requires TH=1 (Hin=1), got TH={th}"

  if cfg.kw != 1 || cfg.kh != 1 || cfg.sx != 1 || cfg.sy != 1 || cfg.pl != 0 || cfg.pt != 0 || cfg.hx != 1 || cfg.vy != 1 then
    throw s!"{prefixMsg}: neMatmul convCfg {toHex cfg.raw.toNat} must encode 1x1 stride-1"

  if wTargetCfg.value != targetCfgValue target then
    throw s!"{prefixMsg}: targetCfg {toHex wTargetCfg.value.toNat} != expected {toHex (targetCfgValue target).toNat}"

  let isDyn : Bool := m * b > 1
  let lo2 := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "lo2").toNat
  let shPref := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "shPref").toNat
  let shMin := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "shMin").toNat
  let shMax := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "shMax").toNat
  let f := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "F").toNat
  let dynBit := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "dynKern").toNat

  let expLo2 := if alignUp n 8 <= 64 then 1 else 0
  if lo2 != expLo2 then
    throw s!"{prefixMsg}: neMatmul common lo2={lo2} != expected {expLo2} for N={n}"
  let expDyn := if isDyn then 1 else 0
  if dynBit != expDyn then
    throw s!"{prefixMsg}: neMatmul common dynKern={dynBit} != expected {expDyn} (M={m}, B={b})"
  if shMin != shPref || shPref > shMax || shMax > 1 then
    throw s!"{prefixMsg}: neMatmul invalid shifts (shPref={shPref}, shMin={shMin}, shMax={shMax})"

  let ocg := (← decodeFieldChecked neTileLayout wNeTile.value "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout wNeTile.value "WU").toNat
  if ocg != 0 || fat != 0 || wu != 0 then
    throw s!"{prefixMsg}: neMatmul requires ocg=0, fat=0, WU=0 (got ocg={ocg}, fat={fat}, WU={wu})"
  if f > 4 || logNE != f then
    throw s!"{prefixMsg}: neMatmul requires F <= 4 and logNE == F (got F={f}, logNE={logNE})"
  if ((1 : Nat) <<< f) < m || (f > 0 && ((1 : Nat) <<< (f - 1)) >= m) then
    throw s!"{prefixMsg}: neMatmul invalid F={f} for M={m} (2^F={(1 : Nat) <<< f} must be minimal >= M)"

  let stripW := vStripW 0 shPref
  if stripW < 8 || stripW > 256 then
    throw s!"{prefixMsg}: neMatmul strip width T={stripW} outside [8, 256]"
  let minShMax := vCoverMin n stripW 0
  if shMax < minShMax then
    throw s!"{prefixMsg}: neMatmul shMax={shMax} < required coverMin(N={n}, T={stripW}, fat=0)={minShMax}"

  -- 4. Verify NE config, op, and finite fp16 scale
  let wNeCfg ← requireDecodedWrite task.writes regNeCfg "neCfg"
  let neCfgDyn ← decodeFieldChecked (neMatmulCfgLayout target) wNeCfg.value "dynKern"
  if neCfgDyn != 1 then
    throw s!"{prefixMsg}: neMatmul neCfg {toHex wNeCfg.value.toNat} must set dynKern=1 ({toHex (neCfgDynValue target).toNat})"

  let wNeOp ← requireDecodedWrite task.writes regNeOp "neOp"
  if wNeOp.value != neOpMatmul then
    throw s!"{prefixMsg}: neMatmul neOp {toHex wNeOp.value.toNat} != expected {toHex neOpMatmul.toNat}"

  let wNeScale ← requireDecodedWrite task.writes regNeScale "neScale"
  let scaleVal ← decodeFieldChecked neScaleLayout wNeScale.value "val"
  if (scaleVal &&& 0x7c00) == 0x7c00 then
    throw s!"{prefixMsg}: neMatmul neScale {toHex scaleVal.toNat} must be finite fp16"

  -- 5. Verify kernelStage (0x5500), including H17 bit 10 (h17Dyn)
  let wKs ← requireDecodedWrite task.writes regKernelStage "kernelStage"
  let ksSparse ← decodeFieldChecked kernelStageDynLayout wKs.value "sparse"
  let ksEn ← decodeFieldChecked kernelStageDynLayout wKs.value "kernEn"
  let ksLast ← decodeFieldChecked kernelStageDynLayout wKs.value "isLast"
  let ksCfg ← decodeFieldChecked kernelStageDynLayout wKs.value "kernCfg"
  let ksH17Dyn ← decodeFieldChecked kernelStageDynLayout wKs.value "h17Dyn"
  let ksStage ← decodeFieldChecked kernelStageDynLayout wKs.value "stage"
  if ksSparse != 0 then
    throw s!"{prefixMsg}: neMatmul kernelStage sparse={ksSparse} must be 0"
  if ksEn != 1 || ksCfg != 1 then
    throw s!"{prefixMsg}: neMatmul kernelStage must set kernEn=1 and kernCfg=1 ({toHex wKs.value.toNat})"
  let expKsLast : UInt32 := if isLast then 1 else 0
  if ksLast != expKsLast then
    throw s!"{prefixMsg}: neMatmul kernelStage isLast={ksLast} != expected {expKsLast}"
  if taskId + 1 > 255 then
    throw s!"{prefixMsg}: neMatmul taskId={taskId} overflows 8-bit kernelStage stage={taskId + 1}"
  if ksStage.toNat != taskId + 1 then
    throw s!"{prefixMsg}: neMatmul kernelStage stage={ksStage} != expected {taskId + 1}"
  let expH17Dyn : UInt32 := if target.profile.dynKernelStageBit && isDyn then 1 else 0
  if ksH17Dyn != expH17Dyn then
    throw s!"{prefixMsg}: neMatmul kernelStage h17Dyn={ksH17Dyn} != expected {expH17Dyn} for {target.name} (dynKern={isDyn})"

  -- 6. Verify kernelBaseLo/Hi (0x5510/0x5514), produced vs external-input mode, and extended header consistency
  let (kSlot, kTarget, kOff, _) ←
    resolveBasePair info task.writes regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" prefixMsg
  if kOff % vDmaLineBytes != 0 then
    throw s!"{prefixMsg}: neMatmul kernelBaseLo offset {toHex kOff} is not {vDmaLineBytes}-byte aligned"

  let (produced, kRes, kCap, kLbl) ← match kTarget with
    | .surface s =>
      if s.direction != .input then
        throw s!"{prefixMsg}: neMatmul kernelBase BAR slot {kSlot} bound to non-input surface '{s.shortName}'"
      pure (false, BarResource.surface (findSurfaceIndex info s) s.shortName, min s.span.toNat s.sect.size.toNat, s!"surface '{s.shortName}'")
    | .scratch sc =>
      if kSlot != barSlotScratch then
        throw s!"{prefixMsg}: neMatmul scratch kernelBase must use BAR slot {barSlotScratch}, got {kSlot}"
      if isFirst then
        throw s!"{prefixMsg}: first task cannot read uninitialized BAR 3 scratch kernel"
      pure (true, BarResource.scratch, sc.size.toNat, "scratch (__DATA,__bss)")
    | .kernel _ =>
      throw s!"{prefixMsg}: neMatmul kernelBase cannot reference static __KERN_0"
    | .configZero =>
      throw s!"{prefixMsg}: neMatmul kernelBase BAR slot {kSlot} has zero VM base"

  if produced && extProd?.isNone then
    throw s!"{prefixMsg}: scratch-produced neMatmul kernel requires 10-word extended header (hdr8 bit 1)"
  if !produced && extProd?.isSome then
    throw s!"{prefixMsg}: external-input neMatmul kernel forbids 10-word extended header (hdr8 bit 1)"

  -- 7. Verify chunkSize <= 64 KiB, kernelBatchStride, kernelRoundStride, chunk slot table, and kernel DMA bounds
  let chunkSize := alignUp (2 * k) vDmaLineBytes
  if chunkSize == 0 || chunkSize > vMaxKernelChunkBytes then
    throw s!"{prefixMsg}: neMatmul chunkSize={chunkSize}B exceeds hardware limit {vMaxKernelChunkBytes}B (64 KiB)"

  let kBatchSt ←
    if b > 1 then
      let wBs ← requireDecodedWrite task.writes regKernelBatchStride "kernelBatchStride"
      let bs := wBs.value.toNat
      if bs < m * chunkSize || bs % chunkSize != 0 then
        throw s!"{prefixMsg}: neMatmul kernelBatchStride={bs} must be >= M*chunkSize ({m * chunkSize}) and a multiple of chunkSize ({chunkSize})"
      pure bs
    else
      vCheckOmitted task.writes #[(regKernelBatchStride, "kernelBatchStride")] "neMatmul B=1" prefixMsg
      pure (m * chunkSize)

  if isDyn then
    let wRs ← requireDecodedWrite task.writes regKernelRoundStride "kernelRoundStride"
    let expRs := (if m > 1 then m else b) * chunkSize
    if wRs.value.toNat != expRs then
      throw s!"{prefixMsg}: neMatmul kernelRoundStride={wRs.value} != expected {expRs}"
  else
    vCheckOmitted task.writes #[(regKernelRoundStride, "kernelRoundStride")] "neMatmul M*B=1" prefixMsg

  if !produced then
    match ← resolveBarTarget info barSlotConfigZero with
    | .configZero => pure ()
    | _ => throw s!"{prefixMsg}: BAR slot {barSlotConfigZero} must have VM base 0"

  let numSlots := m
  let mut allEnabledKeepLive : Bool := true
  for s in [:16] do
    let slotW? := findDecodedWrite task.writes (regChunkSlot s)
    let offW? := findDecodedWrite task.writes (regChunkOffset s)
    let sizeW? := findDecodedWrite task.writes (regChunkSize s)
    if s < numSlots then
      let some sw := slotW?
        | throw s!"{prefixMsg}: neMatmul missing required active chunk slot {s} ({toHex (regChunkSlot s)})"
      let some ow := offW?
        | throw s!"{prefixMsg}: neMatmul missing chunkOffset[{s}] ({toHex (regChunkOffset s)})"
      let some szw := sizeW?
        | throw s!"{prefixMsg}: neMatmul missing chunkSize[{s}] ({toHex (regChunkSize s)})"
      let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
      let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
      let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
      let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
      let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
      if en != 1 then
        throw s!"{prefixMsg}: neMatmul active chunk slot {s} must set enable=1"
      if slotTask.toNat != taskId then
        throw s!"{prefixMsg}: neMatmul chunk slot {s} task={slotTask} != header taskId={taskId}"
      if !produced then
        if on20 != 1 || prodBit != 0 || keepLiveBit != 0 then
          throw s!"{prefixMsg}: external-input neMatmul chunk slot {s} must encode 0x21 (got {toHex sw.value.toNat})"
        if sw.barSlot != some barSlotConfigZero then
          throw s!"{prefixMsg}: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must use BAR slot {barSlotConfigZero} config relocation"
        if sw.recordLen != 1 then
          throw s!"{prefixMsg}: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must be a single-word BAR slot {barSlotConfigZero} record (got {sw.recordLen} words)"
      else
        if on20 != 0 || prodBit != 1 then
          throw s!"{prefixMsg}: scratch-produced neMatmul chunk slot {s} must encode 0x41/0xc1 (got {toHex sw.value.toNat})"
        if keepLiveBit == 1 && isLast then
          throw s!"{prefixMsg}: scratch-produced neMatmul chunk slot {s} cannot set keepLive (0x80) on final task"
        if sw.barSlot.isSome then
          throw s!"{prefixMsg}: scratch-produced neMatmul chunk slot {s} must be a plain register write (not BAR relocated)"
      if keepLiveBit != 1 then
        allEnabledKeepLive := false
      let expOff := s * chunkSize
      if ow.value.toNat != expOff then
        throw s!"{prefixMsg}: neMatmul chunkOffset[{s}]={ow.value} != expected {expOff}"
      if szw.value.toNat != chunkSize then
        throw s!"{prefixMsg}: neMatmul chunkSize[{s}]={szw.value} != expected {chunkSize}"
    else
      if offW?.isSome || sizeW?.isSome then
        throw s!"{prefixMsg}: neMatmul inactive chunk slot {s} must omit offset/size registers"
      match slotW? with
      | none =>
        if !isFirst then
          throw s!"{prefixMsg}: neMatmul taskId > 0 must explicitly disable unused chunk slot {s} ({toHex (regChunkSlot s)}) to prevent carry-over"
      | some sw =>
        if sw.barSlot.isSome then
          throw s!"{prefixMsg}: neMatmul disabled chunk slot {s} must be a plain register write"
        let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
        let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
        let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
        let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
        let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
        if en != 0 || on20 != 1 || prodBit != 0 || keepLiveBit != 0 || slotTask.toNat != taskId then
          throw s!"{prefixMsg}: neMatmul disabled chunk slot {s} invalid encoding {toHex sw.value.toNat}"

  let kEnd := kOff + (if b > 1 then (b - 1) * kBatchSt else 0) + m * chunkSize
  if m * chunkSize == 0 || kEnd > kCap then
    throw s!"{prefixMsg}: neMatmul kernel DMA range [{toHex kOff}, {toHex kEnd}) exceeds {kLbl} capacity {kCap}"

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if b > 1 && kBatchSt > m * chunkSize then
    for bIdx in [:b] do
      let lo := kOff + bIdx * kBatchSt
      let hi := lo + m * chunkSize
      dramAccs := dramAccs.push {
        resource := kRes
        lo := lo
        hi := hi
        isWrite := false
        port := .kernel
      }
  else
    dramAccs := dramAccs.push {
      resource := kRes
      lo := kOff
      hi := kOff + b * m * chunkSize
      isWrite := false
      port := .kernel
    }

  -- 8. Decode L2/DMA port configs for src1 (B) and res (Y)
  let (src1Cfg, resIsL2, direct, _) ← vDecodeStdPortCfgs task.writes isFirst isLast hasPriorNe hasPriorPe "neMatmul" prefixMsg
  if (src1Cfg.isL2 || resIsL2) && b != 1 then
    throw s!"{prefixMsg}: L2-resident neMatmul requires B=1 (got B={b})"

  let mut sync : TaskSyncInfo := vInitSrc1Sync src1Cfg

  -- 9. Resolve DMA targets for src1 (B) and res (Y)
  let src1DmaTarget? ← vResolveSrc1Port info task.writes src1Cfg.isL2 isFirst false false true
    "L2-resident neMatmul src1" prefixMsg fun _ s => do
      if s.height.toNat != 1 || s.width.toNat != n then
        throw s!"{prefixMsg}: neMatmul src1 surface '{s.shortName}' dims (H={s.height}, W={s.width}) incompatible with (H=1, W={n})"

  let resDmaTarget? ← vResolveResPort info task.writes resIsL2 isLast false false true
    "L2-resident neMatmul res" prefixMsg fun _ s => do
      if s.height.toNat != 1 || s.width.toNat != n then
        throw s!"{prefixMsg}: neMatmul res surface '{s.shortName}' dims (H={s.height}, W={s.width}) incompatible with (H=1, W={n})"

  -- 10. L2 staging geometry & <= 2 MiB capacity check
  let src1L2Acc ←
    if src1Cfg.isL2 then
      vVerifyNeMatmulL2Resident task.writes b k n
        regSrc1Base regSrc1ChanStride regSrc1RowStride regSrc1RowBytesA regSrc1RowBytesB
        "src1Base" "src1ChanStride" "src1RowStride" "src1RowBytesA" "src1RowBytesB" "K"
        "L2-resident neMatmul src1 B=1" prefixMsg false .src1L2
    else
      let expChs := 2 * min (alignUp n 8) (max stripW 32)
      vVerifySrc1L2Port task.writes false false false k 1 n expChs (k * expChs) (k * expChs) 1
        "L2-resident neMatmul src1 B=1" prefixMsg
  let resL2Acc ←
    if resIsL2 then
      vVerifyNeMatmulL2Resident task.writes b m n
        regResBase regResChanStride regResRowStride regResRowBytesA regResRowBytesB
        "resBase" "resChanStride" "resRowStride" "resRowBytesA" "resRowBytesB" "M"
        "L2-resident neMatmul res B=1" prefixMsg true .resL2
    else
      if !direct then
        throw s!"{prefixMsg}: staged neMatmul (direct=false) is not supported"
      vVerifyResL2Port task.writes false direct (vIsDirect target 0 shMax n) true false false
        m 1 n m 0 (vNeDirectResBytes f fat wu 0) 1 "L2-resident neMatmul res B=1" prefixMsg
  let l2Accs : Array VerifiedL2Access := #[src1L2Acc, resL2Acc]

  vCheckTaskL2Accesses l2Accs prefixMsg

  -- 11. Verify DMA deps, formats, strides, and exact bounds for src1 (B) and res (Y)
  let rowBN := alignUp (2 * n) vDmaLineBytes
  if let some (_, tgt, off) := src1DmaTarget? then
    let (dk, dd, resId, cap, _, lbl) ← vVerifySrcDmaHeader info task.writes tgt
      regSrc1Dep regSrc1DmaCfg regSrc1Fmt "src1Dep" "src1DmaCfg" "src1Fmt" taskId isFirst prefixMsg
    sync := { sync with src1DepKind := dk, src1DepDist := dd }
    let (_, _, inExt) ← vVerifyNeMatmulDmaStrides task.writes b k n off cap vDmaLineBytes
      regSrc1DmaRowStride regSrc1DmaPlaneStride regSrc1DmaNStride
      "src1DmaRowStride" "src1DmaPlaneStride" "src1DmaNStride" "K" "input DMA" lbl prefixMsg
    dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + inExt, isWrite := false, port := .src1Dma }

  if let some (_, tgt, off) := resDmaTarget? then
    let (resId, cap, _, lbl) ← vVerifyResDmaHeader info task.writes tgt taskId direct prefixMsg
    let (outPlaneSt, outNSt, outExt) ← vVerifyNeMatmulDmaStrides task.writes b m n off cap rowBN
      regResDmaRowStride regResDmaPlaneStride regResDmaNStride
      "resDmaRowStride" "resDmaPlaneStride" "resDmaNStride" "M" "output DMA" lbl prefixMsg
    if b > 1 && outPlaneSt == rowBN && outNSt > m * rowBN then
      for bIdx in [:b] do
        let lo := off + bIdx * outNSt
        let hi := lo + m * rowBN
        dramAccs := dramAccs.push {
          resource := resId
          lo := lo
          hi := hi
          isWrite := true
          port := .resDma
          coverage := .dense lo hi
        }
    else
      let outCov := classifyStridedWriteCoverage b 1 m 1 n off outNSt 0 outPlaneSt rowBN
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + outExt, isWrite := true, port := .resDma, coverage := outCov }

  -- Reject pairwise intra-task BAR 3 scratch read/write or write/write overlap
  for idx1 in [:dramAccs.size] do
    for idx2 in [idx1 + 1 : dramAccs.size] do
      let a := dramAccs[idx1]!
      let bAcc := dramAccs[idx2]!
      if a.resource == .scratch && bAcc.resource == .scratch && (a.isWrite || bAcc.isWrite) &&
         a.lo < bAcc.hi && bAcc.lo < a.hi then
        throw s!"{prefixMsg}: intra-task BAR 3 scratch overlap between {a.port.name} [{toHex a.lo}, {toHex a.hi}) and {bAcc.port.name} [{toHex bAcc.lo}, {toHex bAcc.hi})"

  -- 12. Output stage and strict mode-conditional register allowlist
  vVerifyOutputStageMulti task.writes taskId isLast prefixMsg

  let chunkRegs : Array Nat := Id.run do
    let mut r : Array Nat := #[]
    for s in [:16] do
      if s < numSlots then
        r := r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]
      else if !isFirst || (findDecodedWrite task.writes (regChunkSlot s)).isSome then
        r := r.push (regChunkSlot s)
    pure r
  let allowed : Array Nat :=
    #[
      regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
      regConvCfg, regTH, regNeCommon, regNeTile, regTargetCfg,
      regSrc1Cfg, regSrc1Base,
      regResCfg, regResBase,
      regNeCfg, regNeOp, regNeScale,
      regKernelStage, regKernelBaseLo, regKernelBaseHi
    ] ++
    (if b > 1 then #[regKernelBatchStride] else #[]) ++
    (if isDyn then #[regKernelRoundStride] else #[]) ++
    (if isFirst then #[regSrc2Cfg] else #[]) ++
    (if src1Cfg.isL2 then #[regSrc1ChanStride, regSrc1RowStride]
     else #[regSrc1ChanStride, regSrc1RowStride] ++ vSrc1DmaAllowedRegs false true) ++
    (if resIsL2 then #[regResChanStride, regResRowStride]
     else vResDmaAllowedRegs false true) ++
    (if isLast then vOutStageRegs else #[]) ++
    chunkRegs
  let barAllowed : Array Nat :=
    #[regKernelBaseLo, regKernelBaseHi] ++
    vPortBarAllowed src1Cfg.isL2 resIsL2 ++
    (if !produced then Array.ofFn (n := numSlots) fun s => regChunkSlot s.val else #[])
  vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] prefixMsg

  pure {
    taskIndex := task.taskIndex
    kind := .neMatmul
    engine := .ne
    isNeCompute := true
    isMultiBatch := b > 1
    liveL2Mask := h7
    extProducerTask := extProd?
    scratchKernelKeepLive := allEnabledKeepLive && numSlots > 0
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := sync
  }

-- ============================================================================
-- S5: Independent Whole-Program Multi-Task Happens-Before & Hazard Checker
-- ============================================================================

/-- Return `true` iff half-open intervals `[lo1, hi1)` and `[lo2, hi2)` overlap. -/
def vIntervalsOverlap (lo1 hi1 lo2 hi2 : Nat) : Bool :=
  lo1 < hi2 && lo2 < hi1

/-- Insert a half-open interval `(lo, hi)` into a list sorted ascending by `lo`. -/
def insertInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | hd :: tl =>
    if iv.1 <= hd.1 then iv :: hd :: tl
    else hd :: insertInterval iv tl

/-- Insertion-sort a list of half-open intervals ascending by start address `lo`. -/
def sortIntervals : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | hd :: tl => insertInterval hd (sortIntervals tl)

/-- Sweep contiguous coverage frontier starting from `cur` across intervals `ivs`. -/
def sweepCover : List (Nat × Nat) → Nat → Nat
  | [], cur => cur
  | (a, b) :: rest, cur =>
    if a <= cur then
      sweepCover rest (max cur b)
    else
      cur

/-- Return `true` iff the union of half-open intervals `ivs` covers `[lo, hi)` completely. -/
def intervalsCover (ivs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  if lo >= hi then true
  else sweepCover (sortIntervals ivs) lo >= hi

/-- Check whether periodic inner-block intervals `innerIvs` cover `[0, outerStride)` with
    `outerCount > 0` and `outerStride > 0`, yielding the dense combined byte range
    `[outerBase, outerBase + outerCount * outerStride)`. -/
def periodicGroupCovered
    (outerBase outerCount outerStride : Nat) (innerIvs : List (Nat × Nat)) : Option (Nat × Nat) :=
  if outerCount > 0 && outerStride > 0 && intervalsCover innerIvs 0 outerStride then
    some (outerBase, outerBase + outerCount * outerStride)
  else
    none

/-- Collect non-empty `.dense` intervals from `covs`. -/
def collectDenseCoverages : List WriteCoverage → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | .dense lo hi :: rest, acc =>
    collectDenseCoverages rest (if lo < hi then (lo, hi) :: acc else acc)
  | _ :: rest, acc => collectDenseCoverages rest acc

/-- Collect distinct `(outerCount, outerStride)` keys from positive `.periodic` entries in `covs`. -/
def collectPeriodicKeys : List WriteCoverage → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | .periodic _ innerLen outerCount outerStride :: rest, acc =>
    if innerLen > 0 && outerCount > 0 && outerStride > 0 then
      let key := (outerCount, outerStride)
      let acc' := if acc.contains key then acc else acc ++ [key]
      collectPeriodicKeys rest acc'
    else
      collectPeriodicKeys rest acc
  | _ :: rest, acc => collectPeriodicKeys rest acc

/-- Filter `.periodic` entries matching `(outerCount, outerStride)` and sort `(start, innerLen)` ascending. -/
def filterSortPeriodicGroup (outerCount outerStride : Nat) :
    List WriteCoverage → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | .periodic st len oc os :: rest, acc =>
    let acc' :=
      if len > 0 && oc > 0 && os > 0 && oc == outerCount && os == outerStride then
        insertInterval (st, len) acc
      else
        acc
    filterSortPeriodicGroup outerCount outerStride rest acc'
  | _ :: rest, acc => filterSortPeriodicGroup outerCount outerStride rest acc

/-- Cluster sorted `(start, innerLen)` periodic entries into contiguous `outerStride` windows
    and emit covered dense intervals via `periodicGroupCovered`. -/
def clusterPeriodicSorted (outerCount outerStride : Nat) :
    List (Nat × Nat) → Option Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], none, _, acc => acc
  | [], some base, curInner, acc =>
    match periodicGroupCovered base outerCount outerStride curInner with
    | some iv => iv :: acc
    | none => acc
  | (st, len) :: rest, none, _, acc =>
    if len <= outerStride then
      clusterPeriodicSorted outerCount outerStride rest (some st) [(0, len)] acc
    else
      clusterPeriodicSorted outerCount outerStride rest none [] acc
  | (st, len) :: rest, some base, curInner, acc =>
    if st >= base + outerStride then
      let acc' := match periodicGroupCovered base outerCount outerStride curInner with
        | some iv => iv :: acc
        | none => acc
      if len <= outerStride then
        clusterPeriodicSorted outerCount outerStride rest (some st) [(0, len)] acc'
      else
        clusterPeriodicSorted outerCount outerStride rest none [] acc'
    else
      let rel := st - base
      if rel + len <= outerStride then
        clusterPeriodicSorted outerCount outerStride rest (some base) ((rel, rel + len) :: curInner) acc
      else
        clusterPeriodicSorted outerCount outerStride rest (some base) curInner acc

/-- Process all periodic `(outerCount, outerStride)` keys against `covs`. -/
def collectPeriodicCoverages (covs : List WriteCoverage) :
    List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (outerCount, outerStride) :: rest, acc =>
    let group := filterSortPeriodicGroup outerCount outerStride covs []
    let acc' := clusterPeriodicSorted outerCount outerStride group none [] acc
    collectPeriodicCoverages covs rest acc'

/-- Convert exact `WriteCoverage` descriptors into guaranteed-written dense byte intervals:
    - `.dense lo hi` emits `(lo, hi)` directly;
    - `.periodic start innerLen outerCount outerStride` entries with matching `(outerCount, outerStride)`
      are clustered by `start` within one `outerStride` window and emit `(clusterBase, clusterBase + outerCount * outerStride)`
      iff `periodicGroupCovered` proves `[0, outerStride)` is completely covered;
    - `.sparse` contributes nothing. -/
def effectiveCoveredIntervals (covs : List WriteCoverage) : List (Nat × Nat) :=
  let denseIvs := collectDenseCoverages covs []
  let keys := collectPeriodicKeys covs []
  collectPeriodicCoverages covs keys denseIvs

/-- Return the largest task index `< i` running on engine `eng`, or `none`. -/
def vLatestEngBefore (fps : Array VerifiedTaskFootprint) (eng : Engine) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
    match fps[i]? with
    | some fp => if fp.engine == eng then some i else vLatestEngBefore fps eng i
    | none => vLatestEngBefore fps eng i

/-- Return `true` iff `ti.src1Dma` reads a DRAM range overlapping a DRAM write in `tj`. -/
def vSrc1DramReadsFromWrite (tj ti : VerifiedTaskFootprint) : Bool :=
  ti.dramAccesses.any fun b =>
    b.port == .src1Dma &&
      tj.dramAccesses.any fun a =>
        a.isWrite && a.resource == b.resource && vIntervalsOverlap a.lo a.hi b.lo b.hi

/-- Direct whole-task happens-before edge `stepHB(j, i)` (`j < i`), strictly forward.
    Whole-task DRAM-drain happens-before is established ONLY by explicit `0x4104` (`src1`) wait bits. -/
def stepHB (fps : Array VerifiedTaskFootprint) (j i : Nat) : Bool :=
  if !(j < i && i < fps.size) then
    false
  else
    let tj := fps[j]!
    let ti := fps[i]!
    let latestPe := vLatestEngBefore fps .pe i
    -- 1. wait5 (whole-task wait for all earlier NE tasks via 0x4104 bit 5)
    let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
    -- 2. waitPE (whole-task wait for latest earlier PE task via 0x4104 bit 22)
    let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
    w5 || wPe

/-- Direct L2-only happens-before edge `stepHBL(j, i)` (`j < i`), strictly forward.
    Note: NE→NE same-engine `poNe` does not hold tail-first L2 reads on M4/M5 silicon,
    so only whole-task `stepHB` and PE→PE `poPe` are included here. -/
def stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat) : Bool :=
  if !(j < i && i < fps.size) then
    false
  else
    stepHB fps j i ||
      (fps[i]!.engine == .pe && vLatestEngBefore fps .pe i == some j)

/-- Tail-recursive O(N) helper for `vLatestEngArrays`. -/
def vLatestEngArraysAux (fps : Array VerifiedTaskFootprint) (n i : Nat)
    (lastNe lastPe : Option Nat)
    (neArr peArr : Array (Option Nat)) :
    Array (Option Nat) × Array (Option Nat) :=
  if _ : i < n then
    let neArr' := neArr.push lastNe
    let peArr' := peArr.push lastPe
    let (lastNe', lastPe') := match fps[i]? with
      | some fp =>
        match fp.engine with
        | .ne => (some i, lastPe)
        | .pe => (lastNe, some i)
      | none => (lastNe, lastPe)
    vLatestEngArraysAux fps n (i + 1) lastNe' lastPe' neArr' peArr'
  else
    (neArr, peArr)
termination_by n - i

/-- Precompute `(latestNeBefore, latestPeBefore)` in O(N) time for all `i < fps.size`. -/
def vLatestEngArrays (fps : Array VerifiedTaskFootprint) : Array (Option Nat) × Array (Option Nat) :=
  vLatestEngArraysAux fps fps.size 0 none none (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)

/-- Build transitive-closure reachability tables `(hbTbl, hblTbl)` for `stepHB` and `stepHBL`
    by precomputing the direct-edge boolean matrices in O(N^2) time before running `reachTable`. -/
def buildHBReachTables (fps : Array VerifiedTaskFootprint) : Array (Array Bool) × Array (Array Bool) :=
  let n := fps.size
  let (_, latestPeArr) := vLatestEngArrays fps
  let hbMat : Array (Array Bool) := Array.ofFn (n := n) fun iFin =>
    let i := iFin.val
    let ti := fps[i]!
    let latestPe := latestPeArr[i]!
    Array.ofFn (n := i) fun jFin =>
      let j := jFin.val
      let tj := fps[j]!
      let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
      let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
      w5 || wPe
  let hblMat : Array (Array Bool) := Array.ofFn (n := n) fun iFin =>
    let i := iFin.val
    let ti := fps[i]!
    let latestPe := latestPeArr[i]!
    let hbRow := hbMat[i]!
    Array.ofFn (n := i) fun jFin =>
      let j := jFin.val
      hbRow[j]! || (ti.engine == .pe && latestPe == some j)
  let hbStep := fun j i => if j < i && i < n then (hbMat[i]!)[j]! else false
  let hblStep := fun j i => if j < i && i < n then (hblMat[i]!)[j]! else false
  (reachTable hbStep n, reachTable hblStep n)

/-- Run a fallible check `f` over every index `i` in `[lo, hi)` in ascending order. -/
def checkRange (lo hi : Nat) (f : Nat → Except String Unit) : Except String Unit :=
  if _ : lo < hi then
    match f lo with
    | .ok () => checkRange (lo + 1) hi f
    | .error e => .error e
  else
    .ok ()
termination_by hi - lo

/-- Phase 1 of S5: live L2-resident integrity & exact `header[7]` (`liveL2Mask`) validation. -/
def verifyL2LiveIntegrity (fps : Array VerifiedTaskFootprint) : Except String Unit := do
  let n := fps.size
  let mut resL2Spans : Array (Nat × Nat × Nat × Option Nat) := #[]
  for i in [:n] do
    for a in fps[i]!.l2Accesses do
      if a.role == .resL2 then
        resL2Spans := resL2Spans.push (i, a.lo, a.hi, none)

  for i in [:n] do
    let ti := fps[i]!
    for b in ti.l2Accesses do
      if b.role == .src1L2 || b.role == .src2L2 then
        let mut latestWriter? : Option (Nat × VerifiedL2Access) := none
        for k in [:i] do
          let tk := fps[k]!
          for a in tk.l2Accesses do
            if a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi then
              latestWriter? := some (k, a)
        match latestWriter? with
        | none =>
          throw s!"S5 L2 integrity: task {i} {b.role.name} [{toHex b.lo}, {toHex b.hi}) has no prior L2 producer"
        | some (p, a) =>
          let bEnd := if b.readEnd > 0 then b.readEnd else b.hi
          if a.role != .resL2 || a.lo > b.lo || bEnd > a.hi then
            throw s!"S5 L2 integrity: task {i} {b.role.name} [{toHex b.lo}, {toHex bEnd}) was overwritten while live by task {p} {a.role.name} [{toHex a.lo}, {toHex a.hi})"
          for idx in [:resL2Spans.size] do
            let (rp, rlo, rhi, rlast?) := resL2Spans[idx]!
            if rp == p && rlo == a.lo && rhi == a.hi then
              let newLast := match rlast? with | some prev => max prev i | none => i
              resL2Spans := resL2Spans.set! idx (rp, rlo, rhi, some newLast)

  let mut liveL2Intervals : Array (Nat × Nat × Nat × Nat) := #[]
  for (rp, rlo, rhi, rlast?) in resL2Spans do
    match rlast? with
    | none =>
      throw s!"S2/S5 dead L2-resident write: task {rp} resL2 [{toHex rlo}, {toHex rhi}) has no matching L2 consumer"
    | some lastC =>
      liveL2Intervals := liveL2Intervals.push (rp, rlo, rhi, lastC)

  if n > 1 then
    for i in [:n - 1] do
      let mut expMask : UInt32 := 0
      for (rp, rlo, rhi, lastC) in liveL2Intervals do
        if rp <= i && i <= lastC then
          expMask := expMask ||| l2BlockMask rlo rhi
      let gotMask := fps[i]!.liveL2Mask
      if gotMask != expMask then
        throw s!"S2 header[7] liveL2Mask mismatch on task {i}: got {toHex gotMask.toNat}, expected {toHex expMask.toNat}"

/-- Access-level NE-compute `src1Dma` whole-task `0x4d00 depKind = 1, depDist = 0` barrier
    predicate for task pair `(k, i)`. Required on M4/M5 silicon because `0x4104` wait bits
    and `depKind = 2` / `depDist > 0` do not reliably hold an NE compute task's `src1Dma`. -/
def vNeComputeSrc1Barrier (fps : Array VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (k i : Nat) : Bool :=
  let ti := fps[i]!
  ti.engine == .ne && ti.isNeCompute &&
  ti.sync.hasSrc1Dma &&
  ti.sync.src1DepKind == 1 &&
  ti.sync.src1DepDist == 0 &&
  hbEq k (i - 1)

/-- Access-level `src1Dma` `depKind` RAW barrier predicate for non-NE-compute task pair `(k, i)`. -/
def vDramRawKind (fps : Array VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (k i : Nat) : Bool :=
  let ti := fps[i]!
  !(ti.engine == .ne && ti.isNeCompute) &&
  ti.sync.hasSrc1Dma &&
  (ti.sync.src1DepKind == 1 || ti.sync.src1DepKind == 2) &&
  ti.sync.src1DepDist == 0 &&
  vSrc1DramReadsFromWrite fps[i - 1]! ti &&
  hbEq k (i - 1)

/-- Access-level PE `src2Dma` `depKind` barrier predicate for task pair `(k, i)`. -/
def vSrc2Kind (fps : Array VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (k i : Nat) : Bool :=
  let ti := fps[i]!
  fps[i - 1]!.engine == .pe &&
  ti.sync.hasSrc2Dma &&
  (ti.sync.src2DepKind == 1 || ti.sync.src2DepKind == 2) &&
  ti.sync.src2DepDist == 0 &&
  hbEq k (i - 1)

/-- Access-level `0x4104` (`src1`) PE wait-bit-22 barrier predicate for task pair `(k, i)`. -/
def vSrc1Wait22 (ti : VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (latestPe : Option Nat) (k : Nat) : Bool :=
  ti.sync.src1WaitPe22 &&
  match latestPe with
  | some j => hbEq k j
  | none => false

/-- Access-level `0x4104` (`src1`) NE wait-bit-5 barrier predicate for task pair `(k, i)`. -/
def vSrc1Wait5 (fps : Array VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (k i : Nat) : Bool :=
  let ti := fps[i]!
  let tk := fps[k]!
  ti.sync.src1WaitNe5 &&
  (tk.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i)

/-- Access-level `0x4108` (`src2`) PE wait-bit-22 barrier predicate for task pair `(k, i)`. -/
def vSrc2Wait22 (ti : VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (latestPe : Option Nat) (k : Nat) : Bool :=
  ti.sync.src2WaitPe22 &&
  match latestPe with
  | some j => hbEq k j
  | none => false

/-- Access-level `0x4108` (`src2`) NE wait-bit-5 barrier predicate for task pair `(k, i)`. -/
def vSrc2Wait5 (fps : Array VerifiedTaskFootprint) (hbEq : Nat → Nat → Bool) (k i : Nat) : Bool :=
  let ti := fps[i]!
  let tk := fps[k]!
  ti.sync.src2WaitNe5 &&
  (tk.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i)

/-- Ordering predicate for conflicting L2 access pair `(a, b)` on tasks `(k, i)`.
    Note: `handoffNe` (bit 2) and NE→NE `poNe` do not hold tail-first L2 reads on M4/M5 silicon,
    so NE L2 producers require explicit `0x4104`/`0x4108` bit 5 (`stepHB`); NE compute `src1Dma`
    staging additionally requires `vNeComputeSrc1Barrier` (`0x4d00 depKind=1, depDist=0`). -/
def vL2PairOrdered
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (_latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access) : Bool :=
  let ti := fps[i]!
  let hb := fun x y => reachB hbTbl x y
  let hbEq := fun x y => x == y || hb x y
  let hbl := fun x y => reachB hblTbl x y
  let hblEq := fun x y => x == y || hbl x y
  let resNeedsR : Bool := a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)
  let handoff3 : Bool :=
    a.isWrite && a.role == .resL2 && !resNeedsR &&
    b.role == .src1L2 &&
    ti.sync.src1HandoffPe &&
    match latestPe with
    | some j => hblEq k j
    | none => false
  if ti.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
    vSrc2Wait22 ti hbEq latestPe k || vSrc2Wait5 fps hbEq k i || vSrc2Kind fps hbEq k i
  else if ti.engine == .ne && ti.isNeCompute && ti.sync.hasSrc1Dma &&
          b.role != .resStage && b.role != .resL2 then
    if b.role == .src1Stage && resNeedsR then
      (vSrc1Wait5 fps hbEq k i || vSrc1Wait22 ti hbEq latestPe k) &&
        vNeComputeSrc1Barrier fps hbEq k i
    else
      vNeComputeSrc1Barrier fps hbEq k i
  else if b.role == .src1Stage && resNeedsR then
    vSrc1Wait5 fps hbEq k i || vSrc1Wait22 ti hbEq latestPe k
  else if resNeedsR then
    hb k i
  else
    hbl k i || handoff3

/-- Ordering predicate for conflicting DRAM access pair `(a, b)` on tasks `(k, i)`. -/
def vDramPairOrdered
    (fps : Array VerifiedTaskFootprint) (hbTbl : Array (Array Bool))
    (latestPe : Option Nat) (k i : Nat) (a b : VerifiedDramAccess) : Bool :=
  let ti := fps[i]!
  let hb := fun x y => reachB hbTbl x y
  let hbEq := fun x y => x == y || hb x y
  if b.port == .kernel then
    a.isWrite && match ti.extProducerTask with
      | some p => hbEq k p
      | none => false
  else if ti.engine == .ne && ti.isNeCompute && b.port == .src1Dma then
    a.isWrite && vNeComputeSrc1Barrier fps hbEq k i
  else if ti.engine == .ne && b.port == .src1Dma then
    a.isWrite && (hb k i || vDramRawKind fps hbEq k i)
  else if ti.engine == .pe && b.port == .src2Dma then
    vSrc2Kind fps hbEq k i || vSrc2Wait22 ti hbEq latestPe k || vSrc2Wait5 fps hbEq k i
  else if ti.engine == .ne && ti.isNeCompute && ti.sync.hasSrc1Dma && b.port != .resDma then
    vNeComputeSrc1Barrier fps hbEq k i
  else if a.isWrite && !b.isWrite then
    hb k i || vDramRawKind fps hbEq k i
  else
    hb k i

/-- Phase 2 of S5: pairwise inter-task L2 & DRAM hazard verification across all `0 <= k < i < n`. -/
def verifyPairwiseHazards
    (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool))
    (latestNeArr latestPeArr : Array (Option Nat)) : Except String Unit :=
  checkRange 1 fps.size fun i =>
    let ti := fps[i]!
    let latestNe := latestNeArr[i]!
    let latestPe := latestPeArr[i]!
    checkRange 0 i fun k =>
      let tk := fps[k]!
      -- A. Check all conflicting L2 pairs
      (checkRange 0 tk.l2Accesses.size fun ia =>
        let a := tk.l2Accesses[ia]!
        checkRange 0 ti.l2Accesses.size fun ib =>
          let b := ti.l2Accesses[ib]!
          if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            if !vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b then
              let xeTag := if tk.engine != ti.engine then " [XE cross-engine]" else ""
              let src2Tag := if ti.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then " [src2AheadPE]" else ""
              let stageAheadTag := if b.role == .src1Stage && a.role == .resStage then " [srcStageAhead]" else ""
              let mbL2Tag := if tk.isMultiBatch && a.role == .resL2 then " [multiBatchL2]" else ""
              .error s!"S5 L2 hazard{xeTag}{src2Tag}{stageAheadTag}{mbL2Tag}: unordered conflict between task {k} ({a.role.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.role.name} [{toHex b.lo}, {toHex b.hi}))"
            else
              .ok ()
          else
            .ok ()) >>= fun () =>
      -- B. Check all conflicting DRAM pairs
      checkRange 0 tk.dramAccesses.size fun ia =>
        let a := tk.dramAccesses[ia]!
        checkRange 0 ti.dramAccesses.size fun ib =>
          let b := ti.dramAccesses[ib]!
          if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            if !vDramPairOrdered fps hbTbl latestPe k i a b then
              let kindTag :=
                if b.port == .kernel then " [kernelRaw]"
                else if ti.engine == .ne && b.port == .src1Dma then " [srcReadNE]"
                else if ti.engine == .pe && b.port == .src2Dma then " [src2AheadPE]"
                else if !a.isWrite && b.isWrite then " [DRAM WAR]"
                else if a.isWrite && b.isWrite then " [DRAM WAW]"
                else " [DRAM RAW]"
              .error s!"S5 DRAM hazard{kindTag}: unordered conflict on {a.resource.name} between task {k} ({a.port.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.port.name} [{toHex b.lo}, {toHex b.hi}))"
            else if a.resource == .scratch && a.isWrite && !b.isWrite then
              if b.port == .src1Dma && !(ti.sync.src1DepKind == 1 || ti.sync.src1DepKind == 2) then
                .error s!"S5 DRAM scratch coherence: task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) written by task {k} must set 0x4d00 depKind to 1 or 2 (got {ti.sync.src1DepKind})"
              else if b.port == .src2Dma && !(ti.sync.src2DepKind == 1 || ti.sync.src2DepKind == 2) then
                .error s!"S5 DRAM scratch coherence: task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) written by task {k} must set 0x4d04 depKind to 1 or 2 (got {ti.sync.src2DepKind})"
              else
                .ok ()
            else
              .ok ()
          else
            .ok ()

/-- Collect all BAR 3 scratch `resDma` writes in `accs[j..)` overlapping `b`. -/
def collectTaskScratchWriters
    (k : Nat) (b : VerifiedDramAccess) (accs : Array VerifiedDramAccess)
    (j : Nat) (acc : Array (Nat × VerifiedDramAccess)) : Array (Nat × VerifiedDramAccess) :=
  if h : j < accs.size then
    let a := accs[j]
    let acc' :=
      if a.resource == .scratch && a.port == .resDma && a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi then
        acc.push (k, a)
      else
        acc
    collectTaskScratchWriters k b accs (j + 1) acc'
  else
    acc
termination_by accs.size - j

/-- Collect all prior BAR 3 scratch `resDma` writes in tasks `[k, hi)` overlapping `b`. -/
def collectPriorScratchWriters
    (fps : Array VerifiedTaskFootprint) (b : VerifiedDramAccess)
    (k hi : Nat) (acc : Array (Nat × VerifiedDramAccess)) : Array (Nat × VerifiedDramAccess) :=
  if _ : k < hi then
    let acc' := collectTaskScratchWriters k b fps[k]!.dramAccesses 0 acc
    collectPriorScratchWriters fps b (k + 1) hi acc'
  else
    acc
termination_by hi - k

/-- Phase 3 of S5: BAR 3 DRAM-scratch read integrity, coverage, and `[multiBatchRaw]` coherence. -/
def verifyScratchReadIntegrity (fps : Array VerifiedTaskFootprint) : Except String Unit :=
  checkRange 0 fps.size fun i =>
    let ti := fps[i]!
    checkRange 0 ti.dramAccesses.size fun ib =>
      let b := ti.dramAccesses[ib]!
      if b.resource == .scratch && !b.isWrite then do
        if b.port == .src1Dma && !(ti.sync.src1DepKind == 1 || ti.sync.src1DepKind == 2) then
          throw s!"S5 DRAM scratch coherence: task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set 0x4d00 depKind to 1 or 2 (got {ti.sync.src1DepKind})"
        if b.port == .src2Dma && !(ti.sync.src2DepKind == 1 || ti.sync.src2DepKind == 2) then
          throw s!"S5 DRAM scratch coherence: task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set 0x4d04 depKind to 1 or 2 (got {ti.sync.src2DepKind})"
        if b.port == .kernel && ti.extProducerTask.isNone then
          throw s!"S5 DRAM scratch coherence: task {i} kernel reading scratch [{toHex b.lo}, {toHex b.hi}) requires extended header extProducerTask"
        let priorWriters := collectPriorScratchWriters fps b 0 i #[]
        if priorWriters.isEmpty then
          throw s!"S5 DRAM scratch integrity: task {i} {b.port.name} reads uninitialized scratch [{toHex b.lo}, {toHex b.hi}) with no prior overlapping resDma write"
        let writerIvs : List (Nat × Nat) := effectiveCoveredIntervals (priorWriters.toList.map (fun (_, a) => a.coverage))
        if !intervalsCover writerIvs b.lo b.hi then
          throw s!"S5 DRAM scratch integrity: task {i} {b.port.name} scratch read [{toHex b.lo}, {toHex b.hi}) is only partially covered by prior resDma writers (uninitialized gap)"
        if ti.isMultiBatch then
          if b.port == .src1Dma && ti.sync.src1DepKind != 1 then
            throw s!"S5 DRAM scratch coherence [multiBatchRaw]: multi-batch task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set 0x4d00 depKind to 1 (got {ti.sync.src1DepKind})"
          if b.port == .src2Dma && ti.sync.src2DepKind != 1 then
            throw s!"S5 DRAM scratch coherence [multiBatchRaw]: multi-batch task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set 0x4d04 depKind to 1 (got {ti.sync.src2DepKind})"
        checkRange 0 priorWriters.size fun idx => do
          let (p, _) := priorWriters[idx]!
          if b.port == .src1Dma && !(ti.sync.src1DepDist < i && p <= i - 1 - ti.sync.src1DepDist) then
            throw s!"S5 DRAM scratch coherence: task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) has stale src1DepDist={ti.sync.src1DepDist} vs overlapping writer task {p}"
          if b.port == .src2Dma && !(ti.sync.src2DepDist < i && p <= i - 1 - ti.sync.src2DepDist) then
            throw s!"S5 DRAM scratch coherence: task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) has stale src2DepDist={ti.sync.src2DepDist} vs overlapping writer task {p}"
        for idx in [:priorWriters.size] do
          let (p, a) := priorWriters[idx]!
          if fps[p]!.isMultiBatch then
            let mut laterCovs : List WriteCoverage := []
            for idx2 in [idx + 1 : priorWriters.size] do
              let (p2, a2) := priorWriters[idx2]!
              if p2 > p then
                laterCovs := a2.coverage :: laterCovs
            let laterIvs := effectiveCoveredIntervals laterCovs
            let clipLo := max a.lo b.lo
            let clipHi := min a.hi b.hi
            if !intervalsCover laterIvs clipLo clipHi then
              if b.port == .src1Dma && ti.sync.src1DepKind != 1 then
                throw s!"S5 DRAM scratch coherence [multiBatchRaw]: task {i} src1Dma reading multi-batch (BatchN > 1) scratch [{toHex b.lo}, {toHex b.hi}) written by task {p} must set 0x4d00 depKind to 1 (got {ti.sync.src1DepKind})"
              if b.port == .src2Dma && ti.sync.src2DepKind != 1 then
                throw s!"S5 DRAM scratch coherence [multiBatchRaw]: task {i} src2Dma reading multi-batch (BatchN > 1) scratch [{toHex b.lo}, {toHex b.hi}) written by task {p} must set 0x4d04 depKind to 1 (got {ti.sync.src2DepKind})"
      else
        .ok ()

/-- Phase 4 of S5: reject pairwise intra-task BAR 3 scratch read/write or write/write overlap on any task. -/
def verifyIntraTaskScratch (fps : Array VerifiedTaskFootprint) : Except String Unit :=
  checkRange 0 fps.size fun i =>
    let accs := fps[i]!.dramAccesses
    checkRange 0 accs.size fun idx1 =>
      checkRange (idx1 + 1) accs.size fun idx2 =>
        let a := accs[idx1]!
        let b := accs[idx2]!
        if a.resource == .scratch && b.resource == .scratch && (a.isWrite || b.isWrite) &&
           vIntervalsOverlap a.lo a.hi b.lo b.hi then
          .error s!"S5 intra-task scratch hazard: task {i} has overlapping BAR 3 scratch accesses {a.port.name} [{toHex a.lo}, {toHex a.hi}) and {b.port.name} [{toHex b.lo}, {toHex b.hi})"
        else
          .ok ()

/-- Return `true` iff write `c` actually writes at least one byte in `[readLo, readHi)`
    that is not covered by `laterIvs`:
    - `.dense lo hi`: exact written range `[lo, hi)`.
    - `.periodic start innerLen outerCount outerStride`: exact periodic segments
      `[start + k * outerStride, start + k * outerStride + innerLen)` for `0 <= k < outerCount`,
      computing the overlapping index window `[kLo, kHi)` in O(1) arithmetic and fast-pathing
      when `laterIvs` already covers the clipped bounding box.
    - `.sparse`: conservative fallback to bounding box `[c.lo, c.hi)`. -/
def writeSuppliesLiveBytes
    (c : VerifiedDramAccess) (readLo readHi : Nat) (laterIvs : List (Nat × Nat)) : Bool :=
  if readLo >= readHi then
    false
  else
    let sortedLater := sortIntervals laterIvs
    let segHasLive (segLo segHi : Nat) : Bool :=
      let clipLo := max segLo readLo
      let clipHi := min segHi readHi
      clipLo < clipHi && sweepCover sortedLater clipLo < clipHi
    match c.coverage with
    | .dense lo hi => segHasLive lo hi
    | .sparse => segHasLive c.lo c.hi
    | .periodic start innerLen outerCount outerStride =>
      if innerLen == 0 || outerCount == 0 then
        false
      else if outerStride == 0 then
        segHasLive start (start + innerLen)
      else if innerLen >= outerStride then
        segHasLive start (start + (outerCount - 1) * outerStride + innerLen)
      else
        let totalHi := start + (outerCount - 1) * outerStride + innerLen
        if readHi <= start || totalHi <= readLo then
          false
        else
          let boundLo := max start readLo
          let boundHi := min totalHi readHi
          if sweepCover sortedLater boundLo >= boundHi then
            false
          else
            let kLo :=
              if readLo < start + innerLen then 0
              else (readLo - (start + innerLen)) / outerStride + 1
            let kHi := min outerCount ((readHi - start - 1) / outerStride + 1)
            let rec go (k : Nat) : Bool :=
              if k < kHi then
                let segLo := start + k * outerStride
                if segHasLive segLo (segLo + innerLen) then
                  true
                else
                  go (k + 1)
              else
                false
            termination_by kHi - k
            go kLo

/-- Phase 5 of S5: every `.neMatmul` task `i` reading a BAR 3 scratch kernel must keep
    `keepLive = 1` (bit 7 of `chunkSlotDyn`) on every enabled chunk slot whenever a later
    task `j > i` reads a BAR 3 scratch kernel that:
    1. shares `extProducerTask` with task `i` (`sameProd`: `j` still references the same
       producer buffer, regardless of any intervening writes or disjoint sub-ranges);
    2. overlaps task `i`'s scratch kernel range (`overlaps`) and has at least one overlapping
       pair `(a, b)` whose intersection `[max a.lo b.lo, min a.hi b.hi)` is NOT completely
       covered (`intervalsCover`) by intervening BAR 3 scratch `resDma` writes in `(i, j)`; or
    3. reads live (not completely overwritten) bytes from any shared prior BAR 3 scratch
       `resDma` write `(p, c)` (`p < i`) from which task `i` also reads live bytes, evaluated
       against `c.coverage` via `writeSuppliesLiveBytes` (closing disjoint-slice shared-producer
       reads even when `extProducerTask` differs or is shifted, without false positives on
       unwritten holes of `.periodic` writes). -/
def verifyNeMatmulKeepLive (fps : Array VerifiedTaskFootprint) : Except String Unit :=
  checkRange 0 fps.size fun i => do
    let ti := fps[i]!
    if ti.kind == .neMatmul then
      let iKern := ti.dramAccesses.filter fun a => a.resource == .scratch && a.port == .kernel && !a.isWrite
      if !iKern.isEmpty && !ti.scratchKernelKeepLive then
        for j in [i + 1 : fps.size] do
          let tj := fps[j]!
          let jKern := tj.dramAccesses.filter fun b => b.resource == .scratch && b.port == .kernel && !b.isWrite
          if !jKern.isEmpty then
            let sameProd := ti.extProducerTask.isSome && tj.extProducerTask == ti.extProducerTask
            if sameProd then
              throw s!"S5 neMatmul keepLive: task {i} clears keepLive despite later scratch-kernel reader task {j} sharing extProducerTask"
            let overlaps := iKern.any fun a =>
              jKern.any fun b => vIntervalsOverlap a.lo a.hi b.lo b.hi
            if overlaps then
              let mut laterCovs : List WriteCoverage := []
              for w in [i + 1 : j] do
                for c in fps[w]!.dramAccesses do
                  if c.resource == .scratch && c.port == .resDma && c.isWrite then
                    laterCovs := c.coverage :: laterCovs
              let laterIvs := effectiveCoveredIntervals laterCovs
              for a in iKern do
                for b in jKern do
                  if vIntervalsOverlap a.lo a.hi b.lo b.hi then
                    let clipLo := max a.lo b.lo
                    let clipHi := min a.hi b.hi
                    if !intervalsCover laterIvs clipLo clipHi then
                      throw s!"S5 neMatmul keepLive: task {i} clears keepLive despite later scratch-kernel reader task {j} (uncovered overlap [{toHex clipLo}, {toHex clipHi}))"
            for p in [:i] do
              let pWrites := fps[p]!.dramAccesses.filter fun c =>
                c.resource == .scratch && c.port == .resDma && c.isWrite
              if !pWrites.isEmpty then
                let ovI := pWrites.any fun c => iKern.any fun a => writeSuppliesLiveBytes c a.lo a.hi []
                let ovJ := pWrites.any fun c => jKern.any fun b => writeSuppliesLiveBytes c b.lo b.hi []
                if ovI && ovJ then
                  let mut covsBeforeI : List WriteCoverage := []
                  for k in [p + 1 : i] do
                    for w in fps[k]!.dramAccesses do
                      if w.resource == .scratch && w.port == .resDma && w.isWrite then
                        covsBeforeI := w.coverage :: covsBeforeI
                  let ivsBeforeI := effectiveCoveredIntervals covsBeforeI
                  let liveForI := pWrites.any fun c => iKern.any fun a =>
                    writeSuppliesLiveBytes c a.lo a.hi ivsBeforeI
                  if liveForI then
                    let mut covsBeforeJ : List WriteCoverage := covsBeforeI
                    for k in [i : j] do
                      for w in fps[k]!.dramAccesses do
                        if w.resource == .scratch && w.port == .resDma && w.isWrite then
                          covsBeforeJ := w.coverage :: covsBeforeJ
                    let ivsBeforeJ := effectiveCoveredIntervals covsBeforeJ
                    let liveForJ := pWrites.any fun c => jKern.any fun b =>
                      writeSuppliesLiveBytes c b.lo b.hi ivsBeforeJ
                    if liveForJ then
                      throw s!"S5 neMatmul keepLive: task {i} clears keepLive despite later scratch-kernel reader task {j} reading live bytes from shared scratch writer task {p}"

/-- Verify Clause S5 (whole-program hazard freedom + live L2-resident integrity) across all `N` tasks. -/
def verifyProgramHazards (fps : Array VerifiedTaskFootprint) : Except String Unit :=
  let (hbTbl, hblTbl) := buildHBReachTables fps
  let (latestNeArr, latestPeArr) := vLatestEngArrays fps
  verifyL2LiveIntegrity fps >>= fun () =>
  verifyPairwiseHazards fps hbTbl hblTbl latestNeArr latestPeArr >>= fun () =>
  verifyScratchReadIntegrity fps >>= fun () =>
  verifyIntraTaskScratch fps >>= fun () =>
  verifyNeMatmulKeepLive fps

-- ============================================================================
-- Unified Whole-Program Entry Points
-- ============================================================================

/-- Whole-program exact-set Mach-O `__KERN_0` relocation check: when `check` is `true`,
    every relocation in `info.relocPatchOffsets` must be accounted for by an authorized
    task relocation. -/
private def vCheckProgramRelocs (check : Bool) (info : HwxInfo) (fps : Array VerifiedTaskFootprint) :
    Except String Unit := do
  if !check then return ()
  let mut expected : Array UInt32 := #[]
  for fp in fps do
    for off in fp.authorizedRelocs do
      expected := expected.push off
  for off in info.relocPatchOffsets do
    if !expected.contains off then
      throw s!"spurious Mach-O __KERN_0 relocation at payload offset {toHex off.toNat} not authorized by any verified task"
  if info.relocPatchOffsets.size != expected.size then
    throw s!"Mach-O __KERN_0 relocation count ({info.relocPatchOffsets.size}) != authorized task relocation count ({expected.size})"
  pure ()

/-- Verify all recognized tasks decoded from a validated HWX binary against clauses S1–S5
    and return both the per-kind summary counts and the decoded `VerifiedTaskFootprint` array.
    When `requireKnownTask` is `true`, rejects any `.unknown` task or empty verified count. -/
def verifyHwxTasksWithFootprints (hwxBytes : ByteArray) (info : HwxInfo) (requireKnownTask : Bool := true) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) := do
  let textBytes ← readSlice hwxBytes info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target textBytes
  if tasks.size > vMaxTasks then
    throw s!"task count {tasks.size} exceeds hardware limit {vMaxTasks}"
  let kernelBytes? ← match info.kernelSection with
    | some kSec => some <$> readSlice hwxBytes kSec.offset.toNat kSec.size.toNat
    | none => pure none
  let mut nConv := 0
  let mut nAct := 0
  let mut nView := 0
  let mut nMatmul := 0
  let mut nPe := 0
  let mut nPePool := 0
  let mut nPeReduce := 0
  let mut nNePool := 0
  let mut nNeChanRed := 0
  let mut hasPriorNe := false
  let mut hasPriorPe := false
  let mut footprints : Array VerifiedTaskFootprint := Array.mkEmpty tasks.size
  for task in tasks do
    match classifyTask task with
    | .neConv =>
      let fp ← verifyConvTaskMulti tasks.size hasPriorNe hasPriorPe info task kernelBytes?
      footprints := footprints.push fp
      hasPriorNe := true
      nConv := nConv + 1
    | .neAct =>
      let fp ← verifyNeActTaskMulti tasks.size hasPriorNe hasPriorPe info task kernelBytes?
      footprints := footprints.push fp
      hasPriorNe := true
      nAct := nAct + 1
    | .neView =>
      let fp ← verifyNeViewTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorNe := true
      nView := nView + 1
    | .neMatmul =>
      let fp ← verifyNeMatmulTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorNe := true
      nMatmul := nMatmul + 1
    | .peOp =>
      let fp ← verifyPeTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorPe := true
      nPe := nPe + 1
    | .pePool =>
      let fp ← verifyPePoolTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorPe := true
      nPePool := nPePool + 1
    | .peReduce =>
      let fp ← verifyPeReduceTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorPe := true
      nPeReduce := nPeReduce + 1
    | .nePool =>
      let fp ← verifyNePoolTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorNe := true
      nNePool := nNePool + 1
    | .neChannelReduce =>
      let fp ← verifyNeChannelReduceTaskMulti tasks.size hasPriorNe hasPriorPe info task
      footprints := footprints.push fp
      hasPriorNe := true
      nNeChanRed := nNeChanRed + 1
    | .unknown =>
      if requireKnownTask then
        throw s!"task {task.taskIndex}: unrecognized task kind (missing conv, NE activation, view, matmul, pooling/reduction, and PE configuration registers)"
  let total := nConv + nAct + nView + nMatmul + nPe + nPePool + nPeReduce + nNePool + nNeChanRed
  if requireKnownTask && total == 0 then
    throw "HWX contains no recognized tasks"
  if requireKnownTask && (footprints.size != total || footprints.size != tasks.size) then
    throw s!"internal error: footprint count {footprints.size} mismatches verified task count {total}/{tasks.size}"
  if footprints.size == tasks.size && footprints.size > 0 then
    verifyProgramHazards footprints
  checkRange 0 footprints.size fun i =>
    match footprints[i]!.extProducerTask with
    | some p =>
      if p < i then .ok ()
      else .error s!"task {i}: extended header producerTaskId={p} must be < {i}"
    | none => .ok ()
  vCheckProgramRelocs (requireKnownTask || footprints.size == tasks.size) info footprints
  pure ({
    total := total
    neConv := nConv
    neAct := nAct
    peOp := nPe
    pePool := nPePool
    peReduce := nPeReduce
    nePool := nNePool
    neChannelReduce := nNeChanRed
    neView := nView
    neMatmul := nMatmul
  }, footprints)

/-- Verify all recognized tasks decoded from a validated HWX binary (`neConv`, `neAct`, `peOp`)
    against clauses S1–S5 and return per-kind counts.
    When `requireKnownTask` is `true`, rejects any `.unknown` task or empty verified count. -/
def verifyHwxTasksSummary (hwxBytes : ByteArray) (info : HwxInfo) (requireKnownTask : Bool := true) :
    Except String TaskVerifySummary :=
  (verifyHwxTasksWithFootprints hwxBytes info (requireKnownTask := requireKnownTask)).map Prod.fst

/-- Verify all recognized tasks (`neConv`, `neAct`, `peOp`) decoded from a validated HWX binary. -/
def verifyHwxTasks (hwxBytes : ByteArray) (info : HwxInfo) (requireKnownTask : Bool := true) :
    Except String Nat := do
  let s ← verifyHwxTasksSummary hwxBytes info (requireKnownTask := requireKnownTask)
  pure s.total

end Vane.Verify
