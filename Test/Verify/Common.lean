module

import Test.Harness
public import Vane.Ane.Types

public section

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.View
open Vane.Verify
open Vane.Pe
open Vane.Conv
open Vane.IR
open Vane.Ane

/-!
# Shared Test Helpers for `Test.Verify` and Spatial Tiling (`Test/Verify/Common.lean`)
-/

namespace VerifyCommon

/-- Reconstruct a `SurfaceSpec` from a validated HWX surface. -/
def surfaceSpecOf (s : ValidatedSurface) : SurfaceSpec := {
  shortName := s.shortName
  symbolName := s.symbolName
  direction := s.direction
  n := s.n
  channels := s.channels
  height := s.height
  width := s.width
  rowStride := s.rowStride
  planeStride := s.planeStride
  batchStride := s.batchStride
  sectionSize := some s.sect.size
  allocSize := some s.vmSize
}

/-- Re-emit an HWX binary after transforming per-task headers and decoded register writes,
    appending optional raw `RegRecord`s, attaching optional extra `__KERN_0` relocations,
    overriding/ensuring `__KERN_0`, and optionally transforming surface metadata. Validates the
    rebuilt container via `validateHwx`. -/
def rebuildHwxCore
    (hwx : ByteArray) (info : HwxInfo)
    (transformTask : Nat → Array UInt32 → Array DecodedWrite →
      Except String (Array UInt32 × Array DecodedWrite) := fun _ h w => pure (h, w))
    (extraRecsFor : Nat → Array RegRecord := fun _ => #[])
    (extraRelocRegs : Array (Nat × Nat) := #[])
    (kernelOverride : Option ByteArray := none)
    (ensureKernel : Bool := false)
    (transformSurfaces : Array SurfaceSpec → Array SurfaceSpec := id) :
    Except String (ByteArray × HwxInfo) := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let decodedTasks ← decodeTaskStream info.target textBytes
  let constBytes ← readSlice hwx info.constSection.offset.toNat info.constSection.size.toNat
  let kernelBytes? : Option ByteArray ←
    match kernelOverride with
    | some kb => pure (some kb)
    | none =>
      match info.kernelSection with
      | some kSec => some <$> readSlice hwx kSec.offset.toNat kSec.size.toNat
      | none => pure (if ensureKernel then some (zeroBytes 64) else none)
  let scratchSpec? : Option ScratchSpec :=
    match info.scratchSection, info.scratchUsable with
    | some sc, some usable => some { size := sc.size, usable := usable }
    | _, _ => none

  let mut outTasks : Array Task := #[]
  let mut relocTargets : Array (Nat × Nat × Nat) := #[]

  for ti in [:decodedTasks.size] do
    let dt := decodedTasks[ti]!
    let (hdrIn, ws) ← transformTask ti dt.header dt.writes
    let mut recs : Array RegRecord := #[]
    let mut i := 0
    while i < ws.size do
      let w := ws[i]!
      let rIdx := recs.size
      if info.relocPatchOffsets.contains w.payloadOffset.toUInt32 ||
         extraRelocRegs.contains (ti, w.byteAddr) then
        relocTargets := relocTargets.push (ti, rIdx, 0)
      match w.barSlot with
      | none =>
        recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 none #[w.value])
        i := i + 1
      | some slot =>
        if slot != barSlotConfigZero &&
           i + 1 < ws.size &&
           ws[i + 1]!.barSlot == some slot &&
           ws[i + 1]!.byteAddr == w.byteAddr + 4 then
          let w1 := ws[i + 1]!
          if info.relocPatchOffsets.contains w1.payloadOffset.toUInt32 ||
             extraRelocRegs.contains (ti, w1.byteAddr) then
            relocTargets := relocTargets.push (ti, rIdx, 1)
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value, w1.value])
          i := i + 2
        else
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value])
          i := i + 1
    recs := recs ++ extraRecsFor ti
    let totalWords := hdrIn.size + recordWordsCount recs
    let h0 ← encodeWord taskHeader0Layout #[("taskId", dt.taskIndex.toUInt32), ("taskWords", totalWords.toUInt32)]
    let hdr := hdrIn.set! 0 h0
    outTasks := outTasks.push { header := hdr, records := recs }

  let stream : TaskStream := {
    prologue := info.target.profile.defaultPrologue
    tasks := outTasks
    trailingZeroBlocks := 0
  }
  let encStream ← encodeTaskStream info.target stream
  let mut relocs : Array RelocationSpec := #[]
  for (ti, ri, pi) in relocTargets do
    let some (_, _, _, patchOff) :=
      encStream.payloadSites.find? (fun (tIdx, rIdx, pIdx, _) => tIdx == ti && rIdx == ri && pIdx == pi)
      | throw s!"rebuildHwxCore: missing payload site ({ti}, {ri}, {pi})"
    let patchOffU32 ← natToU32Checked patchOff "rebuildHwxCore patchOffset"
    if !relocs.any (fun r => r.patchOffset == patchOffU32) then
      relocs := relocs.push { patchOffset := patchOffU32 }

  let prog : HwxProgram := {
    target := info.target
    surfaces := transformSurfaces (info.surfaces.map surfaceSpecOf)
    constants := constBytes
    kernel := kernelBytes?
    scratch := scratchSpec?
    taskStream := stream
    relocations := relocs
    workHint := info.workHint
    ident := info.ident
    noteVersion := info.noteVersion
  }
  let newHwx ← emitHwx prog
  let newInfo ← validateHwx newHwx
  pure (newHwx, newInfo)

/-- Re-emit and verify an HWX binary via `verifyHwxTasksWithFootprints`, transforming a single
    target task's header and/or decoded writes. -/
def rebuildAndVerifyHwxFp
    (hwx : ByteArray) (info : HwxInfo)
    (targetTaskIdx : Nat := 0)
    (transformHeader : Array UInt32 → Except String (Array UInt32) := pure)
    (transformWrites : Array DecodedWrite → Except String (Array DecodedWrite) := pure)
    (extraRecs : Array RegRecord := #[])
    (extraRelocRegs : Array (Nat × Nat) := #[])
    (kernelOverride : Option ByteArray := none)
    (ensureKernel : Bool := false) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) := do
  let (newHwx, newInfo) ← rebuildHwxCore hwx info
    (transformTask := fun ti hdr ws =>
      if ti == targetTaskIdx then do
        pure (← transformHeader hdr, ← transformWrites ws)
      else pure (hdr, ws))
    (extraRecsFor := fun ti => if ti == targetTaskIdx then extraRecs else #[])
    (extraRelocRegs := extraRelocRegs)
    (kernelOverride := kernelOverride)
    (ensureKernel := ensureKernel)
  verifyHwxTasksWithFootprints newHwx newInfo (requireKnownTask := true)

/-- Re-emit and verify an HWX binary via `verifyHwxTasks`, transforming a single target task's
    decoded writes and/or appending extra `RegRecord`s. -/
def rebuildAndVerifyHwxTasks
    (hwx : ByteArray) (info : HwxInfo)
    (targetTaskIdx : Nat := 0)
    (transformWrites : Array DecodedWrite → Except String (Array DecodedWrite) := pure)
    (extraRecs : Array RegRecord := #[]) : Except String Nat := do
  let (newHwx, newInfo) ← rebuildHwxCore hwx info
    (transformTask := fun ti hdr ws =>
      if ti == targetTaskIdx then do pure (hdr, ← transformWrites ws) else pure (hdr, ws))
    (extraRecsFor := fun ti => if ti == targetTaskIdx then extraRecs else #[])
  verifyHwxTasks newHwx newInfo (requireKnownTask := true)

-- ============================================================================
-- Shared Spatial Tile, Surface & Weight Builders
-- ============================================================================

/-- Deterministic fp16 value palette covering ±0, subnormals, normals, and signed values. -/
def tilePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x3000, 0xb000,
  0x2c00, 0xac00, 0x3600, 0xb600
]

def mkSurfaceBytesWithPalette (pal : Array UInt16) (rowMul : Nat)
    (d : TensorDims) (seed : Nat) : ByteArray := Id.run do
  let rowSt := alignUp (2 * d.w) dmaLineBytes
  let planeSt := d.h * rowSt
  let span := d.c * planeSt
  let mut bs := ByteArray.mk (Array.replicate span 0)
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        let idx := (ch * 31 + r * rowMul + col * 7 + seed) % pal.size
        let v := pal.getD idx 0x3c00
        let off := ch * planeSt + r * rowSt + 2 * col
        bs := bs.set! off (v &&& 0xff).toUInt8
        bs := bs.set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8
  return bs

def mkTileSurfaceBytes (d : TensorDims) (seed : Nat) : ByteArray :=
  mkSurfaceBytesWithPalette tilePalette 17 d seed

def mkSmallFp16Bytes (count : Nat) (seed : Nat) : ByteArray := Id.run do
  let vals : Array UInt16 := #[0x3000, 0xb000, 0x2c00, 0xac00, 0x3400, 0xb400, 0x2800, 0xa800]
  let mut bs := ByteArray.emptyWithCapacity (2 * count)
  for i in [:count] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3000
    bs := pushU16LE bs w
  return bs

def mkBiasBytes (cout : Nat) (seed : Nat) : ByteArray := Id.run do
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0xb800, 0x3000, 0xb000, 0x3c00, 0xbc00]
  let mut bs := ByteArray.emptyWithCapacity (2 * cout)
  for i in [:cout] do
    let b := vals.getD ((i * 3 + seed) % vals.size) 0x3400
    bs := pushU16LE bs b
  return bs

def mkConvWeights (count : Nat) (seed : Nat) : ByteArray := Id.run do
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3000, 0xb000, 0x3800, 0xb800, 0x2c00, 0xac00]
  let mut bs := ByteArray.emptyWithCapacity (2 * count)
  for i in [:count] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3400
    bs := pushU16LE bs w
  return bs

/-- Extract a 2D `[1, C, tileH, tileW]` patch at `(inY0, inX0)` from a 64B-row-aligned FP16
    surface `[1, C, fullH, fullW]`. -/
def extractTileInput (fullIn : ByteArray) (c fullH fullW inY0 inX0 tileH tileW : Nat) :
    Except String ByteArray := do
  if inY0 + tileH > fullH || inX0 + tileW > fullW then
    throw s!"extractTileInput out of bounds: [{inY0}+{tileH}, {inX0}+{tileW}] > ({fullH}, {fullW})"
  let fullRowSt := alignUp (2 * fullW) dmaLineBytes
  let fullPlaneSt := fullH * fullRowSt
  let tileRowSt := alignUp (2 * tileW) dmaLineBytes
  let tilePlaneSt := tileH * tileRowSt
  let mut out := ByteArray.mk (Array.replicate (c * tilePlaneSt) 0)
  for ch in [:c] do
    for r in [:tileH] do
      let srcOff := ch * fullPlaneSt + (inY0 + r) * fullRowSt + 2 * inX0
      let dstOff := ch * tilePlaneSt + r * tileRowSt
      for col in [:tileW] do
        let b0 ← readU8 fullIn (srcOff + 2 * col)
        let b1 ← readU8 fullIn (srcOff + 2 * col + 1)
        out := out.set! (dstOff + 2 * col) b0
        out := out.set! (dstOff + 2 * col + 1) b1
  pure out

/-- Assert 0-ULP bit-exact equality on every `(c, y, x)` FP16 word between two surfaces. -/
def assertBitExactSurface (label : String) (sh : Shape4D) (got want : ByteArray) :
    Except String Unit := do
  if got.size != want.size then
    throw s!"{label}: byte size mismatch ({got.size} != {want.size})"
  let rowSt := alignUp (2 * sh.w) dmaLineBytes
  let planeSt := sh.h * rowSt
  for ch in [:sh.c] do
    for r in [:sh.h] do
      for col in [:sh.w] do
        let off := ch * planeSt + r * rowSt + 2 * col
        let gv ← readU16LE got off
        let wv ← readU16LE want off
        if gv != wv then
          throw s!"{label}: mismatch at (c={ch},h={r},w={col}): got {toHex gv.toNat} != want {toHex wv.toNat}"

def mkTwoLayerConv3x3 (target : Target) (c h w : Nat) (seed : Nat := 11) : AneProgram :=
  let ty := mkTy c h w
  let w1 := mkSmallFp16Bytes (c * c * 9) seed
  let b1 := mkBiasBytes c (seed + 3)
  let w2 := mkSmallFp16Bytes (c * c * 9) (seed + 17)
  let b2 := mkBiasBytes c (seed + 7)
  {
    graph := {
      target := target
      inputs := #[(0, "x", ty)]
      nodes := #[
        { name := "conv1", op := .neConv 3 3 1 1 .same .dense c c (.fp16 w1) (some b1) .relu none 1 "conv3x3",
          inputs := #[0], outputs := #[(1, ty)] },
        { name := "conv2", op := .neConv 3 3 1 1 .same .dense c c (.fp16 w2) (some b2) .none none 2 "conv3x3",
          inputs := #[1], outputs := #[(2, ty)] }
      ]
      outputs := #[2]
    }
    outputNames := #["y"]
  }

end VerifyCommon
