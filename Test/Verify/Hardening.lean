module

public import Test.Harness

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul

-- ===========================================================================
-- Audit PR 1: TCB Hardening Tests (S-01, S-02, Duplicate Writes, S-07, S-08)
-- ===========================================================================

namespace VerifyHardeningTests

/-- Reconstruct a `SurfaceSpec` from a validated HWX surface. -/
private def surfaceSpecOf (s : ValidatedSurface) : SurfaceSpec := {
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

/-- Re-emit an HWX binary after transforming one task's register writes, appending extra raw
    `RegRecord`s (for duplicate-write testing), and/or attaching extra Mach-O `__KERN_0`
    relocations on specified `(taskIdx, regAddr)` sites. Validates the container via `validateHwx`
    and then invokes `verifyHwxTasksWithFootprints` so any rejection comes from `Vane.Verify`. -/
private def rebuildAndVerifyHwx
    (hwx : ByteArray) (info : HwxInfo)
    (targetTaskIdx : Nat := 0)
    (transformWrites : Array DecodedWrite → Array DecodedWrite := id)
    (extraRecs : Array RegRecord := #[])
    (extraRelocRegs : Array (Nat × Nat) := #[])
    (kernelOverride : Option ByteArray := none)
    (ensureKernel : Bool := false) : Except String (TaskVerifySummary × Array VerifiedTaskFootprint) := do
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
    let ws := if ti == targetTaskIdx then transformWrites dt.writes else dt.writes
    let mut recs : Array RegRecord := #[]
    let mut i := 0
    while i < ws.size do
      let w := ws[i]!
      let rIdx := recs.size
      let origReloc0 := info.relocPatchOffsets.contains w.payloadOffset.toUInt32
      let extraReloc0 := extraRelocRegs.contains (ti, w.byteAddr)
      if origReloc0 || extraReloc0 then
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
    if ti == targetTaskIdx then
      recs := recs ++ extraRecs
    let totalWords := dt.header.size + recordWordsCount recs
    let h0 ← encodeWord taskHeader0Layout #[("taskId", dt.taskIndex.toUInt32), ("taskWords", totalWords.toUInt32)]
    let hdr := dt.header.set! 0 h0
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
      | throw s!"rebuildAndVerifyHwx: missing payload site ({ti}, {ri}, {pi})"
    let patchOffU32 ← natToU32Checked patchOff "rebuildAndVerifyHwx patchOffset"
    if !relocs.any (fun r => r.patchOffset == patchOffU32) then
      relocs := relocs.push { patchOffset := patchOffU32 }

  let prog : HwxProgram := {
    target := info.target
    surfaces := info.surfaces.map surfaceSpecOf
    constants := constBytes
    kernel := kernelBytes?
    scratch := scratchSpec?
    taskStream := stream
    relocations := relocs
    ident := info.ident
  }
  let newHwx ← emitHwx prog
  let newInfo ← validateHwx newHwx
  verifyHwxTasksWithFootprints newHwx newInfo (requireKnownTask := true)

/-- Attach a spurious BAR slot onto a plain register `regAddr` in task `taskIdx`. -/
private def tamperSpuriousBarSlot
    (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat)
    (slot : UInt8 := barSlotConfigZero) (taskIdx : Nat := 0) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) :=
  rebuildAndVerifyHwx hwx info taskIdx fun ws =>
    ws.map fun w => if w.byteAddr == regAddr then { w with barSlot := some slot } else w

/-- Append a trailing duplicate plain write to `regAddr` in task `taskIdx`. -/
private def tamperDuplicateWrite
    (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) (val : UInt32) (taskIdx : Nat := 0) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) :=
  rebuildAndVerifyHwx hwx info taskIdx id #[.sequential (regAddr / 4).toUInt16 none #[val]]

public def runVerifyHardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  -- Shared clean fixtures across all 9 task kinds
  let fConv ← spawnFixture parallel "hardening conv1x1" fun () =>
    let sh : Conv1x1Shape := { h := 4, w := 8, cin := 8, cout := 8 }
    compileConv .h17 sh.toConvSpec (mkTestW1x1 8 8 1) none false
  let fConv2x2S2 ← spawnFixture parallel "hardening conv2x2 s=2" fun () =>
    let spec : ConvSpec := {
      kernelSize := 2, mode := .dense, h := 8, w := 8, cin := 4, cout := 8,
      stride := 2, pad := .valid
    }
    let w2x2 := u16ArrayToBytes (Array.ofFn (n := 8 * 4 * 4) fun i =>
      if i.val % 3 == 0 then 0x3400 else 0x3800)
    compileConv .h17 spec w2x2 none false
  let fNeActLut ← spawnFixture parallel "hardening neAct LUT" fun () =>
    compileNeAct .h17 (.lut .gelu) 8 4 16
  let fNeActRelu ← spawnFixture parallel "hardening neAct ReLU" fun () =>
    compileNeAct .h17 .relu 8 4 16
  let fPe1 ← spawnFixture parallel "hardening peOp 1-src" fun () =>
    compilePe .h17 .abs { c := 8, h := 4, w := 16 }
  let fPe2 ← spawnFixture parallel "hardening peOp 2-src" fun () =>
    let d : TensorDims := { c := 8, h := 4, w := 16 }
    compilePe .h17 (.binary .add d d) d
  let fPePool ← spawnFixture parallel "hardening pePool" fun () =>
    compilePool { target := .h17, op := .max, dims := { c := 8, h := 8, w := 16 }, kh := 2, kw := 2, sh := 2, sw := 2, pad := .valid }
  let fPeReduce ← spawnFixture parallel "hardening peReduce" fun () =>
    compileReduce { target := .h17, op := .mean, dims := { c := 8, h := 4, w := 16 }, axes := { reduceW := true } }
  let fNePool ← spawnFixture parallel "hardening nePool" fun () =>
    compilePool { target := .h17, op := .max, dims := { c := 8, h := 16, w := 16 }, kh := 7, kw := 7, sh := 2, sw := 2, pad := .same, excludePad := false }
  let fNeChanRed ← spawnFixture parallel "hardening neChannelReduce" fun () =>
    compileReduce { target := .h17, op := .sum, dims := { c := 16, h := 4, w := 16 }, axes := { reduceC := true } }
  let fNeView ← spawnFixture parallel "hardening neView" fun () => do
    let vp ← planTranspose { n := 1, c := 8, h := 4, w := 16 } #[0, 2, 1, 3]
    compileView .h17 vp
  let fConvRelu ← spawnFixture parallel "hardening conv->relu multi-task" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 8, h := 4, w := 16 }, shortName := "x" }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 8 8 (mkTestW1x1 8 8 1) none .none },
        { id := "r1", inputs := #["c0"], op := .lut .relu }
      ]
    }
  let fPe2Multi ← spawnFixture parallel "hardening pe1->pe2 multi-task" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 4, w := 16 }, shortName := "a" },
        { name := "b", shape := { c := 8, h := 4, w := 16 }, shortName := "b" }
      ]
      nodes := #[
        { id := "a1", inputs := #["a"], op := .pe1 .abs },
        { id := "out", inputs := #["a1", "b"], op := .pe2 .add false }
      ]
    }

  let baseConv ← awaitFixture fConv
  let baseConv2x2S2 ← awaitFixture fConv2x2S2
  let baseNeActLut ← awaitFixture fNeActLut
  let baseNeActRelu ← awaitFixture fNeActRelu
  let basePe1 ← awaitFixture fPe1
  let basePe2 ← awaitFixture fPe2
  let basePePool ← awaitFixture fPePool
  let basePeReduce ← awaitFixture fPeReduce
  let baseNePool ← awaitFixture fNePool
  let baseNeChanRed ← awaitFixture fNeChanRed
  let baseNeView ← awaitFixture fNeView
  let baseConvRelu ← awaitFixture fConvRelu
  let basePe2Multi ← awaitFixture fPe2Multi

  let mut tasks : Array (Unit → TestResult) := #[]

  -- =========================================================================
  -- 0. Positive Sanity: all 9 task kinds verify cleanly & match exact relocs
  -- =========================================================================
  tasks := tasks.push (fun () => checkOk "hardening pos: all 9 task kinds verify cleanly with exact reloc & BAR policies" (do
    let (_, fpsConv) ← verifyHwxTasksWithFootprints baseConv.hwx baseConv.info true
    if fpsConv.size != 1 || fpsConv[0]!.authorizedRelocs != baseConv.info.relocPatchOffsets then
      throw "neConv authorizedRelocs mismatch"
    let (_, fpsLut) ← verifyHwxTasksWithFootprints baseNeActLut.hwx baseNeActLut.info true
    if fpsLut.size != 1 || fpsLut[0]!.authorizedRelocs != baseNeActLut.info.relocPatchOffsets then
      throw "neAct LUT authorizedRelocs mismatch"
    let (_, fpsRelu) ← verifyHwxTasksWithFootprints baseNeActRelu.hwx baseNeActRelu.info true
    if fpsRelu.size != 1 || !fpsRelu[0]!.authorizedRelocs.isEmpty then
      throw "neAct ReLU expected empty authorizedRelocs"
    let _ ← verifyHwxTasksWithFootprints basePe1.hwx basePe1.info true
    let _ ← verifyHwxTasksWithFootprints basePe2.hwx basePe2.info true
    let _ ← verifyHwxTasksWithFootprints basePePool.hwx basePePool.info true
    let _ ← verifyHwxTasksWithFootprints basePeReduce.hwx basePeReduce.info true
    let _ ← verifyHwxTasksWithFootprints baseNePool.hwx baseNePool.info true
    let _ ← verifyHwxTasksWithFootprints baseNeChanRed.hwx baseNeChanRed.info true
    let _ ← verifyHwxTasksWithFootprints baseNeView.hwx baseNeView.info true
    let _ ← verifyHwxTasksWithFootprints baseConvRelu.hwx baseConvRelu.info true
    let _ ← verifyHwxTasksWithFootprints basePe2Multi.hwx basePe2Multi.info true
    -- Also check neMatmul positive
    let gMm ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[{ id := "mm", inputs := #["a", "b"], op := .matmul 1 false false f16PosOne }]
    }
    let (_, fpsMm) ← verifyHwxTasksWithFootprints gMm.hwx gMm.info true
    if fpsMm.size != 1 || !fpsMm[0]!.authorizedRelocs.isEmpty then
      throw "neMatmul expected empty authorizedRelocs"
    pure ()
  ))

  -- =========================================================================
  -- 1. S-01: Universal Exact-Set Mach-O __KERN_0 Relocation Checks
  -- =========================================================================
  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on neConv src1BaseLo rejected" (
    rebuildAndVerifyHwx baseConv.hwx baseConv.info (extraRelocRegs := #[(0, regSrc1BaseLo)])
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on neConv kernelBaseHi rejected" (
    rebuildAndVerifyHwx baseConv.hwx baseConv.info (extraRelocRegs := #[(0, regKernelBaseHi)])
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on neAct LUT src1BaseLo rejected" (
    rebuildAndVerifyHwx baseNeActLut.hwx baseNeActLut.info (extraRelocRegs := #[(0, regSrc1BaseLo)])
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on non-LUT neAct in conv->relu rejected" (
    rebuildAndVerifyHwx baseConvRelu.hwx baseConvRelu.info (extraRelocRegs := #[(1, regSrc1BaseLo)])
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on peOp src1BaseLo rejected" (
    rebuildAndVerifyHwx basePe1.hwx basePe1.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on neView src1BaseLo rejected" (
    rebuildAndVerifyHwx baseNeView.hwx baseNeView.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on pePool src1BaseLo rejected" (
    rebuildAndVerifyHwx basePePool.hwx basePePool.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on peReduce src1BaseLo rejected" (
    rebuildAndVerifyHwx basePeReduce.hwx basePeReduce.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on nePool src1BaseLo rejected" (
    rebuildAndVerifyHwx baseNePool.hwx baseNePool.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: spurious __KERN_0 reloc on neChannelReduce src1BaseLo rejected" (
    rebuildAndVerifyHwx baseNeChanRed.hwx baseNeChanRed.info (extraRelocRegs := #[(0, regSrc1BaseLo)]) (ensureKernel := true)
  ) "Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: dangling whole-program __KERN_0 reloc rejected by vCheckProgramRelocs" (do
    let badInfo : HwxInfo := { baseConv.info with relocPatchOffsets := baseConv.info.relocPatchOffsets.push 0xdeadbeef }
    let _ ← verifyHwxTasksWithFootprints baseConv.hwx badInfo (requireKnownTask := true)
    pure ()
  ) "spurious Mach-O __KERN_0 relocation")

  tasks := tasks.push (fun () => checkErr "hardening S-01 neg: duplicate whole-program __KERN_0 reloc rejected by vCheckProgramRelocs" (do
    let dupOff := baseConv.info.relocPatchOffsets[0]!
    let badInfo : HwxInfo := { baseConv.info with relocPatchOffsets := baseConv.info.relocPatchOffsets.push dupOff }
    let _ ← verifyHwxTasksWithFootprints baseConv.hwx badInfo (requireKnownTask := true)
    pure ()
  ) "relocation count")

  -- =========================================================================
  -- 2. S-02: Universal barAllowed Enforcement Across Non-neMatmul Task Kinds
  -- =========================================================================
  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neConv plain reg (neScale) rejected" (
    tamperSpuriousBarSlot baseConv.hwx baseConv.info regNeScale
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neConv chunkSlot[0] rejected" (
    tamperSpuriousBarSlot baseConv.hwx baseConv.info (regChunkSlot 0)
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neAct LUT plain reg (neScale) rejected" (
    tamperSpuriousBarSlot baseNeActLut.hwx baseNeActLut.info regNeScale
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neAct ReLU plain reg (Win) rejected" (
    tamperSpuriousBarSlot baseNeActRelu.hwx baseNeActRelu.info regWin
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on peOp 1-src plain reg (peOp) rejected" (
    tamperSpuriousBarSlot basePe1.hwx basePe1.info regPeOp
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on peOp 2-src plain reg (peOp) rejected" (
    tamperSpuriousBarSlot basePe2.hwx basePe2.info regPeOp
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on pePool plain reg (TH) rejected" (
    tamperSpuriousBarSlot basePePool.hwx basePePool.info regTH
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on peReduce plain reg (TH) rejected" (
    tamperSpuriousBarSlot basePeReduce.hwx basePeReduce.info regTH
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on nePool plain reg (neScale) rejected" (
    tamperSpuriousBarSlot baseNePool.hwx baseNePool.info regNeScale
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neChannelReduce plain reg (neScale) rejected" (
    tamperSpuriousBarSlot baseNeChanRed.hwx baseNeChanRed.info regNeScale
  ) "unexpected BAR slot")

  tasks := tasks.push (fun () => checkErr "hardening S-02 neg: spurious barSlot on neView plain reg (neScale) rejected" (
    tamperSpuriousBarSlot baseNeView.hwx baseNeView.info regNeScale
  ) "unexpected BAR slot")

  -- =========================================================================
  -- 3. Universal Duplicate-Write Rejection (peOp, pePool, peReduce, nePool, neChannelReduce)
  -- =========================================================================
  tasks := tasks.push (fun () => checkErr "hardening dup neg: duplicate reg write on peOp rejected" (
    tamperDuplicateWrite basePe1.hwx basePe1.info regWin 16
  ) "duplicate write")

  tasks := tasks.push (fun () => checkErr "hardening dup neg: duplicate reg write on pePool rejected" (
    tamperDuplicateWrite basePePool.hwx basePePool.info regWin 16
  ) "duplicate write")

  tasks := tasks.push (fun () => checkErr "hardening dup neg: duplicate reg write on peReduce rejected" (
    tamperDuplicateWrite basePeReduce.hwx basePeReduce.info regWin 16
  ) "duplicate write")

  tasks := tasks.push (fun () => checkErr "hardening dup neg: duplicate reg write on nePool rejected" (
    tamperDuplicateWrite baseNePool.hwx baseNePool.info regWin 16
  ) "duplicate write")

  tasks := tasks.push (fun () => checkErr "hardening dup neg: duplicate reg write on neChannelReduce rejected" (
    tamperDuplicateWrite baseNeChanRed.hwx baseNeChanRed.info regWin 16
  ) "duplicate write")

  -- =========================================================================
  -- 4. S-07: Missing 64-Byte Alignment Checks (kernBaseOff & planeStride)
  -- =========================================================================
  tasks := tasks.push (fun () => checkErr "hardening S-07 neg: unaligned neConv kernBaseOff (32 % 64 != 0) rejected" (do
    let some kSec := baseConv.info.kernelSection | throw "missing __KERN_0"
    let origK ← readSlice baseConv.hwx kSec.offset.toNat kSec.size.toNat
    let paddedK := origK ++ zeroBytes 64
    rebuildAndVerifyHwx baseConv.hwx baseConv.info 0
      (fun ws => ws.map fun w => if w.byteAddr == regKernelBaseLo then { w with value := 32 } else w)
      (kernelOverride := some paddedK)
  ) "not 64-byte aligned")

  tasks := tasks.push (fun () => checkErr "hardening S-07 neg: unaligned input DMA planeStride (H*rowStride + 32) rejected" (do
    -- Rebuild with a larger input surface (C=2, H=8, W=8 => span=1024) and task Hin=4, planeStride=288.
    -- 288 >= H*rowStride (256) and fits within surface capacity, isolating the 64-byte alignment check.
    let cSmall ← compileConv .h17 { h := 4, w := 8, cin := 2, cout := 2 : Conv1x1Shape }.toConvSpec (mkTestW1x1 2 2 1) none false
    let bigIn ← makeFp16Surface .h17 "in0" "input_0" .input 2 8 8 1
    let bigOut ← makeFp16Surface .h17 "out0" "output_0" .output 2 8 8 1
    let some kSec := cSmall.info.kernelSection | throw "missing __KERN_0"
    let kBytes ← readSlice cSmall.hwx kSec.offset.toNat kSec.size.toNat
    let td0 ← decodeSingleTaskDesc cSmall.hwx cSmall.info
    let plainBad := td0.plainWrites.map fun w =>
      if w.byteAddr == regSrc1DmaPlaneStride then { w with value := 288 } else w
    let em ← emitProgram {
      target := .h17, surfaces := #[bigIn, bigOut],
      tasks := #[{ td0 with plainWrites := plainBad }],
      kernel := some kBytes
    }
    let _ ← verifyHwxTasksWithFootprints em.hwx em.info true
    pure ()
  ) "64-byte aligned")

  tasks := tasks.push (fun () => checkErr "hardening S-07 neg: unaligned output DMA planeStride (H*rowStride + 32) rejected" (do
    let cSmall ← compileConv .h17 { h := 4, w := 8, cin := 2, cout := 2 : Conv1x1Shape }.toConvSpec (mkTestW1x1 2 2 1) none false
    let bigIn ← makeFp16Surface .h17 "in0" "input_0" .input 2 8 8 1
    let bigOut ← makeFp16Surface .h17 "out0" "output_0" .output 2 8 8 1
    let some kSec := cSmall.info.kernelSection | throw "missing __KERN_0"
    let kBytes ← readSlice cSmall.hwx kSec.offset.toNat kSec.size.toNat
    let td0 ← decodeSingleTaskDesc cSmall.hwx cSmall.info
    let plainBad := td0.plainWrites.map fun w =>
      if w.byteAddr == regResDmaPlaneStride then { w with value := 288 } else w
    let em ← emitProgram {
      target := .h17, surfaces := #[bigIn, bigOut],
      tasks := #[{ td0 with plainWrites := plainBad }],
      kernel := some kBytes
    }
    let _ ← verifyHwxTasksWithFootprints em.hwx em.info true
    pure ()
  ) "64-byte aligned")

  -- =========================================================================
  -- 5. S-08: Reject Dead/Unmodeled srcDepCodePrev = 0x41
  -- =========================================================================
  tasks := tasks.push (fun () => checkErr "hardening S-08 neg: src1Dep code=0x41 with src1DmaCfg=0x4e on task 1 rejected" (do
    let fDep ← findTaskRegOffset baseConvRelu.hwx baseConvRelu.info 1 regSrc1Dep
    let fCfg ← findTaskRegOffset baseConvRelu.hwx baseConvRelu.info 1 regSrc1DmaCfg
    let origDep ← readU32LE baseConvRelu.hwx fDep
    let badDep := (origDep &&& 0xffffff00) ||| 0x41
    let hwx1 ← putU32LE baseConvRelu.hwx fDep badDep
    let hwx2 ← putU32LE hwx1 fCfg 0x0000004e
    let info2 ← validateHwx hwx2
    let _ ← verifyHwxTasksWithFootprints hwx2 info2 (requireKnownTask := true)
    pure ()
  ) "code 0x41 invalid")

  tasks := tasks.push (fun () => checkErr "hardening S-08 neg: src2Dep code=0x41 with src2DmaCfg=0x4e on 2-src PE task 1 rejected" (do
    let fDep ← findTaskRegOffset basePe2Multi.hwx basePe2Multi.info 1 regSrc2Dep
    let fCfg ← findTaskRegOffset basePe2Multi.hwx basePe2Multi.info 1 regSrc2DmaCfg
    let origDep ← readU32LE basePe2Multi.hwx fDep
    let badDep := (origDep &&& 0xffffff00) ||| 0x41
    let hwx1 ← putU32LE basePe2Multi.hwx fDep badDep
    let hwx2 ← putU32LE hwx1 fCfg 0x0000004e
    let info2 ← validateHwx hwx2
    let _ ← verifyHwxTasksWithFootprints hwx2 info2 (requireKnownTask := true)
    pure ()
  ) "code 0x41 invalid")

  -- =========================================================================
  -- 6. Stride-2 2x2 Conv Sub-Surface Bounds (`Vane.Verify.verifyConvTaskMulti`)
  -- =========================================================================
  tasks := tasks.push (fun () => checkOk "hardening conv2x2 s=2 pos: valid stride-2 conv2x2 verifies cleanly" (do
    let (_, fps) ← verifyHwxTasksWithFootprints baseConv2x2S2.hwx baseConv2x2S2.info true
    if fps.size != 1 || fps[0]!.authorizedRelocs != baseConv2x2S2.info.relocPatchOffsets then
      throw "conv2x2 s=2 authorizedRelocs mismatch"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "hardening conv2x2 s=2 neg: Hin exceeding bound input surface height rejected" (do
    let fHin ← findTaskRegOffset baseConv2x2S2.hwx baseConv2x2S2.info 0 regHin
    let hwx1 ← putU32LE baseConv2x2S2.hwx fHin 10
    let info1 ← validateHwx hwx1
    let _ ← verifyHwxTasksWithFootprints hwx1 info1 (requireKnownTask := true)
    pure ()
  ) "exceeds bound input surface height")

  tasks := tasks.push (fun () => checkErr "hardening conv2x2 s=2 neg: Win exceeding bound input surface width rejected" (do
    let fWin ← findTaskRegOffset baseConv2x2S2.hwx baseConv2x2S2.info 0 regWin
    let hwx1 ← putU32LE baseConv2x2S2.hwx fWin 10
    let info1 ← validateHwx hwx1
    let _ ← verifyHwxTasksWithFootprints hwx1 info1 (requireKnownTask := true)
    pure ()
  ) "exceeds bound input surface width")

  runTasks parallel tasks

end VerifyHardeningTests
