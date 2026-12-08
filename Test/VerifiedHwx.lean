module

public import Test.Harness
import Vane.Cli.Emit
import Vane.Proofs.VerifiedHwx

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Conv
open Vane.Backend.SyncAndEmit
open Vane.VerifiedHwx
open Vane.Cli

namespace VerifiedHwxTests

private def expectReject {α : Type} (label : String) (res : Except String α) (needle : String) :
    Except String Unit := do
  if needle.isEmpty then
    throw s!"{label}: test bug: needle must be non-empty"
  match res with
  | .ok _ => throw s!"{label}: expected rejection containing '{needle}', but succeeded"
  | .error e =>
    if (e.splitOn needle).length > 1 then
      pure ()
    else
      throw s!"{label}: error '{e}' did not contain '{needle}'"

private def buildSyntheticDemo (target : Target) : Except String (ByteArray × LoadSections) := do
  let sIn := SurfaceSpec.packed "in0" "input_0" .input 1 16 8 8
  let sOut := SurfaceSpec.packed "out0" "output_0" .output 1 16 8 8
  let recs : Array RegRecord := #[
    .sequential 0x0000 (some 6) #[0x00000001, 0x00000002],
    .sequential 0x1040 (some 7) #[0x00000010, 0x00000020],
    .bitmask 0x1140 0x0005 #[0x00000100, 0x00000200, 0x00000300]
  ]
  let prog : HwxProgram := {
    target := target
    surfaces := #[sIn, sOut]
    constants := zeroBytes 32
    taskStream := { prologue := 1, tasks := #[Task.mk9 recs] }
    ident := some "vane"
  }
  let hwx ← emitHwx prog
  let secs ← buildSections hwx
  pure (hwx, secs)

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

/-- Re-emit a compiled HWX binary after mutating task 0's decoded register writes, preserving
    container validity and rebuilding matching LOAD sections so S1–S5 verifier rejections
    can be tested in isolation through `sealHwx`. -/
private def rebuildTask0Writes
    (hwx : ByteArray) (info : HwxInfo)
    (mutate : Array DecodedWrite → Array DecodedWrite) :
    Except String (ByteArray × LoadSections) := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let decodedTasks ← decodeTaskStream info.target textBytes
  let constBytes ← readSlice hwx info.constSection.offset.toNat info.constSection.size.toNat
  let mut outTasks : Array Task := #[]
  for ti in [:decodedTasks.size] do
    let dt := decodedTasks[ti]!
    let ws := if ti == 0 then mutate dt.writes else dt.writes
    let mut recs : Array RegRecord := #[]
    let mut i := 0
    while i < ws.size do
      let w := ws[i]!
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
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value, w1.value])
          i := i + 2
        else
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value])
          i := i + 1
    let totalWords := dt.header.size + recordWordsCount recs
    let h0 ← encodeWord taskHeader0Layout #[("taskId", dt.taskIndex.toUInt32), ("taskWords", totalWords.toUInt32)]
    let hdr := dt.header.set! 0 h0
    outTasks := outTasks.push { header := hdr, records := recs }
  let stream : TaskStream := {
    prologue := info.target.profile.defaultPrologue
    tasks := outTasks
    trailingZeroBlocks := 0
  }
  let prog : HwxProgram := {
    target := info.target
    surfaces := info.surfaces.map surfaceSpecOf
    constants := constBytes
    taskStream := stream
    ident := some "vane"
  }
  let newHwx ← emitHwx prog
  let newSecs ← buildSections newHwx
  pure (newHwx, newSecs)

private def testPositiveCompiledAndDemo : Except String Unit := do
  -- 1. Real compiled H16 PE program
  let peH16 ← compilePe .h16 .abs { c := 8, h := 4, w := 4 }
  let vh1 ← sealHwx peH16.hwx peH16.sections
  if vh1.hwx != peH16.hwx then
    throw "sealHwx (H16 PE): vh.hwx mismatch"
  if vh1.info.target != .h16 then
    throw s!"sealHwx (H16 PE): expected target h16, got {vh1.info.target.name}"
  if vh1.sections != peH16.sections then
    throw "sealHwx (H16 PE): vh.sections mismatch"
  if vh1.summary.total != 1 || vh1.summary.peOp != 1 then
    throw s!"sealHwx (H16 PE): unexpected summary total={vh1.summary.total}, peOp={vh1.summary.peOp}"

  let vh1t ← sealHwxWithTarget .h16 peH16.hwx peH16.sections
  if vh1t.hwx != peH16.hwx || vh1t.info.target != .h16 || vh1t.summary.total != 1 then
    throw "sealHwxWithTarget (H16 PE): field mismatch"

  -- 2. Real compiled H17 NE conv1x1 program
  let sh : Conv1x1Shape := { h := 4, w := 4, cin := 8, cout := 8 }
  let weights := zeroBytes (2 * sh.cin * sh.cout)
  let convH17 ← compileConv1x1 .h17 sh weights
  let vh2 ← sealHwxWithTarget .h17 convH17.hwx convH17.sections
  if vh2.hwx != convH17.hwx then
    throw "sealHwxWithTarget (H17 conv1x1): vh.hwx mismatch"
  if vh2.info.target != .h17 then
    throw s!"sealHwxWithTarget (H17 conv1x1): expected target h17, got {vh2.info.target.name}"
  if vh2.summary.total != 1 || vh2.summary.neConv != 1 then
    throw s!"sealHwxWithTarget (H17 conv1x1): unexpected summary total={vh2.summary.total}, neConv={vh2.summary.neConv}"

  -- 3. Synthetic demo HWX containers on both H16 and H17
  for tgt in allTargets do
    let (demoHwx, demoSecs) ← buildSyntheticDemo tgt
    let vd ← sealDemoHwx tgt demoHwx demoSecs
    if vd.hwx != demoHwx then
      throw s!"sealDemoHwx ({tgt.name}): vd.hwx mismatch"
    if vd.info.target != tgt then
      throw s!"sealDemoHwx ({tgt.name}): expected target {tgt.name}, got {vd.info.target.name}"
    if vd.sections != demoSecs then
      throw s!"sealDemoHwx ({tgt.name}): vd.sections mismatch"
    if vd.summary.total != 0 then
      throw s!"sealDemoHwx ({tgt.name}): expected summary.total=0, got {vd.summary.total}"

private def testNegativeCorruptMagicAndTruncated : Except String Unit := do
  let peH16 ← compilePe .h16 .abs { c := 8, h := 4, w := 4 }
  let badMagic ← putU8 peH16.hwx 0 ((peH16.hwx.get! 0) ^^^ 0xff)
  expectReject "sealHwx corrupt magic" (sealHwx badMagic peH16.sections) "bad HWX magic"
  expectReject "sealHwxWithTarget corrupt magic" (sealHwxWithTarget .h16 badMagic peH16.sections) "bad HWX magic"
  expectReject "sealDemoHwx corrupt magic" (sealDemoHwx .h16 badMagic peH16.sections) "bad HWX magic"

  let trunc16 := peH16.hwx.extract 0 16
  expectReject "sealHwx truncated 16B" (sealHwx trunc16 peH16.sections) "out of range [32"
  expectReject "sealHwxWithTarget empty" (sealHwxWithTarget .h16 ByteArray.empty peH16.sections) "out of range [32"
  expectReject "sealDemoHwx truncated 16B" (sealDemoHwx .h16 trunc16 peH16.sections) "out of range [32"

  let trunc64 := peH16.hwx.extract 0 64
  expectReject "sealHwx truncated 64B" (sealHwx trunc64 peH16.sections) "exceeds file size"
  expectReject "sealDemoHwx truncated 64B" (sealDemoHwx .h16 trunc64 peH16.sections) "exceeds file size"

private def testNegativeCrossChipTargetMismatch : Except String Unit := do
  let peH16 ← compilePe .h16 .abs { c := 8, h := 4, w := 4 }
  let peH17 ← compilePe .h17 .abs { c := 8, h := 4, w := 4 }
  expectReject "H16 HWX sealed as H17"
    (sealHwxWithTarget .h17 peH16.hwx peH16.sections)
    "verified HWX target mismatch: expected h17, got h16"
  expectReject "H17 HWX sealed as H16"
    (sealHwxWithTarget .h16 peH17.hwx peH17.sections)
    "verified HWX target mismatch: expected h16, got h17"

private def testNegativeCorruptSections : Except String Unit := do
  let peH16 ← compilePe .h16 .abs { c := 8, h := 4, w := 4 }
  let secs := peH16.sections

  let badGen := { secs with generic := ← putU8 secs.generic 0 0x99 }
  expectReject "sealHwx corrupt generic" (sealHwx peH16.hwx badGen) "GENERIC magic"
  expectReject "sealHwxWithTarget corrupt generic" (sealHwxWithTarget .h16 peH16.hwx badGen) "GENERIC magic"

  let badOp := { secs with operation := ← putU8 secs.operation 0 0 }
  expectReject "sealHwx corrupt operation" (sealHwx peH16.hwx badOp) "OPERATION record count"

  let badProc := { secs with procedure := ← putU8 secs.procedure 0 0x99 }
  expectReject "sealHwx corrupt procedure" (sealHwx peH16.hwx badProc) "PROCEDURE section"

  let badTProp := { secs with textProperties := ← putU8 secs.textProperties 0 0x99 }
  expectReject "sealHwx corrupt textProperties" (sealHwx peH16.hwx badTProp) "TEXT_PROPERTIES section"

private def testNegativeDemoSeparation : Except String Unit := do
  let (demoH16, secsH16) ← buildSyntheticDemo .h16
  let (demoH17, secsH17) ← buildSyntheticDemo .h17

  -- Demo container MUST be rejected by compiled sealers
  expectReject "sealHwx rejects H16 demo" (sealHwx demoH16 secsH16) "unrecognized task kind"
  expectReject "sealHwxWithTarget rejects H16 demo" (sealHwxWithTarget .h16 demoH16 secsH16) "unrecognized task kind"
  expectReject "sealHwxWithTarget rejects H17 demo" (sealHwxWithTarget .h17 demoH17 secsH17) "unrecognized task kind"

  -- Demo sealer accepts matching target, rejects wrong target
  let _ ← sealDemoHwx .h16 demoH16 secsH16
  let _ ← sealDemoHwx .h17 demoH17 secsH17
  expectReject "sealDemoHwx rejects H16 demo as H17"
    (sealDemoHwx .h17 demoH16 secsH16)
    "verified demo HWX target mismatch: expected h17, got h16"
  expectReject "sealDemoHwx rejects H17 demo as H16"
    (sealDemoHwx .h16 demoH17 secsH17)
    "verified demo HWX target mismatch: expected h16, got h17"

  -- Demo sealer rejects corrupted sections
  let badGen := { secsH16 with generic := ← putU8 secsH16.generic 0 0x42 }
  expectReject "sealDemoHwx corrupt generic" (sealDemoHwx .h16 demoH16 badGen) "GENERIC magic"
  let badOp := { secsH16 with operation := ← putU8 secsH16.operation 0 0 }
  expectReject "sealDemoHwx corrupt operation" (sealDemoHwx .h16 demoH16 badOp) "OPERATION record count"
  let badProc := { secsH16 with procedure := ← putU8 secsH16.procedure 0 0x42 }
  expectReject "sealDemoHwx corrupt procedure" (sealDemoHwx .h16 demoH16 badProc) "PROCEDURE section"
  let badTProp := { secsH16 with textProperties := ← putU8 secsH16.textProperties 0 0x42 }
  expectReject "sealDemoHwx corrupt textProperties" (sealDemoHwx .h16 demoH16 badTProp) "TEXT_PROPERTIES section"

private def testNegativeS1ToS5TaskTamper : Except String Unit := do
  let peH16 ← compilePe .h16 .abs { c := 8, h := 4, w := 4 }

  -- 1. Inject forbidden unmodelled DMA register (`regSrc1DmaCrop`, 0x4d84) into an otherwise valid HWX
  let (badCropHwx, badCropSecs) ← rebuildTask0Writes peH16.hwx peH16.info fun ws =>
    ws.push { byteAddr := regSrc1DmaCrop, value := 0, barSlot := none, payloadOffset := 0 }
  -- Container + sections are valid on their own, so rejection proves S1–S5 verification runs inside `sealHwx`
  let cropInfo ← validateHwx badCropHwx
  validateSectionsWithInfo cropInfo badCropSecs
  expectReject "sealHwx rejects unmodelled DMA reg"
    (sealHwx badCropHwx badCropSecs)
    "forbidden unmodelled DMA register"
  expectReject "sealHwxWithTarget rejects unmodelled DMA reg"
    (sealHwxWithTarget .h16 badCropHwx badCropSecs)
    "forbidden unmodelled DMA register"

  -- 2. Tamper `regSrc1DmaRowStride` to an unaligned value (violates S4 DMA alignment/stride legality)
  let (badStrideHwx, badStrideSecs) ← rebuildTask0Writes peH16.hwx peH16.info fun ws =>
    ws.map fun w => if w.byteAddr == regSrc1DmaRowStride then { w with value := 1 } else w
  let strideInfo ← validateHwx badStrideHwx
  validateSectionsWithInfo strideInfo badStrideSecs
  expectReject "sealHwx rejects tampered src1DmaRowStride"
    (sealHwx badStrideHwx badStrideSecs)
    "src1DmaRowStride (1) must be >= 8 and 64-byte aligned"

private def testConcreteWitnessPeAneProg : Except String Unit := do
  let (_, cm) ← compileAneProgram Vane.Proofs.witnessPeAneProg .off false
  if cm.info.target != .h16 then
    throw s!"witnessPeAneProg: expected compiled target h16, got {cm.info.target.name}"
  let vh ← sealHwxWithTarget .h16 cm.hwx cm.sections
  if vh.hwx != cm.hwx then
    throw "witnessPeAneProg: vh.hwx mismatch"
  if vh.info.target != .h16 then
    throw s!"witnessPeAneProg: expected sealed target h16, got {vh.info.target.name}"
  if vh.sections != cm.sections then
    throw "witnessPeAneProg: vh.sections mismatch"
  if vh.summary != cm.verifySummary || vh.summary.total != 1 || vh.summary.peOp != 1 then
    throw s!"witnessPeAneProg: unexpected summary total={vh.summary.total}, peOp={vh.summary.peOp}"

private def assertBinEq (path : System.FilePath) (expected : ByteArray) (label : String) : IO Unit := do
  let got ← IO.FS.readBinFile path
  if got != expected then
    throw (IO.userError s!"{label}: file '{path}' byte mismatch (got {got.size}B, expected {expected.size}B)")

private def assertTextEq (path : System.FilePath) (expected : String) (label : String) : IO Unit := do
  let got ← IO.FS.readFile path
  if got != expected then
    throw (IO.userError s!"{label}: file '{path}' text mismatch")

private def testDiskBundleWriters : IO TestResult := do
  let name := "verified_hwx_disk_bundle_writers"
  try
    let peH16 ← match compilePe .h16 .abs { c := 8, h := 4, w := 4 } with
      | .ok c => pure c
      | .error e => return { name := name, passed := false, detail := s!"compilePe failed: {e}" }
    let vh ← match sealHwxWithTarget .h16 peH16.hwx peH16.sections with
      | .ok v => pure v
      | .error e => return { name := name, passed := false, detail := s!"sealHwxWithTarget failed: {e}" }
    let lutPayload ← match buildLutTable .relu6 with
      | .ok lp => pure lp
      | .error e => return { name := name, passed := false, detail := s!"buildLutTable failed: {e}" }
    let (demoH17, demoSecs) ← match buildSyntheticDemo .h17 with
      | .ok d => pure d
      | .error e => return { name := name, passed := false, detail := s!"buildSyntheticDemo failed: {e}" }
    let vd ← match sealDemoHwx .h17 demoH17 demoSecs with
      | .ok v => pure v
      | .error e => return { name := name, passed := false, detail := s!"sealDemoHwx failed: {e}" }

    let tmpDir ← IO.FS.createTempDir
    try
      -- 1. writeVerifiedHwxBundle with optional lut.bin
      let compiledDir := tmpDir / "compiled_with_lut"
      let compiledManifest := "{\"op\":\"pe\",\"target\":\"h16\"}\n"
      writeVerifiedHwxBundle compiledDir vh compiledManifest (some lutPayload.bytes)
      assertBinEq (compiledDir / "program.hwx") vh.hwx "compiled/program.hwx"
      assertBinEq (compiledDir / "generic.bin") vh.sections.generic "compiled/generic.bin"
      assertBinEq (compiledDir / "operation.bin") vh.sections.operation "compiled/operation.bin"
      assertBinEq (compiledDir / "procedure.bin") vh.sections.procedure "compiled/procedure.bin"
      assertBinEq (compiledDir / "text-properties.bin") vh.sections.textProperties "compiled/text-properties.bin"
      assertBinEq (compiledDir / "lut.bin") lutPayload.bytes "compiled/lut.bin"
      assertTextEq (compiledDir / "manifest.json") compiledManifest "compiled/manifest.json"

      -- 2. writeVerifiedHwxBundle without lut.bin
      let noLutDir := tmpDir / "compiled_no_lut"
      writeVerifiedHwxBundle noLutDir vh compiledManifest none
      assertBinEq (noLutDir / "program.hwx") vh.hwx "compiled_no_lut/program.hwx"
      assertBinEq (noLutDir / "generic.bin") vh.sections.generic "compiled_no_lut/generic.bin"
      assertBinEq (noLutDir / "operation.bin") vh.sections.operation "compiled_no_lut/operation.bin"
      assertBinEq (noLutDir / "procedure.bin") vh.sections.procedure "compiled_no_lut/procedure.bin"
      assertBinEq (noLutDir / "text-properties.bin") vh.sections.textProperties "compiled_no_lut/text-properties.bin"
      assertTextEq (noLutDir / "manifest.json") compiledManifest "compiled_no_lut/manifest.json"
      if ← (noLutDir / "lut.bin").pathExists then
        throw (IO.userError "compiled_no_lut: unexpected lut.bin written when lutBytes? = none")

      -- 3. writeVerifiedDemoBundle
      let demoDir := tmpDir / "demo_h17"
      let demoManifest := "{\"target\":\"h17\",\"hwx\":\"program.hwx\"}\n"
      writeVerifiedDemoBundle demoDir vd demoManifest
      assertBinEq (demoDir / "program.hwx") vd.hwx "demo/program.hwx"
      assertBinEq (demoDir / "generic.bin") vd.sections.generic "demo/generic.bin"
      assertBinEq (demoDir / "operation.bin") vd.sections.operation "demo/operation.bin"
      assertBinEq (demoDir / "procedure.bin") vd.sections.procedure "demo/procedure.bin"
      assertBinEq (demoDir / "text-properties.bin") vd.sections.textProperties "demo/text-properties.bin"
      assertTextEq (demoDir / "manifest.json") demoManifest "demo/manifest.json"
      if ← (demoDir / "lut.bin").pathExists then
        throw (IO.userError "demo: unexpected lut.bin written by writeVerifiedDemoBundle")
    finally
      IO.FS.removeDirAll tmpDir

    return { name := name, passed := true, detail := "ok" }
  catch e =>
    return { name := name, passed := false, detail := s!"unexpected error: {e}" }

public def runVerifiedHwxTests (parallel : Bool := true) : IO (Array TestResult) := do
  let pureResults ← runTasks parallel #[
    fun () => checkOk "verified_hwx_positive_compiled_and_demo" testPositiveCompiledAndDemo,
    fun () => checkOk "verified_hwx_concrete_witness_pe_ane_prog" testConcreteWitnessPeAneProg,
    fun () => checkOk "verified_hwx_negative_corrupt_magic_and_truncated" testNegativeCorruptMagicAndTruncated,
    fun () => checkOk "verified_hwx_negative_cross_chip_target_mismatch" testNegativeCrossChipTargetMismatch,
    fun () => checkOk "verified_hwx_negative_corrupt_sections" testNegativeCorruptSections,
    fun () => checkOk "verified_hwx_negative_demo_separation" testNegativeDemoSeparation,
    fun () => checkOk "verified_hwx_negative_s1_s5_task_tamper" testNegativeS1ToS5TaskTamper
  ]
  let ioResult ← testDiskBundleWriters
  return pureResults.push ioResult

end VerifiedHwxTests
