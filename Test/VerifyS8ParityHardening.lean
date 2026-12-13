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
-- Audit PR 4b: S-08 Remaining Verify.lean vs Machine.lean Parity Hardening
-- ===========================================================================

namespace VerifyS8ParityHardeningTests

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

/-- Re-emit an HWX binary after transforming one task's header, register writes, and/or
    appending extra raw `RegRecord`s, preserving Mach-O `__KERN_0` relocations. -/
private def rebuildAndVerifyHwx
    (hwx : ByteArray) (info : HwxInfo)
    (targetTaskIdx : Nat := 0)
    (transformHeader : Array UInt32 → Except String (Array UInt32) := pure)
    (transformWrites : Array DecodedWrite → Except String (Array DecodedWrite) := pure)
    (extraRecs : Array RegRecord := #[]) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let decodedTasks ← decodeTaskStream info.target textBytes
  let constBytes ← readSlice hwx info.constSection.offset.toNat info.constSection.size.toNat
  let kernelBytes? : Option ByteArray ←
    match info.kernelSection with
    | some kSec => some <$> readSlice hwx kSec.offset.toNat kSec.size.toNat
    | none => pure none
  let scratchSpec? : Option ScratchSpec :=
    match info.scratchSection, info.scratchUsable with
    | some sc, some usable => some { size := sc.size, usable := usable }
    | _, _ => none

  let mut outTasks : Array Task := #[]
  let mut relocTargets : Array (Nat × Nat × Nat) := #[]

  for ti in [:decodedTasks.size] do
    let dt := decodedTasks[ti]!
    let ws ← if ti == targetTaskIdx then transformWrites dt.writes else pure dt.writes
    let mut recs : Array RegRecord := #[]
    let mut i := 0
    while i < ws.size do
      let w := ws[i]!
      let rIdx := recs.size
      if info.relocPatchOffsets.contains w.payloadOffset.toUInt32 then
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
          if info.relocPatchOffsets.contains w1.payloadOffset.toUInt32 then
            relocTargets := relocTargets.push (ti, rIdx, 1)
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value, w1.value])
          i := i + 2
        else
          recs := recs.push (.sequential (w.byteAddr / 4).toUInt16 (some slot) #[w.value])
          i := i + 1
    if ti == targetTaskIdx then
      recs := recs ++ extraRecs
    let hdr0 ← if ti == targetTaskIdx then transformHeader dt.header else pure dt.header
    let totalWords := hdr0.size + recordWordsCount recs
    let h0 ← encodeWord taskHeader0Layout #[("taskId", dt.taskIndex.toUInt32), ("taskWords", totalWords.toUInt32)]
    let hdr := hdr0.set! 0 h0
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

/-- Inject a raw unmodelled DMA register write into task `taskIdx` and run the verifier. -/
private def tamperUnmodelledDmaReg
    (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) (taskIdx : Nat := 0) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) :=
  rebuildAndVerifyHwx hwx info taskIdx pure pure #[.sequential (regAddr / 4).toUInt16 none #[0x40]]

/-- Replace `F` in `neMatmulCommon` (`0x003c`) and `ene = F + 1` in task header word 8. -/
private def tamperMatmulF
    (hwx : ByteArray) (info : HwxInfo) (newF : UInt32) (taskIdx : Nat := 0) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) :=
  rebuildAndVerifyHwx hwx info taskIdx
    (transformHeader := fun hdr => do
      let h8 := hdr[8]!
      -- ene is bits [18:16] in taskHeader8MultiLayout
      let newH8 := (h8 &&& (~~~((7 : UInt32) <<< 16))) ||| (((newF + 1) &&& 7) <<< 16)
      pure (hdr.set! 8 newH8))
    (transformWrites := fun ws => do
      let mut out : Array DecodedWrite := #[]
      for w in ws do
        if w.byteAddr == regNeCommon then
          let cleared := w.value &&& (~~~((7 : UInt32) <<< 19))
          out := out.push { w with value := cleared ||| ((newF &&& 7) <<< 19) }
        else
          out := out.push w
      pure out)

public def runVerifyS8ParityHardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  -- Shared clean fixtures
  let fNePool7 ← spawnFixture parallel "s8 nePool 7x7" fun () =>
    compilePool { target := .h17, op := .max, dims := { c := 8, h := 16, w := 16 }, kh := 7, kw := 7, sh := 2, sw := 2, pad := .same, excludePad := false }
  let fNePool15x8 ← spawnFixture parallel "s8 nePool 15x8" fun () =>
    compilePool { target := .h17, op := .avg, dims := { c := 8, h := 32, w := 32 }, kh := 15, kw := 8, sh := 2, sw := 2, pad := .valid, excludePad := false }
  let fNeChanSum ← spawnFixture parallel "s8 neChannelReduce sum" fun () =>
    compileReduce { target := .h17, op := .sum, dims := { c := 16, h := 4, w := 16 }, axes := { reduceC := true } }
  let fNeChanMean ← spawnFixture parallel "s8 neChannelReduce mean" fun () =>
    compileReduce { target := .h17, op := .mean, dims := { c := 16, h := 4, w := 16 }, axes := { reduceC := true } }
  let fMmM4 ← spawnFixture parallel "s8 neMatmul M=4" fun () =>
    compileMatmul .h17 { b := 1, m := 4, k := 16, n := 32 }
  let fMmM1 ← spawnFixture parallel "s8 neMatmul M=1" fun () =>
    compileMatmul .h17 { b := 1, m := 1, k := 16, n := 32 }
  let fMmB2Multi ← spawnFixture parallel "s8 neMatmul B=2 middle task" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 16, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 64, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "b1",  inputs := #["b"], op := .pe1 .abs },
        { id := "mm",  inputs := #["a", "b1"], op := .matmul 2 false false f16PosOne },
        { id := "out", inputs := #["mm"], op := .pe1 .abs }
      ]
    }
  let fMmL2B1 ← spawnFixture parallel "s8 neMatmul L2 B=1" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[
        { id := "b1",  inputs := #["b"], op := .pe1 .abs },
        { id := "mm",  inputs := #["a", "b1"], op := .matmul 1 false false f16PosOne },
        { id := "out", inputs := #["mm"], op := .pe1 .abs }
      ]
    }
  let fNeAct ← spawnFixture parallel "s8 neAct" fun () =>
    compileNeAct .h17 .relu 8 4 16
  let fPePool ← spawnFixture parallel "s8 pePool" fun () =>
    compilePool { target := .h17, op := .max, dims := { c := 8, h := 8, w := 16 }, kh := 2, kw := 2, sh := 2, sw := 2, pad := .valid }
  let fPeReduce ← spawnFixture parallel "s8 peReduce" fun () =>
    compileReduce { target := .h17, op := .sum, dims := { c := 8, h := 4, w := 16 }, axes := { reduceW := true } }
  let fConv ← spawnFixture parallel "s8 neConv" fun () =>
    let sh : Conv1x1Shape := { h := 4, w := 8, cin := 8, cout := 8 }
    compileConv .h17 sh.toConvSpec (mkM5aW1x1 8 8 1) none false
  let fPe1 ← spawnFixture parallel "s8 peOp" fun () =>
    compilePe .h17 .abs { c := 8, h := 4, w := 16 }
  let fNeView ← spawnFixture parallel "s8 neView" fun () => do
    let vp ← planTranspose { n := 1, c := 8, h := 4, w := 16 } #[0, 2, 1, 3]
    compileView .h17 vp

  let baseNePool7 ← awaitFixture fNePool7
  let baseNePool15x8 ← awaitFixture fNePool15x8
  let baseNeChanSum ← awaitFixture fNeChanSum
  let baseNeChanMean ← awaitFixture fNeChanMean
  let baseMmM4 ← awaitFixture fMmM4
  let baseMmM1 ← awaitFixture fMmM1
  let baseMmB2Multi ← awaitFixture fMmB2Multi
  let baseMmL2B1 ← awaitFixture fMmL2B1
  let baseNeAct ← awaitFixture fNeAct
  let basePePool ← awaitFixture fPePool
  let basePeReduce ← awaitFixture fPeReduce
  let baseConv ← awaitFixture fConv
  let basePe1 ← awaitFixture fPe1
  let baseNeView ← awaitFixture fNeView

  let mut tasks : Array (Unit → TestResult) := #[]

  -- =========================================================================
  -- 0. Positive regressions: legal programs across all tightened op families
  -- =========================================================================
  tasks := tasks.push (fun () => checkOk "s8-4b pos: legal nePool (7x7, 15x8), neChannelReduce (sum/mean), neMatmul (DMA & L2 B=1) verify cleanly" (do
    let s1 ← verifyHwxTasksSummary baseNePool7.hwx baseNePool7.info true
    if s1.nePool != 1 then throw s!"expected 1 nePool task, got {repr s1}"
    let s2 ← verifyHwxTasksSummary baseNePool15x8.hwx baseNePool15x8.info true
    if s2.nePool != 1 then throw s!"expected 1 nePool 15x8 task, got {repr s2}"
    let s3 ← verifyHwxTasksSummary baseNeChanSum.hwx baseNeChanSum.info true
    if s3.neChannelReduce != 1 then throw s!"expected 1 neChannelReduce sum task, got {repr s3}"
    let s4 ← verifyHwxTasksSummary baseNeChanMean.hwx baseNeChanMean.info true
    if s4.neChannelReduce != 1 then throw s!"expected 1 neChannelReduce mean task, got {repr s4}"
    let s5 ← verifyHwxTasksSummary baseMmM4.hwx baseMmM4.info true
    if s5.neMatmul != 1 then throw s!"expected 1 neMatmul M=4 task, got {repr s5}"
    let s6 ← verifyHwxTasksSummary baseMmM1.hwx baseMmM1.info true
    if s6.neMatmul != 1 then throw s!"expected 1 neMatmul M=1 task, got {repr s6}"
    let s7 ← verifyHwxTasksSummary baseMmB2Multi.hwx baseMmB2Multi.info true
    if s7.neMatmul != 1 || s7.total != 3 then throw s!"expected 3 tasks (1 neMatmul), got {repr s7}"
    let s8 ← verifyHwxTasksSummary baseMmL2B1.hwx baseMmL2B1.info true
    if s8.neMatmul != 1 || s8.total != 3 then throw s!"expected 3 tasks (1 L2 B=1 neMatmul), got {repr s8}"
    -- Confirm the L2 B=1 matmul fixture actually uses L2-resident src1 & res
    let txt ← readSlice baseMmL2B1.hwx baseMmL2B1.info.textSection.offset.toNat baseMmL2B1.info.textSection.size.toNat
    let dts ← decodeTaskStream .h17 txt
    let mmTask := dts[1]!
    let some s1w := mmTask.writes.find? (·.byteAddr == regSrc1Cfg) | throw "missing src1Cfg"
    let some rw := mmTask.writes.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
    if (← decodeFieldChecked (portCfgMultiLayout "src1Cfg") s1w.value "mode") != portModeL2 then
      throw "expected L2-resident src1 in baseMmL2B1 fixture"
    if (← decodeFieldChecked resCfgMultiLayout rw.value "mode") != portModeL2 then
      throw "expected L2-resident res in baseMmL2B1 fixture"
    pure ()
  ))

  -- =========================================================================
  -- 1. Item 1: verifyNePoolTaskMulti kw <= 8 cap
  -- =========================================================================
  for badKw in #[9, 15] do
    tasks := tasks.push (fun () => checkErr s!"s8-4b neg #1: nePool kw={badKw} (> 8) rejected by verifier" (do
      let fCfg ← findM5aTaskRegOffset baseNePool7.hwx baseNePool7.info 0 regConvCfg
      let origCfg ← readU32LE baseNePool7.hwx fCfg
      let badCfg := (origCfg &&& (~~~(0x3f : UInt32))) ||| badKw.toUInt32
      tamperM5aTaskReg baseNePool7.hwx baseNePool7.info 0 regConvCfg badCfg
    ) "1..15 x 1..8")

  -- =========================================================================
  -- 2. Item 2: verifyNeChannelReduceTaskMulti neScaleVal finite-norm check
  -- =========================================================================
  let badScales : Array (String × UInt32) := #[
    ("+Inf (0x7c00)", 0x7c00),
    ("-Inf (0xfc00)", 0xfc00),
    ("qNaN (0x7e00)", 0x7e00),
    ("-0.0 (0x8000)", 0x8000)
  ]
  for (lbl, badBits) in badScales do
    tasks := tasks.push (fun () => checkErr s!"s8-4b neg #2a: neChannelReduce sum neScale={lbl} rejected" (do
      tamperM5aTaskReg baseNeChanSum.hwx baseNeChanSum.info 0 regNeScale badBits
    ) "finite normalized fp16")
    tasks := tasks.push (fun () => checkErr s!"s8-4b neg #2b: neChannelReduce mean neScale={lbl} rejected" (do
      tamperM5aTaskReg baseNeChanMean.hwx baseNeChanMean.info 0 regNeScale badBits
    ) "finite normalized fp16")

  -- =========================================================================
  -- 3. Item 3: verifyNeMatmulTaskMulti parity with Machine.lean
  -- =========================================================================
  -- 3a: shMax > 1 rejected (shMax = 2 with shPref = 0 and shPref = 2)
  tasks := tasks.push (fun () => checkErr "s8-4b neg #3a-1: neMatmul shMax=2 (shPref=0) rejected" (do
    let fNc ← findM5aTaskRegOffset baseMmM4.hwx baseMmM4.info 0 regNeCommon
    let orig ← readU32LE baseMmM4.hwx fNc
    -- shMax is bits [18:16] in neMatmulCommonLayout
    let bad := (orig &&& (~~~((7 : UInt32) <<< 16))) ||| ((2 : UInt32) <<< 16)
    tamperM5aTaskReg baseMmM4.hwx baseMmM4.info 0 regNeCommon bad
  ) "invalid shifts (shPref=0, shMin=0, shMax=2)")

  tasks := tasks.push (fun () => checkErr "s8-4b neg #3a-2: neMatmul shPref=shMin=shMax=2 rejected" (do
    let bad ← encodeMatmulCommonWord 32 2 2 2 true
    tamperM5aTaskReg baseMmM4.hwx baseMmM4.info 0 regNeCommon bad
  ) "invalid shifts (shPref=2, shMin=2, shMax=2)")

  -- 3b: Non-minimal F rejected (M=4 with F=3, and M=1 with F=1)
  tasks := tasks.push (fun () => checkErr "s8-4b neg #3b-1: neMatmul non-minimal F=3 for M=4 rejected" (do
    let _ ← tamperMatmulF baseMmM4.hwx baseMmM4.info 3
    pure ()
  ) "must be minimal >= M")

  tasks := tasks.push (fun () => checkErr "s8-4b neg #3b-2: neMatmul non-minimal F=1 for M=1 rejected" (do
    let _ ← tamperMatmulF baseMmM1.hwx baseMmM1.info 1
    pure ()
  ) "must be minimal >= M")

  -- 3c: Staged DMA neMatmul (direct = false) rejected
  tasks := tasks.push (fun () => checkErr "s8-4b neg #3c: staged neMatmul (resCfg direct=0) rejected" (do
    let fRc ← findM5aTaskRegOffset baseMmM4.hwx baseMmM4.info 0 regResCfg
    let orig ← readU32LE baseMmM4.hwx fRc
    -- direct is bit 3 in resCfgMultiLayout
    let bad := orig &&& (~~~((1 : UInt32) <<< 3))
    tamperM5aTaskReg baseMmM4.hwx baseMmM4.info 0 regResCfg bad
  ) "staged neMatmul (direct=false) is not supported")

  -- 3d: L2-resident neMatmul with B > 1 rejected (src1IsL2 and resIsL2)
  tasks := tasks.push (fun () => checkErr "s8-4b neg #3d-1: L2-resident src1 neMatmul with B=2 rejected" (do
    let wL2Src1 ← encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeL2), ("handoffNe", 0), ("handoffPe", 0),
      ("waitNe4", 0), ("waitNe5", 0), ("dmaFlag", 0), ("P", 1),
      ("waitPe20", 0), ("waitPe22", 1)
    ]
    tamperM5aTaskReg baseMmB2Multi.hwx baseMmB2Multi.info 1 regSrc1Cfg wL2Src1
  ) "L2-resident neMatmul requires B=1")

  tasks := tasks.push (fun () => checkErr "s8-4b neg #3d-2: L2-resident res neMatmul with B=2 rejected" (do
    let wL2Res ← encodeWord resCfgMultiLayout #[
      ("mode", portModeL2), ("direct", 0),
      ("waitNe4", 0), ("waitNe5", 0), ("dmaFlag", 1), ("P", 1),
      ("waitPe20", 0), ("waitPe22", 0)
    ]
    tamperM5aTaskReg baseMmB2Multi.hwx baseMmB2Multi.info 1 regResCfg wL2Res
  ) "L2-resident neMatmul requires B=1")

  -- =========================================================================
  -- 4. Item 4: Uniform unmodelled DMA register rejection (0x4d84, 0x5150, 0x5104)
  --    across all 9 task kinds
  -- =========================================================================
  let unmodelledRegs : Array (Nat × String) := #[
    (regSrc1DmaCrop, "0x4d84"),
    (regResDmaViewOff, "0x5150"),
    (regResDmaWarWait, "0x5104")
  ]
  let kindFixtures : Array (String × ByteArray × HwxInfo) := #[
    ("neAct", baseNeAct.hwx, baseNeAct.info),
    ("pePool", basePePool.hwx, basePePool.info),
    ("peReduce", basePeReduce.hwx, basePeReduce.info),
    ("nePool", baseNePool7.hwx, baseNePool7.info),
    ("neChannelReduce", baseNeChanSum.hwx, baseNeChanSum.info),
    ("neConv", baseConv.hwx, baseConv.info),
    ("peOp", basePe1.hwx, basePe1.info),
    ("neView", baseNeView.hwx, baseNeView.info),
    ("neMatmul", baseMmM4.hwx, baseMmM4.info)
  ]
  for (kindName, hwx, info) in kindFixtures do
    for (regAddr, regName) in unmodelledRegs do
      tasks := tasks.push (fun () => checkErr s!"s8-4b neg #4: unmodelled DMA reg {regName} rejected on {kindName}" (do
        let _ ← tamperUnmodelledDmaReg hwx info regAddr 0
        pure ()
      ) "unmodelled DMA register")

  runTasks parallel tasks

end VerifyS8ParityHardeningTests
