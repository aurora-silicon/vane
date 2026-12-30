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

public def runPeLutTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  let baseConvShape : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 16 }
  let baseConvT ← spawnFixture parallel "baseConv" fun () =>
    compileConv1x1 .h17 baseConvShape (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) true
  let base3DenseS1T ← spawnFixture parallel "base3DenseS1" fun () => compileConv3x3 .h17
    { mode := .dense, h := 8, w := 16, cin := 16, cout := 16, stride := 1, pad := .same }
    (mkTaggedWeights3x3 16 16) (some (mkTaggedBias 16)) true
  let base3DenseS2T ← spawnFixture parallel "base3DenseS2" fun () => compileConv3x3 .h17
    { mode := .dense, h := 16, w := 16, cin := 8, cout := 16, stride := 2, pad := .same }
    (mkTaggedWeights3x3 16 8 true) (some (mkTaggedBias 16)) false
  let base3DwT ← spawnFixture parallel "base3Dw" fun () => compileConv3x3 .h17
    { mode := .depthwise, h := 8, w := 16, cin := 16, cout := 16, stride := 1, pad := .same }
    (mkTaggedWeights3x3 16 1) (some (mkTaggedBias 16)) false
  let baseConv ← awaitFixture baseConvT
  let base3DenseS1 ← awaitFixture base3DenseS1T
  let base3DenseS2 ← awaitFixture base3DenseS2T
  let base3Dw ← awaitFixture base3DwT

  -- =========================================================================
  -- M2.5 Architecture Refactor: Silicon Safety vs Chooser Policy & Program IR
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "m2.5: Vane.Verify accepts silicon-safe task with relaxed chooser policy (F > ceil_log2(Cout))" (do
    -- Cout = 4 has ceil_log2(4) = 2, so F = 3 violates chooser policy (F > ceil_log2(Cout))
    -- yet is 100% silicon-safe (logNE=4, F=3, fat=0, WU=1 <= 3, rep=2, 4 active groups + 4 empty groups).
    let sh3 : ConvSpec := {
      kernelSize := 3, mode := .dense, h := 8, w := 16, cin := 8, cout := 4, stride := 1, pad := .same
    }
    let tRelaxed : Tiling := {
      logNE := 4, f := 3, fat := 0, ocg := 0, shPref := 0, shMax := 4, tileHeight := 8
    }
    -- 1. Safety validator accepts; chooser policy rejects
    validateConvSafety .h17 sh3 tRelaxed
    match validateConvTiling .h17 sh3 tRelaxed with
    | .ok () => throw "expected validateConvTiling to reject F=3 > ceil_log2(Cout=4)=2"
    | .error _ => pure ()
    -- 2. Emit via live verified syncAndEmit pipeline and verify with standalone Vane.Verify
    let ws := mkTaggedWeights3x3 4 8
    let bs := mkTaggedBias 4
    let emitted ← compileConvSingleWithTiling .h17 sh3 ws (some bs) .relu tRelaxed
    let nChecked ← verifyConvHwxTasks emitted.hwx emitted.info (requireConvTask := true)
    if nChecked != 1 then throw s!"expected 1 verified task, got {nChecked}"

    -- Same check for 1x1 conv with F=3 > ceil_log2(Cout=4)=2
    let sh1 : ConvSpec := {
      kernelSize := 1, mode := .dense, h := 8, w := 16, cin := 8, cout := 4, stride := 1, pad := .same
    }
    validateConvSafety .h17 sh1 tRelaxed
    match validateConvTiling .h17 sh1 tRelaxed with
    | .ok () => throw "expected validateConvTiling to reject 1x1 F=3 > ceil_log2(Cout=4)=2"
    | .error _ => pure ()
    let ws1 := mkTaggedWeights 4 8
    let emitted1 ← compileConvSingleWithTiling .h17 sh1 ws1 none .none tRelaxed
    let nChecked1 ← verifyConvHwxTasks emitted1.hwx emitted1.info (requireConvTask := true)
    if nChecked1 != 1 then throw s!"expected 1 verified 1x1 task, got {nChecked1}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m2.5: generic emitProgram supports multi-task ProgramSpec (1x1 + 3x3 verified)" (do
    let spec : Vane.Graph.GraphSpec := {
      target := .h17
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkTaggedWeights 16 16) none .none },
        { id := "c2", inputs := #["c1"], op := .conv3x3 .dense 16 16 1 .same (mkTaggedWeights3x3 16 16) none .relu }
      ]
    }
    let compiled ← Vane.Graph.compileGraph spec
    if compiled.info.taskStream.taskCount != 2 then
      throw s!"expected 2 tasks, got {compiled.info.taskStream.taskCount}"
    let nChecked ← verifyConvHwxTasks compiled.hwx compiled.info (requireConvTask := true)
    if nChecked != 2 then throw s!"expected 2 verified conv tasks, got {nChecked}"
    pure ()
  ))

  -- =========================================================================
  -- M3 Checked Nat -> UInt32/UInt64 Overflow Tests
  -- =========================================================================

  tasks := tasks.push (fun () => checkErr "m3 neg: natToU32Checked rejects 1 <<< 32" (do
    natToU32Checked ((1 : Nat) <<< 32) "test"
  ) "overflows UInt32")

  tasks := tasks.push (fun () => checkErr "m3 neg: natToU64Checked rejects 1 <<< 64" (do
    natToU64Checked ((1 : Nat) <<< 64) "test"
  ) "overflows UInt64")

  tasks := tasks.push (fun () => checkErr "m3 neg: encodeTaskHeader9 rejects taskId = 1 <<< 32 (no silent wrap to 0)" (do
    encodeTaskHeader9 ((1 : Nat) <<< 32) 64 4
  ) "taskId")

  tasks := tasks.push (fun () => checkErr "m3 neg: encodeTaskHeader9 rejects taskId = 65536" (do
    encodeTaskHeader9 65536 64 4
  ) "taskId")

  tasks := tasks.push (fun () => checkErr "m3 neg: makeFp16Surface rejects huge H = 1 <<< 32" (do
    makeFp16Surface .h17 "x" "input_x" .input 1 ((1 : Nat) <<< 32) 8
  ) "overflows UInt32")

  tasks := tasks.push (fun () => checkErr "m3 neg: makeFp16Surface rejects huge W = 1 <<< 32" (do
    makeFp16Surface .h17 "x" "input_x" .input 1 8 ((1 : Nat) <<< 32)
  ) "overflows UInt32")

  tasks := tasks.push (fun () => checkErr "m3 neg: makeFp16Surface rejects UInt64 span overflow" (do
    makeFp16Surface .h17 "x" "input_x" .input 0xffffffff 0xffffffff 0x80000000
  ) "overflows UInt64")

  tasks := tasks.push (fun () => checkErr "m3 neg: encodeKernelStageMulti rejects taskId = 1 <<< 32" (do
    Vane.Backend.SyncAndEmit.encodeKernelStageMulti ((1 : Nat) <<< 32) true false
  ) "overflows UInt32")

  -- =========================================================================
  -- B1-B4 / M1 / M2 / N5 Comprehensive Negative Verifier & Safety Tests
  -- =========================================================================

  -- B2: shMax > 4 and (fat=1, shPref=5) rejected by validateConvSafety directly
  tasks := tasks.push (fun () => checkErr "b2 neg: validateConvSafety rejects shMax=5" (do
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
    let t : Tiling := { logNE := 4, f := 4, fat := 0, ocg := 0, shPref := 0, shMax := 5, tileHeight := 8 }
    validateConvSafety .h17 sh t
  ) "shMax=5")

  tasks := tasks.push (fun () => checkErr "b2 neg: validateConvSafety rejects (fat=1, shPref=5, shMax=5)" (do
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
    let t : Tiling := { logNE := 4, f := 3, fat := 1, ocg := 1, shPref := 5, shMax := 5, tileHeight := 8 }
    validateConvSafety .h17 sh t
  ) "shMax=5")

  -- Helper: emit a custom single-task HWX from a modified TaskDesc/surfaces/reloc flag and run verifyConvHwxTasks
  let emitTaskAndVerify
      (target : Target) (inSurf outSurf : SurfaceSpec) (kernel : ByteArray)
      (td : TaskDesc) (emitReloc : Bool := true)
      (extraRecs : Array RegRecord := #[])
      (headerPatch? : Option (Nat × UInt32) := none) : Except String Unit := do
    let (plainRecs, barRecs) ← packTaskRecordsSplit td.plainWrites td.barWrites
    let allRecs := plainRecs ++ barRecs ++ extraRecs
    let totalTaskWords := 9 + recordWordsCount allRecs
    let mut hdr ← encodeTaskHeader9 td.taskId totalTaskWords td.logNE
    if let some (idx, val) := headerPatch? then
      hdr := hdr.set! idx val
    let prologue : UInt32 := match target with | .h16 => 1 | .h17 => 0
    let stream : TaskStream := { prologue := prologue, tasks := #[{ header := hdr, records := allRecs }] }
    let encStream ← encodeTaskStream target stream
    let mut relocs : Array RelocationSpec := #[]
    if emitReloc then
      for rel in td.kernelRelocs do
        let some (_, _, _, patchOff) :=
          encStream.payloadSites.find? (fun (tIdx, rIdx, pIdx, _) =>
            tIdx == 0 && rIdx == plainRecs.size + rel.barRecIndex && pIdx == rel.payloadWordIndex)
          | throw "missing reloc site"
        relocs := relocs.push { patchOffset := patchOff.toUInt32 }
    let hwx ← emitHwx {
      target := target
      surfaces := #[inSurf, outSurf]
      constants := zeroBytes textConstBytes
      kernel := some kernel
      taskStream := stream
      relocations := relocs
      ident := some "vane"
    }
    let info ← validateHwx hwx
    let _ ← verifyConvHwxTasks hwx info (requireConvTask := true)
    pure ()

  -- Baseline components for structural negative tests
  let baseSh1 : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
  let baseT1 ← unwrap "baseT1" (chooseConvTiling .h17 baseSh1)
  let basePk1 ← unwrap "basePk1" (packConvKernelChunks .h17 baseSh1 baseT1 (mkTaggedWeights 16 16) (some (mkTaggedBias 16)))
  let baseTd1 ← unwrap "baseTd1" (do
    let c ← compileConvSingleWithTiling .h17 baseSh1 (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) .relu baseT1
    decodeSingleTaskDesc c.hwx c.info)
  let baseIn1 ← unwrap "baseIn1" (makeFp16Surface .h17 "x" "input_x" .input 16 8 16)
  let baseOut1 ← unwrap "baseOut1" (makeFp16Surface .h17 "y" "output_y" .output 16 8 16)

  let baseSh1Cout1 : ConvSpec := { kernelSize := 1, h := 4, w := 8, cin := 16, cout := 1 }
  let baseT1C1 ← unwrap "baseT1C1" (chooseConvTiling .h17 baseSh1Cout1)
  let basePk1C1 ← unwrap "basePk1C1" (packConvKernelChunks .h17 baseSh1Cout1 baseT1C1 (mkTaggedWeights 1 16) (some (mkTaggedBias 1)))
  let baseTd1C1 ← unwrap "baseTd1C1" (do
    let c ← compileConvSingleWithTiling .h17 baseSh1Cout1 (mkTaggedWeights 1 16) (some (mkTaggedBias 1)) .none baseT1C1
    decodeSingleTaskDesc c.hwx c.info)
  let baseIn1C1 ← unwrap "baseIn1C1" (makeFp16Surface .h17 "x" "input_x" .input 16 4 8)
  let baseOut1C1 ← unwrap "baseOut1C1" (makeFp16Surface .h17 "y" "output_y" .output 1 4 8)

  let baseSh3Dw1 : ConvSpec := { kernelSize := 3, mode := .depthwise, h := 8, w := 8, cin := 1, cout := 1, stride := 1, pad := .same }
  let baseT3Dw1 ← unwrap "baseT3Dw1" (chooseConvTiling .h17 baseSh3Dw1)
  let basePk3Dw1 ← unwrap "basePk3Dw1" (packConvKernelChunks .h17 baseSh3Dw1 baseT3Dw1 (mkTaggedWeights3x3 1 1) none)
  let baseTd3Dw1 ← unwrap "baseTd3Dw1" (do
    let c ← compileConvSingleWithTiling .h17 baseSh3Dw1 (mkTaggedWeights3x3 1 1) none .none baseT3Dw1
    decodeSingleTaskDesc c.hwx c.info)
  let baseIn3Dw1 ← unwrap "baseIn3Dw1" (makeFp16Surface .h17 "x" "input_x" .input 1 8 8)
  let baseOut3Dw1 ← unwrap "baseOut3Dw1" (makeFp16Surface .h17 "y" "output_y" .output 1 8 8)

  -- B1: non-zero src1BaseLo / resBaseLo, missing/mismatched/nonzero *BaseHi, kernelBaseLo overflow
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero misaligned src1BaseLo rejected" (do
    tamperRegAndVerify baseConv regSrc1BaseLo 32
  ) "64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero aligned src1BaseLo overflowing surface rejected" (do
    tamperRegAndVerify baseConv regSrc1BaseLo 64
  ) "input DMA range")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero aligned resBaseLo overflowing surface rejected" (do
    tamperRegAndVerify baseConv regResBaseLo 64
  ) "output DMA range")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero src1BaseHi rejected" (do
    tamperRegAndVerify baseConv regSrc1BaseHi 1
  ) "input DMA range")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero resBaseHi rejected" (do
    tamperRegAndVerify baseConv regResBaseHi 1
  ) "output DMA range")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: non-zero kernelBaseHi rejected" (do
    tamperRegAndVerify baseConv regKernelBaseHi 1
  ) "exceeds kernel size")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: kernelBaseLo relocation addend overflowing __KERN_0 rejected" (do
    tamperRegAndVerify baseConv regKernelBaseLo 64
  ) "exceeds kernel size")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing src1BaseHi rejected" (do
    let barWrites := baseTd1.barWrites.map fun br =>
      if br.baseByteAddr == regSrc1BaseLo then { br with values := #[0] } else br
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with barWrites := barWrites }
  ) "src1BaseHi")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing resBaseHi rejected" (do
    let barWrites := baseTd1.barWrites.map fun br =>
      if br.baseByteAddr == regResBaseLo then { br with values := #[0] } else br
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with barWrites := barWrites }
  ) "resBaseHi")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing kernelBaseHi rejected" (do
    let barWrites := baseTd1.barWrites.map fun br =>
      if br.baseByteAddr == regKernelBaseLo then { br with values := #[0] } else br
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with barWrites := barWrites }
  ) "kernelBaseHi")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: mismatched BAR slot between src1BaseLo and src1BaseHi rejected" (do
    let mut barWrites : Array BarRegWrite := #[]
    for br in baseTd1.barWrites do
      if br.baseByteAddr == regSrc1BaseLo then
        barWrites := barWrites.push { baseByteAddr := regSrc1BaseLo, barSlot := 6, values := #[0] }
        barWrites := barWrites.push { baseByteAddr := regSrc1BaseHi, barSlot := 7, values := #[0] }
      else
        barWrites := barWrites.push br
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with barWrites := barWrites }
  ) "BAR slot mismatch")

  -- B2: shMax=5, (fat=1, shPref=5, shMax=5), shMin!=shPref, WU+F+fat!=logNE
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: shMax=5 rejected" (do
    let wBad ← encodeWord neCommonLayout #[
      ("kind", 0), ("shPref", 0), ("shMin", 0), ("shMax", 5), ("F", 4), ("wide3x3", 0)
    ]
    tamperRegAndVerify baseConv regNeCommon wBad
  ) "shMax=5")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: (fat=1, shPref=5, shMax=5) rejected" (do
    let fOffCom ← findRegFileOffset baseConv.hwx baseConv.info regNeCommon
    let fOffTile ← findRegFileOffset baseConv.hwx baseConv.info regNeTile
    let wCom ← encodeWord neCommonLayout #[
      ("kind", 0), ("shPref", 5), ("shMin", 5), ("shMax", 5), ("F", 3), ("wide3x3", 0)
    ]
    let wTile ← encodeWord neTileLayout #[("ocg", 1), ("fat", 1), ("WU", 0)]
    let hwx1 ← putU32LE baseConv.hwx fOffCom wCom
    let hwx2 ← putU32LE hwx1 fOffTile wTile
    let info ← validateHwx hwx2
    let _ ← verifyConvHwxTasks hwx2 info (requireConvTask := true)
    pure ()
  ) "shMax=5")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: shMin < shPref rejected" (do
    let wBad ← encodeWord neCommonLayout #[
      ("kind", 0), ("shPref", 1), ("shMin", 0), ("shMax", 4), ("F", 4), ("wide3x3", 0)
    ]
    tamperRegAndVerify baseConv regNeCommon wBad
  ) "shMin")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: WU + F + fat != logNE rejected" (do
    let fOff ← findRegFileOffset baseConv.hwx baseConv.info regNeTile
    let orig ← readU32LE baseConv.hwx fOff
    let curWu := ((orig >>> 4) &&& 0x3).toNat
    let badWu := if curWu < 3 then curWu + 1 else curWu - 1
    let wBad := (orig &&& (~~~((0x3 : UInt32) <<< 4))) ||| (badWu.toUInt32 <<< 4)
    tamperRegAndVerify baseConv regNeTile wBad
  ) "!= logNE(")

  -- 1x1 with wide3x3=1 or dwGroups
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: 1x1 with wide3x3=1 rejected" (do
    let fOff ← findRegFileOffset baseConv.hwx baseConv.info regNeCommon
    let cur ← readU32LE baseConv.hwx fOff
    tamperRegAndVerify baseConv regNeCommon (cur ||| ((1 : UInt32) <<< 27))
  ) "wide3x3")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: 1x1 with dwGroups (0x0030) rejected" (do
    let wDw ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
    let plain := baseTd1.plainWrites.push { byteAddr := regDwGroups, value := wDw }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "dwGroups")

  -- Invalid dwGroups (perGroupIn != 1, Cin != Cout, Cin == 1)
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: dwGroups perGroupIn != 1 rejected" (do
    let wDwBad ← encodeWord dwGroupsLayout #[("perGroupIn", 2)]
    tamperReg3x3AndVerify base3Dw regDwGroups wDwBad
  ) "perGroupIn")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: dwGroups with Cin != Cout rejected" (do
    let shUnequal : ConvSpec := { kernelSize := 3, mode := .dense, h := 8, w := 16, cin := 8, cout := 16, stride := 1, pad := .same }
    let tU ← chooseConvTiling .h17 shUnequal
    let pkU ← packConvKernelChunks .h17 shUnequal tU (mkTaggedWeights3x3 16 8) none
    let cU ← compileConvSingleWithTiling .h17 shUnequal (mkTaggedWeights3x3 16 8) none .none tU
    let tdU ← decodeSingleTaskDesc cU.hwx cU.info
    let inU ← makeFp16Surface .h17 "x" "input_x" .input 8 8 16
    let outU ← makeFp16Surface .h17 "y" "output_y" .output 16 8 16
    let wDw ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
    let plain := tdU.plainWrites.push { byteAddr := regDwGroups, value := wDw }
    emitTaskAndVerify .h17 inU outU pkU.bytes { tdU with plainWrites := plain }
  ) "Cin == Cout")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: dwGroups with Cin == Cout == 1 rejected" (do
    let wDw ← encodeWord dwGroupsLayout #[("perGroupIn", 1)]
    let plain := baseTd3Dw1.plainWrites.push { byteAddr := regDwGroups, value := wDw }
    emitTaskAndVerify .h17 baseIn3Dw1 baseOut3Dw1 basePk3Dw1.bytes { baseTd3Dw1 with plainWrites := plain }
  ) "Cin == Cout > 1")

  -- Stride-2 Win/Hin mismatch
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: stride-2 Win mismatch rejected" (do
    tamperReg3x3AndVerify base3DenseS2 regWin 15
  ) "Win=")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: stride-2 Hin mismatch rejected" (do
    tamperReg3x3AndVerify base3DenseS2 regHin 15
  ) "Hin=")

  -- resCfg.direct=true when !expectedDirect, and resDep.direct mismatch vs resCfg.direct
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: illegal resCfg.direct=1 on staged conv rejected" (do
    let shSt : ConvSpec := { kernelSize := 1, h := 2, w := 64, cin := 8, cout := 8 }
    let tSt : Tiling := { logNE := 3, f := 3, fat := 0, ocg := 0, shPref := 3, shMax := 3, tileHeight := 1 }
    let cSt ← compileConvSingleWithTiling .h17 shSt (mkTaggedWeights 8 8) none .none tSt
    let wBad ← encodeWord resCfgLayout #[("mode", 2), ("direct", 1), ("P", 1)]
    let fOff ← findRegFileOffset cSt.hwx cSt.info regResCfg
    let badHwx ← putU32LE cSt.hwx fOff wBad
    let badInfo ← validateHwx badHwx
    let _ ← verifyConvHwxTasks badHwx badInfo (requireConvTask := true)
    pure ()
  ) "resCfg direct")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: resDep.direct mismatch vs resCfg.direct rejected" (do
    let wBad ← encodeWord resDepLayout #[("code", resDepCode .h17), ("task", 0), ("direct", 0)]
    tamperRegAndVerify baseConv regResDep wBad
  ) "resDep direct")

  -- scalarBias missing / spurious / combined with biasInKernel=1
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing scalarBias for dense Cout=1 rejected" (do
    let plain := baseTd1C1.plainWrites.filter (fun w => w.byteAddr != regScalarBias)
    emitTaskAndVerify .h17 baseIn1C1 baseOut1C1 basePk1C1.bytes { baseTd1C1 with plainWrites := plain }
  ) "scalarBias")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: spurious scalarBias for Cout > 1 rejected" (do
    let plain := baseTd1.plainWrites.push { byteAddr := regScalarBias, value := 0x3c00 }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "scalarBias")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: dense Cout=1 with biasInKernel=1 rejected" (do
    let wOpBad ← encodeWord neOpLayout #[("biasInKernel", 1), ("relu", 0), ("lut", 0), ("edgePad", 0)]
    let plain := baseTd1C1.plainWrites.map fun w =>
      if w.byteAddr == regNeOp then { w with value := wOpBad } else w
    emitTaskAndVerify .h17 baseIn1C1 baseOut1C1 basePk1C1.bytes { baseTd1C1 with plainWrites := plain }
  ) "biasInKernel=0")

  -- Missing Mach-O kernel relocation
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing Mach-O kernel relocation rejected" (do
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (emitReloc := false)
  ) "relocation")

  -- DMA stride / alignment / span violations
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: unaligned input DMA row stride rejected" (do
    tamperRegAndVerify baseConv regSrc1DmaRowStride 32
  ) "64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: input DMA plane stride < H*rowStride rejected" (do
    tamperRegAndVerify baseConv regSrc1DmaPlaneStride 64
  ) "plane stride")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: output DMA plane stride exceeding surface rejected" (do
    tamperRegAndVerify baseConv regResDmaPlaneStride 0x10000
  ) "output DMA range")

  -- Duplicate register write
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: duplicate register write rejected" (do
    let dupRec := RegRecord.sequential (regWin / 4).toUInt16 none #[16]
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (extraRecs := #[dupRec])
  ) "duplicate write")

  -- B3: chunkSlot on20==0, task!=0, missing active chunk slot, spurious extra chunk slot,
  --     chunkOffset % 64 != 0, under-sized stride-1 chunkSize, truncated sparse chunk
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: chunkSlot on20==0 rejected" (do
    let wBad ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 0), ("task", 0)]
    tamperRegAndVerify baseConv (regChunkSlot 0) wBad
  ) "on20=1")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: chunkSlot task != taskId rejected" (do
    let wBad ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 1)]
    tamperRegAndVerify baseConv (regChunkSlot 0) wBad
  ) "taskId")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: missing required active chunk slot rejected" (do
    let plain := baseTd1.plainWrites.filter fun w =>
      w.byteAddr != regChunkSlot 15 && w.byteAddr != regChunkOffset 15 && w.byteAddr != regChunkSize 15
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "missing required active chunk slot")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: spurious extra chunk slot rejected" (do
    let wSlot ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 0)]
    let plain := baseTd1C1.plainWrites ++ #[
      { byteAddr := regChunkSlot 1, value := wSlot },
      { byteAddr := regChunkOffset 1, value := 0 },
      { byteAddr := regChunkSize 1, value := 64 }
    ]
    emitTaskAndVerify .h17 baseIn1C1 baseOut1C1 basePk1C1.bytes { baseTd1C1 with plainWrites := plain }
  ) "spurious chunk slot")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: misaligned chunkOffset % 64 != 0 rejected" (do
    tamperRegAndVerify baseConv (regChunkOffset 0) 32
  ) "64-byte aligned")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: under-sized stride-1 chunkSize rejected" (do
    -- base3DenseS1 has Cin=16, 1 output/group, 9 taps + 1 bias = 290B -> min 320B; 64B is too small
    tamperReg3x3AndVerify base3DenseS1 (regChunkSize 0) 64
  ) "minimum required")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: truncated stride-2 sparse chunk u24 length rejected" (do
    -- Overwrite block 0's u24 length in __KERN_0 (immediately after chunk 0's block-0 bias) to exceed chunkSize
    let some kSec := base3DenseS2.info.kernelSection
      | throw "missing __KERN_0"
    let fCom ← findRegFileOffset base3DenseS2.hwx base3DenseS2.info regNeCommon
    let fTile ← findRegFileOffset base3DenseS2.hwx base3DenseS2.info regNeTile
    let fOff0 ← findRegFileOffset base3DenseS2.hwx base3DenseS2.info (regChunkOffset 0)
    let f := (← decodeFieldChecked neCommonLayout (← readU32LE base3DenseS2.hwx fCom) "F").toNat
    let ocg := (← decodeFieldChecked neTileLayout (← readU32LE base3DenseS2.hwx fTile) "ocg").toNat
    let cOff0 := (← readU32LE base3DenseS2.hwx fOff0).toNat
    let groups := (1 : Nat) <<< f
    let blk := (1 : Nat) <<< ocg
    let cout := base3DenseS2.shape.cout
    let blk0 := if cout >= groups * blk then blk else cout / groups + (if cout % groups > 0 then 1 else 0)
    let u24FileOff := kSec.offset.toNat + cOff0 + 2 * blk0
    let hwx1 ← putU8 base3DenseS2.hwx u24FileOff 0x00
    let hwx2 ← putU8 hwx1 (u24FileOff + 1) 0x80
    let hwx3 ← putU8 hwx2 (u24FileOff + 2) 0x00
    let info ← validateHwx hwx3
    let _ ← verifyConvHwxTasks hwx3 info (requireConvTask := true)
    pure ()
  ) "exceeds chunk end")

  -- B4: tampered task header words 0..7
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: header[0] reserved bits [31:27] != 0 rejected" (do
    let textBytes ← readSlice baseConv.hwx baseConv.info.textSection.offset.toNat baseConv.info.textSection.size.toNat
    let tasks ← decodeTaskStream baseConv.info.target textBytes
    let some t0 := tasks[0]? | throw "no task 0"
    let h0FileOff := baseConv.info.textSection.offset.toNat + t0.startOffset
    let h0 ← readU32LE baseConv.hwx h0FileOff
    let badHwx ← putU32LE baseConv.hwx h0FileOff (h0 ||| ((1 : UInt32) <<< 27))
    let info ← validateHwx badHwx
    let _ ← verifyConvHwxTasks badHwx info (requireConvTask := true)
    pure ()
  ) "reserved")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: header[1] != 0 rejected" (do
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (headerPatch? := some (1, 1))
  ) "header[1]")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: header[2] tampered rejected" (do
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (headerPatch? := some (2, 0x04000069))
  ) "header[2]")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: header[4] tampered rejected" (do
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (headerPatch? := some (4, 0x00fff869))
  ) "header[4]")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: header[5] != 0 rejected" (do
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes baseTd1 (headerPatch? := some (5, 1))
  ) "header[5..7]")

  -- B4: tampered src1Fmt / resFmt / src1DmaCfg / neScale / out0..out5
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered src1DmaCfg rejected" (do
    tamperRegAndVerify baseConv regSrc1DmaCfg 0x000000cf
  ) "src1DmaCfg")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered src1Fmt rejected" (do
    tamperRegAndVerify baseConv regSrc1Fmt 0x01002030
  ) "src1Fmt")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered resFmt rejected" (do
    tamperRegAndVerify baseConv regResFmt 0x01302030
  ) "resFmt")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered neScale rejected" (do
    tamperRegAndVerify baseConv regNeScale 0x00004000
  ) "neScale")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered out0 rejected" (do
    tamperRegAndVerify baseConv regOut0 0x00000013
  ) "out0")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered out2 form rejected" (do
    tamperRegAndVerify baseConv regOut2 0x000000e1
  ) "out2")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: tampered out5 rejected" (do
    tamperRegAndVerify baseConv regOut5 0x20010700
  ) "out5")

  -- B4: missing BAR-4 on src1Dep / resDep & bad code/task
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: src1Dep without BAR-4 rejected" (do
    let barWrites := baseTd1.barWrites.filter (fun br => br.baseByteAddr != regSrc1Dep)
    let wSrcDep ← encodeWord src1DepLayout #[("code", 0x21), ("task", 0)]
    let plain := baseTd1.plainWrites.push { byteAddr := regSrc1Dep, value := wSrcDep }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain, barWrites := barWrites }
  ) "BAR slot 4")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: resDep without BAR-4 rejected" (do
    let barWrites := baseTd1.barWrites.filter (fun br => br.baseByteAddr != regResDep)
    let wResDep ← encodeWord resDepLayout #[("code", resDepCode .h17), ("task", 0), ("direct", 1)]
    let plain := baseTd1.plainWrites.push { byteAddr := regResDep, value := wResDep }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain, barWrites := barWrites }
  ) "BAR slot 4")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: src1Dep bad code rejected" (do
    tamperRegAndVerify baseConv regSrc1Dep 0x00000022
  ) "src1Dep code")

  -- B4: direct-mode staged register 0x4150 present
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: direct-mode 0x4150 (resChanStride) present rejected" (do
    let plain := baseTd1.plainWrites.push { byteAddr := regResChanStride, value := 32 }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "direct mode must omit")

  -- N5: inSurf.n != 1 and unaligned L2 bases
  tasks := tasks.push (fun () => checkErr "m2 neg verifier: inSurf.n != 1 rejected" (do
    let badSpan := 2 * baseIn1.batchStride
    let badAlloc := (alignUp badSpan.toNat pageSize).toUInt64
    let badIn : SurfaceSpec := {
      baseIn1 with
      n := 2
      sectionSize := some badSpan
      allocSize := some badAlloc
    }
    emitTaskAndVerify .h17 badIn baseOut1 basePk1.bytes baseTd1
  ) "single-batch")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: unaligned L2 src1Base % 64 != 0 rejected" (do
    let fOffSrc ← findRegFileOffset baseConv.hwx baseConv.info regSrc1Base
    let fOffRes ← findRegFileOffset baseConv.hwx baseConv.info regResBase
    let curRes ← readU32LE baseConv.hwx fOffRes
    let hwx1 ← putU32LE baseConv.hwx fOffSrc 32
    let hwx2 ← putU32LE hwx1 fOffRes (curRes + 64)
    let info ← validateHwx hwx2
    let _ ← verifyConvHwxTasks hwx2 info (requireConvTask := true)
    pure ()
  ) "L2 src1Base")

  tasks := tasks.push (fun () => checkErr "m2 neg verifier: unaligned L2 resBase % 64 != 0 rejected" (do
    let fOff ← findRegFileOffset baseConv.hwx baseConv.info regResBase
    let cur ← readU32LE baseConv.hwx fOff
    tamperRegAndVerify baseConv regResBase (cur + 32)
  ) "64-byte aligned")

  -- =========================================================================
  -- Milestone 3 Tests: Float16, PE, 128B LUTs, Fused Conv+LUT, & M3 Verifier
  -- =========================================================================

  -- 1. Float16 / Float32 / math helpers
  tasks := tasks.push (fun () => checkOk "m3: Float16 exhaustive 65536 bit-pattern round-trip & f16ToF32Bits" (do
    for i in [:65536] do
      let h := i.toUInt16
      let f := f16ToFloat h
      let f32 := f16ToF32Bits h
      if f16IsNaN h then
        if !f.isNaN then throw s!"NaN 0x{Nat.toDigits 16 h.toNat} did not convert to NaN"
        let rt := floatToF16 f
        if rt != f16QNaN then throw s!"NaN round-trip gave {toHex rt.toNat}"
        if (f32 &&& 0x7f800000) != 0x7f800000 || (f32 &&& 0x007fffff) == 0 then
          throw s!"f16ToF32Bits NaN failed for {toHex h.toNat}: {toHex f32.toNat}"
      else
        let rt := floatToF16 f
        if rt != h then
          throw s!"round-trip mismatch for {toHex h.toNat}: got {toHex rt.toNat}"
        let cz := floatToF16CanonicalZero f
        if h == f16NegZero then
          if cz != f16PosZero then throw "canonicalZero failed on -0.0"
        else if cz != h then
          throw s!"canonicalZero mismatch for {toHex h.toNat}"
    -- Spot check f16ToF32Bits exact IEEE-754 binary32 values
    if f16ToF32Bits 0x3c00 != 0x3f800000 then throw "f16ToF32Bits(1.0) mismatch"
    if f16ToF32Bits 0xbc00 != 0xbf800000 then throw "f16ToF32Bits(-1.0) mismatch"
    if f16ToF32Bits 0x3e00 != 0x3fc00000 then throw "f16ToF32Bits(1.5) mismatch"
    if f16ToF32Bits 0x0001 != 0x33800000 then throw "f16ToF32Bits(2^-24) mismatch"
    if f16ToF32Bits 0x8000 != 0x80000000 then throw "f16ToF32Bits(-0.0) mismatch"
    if f16ToF32Bits 0x7c00 != 0x7f800000 then throw "f16ToF32Bits(+inf) mismatch"
    if f16ToF32Bits 0xfc00 != 0xff800000 then throw "f16ToF32Bits(-inf) mismatch"
    -- prevF16 checks
    if prevF16 0x0000 != 0x8001 then throw "prevF16(+0) != -2^-24"
    if prevF16 0x8000 != 0x8001 then throw "prevF16(-0) != -2^-24"
    if prevF16 0x0001 != 0x0000 then throw "prevF16(+2^-24) != +0"
    if prevF16 0x3c00 != 0x3bff then throw "prevF16(1.0) != 0x3bff"
    if prevF16 0x8001 != 0x8002 then throw "prevF16(-2^-24) != -2*2^-24"
    if prevF16 0xfbff != 0xfc00 then throw "prevF16(-65504) != -inf"
    if prevF16 0xfc00 != 0xfc00 then throw "prevF16(-inf) != -inf"
    -- erfApprox & expm1 accuracy checks
    if Float.abs (erfApprox 0.0) > 1e-12 then throw "erfApprox(0) != 0"
    if Float.abs (erfApprox 1.0 - 0.8427007929) > 2e-6 then throw s!"erfApprox(1.0)={erfApprox 1.0}"
    if Float.abs (erfApprox (-1.0) + 0.8427007929) > 2e-6 then throw "erfApprox(-1.0) oddness"
    if Float.abs (erfApprox 2.0 - 0.9953222650) > 2e-6 then throw s!"erfApprox(2.0)={erfApprox 2.0}"
    if Float.abs (expm1 1e-6 - 1.0000005e-6) > 1e-12 then throw "expm1(1e-6) inaccurate"
    if Float.abs (expm1 (-1.0) - (Float.exp (-1.0) - 1.0)) > 1e-12 then throw "expm1(-1) inaccurate"
    -- rna16 rounding checks (ties away, -0 -> +0, NaN -> +0, overflow at 65520)
    if rna16 (1.0 + ldexp 1.0 (-11)) != 0x3c01 then throw "rna16 ties-away failed"
    if rna16 (-0.0) != 0x0000 then throw "rna16(-0.0) != +0.0"
    if rna16 (0.0 / 0.0) != 0x0000 then throw "rna16(NaN) != +0.0"
    if rna16 65520.0 != 0x7c00 then throw "rna16(65520) != +inf"
    if rna16 (-65520.0) != 0xfc00 then throw "rna16(-65520) != -inf"
    if rna16 65519.0 != 0x7bff then throw "rna16(65519) != 65504"
    -- parseFloat?
    match parseFloat? "-1.25e-2" with
    | some v => if Float.abs (v + 0.0125) > 1e-12 then throw "parseFloat? -1.25e-2 mismatch"
    | none => throw "parseFloat? failed on -1.25e-2"
    pure ()
  ))

  -- 2. PE bitfields, tiling, 1-source & 2-source & broadcasts & H16 staged
  tasks := tasks.push (fun () => checkOk "m3: PE 1-source ops (abs, square, linear, 3-step chain, scalars) on H16 & H17" (do
    let d : TensorDims := { c := 8, h := 16, w := 24 }
    let divOp ← PeOp.scalarDiv (floatToF16 4.0)
    let ops : Array PeOp := #[
      .abs,
      .square,
      PeOp.linearActivation (floatToF16 1.5) (floatToF16 (-0.25)),
      .chain (some (floatToF16 1.5)) (some (floatToF16 (-0.25))) (some (floatToF16 0.5)),
      PeOp.scalarAdd (floatToF16 2.0),
      PeOp.scalarSub (floatToF16 3.0),
      PeOp.scalarRSub (floatToF16 5.0),
      PeOp.scalarMul (floatToF16 (-0.5)),
      divOp
    ]
    for tgt in #[Target.h16, Target.h17] do
      for op in ops do
        let c ← compilePe tgt op d
        let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
        if s.peOp != 1 || s.total != 1 then
          throw s!"expected 1 verified PE task for {tgt.name}/{op.opName}, got {repr s}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m3 neg: PE scalarDiv rejects zero divisor" (do
    PeOp.scalarDiv 0x0000
  ) "non-zero")

  tasks := tasks.push (fun () => checkErr "m3 neg: PE empty chain rejected" (do
    compilePe .h17 (.chain none none none) { c := 4, h := 4, w := 4 }
  ) "at least one")

  tasks := tasks.push (fun () => checkOk "m3: PE 2-source binary ops + broadcasts + whole2 + large multi-tile on H16 & H17" (do
    let dFull : TensorDims := { c := 4, h := 8, w := 16 }
    let binOps : Array (PeBinOp × Bool) := #[
      (.add, false), (.sub, false), (.sub, true), (.mul, false), (.max, false), (.min, false)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (bop, rev) in binOps do
        let c ← compilePe tgt (.binary bop dFull dFull rev) dFull
        let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
        if s.peOp != 1 then throw s!"expected 1 PE task for {bop.name}"
    -- Broadcast shapes: [C,1,1], [1,H,W], [1,1,W] with th < H (whole2!), [C,H,1], [1,1,1]
    let bcastPairs : Array (TensorDims × TensorDims × Bool) := #[
      ({ c := 8, h := 8, w := 16 }, { c := 8, h := 1, w := 1 }, false),
      ({ c := 8, h := 8, w := 16 }, { c := 1, h := 8, w := 16 }, false),
      ({ c := 8, h := 8, w := 16 }, { c := 8, h := 8, w := 1 }, false),
      ({ c := 8, h := 8, w := 16 }, { c := 1, h := 1, w := 1 }, false),
      ({ c := 1, h := 8, w := 16 }, { c := 8, h := 1, w := 1 }, true),
      -- Large multi-tile triggering th < H with [1,1,W] row broadcast (whole2 = true)
      ({ c := 256, h := 64, w := 128 }, { c := 1, h := 1, w := 128 }, false)
    ]
    for (s1, s2, rev) in bcastPairs do
      for tgt in #[Target.h16, Target.h17] do
        let c ← compilePe tgt (.binary .add s1 s2 rev) s1
        let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
        if s.peOp != 1 then throw "expected 1 PE task for broadcast"
    -- Also explicit whole2 forced tiling check: [1,4,8,16] + [1,1,1,16] with th=4 < H=8
    let cWhole2 ← compilePe .h17 (.binary .add { c := 4, h := 8, w := 16 } { c := 1, h := 1, w := 16 } false)
      { c := 4, h := 8, w := 16 } (tilingOverride := some { k := 4, tileHeight := 4 })
    let sW2 ← verifyHwxTasksSummary cWhole2.hwx cWhole2.info (requireKnownTask := true)
    if sW2.peOp != 1 then throw "whole2 explicit tiling failed"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m3: PE H16 staged-result edge case (k=5, W=56)" (do
    let d : TensorDims := { c := 4, h := 8, w := 56 }
    if peIsDirect .h16 56 5 then throw "expected peIsDirect(.h16, 56, 5) == false"
    if !peIsDirect .h17 56 5 then throw "expected peIsDirect(.h17, 56, 5) == true"
    let cH16 ← compilePe .h16 .abs d (tilingOverride := some { k := 5, tileHeight := 8 })
    if cH16.direct then throw "expected H16 k=5 W=56 to use staged result mode"
    let s ← verifyHwxTasksSummary cH16.hwx cH16.info (requireKnownTask := true)
    if s.peOp != 1 then throw "H16 staged PE verification failed"
    -- Auto chooser on H16 should prefer direct mode (e.g. k=6)
    let cAuto ← compilePe .h16 .abs d
    if !cAuto.direct then throw "expected H16 auto PE chooser to prefer direct mode"
    pure ()
  ))

  -- 3. LUT table generation, invariants, parameter validation, & mathematical accuracy
  tasks := tasks.push (fun () => checkOk "m3: all 23 LUT specs generate valid 128B tables (zero reserved, +0 canon, accurate eval)" (do
    let allSpecs : Array LutSpec := #[
      .relu6,
      .clip (-1.5) 2.5,
      .leakyRelu 0.25,
      .abs,
      .sign,
      .threshold 0.5,
      .thresholdedRelu 1.0,
      .hardSigmoid 0.2 0.5,
      .hardSigmoid 0.5 0.25,
      .clampMax (-0.5),
      .clampMin 2.0,
      .elu 1.0,
      .elu 0.5,
      .tanh,
      .scaledTanh 2.0 0.5,
      .scaledTanh (-2.0) 0.5,
      .erf,
      .sigmoid,
      .gelu,
      .silu,
      .exp2,
      .exp,
      .sqrt,
      .rsqrt 0.0,
      .rsqrt 0.0625,
      .inverse,
      .log2
    ]
    for spec in allSpecs do
      let lp ← buildLutTable spec
      if lp.words.size != 64 || lp.bytes.size != 128 then
        throw s!"{spec.name}: expected 64 words / 128 bytes"
      for wi in [43 : 64] do
        if lp.words[wi]! != 0 then
          throw s!"{spec.name}: reserved word {wi} non-zero"
      for wi in [:41] do
        if lp.words[wi]! == f16NegZero then
          throw s!"{spec.name}: table word {wi} contains -0.0 (0x8000)"

    -- Verify mathematical accuracy of evalLutTable against analytical formulas
    let checkEval (label : String) (spec : LutSpec) (xs : Array Float) (exactFn : Float → Float) (tol : Float) : Except String Unit := do
      let lp ← buildLutTable spec
      for x in xs do
        let xh := floatToF16 x
        let xf := f16ToFloat xh
        let gotBits := evalLutTable lp.words lp.preScaleBits lp.inputShiftBits xh
        let got := f16ToFloat gotBits
        let want := exactFn xf
        let err := Float.abs (got - want)
        if err > tol then
          throw s!"{label} at x={xf}: got={got}, want={want}, err={err} > tol={tol}"

    let grid : Array Float := #[-6.0, -3.5, -2.0, -1.25, -0.5, -0.125, 0.0, 0.125, 0.5, 1.25, 2.0, 3.5, 7.0]
    let posGrid : Array Float := #[0.125, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 4.0, 9.0, 16.0]
    let invSqrt2 := 0.707106781186547524400844362104849039

    checkEval "relu6" .relu6 grid (fun x => max 0.0 (min 6.0 x)) 0.0
    checkEval "clip" (.clip (-1.5) 2.5) grid (fun x => max (-1.5) (min 2.5 x)) 0.0
    checkEval "leaky_relu" (.leakyRelu 0.25) grid (fun x => if x < 0.0 then 0.25 * x else x) 1e-3
    checkEval "abs" .abs grid Float.abs 0.0
    checkEval "sign" .sign grid (fun x => if x < 0.0 then -1.0 else if x > 0.0 then 1.0 else 0.0) 0.0
    checkEval "threshold" (.threshold 0.5) grid (fun x => max x 0.5) 0.0
    checkEval "thresholded_relu" (.thresholdedRelu 1.0) #[-2.0, 0.0, 0.5, 0.9, 1.25, 3.0] (fun x => if x > 1.0 then x else 0.0) 0.0
    checkEval "hard_sigmoid_std" (.hardSigmoid 0.2 0.5) grid (fun x => max 0.0 (min 1.0 (0.2 * x + 0.5))) 2e-3
    checkEval "hard_sigmoid_shift" (.hardSigmoid 0.5 0.25) grid (fun x => max 0.0 (min 1.0 (0.5 * x + 0.25))) 2e-3
    checkEval "clamp_max" (.clampMax (-0.5)) grid (fun x => max x (-0.5)) 0.0
    checkEval "clamp_min" (.clampMin 2.0) grid (fun x => min x 2.0) 0.0
    checkEval "elu" (.elu 1.0) grid (fun x => if x >= 0.0 then x else expm1 x) 1e-2
    checkEval "tanh" .tanh grid Float.tanh 3e-3
    checkEval "scaled_tanh_pos" (.scaledTanh 2.0 0.5) grid (fun x => 2.0 * Float.tanh (0.5 * x)) 5e-3
    checkEval "scaled_tanh_neg" (.scaledTanh (-2.0) 0.5) grid (fun x => (-2.0) * Float.tanh (0.5 * x)) 5e-3
    checkEval "erf" .erf grid erfApprox 4e-3
    checkEval "sigmoid" .sigmoid grid (fun x => 1.0 / (1.0 + Float.exp (-x))) 5e-3
    checkEval "gelu" .gelu grid (fun x => 0.5 * x * (1.0 + erfApprox (x * invSqrt2))) 1e-2
    checkEval "silu" .silu grid (fun x => x / (1.0 + Float.exp (-x))) 2e-2
    checkEval "exp2" .exp2 #[-4.0, -2.5, -1.0, -0.25, 0.0, 0.5, 1.25, 3.0] exp2Float 2e-2
    checkEval "exp" .exp #[-4.0, -2.0, -0.5, 0.0, 0.5, 1.5, 2.5] Float.exp 0.1
    checkEval "sqrt" .sqrt posGrid Float.sqrt 1e-2
    checkEval "rsqrt0" (.rsqrt 0.0) posGrid (fun x => 1.0 / Float.sqrt x) 1e-2
    checkEval "rsqrt_eps" (.rsqrt 0.25) #[0.0, 0.25, 1.0, 3.75] (fun x => 1.0 / Float.sqrt (x + 0.25)) 1e-2
    checkEval "inverse" .inverse #[-4.0, -2.0, -0.5, 0.5, 2.0, 4.0] (fun x => 1.0 / x) 1e-2
    checkEval "log2" .log2 posGrid log2Float 1e-2
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m3 neg: LUT clip rejects lo > hi" (do
    buildLutTable (.clip 2.0 1.0)
  ) "lo")

  tasks := tasks.push (fun () => checkErr "m3 neg: LUT hard_sigmoid rejects alpha <= 0" (do
    buildLutTable (.hardSigmoid 0.0 0.5)
  ) "alpha")

  tasks := tasks.push (fun () => checkErr "m3 neg: LUT rsqrt rejects eps < 0" (do
    buildLutTable (.rsqrt (-0.1))
  ) "eps")

  -- 4. Standalone compileNeAct across H16 & H17
  tasks := tasks.push (fun () => checkOk "m3: standalone compileNeAct (relu, copy, LUTs, rsqrt+eps, exp, hard_sigmoid) on H16 & H17" (do
    let acts : Array NeActSpec := #[
      .relu,
      .copy,
      .lut .relu6,
      .lut .tanh,
      .lut .sigmoid,
      .lut .gelu,
      .lut .silu,
      .lut .exp,
      .lut (.rsqrt 0.0625),
      .lut (.hardSigmoid 0.5 0.25),
      .lut .sqrt,
      .lut .inverse,
      .lut .log2
    ]
    let mut subChecks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for act in acts do
        subChecks := subChecks.push fun () => do
          let c ← compileNeAct tgt act 8 16 24
          let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
          if s.neAct != 1 || s.total != 1 then
            throw s!"expected 1 verified NE act task for {tgt.name}/{act.name}"
    -- Large C test forcing shPref >= 2 to leave 512B direct-mode output ring headroom
    subChecks := subChecks.push fun () => do
      let cBig ← compileNeAct .h17 (.lut .tanh) 16384 4 128
      if cBig.tiling.shPref < 2 then
        throw s!"expected C=16384 W=128 to shrink shPref >= 2 for direct-ring headroom, got {cBig.tiling.shPref}"
      if cBig.l2UseBytes > l2CapacityBytes then
        throw s!"expected l2UseBytes <= 2 MiB, got {cBig.l2UseBytes}"
      let sBig ← verifyHwxTasksSummary cBig.hwx cBig.info (requireKnownTask := true)
      if sBig.neAct != 1 then throw "large C standalone NE act failed"
    -- Staged direct=0 standalone NE act (shPref=3, T=16, W=64, C=8192 & C=16384):
    -- enforces 64B DMA cache-line floor 0x4114 == 64 (and 0x4150 == 64) on both H16 & H17.
    for tgt in #[Target.h16, Target.h17] do
      for (cVal, hVal, thVal) in #[(8192, 2, 2), (16384, 1, 1)] do
        subChecks := subChecks.push fun () => do
          let tStaged : NeActTiling := {
            logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := thVal
          }
          let cSt ← compileNeAct tgt (.lut .tanh) cVal hVal 64 (tilingOverride := some tStaged)
          if cSt.direct then
            throw s!"expected direct=false (staged) for {tgt.name} shPref=3 W=64 C={cVal}"
          let vSrcChs ← readU32LE cSt.hwx (← findRegFileOffset cSt.hwx cSt.info regSrc1ChanStride)
          let vResChs ← readU32LE cSt.hwx (← findRegFileOffset cSt.hwx cSt.info regResChanStride)
          if vSrcChs != 64 || vResChs != 64 then
            throw s!"expected 0x4114=64 and 0x4150=64 for {tgt.name} shPref=3 W=64 C={cVal}, got ({vSrcChs}, {vResChs})"
          let info2 ← validateHwx cSt.hwx
          let sSt ← verifyHwxTasksSummary cSt.hwx info2 (requireKnownTask := true)
          if sSt.neAct != 1 || sSt.total != 1 then
            throw s!"staged standalone NE act verification failed for {tgt.name} C={cVal}"
    runChecks parallel subChecks
  ))

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (neAct): patching staged shPref=3 W=64 0x4114 down to 32 rejected by S3" (do
    let tStaged : NeActTiling := {
      logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := 1
    }
    let cSt ← compileNeAct .h16 (.lut .tanh) 8192 2 64 (tilingOverride := some tStaged)
    let h1 ← putU32LE cSt.hwx (← findRegFileOffset cSt.hwx cSt.info regSrc1ChanStride) 32
    let h2 ← putU32LE h1 (← findRegFileOffset h1 cSt.info regSrc1RowStride) (8192 * 32)
    let h3 ← putU32LE h2 (← findRegFileOffset h2 cSt.info regSrc1RowBytesA) (8192 * 32)
    let h4 ← putU32LE h3 (← findRegFileOffset h3 cSt.info regSrc1RowBytesB) (8192 * 32)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "64B DMA line floor")

  -- 5. Fused conv + LUT activation (1x1 dense, 3x3 dense s1/s2, 3x3 dw s1/s2, Cout=1 & Cout>1, 64KiB boundary)
  tasks := tasks.push (fun () => checkOk "m3: fused 1x1 & 3x3 (dense, depthwise, stride-2 sparse) conv + LUT on H16 & H17" (do
    let lutSpecs : Array LutSpec := #[
      .tanh, .sigmoid, .gelu, .silu, .exp, .elu 1.0, .relu6,
      .hardSigmoid 0.5 0.25, .rsqrt 0.0625
    ]
    let mut subChecks : Array (Unit → Except String Unit) := #[]
    -- 1x1 dense + LUTs (with and without bias)
    for spec in lutSpecs do
      subChecks := subChecks.push fun () => do
        let sh1 : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 16 }
        let c1 ← compileConv1x1 .h17 sh1 (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) false none (.lut spec)
        let s1 ← verifyHwxTasksSummary c1.hwx c1.info (requireKnownTask := true)
        if s1.neConv != 1 then throw s!"fused 1x1 {spec.name} failed"
        -- No user bias with shifted LUT (rsqrt/hard_sigmoid) synthesizes kernel bias cleanly
        let c1NoB ← compileConv1x1 .h16 sh1 (mkTaggedWeights 16 16) none false none (.lut spec)
        let s1NoB ← verifyHwxTasksSummary c1NoB.hwx c1NoB.info (requireKnownTask := true)
        if s1NoB.neConv != 1 then throw s!"fused 1x1 h16 no-bias {spec.name} failed"

    -- 3x3 dense stride-1 + LUT
    subChecks := subChecks.push fun () => do
      let sh3D1 : Conv3x3Shape := { mode := .dense, h := 8, w := 16, cin := 8, cout := 16, stride := 1, pad := .same }
      let c3D1 ← compileConv3x3 .h17 sh3D1 (mkTaggedWeights3x3 16 8) (some (mkTaggedBias 16)) false none (.lut .gelu)
      if (← verifyHwxTasksSummary c3D1.hwx c3D1.info).neConv != 1 then throw "fused 3x3 dense s1 failed"

    -- 3x3 depthwise stride-1 + LUT
    subChecks := subChecks.push fun () => do
      let sh3Dw1 : Conv3x3Shape := { mode := .depthwise, h := 8, w := 16, cin := 16, cout := 16, stride := 1, pad := .same }
      let c3Dw1 ← compileConv3x3 .h17 sh3Dw1 (mkTaggedWeights3x3 16 1) (some (mkTaggedBias 16)) false none (.lut .silu)
      if (← verifyHwxTasksSummary c3Dw1.hwx c3Dw1.info).neConv != 1 then throw "fused 3x3 dw s1 failed"

    -- 3x3 stride-2 sparse + LUT (Cout > 1 with kernel bias, Cout == 1 with scalar bias, and shift without bias)
    for tgt in #[Target.h16, Target.h17] do
      subChecks := subChecks.push fun () => do
        let sh3S2 : Conv3x3Shape := { mode := .dense, h := 12, w := 14, cin := 8, cout := 16, stride := 2, pad := .same }
        let c3S2 ← compileConv3x3 tgt sh3S2 (mkTaggedWeights3x3 16 8) (some (mkTaggedBias 16)) false none (.lut .tanh)
        if (← verifyHwxTasksSummary c3S2.hwx c3S2.info).neConv != 1 then throw "fused 3x3 s2 Cout=16 failed"

        let sh3S2C1 : Conv3x3Shape := { mode := .dense, h := 12, w := 14, cin := 8, cout := 1, stride := 2, pad := .valid }
        let c3S2C1 ← compileConv3x3 tgt sh3S2C1 (mkTaggedWeights3x3 1 8) none false none (.lut (.rsqrt 0.0625))
        if (← verifyHwxTasksSummary c3S2C1.hwx c3S2C1.info).neConv != 1 then throw "fused 3x3 s2 Cout=1 rsqrt failed"

        let sh3DwS2 : Conv3x3Shape := { mode := .depthwise, h := 12, w := 14, cin := 16, cout := 16, stride := 2, pad := .same }
        let c3DwS2 ← compileConv3x3 tgt sh3DwS2 (mkTaggedWeights3x3 16 1) none false none (.lut (.hardSigmoid 0.5 0.25))
        if (← verifyHwxTasksSummary c3DwS2.hwx c3DwS2.info).neConv != 1 then throw "fused 3x3 dw s2 hard_sigmoid failed"
    runChecks parallel subChecks
  ))

  tasks := tasks.push (fun () => checkOk "m3: 64 KiB chunk boundary with +128B fused LUT forces re-tiling cleanly" (do
    -- 1x1 dense Cin=2048, Cout=16:
    -- Without LUT: F=0 puts all 16 outs in 1 chunk = 2 * 16 * 2048 = 65536B (fits 64 KiB).
    -- With LUT: F=0 chunk would be 65536 + 128 = 65664B > 65536B -> must reject F=0 and pick F >= 1!
    let sh : ConvSpec := { kernelSize := 1, h := 4, w := 8, cin := 2048, cout := 16 }
    let tF0 : Tiling := { logNE := 0, f := 0, fat := 0, ocg := 4, shPref := 0, shMax := 4, tileHeight := 4 }
    validateConvSafety .h17 sh tF0 0 false
    match validateConvSafety .h17 sh tF0 128 false with
    | .ok () => throw "expected F=0 65536B + 128B LUT to exceed 64 KiB"
    | .error _ => pure ()
    let tChosen ← chooseConvTiling .h17 sh 128 false
    if tChosen.f == 0 then throw "expected chooseConvTiling with +128B LUT to choose F >= 1"
    let c ← compileConv .h17 sh (zeroBytes (2 * 16 * 2048)) none false none (.lut .tanh)
    if (← verifyHwxTasksSummary c.hwx c.info).neConv != 1 then throw "re-tiled fused conv verification failed"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m3 neg: 64 KiB chunk cap rejects impossible Cout=1 Cin=32768 + fused LUT" (do
    let sh : ConvSpec := { kernelSize := 1, h := 2, w := 8, cin := 32768, cout := 1 }
    chooseConvTiling .h17 sh 128 false
  ) "no legal")

  tasks := tasks.push (fun () => checkErr "m3 neg: compileConv rejects relu=true combined with LUT activation" (do
    let sh : ConvSpec := { kernelSize := 1, h := 4, w := 8, cin := 8, cout := 8 }
    compileConv .h17 sh (mkTaggedWeights 8 8) none true none (.lut .tanh)
  ) "cannot pass both")

  -- 6. Tampered-task negative verifier tests for M3 (PE, NE Act, Fused Conv)
  let basePe1T ← spawnFixture parallel "basePe1" fun () => compilePe .h17 .abs { c := 8, h := 8, w := 16 }
  let basePe2T ← spawnFixture parallel "basePe2" fun () => compilePe .h17 (.binary .add { c := 4, h := 8, w := 16 } { c := 4, h := 1, w := 1 } false) { c := 4, h := 8, w := 16 }
  let baseNeLutT ← spawnFixture parallel "baseNeLut" fun () => compileNeAct .h17 (.lut .tanh) 8 8 16
  let baseFusedS1T ← spawnFixture parallel "baseFusedS1" fun () => compileConv1x1 .h17 { h := 8, w := 16, cin := 16, cout := 16 } (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) false none (.lut .tanh)
  let baseFusedS2T ← spawnFixture parallel "baseFusedS2" fun () => compileConv3x3 .h17 { mode := .dense, h := 12, w := 14, cin := 8, cout := 16, stride := 2, pad := .same } (mkTaggedWeights3x3 16 8) (some (mkTaggedBias 16)) false none (.lut .tanh)

  let basePe1 ← awaitFixture basePe1T
  let basePe2 ← awaitFixture basePe2T
  let baseNeLut ← awaitFixture baseNeLutT
  let baseFusedS1 ← awaitFixture baseFusedS1T
  let baseFusedS2 ← awaitFixture baseFusedS2T

  let tamperGenericAndVerify (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) (newVal : UInt32) : Except String Unit := do
    let fOff ← findRegFileOffset hwx info regAddr
    let badHwx ← putU32LE hwx fOff newVal
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()

  -- PE negative tests
  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): ene != 0 rejected" (do
    let textBytes ← readSlice basePe1.hwx basePe1.info.textSection.offset.toNat basePe1.info.textSection.size.toNat
    let tasks ← decodeTaskStream basePe1.info.target textBytes
    let some t0 := tasks[0]? | throw "no task 0"
    let h8FileOff := basePe1.info.textSection.offset.toNat + t0.startOffset + 32
    let badW8 ← encodeWord taskHeader8Layout #[("ene", 1)]
    let badHwx ← putU32LE basePe1.hwx h8FileOff badW8
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "ene=0")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): anti-hang src1ChanStride < 2*min(W,T) rejected" (do
    -- basePe1 has C=8 > 1, W=16, T >= 16 -> min anti-hang is 32; tamper to 16
    tamperGenericAndVerify basePe1.hwx basePe1.info regSrc1ChanStride 16
  ) "anti-hang")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): illegal peBcast (both sources on W) rejected" (do
    let badBcast ← encodeWord peBcastLayout #[("src1W", 1), ("src2W", 1)]
    tamperGenericAndVerify basePe2.hwx basePe2.info regPeBcast badBcast
  ) "peBcast")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): cleared peBcast breaks src2 anti-hang floor" (do
    tamperGenericAndVerify basePe2.hwx basePe2.info regPeBcast 0
  ) "anti-hang")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): peTile m mismatch rejected" (do
    let curM := peTileM false basePe1.tiling.k basePe1.tiling.tileHeight
    let badM : UInt32 := if curM == 0 then 1 else 0
    let wBad ← encodeWord peTileLayout #[("k", basePe1.tiling.k.toUInt32), ("m", badM)]
    tamperGenericAndVerify basePe1.hwx basePe1.info regPeTile wBad
  ) "peTile m=")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): targetCfg != 0 rejected" (do
    tamperGenericAndVerify basePe1.hwx basePe1.info regTargetCfg 0x00200000
  ) "targetCfg")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): 2-source writing 0x4504 (peBias) rejected" (do
    let td ← decodeSingleTaskDesc basePe2.hwx basePe2.info
    let tdBad : TaskDesc := { td with plainWrites := td.plainWrites.push { byteAddr := regPeBias, value := 0x3f800000 } }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sZ ← makeFp16Surface .h17 "z" "input_z" .input 4 1 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sZ, sY], tasks := #[tdBad] }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "chain constant")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): 2-source missing 0x4d28 (src2BaseLo) rejected" (do
    let td ← decodeSingleTaskDesc basePe2.hwx basePe2.info
    let tdBad : TaskDesc := { td with barWrites := td.barWrites.filter (fun b => b.baseByteAddr != regSrc2BaseLo) }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sZ ← makeFp16Surface .h17 "z" "input_z" .input 4 1 1
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sZ, sY], tasks := #[tdBad] }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "src2BaseLo")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): L2 overlap between src1 and src2 rejected" (do
    tamperGenericAndVerify basePe2.hwx basePe2.info regSrc2Base 0
  ) "overlapping")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (PE): L2 overflow > 2 MiB rejected" (do
    tamperGenericAndVerify basePe1.hwx basePe1.info regSrc1Base 0x200000
  ) "exceeds limit")

  -- NE Act negative tests
  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): relu == 1 && lut == 1 rejected" (do
    let wBad ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 1), ("lut", 1)]
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regNeOp wBad
  ) "both relu")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): lut == 1 with lutSize != 128 rejected" (do
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regLutSize 64
  ) "lutSize")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): non-zero reserved LUT word rejected" (do
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 50) 0x0001
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "reserved word")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): dwGroups != 0x14000 rejected" (do
    let wBad ← encodeWord dwGroupsLayout #[("perGroupIn", 2)]
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regDwGroups wBad
  ) "dwGroups")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): missing LUT relocation rejected" (do
    let lp ← buildLutTable .tanh
    let t ← chooseNeActTiling .h17 8 8 16
    let td ← lowerNeActTask .h17 (.lut .tanh) (some lp) 8 8 16 t
    let tdNoReloc : TaskDesc := { td with kernelRelocs := #[] }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 8 8 16
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 8 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sY], tasks := #[tdNoReloc], kernel := some lp.bytes }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "relocation")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (NE act): L2 overflow > 2 MiB rejected" (do
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regSrc1Base 0x200000
  ) "exceeds limit")

  -- Fused Conv + LUT negative tests
  tasks := tasks.push (fun () => checkErr "m3 neg verifier (fused conv): relu == 1 && lut == 1 rejected" (do
    let wBad ← encodeWord neOpLayout #[("biasInKernel", 1), ("relu", 1), ("lut", 1), ("edgePad", 0)]
    tamperGenericAndVerify baseFusedS1.hwx baseFusedS1.info regNeOp wBad
  ) "both relu")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (fused conv): chunkSize < 128 with lut == 1 rejected" (do
    tamperGenericAndVerify baseFusedS1.hwx baseFusedS1.info (regChunkSize 0) 64
  ) "128B required")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (fused conv): non-zero reserved LUT word in fused chunk rejected" (do
    let some kSec := baseFusedS1.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseFusedS1.hwx (kSec.offset.toNat + 2 * 60) 0x1234
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "reserved word")

  tasks := tasks.push (fun () => checkErr "m3 neg verifier (fused sparse conv): corrupted sparse stream after 128B LUT rejected" (do
    let some kSec := baseFusedS2.info.kernelSection | throw "missing __KERN_0"
    -- Chunk 0 starts with 128B LUT, then block-0 bias (2 * blk0 bytes), then u24 sparse length header
    let fCom ← findRegFileOffset baseFusedS2.hwx baseFusedS2.info regNeCommon
    let fTile ← findRegFileOffset baseFusedS2.hwx baseFusedS2.info regNeTile
    let fOff0 ← findRegFileOffset baseFusedS2.hwx baseFusedS2.info (regChunkOffset 0)
    let f := (← decodeFieldChecked neCommonLayout (← readU32LE baseFusedS2.hwx fCom) "F").toNat
    let ocg := (← decodeFieldChecked neTileLayout (← readU32LE baseFusedS2.hwx fTile) "ocg").toNat
    let cOff0 := (← readU32LE baseFusedS2.hwx fOff0).toNat
    let groups := (1 : Nat) <<< f
    let blk := (1 : Nat) <<< ocg
    let cout := baseFusedS2.shape.cout
    let blk0 := if cout >= groups * blk then blk else cout / groups + (if cout % groups > 0 then 1 else 0)
    let u24Off := kSec.offset.toNat + cOff0 + 128 + 2 * blk0
    let h1 ← putU8 baseFusedS2.hwx u24Off 0x00
    let h2 ← putU8 h1 (u24Off + 1) 0x80
    let h3 ← putU8 h2 (u24Off + 2) 0x00
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasks h3 badInfo (requireKnownTask := true)
    pure ()
  ) "exceeds chunk end")

  -- =========================================================================
  -- Milestone 3 Review Hardening Tests (B1+Q1, B2, Q4, Q3, M1, M2, M3, N1-N5)
  -- =========================================================================

  -- B1+Q1: PE & standalone NE-act direct-mode L2 output ring reservation & disjointness
  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (PE): direct resBase = 0 overlapping src1 rejected" (do
    tamperGenericAndVerify basePe1.hwx basePe1.info regResBase 0
  ) "overlapping")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (PE): direct resBase overlapping src2 rejected" (do
    let fOffS2 ← findRegFileOffset basePe2.hwx basePe2.info regSrc2Base
    let s2Base ← readU32LE basePe2.hwx fOffS2
    tamperGenericAndVerify basePe2.hwx basePe2.info regResBase s2Base
  ) "overlapping")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (PE): direct resBase = 0x200000 (insufficient headroom) rejected" (do
    tamperGenericAndVerify basePe1.hwx basePe1.info regResBase 0x200000
  ) "exceeds limit")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (PE): direct resBase = 0x1ffe00 (512B < 2048B headroom) rejected" (do
    tamperGenericAndVerify basePe1.hwx basePe1.info regResBase 0x1ffe00
  ) "exceeds limit")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (NE act): direct resBase = 0 overlapping src1 rejected" (do
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regResBase 0
  ) "overlapping")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (NE act): direct resBase = 0x200000 (0B headroom) rejected" (do
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regResBase 0x200000
  ) "exceeds limit")

  tasks := tasks.push (fun () => checkErr "m3 rev [B1/Q1] neg (NE act): direct resBase = 0x1fff00 (256B < 512B headroom) rejected" (do
    tamperGenericAndVerify baseNeLut.hwx baseNeLut.info regResBase 0x1fff00
  ) "exceeds limit")

  -- B2: Strict per-task-kind register allowlist (reject smuggled cross-engine & unknown regs)
  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (PE): smuggled regNeOp (0x4904) rejected" (do
    let c ← compilePe .h17 .abs { c := 4, h := 8, w := 16 }
    let td ← decodeSingleTaskDesc c.hwx c.info
    let tdBad : TaskDesc := { td with plainWrites := td.plainWrites.push { byteAddr := regNeOp, value := 0x00103c0c } }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sY], tasks := #[tdBad] }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "disallowed register")

  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (PE): smuggled regLutBaseLo (0x5618) rejected" (do
    let c ← compilePe .h17 .abs { c := 4, h := 8, w := 16 }
    let td ← decodeSingleTaskDesc c.hwx c.info
    let tdBad : TaskDesc := { td with plainWrites := td.plainWrites.push { byteAddr := regLutBaseLo, value := 0 } }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sY], tasks := #[tdBad] }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "disallowed register")

  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (NE act): smuggled regPeOp (0x4500) rejected" (do
    let lp ← buildLutTable .tanh
    let t ← chooseNeActTiling .h17 4 8 16
    let td ← lowerNeActTask .h17 (.lut .tanh) (some lp) 4 8 16 t
    let tdBad : TaskDesc := { td with plainWrites := td.plainWrites.push { byteAddr := regPeOp, value := peOpAbsValue } }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sY], tasks := #[tdBad], kernel := some lp.bytes }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "disallowed register")

  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (NE act): smuggled regSrc2BaseLo (0x4d28) rejected" (do
    let lp ← buildLutTable .tanh
    let t ← chooseNeActTiling .h17 4 8 16
    let td ← lowerNeActTask .h17 (.lut .tanh) (some lp) 4 8 16 t
    let tdBad : TaskDesc := { td with plainWrites := td.plainWrites.push { byteAddr := regSrc2BaseLo, value := 0 } }
    let sX ← makeFp16Surface .h17 "x" "input_x" .input 4 8 16
    let sY ← makeFp16Surface .h17 "y" "output_y" .output 4 8 16
    let em ← emitProgram { target := .h17, surfaces := #[sX, sY], tasks := #[tdBad], kernel := some lp.bytes }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "disallowed register")

  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (conv): smuggled unknown block offset 0x4920 rejected" (do
    let plain := baseTd1.plainWrites.push { byteAddr := 0x4920, value := 0 }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "disallowed register")

  tasks := tasks.push (fun () => checkErr "m3 rev [B2] neg (conv): smuggled regPeOp (0x4500) rejected" (do
    let plain := baseTd1.plainWrites.push { byteAddr := regPeOp, value := peOpAbsValue }
    emitTaskAndVerify .h17 baseIn1 baseOut1 basePk1.bytes { baseTd1 with plainWrites := plain }
  ) "disallowed register")

  -- Q4: Symmetric whole1 full-row staging on hwSrc1 in 2-source PE (rsub with out=[128,64,512], z=[1,1,512])
  tasks := tasks.push (fun () => checkOk "m3 rev [Q4]: PE rsub [128,64,512] - [1,1,512] activates whole1 (src1ChanStride = src1Row = 1024)" (do
    let xDims : TensorDims := { c := 128, h := 64, w := 512 }
    let zDims : TensorDims := { c := 1, h := 1, w := 512 }
    let compiled ← compilePe .h17 (.binary .sub xDims zDims true) xDims
    -- For rsub, hwSrc1 = z ([1,1,512]), hwSrc2 = x ([128,64,512]), T <= 256 < 512, th < 64 -> whole1 MUST be true!
    let l2 := computePeL2Layout .h17 xDims zDims (some xDims) compiled.tiling
    if !l2.whole1 then throw s!"expected whole1=true, got tiling={repr compiled.tiling}"
    if l2.row1 != 1024 || l2.u1 != 1024 then
      throw s!"expected whole1 src1ChanStride=src1Row=1024, got row1={l2.row1}, u1={l2.u1}"
    let fOffChs ← findRegFileOffset compiled.hwx compiled.info regSrc1ChanStride
    let chsVal ← readU32LE compiled.hwx fOffChs
    if chsVal != 1024 then throw s!"encoded regSrc1ChanStride={chsVal} != 1024"
    let s ← verifyHwxTasksSummary compiled.hwx compiled.info (requireKnownTask := true)
    if s.peOp != 1 then throw "expected 1 verified PE task"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m3 rev [Q4] neg (PE): tampering whole1 src1ChanStride/RowStride down to 512 rejected" (do
    let xDims : TensorDims := { c := 128, h := 64, w := 512 }
    let zDims : TensorDims := { c := 1, h := 1, w := 512 }
    let compiled ← compilePe .h17 (.binary .sub xDims zDims true) xDims
    let fChs ← findRegFileOffset compiled.hwx compiled.info regSrc1ChanStride
    let fRow ← findRegFileOffset compiled.hwx compiled.info regSrc1RowStride
    let fRowA ← findRegFileOffset compiled.hwx compiled.info regSrc1RowBytesA
    let fRowB ← findRegFileOffset compiled.hwx compiled.info regSrc1RowBytesB
    let h1 ← putU32LE compiled.hwx fChs 512
    let h2 ← putU32LE h1 fRow 512
    let h3 ← putU32LE h2 fRowA 512
    let h4 ← putU32LE h3 fRowB 512
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "whole1=true")

  -- Q3: thresholded_relu(a) exact boundary lo = a (prevF16(a) -> 0, a -> 0, nextF16(a) -> nextF16(a))
  tasks := tasks.push (fun () => checkOk "m3 rev [Q3]: thresholded_relu(a) exact boundary lo = a" (do
    for aVal in #[0.0, 1.0, -0.5, 2.25] do
      let aBits := floatToF16CanonicalZero aVal
      let lp ← buildLutTable (.thresholdedRelu aVal)
      if lp.words[0]! != aBits then
        throw s!"thresholded_relu({aVal}): lo word {toHex lp.words[0]!.toNat} != aBits {toHex aBits.toNat}"
      let yPrev := evalLutTable lp.words lp.preScaleBits lp.inputShiftBits (prevF16 aBits)
      let yAt := evalLutTable lp.words lp.preScaleBits lp.inputShiftBits aBits
      let nextBits := nextF16 aBits
      let yNext := evalLutTable lp.words lp.preScaleBits lp.inputShiftBits nextBits
      if yPrev != f16PosZero then
        throw s!"thresholded_relu({aVal}) at prevF16: got {toHex yPrev.toNat}, want +0"
      if yAt != f16PosZero then
        throw s!"thresholded_relu({aVal}) at a: got {toHex yAt.toNat}, want +0"
      if yNext != nextBits then
        throw s!"thresholded_relu({aVal}) at nextF16: got {toHex yNext.toNat}, want {toHex nextBits.toNat}"
    pure ()
  ))

  -- M1: LUT control words 41 (k) and 42 (mode) validation
  tasks := tasks.push (fun () => checkErr "m3 rev [M1] neg (LUT): k = 0xffff rejected" (do
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 41) 0xffff
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "scale word 41")

  tasks := tasks.push (fun () => checkErr "m3 rev [M1] neg (LUT): k = 0x40 with base != 0x01 rejected" (do
    -- baseNeLut is tanh (mode = 0x0060, base = 0x00 != 0x01)
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 41) 0x0040
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "scale word 41")

  tasks := tasks.push (fun () => checkErr "m3 rev [M1] neg (LUT): mode = 0xffff rejected" (do
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 42) 0xffff
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "high byte")

  tasks := tasks.push (fun () => checkErr "m3 rev [M1] neg (LUT): unsupported base mode 0x1f rejected" (do
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 42) 0x001f
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "unsupported base mode")

  tasks := tasks.push (fun () => checkErr "m3 rev [M1] neg (LUT): unsupported symmetry flag 0x40 rejected" (do
    let some kSec := baseNeLut.info.kernelSection | throw "missing __KERN_0"
    let badHwx ← putU16LE baseNeLut.hwx (kSec.offset.toNat + 2 * 42) 0x0040
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()
  ) "unsupported symmetry flag")

  -- M2: Fused conv + bias + shifted LUT overflow guard
  tasks := tasks.push (fun () => checkErr "m3 rev [M2] neg (fused conv): bias + LUT shift fp16 overflow rejected" (do
    let sh : Conv1x1Shape := { h := 4, w := 8, cin := 4, cout := 4 }
    let mut bigBias := ByteArray.empty
    for _ in [:4] do
      bigBias := pushU16LE bigBias 0x7bff -- 65504 (max finite fp16)
    -- rsqrt(eps = 32.0) shifts bias by +32 -> 65536 -> overflows fp16!
    compileConv1x1 .h17 sh (mkTaggedWeights 4 4) (some bigBias) false none (.lut (.rsqrt 32.0))
  ) "overflowed fp16")

  -- M3: Finiteness & fp16-range validation for LUT parameters
  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: clip rejects Inf" (do
    buildLutTable (.clip (-1.0) (Float.ofBits 0x7ff0000000000000))
  ) "finite")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: hard_sigmoid rejects alpha = 20000 (preScale overflows fp16)" (do
    buildLutTable (.hardSigmoid 20000.0 0.5)
  ) "overflows fp16")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: hard_sigmoid rejects alpha = 1e-9 (preScale underflows to 0)" (do
    buildLutTable (.hardSigmoid 1e-9 0.5)
  ) "underflows")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: hard_sigmoid rejects beta = 1e5" (do
    buildLutTable (.hardSigmoid 0.2 1e5)
  ) "overflows fp16")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: elu(70000) rejected" (do
    buildLutTable (.elu 70000.0)
  ) "overflows fp16")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: leaky_relu(NaN) rejected" (do
    buildLutTable (.leakyRelu (0.0 / 0.0))
  ) "finite")

  tasks := tasks.push (fun () => checkErr "m3 rev [M3] neg: scaled_tanh(70000, 1) rejected" (do
    buildLutTable (.scaledTanh 70000.0 1.0)
  ) "overflows fp16")

  -- N1, N2, N3, N4 checks
  tasks := tasks.push (fun () => checkOk "m3 rev [N1/N4]: parseFloat? 0e400/huge-exp & PeOp.scalarSub(+-0) canonicalization" (do
    match parseFloat? "0e400" with
    | some v => if v.isNaN || v != 0.0 then throw s!"parseFloat? 0e400 = {v}, want 0.0"
    | none => throw "parseFloat? 0e400 returned none"
    match parseFloat? "1e9999999999" with
    | some v => if !v.isInf then throw s!"parseFloat? 1e9999999999 = {v}, want +Inf"
    | none => throw "parseFloat? 1e9999999999 returned none"
    if PeOp.scalarSub f16PosZero != .chain none (some f16PosZero) none then
      throw "PeOp.scalarSub(+0) did not canonicalize to +0"
    if PeOp.scalarSub f16NegZero != .chain none (some f16PosZero) none then
      throw "PeOp.scalarSub(-0) did not canonicalize to +0"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m3 rev [N2] neg (PE): over-wide src1ChanStride rejected (exact match)" (do
    -- basePe1 has W=16, T>=16 -> expRow1 = 32; tamper to 64 (and matching rowStride/rowBytes)
    let fChs ← findRegFileOffset basePe1.hwx basePe1.info regSrc1ChanStride
    let fRow ← findRegFileOffset basePe1.hwx basePe1.info regSrc1RowStride
    let fRowA ← findRegFileOffset basePe1.hwx basePe1.info regSrc1RowBytesA
    let fRowB ← findRegFileOffset basePe1.hwx basePe1.info regSrc1RowBytesB
    let fRes ← findRegFileOffset basePe1.hwx basePe1.info regResBase
    let h1 ← putU32LE basePe1.hwx fChs 64
    let h2 ← putU32LE h1 fRow (8 * 64)
    let h3 ← putU32LE h2 fRowA (8 * 64)
    let h4 ← putU32LE h3 fRowB (8 * 64)
    let h5 ← putU32LE h4 fRes (8 * 8 * 64)
    let badInfo ← validateHwx h5
    let _ ← verifyHwxTasks h5 badInfo (requireKnownTask := true)
    pure ()
  ) "src1ChanStride (64) != expected 32")

  tasks := tasks.push (fun () => checkErr "m3 rev [N3] neg (PE): scalarDiv rejects tiny subnormal whose reciprocal overflows fp16" (do
    PeOp.scalarDiv f16MinSubnormal
  ) "overflows fp16")

  runTasks parallel tasks
