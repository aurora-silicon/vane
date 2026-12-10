module

public import Test.Harness
import Vane.Spec.Machine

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
open Vane.Pool
open Vane.Conv
open Vane.Lut
open Vane.View
open Vane.Spec.Machine

-- ===========================================================================
-- Audit PR 6: Verifier Over-Constraint Relaxation Tests (D-01, D-02a, D-02b, D-03)
-- ===========================================================================

namespace VerifyRelaxationsTests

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

/-- Re-emit an HWX binary after transforming per-task writes, optional per-task headers, and
    optional surface metadata. Validates the container via `validateHwx`. -/
private def rebuildHwx
    (hwx : ByteArray) (info : HwxInfo)
    (transformTask : Nat → Array UInt32 → Array DecodedWrite → Except String (Array UInt32 × Array DecodedWrite))
    (transformSurfaces : Array SurfaceSpec → Array SurfaceSpec := id) :
    Except String (ByteArray × HwxInfo) := do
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
    let (hdrIn, ws) ← transformTask ti dt.header dt.writes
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
      | throw s!"rebuildHwx: missing payload site ({ti}, {ri}, {pi})"
    let patchOffU32 ← natToU32Checked patchOff "rebuildHwx patchOffset"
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
    ident := info.ident
  }
  let newHwx ← emitHwx prog
  let newInfo ← validateHwx newHwx
  pure (newHwx, newInfo)

/-- Replace or append a plain register write in a decoded write array. -/
private def upsertPlainWrite (ws : Array DecodedWrite) (addr : Nat) (val : UInt32) : Array DecodedWrite :=
  if ws.any (·.byteAddr == addr) then
    ws.map fun w => if w.byteAddr == addr then { w with value := val } else w
  else
    ws.push {
      byteAddr := addr
      value := val
      barSlot := none
      payloadOffset := 0xffffffff
      recordLen := 1
    }

/-- Construct a deterministic fp16 test surface of `n` half-words for `runProgram`. -/
private def mkTestInputSurf (s : ValidatedSurface) : Surface UInt16 :=
  let nWords := (min s.span.toNat s.sect.size.toNat) / 2
  Array.ofFn (n := nWords) fun i =>
    -- Small positive/negative exact fp16 values (0.5, -0.25, 1.0, 0.25, ...)
    let vals : Array UInt16 := #[0x3800, 0xb400, 0x3c00, 0x3400, 0xbc00, 0x4000, 0xb800, 0x3000]
    some vals[i.val % vals.size]!

/-- Build a minimal synthetic `VerifiedTaskFootprint` for `verifyProgramHazards` unit tests. -/
private def mkSyntheticFp
    (idx : Nat) (eng : Engine) (liveMask : UInt32)
    (l2Accs : Array VerifiedL2Access) (sync : TaskSyncInfo := {}) : VerifiedTaskFootprint := {
  taskIndex := idx
  kind := if eng == .ne then .neAct else .peOp
  engine := eng
  isNeCompute := false
  liveL2Mask := liveMask
  l2Accesses := l2Accs
  dramAccesses := #[]
  sync := sync
}

public def runVerifyRelaxationsTests (parallel : Bool := true) : IO (Array TestResult) := do
  -- Shared clean fixtures
  let fConvDirect ← spawnFixture parallel "relax conv direct" fun () =>
    let sh : Conv1x1Shape := { h := 4, w := 16, cin := 8, cout := 8 }
    compileConv .h17 sh.toConvSpec (mkM5aW1x1 8 8 1) none false
  let fConvStaged ← spawnFixture parallel "relax conv staged" fun () =>
    let sh : ConvSpec := { kernelSize := 1, h := 2, w := 64, cin := 8, cout := 8 }
    let t : Tiling := { logNE := 3, f := 3, fat := 0, ocg := 0, shPref := 3, shMax := 3, tileHeight := 1 }
    compileConvSingleWithTiling .h17 sh (mkM5aW1x1 8 8 1) none .none t
  let fNeActDirect ← spawnFixture parallel "relax neAct direct" fun () =>
    compileNeAct .h17 .relu 8 4 16
  let fNeActStaged ← spawnFixture parallel "relax neAct staged" fun () =>
    let t : NeActTiling := { logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := 1 }
    compileNeAct .h17 .relu 8 2 64 (some t)
  let fPeDirect ← spawnFixture parallel "relax pe1 direct" fun () =>
    compilePe .h17 .abs { c := 8, h := 4, w := 16 }
  let fL2Chain ← spawnFixture parallel "relax L2 chain (pe1 -> neAct)" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .l2
      inputs := #[{ name := "x", shape := { c := 8, h := 4, w := 16 }, shortName := "x" }]
      nodes := #[
        { id := "a0", inputs := #["x"], op := .pe1 .abs },
        { id := "r1", inputs := #["a0"], op := .lut .relu }
      ]
    }
  let fMatmul ← spawnFixture parallel "relax neMatmul" fun () =>
    Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[
        { name := "a", shape := { c := 8, h := 1, w := 32 }, shortName := "a" },
        { name := "b", shape := { c := 32, h := 1, w := 32 }, shortName := "b" }
      ]
      nodes := #[{ id := "mm", inputs := #["a", "b"], op := .matmul 1 false false f16PosOne }]
    }
  let fView ← spawnFixture parallel "relax neView" fun () => do
    let vp ← planTranspose { n := 1, c := 8, h := 4, w := 16 } #[0, 2, 1, 3]
    compileView .h17 vp

  let baseConvDirect ← awaitFixture fConvDirect
  let baseConvStaged ← awaitFixture fConvStaged
  let baseNeActDirect ← awaitFixture fNeActDirect
  let baseNeActStaged ← awaitFixture fNeActStaged
  let basePeDirect ← awaitFixture fPeDirect
  let baseL2Chain ← awaitFixture fL2Chain
  let baseMatmul ← awaitFixture fMatmul
  let baseView ← awaitFixture fView

  let mut tasks : Array (Unit → TestResult) := #[]

  -- =========================================================================
  -- D-01: One-way `direct == true → expDirect == true`
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "D-01 pos (conv): valid staged direct=false when expDirect=true passes verifyHwx & runProgram" (do
    let inSurfs := (baseConvDirect.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram baseConvDirect.hwx baseConvDirect.info inSurfs
    let (stagedHwx, stagedInfo) ← rebuildHwx baseConvDirect.hwx baseConvDirect.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value &&& (~~~((1 : UInt32) <<< 3))
      let newResDep := wResDep.value &&& (~~~((1 : UInt32) <<< 24))
      -- W=16, stripW=128 -> dchs = 2 * min(16, 128) = 32; Cout=8 -> minResRow = 256
      let dchs : UInt32 := 32
      let minResRow : UInt32 := 8 * dchs
      let ws1 := upsertPlainWrite ws regResCfg newResCfg
      let ws2 := ws1.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      let ws3 := upsertPlainWrite ws2 regResBase 0x10000
      let ws4 := upsertPlainWrite ws3 regResChanStride dchs
      let ws5 := upsertPlainWrite ws4 regResRowStride minResRow
      let ws6 := upsertPlainWrite ws5 regResRowBytesA minResRow
      let ws7 := upsertPlainWrite ws6 regResRowBytesB minResRow
      pure (hdr, ws7)
    let _ ← verifyHwxTasksWithFootprints stagedHwx stagedInfo true
    let gotOut ← runProgram stagedHwx stagedInfo inSurfs
    if gotOut != refOut then
      throw "staged conv runProgram output differs from direct baseline"
  ))

  tasks := tasks.push (fun () => checkOk "D-01 pos (neAct): valid staged direct=false when expDirect=true passes verifyHwx & runProgram" (do
    let inSurfs := (baseNeActDirect.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram baseNeActDirect.hwx baseNeActDirect.info inSurfs
    let (stagedHwx, stagedInfo) ← rebuildHwx baseNeActDirect.hwx baseNeActDirect.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value &&& (~~~((1 : UInt32) <<< 3))
      let newResDep := wResDep.value &&& (~~~((1 : UInt32) <<< 24))
      let dchs : UInt32 := 32
      let minResRow : UInt32 := 8 * dchs
      let ws1 := upsertPlainWrite ws regResCfg newResCfg
      let ws2 := ws1.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      let ws3 := upsertPlainWrite ws2 regResBase 0x10000
      let ws4 := upsertPlainWrite ws3 regResChanStride dchs
      let ws5 := upsertPlainWrite ws4 regResRowStride minResRow
      let ws6 := upsertPlainWrite ws5 regResRowBytesA minResRow
      let ws7 := upsertPlainWrite ws6 regResRowBytesB minResRow
      pure (hdr, ws7)
    let _ ← verifyHwxTasksWithFootprints stagedHwx stagedInfo true
    let gotOut ← runProgram stagedHwx stagedInfo inSurfs
    if gotOut != refOut then
      throw "staged neAct runProgram output differs from direct baseline"
  ))

  tasks := tasks.push (fun () => checkOk "D-01 pos (pe): valid staged direct=false when expDirect=true passes verifyHwx & runProgram" (do
    let inSurfs := (basePeDirect.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram basePeDirect.hwx basePeDirect.info inSurfs
    let (stagedHwx, stagedInfo) ← rebuildHwx basePeDirect.hwx basePeDirect.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value &&& (~~~((1 : UInt32) <<< 3))
      let newResDep := wResDep.value &&& (~~~((1 : UInt32) <<< 24))
      let drow : UInt32 := 32
      let minDu : UInt32 := 8 * drow
      let ws1 := upsertPlainWrite ws regResCfg newResCfg
      let ws2 := ws1.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      let ws3 := upsertPlainWrite ws2 regResBase 0x10000
      let ws4 := upsertPlainWrite ws3 regResChanStride drow
      let ws5 := upsertPlainWrite ws4 regResRowStride minDu
      let ws6 := upsertPlainWrite ws5 regResRowBytesA minDu
      let ws7 := upsertPlainWrite ws6 regResRowBytesB minDu
      pure (hdr, ws7)
    let _ ← verifyHwxTasksWithFootprints stagedHwx stagedInfo true
    let gotOut ← runProgram stagedHwx stagedInfo inSurfs
    if gotOut != refOut then
      throw "staged PE runProgram output differs from direct baseline"
  ))

  tasks := tasks.push (fun () => checkErr "D-01 neg (conv): illegal direct=true when !expDirect still rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseConvStaged.hwx baseConvStaged.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value ||| ((1 : UInt32) <<< 3)
      let newResDep := wResDep.value ||| ((1 : UInt32) <<< 24)
      let ws1 := ws.filter fun w =>
        w.byteAddr != regResChanStride && w.byteAddr != regResRowStride &&
        w.byteAddr != regResRowBytesA && w.byteAddr != regResRowBytesB
      let ws2 := upsertPlainWrite ws1 regResCfg newResCfg
      let ws3 := ws2.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      pure (hdr, ws3)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "resCfg direct")

  tasks := tasks.push (fun () => checkErr "D-01 neg (neAct): illegal direct=true when !expDirect still rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseNeActStaged.hwx baseNeActStaged.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value ||| ((1 : UInt32) <<< 3)
      let newResDep := wResDep.value ||| ((1 : UInt32) <<< 24)
      let ws1 := ws.filter fun w =>
        w.byteAddr != regResChanStride && w.byteAddr != regResRowStride &&
        w.byteAddr != regResRowBytesA && w.byteAddr != regResRowBytesB
      let ws2 := upsertPlainWrite ws1 regResCfg newResCfg
      let ws3 := ws2.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      pure (hdr, ws3)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "resCfg direct")

  tasks := tasks.push (fun () => checkErr "D-01 neg (neMatmul exception): staged direct=false still rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseMatmul.hwx baseMatmul.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value &&& (~~~((1 : UInt32) <<< 3))
      let newResDep := wResDep.value &&& (~~~((1 : UInt32) <<< 24))
      let ws1 := upsertPlainWrite ws regResCfg newResCfg
      let ws2 := ws1.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      let ws3 := upsertPlainWrite ws2 regResChanStride 64
      let ws4 := upsertPlainWrite ws3 regResRowStride (8 * 64)
      let ws5 := upsertPlainWrite ws4 regResRowBytesA (8 * 64)
      let ws6 := upsertPlainWrite ws5 regResRowBytesB (8 * 64)
      pure (hdr, ws6)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "staged neMatmul (direct=false) is not supported")

  tasks := tasks.push (fun () => checkErr "D-01 neg (neView exception): staged direct=false when expDirect=true still rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseView.hwx baseView.info fun _ hdr ws => do
      let some wResCfg := ws.find? (·.byteAddr == regResCfg) | throw "missing resCfg"
      let some wResDep := ws.find? (·.byteAddr == regResDep) | throw "missing resDep"
      let newResCfg := wResCfg.value &&& (~~~((1 : UInt32) <<< 3))
      let newResDep := wResDep.value &&& (~~~((1 : UInt32) <<< 24))
      let ws1 := upsertPlainWrite ws regResCfg newResCfg
      let ws2 := ws1.map fun w => if w.byteAddr == regResDep then { w with value := newResDep } else w
      let ws3 := upsertPlainWrite ws2 regResChanStride 32
      let ws4 := upsertPlainWrite ws3 regResRowStride (8 * 32)
      let ws5 := upsertPlainWrite ws4 regResRowBytesA (8 * 32)
      let ws6 := upsertPlainWrite ws5 regResRowBytesB (8 * 32)
      pure (hdr, ws6)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "resCfg direct")

  -- =========================================================================
  -- D-02a: L2-live containment in `verifyL2LiveIntegrity`
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "D-02a pos (unit): strictly contained src1L2 subview passes verifyProgramHazards" (do
    let mask := l2BlockMask 0x0 0x2000
    let fp0 := mkSyntheticFp 0 .ne mask #[{ lo := 0x0, hi := 0x2000, isWrite := true, role := .resL2 }]
    let fp1 := mkSyntheticFp 1 .ne 0 #[{ lo := 0x400, hi := 0x1000, isWrite := false, role := .src1L2 }]
      { src1WaitNe5 := true }
    verifyProgramHazards #[fp0, fp1]
  ))

  tasks := tasks.push (fun () => checkOk "D-02a pos (HWX): zero-copy L2 row subview passes verifyHwx & runProgram" (do
    -- Task 0 writes 8x4x16 to L2 at [resBase, resBase + 1024) (rowStride = 256).
    -- Task 1 reads rows 1..2 (8x2x16) from L2 at [resBase + 256, resBase + 768) strictly inside Task 0's resL2!
    let (subHwx, subInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        pure (hdr, ws)
      else
        let some wS1Base := ws.find? (·.byteAddr == regSrc1Base) | throw "missing src1Base"
        let ws1 := upsertPlainWrite ws regHin 2
        let ws2 := upsertPlainWrite ws1 regHout 2
        let ws3 := upsertPlainWrite ws2 regTH 2
        let ws4 := upsertPlainWrite ws3 regSrc1Base (wS1Base.value + 256)
        pure (hdr, ws4)
    let _ ← verifyHwxTasksWithFootprints subHwx subInfo true
    let inSurfs := (subInfo.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let _ ← runProgram subHwx subInfo inSurfs
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "D-02a neg (unit): out-of-range L2 subview (b.hi > a.hi) rejected" (do
    let mask := l2BlockMask 0x0 0x2000
    let fp0 := mkSyntheticFp 0 .ne mask #[{ lo := 0x0, hi := 0x2000, isWrite := true, role := .resL2 }]
    let fp1 := mkSyntheticFp 1 .ne 0 #[{ lo := 0x1000, hi := 0x2400, isWrite := false, role := .src1L2 }]
    verifyProgramHazards #[fp0, fp1]
  ) "overwritten while live")

  tasks := tasks.push (fun () => checkErr "D-02a neg (unit): partial intervening L2 overwrite rejected" (do
    let mask := l2BlockMask 0x0 0x2000
    let fp0 := mkSyntheticFp 0 .ne mask #[{ lo := 0x0, hi := 0x2000, isWrite := true, role := .resL2 }]
    let fp1 := mkSyntheticFp 1 .ne mask #[{ lo := 0x400, hi := 0x800, isWrite := true, role := .src1Stage }]
    let fp2 := mkSyntheticFp 2 .ne 0 #[{ lo := 0x400, hi := 0x1000, isWrite := false, role := .src1L2 }]
    verifyProgramHazards #[fp0, fp1, fp2]
  ) "overwritten while live")

  tasks := tasks.push (fun () => checkErr "D-02a neg (unit): partial intervening resL2 overwrite rejected" (do
    let mask := l2BlockMask 0x0 0x2000
    let fp0 := mkSyntheticFp 0 .ne mask #[{ lo := 0x0, hi := 0x2000, isWrite := true, role := .resL2 }]
    let fp1 := mkSyntheticFp 1 .ne mask #[{ lo := 0x400, hi := 0x800, isWrite := true, role := .resL2 }]
    let fp2 := mkSyntheticFp 2 .ne 0 #[{ lo := 0x400, hi := 0x1000, isWrite := false, role := .src1L2 }]
    verifyProgramHazards #[fp0, fp1, fp2]
  ) "overwritten while live")

  -- =========================================================================
  -- D-02b: L2-resident strided views (`chanStride` / `rowStride`)
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "D-02b pos: strided L2 tensor (chs=128 > alignUp(2*16,64), padded rowStride) passes verifyHwx & runProgram" (do
    let inSurfs := (baseL2Chain.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram baseL2Chain.hwx baseL2Chain.info inSurfs
    -- W=16 -> tight chs=32, alignUp(2*W,64)=64. Use strided chs=128, row=8*128+64=1088 (64B aligned),
    -- total l2Bytes = alignUp(4 * 1088, 64) = 4352 = 0x1100 at base 0x10000 (disjoint from staging at 0x0).
    let l2Base : UInt32 := 0x10000
    let strChs : UInt32 := 128
    let strRow : UInt32 := 8 * strChs + 64
    let l2Mask := l2BlockMask l2Base.toNat (l2Base.toNat + 4 * strRow.toNat)
    let (strHwx, strInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        let hdr' := hdr.set! 7 l2Mask
        let ws1 := upsertPlainWrite ws regResBase l2Base
        let ws2 := upsertPlainWrite ws1 regResChanStride strChs
        let ws3 := upsertPlainWrite ws2 regResRowStride strRow
        pure (hdr', ws3)
      else
        let ws1 := upsertPlainWrite ws regSrc1Base l2Base
        let ws2 := upsertPlainWrite ws1 regSrc1ChanStride strChs
        let ws3 := upsertPlainWrite ws2 regSrc1RowStride strRow
        pure (hdr, ws3)
    let _ ← verifyHwxTasksWithFootprints strHwx strInfo true
    let gotOut ← runProgram strHwx strInfo inSurfs
    if gotOut != refOut then
      throw "strided L2 chain runProgram output differs from tight baseline"
  ))

  tasks := tasks.push (fun () => checkErr "D-02b neg: under-strided L2 chanStride (< 2*alignUp(W,8)) rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        -- W=16 requires chs >= 32; tamper to 16
        pure (hdr, upsertPlainWrite ws regResChanStride 16)
      else
        pure (hdr, ws)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "L2 resChanStride")

  tasks := tasks.push (fun () => checkErr "D-02b neg: non-16B-aligned L2 chanStride rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        pure (hdr, upsertPlainWrite ws regResChanStride 40)
      else
        pure (hdr, ws)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "L2 resChanStride")

  tasks := tasks.push (fun () => checkErr "D-02b neg: overlapping L2 rowStride (< C * chanStride) rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        -- chs=64, C=8 requires row >= 512; keep tight row=256
        pure (hdr, upsertPlainWrite ws regResChanStride 64)
      else
        pure (hdr, ws)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "L2 resRowStride")

  tasks := tasks.push (fun () => checkErr "D-02b neg: strided L2 extent > 2 MiB rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseL2Chain.hwx baseL2Chain.info fun ti hdr ws => do
      if ti == 0 then
        -- H=4, row=0x80000 => 4 * 0x80000 = 0x200000, plus base 0x10000 > 2 MiB
        let ws1 := upsertPlainWrite ws regResBase 0x10000
        let ws2 := upsertPlainWrite ws1 regResChanStride 64
        let ws3 := upsertPlainWrite ws2 regResRowStride 0x80000
        pure (hdr, ws3)
      else
        pure (hdr, ws)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "exceeds 2 MiB")

  -- =========================================================================
  -- D-03: `shPref <= shMin <= shMax` & surface dimension equality relaxations
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "D-03 pos (conv): shPref < shMin <= shMax passes verifyHwx & runProgram" (do
    let inSurfs := (baseConvDirect.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram baseConvDirect.hwx baseConvDirect.info inSurfs
    let (okHwx, okInfo) ← rebuildHwx baseConvDirect.hwx baseConvDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let newCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 0), ("shMin", 1), ("shMax", 2), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon newCom)
    let _ ← verifyHwxTasksWithFootprints okHwx okInfo true
    let gotOut ← runProgram okHwx okInfo inSurfs
    if gotOut != refOut then
      throw "conv with shPref < shMin runProgram output differs from baseline"
  ))

  tasks := tasks.push (fun () => checkOk "D-03 pos (neAct): shPref < shMin <= shMax passes verifyHwx & runProgram" (do
    let inSurfs := (baseNeActDirect.info.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let refOut ← runProgram baseNeActDirect.hwx baseNeActDirect.info inSurfs
    let (okHwx, okInfo) ← rebuildHwx baseNeActDirect.hwx baseNeActDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let newCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 0), ("shMin", 1), ("shMax", 2), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon newCom)
    let _ ← verifyHwxTasksWithFootprints okHwx okInfo true
    let gotOut ← runProgram okHwx okInfo inSurfs
    if gotOut != refOut then
      throw "neAct with shPref < shMin runProgram output differs from baseline"
  ))

  tasks := tasks.push (fun () => checkErr "D-03 neg (conv): shMin < shPref rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseConvDirect.hwx baseConvDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let badCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 1), ("shMin", 0), ("shMax", 4), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon badCom)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "shMin")

  tasks := tasks.push (fun () => checkErr "D-03 neg (conv): shMin > shMax rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseConvDirect.hwx baseConvDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let badCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 0), ("shMin", 4), ("shMax", 3), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon badCom)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "shMin")

  tasks := tasks.push (fun () => checkErr "D-03 neg (neAct): shMin < shPref rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseNeActDirect.hwx baseNeActDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let badCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 2), ("shMin", 1), ("shMax", 4), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon badCom)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "invalid shifts")

  tasks := tasks.push (fun () => checkErr "D-03 neg (neAct): shMin > shMax rejected" (do
    let (badHwx, badInfo) ← rebuildHwx baseNeActDirect.hwx baseNeActDirect.info fun _ hdr ws => do
      let some wCom := ws.find? (·.byteAddr == regNeCommon) | throw "missing neCommon"
      let f ← decodeFieldChecked neCommonLayout wCom.value "F"
      let badCom ← encodeWord neCommonLayout #[
        ("kind", 0), ("shPref", 0), ("shMin", 3), ("shMax", 2), ("F", f), ("wide3x3", 0)
      ]
      pure (hdr, upsertPlainWrite ws regNeCommon badCom)
    let _ ← verifyHwxTasksWithFootprints badHwx badInfo true
    pure ()
  ) "invalid shifts")

  tasks := tasks.push (fun () => checkOk "D-03 pos (surface dims): PE task into larger packed output surface passes verifyHwx & runProgram" (do
    let (okHwx, okInfo) ← rebuildHwx basePeDirect.hwx basePeDirect.info
      (fun _ hdr ws => pure (hdr, ws))
      (fun surfs => surfs.map fun s =>
        if s.direction == .output then
          -- Declare a wider/deeper packed surface (2x channels, 2x span) while DMA strides stay valid in-bounds.
          let newC := s.channels * 2
          let newSpan := newC.toUInt64 * s.planeStride
          let newAlloc := (alignUp newSpan.toNat pageSize).toUInt64
          { s with channels := newC, batchStride := newSpan, sectionSize := some newSpan, allocSize := some newAlloc }
        else s)
    let _ ← verifyHwxTasksWithFootprints okHwx okInfo true
    let inSurfs := (okInfo.surfaces.filter (·.direction == .input)).map mkTestInputSurf
    let _ ← runProgram okHwx okInfo inSurfs
    pure ()
  ))

  runTasks parallel tasks

end VerifyRelaxationsTests
