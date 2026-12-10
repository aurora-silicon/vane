module

public import Test.Harness
import Vane.IR.Validate
import Vane.Backend.LayoutSelect
import Vane.Proofs.HangZoo

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit

/-!
# End-to-End HWX Byte-Tamper HangZoo Suite (`Test/VerifyHangZoo.lean`)

Compiles real ANE programs via `lowerCoreToAne` + `compileAneProgram` on BOTH
`Target.h16` and `Target.h17`, verifies positive controls pass `verifyHwxTasks`,
patches task register words / records, and verifies `verifyHwxTasks` rejects all
10 real silicon hang/race/corruption classes with exact diagnostics:

1. `hangWu` (`0x0040 = 0x40`, bit 6 / `WU = 4`)
2. `hangOcg` (`F=0, fat=1, ocg=5` i.e. `0x0040 = 0x3d`, plus 3×3 `ocg` cap)
3. `hang4114` (`0x4114 = 0x200 < 0x400` PE DMA-staged channel stride undercut)
4. `hangKslot` (disabled slot with size written, plus `taskId > 0` omitted slot carry-over)
5. `wrongDL` (`[DL]` PE direct DRAM multi-strip write `k=4, W=32`)
6. `wrongDR` (`[DR]` NE direct multi-round guard + `resCfg P=3`)
7. `stagingPos` (within-task `src1Stage` overlapping `resStage` / `resL2`)
8. `war5104` (unmodelled `0x5104` register + unordered DRAM WAR without bit 22)
9. `raceXE` (NE-after-PE & PE-after-NE cross-engine L2 overwrites, weak wait bits 4/20, `0x4148` wait bits)
10. `raceT13` (PE→PE `src2Stage` over `resStage` without `0x4108` bit 22 / `0x4d04` kind, positive `t13fix`,
    and positive `src2Kind` `depKind ∈ {1, 2}` at `dist = 0` on both H16 and H17)
-/

namespace VerifyHangZooTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkF16Weights (n : Nat) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  for _ in [:n] do
    bs := bs.push 0x00
    bs := bs.push 0x3c -- fp16 1.0
  return bs

private def compileCore (placement : EdgePlacementMode) (g : SSAGraph CoreOp) :
    Except String CompiledMachineProgram := do
  validateGraph g
  let aneProg ← lowerCoreToAne g { placement := placement }
  let (_, cm) ← compileAneProgram aneProg .off false
  pure cm

private def findRegOffset (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx} (size={tasks.size})"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

private def patchReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) (val : UInt32) :
    Except String (ByteArray × HwxInfo) := do
  let off ← findRegOffset hwx info taskIdx regAddr
  let hwx' ← putU32LE hwx off val
  let info' ← validateHwx hwx'
  pure (hwx', info')

private def patchRegs (hwx : ByteArray) (info : HwxInfo) (patches : List (Nat × Nat × UInt32)) :
    Except String (ByteArray × HwxInfo) := do
  let mut curHwx := hwx
  let mut curInfo := info
  for (ti, addr, val) in patches do
    let (h', i') ← patchReg curHwx curInfo ti addr val
    curHwx := h'
    curInfo := i'
  pure (curHwx, curInfo)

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

/-- Re-emit an HWX binary after transforming one task's register writes and/or appending
    extra `RegRecord`s, preserving Mach-O `__KERN_0` relocations. -/
private def rebuildAndVerifyHwx
    (hwx : ByteArray) (info : HwxInfo)
    (targetTaskIdx : Nat := 0)
    (transformWrites : Array DecodedWrite → Except String (Array DecodedWrite) := pure)
    (extraRecs : Array RegRecord := #[]) : Except String Nat := do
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
    let hdr0 := dt.header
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
    workHint := info.workHint
    ident := info.ident
    noteVersion := info.noteVersion
  }
  let newHwx ← emitHwx prog
  let newInfo ← validateHwx newHwx
  verifyHwxTasks newHwx newInfo (requireKnownTask := true)

private def expectErrContains {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needle}, but succeeded"
  | .error msg =>
    if (msg.splitOn needle).length > 1 then pure ()
    else throw s!"{label}: expected error containing {repr needle}, got {repr msg}"

private def mkConv1x1Graph (target : Target) (cin cout h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy cin h w)]
  nodes := #[
    { name := "w", op := .const (.fp16 (mkF16Weights (cout * cin))),
      inputs := #[], outputs := #[(1, { shape := #[cout, cin, 1, 1], dtype := .fp16 })] },
    { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy cout h w)] }
  ]
  outputs := #[2]
}

private def mkConv3x3Graph (target : Target) (cin cout h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy cin h w)]
  nodes := #[
    { name := "w", op := .const (.fp16 (mkF16Weights (cout * cin * 9))),
      inputs := #[], outputs := #[(1, { shape := #[cout, cin, 3, 3], dtype := .fp16 })] },
    { name := "c0", op := .conv 3 3 1 1 #[1, 1, 1, 1] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy cout h w)] }
  ]
  outputs := #[2]
}

private def mkDwConv3x3Graph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "w", op := .const (.fp16 (mkF16Weights (c * 9))),
      inputs := #[], outputs := #[(1, { shape := #[c, 1, 3, 3], dtype := .fp16 })] },
    { name := "c0", op := .conv 3 3 1 1 #[1, 1, 1, 1] c false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy c h w)] }
  ]
  outputs := #[2]
}

private def mkPeAbsGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "p0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy c h w)] }
  ]
  outputs := #[1]
}

private def mkTwoConvGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "w0", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(1, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy c h w)] },
    { name := "w1", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(3, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[2, 3], outputs := #[(4, mkTy c h w)] }
  ]
  outputs := #[4]
}

private def mkConvReluGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "w0", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(1, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy c h w)] },
    { name := "r1", op := .lut .relu, inputs := #[2], outputs := #[(3, mkTy c h w)] }
  ]
  outputs := #[3]
}

private def mkPeThenConvGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "p0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy c h w)] },
    { name := "w1", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(2, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c1", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[1, 2], outputs := #[(3, mkTy c h w)] }
  ]
  outputs := #[3]
}

private def mkConvThenPeGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "w0", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(1, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy c h w)] },
    { name := "p1", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy c h w)] }
  ]
  outputs := #[3]
}

private def mkWarGraph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "w0", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(1, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c0", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, mkTy c h w)] },
    { name := "p1", op := .elemUnary .abs, inputs := #[2], outputs := #[(3, mkTy c h w)] },
    { name := "w2", op := .const (.fp16 (mkF16Weights (c * c))),
      inputs := #[], outputs := #[(4, { shape := #[c, c, 1, 1], dtype := .fp16 })] },
    { name := "c2", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[3, 4], outputs := #[(5, mkTy c h w)] },
    { name := "p3", op := .elemUnary .abs, inputs := #[5], outputs := #[(6, mkTy c h w)] }
  ]
  outputs := #[6]
}

private def mkT13Graph (target : Target) (c h w : Nat) : SSAGraph CoreOp := {
  target := target
  inputs := #[(0, "x", mkTy c h w)]
  nodes := #[
    { name := "p0", op := .elemUnary .abs, inputs := #[0], outputs := #[(1, mkTy c h w)] },
    { name := "add", op := .elemBinary .add, inputs := #[0, 1], outputs := #[(2, mkTy c h w)] }
  ]
  outputs := #[2]
}

private def targetTests (tgt : Target) : Array (Unit → TestResult) := Id.run do
  let mut ts : Array (Unit → TestResult) := #[]
  let tname := tgt.name

  -- Class 1: hangWu (0x0040 = 0x40, bit 6 set / WU = 4)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #1 hangWu: pos + neg 0x0040=0x40" (do
    let cm ← compileCore .dram (mkConv1x1Graph tgt 16 16 4 16)
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    let (hBad, iBad) ← patchReg cm.hwx cm.info 0 regNeTile 0x40
    expectErrContains "hangWu" "non-zero reserved/unused bits" (verifyHwxTasks hBad iBad (requireKnownTask := true))
  ))

  -- Class 2: hangOcg (1x1 F=0, fat=1, ocg=5 i.e. 0x0040 = 0x3d AND 3x3 ocg cap)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #2 hangOcg: pos + neg 1x1 0x3d & 3x3 ocg cap" (do
    -- 2a: 1x1 conv with F=0, fat=1, wu=3, ocg=5 (0x0040 = 0x3d)
    let cm1 ← compileCore .dram (mkConv1x1Graph tgt 16 16 4 16)
    let _ ← verifyHwxTasks cm1.hwx cm1.info (requireKnownTask := true)
    let fCom ← findRegOffset cm1.hwx cm1.info 0 regNeCommon
    let origCom ← readU32LE cm1.hwx fCom
    let comF0 := origCom &&& (~~~((0x7 : UInt32) <<< 19))
    let (hBad1, iBad1) ← patchRegs cm1.hwx cm1.info [(0, regNeCommon, comF0), (0, regNeTile, 0x3d)]
    expectErrContains "hangOcg 1x1" "ocg=5 exceeds maximum 4" (verifyHwxTasks hBad1 iBad1 (requireKnownTask := true))
    -- 2b: 3x3 dense stride-1 ocg cap (H17 maxOcg=3 -> patch ocg=4; H16 maxOcg=4 -> patch ocg=5)
    let cm3 ← compileCore .dram (mkConv3x3Graph tgt 16 16 6 16)
    let _ ← verifyHwxTasks cm3.hwx cm3.info (requireKnownTask := true)
    let fTile3 ← findRegOffset cm3.hwx cm3.info 0 regNeTile
    let origTile3 ← readU32LE cm3.hwx fTile3
    let badOcg : UInt32 := match tgt with | .h17 => 4 | .h16 => 5
    let expMsg := match tgt with | .h17 => "exceeds maximum 3" | .h16 => "exceeds maximum 4"
    let badTile3 := (origTile3 &&& (~~~(0x7 : UInt32))) ||| badOcg
    let (hBad3, iBad3) ← patchReg cm3.hwx cm3.info 0 regNeTile badTile3
    expectErrContains "hangOcg 3x3" expMsg (verifyHwxTasks hBad3 iBad3 (requireKnownTask := true))
  ))

  -- Class 3: hang4114 (0x4114 = 0x200 < 0x400 PE DMA-staged src1ChanStride undercut)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #3 hang4114: pos + neg 0x4114=0x200 < 0x400" (do
    let cm ← compileCore .dram (mkPeAbsGraph tgt 1 1 512)
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    let f4114 ← findRegOffset cm.hwx cm.info 0 regSrc1ChanStride
    let orig4114 ← readU32LE cm.hwx f4114
    if orig4114.toNat < 0x400 then
      throw s!"hang4114: expected positive 0x4114 >= 0x400, got {toHex orig4114.toNat}"
    let (hBad, iBad) ← patchReg cm.hwx cm.info 0 regSrc1ChanStride 0x200
    expectErrContains "hang4114" "anti-hang / 64B DMA line floor violation"
      (verifyHwxTasks hBad iBad (requireKnownTask := true))
  ))

  -- Class 4: hangKslot (disabled chunk slot with size written + taskId > 0 omitted slot carry-over)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #4 hangKslot: pos + neg disabled slot size & taskId>0 carry-over" (do
    let cm ← compileCore .dram (mkTwoConvGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    -- 4a: On task 0, disable slot 0 (clear bit 0 -> 0x20) while keeping regChunkSize 0 written
    let fSlot0 ← findRegOffset cm.hwx cm.info 0 (regChunkSlot 0)
    let origSlot0 ← readU32LE cm.hwx fSlot0
    let disSlot0 := origSlot0 &&& (~~~(1 : UInt32))
    let (hDis, iDis) ← patchReg cm.hwx cm.info 0 (regChunkSlot 0) disSlot0
    expectErrContains "hangKslot disabled" "without enable bit 0"
      (verifyHwxTasks hDis iDis (requireKnownTask := true))
    -- 4b: On task 1 (taskId > 0), omit regChunkSlot 15 (carry-over hazard)
    let resCarry := rebuildAndVerifyHwx cm.hwx cm.info 1
      (transformWrites := fun ws => pure (ws.filter fun w => w.byteAddr != regChunkSlot 15))
    expectErrContains "hangKslot carry-over" "carry-over" resCarry
  ))

  -- Class 5: wrongDL ([DL] PE direct DRAM multi-strip write k=4, W=32 > 16)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #5 wrongDL: pos + neg [DL] PE direct k=4 W=32" (do
    let cm ← compileCore .dram (mkPeAbsGraph tgt 1 1 32)
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    let fResCfg ← findRegOffset cm.hwx cm.info 0 regResCfg
    let origResCfg ← readU32LE cm.hwx fResCfg
    let directResCfg := origResCfg ||| ((1 : UInt32) <<< 3)
    let (hBad, iBad) ← patchRegs cm.hwx cm.info [(0, regPeTile, 0x04), (0, regResCfg, directResCfg)]
    expectErrContains "wrongDL" "[DL]" (verifyHwxTasks hBad iBad (requireKnownTask := true))
  ))

  -- Class 6: wrongDR ([DR] NE direct multi-round guard + multi-round compiled conv resCfg P=3)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #6 wrongDR: pos + neg [DR] guard & multi-round resCfg P=3" (do
    -- Direct [DR] guard positive & negative (canonical H17 3x3 F=4, OCG=3, Cout=213)
    let _ ← vCheckNeDirectMultiRound false true 4 3 213 1 "task 0"
    let _ ← vCheckNeDirectMultiRound false true 4 3 213 2 "task 0"
    expectErrContains "wrongDR guard" "[DR]" (vCheckNeDirectMultiRound false true 4 3 213 3 "task 0")
    -- Real compiled multi-round direct conv HWX on BOTH H16 and H17:
    -- H17: dense 3x3 Cout=213 (F=4, OCG=3 -> round=128 < 213);
    -- H16: depthwise 3x3 C=32 (F=4, effOcg=0 -> round=16 < 32).
    let g := match tgt with
      | .h17 => mkConv3x3Graph .h17 4 213 6 16
      | .h16 => mkDwConv3x3Graph .h16 32 6 16
    let cm ← compileCore .dram g
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
    let tasks ← decodeTaskStream cm.info.target text
    let some t0 := tasks[0]? | throw "wrongDR: missing task 0"
    let some wCom := t0.writes.find? (·.byteAddr == regNeCommon) | throw "wrongDR: missing regNeCommon"
    let some wTile := t0.writes.find? (·.byteAddr == regNeTile) | throw "wrongDR: missing regNeTile"
    let some wCout := t0.writes.find? (·.byteAddr == regCout) | throw "wrongDR: missing regCout"
    let f := ((wCom.value >>> 19) &&& 0x7).toNat
    let effOcg := if (t0.writes.find? (·.byteAddr == regDwGroups)).isSome then 0 else (wTile.value &&& 0x7).toNat
    let cout := wCout.value.toNat
    let roundCh := (1 : Nat) <<< (f + effOcg)
    let fResCfg ← findRegOffset cm.hwx cm.info 0 regResCfg
    let origResCfg ← readU32LE cm.hwx fResCfg
    let isDirect := (origResCfg &&& ((1 : UInt32) <<< 3)) != 0
    if !isDirect || cout <= roundCh then
      throw s!"wrongDR ({tname}): expected compiled multi-round direct conv (direct={isDirect}, Cout={cout}, round={roundCh})"
    let _ ← vCheckNeDirectMultiRound false true f effOcg cout 1 "task 0"
    let _ ← vCheckNeDirectMultiRound false true f effOcg cout 2 "task 0"
    expectErrContains s!"wrongDR ({tname}) compiled [DR]" "[DR]"
      (vCheckNeDirectMultiRound false true f effOcg cout 3 "task 0")
    let badResCfg := (origResCfg &&& (~~~((0xf : UInt32) <<< 8))) ||| ((3 : UInt32) <<< 8)
    let (hBad, iBad) ← patchReg cm.hwx cm.info 0 regResCfg badResCfg
    expectErrContains "wrongDR P=3" "resCfg P=3 must be 1" (verifyHwxTasks hBad iBad (requireKnownTask := true))
  ))

  -- Class 7: stagingPos (within-task src1Stage overlapping resStage and resL2)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #7 stagingPos: pos + neg src1Stage overlaps resStage & resL2" (do
    -- 7a: src1Stage overlapping resStage
    let cmStg ← compileCore .dram (mkConv1x1Graph tgt 16 16 4 16)
    let _ ← verifyHwxTasks cmStg.hwx cmStg.info (requireKnownTask := true)
    let s1Base ← readU32LE cmStg.hwx (← findRegOffset cmStg.hwx cmStg.info 0 regSrc1Base)
    let (hBadStg, iBadStg) ← patchReg cmStg.hwx cmStg.info 0 regResBase s1Base
    expectErrContains "stagingPos resStage" "overlapping L2 ranges"
      (verifyHwxTasks hBadStg iBadStg (requireKnownTask := true))
    -- 7b: src1Stage overlapping resL2
    let cmL2 ← compileCore .l2 (mkConvReluGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cmL2.hwx cmL2.info (requireKnownTask := true)
    let s1BaseL2 ← readU32LE cmL2.hwx (← findRegOffset cmL2.hwx cmL2.info 0 regSrc1Base)
    let (hBadL2, iBadL2) ← patchReg cmL2.hwx cmL2.info 0 regResBase s1BaseL2
    expectErrContains "stagingPos resL2" "overlapping L2 ranges"
      (verifyHwxTasks hBadL2 iBadL2 (requireKnownTask := true))
  ))

  -- Class 8: war5104 (unmodelled 0x5104 register + unordered DRAM WAR without bit 22)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #8 war5104: pos + neg 0x5104 reg & unordered DRAM WAR" (do
    -- 8a: Unmodelled 0x5104 register rejected
    let cmPe ← compileCore .dram (mkPeAbsGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cmPe.hwx cmPe.info (requireKnownTask := true)
    let res5104 := rebuildAndVerifyHwx cmPe.hwx cmPe.info 0
      (extraRecs := #[.sequential (regResDmaWarWait / 4).toUInt16 none #[0]])
    expectErrContains "war5104 reg" "forbidden unmodelled DMA register 0x5104" res5104
    -- 8b: Unordered DRAM WAR (conv0 -> pe1 -> conv2 reusing conv0's scratch slot, clear bit 22 on conv2)
    let cmWar ← compileCore .dram (mkWarGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cmWar.hwx cmWar.info (requireKnownTask := true)
    let fCfg2 ← findRegOffset cmWar.hwx cmWar.info 2 regSrc1Cfg
    let origCfg2 ← readU32LE cmWar.hwx fCfg2
    let fS1B2 ← findRegOffset cmWar.hwx cmWar.info 2 regSrc1Base
    let fResB2 ← findRegOffset cmWar.hwx cmWar.info 2 regResBase
    let origS1B2 ← readU32LE cmWar.hwx fS1B2
    let origResB2 ← readU32LE cmWar.hwx fResB2
    -- Keep bit 5 (waitNe5 for WAW with conv0), clear bit 22 (waitPe22), and shift L2 disjoint from pe1
    let strippedCfg2 := (origCfg2 &&& (~~~cfgBitWaitPe22)) ||| cfgBitWaitNe5
    let (hBadWar, iBadWar) ← patchRegs cmWar.hwx cmWar.info [
      (2, regSrc1Cfg, strippedCfg2),
      (2, regSrc1Base, origS1B2 + 0x40000),
      (2, regResBase, origResB2 + 0x40000)
    ]
    expectErrContains "war5104 DRAM WAR" "[DRAM WAR]"
      (verifyHwxTasks hBadWar iBadWar (requireKnownTask := true))
  ))

  -- Class 9: raceXE (NE-after-PE & PE-after-NE cross-engine L2 overwrites, weak bits 4/20, 0x4148 wait bits)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #9 raceXE: pos + neg XE L2 races, weak bits 4/20 & 0x4148 wait bits" (do
    -- 9a: NE-after-PE cross-engine L2 overwrite without bit 22
    let cmNePe ← compileCore .dram (mkPeThenConvGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cmNePe.hwx cmNePe.info (requireKnownTask := true)
    let fCfg1 ← findRegOffset cmNePe.hwx cmNePe.info 1 regSrc1Cfg
    let origCfg1 ← readU32LE cmNePe.hwx fCfg1
    let (hXe1, iXe1) ← patchReg cmNePe.hwx cmNePe.info 1 regSrc1Cfg (origCfg1 &&& (~~~cfgBitWaitPe22))
    expectErrContains "raceXE neAfterPe" "[XE cross-engine]"
      (verifyHwxTasks hXe1 iXe1 (requireKnownTask := true))
    -- 9b: PE-after-NE cross-engine L2 overwrite without bit 5
    let cmPeNe ← compileCore .dram (mkConvThenPeGraph tgt 16 4 16)
    let _ ← verifyHwxTasks cmPeNe.hwx cmPeNe.info (requireKnownTask := true)
    let fCfg2 ← findRegOffset cmPeNe.hwx cmPeNe.info 1 regSrc1Cfg
    let origCfg2 ← readU32LE cmPeNe.hwx fCfg2
    let (hXe2, iXe2) ← patchReg cmPeNe.hwx cmPeNe.info 1 regSrc1Cfg (origCfg2 &&& (~~~cfgBitWaitNe5))
    expectErrContains "raceXE peAfterNe" "[XE cross-engine]"
      (verifyHwxTasks hXe2 iXe2 (requireKnownTask := true))
    -- 9c: Weak wait bit 20 on task 1 src1Cfg rejected
    let (hWeak20, iWeak20) ← patchReg cmNePe.hwx cmNePe.info 1 regSrc1Cfg (origCfg1 ||| cfgBitWaitPe20)
    expectErrContains "raceXE weak bit 20" "weak wait bits 4/20"
      (verifyHwxTasks hWeak20 iWeak20 (requireKnownTask := true))
    -- 9d: Weak wait bit 4 on task 1 src1Cfg rejected
    let (hWeak4, iWeak4) ← patchReg cmPeNe.hwx cmPeNe.info 1 regSrc1Cfg (origCfg2 ||| cfgBitWaitNe4)
    expectErrContains "raceXE weak bit 4" "weak wait bits 4/20"
      (verifyHwxTasks hWeak4 iWeak4 (requireKnownTask := true))
    -- 9e: Wait bits set in 0x4148 (resCfg) on task 1 rejected
    let fRCfg1 ← findRegOffset cmNePe.hwx cmNePe.info 1 regResCfg
    let origRCfg1 ← readU32LE cmNePe.hwx fRCfg1
    let (hResWait, iResWait) ← patchReg cmNePe.hwx cmNePe.info 1 regResCfg (origRCfg1 ||| cfgBitWaitPe22)
    expectErrContains "raceXE resCfg wait bit" "must clear wait bits"
      (verifyHwxTasks hResWait iResWait (requireKnownTask := true))
  ))

  -- Class 10: raceT13 (PE->PE src2Stage over resStage without 0x4108 bit 22 / 0x4d04 kind,
  --           positive t13fix, and positive src2Kind depKind ∈ {1, 2} on both H16 & H17)
  ts := ts.push (fun () => checkOk s!"hangzoo ({tname}) #10 raceT13: pos t13fix + pos src2Kind + neg raceT13" (do
    let cm ← compileCore .dram (mkT13Graph tgt 16 4 16)
    let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
    let fCfg2 ← findRegOffset cm.hwx cm.info 1 regSrc2Cfg
    let origCfg2 ← readU32LE cm.hwx fCfg2
    let fDep2 ← findRegOffset cm.hwx cm.info 1 regSrc2Dep
    let origDep2 ← readU32LE cm.hwx fDep2
    let depCode := origDep2 &&& 0xff
    -- 10a: Clear 0x4108 bit 22 AND 0x4d04 depKind -> rejected on BOTH H16 and H17
    let wDepZero ← encodeWord (srcDepMultiLayout "src2Dep") #[
      ("code", depCode), ("task", 1), ("depDist", 0), ("depKind", 0)
    ]
    let (hBadBoth, iBadBoth) ← patchRegs cm.hwx cm.info [
      (1, regSrc2Cfg, origCfg2 &&& (~~~cfgBitWaitPe22)),
      (1, regSrc2Dep, wDepZero)
    ]
    expectErrContains s!"raceT13 ({tname}) no wait no depKind" "[src2AheadPE]"
      (verifyHwxTasks hBadBoth iBadBoth (requireKnownTask := true))
    -- 10b: Clear 0x4108 bit 22 while keeping 0x4d04 depKind ∈ {1, 2}, depDist=0 ->
    --      ACCEPTED on BOTH H16 and H17 (empirically confirmed 60/60 on M4 H16 silicon)!
    for dk in [1, 2] do
      let wDepK ← encodeWord (srcDepMultiLayout "src2Dep") #[
        ("code", depCode), ("task", 1), ("depDist", 0), ("depKind", dk.toUInt32)
      ]
      let (hKindOnly, iKindOnly) ← patchRegs cm.hwx cm.info [
        (1, regSrc2Cfg, origCfg2 &&& (~~~cfgBitWaitPe22)),
        (1, regSrc2Dep, wDepK)
      ]
      let _ ← verifyHwxTasks hKindOnly iKindOnly (requireKnownTask := true)
    -- 10c: Explicit 0x4108 bit 22 (t13fix) -> ACCEPTED on BOTH H16 and H17
    let (hFix, iFix) ← patchReg cm.hwx cm.info 1 regSrc2Cfg (origCfg2 ||| cfgBitWaitPe22)
    let _ ← verifyHwxTasks hFix iFix (requireKnownTask := true)
    pure ()
  ))

  return ts

/-- Verify that EVERY synthetic positive control task in `Vane.Proofs.HangZoo`
    (Classes 1, 2a, 2b, 3, 4a, 4b, 5, 6, 7a, 7b, 8a) passes full
    `verifyConvTaskMulti` / `verifyPeTaskMulti`, and that `wrongDRWitness` fails. -/
private def hangZooProofControlsTest : Unit → TestResult := fun () =>
  checkOk "hangzoo proof positive controls: all 11 witnesses pass full verifyConvTaskMulti/verifyPeTaskMulti" (do
    let openControls : List (String × Except String VerifiedTaskFootprint) := [
      ("Class 1 hangWuControl",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.hangWuBaseInfo Vane.Proofs.HangZoo.hangWuControl none),
      ("Class 2a hangOcg1x1Control",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.hangOcg1x1Info Vane.Proofs.HangZoo.hangOcg1x1Control none),
      ("Class 2b hangOcg3x3Control",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.hangOcg3x3Info Vane.Proofs.HangZoo.hangOcg3x3Control none),
      ("Class 3 hang4114Control",
        verifyPeTaskMulti 1 false false Vane.Proofs.HangZoo.hang4114Info Vane.Proofs.HangZoo.hang4114Control),
      ("Class 4a hangKslotDisabledControl",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.hangOcg1x1Info Vane.Proofs.HangZoo.hangKslotDisabledControl none),
      ("Class 4b hangKslotCarryOverControl",
        verifyConvTaskMulti 2 true false Vane.Proofs.HangZoo.hangOcg1x1Info Vane.Proofs.HangZoo.hangKslotCarryOverControl none),
      ("Class 5 wrongDLControl",
        verifyPeTaskMulti 1 false false Vane.Proofs.HangZoo.wrongDLInfo Vane.Proofs.HangZoo.wrongDLControl),
      ("Class 6 wrongDRControl",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.wrongDRInfo Vane.Proofs.HangZoo.wrongDRControl none),
      ("Class 7a stagingPosResStageControl",
        verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.hangWuBaseInfo Vane.Proofs.HangZoo.stagingPosResStageControl none),
      ("Class 7b stagingPosResL2Control",
        verifyConvTaskMulti 2 false false Vane.Proofs.HangZoo.hangWuBaseInfo Vane.Proofs.HangZoo.stagingPosResL2Control none),
      ("Class 8a war5104RegControl",
        verifyPeTaskMulti 1 false false Vane.Proofs.HangZoo.hang4114Info Vane.Proofs.HangZoo.hang4114Control)
    ]
    for (label, res) in openControls do
      match res with
      | .ok _ => pure ()
      | .error e => throw s!"{label} failed full verifier: {e}"
    expectErrContains "Class 6 wrongDRWitness" "resCfg P=3 must be 1"
      (verifyConvTaskMulti 1 false false Vane.Proofs.HangZoo.wrongDRInfo Vane.Proofs.HangZoo.wrongDRWitness none)
  )

public def runVerifyHangZooTests (parallel : Bool) : IO (Array TestResult) :=
  runTasks parallel (#[hangZooProofControlsTest] ++ targetTests .h16 ++ targetTests .h17)

end VerifyHangZooTests
