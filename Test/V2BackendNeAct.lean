module

public import Test.Harness
public import Vane.Ane.Types
public import Vane.Backend.ValidateNeAct
public import Vane.Backend.SyncAndEmit
public import Vane.Spec.Machine
public import Vane.Spec.PeAneDesc
public import Vane.Spec.NeActAneDesc
public import Vane.Spec.FrozenBackendNeAct

@[expose] public section

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateNeAct
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Target 2 Tests — Verified Translation Validation for Single-Task Standalone NE Activations
-/

namespace V2BackendNeActTests

private def mkNeActAne (tgt : Target) (spec : NeActSpec) (d : TensorDims)
    (tiling : Option NeActTilePlan := none) : AneProgram :=
  let ty : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }
  { graph := {
      target := tgt
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "ne_act", op := .neAct (.act spec) tiling 0, inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    } }

/-- Diverse fp16 edge-value palette covering ±0, ±subnormals, normals, ±Inf, and multiple ±NaN payloads. -/
private def neEdgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x0002, 0x8002, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4500, 0xc500,
  0x4600, 0xc600, 0x4700, 0xc700, 0x5640, 0xd640, 0x7bff, 0xfbff,
  0x7c00, 0xfc00, 0x7c01, 0xfc01, 0x7e00, 0xfe00, 0x7fff, 0xffff
]

private def mkU16Tensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % neEdgePalette.size
    neEdgePalette.getD idx 0x3c00

private def expectedNeActBytes (aneIn : AneProgram) (h : SingleNeActAneProgram aneIn)
    (x : Tensor UInt16 (neActAneDims aneIn h)) : ByteArray :=
  let d := neActAneDims aneIn h
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (neActAneSem aneIn h x ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

/-- Compile `aneIn` through real `compileAneProgram`, assert single-task validator acceptance,
    and verify `Machine.runBytes` matches `neActAneSem aneIn` byte-for-byte. -/
private def checkNeActEndToEnd (label : String) (aneIn : AneProgram) (seed : Nat)
    (stripMode : StripMode := .off) : Except String Unit := do
  let (_, cm) ← compileAneProgram aneIn stripMode true
  if cm.verifySummary.total != 1 then
    throw s!"{label}: expected single-task HWX (total = 1), got {cm.verifySummary.total}"
  if h : SingleNeActAneProgram aneIn then
    let x := mkU16Tensor (neActAneDims aneIn h) seed
    let inBytes := bytesOfSurface (surfaceOf (neActAneDims aneIn h) x)
    let outBytesArr ← Machine.runBytes cm.hwx #[inBytes]
    if outBytesArr.size != 1 then
      throw s!"{label}: expected 1 output surface, got {outBytesArr.size}"
    let want := expectedNeActBytes aneIn h x
    if outBytesArr[0]! != want then
      throw s!"{label}: Machine.runBytes output differs from neActAneSem (got {outBytesArr[0]!.size}B, want {want.size}B)"
    pure ()
  else
    throw s!"{label}: input aneIn does not satisfy SingleNeActAneProgram"

/-- Rebuild a decoded single-task NE activation `TaskDesc`, preserving `regLutBaseLo` relocations. -/
private def rebuildNeActTaskDesc (t : DecodedTask) (totalTasks : Nat) (extraPlain : Array RegWrite := #[])
    (keepLutReloc : Bool := true) : Except String TaskDesc := do
  let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut kRelocs : Array TaskReloc := #[]
  let mut i := 0
  while i < t.writes.size do
    let w := t.writes[i]!
    match w.barSlot with
    | none =>
      plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot &&
          t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
        let bIdx := bars.size
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
        if (w.byteAddr == regKernelBaseLo || w.byteAddr == regLutBaseLo) && keepLutReloc then
          kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  pure {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    header4Override := some (t.header.getD 4 taskHeaderWord4Const)
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    plainWrites := plain ++ extraPlain
    barWrites := bars
    kernelRelocs := kRelocs
  }

/-- Rebuild a compiled single-task NE activation HWX (preserving `__KERN_0` if present). -/
private def rebuildNeActHwx (cm : CompiledMachineProgram) (f : DecodedTask → Except String TaskDesc) :
    Except String (ByteArray × HwxInfo) := do
  let textBytes ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target textBytes
  let some t := tasks[0]? | throw "no task in compiled HWX"
  let td ← f t
  let kernBytes? ← match cm.info.kernelSection with
    | some kSec => some <$> readSlice cm.hwx kSec.offset.toNat kSec.size.toNat
    | none => pure none
  let emitted ← emitProgram {
    target := cm.machine.target
    surfaces := cm.machine.allSurfaces
    tasks := #[td]
    kernel := kernBytes?
    scratch := none
    constants := zeroBytes textConstBytes
    ident := some "vane"
  }
  pure (emitted.hwx, emitted.info)

/-- Tamper one 16-bit word in `__KERN_0` of a compiled LUT HWX and return `(badHwx, badInfo)`. -/
private def tamperLutWord (cm : CompiledMachineProgram) (wordIdx : Nat) (newWord : UInt16) :
    Except String (ByteArray × HwxInfo) := do
  let some kSec := cm.info.kernelSection | throw "no __KERN_0 section in compiled LUT HWX"
  let off := kSec.offset.toNat + 2 * wordIdx
  let badHwx ← putU16LE cm.hwx off newWord
  let badInfo ← validateHwx badHwx
  pure (badHwx, badInfo)

/-- Assert that `validateSingleNeActHwx` rejects `(prog, hwx, info)`. -/
private def expectRejected (label : String) (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) :
    Except String Unit :=
  match validateSingleNeActHwx prog hwx info with
  | .ok () => throw s!"{label}: expected rejection, but validateSingleNeActHwx returned .ok ()"
  | .error _ => pure ()

private def all10Specs : Array (String × NeActSpec) := #[
  ("copy", .copy),
  ("relu", .relu),
  ("relu6", .lut .relu6),
  ("clip(-2.5,3.5)", .lut (.clip (-2.5) 3.5)),
  ("clip(1.0,4.0)", .lut (.clip 1.0 4.0)),
  ("clip(-3.0,-0.5)", .lut (.clip (-3.0) (-0.5))),
  ("clip(1.5,1.5)", .lut (.clip 1.5 1.5)),
  ("abs", .lut .abs),
  ("sign", .lut .sign),
  ("threshold(-1.5)", .lut (.threshold (-1.5))),
  ("threshold(0.0)", .lut (.threshold 0.0)),
  ("threshold(2.0)", .lut (.threshold 2.0)),
  ("thresholdedRelu(-0.5)", .lut (.thresholdedRelu (-0.5))),
  ("thresholdedRelu(1.0)", .lut (.thresholdedRelu 1.0)),
  ("clampMax(-2.0)", .lut (.clampMax (-2.0))),
  ("clampMax(0.5)", .lut (.clampMax 0.5)),
  ("clampMin(-1.0)", .lut (.clampMin (-1.0))),
  ("clampMin(3.0)", .lut (.clampMin 3.0))
]

def runV2BackendNeActTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: all 10 ops (18 parameter variants) × H16 & H17 × diverse shapes (edge palette incl. ±0/subnormals/±Inf/±NaN)
  tasks := tasks.push (fun () => checkOk "v2-neact positive: all 10 ops x H16 & H17 x diverse shapes match neActAneSem byte-for-byte" (do
    let shapes : Array TensorDims := #[
      { c := 1, h := 1, w := 1 },
      { c := 7, h := 13, w := 19 },
      { c := 16, h := 16, w := 256 }
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (tag, spec) in all10Specs do
        for d in shapes do
          let prog := mkNeActAne tgt spec d
          checks := checks.push fun () =>
            checkNeActEndToEnd s!"{tgt.name}/{tag}/{d.c}x{d.h}x{d.w}" prog 3
    runChecks parallel checks
  ))

  -- 2. Positive: large tiling regimes (partial TH, shPref=1, shPref=2), explicit staged NeActTilePlan hint (shPref=3, direct=false), StripMode.fixed & auto
  tasks := tasks.push (fun () => checkOk "v2-neact positive: partial TH, shPref=1/2, staged shPref=3/direct=false, StripMode.fixed & auto" (do
    let mut checks : Array (Unit → Except String Unit) := #[]

    -- 2a. Large tiling regimes on both H16 & H17:
    --     4000x8x128 (partial TH), 10000x3x129 (shPref=1), 20000x2x96 (shPref=2)
    let largeCases : Array (String × TensorDims × NeActSpec × Nat × Bool) := #[
      ("partial-TH", { c := 4000, h := 8, w := 128 }, .relu, 0, true),
      ("shPref=1",   { c := 10000, h := 3, w := 129 }, .lut .relu6, 1, false),
      ("shPref=2",   { c := 20000, h := 2, w := 96 }, .lut .abs, 2, false)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (tag, d, spec, wantShPref, wantPartialTh) in largeCases do
        checks := checks.push fun () => do
          let prog := mkNeActAne tgt spec d
          let (_, cm) ← compileAneProgram prog .off true
          if cm.verifySummary.total != 1 then
            throw s!"{tgt.name}/{tag}: expected total=1, got {cm.verifySummary.total}"
          match cm.machine.tasks[0]? with
          | some mt =>
            match mt.tilePlan with
            | .neAct ap _ =>
              if ap.tiling.shPref != wantShPref then
                throw s!"{tgt.name}/{tag}: expected shPref={wantShPref}, got {ap.tiling.shPref}"
              if wantPartialTh && !(ap.tiling.tileHeight < d.h) then
                throw s!"{tgt.name}/{tag}: expected partial TH < {d.h}, got {ap.tiling.tileHeight}"
            | _ => throw s!"{tgt.name}/{tag}: missing neAct tilePlan"
          | none => throw s!"{tgt.name}/{tag}: missing task 0"
          validateSingleNeActHwx prog cm.hwx cm.info

    -- 2b. Explicit staged NeActTilePlan hint (`shPref=3, direct=false`)
    let stagedDims : TensorDims := { c := 4, h := 4, w := 40 }
    let stagedHint : NeActTilePlan := { logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := 2 }
    let stagedOverride : NeActTiling := { logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := 2 }
    for tgt in #[Target.h16, Target.h17] do
      for (tag, spec) in #[("copy", NeActSpec.copy), ("relu", NeActSpec.relu), ("sign", NeActSpec.lut .sign)] do
        checks := checks.push fun () => do
          -- Compile via compileAneProgram carrying the explicit NeActTilePlan hint
          let prog := mkNeActAne tgt spec stagedDims (some stagedHint)
          checkNeActEndToEnd s!"{tgt.name}/{tag}/staged-hint" prog 11
          -- Also compile with explicit staged tiling override (`shPref=3, direct=false`) so staged
          -- result L2 registers (`regResChanStride..regResRowBytesB`) are exercised end-to-end
          let compiled ← compileNeAct tgt spec stagedDims.c stagedDims.h stagedDims.w (some stagedOverride)
          if compiled.direct != false then
            throw s!"{tgt.name}/{tag}/staged-direct: expected direct=false for shPref=3, W=40"
          validateSingleNeActHwx prog compiled.hwx compiled.info
          if h : SingleNeActAneProgram prog then
            let x := mkU16Tensor (neActAneDims prog h) 17
            let inBytes := bytesOfSurface (surfaceOf (neActAneDims prog h) x)
            let outBytesArr ← Machine.runBytes compiled.hwx #[inBytes]
            let want := expectedNeActBytes prog h x
            if outBytesArr[0]! != want then
              throw s!"{tgt.name}/{tag}/staged-direct: Machine.runBytes output mismatch"
          else
            throw s!"{tgt.name}/{tag}/staged-direct: expected SingleNeActAneProgram"

    -- 2c. StripMode.auto & StripMode.fixed (single-strip validated + multi-strip passthrough)
    let fixedDims : TensorDims := { c := 4, h := 4, w := 9 }
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push fun () => do
        let prog := mkNeActAne tgt (.lut .relu6) fixedDims
        checkNeActEndToEnd s!"{tgt.name}/relu6/auto" prog 5 .auto
        checkNeActEndToEnd s!"{tgt.name}/relu6/fixed-single" prog 7 (.fixed 4)
        let (_, multiCm) ← compileAneProgram prog (.fixed 2) true
        if multiCm.verifySummary.total != 2 then
          throw s!"{tgt.name}/relu6/fixed-multi: expected 2 tasks for fixed hOut=2 on H=4, got {multiCm.verifySummary.total}"

    runChecks parallel checks
  ))

  -- 3. Positive: Exhaustive 65,536-pattern fp16 bit check across ALL 10 ops!
  tasks := tasks.push (fun () => checkOk "v2-neact positive: exhaustive 65,536 fp16 bit-pattern check across all 10 ops" (do
    let d : TensorDims := { c := 1, h := 256, w := 256 }
    let allWords : Tensor UInt16 d := fun _ r col => (r.val * 256 + col.val).toUInt16
    let inBytes := bytesOfSurface (surfaceOf d allWords)
    let ops10 : Array (String × NeActSpec) := #[
      ("copy", .copy),
      ("relu", .relu),
      ("relu6", .lut .relu6),
      ("clip", .lut (.clip (-1.5) 2.5)),
      ("abs", .lut .abs),
      ("sign", .lut .sign),
      ("threshold", .lut (.threshold 0.5)),
      ("thresholdedRelu", .lut (.thresholdedRelu 1.0)),
      ("clampMax", .lut (.clampMax (-0.25))),
      ("clampMin", .lut (.clampMin 1.25))
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for (tag, spec) in ops10 do
      checks := checks.push fun () => do
        let prog := mkNeActAne .h17 spec d
        let (_, cm) ← compileAneProgram prog .off true
        if cm.verifySummary.total != 1 then
          throw s!"exhaustive/{tag}: expected total=1, got {cm.verifySummary.total}"
        if h : SingleNeActAneProgram prog then
          if neActAneDims prog h != d then
            throw s!"exhaustive/{tag}: unexpected dims {repr (neActAneDims prog h)}"
          let allWords' : Tensor UInt16 (neActAneDims prog h) :=
            fun _ r col => (r.val * 256 + col.val).toUInt16
          let outBytesArr ← Machine.runBytes cm.hwx #[inBytes]
          if outBytesArr.size != 1 then
            throw s!"exhaustive/{tag}: expected 1 output surface"
          let want := expectedNeActBytes prog h allWords'
          if outBytesArr[0]! != want then
            throw s!"exhaustive/{tag}: bit mismatch across 65,536 fp16 patterns"
        else
          throw s!"exhaustive/{tag}: expected SingleNeActAneProgram"
    runChecks parallel checks
  ))

  -- 4. Positive: General smooth/shifted LUTs (`silu`, `leaky_relu`, `hard_sigmoid`, `rsqrt(1e-3)`) & multi-node graph passthrough
  tasks := tasks.push (fun () => checkOk "v2-neact positive: general smooth & shifted LUTs (silu, leaky_relu, hard_sigmoid, rsqrt(1e-3)) match neActAneSem byte-for-byte & multi-node passthrough" (do
    let d : TensorDims := { c := 3, h := 4, w := 5 }
    for (tag, spec) in #[("silu", NeActSpec.lut .silu), ("leaky_relu", NeActSpec.lut (.leakyRelu 0.01)),
                          ("hard_sigmoid", NeActSpec.lut (.hardSigmoid 0.2 0.5)),
                          ("rsqrt_shifted", NeActSpec.lut (.rsqrt 1e-3))] do
      let prog := mkNeActAne .h17 spec d
      checkNeActEndToEnd s!"general/{tag}" prog 7
    -- Unsupported mode word in __KERN_0 is rejected by Machine.runNeAct & Machine.runBytes
    let siluProg := mkNeActAne .h17 (.lut .silu) d
    let (_, siluCm) ← compileAneProgram siluProg .off true
    let (badModeHwx, badModeInfo) ← tamperLutWord siluCm 42 0x001f
    let inBytes := bytesOfSurface (surfaceOf d (mkU16Tensor d 1))
    match Machine.runNeAct badModeHwx badModeInfo #[surfaceOf d (mkU16Tensor d 1)] with
    | .ok _ => throw "badMode: expected Machine.runNeAct to reject unsupported LUT mode"
    | .error msg =>
      if (msg.splitOn "unsupported").length <= 1 then
        throw s!"badMode: expected 'unsupported' error from Machine.runNeAct, got '{msg}'"
    match Machine.runBytes badModeHwx #[inBytes] with
    | .ok _ => throw "badMode: expected Machine.runBytes to reject unsupported LUT mode"
    | .error msg =>
      if (msg.splitOn "unsupported").length <= 1 then
        throw s!"badMode: expected 'unsupported' error from Machine.runBytes, got '{msg}'"
    -- Multi-node NE activation graph passes through validator as no-op
    let ty : TensorType := { shape := #[1, 2, 2, 4], dtype := .fp16 }
    let multiProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .abs)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    let (_, multiCm) ← compileAneProgram multiProg .off true
    if SingleNeActAneProgram multiProg then
      throw "multi-node NE act graph must not satisfy SingleNeActAneProgram"
    validateSingleNeActHwx multiProg multiCm.hwx multiCm.info
  ))

  -- 5. Negative tamper tests: validateSingleNeActHwx rejects EVERY corruption class
  tasks := tasks.push (fun () => checkOk "v2-neact negative: validateSingleNeActHwx rejects all tampered HWX & LUT paths" (do
    let d : TensorDims := { c := 3, h := 4, w := 5 }
    let copyProg := mkNeActAne .h17 .copy d
    let (_, copyCm) ← compileAneProgram copyProg .off true
    let reluProg := mkNeActAne .h17 .relu d
    let (_, reluCm) ← compileAneProgram reluProg .off true
    let lutProg := mkNeActAne .h17 (.lut .relu6) d
    let (_, lutCm) ← compileAneProgram lutProg .off true

    -- 5a. Wrong neOp (`relu` bit flipped on copy and relu; `lut` bit flipped; `relu=1 && lut=1`; `noShift=0`)
    let copyOpOff ← findRegFileOffset copyCm.hwx copyCm.info regNeOp
    let wRelu ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 1), ("lut", 0)]
    let wCopy ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 0)]
    let wLut ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 1)]
    let wBoth ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 1), ("lut", 1)]
    let wShift ← encodeWord neActOpLayout #[("noShift", 0), ("relu", 0), ("lut", 1)]
    let badCopyToRelu ← putU32LE copyCm.hwx copyOpOff wRelu
    expectRejected "tampered neOp (copy -> relu)" copyProg badCopyToRelu (← validateHwx badCopyToRelu)
    let badCopyToLut ← putU32LE copyCm.hwx copyOpOff wLut
    expectRejected "tampered neOp (copy -> lut)" copyProg badCopyToLut (← validateHwx badCopyToLut)
    let reluOpOff ← findRegFileOffset reluCm.hwx reluCm.info regNeOp
    let badReluToCopy ← putU32LE reluCm.hwx reluOpOff wCopy
    expectRejected "tampered neOp (relu -> copy)" reluProg badReluToCopy (← validateHwx badReluToCopy)
    let lutOpOff ← findRegFileOffset lutCm.hwx lutCm.info regNeOp
    let badLutBoth ← putU32LE lutCm.hwx lutOpOff wBoth
    expectRejected "tampered neOp (relu=1 && lut=1)" lutProg badLutBoth (← validateHwx badLutBoth)
    let badLutShift ← putU32LE lutCm.hwx lutOpOff wShift
    expectRejected "tampered neOp (noShift=0)" lutProg badLutShift (← validateHwx badLutShift)
    let badLutToCopy ← putU32LE lutCm.hwx lutOpOff wCopy
    expectRejected "tampered neOp (lut -> copy)" lutProg badLutToCopy (← validateHwx badLutToCopy)

    -- 5b. Wrong neScale (2.0 instead of 1.0)
    let scOff ← findRegFileOffset reluCm.hwx reluCm.info regNeScale
    let badSc ← putU32LE reluCm.hwx scOff 0x4000
    expectRejected "tampered neScale (2.0)" reluProg badSc (← validateHwx badSc)

    -- 5c. Wrong dwGroups (`perGroupIn = 2`), neCommon (`kind = 1` and `wide3x3 = 1`), neTile (`ocg = 1`)
    let dwOff ← findRegFileOffset reluCm.hwx reluCm.info regDwGroups
    let badDwW ← encodeWord dwGroupsLayout #[("perGroupIn", 2)]
    let badDw ← putU32LE reluCm.hwx dwOff badDwW
    expectRejected "tampered dwGroups (perGroupIn=2)" reluProg badDw (← validateHwx badDw)

    let ncOff ← findRegFileOffset reluCm.hwx reluCm.info regNeCommon
    let origNc ← readU32LE reluCm.hwx ncOff
    let badNcKind ← putU32LE reluCm.hwx ncOff (origNc ||| 1)
    expectRejected "tampered neCommon (kind=1)" reluProg badNcKind (← validateHwx badNcKind)
    let badNcWide ← putU32LE reluCm.hwx ncOff (origNc ||| ((1 : UInt32) <<< 27))
    expectRejected "tampered neCommon (wide3x3=1)" reluProg badNcWide (← validateHwx badNcWide)

    let ntOff ← findRegFileOffset reluCm.hwx reluCm.info regNeTile
    let origNt ← readU32LE reluCm.hwx ntOff
    let badNt ← putU32LE reluCm.hwx ntOff (origNt ||| 1)
    expectRejected "tampered neTile (ocg=1)" reluProg badNt (← validateHwx badNt)

    -- 5d. Wrong dims (`Win`) & wrong DMA strides/base/span
    let winOff ← findRegFileOffset reluCm.hwx reluCm.info regWin
    let badWin ← putU32LE reluCm.hwx winOff 4
    expectRejected "tampered Win dimension" reluProg badWin (← validateHwx badWin)

    let rowOff ← findRegFileOffset reluCm.hwx reluCm.info regSrc1DmaRowStride
    let badRow ← putU32LE reluCm.hwx rowOff 128
    expectRejected "tampered src1DmaRowStride" reluProg badRow (← validateHwx badRow)

    let planeOff ← findRegFileOffset reluCm.hwx reluCm.info regSrc1DmaPlaneStride
    let badPlane ← putU32LE reluCm.hwx planeOff (surfPlane d + 64).toUInt32
    expectRejected "tampered src1DmaPlaneStride" reluProg badPlane (← validateHwx badPlane)

    let baseOff ← findRegFileOffset reluCm.hwx reluCm.info regSrc1BaseLo
    let badBaseHwx ← putU32LE reluCm.hwx baseOff 64
    let badBaseInfo0 ← validateHwx badBaseHwx
    let badBaseInfo : HwxInfo := {
      badBaseInfo0 with
      surfaces := badBaseInfo0.surfaces.map fun s =>
        if s.direction == .input then
          { s with span := s.span + 64, sect := { s.sect with size := s.sect.size + 64 } }
        else s
    }
    expectRejected "non-zero src1 DMA base" reluProg badBaseHwx badBaseInfo

    let badSpanInfo : HwxInfo := {
      reluCm.info with
      surfaces := reluCm.info.surfaces.map fun s =>
        if s.direction == .input then
          { s with span := s.span + 64, sect := { s.sect with size := s.sect.size + 64 } }
        else s
    }
    expectRejected "wrong input surface span" reluProg reluCm.hwx badSpanInfo

    -- 5e. Missing register (`regNeOp` stripped), extra unknown register (`regPeOp`, `regScalarBias`), enabled src2Cfg
    let (missHwx, missInfo) ← rebuildNeActHwx reluCm fun t => do
      let td ← rebuildNeActTaskDesc t 1
      pure { td with plainWrites := td.plainWrites.filter (·.byteAddr != regNeOp) }
    expectRejected "missing regNeOp" reluProg missHwx missInfo

    let (extraHwx, extraInfo) ← rebuildNeActHwx reluCm fun t =>
      rebuildNeActTaskDesc t 1 #[{ byteAddr := regPeOp, value := peOpAbsValue }]
    expectRejected "extra unknown register (regPeOp)" reluProg extraHwx extraInfo

    let (extraShiftHwx, extraShiftInfo) ← rebuildNeActHwx lutCm fun t =>
      rebuildNeActTaskDesc t 1 #[{ byteAddr := regScalarBias, value := 0x3c00 }]
    expectRejected "extra register (regScalarBias) on LUT task" lutProg extraShiftHwx extraShiftInfo

    let (badSrc2Hwx, badSrc2Info) ← rebuildNeActHwx reluCm fun t => do
      let td ← rebuildNeActTaskDesc t 1
      let pw := td.plainWrites.filter (·.byteAddr != regSrc2Cfg)
      pure { td with plainWrites := pw.push { byteAddr := regSrc2Cfg, value := src2CfgEnabledValue } }
    expectRejected "enabled second source on NE act task" reluProg badSrc2Hwx badSrc2Info

    -- 5f. Two tasks in HWX & duplicated register write
    let textBytes ← readSlice reluCm.hwx reluCm.info.textSection.offset.toNat reluCm.info.textSection.size.toNat
    let decTasks ← decodeTaskStream reluCm.info.target textBytes
    let some t0 := decTasks[0]? | throw "missing task 0"
    let td0 ← rebuildNeActTaskDesc t0 2
    let td1 : TaskDesc := { td0 with taskId := 1, isFirst := false, isLast := true }
    let twoEmit ← emitProgram {
      target := reluCm.machine.target
      surfaces := reluCm.machine.allSurfaces
      tasks := #[td0, td1]
      kernel := none
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectRejected "two tasks in single-NE-act HWX" reluProg twoEmit.hwx twoEmit.info

    let dupTargetOff ← findRegFileOffset reluCm.hwx reluCm.info regKernelStage
    let dupHdrOff := dupTargetOff - 4
    let oldHdr ← readU32LE reluCm.hwx dupHdrOff
    let dupHdr : UInt32 := (oldHdr &&& 0xffff0000) ||| (regWin / 4).toUInt32
    let dupHwx ← putU32LE reluCm.hwx dupHdrOff dupHdr
    let dupInfo ← validateHwx dupHwx
    match validateSingleNeActHwx reluProg dupHwx dupInfo with
    | .ok () => throw "duplicated register write: expected rejection"
    | .error msg =>
      if (msg.splitOn "duplicate register write").length <= 1 then
        throw s!"duplicated register write: unexpected error '{msg}'"

    -- 5g. Wrong neCfg, lutCfg (`enable=0`, `on20=0`, `task=1`), lutSize (`64`)
    let neCfgOff ← findRegFileOffset lutCm.hwx lutCm.info regNeCfg
    let badNeCfg ← putU32LE lutCm.hwx neCfgOff 0x00000082
    expectRejected "tampered neCfg" lutProg badNeCfg (← validateHwx badNeCfg)

    let lutCfgOff ← findRegFileOffset lutCm.hwx lutCm.info regLutCfg
    let badLutCfgEn ← encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", 0)]
    let badLutCfgOn ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 0), ("task", 0)]
    let badLutCfgTk ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 1)]
    let hEn ← putU32LE lutCm.hwx lutCfgOff badLutCfgEn
    expectRejected "tampered lutCfg (enable=0)" lutProg hEn (← validateHwx hEn)
    let hOn ← putU32LE lutCm.hwx lutCfgOff badLutCfgOn
    expectRejected "tampered lutCfg (on20=0)" lutProg hOn (← validateHwx hOn)
    let hTk ← putU32LE lutCm.hwx lutCfgOff badLutCfgTk
    expectRejected "tampered lutCfg (task=1)" lutProg hTk (← validateHwx hTk)

    let lutSzOff ← findRegFileOffset lutCm.hwx lutCm.info regLutSize
    let badLutSz ← putU32LE lutCm.hwx lutSzOff 64
    expectRejected "tampered lutSize (64)" lutProg badLutSz (← validateHwx badLutSz)

    -- 5h. Missing LUT Mach-O relocation, bad LUT BAR slot (points to input surface 6), unaligned LUT offset
    let noRelocInfo : HwxInfo := { lutCm.info with relocPatchOffsets := #[] }
    expectRejected "missing LUT Mach-O relocation" lutProg lutCm.hwx noRelocInfo

    let lutBaseOff ← findRegFileOffset lutCm.hwx lutCm.info regLutBaseLo
    let lutBarHdrOff := lutBaseOff - 4
    let origLutHdr ← readU32LE lutCm.hwx lutBarHdrOff
    let badBarHdr : UInt32 :=
      (origLutHdr &&& ~~~((0x3f : UInt32) <<< 23)) ||| (barSlotFirstSurface.toUInt32 <<< 23)
    let badBarHwx ← putU32LE lutCm.hwx lutBarHdrOff badBarHdr
    expectRejected "bad LUT BAR slot (surface instead of __KERN_0)" lutProg badBarHwx lutCm.info

    let badLutOffHwx ← putU32LE lutCm.hwx lutBaseOff 32
    expectRejected "unaligned LUT base offset (32)" lutProg badLutOffHwx (← validateHwx badLutOffHwx)

    -- 5i. Tampered __KERN_0 LUT words: lo, hi, outLo, outHi, f0, y[i], ls, li, rs, ri, k, mode, reserved
    let lutWordTampers : Array (String × Nat × UInt16) := #[
      ("lo (word 0)",          0,  0x3c00),
      ("hi (word 1)",          1,  0x4800),
      ("outLo (word 2)",       2,  0x3c00),
      ("outHi (word 3)",       3,  0x4800),
      ("f0 (word 4)",          4,  0x3c00),
      ("y[13] (word 17)",      17, 0x3c00),
      ("ls (word 37)",         37, 0xbc00),
      ("li (word 38)",         38, 0x3c00),
      ("rs (word 39)",         39, 0x0000),
      ("ri (word 40)",         40, 0x3c00),
      ("k (word 41)",          41, 0x0001),
      ("mode (word 42)",       42, 0x0021),
      ("reserved (word 50)",   50, 0x0001)
    ]
    for (tag, wi, val) in lutWordTampers do
      let (badHwx, badInfo) ← tamperLutWord lutCm wi val
      expectRejected s!"tampered __KERN_0 LUT {tag}" lutProg badHwx badInfo

    -- 5j. Wrong op match (`relu6` HWX validated against `abs` prog)
    let absProg := mkNeActAne .h17 (.lut .abs) d
    expectRejected "op mismatch (relu6 HWX against abs prog)" absProg lutCm.hwx lutCm.info

    pure ()
  ))

  runTasks parallel tasks

end V2BackendNeActTests
