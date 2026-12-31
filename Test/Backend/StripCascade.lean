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

/-- Build a 6-layer camera-denoise-shaped CNN (`3 -> 32 -> 32 -> 32 -> 32 -> 32 -> 3`,
    five 3x3 stride-1 conv+ReLU layers followed by a 1x1 projection) for spatial H-strip tests. -/
private def mkDenoiseGraphSpec (target : Target) (h w : Nat) (stripMode : Vane.Graph.StripMode) :
    Vane.Graph.GraphSpec := {
  target := target
  defaultPlacement := .auto
  stripMode := stripMode
  inputs := #[{ name := "x", shape := { c := 3, h := h, w := w } }]
  nodes := #[
    { id := "c0", inputs := #["x"],  op := .conv3x3 .dense 3 32 1 .same (mkTestW3x3 3 32 false) (some (mkTestBias 32)) .relu },
    { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 32 32 1 .same (mkTestW3x3 32 32 false) (some (mkTestBias 32)) .relu },
    { id := "c2", inputs := #["c1"], op := .conv3x3 .dense 32 32 1 .same (mkTestW3x3 32 32 false) (some (mkTestBias 32)) .relu },
    { id := "c3", inputs := #["c2"], op := .conv3x3 .dense 32 32 1 .same (mkTestW3x3 32 32 false) (some (mkTestBias 32)) .relu },
    { id := "c4", inputs := #["c3"], op := .conv3x3 .dense 32 32 1 .same (mkTestW3x3 32 32 false) (some (mkTestBias 32)) .relu },
    { id := "c5", inputs := #["c4"], op := .conv1x1 32 3 (mkTestW1x1 32 3 7) (some (mkTestBias 3)) .none }
  ]
}

private def mkTestW2x2 (cin cout seed : Nat) : ByteArray :=
  u16ArrayToBytes (Array.ofFn (n := cout * cin * 4) fun i =>
    if (i.val + seed) % 3 == 0 then 0x3400 else 0x3800)

private def mkTestWPhase1x1 (cin cout seed : Nat) : ByteArray :=
  u16ArrayToBytes (Array.ofFn (n := cout * 4 * cin) fun i =>
    if (i.val + seed) % 3 == 0 then 0x3400 else 0x3800)

/-- Append one FSR 4.0.3 residual block (`conv3x3 -> conv1x1 -> conv1x1 -> pe_add(in, proj)`). -/
private def pushResBlock (nodes : Array Vane.Graph.GraphNode) (pfx inp : String) (c seed : Nat) :
    Array Vane.Graph.GraphNode × String :=
  let n0 := s!"{pfx}_c3"
  let n1 := s!"{pfx}_c1a"
  let n2 := s!"{pfx}_c1b"
  let n3 := s!"{pfx}_add"
  let out := nodes
    |>.push { id := n0, inputs := #[inp], op := .conv3x3 .dense c c 1 .same (mkTestW3x3 c c false) (some (mkTestBias c)) .relu }
    |>.push { id := n1, inputs := #[n0],  op := .conv1x1 c c (mkTestW1x1 c c seed) (some (mkTestBias c)) .relu }
    |>.push { id := n2, inputs := #[n1],  op := .conv1x1 c c (mkTestW1x1 c c (seed + 1)) (some (mkTestBias c)) .none }
    |>.push { id := n3, inputs := #[n2, inp], op := .pe2 .add false }
  (out, n3)

public def runStripCascadeTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: all 4 asymmetric vertical 3x3 strip padding modes (dense + depthwise, H16 + H17)
  tasks := tasks.push (fun () => checkOk "m5a: PadMode.strip (full/top/mid/bot) single-task conv3x3 on H16 & H17 passes verifier" (do
    let stripCases : Array (Nat × Nat × Nat × Nat) := #[
      (8, 1, 1, 8), -- full frame
      (9, 1, 0, 8), -- top strip
      (10, 0, 0, 8), -- middle strip
      (9, 0, 1, 8)  -- bottom strip
    ]
    let mut subChecks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for mode in #[Conv3x3Mode.dense, Conv3x3Mode.depthwise] do
        for (hIn, pt, pb, expHo) in stripCases do
          subChecks := subChecks.push fun () => do
            let sh : ConvSpec := {
              kernelSize := 3, mode := mode, h := hIn, w := 32, cin := 16, cout := 16,
              stride := 1, pad := .strip pt pb
            }
            if sh.outH != expHo || sh.outW != 32 || sh.padTop != pt || sh.padLeft != 1 then
              throw s!"strip({pt},{pb}) geometry mismatch: out=({sh.outH}x{sh.outW}), pad=({sh.padTop},{sh.padLeft})"
            let w := mkTestW3x3 16 16 (mode == .depthwise)
            let c ← compileConv tgt sh w none true
            let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
            if s.neConv != 1 then
              throw s!"expected 1 verified conv task, got {s.neConv}"
    runChecks parallel subChecks
  ))

  -- 2. Positive: 6-layer camera-denoise CNN (VGA 240x320) on H16 & H17 with stripMode = .auto -> 0 B scratch & shared __KERN_0
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5a: {tgt.name} 6-layer denoise VGA (240x320) auto-strip achieves 0B scratch & shared __KERN_0" (do
      let unstrippedTask :=
        let f := fun () => Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 240 320 .off)
        if parallel then Task.spawn (prio := .default) f else Task.pure (f ())
      let stripped ← Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 240 320 .auto)
      let _ ← verifyCompiledGraph stripped stripped.taskCount
      if stripped.stripCount <= 1 || stripped.stripHeight == 0 then
        throw s!"expected stripped VGA denoise CNN (stripCount={stripped.stripCount}, stripHeight={stripped.stripHeight})"
      if stripped.taskCount != stripped.stripCount * 6 then
        throw s!"taskCount {stripped.taskCount} != stripCount({stripped.stripCount}) * 6"
      if stripped.scratchBytes != 0 then
        throw s!"expected 0 B DRAM scratch for stripped VGA denoise CNN, got {stripped.scratchBytes}B"
      let unstripped ← unstrippedTask.get
      if unstripped.scratchBytes == 0 then
        throw "expected unstripped VGA denoise CNN to spill to DRAM scratch"
      if stripped.kernelBytes != unstripped.kernelBytes then
        throw s!"expected shared __KERN_0 size {unstripped.kernelBytes}B, got {stripped.kernelBytes}B (no Sx duplication)"
      pure ()
    ))

  -- 3. Positive: 6-layer camera-denoise CNN (1080p 540x960) on H16 & H17 with stripMode = .auto -> <= 2 MiB scratch & shared __KERN_0
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5a: {tgt.name} 6-layer denoise 1080p (540x960) auto-strip <= 2 MiB scratch & shared __KERN_0" (do
      let singleTask :=
        let f := fun () => Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 16 960 .off)
        if parallel then Task.spawn (prio := .default) f else Task.pure (f ())
      let stripped ← Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 540 960 .auto)
      let _ ← verifyCompiledGraph stripped stripped.taskCount
      if stripped.stripCount <= 1 || stripped.taskCount > 255 then
        throw s!"expected stripped 1080p with 2..255 tasks, got strips={stripped.stripCount}, tasks={stripped.taskCount}"
      if stripped.scratchBytes > 2 * 1024 * 1024 then
        throw s!"expected 1080p stripped scratch <= 2 MiB, got {stripped.scratchBytes}B"
      let singleStrip ← singleTask.get
      if stripped.kernelBytes != singleStrip.kernelBytes then
        throw s!"expected shared __KERN_0 size {singleStrip.kernelBytes}B, got {stripped.kernelBytes}B"
      pure ()
    ))

  -- 4. Positive: uneven remainder strip (H % h_out != 0) + mixed NE/LUT/PE input-skip + single-strip edge case
  let unevenStripped ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 8
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkTestW3x3 8 8 false) none .relu },
        { id := "l0", inputs := #["c0"], op := .lut (.lut .silu) },
        { id := "p0", inputs := #["l0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "res", inputs := #["p0", "x"], op := .pe2 .add false }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"unevenStripped setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m5a: uneven remainder strip (H=25, h_out=8 -> 4 strips) mixed conv3x3/lut/pe+input-skip passes S1-S5 & shares __KERN_0" (do
    let single ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 25
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkTestW3x3 8 8 false) none .relu },
        { id := "l0", inputs := #["c0"], op := .lut (.lut .silu) },
        { id := "p0", inputs := #["l0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "res", inputs := #["p0", "x"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph single 4
    if single.stripCount != 1 || single.stripHeight != 25 then
      throw s!"expected single-strip edge case stripCount=1 stripHeight=25, got count={single.stripCount} h={single.stripHeight}"
    -- [N1] Oversized fixed strip height (> H_full) clamps reported stripHeight to H_full
    let clamped ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 100
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkTestW3x3 8 8 false) none .relu }
      ]
    }
    let _ ← verifyCompiledGraph clamped 1
    if clamped.stripCount != 1 || clamped.stripHeight != 25 then
      throw s!"expected clamped stripCount=1 stripHeight=25 for fixed 100 on H=25, got count={clamped.stripCount} h={clamped.stripHeight}"
    let _ ← verifyCompiledGraph unevenStripped 16
    if unevenStripped.stripCount != 4 || unevenStripped.stripHeight != 8 then
      throw s!"expected 4 strips of height 8, got strips={unevenStripped.stripCount}, h={unevenStripped.stripHeight}"
    if unevenStripped.kernelBytes != single.kernelBytes then
      throw s!"expected shared __KERN_0 (conv+lut) {single.kernelBytes}B, got {unevenStripped.kernelBytes}B"
    -- Final remainder strip (strip 3, task 15) must have output height 1 (25 - 3*8)
    if unevenStripped.nodes[15]!.outDims.h != 1 then
      throw s!"expected remainder strip height 1, got {unevenStripped.nodes[15]!.outDims.h}"
    pure ()
  ))

  -- 5. Negative tamper: illegal strip padding pb = 2 (Hin=5, pt=0, Hout=5) rejected by verifier
  let baseStripPadConv ← match compileConv .h17 {
      kernelSize := 3, mode := .dense, h := 5, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 1 1
    } (mkTestW3x3 4 4 false) none false with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseStripPadConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a neg: illegal strip padding pt=3 >= kh=3 (Hin=5, pt=3, Hout=5) rejected by verifier" (do
    let fCfg ← findTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regConvCfg
    let origCfg ← readU32LE baseStripPadConv.hwx fCfg
    -- Set pt bits [27:22] from 1 to 3 (>= kh=3) while keeping Hin=5, Hout=5
    let badCfg := (origCfg &&& (~~~((0x3f : UInt32) <<< 22))) ||| ((3 : UInt32) <<< 22)
    tamperTaskReg baseStripPadConv.hwx baseStripPadConv.info 0 regConvCfg badCfg
  ) "3x3 spatial geometry mismatch")

  -- 6. Negative tamper: illegal strip padding pb < 0 (Hin=5, pt=1, Hout=3) rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5a neg: illegal strip padding pb<0 (Hin=5, pt=1, Hout=3) rejected by verifier" (do
    let fHo ← findTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regHout
    let fTh ← findTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regTH
    let h1 ← putU32LE baseStripPadConv.hwx fHo 3
    let h2 ← putU32LE h1 fTh 3
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "3x3 spatial geometry mismatch")

  -- 7. Negative tamper: surface DMA row offset causing inter-channel plane bleed rejected by verifier
  let base2StripConv ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 4, h := 16, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 4 4 (mkTestW1x1 4 4 1) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"base2StripConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a neg: sub-height surface DMA offset causing plane bleed rejected by verifier" (do
    -- Surface is C=4, H_full=16, W=32 -> rowStride=64, span=4096.
    -- Task 0 reads h=4 rows; shrink planeStride to 4*64=256 and set src1BaseLo=64:
    -- baseOff + extent = 64 + 3*256 + 256 = 1088 <= 4096 (fits in surface capacity),
    -- yet baseOff + h*rowStride = 64 + 256 = 320 > 256 = planeStride (inter-channel plane bleed!).
    let fBase ← findTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regSrc1BaseLo
    let fPlane ← findTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regSrc1DmaPlaneStride
    let h1 ← putU32LE base2StripConv.hwx fPlane (4 * 64)
    let h2 ← putU32LE h1 fBase 64
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "plane bleed")

  -- 8. Negative tamper: non-last strip setting 0x5500 kernelStage isLast=1 rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5a neg: non-last strip output-surface write setting 0x5500 isLast=1 rejected by verifier" (do
    let fKs ← findTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regKernelStage
    let origKs ← readU32LE base2StripConv.hwx fKs
    tamperTaskReg base2StripConv.hwx base2StripConv.info 0 regKernelStage (origKs ||| ((1 : UInt32) <<< 7))
  ) "kernelStage isLast=1 != expected 0")

  -- 9. Negative tamper: non-last strip emitting 0x5900 output stage on multi-strip output-surface write rejected
  tasks := tasks.push (fun () => checkErr "m5a neg: non-last strip output-surface write emitting 0x5900 output stage rejected by verifier" (do
    let textBytes ← readSlice base2StripConv.hwx base2StripConv.info.textSection.offset.toNat base2StripConv.info.textSection.size.toNat
    let decoded ← decodeTaskStream .h17 textBytes
    let t0 := decoded[0]!
    let t1 := decoded[1]!
    let rebuildTask := fun (t : DecodedTask) (extraPlain : Array RegWrite) => do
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
          if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot && t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
            let bIdx := bars.size
            bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
            if w.byteAddr == regKernelBaseLo then
              kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
            i := i + 2
          else
            bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
            i := i + 1
      pure ({
        taskId := t.taskIndex
        logNE := 0
        eneOverride := some ene.toNat
        isFirst := t.taskIndex == 0
        isLast := t.taskIndex == 1
        liveL2Mask := t.header[7]!
        plainWrites := plain ++ extraPlain
        barWrites := bars
        kernelRelocs := kRelocs
      } : TaskDesc)
    let badOutStage : Array RegWrite := #[
      { byteAddr := regOut0, value := out0Value },
      { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := (out2FormValue <<< 24) },
      { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value },
      { byteAddr := regOut5, value := out5Value }
    ]
    let kSec := base2StripConv.info.kernelSection.get!
    let kBytes ← readSlice base2StripConv.hwx kSec.offset.toNat kSec.size.toNat
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input 4 16 32
    let outSurf ← makeFp16Surface .h17 "y" "output_c0" .output 4 16 32
    let td0 ← rebuildTask t0 badOutStage
    let td1 ← rebuildTask t1 #[]
    let em ← emitProgram {
      target := .h17
      surfaces := #[inSurf, outSurf]
      tasks := #[td0, td1]
      kernel := some kBytes
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "non-last task must omit out0")

  -- 10. Negative compiler checks: over-limit (>255 tasks) and ineligible graphs (stride-2, skip-halo mismatch, broadcast pe2)
  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height exceeding 255 kernel-bearing tasks rejected" (do
    let _ ← Vane.Graph.compileGraph (mkDenoiseGraphSpec .h17 64 32 (.fixed 1))
    pure ()
  ) "exceeding limit 255")

  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height on stride-2 conv3x3 graph rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 8, h := 16, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 2 .same (mkTestW3x3 8 8 false) none .none }
      ]
    }
    pure ()
  ) "requires stride=1 and pad=same")

  tasks := tasks.push (fun () => checkOk "m5a: fixed strip height on skip-halo internal L2-crop residual graph (C=8, H=16, W=16) succeeds with 0B scratch" (do
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 8, h := 16, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkTestW3x3 8 8 false) none .relu },
        { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 8 8 1 .same (mkTestW3x3 8 8 false) none .relu },
        { id := "add", inputs := #["c1", "c0"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph g 12
    if g.stripCount != 4 || g.scratchBytes != 0 then
      throw s!"expected 4 strips and 0B scratch, got strips={g.stripCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m5a neg: unaligned internal skip-halo L2 row crop (C=1, H=16, W=8) rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 1, h := 16, w := 8 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 1 1 1 .same (mkTestW3x3 1 1 false) none .relu },
        { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 1 1 1 .same (mkTestW3x3 1 1 false) none .relu },
        { id := "add", inputs := #["c1", "c0"], op := .pe2 .add false }
      ]
    }
    pure ()
  ) "64B-aligned L2 row offset")

  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height on broadcast pe2 graph rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[
        { name := "x", shape := { c := 8, h := 16, w := 16 } },
        { name := "b", shape := { c := 8, h := 1, w := 1 } }
      ]
      nodes := #[
        { id := "add", inputs := #["x", "b"], op := .pe2 .add false }
      ]
    }
    pure ()
  ) "spatial strip fusion ineligible")

  -- 11. [M2] Negative unit tests for validateConvShape / validateConvSafety on illegal PadMode.strip specs
  let dummyTiling : Tiling := {
    logNE := 4, f := 4, fat := 0, ocg := 0, shPref := 0, shMax := 0, tileHeight := 1
  }
  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with stride=2 rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 2, pad := .strip 1 0 }
  ) "requires stride=1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with stride=2 rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 2, pad := .strip 1 0 } dummyTiling
  ) "requires stride=1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(2,0) rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 2 0 }
  ) "requires pt <= 1 and pb <= 1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(0,2) rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 0 2 } dummyTiling
  ) "requires pt <= 1 and pb <= 1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with h=1 (h+pt+pb=2 < 3) rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 1, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 1 0 }
  ) "requires H + pt + pb >= 3")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(0,0) with h=2 (h+pt+pb=2 < 3) rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 2, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 0 0 } dummyTiling
  ) "requires H + pt + pb >= 3")

  -- 12. [M2] Negative tamper: single-channel (C=1) sub-height surface window with baseOff + extent > cap rejected
  let baseC1StripConv ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 1, h := 16, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 1 1 (mkTestW1x1 1 1 3) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseC1StripConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: C=1 sub-height surface window baseOff pushed past remaining rows (baseOff+extent > cap) rejected" (do
    -- Surface is C=1, H_full=16, W=32 -> rowStride=64, span=cap=1024.
    -- Task 0 reads h=4 rows (extent=256); setting src1BaseLo = 13*64 = 832 gives 832 + 256 = 1088 > 1024.
    tamperTaskReg baseC1StripConv.hwx baseC1StripConv.info 0 regSrc1BaseLo (13 * 64)
  ) "exceeds")

  -- 13. Positive: all 5 scale-decomposed FSR 4.0.3 U-Net stage topologies + 3-stage middle (T09..T40) on H17
  --     auto-strip to 0 B DRAM scratch and pass full HWX verification!
  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 Stage 1 Enc (T00..T08, conv2x2 s=2 + 2 ResBlocks) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "down1", inputs := #["x"], op := .conv 2 2 .dense 16 32 2 2 .valid (mkTestW2x2 16 32 1) (some (mkTestBias 32)) .relu }
    ]
    let (nodes1, r1) := pushResBlock nodes "s1_r1" "down1" 32 3
    let (nodes2, _) := pushResBlock nodes1 "s1_r2" r1 32 7
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[{ name := "x", shape := { c := 16, h := 128, w := 512 } }]
      nodes := nodes2
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 9 || g.scratchBytes != 0 then
      throw s!"Stage 1 Enc: expected stripCount>1, 9*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 Stage 2 Enc (T09..T17, conv2x2 s=2 + 2 ResBlocks) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "down2", inputs := #["p2"], op := .conv 2 2 .dense 32 64 2 2 .valid (mkTestW2x2 32 64 2) (some (mkTestBias 64)) .relu }
    ]
    let (nodes1, r1) := pushResBlock nodes "s2_r1" "down2" 64 5
    let (nodes2, _) := pushResBlock nodes1 "s2_r2" r1 64 9
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[{ name := "p2", shape := { c := 32, h := 128, w := 512 } }]
      nodes := nodes2
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 9 || g.scratchBytes != 0 then
      throw s!"Stage 2 Enc: expected stripCount>1, 9*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 Bottleneck (T18..T30, conv2x2 s=2 + 3 ResBlocks) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "down3", inputs := #["p5"], op := .conv 2 2 .dense 64 64 2 2 .valid (mkTestW2x2 64 64 3) (some (mkTestBias 64)) .relu }
    ]
    let (nodes1, r1) := pushResBlock nodes "bn_r1" "down3" 64 11
    let (nodes2, r2) := pushResBlock nodes1 "bn_r2" r1 64 13
    let (nodes3, _) := pushResBlock nodes2 "bn_r3" r2 64 15
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[{ name := "p5", shape := { c := 64, h := 128, w := 256 } }]
      nodes := nodes3
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 13 || g.scratchBytes != 0 then
      throw s!"Bottleneck: expected stripCount>1, 13*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 Stage 2 Dec (T31..T40, 2-input phase_conv1x1 + pe_add + 2 ResBlocks) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "up2", inputs := #["p9"], op := .conv1x1 64 64 (mkTestWPhase1x1 64 64 4) (some (mkTestBias (64 * 4))) .none none 2 2 false },
      { id := "fuse2", inputs := #["p5", "up2"], op := .pe2 .add false }
    ]
    let (nodes1, r1) := pushResBlock nodes "d2_r1" "fuse2" 64 17
    let (nodes2, _) := pushResBlock nodes1 "d2_r2" r1 64 19
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[
        { name := "p9", shape := { c := 64, h := 32, w := 128 } },
        { name := "p5", shape := { c := 64, h := 64, w := 256 } }
      ]
      nodes := nodes2
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 10 || g.scratchBytes != 0 then
      throw s!"Stage 2 Dec: expected stripCount>1, 10*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 Stage 1 Dec (T41..T51, 2-input phase_conv1x1 + pe_add + 2 ResBlocks + phase_conv1x1) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "up1", inputs := #["p11"], op := .conv1x1 64 32 (mkTestWPhase1x1 64 32 6) (some (mkTestBias (32 * 4))) .none none 2 2 false },
      { id := "fuse1", inputs := #["p2", "up1"], op := .pe2 .add false }
    ]
    let (nodes1, r1) := pushResBlock nodes "d1_r1" "fuse1" 32 21
    let (nodes2, r2) := pushResBlock nodes1 "d1_r2" r1 32 23
    let nodes3 := nodes2.push {
      id := "out_up", inputs := #[r2],
      op := .conv1x1 32 16 (mkTestWPhase1x1 32 16 8) (some (mkTestBias (16 * 4))) .none none 2 2 false
    }
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[
        { name := "p11", shape := { c := 64, h := 32, w := 128 } },
        { name := "p2",  shape := { c := 32, h := 64, w := 256 } }
      ]
      nodes := nodes3
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 11 || g.scratchBytes != 0 then
      throw s!"Stage 1 Dec: expected stripCount>1, 11*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    if g.stripHeight % 2 != 0 then
      throw s!"Stage 1 Dec: expected even stripHeight for vy=2 output, got {g.stripHeight}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m5a: FSR 4.0.3 3-Stage Middle (T09..T40 fused Stage 2 Enc + Bottleneck + Stage 2 Dec) H17 auto-strip achieves 0B scratch" (do
    let mut nodes : Array Vane.Graph.GraphNode := #[
      { id := "down2", inputs := #["p2"], op := .conv 2 2 .dense 32 32 2 2 .valid (mkTestW2x2 32 32 2) (some (mkTestBias 32)) .relu }
    ]
    let (nodes, r1) := pushResBlock nodes "m_s2_r1" "down2" 32 5
    let (nodes, p5) := pushResBlock nodes "m_s2_r2" r1 32 7
    let nodes := nodes.push {
      id := "down3", inputs := #[p5],
      op := .conv 2 2 .dense 32 64 2 2 .valid (mkTestW2x2 32 64 9) (some (mkTestBias 64)) .relu
    }
    let (nodes, b1) := pushResBlock nodes "m_bn_r1" "down3" 64 11
    let (nodes, b2) := pushResBlock nodes "m_bn_r2" b1 64 13
    let (nodes, p9) := pushResBlock nodes "m_bn_r3" b2 64 15
    let nodes := nodes
      |>.push { id := "up2", inputs := #[p9], op := .conv1x1 64 32 (mkTestWPhase1x1 64 32 17) (some (mkTestBias (32 * 4))) .none none 2 2 false }
      |>.push { id := "fuse2", inputs := #[p5, "up2"], op := .pe2 .add false }
    let (nodes, d1) := pushResBlock nodes "m_d2_r1" "fuse2" 32 19
    let (nodes, _) := pushResBlock nodes "m_d2_r2" d1 32 21
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .auto
      inputs := #[{ name := "p2", shape := { c := 32, h := 128, w := 256 } }]
      nodes := nodes
    }
    let _ ← verifyCompiledGraph g g.taskCount
    if g.stripCount <= 1 || g.taskCount != g.stripCount * 32 || g.scratchBytes != 0 then
      throw s!"3-Stage Middle: expected stripCount>1, 32*S tasks, 0B scratch; got strips={g.stripCount}, tasks={g.taskCount}, scratch={g.scratchBytes}B"
    pure ()
  ))

  runTasks parallel tasks

