module

public import Test.Harness

@[expose] public section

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
open Vane.Conv1x1
open Vane.Conv3x3
open Vane.View
open Vane.Matmul
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

def runTargetMatrixTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "matrix: Target.all is non-empty with distinct names and CPU subtypes" (do
    if Target.all.isEmpty then
      throw "Target.all is empty"
    for t in Target.all do
      let p := t.profile
      if p.name != t.name then
        throw s!"profile.name mismatch for {t.name}"
      if p.cpuSubtype != t.cpuSubtype then
        throw s!"profile.cpuSubtype mismatch for {t.name}"
      if Target.parse? p.name != some t then
        throw s!"Target.parse? does not round-trip {p.name}"
      if Target.ofCpuSubtype? p.cpuSubtype != some t then
        throw s!"Target.ofCpuSubtype? does not round-trip {p.name}"
      if !p.isValidPrologue p.defaultPrologue then
        throw s!"defaultPrologue {p.defaultPrologue} invalid for {p.name}"
      if !p.isValidPrologue 1 then
        throw s!"prologue 1 must always be valid for {p.name}"
      if p.isValidPrologue 2 then
        throw s!"prologue 2 must be invalid for {p.name}"
      if p.isValidPrologue 0 != p.allowZeroPrologue then
        throw s!"isValidPrologue 0 disagrees with allowZeroPrologue for {p.name}"
      if p.dense3x3Stride1MaxOcg > 4 then
        throw s!"dense3x3Stride1MaxOcg {p.dense3x3Stride1MaxOcg} > 4 for {p.name}"
      if p.poolMultiStripMinW == 0 then
        throw s!"poolMultiStripMinW must be > 0 for {p.name}"
      if p.abiVersion == 0 || p.chipFamily == 0 then
        throw s!"invalid abiVersion/chipFamily for {p.name}"
      if (p.neCfgValue &&& ((1 : UInt32) <<< 8)) != 0 then
        throw s!"neCfgValue bit 8 (sparse) must be 0 for {p.name}"
      if (p.taskHeader4Base &&& taskHeader4FirstBit) != 0 || (p.taskHeader4EdgeBits &&& taskHeader4FirstBit) != 0 then
        throw s!"taskHeader4 base/edge overlaps firstBit for {p.name}"
    if (Target.all.map Target.name).eraseDups.length != Target.all.length then
      throw "duplicate target names in Target.all"
    -- Concrete H16 vs H17 profile helper checks
    let p16 := Target.h16.profile
    let p17 := Target.h17.profile
    if p16.chipFamily != 16 || p16.abiVersion != 3 || p16.cpuSubtype != 7 then
      throw "H16 identity metadata mismatch"
    if p17.chipFamily != 17 || p17.abiVersion != 3 || p17.cpuSubtype != 9 then
      throw "H17 identity metadata mismatch"
    if p16.directThreshold 1 2 != 32 || p17.directThreshold 1 2 != 64 then
      throw s!"directThreshold mismatch: h16={p16.directThreshold 1 2}, h17={p17.directThreshold 1 2}"
    if p16.conv1x1MaxCout 4 4 != 256 || p17.conv1x1MaxCout 4 4 != 512 then
      throw s!"conv1x1MaxCout mismatch: h16={p16.conv1x1MaxCout 4 4}, h17={p17.conv1x1MaxCout 4 4}"
    if p16.supportsWide3x3 || !p17.supportsWide3x3 then
      throw "supportsWide3x3 mismatch"
    if !p16.replicateKernelChunkSlots || p17.replicateKernelChunkSlots then
      throw "replicateKernelChunkSlots mismatch"
    if !p16.peForbidK5LastStrip24 || p17.peForbidK5LastStrip24 then
      throw "peForbidK5LastStrip24 mismatch"
    if p16.poolMultiStripMinW != 64 || p17.poolMultiStripMinW != 32 then
      throw "poolMultiStripMinW mismatch"
  ))

  for tgt in Target.all do
    tasks := tasks.push (fun () => checkOk s!"matrix ({tgt.name}): conv1x1 bias+relu compiles and verifies" (do
      let sh : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 16 }
      let c ← compileConv1x1 tgt sh (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) true
      matrixVerify tgt c.hwx c.sections { total := 1, neConv := 1, neAct := 0, peOp := 0 }
    ))

    tasks := tasks.push (fun () => checkOk s!"matrix ({tgt.name}): conv3x3 dense s=2 and depthwise compile and verify" (do
      let dense : Conv3x3Shape := { mode := .dense, h := 11, w := 13, cin := 5, cout := 9, stride := 2, pad := .same }
      let cd ← compileConv3x3 tgt dense (mkTaggedWeights3x3 9 5 (withZeros := true)) (some (mkTaggedBias 9)) true
      matrixVerify tgt cd.hwx cd.sections { total := 1, neConv := 1, neAct := 0, peOp := 0 }
      let dw : Conv3x3Shape := { mode := .depthwise, h := 10, w := 12, cin := 24, cout := 24, stride := 1, pad := .same }
      let cw ← compileConv3x3 tgt dw (mkTaggedWeights3x3 24 1) (some (mkTaggedBias 24)) false
      matrixVerify tgt cw.hwx cw.sections { total := 1, neConv := 1, neAct := 0, peOp := 0 }
    ))

    tasks := tasks.push (fun () => checkOk s!"matrix ({tgt.name}): NE LUT activations compile and verify" (do
      for act in #[NeActSpec.lut .tanh, .lut .silu, .lut (.rsqrt 0.0625)] do
        let c ← compileNeAct tgt act 8 16 24
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 1, peOp := 0 }
    ))

    tasks := tasks.push (fun () => checkOk s!"matrix ({tgt.name}): PE unary and binary ops compile and verify" (do
      let d : TensorDims := { c := 4, h := 8, w := 16 }
      for op in #[PeOp.abs, PeOp.scalarMul (floatToF16 (-0.5)), .binary .add d d false] do
        let c ← compilePe tgt op d
        matrixVerify tgt c.hwx c.sections { total := 1, neConv := 0, neAct := 0, peOp := 1 }
    ))

    tasks := tasks.push (fun () => checkOk s!"matrix ({tgt.name}): multi-task graph conv -> pe1 -> lut -> conv -> pe2 verifies" (do
      let g ← Vane.Graph.compileGraph {
        target := tgt
        defaultPlacement := .auto
        inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 3) (some (mkM5aBias 16)) .relu },
          { id := "p1", inputs := #["c1"], op := .pe1 .abs },
          { id := "l1", inputs := #["p1"], op := .lut (.lut .silu) },
          { id := "c2", inputs := #["l1"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 4) none .none },
          { id := "add", inputs := #["c2", "c1"], op := .pe2 .add false }
        ]
      }
      if g.taskCount != 5 then
        throw s!"expected 5 tasks, got {g.taskCount}"
      matrixVerify tgt g.hwx g.sections { total := 5, neConv := 2, neAct := 1, peOp := 2 }
    ))

    tasks := tasks.push (fun () =>
      match compileConv1x1 tgt { h := 8, w := 16, cin := 16, cout := 16 }
          (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) true with
      | .error e =>
        { name := s!"matrix ({tgt.name}) neg: tampered L2 resBase past 2 MiB rejected by verifier"
          passed := false
          detail := s!"matrix ({tgt.name}) base conv setup failed: {e}" }
      | .ok baseConv =>
        checkErr s!"matrix ({tgt.name}) neg: tampered L2 resBase past 2 MiB rejected by verifier" (do
          tamperRegAndVerify baseConv regResBase 0x001fffe0
        ) "exceeds 2 MiB")

  runTasks parallel tasks

