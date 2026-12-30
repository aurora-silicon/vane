module

public import Test.Harness
import Vane.Backend.LayoutSelect
import Vane.IR.Passes.DecomposeConv
import Vane.Backend.SyncAndEmit

namespace ConvNMTests

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Tiling
open Vane.Verify
open Vane.Lut
open Vane.Conv
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit

private def mkWeightsF32 (n : Nat) (seed : Nat := 1) : Array Float :=
  Array.ofFn (n := n) fun i =>
    let k : Int := (((i.val * 13 + seed * 7) % 19) : Int) - 9
    Float.ofInt k * 0.03125

private def mkWeightsF16Bytes (n : Nat) (seed : Nat := 1) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  for i in [:n] do
    let k : Int := (((i * 13 + seed * 7) % 19) : Int) - 9
    let h := floatToF16CanonicalZero (Float.ofInt k * 0.03125)
    bs := pushU16LE bs h
  return bs

private def mkCoreConvGraph
    (target : Target) (cin cout h w kh kw sh sw : Nat)
    (pads : Array Nat) (groups : Nat := 1)
    (withBias : Bool := false) (act : ConvActivation := .none) :
    Except String (SSAGraph CoreOp) := do
  if pads.size != 4 then throw "pads must have length 4"
  let pt := pads[0]!; let pl := pads[1]!; let pb := pads[2]!; let pr := pads[3]!
  if h + pt + pb < kh || w + pl + pr < kw then
    throw s!"invalid padded dims for {kh}x{kw}"
  let ho := (h + pt + pb - kh) / sh + 1
  let wo := (w + pl + pr - kw) / sw + 1
  let cinPerG := cin / groups
  let wBytes := mkWeightsF16Bytes (cout * cinPerG * kh * kw) (kh * 31 + kw * 7 + groups)
  let bBytes := mkWeightsF16Bytes cout (cout + 3)
  let xTy : TensorType := { shape := #[1, cin, h, w], dtype := .fp16 }
  let wTy : TensorType := { shape := #[cout, cinPerG, kh, kw], dtype := .fp16 }
  let bTy : TensorType := { shape := #[cout], dtype := .fp16 }
  let yTy : TensorType := { shape := #[1, cout, ho, wo], dtype := .fp16 }
  let mut nodes : Array (IRNode CoreOp) := #[
    { name := "w", op := .const (.fp16 wBytes), inputs := #[], outputs := #[(1, wTy)] }
  ]
  let convInps ←
    if withBias then
      nodes := nodes.push { name := "b", op := .const (.fp16 bBytes), inputs := #[], outputs := #[(2, bTy)] }
      pure #[0, 1, 2]
    else
      pure #[0, 1]
  let outVid : ValueId := if withBias then 3 else 2
  nodes := nodes.push {
    name := "conv"
    op := .conv kh kw sh sw pads groups withBias act
    inputs := convInps
    outputs := #[(outVid, yTy)]
  }
  pure {
    target := target
    inputs := #[(0, "x", xTy)]
    outputs := #[outVid]
    nodes := nodes
  }

private def compileAndVerifyCoreConv
    (target : Target) (cin cout h w kh kw sh sw : Nat)
    (pads : Array Nat) (groups : Nat := 1)
    (withBias : Bool := false) (act : ConvActivation := .none) :
    Except String (CompiledMachineProgram × TaskVerifySummary) := do
  let g0 ← mkCoreConvGraph target cin cout h w kh kw sh sw pads groups withBias act
  let g1 ← decomposeConvPass g0
  let aneProg ← lowerCoreToAne g1
  let (_, cm) ← compileAneProgram aneProg .off
  let info ← validateHwx cm.hwx
  let summary ← verifyHwxTasksSummary cm.hwx info (requireKnownTask := true)
  pure (cm, summary)

private def decodeTask0Reg (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) : Except String UInt32 := do
  let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target textBytes
  let some t0 := tasks[0]? | throw "no task 0 in HWX"
  let some w := t0.writes.find? (fun wr => wr.byteAddr == regAddr)
    | throw s!"register {toHex regAddr} not found in task 0"
  pure w.value

private def tamperTask0AndVerify (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) (newVal : UInt32) :
    Except String Unit := do
  let fOff ← findRegFileOffset hwx info regAddr
  let badHwx ← putU32LE hwx fOff newVal
  let badInfo ← validateHwx badHwx
  let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
  pure ()

private def countCoreConvNodes (g : SSAGraph CoreOp) : Nat :=
  g.nodes.foldl (fun acc nd => match nd.op with | .conv .. => acc + 1 | _ => acc) 0

public def runConvNMTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. phaseTapSlots invariants & equivalence to stride2TapSlots
  tasks := tasks.push (fun () => checkOk "t5a: phaseTapSlots matches stride2TapSlots, row-major for s=(1,1), and exact phase bijection" (do
    if phaseTapSlots 3 3 2 2 != stride2TapSlots then
      throw s!"phaseTapSlots 3 3 2 2 != stride2TapSlots"
    for (kh, kw) in #[(1, 1), (2, 2), (3, 3), (5, 5), (7, 7), (1, 7), (16, 1), (16, 8)] do
      let s11 := phaseTapSlots kh kw 1 1
      if s11.size != kh * kw then
        throw s!"phaseTapSlots {kh}x{kw} s=1x1 size {s11.size} != {kh * kw}"
      for i in [:kh * kw] do
        if s11[i]! != some i then
          throw s!"phaseTapSlots {kh}x{kw} s=1x1[{i}] = {repr s11[i]!} != some {i}"
    for (kh, kw, sx, sy) in #[
      (1, 1, 2, 2), (2, 2, 2, 2), (3, 3, 2, 1), (3, 3, 1, 2),
      (5, 5, 2, 2), (7, 7, 2, 2), (8, 8, 2, 2), (16, 8, 2, 2)
    ] do
      let slots := phaseTapSlots kh kw sx sy
      let expLen := alignUp kh sy * alignUp kw sx
      if slots.size != expLen then
        throw s!"phaseTapSlots {kh}x{kw} s={sx}x{sy} size {slots.size} != {expLen}"
      let mut seen := Array.replicate (kh * kw) false
      let mut realCnt := 0
      for tpOpt in slots do
        if let some tp := tpOpt then
          if tp >= kh * kw then throw s!"tap {tp} out of range for {kh}x{kw}"
          if seen[tp]! then throw s!"duplicate tap {tp} in phaseTapSlots {kh}x{kw} s={sx}x{sy}"
          seen := seen.set! tp true
          realCnt := realCnt + 1
      if realCnt != kh * kw then
        throw s!"phaseTapSlots {kh}x{kw} s={sx}x{sy} realCnt={realCnt} != {kh * kw}"
  ))

  -- 2. Native rectangular kh x kw C2 compile + verify matrix on H16 & H17
  tasks := tasks.push (fun () => checkOk "t5a: native rectangular kh x kw C2 matrix (5x5, 7x7, 8x8, 1x7, 7x1, 16x1, 16x8, 2x2 valid/explicit, strides 1x1/2x2/2x1/1x2) on H16 & H17" (do
    -- (label, cin, cout, h, w, kh, kw, sh, sw, pads, groups, withBias, act)
    let cases : Array (String × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Array Nat × Nat × Bool × ConvActivation) := #[
      ("5x5_dense_s1_same",      8, 16, 16, 16, 5, 5, 1, 1, #[2, 2, 2, 2], 1, true,  .relu),
      ("5x5_dense_s2_same",      8, 16, 16, 16, 5, 5, 2, 2, #[2, 2, 2, 2], 1, true,  .none),
      ("5x5_dense_s21_asym",     8, 16, 16, 16, 5, 5, 2, 1, #[2, 2, 2, 2], 1, false, .none),
      ("5x5_dense_s12_asym",     8, 16, 16, 16, 5, 5, 1, 2, #[2, 2, 2, 2], 1, true,  .none),
      ("5x5_asym_pad",           4,  8, 12, 14, 5, 5, 1, 1, #[1, 2, 3, 0], 1, true,  .relu),
      ("7x7_dense_s1_same",      4,  8, 16, 16, 7, 7, 1, 1, #[3, 3, 3, 3], 1, true,  .none),
      ("7x7_dense_s2_valid",     4,  8, 16, 16, 7, 7, 2, 2, #[0, 0, 0, 0], 1, false, .none),
      ("8x8_dense_s1_same",      4,  8, 16, 16, 8, 8, 1, 1, #[3, 3, 4, 4], 1, true,  .relu),
      ("1x7_dense_s1_same",      8, 16,  8, 24, 1, 7, 1, 1, #[0, 3, 0, 3], 1, true,  .none),
      ("7x1_dense_s1_same",      8, 16, 24,  8, 7, 1, 1, 1, #[3, 0, 3, 0], 1, true,  .none),
      ("16x1_dense_s1_same",     4,  8, 24, 16, 16, 1, 1, 1, #[7, 0, 8, 0], 1, true, .none),
      ("16x8_dense_s1_same",     2,  4, 24, 16, 16, 8, 1, 1, #[7, 3, 8, 4], 1, false, .none),
      ("2x2_valid_s1",           8, 16, 12, 14, 2, 2, 1, 1, #[0, 0, 0, 0], 1, true,  .none),
      ("2x2_explicit_1111_s1",   8, 16, 12, 14, 2, 2, 1, 1, #[1, 1, 1, 1], 1, true,  .relu),
      ("2x2_s2_even_valid",      8, 16, 12, 14, 2, 2, 2, 2, #[0, 0, 0, 0], 1, false, .none),
      ("1x1_s2_valid",           8, 16, 12, 14, 1, 1, 2, 2, #[0, 0, 0, 0], 1, true,  .none),
      ("3x3_s21_dense",          8, 16, 12, 14, 3, 3, 2, 1, #[1, 1, 1, 1], 1, true,  .none),
      ("3x3_s12_dense",          8, 16, 12, 14, 3, 3, 1, 2, #[1, 1, 1, 1], 1, false, .relu),
      ("5x5_dw_s1_same",        16, 16, 12, 14, 5, 5, 1, 1, #[2, 2, 2, 2], 16, true, .relu),
      ("7x7_dw_s2_same",        16, 16, 16, 16, 7, 7, 2, 2, #[3, 3, 3, 3], 16, true, .none),
      ("1x7_dw_s1_same",        16, 16,  8, 24, 1, 7, 1, 1, #[0, 3, 0, 3], 16, false, .none),
      ("7x1_dw_s1_same",        16, 16, 24,  8, 7, 1, 1, 1, #[3, 0, 3, 0], 16, true, .none),
      ("5x5_cout1_scalarBias",   8,  1, 12, 14, 5, 5, 1, 1, #[2, 2, 2, 2], 1, true,  .none),
      ("7x7_s2_cout1_scalarBias", 4, 1, 16, 16, 7, 7, 2, 2, #[3, 3, 3, 3], 1, true,  .relu),
      ("5x5_fused_gelu_lut",     8, 16, 12, 14, 5, 5, 1, 1, #[2, 2, 2, 2], 1, true,  .lut .gelu),
      ("7x7_s2_fused_tanh_lut",  4,  8, 16, 16, 7, 7, 2, 2, #[3, 3, 3, 3], 1, true,  .lut .tanh)
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (lbl, cin, cout, h, w, kh, kw, sh, sw, pads, grp, withBias, act) in cases do
        checks := checks.push (fun () => do
          let (cm, summary) ← compileAndVerifyCoreConv tgt cin cout h w kh kw sh sw pads grp withBias act
          if summary.neConv != 1 || summary.total != 1 then
            throw s!"{tgt.name} {lbl}: expected 1 native neConv task, got {repr summary}"
          -- Verify convCfg encodes exact (kh, kw, sx, sy, pt, pl)
          let cfg ← decodeTask0Reg cm.hwx cm.info regConvCfg
          let dKw ← decodeFieldChecked convCfgLayout cfg "kw"
          let dKh ← decodeFieldChecked convCfgLayout cfg "kh"
          let dSx ← decodeFieldChecked convCfgLayout cfg "sx"
          let dSy ← decodeFieldChecked convCfgLayout cfg "sy"
          let dPl ← decodeFieldChecked convCfgLayout cfg "pl"
          let dPt ← decodeFieldChecked convCfgLayout cfg "pt"
          if dKh.toNat != kh || dKw.toNat != kw || dSy.toNat != sh || dSx.toNat != sw ||
             dPt.toNat != pads[0]! || dPl.toNat != pads[1]! then
            throw s!"{tgt.name} {lbl}: convCfg decoded ({dKh}x{dKw} s={dSy}x{dSx} p={dPt},{dPl}) != expected ({kh}x{kw} s={sh}x{sw} p={pads[0]!},{pads[1]!})"
          -- Non-3x3 strided convs must use dense phase-grouped layout (sparse = 0)
          let neCfg ← decodeTask0Reg cm.hwx cm.info regNeCfg
          let sp ← decodeFieldChecked neCfgQuantLayout neCfg "sparse"
          let expSp : UInt32 := if kh == 3 && kw == 3 && sh == 2 && sw == 2 then 1 else 0
          if sp != expSp then
            throw s!"{tgt.name} {lbl}: sparse={sp} != expected {expSp}"
          -- C2 fp16 neConv must always emit wide3x3 = 0
          let neCom ← decodeTask0Reg cm.hwx cm.info regNeCommon
          let w3 ← decodeFieldChecked neCommonLayout neCom "wide3x3"
          if w3 != 0 then
            throw s!"{tgt.name} {lbl}: expected wide3x3=0 on C2 fp16 neConv, got {w3}")
    runChecks parallel checks
  ))

  -- 3. ResNet-50 stem: 7x7 s=(2,2) pads=[3,3,3,3] Cin=3 Cout=64 H=224 W=224 on H16 & H17
  tasks := tasks.push (fun () => checkOk "t5a: ResNet-50 stem 7x7 s=(2,2) pads=[3,3,3,3] Cin=3 Cout=64 H=224 W=224 compiles to 1 native neConv on H16 & H17" (do
    runChecks parallel (#[Target.h16, Target.h17].map fun tgt => fun () => do
      let (cm, summary) ← compileAndVerifyCoreConv tgt 3 64 224 224 7 7 2 2 #[3, 3, 3, 3] 1 true .relu
      if summary.neConv != 1 || summary.total != 1 then
        throw s!"{tgt.name} ResNet-50 stem: expected 1 native neConv, got {repr summary}"
      let wHout ← decodeTask0Reg cm.hwx cm.info regHout
      let wWout ← decodeTask0Reg cm.hwx cm.info regWout
      if wHout != 112 || wWout != 112 then
        throw s!"{tgt.name} ResNet-50 stem: expected 112x112 output, got {wHout}x{wWout}"
      let neCfg ← decodeTask0Reg cm.hwx cm.info regNeCfg
      let sp ← decodeFieldChecked neCfgQuantLayout neCfg "sparse"
      if sp != 0 then
        throw s!"{tgt.name} ResNet-50 stem: expected dense phase-grouped sparse=0, got {sp}")
  ))

  -- 4. Confirm wide3x3 = 0 on C2-compiled H17 3x3 s=1 fp16 neConv
  tasks := tasks.push (fun () => checkOk "t5a: C2-compiled H17 3x3 s=1 dense fp16 neConv emits wide3x3=0 (bit-exact Q15.16)" (do
    let (cm, summary) ← compileAndVerifyCoreConv .h17 16 16 16 16 3 3 1 1 #[1, 1, 1, 1] 1 true .relu
    if summary.neConv != 1 || summary.total != 1 then
      throw s!"expected 1 neConv, got {repr summary}"
    let neCom ← decodeTask0Reg cm.hwx cm.info regNeCommon
    let w3 ← decodeFieldChecked neCommonLayout neCom "wide3x3"
    if w3 != 0 then
      throw s!"expected wide3x3=0 on C2-compiled H17 3x3 s=1 fp16 neConv, got {w3}"
  ))

  -- 5. SOK channel splitting on wide 5x5 dense fp16 conv (> 64 KiB single-task chunk)
  tasks := tasks.push (fun () => checkOk "t5a: SOK ChannelSplit handles wide 5x5 dense fp16 conv exceeding 64 KiB chunk cap on H16 & H17" (do
    runChecks parallel (#[Target.h16, Target.h17].map fun tgt => fun () => do
      -- Cin=256, Cout=128, 5x5: F=4 => 8 outs/group => 8 * 256 * 25 * 2 = 102,400B > 64 KiB => splits cleanly
      let (_, summary) ← compileAndVerifyCoreConv tgt 256 128 8 8 5 5 1 1 #[2, 2, 2, 2] 1 true .relu
      if summary.neConv < 2 then
        throw s!"{tgt.name}: expected SOK split of wide 5x5 conv (>= 2 neConv tasks), got {repr summary}")
  ))

  -- 6. DecomposeConv: native kh x kw untouched (1 conv node) vs out-of-envelope decomposed
  tasks := tasks.push (fun () => checkOk "t5a: DecomposeConv leaves native kh x kw untouched and decomposes 9x9, 1x9, 17x1, 2x2 overhang, grouped conv" (do
    -- Native shapes must remain 1 conv node
    for (lbl, cin, cout, h, w, kh, kw, sh, sw, pads, grp) in #[
      ("5x5_s1", 4, 8, 12, 12, 5, 5, 1, 1, #[2, 2, 2, 2], 1),
      ("7x7_s2", 3, 16, 16, 16, 7, 7, 2, 2, #[3, 3, 3, 3], 1),
      ("8x8_s1", 2, 4, 12, 12, 8, 8, 1, 1, #[3, 3, 4, 4], 1),
      ("16x8_s1", 2, 4, 20, 12, 16, 8, 1, 1, #[7, 3, 8, 4], 1),
      ("1x1_s2", 4, 8, 12, 12, 1, 1, 2, 2, #[0, 0, 0, 0], 1),
      ("2x2_valid", 4, 8, 10, 10, 2, 2, 1, 1, #[0, 0, 0, 0], 1),
      ("2x2_exp1111", 4, 8, 10, 10, 2, 2, 1, 1, #[1, 1, 1, 1], 1),
      ("5x5_dw", 8, 8, 12, 12, 5, 5, 1, 1, #[2, 2, 2, 2], 8)
    ] do
      let g0 ← mkCoreConvGraph .h17 cin cout h w kh kw sh sw pads grp true .none
      let g1 ← decomposeConvPass g0
      let nConv := countCoreConvNodes g1
      if nConv != 1 then
        throw s!"native {lbl}: expected DecomposeConv to keep 1 conv node, got {nConv}"

    -- Out-of-envelope shapes must be decomposed (either >1 conv node or 2x2 lowered to 3x3)
    for (lbl, cin, cout, h, w, kh, kw, sh, sw, pads, grp) in #[
      ("9x9_s1", 2, 4, 12, 12, 9, 9, 1, 1, #[4, 4, 4, 4], 1),
      ("1x9_s1", 2, 4,  8, 12, 1, 9, 1, 1, #[0, 4, 0, 4], 1),
      ("17x1_s1", 2, 4, 20, 8, 17, 1, 1, 1, #[8, 0, 8, 0], 1),
      ("2x2_overhang_0011", 4, 8, 10, 10, 2, 2, 1, 1, #[0, 0, 1, 1], 1),
      ("grouped_5x5_g2", 4, 8, 10, 10, 5, 5, 1, 1, #[2, 2, 2, 2], 2)
    ] do
      let g0 ← mkCoreConvGraph .h17 cin cout h w kh kw sh sw pads grp true .none
      let g1 ← decomposeConvPass g0
      let nConv := countCoreConvNodes g1
      let stillOriginal := g1.nodes.any fun nd =>
        match nd.op with
        | .conv ckh ckw _ _ cpads cgrp _ _ => ckh == kh && ckw == kw && cpads == pads && cgrp == grp
        | _ => false
      if stillOriginal then
        throw s!"out-of-envelope {lbl}: original non-native conv was NOT decomposed"
      if lbl != "2x2_overhang_0011" && nConv <= 1 then
        throw s!"out-of-envelope {lbl}: expected DecomposeConv to decompose (> 1 conv node), got {nConv}"
      -- Also confirm it lowers & compiles cleanly through the full backend!
      let aneProg ← lowerCoreToAne g1
      let (_, cm) ← compileAneProgram aneProg .off
      let info ← validateHwx cm.hwx
      let _ ← verifyHwxTasksSummary cm.hwx info (requireKnownTask := true)

    -- Confirm pads exceeding k - 1 are NOT treated as native
    if isNativeConvOp #[1, 4, 10, 10] 3 3 1 1 #[3, 1, 1, 1] 1 8 then
      throw "3x3 with pt=3 >= kh=3 must not be native"
  ))

  -- 7. Negative Vane.Verify tamper tests on native kh x kw HWX binaries
  let base5x5 ← unwrap "base5x5" (compileAndVerifyCoreConv .h17 8 16 12 14 5 5 1 1 #[2, 2, 2, 2] 1 true .none)
  let base7x7 ← unwrap "base7x7" (compileAndVerifyCoreConv .h17 4 8 16 16 7 7 2 2 #[3, 3, 3, 3] 1 true .none)
  let base2x2 ← unwrap "base2x2" (compileAndVerifyCoreConv .h17 8 16 12 14 2 2 1 1 #[0, 0, 0, 0] 1 false .none)

  tasks := tasks.push (fun () => checkErr "t5a neg verify: kw = 9 rejected" (do
    let orig ← decodeTask0Reg base5x5.1.hwx base5x5.1.info regConvCfg
    let bad := (orig &&& (~~~(0x3f : UInt32))) ||| 9
    tamperTask0AndVerify base5x5.1.hwx base5x5.1.info regConvCfg bad
  ) "unsupported conv kernel size")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: kh = 17 rejected" (do
    let orig ← decodeTask0Reg base5x5.1.hwx base5x5.1.info regConvCfg
    let bad := (orig &&& (~~~((0x7f : UInt32) <<< 6))) ||| ((17 : UInt32) <<< 6)
    tamperTask0AndVerify base5x5.1.hwx base5x5.1.info regConvCfg bad
  ) "unsupported conv kernel size")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: sx = 3 rejected" (do
    let orig ← decodeTask0Reg base5x5.1.hwx base5x5.1.info regConvCfg
    let bad := (orig &&& (~~~((0x3 : UInt32) <<< 13))) ||| ((3 : UInt32) <<< 13)
    tamperTask0AndVerify base5x5.1.hwx base5x5.1.info regConvCfg bad
  ) "convCfg strides")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: 2x2 overhang (pt = 0, Ho = H) rejected" (do
    -- base2x2 has H=12, W=14, valid (Ho=11, Wo=13, pt=0, pl=0). Tamper Hout=12 so (12-1)*1+2=13 > 12!
    let base2x2Same ← compileAndVerifyCoreConv .h17 8 16 12 14 2 2 1 1 #[1, 1, 0, 0] 1 false .none
    -- base2x2Same has H=12, W=14, Ho=12, Wo=14, pt=1, pl=1. Clear pt to 0 -> Ho=12 with pt=0 triggers kh=2 overhang!
    let orig ← decodeTask0Reg base2x2Same.1.hwx base2x2Same.1.info regConvCfg
    let bad := orig &&& (~~~((0x3f : UInt32) <<< 22))
    tamperTask0AndVerify base2x2Same.1.hwx base2x2Same.1.info regConvCfg bad
  ) "kh=2 with pt=0 and bottom overhang")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: wide3x3 = 1 on 5x5 rejected" (do
    let orig ← decodeTask0Reg base5x5.1.hwx base5x5.1.info regNeCommon
    let bad := orig ||| ((1 : UInt32) <<< 27)
    tamperTask0AndVerify base5x5.1.hwx base5x5.1.info regNeCommon bad
  ) "wide3x3")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: sparse = 1 on s=(1,1) 5x5 rejected" (do
    let orig ← decodeTask0Reg base5x5.1.hwx base5x5.1.info regNeCfg
    let bad := orig ||| ((1 : UInt32) <<< 8)
    tamperTask0AndVerify base5x5.1.hwx base5x5.1.info regNeCfg bad
  ) "sparse")

  tasks := tasks.push (fun () => checkErr "t5a neg verify: wrong src1ChanStride on 7x7 rejected" (do
    let orig ← decodeTask0Reg base7x7.1.hwx base7x7.1.info regSrc1ChanStride
    let bad := orig - 16
    tamperTask0AndVerify base7x7.1.hwx base7x7.1.info regSrc1ChanStride bad
  ) "src1ChanStride")

  tasks := tasks.push (fun () => checkErr "t5a neg validateConvShape: 2x2 same (pt=0, pb=1) overhang rejected" (do
    validateConvShape {
      kernelSize := 2, mode := .dense, h := 12, w := 14, cin := 8, cout := 16,
      stride := 1, pad := .explicit 0 0 1 1, kh? := some 2, kw? := some 2, sy? := some 1, sx? := some 1
    }
  ) "overhang")

  -- Keep base2x2 used so no unused variable warning
  tasks := tasks.push (fun () => checkOk "t5a pos: 2x2 valid compiled & verified cleanly" (do
    if base2x2.2.neConv != 1 then throw "expected 1 neConv"
  ))

  -- 8. Exact sparse 3x3 s=2 chunk size estimator matches packConvKernelChunks byte-for-byte
  tasks := tasks.push (fun () => checkOk "m5c1: convSparseGroupChunkBytesWith matches packConvKernelChunks byte-for-byte (dense, alternating, odd Cout, bias, LUT)" (do
    let mkSparsePat (cout cin : Nat) (mode : Nat) : ByteArray := Id.run do
      let n := cout * cin * 9
      let mut bs := ByteArray.emptyWithCapacity (2 * n)
      for i in [:n] do
        let w : UInt16 :=
          match mode with
          | 0 => if i % 2 == 0 then 0x3800 else 0xb400 -- 100% nonzero
          | 1 => if i % 2 == 0 then 0x3800 else 0x0000 -- 50% alternating zero/nonzero
          | _ => if i % 8 == 7 then 0x0000 else 0x3400 -- 7/8 alternating nonzero
        bs := pushU16LE bs w
      return bs
    let geluLut ← buildLutTable .gelu
    let cases : Array (String × Nat × Nat × Nat × Bool × Option LutPayload) := #[
      ("dense_256x171_nobias", 256, 171, 0, false, none),
      ("dense_256x171_bias_lut", 256, 171, 0, true, some geluLut),
      ("alt50_256x256_bias", 256, 256, 1, true, none),
      ("alt78_256x171_bias", 256, 171, 2, true, none),
      ("dense_512x85_bias", 512, 85, 0, true, none),
      ("dense_16x17_lut", 16, 17, 0, false, some geluLut),
      ("dense_16x1_scalarBias", 16, 1, 0, true, none)
    ]
    for (lbl, cin, cout, mode, withBias, lut?) in cases do
      let sh : ConvSpec := {
        kernelSize := 3, mode := .dense, h := 14, w := 14, cin := cin, cout := cout,
        stride := 2, pad := .same
      }
      let f := min 4 (ceilLog2 cout)
      let logNE := min 4 (f + 3)
      let some ocg := chooseConvOcg? .h17 sh f
        | throw s!"{lbl}: chooseConvOcg? failed"
      let t : Tiling := { logNE := logNE, f := f, fat := 0, ocg := ocg, shPref := 0, shMax := 0, tileHeight := 1 }
      let wBytes := mkSparsePat cout cin mode
      let bBytes? := if withBias then some (mkWeightsF16Bytes cout 17) else none
      let packed ← packConvKernelChunks .h17 sh t wBytes bBytes? lut?
      let nzPfx ← fp16WeightNonZeroPrefix wBytes cout cin 9
      let extraLut := if lut?.isSome then lutTableBytes else 0
      let groups := (1 : Nat) <<< f
      let rep := ((1 : Nat) <<< logNE) >>> f
      for g in [:groups] do
        let est := convSparseGroupChunkBytesWith sh t
          (fun o0 n => nzPfx.getD (o0 + n) 0 - nzPfx.getD o0 0) extraLut packed.biasInKernel g
        let targetSlot := g * rep
        let got := match packed.slots.find? (fun s => s.slot == targetSlot) with
          | some s => s.size
          | none => 0
        if est != got then
          throw s!"{lbl} group {g}: estimated {est}B != packed {got}B"
  ))

  -- 9. SOK ChannelSplit on 3x3 s=2 dense fp16 convs (ResNet-18/50 shapes + adversarial sparsity + Pattern 1A)
  tasks := tasks.push (fun () => checkOk "m5c1: 3x3 s=2 SOK ChannelSplit handles ResNet-18/50 shapes, adversarial sparsity, and Pattern 1A on H16 & H17" (do
    let mkPatBytes (cout cin : Nat) (fn : Nat → Nat → UInt16) : ByteArray := Id.run do
      let elemsPerOut := cin * 9
      let mut bs := ByteArray.emptyWithCapacity (2 * cout * elemsPerOut)
      for o in [:cout] do
        for k in [:elemsPerOut] do
          bs := pushU16LE bs (fn o k)
      return bs
    let compileCustom3x3S2
        (tgt : Target) (cin cout h w : Nat) (wBytes : ByteArray)
        (withBias : Bool := true) (act : ConvActivation := .relu) :
        Except String TaskVerifySummary := do
      let ho := (h + 2 - 3) / 2 + 1
      let wo := (w + 2 - 3) / 2 + 1
      let bBytes := mkWeightsF16Bytes cout (cout + 5)
      let xTy : TensorType := { shape := #[1, cin, h, w], dtype := .fp16 }
      let wTy : TensorType := { shape := #[cout, cin, 3, 3], dtype := .fp16 }
      let bTy : TensorType := { shape := #[cout], dtype := .fp16 }
      let yTy : TensorType := { shape := #[1, cout, ho, wo], dtype := .fp16 }
      let mut nodes : Array (IRNode CoreOp) := #[
        { name := "w", op := .const (.fp16 wBytes), inputs := #[], outputs := #[(1, wTy)] }
      ]
      let convInps := if withBias then #[0, 1, 2] else #[0, 1]
      if withBias then
        nodes := nodes.push { name := "b", op := .const (.fp16 bBytes), inputs := #[], outputs := #[(2, bTy)] }
      let outVid : ValueId := if withBias then 3 else 2
      nodes := nodes.push {
        name := "conv"
        op := .conv 3 3 2 2 #[1, 1, 1, 1] 1 withBias act
        inputs := convInps
        outputs := #[(outVid, yTy)]
      }
      let g0 : SSAGraph CoreOp := { target := tgt, inputs := #[(0, "x", xTy)], outputs := #[outVid], nodes := nodes }
      let g1 ← decomposeConvPass g0
      let aneProg ← lowerCoreToAne g1
      let (_, cm) ← compileAneProgram aneProg .off
      let info ← validateHwx cm.hwx
      verifyHwxTasksSummary cm.hwx info (requireKnownTask := true)

    let w256x512Dense := mkPatBytes 512 256 (fun o k => if (o + k) % 2 == 0 then 0x3400 else 0xb400)
    let w256x512Alt50 := mkPatBytes 512 256 (fun _ k => if k % 2 == 0 then 0x3400 else 0x0000)
    let w256x512Alt78 := mkPatBytes 512 256 (fun _ k => if k % 8 == 7 then 0x0000 else 0x3400)
    let w256x512HalfDense := mkPatBytes 512 256 (fun o _ => if o < 256 then 0x0000 else 0x3400)
    let w256x256Dense := mkPatBytes 256 256 (fun o k => if (o + k) % 2 == 0 then 0x3400 else 0xb400)
    let w512x512Dense := mkPatBytes 512 512 (fun o k => if (o + k) % 2 == 0 then 0x3400 else 0xb400)

    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 256 512 14 14 w256x512Dense
        if s.neConv != 3 then
          throw s!"{tgt.name} 256->512 dense: expected 3 neConv SOK slices, got {repr s}")
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 256 512 14 14 w256x512Alt50
        if s.neConv != 2 then
          throw s!"{tgt.name} 256->512 alt50: expected 2 neConv SOK slices, got {repr s}")
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 256 512 14 14 w256x512Alt78
        if s.neConv != 3 then
          throw s!"{tgt.name} 256->512 alt78: expected 3 neConv SOK slices, got {repr s}")
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 256 512 14 14 w256x512HalfDense
        if s.neConv != 3 then
          throw s!"{tgt.name} 256->512 half-zero/half-dense: expected 3 neConv SOK slices, got {repr s}")
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 256 256 28 28 w256x256Dense
        if s.neConv != 2 then
          throw s!"{tgt.name} 256->256 dense (ResNet-50 layer3.0.conv2): expected 2 neConv SOK slices, got {repr s}")
      checks := checks.push (fun () => do
        let s ← compileCustom3x3S2 tgt 512 512 14 14 w512x512Dense
        if s.neConv != 6 then
          throw s!"{tgt.name} 512->512 dense (ResNet-50 layer4.0.conv2): expected 6 neConv SOK slices, got {repr s}")
      -- Pattern 1A zero-copy intermediate SOK: 3x3 s=2 (256->512) followed by 1x1 s=1 (512->64)
      checks := checks.push (fun () => do
        let w2 := mkWeightsF16Bytes (64 * 512) 41
        let xTy : TensorType := { shape := #[1, 256, 14, 14], dtype := .fp16 }
        let w1Ty : TensorType := { shape := #[512, 256, 3, 3], dtype := .fp16 }
        let hTy : TensorType := { shape := #[1, 512, 7, 7], dtype := .fp16 }
        let w2Ty : TensorType := { shape := #[64, 512, 1, 1], dtype := .fp16 }
        let yTy : TensorType := { shape := #[1, 64, 7, 7], dtype := .fp16 }
        let g0 : SSAGraph CoreOp := {
          target := tgt
          inputs := #[(0, "x", xTy)]
          outputs := #[4]
          nodes := #[
            { name := "w1", op := .const (.fp16 w256x512Dense), inputs := #[], outputs := #[(1, w1Ty)] },
            { name := "c1", op := .conv 3 3 2 2 #[1, 1, 1, 1] 1 false .relu, inputs := #[0, 1], outputs := #[(2, hTy)] },
            { name := "w2", op := .const (.fp16 w2), inputs := #[], outputs := #[(3, w2Ty)] },
            { name := "c2", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[2, 3], outputs := #[(4, yTy)] }
          ]
        }
        let g1 ← decomposeConvPass g0
        let aneProg ← lowerCoreToAne g1
        let (_, cm) ← compileAneProgram aneProg .off
        let info ← validateHwx cm.hwx
        let s ← verifyHwxTasksSummary cm.hwx info (requireKnownTask := true)
        if s.neConv != 4 || s.neView != 0 then
          throw s!"{tgt.name} Pattern 1A 3x3s2->1x1: expected 4 neConv tasks (3 SOK + 1 consumer) and 0 neView, got {repr s}")
    runChecks parallel checks
  ))

  runTasks parallel tasks

end ConvNMTests
