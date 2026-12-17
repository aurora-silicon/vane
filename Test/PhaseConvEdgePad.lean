module

public import Test.Harness
import Vane.Backend.ValidateDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Conv
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Quant
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.ValidateDag
open Vane.Graph
open Vane.Spec
open Vane.Spec.Machine

/-!
# Phase C1 Tests — NE Phase-Conv (`hx, vy ∈ {1, 2}`) + Edge-Replicate Padding (`edgePad`)

Covers positive end-to-end compilation, independent static verification (`Vane.Verify`),
DAG translation validation (`Vane.Backend.ValidateDag`), bit-exact `Vane.Spec.Machine`
execution against `dagAneSem`, `Vane.Graph` compilation, and dedicated negative tamper
tests across both `Vane.Verify` and `Vane.Spec.Machine`.
-/

namespace PhaseConvEdgePadTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkF16Array (n : Nat) (seed : Nat) : Array UInt16 :=
  Array.ofFn (n := n) fun i =>
    let k : Int := (((i.val * 17 + seed * 11 + 3) % 19) : Int) - 9
    floatToF16CanonicalZero (Float.ofInt k * 0.0625)

private def mkF16Bytes (n : Nat) (seed : Nat) : ByteArray := Id.run do
  let ws := mkF16Array n seed
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  for w in ws do
    bs := pushU16LE bs w
  return bs

private def mkNonZeroF16Tensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let k : Int := (((ch.val * 29 + r.val * 13 + col.val * 7 + seed) % 15) : Int) + 1
    let sign : Float := if (ch.val + r.val + col.val + seed) % 3 == 0 then -1.0 else 1.0
    floatToF16CanonicalZero (sign * Float.ofInt k * 0.125)

private def mkDagInputsNonZero (aneIn : AneProgram) (h : DagAneProgram aneIn) (seed : Nat) :
    DagAneInputs aneIn h :=
  fun i => mkNonZeroF16Tensor (dagAneDesc aneIn h).runtimeInputs[i].dims (seed + i.val * 13)

private def expectedDagBytes (aneIn : AneProgram) (h : DagAneProgram aneIn)
    (xs : DagAneInputs aneIn h) : ByteArray :=
  let d := dagAneOutDims aneIn h
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (dagAneSem aneIn h xs ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

private def decodeTaskWrites (hwx : ByteArray) (info : HwxInfo) (taskIdx : Nat := 0) :
    Except String (Array DecodedWrite) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  pure t.writes

private def findRegVal? (ws : Array DecodedWrite) (addr : Nat) : Option UInt32 :=
  (ws.find? (·.byteAddr == addr)).map (·.value)

private def requireRegVal (ws : Array DecodedWrite) (addr : Nat) (label : String) :
    Except String UInt32 :=
  match findRegVal? ws addr with
  | some v => pure v
  | none => throw s!"missing register {toHex addr} ({label})"

private def patchReg (hwx : ByteArray) (info : HwxInfo) (regAddr : Nat) (newVal : UInt32) :
    Except String ByteArray := do
  let off ← findRegFileOffset hwx info regAddr
  putU32LE hwx off newVal

private def rebuildSingleTaskHwx (cm : CompiledMachineProgram)
    (dropAddrs : Array Nat := #[]) (extraPlain : Array RegWrite := #[]) :
    Except String ByteArray := do
  let textBytes ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target textBytes
  let some t := tasks[0]? | throw "no task in compiled HWX"
  let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut kRelocs : Array TaskReloc := #[]
  let mut i := 0
  while i < t.writes.size do
    let w := t.writes[i]!
    match w.barSlot with
    | none =>
      if !dropAddrs.contains w.byteAddr then
        plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot &&
          t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
        let bIdx := bars.size
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regLutBaseLo then
          kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  let td : TaskDesc := {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    header4Override := some (t.header.getD 4 taskHeaderWord4Const)
    isFirst := true
    isLast := true
    liveL2Mask := t.header[7]!
    plainWrites := plain ++ extraPlain
    barWrites := bars
    kernelRelocs := kRelocs
  }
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
  pure emitted.hwx

private def expectVerifyAndMachineReject (label : String) (badHwx : ByteArray)
    (inBytes : Array ByteArray) : Except String Unit := do
  let badInfo ← validateHwx badHwx
  match verifyHwxTasks badHwx badInfo (requireKnownTask := true) with
  | .ok _ => throw s!"{label}: Vane.Verify unexpectedly ACCEPTED tampered HWX"
  | .error _ => pure ()
  match Machine.runBytes badHwx inBytes with
  | .ok _ => throw s!"{label}: Vane.Spec.Machine unexpectedly ACCEPTED tampered HWX"
  | .error _ => pure ()

private def mkPhaseConvAne
    (target : Target) (cin cout h w kh kw sy sx : Nat) (pad : PadMode := .same)
    (mode : Conv3x3Mode := .dense) (bias? : Option ByteArray := none)
    (act : ConvActivation := .none)
    (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false)
    (seed : Nat := 7) : Except String AneProgram := do
  let sh : ConvSpec := {
    kernelSize := if kh == kw then kh else 3
    mode := mode, h := h, w := w, cin := cin, cout := cout
    stride := if sy == sx then sy else 1, pad := pad
    kh? := some kh, kw? := some kw, sy? := some sy, sx? := some sx
    hx := hx, vy := vy, edgePad := edgePad
  }
  validateConvShape sh
  let wBytes := mkF16Bytes (cout * sh.phases * sh.cinW * kh * kw) seed
  let cMode : ConvMode := match mode with | .dense => .dense | .depthwise => .depthwise
  let op : AneOp := .neConv kh kw sy sx pad cMode cin cout (.fp16 wBytes) bias? act none 0 "conv" hx vy edgePad
  pure {
    graph := {
      target := target
      inputs := #[(0, "x", mkTy cin h w)]
      nodes := #[{
        name := "phase_conv"
        op := op
        inputs := #[0]
        outputs := #[(1, mkTy cout sh.outH sh.outW)]
      }]
      outputs := #[1]
    }
  }

/-- Compile `aneIn`, run independent verifier + DAG validator, and check bit-exact
    `Machine.runBytes` == `dagAneSem`. -/
private def checkPhaseConvE2E (label : String) (aneIn : AneProgram) (seed : Nat)
    (checkSim : Bool := true) : Except String (CompiledMachineProgram × ByteArray) := do
  let (_, cm) ← compileAneProgram aneIn .off true
  let _ ← verifyHwxTasks cm.hwx cm.info (requireKnownTask := true)
  let _ ← validateMultiDagHwx aneIn cm.hwx cm.info true
  if h : DagAneProgram aneIn then
    if checkSim then
      let xs := mkDagInputsNonZero aneIn h seed
      let inBytes := (dagAneInputSurfaces aneIn h xs).map bytesOfSurface
      let outBytesArr ← Machine.runBytes cm.hwx inBytes
      if outBytesArr.size != 1 then
        throw s!"{label}: expected 1 output surface, got {outBytesArr.size}"
      let want := expectedDagBytes aneIn h xs
      if outBytesArr[0]! != want then
        throw s!"{label}: Machine.runBytes output differs from dagAneSem"
      pure (cm, outBytesArr[0]!)
    else
      pure (cm, ByteArray.empty)
  else
    throw s!"{label}: aneIn does not satisfy DagAneProgram"

public def runPhaseConvEdgePadTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive matrix: hx=2,vy=1 / hx=1,vy=2 / hx=2,vy=2 (dense & depthwise, 1x1 & 3x3) on H16 & H17
  tasks := tasks.push (fun () => checkOk "c1 positive: phase-conv (hx=2,vy=1 / hx=1,vy=2 / hx=2,vy=2) dense & depthwise 1x1/3x3 bit-exact on H16 & H17" (do
    let cases : Array (String × Nat × Nat × Nat × Nat × Nat × Nat × Conv3x3Mode × Nat × Nat × Bool) := #[
      ("1x1_dense_hx2_vy1",  4, 8, 5, 6, 1, 1, .dense,     2, 1, true),
      ("1x1_dense_hx1_vy2",  4, 8, 5, 6, 1, 1, .dense,     1, 2, true),
      ("1x1_dense_hx2_vy2",  4, 8, 5, 6, 1, 1, .dense,     2, 2, true),
      ("3x3_dense_hx2_vy1",  4, 6, 6, 7, 3, 3, .dense,     2, 1, true),
      ("3x3_dense_hx1_vy2",  4, 6, 6, 7, 3, 3, .dense,     1, 2, false),
      ("3x3_dense_hx2_vy2",  4, 8, 6, 7, 3, 3, .dense,     2, 2, true),
      ("3x3_dw_hx2_vy1",     8, 8, 6, 6, 3, 3, .depthwise, 2, 1, true),
      ("3x3_dw_hx1_vy2",     8, 8, 6, 6, 3, 3, .depthwise, 1, 2, false),
      ("3x3_dw_hx2_vy2",     8, 8, 6, 6, 3, 3, .depthwise, 2, 2, true)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (name, cin, cout, h, w, kh, kw, mode, hx, vy, hasBias) in cases do
        let bias? := if hasBias then some (mkF16Bytes (cout * hx * vy) (cin + cout + hx * 3 + vy)) else none
        let ane ← mkPhaseConvAne tgt cin cout h w kh kw 1 1 .same mode bias? .none hx vy false (cin * 7 + hx * 13 + vy)
        let (cm, _) ← checkPhaseConvE2E s!"{tgt.name}_{name}" ane (cin + hx + vy)
        let ws ← decodeTaskWrites cm.hwx cm.info
        let cfg ← requireRegVal ws regConvCfg "convCfg"
        let decHx := (← decodeFieldChecked convCfgLayout cfg "hx").toNat
        let decVy := (← decodeFieldChecked convCfgLayout cfg "vy").toNat
        if decHx != hx || decVy != vy then
          throw s!"{tgt.name}_{name}: convCfg hx={decHx}, vy={decVy} != ({hx}, {vy})"
        let wout := (← decodeFieldChecked (dim16Layout "Wout") (← requireRegVal ws regWout "Wout") "val").toNat
        let hout := (← decodeFieldChecked (dim16Layout "Hout") (← requireRegVal ws regHout "Hout") "val").toNat
        if wout != w || hout != h then
          throw s!"{tgt.name}_{name}: Wout/Hout ({hout}x{wout}) != query dims ({h}x{w})"
    pure ()
  ))

  -- 2. Positive: Cout=1 with per-phase biasInKernel vs unbiased scalarBias + broadcast scalarBias
  tasks := tasks.push (fun () => checkOk "c1 positive: Cout=1 phase-conv per-phase biasInKernel, unbiased scalarBias=0, and scalarBias broadcast on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      -- 2a. Cout=1 with 4 distinct per-phase biases -> biasInKernel=1, regScalarBias omitted
      let perPhaseBiases : Array UInt16 := #[0x3800, 0xbc00, 0x4000, 0xb400] -- 0.5, -1.0, 2.0, -0.25
      let mut bBytes := ByteArray.emptyWithCapacity 8
      for b in perPhaseBiases do bBytes := pushU16LE bBytes b
      let aneB ← mkPhaseConvAne tgt 4 1 5 6 3 3 1 1 .same .dense (some bBytes) .none 2 2 false 31
      let (cmB, outB) ← checkPhaseConvE2E s!"{tgt.name}_c1_biasInKern" aneB 19
      let wsB ← decodeTaskWrites cmB.hwx cmB.info
      let neOpB ← requireRegVal wsB regNeOp "neOp"
      let bikB := (← decodeFieldChecked neOpLayout neOpB "biasInKernel").toNat
      if bikB != 1 then
        throw s!"{tgt.name}_c1_biasInKern: expected biasInKernel=1, got {bikB}"
      if (findRegVal? wsB regScalarBias).isSome then
        throw s!"{tgt.name}_c1_biasInKern: expected regScalarBias omitted when biasInKernel=1"

      -- 2b. Cout=1 unbiased -> biasInKernel=0, regScalarBias=0
      let aneU ← mkPhaseConvAne tgt 4 1 5 6 3 3 1 1 .same .dense none .none 2 2 false 31
      let (cmU, outU) ← checkPhaseConvE2E s!"{tgt.name}_c1_unbiased" aneU 19
      let wsU ← decodeTaskWrites cmU.hwx cmU.info
      let neOpU ← requireRegVal wsU regNeOp "neOp"
      let bikU := (← decodeFieldChecked neOpLayout neOpU "biasInKernel").toNat
      if bikU != 0 then
        throw s!"{tgt.name}_c1_unbiased: expected biasInKernel=0, got {bikU}"
      let sbU ← requireRegVal wsU regScalarBias "scalarBias"
      if sbU != 0 then
        throw s!"{tgt.name}_c1_unbiased: expected scalarBias=0, got {toHex sbU.toNat}"
      if outB == outU then
        throw s!"{tgt.name}_c1: biased and unbiased phase-conv outputs unexpectedly equal"

      -- 2c. Hardware-verified scalarBias broadcast: patch 0x490c = 0x3c00 (1.0) on unbiased Cout=1 hx=2,vy=2
      let broadcastHwx ← patchReg cmU.hwx cmU.info regScalarBias 0x3c00
      let broadcastInfo ← validateHwx broadcastHwx
      let _ ← verifyHwxTasks broadcastHwx broadcastInfo (requireKnownTask := true)
      let mut bcastBytes := ByteArray.emptyWithCapacity 8
      for _ in [:4] do bcastBytes := pushU16LE bcastBytes 0x3c00
      let aneRef ← mkPhaseConvAne tgt 4 1 5 6 3 3 1 1 .same .dense (some bcastBytes) .none 2 2 false 31
      if hU : DagAneProgram aneU then
        if hRef : DagAneProgram aneRef then
          let xsU := mkDagInputsNonZero aneU hU 19
          let xsRef := mkDagInputsNonZero aneRef hRef 19
          let inBytes := (dagAneInputSurfaces aneU hU xsU).map bytesOfSurface
          let gotArr ← Machine.runBytes broadcastHwx inBytes
          let want := expectedDagBytes aneRef hRef xsRef
          if gotArr[0]! != want then
            throw s!"{tgt.name}_c1_sbBroadcast: scalarBias broadcast output differs from [1,1,1,1] per-phase bias"
        else throw "aneRef not DagAneProgram"
      else throw "aneU not DagAneProgram"
    pure ()
  ))

  -- 3. Positive: Cout=64 with hx=2, vy=2 enforces lane cap ocg <= 2 (16 lanes)
  tasks := tasks.push (fun () => checkOk "c1 positive: Cout=64 phase-conv (hx=2,vy=2) selects ocg=2 (16 lanes) bit-exact on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let biasBytes := mkF16Bytes (64 * 4) 41
      let ane ← mkPhaseConvAne tgt 4 64 4 4 1 1 1 1 .same .dense (some biasBytes) .relu 2 2 false 43
      let (cm, _) ← checkPhaseConvE2E s!"{tgt.name}_c64_hx2_vy2" ane 23
      let ws ← decodeTaskWrites cm.hwx cm.info
      let nt ← requireRegVal ws regNeTile "neTile"
      let ocg := (← decodeFieldChecked neTileLayout nt "ocg").toNat
      if ocg != 2 then
        throw s!"{tgt.name}_c64_hx2_vy2: expected ocg=2 (16 lanes), got ocg={ocg}"
      if ((1 : Nat) <<< ocg) * 4 > 16 then
        throw s!"{tgt.name}_c64_hx2_vy2: lane cap violated"
    pure ()
  ))

  -- 4. Positive: Fused ReLU and fused 128B LUT (relu6 & gelu) with phase-conv
  tasks := tasks.push (fun () => checkOk "c1 positive: phase-conv (hx=2,vy=2) with fused ReLU and fused 128B LUT (relu6, gelu) bit-exact on H16 & H17" (do
    let acts : Array (String × ConvActivation) := #[
      ("relu", .relu),
      ("relu6", .lut .relu6),
      ("gelu", .lut .gelu)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (aName, act) in acts do
        let biasBytes := mkF16Bytes (8 * 4) 55
        let ane ← mkPhaseConvAne tgt 4 8 4 5 3 3 1 1 .same .dense (some biasBytes) act 2 2 false 57
        let (cm, _) ← checkPhaseConvE2E s!"{tgt.name}_act_{aName}" ane 29
        let ws ← decodeTaskWrites cm.hwx cm.info
        let neOp ← requireRegVal ws regNeOp "neOp"
        let reluBit := (← decodeFieldChecked neOpLayout neOp "relu").toNat
        let lutBit := (← decodeFieldChecked neOpLayout neOp "lut").toNat
        match act with
        | .relu => if reluBit != 1 || lutBit != 0 then throw s!"{tgt.name}_act_{aName}: bad neOp bits"
        | .lut _ => if reluBit != 0 || lutBit != 1 then throw s!"{tgt.name}_act_{aName}: bad neOp bits"
        | .none => pure ()
    pure ()
  ))

  -- 5. Positive: Multi-strip Wo=320 (Wq=160, hx=2), staged dchs=512 geometry check, & default-chooser multi-tile staged (TH < Hq, direct=0)
  tasks := tasks.push (fun () => checkOk "c1 positive: multi-strip Wo=320 bit-exact + staged dchs=512 geometry + multi-tile staged (TH < Hq, direct=0)" (do
    -- 5a. Multi-strip Wo = 320 (Wq = 160, hx = 2, vy = 1) on H16 & H17
    for tgt in #[Target.h16, Target.h17] do
      let ane320 ← mkPhaseConvAne tgt 4 8 4 160 1 1 1 1 .same .dense (some (mkF16Bytes 16 71)) .none 2 1 false 73
      let _ ← checkPhaseConvE2E s!"{tgt.name}_strip_wo320" ane320 31

    -- 5b. Silicon-verified staged non-direct geometry: Wo = 320 (Wq = 160), stripW = 128 (shPref = 0),
    --     shMax = 3 (direct = false on H16), hx = 2 -> dchsBytesConv = 2 * min(320, max(128*2, 32)) = 512.
    let sh320 : ConvSpec := {
      kernelSize := 1, mode := .dense, h := 4, w := 160, cin := 4, cout := 8, hx := 2, vy := 1
    }
    let tStaged : Tiling := {
      logNE := 4, f := 3, fat := 0, ocg := 0, shPref := 0, shMax := 3, tileHeight := 4
    }
    if isDirectConv .h16 sh320 tStaged then
      throw "dchs512_check: expected isDirectConv = false for H16 shMax=3"
    let dchs320 := dchsBytesConv sh320 tStaged
    if dchs320 != 512 then
      throw s!"dchs512_check: expected dchsBytesConv=512 for Wo=320,stripW=128,hx=2, got {dchs320}"
    let resL2 := resL2BytesConv .h16 sh320 tStaged
    if resL2 != 4 * 1 * (8 * 512) then
      throw s!"dchs512_check: expected resL2BytesConv={4 * 8 * 512}, got {resL2}"

    -- 5c. Default-chooser multi-tile staged (direct=0, 1 <= TH < Hq) on H16:
    --     depthwise 3x3 valid Cin=Cout=5632, H=6, W=66 (Hq=4, Wq=64), hx=2, vy=2 forces shPref=4 -> direct=0, TH=1 < 4.
    let aneTile ← mkPhaseConvAne .h16 5632 5632 6 66 3 3 1 1 .valid .depthwise (some (mkF16Bytes (5632 * 4) 79)) .none 2 2 false 83
    let (cmTile, _) ← checkPhaseConvE2E "h16_multitile_staged" aneTile 37 (checkSim := false)
    let wsTile ← decodeTaskWrites cmTile.hwx cmTile.info
    let resCfgT ← requireRegVal wsTile regResCfg "resCfg"
    let dirT := (← decodeFieldChecked resCfgLayout resCfgT "direct").toNat
    let thT := (← decodeFieldChecked (dim16Layout "TH") (← requireRegVal wsTile regTH "TH") "val").toNat
    let dchsT ← requireRegVal wsTile regResChanStride "resChanStride"
    if dirT != 0 then
      throw s!"h16_multitile_staged: expected direct=0, got direct={dirT}"
    if thT == 0 || thT >= 4 then
      throw s!"h16_multitile_staged: expected 1 <= TH < Hq(4), got TH={thT}"
    if dchsT.toNat != 64 then
      throw s!"h16_multitile_staged: expected resChanStride=64, got {dchsT}"
    pure ()
  ))

  -- 6. Positive: L2-resident 2-task DAG (phase-conv -> L2 -> relu) on H16 & H17
  tasks := tasks.push (fun () => checkOk "c1 positive: L2-resident 2-task DAG (phase-conv hx=2,vy=2 -> L2 -> relu) bit-exact on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let cin := 4; let cout := 8; let h := 5; let w := 6; let hx := 2; let vy := 2
      let wBytes := mkF16Bytes (cout * hx * vy * cin * 9) 89
      let bBytes := mkF16Bytes (cout * hx * vy) 91
      let ane : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", mkTy cin h w)]
          nodes := #[
            { name := "pconv"
              op := .neConv 3 3 1 1 .same .dense cin cout (.fp16 wBytes) (some bBytes) .none none 0 "conv3x3" hx vy false
              inputs := #[0]
              outputs := #[(1, mkTy cout (h * vy) (w * hx))] },
            { name := "relu"
              op := .neAct (.act .relu)
              inputs := #[1]
              outputs := #[(2, mkTy cout (h * vy) (w * hx))] }
          ]
          outputs := #[2]
        }
      }
      let (cm, _) ← checkPhaseConvE2E s!"{tgt.name}_l2_dag" ane 41
      let ws0 ← decodeTaskWrites cm.hwx cm.info 0
      let ws1 ← decodeTaskWrites cm.hwx cm.info 1
      let resMode0 := (← requireRegVal ws0 regResCfg "resCfg") &&& 0x3
      let srcMode1 := (← requireRegVal ws1 regSrc1Cfg "src1Cfg") &&& 0x3
      if resMode0 != portModeL2 || srcMode1 != portModeL2 then
        throw s!"{tgt.name}_l2_dag: expected L2 handoff (res0={resMode0}, src1={srcMode1}, want {portModeL2})"
    pure ()
  ))

  -- 7. Positive: edgePad = true (3x3 s=1 & s=2, dense & depthwise, and combined edgePad + phase-conv)
  tasks := tasks.push (fun () => checkOk "c1 positive: edgePad=true (0x4904 bit 18 + 0x4100=8) bit-exact & strictly differs from zero-padding on H16 & H17" (do
    let cases : Array (String × Nat × Nat × Nat × Nat × Nat × Nat × Conv3x3Mode × Nat × Nat) := #[
      ("3x3_s1_dense",       4, 8, 5, 6, 1, 1, .dense,     1, 1),
      ("3x3_s2_dense",       4, 8, 6, 6, 2, 2, .dense,     1, 1),
      ("3x3_s1_dw",          8, 8, 5, 6, 1, 1, .depthwise, 1, 1),
      ("3x3_s1_phase_2x2",   4, 8, 5, 6, 1, 1, .dense,     2, 2)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (name, cin, cout, h, w, sy, sx, mode, hx, vy) in cases do
        let biasBytes := mkF16Bytes (cout * hx * vy) 97
        let aneEdge ← mkPhaseConvAne tgt cin cout h w 3 3 sy sx .same mode (some biasBytes) .none hx vy true 101
        let (cmEdge, outEdge) ← checkPhaseConvE2E s!"{tgt.name}_edge_{name}" aneEdge 47
        let ws ← decodeTaskWrites cmEdge.hwx cmEdge.info
        let neOp ← requireRegVal ws regNeOp "neOp"
        let epBit := (← decodeFieldChecked neOpLayout neOp "edgePad").toNat
        if epBit != 1 then
          throw s!"{tgt.name}_edge_{name}: expected neOp.edgePad=1, got {epBit}"
        let cmpVal ← requireRegVal ws regCmpFlags "cmpFlags"
        if cmpVal != cmpFlagsEdgePad then
          throw s!"{tgt.name}_edge_{name}: expected regCmpFlags=8, got {cmpVal}"
        let neCfg ← requireRegVal ws regNeCfg "neCfg"
        let spBit := (← decodeFieldChecked neCfgQuantLayout neCfg "sparse").toNat
        if spBit != 0 then
          throw s!"{tgt.name}_edge_{name}: expected neCfg.sparse=0 when edgePad=true, got {spBit}"

        -- Compare against edgePad = false on the exact same non-zero border input
        let aneZero ← mkPhaseConvAne tgt cin cout h w 3 3 sy sx .same mode (some biasBytes) .none hx vy false 101
        let (cmZero, outZero) ← checkPhaseConvE2E s!"{tgt.name}_zero_{name}" aneZero 47
        let wsZ ← decodeTaskWrites cmZero.hwx cmZero.info
        if (findRegVal? wsZ regCmpFlags).isSome then
          throw s!"{tgt.name}_zero_{name}: regCmpFlags unexpectedly present when edgePad=false"
        if outEdge == outZero then
          throw s!"{tgt.name}_edge_{name}: edgePad=true output unexpectedly identical to zero-padding"
    pure ()
  ))

  -- 8. Positive: Vane.Graph GraphSpec compilation with hx=2, vy=2, edgePad=true
  tasks := tasks.push (fun () => checkOk "c1 positive: Vane.Graph GraphSpec compiles phase-conv + edgePad to verified HWX" (do
    let cin := 4; let cout := 8; let h := 5; let w := 6; let hx := 2; let vy := 2
    let wBytes := mkF16Bytes (cout * hx * vy * cin * 9) 107
    let bBytes := mkF16Bytes (cout * hx * vy) 109
    let spec : GraphSpec := {
      target := .h16
      inputs := #[{ name := "x", shape := { c := cin, h := h, w := w } }]
      nodes := #[{
        id := "c1_conv"
        inputs := #["x"]
        op := .conv 3 3 .dense cin cout 1 1 .same wBytes (some bBytes) .relu none hx vy true
      }]
    }
    let ane ← graphSpecToAne spec
    let _ ← checkPhaseConvE2E "graph_spec_c1" ane 53
    pure ()
  ))

  -- 9. Negative tamper tests: hx=3, vy=0, lane cap > 16, wide3x3=1 with phase-conv
  tasks := tasks.push (fun () => checkOk "c1 negative: verifier & machine reject hx=3, vy=0, lanes>16 (ocg=3,hx=2,vy=2), and wide3x3=1 with phase-conv" (do
    let aneBase ← mkPhaseConvAne .h16 4 64 4 4 3 3 1 1 .same .dense (some (mkF16Bytes (64 * 4) 113)) .none 2 2 false 115
    let (cmBase, _) ← checkPhaseConvE2E "neg_base" aneBase 59
    let inBytes ←
      if h : DagAneProgram aneBase then
        pure ((dagAneInputSurfaces aneBase h (mkDagInputsNonZero aneBase h 59)).map bytesOfSurface)
      else throw "neg_base not DagAneProgram"
    let ws ← decodeTaskWrites cmBase.hwx cmBase.info
    let origCfg ← requireRegVal ws regConvCfg "convCfg"

    -- 9a. hx = 3 (bits 29:28 = 3)
    let badHx3Cfg : UInt32 := (origCfg &&& ~~~((3 : UInt32) <<< 28)) ||| ((3 : UInt32) <<< 28)
    let badHx3 ← patchReg cmBase.hwx cmBase.info regConvCfg badHx3Cfg
    expectVerifyAndMachineReject "hx=3" badHx3 inBytes

    -- 9b. vy = 0 (bits 31:30 = 0)
    let badVy0Cfg : UInt32 := origCfg &&& ~~~((3 : UInt32) <<< 30)
    let badVy0 ← patchReg cmBase.hwx cmBase.info regConvCfg badVy0Cfg
    expectVerifyAndMachineReject "vy=0" badVy0 inBytes

    -- 9c. (1 <<< effOcg) * hx * vy > 16: tamper ocg from 2 to 3 (8 * 4 = 32 > 16)
    let origTile ← requireRegVal ws regNeTile "neTile"
    let badOcg3Tile : UInt32 := (origTile &&& ~~~(0xf : UInt32)) ||| 3
    let badOcg3 ← patchReg cmBase.hwx cmBase.info regNeTile badOcg3Tile
    expectVerifyAndMachineReject "ocg=3_hx2_vy2_32lanes" badOcg3 inBytes

    -- 9d. wide3x3 = 1 with hx * vy > 1
    let origNeCom ← requireRegVal ws regNeCommon "neCommon"
    let badWideNeCom : UInt32 := origNeCom ||| ((1 : UInt32) <<< 27)
    let badWide ← patchReg cmBase.hwx cmBase.info regNeCommon badWideNeCom
    expectVerifyAndMachineReject "phase_conv_wide3x3=1" badWide inBytes
    pure ()
  ))

  -- 10. Negative tamper tests: edgePad/cmpFlags fail-closed coupling + edgePad with wide3x3=1
  tasks := tasks.push (fun () => checkOk "c1 negative: verifier & machine reject broken edgePad/cmpFlags coupling and edgePad+wide3x3=1" (do
    -- 10a. edgePad bit 18 = 1 without regCmpFlags (tamper edgePad=false binary)
    let aneZero ← mkPhaseConvAne .h16 4 8 5 6 3 3 1 1 .same .dense (some (mkF16Bytes 8 127)) .none 1 1 false 131
    let (cmZero, _) ← checkPhaseConvE2E "neg_edge_base_zero" aneZero 61
    let inBytesZ ←
      if h : DagAneProgram aneZero then
        pure ((dagAneInputSurfaces aneZero h (mkDagInputsNonZero aneZero h 61)).map bytesOfSurface)
      else throw "neg_edge_base_zero not DagAneProgram"
    let wsZ ← decodeTaskWrites cmZero.hwx cmZero.info
    let origNeOpZ ← requireRegVal wsZ regNeOp "neOp"
    let badMissingCmp ← patchReg cmZero.hwx cmZero.info regNeOp (origNeOpZ ||| ((1 : UInt32) <<< 18))
    expectVerifyAndMachineReject "edgePad1_missing_cmpFlags" badMissingCmp inBytesZ

    -- Base edgePad = true binary
    let aneEdge ← mkPhaseConvAne .h16 4 8 5 6 3 3 1 1 .same .dense (some (mkF16Bytes 8 127)) .none 1 1 true 131
    let (cmEdge, _) ← checkPhaseConvE2E "neg_edge_base_true" aneEdge 61
    let inBytesE ←
      if h : DagAneProgram aneEdge then
        pure ((dagAneInputSurfaces aneEdge h (mkDagInputsNonZero aneEdge h 61)).map bytesOfSurface)
      else throw "neg_edge_base_true not DagAneProgram"
    let wsE ← decodeTaskWrites cmEdge.hwx cmEdge.info

    -- 10b. edgePad bit 18 = 1 with wrong regCmpFlags = 4
    let badCmpVal ← patchReg cmEdge.hwx cmEdge.info regCmpFlags 4
    expectVerifyAndMachineReject "edgePad1_cmpFlags4" badCmpVal inBytesE

    -- 10c. regCmpFlags = 8 with edgePad bit 18 = 0
    let origNeOpE ← requireRegVal wsE regNeOp "neOp"
    let badNoEdgeBit ← patchReg cmEdge.hwx cmEdge.info regNeOp (origNeOpE &&& ~~~((1 : UInt32) <<< 18))
    expectVerifyAndMachineReject "cmpFlags8_edgePad0" badNoEdgeBit inBytesE

    -- 10d. edgePad = 1 with wide3x3 = 1
    let origNeComE ← requireRegVal wsE regNeCommon "neCommon"
    let badEdgeWide ← patchReg cmEdge.hwx cmEdge.info regNeCommon (origNeComE ||| ((1 : UInt32) <<< 27))
    expectVerifyAndMachineReject "edgePad1_wide3x3=1" badEdgeWide inBytesE
    pure ()
  ))

  -- 11. Negative tamper & compiler tests: phase-conv + sparse=1, phase-conv + quant, edgePad + quant
  tasks := tasks.push (fun () => checkOk "c1 negative: verifier, machine & compiler reject sparse+phase-conv, quant+phase-conv, and quant+edgePad" (do
    -- 11a. Stride-2 sparse 3x3 binary tampered with hx = 2
    let aneSparse ← mkPhaseConvAne .h16 4 8 6 6 3 3 2 2 .same .dense (some (mkF16Bytes 8 137)) .none 1 1 false 139
    let (cmSparse, _) ← checkPhaseConvE2E "neg_sparse_base" aneSparse 67
    let inBytesS ←
      if h : DagAneProgram aneSparse then
        pure ((dagAneInputSurfaces aneSparse h (mkDagInputsNonZero aneSparse h 67)).map bytesOfSurface)
      else throw "neg_sparse_base not DagAneProgram"
    let wsS ← decodeTaskWrites cmSparse.hwx cmSparse.info
    let origCfgS ← requireRegVal wsS regConvCfg "convCfg"
    let badSparseHx2 : UInt32 := (origCfgS &&& ~~~((3 : UInt32) <<< 28)) ||| ((2 : UInt32) <<< 28)
    let badSparseHwx ← patchReg cmSparse.hwx cmSparse.info regConvCfg badSparseHx2
    expectVerifyAndMachineReject "sparse_with_hx2" badSparseHwx inBytesS

    -- 11b. Quantized int8 3x3 conv: compiler rejects hx=2 and edgePad=true; verifier & machine reject tampered hx=2 & edgePad=1
    let qMeta : QuantWeightSpec := {
      format := .int8
      codes := ByteArray.mk (Array.replicate (8 * 4 * 9) 0x01)
      scales := #[0.0625]
      storedScales := #[0x2c00]
      scalePexp := 0
    }
    let mkQuantAne (hx : Nat) (edgePad : Bool) : AneProgram := {
      graph := {
        target := .h16
        inputs := #[(0, "x", mkTy 4 5 6)]
        nodes := #[{
          name := "qconv"
          op := .neConv 3 3 1 1 .same .dense 4 8 (.quant qMeta) none .none none 0 "qconv" hx 1 edgePad
          inputs := #[0]
          outputs := #[(1, mkTy 8 5 (6 * hx))]
        }]
        outputs := #[1]
      }
    }
    match compileAneProgram (mkQuantAne 2 false) .off true with
    | .ok _ => throw "quant+hx2: compileAneProgram unexpectedly succeeded"
    | .error _ => pure ()
    match compileAneProgram (mkQuantAne 1 true) .off true with
    | .ok _ => throw "quant+edgePad: compileAneProgram unexpectedly succeeded"
    | .error _ => pure ()

    let aneQ := mkQuantAne 1 false
    let (_, cmQ) ← compileAneProgram aneQ .off true
    let inBytesQ := #[bytesOfSurface (surfaceOf { c := 4, h := 5, w := 6 } (mkNonZeroF16Tensor { c := 4, h := 5, w := 6 } 71))]
    let wsQ ← decodeTaskWrites cmQ.hwx cmQ.info
    let origCfgQ ← requireRegVal wsQ regConvCfg "convCfg"
    let badQHx2 ← patchReg cmQ.hwx cmQ.info regConvCfg ((origCfgQ &&& ~~~((3 : UInt32) <<< 28)) ||| ((2 : UInt32) <<< 28))
    expectVerifyAndMachineReject "quant_with_hx2" badQHx2 inBytesQ

    let origNeOpQ ← requireRegVal wsQ regNeOp "neOp"
    let badQEdge ← patchReg cmQ.hwx cmQ.info regNeOp (origNeOpQ ||| ((1 : UInt32) <<< 18))
    expectVerifyAndMachineReject "quant_with_edgePad1" badQEdge inBytesQ
    pure ()
  ))

  -- 12. Negative tamper tests: edgePad=1+sparse=1, Cout=1 phase-conv scalarBias/biasInKernel mismatch, and H17 multi-round phase-conv
  tasks := tasks.push (fun () => checkOk "c1 negative: verifier & machine reject edgePad=1+sparse=1, Cout=1 phase-conv scalarBias mismatches, and H17 multi-round phase-conv" (do
    -- 12a. edgePad=1 + sparse=1 (inject regCmpFlags=8 and set neOp.edgePad=1 on a stride-2 sparse=1 binary)
    let aneSp ← mkPhaseConvAne .h16 4 8 6 6 3 3 2 2 .same .dense (some (mkF16Bytes 8 149)) .none 1 1 false 151
    let (cmSp, _) ← checkPhaseConvE2E "neg_edge_sparse_base" aneSp 73
    let inBytesSp ←
      if h : DagAneProgram aneSp then
        pure ((dagAneInputSurfaces aneSp h (mkDagInputsNonZero aneSp h 73)).map bytesOfSurface)
      else throw "neg_edge_sparse_base not DagAneProgram"
    let withCmpHwx ← rebuildSingleTaskHwx cmSp #[] #[{ byteAddr := regCmpFlags, value := cmpFlagsEdgePad }]
    let withCmpInfo ← validateHwx withCmpHwx
    let wsSp ← decodeTaskWrites withCmpHwx withCmpInfo
    let origNeOpSp ← requireRegVal wsSp regNeOp "neOp"
    let badEdgeSparse ← patchReg withCmpHwx withCmpInfo regNeOp (origNeOpSp ||| ((1 : UInt32) <<< 18))
    expectVerifyAndMachineReject "edgePad1_sparse1" badEdgeSparse inBytesSp

    -- 12b. Cout=1 phase-conv with biasInKernel=1 + spurious regScalarBias injected
    let aneC1B ← mkPhaseConvAne .h16 4 1 5 6 3 3 1 1 .same .dense (some (mkF16Bytes 4 157)) .none 2 2 false 163
    let (cmC1B, _) ← checkPhaseConvE2E "neg_c1_bik_base" aneC1B 79
    let inBytesC1B ←
      if h : DagAneProgram aneC1B then
        pure ((dagAneInputSurfaces aneC1B h (mkDagInputsNonZero aneC1B h 79)).map bytesOfSurface)
      else throw "neg_c1_bik_base not DagAneProgram"
    let badSpuriousSb ← rebuildSingleTaskHwx cmC1B #[] #[{ byteAddr := regScalarBias, value := 0x0000 }]
    expectVerifyAndMachineReject "c1_phase_biasInKernel1_spurious_scalarBias" badSpuriousSb inBytesC1B

    -- 12c. Cout=1 phase-conv with biasInKernel=0 + omitted regScalarBias
    let aneC1U ← mkPhaseConvAne .h16 4 1 5 6 3 3 1 1 .same .dense none .none 2 2 false 163
    let (cmC1U, _) ← checkPhaseConvE2E "neg_c1_unbiased_base" aneC1U 79
    let inBytesC1U ←
      if h : DagAneProgram aneC1U then
        pure ((dagAneInputSurfaces aneC1U h (mkDagInputsNonZero aneC1U h 79)).map bytesOfSurface)
      else throw "neg_c1_unbiased_base not DagAneProgram"
    let badOmittedSb ← rebuildSingleTaskHwx cmC1U #[regScalarBias] #[]
    expectVerifyAndMachineReject "c1_phase_biasInKernel0_omitted_scalarBias" badOmittedSb inBytesC1U

    -- 12d. H17 multi-round phase-conv rejected by chooser, verifier, and machine
    let shMr : ConvSpec := {
      kernelSize := 1, mode := .dense, h := 4, w := 4, cin := 4, cout := 128, hx := 2, vy := 2
    }
    match chooseConvTiling .h17 shMr 0 false with
    | .ok _ => throw "h17_phase_multiround: chooseConvTiling unexpectedly accepted Cout=128 (hx=2,vy=2)"
    | .error _ => pure ()
    let aneH17 ← mkPhaseConvAne .h17 4 64 4 4 1 1 1 1 .same .dense (some (mkF16Bytes (64 * 4) 167)) .none 2 2 false 173
    let (cmH17, _) ← checkPhaseConvE2E "neg_h17_phase_base" aneH17 83
    let inBytesH17 ←
      if h : DagAneProgram aneH17 then
        pure ((dagAneInputSurfaces aneH17 h (mkDagInputsNonZero aneH17 h 83)).map bytesOfSurface)
      else throw "neg_h17_phase_base not DagAneProgram"
    let wsH17 ← decodeTaskWrites cmH17.hwx cmH17.info
    let origNeComH17 ← requireRegVal wsH17 regNeCommon "neCommon"
    -- Reduce F from 4 to 3 (bits 21:19 = 3) so singleCap = 1 <<< (3 + 2) = 32 < Cout=64
    let badFH17 := (origNeComH17 &&& ~~~((7 : UInt32) <<< 19)) ||| ((3 : UInt32) <<< 19)
    let badMultiRoundHwx ← patchReg cmH17.hwx cmH17.info regNeCommon badFH17
    expectVerifyAndMachineReject "h17_phase_multiround_cout64_cap32" badMultiRoundHwx inBytesH17
    pure ()
  ))

  runTasks parallel tasks

end PhaseConvEdgePadTests
