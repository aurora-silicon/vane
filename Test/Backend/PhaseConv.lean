module

public import Test.Harness
import Test.Verified.Common
import Vane.Backend.LayoutSelect
import Vane.IR.Validate
import Vane.Spec.MachineMicroOp
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Conv
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open VerifiedTests

/-!
# `CoreOp.phaseConv` End-to-End Backend Lowering, SOK Splitting & 0-ULP Tests

Exercises `CoreOp.phaseConv` end-to-end through:
`validateGraph` → `lowerCoreToAne` (with `validateCoreToAne`) → `compileAneProgram`
(with `channelSplitPass`, `planMemory`, `syncAndEmit`, `verifyHwxTasksWithFootprints`,
`validateMultiDagHwx`) → `runProgramConcurrent` bit-for-bit (0 ULP) against `evalCoreFp16Outputs`
(`coreFp16Sem`) on both `Target.h16` and `Target.h17`.
-/

namespace PhaseConvTests

private def decodeTask0Writes (cm : CompiledMachineProgram) : Except String (Array DecodedWrite) := do
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target text
  let some t0 := tasks[0]? | throw "no tasks in decoded task stream"
  pure t0.writes

private def requireReg (ws : Array DecodedWrite) (addr : Nat) (lbl : String) : Except String UInt32 :=
  match ws.find? (·.byteAddr == addr) with
  | some w => pure w.value
  | none => throw s!"missing register {lbl} ({toHex addr})"

private def mkPhaseConvGraph4D
    (tgt : Target) (cin cout h w kh kw sy sx : Nat) (pads : Array Nat)
    (groups hx vy : Nat) (edgePad : Bool)
    (wBytes : ByteArray) (bBytes? : Option ByteArray)
    (act : ConvActivation := .none) : SSAGraph CoreOp :=
  let isDw := !(kh == 1 && kw == 1 && sy == 1 && sx == 1) && groups == cin && cout == cin && cin > 1
  let cinW := if isDw then 1 else cin
  let phases := hx * vy
  let totalLanes := cout * phases
  let pt := pads.getD 0 0; let pl := pads.getD 1 0
  let pb := pads.getD 2 0; let pr := pads.getD 3 0
  let hq := (h + pt + pb - kh) / sy + 1
  let wq := (w + pl + pr - kw) / sx + 1
  let inTy := mkTy cin h w
  let outTy := mkTy cout (hq * vy) (wq * hx)
  let wTy : TensorType := { shape := #[totalLanes, cinW, kh, kw], dtype := .fp16 }
  let wNode : IRNode CoreOp := {
    name := "w"
    op := .const (.fp16 wBytes)
    inputs := #[]
    outputs := #[(1, wTy)]
  }
  match bBytes? with
  | none =>
    {
      target := tgt
      inputs := #[(0, "x", inTy)]
      nodes := #[
        wNode,
        {
          name := "pconv"
          op := .phaseConv kh kw sy sx pads groups hx vy edgePad false act
          inputs := #[0, 1]
          outputs := #[(2, outTy)]
        }
      ]
      outputs := #[2]
    }
  | some bb =>
    let bTy : TensorType := { shape := #[totalLanes], dtype := .fp16 }
    {
      target := tgt
      inputs := #[(0, "x", inTy)]
      nodes := #[
        wNode,
        {
          name := "b"
          op := .const (.fp16 bb)
          inputs := #[]
          outputs := #[(2, bTy)]
        },
        {
          name := "pconv"
          op := .phaseConv kh kw sy sx pads groups hx vy edgePad true act
          inputs := #[0, 1, 2]
          outputs := #[(3, outTy)]
        }
      ]
      outputs := #[3]
    }

private def mkPhaseConvGraph3D
    (tgt : Target) (cin cout w kw sx : Nat) (pl pr : Nat)
    (groups hx : Nat) (edgePad : Bool)
    (wBytes : ByteArray) (bBytes? : Option ByteArray)
    (act : ConvActivation := .none) : SSAGraph CoreOp :=
  let isDw := !(kw == 1 && sx == 1) && groups == cin && cout == cin && cin > 1
  let cinW := if isDw then 1 else cin
  let totalLanes := cout * hx
  let wq := (w + pl + pr - kw) / sx + 1
  let inTy := mkTy3D 1 cin w
  let outTy := mkTy3D 1 cout (wq * hx)
  let wTy : TensorType := { shape := #[totalLanes, cinW, 1, kw], dtype := .fp16 }
  let pads : Array Nat := #[0, pl, 0, pr]
  let wNode : IRNode CoreOp := {
    name := "w"
    op := .const (.fp16 wBytes)
    inputs := #[]
    outputs := #[(1, wTy)]
  }
  match bBytes? with
  | none =>
    {
      target := tgt
      inputs := #[(0, "x", inTy)]
      nodes := #[
        wNode,
        {
          name := "pconv3d"
          op := .phaseConv 1 kw 1 sx pads groups hx 1 edgePad false act
          inputs := #[0, 1]
          outputs := #[(2, outTy)]
        }
      ]
      outputs := #[2]
    }
  | some bb =>
    let bTy : TensorType := { shape := #[totalLanes], dtype := .fp16 }
    {
      target := tgt
      inputs := #[(0, "x", inTy)]
      nodes := #[
        wNode,
        {
          name := "b"
          op := .const (.fp16 bb)
          inputs := #[]
          outputs := #[(2, bTy)]
        },
        {
          name := "pconv3d"
          op := .phaseConv 1 kw 1 sx pads groups hx 1 edgePad true act
          inputs := #[0, 1, 2]
          outputs := #[(3, outTy)]
        }
      ]
      outputs := #[3]
    }

/-- Full 0-ULP CoreOp → AneProgram → verified HWX → `runProgramConcurrent` vs `coreFp16Sem` check. -/
private def checkPhaseConvCoreE2E
    (label : String) (g : SSAGraph CoreOp) (seed : Nat)
    (checkDirectUnmemo : Bool := true) :
    Except String (AneProgram × AneProgram × CompiledMachineProgram × Machine.Surface UInt16) := do
  validateGraph g
  let aneProg ← lowerCoreToAne g {}
  let (aneOut, cm) ← compileAneProgram aneProg .off true
  let (summary, fps) ← verifyHwxTasksWithFootprints cm.hwx cm.info true
  if summary.total != cm.verifySummary.total || fps.size != cm.verifySummary.total then
    throw s!"{label}: verifyHwxTasksWithFootprints summary/fps mismatch"
  if hCore : MultiCoreDagGraph g then
    let desc := multiCoreDagDesc g hCore
    let env ← mkCoreEnv g seed desc.needsInputNeNorm
    let some ysCore :=
      if checkDirectUnmemo then evalCoreFp16Outputs g env else evalGraphOutputsMemo g env
      | throw s!"{label}: coreFp16Sem evaluation failed"
    let outs := multiCoreDagOuts g hCore
    if hLen : ysCore.length = outs.size then
      let some inSurfs := multiCoreHwxInputSurfaces g hCore env
        | throw s!"{label}: multiCoreHwxInputSurfaces failed"
      let tr := seqTrace cm.verifySummary.total
      let concSurfs ← runProgramConcurrent cm.hwx cm.info inSurfs tr
      if concSurfs.size != 1 then
        throw s!"{label}: runProgramConcurrent returned {concSurfs.size} surfaces, expected 1"
      let yHwx := concSurfs[0]!
      let seqSurfs ← Machine.runProgram cm.hwx cm.info inSurfs
      if seqSurfs != #[yHwx] then
        throw s!"{label}: runProgramConcurrent != Machine.runProgram"
      for hOi : oi in [:outs.size] do
        let outSpec := outs[oi]
        let yCore := ysCore[oi]'(hLen.symm ▸ hOi.upper)
        let d := outSpec.dims
        let byteOff := packedOutOffset outs oi
        if hsh : logicalToDims? yCore.shape = some d then
          for ch in [:d.c] do
            for r in [:d.h] do
              for col in [:d.w] do
                if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
                  let chF : Fin d.c := ⟨ch, hc.1⟩
                  let rF : Fin d.h := ⟨r, hc.2.1⟩
                  let colF : Fin d.w := ⟨col, hc.2.2⟩
                  let got := elemAt d byteOff yHwx chF rF colF
                  let want := yCore.data ⟨flatIdx4D d ch r col, flatIdx4D_lt_of_logicalToDims hsh chF rF colF⟩
                  if got != some want then
                    throw s!"{label}: 0-ULP mismatch at out[{oi}]({ch},{r},{col}): got={repr got}, want={repr (some want)}"
        else
          throw s!"{label}: output[{oi}] shape {yCore.shape} incompatible with {repr d}"
      pure (aneProg, aneOut, cm, yHwx)
    else
      throw s!"{label}: coreFp16Sem output count {ysCore.length} != {outs.size}"
  else
    throw s!"{label}: graph failed MultiCoreDagGraph"

/-- Build depthwise `1×3` nearest-2× weights `[C*4, 1, 1, 3]` selecting center tap `1` (1.0). -/
private def mkNearest1x3Weights (c : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 * c * 4 * 3)
  for _ in [:c * 4] do
    out := pushU16LE out 0x0000
    out := pushU16LE out 0x3c00
    out := pushU16LE out 0x0000
  return out

/-- Build depthwise `3×3` bilinear-2× dyadic weights `[C*4, 1, 3, 3]` (9/16, 3/16, 3/16, 1/16). -/
private def mkBilinear3x3Weights (c : Nat) : ByteArray := Id.run do
  let w9 : UInt16 := 0x3880 -- 9/16 = 0.5625
  let w3 : UInt16 := 0x3200 -- 3/16 = 0.1875
  let w1 : UInt16 := 0x2c00 -- 1/16 = 0.0625
  let z  : UInt16 := 0x0000
  -- Phase (py, px) in (0,0), (0,1), (1,0), (1,1)
  let phaseKernels : Array (Array UInt16) := #[
    #[w1, w3, z,  w3, w9, z,  z,  z,  z ],
    #[z,  w3, w1, z,  w9, w3, z,  z,  z ],
    #[z,  z,  z,  w3, w9, z,  w1, w3, z ],
    #[z,  z,  z,  z,  w9, w3, z,  w3, w1]
  ]
  let mut out := ByteArray.emptyWithCapacity (2 * c * 4 * 9)
  for _ in [:c] do
    for p in [:4] do
      for w in phaseKernels[p]! do
        out := pushU16LE out w
  return out

public def runPhaseConvTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Depthwise 1x3 nearest-2x (hx=2, vy=2, edgePad=false, C=32 and C=128) on H16 & H17
  tasks := tasks.push (fun () => checkOk "phaseConv: depthwise 1x3 nearest-2x (hx=2, vy=2, edgePad=false, C=32 & C=128) 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      for c in #[32, 128] do
        let wBytes := mkNearest1x3Weights c
        let g := mkPhaseConvGraph4D tgt c c 4 6 1 3 1 1 #[0, 1, 0, 1] c 2 2 false wBytes none
        let (_, _, cm, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_dw_nearest_c{c}" g (11 + c)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}_dw_nearest_c{c}: expected 1 task, got {cm.verifySummary.total}"
        let ws ← decodeTask0Writes cm
        let cfg ← requireReg ws regConvCfg "convCfg"
        let dhx := (← decodeFieldChecked convCfgLayout cfg "hx").toNat
        let dvy := (← decodeFieldChecked convCfgLayout cfg "vy").toNat
        if dhx != 2 || dvy != 2 then
          throw s!"{tgt.name}_dw_nearest_c{c}: expected hx=2, vy=2, got ({dhx}, {dvy})"
    pure ()
  ))

  -- 2. Depthwise 3x3 bilinear-2x (hx=2, vy=2, edgePad=true, C=16 and C=64) on H16 & H17
  tasks := tasks.push (fun () => checkOk "phaseConv: depthwise 3x3 bilinear-2x (hx=2, vy=2, edgePad=true, C=16 & C=64) 0-ULP & differs from zero-pad on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      for c in #[16, 64] do
        let wBytes := mkBilinear3x3Weights c
        let gEdge := mkPhaseConvGraph4D tgt c c 5 6 3 3 1 1 #[1, 1, 1, 1] c 2 2 true wBytes none
        let (_, _, cmE, yEdge) ← checkPhaseConvCoreE2E s!"{tgt.name}_dw_bilin_c{c}" gEdge (23 + c)
        if cmE.verifySummary.total != 1 then
          throw s!"{tgt.name}_dw_bilin_c{c}: expected 1 task, got {cmE.verifySummary.total}"
        let wsE ← decodeTask0Writes cmE
        let epBit := (← decodeFieldChecked neOpLayout (← requireReg wsE regNeOp "neOp") "edgePad").toNat
        if epBit != 1 then
          throw s!"{tgt.name}_dw_bilin_c{c}: expected neOp.edgePad=1, got {epBit}"
        let cmpW ← requireReg wsE regCmpFlags "cmpFlags"
        if cmpW != cmpFlagsEdgePad then
          throw s!"{tgt.name}_dw_bilin_c{c}: expected cmpFlags=8, got {cmpW}"
        -- Verify strict difference from edgePad=false on same input
        let gZero := mkPhaseConvGraph4D tgt c c 5 6 3 3 1 1 #[1, 1, 1, 1] c 2 2 false wBytes none
        let (_, _, _, yZero) ← checkPhaseConvCoreE2E s!"{tgt.name}_dw_bilin_zero_c{c}" gZero (23 + c)
        if yEdge == yZero then
          throw s!"{tgt.name}_dw_bilin_c{c}: edgePad=true output unexpectedly identical to zero-padding"
    pure ()
  ))

  -- 3. Dense 2x2 & 3x3 phase-conv across (hx, vy) in {(2,1), (1,2), (2,2)}, Cout=1 per-phase bias, Cout=16, Cout=64
  tasks := tasks.push (fun () => checkOk "phaseConv: dense 2x2/3x3 (hx,vy) in {(2,1),(1,2),(2,2)}, Cout=1 per-phase bias vs unbiased, Cout=16 & Cout=64 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. (hx, vy) in {(2,1), (1,2), (2,2)} with 2x2 (pt=1,pl=1) and 3x3 kernels
      let geomCases : Array (String × Nat × Nat × Nat × Nat × Array Nat × Nat × Nat × Bool × Bool) := #[
        ("2x2_hx2_vy1", 4, 8,  2, 2, #[1, 1, 0, 0], 2, 1, false, true),
        ("2x2_hx1_vy2", 4, 8,  2, 2, #[1, 1, 0, 0], 1, 2, false, false),
        ("2x2_hx2_vy2", 4, 16, 2, 2, #[1, 1, 0, 0], 2, 2, false, true),
        ("3x3_hx2_vy1", 4, 16, 3, 3, #[1, 1, 1, 1], 2, 1, true,  true),
        ("3x3_hx1_vy2", 4, 16, 3, 3, #[1, 1, 1, 1], 1, 2, true,  false),
        ("3x3_hx2_vy2_c64", 4, 64, 3, 3, #[1, 1, 1, 1], 2, 2, false, true)
      ]
      for (tag, cin, cout, kh, kw, pads, hx, vy, edgePad, hasBias) in geomCases do
        let phases := hx * vy
        let wBytes := mkF16Bytes (cout * phases * cin * kh * kw) (cin + cout + hx * 5 + vy * 7)
        let bBytes? := if hasBias then some (mkF16Bytes (cout * phases) (cout + hx * 3 + vy)) else none
        let g := mkPhaseConvGraph4D tgt cin cout 4 5 kh kw 1 1 pads 1 hx vy edgePad wBytes bBytes?
        let (_, _, cm, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_{tag}" g (37 + cout + hx + vy)
        if cm.verifySummary.total != 1 then
          throw s!"{tgt.name}_{tag}: expected single task, got {cm.verifySummary.total}"

      -- 3b. Cout=1 with 4 distinct per-phase biases (biasInKernel=1, regScalarBias omitted) vs unbiased
      let wC1 := mkF16Bytes (1 * 4 * 4 * 9) 51
      let mut bC1 := ByteArray.emptyWithCapacity 8
      for b in (#[0x3800, 0xbc00, 0x4000, 0xb400] : Array UInt16) do
        bC1 := pushU16LE bC1 b
      let gC1B := mkPhaseConvGraph4D tgt 4 1 4 5 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false wC1 (some bC1)
      let (_, _, cmC1B, yC1B) ← checkPhaseConvCoreE2E s!"{tgt.name}_c1_perphase_bias" gC1B 61
      let wsC1B ← decodeTask0Writes cmC1B
      let bikB := (← decodeFieldChecked neOpLayout (← requireReg wsC1B regNeOp "neOp") "biasInKernel").toNat
      if bikB != 1 then
        throw s!"{tgt.name}_c1_perphase_bias: expected biasInKernel=1, got {bikB}"
      if (wsC1B.find? (·.byteAddr == regScalarBias)).isSome then
        throw s!"{tgt.name}_c1_perphase_bias: expected regScalarBias omitted when biasInKernel=1"

      let gC1U := mkPhaseConvGraph4D tgt 4 1 4 5 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false wC1 none
      let (_, _, cmC1U, yC1U) ← checkPhaseConvCoreE2E s!"{tgt.name}_c1_unbiased" gC1U 61
      let wsC1U ← decodeTask0Writes cmC1U
      let bikU := (← decodeFieldChecked neOpLayout (← requireReg wsC1U regNeOp "neOp") "biasInKernel").toNat
      if bikU != 0 then
        throw s!"{tgt.name}_c1_unbiased: expected biasInKernel=0, got {bikU}"
      if yC1B == yC1U then
        throw s!"{tgt.name}_c1: biased and unbiased phase-conv outputs unexpectedly equal"

      -- 3c. Cout=1 with hx=1, vy=1 scalar bias (biasInKernel=0, regScalarBias present)
      let wC1S := mkF16Bytes (1 * 1 * 4 * 9) 67
      let bC1S := pushU16LE ByteArray.empty 0x3c00
      let gC1S := mkPhaseConvGraph4D tgt 4 1 4 5 3 3 1 1 #[1, 1, 1, 1] 1 1 1 true wC1S (some bC1S)
      let (_, _, cmC1S, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_c1_scalar_bias" gC1S 71
      let wsC1S ← decodeTask0Writes cmC1S
      let bikS := (← decodeFieldChecked neOpLayout (← requireReg wsC1S regNeOp "neOp") "biasInKernel").toNat
      if bikS != 0 then
        throw s!"{tgt.name}_c1_scalar_bias: expected biasInKernel=0, got {bikS}"
      let sbS ← requireReg wsC1S regScalarBias "scalarBias"
      if sbS != 0x3c00 then
        throw s!"{tgt.name}_c1_scalar_bias: expected scalarBias=0x3c00, got {toHex sbS.toNat}"
    pure ()
  ))

  -- 4. Dense phase-conv SOK channel splitting (Cout=96/97/128 for phases=4, Cout=160 for phases=2, edgePad=true SOK, 1x1 SOK, and intermediate Pattern 1A zero-copy SOK)
  tasks := tasks.push (fun () => checkOk "phaseConv: SOK channel splitting (Cout=96/97/128 hx=vy=2, Cout=160 hx=2/vy=1, edgePad=true, 1x1, and intermediate zero-copy) 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      -- 4a. 3x3 dense hx=2, vy=2, Cout=96 (exceeds 64 single-task cap -> 2 SOK slices + sok_concat)
      let w96 := mkF16Bytes (96 * 4 * 4 * 9) 81
      let b96 := mkF16Bytes (96 * 4) 83
      let g96 := mkPhaseConvGraph4D tgt 4 96 3 4 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false w96 (some b96)
      let (_, _, cm96, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_3x3_c96" g96 89 (checkDirectUnmemo := false)
      if cm96.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_3x3_c96: expected SOK split (>1 task), got {cm96.verifySummary.total}"

      -- 4b. 3x3 dense hx=2, vy=2, edgePad=true, Cout=128
      let w128 := mkF16Bytes (128 * 4 * 4 * 9) 91
      let b128 := mkF16Bytes (128 * 4) 93
      let g128 := mkPhaseConvGraph4D tgt 4 128 3 4 3 3 1 1 #[1, 1, 1, 1] 1 2 2 true w128 (some b128)
      let (_, _, cm128, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_3x3_edge_c128" g128 97 (checkDirectUnmemo := false)
      if cm128.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_3x3_edge_c128: expected SOK split (>1 task), got {cm128.verifySummary.total}"

      -- 4c. 2x2 dense hx=2, vy=1 (phases=2), Cout=160 (exceeds 128 single-task cap -> SOK split)
      let w160 := mkF16Bytes (160 * 2 * 4 * 4) 101
      let g160 := mkPhaseConvGraph4D tgt 4 160 3 4 2 2 1 1 #[1, 1, 0, 0] 1 2 1 false w160 none
      let (_, _, cm160, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_2x2_c160" g160 103 (checkDirectUnmemo := false)
      if cm160.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_2x2_c160: expected SOK split (>1 task), got {cm160.verifySummary.total}"

      -- 4d. 1x1 dense hx=2, vy=2, Cout=96 (phase-conv 1x1 SOK split)
      let w1x1 := mkF16Bytes (96 * 4 * 4 * 1) 107
      let b1x1 := mkF16Bytes (96 * 4) 109
      let g1x1 := mkPhaseConvGraph4D tgt 4 96 3 4 1 1 1 1 #[0, 0, 0, 0] 1 2 2 false w1x1 (some b1x1)
      let (_, _, cm1x1, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_1x1_c96" g1x1 113 (checkDirectUnmemo := false)
      if cm1x1.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_1x1_c96: expected SOK split (>1 task), got {cm1x1.verifySummary.total}"

      -- 4e. Intermediate SOK-split phase-conv (Cout=96, hx=2, vy=2) -> downstream PE abs (Pattern 1A zero-copy SOK in scratch: 2 conv + 1 pe = 3 tasks!)
      let gInter : SSAGraph CoreOp := {
        target := tgt
        inputs := #[(0, "x", mkTy 4 3 4)]
        nodes := #[
          { name := "w", op := .const (.fp16 w96), inputs := #[], outputs := #[(1, { shape := #[96 * 4, 4, 3, 3], dtype := .fp16 })] },
          { name := "b", op := .const (.fp16 b96), inputs := #[], outputs := #[(2, { shape := #[96 * 4], dtype := .fp16 })] },
          { name := "pconv", op := .phaseConv 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false true .none, inputs := #[0, 1, 2], outputs := #[(3, mkTy 96 6 8)] },
          { name := "abs", op := .elemUnary .abs, inputs := #[3], outputs := #[(4, mkTy 96 6 8)] }
        ]
        outputs := #[4]
      }
      let (_, _, cmInter, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_inter_c96" gInter 127 (checkDirectUnmemo := false)
      if cmInter.verifySummary.total != 3 then
        throw s!"{tgt.name}_sok_inter_c96: expected 3 tasks (2 zero-copy SOK slices + 1 PE abs), got {cmInter.verifySummary.total}"

      -- 4f. 3x3 dense hx=2, vy=2, non-divisible Cout=97 (uneven SOK slices 49 + 48 + sok_concat)
      let w97 := mkF16Bytes (97 * 4 * 4 * 9) 129
      let b97 := mkF16Bytes (97 * 4) 131
      let g97 := mkPhaseConvGraph4D tgt 4 97 3 4 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false w97 (some b97)
      let (_, _, cm97, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_3x3_c97" g97 137 (checkDirectUnmemo := false)
      if cm97.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_3x3_c97: expected SOK split (>1 task), got {cm97.verifySummary.total}"
    pure ()
  ))

  -- 5. 3D [1, C, W] phase-conv (hx=2, vy=1, kh=1, kw=3) dense & depthwise on H16 & H17
  tasks := tasks.push (fun () => checkOk "phaseConv: 3D [1, C, W] phase-conv (hx=2, vy=1, kh=1, kw=3) dense & depthwise 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      -- Dense 3D with bias
      let wD := mkF16Bytes (12 * 2 * 6 * 3) 131
      let bD := mkF16Bytes (12 * 2) 137
      let gD := mkPhaseConvGraph3D tgt 6 12 11 3 1 1 1 1 2 false wD (some bD)
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_3d_dense" gD 139

      -- Depthwise 3D with edgePad=true
      let wDw := mkF16Bytes (16 * 2 * 1 * 3) 149
      let gDw := mkPhaseConvGraph3D tgt 16 16 11 3 1 1 1 16 2 true wDw none
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_3d_dw_edge" gDw 151
    pure ()
  ))

  -- 6. Wide Wout=320 multi-strip phase-conv (hx=2, vy=2, edgePad=true) on H16 & H17
  tasks := tasks.push (fun () => checkOk "phaseConv: wide Wout=320 multi-strip phase-conv (hx=2, vy=2, edgePad=true) dense & depthwise 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      -- Depthwise bilinear 3x3 on Win=160 -> Wout=320
      let wDw := mkBilinear3x3Weights 8
      let gDw := mkPhaseConvGraph4D tgt 8 8 4 160 3 3 1 1 #[1, 1, 1, 1] 8 2 2 true wDw none
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_wide320_dw" gDw 157 (checkDirectUnmemo := false)

      -- Dense 3x3 on Win=160 -> Wout=320 with bias
      let wD := mkF16Bytes (8 * 4 * 4 * 9) 163
      let bD := mkF16Bytes (8 * 4) 167
      let gD := mkPhaseConvGraph4D tgt 4 8 3 160 3 3 1 1 #[1, 1, 1, 1] 1 2 2 true wD (some bD)
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_wide320_dense" gD 173 (checkDirectUnmemo := false)
    pure ()
  ))

  -- 7. Phase-conv with fused relu and fused 128B LUT (leakyRelu / silu) on H16 & H17
  tasks := tasks.push (fun () => checkOk "phaseConv: fused relu and fused 128B LUT (leakyRelu & silu), including Cout=1 and SOK-split Cout=96, 0-ULP on H16 & H17" (do
    for tgt in #[Target.h16, Target.h17] do
      let wDense := mkF16Bytes (8 * 4 * 4 * 9) 179
      let bDense := mkF16Bytes (8 * 4) 181
      -- 7a. Fused relu (dense, edgePad=true)
      let gRelu := mkPhaseConvGraph4D tgt 4 8 4 5 3 3 1 1 #[1, 1, 1, 1] 1 2 2 true wDense (some bDense) .relu
      let (_, _, cmRelu, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_fused_relu" gRelu 191
      let wsRelu ← decodeTask0Writes cmRelu
      let reluBit := (← decodeFieldChecked neOpLayout (← requireReg wsRelu regNeOp "neOp") "relu").toNat
      if reluBit != 1 then
        throw s!"{tgt.name}_fused_relu: expected neOp.relu=1, got {reluBit}"

      -- 7b. Fused 128B LUT leakyRelu (dense, hx=2, vy=2)
      let gLeaky := mkPhaseConvGraph4D tgt 4 8 4 5 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false wDense (some bDense) (.lut (.leakyRelu 0.1))
      let (_, _, cmLeaky, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_fused_leaky" gLeaky 193
      let wsLeaky ← decodeTask0Writes cmLeaky
      let lutBit := (← decodeFieldChecked neOpLayout (← requireReg wsLeaky regNeOp "neOp") "lut").toNat
      if lutBit != 1 then
        throw s!"{tgt.name}_fused_leaky: expected neOp.lut=1, got {lutBit}"

      -- 7c. Fused 128B LUT silu (depthwise, edgePad=true)
      let wDw := mkBilinear3x3Weights 16
      let gSilu := mkPhaseConvGraph4D tgt 16 16 4 5 3 3 1 1 #[1, 1, 1, 1] 16 2 2 true wDw none (.lut .silu)
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_fused_silu_dw" gSilu 197

      -- 7d. Fused 128B LUT silu on Cout=1 phase-conv with per-phase bias
      let wC1 := mkF16Bytes (1 * 4 * 4 * 9) 199
      let bC1 := mkF16Bytes 4 211
      let gC1Silu := mkPhaseConvGraph4D tgt 4 1 4 5 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false wC1 (some bC1) (.lut .silu)
      let _ ← checkPhaseConvCoreE2E s!"{tgt.name}_fused_silu_c1" gC1Silu 223

      -- 7e. Fused 128B LUT leakyRelu on SOK-split Cout=96 phase-conv
      let w96 := mkF16Bytes (96 * 4 * 4 * 9) 227
      let b96 := mkF16Bytes (96 * 4) 229
      let g96Lut := mkPhaseConvGraph4D tgt 4 96 3 4 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false w96 (some b96) (.lut (.leakyRelu 0.01))
      let (_, _, cm96Lut, _) ← checkPhaseConvCoreE2E s!"{tgt.name}_sok_c96_leaky" g96Lut 233 (checkDirectUnmemo := false)
      if cm96Lut.verifySummary.total <= 1 then
        throw s!"{tgt.name}_sok_c96_leaky: expected SOK split (>1 task), got {cm96Lut.verifySummary.total}"
    pure ()
  ))

  -- 8. Negative fail-closed validation tests for illegal phaseConv shapes/params
  tasks := tasks.push (fun () => checkOk "phaseConv: negative fail-closed checks reject invalid hx, 3D vy=2, and mismatched weight shapes" (do
    let wBadHx := mkF16Bytes (4 * 3 * 4 * 9) 1
    let gBadHx := mkPhaseConvGraph4D .h16 4 4 4 4 3 3 1 1 #[1, 1, 1, 1] 1 3 1 false wBadHx none
    expectErrorContains "bad_hx3" "requires hx, vy in (1, 2)" (lowerCoreToAne gBadHx {})

    let gBad3D : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy3D 1 4 6)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (4 * 4 * 4 * 3) 2)), inputs := #[], outputs := #[(1, { shape := #[16, 4, 1, 3], dtype := .fp16 })] },
        { name := "p", op := .phaseConv 1 3 1 1 #[0, 1, 0, 1] 1 2 2 false false .none, inputs := #[0, 1], outputs := #[(2, mkTy3D 1 4 12)] }
      ]
      outputs := #[2]
    }
    expectErrorContains "bad_3d_vy2" "3D requires kh=1, sy=1, vy=1" (lowerCoreToAne gBad3D {})

    let gBadW : SSAGraph CoreOp := {
      target := .h16
      inputs := #[(0, "x", mkTy 4 4 4)]
      nodes := #[
        { name := "w", op := .const (.fp16 (mkF16Bytes (8 * 4 * 9) 3)), inputs := #[], outputs := #[(1, { shape := #[8, 4, 3, 3], dtype := .fp16 })] },
        { name := "p", op := .phaseConv 3 3 1 1 #[1, 1, 1, 1] 1 2 2 false false .none, inputs := #[0, 1], outputs := #[(2, mkTy 8 8 8)] }
      ]
      outputs := #[2]
    }
    expectErrorContains "bad_weight_lanes" "incompatible with totalLanes=32" (lowerCoreToAne gBadW {})
    pure ()
  ))

  runTasks parallel tasks

end PhaseConvTests
