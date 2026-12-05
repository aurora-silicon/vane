module

public import Vane.Binary
public import Vane.Float16
public import Vane.TaskStream
public import Vane.Hwx
public import Vane.Register
public import Vane.Verify
public import Vane.Lut
public import Vane.Ane.Types
public import Vane.Spec.Machine
public import Vane.Spec.PeAneDesc
public import Vane.Spec.NeActAneDesc
public import Vane.Backend.ValidatePe

@[expose] public section

/-!
# Translation validator for single-task standalone NE activation programs

Checks that an HWX binary emitted by the C2 backend for a single-node standalone NE activation
`AneProgram` (`copy`, `relu`, or any of the 8 exact piecewise-linear 128-byte LUT ops) decodes
to the exact NE activation task and `__KERN_0` LUT table expected by `Vane.Spec.Machine.runNeAct`.

Shares `Vane.Spec.extractSingleNeActAne?` and `Vane.Spec.SingleNeActAneDesc` directly from
`Vane/Spec/NeActAneDesc.lean` and reuses one-source DMA/port validation from
`Vane.Backend.ValidatePe`. Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import
this module).
-/

namespace Vane.Backend.ValidateNeAct

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe

/-- Expected decoded `PwlLut` table for each modelled standalone NE activation op
    (`none` for non-LUT ops `copy` and `relu`). -/
def expectedPwlLut? : NeActOpDesc → Option Machine.PwlLut
  | .copy => none
  | .relu => none
  | .relu6 =>
    some { lo := 0x0000, hi := 0x4600, outLo := 0x0000, outHi := 0x4600,
           f0 := 0x0000, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clip lo hi =>
    some { lo := lo, hi := hi, outLo := lo, outHi := hi,
           f0 := f16Clamp 0x0000 lo hi, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .abs =>
    some { lo := 0xfc00, hi := 0x7c00, outLo := 0x7c00, outHi := 0x7c00,
           f0 := 0x0000, ls := 0xbc00, rs := 0x3c00, mode := 0x0021 }
  | .sign =>
    some { lo := 0x8001, hi := 0x0001, outLo := 0xbc00, outHi := 0x3c00,
           f0 := 0x0000, ls := 0x0000, rs := 0x0000, mode := 0x0001 }
  | .threshold a =>
    some { lo := a, hi := 0x7c00, outLo := a, outHi := 0x7c00,
           f0 := if f16Ord 0x0000 ≤ f16Ord a then a else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .thresholdedRelu a =>
    some { lo := a, hi := 0x7c00, outLo := 0x0000, outHi := 0x7c00,
           f0 := 0x0000, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clampMax v =>
    some { lo := v, hi := 0x7c00, outLo := v, outHi := 0x7c00,
           f0 := if f16Ord 0x0000 ≤ f16Ord v then v else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clampMin v =>
    some { lo := 0xfc00, hi := v, outLo := 0xfc00, outHi := v,
           f0 := if f16Ord 0x0000 ≥ f16Ord v then v else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .generalLut _ _ _ => none

/-- Lift an exact `Machine.PwlLut` into its corresponding general 128-byte `Machine.LutTable`. -/
def pwlToLutTable (p : Machine.PwlLut) : Machine.LutTable :=
  { lo := p.lo, hi := p.hi, outLo := p.outLo, outHi := p.outHi,
    ys := Array.replicate 33 p.f0,
    ls := p.ls, li := 0x0000, rs := p.rs, ri := 0x0000,
    k := 0x0040, mode := p.mode }

/-- Expected decoded `(LutTable, preScale, inputShift?)` for any LUT-backed `NeActOpDesc`
    (`none` for non-LUT ops `copy` and `relu`). -/
def expectedLutConfig? : NeActOpDesc → Option (Machine.LutTable × UInt16 × Option UInt16)
  | .generalLut tbl preScale shift? => some (tbl, preScale, shift?)
  | op => (expectedPwlLut? op).map fun pwl => (pwlToLutTable pwl, 0x3c00, none)

/-- Validate that `(hwx, info)` implements the single-node standalone NE activation `AneProgram`
    `prog`. Returns `.ok ()` without checking when `prog` is outside the modelled fragment. -/
def validateSingleNeActHwx (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) :
    Except String Unit :=
  match extractSingleNeActAne? prog with
  | none => .ok ()
  | some desc => do
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    let task ← requireSome tasks[0]? "NE act validator: program has no task"
    guardOk (tasks.size == 1) s!"NE act validator: expected 1 task, got {tasks.size}"
    let ws := task.writes
    guardOk (decide (ws.map (·.byteAddr)).toList.Nodup)
      "NE act validator: duplicate register write"
    guardOk (classifyTask task == .neAct)
      "NE act validator: decoded task is not a standalone NE activation task"
    let dwWord ← Machine.reg ws regDwGroups "dwGroups"
    let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
    guardOk (perGroupIn == 1)
      s!"NE act validator: expected dwGroups perGroupIn = 1, got {perGroupIn}"
    let neComWord ← Machine.reg ws regNeCommon "neCommon"
    let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
    let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
    guardOk (kind == 0 && wide3x3 == 0)
      s!"NE act validator: expected neCommon kind = 0 and wide3x3 = 0, got kind={kind}, wide3x3={wide3x3}"
    let neTileWord ← Machine.reg ws regNeTile "neTile"
    let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
    guardOk (ocg == 0)
      s!"NE act validator: expected neTile ocg = 0, got {ocg}"
    let neOpWord ← Machine.reg ws regNeOp "neOp"
    let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
    let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
    let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
    let neScaleWord ← Machine.reg ws regNeScale "neScale"
    let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
    match expectedLutConfig? desc.op with
    | none =>
      let expRelu : UInt32 := match desc.op with | .relu => 1 | _ => 0
      guardOk (noShift == 1 && lut == 0 && relu == expRelu)
        s!"NE act validator: expected neOp (noShift=1, lut=0, relu={expRelu}), got (noShift={noShift}, lut={lut}, relu={relu})"
      guardOk (scaleVal == fp16OneBits)
        s!"NE act validator: expected neScale = 1.0 (0x3c00), got {toHex scaleVal.toNat}"
      validateOneSrc info ws Machine.neActRegs desc.dims
    | some (expTbl, expPreScale, expShift?) =>
      guardOk (lut == 1 && relu == 0)
        s!"NE act validator: expected neOp (lut=1, relu=0), got (lut={lut}, relu={relu})"
      guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale)
        s!"NE act validator: expected neScale = {toHex expPreScale.toNat}, got {toHex scaleVal.toNat}"
      let tbl ← Machine.decodeLutTable hwx info ws
      guardOk (tbl == expTbl)
        s!"NE act validator: decoded LUT {repr tbl} != expected {repr expTbl}"
      match expShift? with
      | none =>
        guardOk (noShift == 1)
          s!"NE act validator: expected neOp noShift = 1, got {noShift}"
        validateOneSrc info ws Machine.neActLutRegs desc.dims
      | some expShift =>
        guardOk (noShift == 0)
          s!"NE act validator: expected neOp noShift = 0, got {noShift}"
        let shiftEnWord ← Machine.reg ws regNeActShiftEn "neActShiftEn"
        let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
        guardOk (shiftEn == 1)
          s!"NE act validator: expected neActShiftEn enable = 1, got {shiftEn}"
        let sbWord ← Machine.reg ws regScalarBias "scalarBias"
        let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
        guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift)
          s!"NE act validator: expected scalarBias = {toHex expShift.toNat}, got {toHex sbVal.toNat}"
        validateOneSrc info ws Machine.neActLutShiftRegs desc.dims

end Vane.Backend.ValidateNeAct
