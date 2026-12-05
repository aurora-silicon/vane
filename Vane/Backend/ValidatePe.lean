module

public import Vane.Binary
public import Vane.Float16
public import Vane.TaskStream
public import Vane.Hwx
public import Vane.Register
public import Vane.Verify
public import Vane.Pe
public import Vane.Ane.Types
public import Vane.Spec.Machine
public import Vane.Spec.PeAneDesc

@[expose] public section

/-!
# Translation validator for single-task Planar Engine programs

Checks that an HWX binary emitted by the C2 backend for a single-node Planar Engine `AneProgram`
(unary `abs`/`square`/`chain`, or two-source `add`/`sub`/`mul`/`max`/`min` with `rev` and
per-axis broadcast) decodes to the exact PE task expected by `Vane.Spec.Machine.run`.

Shares `Vane.Spec.extractSinglePeAne?` and `Vane.Spec.SinglePeAneDesc` directly from
`Vane/Spec/PeAneDesc.lean`. Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import
this module).
-/

namespace Vane.Backend.ValidatePe

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Pe
open Vane.Ane
open Vane.Spec

/-- Require `cond = true`, failing with `msg` otherwise. -/
def guardOk (cond : Bool) (msg : String) : Except String Unit :=
  if cond then .ok () else .error msg

/-- Require an `Option` to be `some`, failing with `msg` otherwise. -/
def requireSome {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

/-- Require an `Option` to be `none`, failing with `msg a` if `some a`. -/
def requireNone {α : Type} (o : Option α) (msg : α → String) : Except String Unit :=
  match o with
  | none => .ok ()
  | some a => .error (msg a)

/-- Check that a decoded DMA port has `base = 0`, exact fp16 surface strides, exact span, and passes
    `Machine.checkPort`. -/
def checkExpectedPort (s : ValidatedSurface) (p : Machine.Port) (d : TensorDims) (name : String) :
    Except String Unit := do
  Machine.checkPort s p d.c d.h d.w name
  guardOk (p.base == 0) s!"PE validator ({name}): expected base 0, got {p.base}"
  guardOk (p.row == surfRow d)
    s!"PE validator ({name}): expected row stride {surfRow d}, got {p.row}"
  guardOk (p.plane == surfPlane d)
    s!"PE validator ({name}): expected plane stride {surfPlane d}, got {p.plane}"
  guardOk (s.span.toNat == surfSpan d)
    s!"PE validator ({name}): expected surface span {surfSpan d}, got {s.span.toNat}"

/-- Check that a chain constant register is absent or holds the exact widened fp16 word. -/
def checkChainReg (ws : Array DecodedWrite) (addr : Nat) (expected : Option UInt16) (name : String) :
    Except String Unit :=
  match expected, ws.find? (·.byteAddr == addr) with
  | none, none => .ok ()
  | none, some _ => .error s!"PE validator: unexpected {name} register ({toHex addr})"
  | some _, none => .error s!"PE validator: missing {name} register ({toHex addr})"
  | some h, some w =>
    if w.value != f16ToF32Bits h then
      .error s!"PE validator: {name} word {toHex w.value.toNat} != expected {toHex (f16ToF32Bits h).toNat}"
    else if !Machine.isWidenedF16 w.value then
      .error s!"PE validator: {name} word {toHex w.value.toNat} is not a widened fp16 constant"
    else
      .ok ()

/-- Check that `src2Cfg`, if present in a one-source PE task, holds the disabled value. -/
def checkDisabledSrc2 (ws : Array DecodedWrite) : Except String Unit :=
  match ws.find? (·.byteAddr == regSrc2Cfg) with
  | none => .ok ()
  | some s2 =>
    guardOk (s2.value == src2CfgValue)
      s!"PE validator: unexpected enabled second source port ({toHex s2.value.toNat})"

/-- Validate the common one-source PE task registers, dimensions, DMA ports, and surfaces. -/
def validateOneSrc (info : HwxInfo) (ws : Array DecodedWrite) (known : List Nat) (dims : TensorDims) :
    Except String Unit := do
  requireNone (ws.find? (fun w => !known.contains w.byteAddr)) fun w =>
    s!"PE validator: register {toHex w.byteAddr} outside allowed one-source PE register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == dims.c && h == dims.h && w == dims.w)
    s!"PE validator: decoded dims {c}x{h}x{w} != expected {dims.c}x{dims.h}x{dims.w}"
  Machine.checkIo ws
  checkDisabledSrc2 ws
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  guardOk (ins.size == 1 && outs.size == 1)
    s!"PE validator: expected 1 input and 1 output surface, got {ins.size} and {outs.size}"
  let in0 ← requireSome ins[0]? "PE validator: missing input surface 0"
  let out0 ← requireSome outs[0]? "PE validator: missing output surface 0"
  let (sIn, src) ← Machine.decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source port"
  let (sOut, dst) ← Machine.decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  guardOk (sIn.sect.addr == in0.sect.addr)
    "PE validator: source port BAR slot does not target input surface 0"
  guardOk (sOut.sect.addr == out0.sect.addr)
    "PE validator: result port BAR slot does not target output surface 0"
  checkExpectedPort sIn src dims "source port"
  checkExpectedPort sOut dst dims "result port"

/-- Validate a two-source PE task's registers, opcode, broadcast flags, DMA ports, and surfaces. -/
def validateTwoSrc (info : HwxInfo) (ws : Array DecodedWrite)
    (binOp : PeBinOp) (rev : Bool) (xDims zDims outDims : TensorDims) : Except String Unit := do
  let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
    "PE validator: two-source PE task missing peOp register"
  guardOk (wOp.value == binOp.regValue)
    s!"PE validator: two-source peOp {toHex wOp.value.toNat} != expected {toHex binOp.regValue.toNat}"
  requireNone (ws.find? (fun w => !Machine.binaryRegs.contains w.byteAddr)) fun w =>
    s!"PE validator: register {toHex w.byteAddr} outside allowed two-source PE register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == outDims.c && h == outDims.h && w == outDims.w)
    s!"PE validator: decoded dims {c}x{h}x{w} != expected {outDims.c}x{outDims.h}x{outDims.w}"
  let bcast ← Machine.reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← Machine.srcDims bcast "src1" c h w
  let (c2, h2, w2) ← Machine.srcDims bcast "src2" c h w
  let hw1 := if rev then zDims else xDims
  let hw2 := if rev then xDims else zDims
  guardOk (c1 == hw1.c && h1 == hw1.h && w1 == hw1.w)
    s!"PE validator: src1 broadcast dims {c1}x{h1}x{w1} != expected {hw1.c}x{hw1.h}x{hw1.w}"
  guardOk (c2 == hw2.c && h2 == hw2.h && w2 == hw2.w)
    s!"PE validator: src2 broadcast dims {c2}x{h2}x{w2} != expected {hw2.c}x{hw2.h}x{hw2.w}"
  Machine.checkIo ws
  let src2Cfg ← Machine.reg ws regSrc2Cfg "src2Cfg"
  guardOk (src2Cfg == src2CfgEnabledValue) "PE validator: second source port not DMA at P = 1"
  let src2Fmt ← Machine.reg ws regSrc2Fmt "src2Fmt"
  guardOk (src2Fmt == srcFmtWordP1) "PE validator: second source DMA format mismatch"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  guardOk (ins.size == 2 && outs.size == 1)
    s!"PE validator: expected 2 input and 1 output surfaces, got {ins.size} and {outs.size}"
  let in0 ← requireSome ins[0]? "PE validator: missing input surface 0"
  let in1 ← requireSome ins[1]? "PE validator: missing input surface 1"
  let out0 ← requireSome outs[0]? "PE validator: missing output surface 0"
  guardOk (in0.sect.addr != in1.sect.addr)
    "PE validator: input surfaces share the same VM address"
  guardOk (in0.span.toNat == surfSpan xDims)
    s!"PE validator: input surface 0 span {in0.span.toNat} != expected {surfSpan xDims}"
  guardOk (in1.span.toNat == surfSpan zDims)
    s!"PE validator: input surface 1 span {in1.span.toNat} != expected {surfSpan zDims}"
  let (s1, p1) ← Machine.decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source 1 port"
  let (s2, p2) ← Machine.decodePort info ws regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride
    regSrc2DmaPlaneStride .input "source 2 port"
  let (sOut, dst) ← Machine.decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  let expS1Addr := if rev then in1.sect.addr else in0.sect.addr
  let expS2Addr := if rev then in0.sect.addr else in1.sect.addr
  guardOk (s1.sect.addr == expS1Addr)
    "PE validator: source 1 port BAR slot targets wrong input surface"
  guardOk (s2.sect.addr == expS2Addr)
    "PE validator: source 2 port BAR slot targets wrong input surface"
  guardOk (sOut.sect.addr == out0.sect.addr)
    "PE validator: result port BAR slot does not target output surface 0"
  checkExpectedPort s1 p1 hw1 "source 1 port"
  checkExpectedPort s2 p2 hw2 "source 2 port"
  checkExpectedPort sOut dst outDims "result port"

/-- Validate that `(hwx, info)` implements the single-node PE `AneProgram` `prog`.
    Returns `.ok ()` without checking when `prog` is outside the single-PE-task fragment. -/
def validateSinglePeHwx (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) :
    Except String Unit :=
  match extractSinglePeAne? prog with
  | none => .ok ()
  | some desc => do
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    let task ← requireSome tasks[0]? "PE validator: program has no task"
    guardOk (tasks.size == 1) s!"PE validator: expected 1 task, got {tasks.size}"
    let ws := task.writes
    guardOk (decide (ws.map (·.byteAddr)).toList.Nodup) "PE validator: duplicate register write"
    guardOk (classifyTask task == .peOp) "PE validator: decoded task is not a PE elementwise task"
    let peCommonWord ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peCommonWord "mode"
    match desc with
    | .abs dims =>
      guardOk (mode == peCommonOneSrcValue)
        s!"PE validator: expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        "PE validator: unary abs task missing peOp register"
      guardOk (wOp.value == peOpAbsValue)
        s!"PE validator: expected peOp abs ({toHex peOpAbsValue.toNat}), got {toHex wOp.value.toNat}"
      validateOneSrc info ws Machine.knownRegs dims
    | .square dims =>
      guardOk (mode == peCommonOneSrcValue)
        s!"PE validator: expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        "PE validator: unary square task missing peOp register"
      guardOk (wOp.value == peOpSquareValue)
        s!"PE validator: expected peOp square ({toHex peOpSquareValue.toNat}), got {toHex wOp.value.toNat}"
      validateOneSrc info ws Machine.knownRegs dims
    | .chain dims inScale bias scale =>
      guardOk (mode == peCommonOneSrcValue)
        s!"PE validator: expected one-source PE mode, got {toHex mode.toNat}"
      requireNone (ws.find? (·.byteAddr == regPeOp)) fun _ =>
        "PE validator: chain task must not write peOp register"
      guardOk (inScale.isSome || bias.isSome || scale.isSome)
        "PE validator: chain task requires at least one constant"
      checkChainReg ws regPeInScale inScale "peInScale"
      checkChainReg ws regPeBias bias "peBias"
      checkChainReg ws regPeScale scale "peScale"
      validateOneSrc info ws Machine.chainRegs dims
    | .binary binOp rev xDims zDims =>
      guardOk (mode == peCommonTwoSrcValue)
        s!"PE validator: expected two-source PE mode, got {toHex mode.toNat}"
      validateTwoSrc info ws binOp rev xDims zDims (bcastDims xDims zDims)

end Vane.Backend.ValidatePe
