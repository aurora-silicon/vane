module

public import Vane.Float16
public import Vane.Verify

@[expose] public section

/-!
# Core machine model (spec-owned, frozen)

What a compiled program consisting of exactly one Planar Engine task computes: a one-source
task with op `abs` or `square`, a one-source chain (`inScale`, `bias`, `scale` constants), or a
two-source task with op `add`, `sub`, `mul`, `max` or `min` and per-axis broadcast. The task is
decoded from the HWX bytes with the same decoders and layouts `Vane.Verify` uses. Everything
outside this scope is rejected with `unsupported by the core machine model: ...`.

A surface holds one cell per fp16 element: cell `i` is the element at byte offset `2 * i`.
`none` means the cell holds no value (it was never written, or was not provided).
Tiling and strip parameters are ignored: they do not change the result, and their legality is
the verifier's concern.
-/

namespace Vane.Spec.Machine

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify

/-- The scalar operations the PE ops need. -/
class PeScalar (α : Type) where
  abs : α → α
  mul : α → α → α
  /-- Rounding applied when the PE writes a result (identity for exact arithmetic). -/
  roundOut : α → α
  add : α → α → α
  sub : α → α → α
  max : α → α → α
  min : α → α → α
  /-- The value of a chain constant, as a function of its binary32 register word. -/
  const : UInt32 → α
  /-- Rounding applied to the result of each chain step (identity for exact arithmetic). -/
  step : α → α

/-- fp16 bit patterns ↔ scalar, needed only to run on raw surface bytes. -/
class Fp16Codec (α : Type) where
  ofF16 : UInt16 → α
  toF16 : α → UInt16

/-- One cell per fp16 element; cell `i` is the element at byte offset `2 * i`. -/
abbrev Surface (α : Type) := Array (Option α)

def unsupported {β : Type} (what : String) : Except String β :=
  .error s!"unsupported by the core machine model: {what}"

/-- A strided DMA port: byte offset of `(ch, y, x)` is `base + ch * plane + y * row + 2 * x`. -/
structure Port where
  base : Nat
  row : Nat
  plane : Nat
  deriving Repr

def Port.offset (p : Port) (ch y x : Nat) : Nat :=
  p.base + ch * p.plane + y * p.row + 2 * x

/-- The coordinate `(ch, y, x)` inside `c × h × w` whose offset is byte `b`, if any.
    Unique when `row ≥ 2 * w` and `plane ≥ h * row`, which `run` checks. -/
def Port.coordOf (p : Port) (c h w b : Nat) : Option (Nat × Nat × Nat) :=
  if b < p.base then none else
    let j := b - p.base
    let ch := j / p.plane
    let y := j % p.plane / p.row
    let xb := j % p.plane % p.row
    if ch < c ∧ y < h ∧ xb % 2 = 0 ∧ xb / 2 < w then some (ch, y, xb / 2) else none

/-- Every one-source unary PE register the model knows. Any other register is unsupported. -/
def knownRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH,
  regPeCommon, regPeTile, regTargetCfg, regPeOp,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- The modelled unary ops, decoded from `peOp` (`0x4500`). -/
inductive UnaryOp where
  | abs
  | square
  deriving Repr, DecidableEq

def UnaryOp.apply {α : Type} [PeScalar α] : UnaryOp → α → α
  | .abs, v => PeScalar.roundOut (PeScalar.abs v)
  | .square, v => PeScalar.roundOut (PeScalar.mul v v)

/-- The registers of a one-source chain task: the constants replace `peOp`. -/
def chainRegs : List Nat := regPeBias :: regPeScale :: regPeInScale :: knownRegs

/-- Every two-source PE register the model knows. -/
def binaryRegs : List Nat := knownRegs ++ [
  regPeBcast, regSrc2Base, regSrc2ChanStride, regSrc2RowStride, regSrc2RowBytesA, regSrc2RowBytesB,
  regSrc2Dep, regSrc2DmaCfg, regSrc2BaseLo, regSrc2BaseHi,
  regSrc2DmaRowStride, regSrc2DmaPlaneStride, regSrc2Fmt]

/-- The modelled two-source ops, decoded from `peOp` (`0x4500`). -/
inductive BinaryOp where
  | add | sub | mul | max | min
  deriving Repr, DecidableEq

def BinaryOp.ofWord? (v : UInt32) : Option BinaryOp :=
  if v == peOpAddValue then some .add
  else if v == peOpSubValue then some .sub
  else if v == peOpMulValue then some .mul
  else if v == peOpMaxValue then some .max
  else if v == peOpMinValue then some .min
  else none

/-- `a` is the element of hardware source 1, `b` of hardware source 2. -/
def BinaryOp.apply {α : Type} [PeScalar α] : BinaryOp → α → α → α
  | .add, a, b => PeScalar.roundOut (PeScalar.add a b)
  | .sub, a, b => PeScalar.roundOut (PeScalar.sub a b)
  | .mul, a, b => PeScalar.roundOut (PeScalar.mul a b)
  | .max, a, b => PeScalar.roundOut (PeScalar.max a b)
  | .min, a, b => PeScalar.roundOut (PeScalar.min a b)

/-- A one-source chain: `inScale`, then `bias`, then `scale`, each present step followed by the
    intermediate rounding; the result is rounded for writeback. -/
def chainApply {α : Type} [PeScalar α] (inScale bias scale : Option α) (v : α) : α :=
  let t := match inScale with | some k => PeScalar.step (PeScalar.mul v k) | none => v
  let t := match bias with | some k => PeScalar.step (PeScalar.add t k) | none => t
  let t := match scale with | some k => PeScalar.step (PeScalar.mul t k) | none => t
  PeScalar.roundOut t

/-- The fp16 word whose widening `f16ToF32Bits` a binary32 register word is, if it is one.
    Spec-owned inverse of `Vane.Float16.f16ToF32Bits` on its image: zeros, subnormals and normals
    map back exactly; a non-finite word maps to the fp16 word with the same sign and the top ten
    fraction bits (for a NaN that includes the quiet bit the widening always sets). -/
def f32ToF16 (w : UInt32) : UInt16 :=
  let sign : UInt16 := if w >>> 31 == 1 then 0x8000 else 0
  let e := ((w >>> 23) &&& 0xff).toNat
  let f := (w &&& 0x7fffff).toNat
  if e == 0xff then sign ||| (0x7c00 + (f >>> 13)).toUInt16
  else if e > 142 then sign ||| 0x7c00
  else if e ≥ 113 then sign ||| ((e - 112) * 1024 + (f >>> 13)).toUInt16
  else sign ||| ((0x800000 + f) >>> (126 - e)).toUInt16

/-- `true` iff `w` is in the image of `f16ToF32Bits`, the only words a chain constant register
    can hold in a compiled program. -/
def isWidenedF16 (w : UInt32) : Bool := f16ToF32Bits (f32ToF16 w) == w

def reg (ws : Array DecodedWrite) (addr : Nat) (name : String) : Except String UInt32 :=
  match ws.find? (·.byteAddr == addr) with
  | some w => .ok w.value
  | none => .error s!"missing register {name} ({toHex addr})"

/-- Resolve a DMA port's BAR-relative base and strides to the surface it targets. -/
def decodePort (info : HwxInfo) (ws : Array DecodedWrite) (lo hi rowA planeA : Nat)
    (dir : SurfaceDirection) (name : String) : Except String (ValidatedSurface × Port) := do
  let some wLo := ws.find? (·.byteAddr == lo) | .error s!"{name}: missing base low register"
  let some wHi := ws.find? (·.byteAddr == hi) | .error s!"{name}: missing base high register"
  let some slot := wLo.barSlot | .error s!"{name}: base register carries no BAR slot"
  if wHi.barSlot != some slot then .error s!"{name}: base low/high BAR slot mismatch"
  let s ← match ← resolveBarTarget info slot with
    | .surface s => pure s
    | .scratch _ => unsupported s!"{name} bound to DRAM scratch"
    | .kernel _ => unsupported s!"{name} bound to the kernel section"
    | .configZero => .error s!"{name}: BAR slot {slot} has zero base"
  if s.direction != dir then unsupported s!"{name} bound to a non-{dir.name} surface"
  let row := (← reg ws rowA s!"{name} row stride").toNat
  let plane := (← reg ws planeA s!"{name} plane stride").toNat
  pure (s, { base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, row := row, plane := plane })

/-- Bounds and layout checks for a `c × h × w` access through `p` into surface `s`
    (alignment as the reference model requires it; extent rounded up to a 64-byte DMA line). -/
def checkPort (s : ValidatedSurface) (p : Port) (c h w : Nat) (name : String) : Except String Unit := do
  if p.base % 64 != 0 || p.row % 64 != 0 || p.plane % 64 != 0 then
    .error s!"{name}: base or strides not 64-byte aligned"
  if p.row < 2 * w || p.plane < h * p.row then
    .error s!"{name}: strides overlap (row {p.row}, plane {p.plane}) for {c}x{h}x{w}"
  let ext := alignUp (2 * w + (h - 1) * p.row + (c - 1) * p.plane) 64
  if p.base + ext > min s.span.toNat s.sect.size.toNat then
    .error s!"{name}: out of bounds: [{p.base}, {p.base + ext}) exceeds surface '{s.shortName}'"

/-- `true` iff `f ch y x` holds for every coordinate of `c × h × w`. -/
def allCoords (c h w : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  (List.range c).all fun ch => (List.range h).all fun y => (List.range w).all fun x => f ch y x

/-- A chain constant register: absent, or a widened fp16 word. -/
def chainConst {α : Type} [PeScalar α] (ws : Array DecodedWrite) (addr : Nat) (name : String) : Except String (Option α) :=
  match ws.find? (·.byteAddr == addr) with
  | none => pure none
  | some w =>
    if isWidenedF16 w.value then pure (some (PeScalar.const w.value))
    else unsupported s!"{name} word {toHex w.value.toNat} is not a widened fp16 constant"

/-- The common dimension block: `(C, H, W)`, equal on input and output, batch 1. -/
def decodeDims (ws : Array DecodedWrite) : Except String (Nat × Nat × Nat) := do
  let w := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let c := (← reg ws regCin "Cin").toNat
  let wo := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let ho := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let co := (← reg ws regCout "Cout").toNat
  if w == 0 || h == 0 || c == 0 then .error s!"empty PE dims {c}x{h}x{w}"
  if (wo, ho, co) != (w, h, c) then unsupported "output dims differ from input dims"
  if let some b := ws.find? (·.byteAddr == regBatchN) then
    if b.value != 1 then unsupported s!"batch N = {b.value}"
  pure (c, h, w)

/-- Source 1 and the result go through DMA at `P = 1` in the fp16 formats. -/
def checkIo (ws : Array DecodedWrite) : Except String Unit := do
  let srcCfg := portCfgMultiLayout "src1Cfg"
  let srcWord ← reg ws regSrc1Cfg "src1Cfg"
  if (← decodeFieldChecked srcCfg srcWord "mode") != portModeDma then unsupported "L2-resident source port"
  if (← decodeFieldChecked srcCfg srcWord "P") != 1 then unsupported "source port P != 1"
  let resWord ← reg ws regResCfg "resCfg"
  if (← decodeFieldChecked resCfgMultiLayout resWord "mode") != portModeDma then
    unsupported "L2-resident result port"
  if (← decodeFieldChecked resCfgMultiLayout resWord "P") != 1 then unsupported "result port P != 1"
  if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then unsupported "source DMA format"
  if (← reg ws regResFmt "resFmt") != resFmtWordP1 then unsupported "result DMA format"

/-- A one-source task applying `f` to every element; `known` is its register set. -/
def runOneSrc {α : Type} (info : HwxInfo) (ws : Array DecodedWrite) (inputs : Array (Surface α))
    (known : List Nat) (f : α → α) : Except String (Array (Surface α)) := do
  if let some w := ws.find? (fun w => !known.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the one-source PE register set"
  let (c, h, w) ← decodeDims ws
  checkIo ws
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if ins.size != 1 || outs.size != 1 then
    unsupported s!"{ins.size} input and {outs.size} output surfaces (exactly one each is modelled)"
  let (sIn, src) ← decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source port"
  let (sOut, dst) ← decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  checkPort sIn src c h w "source port"
  checkPort sOut dst c h w "result port"
  let some inp := inputs[0]? | .error "no input surface given"
  if inputs.size != 1 then .error s!"{inputs.size} input surfaces given, the program has 1"
  if inp.size != sIn.span.toNat / 2 then
    .error s!"input surface has {inp.size} cells, surface '{sIn.shortName}' needs {sIn.span.toNat / 2}"
  let read (ch y x : Nat) : Option α := inp.getD (src.offset ch y x / 2) none
  if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
    .error "input element read by the task holds no value"
  let out : Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => (read ch y x).map f
    | none => none
  pure #[out]

/-- Shape of a two-source task's hardware source from the output shape and its three broadcast
    flags in `peBcast` (`pfx` is `"src1"` or `"src2"`): a flagged axis has size 1. -/
def srcDims (bcast : UInt32) (pfx : String) (c h w : Nat) : Except String (Nat × Nat × Nat) := do
  let fc ← decodeFieldChecked peBcastLayout bcast (pfx ++ "C")
  let fh ← decodeFieldChecked peBcastLayout bcast (pfx ++ "H")
  let fw ← decodeFieldChecked peBcastLayout bcast (pfx ++ "W")
  pure (if fc == 1 then 1 else c, if fh == 1 then 1 else h, if fw == 1 then 1 else w)

/-- Index read along an axis of size `n` for output index `i`: an axis of size 1 reads index 0. -/
def bcastIdx (n i : Nat) : Nat := if n == 1 then 0 else i

/-- The given input surface that holds surface `s` (inputs are in HWX input-surface order). -/
def inputFor {α : Type} (ins : Array ValidatedSurface) (inputs : Array (Surface α)) (s : ValidatedSurface) :
    Except String (Surface α) :=
  match (ins.zip inputs).find? (fun p => p.1.sect.addr == s.sect.addr) with
  | some p => pure p.2
  | none => .error s!"no input given for surface '{s.shortName}'"

/-- A two-source task: output `(ch, y, x)` is the op applied to the elements of hardware
    sources 1 and 2 at the broadcast index. -/
def runTwoSrc {α : Type} [PeScalar α] (info : HwxInfo) (ws : Array DecodedWrite) (inputs : Array (Surface α)) :
    Except String (Array (Surface α)) := do
  let op ← match ws.find? (·.byteAddr == regPeOp) with
    | none => .error "two-source PE task without a peOp register"
    | some w => match BinaryOp.ofWord? w.value with
      | some op => pure op
      | none => unsupported s!"two-source peOp {toHex w.value.toNat}"
  if let some w := ws.find? (fun w => !binaryRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the two-source PE register set"
  let (c, h, w) ← decodeDims ws
  let bcast ← reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← srcDims bcast "src1" c h w
  let (c2, h2, w2) ← srcDims bcast "src2" c h w
  checkIo ws
  if (← reg ws regSrc2Cfg "src2Cfg") != src2CfgEnabledValue then unsupported "second source port not DMA at P = 1"
  if (← reg ws regSrc2Fmt "src2Fmt") != srcFmtWordP1 then unsupported "second source DMA format"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if ins.size != 2 || outs.size != 1 then
    unsupported s!"{ins.size} input and {outs.size} output surfaces (two inputs and one output are modelled)"
  let (s1, p1) ← decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source 1 port"
  let (s2, p2) ← decodePort info ws regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride
    regSrc2DmaPlaneStride .input "source 2 port"
  let (sOut, dst) ← decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  checkPort s1 p1 c1 h1 w1 "source 1 port"
  checkPort s2 p2 c2 h2 w2 "source 2 port"
  checkPort sOut dst c h w "result port"
  if inputs.size != 2 then .error s!"{inputs.size} input surfaces given, the program has 2"
  if !(ins.zip inputs).all (fun p => p.2.size == p.1.span.toNat / 2) then
    .error "an input surface does not have the cell count of its HWX surface"
  let inp1 ← inputFor ins inputs s1
  let inp2 ← inputFor ins inputs s2
  let read1 (ch y x : Nat) := inp1.getD (p1.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
  let read2 (ch y x : Nat) := inp2.getD (p2.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
  if !allCoords c h w (fun ch y x => (read1 ch y x).isSome && (read2 ch y x).isSome) then
    .error "input element read by the task holds no value"
  let out : Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => (read1 ch y x).bind fun a => (read2 ch y x).map fun b => op.apply a b
    | none => none
  pure #[out]

/-- Run a program on input surfaces (in HWX input-surface order), returning the output surfaces.
    The task stream is decoded from `hwx` itself; `info` is its validated container summary. -/
def run {α : Type} [PeScalar α] (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface α)) :
    Except String (Array (Surface α)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[0]? | .error "program has no task"
  if tasks.size != 1 then unsupported s!"{tasks.size} tasks (only a single task is modelled)"
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  if classifyTask task != .peOp then unsupported "task is not a PE elementwise task"
  let mode ← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode"
  if mode == peCommonTwoSrcValue then runTwoSrc info ws inputs
  else if mode != peCommonOneSrcValue then unsupported s!"PE mode {toHex mode.toNat}"
  else match ws.find? (·.byteAddr == regPeOp) with
    | none =>
      let inScale ← chainConst ws regPeInScale "peInScale"
      let bias ← chainConst ws regPeBias "peBias"
      let scale ← chainConst ws regPeScale "peScale"
      if inScale.isNone && bias.isNone && scale.isNone then .error "PE chain task without a constant"
      runOneSrc info ws inputs chainRegs (chainApply inScale bias scale)
    | some w =>
      if w.value == peOpAbsValue then runOneSrc info ws inputs knownRegs UnaryOp.abs.apply
      else if w.value == peOpSquareValue then runOneSrc info ws inputs knownRegs UnaryOp.square.apply
      else unsupported s!"peOp {toHex w.value.toNat}"

/-! ## Executable fp16 instance (PE datapath arithmetic as measured on H16 and H17) -/

/-- Exact dyadic value `(-1)^neg * mag * 2^exp`. -/
structure F16Exact where
  neg : Bool
  mag : Nat
  exp : Int
  deriving Repr, DecidableEq

/-- How the PE datapath reads an fp16 word: exponents 0..30 as IEEE binary16; exponent-31
    patterns (IEEE inf/NaN) as the finite extended binade `±(1 + frac/1024) * 2^16`. -/
def F16Exact.ofBits (h : UInt16) : F16Exact :=
  let e := ((h >>> 10) &&& 0x1f).toNat
  let f := (h &&& 0x3ff).toNat
  if e == 0 then ⟨h >>> 15 == 1, f, -24⟩ else ⟨h >>> 15 == 1, 1024 + f, (e : Int) - 25⟩

/-- `m * 2^k` rounded to the nearest integer, ties away from zero. -/
def scaleRna (m : Nat) (k : Int) : Nat :=
  if k ≥ 0 then m * 2 ^ k.toNat else (m + 2 ^ (-k).toNat / 2) / 2 ^ (-k).toNat

/-- PE result rounding to an fp16 word: 11-bit significand, ties away from zero, at the value's
    own exponent; overflow to ±inf at `|y| ≥ 65520`; a subnormal result is that 11-bit value
    rounded again onto the `2^-24` grid (ties away); `-0` becomes `+0`. -/
def F16Exact.round16 (v : F16Exact) : UInt16 :=
  if v.mag == 0 then 0 else
    let sign := if v.neg then 0x8000 else 0
    let l := Nat.log2 v.mag
    let e : Int := l + v.exp
    let n1 := scaleRna v.mag (10 - (l : Int))
    let (n, e) := if n1 == 2048 then (1024, e + 1) else (n1, e)
    if e ≥ 16 then (sign + 0x7c00).toUInt16
    else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
    else
      let n2 := scaleRna n (e + 14)
      if n2 == 0 then 0 else (sign + n2).toUInt16

/-- The signed significand of `v` at exponent `e` (exact for `e ≤ v.exp`). -/
def F16Exact.sigAt (v : F16Exact) (e : Int) : Int :=
  let m : Int := v.mag * 2 ^ (v.exp - e).toNat
  if v.neg then -m else m

/-- Exact sum. -/
def F16Exact.add (a b : F16Exact) : F16Exact :=
  let e := min a.exp b.exp
  let s := a.sigAt e + b.sigAt e
  ⟨decide (s < 0), s.natAbs, e⟩

/-- `a ≤ b` as values (`-0` and `+0` are equal). -/
def F16Exact.le (a b : F16Exact) : Bool :=
  let e := min a.exp b.exp
  decide (a.sigAt e ≤ b.sigAt e)

/-- The largest magnitude the PE datapath holds inside a chain, `2^128`. It stands for a bound
    that is not observable: with fp16 inputs and widened fp16 constants every bound from `2^64`
    up gives the same outputs (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.top : F16Exact := ⟨false, 1, 128⟩

/-- PE chain intermediate rounding: 11-bit significand at the value's own exponent, ties away
    from zero, with no lower exponent bound, then clamped to `[-top, top]`. With finite constants
    no step reaches `top` (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.round11 (v : F16Exact) : F16Exact :=
  if v.mag == 0 then v else
    let l := Nat.log2 v.mag
    let r : F16Exact := ⟨v.neg, scaleRna v.mag (10 - (l : Int)), v.exp + l - 10⟩
    if F16Exact.top.le { r with neg := false } then { F16Exact.top with neg := v.neg } else r

/-- Pure exact 11-bit reciprocal `1 / n` (no `Float`), rounded to nearest 11-bit significand. -/
def F16Exact.inv11 (n : Nat) : F16Exact :=
  if n == 0 then ⟨false, 0, 0⟩
  else
    let b := Nat.log2 n
    if n == 2 ^ b then ⟨false, 1024, -(b : Int) - 10⟩
    else
      let num := 2 ^ (b + 11)
      let q := (2 * num + n) / (2 * n)
      if q == 2048 then ⟨false, 1024, -(b : Int) - 10⟩
      else ⟨false, q, -(b : Int) - 11⟩

/-- Value of a chain constant whose register word is non-finite (the widening of the fp16
    infinity or NaN pattern `h`): `+top` or `-top` by the sign bit; every NaN pattern behaves as
    the infinity of its sign (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.nonFiniteConst (h : UInt16) : F16Exact := { F16Exact.top with neg := h >>> 15 == 1 }

/-- Value of a chain constant register word: the exact value of the fp16 word it widens, or
    `±top` for a non-finite word. -/
def F16Exact.ofReg (w : UInt32) : F16Exact :=
  let h := f32ToF16 w
  if (h &&& 0x7c00) == 0x7c00 then F16Exact.nonFiniteConst h else F16Exact.ofBits h

instance : PeScalar F16Exact where
  abs v := { v with neg := false }
  mul a b := ⟨a.neg != b.neg, a.mag * b.mag, a.exp + b.exp⟩
  roundOut v := F16Exact.ofBits (F16Exact.round16 v)
  add := F16Exact.add
  sub a b := F16Exact.add a { b with neg := !b.neg }
  max a b := if b.le a then a else b
  min a b := if a.le b then a else b
  const := F16Exact.ofReg
  step := F16Exact.round11

instance : Fp16Codec F16Exact where
  ofF16 := F16Exact.ofBits
  toF16 := F16Exact.round16

/-- Exact dyadic value of a finite IEEE binary32 register word (zero `Float`). -/
def F16Exact.ofF32Bits (w : UInt32) : Except String F16Exact :=
  let neg := (w >>> 31) == 1
  let e := ((w >>> 23) &&& 0xff).toNat
  let f := (w &&& 0x7fffff).toNat
  if e == 0xff then
    unsupported s!"non-finite fp32 constant {toHex w.toNat}"
  else if e == 0 then
    if f == 0 then .ok ⟨false, 0, 0⟩
    else .ok ⟨neg, f, -149⟩
  else
    .ok ⟨neg, ((1 : Nat) <<< 23) + f, (e : Int) - 150⟩

/-- Round an `F16Exact` to a 24-bit significand (ties away from zero), preserving values
    whose significand already fits in 24 bits. -/
def F16Exact.round24 (v : F16Exact) : F16Exact :=
  if v.mag == 0 then ⟨false, 0, 0⟩
  else
    let l := Nat.log2 v.mag
    if l < 24 then v
    else
      let n := scaleRna v.mag (23 - (l : Int))
      let e := v.exp + (l : Int) - 23
      if n == 16777216 then ⟨v.neg, 8388608, e + 1⟩
      else ⟨v.neg, n, e⟩

/-- Unbounded 11-bit RNA rounding (no `2^128` clamp), used for PE reduction intermediates. -/
def F16Exact.round11Unbounded (v : F16Exact) : F16Exact :=
  if v.mag == 0 then ⟨false, 0, 0⟩
  else
    let l := Nat.log2 v.mag
    let n := scaleRna v.mag (10 - (l : Int))
    let e := v.exp + (l : Int) - 10
    if n == 2048 then ⟨v.neg, 1024, e + 1⟩
    else ⟨v.neg, n, e⟩

/-- 11-bit unbounded RNA addition for PE reduction intra-strip trees. -/
def peRedAdd11 (a b : F16Exact) : F16Exact :=
  F16Exact.round11Unbounded (F16Exact.add a b)

/-- 24-bit RNA addition for PE reduction cross-strip / cross-axis accumulators. -/
def peRedAdd24 (a b : F16Exact) : F16Exact :=
  F16Exact.round24 (F16Exact.add a b)

/-- 11-bit unbounded RNA multiplication for PE reduction `square` pre-op. -/
def peRedMul11 (a b : F16Exact) : F16Exact :=
  F16Exact.round11Unbounded (PeScalar.mul a b)

/-- 24-bit RNA multiplication for PE reduction post-accumulator `regPeRedScale`. -/
def peRedMul24 (a b : F16Exact) : F16Exact :=
  F16Exact.round24 (PeScalar.mul a b)

/-- Truncate (RTZ) an exact positive/signed dyadic value to 11-bit unbounded significand. -/
def F16Exact.trunc11Unbounded (v : F16Exact) : F16Exact :=
  if v.mag == 0 then ⟨false, 0, 0⟩
  else
    let l := Nat.log2 v.mag
    if l < 11 then v
    else ⟨v.neg, v.mag >>> (l - 10), v.exp + (l : Int) - 10⟩

/-- H17 PE reduce `regPeEps` (`0x450c`, op `0x2010`) addition: rounds post-scale
accumulator to 11-bit unbounded RNA, truncates FP32 `eps` to 11-bit unbounded RTZ
(preserving full 8-bit FP32 exponent), and adds in 11-bit unbounded RNA. -/
def peRedAddEps11 (acc ep : F16Exact) : F16Exact :=
  peRedAdd11 (F16Exact.round11Unbounded acc) (F16Exact.trunc11Unbounded ep)

/-- Normalize `v` to 11-bit unbounded RNA `(neg, frac, msbExp)` representing
    `(-1)^neg * (1 + frac/1024) * 2^msbExp` with `0 ≤ frac < 1024`, or `none` if zero. -/
def peRedNorm11 (v : F16Exact) : Option (Bool × Nat × Int) :=
  let r := F16Exact.round11Unbounded v
  if r.mag == 0 then none
  else
    let l := Nat.log2 r.mag
    let m := if l < 10 then r.mag <<< (10 - l) else r.mag
    some (r.neg, m - 1024, r.exp + (l : Int))

/-- Raw little-endian fp16 surface bytes (the `vane-runner` file format) to a surface. -/
def surfaceOfBytes {α : Type} [Fp16Codec α] (bs : ByteArray) : Except String (Surface α) :=
  if bs.size % 2 != 0 then .error s!"surface byte length {bs.size} is odd" else
    .ok (Array.ofFn (n := bs.size / 2) fun i =>
      some (Fp16Codec.ofF16 ((bs.get! (2 * i.val)).toUInt16 ||| ((bs.get! (2 * i.val + 1)).toUInt16 <<< 8))))

/-- A surface to raw little-endian fp16 bytes; a cell with no value is written as `0x0000`. -/
def bytesOfSurface {α : Type} [Fp16Codec α] (s : Surface α) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 2 * s.size) fun j =>
    let word : UInt16 := match s.getD (j.val / 2) none with | some v => Fp16Codec.toF16 v | none => 0
    if j.val % 2 == 0 then word.toUInt8 else (word >>> 8).toUInt8)

/-! ## Standalone Neural Engine (NE) activation semantics (as measured on H16 and H17) -/

/-- NE fp16 normalization: maps `-0.0` (`0x8000`) to `+0.0` (`0x0000`), maps every exponent-31
    pattern (Inf and all NaNs) to signed infinity `u &&& 0xfc00`, and preserves all normals and
    subnormals unchanged. -/
def neNorm (u : UInt16) : UInt16 :=
  if u == 0x8000 then 0x0000
  else if (u &&& 0x7c00) == 0x7c00 then u &&& 0xfc00
  else u

/-- Sign-magnitude integer ordering on fp16 bit patterns, strictly injective on `neNorm` outputs:
    `-Inf = -31744`, `-minSubnormal = -1`, `+0.0 = 0`, `+minSubnormal = +1`, `+Inf = +31744`. -/
def f16Ord (u : UInt16) : Int :=
  let mag : Int := (u &&& 0x7fff).toNat
  if (u &&& 0x8000) != 0 then -mag else mag

/-- Standalone NE `relu` activation: normalize `u`, then zero out negative values. -/
def neRelu (u : UInt16) : UInt16 :=
  let x := neNorm u
  if (x &&& 0x8000) != 0 then 0x0000 else x

/-- `true` iff `h` is a finite, normalized fp16 bit pattern (zero `Float`). -/
def neIsFiniteNorm (h : UInt16) : Bool :=
  f16IsFinite h && neNorm h == h

/-! ### Bit-Exact Q15.16 NE MAC Arithmetic (`wide3x3 = 0`, H16 & H17) -/

/-- Signed 32-bit Q15.16 fixed-point accumulator state for fp16 NE MAC (`wide3x3 = 0`). -/
structure MacAcc where
  val : Int
  posInf : Bool
  negInf : Bool
  deriving Repr, BEq, DecidableEq

/-- `2^31` overflow boundary in Q15.16 units (`±32768.0`). -/
def q15OverflowLimit : Nat := 2147483648
def q15MaxVal : Int := 2147483647
def q15MinVal : Int := -2147483648

/-- Exact fp16 input × weight product converted to signed Q15.16 (`macProd`).
When `expSum < -16` (i.e. right-shift > 20), hardware flushes the product to 0 before
mantissa shift/rounding (verified across H16 and H17). -/
def macProd (x w : UInt16) : MacAcc :=
  if (x &&& 0x7fff) == 0 || (w &&& 0x7fff) == 0 then
    { val := 0, posInf := false, negInf := false }
  else
    let neg := (x >>> 15) != (w >>> 15)
    let exRaw := ((x >>> 10) &&& 0x1f).toNat
    let ewRaw := ((w >>> 10) &&& 0x1f).toNat
    let fx := (x &&& 0x3ff).toNat
    let fw := (w &&& 0x3ff).toNat
    let ex : Int := if exRaw == 0 then -14 else (exRaw : Int) - 15
    let ew : Int := if ewRaw == 0 then -14 else (ewRaw : Int) - 15
    let mx : Nat := if exRaw == 0 then fx else 1024 + fx
    let mw : Nat := if ewRaw == 0 then fw else 1024 + fw
    let m : Nat := mx * mw
    let expSum : Int := ex + ew
    if expSum < -16 then
      { val := 0, posInf := false, negInf := false }
    else
      let q : Nat :=
        if expSum ≥ 4 then
          m <<< (expSum - 4).toNat
        else
          let shift := (4 - expSum).toNat
          (m + ((1 : Nat) <<< (shift - 1))) >>> shift
      if q ≥ q15OverflowLimit then
        if neg then { val := 0, posInf := false, negInf := true }
        else { val := 0, posInf := true, negInf := false }
      else
        { val := if neg then -(q : Int) else (q : Int), posInf := false, negInf := false }

/-- Exact fp16 bias conversion to signed Q15.16 (`biasToQ15`). -/
def biasToQ15 (b : UInt16) : MacAcc :=
  if (b &&& 0x7fff) == 0 then
    { val := 0, posInf := false, negInf := false }
  else
    let neg := (b >>> 15) == 1
    let ebRaw := ((b >>> 10) &&& 0x1f).toNat
    let fb := (b &&& 0x3ff).toNat
    let eb : Int := if ebRaw == 0 then -14 else (ebRaw : Int) - 15
    let mb : Nat := if ebRaw == 0 then fb else 1024 + fb
    let q : Nat :=
      if eb + 6 ≥ 0 then
        mb <<< (eb + 6).toNat
      else
        let shift := (-(eb + 6)).toNat
        (mb + ((1 : Nat) <<< (shift - 1))) >>> shift
    if q ≥ q15OverflowLimit then
      if neg then { val := 0, posInf := false, negInf := true }
      else { val := 0, posInf := true, negInf := false }
    else
      { val := if neg then -(q : Int) else (q : Int), posInf := false, negInf := false }

/-- Signed 32-bit Q15.16 accumulation with sticky `posInf` / `negInf` flags (`macAdd`). -/
def macAdd (a b : MacAcc) : MacAcc :=
  let pos := a.posInf || b.posInf
  let neg := a.negInf || b.negInf
  if pos || neg then
    { val := 0, posInf := pos, negInf := neg }
  else
    let sum := a.val + b.val
    if sum > q15MaxVal then { val := 0, posInf := true, negInf := false }
    else if sum < q15MinVal then { val := 0, posInf := false, negInf := true }
    else { val := sum, posInf := false, negInf := false }

/-- Exact zero-`Float` Q21.10 (`2^-10` units) input × affine integer weight product (`macProdQuant`,
    silicon-verified on H16 & H17). Zero check `(x &&& 0x7fff) == 0 || qz == 0` precedes the
    `expRaw >= 27` (`|x| >= 4096.0`) sticky-Inf check; no flush threshold on small shifts. -/
def macProdQuant (x : UInt16) (qz : Int) : MacAcc :=
  if (x &&& 0x7fff) == 0 || qz == 0 then
    { val := 0, posInf := false, negInf := false }
  else
    let expRaw := ((x >>> 10) &&& 0x1f).toNat
    let frac := (x &&& 0x3ff).toNat
    let xNeg := (x >>> 15) == 1
    let neg := xNeg != (qz < 0)
    if expRaw ≥ 27 then
      { val := 0, posInf := !neg, negInf := neg }
    else
      let sig : Nat := if expRaw == 0 then frac else 1024 + frac
      let e : Int := if expRaw == 0 then -24 else (expRaw : Int) - 25
      let prod : Nat := sig * qz.natAbs
      let shift : Int := e + 10
      let mag : Nat :=
        if shift ≥ 0 then
          prod <<< shift.toNat
        else
          let rsh := (-shift).toNat
          (prod + ((1 : Nat) <<< (rsh - 1))) >>> rsh
      if mag ≥ q15OverflowLimit then
        { val := 0, posInf := !neg, negInf := neg }
      else
        { val := if neg then -(mag : Int) else (mag : Int), posInf := false, negInf := false }

/-- Exact zero-`Float` folded fp16 bias conversion to signed Q21.10 (`biasToQ15Quant`,
    silicon-verified on H16 & H17). -/
def biasToQ15Quant (foldedBias : UInt16) (biasShift : Nat) : MacAcc :=
  if (foldedBias &&& 0x7fff) == 0 then
    { val := 0, posInf := false, negInf := false }
  else
    let expRaw := ((foldedBias >>> 10) &&& 0x1f).toNat
    let frac := (foldedBias &&& 0x3ff).toNat
    let neg := (foldedBias >>> 15) == 1
    if expRaw == 31 then
      { val := 0, posInf := !neg, negInf := neg }
    else
      let sig : Nat := if expRaw == 0 then frac else 1024 + frac
      let e : Int := if expRaw == 0 then -24 else (expRaw : Int) - 25
      let shift : Int := e + (biasShift : Int) + 10
      let mag : Nat :=
        if shift ≥ 0 then
          sig <<< shift.toNat
        else
          let rsh := (-shift).toNat
          (sig + ((1 : Nat) <<< (rsh - 1))) >>> rsh
      if mag ≥ q15OverflowLimit then
        { val := 0, posInf := !neg, negInf := neg }
      else
        { val := if neg then -(mag : Int) else (mag : Int), posInf := false, negInf := false }

/-- Decode one affine integer weight difference `q - z ∈ [-255, 255]` for `uint8`, `int8`, `uint4`, `int4`. -/
def quantDecodeDiff (wKind : UInt32) (hasZP : Bool) (code zp : UInt8) : Int :=
  if wKind == wKindUint8 then
    let q : Int := code.toNat
    let z : Int := if hasZP then zp.toNat else 0
    q - z
  else if wKind == wKindInt8 then
    let q : Int := if code.toNat ≥ 128 then (code.toNat : Int) - 256 else code.toNat
    let z : Int := if hasZP then (if zp.toNat ≥ 128 then (zp.toNat : Int) - 256 else zp.toNat) else 0
    q - z
  else if wKind == wKindUint4 then
    let c := (code &&& 0x0f).toNat
    let q : Int := c
    let z : Int := if hasZP then zp.toNat else 0
    q - z
  else if wKind == wKindInt4 then
    let c := (code &&& 0x0f).toNat
    let q : Int := if c ≥ 8 then (c : Int) - 16 else c
    let z : Int := if hasZP then (if zp.toNat ≥ 128 then (zp.toNat : Int) - 256 else zp.toNat) else 0
    q - z
  else
    0

/-- Final Q15.16 → fp16 conversion with ties-away-from-zero rounding and ±Inf overflow (`q15ToFp16`). -/
def q15ToFp16 (a : MacAcc) : UInt16 :=
  if a.posInf && a.negInf then 0x0000
  else if a.posInf then 0x7c00
  else if a.negInf then 0xfc00
  else if a.val == 0 then 0x0000
  else
    let sign : UInt16 := if a.val < 0 then 0x8000 else 0x0000
    let m : Nat := a.val.natAbs
    if m < 4 then
      sign ||| (m * 256).toUInt16
    else
      let k := Nat.log2 m
      let exp0 := k - 1
      let (exp, mant) :=
        if k ≤ 10 then
          (exp0, m <<< (10 - k))
        else
          let s := k - 10
          let rounded := (m + ((1 : Nat) <<< (s - 1))) >>> s
          if rounded == 2048 then (exp0 + 1, 1024) else (exp0, rounded)
      if exp ≥ 31 then
        sign ||| 0x7c00
      else
        sign ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16

/-! ### Extended-Exponent fp16 (`ExtF16`) and General 128-byte NE LUT Semantics (H16 & H17) -/

/-- Extended-exponent 11-bit fp16 representation (zero `Float`):
    - Zero: `sign = false, isInf = false, mant = 0, exp = 0` (`extZero`)
    - Infinity: `sign = s, isInf = true, mant = 0, exp = 0` (`extInf s`)
    - Finite non-zero: `(-1)^sign * mant * 2^exp` with `mant ∈ [1024, 2047]` and unbounded `exp : Int`. -/
structure ExtF16 where
  sign : Bool
  isInf : Bool
  mant : Nat
  exp : Int
  deriving Repr, BEq, DecidableEq

def extZero : ExtF16 := { sign := false, isInf := false, mant := 0, exp := 0 }

def extInf (s : Bool) : ExtF16 := { sign := s, isInf := true, mant := 0, exp := 0 }

def extIsZero (x : ExtF16) : Bool := !x.isInf && x.mant == 0

/-- Decode a raw fp16 bit pattern (via `neNorm`) into `ExtF16`. -/
def f16ToExt (u : UInt16) : ExtF16 :=
  let u := neNorm u
  if u == 0 then extZero
  else
    let sign := (u &&& 0x8000) != 0
    let expRaw := ((u >>> 10) &&& 0x1f).toNat
    let frac := (u &&& 0x3ff).toNat
    if expRaw == 31 then extInf sign
    else if expRaw == 0 then
      let msb := Nat.log2 frac
      let shift := 10 - msb
      { sign := sign, isInf := false, mant := frac <<< shift, exp := -24 - (shift : Int) }
    else
      { sign := sign, isInf := false, mant := 1024 + frac, exp := (expRaw : Int) - 25 }

/-- Decode a raw fp16 bit pattern without `neNorm`, treating `expRaw == 31` (`±Inf`/NaN) as
    a normal significand `1024 + frac` with exponent `31 - 25 = 6` (matching standalone NE
    pre-LUT scale hardware). -/
def f16ToExtRaw (u : UInt16) : ExtF16 :=
  if (u &&& 0x7fff) == 0 then extZero
  else
    let sign := (u &&& 0x8000) != 0
    let expRaw := ((u >>> 10) &&& 0x1f).toNat
    let frac := (u &&& 0x3ff).toNat
    if expRaw == 0 then
      let msb := Nat.log2 frac
      let shift := 10 - msb
      { sign := sign, isInf := false, mant := frac <<< shift, exp := -24 - (shift : Int) }
    else
      { sign := sign, isInf := false, mant := 1024 + frac, exp := (expRaw : Int) - 25 }

/-- Clamp a finite `ExtF16` overflowing fp16 exponent (`exp ≥ 6`, i.e. `expRaw ≥ 31`) to `±Inf`. -/
def clampExt (x : ExtF16) : ExtF16 :=
  if x.isInf || x.mant == 0 then x
  else if x.exp ≥ 6 then extInf x.sign
  else x

/-- Normalize `(sign, m, e)` to an 11-bit significand `ExtF16` with ties-away-from-zero rounding. -/
def normRtaz (sign : Bool) (m : Nat) (e : Int) : ExtF16 :=
  if m == 0 then extZero
  else
    let msb := Nat.log2 m
    if msb ≤ 10 then
      let shift := 10 - msb
      { sign := sign, isInf := false, mant := m <<< shift, exp := e - (shift : Int) }
    else
      let shift := msb - 10
      let half := (1 : Nat) <<< (shift - 1)
      let q := (m + half) >>> shift
      let eOut := e + (shift : Int)
      if q ≥ 2048 then
        { sign := sign, isInf := false, mant := q >>> 1, exp := eOut + 1 }
      else
        { sign := sign, isInf := false, mant := q, exp := eOut }

/-- Encode an `ExtF16` back to a normalized fp16 word (ties-away-from-zero subnormal rounding). -/
def extToF16 (x : ExtF16) : UInt16 :=
  if x.isInf then
    if x.sign then 0xfc00 else 0x7c00
  else if x.mant == 0 then
    0x0000
  else
    let signBit : UInt16 := if x.sign then 0x8000 else 0x0000
    let expRaw : Int := x.exp + 25
    if expRaw ≥ 31 then
      signBit ||| 0x7c00
    else if expRaw ≥ 1 then
      signBit ||| ((expRaw.toNat.toUInt16) <<< 10) ||| ((x.mant - 1024).toUInt16)
    else
      let shift : Nat := (-24 - x.exp).toNat
      if shift > 12 then
        0x0000
      else
        let half := (1 : Nat) <<< (shift - 1)
        let q := (x.mant + half) >>> shift
        if q == 0 then 0x0000
        else if q ≥ 1024 then signBit ||| 0x0400
        else signBit ||| q.toUInt16

def extAbs (x : ExtF16) : ExtF16 := { x with sign := false }

def extNeg (x : ExtF16) : ExtF16 :=
  if !x.isInf && x.mant == 0 then extZero else { x with sign := !x.sign }

/-- Standard total order on `ExtF16` over `[-Inf, ..., 0, ..., +Inf]`. -/
def extCmp (a b : ExtF16) : Ordering :=
  let az := extIsZero a
  let bz := extIsZero b
  if az && bz then .eq
  else if az then if b.sign then .gt else .lt
  else if bz then if a.sign then .lt else .gt
  else if a.sign != b.sign then if a.sign then .lt else .gt
  else
    let magOrd : Ordering :=
      if a.isInf && b.isInf then .eq
      else if a.isInf then .gt
      else if b.isInf then .lt
      else match compare a.exp b.exp with
        | .eq => compare a.mant b.mant
        | o => o
    if a.sign then magOrd.swap else magOrd

/-- Extended-exponent fp16 multiply with ties-away-from-zero rounding (`0 * ±Inf = 0`). -/
def extMul (a b : ExtF16) : ExtF16 :=
  let sign := a.sign != b.sign
  if a.isInf || b.isInf then
    if (!a.isInf && a.mant == 0) || (!b.isInf && b.mant == 0) then extZero
    else extInf sign
  else if a.mant == 0 || b.mant == 0 then extZero
  else normRtaz sign (a.mant * b.mant) (a.exp + b.exp)

/-- Extended-exponent fp16 addition with ties-away-from-zero rounding (`+Inf + -Inf = 0`). -/
def extAdd (a b : ExtF16) : ExtF16 :=
  if a.isInf || b.isInf then
    if a.isInf && b.isInf && a.sign != b.sign then extZero
    else if a.isInf then a
    else b
  else if a.mant == 0 then b
  else if b.mant == 0 then a
  else
    let (a, b) := if a.exp ≥ b.exp then (a, b) else (b, a)
    let diff := (a.exp - b.exp).toNat
    if diff > 40 then a
    else
      let ma := a.mant <<< diff
      let mb := b.mant
      if a.sign == b.sign then normRtaz a.sign (ma + mb) b.exp
      else if ma == mb then extZero
      else if ma > mb then normRtaz a.sign (ma - mb) b.exp
      else normRtaz b.sign (mb - ma) b.exp

def extSub (a b : ExtF16) : ExtF16 := extAdd a (extNeg b)

def intToExt (n : Int) : ExtF16 :=
  if n == 0 then extZero else normRtaz (n < 0) n.natAbs 0

/-- Split a non-negative finite `ExtF16` into `(intPart, fracPart)`. -/
def splitUnsigned (u : ExtF16) : Nat × ExtF16 :=
  if u.mant == 0 then (0, extZero)
  else if u.exp ≥ 0 then (u.mant <<< u.exp.toNat, extZero)
  else
    let sh := (-u.exp).toNat
    if sh ≥ 64 then (0, u)
    else
      let intPart := u.mant >>> sh
      let rem := u.mant &&& (((1 : Nat) <<< sh) - 1)
      (intPart, normRtaz false rem u.exp)

/-- General 128-byte NE LUT table decoded from `__KERN_0`. -/
structure LutTable where
  lo : UInt16
  hi : UInt16
  outLo : UInt16
  outHi : UInt16
  ys : Array UInt16
  ls : UInt16
  li : UInt16
  rs : UInt16
  ri : UInt16
  k : UInt16
  mode : UInt16
  deriving Repr, BEq, DecidableEq

/-- Decode and validate a general 128-byte NE LUT from `kBytes` at `lutOff`. -/
def decodeLutBytes (kBytes : ByteArray) (lutOff : Nat) : Except String LutTable := do
  if lutOff + 128 > kBytes.size then
    .error s!"LUT: range [{lutOff}, {lutOff + 128}) exceeds __KERN_0 size {kBytes.size}"
  let rd (i : Nat) : Except String UInt16 := readU16LE kBytes (lutOff + 2 * i)
  let lo ← rd 0
  let hi ← rd 1
  let outLo ← rd 2
  let outHi ← rd 3
  let mut ys : Array UInt16 := Array.mkEmpty 33
  for i in [:33] do
    let y ← rd (4 + i)
    if neNorm y != y then
      unsupported s!"LUT sample word {4 + i} ({toHex y.toNat}) must be a normalized fp16 value"
    ys := ys.push y
  let ls ← rd 37
  let li ← rd 38
  let rs ← rd 39
  let ri ← rd 40
  let k ← rd 41
  let mode ← rd 42
  for i in [43 : 64] do
    let r ← rd i
    if r != 0 then
      .error s!"LUT reserved word {i} is non-zero ({toHex r.toNat})"
  if neNorm lo != lo || neNorm hi != hi || neNorm outLo != outLo || neNorm outHi != outHi ||
     neNorm ls != ls || neNorm li != li || neNorm rs != rs || neNorm ri != ri then
    unsupported "LUT boundary/output/slope/intercept words must be normalized fp16 values"
  if f16Ord lo > f16Ord hi then
    .error s!"LUT lo ({toHex lo.toNat}) > hi ({toHex hi.toNat})"
  if lo == hi && outLo != outHi then
    .error s!"LUT lo == hi ({toHex lo.toNat}) with outLo ({toHex outLo.toNat}) != outHi ({toHex outHi.toNat})"
  if (mode &&& 0xff00) != 0 then
    unsupported s!"LUT mode {toHex mode.toNat} has non-zero upper byte"
  let sym := mode &&& 0xe0
  let base := mode &&& 0x1f
  if sym != 0x00 && sym != 0x20 && sym != 0x60 && sym != 0x80 && sym != 0xa0 && sym != 0xc0 then
    unsupported s!"LUT symmetry flags {toHex sym.toNat} (mode={toHex mode.toNat})"
  let kOk : Bool :=
    if base == 0x01 then k == 0x0040
    else if base == 0x05 || base == 0x06 then k.toNat ≤ 4
    else if base == 0x07 || base == 0x09 then k.toNat ≤ 5
    else if base == 0x00 || base == 0x02 || base == 0x11 || base == 0x0a then k.toNat ≤ 15
    else false
  if !kOk then
    unsupported s!"LUT mode base {toHex base.toNat} with k = {toHex k.toNat}"
  if (base == 0x05 || base == 0x06 || base == 0x09) && !(f16Ord lo ≥ f16Ord 0x0000) then
    unsupported s!"LUT mode base {toHex base.toNat} requires lo >= 0 (got {toHex lo.toNat})"
  pure { lo := lo, hi := hi, outLo := outLo, outHi := outHi, ys := ys,
         ls := ls, li := li, rs := rs, ri := ri, k := k, mode := mode }

/-- Bit-exact zero-`Float` evaluation of a general 128-byte NE LUT (verified 0/65,536 bit diffs
    on Apple M4 H16 and M5 H17 silicon for both standalone `fromConv = false` and fused
    convolution `fromConv = true`). -/
def LutTable.eval (t : LutTable) (preScale : UInt16) (inputShift? : Option UInt16) (u : UInt16)
    (fromConv : Bool := false) : UInt16 :=
  -- 1 & 2. Optional input shift + pre-LUT scale (0x4910)
  let x : ExtF16 :=
    if fromConv then
      let x0 := f16ToExt (neNorm u)
      if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
    else
      match inputShift? with
      | some sh =>
        let xRaw := q15ToFp16 (macAdd (biasToQ15 (neNorm u)) (biasToQ15 (neNorm sh)))
        let x0 := f16ToExt xRaw
        if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
      | none =>
        if preScale == 0x3c00 then f16ToExt u
        else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw preScale))
  -- 3. Symmetry flags
  let sym := t.mode &&& 0xe0
  let base := t.mode &&& 0x1f
  let isNeg := x.sign && (x.isInf || x.mant != 0)
  if sym == 0xc0 && isNeg then
    0x0000
  else
    let (xp, negOut) : ExtF16 × Bool :=
      if sym == 0x00 then (x, false)
      else if sym == 0x20 then (extAbs x, false)
      else if sym == 0x60 then if isNeg then (extAbs x, true) else (x, false)
      else if sym == 0x80 then (x, false)
      else if sym == 0xa0 then if isNeg then (extAbs x, false) else (x, true)
      else (x, false)
    -- 4. Bounds clamp & grid evaluation
    let lo := f16ToExt t.lo
    let hi := f16ToExt t.hi
    let outLo := f16ToExt t.outLo
    let outHi := f16ToExt t.outHi
    let lerpDir (iBase iNext : Nat) (frac : ExtF16) : ExtF16 :=
      let y0 := f16ToExt (t.ys.getD iBase 0x0000)
      if frac.mant == 0 then y0
      else
        let y1 := f16ToExt (t.ys.getD iNext 0x0000)
        extAdd y0 (extMul frac (extSub y1 y0))
    let res : ExtF16 :=
      if extCmp xp lo != .gt then outLo
      else if extCmp xp hi != .lt then outHi
      else
        let xpNeg := xp.sign && (xp.isInf || xp.mant != 0)
        let xpZero := !xp.isInf && xp.mant == 0
        let ls := f16ToExt t.ls
        let li := f16ToExt t.li
        let rs := f16ToExt t.rs
        let ri := f16ToExt t.ri
        let kInt : Int := t.k.toNat
        if base == 0x01 then
          if xpZero then f16ToExt (t.ys.getD 0 0x0000)
          else if xpNeg then extAdd (extMul ls xp) li
          else extAdd (extMul rs xp) ri
        else if base == 0x00 then
          if xpNeg then extAdd (extMul ls xp) li
          else if xp.isInf then extAdd (extMul rs xp) ri
          else
            let (idx, frac) := splitUnsigned { xp with exp := xp.exp + kInt }
            if idx ≥ 32 then extAdd (extMul rs xp) ri
            else lerpDir idx (idx + 1) frac
        else if base == 0x02 then
          if !xpNeg then extAdd (extMul rs xp) ri
          else if xp.isInf then extAdd (extMul ls xp) li
          else
            let (idx, frac) := splitUnsigned { extAbs xp with exp := xp.exp + kInt }
            if idx ≥ 32 then extAdd (extMul ls xp) li
            else lerpDir (32 - idx) (31 - idx) frac
        else if base == 0x11 then
          if xp.isInf then
            if xpNeg then extAdd (extMul ls xp) li else extAdd (extMul rs xp) ri
          else
            let (idx, frac) := splitUnsigned { extAbs xp with exp := xp.exp + kInt }
            if idx ≥ 16 then
              if xpNeg then extAdd (extMul ls xp) li else extAdd (extMul rs xp) ri
            else if xpZero then f16ToExt (t.ys.getD 16 0x0000)
            else if !xpNeg then lerpDir (16 + idx) (17 + idx) frac
            else lerpDir (16 - idx) (15 - idx) frac
        else if base == 0x05 || base == 0x06 then
          if xpZero || xpNeg then outLo
          else if xp.isInf then (if base == 0x05 then extInf false else extZero)
          else
            let e : Int := xp.exp + 11
            let (mExp, q) := if e % 2 == 0 then (-11 + kInt, e / 2) else (-10 + kInt, (e - 1) / 2)
            let (idx, frac) := splitUnsigned { sign := false, isInf := false, mant := xp.mant, exp := mExp }
            let val := lerpDir idx (idx + 1) frac
            if val.isInf || val.mant == 0 then val
            else { val with exp := if base == 0x05 then val.exp + q else val.exp - q }
        else if base == 0x07 then
          if xpZero then extInf false
          else if xp.isInf then extZero
          else
            let e : Int := xp.exp + 11
            let (idx, frac) := splitUnsigned { sign := false, isInf := false, mant := xp.mant, exp := -11 + kInt }
            let val := lerpDir idx (idx + 1) frac
            if val.isInf || val.mant == 0 then val
            else { val with exp := val.exp - e }
        else if base == 0x09 then
          if xpZero || xpNeg then outLo
          else if xp.isInf then extInf false
          else
            let e : Int := xp.exp + 11
            let (idx, frac) := splitUnsigned { sign := false, isInf := false, mant := xp.mant, exp := -11 + kInt }
            let lv := lerpDir idx (idx + 1) frac
            extAdd (intToExt e) lv
        else if base == 0x0a then
          if xpZero then f16ToExt (t.ys.getD 0 0x0000)
          else if xp.isInf then (if xpNeg then extZero else extInf false)
          else
            let (idxAll, frac) := splitUnsigned { extAbs xp with exp := xp.exp + kInt }
            let qMag : Int := idxAll / 32
            let remIdx := idxAll % 32
            let (q, val) :=
              if !xpNeg then (qMag, lerpDir remIdx (remIdx + 1) frac)
              else if remIdx == 0 && frac.mant == 0 then (-qMag, f16ToExt (t.ys.getD 0 0x0000))
              else (-qMag - 1, lerpDir (32 - remIdx) (31 - remIdx) frac)
            if val.isInf || val.mant == 0 then val
            else { val with exp := val.exp + q }
        else
          extZero
    -- 5. Output conversion + sign override (`sym == 0x80`) / sign flip
    let resSigned : ExtF16 :=
      if sym == 0x80 then
        if res.isInf || res.mant != 0 then
          { res with sign := !isNeg }
        else res
      else res
    let out := extToF16 resSigned
    if negOut && out != 0x0000 then out ^^^ 0x8000 else out

/-- Exact piecewise-linear 128-byte NE LUT (`k = 0x40`, `mode ∈ {0x0001, 0x0021}`,
    `li = ri = 0`, `ls ∈ {0, +1, -1}`, `rs ∈ {0, +1}`, constant sample table `y[0..32] = f0`). -/
structure PwlLut where
  lo : UInt16
  hi : UInt16
  outLo : UInt16
  outHi : UInt16
  f0 : UInt16
  ls : UInt16
  rs : UInt16
  mode : UInt16
  deriving Repr, DecidableEq

/-- Bit-exact evaluation of an exact PWL NE LUT on an fp16 input word. -/
def PwlLut.eval (t : PwlLut) (u : UInt16) : UInt16 :=
  let x0 := neNorm u
  let x := if t.mode == 0x0021 then x0 &&& 0x7fff else x0
  if f16Ord x ≤ f16Ord t.lo then t.outLo
  else if f16Ord x ≥ f16Ord t.hi then t.outHi
  else if x == 0x0000 then t.f0
  else
    let slope := if (x &&& 0x8000) != 0 then t.ls else t.rs
    if slope == 0x0000 then 0x0000
    else if slope == 0x3c00 then x
    else x ^^^ 0x8000

/-- Every register a single-task non-LUT standalone NE activation task may write. -/
def neActRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH,
  regNeCommon, regNeTile, regTargetCfg,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regNeOp, regNeScale, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- Every register a single-task LUT standalone NE activation task (without input shift) may write. -/
def neActLutRegs : List Nat :=
  neActRegs ++ [regNeCfg, regLutCfg, regLutSize, regLutBaseLo, regLutBaseHi]

/-- Every register a single-task LUT standalone NE activation task with input shift (`noShift = 0`)
    may write. -/
def neActLutShiftRegs : List Nat :=
  neActLutRegs ++ [regNeActShiftEn, regScalarBias]

/-- Decode and validate the 128-byte `__KERN_0` LUT descriptor and table for a standalone NE
    activation task. -/
def decodeLutTable (hwx : ByteArray) (info : HwxInfo) (ws : Array DecodedWrite) :
    Except String LutTable := do
  if (← reg ws regNeCfg "neCfg") != neActCfgValue then
    unsupported "NE LUT neCfg mismatch"
  let lutCfg ← reg ws regLutCfg "lutCfg"
  if (← decodeFieldChecked chunkSlotLayout lutCfg "enable") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "on20") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "task") != 0 then
    unsupported "unsupported NE LUT lutCfg"
  if (← reg ws regLutSize "lutSize") != 128 then
    unsupported "NE LUT size != 128"
  let some wLo := ws.find? (·.byteAddr == regLutBaseLo) | .error "LUT: missing lutBaseLo register"
  let some wHi := ws.find? (·.byteAddr == regLutBaseHi) | .error "LUT: missing lutBaseHi register"
  let some slot := wLo.barSlot | .error "LUT: lutBaseLo carries no BAR slot"
  if wHi.barSlot != some slot then .error "LUT: lutBaseLo/Hi BAR slot mismatch"
  let kSec ← match ← resolveBarTarget info slot with
    | .kernel k => pure k
    | _ => unsupported "LUT BAR slot does not target __KERN_0"
  if !info.relocPatchOffsets.contains wLo.payloadOffset.toUInt32 then
    .error "LUT: missing Mach-O relocation for lutBaseLo"
  let lutOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if lutOff % 64 != 0 then .error s!"LUT: offset {lutOff} is not 64-byte aligned"
  if lutOff + 128 > kSec.size.toNat then
    .error s!"LUT: range [{lutOff}, {lutOff + 128}) exceeds __KERN_0 size {kSec.size}"
  let kBytes ← readSlice hwx kSec.offset.toNat kSec.size.toNat
  decodeLutBytes kBytes lutOff

/-- Run a standalone single-task NE activation program on raw fp16 word surfaces. -/
def runNeAct (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface UInt16)) :
    Except String (Array (Surface UInt16)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[0]? | .error "program has no task"
  if tasks.size != 1 then unsupported s!"{tasks.size} tasks (only a single task is modelled)"
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  if classifyTask task != .neAct then unsupported "task is not a standalone NE activation task"
  if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
    unsupported "NE activation dwGroups perGroupIn != 1"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 0 then
    unsupported "NE activation neTile ocg != 0"
  let neOp ← reg ws regNeOp "neOp"
  let noShift ← decodeFieldChecked neActOpLayout neOp "noShift"
  let relu ← decodeFieldChecked neActOpLayout neOp "relu"
  let lut ← decodeFieldChecked neActOpLayout neOp "lut"
  if relu == 1 && lut == 1 then
    unsupported "NE activation with both relu and lut enabled"
  let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
  if lut == 0 && relu == 0 then
    if noShift != 1 then unsupported "non-LUT NE activation with input shift enabled"
    if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
    runOneSrc info ws inputs neActRegs neNorm
  else if lut == 0 && relu == 1 then
    if noShift != 1 then unsupported "NE relu activation with input shift enabled"
    if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
    runOneSrc info ws inputs neActRegs neRelu
  else if lut == 1 && relu == 0 then
    let preScale := neScaleVal.toUInt16
    if !neIsFiniteNorm preScale then
      unsupported s!"NE LUT pre-LUT scale {toHex preScale.toNat} is not finite normalized fp16"
    let tbl ← decodeLutTable hwx info ws
    if noShift == 1 then
      runOneSrc info ws inputs neActLutRegs (fun u => tbl.eval preScale none u false)
    else
      if (← decodeFieldChecked neActShiftEnLayout (← reg ws regNeActShiftEn "neActShiftEn") "enable") != 1 then
        unsupported "NE LUT input shift enabled without neActShiftEn = 1"
      let shiftVal ← decodeFieldChecked scalarBiasLayout (← reg ws regScalarBias "scalarBias") "val"
      let shiftBits := shiftVal.toUInt16
      if !neIsFiniteNorm shiftBits then
        unsupported s!"NE LUT input shift {toHex shiftBits.toNat} is not finite normalized fp16"
      runOneSrc info ws inputs neActLutShiftRegs (fun u => tbl.eval preScale (some shiftBits) u false)
  else
    unsupported "NE activation neOp mode"

instance : Fp16Codec UInt16 where
  ofF16 := id
  toF16 := id

/-! ## Multi-task machine model (PE + NE Act + NE Conv over Input/Output Surfaces, L2 SRAM, and BAR 3 Scratch)

### Model Assumptions & Scope
- `runProgram` executes decoded tasks sequentially in task-stream order without modelling
  inter-task wait/handoff bits, `depKind`/`depDist`, `liveL2Mask`, or task headers; those
  synchronization and framing invariants remain verified independently by `Vane.Verify`.
- DMA-mode ports (`portModeDma`) still stage tiles through L2 SRAM on hardware (`src1Stage`,
  `src2Stage`, `resStage`). `stepOneSrc`, `stepTwoSrc`, and `stepNeConv` decode those exact L2
  staging footprints (matching `Vane.Verify`), enforce intra-task L2 write disjointness (allowing
  read-read sharing such as `add(v, v)`), reject same-task source/result overlaps in any
  shared memory target (L2, BAR 3 scratch, or output surface), and poison every DMA staging
  range in `ProgState.l2` to `none`.
- Generalized 4D weightless NE view/copy/transpose tasks (`.neView`, `D = 1`, plain copy/reshape
  and T-mode `C ↔ W` transpose) are executed by their own step `stepNeView`, validating
  `neViewCommonLayout` (`transposeOut`, `transposeWideGroup`), strides, and staging footprints.
- Native fp16 NE convolutions (`stepNeConv`, `wide3x3 = 0`) execute bit-exact signed Q15.16 MAC
  accumulation in hardware `(ci, convPhaseTapSlots)` order over decoded `__KERN_0` chunks (both
  uncompressed dense and zero-skipping sparse) with optional bias (`biasInKernel` or `scalarBias`)
  and optional fused ReLU or 128-byte NE LUT (`decodeLutBytes`).
-/

/-- Post-MAC fused activation on the fp16-rounded NE MAC result (`neConvPostOp`). -/
def neConvPostOp (relu : Bool) (lut? : Option LutTable) (neScale : UInt16) (u : UInt16) : UInt16 :=
  match lut? with
  | some tbl => tbl.eval neScale none u true
  | none => if relu then neRelu u else u

/-- Ceiling integer division (spec-owned helper). -/
def convCeilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

/-- Generalized phase-grouped tap-slot list for `(kh, kw, sy, sx)` in hardware `(p, q, r, c)` order.
    Matches `Vane.Conv.phaseTapSlots kh kw sx sy`. -/
def convPhaseTapSlots (kh kw sy sx : Nat) : Array (Option Nat) :=
  let rCnt := convCeilDiv kh sy
  let cCnt := convCeilDiv kw sx
  ((List.range sy).flatMap fun p =>
    (List.range sx).flatMap fun q =>
      (List.range rCnt).flatMap fun r =>
        (List.range cCnt).map fun c =>
          let ky := r * sy + p
          let kx := c * sx + q
          if ky < kh && kx < kw then some (ky * kw + kx) else none).toArray

/-- Convert a Q21.10 quantized MAC accumulator to extended-exponent fp16 (`ExtF16`). -/
def q15QuantToExtF16 (a : MacAcc) : ExtF16 :=
  if a.posInf && a.negInf then extZero
  else if a.posInf then extInf false
  else if a.negInf then extInf true
  else if a.val == 0 then extZero
  else normRtaz (a.val < 0) a.val.natAbs (-10)

/-- Decode a hardware fp16 scale word `s` and power-of-two shift `pexp` (`s * 2^-pexp`) as `ExtF16`. -/
def scaleToExt (s : UInt16) (pexp : Nat) : ExtF16 :=
  let e := f16ToExt s
  if e.isInf || e.mant == 0 then e else { e with exp := e.exp - (pexp : Int) }

/-- Shared bit-exact zero-`Float` scaled-integer NE convolution pixel evaluator in hardware
    `(ci, convPhaseTapSlots)` order (skipping out-of-bounds padded pixels and `none` slots),
    followed by `ExtF16` post-MAC scaling (`q15QuantToExtF16`, `scaleToExt`, `extMul`, `extToF16`)
    and optional `neRelu` (silicon-verified bit-exact on H16 & H17). -/
def evalNeConvQuantIntPixel
    (hin win cin kh kw pt pl : Nat)
    (wKind : UInt32) (hasZP biasInKernel : Bool)
    (scalePexp biasShift : Nat) (relu : Bool)
    (readIn : Nat → Nat → Nat → UInt16)
    (codeAt : Nat → Nat → Nat → UInt8)
    (zpAt : Nat → UInt8)
    (scaleAt : Nat → UInt16)
    (biasAt : Nat → UInt16)
    (oc oy ox : Nat) : UInt16 :=
  let tapSlots := convPhaseTapSlots kh kw 1 1
  let acc0 : MacAcc :=
    if biasInKernel then biasToQ15Quant (biasAt oc) biasShift
    else { val := 0, posInf := false, negInf := false }
  let zp := zpAt oc
  let acc := (List.range cin).foldl (fun accCi ci =>
    tapSlots.foldl (fun accTp tpOpt =>
      match tpOpt with
      | none => accTp
      | some tp =>
        let ky := tp / kw
        let kx := tp % kw
        let iySigned : Int := (oy + ky : Nat) - (pt : Int)
        let ixSigned : Int := (ox + kx : Nat) - (pl : Int)
        if 0 ≤ iySigned ∧ iySigned < (hin : Int) ∧ 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
          let x := readIn ci iySigned.toNat ixSigned.toNat
          macAdd accTp (macProdQuant x (quantDecodeDiff wKind hasZP (codeAt oc ci tp) zp))
        else
          accTp
    ) accCi
  ) acc0
  let u := extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt (scaleAt oc) scalePexp))
  if relu then neRelu u else u

/-- Pure LSB-first `width`-bit code unpacker reading at byte base `baseOff` inside `bytes`. -/
@[inline] def unpackCodeLSBAt (width : Nat) (bytes : ByteArray) (baseOff i : Nat) : UInt8 :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let g := i * width + k'
      let bIdx := baseOff + g / 8
      let r := g % 8
      let bit :=
        if h : bIdx < bytes.size then
          ((bytes[bIdx].toNat >>> r) &&& 1) <<< k'
        else 0
      go k' (acc ||| bit)
  -- Byte and nibble codes never cross a byte boundary. Preserve the
  -- bit reader's zero extension even for a truncated buffer.
  if width = 8 then
    if h : baseOff + i < bytes.size then bytes[baseOff + i] else 0
  else if width = 4 then
    let j := baseOff + i / 2
    if h : j < bytes.size then
      if i % 2 = 0 then bytes[j] &&& (0x0f : UInt8) else bytes[j] >>> (4 : UInt8)
    else 0
  else
    (go width 0).toUInt8

/-- Shared bit-exact fp16 NE convolution pixel evaluator (pre-post-op) in hardware
    `(ci, convPhaseTapSlots)` accumulation order, shared by `stepNeConv`, `DagAneDesc`, and `CoreFp16Sem`.
    When `edgePad = true`, out-of-bounds input coordinates clamp to `[0, hin - 1] × [0, win - 1]`
    instead of reading `0x0000`. -/
def evalNeConvPixel
    (hin win cinW kh kw sy sx pt pl : Nat)
    (isDw : Bool)
    (readIn : Nat → Nat → Nat → UInt16)
    (weightAt : Nat → Nat → Nat → UInt16)
    (biasAt : Nat → UInt16)
    (oc oy ox : Nat)
    (edgePad : Bool := false) : UInt16 :=
  let tapSlots := convPhaseTapSlots kh kw sy sx
  let acc0 := biasToQ15 (biasAt oc)
  let acc := (List.range cinW).foldl (fun accCi ci =>
    let inCh := if isDw then oc else ci
    tapSlots.foldl (fun accTp tpOpt =>
      match tpOpt with
      | none => accTp
      | some tp =>
        let ky := tp / kw
        let kx := tp % kw
        let iySigned : Int := (oy * sy + ky : Nat) - (pt : Int)
        let ixSigned : Int := (ox * sx + kx : Nat) - (pl : Int)
        let x : UInt16 :=
          if edgePad then
            if hin == 0 || win == 0 then 0x0000
            else
              let iy : Nat := if iySigned < 0 then 0 else min (hin - 1) iySigned.toNat
              let ix : Nat := if ixSigned < 0 then 0 else min (win - 1) ixSigned.toNat
              readIn inCh iy ix
          else if 0 ≤ iySigned ∧ iySigned < (hin : Int) ∧ 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
            readIn inCh iySigned.toNat ixSigned.toNat
          else
            0x0000
        macAdd accTp (macProd x (weightAt oc ci tp))
    ) accCi
  ) acc0
  q15ToFp16 acc

/-- Expected `Win` register value for a convolution of width `w`, kernel `kw`, stride `sx`, pad `pl`, query width `wo`. -/
def convWinReg (w kw sx pl wo : Nat) (edgePad : Bool := false) : Nat :=
  if sx == 1 || edgePad then w else min w ((wo - 1) * sx + alignUp kw sx - pl)

/-- Expected `Hin` register value for a convolution of height `h`, kernel `kh`, stride `sy`, pad `pt`, query height `ho`. -/
def convHinReg (h kh sy pt ho : Nat) (edgePad : Bool := false) : Nat :=
  if sy == 1 || edgePad then h else min h ((ho - 1) * sy + alignUp kh sy - pt)

/-- Maximum input rows buffered in L2 per output row tile of height `th` for an NE conv. -/
def convInRows (kh kw h sy sx pt hout th : Nat) : Nat := Id.run do
  if th == 0 || hout == 0 then
    return 0
  if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
    return min th h
  let rk := alignUp kh sy
  let nTiles := convCeilDiv hout th
  let mut best := 0
  for i in [:nTiles] do
    let y0 := i * th
    let y1 := min hout (y0 + th)
    if y1 > y0 then
      let hi := min h ((y1 - 1) * sy + rk - pt)
      let lo := y0 * sy - pt
      let rows := hi - lo
      if rows > best then
        best := rows
  return best

/-- Spec-owned output channel block assignment `(o0, n)` for group `g ∈ 0 .. 2^f - 1`. -/
def convGroupBlocks (isDw : Bool) (cout f effOcg g : Nat) : Array (Nat × Nat) :=
  if isDw && f == 4 then
    let cnt := if g < cout then (cout - 1 - g) / 16 + 1 else 0
    Array.ofFn (n := cnt) fun r => (g + 16 * r.val, 1)
  else
    let groups := (1 : Nat) <<< f
    let blk := (1 : Nat) <<< effOcg
    let round := groups * blk
    let full := cout / round
    let rem := cout % round
    let fullBlocks : Array (Nat × Nat) :=
      Array.ofFn (n := full) fun r => (r.val * round + g * blk, blk)
    if rem > 0 then
      let base := rem / groups
      let extra := rem % groups
      let lastSize := base + (if g < extra then 1 else 0)
      let lastStart := g * base + min g extra
      if lastSize > 0 then fullBlocks.push (full * round + lastStart, lastSize)
      else fullBlocks
    else
      fullBlocks

/-- ANE L2 SRAM capacity in bytes (2 MiB, matching `Vane.Verify`). -/
def l2CapacityBytes : Nat := 0x200000

/-- Memory layout of a 3D `(C, H, W)` tensor port.
    Both layouts use `base + ch * chanStride + y * rowStride + 2 * x`, differing only in which
    dimension is outer (`chw`: channel outer for DRAM surfaces and BAR 3 scratch;
    `hcw`: row outer for L2 SRAM). -/
inductive MemLayout where
  | chw
  | hcw
  deriving Repr, BEq, DecidableEq

/-- A 3D `(C, H, W)` fp16 memory port in either CHW (DRAM/scratch) or HCW (L2 SRAM) layout. -/
structure MemPort where
  layout : MemLayout
  base : Nat
  chanStride : Nat
  rowStride : Nat
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `(ch, y, x)` through `p` (identical formula for `.chw` and `.hcw`). -/
def MemPort.offset (p : MemPort) (ch y x : Nat) : Nat :=
  p.base + ch * p.chanStride + y * p.rowStride + 2 * x

/-- Exact inverse of `MemPort.offset` inside `c × h × w`, when strides satisfy `checkStrides`. -/
def MemPort.coordOf (p : MemPort) (c h w b : Nat) : Option (Nat × Nat × Nat) :=
  if b < p.base then none else
    let j := b - p.base
    match p.layout with
    | .chw =>
      let ch := j / p.chanStride
      let y := j % p.chanStride / p.rowStride
      let xb := j % p.chanStride % p.rowStride
      if ch < c ∧ y < h ∧ xb % 2 = 0 ∧ xb / 2 < w then some (ch, y, xb / 2) else none
    | .hcw =>
      let y := j / p.rowStride
      let ch := j % p.rowStride / p.chanStride
      let xb := j % p.rowStride % p.chanStride
      if ch < c ∧ y < h ∧ xb % 2 = 0 ∧ xb / 2 < w then some (ch, y, xb / 2) else none

/-- 64-byte aligned byte extent of a `c × h × w` access through `p`. -/
def MemPort.extent (p : MemPort) (c h w : Nat) : Nat :=
  match p.layout with
  | .chw => alignUp (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride) 64
  | .hcw => alignUp (h * p.rowStride) 64

/-- Alignment and non-overlapping stride checks for a `c × h × w` access through `p`. -/
def MemPort.checkStrides (p : MemPort) (c h w : Nat) (name : String) : Except String Unit := do
  match p.layout with
  | .chw =>
    if p.base % 64 != 0 || p.rowStride % 64 != 0 || p.chanStride % 64 != 0 then
      .error s!"{name}: base or strides not 64-byte aligned"
    if p.rowStride < 2 * w || p.chanStride < h * p.rowStride then
      .error s!"{name}: strides overlap (row {p.rowStride}, chan {p.chanStride}) for {c}x{h}x{w}"
  | .hcw =>
    if p.base % 64 != 0 || p.chanStride % 16 != 0 || p.rowStride % 16 != 0 then
      .error s!"{name}: L2 base or strides misaligned"
    if p.chanStride < 2 * w || p.rowStride < c * p.chanStride then
      .error s!"{name}: L2 strides overlap (chan {p.chanStride}, row {p.rowStride}) for {c}x{h}x{w}"

/-- Data memory domain targeted by a multi-task port. -/
inductive MemTarget where
  | inputSurf (addr : UInt64) (span : Nat)
  | outputSurf (addr : UInt64) (span : Nat)
  | l2
  | scratch (size : Nat)
  deriving Repr, BEq, DecidableEq

/-- A resolved memory domain paired with its 3D strided port. -/
structure MemRegion where
  target : MemTarget
  port : MemPort
  deriving Repr, BEq, DecidableEq

/-- Multi-task machine state over input surfaces, output surfaces, L2 SRAM, and BAR 3 scratch. -/
structure ProgState where
  inputs : Array (ValidatedSurface × Surface UInt16)
  outputs : Array (ValidatedSurface × Surface UInt16)
  l2 : Surface UInt16
  scratch : Surface UInt16

/-- `true` iff byte `b` lies within a 64B-aligned row written by a `c × h × w` write through `p`.
    For `.chw`, only bytes in `[p.base, p.base + ext)` with `ch < c`, `y < h`, and `xb < alignUp (2 * w) 64`
    are overwritten (preserving other strips' rows across channels when `p.chanStride > h * p.rowStride`).
    For `.hcw`, coincides with `[p.base, p.base + ext)`. -/
def MemPort.inWrittenRow (p : MemPort) (c h w ext b : Nat) : Bool :=
  match p.layout with
  | .chw =>
    if b < p.base || b >= p.base + ext then false
    else
      let j := b - p.base
      let ch := j / p.chanStride
      let rem := j % p.chanStride
      let y := rem / p.rowStride
      let xb := rem % p.rowStride
      ch < c && y < h && xb < alignUp (2 * w) 64
  | .hcw =>
    p.base <= b && b < p.base + ext

/-- Write a `c × h × w` region through `p` into `buf`, clearing non-coordinate padding cells
    inside written 64-byte rows (`p.inWrittenRow c h w ext`) to `none` (matching 64-byte hardware
    DMA line writes) and preserving every cell outside written rows. -/
def writeRegion (buf : Surface UInt16) (p : MemPort) (c h w ext : Nat)
    (val : Nat → Nat → Nat → Option UInt16) : Surface UInt16 :=
  Array.ofFn (n := max buf.size ((p.base + ext) / 2)) fun i =>
    match p.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => val ch y x
    | none =>
      if p.inWrittenRow c h w ext (2 * i.val) then none
      else buf.getD i.val none

/-- Half-open byte range `[lo, hi)` inside ANE L2 SRAM. -/
structure L2Range where
  lo : Nat
  hi : Nat
  deriving Repr, BEq, DecidableEq

/-- `true` iff two half-open L2 byte ranges `[a.lo, a.hi)` and `[b.lo, b.hi)` are disjoint. -/
def L2Range.disjoint (a b : L2Range) : Bool :=
  a.hi <= b.lo || b.hi <= a.lo

/-- An intra-task L2 SRAM access (either a resident read/write or a DMA staging write). -/
structure L2Access where
  range : L2Range
  isWrite : Bool
  deriving Repr, BEq, DecidableEq

/-- Poison every fp16 cell in `[lo, hi)` to `none`, modelling DMA L2 staging clobbers. -/
def poisonRange (buf : Surface UInt16) (lo hi : Nat) : Surface UInt16 :=
  Array.ofFn (n := buf.size) fun i =>
    if lo ≤ 2 * i.val ∧ 2 * i.val < hi then none
    else buf.getD i.val none

/-- Poison a sequence of DMA L2 staging ranges in `buf`. -/
def poisonRanges (buf : Surface UInt16) : List L2Range → Surface UInt16
  | [] => buf
  | r :: rs => poisonRanges (poisonRange buf r.lo r.hi) rs

/-- `true` iff two `MemTarget`s refer to the same underlying hardware memory buffer. -/
def memTargetsAlias : MemTarget → MemTarget → Bool
  | .l2, .l2 => true
  | .scratch _, .scratch _ => true
  | .outputSurf a1 _, .outputSurf a2 _ => a1 == a2
  | .inputSurf a1 _, .inputSurf a2 _ => a1 == a2
  | _, _ => false

/-- Reject same-task overlap between a source region and result region in the same memory target. -/
def checkSrcDstDisjoint (src : MemRegion) (sc sh sw : Nat) (dst : MemRegion) (dc dh dw : Nat)
    (label : String) : Except String Unit :=
  if memTargetsAlias src.target dst.target then
    let sLo := src.port.base
    let sHi := sLo + src.port.extent sc sh sw
    let dLo := dst.port.base
    let dHi := dLo + dst.port.extent dc dh dw
    if dHi <= sLo || sHi <= dLo then .ok ()
    else .error s!"{label}: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
  else .ok ()

/-- Decode tile height `TH` and require `1 ≤ th ≤ h`. -/
def decodeTh (ws : Array DecodedWrite) (h : Nat) : Except String Nat := do
  let th := (← decodeFieldChecked (dim16Layout "TH") (← reg ws regTH "TH") "val").toNat
  if th == 0 || th > h then
    .error s!"invalid tile height TH={th} for H={h}"
  pure th

/-- Validate a DMA L2 staging range `[lo, lo + size)`: 64B-aligned, non-empty, within 2 MiB L2. -/
def checkStageRange (lo size : Nat) (label : String) : Except String L2Range := do
  let hi := lo + size
  if lo % 64 != 0 then
    .error s!"{label}: L2 staging base {lo} is not 64-byte aligned"
  if !(lo < hi) then
    .error s!"{label}: L2 staging range [{lo}, {hi}) is empty"
  if hi > l2CapacityBytes then
    .error s!"{label}: L2 staging range [{lo}, {hi}) exceeds L2 capacity {l2CapacityBytes}"
  pure { lo := lo, hi := hi }

/-- Decode the L2 staging range of a source port (`none` if L2-resident; `some [lo, hi)` if DMA). -/
def decodeSrcStage (ws : Array DecodedWrite) (isNeAct : Bool) (src : MemRegion)
    (sh th l2BaseAddr l2RowAddr : Nat) (label : String) : Except String (Option L2Range) :=
  match src.target with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws l2BaseAddr s!"{label} L2 staging base").toNat
    let row := (← reg ws l2RowAddr s!"{label} L2 staging row stride").toNat
    let size := (if isNeAct then th else if sh > 1 then th else 1) * row
    some <$> checkStageRange lo size label

/-- Hardware-proven direct-mode NE L2 result ring-buffer footprint in bytes:
    `2^(F + fat + WU + effOcg) * 512` (verified on M4 Air H16 & M5 Air H17). -/
def neDirectResBytes (f fat wu effOcg : Nat) : Nat :=
  ((1 : Nat) <<< (f + fat + wu + effOcg)) * 512

/-- Decode the L2 staging range of a result port (`none` if L2-resident; `some [lo, hi)` if DMA). -/
def decodeResStage (ws : Array DecodedWrite) (isNeAct : Bool) (dst : MemRegion)
    (c w th : Nat) (label : String) : Except String (Option L2Range) :=
  match dst.target with
  | .l2 => pure none
  | _ => do
    let cfgWord ← reg ws regResCfg "resCfg"
    let direct ← decodeFieldChecked resCfgMultiLayout cfgWord "direct"
    let lo := (← reg ws regResBase s!"{label} L2 staging base").toNat
    let size ←
      if direct == 1 then
        if isNeAct then
          let f := (← decodeFieldChecked neCommonLayout (← reg ws regNeCommon "neCommon") "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          pure (neDirectResBytes f fat wu 0)
        else
          let k := (← decodeFieldChecked peTileLayout (← reg ws regPeTile "peTile") "k").toNat
          let stripW := (1 : Nat) <<< k
          let expDrow := 2 * min (alignUp w 8) (max stripW 32)
          pure (alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64)
      else
        let row := (← reg ws regResRowStride s!"{label} L2 staging row stride").toNat
        pure (th * row)
    some <$> checkStageRange lo size label

/-- Convert a `MemRegion` to an `L2Access` iff it targets `.l2`. -/
def l2AccessOfRegion (r : MemRegion) (c h w : Nat) (isWrite : Bool) : Option L2Access :=
  match r.target with
  | .l2 => some { range := { lo := r.port.base, hi := r.port.base + r.port.extent c h w }, isWrite := isWrite }
  | _ => none

/-- Collect intra-task L2 accesses for a one-source task (resident ports + DMA staging writes). -/
def oneSrcL2Accesses (src dst : MemRegion) (c h w : Nat)
    (srcStage? dstStage? : Option L2Range) : List L2Access :=
  (l2AccessOfRegion src c h w false).toList ++
  (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (l2AccessOfRegion dst c h w true).toList ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Collect intra-task L2 accesses for a two-source task (resident ports + DMA staging writes). -/
def twoSrcL2Accesses (src1 : MemRegion) (c1 h1 w1 : Nat) (src2 : MemRegion) (c2 h2 w2 : Nat)
    (dst : MemRegion) (c h w : Nat)
    (src1Stage? src2Stage? dstStage? : Option L2Range) : List L2Access :=
  (l2AccessOfRegion src1 c1 h1 w1 false).toList ++
  (src1Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
  (src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (l2AccessOfRegion dst c h w true).toList ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Verify `a` does not overlap any write-conflicting access in `rest` (read-read sharing allowed). -/
def checkL2Pairwise (a : L2Access) : List L2Access → Except String Unit
  | [] => .ok ()
  | b :: rest => do
    if (a.isWrite || b.isWrite) && !a.range.disjoint b.range then
      .error s!"overlapping intra-task L2 ranges [{a.range.lo}, {a.range.hi}) and [{b.range.lo}, {b.range.hi})"
    checkL2Pairwise a rest

/-- Verify pairwise intra-task L2 disjointness across all write-involving access pairs. -/
def checkIntraTaskL2 : List L2Access → Except String Unit
  | [] => .ok ()
  | a :: rest => do
    checkL2Pairwise a rest
    checkIntraTaskL2 rest

/-- Read the fp16 cell buffer corresponding to `target`. -/
def ProgState.readBuf (st : ProgState) : MemTarget → Except String (Surface UInt16)
  | .inputSurf addr _ =>
    match st.inputs.find? (fun p => p.1.sect.addr == addr) with
    | some p => .ok p.2
    | none => .error s!"input surface at {toHex addr.toNat} not found in machine state"
  | .outputSurf addr _ =>
    match st.outputs.find? (fun p => p.1.sect.addr == addr) with
    | some p => .ok p.2
    | none => .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok st.l2
  | .scratch _ => .ok st.scratch

/-- Write a `c × h × w` region through `p` into the buffer identified by `target`. -/
def ProgState.writeBuf (st : ProgState) (target : MemTarget) (p : MemPort) (c h w : Nat)
    (val : Nat → Nat → Nat → Option UInt16) : Except String ProgState :=
  let ext := p.extent c h w
  match target with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, writeRegion q.2 p c h w ext val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := writeRegion st.l2 p c h w ext val }
  | .scratch _ => .ok { st with scratch := writeRegion st.scratch p c h w ext val }

/-- Decode a DMA (input/output surface or BAR 3 scratch) `MemRegion` for a `c × h × w` access. -/
def decodeDmaMemPort (info : HwxInfo) (ws : Array DecodedWrite)
    (loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat)
    (dir : SurfaceDirection) (c h w : Nat) (label : String) : Except String MemRegion := do
  let some wLo := ws.find? (·.byteAddr == loAddr) | .error s!"{label}: missing base low register"
  let some wHi := ws.find? (·.byteAddr == hiAddr) | .error s!"{label}: missing base high register"
  let some slot := wLo.barSlot | .error s!"{label}: base register carries no BAR slot"
  if wHi.barSlot != some slot then .error s!"{label}: base low/high BAR slot mismatch"
  let row ← match ws.find? (·.byteAddr == dmaRowAddr) with
    | some wr => pure wr.value.toNat
    | none =>
      if h == 1 then pure (alignUp (2 * w) 64)
      else .error s!"missing register {label} row stride ({toHex dmaRowAddr})"
  let plane ← match ws.find? (·.byteAddr == dmaPlaneAddr) with
    | some wp => pure wp.value.toNat
    | none =>
      if c == 1 then pure (h * row)
      else .error s!"missing register {label} plane stride ({toHex dmaPlaneAddr})"
  let port : MemPort := {
    layout := .chw
    base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    chanStride := plane
    rowStride := row
  }
  port.checkStrides c h w label
  let ext := port.extent c h w
  match ← resolveBarTarget info slot with
  | .surface s =>
    if s.direction != dir then unsupported s!"{label} bound to a non-{dir.name} surface"
    if port.base + ext > min s.span.toNat s.sect.size.toNat then
      .error s!"{label}: out of bounds: [{port.base}, {port.base + ext}) exceeds surface '{s.shortName}'"
    let tgt := match dir with
      | .input => MemTarget.inputSurf s.sect.addr s.span.toNat
      | .output => MemTarget.outputSurf s.sect.addr s.span.toNat
    pure { target := tgt, port := port }
  | .scratch sc =>
    if slot != barSlotScratch then
      .error s!"{label}: scratch BAR slot {slot} != {barSlotScratch}"
    if port.base + ext > sc.size.toNat then
      .error s!"{label}: out of bounds: [{port.base}, {port.base + ext}) exceeds scratch size {sc.size}"
    pure { target := .scratch sc.size.toNat, port := port }
  | .kernel _ => unsupported s!"{label} bound to the kernel section"
  | .configZero => .error s!"{label}: BAR slot {slot} has zero base"

/-- Decode a multi-task source (`src1` or `src2`) port in either L2 SRAM (`.hcw`) or DMA (`.chw`). -/
def decodeSrcMemPort (info : HwxInfo) (ws : Array DecodedWrite)
    (cfgAddr : Nat) (cfgName : String)
    (l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat)
    (c h w : Nat) (label : String) : Except String MemRegion := do
  let cfgLayout := portCfgMultiLayout cfgName
  let cfgWord ← reg ws cfgAddr cfgName
  let mode ← decodeFieldChecked cfgLayout cfgWord "mode"
  if (← decodeFieldChecked cfgLayout cfgWord "P") != 1 then
    unsupported s!"{label} P != 1"
  if mode == portModeL2 then
    let base := (← reg ws l2BaseAddr s!"{label} L2 base").toNat
    let chanSt := (← reg ws l2ChanAddr s!"{label} L2 chan stride").toNat
    let rowSt := (← reg ws l2RowAddr s!"{label} L2 row stride").toNat
    let port : MemPort := { layout := .hcw, base := base, chanStride := chanSt, rowStride := rowSt }
    port.checkStrides c h w label
    let ext := port.extent c h w
    if port.base + ext > l2CapacityBytes then
      .error s!"{label}: L2 range [{port.base}, {port.base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure { target := .l2, port := port }
  else if mode == portModeDma then
    if (← reg ws fmtAddr s!"{label} DMA format") != srcFmtWordP1 then
      unsupported s!"{label} DMA format"
    decodeDmaMemPort info ws loAddr hiAddr dmaRowAddr dmaPlaneAddr .input c h w label
  else
    unsupported s!"{label} mode {mode}"

/-- Decode a multi-task result (`res`) port in either L2 SRAM (`.hcw`) or DMA (`.chw`). -/
def decodeResMemPort (info : HwxInfo) (ws : Array DecodedWrite)
    (c h w : Nat) (label : String) : Except String MemRegion := do
  let cfgWord ← reg ws regResCfg "resCfg"
  let mode ← decodeFieldChecked resCfgMultiLayout cfgWord "mode"
  if (← decodeFieldChecked resCfgMultiLayout cfgWord "P") != 1 then
    unsupported s!"{label} P != 1"
  if mode == portModeL2 then
    let base := (← reg ws regResBase s!"{label} L2 base").toNat
    let chanSt := (← reg ws regResChanStride s!"{label} L2 chan stride").toNat
    let rowSt := (← reg ws regResRowStride s!"{label} L2 row stride").toNat
    let port : MemPort := { layout := .hcw, base := base, chanStride := chanSt, rowStride := rowSt }
    port.checkStrides c h w label
    let ext := port.extent c h w
    if port.base + ext > l2CapacityBytes then
      .error s!"{label}: L2 range [{port.base}, {port.base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure { target := .l2, port := port }
  else if mode == portModeDma then
    if (← reg ws regResFmt "resFmt") != resFmtWordP1 then
      unsupported s!"{label} DMA format"
    decodeDmaMemPort info ws regResBaseLo regResBaseHi regResDmaRowStride regResDmaPlaneStride
      .output c h w label
  else
    unsupported s!"{label} mode {mode}"

/-- Multi-task standalone NE LUT decoder checking `regNeCfg`, `regKernelStage`
    (`sparse = 0, kernEn = 1, kernCfg = 1, isLast, stage = taskId + 1`),
    `regLutCfg` (`enable = 1, on20 = 1, task = taskId`), `regLutSize = 128`,
    BAR `.kernel`, Mach-O relocation, 64B alignment, bounds, and `decodeLutBytes`. -/
def decodeLutTableAt (hwx : ByteArray) (info : HwxInfo) (ws : Array DecodedWrite)
    (taskId : Nat) (isLast : Bool) : Except String LutTable := do
  if (← reg ws regNeCfg "neCfg") != neActCfgValue then
    unsupported "NE LUT neCfg mismatch"
  let ksWord ← reg ws regKernelStage "kernelStage"
  if (← decodeFieldChecked kernelStageMultiLayout ksWord "sparse") != 0 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernEn") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernCfg") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "isLast") != (if isLast then 1 else 0) ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "stage").toNat != taskId + 1 then
    unsupported s!"unsupported NE LUT kernelStage for task {taskId}"
  let lutCfg ← reg ws regLutCfg "lutCfg"
  if (← decodeFieldChecked chunkSlotLayout lutCfg "enable") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "on20") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "task").toNat != taskId then
    unsupported s!"unsupported NE LUT lutCfg for task {taskId}"
  if (← reg ws regLutSize "lutSize") != 128 then
    unsupported "NE LUT size != 128"
  let some wLo := ws.find? (·.byteAddr == regLutBaseLo) | .error "LUT: missing lutBaseLo register"
  let some wHi := ws.find? (·.byteAddr == regLutBaseHi) | .error "LUT: missing lutBaseHi register"
  let some slot := wLo.barSlot | .error "LUT: lutBaseLo carries no BAR slot"
  if wHi.barSlot != some slot then .error "LUT: lutBaseLo/Hi BAR slot mismatch"
  let kSec ← match ← resolveBarTarget info slot with
    | .kernel k => pure k
    | _ => unsupported "LUT BAR slot does not target __KERN_0"
  if !info.relocPatchOffsets.contains wLo.payloadOffset.toUInt32 then
    .error "LUT: missing Mach-O relocation for lutBaseLo"
  let lutOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if lutOff % 64 != 0 then .error s!"LUT: offset {lutOff} is not 64-byte aligned"
  if lutOff + 128 > kSec.size.toNat then
    .error s!"LUT: range [{lutOff}, {lutOff + 128}) exceeds __KERN_0 size {kSec.size}"
  let kBytes ← readSlice hwx kSec.offset.toNat kSec.size.toNat
  decodeLutBytes kBytes lutOff

/-- Hardware fp16 PE unary op on a raw fp16 word. -/
def peF16Unary (op : UnaryOp) (u : UInt16) : UInt16 :=
  F16Exact.round16 (op.apply (F16Exact.ofBits u))

/-- Hardware fp16 PE one-source chain on a raw fp16 word. -/
def peF16Chain (inScale bias scale : Option F16Exact) (u : UInt16) : UInt16 :=
  F16Exact.round16 (chainApply inScale bias scale (F16Exact.ofBits u))

/-- Hardware fp16 PE two-source binary op on raw fp16 words. -/
def peF16Binary (op : BinaryOp) (a b : UInt16) : UInt16 :=
  F16Exact.round16 (op.apply (F16Exact.ofBits a) (F16Exact.ofBits b))

/-- Step a one-source task (PE unary/chain or standalone NE activation) on `ProgState`. -/
def stepOneSrc (info : HwxInfo) (ws : Array DecodedWrite) (known : List Nat) (isNeAct : Bool)
    (f : UInt16 → UInt16) (st : ProgState) : Except String ProgState := do
  if let some w := ws.find? (fun w => !known.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the one-source register set"
  let (c, h, w) ← decodeDims ws
  let th ← decodeTh ws h
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c h w "source port"
  let dst ← decodeResMemPort info ws c h w "result port"
  checkSrcDstDisjoint src c h w dst c h w "one-source task"
  let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
  checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let read (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
  if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
    .error "input element read by the task holds no value"
  let st' ← st.writeBuf dst.target dst.port c h w fun ch y x => (read ch y x).map f
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-- Step a two-source PE binary broadcast task on `ProgState`. -/
def stepTwoSrc (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  let op ← match ws.find? (·.byteAddr == regPeOp) with
    | none => .error "two-source PE task without a peOp register"
    | some w => match BinaryOp.ofWord? w.value with
      | some op => pure op
      | none => unsupported s!"two-source peOp {toHex w.value.toNat}"
  if let some w := ws.find? (fun w => !binaryRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the two-source PE register set"
  let (c, h, w) ← decodeDims ws
  let th ← decodeTh ws h
  let bcast ← reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← srcDims bcast "src1" c h w
  let (c2, h2, w2) ← srcDims bcast "src2" c h w
  let src1 ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c1 h1 w1 "source 1 port"
  let src2 ← decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
    regSrc2Base regSrc2ChanStride regSrc2RowStride
    regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
    c2 h2 w2 "source 2 port"
  let dst ← decodeResMemPort info ws c h w "result port"
  checkSrcDstDisjoint src1 c1 h1 w1 dst c h w "two-source task (src1)"
  checkSrcDstDisjoint src2 c2 h2 w2 dst c h w "two-source task (src2)"
  let src1Stage? ← decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port"
  let src2Stage? ← decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port"
  let dstStage? ← decodeResStage ws false dst c w th "result port"
  checkIntraTaskL2 (twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?)
  let buf1 ← st.readBuf src1.target
  let buf2 ← st.readBuf src2.target
  let read1 (ch y x : Nat) : Option UInt16 :=
    buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
  let read2 (ch y x : Nat) : Option UInt16 :=
    buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
  if !allCoords c h w (fun ch y x => (read1 ch y x).isSome && (read2 ch y x).isSome) then
    .error "input element read by the task holds no value"
  let st' ← st.writeBuf dst.target dst.port c h w fun ch y x =>
    (read1 ch y x).bind fun a => (read2 ch y x).map fun b => peF16Binary op a b
  pure { st' with l2 := poisonRanges st'.l2 (src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList) }

/-- Chunk table registers across slots `0..15` for NE conv tasks. -/
def neConvChunkRegs : List Nat :=
  (List.range 16).flatMap fun s => [regChunkSlot s, regChunkOffset s, regChunkSize s]

/-- Every register an fp16 NE convolution task may write. Any other register is unsupported. -/
def neConvRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
  regConvCfg, regDwGroups, regTH,
  regNeCommon, regNeTile, regTargetCfg,
  regCmpFlags, regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regNeCfg, regNeOp, regScalarBias, regNeScale,
  regKernelStage, regKernelBaseLo, regKernelBaseHi,
  regOut0, regOut1, regOut2, regOut3, regOut4, regOut5] ++ neConvChunkRegs

local instance : Repr ByteArray where
  reprPrec bs := reprPrec bs.data

/-- Read a logical integer weight code with the same zero default as the
    original array descriptor, without materializing a boxed array. -/
@[inline] def intCodeAt (codes : ByteArray) (i : Nat) : UInt8 :=
  if h : i < codes.size then codes[i] else 0

/-- Decoded quantized or palettized NE convolution kernel payload reconstructed directly from
    `__KERN_0` and NE control registers. -/
inductive DecodedNeConvQuant where
  | pal (wWidth : Nat) (palette : Array UInt16) (codes : Array UInt8)
  | int (wKind : UInt32) (hasZP : Bool) (biasInKernel : Bool)
        (codes : ByteArray) (scales : Array UInt16) (scalePexp : Nat)
        (zeroPoints : Array UInt8) (biasShift : Nat)
  deriving Repr, BEq, DecidableEq

/-- Decoded NE convolution kernel parameters reconstructed directly from `__KERN_0` and
    NE control registers (fp16 when `quant? = none`, or quantized/palettized when `quant? = some _`). -/
structure DecodedNeConvKernel where
  weights : Array UInt16
  bias : Array UInt16
  relu : Bool
  lut? : Option LutTable
  neScale : UInt16
  quant? : Option DecodedNeConvQuant := none
  edgePad : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Decode the 16-slot sparse mask vectors in `[vPos, bodyEnd)` recursively (total). -/
def decodeSparseVecs (kBytes : ByteArray) (vPos bodyEnd : Nat) (acc : Array UInt16)
    (label : String) : Except String (Array UInt16) :=
  if _ : vPos < bodyEnd then
    if vPos + 2 > bodyEnd then
      .error s!"{label}: sparse vector mask truncated at {vPos}"
    else do
      let mask ← readU16LE kBytes vPos
      let mut pos := vPos + 2
      let mut out := acc
      for i in [:16] do
        if ((mask.toNat >>> i) &&& 1) == 1 then
          if pos + 2 > bodyEnd then
            throw s!"{label}: sparse vector payload truncated at {pos} (bodyEnd={bodyEnd})"
          let w ← readU16LE kBytes pos
          pos := pos + 2
          out := out.push w
        else
          out := out.push 0x0000
      if _ : vPos < pos then
        decodeSparseVecs kBytes pos bodyEnd out label
      else
        .error s!"{label}: sparse decoder did not advance"
  else
    .ok acc
termination_by bodyEnd - vPos

/-- Decode one zero-skipping sparse stream block at `pos` inside `[pos, chunkEnd)`, verifying exact
    vector count `expVecs` and returning `(decodedSlots, nextPos)`. -/
def decodeNeConvSparseBlock (kBytes : ByteArray) (pos chunkEnd expVecs : Nat) (label : String) :
    Except String (Array UInt16 × Nat) := do
  if pos + 3 > chunkEnd then
    throw s!"{label}: sparse block u24 header truncated at {pos} (chunkEnd={chunkEnd})"
  let b0 := (← readU8 kBytes pos).toNat
  let b1 := (← readU8 kBytes (pos + 1)).toNat
  let b2 := (← readU8 kBytes (pos + 2)).toNat
  let bodyBytes := b0 ||| (b1 <<< 8) ||| (b2 <<< 16)
  if bodyBytes % 2 != 0 then
    throw s!"{label}: sparse block body length {bodyBytes} is not even"
  let bodyEnd := pos + 3 + bodyBytes
  if bodyEnd > chunkEnd then
    throw s!"{label}: sparse block body [{pos + 3}, {bodyEnd}) exceeds chunk end {chunkEnd}"
  let decoded ← decodeSparseVecs kBytes (pos + 3) bodyEnd #[] label
  if decoded.size != 16 * expVecs then
    throw s!"{label}: sparse block decoded {decoded.size} slots != expected {16 * expVecs}"
  pure (decoded, bodyEnd)

/-- Gather the flattened [input, tap] row for one output lane. Each
    successive input or tap advances by the width of the output block. -/
@[inline] def appendQuantRow (acc bytes : ByteArray) (width pos lane lanes count : Nat) : ByteArray :=
  count.fold (fun j _ out => out.push (unpackCodeLSBAt width bytes pos (j * lanes + lane))) acc

/-- Decode quantized/palettized NE convolution registers and `__KERN_0` chunks (dense stride-1
    `1x1` or `3x3`, `int8`/`uint8`/`int4`/`uint4`/`pal1`/`pal2`/`pal4`/`pal6`/`pal8`),
    verifying every replicated chunk matches bit-for-bit. -/
def decodeNeConvQuantKernel (hwx : ByteArray) (info : HwxInfo) (ws : Array DecodedWrite)
    (taskId : Nat) (isLast : Bool) (cin cout kh kw sy sx : Nat) (isDw : Bool)
    (f ocg fat wu : Nat) (wKind : UInt32) (wWidth : Nat) (sparseU32 hasZPU32 : UInt32) :
    Except String DecodedNeConvKernel := do
  let logNE := f + fat + wu
  if logNE > 4 then
    .error s!"NE conv quant: logNE={logNE} exceeds 4"
  if !isLegalNeWeightFormat wKind wWidth then
    .error s!"NE conv quant: illegal weight format (wKind={wKind}, wWidth={wWidth})"
  if sparseU32 != 0 then
    .error "NE conv quant: sparse flag must be 0"
  if isDw then
    .error "NE conv quant: depthwise convolution is not supported"
  if sx != 1 || sy != 1 then
    .error s!"NE conv quant: requires stride (1,1), got ({sy},{sx})"
  if !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) then
    .error s!"NE conv quant: requires 1x1 or 3x3 kernel, got {kh}x{kw}"
  let ksWord ← reg ws regKernelStage "kernelStage"
  if (← decodeFieldChecked kernelStageMultiLayout ksWord "sparse") != 0 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernEn") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernCfg") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "isLast") != (if isLast then 1 else 0) ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "stage").toNat != taskId + 1 then
    unsupported s!"unsupported NE conv quant kernelStage for task {taskId}"
  let neOpWord ← reg ws regNeOp "neOp"
  let biasInKernelU32 ← decodeFieldChecked neOpQuantLayout neOpWord "biasInKernel"
  let unscaledU32 ← decodeFieldChecked neOpQuantLayout neOpWord "unscaled"
  let perLaneScaleU32 ← decodeFieldChecked neOpQuantLayout neOpWord "perLaneScale"
  let reluU32 ← decodeFieldChecked neOpQuantLayout neOpWord "relu"
  let lutU32 ← decodeFieldChecked neOpQuantLayout neOpWord "lut"
  let edgePadU32 ← decodeFieldChecked neOpQuantLayout neOpWord "edgePad"
  let base20U32 ← decodeFieldChecked neOpQuantLayout neOpWord "base20"
  if base20U32 != 1 then
    .error "NE conv quant: neOp base20 must be 1"
  if edgePadU32 != 0 then
    .error "NE conv quant: edgePad (neOp bit 18) is not supported for quantized weights"
  if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
    .error "NE conv quant: cmpFlags (0x4100) is not supported for quantized weights"
  if reluU32 == 1 && lutU32 == 1 then
    .error "NE conv quant: cannot enable both relu and fused LUT"
  let isPal := wKind == wKindPal
  if unscaledU32 != (if isPal then neOpUnscaledBits else 0) then
    .error s!"NE conv quant: neOp unscaled field {toHex unscaledU32.toNat} mismatch"
  if isPal && (hasZPU32 != 0 || perLaneScaleU32 != 0) then
    .error "NE conv quant: palette format requires hasZP=0 and perLaneScale=0"
  if cout == 1 && perLaneScaleU32 != 0 then
    .error "NE conv quant: Cout=1 requires perLaneScale=0"
  let biasInKernel := biasInKernelU32 == 1
  let perLaneScale := perLaneScaleU32 == 1
  let hasZP := hasZPU32 == 1
  let isRelu := reluU32 == 1
  let hasLut := lutU32 == 1
  let neScaleWord ← reg ws regNeScale "neScale"
  let scaleVal ← decodeFieldChecked neScaleExtLayout neScaleWord "val"
  let scalePexp := (← decodeFieldChecked neScaleExtLayout neScaleWord "pexp").toNat
  if scalePexp > maxQuantScalePexp then
    .error s!"NE conv quant: scalePexp {scalePexp} exceeds {maxQuantScalePexp}"
  if isPal then
    if scalePexp != 0 then
      .error "NE conv quant: palette format requires neScale pexp=0"
    if !hasLut then
      if scaleVal != fp16OneBits then
        .error "NE conv quant: palette format requires neScale=1.0 and pexp=0"
    else
      if !neIsFiniteNorm scaleVal.toUInt16 then
        unsupported s!"NE conv quant: palette fused LUT neScale {toHex scaleVal.toNat} is not finite normalized fp16"
  else if perLaneScale then
    if scaleVal != 0 then
      .error "NE conv quant: per-lane scale requires neScale.val=0"
  else
    let s := scaleVal.toUInt16
    if !f16IsFinite s || s == 0 || (s &&& 0x8000) != 0 then
      .error s!"NE conv quant: tensor scale {toHex s.toNat} is not finite strictly positive fp16"
  let sbWord ← reg ws regScalarBias "scalarBias"
  let sbVal ← decodeFieldChecked scalarBiasExtLayout sbWord "val"
  let biasShift := (← decodeFieldChecked scalarBiasExtLayout sbWord "biasShift").toNat
  if sbVal != 0 then
    .error "NE conv quant: scalarBias.val must be 0"
  if biasShift > maxQuantBiasShift then
    .error s!"NE conv quant: biasShift {biasShift} exceeds {maxQuantBiasShift}"
  if (isPal || !biasInKernel) && biasShift != 0 then
    .error "NE conv quant: biasShift must be 0 when palette or unbiased"
  let some wLo := ws.find? (·.byteAddr == regKernelBaseLo) | .error "NE conv quant: missing kernelBaseLo"
  let some wHi := ws.find? (·.byteAddr == regKernelBaseHi) | .error "NE conv quant: missing kernelBaseHi"
  let some kSlot := wLo.barSlot | .error "NE conv quant: kernelBaseLo carries no BAR slot"
  if wHi.barSlot != some kSlot then .error "NE conv quant: kernelBaseLo/Hi BAR slot mismatch"
  let kSec ← match ← resolveBarTarget info kSlot with
    | .kernel k => pure k
    | _ => unsupported "NE conv quant kernel BAR slot does not target __KERN_0"
  if !info.relocPatchOffsets.contains wLo.payloadOffset.toUInt32 then
    .error "NE conv quant: missing Mach-O relocation for kernelBaseLo"
  let kernBaseOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if kernBaseOff % 64 != 0 then
    .error s!"NE conv quant: kernelBaseOff {kernBaseOff} is not 64-byte aligned"
  -- Keep chunk limits section-relative. Resolve checked slots to absolute
  -- offsets once so each task can read its rows from the original HWX.
  if kSec.offset.toNat + kSec.size.toNat > hwx.size then
    throw "NE conv quant: __KERN_0 exceeds HWX size"
  let kBytes := hwx
  let groups := (1 : Nat) <<< f
  let rep := ((1 : Nat) <<< logNE) >>> f
  if rep == 0 || groups * rep > 16 then
    .error s!"NE conv quant: invalid chunk replication geometry groups={groups}, rep={rep}"
  let mut expectedSlots : Array (Option (Nat × Array (Nat × Nat))) := Array.replicate 16 none
  for g in [:groups] do
    let blocks := convGroupBlocks false cout f ocg g
    if !blocks.isEmpty then
      if info.target.profile.replicateKernelChunkSlots then
        for j in [:rep] do
          let s := g * rep + j
          if s >= 16 then throw s!"NE conv quant: chunk slot {s} out of range"
          expectedSlots := expectedSlots.set! s (some (g, blocks))
      else
        let s := g * rep
        if s >= 16 then throw s!"NE conv quant: chunk slot {s} out of range"
        expectedSlots := expectedSlots.set! s (some (g, blocks))
  let mut slotRanges : Array (Option (Nat × Nat)) := Array.replicate 16 none
  let mut activeCount : Nat := 0
  for s in [:16] do
    let slotW? := ws.find? (·.byteAddr == regChunkSlot s)
    let offW? := ws.find? (·.byteAddr == regChunkOffset s)
    let sizeW? := ws.find? (·.byteAddr == regChunkSize s)
    let exp? := expectedSlots.getD s none
    let enabled ← match slotW? with
      | none =>
        if taskId > 0 then
          throw s!"NE conv quant: task {taskId} must explicitly write chunk slot {s}"
        pure false
      | some sw =>
        let en ← decodeFieldChecked chunkSlotLayout sw.value "enable"
        let on20 ← decodeFieldChecked chunkSlotLayout sw.value "on20"
        let stask ← decodeFieldChecked chunkSlotLayout sw.value "task"
        if on20 != 1 || stask.toNat != taskId then
          throw s!"NE conv quant: invalid chunkSlot[{s}] control bits for task {taskId}"
        pure (en == 1)
    if enabled then
      let some ow := offW? | throw s!"NE conv quant: enabled chunk slot {s} missing offset"
      let some szw := sizeW? | throw s!"NE conv quant: enabled chunk slot {s} missing size"
      if exp?.isNone then throw s!"NE conv quant: spurious chunk slot {s} enabled"
      let cOff := ow.value.toNat
      let cSz := szw.value.toNat
      if cOff % 64 != 0 || cSz == 0 || cSz % 64 != 0 || cSz > 0x10000 then
        throw s!"NE conv quant: invalid chunk slot {s} alignment/size (off={cOff}, sz={cSz})"
      if kernBaseOff + cOff + cSz > kSec.size.toNat then
        throw s!"NE conv quant: chunk slot {s} exceeds __KERN_0 size {kSec.size}"
      slotRanges := slotRanges.set! s (some (kSec.offset.toNat + kernBaseOff + cOff, cSz))
      activeCount := activeCount + 1
    else
      if offW?.isSome || sizeW?.isSome then
        throw s!"NE conv quant: disabled chunk slot {s} writes offset/size"
      if exp?.isSome then
        throw s!"NE conv quant: missing required active chunk slot {s}"
  if activeCount == 0 then
    .error "NE conv quant: zero active kernel chunk slots"
  let taps := kh * kw
  let totalWeights := cout * cin * taps
  let tblBytes := quantTableBytes wKind wWidth
  let mut rows : Array (Option (Nat × Nat × Nat)) := Array.replicate cout none
  let mut biasArr : Array UInt16 := Array.replicate cout 0x0000
  let mut biasSeen : Array Bool := Array.replicate cout (!biasInKernel)
  let initScale : UInt16 := if isPal || perLaneScale then 0x3c00 else scaleVal.toUInt16
  let mut scalesArr : Array UInt16 := Array.replicate cout initScale
  let mut scaleSeen : Array Bool := Array.replicate cout (!perLaneScale)
  let mut zpArr : Array UInt8 := Array.replicate cout 0
  let mut zpSeen : Array Bool := Array.replicate cout (!hasZP)
  let mut palette? : Option (Array UInt16) := none
  let mut lut? : Option LutTable := none
  for g in [:groups] do
    let blocks := convGroupBlocks false cout f ocg g
    if !blocks.isEmpty then
      let s0 := g * rep
      let some (chunkStart, chunkSize) := slotRanges.getD s0 none
        | throw s!"NE conv quant: missing primary chunk slot {s0} for group {g}"
      let chunkEnd := chunkStart + chunkSize
      if info.target.profile.replicateKernelChunkSlots && rep > 1 then
        let refSlice ← readSlice kBytes chunkStart chunkSize
        for j in [1 : rep] do
          let sj := g * rep + j
          let some (rStart, rSize) := slotRanges.getD sj none
            | throw s!"NE conv quant: missing replicated chunk slot {sj} for group {g}"
          if rSize != chunkSize then
            throw s!"NE conv quant: replicated chunk slot {sj} size {rSize} != primary {chunkSize}"
          let repSlice ← readSlice kBytes rStart rSize
          if repSlice != refSlice then
            throw s!"NE conv quant: replicated chunk slot {sj} bytes differ from primary slot {s0}"
      let mut pos := chunkStart
      if hasLut then
        if pos + 128 > chunkEnd then
          throw s!"NE conv quant: fused LUT truncated in group {g}"
        let tbl ← decodeLutBytes kBytes pos
        match lut? with
        | none => lut? := some tbl
        | some tbl0 =>
          if tbl != tbl0 then
            throw s!"NE conv quant: fused LUT in group {g} differs from earlier group"
        pos := pos + 128
      if pos + tblBytes > chunkEnd then
        throw s!"NE conv quant: table truncated in group {g}"
      if wKind == wKindInt4 then
        for i in [:16] do
          let b ← readU8 kBytes (pos + i)
          if b != int4DecodeTable.getD i 0 then
            throw s!"NE conv quant: int4 decode table mismatch at byte {i} in group {g}"
        for i in [16 : tblBytes] do
          let b ← readU8 kBytes (pos + i)
          if b != 0 then
            throw s!"NE conv quant: non-zero int4 table padding at byte {i} in group {g}"
      else if wKind == wKindUint4 then
        for i in [:16] do
          let b ← readU8 kBytes (pos + i)
          if b != uint4DecodeTable.getD i 0 then
            throw s!"NE conv quant: uint4 decode table mismatch at byte {i} in group {g}"
        for i in [16 : tblBytes] do
          let b ← readU8 kBytes (pos + i)
          if b != 0 then
            throw s!"NE conv quant: non-zero uint4 table padding at byte {i} in group {g}"
      else if isPal then
        let numEntries := (1 : Nat) <<< wWidth
        let mut pal : Array UInt16 := Array.mkEmpty numEntries
        for i in [:numEntries] do
          let h ← readU16LE kBytes (pos + 2 * i)
          if !f16IsFinite h then
            throw s!"NE conv quant: palette[{i}] ({toHex h.toNat}) is not finite fp16"
          pal := pal.push h
        for i in [2 * numEntries : tblBytes] do
          let b ← readU8 kBytes (pos + i)
          if b != 0 then
            throw s!"NE conv quant: non-zero palette padding at byte {i} in group {g}"
        match palette? with
        | none => palette? := some pal
        | some pal0 =>
          if pal != pal0 then
            throw s!"NE conv quant: palette in group {g} differs from earlier group"
      pos := pos + tblBytes
      for (o0, n) in blocks do
        if o0 + n > cout then
          throw s!"NE conv quant: output block [{o0}, {o0 + n}) exceeds Cout={cout}"
        if perLaneScale then
          if pos + 2 * n > chunkEnd then
            throw s!"NE conv quant: per-lane scale block truncated in group {g}"
          for k in [:n] do
            let oc := o0 + k
            if scaleSeen.getD oc true then
              throw s!"NE conv quant: duplicate scale write for output channel {oc}"
            let sv ← readU16LE kBytes (pos + 2 * k)
            if !f16IsFinite sv || sv == 0 || (sv &&& 0x8000) != 0 then
              throw s!"NE conv quant: per-lane scale[{oc}] ({toHex sv.toNat}) is not finite positive fp16"
            scalesArr := scalesArr.set! oc sv
            scaleSeen := scaleSeen.set! oc true
          pos := pos + 2 * n
        if biasInKernel then
          if pos + 2 * n > chunkEnd then
            throw s!"NE conv quant: bias block truncated in group {g}"
          for k in [:n] do
            let oc := o0 + k
            if biasSeen.getD oc true then
              throw s!"NE conv quant: duplicate bias write for output channel {oc}"
            let bv ← readU16LE kBytes (pos + 2 * k)
            if !f16IsFinite bv then
              throw s!"NE conv quant: folded bias[{oc}] ({toHex bv.toNat}) is not finite fp16"
            biasArr := biasArr.set! oc bv
            biasSeen := biasSeen.set! oc true
          pos := pos + 2 * n
        if hasZP then
          if pos + n > chunkEnd then
            throw s!"NE conv quant: zero-point block truncated in group {g}"
          for k in [:n] do
            let oc := o0 + k
            if zpSeen.getD oc true then
              throw s!"NE conv quant: duplicate zero-point write for output channel {oc}"
            let zv ← readU8 kBytes (pos + k)
            zpArr := zpArr.set! oc zv
            zpSeen := zpSeen.set! oc true
          pos := pos + n
        let codeCount := cin * taps * n
        let codeBytes := (codeCount * wWidth + 7) / 8
        if pos + codeBytes > chunkEnd then
          throw s!"NE conv quant: packed code block truncated in group {g}"
        -- Each lane contributes the complete contiguous [cin, taps] row
        -- of one output. Check ownership once per row, even across groups.
        for k in [:n] do
          let oc := o0 + k
          if (rows.getD oc none).isSome then
            throw s!"NE conv quant: duplicate code row {oc}"
          rows := rows.set! oc (some (pos, k, n))
        pos := pos + codeBytes
      if pos > chunkEnd || alignUp (pos - chunkStart) 64 != chunkSize then
        throw s!"NE conv quant: group {g} chunk size {chunkSize} does not match decoded bytes {pos - chunkStart}"
  let mut codesArr := ByteArray.emptyWithCapacity totalWeights
  for row in rows do
    let some (pos, k, n) := row
      | throw "NE conv quant: incomplete code coverage across kernel chunks"
    codesArr := appendQuantRow codesArr kBytes wWidth pos k n (cin * taps)
  if !biasSeen.all id then
    .error "NE conv quant: incomplete bias coverage across kernel chunks"
  if !scaleSeen.all id then
    .error "NE conv quant: incomplete scale coverage across kernel chunks"
  if !zpSeen.all id then
    .error "NE conv quant: incomplete zero-point coverage across kernel chunks"
  if hasLut && lut?.isNone then
    .error "NE conv quant: lut enabled but no LUT decoded"
  if isPal then
    let some pal := palette? | .error "NE conv quant: palette format decoded no palette table"
    let codes := codesArr.data
    pure {
      weights := codes.map (fun c => pal.getD c.toNat 0x0000)
      bias := biasArr
      relu := isRelu
      lut? := lut?
      neScale := scaleVal.toUInt16
      quant? := some (.pal wWidth pal codes)
    }
  else
    pure {
      weights := #[]
      bias := biasArr
      relu := isRelu
      lut? := lut?
      neScale := fp16OneBits.toUInt16
      quant? := some (.int wKind hasZP biasInKernel codesArr scalesArr scalePexp zpArr biasShift)
    }

/-- Decode fp16 or quantized/palettized NE convolution registers and `__KERN_0` chunks,
    verifying every replicated chunk matches bit-for-bit. Supports phase-conv (`hx, vy ∈ {1, 2}`)
    and edge-replicate padding (`edgePad` bit 18 paired with `cmpFlags = 8`) for fp16 weights. -/
def decodeNeConvKernel (hwx : ByteArray) (info : HwxInfo) (ws : Array DecodedWrite)
    (taskId : Nat) (isLast : Bool) (cin cout kh kw sy sx : Nat) (isDw : Bool)
    (f ocg fat wu : Nat) (hx : Nat := 1) (vy : Nat := 1) : Except String DecodedNeConvKernel := do
  let logNE := f + fat + wu
  if logNE > 4 then
    .error s!"NE conv: logNE={logNE} exceeds 4"
  let phases := hx * vy
  let isPhaseConv := phases > 1
  let neCfgWord ← reg ws regNeCfg "neCfg"
  let wKind ← decodeFieldChecked neCfgQuantLayout neCfgWord "wKind"
  let wWidth := (← decodeFieldChecked neCfgQuantLayout neCfgWord "wWidth").toNat
  let sparseU32 ← decodeFieldChecked neCfgQuantLayout neCfgWord "sparse"
  let dynKern ← decodeFieldChecked neCfgQuantLayout neCfgWord "dynKern"
  let hasZPU32 ← decodeFieldChecked neCfgQuantLayout neCfgWord "hasZP"
  let h17Flag ← decodeFieldChecked neCfgQuantLayout neCfgWord "h17Flag"
  if dynKern != 0 then
    .error "NE conv: dynKern must be 0"
  if h17Flag != (if info.target == .h17 && hasZPU32 == 0 then 1 else 0) then
    .error "NE conv: neCfg h17Flag does not match target"
  if !(wKind == wKindFp16 && wWidth == 8 && hasZPU32 == 0) then
    if isPhaseConv then
      .error s!"NE conv: phase-conv (hx={hx}, vy={vy}) requires fp16 weights"
    return ← decodeNeConvQuantKernel hwx info ws taskId isLast cin cout kh kw sy sx isDw
      f ocg fat wu wKind wWidth sparseU32 hasZPU32
  let isSparse := sparseU32 == 1
  if isSparse && sx == 1 && sy == 1 then
    .error "NE conv: sparse flag set on stride (1,1) convolution"
  let effOcg := if isDw then 0 else ocg
  if isPhaseConv then
    if isSparse then
      .error s!"NE conv: phase-conv (hx={hx}, vy={vy}) forbids sparse=1"
    if !isDw && cout > ((1 : Nat) <<< (f + effOcg)) then
      .error s!"NE conv: phase-conv dense Cout={cout} exceeds single-round coverage {(1 : Nat) <<< (f + effOcg)} (F={f}, ocg={effOcg})"
    if ((1 : Nat) <<< effOcg) * phases > 16 then
      .error s!"NE conv: phase-conv lanes (1 << {effOcg}) * {phases} exceeds hardware cap 16"
  let ksWord ← reg ws regKernelStage "kernelStage"
  if (← decodeFieldChecked kernelStageMultiLayout ksWord "sparse") != sparseU32 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernEn") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "kernCfg") != 1 ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "isLast") != (if isLast then 1 else 0) ||
     (← decodeFieldChecked kernelStageMultiLayout ksWord "stage").toNat != taskId + 1 then
    unsupported s!"unsupported NE conv kernelStage for task {taskId}"
  let neOpWord ← reg ws regNeOp "neOp"
  let biasInKernelU32 ← decodeFieldChecked neOpLayout neOpWord "biasInKernel"
  let reluU32 ← decodeFieldChecked neOpLayout neOpWord "relu"
  let lutU32 ← decodeFieldChecked neOpLayout neOpWord "lut"
  let edgePadU32 ← decodeFieldChecked neOpLayout neOpWord "edgePad"
  if reluU32 == 1 && lutU32 == 1 then
    .error "NE conv: cannot enable both relu and fused LUT"
  let biasInKernel := biasInKernelU32 == 1
  let isRelu := reluU32 == 1
  let hasLut := lutU32 == 1
  let edgePad := edgePadU32 == 1
  if edgePad then
    if isSparse then
      .error "NE conv: edgePad (neOp bit 18) requires sparse=0"
    let cmpWord ← reg ws regCmpFlags "cmpFlags"
    if cmpWord != cmpFlagsEdgePad then
      .error s!"NE conv: edgePad requires cmpFlags={cmpFlagsEdgePad}, got {toHex cmpWord.toNat}"
  else
    if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
      .error "NE conv: unexpected cmpFlags register when edgePad=0"
  let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
  let neScaleBits := neScaleVal.toUInt16
  if !hasLut then
    if neScaleVal != fp16OneBits then
      unsupported "NE conv neScale != 1.0 or non-zero pexp"
  else
    if !neIsFiniteNorm neScaleBits then
      unsupported s!"NE conv fused LUT neScale {toHex neScaleBits.toNat} is not finite normalized fp16"
  let scalarBiasMode := !isDw && cout == 1 && (!isPhaseConv || !biasInKernel)
  let scalarBiasBits : UInt16 ←
    if scalarBiasMode then
      if biasInKernel then
        .error "NE conv: dense Cout=1 must use scalarBias with biasInKernel=0"
      let sbWord ← reg ws regScalarBias "scalarBias"
      let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
      pure sbVal.toUInt16
    else
      if (ws.find? (·.byteAddr == regScalarBias)).isSome then
        .error "NE conv: unexpected scalarBias register when not dense Cout=1"
      pure 0x0000
  let some wLo := ws.find? (·.byteAddr == regKernelBaseLo) | .error "NE conv: missing kernelBaseLo"
  let some wHi := ws.find? (·.byteAddr == regKernelBaseHi) | .error "NE conv: missing kernelBaseHi"
  let some kSlot := wLo.barSlot | .error "NE conv: kernelBaseLo carries no BAR slot"
  if wHi.barSlot != some kSlot then .error "NE conv: kernelBaseLo/Hi BAR slot mismatch"
  let kSec ← match ← resolveBarTarget info kSlot with
    | .kernel k => pure k
    | _ => unsupported "NE conv kernel BAR slot does not target __KERN_0"
  if !info.relocPatchOffsets.contains wLo.payloadOffset.toUInt32 then
    .error "NE conv: missing Mach-O relocation for kernelBaseLo"
  let kernBaseOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if kernBaseOff % 64 != 0 then
    .error s!"NE conv: kernelBaseOff {kernBaseOff} is not 64-byte aligned"
  let kBytes ← readSlice hwx kSec.offset.toNat kSec.size.toNat
  let groups := (1 : Nat) <<< f
  let rep := ((1 : Nat) <<< logNE) >>> f
  if rep == 0 || groups * rep > 16 then
    .error s!"NE conv: invalid chunk replication geometry groups={groups}, rep={rep}"
  -- Build expected slot map: slot -> some (groupIndex, blocks)
  let mut expectedSlots : Array (Option (Nat × Array (Nat × Nat))) := Array.replicate 16 none
  for g in [:groups] do
    let blocks := convGroupBlocks isDw cout f effOcg g
    if !blocks.isEmpty then
      if info.target.profile.replicateKernelChunkSlots then
        for j in [:rep] do
          let s := g * rep + j
          if s >= 16 then throw s!"NE conv: chunk slot {s} out of range"
          expectedSlots := expectedSlots.set! s (some (g, blocks))
      else
        let s := g * rep
        if s >= 16 then throw s!"NE conv: chunk slot {s} out of range"
        expectedSlots := expectedSlots.set! s (some (g, blocks))
  -- Validate all 16 chunk slots and capture (offset, size) for active slots
  let mut slotRanges : Array (Option (Nat × Nat)) := Array.replicate 16 none
  let mut activeCount : Nat := 0
  for s in [:16] do
    let slotW? := ws.find? (·.byteAddr == regChunkSlot s)
    let offW? := ws.find? (·.byteAddr == regChunkOffset s)
    let sizeW? := ws.find? (·.byteAddr == regChunkSize s)
    let exp? := expectedSlots.getD s none
    let enabled ← match slotW? with
      | none =>
        if taskId > 0 then
          throw s!"NE conv: task {taskId} must explicitly write chunk slot {s}"
        pure false
      | some sw =>
        let en ← decodeFieldChecked chunkSlotLayout sw.value "enable"
        let on20 ← decodeFieldChecked chunkSlotLayout sw.value "on20"
        let stask ← decodeFieldChecked chunkSlotLayout sw.value "task"
        if on20 != 1 || stask.toNat != taskId then
          throw s!"NE conv: invalid chunkSlot[{s}] control bits for task {taskId}"
        pure (en == 1)
    if enabled then
      let some ow := offW? | throw s!"NE conv: enabled chunk slot {s} missing offset"
      let some szw := sizeW? | throw s!"NE conv: enabled chunk slot {s} missing size"
      if exp?.isNone then throw s!"NE conv: spurious chunk slot {s} enabled"
      let cOff := ow.value.toNat
      let cSz := szw.value.toNat
      if cOff % 64 != 0 || cSz == 0 || cSz % 64 != 0 || cSz > 0x10000 then
        throw s!"NE conv: invalid chunk slot {s} alignment/size (off={cOff}, sz={cSz})"
      if kernBaseOff + cOff + cSz > kSec.size.toNat then
        throw s!"NE conv: chunk slot {s} exceeds __KERN_0 size {kSec.size}"
      slotRanges := slotRanges.set! s (some (kernBaseOff + cOff, cSz))
      activeCount := activeCount + 1
    else
      if offW?.isSome || sizeW?.isSome then
        throw s!"NE conv: disabled chunk slot {s} writes offset/size"
      if exp?.isSome then
        throw s!"NE conv: missing required active chunk slot {s}"
  if activeCount == 0 then
    .error "NE conv: zero active kernel chunk slots"
  -- Reconstruct weights, bias, and optional fused PWL LUT across all active groups
  let cinW := if isDw then 1 else cin
  let taps := kh * kw
  let tapSlots := convPhaseTapSlots kh kw sy sx
  let phaseTaps := tapSlots.size
  let totalLanes := cout * phases
  let totalWeights := totalLanes * cinW * taps
  let mut weightsArr : Array UInt16 := Array.replicate totalWeights 0x0000
  let mut weightSeen : Array Bool := Array.replicate totalWeights false
  let mut biasArr : Array UInt16 := Array.replicate totalLanes (if scalarBiasMode then scalarBiasBits else 0x0000)
  let mut biasSeen : Array Bool := Array.replicate totalLanes (!biasInKernel)
  let mut lut? : Option LutTable := none
  for g in [:groups] do
    let blocks := convGroupBlocks isDw cout f effOcg g
    if !blocks.isEmpty then
      let s0 := g * rep
      let some (chunkStart, chunkSize) := slotRanges.getD s0 none
        | throw s!"NE conv: missing primary chunk slot {s0} for group {g}"
      let chunkEnd := chunkStart + chunkSize
      -- Verify replicated chunk slots match the primary chunk bit-for-bit
      if info.target.profile.replicateKernelChunkSlots then
        let refSlice ← readSlice kBytes chunkStart chunkSize
        for j in [1 : rep] do
          let sj := g * rep + j
          let some (rStart, rSize) := slotRanges.getD sj none
            | throw s!"NE conv: missing replicated chunk slot {sj} for group {g}"
          if rSize != chunkSize then
            throw s!"NE conv: replicated chunk slot {sj} size {rSize} != primary {chunkSize}"
          let repSlice ← readSlice kBytes rStart rSize
          if repSlice != refSlice then
            throw s!"NE conv: replicated chunk slot {sj} bytes differ from primary slot {s0}"
      let mut pos := chunkStart
      if hasLut then
        let tbl ← decodeLutBytes kBytes pos
        match lut? with
        | none => lut? := some tbl
        | some tbl0 =>
          if tbl != tbl0 then
            throw s!"NE conv: fused LUT in group {g} differs from earlier group"
        pos := pos + 128
      for (o0, n) in blocks do
        if o0 + n > cout then
          throw s!"NE conv: output block [{o0}, {o0 + n}) exceeds Cout={cout}"
        let nLanes := n * phases
        if biasInKernel then
          if pos + 2 * nLanes > chunkEnd then
            throw s!"NE conv: bias block truncated in group {g}"
          for k in [:n] do
            for py in [:vy] do
              for px in [:hx] do
                let lane := ((o0 + k) * vy + py) * hx + px
                let slotInBlk := (k * vy + py) * hx + px
                if lane >= totalLanes || biasSeen.getD lane true then
                  throw s!"NE conv: duplicate bias write for lane {lane}"
                let bv ← readU16LE kBytes (pos + 2 * slotInBlk)
                biasArr := biasArr.set! lane bv
                biasSeen := biasSeen.set! lane true
          pos := pos + 2 * nLanes
        if !isSparse then
          for ci in [:cinW] do
            for tpOpt in tapSlots do
              if pos + 2 * nLanes > chunkEnd then
                throw s!"NE conv: dense weight block truncated in group {g}"
              match tpOpt with
              | some tp =>
                for k in [:n] do
                  for py in [:vy] do
                    for px in [:hx] do
                      let lane := ((o0 + k) * vy + py) * hx + px
                      let slotInBlk := (k * vy + py) * hx + px
                      let idx := (lane * cinW + ci) * taps + tp
                      if idx >= totalWeights || weightSeen.getD idx true then
                        throw s!"NE conv: invalid or duplicate dense weight index {idx}"
                      let wv ← readU16LE kBytes (pos + 2 * slotInBlk)
                      weightsArr := weightsArr.set! idx wv
                      weightSeen := weightSeen.set! idx true
              | none =>
                for sIdx in [:nLanes] do
                  let padW ← readU16LE kBytes (pos + 2 * sIdx)
                  if padW != 0 then
                    throw s!"NE conv: non-zero padding word {toHex padW.toNat} in phase none-slot"
              pos := pos + 2 * nLanes
        else
          let ev := alignUp n 2
          let expVecs := alignUp (cinW * phaseTaps * ev) 16 / 16
          let (decoded, nextPos) ← decodeNeConvSparseBlock kBytes pos chunkEnd expVecs s!"NE conv group {g}"
          for ci in [:cinW] do
            for tpIdx in [:phaseTaps] do
              let tpOpt := tapSlots.getD tpIdx none
              for l in [:ev] do
                let slotIdx := (ci * phaseTaps + tpIdx) * ev + l
                let wv := decoded.getD slotIdx 0x0000
                match tpOpt with
                | some tp =>
                  if l < n then
                    let oc := o0 + l
                    let idx := (oc * cinW + ci) * taps + tp
                    if idx >= totalWeights || weightSeen.getD idx true then
                      throw s!"NE conv: invalid or duplicate sparse weight index {idx}"
                    weightsArr := weightsArr.set! idx wv
                    weightSeen := weightSeen.set! idx true
                  else if wv != 0 then
                    throw s!"NE conv: non-zero sparse lane-padding word {toHex wv.toNat}"
                | none =>
                  if wv != 0 then
                    throw s!"NE conv: non-zero sparse none-slot word {toHex wv.toNat}"
          pos := nextPos
      if pos > chunkEnd || alignUp (pos - chunkStart) 64 != chunkSize then
        throw s!"NE conv: group {g} chunk size {chunkSize} does not match decoded bytes {pos - chunkStart}"
  if !weightSeen.all id then
    .error "NE conv: incomplete weight coverage across kernel chunks"
  if !biasSeen.all id then
    .error "NE conv: incomplete bias coverage across kernel chunks"
  if hasLut && lut?.isNone then
    .error "NE conv: lut enabled but no LUT decoded"
  pure { weights := weightsArr, bias := biasArr, relu := isRelu, lut? := lut?, neScale := neScaleBits, edgePad := edgePad }

/-- Decode the 6 NE conv dimension registers `(Cin, Hin, Win, Cout, Hout, Wout)` and optional `BatchN = 1`. -/
def decodeNeConvDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let win := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let hin := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let cin := (← reg ws regCin "Cin").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let cout := (← reg ws regCout "Cout").toNat
  if win == 0 || hin == 0 || cin == 0 || wout == 0 || hout == 0 || cout == 0 then
    .error s!"NE conv: empty dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout})"
  if let some b := ws.find? (·.byteAddr == regBatchN) then
    if b.value != 1 then unsupported s!"NE conv batch N = {b.value}"
  pure (cin, hin, win, cout, hout, wout)

/-- Decode `regConvCfg` (`0x0028`) into `(kh, kw, sy, sx, pt, pl, hx, vy)` and enforce the verified
    hardware envelope (`1 ≤ kh ≤ 16`, `1 ≤ kw ≤ 8`, `sy, sx ∈ {1, 2}`, `hx, vy ∈ {1, 2}`,
    `pt < kh`, `pl < kw`, and H16 `kh == 2`/`kw == 2` overhang guards). -/
def decodeNeConvCfg (ws : Array DecodedWrite) (hin win hout wout : Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let wCfg ← reg ws regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wCfg "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wCfg "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wCfg "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wCfg "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wCfg "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wCfg "pt").toNat
  let hx := (← decodeFieldChecked convCfgLayout wCfg "hx").toNat
  let vy := (← decodeFieldChecked convCfgLayout wCfg "vy").toNat
  if kh == 0 || kh > 16 || kw == 0 || kw > 8 then
    unsupported s!"NE conv kernel size {kh}x{kw} outside 1..16 x 1..8"
  if (sx != 1 && sx != 2) || (sy != 1 && sy != 2) then
    unsupported s!"NE conv strides ({sy},{sx}) must each be 1 or 2"
  if (hx != 1 && hx != 2) || (vy != 1 && vy != 2) then
    unsupported s!"NE conv phase-conv factors (vy={vy}, hx={hx}) must each be 1 or 2"
  if hout * vy > 65535 || wout * hx > 65535 then
    .error s!"NE conv phase-conv output dims ({hout * vy}x{wout * hx}) exceed 65535"
  if pt >= kh || pl >= kw then
    .error s!"NE conv padding (pt={pt}, pl={pl}) >= kernel ({kh}x{kw})"
  if kh == 2 && pt == 0 && (hout - 1) * sy + 2 > hin then
    .error s!"NE conv kh=2 with pt=0 and bottom overhang forbidden on H16"
  if kw == 2 && pl == 0 && (wout - 1) * sx + 2 > win then
    .error s!"NE conv kw=2 with pl=0 and right overhang forbidden on H16"
  pure (kh, kw, sy, sx, pt, pl, hx, vy)

/-- Decode DMA L2 staging range for an NE conv source port (`none` if L2-resident). -/
def decodeNeConvSrcStage (ws : Array DecodedWrite) (src : MemRegion)
    (kh kw hin sy sx pt hout th : Nat) (label : String) : Except String (Option L2Range) :=
  match src.target with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws regSrc1Base s!"{label} L2 staging base").toNat
    let row := (← reg ws regSrc1RowStride s!"{label} L2 staging row stride").toNat
    let size := convInRows kh kw hin sy sx pt hout th * row
    some <$> checkStageRange lo size label

/-- Decode DMA L2 staging range for an NE conv result port (`none` if L2-resident). -/
def decodeNeConvResStage (ws : Array DecodedWrite) (dst : MemRegion)
    (f effOcg fat th : Nat) (label : String) (hx : Nat := 1) (vy : Nat := 1) :
    Except String (Option L2Range) :=
  match dst.target with
  | .l2 => pure none
  | _ => do
    let cfgWord ← reg ws regResCfg "resCfg"
    let direct ← decodeFieldChecked resCfgMultiLayout cfgWord "direct"
    let lo := (← reg ws regResBase s!"{label} L2 staging base").toNat
    let size ←
      if direct == 1 then
        let wu := (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "WU").toNat
        pure (neDirectResBytes f fat wu effOcg * (hx * vy))
      else
        let row := (← reg ws regResRowStride s!"{label} L2 staging row stride").toNat
        pure (th * vy * row)
    some <$> checkStageRange lo size label

/-- Collect intra-task L2 accesses for an NE conv task (resident ports + DMA staging writes). -/
def neConvL2Accesses (src : MemRegion) (cin hin win : Nat)
    (dst : MemRegion) (cout hout wout : Nat)
    (srcStage? dstStage? : Option L2Range) : List L2Access :=
  (l2AccessOfRegion src cin hin win false).toList ++
  (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (l2AccessOfRegion dst cout hout wout true).toList ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Step a native fp16 NE convolution task (`wide3x3 = 0`) on `ProgState`. -/
def stepNeConv (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (ws : Array DecodedWrite) (st : ProgState) : Except String ProgState := do
  if let some w := ws.find? (fun w => !neConvRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE conv register set"
  let (cin, hin, win, cout, hout, wout) ← decodeNeConvDims ws
  let (kh, kw, sy, sx, pt, pl, hx, vy) ← decodeNeConvCfg ws hin win hout wout
  let outH := hout * vy
  let outW := wout * hx
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
  let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
  let neTile ← reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
  let isDw ← match ws.find? (·.byteAddr == regDwGroups) with
    | none => pure false
    | some wDw =>
      if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
        unsupported "NE conv dwGroups perGroupIn != 1"
      if cin != cout || cin <= 1 then
        .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
      if ocg != 0 then
        .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
      if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
        .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
      pure true
  let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
    cin cout kh kw sy sx isDw f ocg fat wu hx vy
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout outH outW "result port"
  checkSrcDstDisjoint src cin hin win dst cout outH outW "NE conv task"
  let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
  let effOcg := if isDw then 0 else ocg
  let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port" hx vy
  checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout outH outW srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
  if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
    .error "input element read by the task holds no value"
  let cinW := if isDw then 1 else cin
  let taps := kh * kw
  let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
  let biasAt (lane : Nat) : UInt16 := kern.bias.getD lane 0x0000
  let st' ← match kern.quant? with
    | none =>
      let weightAt (lane ci tp : Nat) : UInt16 := kern.weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
      st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
        let qy := oy / vy
        let py := oy % vy
        let qx := ox / hx
        let px := ox % hx
        let lane := (oc * vy + py) * hx + px
        some (neConvPostOp kern.relu kern.lut? kern.neScale
          (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn
            (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) oc qy qx kern.edgePad))
    | some (.pal _ _ _) =>
      let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
      st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
        some (neConvPostOp kern.relu kern.lut? kern.neScale
          (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
    | some (.int wKind hasZP biasInKernel codes scales scalePexp zeroPoints biasShift) =>
      let codeAt (oc ci tp : Nat) : UInt8 := Vane.Spec.Machine.intCodeAt codes ((oc * cinW + ci) * taps + tp)
      let zpAt (oc : Nat) : UInt8 := zeroPoints.getD oc 0
      let scaleAt (oc : Nat) : UInt16 := scales.getD oc 0x3c00
      st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
        some (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16
          (evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
            scalePexp biasShift false readIn codeAt zpAt scaleAt biasAt oc oy ox))
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-! ### Bit-Exact fp16 PE Window Pooling (`.pePool`) & Weightless NE Window Pooling (`.nePool`) -/

/-- Every register a PE window pooling task (`0x003c = 0x10`) may write. -/
def pePoolRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
  regConvCfg, regTH, regPeCommon, regPeTile, regTargetCfg,
  regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg,
  regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regSrc2Cfg,
  regResCfg, regResBase, regResChanStride, regResRowStride,
  regResRowBytesA, regResRowBytesB, regResDep,
  regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regPeOp, regCmpFlags, regKernelStage,
  regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- Every register a weightless NE window pooling task may write. -/
def nePoolRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
  regConvCfg, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
  regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg,
  regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regSrc2Cfg,
  regResCfg, regResBase, regResChanStride, regResRowStride,
  regResRowBytesA, regResRowBytesB, regResDep,
  regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regNeOp, regNeScale, regCmpFlags, regNeActShiftEn, regKernelStage,
  regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- PE window pooling operation kind decoded from `regPeOp` and `regCmpFlags`. -/
inductive PePoolKind where
  | max
  | avg (excludePad : Bool)
  deriving Repr, BEq, DecidableEq

/-- Weightless NE window pooling operation kind decoded from `regNeOp`, `regNeScale`,
    `regCmpFlags`, and `regNeActShiftEn`. -/
inductive NePoolKind where
  | max
  | avg (scaleBits : UInt16)
  deriving Repr, BEq, DecidableEq

/-- 11-bit rounded PE addition used by PE avg pooling reduction trees. -/
def peAdd11 (a b : F16Exact) : F16Exact :=
  F16Exact.round11 (F16Exact.add a b)

/-- Fixed `k`-lane PE pooling sum reduction tree (`1 ≤ k ≤ 5`). -/
def pePoolSumAxis (k : Nat) (lane : Nat → F16Exact) : F16Exact :=
  match k with
  | 1 => lane 0
  | 2 => peAdd11 (lane 0) (lane 1)
  | 3 => peAdd11 (peAdd11 (lane 0) (lane 1)) (lane 2)
  | 4 => peAdd11 (peAdd11 (peAdd11 (lane 0) (lane 1)) (lane 2)) (lane 3)
  | 5 => peAdd11 (peAdd11 (peAdd11 (lane 0) (lane 1)) (lane 2)) (peAdd11 (lane 3) (lane 4))
  | _ => ⟨false, 0, 0⟩

/-- Bit-exact fp16 PE window pooling pixel evaluator for `(ch, oy, ox)`. -/
def evalPePoolPixel
    (hin win kh kw sy sx pt pl : Nat)
    (kind : PePoolKind)
    (readIn : Nat → Nat → Nat → UInt16)
    (ch oy ox : Nat) : UInt16 :=
  match kind with
  | .max =>
    let best? : Option F16Exact :=
      (List.range kh).foldl (fun accY (ky : Nat) =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
          let iy := iyInt.toNat
          (List.range kw).foldl (fun accX (kx : Nat) =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win : Int) then
              let v := F16Exact.ofBits (readIn ch iy ixInt.toNat)
              match accX with
              | none => some v
              | some cur => some (if cur.le v then v else cur)
            else accX
          ) accY
        else accY
      ) none
    match best? with
    | none => 0x0000
    | some best => F16Exact.round16 best
  | .avg excludePad =>
    let rowSum (ky : Nat) : F16Exact :=
      let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
      if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
        let iy := iyInt.toNat
        pePoolSumAxis kw fun kx =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win : Int) then
            F16Exact.ofBits (readIn ch iy ixInt.toNat)
          else ⟨false, 0, 0⟩
      else ⟨false, 0, 0⟩
    let totalSum := pePoolSumAxis kh rowSum
    let cnt : Nat :=
      if excludePad then
        let inBoundsYCount := (List.range kh).foldl (fun c (ky : Nat) =>
          let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
          if 0 ≤ iyInt ∧ iyInt < (hin : Int) then c + 1 else c) 0
        let inBoundsXCount := (List.range kw).foldl (fun c (kx : Nat) =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win : Int) then c + 1 else c) 0
        inBoundsYCount * inBoundsXCount
      else
        kh * kw
    if cnt == 0 then 0x0000
    else F16Exact.round16 (PeScalar.mul totalSum (F16Exact.inv11 cnt))

/-- Post-sum fp16 scale multiply for weightless NE avg pooling (ties-away-from-zero RNA). -/
def nePoolScaleMul (f16Sum scaleBits : UInt16) : UInt16 :=
  if (f16Sum &&& 0x7c00) == 0x7c00 then
    if (scaleBits &&& 0x7fff) == 0 then 0x0000
    else (((f16Sum ^^^ scaleBits) &&& 0x8000) ||| 0x7c00)
  else
    F16Exact.round16 (PeScalar.mul (F16Exact.ofBits f16Sum) (F16Exact.ofBits scaleBits))

/-- Bit-exact fp16 weightless NE window pooling pixel evaluator for `(ch, oy, ox)`. -/
def evalNePoolPixel
    (hin win kh kw sy sx pt pl : Nat)
    (kind : NePoolKind)
    (readIn : Nat → Nat → Nat → UInt16)
    (ch oy ox : Nat) : UInt16 :=
  match kind with
  | .max =>
    let best? : Option UInt16 :=
      (List.range kh).foldl (fun accY (ky : Nat) =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
          let iy := iyInt.toNat
          (List.range kw).foldl (fun accX (kx : Nat) =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win : Int) then
              let v := neNorm (readIn ch iy ixInt.toNat)
              match accX with
              | none => some v
              | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
            else accX
          ) accY
        else accY
      ) none
    best?.getD 0x0000
  | .avg scaleBits =>
    let acc0 : MacAcc := { val := 0, posInf := false, negInf := false }
    let acc :=
      (List.range kh).foldl (fun accY (ky : Nat) =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
          let iy := iyInt.toNat
          (List.range kw).foldl (fun accX (kx : Nat) =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win : Int) then
              macAdd accX (macProd (readIn ch iy ixInt.toNat) 0x3c00)
            else accX
          ) accY
        else accY
      ) acc0
    nePoolScaleMul (q15ToFp16 acc) scaleBits

/-- Input rows buffered for output row tile `i` of a 2D pooling task (kernel-reducible). -/
def poolTileRows (usedH kh sh pt oh th : Nat) (isNe : Bool) (i : Nat) : Nat :=
  let o0 := i * th
  let o1 := min oh (o0 + th)
  if o1 <= o0 then 0
  else
    let ke := if isNe then alignUp kh sh else max kh sh
    let lo := o0 * sh - pt
    let hi := min usedH ((o1 - 1) * sh + ke - pt)
    hi - lo

/-- Recursive maximum of `poolTileRows` over tiles `0 .. n - 1` (kernel-reducible). -/
def poolInRowsAux (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => max (poolInRowsAux usedH kh sh pt oh th isNe n)
                 (poolTileRows usedH kh sh pt oh th isNe n)

/-- Maximum input rows buffered in L2 per output row tile of height `th` for 2D pooling. -/
def poolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat :=
  if th == 0 || oh == 0 then 0
  else poolInRowsAux usedH kh sh pt oh th isNe (convCeilDiv oh th)

/-- Decode the 6 pooling dimension registers `(Cin, Hin, Win, Cout, Hout, Wout)` requiring all `> 0`,
    `Cout == Cin`, and optional `BatchN == 1`. -/
def decodePePoolDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let win := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let hin := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let cin := (← reg ws regCin "Cin").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let cout := (← reg ws regCout "Cout").toNat
  if win == 0 || hin == 0 || cin == 0 || wout == 0 || hout == 0 || cout == 0 then
    .error s!"pool: empty dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout})"
  if cout != cin then
    .error s!"pool: Cout={cout} != Cin={cin}"
  if let some b := ws.find? (·.byteAddr == regBatchN) then
    if b.value != 1 then unsupported s!"pool batch N = {b.value}"
  pure (cin, hin, win, cout, hout, wout)

/-- Decode `regConvCfg` (`0x0028`) for pooling into `(kh, kw, sy, sx, pt, pl)` with bounds
    `1 ≤ kh ≤ maxKh`, `1 ≤ kw ≤ maxKw`, `sy, sx ∈ {1, 2}`, `hx = vy = 1`, `pt < kh`, `pl < kw`. -/
def decodePoolConvCfg (ws : Array DecodedWrite) (maxKh maxKw : Nat) (label : String) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let wCfg ← reg ws regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wCfg "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wCfg "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wCfg "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wCfg "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wCfg "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wCfg "pt").toNat
  let hx := (← decodeFieldChecked convCfgLayout wCfg "hx").toNat
  let vy := (← decodeFieldChecked convCfgLayout wCfg "vy").toNat
  if kh == 0 || kh > maxKh || kw == 0 || kw > maxKw then
    unsupported s!"{label} kernel size {kh}x{kw} outside 1..{maxKh} x 1..{maxKw}"
  if (sx != 1 && sx != 2) || (sy != 1 && sy != 2) then
    unsupported s!"{label} strides ({sy},{sx}) must each be 1 or 2"
  if hx != 1 || vy != 1 then
    unsupported s!"{label} dilation ({vy},{hx}) != (1,1)"
  if pt >= kh || pl >= kw then
    .error s!"{label} padding (pt={pt}, pl={pl}) >= kernel ({kh}x{kw})"
  pure (kh, kw, sy, sx, pt, pl)

/-- Decode `PePoolKind` from `regPeOp` (defaulting to `0`) and `regCmpFlags`. -/
def decodePePoolKind (ws : Array DecodedWrite) : Except String PePoolKind := do
  let peOpVal : UInt32 := match ws.find? (·.byteAddr == regPeOp) with
    | some w => w.value
    | none => 0
  if peOpVal == 0x2 then
    match ws.find? (·.byteAddr == regCmpFlags) with
    | none => .error "PE max_pool (0x4500=0x2) requires cmpFlags (0x4100=0x4)"
    | some wc =>
      if wc.value != cmpFlagMaxValue then
        unsupported s!"PE max_pool cmpFlags {toHex wc.value.toNat} != 0x4"
      else pure .max
  else if peOpVal == 0x0 then
    if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
      .error "PE avg_pool (0x4500=0x0) must omit cmpFlags (0x4100)"
    else pure (.avg true)
  else if peOpVal == 0x1 then
    if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
      .error "PE avg_pool (0x4500=0x1) must omit cmpFlags (0x4100)"
    else pure (.avg false)
  else
    unsupported s!"PE pool peOp {toHex peOpVal.toNat}"

/-- Decode `NePoolKind` from `regNeOp`, `regNeScale`, `regCmpFlags`, and `regNeActShiftEn`. -/
def decodeNePoolKind (ws : Array DecodedWrite) : Except String NePoolKind := do
  let neOpVal ← reg ws regNeOp "neOp"
  let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
  if neOpVal == nePoolMaxOpValue then
    match ws.find? (·.byteAddr == regCmpFlags) with
    | none => .error "NE max_pool requires cmpFlags (0x4100=0x4)"
    | some wc =>
      if wc.value != cmpFlagMaxValue then
        unsupported s!"NE max_pool cmpFlags {toHex wc.value.toNat} != 0x4"
      else if (ws.find? (·.byteAddr == regNeActShiftEn)).isSome then
        .error "NE max_pool must omit neActShiftEn (0x0050)"
      else if neScaleVal != fp16OneBits then
        unsupported s!"NE max_pool neScale {toHex neScaleVal.toNat} != 1.0"
      else pure .max
  else if neOpVal == nePoolSumOpValue then
    if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
      .error "NE avg_pool must omit cmpFlags (0x4100)"
    else
      let en ← decodeFieldChecked neActShiftEnLayout (← reg ws regNeActShiftEn "neActShiftEn") "enable"
      if en != 1 then
        unsupported "NE avg_pool neActShiftEn enable != 1"
      else pure (.avg neScaleVal.toUInt16)
  else
    unsupported s!"NE pool neOp {toHex neOpVal.toNat}"

/-- Decode DMA L2 staging range for a 2D pooling source port (`none` if L2-resident). -/
def decodePoolSrcStage (ws : Array DecodedWrite) (isNe : Bool) (src : MemRegion)
    (hin kh sy pt hout th : Nat) (label : String) : Except String (Option L2Range) :=
  match src.target with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws regSrc1Base s!"{label} L2 staging base").toNat
    let row := (← reg ws regSrc1RowStride s!"{label} L2 staging row stride").toNat
    let size := poolInRows hin kh sy pt hout th isNe * row
    some <$> checkStageRange lo size label

/-- Collect intra-task L2 accesses for a 2D pooling task (resident ports + DMA staging writes). -/
def poolL2Accesses (src : MemRegion) (cin hin win : Nat)
    (dst : MemRegion) (cout hout wout : Nat)
    (srcStage? dstStage? : Option L2Range) : List L2Access :=
  (l2AccessOfRegion src cin hin win false).toList ++
  (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (l2AccessOfRegion dst cout hout wout true).toList ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Step an fp16 PE window pooling task (`.pePool`) on `ProgState`. -/
def stepPePool (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  if let some w := ws.find? (fun w => !pePoolRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the PE pool register set"
  let (cin, hin, win, cout, hout, wout) ← decodePePoolDims ws
  if (← reg ws regTargetCfg "targetCfg") != 0 then
    unsupported "PE pool targetCfg != 0"
  if (← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode") != peCommonPoolValue then
    unsupported "PE pool peCommon mode != 0x10"
  let (kh, kw, sy, sx, pt, pl) ← decodePoolConvCfg ws 5 5 "PE pool"
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodePePoolKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout hout wout "result port"
  checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
  let srcStage? ← decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
  let dstStage? ← decodeResStage ws false dst cout wout th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
  if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
    .error "input element read by the task holds no value"
  let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
  let st' ← st.writeBuf dst.target dst.port cout hout wout fun ch oy ox =>
    some (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-- Step a weightless fp16 NE window pooling task (`.nePool`) on `ProgState`. -/
def stepNePool (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  if let some w := ws.find? (fun w => !nePoolRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE pool register set"
  let (cin, hin, win, cout, hout, wout) ← decodePePoolDims ws
  let (kh, kw, sy, sx, pt, pl) ← decodePoolConvCfg ws 15 8 "NE pool"
  if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
    unsupported "NE pool dwGroups perGroupIn != 1"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE pool neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 0 then
    unsupported "NE pool neTile ocg != 0"
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodeNePoolKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout hout wout "result port"
  checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
  let srcStage? ← decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
  let dstStage? ← decodeResStage ws true dst cout wout th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
  if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
    .error "input element read by the task holds no value"
  let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
  let st' ← st.writeBuf dst.target dst.port cout hout wout fun ch oy ox =>
    some (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-! ### Bit-Exact fp16 PE Reductions (`.peReduce`) & Weightless NE Channel Reductions (`.neChannelReduce`) -/

/-- Exact integer RNA base for PE reduction `inv` post-op (`0 ≤ f < 1024`). -/
def peRedExactInvBase (f : Nat) : UInt16 :=
  if f == 0 then 0x3c00
  else
    let d := 1024 + f
    let m := (4194304 + d) / (2 * d)
    if m >= 2048 then 0x3c00 else (0x3800 + (m - 1024)).toUInt16

/-- Exact integer RNA base for PE reduction `l2` (`sqrt`) post-op (`par ∈ {0, 1}`, `0 ≤ f < 1024`). -/
def peRedExactL2Base (par f : Nat) : UInt16 :=
  let v := (1024 + f) * 1024 * (if par == 1 then 2 else 1)
  let q := Nat.sqrt v
  let q := if 4 * v >= (2 * q + 1) * (2 * q + 1) then q + 1 else q
  if q >= 2048 then 0x4000 else (0x3c00 + (q - 1024)).toUInt16

/-- Exact integer RNA base for PE reduction `rsqrt` post-op (`par ∈ {0, 1}`, `0 ≤ f < 1024`). -/
def peRedExactRsqrtBase (par f : Nat) : UInt16 :=
  if par == 0 && f == 0 then 0x3c00
  else
    let n := (1 : Nat) <<< 32
    let d := (1024 + f) <<< par
    let q := Nat.sqrt (n / d)
    let q := if 4 * n >= d * (2 * q + 1) * (2 * q + 1) then q + 1 else q
    if q >= 2048 then 0x3c00 else (0x3800 + (q - 1024)).toUInt16

def peRedInvDeltaHex : String :=
  "0000005501000001000840000510400002000100400000000010001004100000004000001011010000001101000000000000010411040104000000410000000000404040404000000000000000010080001000140014001400500100140000a000000000000001005555555555550100000000001500000020000000000001000000000000000000010000040000008000010000000008200000000000000808000000000000000000000000000000008000000001000000000000410000000041100400000020081000100000000080000200000000000000010000010000020000000100000000000000000011010000000000200000000000000000000000"

def peRedRsqrt0DeltaHex : String :=
  "aaaa0000000015000000551500005500000000000100050005000500010000a04000055040011550400105100000000801010505050505050505050101010080802000000100100401001004010000008a2008000001004110411045104510451045104110410001000008208a28aaa808000000000001400000010000000000aa222222020000004044444444445455111111111111111111111111111111005555555555111111110100008088888822228088002200800000008000000080110144001100040000800020808822a28822882000000104114411451145155500000000010001040104010401040104010401000100000080008020802088a2"

def peRedRsqrt1DeltaHex : String :=
  "05415014054151140541100401000082004100411041104110410001000008208800000000100144001101440010014022220200000044444444445455555555111111111111111111110100000000808888002000000400110144041111444411114544111144041101040001800020a2882288208000000001041144114411010401040104010401040104010001004411041104010000008020882288a2a808822008000000004110044151144551008220080000000800000008000020080401411000000100000800822028088a551445415110040000802028088aaaaa8280800000001010101014141414151580808000000000000000000000000000"

def peRedL20DeltaHex : String :=
  "00000000000000000000000000000000101100000000880004000000000000000000000000000000080000000000004000000200000400001100400000000008000001000000000000001000000000000000000000000000000000000010000420000800000000100104000000200000000104000000208004100000000000020000000000400000080000000000000000000000000000002080000000104000010001000008200800010001000008000000000080008000010000000000000000000000000000000000000000000004000000000000010080000000000000100800000000010041200800080000010041000000008200000000000000000000"

def peRedL21DeltaHex : String :=
  "00100000800000080040000000000000008000000000100400000000000000200000000000000080200000000000004100002008000000100400040000000002000000000000000000000000000000400002000000000410041000000000008000000000000002081000000000000000000000000000004008200000004000104000000000002000000000000020000000000000000000000000000000100040080000000000100044040000000000880011000080000000000040000000200000000000000000000000000000001000000000800000000000000200000040440400000000000000111100000000000000000000000000000000000000000000"

/-- Decode one ASCII hex byte to its 4-bit nibble value. -/
def peRedHexNibble (b : UInt8) : Nat :=
  if 48 <= b && b <= 57 then (b - 48).toNat
  else if 97 <= b && b <= 102 then (b - 87).toNat
  else if 65 <= b && b <= 70 then (b - 55).toNat
  else 0

/-- Decode a 1024-entry PE reduction post-op table from an exact `Nat` base function plus
    a packed 2-bit delta hex string (256 bytes = 512 hex chars; `0 => 0`, `1 => +1`, `2 => -1`). -/
def peRedDecodeDeltaTable (baseFn : Nat → UInt16) (hex : String) : Array UInt16 :=
  let bs := hex.toUTF8
  Array.ofFn (n := 1024) fun i =>
    let f := i.val
    let byteIdx := f / 4
    let hi := if h : 2 * byteIdx < bs.size then peRedHexNibble bs[2 * byteIdx] else 0
    let lo := if h : 2 * byteIdx + 1 < bs.size then peRedHexNibble bs[2 * byteIdx + 1] else 0
    let byteVal := (hi <<< 4) ||| lo
    let code := (byteVal >>> ((f % 4) * 2)) &&& 3
    let base := (baseFn f).toNat
    let adj :=
      if code == 1 then base + 1
      else if code == 2 then base - 1
      else base
    adj.toUInt16

/-- Precomputed 1024-entry hardware post-op tables for PE reduction (`inv`, `rsqrt`, `l2`). -/
def peRedInvTable : Array UInt16 := peRedDecodeDeltaTable peRedExactInvBase peRedInvDeltaHex
def peRedRsqrt0Table : Array UInt16 := peRedDecodeDeltaTable (peRedExactRsqrtBase 0) peRedRsqrt0DeltaHex
def peRedRsqrt1Table : Array UInt16 := peRedDecodeDeltaTable (peRedExactRsqrtBase 1) peRedRsqrt1DeltaHex
def peRedL20Table : Array UInt16 := peRedDecodeDeltaTable (peRedExactL2Base 0) peRedL20DeltaHex
def peRedL21Table : Array UInt16 := peRedDecodeDeltaTable (peRedExactL2Base 1) peRedL21DeltaHex

/-- Evaluate the hardware PE reduction post-op (`0=none`, `1=inv`, `2=rsqrt`, `3=l2`). -/
def evalPeRedPostOp (postOp : Nat) (acc : F16Exact) : UInt16 :=
  match postOp with
  | 0 => F16Exact.round16 acc
  | 1 =>
    match peRedNorm11 acc with
    | none => 0x7c00
    | some (neg, f, e) =>
      let base := F16Exact.ofBits (peRedInvTable.getD f 0x3c00)
      F16Exact.round16 ⟨neg, base.mag, base.exp - e⟩
  | 2 =>
    match peRedNorm11 acc with
    | none => 0x7c00
    | some (neg, f, e) =>
      if neg then 0x0000
      else
        let par := (e.emod 2).toNat
        let halfE := (e - (par : Int)) / 2
        let tbl := if par == 0 then peRedRsqrt0Table else peRedRsqrt1Table
        let base := F16Exact.ofBits (tbl.getD f 0x3c00)
        F16Exact.round16 ⟨false, base.mag, base.exp - halfE⟩
  | 3 =>
    match peRedNorm11 acc with
    | none => 0x0000
    | some (_, f, e) =>
      let par := (e.emod 2).toNat
      let halfE := (e - (par : Int)) / 2
      let tbl := if par == 0 then peRedL20Table else peRedL21Table
      let base := F16Exact.ofBits (tbl.getD f 0x3c00)
      F16Exact.round16 ⟨false, base.mag, base.exp + halfE⟩
  | _ => 0x0000

/-- Decoded PE reduction operation kind. -/
structure PeReduceKind where
  reducer : Nat       -- 0=sum, 2=max, 3=min
  preOp : Nat         -- 0x00=id, 0x01=square, 0x1c=abs
  postOp : Nat        -- 0=none, 1=inv, 2=rsqrt, 3=l2
  scale? : Option F16Exact
  eps? : Option F16Exact
  deriving Repr, BEq, DecidableEq

/-- Decode `PeReduceKind` from `regPeOp`, `regCmpFlags`, `regPeEps`, and `regPeRedScale`. -/
def decodePeReduceKind (ws : Array DecodedWrite) : Except String PeReduceKind := do
  let opVal ← reg ws regPeOp "peOp"
  validateWordBits peReduceOpLayout opVal
  let legalOp :=
    opVal == 0x0000 || opVal == 0x0002 || opVal == 0x0003 || opVal == 0x0010 ||
    opVal == 0x01c0 || opVal == 0x1000 || opVal == 0x2010 || opVal == 0x3010
  if !legalOp then
    unsupported s!"PE reduce peOp {toHex opVal.toNat}"
  let reducer := (← decodeFieldChecked peReduceOpLayout opVal "reducer").toNat
  let preOp := (← decodeFieldChecked peReduceOpLayout opVal "preOp").toNat
  let postOp := (← decodeFieldChecked peReduceOpLayout opVal "postOp").toNat
  let cmpW? := ws.find? (·.byteAddr == regCmpFlags)
  if opVal == 0x0002 then
    match cmpW? with
    | none => .error "PE reduce max (0x4500=0x2) requires cmpFlags (0x4100=0x4)"
    | some wc =>
      if wc.value != cmpFlagMaxValue then
        unsupported s!"PE reduce max cmpFlags {toHex wc.value.toNat} != 0x4"
      else pure ()
  else if opVal == 0x0003 then
    match cmpW? with
    | none => .error "PE reduce min (0x4500=0x3) requires cmpFlags (0x4100=0xc)"
    | some wc =>
      if wc.value != cmpFlagMinValue then
        unsupported s!"PE reduce min cmpFlags {toHex wc.value.toNat} != 0xc"
      else pure ()
  else
    if cmpW?.isSome then
      .error s!"PE reduce opcode {toHex opVal.toNat} must omit cmpFlags (0x4100)"
    else pure ()
  let eps? ← match ws.find? (·.byteAddr == regPeEps) with
    | none => pure none
    | some we =>
      if opVal != 0x2010 then
        .error "PE reduce peEps (0x450c) is only allowed for rsqrt ops (0x4500=0x2010)"
      else if (we.value &&& 0x80000000) != 0 then
        unsupported "PE reduce negative peEps"
      else
        some <$> F16Exact.ofF32Bits we.value
  let scale? ← match ws.find? (·.byteAddr == regPeRedScale) with
    | none => pure none
    | some wscl =>
      if opVal != 0x0000 && opVal != 0x2010 then
        .error "PE reduce peRedScale (0x4514) is only allowed for 0x0000 or 0x2010"
      else if (wscl.value &&& 0x80000000) != 0 || (wscl.value &&& 0x7fffffff) == 0 then
        unsupported "PE reduce non-positive peRedScale"
      else
        some <$> F16Exact.ofF32Bits wscl.value
  pure { reducer := reducer, preOp := preOp, postOp := postOp, scale? := scale?, eps? := eps? }

/-- Bit-exact hardware PE reduction cell evaluator over `sH × sD × w`. -/
def evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) : UInt16 :=
  if kind.reducer == 2 || kind.reducer == 3 then
    let isMax := kind.reducer == 2
    let best? : Option F16Exact :=
      (List.range sH).foldl (fun accH h =>
        (List.range sD).foldl (fun accD d =>
          (List.range w).foldl (fun accX x =>
            let v := F16Exact.ofBits (readIn h d x)
            match accX with
            | none => some v
            | some cur =>
              some (if isMax then (if cur.le v then v else cur)
                    else (if v.le cur then v else cur))
          ) accD
        ) accH
      ) none
    match best? with
    | none => 0x0000
    | some best => F16Exact.round16 best
  else
    let zero : F16Exact := ⟨false, 0, 0⟩
    let pre (u : UInt16) : F16Exact :=
      let v := F16Exact.ofBits u
      if kind.preOp == 0x1c then { v with neg := false }
      else if kind.preOp == 0x01 then peRedMul11 v v
      else v
    let reduce8 (f : Nat → F16Exact) : F16Exact :=
      let g0 := peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2)
      let g1 := peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5)
      let g2 := peRedAdd11 (f 6) (f 7)
      peRedAdd11 (peRedAdd11 g0 g1) g2
    let reduceStrip (h d s : Nat) : F16Exact :=
      let base := s * 32
      let blockVal (b : Nat) : F16Exact :=
        let off := base + b * 8
        reduce8 fun lane =>
          let x := off + lane
          if x < w then pre (readIn h d x) else zero
      (List.range 4).foldl (fun sv b =>
        let off := base + b * 8
        if off >= w then sv
        else
          let bv := blockVal b
          if b == 0 then bv else peRedAdd11 sv bv
      ) zero
    let reduceRowW (h d : Nat) : F16Exact :=
      let numStrips := (w + 31) / 32
      let (evenAcc, oddAcc) := (List.range numStrips).foldl (fun (eAcc, oAcc) s =>
        let sv := reduceStrip h d s
        if s % 2 == 0 then (peRedAdd24 eAcc sv, oAcc)
        else (eAcc, peRedAdd24 oAcc sv)
      ) (zero, zero)
      peRedAdd24 evenAcc oddAcc
    let acc0 : F16Exact :=
      (List.range sH).foldl (fun accH h =>
        (List.range sD).foldl (fun accD d =>
          peRedAdd24 accD (reduceRowW h d)
        ) accH
      ) zero
    let acc1 := match kind.scale? with
      | some sc => peRedMul24 acc0 sc
      | none => acc0
    let acc2 := match kind.eps? with
      | some ep => peRedAddEps11 acc1 ep
      | none => acc1
    evalPeRedPostOp kind.postOp acc2

/-- Every register a PE reduction task (`0x003c = 0x50`) may write. -/
def peReduceRegs : List Nat := [
  regWin, regHin, regCin, regDin, regWout, regHout, regCout, regDout, regBatchN, regTH,
  regPeCommon, regPeTile, regTargetCfg, regPeOp, regCmpFlags, regPeEps, regPeRedScale,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride,
  regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1DmaDStride, regSrc1DmaNStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi,
  regResDmaRowStride, regResDmaPlaneStride, regResDmaNStride, regResFmt,
  regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- Decode PE reduction 5D dimensions `(sN, sC, sH, sD, w)` requiring positive bounds, `sC ≤ 65535`,
    and output dims equal to input dims. -/
def decodePeReduceDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat × Nat × Nat) := do
  let w := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let sH := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let sC := (← reg ws regCin "Cin").toNat
  let sD := (← decodeFieldChecked (dim16Layout "Din") (← reg ws regDin "Din") "val").toNat
  let sN := (← decodeFieldChecked (dim16Layout "BatchN") (← reg ws regBatchN "BatchN") "val").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let cout := (← reg ws regCout "Cout").toNat
  let dout := (← decodeFieldChecked (dim16Layout "Dout") (← reg ws regDout "Dout") "val").toNat
  if w == 0 || sH == 0 || sC == 0 || sC > 65535 || sD == 0 || sN == 0 then
    .error s!"PE reduce: invalid dims (N={sN}, C={sC}, H={sH}, D={sD}, W={w})"
  if wout != w || hout != sH || cout != sC || dout != sD then
    .error s!"PE reduce: output dims ({cout}x{hout}x{dout}x{wout}) != input dims ({sC}x{sH}x{sD}x{w})"
  pure (sN, sC, sH, sD, w)

/-- 5D strided source port for a PE reduction task (`N × C × H × D × W`) in L2 or DMA. -/
structure PeRedSrcPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  cStride : Nat
  hStride : Nat
  dStride : Nat
  isL2 : Bool
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `(n, c, h, d, x)` in a PE reduction source port. -/
def PeRedSrcPort.offset (p : PeRedSrcPort) (n c h d x : Nat) : Nat :=
  p.base + n * p.nStride + c * p.cStride + h * p.hStride + d * p.dStride + 2 * x

/-- Byte extent of a PE reduction source port over `sN × sC × sH × sD × w`. -/
def PeRedSrcPort.extent (p : PeRedSrcPort) (sN sC sH sD w : Nat) : Nat :=
  if p.isL2 then
    alignUp ((sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride +
      (sN - 1) * p.nStride + 2 * alignUp w 8) 64
  else
    (sH - 1) * p.hStride + (sC - 1) * p.cStride + (sD - 1) * p.dStride +
      (sN - 1) * p.nStride + alignUp (2 * w) 64

/-- Decode and bounds-check a PE reduction source port in either L2 or DMA mode. -/
def decodePeRedSrcPort (info : HwxInfo) (ws : Array DecodedWrite)
    (sN sC sH sD w : Nat) : Except String PeRedSrcPort := do
  let cfgLayout := portCfgMultiLayout "src1Cfg"
  let cfgWord ← reg ws regSrc1Cfg "src1Cfg"
  let mode ← decodeFieldChecked cfgLayout cfgWord "mode"
  if (← decodeFieldChecked cfgLayout cfgWord "P") != 1 then
    unsupported "PE reduce source port P != 1"
  if mode == portModeL2 then
    let base := (← reg ws regSrc1Base "src1Base").toNat
    if base % 64 != 0 then
      .error s!"PE reduce source port: L2 base {base} not 64-byte aligned"
    let inCh := 2 * alignUp w 8
    let checkL2Axis := fun (ext addr : Nat) (nm : String) => do
      if ext > 1 then
        let sv := (← reg ws addr nm).toNat
        if sv < inCh || sv % 16 != 0 then
          .error s!"PE reduce source port: L2 {nm} ({sv}) must be >= {inCh} and multiple of 16"
        else pure sv
      else
        if (ws.find? (·.byteAddr == addr)).isSome then
          .error s!"PE reduce source port: L2 axis with extent=1 must omit {nm} ({toHex addr})"
        else pure 0
    let cStride ← checkL2Axis sC regSrc1ChanStride "src1ChanStride"
    let hStride ← checkL2Axis sH regSrc1RowStride "src1RowStride"
    let dStride ← checkL2Axis sD regSrc1RowBytesA "src1RowBytesA"
    let nStride ← checkL2Axis sN regSrc1RowBytesB "src1RowBytesB"
    let port : PeRedSrcPort := {
      target := .l2, base := base, nStride := nStride, cStride := cStride,
      hStride := hStride, dStride := dStride, isL2 := true
    }
    let ext := port.extent sN sC sH sD w
    if base + ext > l2CapacityBytes then
      .error s!"PE reduce source port: L2 range [{base}, {base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure port
  else if mode == portModeDma then
    if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then
      unsupported "PE reduce source port DMA format"
    let some wLo := ws.find? (·.byteAddr == regSrc1BaseLo) | .error "PE reduce source port: missing base low register"
    let some wHi := ws.find? (·.byteAddr == regSrc1BaseHi) | .error "PE reduce source port: missing base high register"
    let some slot := wLo.barSlot | .error "PE reduce source port: base register carries no BAR slot"
    if wHi.barSlot != some slot then
      .error "PE reduce source port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"PE reduce source port: DMA base {base} not 64-byte aligned"
    let rs := alignUp (2 * w) 64
    let checkDmaAxis := fun (ext addr : Nat) (nm : String) => do
      if ext > 1 then
        let sv := (← reg ws addr nm).toNat
        if sv < rs || sv % 64 != 0 then
          .error s!"PE reduce source port: DMA {nm} ({sv}) must be >= {rs} and 64-byte aligned"
        else pure sv
      else
        if (ws.find? (·.byteAddr == addr)).isSome then
          .error s!"PE reduce source port: DMA axis with extent=1 must omit {nm} ({toHex addr})"
        else pure 0
    let hStride ← checkDmaAxis sH regSrc1DmaRowStride "src1DmaRowStride"
    let cStride ← checkDmaAxis sC regSrc1DmaPlaneStride "src1DmaPlaneStride"
    let dStride ← checkDmaAxis sD regSrc1DmaDStride "src1DmaDStride"
    let nStride ← checkDmaAxis sN regSrc1DmaNStride "src1DmaNStride"
    let port : PeRedSrcPort := {
      target := .l2, base := base, nStride := nStride, cStride := cStride,
      hStride := hStride, dStride := dStride, isL2 := false
    }
    let ext := port.extent sN sC sH sD w
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .input then
        unsupported "PE reduce source port bound to a non-input surface"
      if base + ext > min s.span.toNat s.sect.size.toNat then
        .error s!"PE reduce source port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"
      pure { port with target := .inputSurf s.sect.addr s.span.toNat }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"PE reduce source port: scratch BAR slot {slot} != {barSlotScratch}"
      if base + ext > sc.size.toNat then
        .error s!"PE reduce source port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"
      pure { port with target := .scratch sc.size.toNat }
    | .kernel _ => unsupported "PE reduce source port bound to the kernel section"
    | .configZero => .error s!"PE reduce source port: BAR slot {slot} has zero base"
  else
    unsupported s!"PE reduce source port mode {mode}"

/-- 2D strided result port for a PE reduction task (`N × C × 1`) in L2 or DMA. -/
structure PeRedDstPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  cStride : Nat
  isL2 : Bool
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `(n, c)` in a PE reduction result port. -/
def PeRedDstPort.offset (p : PeRedDstPort) (n c : Nat) : Nat :=
  p.base + n * p.nStride + c * p.cStride

/-- Byte extent of a PE reduction result port over `sN × sC`. -/
def PeRedDstPort.extent (p : PeRedDstPort) (sN sC : Nat) : Nat :=
  if p.isL2 then alignUp (sN * sC * 16) 64
  else (sC - 1) * p.cStride + (sN - 1) * p.nStride + 64

/-- Exact inverse of `PeRedDstPort.offset` inside `sN × sC`. -/
def PeRedDstPort.coordOf (p : PeRedDstPort) (sN sC b : Nat) : Option (Nat × Nat) :=
  if b < p.base then none
  else if sN == 1 && sC == 1 then
    if b == p.base then some (0, 0) else none
  else if sN == 1 then
    let j := b - p.base
    let c := j / p.cStride
    let rem := j % p.cStride
    if c < sC && rem == 0 then some (0, c) else none
  else if sC == 1 then
    let j := b - p.base
    let n := j / p.nStride
    let rem := j % p.nStride
    if n < sN && rem == 0 then some (n, 0) else none
  else if p.cStride >= sN * p.nStride then
    let j := b - p.base
    let c := j / p.cStride
    let rem1 := j % p.cStride
    let n := rem1 / p.nStride
    let rem := rem1 % p.nStride
    if n < sN && c < sC && rem == 0 then some (n, c) else none
  else
    let j := b - p.base
    let n := j / p.nStride
    let rem1 := j % p.nStride
    let c := rem1 / p.cStride
    let rem := rem1 % p.cStride
    if n < sN && c < sC && rem == 0 then some (n, c) else none

/-- `true` iff byte `b` lies within a written line/row of a PE reduction result write. -/
def PeRedDstPort.inWrittenRow (p : PeRedDstPort) (sN sC b : Nat) : Bool :=
  if b < p.base then false
  else
    let lineW := if p.isL2 then 16 else 64
    if sN == 1 && sC == 1 then
      b < p.base + lineW
    else if sN == 1 then
      let j := b - p.base
      let c := j / p.cStride
      let rem := j % p.cStride
      c < sC && rem < lineW
    else if sC == 1 then
      let j := b - p.base
      let n := j / p.nStride
      let rem := j % p.nStride
      n < sN && rem < lineW
    else if p.isL2 then
      b < p.base + p.extent sN sC
    else if p.cStride >= sN * p.nStride then
      let j := b - p.base
      let c := j / p.cStride
      let rem1 := j % p.cStride
      let n := rem1 / p.nStride
      let rem := rem1 % p.nStride
      n < sN && c < sC && rem < 64
    else
      let j := b - p.base
      let n := j / p.nStride
      let rem1 := j % p.nStride
      let c := rem1 / p.cStride
      let rem := rem1 % p.cStride
      n < sN && c < sC && rem < 64

/-- Decode and bounds-check a PE reduction result port in either L2 or DMA mode. -/
def decodePeRedDstPort (info : HwxInfo) (ws : Array DecodedWrite)
    (sN sC : Nat) : Except String PeRedDstPort := do
  let cfgWord ← reg ws regResCfg "resCfg"
  let mode ← decodeFieldChecked resCfgMultiLayout cfgWord "mode"
  if (← decodeFieldChecked resCfgMultiLayout cfgWord "P") != 1 then
    unsupported "PE reduce result port P != 1"
  if mode == portModeL2 then
    let base := (← reg ws regResBase "resBase").toNat
    if base % 64 != 0 then
      .error s!"PE reduce result port: L2 base {base} not 64-byte aligned"
    if (ws.find? (·.byteAddr == regResRowStride)).isSome ||
       (ws.find? (·.byteAddr == regResRowBytesA)).isSome then
      .error "PE reduce result port: L2 mode must omit resRowStride and resRowBytesA"
    let cStride ←
      if sC > 1 then
        let sv := (← reg ws regResChanStride "resChanStride").toNat
        if sv != 16 then
          .error s!"PE reduce result port: L2 resChanStride {sv} != expected 16"
        else pure sv
      else
        if (ws.find? (·.byteAddr == regResChanStride)).isSome then
          .error "PE reduce result port: L2 mode with sC=1 must omit resChanStride"
        else pure 0
    let nStride ←
      if sN > 1 then
        let sv := (← reg ws regResRowBytesB "resRowBytesB").toNat
        if sv != sC * 16 then
          .error s!"PE reduce result port: L2 resRowBytesB {sv} != expected {sC * 16}"
        else pure sv
      else
        if (ws.find? (·.byteAddr == regResRowBytesB)).isSome then
          .error "PE reduce result port: L2 mode with sN=1 must omit resRowBytesB"
        else pure 0
    let port : PeRedDstPort := {
      target := .l2, base := base, nStride := nStride, cStride := cStride, isL2 := true
    }
    let ext := port.extent sN sC
    if base + ext > l2CapacityBytes then
      .error s!"PE reduce result port: L2 range [{base}, {base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure port
  else if mode == portModeDma then
    if (← decodeFieldChecked resCfgMultiLayout cfgWord "direct") != 1 then
      .error "PE reduce result port: DMA mode requires direct = 1 in resCfg"
    if (← reg ws regResFmt "resFmt") != resFmtWordP1 then
      unsupported "PE reduce result port DMA format"
    let some wLo := ws.find? (·.byteAddr == regResBaseLo) | .error "PE reduce result port: missing base low register"
    let some wHi := ws.find? (·.byteAddr == regResBaseHi) | .error "PE reduce result port: missing base high register"
    let some slot := wLo.barSlot | .error "PE reduce result port: base register carries no BAR slot"
    if wHi.barSlot != some slot then
      .error "PE reduce result port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"PE reduce result port: DMA base {base} not 64-byte aligned"
    if (ws.find? (·.byteAddr == regResDmaRowStride)).isSome then
      .error "PE reduce result port: DMA mode must omit resDmaRowStride"
    let cStride ←
      if sC > 1 then
        let sv := (← reg ws regResDmaPlaneStride "resDmaPlaneStride").toNat
        if sv < 64 || sv % 64 != 0 then
          .error s!"PE reduce result port: DMA resDmaPlaneStride ({sv}) must be >= 64 and 64-byte aligned"
        else pure sv
      else
        if (ws.find? (·.byteAddr == regResDmaPlaneStride)).isSome then
          .error "PE reduce result port: DMA mode with sC=1 must omit resDmaPlaneStride"
        else pure 0
    let nStride ←
      if sN > 1 then
        let sv := (← reg ws regResDmaNStride "resDmaNStride").toNat
        if sv < 64 || sv % 64 != 0 then
          .error s!"PE reduce result port: DMA resDmaNStride ({sv}) must be >= 64 and 64-byte aligned"
        else pure sv
      else
        if (ws.find? (·.byteAddr == regResDmaNStride)).isSome then
          .error "PE reduce result port: DMA mode with sN=1 must omit resDmaNStride"
        else pure 0
    if sC > 1 && sN > 1 && !(cStride >= sN * nStride || nStride >= sC * cStride) then
      .error s!"PE reduce result port: overlapping DMA output strides (cStride={cStride}, nStride={nStride}) for {sN}x{sC}"
    let port : PeRedDstPort := {
      target := .l2, base := base, nStride := nStride, cStride := cStride, isL2 := false
    }
    let ext := port.extent sN sC
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .output then
        unsupported "PE reduce result port bound to a non-output surface"
      if base + ext > min s.span.toNat s.sect.size.toNat then
        .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"
      pure { port with target := .outputSurf s.sect.addr s.span.toNat }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"PE reduce result port: scratch BAR slot {slot} != {barSlotScratch}"
      if base + ext > sc.size.toNat then
        .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"
      pure { port with target := .scratch sc.size.toNat }
    | .kernel _ => unsupported "PE reduce result port bound to the kernel section"
    | .configZero => .error s!"PE reduce result port: BAR slot {slot} has zero base"
  else
    unsupported s!"PE reduce result port mode {mode}"

/-- Write an `sN × sC` PE reduction result through `p` into `buf`, clearing non-coordinate
    padding cells inside written lines/rows to `none` and preserving cells outside. -/
def writePeRedDstRegion (buf : Surface UInt16) (p : PeRedDstPort) (sN sC ext : Nat)
    (val : Nat → Nat → Option UInt16) : Surface UInt16 :=
  Array.ofFn (n := max buf.size ((p.base + ext) / 2)) fun i =>
    match p.coordOf sN sC (2 * i.val) with
    | some (n, c) => val n c
    | none =>
      if p.inWrittenRow sN sC (2 * i.val) then none
      else buf.getD i.val none

/-- Write a PE reduction result region through `p` into its target buffer in `ProgState`. -/
def ProgState.writePeRedBuf (st : ProgState) (p : PeRedDstPort) (sN sC : Nat)
    (val : Nat → Nat → Option UInt16) : Except String ProgState :=
  let ext := p.extent sN sC
  match p.target with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, writePeRedDstRegion q.2 p sN sC ext val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := writePeRedDstRegion st.l2 p sN sC ext val }
  | .scratch _ => .ok { st with scratch := writePeRedDstRegion st.scratch p sN sC ext val }

/-- Decode and check `regPeTile` (`0x0044`) for a PE reduction task: requires `k ∈ 5..9`,
    `m = 0` (when `m > 0`, silicon packs `2^m` rows into the 11-bit PE tree), single-row
    tiling (`th = 1`) when `w > 2^k` (otherwise silicon accumulates strip-major inside each
    `th`-row tile), and `sC ≤ 384` whenever the reduction takes more than one pass per channel
    (`sH > 1 || sD > 1 || w > 2^k`, due to the 384-channel PE partial-sum SRAM limit). -/
def decodePeReduceTile (ws : Array DecodedWrite) (sC sH sD w th : Nat) : Except String Nat := do
  let wPeTile ← reg ws regPeTile "peTile"
  let k := (← decodeFieldChecked peTileLayout wPeTile "k").toNat
  let m := (← decodeFieldChecked peTileLayout wPeTile "m").toNat
  if k < 5 || k > 9 then
    .error s!"PE reduce: peTile k={k} out of range 5..9"
  if m != 0 then
    unsupported s!"PE reduce peTile m={m} != 0"
  let stripW := (1 : Nat) <<< k
  if w > stripW && th > 1 then
    unsupported s!"PE reduce multi-tile W={w} > 2^{k} with TH={th} > 1"
  if sC > 384 && (sH > 1 || sD > 1 || w > stripW) then
    unsupported s!"PE reduce multi-pass sC={sC} > 384 (sH={sH}, sD={sD}, W={w}, k={k})"
  pure k

/-- Decode optional L2 staging range for a PE reduce source port, verifying all 4 DMA staging
    stride registers (`regSrc1ChanStride`, `regSrc1RowStride`, `regSrc1RowBytesA`,
    `regSrc1RowBytesB`) against the hardware-required values for `(sC, sD, w, peK)`. -/
def decodePeRedSrcStage (ws : Array DecodedWrite) (sC sD w th peK : Nat) (tgt : MemTarget) :
    Except String (Option L2Range) :=
  match tgt with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws regSrc1Base "source port L2 staging base").toNat
    let chs := (← reg ws regSrc1ChanStride "source port L2 staging chan stride").toNat
    let row := (← reg ws regSrc1RowStride "source port L2 staging row stride").toNat
    let rowA := (← reg ws regSrc1RowBytesA "source port L2 staging rowBytesA").toNat
    let rowB := (← reg ws regSrc1RowBytesB "source port L2 staging rowBytesB").toNat
    let px := min (alignUp w 8) (max ((1 : Nat) <<< peK) 32)
    let expRow := 2 * px
    let expU := sC * sD * expRow
    let expD := if sD > 1 then sC * expRow else expU
    if chs != expRow then
      .error s!"PE reduce: src1ChanStride {chs} != expected {expRow}"
    if row != expU then
      .error s!"PE reduce: src1RowStride {row} != expected {expU}"
    if rowA != expD then
      .error s!"PE reduce: src1RowBytesA {rowA} != expected {expD}"
    if rowB != expU then
      .error s!"PE reduce: src1RowBytesB {rowB} != expected {expU}"
    let size := alignUp (th * expU) 64
    some <$> checkStageRange lo size "source port"

/-- Step an fp16 PE reduction task (`.peReduce`) on `ProgState`. -/
def stepPeReduce (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  if let some w := ws.find? (fun w => !peReduceRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the PE reduce register set"
  let (sN, sC, sH, sD, w) ← decodePeReduceDims ws
  if (← reg ws regTargetCfg "targetCfg") != 0 then
    unsupported "PE reduce targetCfg != 0"
  if (← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode") != peCommonReduceValue then
    unsupported "PE reduce peCommon mode != 0x50"
  let th ← decodeTh ws sH
  let peK ← decodePeReduceTile ws sC sH sD w th
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodePeReduceKind ws
  let src ← decodePeRedSrcPort info ws sN sC sH sD w
  let dst ← decodePeRedDstPort info ws sN sC
  if memTargetsAlias src.target dst.target then
    let sLo := src.base
    let sHi := sLo + src.extent sN sC sH sD w
    let dLo := dst.base
    let dHi := dLo + dst.extent sN sC
    if !(dHi <= sLo || sHi <= dLo) then
      .error s!"PE reduce task: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
  let srcStage? ← decodePeRedSrcStage ws sC sD w th peK src.target
  let dstStage? ← match dst.target with
    | .l2 => pure none
    | _ =>
      let lo := (← reg ws regResBase "result port L2 staging base").toNat
      some <$> checkStageRange lo 2048 "result port"
  let l2Accs : List L2Access :=
    (match src.target with
     | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
     | _ => []) ++
    (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
    (match dst.target with
     | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
     | _ => []) ++
    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
  checkIntraTaskL2 l2Accs
  let srcBuf ← st.readBuf src.target
  let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
  if !(List.range sN).all (fun n => (List.range sC).all fun c =>
       (List.range sH).all fun h => (List.range sD).all fun d =>
       (List.range w).all fun x => (readOpt n c h d x).isSome) then
    .error "input element read by the task holds no value"
  let st' ← st.writePeRedBuf dst sN sC fun n c =>
    let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
    some (evalPeReduceCell sH sD w kind readIn)
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-- Every register a weightless NE channel reduction task may write. -/
def neChannelReduceRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
  regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg,
  regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg,
  regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regSrc2Cfg,
  regResCfg, regResBase, regResChanStride, regResRowStride,
  regResRowBytesA, regResRowBytesB, regResDep,
  regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regNeOp, regNeScale, regCmpFlags, regNeActShiftEn, regKernelStage,
  regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- Weightless NE channel reduction operation kind (`sum` uses `scaleBits = 0x3c00`,
    `mean` uses `scaleBits = regNeScale`). -/
inductive NeChannelReduceKind where
  | max
  | min
  | sum (scaleBits : UInt16)
  deriving Repr, BEq, DecidableEq

/-- Decode `NeChannelReduceKind` from `regNeOp`, `regNeScale`, `regCmpFlags`, and `regNeActShiftEn`. -/
def decodeNeChannelReduceKind (ws : Array DecodedWrite) : Except String NeChannelReduceKind := do
  let neOpVal ← reg ws regNeOp "neOp"
  let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
  if neOpVal == nePoolMaxOpValue then
    match ws.find? (·.byteAddr == regCmpFlags) with
    | none => .error "NE channel reduce max requires cmpFlags (0x4100=0x4)"
    | some wc =>
      if wc.value != cmpFlagMaxValue then
        unsupported s!"NE channel reduce max cmpFlags {toHex wc.value.toNat} != 0x4"
      else if (ws.find? (·.byteAddr == regNeActShiftEn)).isSome then
        .error "NE channel reduce max must omit neActShiftEn (0x0050)"
      else if neScaleVal != fp16OneBits then
        unsupported s!"NE channel reduce max neScale {toHex neScaleVal.toNat} != 1.0"
      else pure .max
  else if neOpVal == nePoolMinOpValue then
    match ws.find? (·.byteAddr == regCmpFlags) with
    | none => .error "NE channel reduce min requires cmpFlags (0x4100=0xc)"
    | some wc =>
      if wc.value != cmpFlagMinValue then
        unsupported s!"NE channel reduce min cmpFlags {toHex wc.value.toNat} != 0xc"
      else if (ws.find? (·.byteAddr == regNeActShiftEn)).isSome then
        .error "NE channel reduce min must omit neActShiftEn (0x0050)"
      else if neScaleVal != fp16OneBits then
        unsupported s!"NE channel reduce min neScale {toHex neScaleVal.toNat} != 1.0"
      else pure .min
  else if neOpVal == nePoolSumOpValue then
    if (ws.find? (·.byteAddr == regCmpFlags)).isSome then
      .error "NE channel reduce sum/mean must omit cmpFlags (0x4100)"
    else
      let en ← decodeFieldChecked neActShiftEnLayout (← reg ws regNeActShiftEn "neActShiftEn") "enable"
      if en != 1 then
        unsupported "NE channel reduce sum/mean neActShiftEn enable != 1"
      else
        let scaleBits := neScaleVal.toUInt16
        if !neIsFiniteNorm scaleBits then
          unsupported s!"NE channel reduce neScale {toHex scaleBits.toNat} is not finite normalized fp16"
        else pure (.sum scaleBits)
  else
    unsupported s!"NE channel reduce neOp {toHex neOpVal.toNat}"

/-- Decode NE channel reduction dimensions `(Cin, H, W)` requiring `1 ≤ Cin ≤ 65535`, `H, W ≥ 1`,
    `Cout = 1`, `Hout = H`, `Wout = W`, and optional `BatchN = 1`. -/
def decodeNeChannelReduceDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat) := do
  let w := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let cin := (← reg ws regCin "Cin").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let cout := (← reg ws regCout "Cout").toNat
  if w == 0 || h == 0 || cin == 0 || cin > 65535 then
    .error s!"NE channel reduce: invalid dims (C={cin}, H={h}, W={w})"
  if cout != 1 then
    .error s!"NE channel reduce: Cout={cout} != 1"
  if wout != w || hout != h then
    .error s!"NE channel reduce: output spatial dims ({hout}x{wout}) != input ({h}x{w})"
  if let some b := ws.find? (·.byteAddr == regBatchN) then
    if b.value != 1 then unsupported s!"NE channel reduce batch N = {b.value}"
  pure (cin, h, w)

/-- Bit-exact fp16 weightless NE channel reduction pixel evaluator for `(oy, ox)`. -/
def evalNeChannelReducePixel (cin : Nat) (kind : NeChannelReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) (oy ox : Nat) : UInt16 :=
  match kind with
  | .max =>
    let best? : Option UInt16 :=
      (List.range cin).foldl (fun acc ch =>
        let v := neNorm (readIn ch oy ox)
        match acc with
        | none => some v
        | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
      ) none
    best?.getD 0x0000
  | .min =>
    let best? : Option UInt16 :=
      (List.range cin).foldl (fun acc ch =>
        let v := neNorm (readIn ch oy ox)
        match acc with
        | none => some v
        | some cur => some (if f16Ord v ≤ f16Ord cur then v else cur)
      ) none
    best?.getD 0x0000
  | .sum scaleBits =>
    let acc0 : MacAcc := { val := 0, posInf := false, negInf := false }
    let acc :=
      (List.range cin).foldl (fun accCh ch =>
        macAdd accCh (macProd (readIn ch oy ox) 0x3c00)
      ) acc0
    nePoolScaleMul (q15ToFp16 acc) scaleBits

/-- Step a weightless fp16 NE channel reduction task (`.neChannelReduce`) on `ProgState`. -/
def stepNeChannelReduce (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  if let some w := ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE channel reduce register set"
  let (cin, h, w) ← decodeNeChannelReduceDims ws
  if (← reg ws regTargetCfg "targetCfg") != targetCfgValue info.target then
    unsupported s!"NE channel reduce targetCfg != {toHex (targetCfgValue info.target).toNat}"
  let chanCount := (← decodeFieldChecked neChanReduceGroupsLayout (← reg ws regDwGroups "dwGroups") "chanCount").toNat
  if chanCount != cin then
    .error s!"NE channel reduce: dwGroups chanCount={chanCount} != Cin={cin}"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE channel reduce neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 3 then
    unsupported "NE channel reduce neTile ocg != 3"
  let th ← decodeTh ws h
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodeNeChannelReduceKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin h w "source port"
  let dst ← decodeResMemPort info ws 1 h w "result port"
  checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
  let srcStage? ← decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← decodeResStage ws true dst 1 w th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
  if !allCoords cin h w (fun ch y x => (readOpt ch y x).isSome) then
    .error "input element read by the task holds no value"
  let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
  let st' ← st.writeBuf dst.target dst.port 1 h w fun _ oy ox =>
    some (evalNeChannelReducePixel cin kind readIn oy ox)
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-! ### Generalized 4D NE View / Transpose (`.neView`, `D = 1`) & Dynamic Runtime-Kernel NE MatMul (`.neMatmul`) -/

/-- Spec-owned T-mode channel group code (`1, 2, 4, 8`) matching `Vane.Verify.vGroupCode`. -/
def neViewGroupCode (c : Nat) : Nat :=
  if c <= 16 then 1
  else if c <= 32 then 2
  else if c <= 64 then 4
  else 8

/-- Spec-owned log2 of T-mode channel group code (`0..3`) matching `Vane.Verify.vGroupCodeLog2`. -/
def neViewGroupCodeLog2 (c : Nat) : Nat :=
  if c <= 16 then 0
  else if c <= 32 then 1
  else if c <= 64 then 2
  else 3

/-- Spec-owned NE strip width `T = (128 << fat) >> shPref` matching `Vane.Verify.vStripW`. -/
def neStripW (fat shPref : Nat) : Nat :=
  (128 <<< fat) >>> shPref

/-- Spec-owned first shift index `i ∈ 0..5` where `(base >>> i) ∣ wd`, matching `Vane.Verify.vFirstDiv`. -/
def neFirstDiv (wd base : Nat) : Nat :=
  if (base >>> 0) > 0 && wd % (base >>> 0) == 0 then 0
  else if (base >>> 1) > 0 && wd % (base >>> 1) == 0 then 1
  else if (base >>> 2) > 0 && wd % (base >>> 2) == 0 then 2
  else if (base >>> 3) > 0 && wd % (base >>> 3) == 0 then 3
  else if (base >>> 4) > 0 && wd % (base >>> 4) == 0 then 4
  else if (base >>> 5) > 0 && wd % (base >>> 5) == 0 then 5
  else 6

/-- Spec-owned shift coverage helper matching `Vane.Verify.vCover`. -/
def neCover (wAligned stripW base : Nat) : Nat :=
  if stripW == 0 || wAligned == 0 then 6
  else if wAligned <= stripW then min 4 (neFirstDiv wAligned base)
  else
    let fullDiv := neFirstDiv stripW base
    let rem := wAligned % stripW
    let mx := if rem == 0 then fullDiv else max fullDiv (neFirstDiv rem base)
    min 4 mx

/-- Spec-owned minimum `shMax` coverage helper matching `Vane.Verify.vCoverMin`. -/
def neCoverMin (w stripW fat : Nat) : Nat :=
  let wuBase : Nat := (128 : Nat) <<< fat
  let c8 := neCover (alignUp w 8) stripW wuBase
  let c16 := neCover (alignUp w 16) stripW wuBase
  let c32 := neCover (alignUp w 32) stripW wuBase
  let c64 := neCover (alignUp w 64) stripW wuBase
  min (min c8 c16) (min c32 c64)

/-- Spec-owned direct-mode predicate matching `Vane.Verify.vIsDirect`. -/
def neIsDirect (target : Target) (fat shMax wout : Nat) : Bool :=
  target.profile.directThreshold fat shMax >= min 32 wout

/-- Spec-owned staged result channel stride matching `Vane.Verify.vDchs`. -/
def neDchs (wout stripW : Nat) : Nat :=
  2 * min (alignUp wout 8) (max stripW 32)

/-- Every register a weightless NE view/copy/transpose task (`.neView`) may write. -/
def neViewRegs : List Nat :=
  neActRegs ++ [
    regDin, regDout,
    regSrc1DmaDStride, regSrc1DmaNStride,
    regResDmaDStride, regResDmaNStride]

/-- Decode NE view dimensions `(batchN, c, h, w)` restricted to `D = 1`. -/
def decodeNeViewDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat × Nat) := do
  let w := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let c := (← reg ws regCin "Cin").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let cout := (← reg ws regCout "Cout").toNat
  let dIn ← match ws.find? (·.byteAddr == regDin) with
    | some wd => pure (← decodeFieldChecked (dim16Layout "Din") wd.value "val").toNat
    | none => pure 1
  let dOut ← match ws.find? (·.byteAddr == regDout) with
    | some wd => pure (← decodeFieldChecked (dim16Layout "Dout") wd.value "val").toNat
    | none => pure 1
  let batchN ← match ws.find? (·.byteAddr == regBatchN) with
    | some wn => pure (← decodeFieldChecked (dim16Layout "BatchN") wn.value "val").toNat
    | none => pure 1
  if dIn != 1 || dOut != 1 then
    unsupported s!"NE view D > 1 (Din={dIn}, Dout={dOut})"
  if w == 0 || h == 0 || c == 0 || batchN == 0 then
    .error s!"NE view: invalid dims (N={batchN}, C={c}, H={h}, W={w})"
  if wout != w || hout != h || cout != c then
    .error s!"NE view: output dims ({cout}x{hout}x{wout}) != input dims ({c}x{h}x{w})"
  pure (batchN, c, h, w)

/-- Decoded NE view control parameters `(transposeCW, f, ocg, fat, wu, shMin, shMax, stripW, tmin)`. -/
structure NeViewCtrl where
  transposeCW : Bool
  f : Nat
  ocg : Nat
  fat : Nat
  wu : Nat
  shMin : Nat
  shMax : Nat
  stripW : Nat
  tmin : Nat
  deriving Repr, BEq, DecidableEq

/-- Decode and validate NE view control registers (`targetCfg`, `neViewCommon`, `dwGroups`,
    `neTile`, `neOp`, `neScale`), mirroring `Vane.Verify.verifyNeViewTaskMulti` 1:1. -/
def decodeNeViewCtrl (target : Target) (ws : Array DecodedWrite) (c w : Nat) :
    Except String NeViewCtrl := do
  if (← reg ws regTargetCfg "targetCfg") != targetCfgValue target then
    .error s!"NE view: targetCfg != expected {toHex (targetCfgValue target).toNat}"
  let neCom ← reg ws regNeCommon "neCommon"
  let kind := (← decodeFieldChecked neViewCommonLayout neCom "kind").toNat
  let shPref := (← decodeFieldChecked neViewCommonLayout neCom "shPref").toNat
  let shMin := (← decodeFieldChecked neViewCommonLayout neCom "shMin").toNat
  let shMax := (← decodeFieldChecked neViewCommonLayout neCom "shMax").toNat
  let f := (← decodeFieldChecked neViewCommonLayout neCom "F").toNat
  let tOutBit := (← decodeFieldChecked neViewCommonLayout neCom "transposeOut").toNat
  let tWideBit := (← decodeFieldChecked neViewCommonLayout neCom "transposeWideGroup").toNat
  if kind != 0 then
    .error s!"NE view: neViewCommon kind={kind} != 0"
  if shPref > shMin || shMin > shMax || shMax > 4 then
    .error s!"NE view: invalid shifts shPref={shPref}, shMin={shMin}, shMax={shMax}"
  let transposeCW := tOutBit == 1
  let expCode := if transposeCW then neViewGroupCode c else 1
  let expOcg := if transposeCW then neViewGroupCodeLog2 c else 0
  let expWide : Nat := if transposeCW && expCode >= 2 then 1 else 0
  let gotCode := (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn").toNat
  if gotCode != expCode then
    .error s!"NE view: dwGroups groupCode={gotCode} != expected {expCode}"
  if tWideBit != expWide then
    .error s!"NE view: transposeWideGroup={tWideBit} != expected {expWide}"
  let neTile ← reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
  if ocg != expOcg then
    .error s!"NE view: neTile ocg={ocg} != expected {expOcg}"
  if fat > 1 || wu > 3 then
    .error s!"NE view: invalid neTile (WU={wu}, F={f}, fat={fat})"
  let stripW := neStripW fat shPref
  let tmin := neStripW fat shMin
  if stripW < 8 || stripW > 256 || tmin < 8 || tmin > 256 then
    .error s!"NE view: strip width T={stripW}, tmin={tmin} outside [8, 256]"
  if transposeCW then
    if f > 4 then
      .error s!"NE view: T-mode F={f} exceeds 4"
    let maxCov := (1 : Nat) <<< (f + ocg)
    if c > maxCov then
      .error s!"NE view: T-mode C={c} exceeds 2^(F+ocg)={maxCov}"
    let minShMax := neCoverMin w stripW fat
    if shMax < minShMax then
      .error s!"NE view: T-mode shMax={shMax} < coverMin={minShMax}"
  if (← reg ws regNeOp "neOp") != neOpViewCopy then
    .error "NE view: neOp != neOpViewCopy"
  if (← reg ws regNeScale "neScale") != neScaleOne then
    .error "NE view: neScale != neScaleOne"
  pure { transposeCW, f, ocg, fat, wu, shMin, shMax, stripW, tmin }

/-- Decode one 64B-aligned DMA view stride register, mirroring `verifyNeViewTaskMulti.checkViewStride`. -/
def decodeNeViewDmaStride (ws : Array DecodedWrite) (dim addr : Nat) (nm dirLbl : String) :
    Except String Nat :=
  match ws.find? (·.byteAddr == addr) with
  | some wr =>
    let sv := wr.value.toNat
    if sv % 64 != 0 then
      .error s!"NE view {dirLbl}: {nm} ({sv}) is not 64-byte aligned"
    else if dim > 1 && sv == 0 then
      .error s!"NE view {dirLbl}: {nm} must be > 0 for dim={dim} > 1"
    else pure sv
  | none =>
    if dim > 1 then
      .error s!"NE view {dirLbl}: missing required stride {nm} ({toHex addr}) for dim={dim} > 1"
    else pure 0

/-- 4D strided source port for an NE view task (`N × C × H × W`, `D = 1`) in L2 or DMA. -/
structure NeViewSrcPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  cStride : Nat
  hStride : Nat
  isL2 : Bool
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `(ni, ch, y, x)` in an NE view source port. -/
def NeViewSrcPort.offset (p : NeViewSrcPort) (ni ch y x : Nat) : Nat :=
  p.base + ni * p.nStride + ch * p.cStride + y * p.hStride + 2 * x

/-- 64-byte aligned byte extent of an NE view source port over `batchN × c × h × w`. -/
def NeViewSrcPort.extent (p : NeViewSrcPort) (batchN c h w : Nat) : Nat :=
  if p.isL2 then
    alignUp (h * p.hStride) 64
  else
    alignUp (2 * w + (h - 1) * p.hStride + (c - 1) * p.cStride + (batchN - 1) * p.nStride) 64

/-- View a `BatchN = 1` `NeViewSrcPort` as a 3D `MemRegion` (for plain copy interoperability). -/
def NeViewSrcPort.toMemRegion3D (p : NeViewSrcPort) (c h w : Nat) : MemRegion :=
  if p.isL2 then
    { target := .l2
      port := { layout := .hcw, base := p.base, chanStride := p.cStride, rowStride := p.hStride } }
  else
    let row := if h == 1 then alignUp (2 * w) 64 else p.hStride
    let plane := if c == 1 then h * row else p.cStride
    { target := p.target
      port := { layout := .chw, base := p.base, chanStride := plane, rowStride := row } }

/-- Decode and bounds-check an NE view source port (`src1`) in L2 or DMA mode. -/
def decodeNeViewSrcPort (info : HwxInfo) (ws : Array DecodedWrite)
    (batchN c h w : Nat) : Except String NeViewSrcPort := do
  let cfgLayout := portCfgMultiLayout "src1Cfg"
  let cfgWord ← reg ws regSrc1Cfg "src1Cfg"
  let mode ← decodeFieldChecked cfgLayout cfgWord "mode"
  if (← decodeFieldChecked cfgLayout cfgWord "P") != 1 then
    unsupported "NE view source port P != 1"
  if mode == portModeL2 then
    if batchN != 1 then
      .error "NE view source port: L2-resident src1 requires BatchN = 1"
    if (ws.find? (·.byteAddr == regSrc1RowBytesA)).isSome ||
       (ws.find? (·.byteAddr == regSrc1RowBytesB)).isSome then
      .error "NE view source port: L2-resident src1 must omit src1RowBytesA/B"
    let base := (← reg ws regSrc1Base "src1Base").toNat
    if base % 64 != 0 then
      .error s!"NE view source port: L2 base {base} not 64-byte aligned"
    let expChs := 2 * alignUp w 8
    let expRow := c * expChs
    let chs := (← reg ws regSrc1ChanStride "src1ChanStride").toNat
    let row := (← reg ws regSrc1RowStride "src1RowStride").toNat
    if chs != expChs then
      .error s!"NE view source port: L2 src1ChanStride {chs} != expected {expChs}"
    if row != expRow then
      .error s!"NE view source port: L2 src1RowStride {row} != expected {expRow}"
    let port : NeViewSrcPort := {
      target := .l2, base := base, nStride := 0, cStride := chs, hStride := row, isL2 := true
    }
    let ext := port.extent batchN c h w
    if base + ext > l2CapacityBytes then
      .error s!"NE view source port: L2 range [{base}, {base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure port
  else if mode == portModeDma then
    if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then
      unsupported "NE view source port DMA format"
    let some wLo := ws.find? (·.byteAddr == regSrc1BaseLo) | .error "NE view source port: missing base low register"
    let some wHi := ws.find? (·.byteAddr == regSrc1BaseHi) | .error "NE view source port: missing base high register"
    let some slot := wLo.barSlot | .error "NE view source port: base register carries no BAR slot"
    if wHi.barSlot != some slot then
      .error "NE view source port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"NE view source port: DMA base {base} not 64-byte aligned"
    let hStride ← decodeNeViewDmaStride ws h regSrc1DmaRowStride "src1DmaRowStride" "input DMA"
    let cStride ← decodeNeViewDmaStride ws c regSrc1DmaPlaneStride "src1DmaPlaneStride" "input DMA"
    let _ ← decodeNeViewDmaStride ws 1 regSrc1DmaDStride "src1DmaDStride" "input DMA"
    let nStride ← decodeNeViewDmaStride ws batchN regSrc1DmaNStride "src1DmaNStride" "input DMA"
    let rawInExt := 2 * w + (h - 1) * hStride + (c - 1) * cStride + (batchN - 1) * nStride
    let alignedInEnd := alignUp (base + rawInExt) 64
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .input then
        unsupported "NE view source port bound to a non-input surface"
      if alignedInEnd > min s.span.toNat s.sect.size.toNat then
        .error s!"NE view source port: out of bounds [{base}, {alignedInEnd}) exceeds surface '{s.shortName}'"
      pure { target := .inputSurf s.sect.addr s.span.toNat, base, nStride, cStride, hStride, isL2 := false }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"NE view source port: scratch BAR slot {slot} != {barSlotScratch}"
      if alignedInEnd > sc.size.toNat then
        .error s!"NE view source port: out of bounds [{base}, {alignedInEnd}) exceeds scratch size {sc.size}"
      pure { target := .scratch sc.size.toNat, base, nStride, cStride, hStride, isL2 := false }
    | .kernel _ => unsupported "NE view source port bound to the kernel section"
    | .configZero => .error s!"NE view source port: BAR slot {slot} has zero base"
  else
    unsupported s!"NE view source port mode {mode}"

/-- Enumeration of the 6 axis orderings `(inner, mid, outer)` of `(N, outC, H)` for
    injective non-overlapping 4D NE view writes. -/
inductive NeViewAxisOrder where
  | hcn  -- H inner, outC mid, N outer (standard NCHW)
  | chn  -- outC inner, H mid, N outer (NHCW / L2 HCW)
  | hnc  -- H inner, N mid, outC outer
  | nhc  -- N inner, H mid, outC outer
  | cnh  -- outC inner, N mid, H outer
  | nch  -- N inner, outC mid, H outer
  deriving Repr, BEq, DecidableEq

/-- Decidable non-overlap check for an ordered triple of axes `(inner, mid, outer)` with
    dimensions `(da, db, dc)` and strides `(sa, sb, sc)` above base row width `rowW`. -/
def neViewAxisOrderOk (rowW da sa db sb dc sc : Nat) : Bool :=
  let okA := da <= 1 || rowW <= sa
  let span1 := if da > 1 then da * sa else rowW
  let okB := db <= 1 || span1 <= sb
  let span2 := if db > 1 then db * sb else span1
  let okC := dc <= 1 || span2 <= sc
  okA && okB && okC

/-- Return the first valid non-overlapping axis ordering of `(N, outC, H)` for base row width `rowW`. -/
def neViewFindAxisOrder (rowW n nSt outC cSt h hSt : Nat) : Option NeViewAxisOrder :=
  if neViewAxisOrderOk rowW h hSt outC cSt n nSt then some .hcn
  else if neViewAxisOrderOk rowW outC cSt h hSt n nSt then some .chn
  else if neViewAxisOrderOk rowW h hSt n nSt outC cSt then some .hnc
  else if neViewAxisOrderOk rowW n nSt h hSt outC cSt then some .nhc
  else if neViewAxisOrderOk rowW outC cSt n nSt h hSt then some .cnh
  else if neViewAxisOrderOk rowW n nSt outC cSt h hSt then some .nch
  else none

/-- Decidable check that 4D NE view destination strides `(nSt, cSt, hSt)` are non-overlapping
    and injective across `(n, outC, h)` for base row width `rowW`. -/
def neViewDstInjective (rowW n nSt outC cSt h hSt : Nat) : Bool :=
  (neViewFindAxisOrder rowW n nSt outC cSt h hSt).isSome

/-- Decode one axis coordinate and remainder from byte offset `rem`. -/
def decodeAxis (d s rem : Nat) : Nat × Nat :=
  if d > 1 then (rem / s, rem % s) else (0, rem)

/-- Decode 3 ordered axes `(outer c, mid b, inner a)` plus intra-row byte offset `xb` from `j`. -/
def decode3Axes (da sa db sb dc sc j : Nat) : Nat × Nat × Nat × Nat :=
  let (vc, r1) := decodeAxis dc sc j
  let (vb, r2) := decodeAxis db sb r1
  let (va, xb) := decodeAxis da sa r2
  (vc, vb, va, xb)

/-- 4D strided result port for an NE view task (`N × outC × H × outW`, `D = 1`) in L2 or DMA. -/
structure NeViewDstPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  cStride : Nat
  hStride : Nat
  isL2 : Bool
  axisOrder : NeViewAxisOrder
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `(ni, oc, y, ox)` in an NE view result port. -/
def NeViewDstPort.offset (p : NeViewDstPort) (ni oc y ox : Nat) : Nat :=
  p.base + ni * p.nStride + oc * p.cStride + y * p.hStride + 2 * ox

/-- 64-byte aligned byte extent of an NE view result port over `batchN × outC × h × outW`. -/
def NeViewDstPort.extent (p : NeViewDstPort) (batchN outC h outW : Nat) : Nat :=
  if p.isL2 then
    alignUp (h * p.hStride) 64
  else
    alignUp (2 * outW + (h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride) 64

/-- View a `BatchN = 1`, plain-mode `NeViewDstPort` (L2 or `.hcn` DMA) as a 3D `MemRegion`. -/
def NeViewDstPort.toMemRegion3D (p : NeViewDstPort) (c h w : Nat) : MemRegion :=
  if p.isL2 then
    { target := .l2
      port := { layout := .hcw, base := p.base, chanStride := p.cStride, rowStride := p.hStride } }
  else
    let row := if h == 1 then alignUp (2 * w) 64 else p.hStride
    let plane := if c == 1 then h * row else p.cStride
    { target := p.target
      port := { layout := .chw, base := p.base, chanStride := plane, rowStride := row } }

/-- Ordered `(da, sa, db, sb, dc, sc)` tuple for `p.axisOrder` given `(batchN, outC, h)`. -/
def NeViewDstPort.orderedAxes (p : NeViewDstPort) (batchN outC h : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  match p.axisOrder with
  | .hcn => (h, p.hStride, outC, p.cStride, batchN, p.nStride)
  | .chn => (outC, p.cStride, h, p.hStride, batchN, p.nStride)
  | .hnc => (h, p.hStride, batchN, p.nStride, outC, p.cStride)
  | .nhc => (batchN, p.nStride, h, p.hStride, outC, p.cStride)
  | .cnh => (outC, p.cStride, batchN, p.nStride, h, p.hStride)
  | .nch => (batchN, p.nStride, outC, p.cStride, h, p.hStride)

/-- Map decoded `(vc, vb, va)` back to `(ni, oc, y)` according to `axisOrder`. -/
def NeViewAxisOrder.unpack : NeViewAxisOrder → Nat → Nat → Nat → Nat × Nat × Nat
  | .hcn, vc, vb, va => (vc, vb, va)
  | .chn, vc, vb, va => (vc, va, vb)
  | .hnc, vc, vb, va => (vb, vc, va)
  | .nhc, vc, vb, va => (va, vc, vb)
  | .cnh, vc, vb, va => (vb, va, vc)
  | .nch, vc, vb, va => (va, vb, vc)

/-- Exact inverse of `NeViewDstPort.offset` inside `batchN × outC × h × outW` when strides
    satisfy `neViewAxisOrderOk` for `p.axisOrder`. -/
def NeViewDstPort.coordOf (p : NeViewDstPort) (batchN outC h outW byteOff : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  if byteOff < p.base then none
  else
    let j := byteOff - p.base
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    let (vc, vb, va, xb) := decode3Axes da sa db sb dc sc j
    if vc < dc ∧ vb < db ∧ va < da ∧ xb % 2 = 0 ∧ xb / 2 < outW then
      let (ni, oc, y) := p.axisOrder.unpack vc vb va
      some (ni, oc, y, xb / 2)
    else none

/-- `true` iff byte `byteOff` lies within a written 64B-aligned DMA row (or L2 region) of
    an NE view write. -/
def NeViewDstPort.inWrittenRow (p : NeViewDstPort) (batchN outC h outW byteOff : Nat) : Bool :=
  if byteOff < p.base then false
  else if p.isL2 then
    byteOff < p.base + p.extent batchN outC h outW
  else
    let j := byteOff - p.base
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    let (vc, vb, va, xb) := decode3Axes da sa db sb dc sc j
    vc < dc && vb < db && va < da && xb < alignUp (2 * outW) 64

/-- Decode and bounds-check an NE view result port (`res`) in L2 or DMA mode, enforcing
    exact `ane_hx_dma_tile` kernel/actual bounds and injective non-overlapping strides. -/
def decodeNeViewDstPort (info : HwxInfo) (ws : Array DecodedWrite)
    (batchN c h w : Nat) (transposeCW : Bool) : Except String NeViewDstPort := do
  let cfgWord ← reg ws regResCfg "resCfg"
  let mode ← decodeFieldChecked resCfgMultiLayout cfgWord "mode"
  if (← decodeFieldChecked resCfgMultiLayout cfgWord "P") != 1 then
    unsupported "NE view result port P != 1"
  let (outW, outC) := if transposeCW then (c, w) else (w, c)
  if mode == portModeL2 then
    if transposeCW || batchN != 1 then
      .error "NE view result port: L2-resident res requires !transposeCW and BatchN = 1"
    if (ws.find? (·.byteAddr == regResRowBytesA)).isSome ||
       (ws.find? (·.byteAddr == regResRowBytesB)).isSome then
      .error "NE view result port: L2-resident res must omit resRowBytesA/B"
    let base := (← reg ws regResBase "resBase").toNat
    if base % 64 != 0 then
      .error s!"NE view result port: L2 base {base} not 64-byte aligned"
    let expChs := 2 * alignUp outW 8
    let expRow := outC * expChs
    let chs := (← reg ws regResChanStride "resChanStride").toNat
    let row := (← reg ws regResRowStride "resRowStride").toNat
    if chs != expChs then
      .error s!"NE view result port: L2 resChanStride {chs} != expected {expChs}"
    if row != expRow then
      .error s!"NE view result port: L2 resRowStride {row} != expected {expRow}"
    let port : NeViewDstPort := {
      target := .l2, base := base, nStride := 0, cStride := chs, hStride := row,
      isL2 := true, axisOrder := .chn
    }
    let ext := port.extent batchN outC h outW
    if base + ext > l2CapacityBytes then
      .error s!"NE view result port: L2 range [{base}, {base + ext}) exceeds L2 capacity {l2CapacityBytes}"
    pure port
  else if mode == portModeDma then
    if (← reg ws regResFmt "resFmt") != resFmtWordP1 then
      unsupported "NE view result port DMA format"
    let some wLo := ws.find? (·.byteAddr == regResBaseLo) | .error "NE view result port: missing base low register"
    let some wHi := ws.find? (·.byteAddr == regResBaseHi) | .error "NE view result port: missing base high register"
    let some slot := wLo.barSlot | .error "NE view result port: base register carries no BAR slot"
    if wHi.barSlot != some slot then
      .error "NE view result port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"NE view result port: DMA base {base} not 64-byte aligned"
    let hStride ← decodeNeViewDmaStride ws h regResDmaRowStride "resDmaRowStride" "output DMA"
    let cStride ← decodeNeViewDmaStride ws outC regResDmaPlaneStride "resDmaPlaneStride" "output DMA"
    let _ ← decodeNeViewDmaStride ws 1 regResDmaDStride "resDmaDStride" "output DMA"
    let nStride ← decodeNeViewDmaStride ws batchN regResDmaNStride "resDmaNStride" "output DMA"
    let rowW := alignUp (2 * outW) 64
    let some ord := neViewFindAxisOrder rowW batchN nStride outC cStride h hStride
      | .error s!"NE view result port: overlapping non-injective output strides (N={batchN}:{nStride}, C={outC}:{cStride}, H={h}:{hStride}, rowW={rowW})"
    let rawKernelOutExt := 2 * w + (h - 1) * hStride + (c - 1) * cStride + (batchN - 1) * nStride
    let alignedKernelOutEnd := alignUp (base + rawKernelOutExt) 64
    let rawActualOutExt := 2 * outW + (h - 1) * hStride + (outC - 1) * cStride + (batchN - 1) * nStride
    let alignedActualOutEnd := alignUp (base + rawActualOutExt) 64
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .output then
        unsupported "NE view result port bound to a non-output surface"
      let cap := min s.span.toNat s.sect.size.toNat
      if alignedKernelOutEnd > cap then
        .error s!"NE view result port: kernel DMA bound [{base}, {alignedKernelOutEnd}) exceeds surface '{s.shortName}'"
      if alignedActualOutEnd > cap then
        .error s!"NE view result port: actual write bound [{base}, {alignedActualOutEnd}) exceeds surface '{s.shortName}'"
      pure { target := .outputSurf s.sect.addr s.span.toNat, base, nStride, cStride, hStride,
             isL2 := false, axisOrder := ord }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"NE view result port: scratch BAR slot {slot} != {barSlotScratch}"
      let cap := sc.size.toNat
      if alignedKernelOutEnd > cap then
        .error s!"NE view result port: kernel DMA bound [{base}, {alignedKernelOutEnd}) exceeds scratch size {cap}"
      if alignedActualOutEnd > cap then
        .error s!"NE view result port: actual write bound [{base}, {alignedActualOutEnd}) exceeds scratch size {cap}"
      pure { target := .scratch sc.size.toNat, base, nStride, cStride, hStride,
             isL2 := false, axisOrder := ord }
    | .kernel _ => unsupported "NE view result port bound to the kernel section"
    | .configZero => .error s!"NE view result port: BAR slot {slot} has zero base"
  else
    unsupported s!"NE view result port mode {mode}"

/-- Write a 4D `batchN × outC × h × outW` NE view result through `p` into `buf`. -/
def writeNeViewDstRegion (buf : Surface UInt16) (p : NeViewDstPort) (batchN outC h outW ext : Nat)
    (val : Nat → Nat → Nat → Nat → Option UInt16) : Surface UInt16 :=
  Array.ofFn (n := max buf.size ((p.base + ext) / 2)) fun i =>
    match p.coordOf batchN outC h outW (2 * i.val) with
    | some (ni, oc, y, ox) => val ni oc y ox
    | none =>
      if p.inWrittenRow batchN outC h outW (2 * i.val) then none
      else buf.getD i.val none

/-- Write an NE view result region through `p` into its target buffer in `ProgState`. -/
def ProgState.writeNeViewBuf (st : ProgState) (p : NeViewDstPort) (batchN outC h outW : Nat)
    (val : Nat → Nat → Nat → Nat → Option UInt16) : Except String ProgState :=
  let ext := p.extent batchN outC h outW
  match p.target with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, writeNeViewDstRegion q.2 p batchN outC h outW ext val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := writeNeViewDstRegion st.l2 p batchN outC h outW ext val }
  | .scratch _ => .ok { st with scratch := writeNeViewDstRegion st.scratch p batchN outC h outW ext val }

/-- Reject same-target overlap between NE view source and result byte ranges. -/
def checkNeViewSrcDstDisjoint (src : NeViewSrcPort) (batchN c h w : Nat)
    (dst : NeViewDstPort) (outC outW : Nat) : Except String Unit :=
  if memTargetsAlias src.target dst.target then
    let sLo := src.base
    let sHi := sLo + src.extent batchN c h w
    let dLo := dst.base
    let dHi := dLo + dst.extent batchN outC h outW
    if dHi <= sLo || sHi <= dLo then .ok ()
    else .error s!"NE view task: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
  else .ok ()

/-- Decode and verify the L2 staging range for a DMA NE view source port (`none` if L2-resident),
    mirroring `Vane.Verify.verifyNeViewTaskMulti` 1:1. -/
def decodeNeViewSrcStage (ws : Array DecodedWrite) (src : NeViewSrcPort)
    (c w th : Nat) (ctrl : NeViewCtrl) : Except String (Option L2Range) :=
  match src.target with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws regSrc1Base "NE view source L2 staging base").toNat
    let chs := (← reg ws regSrc1ChanStride "NE view src1ChanStride").toNat
    let row := (← reg ws regSrc1RowStride "NE view src1RowStride").toNat
    let rowA := (← reg ws regSrc1RowBytesA "NE view src1RowBytesA").toNat
    let rowB := (← reg ws regSrc1RowBytesB "NE view src1RowBytesB").toNat
    let effT := if ctrl.transposeCW then ctrl.tmin else ctrl.stripW
    let expChs := 2 * min (alignUp w 8) (max effT 32)
    if chs != expChs then
      .error s!"NE view: src1ChanStride {chs} != expected {expChs}"
    let expU := c * expChs
    if row < expU || (row - expU) % 16 != 0 then
      .error s!"NE view: src1RowStride {row} incompatible with C*chs={expU} + 16*srcSkew"
    if rowA != expU || rowB != expU then
      .error s!"NE view: src1RowBytesA/B ({rowA}, {rowB}) != {expU}"
    some <$> checkStageRange lo (th * row) "NE view source port"

/-- Decode and verify the L2 staging range for a DMA NE view result port (`none` if L2-resident),
    mirroring `Vane.Verify.verifyNeViewTaskMulti` 1:1. -/
def decodeNeViewDstStage (target : Target) (ws : Array DecodedWrite) (dst : NeViewDstPort)
    (c w th : Nat) (ctrl : NeViewCtrl) : Except String (Option L2Range) :=
  match dst.target with
  | .l2 => pure none
  | _ => do
    let cfgWord ← reg ws regResCfg "resCfg"
    let direct := (← decodeFieldChecked resCfgMultiLayout cfgWord "direct") == 1
    let expDirect :=
      if ctrl.transposeCW then
        !(9 <= c && c <= 16 && ctrl.shMin == 0 && w < 32)
      else
        neIsDirect target ctrl.fat ctrl.shMax w
    if direct != expDirect then
      .error s!"NE view: resCfg direct={direct} != expected {expDirect}"
    let lo := (← reg ws regResBase "NE view result L2 staging base").toNat
    if direct then
      let size := neDirectResBytes ctrl.f ctrl.fat ctrl.wu ctrl.ocg
      some <$> checkStageRange lo size "NE view result port"
    else
      let (rw, rch) := if ctrl.transposeCW then (c, w) else (w, c)
      let expResChs := 2 * min (alignUp rw 8) (max ctrl.stripW 32)
      let chs := (← reg ws regResChanStride "NE view resChanStride").toNat
      let row := (← reg ws regResRowStride "NE view resRowStride").toNat
      let rowA := (← reg ws regResRowBytesA "NE view resRowBytesA").toNat
      let rowB := (← reg ws regResRowBytesB "NE view resRowBytesB").toNat
      if chs != expResChs then
        .error s!"NE view: staged resChanStride {chs} != expected {expResChs}"
      let expResRowBytes := rch * expResChs
      if row < expResRowBytes || (row - expResRowBytes) % 16 != 0 then
        .error s!"NE view: staged resRowStride {row} incompatible with rch*resChs={expResRowBytes} + 16*resSkew"
      if rowA != expResRowBytes || rowB != expResRowBytes then
        .error s!"NE view: staged resRowBytesA/B ({rowA}, {rowB}) != {expResRowBytes}"
      some <$> checkStageRange lo (th * row) "NE view result port"

/-- Collect intra-task L2 accesses for an NE view task. -/
def neViewL2Accesses (src : NeViewSrcPort) (dst : NeViewDstPort)
    (batchN c h w outC outW : Nat) (srcStage? dstStage? : Option L2Range) : List L2Access :=
  (match src.target with
   | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent batchN c h w }, isWrite := false }]
   | _ => []) ++
  (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (match dst.target with
   | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent batchN outC h outW }, isWrite := true }]
   | _ => []) ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Step a generalized 4D weightless NE view/copy/transpose task (`.neView`, `D = 1`) on `ProgState`. -/
def stepNeView (info : HwxInfo) (ws : Array DecodedWrite) (st : ProgState) :
    Except String ProgState := do
  if let some w := ws.find? (fun w => !neViewRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE view register set"
  let (batchN, c, h, w) ← decodeNeViewDims ws
  let th ← decodeTh ws h
  let ctrl ← decodeNeViewCtrl info.target ws c w
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
  let src ← decodeNeViewSrcPort info ws batchN c h w
  let dst ← decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
  checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
  let srcStage? ← decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← decodeNeViewDstStage info.target ws dst c w th ctrl
  checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
  let srcBuf ← st.readBuf src.target
  let readOpt (ni ch y x : Nat) : Option UInt16 := srcBuf.getD (src.offset ni ch y x / 2) none
  if !(List.range batchN).all (fun ni => (List.range c).all fun ch =>
       (List.range h).all fun y => (List.range w).all fun x => (readOpt ni ch y x).isSome) then
    .error "input element read by the task holds no value"
  let st' ← st.writeNeViewBuf dst batchN outC h outW fun ni oc y ox =>
    let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
    (readOpt ni ic y ix).map neNorm
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-- Every register a dynamic runtime-kernel NE MatMul task (`.neMatmul`) may write. -/
def neMatmulRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN,
  regConvCfg, regTH, regNeCommon, regNeTile, regTargetCfg,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1DmaNStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi,
  regResDmaRowStride, regResDmaPlaneStride, regResDmaNStride, regResFmt,
  regNeCfg, regNeOp, regNeScale,
  regKernelStage, regKernelBaseLo, regKernelBaseHi, regKernelBatchStride, regKernelRoundStride,
  regOut0, regOut1, regOut2, regOut3, regOut4, regOut5] ++ neConvChunkRegs

/-- Decode NE MatMul dimensions `(b, m, k, n)` requiring `Hin = Hout = TH = 1`, `1 ≤ M ≤ 16`,
    `B, K, N ≥ 1`, and `Win = Wout = N`. -/
def decodeNeMatmulDims (ws : Array DecodedWrite) :
    Except String (Nat × Nat × Nat × Nat) := do
  let n := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let hin := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let k := (← reg ws regCin "Cin").toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let m := (← reg ws regCout "Cout").toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← reg ws regTH "TH") "val").toNat
  let b ← match ws.find? (·.byteAddr == regBatchN) with
    | some wB => pure (← decodeFieldChecked (dim16Layout "BatchN") wB.value "val").toNat
    | none => pure 1
  if hin != 1 || hout != 1 then
    .error s!"neMatmul: requires Hin=1 and Hout=1 (got {hin}, {hout})"
  if n == 0 || wout != n then
    .error s!"neMatmul: requires Win == Wout >= 1 (got {n}, {wout})"
  if k == 0 || m == 0 || b == 0 then
    .error s!"neMatmul: requires B, M, K >= 1 (got B={b}, M={m}, K={k})"
  if m > 16 then
    .error s!"neMatmul: M={m} exceeds 16 chunk slots"
  if th != 1 then
    .error s!"neMatmul: requires TH=1 (got {th})"
  pure (b, m, k, n)

/-- Decoded NE MatMul control parameters `(f, fat, wu, shMax, stripW, scaleBits)`. -/
structure NeMatmulCtrl where
  f : Nat
  fat : Nat
  wu : Nat
  shMax : Nat
  stripW : Nat
  scaleBits : UInt16
  deriving Repr, BEq, DecidableEq

/-- Decode and validate NE MatMul control registers (`convCfg`, `targetCfg`, `neMatmulCommon`,
    `neTile`, `neCfg`, `neOp`, `neScale`, `kernelStage`), mirroring `verifyNeMatmulTaskMulti` 1:1. -/
def decodeNeMatmulCtrl (target : Target) (ws : Array DecodedWrite)
    (taskId : Nat) (isLast : Bool) (b m n : Nat) : Except String NeMatmulCtrl := do
  let wConvCfg ← reg ws regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wConvCfg "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wConvCfg "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wConvCfg "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wConvCfg "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wConvCfg "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wConvCfg "pt").toNat
  let hx := (← decodeFieldChecked convCfgLayout wConvCfg "hx").toNat
  let vy := (← decodeFieldChecked convCfgLayout wConvCfg "vy").toNat
  if kw != 1 || kh != 1 || sx != 1 || sy != 1 || pl != 0 || pt != 0 || hx != 1 || vy != 1 then
    .error "neMatmul: convCfg must encode 1x1 stride-1 pad-0 dil-1"
  if (← reg ws regTargetCfg "targetCfg") != targetCfgValue target then
    .error s!"neMatmul: targetCfg != expected {toHex (targetCfgValue target).toNat}"
  let isDyn : Bool := m * b > 1
  let neCom ← reg ws regNeCommon "neCommon"
  let lo2 := (← decodeFieldChecked neMatmulCommonLayout neCom "lo2").toNat
  let shPref := (← decodeFieldChecked neMatmulCommonLayout neCom "shPref").toNat
  let shMin := (← decodeFieldChecked neMatmulCommonLayout neCom "shMin").toNat
  let shMax := (← decodeFieldChecked neMatmulCommonLayout neCom "shMax").toNat
  let f := (← decodeFieldChecked neMatmulCommonLayout neCom "F").toNat
  let dynBit := (← decodeFieldChecked neMatmulCommonLayout neCom "dynKern").toNat
  let expLo2 := if alignUp n 8 <= 64 then 1 else 0
  if lo2 != expLo2 then
    .error s!"neMatmul: common lo2={lo2} != expected {expLo2}"
  let expDyn := if isDyn then 1 else 0
  if dynBit != expDyn then
    .error s!"neMatmul: common dynKern={dynBit} != expected {expDyn}"
  if shMin != shPref || shPref > shMax || shMax > 1 then
    .error s!"neMatmul: invalid shifts (shPref={shPref}, shMin={shMin}, shMax={shMax})"
  let neTile ← reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
  if ocg != 0 || fat != 0 || wu != 0 then
    .error s!"neMatmul: requires ocg=0, fat=0, WU=0 (got {ocg}, {fat}, {wu})"
  if f > 4 || ((1 : Nat) <<< f) < m || (f > 0 && ((1 : Nat) <<< (f - 1)) >= m) then
    .error s!"neMatmul: invalid F={f} for M={m}"
  let stripW := neStripW 0 shPref
  if stripW < 8 || stripW > 256 then
    .error s!"neMatmul: stripW={stripW} outside [8, 256]"
  if shMax < neCoverMin n stripW 0 then
    .error s!"neMatmul: shMax={shMax} < coverMin"
  let neCfgDyn ← decodeFieldChecked (neMatmulCfgLayout target) (← reg ws regNeCfg "neCfg") "dynKern"
  if neCfgDyn != 1 then
    .error "neMatmul: neCfg must set dynKern=1"
  if (← reg ws regNeOp "neOp") != neOpMatmul then
    .error "neMatmul: neOp != neOpMatmul"
  let scaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
  if (scaleVal &&& 0x7c00) == 0x7c00 then
    .error s!"neMatmul: neScale {toHex scaleVal.toNat} must be finite fp16"
  let ksWord ← reg ws regKernelStage "kernelStage"
  let ksSparse ← decodeFieldChecked kernelStageDynLayout ksWord "sparse"
  let ksEn ← decodeFieldChecked kernelStageDynLayout ksWord "kernEn"
  let ksLast ← decodeFieldChecked kernelStageDynLayout ksWord "isLast"
  let ksCfg ← decodeFieldChecked kernelStageDynLayout ksWord "kernCfg"
  let ksH17Dyn ← decodeFieldChecked kernelStageDynLayout ksWord "h17Dyn"
  let ksStage ← decodeFieldChecked kernelStageDynLayout ksWord "stage"
  if ksSparse != 0 || ksEn != 1 || ksCfg != 1 then
    .error "neMatmul: invalid kernelStage control bits"
  if ksLast != (if isLast then 1 else 0) then
    .error "neMatmul: kernelStage isLast mismatch"
  if taskId + 1 > 255 || ksStage.toNat != taskId + 1 then
    .error s!"neMatmul: kernelStage stage={ksStage} != expected {taskId + 1}"
  let expH17Dyn : UInt32 := if target.profile.dynKernelStageBit && isDyn then 1 else 0
  if ksH17Dyn != expH17Dyn then
    .error s!"neMatmul: kernelStage h17Dyn={ksH17Dyn} != expected {expH17Dyn}"
  pure { f, fat, wu, shMax, stripW, scaleBits := scaleVal.toUInt16 }

/-- Runtime dynamic-kernel port `A` (`[B, M, K]`) for an NE MatMul task (input surface or scratch). -/
structure NeMatmulKernPort where
  target : MemTarget
  base : Nat
  batchStride : Nat
  chunkSize : Nat
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `A[bi, mi, ki]` in a dynamic-kernel NE MatMul port. -/
def NeMatmulKernPort.offset (p : NeMatmulKernPort) (bi mi ki : Nat) : Nat :=
  p.base + bi * p.batchStride + mi * p.chunkSize + 2 * ki

/-- Total byte span of `A[0..b-1, 0..m-1, 0..k-1]` in a dynamic-kernel NE MatMul port. -/
def NeMatmulKernPort.extent (p : NeMatmulKernPort) (b m : Nat) : Nat :=
  (b - 1) * p.batchStride + m * p.chunkSize

/-- Validate chunk slot table `s .. 15` for dynamic runtime-kernel NE MatMul. -/
def checkNeMatmulChunkSlots (ws : Array DecodedWrite) (taskId : Nat) (isLast : Bool)
    (m chunkSize : Nat) (produced : Bool) (s : Nat) : Except String Unit :=
  if s >= 16 then .ok ()
  else do
    let slotW? := ws.find? (·.byteAddr == regChunkSlot s)
    let offW? := ws.find? (·.byteAddr == regChunkOffset s)
    let sizeW? := ws.find? (·.byteAddr == regChunkSize s)
    if s < m then
      let some sw := slotW? | .error s!"neMatmul: missing active chunk slot {s}"
      let some ow := offW? | .error s!"neMatmul: missing chunkOffset[{s}]"
      let some szw := sizeW? | .error s!"neMatmul: missing chunkSize[{s}]"
      let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
      let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
      let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
      let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
      let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
      if en != 1 || slotTask.toNat != taskId then
        .error s!"neMatmul: invalid active chunk slot {s} enable/task"
      if !produced then
        if on20 != 1 || prodBit != 0 || keepLiveBit != 0 ||
           sw.barSlot != some barSlotConfigZero || sw.recordLen != 1 then
          .error s!"neMatmul: invalid external-input chunk slot {s}"
      else
        if on20 != 0 || prodBit != 1 || (keepLiveBit == 1 && isLast) || sw.barSlot.isSome then
          .error s!"neMatmul: invalid scratch-produced chunk slot {s}"
      if ow.value.toNat != s * chunkSize then
        .error s!"neMatmul: chunkOffset[{s}]={ow.value} != expected {s * chunkSize}"
      if szw.value.toNat != chunkSize then
        .error s!"neMatmul: chunkSize[{s}]={szw.value} != expected {chunkSize}"
    else
      if offW?.isSome || sizeW?.isSome then
        .error s!"neMatmul: inactive chunk slot {s} must omit offset/size"
      match slotW? with
      | none =>
        if taskId != 0 then
          .error s!"neMatmul: taskId > 0 must explicitly disable unused chunk slot {s}"
      | some sw =>
        if sw.barSlot.isSome then
          .error s!"neMatmul: disabled chunk slot {s} must be plain write"
        let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
        let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
        let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
        let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
        let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
        if en != 0 || on20 != 1 || prodBit != 0 || keepLiveBit != 0 || slotTask.toNat != taskId then
          .error s!"neMatmul: disabled chunk slot {s} invalid encoding"
    checkNeMatmulChunkSlots ws taskId isLast m chunkSize produced (s + 1)
termination_by 16 - s

/-- Decode and bounds-check the runtime dynamic-kernel port `A` (`[B, M, K]`) for `.neMatmul`. -/
def decodeNeMatmulKernPort (info : HwxInfo) (ws : Array DecodedWrite)
    (taskId : Nat) (isLast : Bool) (b m k : Nat) : Except String NeMatmulKernPort := do
  let some wLo := ws.find? (·.byteAddr == regKernelBaseLo) | .error "neMatmul: missing kernelBaseLo"
  let some wHi := ws.find? (·.byteAddr == regKernelBaseHi) | .error "neMatmul: missing kernelBaseHi"
  let some kSlot := wLo.barSlot | .error "neMatmul: kernelBaseLo carries no BAR slot"
  if wHi.barSlot != some kSlot then
    .error "neMatmul: kernelBaseLo/Hi BAR slot mismatch"
  let kOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if kOff % 64 != 0 then
    .error s!"neMatmul: kernelBaseLo offset {kOff} not 64-byte aligned"
  let (produced, kTgt, kCap) ← match ← resolveBarTarget info kSlot with
    | .surface s =>
      if s.direction != .input then
        unsupported "neMatmul kernelBase bound to a non-input surface"
      pure (false, MemTarget.inputSurf s.sect.addr s.span.toNat, min s.span.toNat s.sect.size.toNat)
    | .scratch sc =>
      if kSlot != barSlotScratch then
        .error s!"neMatmul: scratch kernelBase BAR slot {kSlot} != {barSlotScratch}"
      pure (true, MemTarget.scratch sc.size.toNat, sc.size.toNat)
    | .kernel _ => unsupported "neMatmul kernelBase cannot reference static __KERN_0"
    | .configZero => .error s!"neMatmul: kernelBase BAR slot {kSlot} has zero base"
  let chunkSize := alignUp (2 * k) 64
  if chunkSize == 0 || chunkSize > 0x10000 then
    .error s!"neMatmul: chunkSize={chunkSize} exceeds 64 KiB"
  let kBatchSt ←
    if b > 1 then
      let bs := (← reg ws regKernelBatchStride "kernelBatchStride").toNat
      if bs < m * chunkSize || bs % chunkSize != 0 then
        .error s!"neMatmul: kernelBatchStride={bs} invalid for M={m}, chunkSize={chunkSize}"
      pure bs
    else
      if (ws.find? (·.byteAddr == regKernelBatchStride)).isSome then
        .error "neMatmul: B=1 must omit kernelBatchStride"
      pure (m * chunkSize)
  if m * b > 1 then
    let rs := (← reg ws regKernelRoundStride "kernelRoundStride").toNat
    let expRs := (if m > 1 then m else b) * chunkSize
    if rs != expRs then
      .error s!"neMatmul: kernelRoundStride={rs} != expected {expRs}"
  else
    if (ws.find? (·.byteAddr == regKernelRoundStride)).isSome then
      .error "neMatmul: M*B=1 must omit kernelRoundStride"
  checkNeMatmulChunkSlots ws taskId isLast m chunkSize produced 0
  let kEnd := kOff + (b - 1) * kBatchSt + m * chunkSize
  if kEnd > kCap then
    .error s!"neMatmul: kernel range [{kOff}, {kEnd}) exceeds capacity {kCap}"
  pure { target := kTgt, base := kOff, batchStride := kBatchSt, chunkSize := chunkSize }

/-- Source 1 port `B` (`[B, K, N]`) for an NE MatMul task in L2 or DMA. -/
structure NeMatmulSrcPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  kStride : Nat
  isL2 : Bool
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `B[bi, ki, ni]` in an NE MatMul source port. -/
def NeMatmulSrcPort.offset (p : NeMatmulSrcPort) (bi ki ni : Nat) : Nat :=
  p.base + bi * p.nStride + ki * p.kStride + 2 * ni

/-- Byte extent of `B[0..b-1, 0..k-1, 0..n-1]` in an NE MatMul source port. -/
def NeMatmulSrcPort.extent (p : NeMatmulSrcPort) (b k n : Nat) : Nat :=
  if p.isL2 then
    alignUp (b * (k * (2 * alignUp n 8))) 64
  else
    (b - 1) * p.nStride + (k - 1) * p.kStride + alignUp (2 * n) 64

/-- Decode and bounds-check the activation source port `B` (`[B, K, N]`) for `.neMatmul`. -/
def decodeNeMatmulSrcPort (info : HwxInfo) (ws : Array DecodedWrite)
    (b k n : Nat) : Except String NeMatmulSrcPort := do
  let cfgLayout := portCfgMultiLayout "src1Cfg"
  let cfgWord ← reg ws regSrc1Cfg "src1Cfg"
  let mode ← decodeFieldChecked cfgLayout cfgWord "mode"
  if (← decodeFieldChecked cfgLayout cfgWord "P") != 1 then
    unsupported "neMatmul source port P != 1"
  if mode == portModeL2 then
    if b > 1 then
      unsupported "L2-resident multi-batch (B > 1) neMatmul is not supported"
    let base := (← reg ws regSrc1Base "src1Base").toNat
    if base % 64 != 0 then
      .error s!"neMatmul source port: L2 base {base} not 64-byte aligned"
    let expChs := 2 * alignUp n 8
    let expBatch := k * expChs
    let l2Bytes := alignUp (b * expBatch) 64
    match ws.find? (·.byteAddr == regSrc1ChanStride) with
    | some wChs =>
      if wChs.value.toNat != expChs then
        .error s!"neMatmul source port: L2 src1ChanStride {wChs.value} != expected {expChs}"
    | none =>
      if k > 1 then
        .error s!"neMatmul source port: L2 missing src1ChanStride for K={k} > 1"
    if let some wRow := ws.find? (·.byteAddr == regSrc1RowStride) then
      if wRow.value.toNat != expBatch then
        .error s!"neMatmul source port: L2 src1RowStride {wRow.value} != expected {expBatch}"
    if (ws.find? (·.byteAddr == regSrc1RowBytesA)).isSome then
      .error "neMatmul source port: L2 src1 must omit src1RowBytesA"
    if (ws.find? (·.byteAddr == regSrc1RowBytesB)).isSome then
      .error "neMatmul source port: L2 src1 B=1 must omit src1RowBytesB"
    if base + l2Bytes > l2CapacityBytes then
      .error s!"neMatmul source port: L2 range [{base}, {base + l2Bytes}) exceeds L2 capacity {l2CapacityBytes}"
    pure { target := .l2, base, nStride := expBatch, kStride := expChs, isL2 := true }
  else if mode == portModeDma then
    if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then
      unsupported "neMatmul source port DMA format"
    let some wLo := ws.find? (·.byteAddr == regSrc1BaseLo) | .error "neMatmul source port: missing base low"
    let some wHi := ws.find? (·.byteAddr == regSrc1BaseHi) | .error "neMatmul source port: missing base high"
    let some slot := wLo.barSlot | .error "neMatmul source port: missing BAR slot"
    if wHi.barSlot != some slot then
      .error "neMatmul source port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"neMatmul source port: DMA base {base} not 64-byte aligned"
    let rowBN := alignUp (2 * n) 64
    if let some wr := ws.find? (·.byteAddr == regSrc1DmaRowStride) then
      if wr.value.toNat < 2 * n || wr.value.toNat % 64 != 0 then
        .error s!"neMatmul source port: invalid src1DmaRowStride {wr.value}"
    let inPlaneSt ← match ws.find? (·.byteAddr == regSrc1DmaPlaneStride) with
      | some wp =>
        let ps := wp.value.toNat
        if ps < rowBN || ps % 64 != 0 then
          .error s!"neMatmul source port: invalid src1DmaPlaneStride {ps}"
        else pure ps
      | none =>
        if k > 1 then .error s!"neMatmul source port: missing src1DmaPlaneStride for K={k} > 1"
        else pure rowBN
    let inNSt ← match ws.find? (·.byteAddr == regSrc1DmaNStride) with
      | some wn =>
        let ns := wn.value.toNat
        if ns < k * inPlaneSt || ns % 64 != 0 then
          .error s!"neMatmul source port: invalid src1DmaNStride {ns}"
        else pure ns
      | none =>
        if b > 1 then .error s!"neMatmul source port: missing src1DmaNStride for B={b} > 1"
        else pure (k * inPlaneSt)
    let inExt := (b - 1) * inNSt + (k - 1) * inPlaneSt + rowBN
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .input then
        unsupported "neMatmul source port bound to a non-input surface"
      if s.height.toNat != 1 || s.width.toNat != n then
        .error s!"neMatmul source port: surface '{s.shortName}' dims incompatible with (H=1, W={n})"
      if base + inExt > min s.span.toNat s.sect.size.toNat then
        .error s!"neMatmul source port: out of bounds [{base}, {base + inExt}) exceeds surface '{s.shortName}'"
      pure { target := .inputSurf s.sect.addr s.span.toNat, base, nStride := inNSt, kStride := inPlaneSt, isL2 := false }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"neMatmul source port: scratch BAR slot {slot} != {barSlotScratch}"
      if base + inExt > sc.size.toNat then
        .error s!"neMatmul source port: out of bounds [{base}, {base + inExt}) exceeds scratch size {sc.size}"
      pure { target := .scratch sc.size.toNat, base, nStride := inNSt, kStride := inPlaneSt, isL2 := false }
    | .kernel _ => unsupported "neMatmul source port bound to the kernel section"
    | .configZero => .error s!"neMatmul source port: BAR slot {slot} has zero base"
  else
    unsupported s!"neMatmul source port mode {mode}"

/-- Result port `Y` (`[B, M, N]`) for an NE MatMul task in L2 or DMA. -/
structure NeMatmulDstPort where
  target : MemTarget
  base : Nat
  nStride : Nat
  mStride : Nat
  isL2 : Bool
  deriving Repr, BEq, DecidableEq

/-- Byte offset of `Y[bi, mi, ni]` in an NE MatMul result port. -/
def NeMatmulDstPort.offset (p : NeMatmulDstPort) (bi mi ni : Nat) : Nat :=
  p.base + bi * p.nStride + mi * p.mStride + 2 * ni

/-- Total byte span of `Y[0..b-1, 0..m-1, 0..n-1]` in an NE MatMul result port. -/
def NeMatmulDstPort.extent (p : NeMatmulDstPort) (b m n : Nat) : Nat :=
  if p.isL2 then
    alignUp (b * (m * (2 * alignUp n 8))) 64
  else
    (b - 1) * p.nStride + (m - 1) * p.mStride + alignUp (2 * n) 64

/-- Exact inverse of `NeMatmulDstPort.offset` inside `b × m × n` (`bi` outer, `mi` middle, `ni` inner). -/
def NeMatmulDstPort.coordOf (p : NeMatmulDstPort) (b m n byteOff : Nat) : Option (Nat × Nat × Nat) :=
  if byteOff < p.base then none
  else
    let j := byteOff - p.base
    let bi := j / p.nStride
    let rem1 := j % p.nStride
    let mi := rem1 / p.mStride
    let xb := rem1 % p.mStride
    if bi < b ∧ mi < m ∧ xb % 2 = 0 ∧ xb / 2 < n then some (bi, mi, xb / 2) else none

/-- `true` iff byte `byteOff` lies within a written 64B-aligned DMA row (or L2 region) of
    an NE MatMul result write. -/
def NeMatmulDstPort.inWrittenRow (p : NeMatmulDstPort) (b m n byteOff : Nat) : Bool :=
  if byteOff < p.base then false
  else if p.isL2 then
    byteOff < p.base + p.extent b m n
  else
    let j := byteOff - p.base
    let bi := j / p.nStride
    let rem1 := j % p.nStride
    let mi := rem1 / p.mStride
    let xb := rem1 % p.mStride
    bi < b && mi < m && xb < alignUp (2 * n) 64

/-- Decode and bounds-check the result port `Y` (`[B, M, N]`) for `.neMatmul`. -/
def decodeNeMatmulDstPort (info : HwxInfo) (ws : Array DecodedWrite)
    (b m n : Nat) : Except String NeMatmulDstPort := do
  let cfgWord ← reg ws regResCfg "resCfg"
  let mode ← decodeFieldChecked resCfgMultiLayout cfgWord "mode"
  if (← decodeFieldChecked resCfgMultiLayout cfgWord "P") != 1 then
    unsupported "neMatmul result port P != 1"
  if mode == portModeL2 then
    if b > 1 then
      unsupported "L2-resident multi-batch (B > 1) neMatmul is not supported"
    let base := (← reg ws regResBase "resBase").toNat
    if base % 64 != 0 then
      .error s!"neMatmul result port: L2 base {base} not 64-byte aligned"
    let expChs := 2 * alignUp n 8
    let expBatch := m * expChs
    let l2Bytes := alignUp (b * expBatch) 64
    match ws.find? (·.byteAddr == regResChanStride) with
    | some wChs =>
      if wChs.value.toNat != expChs then
        .error s!"neMatmul result port: L2 resChanStride {wChs.value} != expected {expChs}"
    | none =>
      if m > 1 then
        .error s!"neMatmul result port: L2 missing resChanStride for M={m} > 1"
    if let some wRow := ws.find? (·.byteAddr == regResRowStride) then
      if wRow.value.toNat != expBatch then
        .error s!"neMatmul result port: L2 resRowStride {wRow.value} != expected {expBatch}"
    if (ws.find? (·.byteAddr == regResRowBytesA)).isSome then
      .error "neMatmul result port: L2 res must omit resRowBytesA"
    if (ws.find? (·.byteAddr == regResRowBytesB)).isSome then
      .error "neMatmul result port: L2 res B=1 must omit resRowBytesB"
    if base + l2Bytes > l2CapacityBytes then
      .error s!"neMatmul result port: L2 range [{base}, {base + l2Bytes}) exceeds L2 capacity {l2CapacityBytes}"
    pure { target := .l2, base, nStride := expBatch, mStride := expChs, isL2 := true }
  else if mode == portModeDma then
    if (← reg ws regResFmt "resFmt") != resFmtWordP1 then
      unsupported "neMatmul result port DMA format"
    let some wLo := ws.find? (·.byteAddr == regResBaseLo) | .error "neMatmul result port: missing base low"
    let some wHi := ws.find? (·.byteAddr == regResBaseHi) | .error "neMatmul result port: missing base high"
    let some slot := wLo.barSlot | .error "neMatmul result port: missing BAR slot"
    if wHi.barSlot != some slot then
      .error "neMatmul result port: base low/high BAR slot mismatch"
    let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
    if base % 64 != 0 then
      .error s!"neMatmul result port: DMA base {base} not 64-byte aligned"
    let rowBN := alignUp (2 * n) 64
    if let some wr := ws.find? (·.byteAddr == regResDmaRowStride) then
      if wr.value.toNat < 2 * n || wr.value.toNat % 64 != 0 then
        .error s!"neMatmul result port: invalid resDmaRowStride {wr.value}"
    let outPlaneSt ← match ws.find? (·.byteAddr == regResDmaPlaneStride) with
      | some wp =>
        let ps := wp.value.toNat
        if ps < rowBN || ps % 64 != 0 then
          .error s!"neMatmul result port: invalid resDmaPlaneStride {ps}"
        else pure ps
      | none =>
        if m > 1 then .error s!"neMatmul result port: missing resDmaPlaneStride for M={m} > 1"
        else pure rowBN
    let outNSt ← match ws.find? (·.byteAddr == regResDmaNStride) with
      | some wn =>
        let ns := wn.value.toNat
        if ns < m * outPlaneSt || ns % rowBN != 0 then
          .error s!"neMatmul result port: invalid resDmaNStride {ns}"
        else pure ns
      | none =>
        if b > 1 then .error s!"neMatmul result port: missing resDmaNStride for B={b} > 1"
        else pure (m * outPlaneSt)
    let outExt := (b - 1) * outNSt + (m - 1) * outPlaneSt + rowBN
    match ← resolveBarTarget info slot with
    | .surface s =>
      if s.direction != .output then
        unsupported "neMatmul result port bound to a non-output surface"
      if s.height.toNat != 1 || s.width.toNat != n then
        .error s!"neMatmul result port: surface '{s.shortName}' dims incompatible with (H=1, W={n})"
      if base + outExt > min s.span.toNat s.sect.size.toNat then
        .error s!"neMatmul result port: out of bounds [{base}, {base + outExt}) exceeds surface '{s.shortName}'"
      pure { target := .outputSurf s.sect.addr s.span.toNat, base, nStride := outNSt, mStride := outPlaneSt, isL2 := false }
    | .scratch sc =>
      if slot != barSlotScratch then
        .error s!"neMatmul result port: scratch BAR slot {slot} != {barSlotScratch}"
      if base + outExt > sc.size.toNat then
        .error s!"neMatmul result port: out of bounds [{base}, {base + outExt}) exceeds scratch size {sc.size}"
      pure { target := .scratch sc.size.toNat, base, nStride := outNSt, mStride := outPlaneSt, isL2 := false }
    | .kernel _ => unsupported "neMatmul result port bound to the kernel section"
    | .configZero => .error s!"neMatmul result port: BAR slot {slot} has zero base"
  else
    unsupported s!"neMatmul result port mode {mode}"

/-- Write a `b × m × n` NE MatMul result through `p` into `buf`. -/
def writeNeMatmulDstRegion (buf : Surface UInt16) (p : NeMatmulDstPort) (b m n ext : Nat)
    (val : Nat → Nat → Nat → Option UInt16) : Surface UInt16 :=
  Array.ofFn (n := max buf.size ((p.base + ext) / 2)) fun i =>
    match p.coordOf b m n (2 * i.val) with
    | some (bi, mi, ni) => val bi mi ni
    | none =>
      if p.inWrittenRow b m n (2 * i.val) then none
      else buf.getD i.val none

/-- Write an NE MatMul result region through `p` into its target buffer in `ProgState`. -/
def ProgState.writeNeMatmulBuf (st : ProgState) (p : NeMatmulDstPort) (b m n : Nat)
    (val : Nat → Nat → Nat → Option UInt16) : Except String ProgState :=
  let ext := p.extent b m n
  match p.target with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, writeNeMatmulDstRegion q.2 p b m n ext val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := writeNeMatmulDstRegion st.l2 p b m n ext val }
  | .scratch _ => .ok { st with scratch := writeNeMatmulDstRegion st.scratch p b m n ext val }

/-- Reject same-target overlap between `(kern, dst)` and `(src, dst)` for `.neMatmul`
    (while permitting `kern` and `src` to alias). -/
def checkNeMatmulDisjoint (kern : NeMatmulKernPort) (src : NeMatmulSrcPort) (dst : NeMatmulDstPort)
    (b m k n : Nat) : Except String Unit := do
  let dLo := dst.base
  let dHi := dLo + dst.extent b m n
  if memTargetsAlias kern.target dst.target then
    let kLo := kern.base
    let kHi := kLo + kern.extent b m
    if !(dHi <= kLo || kHi <= dLo) then
      .error s!"neMatmul: overlapping same-task kernel [{kLo}, {kHi}) and result [{dLo}, {dHi})"
  if memTargetsAlias src.target dst.target then
    let sLo := src.base
    let sHi := sLo + src.extent b k n
    if !(dHi <= sLo || sHi <= dLo) then
      .error s!"neMatmul: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"

/-- Decode and verify the L2 staging range for a DMA NE MatMul source port (`none` if L2-resident). -/
def decodeNeMatmulSrcStage (ws : Array DecodedWrite) (src : NeMatmulSrcPort)
    (k n stripW : Nat) : Except String (Option L2Range) :=
  match src.target with
  | .l2 => pure none
  | _ => do
    let lo := (← reg ws regSrc1Base "neMatmul src1 L2 staging base").toNat
    let chs := (← reg ws regSrc1ChanStride "neMatmul src1ChanStride").toNat
    let row := (← reg ws regSrc1RowStride "neMatmul src1RowStride").toNat
    let rowA := (← reg ws regSrc1RowBytesA "neMatmul src1RowBytesA").toNat
    let rowB := (← reg ws regSrc1RowBytesB "neMatmul src1RowBytesB").toNat
    let expChs := 2 * min (alignUp n 8) (max stripW 32)
    if chs != expChs then
      .error s!"neMatmul: src1ChanStride {chs} != expected {expChs}"
    let minSrcRow := k * expChs
    if row < minSrcRow || (row - minSrcRow) % 16 != 0 then
      .error s!"neMatmul: src1RowStride {row} incompatible with K*chs={minSrcRow} + 16*srcSkew"
    if rowA != minSrcRow || rowB != minSrcRow then
      .error s!"neMatmul: src1RowBytesA/B ({rowA}, {rowB}) != {minSrcRow}"
    some <$> checkStageRange lo row "neMatmul source port"

/-- Decode and verify the L2 staging range for a DMA NE MatMul result port (`none` if L2-resident). -/
def decodeNeMatmulDstStage (target : Target) (ws : Array DecodedWrite) (dst : NeMatmulDstPort)
    (_m n : Nat) (ctrl : NeMatmulCtrl) : Except String (Option L2Range) :=
  match dst.target with
  | .l2 => pure none
  | _ => do
    let cfgWord ← reg ws regResCfg "resCfg"
    let direct := (← decodeFieldChecked resCfgMultiLayout cfgWord "direct") == 1
    if !direct then
      unsupported "staged neMatmul (direct = 0) is not supported"
    let expDirect := neIsDirect target 0 ctrl.shMax n
    if direct != expDirect then
      .error s!"neMatmul: resCfg direct={direct} != expected {expDirect}"
    let lo := (← reg ws regResBase "neMatmul res L2 staging base").toNat
    let size := neDirectResBytes ctrl.f ctrl.fat ctrl.wu 0
    some <$> checkStageRange lo size "neMatmul result port"

/-- Collect intra-task L2 accesses for an NE MatMul task. -/
def neMatmulL2Accesses (src : NeMatmulSrcPort) (dst : NeMatmulDstPort)
    (b m k n : Nat) (srcStage? dstStage? : Option L2Range) : List L2Access :=
  (match src.target with
   | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent b k n }, isWrite := false }]
   | _ => []) ++
  (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
  (match dst.target with
   | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent b m n }, isWrite := true }]
   | _ => []) ++
  (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList

/-- Exact zero-`Float` fp16 cell evaluator for dynamic runtime-kernel NE MatMul:
    signed Q15.16 MAC dot product over `ki ∈ 0..k-1`, rounded to fp16 and scaled by `scaleBits`. -/
def evalNeMatmulCell (k : Nat) (scaleBits : UInt16)
    (readA : Nat → UInt16) (readB : Nat → UInt16) : UInt16 :=
  let acc := (List.range k).foldl (fun acc ki =>
    macAdd acc (macProd (readA ki) (readB ki))
  ) { val := 0, posInf := false, negInf := false }
  nePoolScaleMul (q15ToFp16 acc) scaleBits

/-- Step a dynamic runtime-kernel NE MatMul task (`.neMatmul`) on `ProgState`. -/
def stepNeMatmul (info : HwxInfo) (totalTasks taskId : Nat)
    (ws : Array DecodedWrite) (st : ProgState) : Except String ProgState := do
  if let some w := ws.find? (fun w => !neMatmulRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE MatMul register set"
  if let some w := ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) then
    .error s!"neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation"
  let (b, m, k, n) ← decodeNeMatmulDims ws
  let isLast := taskId + 1 == totalTasks
  let ctrl ← decodeNeMatmulCtrl info.target ws taskId isLast b m n
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kern ← decodeNeMatmulKernPort info ws taskId isLast b m k
  let src ← decodeNeMatmulSrcPort info ws b k n
  let dst ← decodeNeMatmulDstPort info ws b m n
  checkNeMatmulDisjoint kern src dst b m k n
  let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
  let dstStage? ← decodeNeMatmulDstStage info.target ws dst m n ctrl
  checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?)
  let kernBuf ← st.readBuf kern.target
  let readAOpt (bi mi ki : Nat) : Option UInt16 := kernBuf.getD (kern.offset bi mi ki / 2) none
  if !allCoords b m k (fun bi mi ki => (readAOpt bi mi ki).isSome) then
    .error "kernel element read by the task holds no value"
  let srcBuf ← st.readBuf src.target
  let readBOpt (bi ki ni : Nat) : Option UInt16 := srcBuf.getD (src.offset bi ki ni / 2) none
  if !allCoords b k n (fun bi ki ni => (readBOpt bi ki ni).isSome) then
    .error "input element read by the task holds no value"
  let st' ← st.writeNeMatmulBuf dst b m n fun bi mi ni =>
    some (evalNeMatmulCell k ctrl.scaleBits
      (fun ki => (readAOpt bi mi ki).getD 0x0000)
      (fun ki => (readBOpt bi ki ni).getD 0x0000))
  pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }

/-- Execute one decoded PE, standalone NE activation, NE view, NE MatMul, fp16 NE convolution,
    PE/NE pooling, PE reduction, or NE channel reduction task on `ProgState`. -/
def stepTask (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (task : DecodedTask) (st : ProgState) : Except String ProgState := do
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  match classifyTask task with
  | .peOp =>
    let mode ← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode"
    if mode == peCommonTwoSrcValue then stepTwoSrc info ws st
    else if mode != peCommonOneSrcValue then unsupported s!"PE mode {toHex mode.toNat}"
    else match ws.find? (·.byteAddr == regPeOp) with
      | none =>
        let inScale ← chainConst (α := F16Exact) ws regPeInScale "peInScale"
        let bias ← chainConst (α := F16Exact) ws regPeBias "peBias"
        let scale ← chainConst (α := F16Exact) ws regPeScale "peScale"
        if inScale.isNone && bias.isNone && scale.isNone then
          .error "PE chain task without a constant"
        stepOneSrc info ws chainRegs false (peF16Chain inScale bias scale) st
      | some w =>
        if w.value == peOpAbsValue then stepOneSrc info ws knownRegs false (peF16Unary .abs) st
        else if w.value == peOpSquareValue then stepOneSrc info ws knownRegs false (peF16Unary .square) st
        else unsupported s!"peOp {toHex w.value.toNat}"
  | .neAct =>
    if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
      unsupported "NE activation dwGroups perGroupIn != 1"
    let neCom ← reg ws regNeCommon "neCommon"
    if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
       (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
      unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
    if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 0 then
      unsupported "NE activation neTile ocg != 0"
    let neOp ← reg ws regNeOp "neOp"
    let noShift ← decodeFieldChecked neActOpLayout neOp "noShift"
    let relu ← decodeFieldChecked neActOpLayout neOp "relu"
    let lut ← decodeFieldChecked neActOpLayout neOp "lut"
    if relu == 1 && lut == 1 then
      unsupported "NE activation with both relu and lut enabled"
    let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
    if lut == 0 && relu == 0 then
      if noShift != 1 then unsupported "non-LUT NE activation with input shift enabled"
      if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
      stepOneSrc info ws neActRegs true neNorm st
    else if lut == 0 && relu == 1 then
      if noShift != 1 then unsupported "NE relu activation with input shift enabled"
      if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
      stepOneSrc info ws neActRegs true neRelu st
    else if lut == 1 && relu == 0 then
      let preScale := neScaleVal.toUInt16
      if !neIsFiniteNorm preScale then
        unsupported s!"NE LUT pre-LUT scale {toHex preScale.toNat} is not finite normalized fp16"
      let tbl ← decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
      if noShift == 1 then
        stepOneSrc info ws neActLutRegs true (fun u => tbl.eval preScale none u false) st
      else
        if (← decodeFieldChecked neActShiftEnLayout (← reg ws regNeActShiftEn "neActShiftEn") "enable") != 1 then
          unsupported "NE LUT input shift enabled without neActShiftEn = 1"
        let shiftVal ← decodeFieldChecked scalarBiasLayout (← reg ws regScalarBias "scalarBias") "val"
        let shiftBits := shiftVal.toUInt16
        if !neIsFiniteNorm shiftBits then
          unsupported s!"NE LUT input shift {toHex shiftBits.toNat} is not finite normalized fp16"
        stepOneSrc info ws neActLutShiftRegs true (fun u => tbl.eval preScale (some shiftBits) u false) st
    else
      unsupported "NE activation neOp mode"
  | .neView =>
    stepNeView info ws st
  | .neMatmul =>
    stepNeMatmul info totalTasks taskId ws st
  | .neConv =>
    stepNeConv hwx info totalTasks taskId ws st
  | .pePool =>
    stepPePool info ws st
  | .nePool =>
    stepNePool info ws st
  | .peReduce =>
    stepPeReduce info ws st
  | .neChannelReduce =>
    stepNeChannelReduce info ws st
  | .unknown =>
    unsupported "task is not a PE elementwise, standalone NE activation, NE view, NE matmul, fp16 NE conv, PE/NE pool, or PE/NE reduce task"

/-- Execute a list of decoded tasks sequentially starting at `taskId`. -/
def runTasksFrom (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    Nat → List DecodedTask → ProgState → Except String ProgState
  | _, [], st => .ok st
  | taskId, task :: rest, st => do
    let st' ← stepTask hwx info totalTasks taskId task st
    runTasksFrom hwx info totalTasks (taskId + 1) rest st'

/-- Run a multi-task (`N ≥ 1`) PE + standalone NE activation HWX program on raw fp16 word
    input surfaces (in HWX input-surface order), returning the output surfaces. -/
def runProgram (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface UInt16)) :
    Except String (Array (Surface UInt16)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  if tasks.size < 1 then .error "program has no task"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if !(ins.map (·.sect.addr)).toList.Nodup then .error "duplicate input surface VM address"
  if !(outs.map (·.sect.addr)).toList.Nodup then .error "duplicate output surface VM address"
  if inputs.size != ins.size then
    .error s!"{inputs.size} input surfaces given, the program has {ins.size}"
  if !(ins.zip inputs).all (fun p => p.2.size == p.1.span.toNat / 2) then
    .error "an input surface does not have the cell count of its HWX surface"
  let st0 : ProgState := {
    inputs := ins.zip inputs
    outputs := outs.map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[]
    scratch := #[]
  }
  let stFinal ← runTasksFrom hwx info tasks.size 0 tasks.toList st0
  pure (stFinal.outputs.map Prod.snd)

/-- Validate an HWX and run it with the fp16 multi-task machine model (`runProgram`) on raw
    little-endian fp16 surface bytes. -/
def runBytes (hwx : ByteArray) (inputs : Array ByteArray) : Except String (Array ByteArray) := do
  let info ← validateHwx hwx
  let ins ← inputs.mapM (surfaceOfBytes (α := UInt16))
  let outs ← runProgram hwx info ins
  pure (outs.map bytesOfSurface)

end Vane.Spec.Machine
