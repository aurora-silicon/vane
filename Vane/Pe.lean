module

public import Vane.Sections
import Vane.Float16
import Vane.Program
import Vane.Tiling

namespace Vane.Pe

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program

@[expose] public section

/-- Single-batch 3D tensor shape `(C, H, W)` for Planar Engine operations. -/
structure TensorDims where
  c : Nat
  h : Nat
  w : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

end

public section

/-- Two-source runtime Planar Engine binary opcode. -/
inductive PeBinOp where
  | add
  | sub
  | mul
  | max
  | min
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PeBinOp

def name : PeBinOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .max => "max"
  | .min => "min"

def regValue : PeBinOp → UInt32
  | .add => peOpAddValue
  | .sub => peOpSubValue
  | .mul => peOpMulValue
  | .max => peOpMaxValue
  | .min => peOpMinValue

end PeBinOp

/-- Planar Engine operation specification.
    For `binary op src1Dims src2Dims rev`:
    - Surface 0 (`x`, BAR slot 6) has shape `src1Dims`.
    - Surface 1 (`z`, BAR slot 7) has shape `src2Dims`.
    - When `rev = false`, hardware `src1` reads slot 6 (`x`) and `src2` reads slot 7 (`z`): `x op z`.
    - When `rev = true`, hardware `src1` reads slot 7 (`z`) and `src2` reads slot 6 (`x`): `z op x`. -/
inductive PeOp where
  | abs
  | square
  | chain (inScale bias scale : Option UInt16)
  | binary (op : PeBinOp) (src1Dims src2Dims : TensorDims) (rev : Bool := false)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PeOp

/-- `alpha * x + beta` via 1-source PE chain (`in_scale = alpha`, `bias = beta`). -/
def linearActivation (alpha beta : UInt16) : PeOp :=
  .chain (some alpha) (some beta) none

/-- `x + c` via 1-source PE chain (`bias = c`). -/
def scalarAdd (c : UInt16) : PeOp :=
  .chain none (some c) none

/-- `x - c` via 1-source PE chain (`bias = -c`). -/
def scalarSub (c : UInt16) : PeOp :=
  .chain none (some (negF16CanonicalZero c)) none

/-- `c - x` via 1-source PE chain (`in_scale = -1.0`, `bias = c`). -/
def scalarRSub (c : UInt16) : PeOp :=
  .chain (some f16NegOne) (some c) none

/-- `x * c` via 1-source PE chain (`scale = c`). -/
def scalarMul (c : UInt16) : PeOp :=
  .chain none none (some c)

/-- `x / c` via 1-source PE chain (`scale = fp16(1.0 / c)`), rejecting zero, non-finite, or overflowing reciprocals. -/
def scalarDiv (c : UInt16) : Except String PeOp := do
  if !f16IsFinite c then
    throw "PE scalarDiv: divisor must be finite"
  if (c &&& 0x7fff) == 0 then
    throw "PE scalarDiv: divisor must be non-zero"
  let inv := floatToF16CanonicalZero (1.0 / f16ToFloat c)
  if !f16IsFinite inv then
    throw "PE scalarDiv: reciprocal overflows fp16 finite range"
  pure (.chain none none (some inv))

def isTwoSource : PeOp → Bool
  | .binary _ _ _ _ => true
  | _ => false

def opName : PeOp → String
  | .abs => "abs"
  | .square => "square"
  | .chain _ _ _ => "chain"
  | .binary op _ _ rev => if rev && op == .sub then "rsub" else op.name

end PeOp

/-- Tiling parameters `(k, tileHeight)` for a single-task PE operation (`T = 2^k`). -/
structure PeTiling where
  k : Nat
  tileHeight : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete compilation artifact for a single-task Planar Engine operation. -/
structure CompiledPe where
  target : Target
  op : PeOp
  outDims : TensorDims
  tiling : PeTiling
  direct : Bool
  l2UseBytes : Nat
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections

/-- Maximum legal strip-width exponent `k`: `8` for 2-source, `9` for 1-source. -/
def peMaxK (twoSource : Bool) : Nat :=
  if twoSource then 8 else 9

/-- Strip width `T = 2^k`. -/
def peStripWidth (k : Nat) : Nat :=
  (1 : Nat) <<< k

/-- Tile height shift field `m = min(maxK - k, ceil_log2(th))` in `0x0044[7:4]`. -/
def peTileM (twoSource : Bool) (k th : Nat) : Nat :=
  min (peMaxK twoSource - k) (ceilLog2 th)

/-- Validate `TensorDims` bounds (`1..65535` on `C, H, W`). -/
def validateTensorDims (d : TensorDims) (label : String) : Except String Unit := do
  if d.c == 0 || d.c > 65535 then
    throw s!"PE {label}: C={d.c} must be in 1..65535"
  if d.h == 0 || d.h > 65535 then
    throw s!"PE {label}: H={d.h} must be in 1..65535"
  if d.w == 0 || d.w > 65535 then
    throw s!"PE {label}: W={d.w} must be in 1..65535"
  pure ()

/-- Validate broadcast compatibility of `src` into `out` (each axis `1` or equal to `out`). -/
def validateBroadcastAxis (srcDim outDim : Nat) (label axis : String) : Except String Unit := do
  if srcDim != 1 && srcDim != outDim then
    throw s!"PE {label}: {axis}={srcDim} cannot broadcast to output {axis}={outDim}"
  pure ()

/-- Compute and validate the broadcasted output shape of two PE input shapes. -/
def broadcastDims (s1 s2 : TensorDims) : Except String TensorDims := do
  validateTensorDims s1 "src1"
  validateTensorDims s2 "src2"
  let out : TensorDims := {
    c := max s1.c s2.c
    h := max s1.h s2.h
    w := max s1.w s2.w
  }
  validateBroadcastAxis s1.c out.c "src1" "C"
  validateBroadcastAxis s1.h out.h "src1" "H"
  validateBroadcastAxis s1.w out.w "src1" "W"
  validateBroadcastAxis s2.c out.c "src2" "C"
  validateBroadcastAxis s2.h out.h "src2" "H"
  validateBroadcastAxis s2.w out.w "src2" "W"
  pure out

/-- Whether PE result staging operates in direct mode.
    Enforces `[DL]` (multi-strip direct writes require `(1 << k) % 32 == 0` at `P = 1`, i.e., `k >= 5`
    whenever `outW > 2^k`) on both H16 and H17, plus the H16 `k == 5, lastStrip == 24` staged rule. -/
def peIsDirect (target : Target) (outW k : Nat) : Bool :=
  let stripW := peStripWidth k
  if outW > stripW && stripW % 32 != 0 then
    false
  else if target.profile.peForbidK5LastStrip24 then
    let r := alignUp outW 8
    let lastStrip := if r == 0 then 0 else r - 32 * ((r - 1) / 32)
    !(k == 5 && r > 32 && lastStrip == 24)
  else
    true

/-- Direct-mode L2 output ring buffer reservation in bytes for PE tasks:
    `alignUp(max(2048, min(outC * drow * th, 4 * drow * th)), 64)`. -/
def peDirectResBytes (outC drow th : Nat) : Nat :=
  alignUp (max 2048 (min (outC * drow * th) (4 * drow * th))) dmaLineBytes

/-- Computed L2 SRAM staging geometry for a PE task. -/
structure PeL2Layout where
  stripW : Nat
  whole1 : Bool
  row1 : Nat
  u1 : Nat
  size1 : Nat
  whole2 : Bool
  src2Base : Nat
  row2 : Nat
  u2 : Nat
  size2 : Nat
  direct : Bool
  resBase : Nat
  drow : Nat
  du : Nat
  resL2Bytes : Nat
  l2UseBytes : Nat
  deriving Repr, BEq, Inhabited

/-- Compute exact L2 SRAM layout for a PE task given hardware `src1` and optional `src2`.
    Every non-whole DMA-fed `P = 1` channel row enforces the 64-byte DMA line floor `max(T, 32)`. -/
def computePeL2Layout
    (target : Target)
    (outDims hwSrc1 : TensorDims)
    (hwSrc2? : Option TensorDims)
    (t : PeTiling) : PeL2Layout :=
  let twoSource := hwSrc2?.isSome
  let stripW := peStripWidth t.k
  let effStripW := max stripW 32
  let whole1 := twoSource && hwSrc1.c == 1 && hwSrc1.h == 1 && hwSrc1.w > 1 && outDims.h > 1 && t.tileHeight < outDims.h
  let row1 := 2 * (if whole1 then alignUp hwSrc1.w 8 else min (alignUp hwSrc1.w 8) effStripW)
  let u1 := hwSrc1.c * row1
  let size1 := (if hwSrc1.h > 1 then t.tileHeight else 1) * u1
  let (whole2, src2Base, row2, u2, size2, stop) :=
    match hwSrc2? with
    | none => (false, 0, 0, 0, 0, size1)
    | some hwSrc2 =>
      let w2 := hwSrc2.c == 1 && hwSrc2.h == 1 && hwSrc2.w > 1 && outDims.h > 1 && t.tileHeight < outDims.h
      let r2 := 2 * (if w2 then alignUp hwSrc2.w 8 else min (alignUp hwSrc2.w 8) effStripW)
      let u2Val := hwSrc2.c * r2
      let b2 := alignUp size1 dmaLineBytes
      let sz2 := (if hwSrc2.h > 1 then t.tileHeight else 1) * u2Val
      (w2, b2, r2, u2Val, sz2, b2 + sz2)
  let direct := peIsDirect target outDims.w t.k
  let resBase := alignUp stop dmaLineBytes
  let drow := 2 * min (alignUp outDims.w 8) effStripW
  let du := outDims.c * drow
  let resL2 := if direct then peDirectResBytes outDims.c drow t.tileHeight else t.tileHeight * du
  {
    stripW := stripW
    whole1 := whole1
    row1 := row1
    u1 := u1
    size1 := size1
    whole2 := whole2
    src2Base := src2Base
    row2 := row2
    u2 := u2
    size2 := size2
    direct := direct
    resBase := resBase
    drow := drow
    du := du
    resL2Bytes := resL2
    l2UseBytes := resBase + resL2
  }

/-- Independent hard safety legality validator for PE tiling `(k, tileHeight)`.
    Enforces dimension bounds, broadcast compatibility, `k` range (`4..maxK`), `1 <= th <= out.h`,
    2 MiB L2 capacity (including direct-mode output ring reservation and `whole1`/`whole2`),
    and the `2 * min(alignUp(W, 8), max(T, 32))` 64-byte DMA line floor on DMA-fed ports. -/
def validatePeTiling
    (target : Target)
    (outDims hwSrc1 : TensorDims)
    (hwSrc2? : Option TensorDims)
    (t : PeTiling) : Except String Unit :=
  validateTensorDims outDims "out" >>= fun () =>
  validateTensorDims hwSrc1 "src1" >>= fun () =>
  (match hwSrc2? with
   | some hwSrc2 =>
     broadcastDims hwSrc1 hwSrc2 >>= fun expectedOut =>
     if expectedOut != outDims then
       .error s!"PE out dims {repr outDims} != broadcasted dims {repr expectedOut}"
     else .ok ()
   | none =>
     if hwSrc1 != outDims then
       .error s!"PE 1-source dims {repr hwSrc1} != out dims {repr outDims}"
     else .ok ()) >>= fun () =>
  let maxK := peMaxK hwSrc2?.isSome
  if t.k < 4 then
    .error s!"illegal PE tiling: k={t.k} out of range 4..{maxK}"
  else if t.k > maxK then
    .error s!"illegal PE tiling: k={t.k} out of range 4..{maxK}"
  else if t.tileHeight == 0 then
    .error s!"illegal PE tiling: tileHeight={t.tileHeight} out of range 1..{outDims.h}"
  else if t.tileHeight > outDims.h then
    .error s!"illegal PE tiling: tileHeight={t.tileHeight} out of range 1..{outDims.h}"
  else
    let l2 := computePeL2Layout target outDims hwSrc1 hwSrc2? t
    let effStripW := max l2.stripW 32
    let minChs1 := 2 * min (alignUp hwSrc1.w 8) effStripW
    if l2.row1 < minChs1 then
      .error s!"illegal PE tiling (anti-hang / 64B DMA line floor): src1ChanStride {l2.row1} < {minChs1}"
    else if (match hwSrc2? with
      | some hwSrc2 => decide (l2.row2 < 2 * min (alignUp hwSrc2.w 8) effStripW)
      | none => false) then
      .error s!"illegal PE tiling (anti-hang / 64B DMA line floor): src2ChanStride {l2.row2} below minimum"
    else if !l2.direct && l2.drow < 2 * min (alignUp outDims.w 8) effStripW then
      .error s!"illegal PE tiling (64B DMA line floor): staged resChanStride {l2.drow} below minimum"
    else if l2.l2UseBytes > l2CapacityBytes then
      .error s!"illegal PE tiling: L2 footprint {l2.l2UseBytes}B exceeds {l2CapacityBytes}B (2 MiB)"
    else
      .ok ()

end

end Vane.Pe
