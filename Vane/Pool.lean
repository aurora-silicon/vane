module

public import Vane.Pe
import Vane.Float16
import Vane.Register
import Vane.Tiling

public section

namespace Vane.Pool

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Pe

-- ============================================================================
-- Pooling & Reduction Specifications
-- ============================================================================

/-- 2D spatial pooling operation kind (`max` or `avg`). -/
inductive PoolKind where
  | max
  | avg
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PoolKind

def name : PoolKind → String
  | .max => "max"
  | .avg => "avg"

def opName : PoolKind → String
  | .max => "max_pool"
  | .avg => "avg_pool"

end PoolKind

/-- Padding mode for 2D spatial pooling (`valid`, `same`, or `custom pt pb pl pr`). -/
inductive PoolPad where
  | valid
  | same
  | custom (pt pb pl pr : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PoolPad

def name : PoolPad → String
  | .valid => "valid"
  | .same => "same"
  | .custom pt pb pl pr => s!"custom({pt},{pb},{pl},{pr})"

end PoolPad

/-- Single-batch fp16 2D pooling specification. -/
structure PoolSpec where
  target : Target
  op : PoolKind
  dims : TensorDims
  kh : Nat
  kw : Nat
  sh : Nat := 1
  sw : Nat := 1
  pad : PoolPad := .valid
  excludePad : Bool := true
  deriving Repr, BEq, DecidableEq

/-- Resolved per-axis pooling geometry (`out`, `padBefore`, `padAfter`, `used`, `sEff`). -/
structure PoolAxisGeom where
  inp : Nat
  k : Nat
  s : Nat
  out : Nat
  padBefore : Nat
  padAfter : Nat
  used : Nat
  sEff : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Selected hardware backend for a `PoolSpec`. -/
inductive PoolBackend where
  | pePool
  | nePool
  | peReduceGlobal
  deriving Repr, BEq, DecidableEq, Inhabited

/-- All 10 supported tensor reduction operations. -/
inductive ReduceOp where
  | sum
  | mean
  | max
  | min
  | l1
  | sumSquare
  | l2
  | invSum
  | rsqrtSumSquare
  | rsqrtMeanSquare
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ReduceOp

def name : ReduceOp → String
  | .sum => "sum"
  | .mean => "mean"
  | .max => "max"
  | .min => "min"
  | .l1 => "l1"
  | .sumSquare => "sum_square"
  | .l2 => "l2"
  | .invSum => "inv_sum"
  | .rsqrtSumSquare => "rsqrt_sum_square"
  | .rsqrtMeanSquare => "rsqrt_mean_square"

def isNeChannelSupported : ReduceOp → Bool
  | .max | .min | .sum | .mean => true
  | _ => false

def usesEps : ReduceOp → Bool
  | .rsqrtSumSquare | .rsqrtMeanSquare => true
  | _ => false

def usesScale : ReduceOp → Bool
  | .mean | .rsqrtMeanSquare => true
  | _ => false

/-- Encode `0x4500` reduction opcode word via `peReduceOpLayout`. -/
def peOpWord (op : ReduceOp) : Except String UInt32 :=
  let (reducer, preOp, postOp) : UInt32 × UInt32 × UInt32 := match op with
    | .sum => (0, 0, 0)
    | .mean => (0, 0, 0)
    | .max => (2, 0, 0)
    | .min => (3, 0, 0)
    | .l1 => (0, 0x1c, 0)
    | .sumSquare => (0, 1, 0)
    | .l2 => (0, 1, 3)
    | .invSum => (0, 0, 1)
    | .rsqrtSumSquare => (0, 1, 2)
    | .rsqrtMeanSquare => (0, 1, 2)
  encodeWord peReduceOpLayout #[
    ("reducer", reducer),
    ("preOp", preOp),
    ("postOp", postOp)
  ]

def cmpFlag? : ReduceOp → Option UInt32
  | .max => some cmpFlagMaxValue
  | .min => some cmpFlagMinValue
  | _ => none

end ReduceOp

/-- Logical axes reduced on a `[C, H, W]` tensor (`keep_dims = true`). -/
structure ReduceAxes where
  reduceC : Bool := false
  reduceH : Bool := false
  reduceW : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ReduceAxes

def isEmpty (a : ReduceAxes) : Bool :=
  !a.reduceC && !a.reduceH && !a.reduceW

def name (a : ReduceAxes) : String :=
  (if a.reduceC then "c" else "") ++
  (if a.reduceH then "h" else "") ++
  (if a.reduceW then "w" else "")

end ReduceAxes

/-- Single-batch fp16 tensor reduction specification. -/
structure ReduceSpec where
  target : Target
  op : ReduceOp
  dims : TensorDims
  axes : ReduceAxes
  eps : UInt16 := 0
  deriving Repr, BEq, DecidableEq

/-- Selected hardware backend for a `ReduceSpec`. -/
inductive ReduceBackend where
  | peReduce
  | neChannelReduce
  deriving Repr, BEq, DecidableEq, Inhabited

-- ============================================================================
-- Common Window Geometry & 4D PE Axis Remap (pure, kernel-reducible for proofs)
-- ============================================================================

/-- Resolve and validate per-axis 2D pooling geometry. -/
def poolAxisGeom (inp k s : Nat) (pad : PoolPad) (isHeight : Bool) : Except String PoolAxisGeom := do
  let axisLabel := if isHeight then "H" else "W"
  if inp == 0 || inp > 65535 then
    throw s!"pool {axisLabel}: input extent {inp} must be in 1..65535"
  if k == 0 then
    throw s!"pool {axisLabel}: kernel size must be >= 1"
  if s != 1 && s != 2 then
    throw s!"pool {axisLabel}: stride {s} must be 1 or 2"
  let (out, padBefore, padAfter) ← match pad with
    | .same =>
      let o := ceilDiv inp s
      let padTotal := (o - 1) * s + k - inp
      let pb := padTotal / 2
      let pa := padTotal - pb
      pure (o, pb, pa)
    | .valid =>
      if inp < k then
        throw s!"pool {axisLabel} (valid): input extent {inp} < kernel size {k}"
      let o := (inp - k) / s + 1
      pure (o, 0, 0)
    | .custom pt pb pl pr =>
      let pBefore := if isHeight then pt else pl
      let pAfter := if isHeight then pb else pr
      let maxPad := if isHeight then 63 else 31
      if pBefore > maxPad then
        throw s!"pool {axisLabel} (custom): padBefore={pBefore} exceeds hardware max {maxPad}"
      if pBefore >= k then
        throw s!"pool {axisLabel} (custom): padBefore={pBefore} must be < kernel size {k}"
      if pAfter >= k then
        throw s!"pool {axisLabel} (custom): padAfter={pAfter} must be < kernel size {k}"
      if inp + pBefore + pAfter < k then
        throw s!"pool {axisLabel} (custom): inp({inp}) + padBefore({pBefore}) + padAfter({pAfter}) < k({k})"
      let o := (inp + pBefore + pAfter - k) / s + 1
      if (o - 1) * s >= inp + pBefore then
        throw s!"pool {axisLabel} (custom): last output window does not overlap any input pixel"
      pure (o, pBefore, pAfter)
  let maxPad := if isHeight then 63 else 31
  if padBefore > maxPad then
    throw s!"pool {axisLabel}: padBefore={padBefore} exceeds hardware max {maxPad}"
  if padBefore >= k then
    throw s!"pool {axisLabel}: padBefore={padBefore} >= kernel size {k}"
  let used := min inp ((out - 1) * s + k - padBefore)
  let sEff := if out == 1 && k == inp && inp > 1 && inp + padBefore + padAfter <= s then 1 else s
  pure {
    inp := inp
    k := k
    s := s
    out := out
    padBefore := padBefore
    padAfter := padAfter
    used := used
    sEff := sEff
  }

/-- Input rows buffered for output row tile `i` of a 2D pooling task. -/
def poolTileRows (usedH kh sh pt oh th : Nat) (isNe : Bool) (i : Nat) : Nat :=
  let o0 := i * th
  let o1 := min oh (o0 + th)
  if o1 <= o0 then 0
  else
    let ke := if isNe then alignUp kh sh else max kh sh
    let lo := o0 * sh - pt
    let hi := min usedH ((o1 - 1) * sh + ke - pt)
    hi - lo

/-- Recursive maximum of `poolTileRows` over tiles `0 .. n - 1` (kernel-reducible for formal proofs). -/
def poolInRowsAux (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => max (poolInRowsAux usedH kh sh pt oh th isNe n)
                 (poolTileRows usedH kh sh pt oh th isNe n)

/-- Maximum input rows buffered per row tile of height `th` (`1 <= th <= oh`). -/
def poolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat :=
  if th == 0 || oh == 0 then 0
  else poolInRowsAux usedH kh sh pt oh th isNe (ceilDiv oh th)

/-- L2 source channel-row pixels per strip for 2D window pooling. -/
def poolStripPx (usedW kw sw pl stripW ow : Nat) : Nat :=
  let r := alignUp usedW 8
  if ow <= stripW then r
  else
    let tin := stripW * sw
    let left := pl > 0
    let right := kw - pl > sw
    let extraL := if left then 8 else 0
    let l := max 24 (min 32 (r - 2 * tin))
    let extraR := if right then max l (32 - extraL) else 0
    min r (tin + extraL + extraR)

/-- Direct-mode condition for PE window pooling (`0x003c = 0x10`). -/
def pePoolDirect (target : Target) (ow k : Nat) : Bool :=
  let stripW := (1 : Nat) <<< k
  let multi := ow > stripW
  !multi || stripW >= target.profile.poolMultiStripMinW

/-- Logical source axis mapped onto one of the 4 PE reduction dimensions `(N, C, H, D)`. -/
inductive PeRedLogAxis where
  | none
  | logC
  | logH
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 4D PE reduction axis remap from logical `[C, H, W]` with flags `(rc, rh)` (`W` reduced). -/
structure PeReduceAxisMap where
  sN : Nat
  sC : Nat
  sH : Nat
  sD : Nat
  axN : PeRedLogAxis
  axC : PeRedLogAxis
  axH : PeRedLogAxis
  axD : PeRedLogAxis
  outC : Nat
  outH : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pure 4D PE reduction axis mapping preserving `sN * sC * sH * sD = c * h`. -/
def peReduceAxes (c h : Nat) (rc rh : Bool) : PeReduceAxisMap :=
  match rc, rh with
  | false, false =>
    if c == 1 then
      { sN := 1, sC := h, sH := 1, sD := 1,
        axN := .none, axC := .logH, axH := .none, axD := .none,
        outC := 1, outH := h }
    else
      { sN := h, sC := c, sH := 1, sD := 1,
        axN := .logH, axC := .logC, axH := .none, axD := .none,
        outC := c, outH := h }
  | false, true =>
    { sN := 1, sC := c, sH := h, sD := 1,
      axN := .none, axC := .logC, axH := .logH, axD := .none,
      outC := c, outH := 1 }
  | true, false =>
    { sN := 1, sC := h, sH := c, sD := 1,
      axN := .none, axC := .logH, axH := .logC, axD := .none,
      outC := 1, outH := h }
  | true, true =>
    if c > h then
      { sN := 1, sC := 1, sH := c, sD := h,
        axN := .none, axC := .none, axH := .logC, axD := .logH,
        outC := 1, outH := 1 }
    else
      { sN := 1, sC := 1, sH := h, sD := c,
        axN := .none, axC := .none, axH := .logH, axD := .logC,
        outC := 1, outH := 1 }

/-- Resolve backend and validate geometry for a `PoolSpec`. -/
def resolvePoolBackend (spec : PoolSpec) : Except String (PoolBackend × PoolAxisGeom × PoolAxisGeom) := do
  validateTensorDims spec.dims "pool input"
  let gh ← poolAxisGeom spec.dims.h spec.kh spec.sh spec.pad true
  let gw ← poolAxisGeom spec.dims.w spec.kw spec.sw spec.pad false
  let zeroPad := gh.padBefore == 0 && gh.padAfter == 0 && gw.padBefore == 0 && gw.padAfter == 0
  let isGlobal := spec.kh == spec.dims.h && spec.kw == spec.dims.w && zeroPad && gh.out == 1 && gw.out == 1
  if isGlobal && (spec.kh > 5 || spec.kw > 5) then
    return (.peReduceGlobal, gh, gw)
  if spec.kh <= 5 && spec.kw <= 5 then
    return (.pePool, gh, gw)
  if spec.kh > 15 || spec.kw > 8 then
    throw s!"pool kernel ({spec.kh}x{spec.kw}) exceeds weightless NE maximum 15x8 (and is not a global valid pool)"
  if spec.op == .avg && spec.excludePad && !zeroPad then
    throw s!"weightless NE avg_pool ({spec.kh}x{spec.kw}) does not support exclude_pad=true with non-zero padding"
  if spec.op == .max && spec.sh == 1 && spec.sw == 1 && max spec.kh spec.kw >= 9 then
    throw s!"weightless NE stride-1 max_pool does not support max(kh, kw)={max spec.kh spec.kw} >= 9"
  if spec.op == .avg && spec.sh == 1 && spec.sw == 1 && max spec.kh spec.kw >= 9 && max spec.kh spec.kw % 2 == 1 then
    throw s!"weightless NE stride-1 avg_pool does not support odd max(kh, kw)={max spec.kh spec.kw} >= 9"
  pure (.nePool, gh, gw)

/-- Validate `ReduceSpec` and select hardware backend (`peReduce` or `neChannelReduce`) and output shape. -/
def resolveReduceBackend (spec : ReduceSpec) : Except String (ReduceBackend × TensorDims) := do
  validateTensorDims spec.dims "reduce input"
  if spec.axes.isEmpty then
    throw "reduce: at least one axis (c, h, or w) must be reduced"
  if spec.op.usesEps then
    if !f16IsFinite spec.eps then
      throw s!"reduce {spec.op.name}: eps must be finite fp16"
    if (spec.eps &&& 0x8000) != 0 && (spec.eps &&& 0x7fff) != 0 then
      throw s!"reduce {spec.op.name}: eps must be >= 0"
  let outDims : TensorDims := {
    c := if spec.axes.reduceC then 1 else spec.dims.c
    h := if spec.axes.reduceH then 1 else spec.dims.h
    w := if spec.axes.reduceW then 1 else spec.dims.w
  }
  if spec.axes.reduceW || spec.dims.w == 1 then
    pure (.peReduce, outDims)
  else if spec.axes.reduceC && !spec.axes.reduceH && !spec.axes.reduceW then
    if spec.op.isNeChannelSupported then
      pure (.neChannelReduce, outDims)
    else
      throw s!"reduce {spec.op.name} over axis C (with W={spec.dims.w} > 1) is unsupported on weightless NE (supported: max, min, sum, mean)"
  else
    throw s!"reduce over axes '{spec.axes.name}' with W={spec.dims.w} > 1 requires a future transpose lowering"

-- ============================================================================
-- Tiling Structures & O(1) Deterministic Tile Choosers
-- ============================================================================

/-- Tiling plan for `pePool` (`0x003c = 0x10`). -/
structure PePoolPlan where
  k : Nat
  tileHeight : Nat
  direct : Bool
  srcStageBase : Nat
  resStageBase : Nat
  l2TaskPeak : Nat
  deriving Repr, BEq, Inhabited

/-- Tiling plan for `peReduce` (`0x003c = 0x50`). -/
structure PeReducePlan where
  k : Nat
  tileHeight : Nat
  direct : Bool
  srcStageBase : Nat
  resStageBase : Nat
  l2TaskPeak : Nat
  deriving Repr, BEq, Inhabited

/-- Tiling plan for weightless `nePool` or `neChannelReduce`. -/
structure NeWeightlessPlan where
  logNE : Nat := 4
  f : Nat := 4
  fat : Nat := 0
  shPref : Nat
  shMax : Nat
  tileHeight : Nat
  direct : Bool
  srcStageBase : Nat
  resStageBase : Nat
  l2TaskPeak : Nat
  deriving Repr, BEq, Inhabited

def NeWeightlessPlan.wu (p : NeWeightlessPlan) : Nat :=
  p.logNE - p.f - p.fat

def NeWeightlessPlan.stripWidth (p : NeWeightlessPlan) : Nat :=
  (128 <<< p.fat) >>> p.shPref


end Vane.Pool
