module

public import Vane.Pe
public import Vane.Spec.Machine

@[expose] public section

/-!
# Shared tensor layout, broadcast, and PE opcode primitives (spec-owned)

Leaf specification module defining the 3D tensor model (`Tensor`), fp16 surface layout matching
`Vane.Program.makeFp16Surface` (`surfRow`, `surfPlane`, `surfSpan`, `surfOffset`, `elem`,
`surfaceOf`), broadcast helpers (`bcastDims`, `BcastValid`, `Tensor.bget`, `bcastCompatible`),
4D shape parsing (`parseDims4D?`), and `peBinOpToMachine`.

Does not import `Vane.Backend.SyncAndEmit`, so backend validators and specs share the exact same
primitives with no duplication.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Pe
open Vane.Spec.Machine

/-- Pure mathematical 3D `(C, H, W)` tensor over an abstract scalar type `α`. -/
abbrev Tensor (α : Type) (d : TensorDims) : Type :=
  Fin d.c → Fin d.h → Fin d.w → α

/-- fp16 surface row stride in bytes (`alignUp (2 * W) 64`, matching `makeFp16Surface`). -/
def surfRow (d : TensorDims) : Nat :=
  alignUp (2 * d.w) 64

/-- fp16 surface plane stride in bytes (`H * surfRow d`). -/
def surfPlane (d : TensorDims) : Nat :=
  d.h * surfRow d

/-- fp16 surface total byte span (`C * surfPlane d`). -/
def surfSpan (d : TensorDims) : Nat :=
  d.c * surfPlane d

/-- Byte offset of element `(ch, r, col)` in a surface of shape `d`. -/
def surfOffset (d : TensorDims) (ch r col : Nat) : Nat :=
  ch * surfPlane d + r * surfRow d + 2 * col

/-- Read element `(ch, r, col)` from a `Machine.Surface α` laid out with shape `d`. -/
def elem {α : Type} (d : TensorDims) (s : Machine.Surface α)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) : Option α :=
  s.getD (surfOffset d ch.val r.val col.val / 2) none

/-- Encode a `Tensor α d` into a `Machine.Surface α` with `makeFp16Surface` strides
    (`none` in 64-byte row padding cells). -/
def surfaceOf {α : Type} (d : TensorDims) (t : Tensor α d) : Machine.Surface α :=
  Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if h : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (t ⟨ch, h.1⟩ ⟨r, h.2.1⟩ ⟨xb / 2, h.2.2⟩)
    else
      none

/-- Per-axis broadcasted output shape of two 3D tensors. -/
def bcastDims (d1 d2 : TensorDims) : TensorDims :=
  { c := max d1.c d2.c, h := max d1.h d2.h, w := max d1.w d2.w }

/-- Side condition that `d` has positive extents and broadcasts axis-wise into `out`. -/
def BcastValid (d out : TensorDims) : Prop :=
  0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧
  (d.c = 1 ∨ d.c = out.c) ∧ (d.h = 1 ∨ d.h = out.h) ∧ (d.w = 1 ∨ d.w = out.w)

/-- Read element `(ch, r, col)` of an `out`-shaped broadcast view of `t : Tensor α d`. -/
def Tensor.bget {α : Type} {d out : TensorDims} (t : Tensor α d) (hb : BcastValid d out)
    (ch : Fin out.c) (r : Fin out.h) (col : Fin out.w) : α :=
  t
    ⟨Machine.bcastIdx d.c ch.val, by
      unfold Machine.bcastIdx
      split
      · exact hb.1
      · next hne =>
        have hne' : d.c ≠ 1 := by simpa using hne
        have heq : d.c = out.c := hb.2.2.2.1.resolve_left hne'
        omega⟩
    ⟨Machine.bcastIdx d.h r.val, by
      unfold Machine.bcastIdx
      split
      · exact hb.2.1
      · next hne =>
        have hne' : d.h ≠ 1 := by simpa using hne
        have heq : d.h = out.h := hb.2.2.2.2.1.resolve_left hne'
        omega⟩
    ⟨Machine.bcastIdx d.w col.val, by
      unfold Machine.bcastIdx
      split
      · exact hb.2.2.1
      · next hne =>
        have hne' : d.w ≠ 1 := by simpa using hne
        have heq : d.w = out.w := hb.2.2.2.2.2.resolve_left hne'
        omega⟩

/-- Convert a PE binary opcode from `Vane.Pe` to `Vane.Spec.Machine.BinaryOp`. -/
def peBinOpToMachine : PeBinOp → Machine.BinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .max => .max
  | .min => .min

/-- Parse a positive batch-1 4D shape `#[1, C, H, W]` into `TensorDims`. -/
def parseDims4D? (shape : Array Nat) : Option TensorDims :=
  match shape.toList with
  | [1, c, h, w] =>
    if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | _ => none

/-- Decidable check that `xDims` and `zDims` broadcast cleanly into `outDims`. -/
def bcastCompatible (xDims zDims outDims : TensorDims) : Bool :=
  outDims.c == max xDims.c zDims.c &&
  outDims.h == max xDims.h zDims.h &&
  outDims.w == max xDims.w zDims.w &&
  (xDims.c == 1 || xDims.c == outDims.c) &&
  (xDims.h == 1 || xDims.h == outDims.h) &&
  (xDims.w == 1 || xDims.w == outDims.w) &&
  (zDims.c == 1 || zDims.c == outDims.c) &&
  (zDims.h == 1 || zDims.h == outDims.h) &&
  (zDims.w == 1 || zDims.w == outDims.w)

end Vane.Spec
