module

public import Vane.Ane.Types
public import Vane.Program
public import Vane.Spec.Machine

@[expose] public section

/-!
# Shared single-node Planar Engine `AneProgram` descriptor and semantics (spec-owned)

Leaf specification module defining the 3D tensor model, fp16 surface layout matching
`Vane.Program.makeFp16Surface`, the decidable single-node PE extractor `extractSinglePeAne?`,
and exact elementwise semantics `peAneSem`.

Does not import `Vane.Backend.SyncAndEmit`, so both `Vane.Backend.ValidatePe` and
`Vane.Spec.FrozenBackendPe` share the exact same descriptor and extractor with no duplication.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Pe
open Vane.Ane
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

/-- Spec semantics of a one-source PE chain (`inScale`, then `bias`, then `scale`). -/
def peChainSem {α : Type} [PeScalar α] {d : TensorDims}
    (inScale bias scale : Option UInt16) (x : Tensor α d) : Tensor α d :=
  fun ch r col =>
    Machine.chainApply
      (inScale.map fun h => PeScalar.const (f16ToF32Bits h))
      (bias.map fun h => PeScalar.const (f16ToF32Bits h))
      (scale.map fun h => PeScalar.const (f16ToF32Bits h))
      (x ch r col)

/-- Spec semantics of a two-source PE binary operation with `rev` and per-axis broadcast. -/
def peBinarySem {α : Type} [PeScalar α] {dx dz : TensorDims}
    (op : PeBinOp) (rev : Bool)
    (hx : BcastValid dx (bcastDims dx dz)) (hz : BcastValid dz (bcastDims dx dz))
    (x : Tensor α dx) (z : Tensor α dz) : Tensor α (bcastDims dx dz) :=
  fun ch r col =>
    let a := x.bget hx ch r col
    let b := z.bget hz ch r col
    if rev then (peBinOpToMachine op).apply b a
    else (peBinOpToMachine op).apply a b

/-- Exact rational value of a `Machine.F16Exact` dyadic number. -/
def ratOfExact (v : F16Exact) : Rat :=
  let m : Int := if v.neg then -(v.mag : Int) else (v.mag : Int)
  if v.exp ≥ 0 then
    Rat.ofInt (m * (2 ^ v.exp.toNat : Nat))
  else
    Rat.ofInt m / Rat.ofInt (2 ^ (-v.exp).toNat : Nat)

/-- Exact rational `PeScalar` instance (identity rounding and chain steps). -/
instance : PeScalar Rat where
  abs r := if r < 0 then -r else r
  mul := (· * ·)
  roundOut := id
  add := (· + ·)
  sub := (· - ·)
  max := max
  min := min
  const w := ratOfExact (F16Exact.ofReg w)
  step := id

/-- Spec-owned description of a single-node PE `AneProgram`. -/
inductive SinglePeAneDesc where
  | abs (dims : TensorDims)
  | square (dims : TensorDims)
  | chain (dims : TensorDims) (inScale bias scale : Option UInt16)
  | binary (op : PeBinOp) (rev : Bool) (xDims zDims : TensorDims)
  deriving Repr, BEq, DecidableEq

/-- Well-formedness invariant guaranteed by `extractSinglePeAne?`. -/
def SinglePeAneDesc.Valid : SinglePeAneDesc → Prop
  | .abs d => 0 < d.c ∧ 0 < d.h ∧ 0 < d.w
  | .square d => 0 < d.c ∧ 0 < d.h ∧ 0 < d.w
  | .chain d _ _ _ => 0 < d.c ∧ 0 < d.h ∧ 0 < d.w
  | .binary _ _ dx dz => BcastValid dx (bcastDims dx dz) ∧ BcastValid dz (bcastDims dx dz)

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

/-- Spec-owned extractor for single-node PE `AneProgram`s (1 node, 1 output, 4D `[1,C,H,W]`
    positive shapes, unary `abs`/`square`/`chain` or binary with broadcast, no donations). -/
def extractSinglePeAne? (prog : AneProgram) : Option SinglePeAneDesc :=
  if !prog.donations.isEmpty then none
  else match prog.graph.nodes.toList, prog.graph.outputs.toList with
  | [nd], [outId] =>
    match nd.outputs.toList with
    | [(outId', outTy)] =>
      if outId' != outId then none
      else match parseDims4D? outTy.shape with
      | none => none
      | some outDims =>
        match nd.op with
        | .pe (.unary op) _ =>
          match prog.graph.inputs.toList, nd.inputs.toList with
          | [(inId, _, inTy)], [inId'] =>
            if inId' != inId then none
            else match parseDims4D? inTy.shape with
            | some inDims =>
              if inDims != outDims then none
              else match op with
                | .abs => some (.abs outDims)
                | .square => some (.square outDims)
                | .chain inScale bias scale => some (.chain outDims inScale bias scale)
                | .binary .. => none
            | none => none
          | _, _ => none
        | .pe (.binary op rev) _ =>
          match prog.graph.inputs.toList, nd.inputs.toList with
          | [(xId, _, xTy), (zId, _, zTy)], [xId', zId'] =>
            if xId == zId || xId' != xId || zId' != zId then none
            else match parseDims4D? xTy.shape, parseDims4D? zTy.shape with
            | some xDims, some zDims =>
              if bcastCompatible xDims zDims outDims then
                some (.binary op rev xDims zDims)
              else none
            | _, _ => none
          | _, _ => none
        | _ => none
    | _ => none
  | _, _ => none

/-- Decidable predicate asserting `prog` is a single-node PE elementwise `AneProgram`. -/
def SinglePeAneProgram (prog : AneProgram) : Prop :=
  (extractSinglePeAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (SinglePeAneProgram prog) :=
  inferInstanceAs (Decidable ((extractSinglePeAne? prog).isSome = true))

/-- Extract the `SinglePeAneDesc` witnessed by `h : SinglePeAneProgram prog`. -/
def singlePeAneDesc (prog : AneProgram) (h : SinglePeAneProgram prog) : SinglePeAneDesc :=
  (extractSinglePeAne? prog).get h

private theorem parseDims4D_pos {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

theorem extractSinglePeAne_valid {prog : AneProgram} {desc : SinglePeAneDesc}
    (h : extractSinglePeAne? prog = some desc) : desc.Valid := by
  unfold extractSinglePeAne? at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i hout
            split at h
            · split at h
              · split at h
                · cases h
                · split at h
                  · split at h
                    · cases h
                    · split at h <;> cases h <;> exact parseDims4D_pos hout
                  · cases h
              · cases h
            · split at h
              · split at h
                · cases h
                · split at h
                  · rename_i hx hz
                    split at h
                    · rename_i hbc
                      cases h
                      have hxp := parseDims4D_pos hx
                      have hzp := parseDims4D_pos hz
                      unfold bcastCompatible at hbc
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
                      rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
                      refine ⟨⟨hxp.1, hxp.2.1, hxp.2.2, ?_, ?_, ?_⟩,
                              ⟨hzp.1, hzp.2.1, hzp.2.2, ?_, ?_, ?_⟩⟩
                      · simpa [bcastDims, hoc] using hxc
                      · simpa [bcastDims, hoh] using hxh
                      · simpa [bcastDims, how] using hxw
                      · simpa [bcastDims, hoc] using hzc
                      · simpa [bcastDims, hoh] using hzh
                      · simpa [bcastDims, how] using hzw
                    · cases h
                  · cases h
              · cases h
            · cases h
      · cases h
    · cases h

theorem singlePeAneDesc_valid (prog : AneProgram) (h : SinglePeAneProgram prog) :
    (singlePeAneDesc prog h).Valid :=
  extractSinglePeAne_valid (Option.some_get h).symm

/-- Output dimensions of a `SinglePeAneDesc`. -/
def SinglePeAneDesc.outDims : SinglePeAneDesc → TensorDims
  | .abs d => d
  | .square d => d
  | .chain d _ _ _ => d
  | .binary _ _ dx dz => bcastDims dx dz

/-- Input tensor tuple type of a `SinglePeAneDesc`. -/
def SinglePeAneDesc.Inputs (α : Type) : SinglePeAneDesc → Type
  | .abs d => Tensor α d
  | .square d => Tensor α d
  | .chain d _ _ _ => Tensor α d
  | .binary _ _ dx dz => Tensor α dx × Tensor α dz

/-- Convert input tensors into HWX input surfaces in graph-input order. -/
def SinglePeAneDesc.inputSurfaces {α : Type} :
    (desc : SinglePeAneDesc) → desc.Inputs α → Array (Machine.Surface α)
  | .abs d, x => #[surfaceOf d x]
  | .square d, x => #[surfaceOf d x]
  | .chain d _ _ _, x => #[surfaceOf d x]
  | .binary _ _ dx dz, (x, z) => #[surfaceOf dx x, surfaceOf dz z]

/-- Exact elementwise spec semantics of a validated `SinglePeAneDesc`. -/
def SinglePeAneDesc.sem {α : Type} [PeScalar α] :
    (desc : SinglePeAneDesc) → desc.Valid → desc.Inputs α →
    Fin desc.outDims.c → Fin desc.outDims.h → Fin desc.outDims.w → Option α
  | .abs _, _, x, ch, r, col => some (UnaryOp.abs.apply (x ch r col))
  | .square _, _, x, ch, r, col => some (UnaryOp.square.apply (x ch r col))
  | .chain _ inScale bias scale, _, x, ch, r, col =>
    some (peChainSem inScale bias scale x ch r col)
  | .binary op rev _ _, hv, (x, z), ch, r, col =>
    some (peBinarySem op rev hv.1 hv.2 x z ch r col)

/-- Output 3D dimensions of a `SinglePeAneProgram`. -/
def peAneOutDims (prog : AneProgram) (h : SinglePeAneProgram prog) : TensorDims :=
  (singlePeAneDesc prog h).outDims

/-- Input tensor(s) for a `SinglePeAneProgram`. -/
def PeAneInputs (α : Type) (prog : AneProgram) (h : SinglePeAneProgram prog) : Type :=
  (singlePeAneDesc prog h).Inputs α

/-- Input surfaces (in HWX input-surface order) for a `SinglePeAneProgram`. -/
def peAneInputSurfaces {α : Type} (prog : AneProgram) (h : SinglePeAneProgram prog)
    (xs : PeAneInputs α prog h) : Array (Machine.Surface α) :=
  (singlePeAneDesc prog h).inputSurfaces xs

/-- Exact elementwise spec semantics of a `SinglePeAneProgram`. -/
def peAneSem {α : Type} [PeScalar α] (prog : AneProgram) (h : SinglePeAneProgram prog)
    (xs : PeAneInputs α prog h)
    (ch : Fin (peAneOutDims prog h).c) (r : Fin (peAneOutDims prog h).h)
    (col : Fin (peAneOutDims prog h).w) : Option α :=
  (singlePeAneDesc prog h).sem (singlePeAneDesc_valid prog h) xs ch r col

end Vane.Spec
