module

public import Vane.Spec.CoreFp16Sem

public section

/-!
# Semantic Relations (`Vane.Proofs.LayoutLift.Rels`)

TensorVal extensionality and the layout-relations (`StaticRel`, `SDCFRel`,
`Tr0321Rel`, `SliceC1Rel`, `TrChunkRel`, `QkvViewRel`, `Tr0132Rel`,
`SliceH2Rel`, `TrHWChunkRel`). Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

/-- Extensionality for `TensorVal α`. -/
theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hsh : t1.shape = t2.shape)
    (hdata : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1 with | mk s1 d1 =>
  cases t2 with | mk s2 d2 =>
  dsimp only at hsh hdata
  subst hsh
  congr 1; funext idx
  exact hdata idx.val idx.isLt idx.isLt

/-- Exact FP16 constant tensor semantics predicate for `staticMap`. -/
@[expose]
def StaticRel (sh : List Nat) (bs : ByteArray) (t : TensorVal CoreQuantScalar) : Prop :=
  bs.size = 2 * shapeProd sh ∧
  t.shape = sh ∧
  (∀ d ∈ sh, 0 < d) ∧
  ∀ (idx : Fin (shapeProd t.shape)),
    t.data idx = .fp16 ((f16BytesToWords bs).getD idx.val 0x0000)

/-- Exact tokens-first `[1, s, d]` ↔ channels-first `[1, d, 1, s]` transpose relation. -/
@[expose]
def SDCFRel {α : Type} (s d : Nat) (tSD tCF : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧
  tSD.shape = [1, s, d] ∧
  tCF.shape = [1, d, 1, s] ∧
  ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
    (h1 : di * s + si < shapeProd tCF.shape)
    (h2 : si * d + di < shapeProd tSD.shape),
    tCF.data ⟨di * s + si, h1⟩ = tSD.data ⟨si * d + di, h2⟩

/-- Exact `[1, d, 1, s]` → `[1, s, 1, d]` (`perm = #[0, 3, 2, 1]`) relation. -/
@[expose]
def Tr0321Rel {α : Type} (s d : Nat) (t4 t4t : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧
  t4.shape = [1, d, 1, s] ∧
  t4t.shape = [1, s, 1, d] ∧
  ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
    (h1 : si * d + di < shapeProd t4t.shape)
    (h2 : di * s + si < shapeProd t4.shape),
    t4t.data ⟨si * d + di, h1⟩ = t4.data ⟨di * s + si, h2⟩

/-- Exact axis-1 slice relation on `[1, d, 1, s]`. -/
@[expose]
def SliceC1Rel {α : Type} (off endOff d s : Nat) (t4 tSl : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧ off < endOff ∧ endOff ≤ d ∧
  t4.shape = [1, d, 1, s] ∧
  tSl.shape = [1, endOff - off, 1, s] ∧
  ∀ (ci si : Nat) (_hci : ci < endOff - off) (_hsi : si < s)
    (h1 : ci * s + si < shapeProd tSl.shape)
    (h2 : (off + ci) * s + si < shapeProd t4.shape),
    tSl.data ⟨ci * s + si, h1⟩ = t4.data ⟨(off + ci) * s + si, h2⟩

/-- Exact transposed chunk relation on `[1, d, 1, s]` → `[1, s, 1, endOff - off]`. -/
@[expose]
def TrChunkRel {α : Type} (off endOff d s : Nat) (t4 tTr : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧ off < endOff ∧ endOff ≤ d ∧
  t4.shape = [1, d, 1, s] ∧
  tTr.shape = [1, s, 1, endOff - off] ∧
  ∀ (si ci : Nat) (_hsi : si < s) (_hci : ci < endOff - off)
    (h1 : si * (endOff - off) + ci < shapeProd tTr.shape)
    (h2 : (off + ci) * s + si < shapeProd t4.shape),
    tTr.data ⟨si * (endOff - off) + ci, h1⟩ = t4.data ⟨(off + ci) * s + si, h2⟩

/-- Exact 4D tokens-first `[1, s, a, b]` view of contiguous channel slice `[off, off + a * b)`
    of channels-first `[1, f, 1, s]` tensor `tCF`:
    `t4[0, si, ai, bi] = tCF[0, off + ai * b + bi, 0, si]`. -/
@[expose]
def QkvViewRel {α : Type} (s f off a b : Nat) (tCF t4 : TensorVal α) : Prop :=
  0 < s ∧ 0 < f ∧ 0 < a ∧ 0 < b ∧ off + a * b ≤ f ∧
  tCF.shape = [1, f, 1, s] ∧
  t4.shape = [1, s, a, b] ∧
  ∀ (si ai bi : Nat) (_hsi : si < s) (_hai : ai < a) (_hbi : bi < b)
    (h1 : (si * a + ai) * b + bi < shapeProd t4.shape)
    (h2 : (off + (ai * b + bi)) * s + si < shapeProd tCF.shape),
    t4.data ⟨(si * a + ai) * b + bi, h1⟩ = tCF.data ⟨(off + (ai * b + bi)) * s + si, h2⟩

/-- Exact `[1, c, w, s]` → `[1, c, s, w]` (`perm = #[0, 1, 3, 2]`) transpose relation. -/
@[expose]
def Tr0132Rel {α : Type} (c w s : Nat) (tSrc tTr : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧
  tSrc.shape = [1, c, w, s] ∧
  tTr.shape = [1, c, s, w] ∧
  ∀ (ci si wi : Nat) (_hci : ci < c) (_hsi : si < s) (_hwi : wi < w)
    (h1 : (ci * s + si) * w + wi < shapeProd tTr.shape)
    (h2 : (ci * w + wi) * s + si < shapeProd tSrc.shape),
    tTr.data ⟨(ci * s + si) * w + wi, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + si, h2⟩

/-- Exact axis-2 slice `[off, endOff)` of `transpose #[0, 1, 3, 2]` of `tSrc : [1, c, w, s]`. -/
@[expose]
def SliceH2Rel {α : Type} (c w s off endOff : Nat) (tSrc tSl : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧ off < endOff ∧ endOff ≤ s ∧
  tSrc.shape = [1, c, w, s] ∧
  tSl.shape = [1, c, endOff - off, w] ∧
  ∀ (ci ri wi : Nat) (_hci : ci < c) (_hri : ri < endOff - off) (_hwi : wi < w)
    (h1 : (ci * (endOff - off) + ri) * w + wi < shapeProd tSl.shape)
    (h2 : (ci * w + wi) * s + (off + ri) < shapeProd tSrc.shape),
    tSl.data ⟨(ci * (endOff - off) + ri) * w + wi, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + (off + ri), h2⟩

/-- Exact axis-3 slice `[off, endOff)` of `tSrc : [1, c, w, s]` (produced by `transpose #[0, 1, 3, 2]`
    of a `SliceH2Rel` slice). -/
@[expose]
def TrHWChunkRel {α : Type} (c w s off endOff : Nat) (tSrc tCh : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧ off < endOff ∧ endOff ≤ s ∧
  tSrc.shape = [1, c, w, s] ∧
  tCh.shape = [1, c, w, endOff - off] ∧
  ∀ (ci wi ri : Nat) (_hci : ci < c) (_hwi : wi < w) (_hri : ri < endOff - off)
    (h1 : (ci * w + wi) * (endOff - off) + ri < shapeProd tCh.shape)
    (h2 : (ci * w + wi) * s + (off + ri) < shapeProd tSrc.shape),
    tCh.data ⟨(ci * w + wi) * (endOff - off) + ri, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + (off + ri), h2⟩

theorem shapeProd_1_a_b (a b : Nat) : shapeProd [1, a, b] = a * b := by
  simp [shapeProd]

theorem shapeProd_1_a_1_b (a b : Nat) : shapeProd [1, a, 1, b] = a * b := by
  simp [shapeProd]

theorem shapeProd_1_a_b_c (a b c : Nat) : shapeProd [1, a, b, c] = a * (b * c) := by
  simp [shapeProd]

end Vane.Proofs
