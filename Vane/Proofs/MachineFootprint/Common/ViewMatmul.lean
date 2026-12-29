module

import Vane.Proofs.MachineFootprint.Common.Core
import Vane.Proofs.MachineFootprint.Common.PeReduce
public import Vane.Spec.Machine
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-! # MachineFootprint Common Infrastructure — `ViewMatmul` (`Vane.Proofs.MachineFootprint.Common.ViewMatmul`)

Generalized 4D NE View & dynamic runtime-kernel NE MatMul port/eval helpers, plus generic buffer lemmas; third submodule of `Vane.Proofs.MachineFootprint.Common`. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers

private theorem opt_ite_none {α : Type} {c : Prop} [Decidable c] {e : Option α} {v : α}
    (h : (if c then none else e) = some v) : ¬c ∧ e = some v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · exact ⟨hc, by simpa only [hc, ↓reduceIte] using h⟩

private theorem opt_ite_some {α : Type} {c : Prop} [Decidable c] {x v : α}
    (h : (if c then some x else none) = some v) : c ∧ x = v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; cases h

-- ============================================================================
-- 1c. Generalized 4D NE View & Dynamic Runtime-Kernel NE MatMul Port/Eval Helpers
-- ============================================================================

theorem allCoords_4d_eq (batchN c h w : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    ((List.range batchN).all fun ni => (List.range c).all fun ch =>
      (List.range h).all fun y => (List.range w).all fun x => f ni ch y x) =
    allCoords (batchN * c) h w (fun nc y x => f (nc / c) (nc % c) y x) := by
  unfold allCoords
  exact list_all_range_mul batchN c (fun ni ch => (List.range h).all fun y => (List.range w).all fun x => f ni ch y x)

/-- Validated alignment and stride invariant for a 4D `NeViewSrcPort`. -/
@[expose] def neViewSrcStridesOk (p : NeViewSrcPort) (batchN c _h w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ batchN = 1 ∧ p.nStride = 0 ∧
    p.cStride = 2 * alignUp w 8 ∧ p.hStride = c * p.cStride
  else
    p.target ≠ .l2 ∧ p.hStride % 64 = 0 ∧ p.cStride % 64 = 0 ∧ p.nStride % 64 = 0

theorem neViewSrc_offset_even {p : NeViewSrcPort} {batchN c h w : Nat}
    (hs : neViewSrcStridesOk p batchN c h w) (ni ch y x : Nat) :
    p.offset ni ch y x % 2 = 0 := by
  unfold NeViewSrcPort.offset neViewSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hc2, hh2⟩ : p.nStride % 2 = 0 ∧ p.cStride % 2 = 0 ∧ p.hStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · rcases hrest with ⟨_, hh, hc, hn⟩
      exact ⟨mod2_of_mod64 hn, mod2_of_mod64 hc, mod2_of_mod64 hh⟩
    · rcases hrest with ⟨_, _, hn0, hc, hh⟩
      have hc2 : p.cStride % 2 = 0 := hc ▸ Nat.mul_mod_right 2 _
      exact ⟨by rw [hn0], hc2, hh ▸ mul_mod2_zero hc2⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb)
      (mul_mod2_zero hn2)) (mul_mod2_zero hc2)) (mul_mod2_zero hh2))
    (Nat.mul_mod_right 2 x)

theorem neViewSrc_offset_in_extent {p : NeViewSrcPort} {batchN c h w ni ch y x : Nat}
    (hs : neViewSrcStridesOk p batchN c h w)
    (hn : ni < batchN) (hc : ch < c) (hh : y < h) (hx : x < w) :
    p.base ≤ p.offset ni ch y x ∧ p.offset ni ch y x + 1 < p.base + p.extent batchN c h w := by
  unfold NeViewSrcPort.offset NeViewSrcPort.extent neViewSrcStridesOk at *
  rcases hs with ⟨_, hrest⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · have hle : ni * p.nStride + ch * p.cStride + y * p.hStride ≤
        (batchN - 1) * p.nStride + (c - 1) * p.cStride + (h - 1) * p.hStride :=
      Nat.add_le_add (Nat.add_le_add (mul_le_pred_mul (s := p.nStride) hn)
        (mul_le_pred_mul (s := p.cStride) hc)) (mul_le_pred_mul (s := p.hStride) hh)
    have hlt := add_lt_of_le_lt hle (two_mul_add_one_lt hx)
    have hlt' : ni * p.nStride + ch * p.cStride + y * p.hStride + 2 * x + 1 <
        2 * w + (h - 1) * p.hStride + (c - 1) * p.cStride + (batchN - 1) * p.nStride := by
      rw [Nat.add_assoc _ (2 * x) 1]
      refine Nat.lt_of_lt_of_eq hlt ?_
      rw [Nat.add_comm ((batchN - 1) * p.nStride) ((c - 1) * p.cStride),
          Nat.add_right_comm ((c - 1) * p.cStride) ((batchN - 1) * p.nStride),
          Nat.add_comm ((c - 1) * p.cStride) ((h - 1) * p.hStride),
          Nat.add_right_comm ((h - 1) * p.hStride + (c - 1) * p.cStride) ((batchN - 1) * p.nStride),
          Nat.add_comm _ (2 * w), Nat.add_assoc (2 * w), Nat.add_assoc (2 * w), ← Nat.add_assoc (2 * w)]
    exact Nat.lt_of_lt_of_le hlt' (alignUp_ge _ 64)
  · rcases hrest with ⟨_, _, hn0, hcE, hhE⟩
    have hw2 : 2 * x + 1 < p.cStride :=
      Nat.lt_of_lt_of_le (two_mul_add_one_lt hx) (hcE ▸ Nat.mul_le_mul_left 2 (alignUp_ge w 8))
    have h1 : ch * p.cStride + (2 * x + 1) < p.hStride :=
      hhE ▸ ProofHelpers.mul_add_lt_mul hc hw2
    have h2 : y * p.hStride + (ch * p.cStride + (2 * x + 1)) < h * p.hStride :=
      ProofHelpers.mul_add_lt_mul hh h1
    rw [hn0, Nat.mul_zero, Nat.zero_add]
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.add_left_comm, Nat.add_assoc] using h2) (alignUp_ge _ 64)

/-- Validated alignment and non-overlap stride invariant for a 4D `NeViewDstPort`. -/
@[expose] def neViewDstStridesOk (p : NeViewDstPort) (batchN outC h outW : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ batchN = 1 ∧ p.axisOrder = .chn ∧ p.nStride = 0 ∧
    p.cStride = 2 * alignUp outW 8 ∧ p.hStride = outC * p.cStride
  else
    p.target ≠ .l2 ∧ p.hStride % 64 = 0 ∧ p.cStride % 64 = 0 ∧ p.nStride % 64 = 0 ∧
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true

theorem neViewDst_base_ext_even {p : NeViewDstPort} {batchN outC h outW : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW) :
    (p.base + p.extent batchN outC h outW) % 2 = 0 := by
  have he : p.extent batchN outC h outW % 64 = 0 := by
    unfold NeViewDstPort.extent; cases p.isL2 <;> exact alignUp_dvd_64 _
  exact add_mod2_zero (mod2_of_mod64 hs.1) (mod2_of_mod64 he)

private theorem neView_unpack_bounds (p : NeViewDstPort) (batchN outC h vc vb va ni oc y : Nat)
    (hc : vc < (p.orderedAxes batchN outC h).2.2.2.2.1)
    (hb : vb < (p.orderedAxes batchN outC h).2.2.1)
    (ha : va < (p.orderedAxes batchN outC h).1)
    (hv : p.axisOrder.unpack vc vb va = (ni, oc, y)) :
    ni < batchN ∧ oc < outC ∧ y < h := by
  cases p with
  | mk _ _ _ _ _ _ ord =>
    cases ord <;> (rcases hv with ⟨rfl, rfl, rfl⟩)
    · exact ⟨hc, hb, ha⟩
    · exact ⟨hc, ha, hb⟩
    · exact ⟨hb, hc, ha⟩
    · exact ⟨ha, hc, hb⟩
    · exact ⟨hb, ha, hc⟩
    · exact ⟨ha, hb, hc⟩

theorem neViewDst_coordOf_bounds {p : NeViewDstPort} {batchN outC h outW b ni oc y ox : Nat}
    (hEq : p.coordOf batchN outC h outW b = some (ni, oc, y, ox)) :
    ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW := by
  unfold NeViewDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  dsimp only at hEq
  obtain ⟨⟨hc, hb, ha, _, hox⟩, hv⟩ := opt_ite_some hEq
  rcases Prod.mk.inj hv with ⟨hni, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hoc, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨hy, hoxEq⟩
  obtain ⟨h1, h2, h3⟩ := neView_unpack_bounds p batchN outC h _ _ _ ni oc y hc hb ha
    (Prod.ext hni (Prod.ext hoc hy))
  exact ⟨h1, h2, h3, hoxEq ▸ hox⟩

theorem neViewDst_coordOf_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.coordOf batchN outC h outW b = none :=
  MachinePortHelpers.neViewDst_coordOf_disjoint hs hDisj

theorem neViewDst_inWrittenRow_false_of_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.inWrittenRow batchN outC h outW b = false :=
  MachinePortHelpers.neViewDst_inWrittenRow_false_of_disjoint hs hDisj

theorem writeNeViewDstRegion_val_congr (buf : Surface UInt16) (p : NeViewDstPort)
    (batchN outC h outW ext : Nat) {v1 v2 : Nat → Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW, v1 ni oc y ox = v2 ni oc y ox) :
    writeNeViewDstRegion buf p batchN outC h outW ext v1 =
    writeNeViewDstRegion buf p batchN outC h outW ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf batchN outC h outW (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨ni, oc, y, ox⟩
      obtain ⟨hni, hoc, hy, hox⟩ := neViewDst_coordOf_bounds hc
      exact hEq ni hni oc hoc y hy ox hox

theorem writeNeViewDstRegion_getD_outside (buf : Surface UInt16) {p : NeViewDstPort}
    {batchN outC h outW i : Nat} (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent batchN outC h outW ≤ 2 * i)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val).getD i none =
    buf.getD i none :=
  MachinePortHelpers.writeNeViewDstRegion_getD_outside buf hs hDisj val

theorem writeNeViewDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : NeViewDstPort} {batchN outC h outW : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent batchN outC h outW ≤ r.lo)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val) rs =
    writeNeViewDstRegion (poisonRanges buf rs) p batchN outC h outW (p.extent batchN outC h outW) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent batchN outC h outW) / 2)
    (fun b i => match p.coordOf batchN outC h outW (2 * i) with
      | some (ni, oc, y, ox) => val ni oc y ox
      | none => if p.inWrittenRow batchN outC h outW (2 * i) then none else b.getD i none)
    (fun r hr _ i hIn => by
      have hOut := out_of_interval_of_disj (hDisj r hr) hIn
      simp only [neViewDst_coordOf_disjoint hs hOut,
        neViewDst_inWrittenRow_false_of_disjoint hs hOut, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf batchN outC h outW _ <;> simp only [hEq])

theorem writeNeViewBuf_val_congr (st : ProgState) (p : NeViewDstPort) (batchN outC h outW : Nat)
    {v1 v2 : Nat → Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW, v1 ni oc y ox = v2 ni oc y ox) :
    st.writeNeViewBuf p batchN outC h outW v1 = st.writeNeViewBuf p batchN outC h outW v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) v1)
    (wr2 := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) v2)
    fun _ => writeNeViewDstRegion_val_congr _ _ _ _ _ _ _ hEq

theorem writeNeViewBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : NeViewDstPort}
    (hne : p.target ≠ .l2) (batchN outC h outW : Nat) (val : Nat → Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeNeViewBuf p batchN outC h outW val =
      (st.writeNeViewBuf p batchN outC h outW val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne
    (fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val)

theorem writeNeViewBuf_nonL2_l2 {st st' : ProgState} {p : NeViewDstPort}
    (hne : p.target ≠ .l2) {batchN outC h outW : Nat} {val : Nat → Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeNeViewBuf p batchN outC h outW val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne
    (wr := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val) hOk

theorem evalNeMatmulCell_read_congr {k : Nat} {scaleBits : UInt16}
    {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k scaleBits a1 b1 = evalNeMatmulCell k scaleBits a2 b2 :=
  MachinePortHelpers.evalNeMatmulCell_read_congr ha hb

/-- Validated alignment and stride invariant for a dynamic-kernel `NeMatmulKernPort`. -/
@[expose] def neMatmulKernStridesOk (p : NeMatmulKernPort) (b m k : Nat) : Prop :=
  p.base % 64 = 0 ∧ p.target ≠ .l2 ∧
  p.chunkSize = alignUp (2 * k) 64 ∧
  m * p.chunkSize ≤ p.batchStride ∧ p.batchStride % p.chunkSize = 0 ∧
  (b ≤ 1 → p.batchStride = m * p.chunkSize)

theorem neMatmulKern_offset_even {p : NeMatmulKernPort} {b m k : Nat}
    (hs : neMatmulKernStridesOk p b m k) (bi mi ki : Nat) :
    p.offset bi mi ki % 2 = 0 := by
  unfold NeMatmulKernPort.offset neMatmulKernStridesOk at *
  rcases hs with ⟨hb, _, hcs, _, hbsMod, _⟩
  have hcs2 : p.chunkSize % 2 = 0 := mod2_of_mod64 (hcs ▸ alignUp_dvd_64 (2 * k))
  have hbs2 : p.batchStride % 2 = 0 := mod_of_mod_dvd hbsMod hcs2
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb) (mul_mod2_zero hbs2)) (mul_mod2_zero hcs2))
    (Nat.mul_mod_right 2 ki)

theorem neMatmulKern_offset_in_batch {p : NeMatmulKernPort} {b m k bi mi ki : Nat}
    (hs : neMatmulKernStridesOk p b m k) (hmi : mi < m) (hki : ki < k) :
    p.base + bi * p.batchStride ≤ p.offset bi mi ki ∧
    p.offset bi mi ki + 2 ≤ p.base + bi * p.batchStride + m * p.chunkSize := by
  unfold NeMatmulKernPort.offset neMatmulKernStridesOk at *
  rcases hs with ⟨_, _, hcs, _, _, _⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
  rw [Nat.add_assoc (p.base + bi * p.batchStride), Nat.add_assoc (p.base + bi * p.batchStride)]
  apply Nat.add_le_add_left
  have h1 : mi * p.chunkSize + (2 * ki + 2) ≤ (mi + 1) * p.chunkSize := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans (two_mul_add_two_le hki) (hcs ▸ alignUp_ge (2 * k) 64)) _
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hmi)

theorem neMatmulKern_offset_in_extent {p : NeMatmulKernPort} {b m k bi mi ki : Nat}
    (hs : neMatmulKernStridesOk p b m k) (hbi : bi < b) (hmi : mi < m) (hki : ki < k) :
    p.base ≤ p.offset bi mi ki ∧ p.offset bi mi ki + 2 ≤ p.base + p.extent b m := by
  obtain ⟨h1, h2⟩ := neMatmulKern_offset_in_batch (bi := bi) hs hmi hki
  unfold NeMatmulKernPort.extent
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.le_trans h2 ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (mul_le_pred_mul hbi) p.base) _

/-- Validated alignment and stride invariant for an `NeMatmulSrcPort`. -/
@[expose] def neMatmulSrcStridesOk (p : NeMatmulSrcPort) (_b k n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.kStride = 2 * alignUp n 8 ∧ p.nStride = k * p.kStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.kStride ∧ p.kStride % 64 = 0 ∧
    k * p.kStride ≤ p.nStride ∧ p.nStride % 64 = 0

theorem neMatmulSrc_offset_even {p : NeMatmulSrcPort} {b k n : Nat}
    (hs : neMatmulSrcStridesOk p b k n) (bi ki ni : Nat) :
    p.offset bi ki ni % 2 = 0 := by
  unfold NeMatmulSrcPort.offset neMatmulSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hk2⟩ : p.nStride % 2 = 0 ∧ p.kStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · exact ⟨mod2_of_mod64 hrest.2.2.2.2, mod2_of_mod64 hrest.2.2.1⟩
    · have hk2 : p.kStride % 2 = 0 := hrest.2.1 ▸ Nat.mul_mod_right 2 _
      exact ⟨hrest.2.2 ▸ mul_mod2_zero hk2, hk2⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb) (mul_mod2_zero hn2)) (mul_mod2_zero hk2))
    (Nat.mul_mod_right 2 ni)

theorem neMatmulSrc_offset_in_extent {p : NeMatmulSrcPort} {b k n bi ki ni : Nat}
    (hs : neMatmulSrcStridesOk p b k n) (hbi : bi < b) (hki : ki < k) (hni : ni < n) :
    p.base ≤ p.offset bi ki ni ∧ p.offset bi ki ni + 1 < p.base + p.extent b k n := by
  unfold NeMatmulSrcPort.offset NeMatmulSrcPort.extent neMatmulSrcStridesOk at *
  rcases hs with ⟨_, hrest⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · have hlt := add_lt_of_le_lt (Nat.add_le_add (mul_le_pred_mul (s := p.nStride) hbi)
      (mul_le_pred_mul (s := p.kStride) hki))
      (Nat.lt_of_lt_of_le (two_mul_add_one_lt hni) (alignUp_ge (2 * n) 64))
    simpa only [Nat.add_assoc] using hlt
  · rcases hrest with ⟨_, hkE, hnE⟩
    have hn2 : 2 * ni + 1 < p.kStride :=
      Nat.lt_of_lt_of_le (two_mul_add_one_lt hni) (hkE ▸ Nat.mul_le_mul_left 2 (alignUp_ge n 8))
    have h1 : ki * p.kStride + (2 * ni + 1) < p.nStride :=
      hnE ▸ ProofHelpers.mul_add_lt_mul hki hn2
    have h2 : bi * p.nStride + (ki * p.kStride + (2 * ni + 1)) < b * p.nStride :=
      ProofHelpers.mul_add_lt_mul hbi h1
    have h2' : bi * p.nStride + ki * p.kStride + 2 * ni + 1 < b * (k * (2 * alignUp n 8)) := by
      rw [← hkE, ← hnE]; simpa only [Nat.add_assoc] using h2
    exact Nat.lt_of_lt_of_le h2' (alignUp_ge _ 64)

/-- Validated alignment and stride invariant for an `NeMatmulDstPort`. -/
@[expose] def neMatmulDstStridesOk (p : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.mStride = 2 * alignUp n 8 ∧ p.nStride = m * p.mStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.mStride ∧ p.mStride % 64 = 0 ∧
    m * p.mStride ≤ p.nStride ∧ p.nStride % 64 = 0

/-- Cell-level write-footprint predicate for `NeMatmulDstPort`: exact cells modified by
    `writeNeMatmulDstRegion` (enabling per-batch DRAM footprint soundness when `outNSt > m * rowBN`). -/
@[expose] def neMatmulDstTouchesCell (p : NeMatmulDstPort) (b m n i : Nat) : Prop :=
  if p.isL2 then
    p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent b m n
  else
    p.base ≤ 2 * i ∧
    let j := 2 * i - p.base
    j / p.nStride < b ∧ j % p.nStride / p.mStride < m ∧ j % p.nStride % p.mStride < alignUp (2 * n) 64

theorem neMatmulDst_base_ext_even {p : NeMatmulDstPort} {b m n : Nat}
    (hs : neMatmulDstStridesOk p b m n) :
    (p.base + p.extent b m n) % 2 = 0 :=
  MachinePortHelpers.neMatmulDst_base_ext_even hs

theorem neMatmulDst_coordOf_bounds {p : NeMatmulDstPort} {b m n byteOff bi mi ni : Nat}
    (hEq : p.coordOf b m n byteOff = some (bi, mi, ni)) :
    bi < b ∧ mi < m ∧ ni < n := by
  unfold NeMatmulDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  dsimp only at hEq
  obtain ⟨hc, hv⟩ := opt_ite_some hEq
  cases hv; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩

theorem neMatmulDst_coordOf_none_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.coordOf b m n (2 * i) = none :=
  MachinePortHelpers.neMatmulDst_coordOf_none_of_not_touches hs hNot

theorem neMatmulDst_inWrittenRow_false_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.inWrittenRow b m n (2 * i) = false :=
  MachinePortHelpers.neMatmulDst_inWrittenRow_false_of_not_touches hNot

theorem neMatmulDst_touches_in_extent {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hT : neMatmulDstTouchesCell p b m n i) :
    p.base ≤ 2 * i ∧ 2 * i + 2 ≤ p.base + p.extent b m n :=
  MachinePortHelpers.neMatmulDst_touches_in_extent hs
    (hT : MachinePortHelpers.neMatmulDstTouchesCell p b m n i)

theorem neMatmulDst_touches_in_batch {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hDma : p.isL2 = false) (hPl : p.mStride = alignUp (2 * n) 64)
    (hT : neMatmulDstTouchesCell p b m n i) :
    let bi := (2 * i - p.base) / p.nStride
    bi < b ∧ p.base + bi * p.nStride ≤ 2 * i ∧
    2 * i + 2 ≤ p.base + bi * p.nStride + m * alignUp (2 * n) 64 := by
  unfold neMatmulDstTouchesCell at hT
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hT
  rcases hT with ⟨hge, hbi, hmi, hxb⟩
  have hdm1 := Nat.div_add_mod (2 * i - p.base) p.nStride
  rw [Nat.mul_comm p.nStride] at hdm1
  have hModLt : (2 * i - p.base) % p.nStride < m * alignUp (2 * n) 64 := by
    rw [← hPl] at hxb ⊢
    exact div_mod_lt_mul1 hmi (Nat.lt_of_le_of_lt (Nat.zero_le _) hxb)
  have hbaseLe : p.base + (2 * i - p.base) / p.nStride * p.nStride ≤ 2 * i := by
    have hle : (2 * i - p.base) / p.nStride * p.nStride ≤ 2 * i - p.base :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm1)
    simpa only [Nat.add_sub_of_le hge] using Nat.add_le_add_left hle p.base
  have hltEnd : 2 * i < p.base + (2 * i - p.base) / p.nStride * p.nStride + m * alignUp (2 * n) 64 := by
    have h1 := Nat.add_lt_add_left hModLt (p.base + (2 * i - p.base) / p.nStride * p.nStride)
    rwa [Nat.add_assoc, hdm1, Nat.add_sub_of_le hge] at h1
  have hn64 : p.nStride % 64 = 0 := by
    unfold neMatmulDstStridesOk at hs; simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hs; exact hs.2.2.2.2.2
  have hevB : (p.base + (2 * i - p.base) / p.nStride * p.nStride + m * alignUp (2 * n) 64) % 2 = 0 :=
    add_mod2_zero
      (add_mod2_zero (mod2_of_mod64 hs.1) (mul_mod2_zero (mod2_of_mod64 hn64)))
      (mul_mod2_zero (mod2_of_mod64 (alignUp_dvd_64 (2 * n))))
  exact ⟨hbi, hbaseLe, two_mul_add_two_le_of_lt_even hevB hltEnd⟩

theorem writeNeMatmulDstRegion_val_congr (buf : Surface UInt16) (p : NeMatmulDstPort)
    (b m n ext : Nat) {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ bi < b, ∀ mi < m, ∀ ni < n, v1 bi mi ni = v2 bi mi ni) :
    writeNeMatmulDstRegion buf p b m n ext v1 = writeNeMatmulDstRegion buf p b m n ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf b m n (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨bi, mi, ni⟩
      obtain ⟨hbi, hmi, hni⟩ := neMatmulDst_coordOf_bounds hc
      exact hEq bi hbi mi hmi ni hni

theorem writeNeMatmulDstRegion_getD_outside (buf : Surface UInt16) {p : NeMatmulDstPort}
    {b m n i : Nat} (hs : neMatmulDstStridesOk p b m n)
    (hNot : ¬ neMatmulDstTouchesCell p b m n i)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf p b m n (p.extent b m n) val).getD i none = buf.getD i none :=
  MachinePortHelpers.writeNeMatmulDstRegion_getD_outside buf hs hNot val

theorem writeNeMatmulDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : NeMatmulDstPort} {b m n : Nat} (hs : neMatmulDstStridesOk p b m n)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent b m n ≤ r.lo)
    (val : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeNeMatmulDstRegion buf p b m n (p.extent b m n) val) rs =
    writeNeMatmulDstRegion (poisonRanges buf rs) p b m n (p.extent b m n) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent b m n) / 2)
    (fun buf' i => match p.coordOf b m n (2 * i) with
      | some (bi, mi, ni) => val bi mi ni
      | none => if p.inWrittenRow b m n (2 * i) then none else buf'.getD i none)
    (fun r hr _ i hIn => by
      have hNotT : ¬ neMatmulDstTouchesCell p b m n i := fun hT => by
        obtain ⟨h1, h2⟩ := neMatmulDst_touches_in_extent hs hT
        exact (out_of_interval_of_disj (hDisj r hr) hIn).elim
          (Nat.not_lt.mpr h1)
          (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.two_pos) h2))
      simp only [neMatmulDst_coordOf_none_of_not_touches hs hNotT,
        neMatmulDst_inWrittenRow_false_of_not_touches hNotT, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf b m n _ <;> simp only [hEq])

theorem writeNeMatmulBuf_val_congr (st : ProgState) (p : NeMatmulDstPort) (b m n : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ bi < b, ∀ mi < m, ∀ ni < n, v1 bi mi ni = v2 bi mi ni) :
    st.writeNeMatmulBuf p b m n v1 = st.writeNeMatmulBuf p b m n v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) v1)
    (wr2 := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) v2)
    fun _ => writeNeMatmulDstRegion_val_congr _ _ _ _ _ _ hEq

theorem writeNeMatmulBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : NeMatmulDstPort}
    (hne : p.target ≠ .l2) (b m n : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeNeMatmulBuf p b m n val =
      (st.writeNeMatmulBuf p b m n val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) val)

theorem writeNeMatmulBuf_nonL2_l2 {st st' : ProgState} {p : NeMatmulDstPort}
    (hne : p.target ≠ .l2) {b m n : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeNeMatmulBuf p b m n val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) val) hOk

theorem readBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) :
    ({ st with l2 := l2' }).readBuf tgt = st.readBuf tgt := by
  cases tgt with
  | l2 => exact absurd rfl hne
  | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl

theorem writeBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (p : MemPort) (c h w : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeBuf tgt p c h w val =
      (st.writeBuf tgt p c h w val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writeRegion buf p c h w (p.extent c h w) val)

theorem writeBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {p : MemPort} {c h w : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeBuf tgt p c h w val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writeRegion buf p c h w (p.extent c h w) val) hOk


end Vane.Proofs
