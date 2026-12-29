module

import Vane.Proofs.MachineFootprint.Common.Core
public import Vane.Spec.Machine
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-! # MachineFootprint Common Infrastructure — `PeReduce` (`Vane.Proofs.MachineFootprint.Common.PeReduce`)

PE Reduce & NE Channel Reduce port/eval helpers; second submodule of `Vane.Proofs.MachineFootprint.Common`. -/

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
-- 1b. PE Reduce & NE Channel Reduce Port/Eval Helpers
-- ============================================================================

theorem list_all_range_mul (a b : Nat) (p : Nat → Nat → Bool) :
    ((List.range a).all fun i => (List.range b).all fun j => p i j) =
    (List.range (a * b)).all fun k => p (k / b) (k % b) := by
  cases b with
  | zero =>
    simp only [Nat.mul_zero, List.range_zero, List.all_nil]
    induction a with
    | zero => rfl
    | succ n ih => simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, ih]
  | succ b' =>
    have hb : 0 < b' + 1 := Nat.succ_pos b'
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h k hk
      exact h _ (Nat.div_lt_of_lt_mul (Nat.mul_comm a (b' + 1) ▸ hk)) _ (Nat.mod_lt k hb)
    · intro h i hi j hj
      have hRes := h (i * (b' + 1) + j) (ProofHelpers.mul_add_lt_mul hi hj)
      rwa [ProofHelpers.mul_add_div hj, ProofHelpers.mul_add_mod hj] at hRes

theorem allCoords_5d_eq (sN sC sH sD w : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    ((List.range sN).all fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range w).all fun x => f n c h d x) =
    allCoords (sN * sC) (sH * sD) w (fun nc hd x => f (nc / sC) (nc % sC) (hd / sD) (hd % sD) x) := by
  unfold allCoords
  rw [list_all_range_mul sN sC]
  apply list_all_congr; intro nc _
  exact list_all_range_mul sH sD (fun h d => (List.range w).all fun x => f (nc / sC) (nc % sC) h d x)

theorem evalPeReduceCell_read_congr
    {sH sD w : Nat} {kind : PeReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ h < sH, ∀ d < sD, ∀ x < w, r1 h d x = r2 h d x) :
    evalPeReduceCell sH sD w kind r1 = evalPeReduceCell sH sD w kind r2 :=
  MachinePortHelpers.evalPeReduceCell_read_congr heq

theorem evalNeChannelReducePixel_read_congr
    {cin oy ox : Nat} {kind : NeChannelReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ ch < cin, r1 ch oy ox = r2 ch oy ox) :
    evalNeChannelReducePixel cin kind r1 oy ox =
    evalNeChannelReducePixel cin kind r2 oy ox :=
  MachinePortHelpers.evalNeChannelReducePixel_read_congr heq

/-- Validated alignment and stride invariant for a 5D `PeRedSrcPort`. -/
@[expose] def peRedSrcStridesOk (p : PeRedSrcPort) (sN sC sH sD w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → 2 * alignUp w 8 ≤ p.cStride ∧ p.cStride % 16 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sH > 1 → 2 * alignUp w 8 ≤ p.hStride ∧ p.hStride % 16 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sD > 1 → 2 * alignUp w 8 ≤ p.dStride ∧ p.dStride % 16 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → 2 * alignUp w 8 ≤ p.nStride ∧ p.nStride % 16 = 0) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sH > 1 → alignUp (2 * w) 64 ≤ p.hStride ∧ p.hStride % 64 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sC > 1 → alignUp (2 * w) 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sD > 1 → alignUp (2 * w) 64 ≤ p.dStride ∧ p.dStride % 64 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → alignUp (2 * w) 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem alignUp8_ge_mf (n : Nat) : n ≤ alignUp n 8 :=
  alignUp_ge n 8

theorem peRedSrc_offset_even {p : PeRedSrcPort} {sN sC sH sD w : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w) (n c h d x : Nat) :
    p.offset n c h d x % 2 = 0 := by
  unfold PeRedSrcPort.offset peRedSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hc2, hh2, hd2⟩ :
      p.nStride % 2 = 0 ∧ p.cStride % 2 = 0 ∧ p.hStride % 2 = 0 ∧ p.dStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · rcases hrest with ⟨_, hh1, hh0, hc1, hc0, hd1, hd0, hn1, hn0⟩
      exact ⟨mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hn1 h).2) hn0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hc1 h).2) hc0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hh1 h).2) hh0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hd1 h).2) hd0⟩
    · rcases hrest with ⟨_, hc1, hc0, hh1, hh0, hd1, hd0, hn1, hn0⟩
      exact ⟨mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hn1 h).2) hn0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hc1 h).2) hc0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hh1 h).2) hh0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hd1 h).2) hd0⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb)
      (mul_mod2_zero hn2)) (mul_mod2_zero hc2)) (mul_mod2_zero hh2)) (mul_mod2_zero hd2))
    (Nat.mul_mod_right 2 x)

theorem peRedSrc_offset_in_extent {p : PeRedSrcPort} {sN sC sH sD w n c h d x : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w)
    (hn : n < sN) (hc : c < sC) (hh : h < sH) (hd : d < sD) (hx : x < w) :
    p.base ≤ p.offset n c h d x ∧ p.offset n c h d x + 1 < p.base + p.extent sN sC sH sD w := by
  have _ := hs
  unfold PeRedSrcPort.offset PeRedSrcPort.extent
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  have h1 := mul_le_pred_mul (s := p.nStride) hn
  have h2 := mul_le_pred_mul (s := p.cStride) hc
  have h3 := mul_le_pred_mul (s := p.hStride) hh
  have h4 := mul_le_pred_mul (s := p.dStride) hd
  have hsum : n * p.nStride + c * p.cStride + h * p.hStride + d * p.dStride + 2 * x + 1 <
      (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + 2 * w := by
    have h4a : n * p.nStride + c * p.cStride + h * p.hStride + d * p.dStride ≤
        (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride := by
      have hnc : n * p.nStride + c * p.cStride ≤ (sC - 1) * p.cStride + (sN - 1) * p.nStride :=
        Nat.add_comm ((sN - 1) * p.nStride) _ ▸ Nat.add_le_add h1 h2
      have h3a := Nat.add_le_add (Nat.add_le_add hnc h3) h4
      rw [Nat.add_right_comm ((sC - 1) * p.cStride) ((sN - 1) * p.nStride),
          Nat.add_right_comm (_ + _) ((sN - 1) * p.nStride)] at h3a
      exact h3a
    rw [Nat.add_assoc _ (2 * x) 1]
    exact add_lt_of_le_lt h4a (two_mul_add_one_lt hx)
  cases hL2 : p.isL2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + 2 * w ≤
        (sH - 1) * p.hStride + (sC - 1) * p.cStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + alignUp (2 * w) 64 := by
      rw [Nat.add_comm ((sH - 1) * p.hStride) ((sC - 1) * p.cStride)]
      exact Nat.add_le_add_left (alignUp_ge (2 * w) 64) _
    exact Nat.lt_of_lt_of_le hsum hle
  · simp only [↓reduceIte]
    exact Nat.lt_of_lt_of_le hsum (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (alignUp_ge w 8)) _)
      (alignUp_ge _ 64))

/-- Validated alignment and stride invariant for a 2D `PeRedDstPort`. -/
@[expose] def peRedDstStridesOk (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sC > 1 → 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem peRedDst_base_ext_even {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) : (p.base + p.extent sN sC) % 2 = 0 := by
  unfold PeRedDstPort.extent peRedDstStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · rcases hrest with ⟨_, hc1, hc0, hn1, hn0⟩
    have hc64 := mod_of_gt1_or_zero (fun h => (hc1 h).2) hc0
    have hn64 := mod_of_gt1_or_zero (fun h => (hn1 h).2) hn0
    exact add_mod2_zero (mod2_of_mod64 hb) (add_mod2_zero
      (add_mod2_zero (mul_mod2_zero (mod2_of_mod64 hc64)) (mul_mod2_zero (mod2_of_mod64 hn64))) rfl)
  · exact add_mod2_zero (mod2_of_mod64 hb) (mod2_of_mod64 (alignUp_dvd_64 _))

theorem peRedDst_coordOf_bounds {p : PeRedDstPort} {sN sC b n c : Nat}
    (hN : 0 < sN) (hC : 0 < sC)
    (hEq : p.coordOf sN sC b = some (n, c)) : n < sN ∧ c < sC := by
  unfold PeRedDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
  · obtain ⟨_, hv⟩ := opt_ite_some h; cases hv; exact ⟨hN, hC⟩
  · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
    · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hN, hc.1⟩
    · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
      · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1, hC⟩
      · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ h => ?_) <;>
        · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2⟩

private theorem peRedDst_l2_strides {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hL2 : p.isL2 = true) :
    (sC > 1 → p.cStride = 16) ∧ (sN > 1 → p.nStride = sC * 16) := by
  unfold peRedDstStridesOk at hs; simp only [hL2, ↓reduceIte] at hs
  exact ⟨hs.2.2.1, hs.2.2.2.2.1⟩

theorem peRedDst_inWrittenRow_false_of_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.inWrittenRow sN sC b = false :=
  (peRedDst_disjoint_outside hN hC (peRedDst_l2_strides hs) hDisj).2

theorem peRedDst_coordOf_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none :=
  (peRedDst_disjoint_outside hN hC (peRedDst_l2_strides hs) hDisj).1

theorem writePeRedDstRegion_val_congr (buf : Surface UInt16) (p : PeRedDstPort) (sN sC ext : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    writePeRedDstRegion buf p sN sC ext v1 = writePeRedDstRegion buf p sN sC ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf sN sC (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨n, c⟩
      obtain ⟨hn, hc'⟩ := peRedDst_coordOf_bounds hN hC hc
      exact hEq n hn c hc'

theorem writePeRedDstRegion_getD_outside (buf : Surface UInt16) {p : PeRedDstPort} {sN sC i : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent sN sC ≤ 2 * i)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD i none = buf.getD i none :=
  MachinePortHelpers.writePeRedDstRegion_getD_outside buf hN hC (peRedDst_l2_strides hs) hDisj val

theorem writePeRedDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent sN sC ≤ r.lo)
    (val : Nat → Nat → Option UInt16) :
    poisonRanges (writePeRedDstRegion buf p sN sC (p.extent sN sC) val) rs =
    writePeRedDstRegion (poisonRanges buf rs) p sN sC (p.extent sN sC) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent sN sC) / 2)
    (fun b i => match p.coordOf sN sC (2 * i) with
      | some (n, c) => val n c
      | none => if p.inWrittenRow sN sC (2 * i) then none else b.getD i none)
    (fun r hr _ i hIn => by
      have hOut := out_of_interval_of_disj (hDisj r hr) hIn
      simp only [peRedDst_coordOf_disjoint hs hN hC hOut,
        peRedDst_inWrittenRow_false_of_disjoint hs hN hC hOut, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf sN sC _ <;> simp only [hEq])

theorem writePeRedBuf_val_congr (st : ProgState) (p : PeRedDstPort) (sN sC : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    st.writePeRedBuf p sN sC v1 = st.writePeRedBuf p sN sC v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) v1)
    (wr2 := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) v2)
    fun _ => writePeRedDstRegion_val_congr _ _ _ _ _ hN hC hEq

theorem writePeRedBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : PeRedDstPort}
    (hne : p.target ≠ .l2) (sN sC : Nat) (val : Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writePeRedBuf p sN sC val =
      (st.writePeRedBuf p sN sC val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) val)

theorem writePeRedBuf_nonL2_l2 {st st' : ProgState} {p : PeRedDstPort}
    (hne : p.target ≠ .l2) {sN sC : Nat} {val : Nat → Nat → Option UInt16}
    (hOk : st.writePeRedBuf p sN sC val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) val) hOk


end Vane.Proofs
