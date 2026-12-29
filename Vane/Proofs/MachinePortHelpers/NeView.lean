module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import Vane.Proofs.MachinePortHelpers.Arith

public section

/-!
# `NeView` Port Decoding & Disjointness (`Vane.Proofs.MachinePortHelpers.NeView`)

`NeView` decoding, axis-order & disjointness. Split from `Vane.Proofs.MachinePortHelpers`.
-/

namespace Vane.Proofs.MachinePortHelpers

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 5. `NeView` Decoding, Axis-Order & Disjointness
-- ============================================================================

theorem decodeNeViewDmaStride_mod64 {ws : Array DecodedWrite} {dim addr : Nat}
    {nm dirLbl : String} {sv : Nat}
    (hOk : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) : sv % 64 = 0 := by
  unfold decodeNeViewDmaStride at hOk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at hOk
    obtain ⟨_, hOk⟩ := except_ite_prop_error_ok hOk
    cases hOk; rfl
  | some wr =>
    rw [hf] at hOk
    dsimp only at hOk
    obtain ⟨hm, hOk⟩ := except_ite_error_ok hOk
    obtain ⟨_, hOk⟩ := except_ite_error_ok hOk
    cases hOk; exact bne_eq_false_iff_eq.mp hm

private theorem neViewFindAxisOrder_ok {rowW n nSt outC cSt h hSt : Nat} {ord : NeViewAxisOrder}
    (hEq : neViewFindAxisOrder rowW n nSt outC cSt h hSt = some ord) :
    let (da, sa, db, sb, dc, sc) :=
      ({ target := .l2, base := 0, nStride := nSt, cStride := cSt, hStride := hSt,
         isL2 := false, axisOrder := ord } : NeViewDstPort).orderedAxes n outC h
    neViewAxisOrderOk rowW da sa db sb dc sc = true := by
  unfold neViewFindAxisOrder at hEq
  cases h1 : neViewAxisOrderOk rowW h hSt outC cSt n nSt <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hEq
  · cases h2 : neViewAxisOrderOk rowW outC cSt h hSt n nSt <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hEq
    · cases h3 : neViewAxisOrderOk rowW h hSt n nSt outC cSt <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hEq
      · cases h4 : neViewAxisOrderOk rowW n nSt h hSt outC cSt <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hEq
        · cases h5 : neViewAxisOrderOk rowW outC cSt n nSt h hSt <;> simp only [h5, Bool.false_eq_true, ↓reduceIte] at hEq
          · cases h6 : neViewAxisOrderOk rowW n nSt outC cSt h hSt <;> simp only [h6, Bool.false_eq_true, ↓reduceIte] at hEq
            · cases hEq
            · cases hEq; exact h6
          · cases hEq; exact h5
        · cases hEq; exact h4
      · cases hEq; exact h3
    · cases hEq; exact h2
  · cases hEq; exact h1

private theorem decodeAxis_reconstruct (d s rem : Nat) :
    (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
  unfold decodeAxis
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]; exact div_mul_add_mod rem s
  · simp only [hd, ↓reduceIte, Nat.zero_mul, Nat.zero_add]

private theorem decode3Axes_reconstruct (da sa db sb dc sc j : Nat) :
    let d := decode3Axes da sa db sb dc sc j
    d.1 * sc + d.2.1 * sb + d.2.2.1 * sa + d.2.2.2 = j := by
  unfold decode3Axes; dsimp only
  rw [Nat.add_assoc, Nat.add_assoc, decodeAxis_reconstruct da sa _,
    decodeAxis_reconstruct db sb _, decodeAxis_reconstruct dc sc j]

private theorem decode3Axes_lt_bound {da sa db sb dc sc j rowW : Nat}
    (hc : (decode3Axes da sa db sb dc sc j).1 < dc)
    (hb : (decode3Axes da sa db sb dc sc j).2.1 < db)
    (ha : (decode3Axes da sa db sb dc sc j).2.2.1 < da)
    (hx : (decode3Axes da sa db sb dc sc j).2.2.2 < rowW) :
    j < (dc - 1) * sc + (db - 1) * sb + (da - 1) * sa + rowW := by
  rw [← decode3Axes_reconstruct da sa db sb dc sc j]
  exact add_lt_of_le_lt (Nat.add_le_add (Nat.add_le_add (mul_le_pred_mul hc) (mul_le_pred_mul hb))
    (mul_le_pred_mul ha)) hx

/-- Validated alignment and stride invariant for a 4D `NeViewSrcPort`. -/
@[expose] def neViewSrcStridesOk (p : NeViewSrcPort) (batchN c _h w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ batchN = 1 ∧ p.nStride = 0 ∧
    p.cStride = 2 * alignUp w 8 ∧ p.hStride = c * p.cStride
  else
    p.target ≠ .l2 ∧ p.hStride % 64 = 0 ∧ p.cStride % 64 = 0 ∧ p.nStride % 64 = 0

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

private theorem decodeNeViewPort_props_aux (isDst : Bool) {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} :
    match isDst with
    | true => ∀ {p}, decodeNeViewDstPort info ws batchN c h w transposeCW = .ok p →
        let (outC, outW) := if transposeCW then (w, c) else (c, w)
        neViewDstStridesOk p batchN outC h outW ∧ (∀ a s, p.target ≠ .inputSurf a s)
    | false => ∀ {p}, decodeNeViewSrcPort info ws batchN c h w = .ok p →
        neViewSrcStridesOk p batchN c h w ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  cases isDst <;> intro p hOk <;>
  · first | unfold decodeNeViewSrcPort at hOk
          | (unfold decodeNeViewDstPort at hOk
             generalize hOWC : (if transposeCW = true then (c, w) else (w, c)) = outWC at hOk)
    obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
    · obtain ⟨hGuard, hOk⟩ := ex_ite_err hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok (ex_ite_err hOk).2
      obtain ⟨hb64, hOk⟩ := ex_ite_err hOk
      obtain ⟨chsV, rowV, _, _, hOk⟩ := except_bind_2 hOk
      obtain ⟨hChs, hOk⟩ := ex_ite_err hOk
      obtain ⟨hRow, hOk⟩ := ex_ite_err hOk
      have hOk := (ex_ite_prop_err hOk).2; cases hOk
      first
      | (have hChsEq : chsV.toNat = 2 * alignUp w 8 := bne_eq_false_iff_eq.mp hChs
         exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl, bne_eq_false_iff_eq.mp hGuard, rfl, hChsEq,
           hChsEq ▸ bne_eq_false_iff_eq.mp hRow⟩, fun _ _ hc => by cases hc⟩)
      | (simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hGuard
         rcases hGuard with ⟨hTcw, hb1⟩; subst hTcw; rw [← hOWC] at hChs hRow
         have hChsEq : chsV.toNat = 2 * alignUp w 8 := bne_eq_false_iff_eq.mp hChs
         exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl, hb1, rfl, rfl, hChsEq,
           hChsEq ▸ bne_eq_false_iff_eq.mp hRow⟩, fun _ _ hc => by cases hc⟩)
    · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
      obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
      obtain ⟨hb64, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
      obtain ⟨hS, cS, _, nS, hHS, hCS, _, hNS, hOk⟩ := except_bind_4 hOk
      first
      | (obtain ⟨tgt, _, hOk⟩ := except_bind_ok hOk
         cases tgt with
         | surface _ | scratch _ =>
           have hOk := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases hOk
           exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc),
             decodeNeViewDmaStride_mod64 hHS, decodeNeViewDmaStride_mod64 hCS, decodeNeViewDmaStride_mod64 hNS⟩,
             fun _ _ hc => by cases hc⟩
         | kernel _ | configZero => cases hOk)
      | (extract_lets -underBinder +onlyGivenNames rowW at hOk
         generalize hOrd : neViewFindAxisOrder rowW batchN nS outWC.2 cS h hS = oOrd at hOk
         cases oOrd with
         | none => cases hOk
         | some ord =>
         dsimp -zeta only at hOk
         obtain ⟨tgt, _, hOk⟩ := except_bind_ok hOk
         have hOrdOk := neViewFindAxisOrder_ok hOrd; dsimp only [rowW] at hOrdOk
         have hOutC : outWC.2 = (if transposeCW = true then (w, c) else (c, w)).1 := by rw [← hOWC]; cases transposeCW <;> rfl
         have hOutW : outWC.1 = (if transposeCW = true then (w, c) else (c, w)).2 := by rw [← hOWC]; cases transposeCW <;> rfl
         rw [hOutC, hOutW] at hOrdOk
         cases tgt with
         | surface _ | scratch _ =>
           have hOk := (ex_ite_prop_err (ex_ite_prop_err (ex_ite_err hOk).2).2).2; cases hOk
           exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc),
             decodeNeViewDmaStride_mod64 hHS, decodeNeViewDmaStride_mod64 hCS, decodeNeViewDmaStride_mod64 hNS, hOrdOk⟩,
             fun _ _ hc => by cases hc⟩
         | kernel _ | configZero => cases hOk)

theorem decodeNeViewSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {p : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok p) :
    neViewSrcStridesOk p batchN c h w ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  decodeNeViewPort_props_aux false (transposeCW := false) hOk

theorem decodeNeViewDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {p : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok p) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    neViewDstStridesOk p batchN outC h outW ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  decodeNeViewPort_props_aux true hOk

private theorem neViewDst_axes_sum_eq (p : NeViewDstPort) (batchN outC h : Nat) :
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    (dc - 1) * sc + (db - 1) * sb + (da - 1) * sa =
    (h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride := by
  cases p with
  | mk _ _ _ _ _ _ ord =>
    cases ord <;> simp only [NeViewDstPort.orderedAxes, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem neViewDst_coordOf_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.coordOf batchN outC h outW b = none := by
  unfold NeViewDstPort.coordOf
  rcases hDisj with hlt | hge
  · rw [ite_eq_left hlt]
  · simp only [Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hge), ↓reduceIte]
    let d := decode3Axes (p.orderedAxes batchN outC h).1 (p.orderedAxes batchN outC h).2.1
      (p.orderedAxes batchN outC h).2.2.1 (p.orderedAxes batchN outC h).2.2.2.1
      (p.orderedAxes batchN outC h).2.2.2.2.1 (p.orderedAxes batchN outC h).2.2.2.2.2 (b - p.base)
    by_cases hcond : d.1 < (p.orderedAxes batchN outC h).2.2.2.2.1 ∧
        d.2.1 < (p.orderedAxes batchN outC h).2.2.1 ∧
        d.2.2.1 < (p.orderedAxes batchN outC h).1 ∧
        d.2.2.2 % 2 = 0 ∧ d.2.2.2 / 2 < outW
    · exfalso
      rcases hcond with ⟨hc, hb, ha, _, hox⟩
      have hBnd := decode3Axes_lt_bound hc hb ha (lt_two_mul_of_div2_lt hox)
      have hSum := neViewDst_axes_sum_eq p batchN outC h
      dsimp only at hSum
      rw [hSum] at hBnd
      unfold NeViewDstPort.extent at hge
      unfold neViewDstStridesOk at hs
      rcases hs with ⟨_, hrest⟩
      cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge
      · have hlt' : b - p.base < 2 * outW + (h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride := by
          simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hBnd
        exact add_ge_lt_contra hge (Nat.lt_of_lt_of_le hlt' (alignUp_ge _ 64))
      · rcases hrest with ⟨_, hN1, hOrd, hN0, hCE, hHE⟩
        obtain ⟨hCpos, hHpos⟩ : 0 < outC ∧ 0 < h := by
          cases p with
          | mk _ _ _ _ _ _ ord =>
            dsimp only at hOrd; subst hOrd
            simp only [NeViewDstPort.orderedAxes] at ha hb
            exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ha, Nat.lt_of_le_of_lt (Nat.zero_le _) hb⟩
        have h1 : (outC - 1) * p.cStride + 2 * outW ≤ outC * p.cStride := by
          rw [← pred_mul_add hCpos]
          exact Nat.add_le_add_left (hCE ▸ Nat.mul_le_mul_left 2 (alignUp_ge outW 8)) _
        have h2 : (h - 1) * p.hStride + outC * p.cStride = h * p.hStride :=
          hHE ▸ pred_mul_add hHpos
        simp only [hN1, hN0, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hBnd
        have hltH : b - p.base < h * p.hStride :=
          Nat.lt_of_lt_of_le hBnd (h2 ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left h1 _)
        exact add_ge_lt_contra hge (Nat.lt_of_lt_of_le hltH (alignUp_ge _ 64))
    · exact ite_eq_right hcond

theorem neViewDst_inWrittenRow_false_of_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.inWrittenRow batchN outC h outW b = false := by
  unfold NeViewDstPort.inWrittenRow
  rcases hDisj with hlt | hge
  · rw [ite_eq_left hlt]
  · simp only [Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hge), ↓reduceIte]
    unfold NeViewDstPort.extent at hge ⊢
    unfold neViewDstStridesOk at hs
    rcases hs with ⟨_, hrest⟩
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge ⊢
    · rcases hrest with ⟨_, hh64, hc64, hn64, _⟩
      cases hB : ((decode3Axes _ _ _ _ _ _ (b - p.base)).1 < _ &&
          (decode3Axes _ _ _ _ _ _ (b - p.base)).2.1 < _ &&
          (decode3Axes _ _ _ _ _ _ (b - p.base)).2.2.1 < _ &&
          (decode3Axes _ _ _ _ _ _ (b - p.base)).2.2.2 < alignUp (2 * outW) 64)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        have hBnd := decode3Axes_lt_bound hB.1.1.1 hB.1.1.2 hB.1.2 hB.2
        have hSum := neViewDst_axes_sum_eq p batchN outC h
        dsimp only at hSum
        rw [hSum] at hBnd
        have hS64 : ((h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride) % 64 = 0 :=
          add_mod_zero_of_both
            (add_mod_zero_of_both (mul_mod_zero_of_right hh64) (mul_mod_zero_of_right hc64))
            (mul_mod_zero_of_right hn64)
        have hAlignEq : alignUp (2 * outW + (h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride) 64 =
            ((h - 1) * p.hStride + (outC - 1) * p.cStride + (batchN - 1) * p.nStride) + alignUp (2 * outW) 64 := by
          rw [← alignUp64_add_left hS64]
          congr 1; simp only [Nat.add_comm, Nat.add_assoc]
        exact add_ge_lt_contra (hAlignEq ▸ hge) hBnd
    · exact decide_eq_false (Nat.not_lt.mpr hge)

theorem writeNeViewDstRegion_getD_outside (buf : Surface UInt16) {p : NeViewDstPort}
    {batchN outC h outW i : Nat} (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent batchN outC h outW ≤ 2 * i)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val).getD i none =
    buf.getD i none :=
  ofFn_getD_outside buf _ i _ fun _ => by
    simp only [neViewDst_coordOf_disjoint hs hDisj,
      neViewDst_inWrittenRow_false_of_disjoint hs hDisj, Bool.false_eq_true, ↓reduceIte]


end Vane.Proofs.MachinePortHelpers
