module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import Vane.Proofs.MachinePortHelpers.Arith

public section

/-!
# `NeMatmul` Port Decoding & Disjointness (`Vane.Proofs.MachinePortHelpers.NeMatmul`)

`NeMatmul` src/dst port decoding & disjointness. Split from `Vane.Proofs.MachinePortHelpers`.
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
-- 6. `NeMatmul` Src/Dst Port Decoding & Disjointness
-- ============================================================================

/-- Validated alignment and stride invariant for an `NeMatmulSrcPort`. -/
@[expose] def neMatmulSrcStridesOk (p : NeMatmulSrcPort) (_b k n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.kStride = 2 * alignUp n 8 ∧ p.nStride = k * p.kStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.kStride ∧ p.kStride % 64 = 0 ∧
    k * p.kStride ≤ p.nStride ∧ p.nStride % 64 = 0

/-- Validated alignment and stride invariant for an `NeMatmulDstPort`. -/
@[expose] def neMatmulDstStridesOk (p : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.mStride = 2 * alignUp n 8 ∧ p.nStride = m * p.mStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.mStride ∧ p.mStride % 64 = 0 ∧
    m * p.mStride ≤ p.nStride ∧ p.nStride % 64 = 0

/-- Cell-level write-footprint predicate for `NeMatmulDstPort`. -/
@[expose] def neMatmulDstTouchesCell (p : NeMatmulDstPort) (b m n i : Nat) : Prop :=
  if p.isL2 then
    p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent b m n
  else
    p.base ≤ 2 * i ∧
    let j := 2 * i - p.base
    j / p.nStride < b ∧ j % p.nStride / p.mStride < m ∧ j % p.nStride % p.mStride < alignUp (2 * n) 64

theorem neMatmulDst_base_ext_even {p : NeMatmulDstPort} {b m n : Nat}
    (hs : neMatmulDstStridesOk p b m n) :
    (p.base + p.extent b m n) % 2 = 0 := by
  unfold NeMatmulDstPort.extent neMatmulDstStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · rcases hrest with ⟨_, _, hm64, _, hn64⟩
    exact add_mod_zero_of_both (mod2_of_mod64 hb) (add_mod_zero_of_both
      (add_mod_zero_of_both (mul_mod_zero_of_right (mod2_of_mod64 hn64))
        (mul_mod_zero_of_right (mod2_of_mod64 hm64)))
      (mod2_of_mod64 (alignUp_dvd_64 (2 * n))))
  · exact add_mod_zero_of_both (mod2_of_mod64 hb) (mod2_of_mod64 (alignUp_dvd_64 _))

theorem neMatmulDst_coordOf_none_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.coordOf b m n (2 * i) = none := by
  unfold NeMatmulDstPort.coordOf
  by_cases hlt : 2 * i < p.base
  · rw [ite_eq_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    by_cases hc : (2 * i - p.base) / p.nStride < b ∧
        (2 * i - p.base) % p.nStride / p.mStride < m ∧
        (2 * i - p.base) % p.nStride % p.mStride % 2 = 0 ∧
        (2 * i - p.base) % p.nStride % p.mStride / 2 < n
    · exfalso; apply hNot
      unfold neMatmulDstTouchesCell
      unfold neMatmulDstStridesOk at hs
      rcases hs with ⟨_, hrest⟩
      cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      · exact ⟨hge, hc.1, hc.2.1, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hc.2.2.2) (alignUp_ge (2 * n) 64)⟩
      · rcases hrest with ⟨_, hmE, hnE⟩
        have hxb : (2 * i - p.base) % p.nStride % p.mStride < p.mStride :=
          Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hc.2.2.2) (hmE ▸ Nat.mul_le_mul_left 2 (alignUp_ge n 8))
        have hltJ : 2 * i - p.base < b * (m * (2 * alignUp n 8)) := by
          rw [← hmE, ← hnE]
          exact div_mod_lt_mul2 hc.1 hc.2.1 hxb (Nat.le_of_eq hnE.symm)
        unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]
        exact ⟨hge, by simpa only [Nat.add_sub_of_le hge] using Nat.add_lt_add_left (Nat.lt_of_lt_of_le hltJ (alignUp_ge _ 64)) p.base⟩
    · exact ite_eq_right hc

theorem neMatmulDst_inWrittenRow_false_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.inWrittenRow b m n (2 * i) = false := by
  unfold NeMatmulDstPort.inWrittenRow
  unfold neMatmulDstTouchesCell at hNot
  by_cases hlt : 2 * i < p.base
  · rw [ite_eq_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hNot ⊢
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : (2 * i - p.base) / p.nStride < b
      · by_cases h2 : (2 * i - p.base) % p.nStride / p.mStride < m
        · right; intro h3; exact hNot ⟨hge, h1, h2, h3⟩
        · left; right; exact h2
      · left; left; exact h1
    · simp only [decide_eq_false_iff_not]; intro hlt2; exact hNot ⟨hge, hlt2⟩

theorem neMatmulDst_touches_in_extent {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hT : neMatmulDstTouchesCell p b m n i) :
    p.base ≤ 2 * i ∧ 2 * i + 2 ≤ p.base + p.extent b m n := by
  have hev := neMatmulDst_base_ext_even hs
  unfold neMatmulDstTouchesCell at hT
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hT
  · rcases hT with ⟨hge, hbi, hmi, hxb⟩
    have hltJ := div_mod_lt_bound2 hbi hmi hxb
    have hlt : 2 * i < p.base + p.extent b m n := by
      unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
      simpa only [Nat.add_sub_of_le hge] using Nat.add_lt_add_left hltJ p.base
    exact ⟨hge, two_mul_add_two_le_of_lt_even hev hlt⟩
  · exact ⟨hT.1, two_mul_add_two_le_of_lt_even hev hT.2⟩

theorem writeNeMatmulDstRegion_getD_outside (buf : Surface UInt16) {p : NeMatmulDstPort}
    {b m n i : Nat} (hs : neMatmulDstStridesOk p b m n)
    (hNot : ¬ neMatmulDstTouchesCell p b m n i)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf p b m n (p.extent b m n) val).getD i none = buf.getD i none :=
  ofFn_getD_outside buf _ i _ fun _ => by
    simp only [neMatmulDst_coordOf_none_of_not_touches hs hNot,
      neMatmulDst_inWrittenRow_false_of_not_touches hNot, Bool.false_eq_true, ↓reduceIte]

theorem ex_neMatmul_dma_optStride {α : Type} {ws : Array DecodedWrite}
    {addr minVal nMod : Nat} {eSome : DecodedWrite → String} {pNone : Prop} [Decidable pNone] {eNone : String}
    {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w =>
        if (decide (w.value.toNat < minVal) || w.value.toNat % nMod != 0) = true then
          Except.error (eSome w) >>= jp
        else pure w.value.toNat >>= jp
      | none =>
        if pNone then Except.error eNone >>= jp else pure minVal >>= jp) = .ok r)
    (hnMod : nMod % 64 = 0) (hMin64 : minVal % 64 = 0) :
    ∃ sv, minVal ≤ sv ∧ sv % 64 = 0 ∧ jp sv = .ok r := by
  generalize ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) = oW at h
  cases oW with
  | some w =>
    dsimp -zeta only at h
    obtain ⟨hc, hjp⟩ := except_ite_error_ok h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hc
    exact ⟨w.value.toNat, Nat.le_of_not_lt hc.1, mod_of_mod_dvd hc.2 hnMod, hjp⟩
  | none =>
    dsimp -zeta only at h
    exact ⟨minVal, Nat.le_refl _, hMin64, (except_ite_prop_error_ok h).2⟩

private theorem decodeNeMatmulPort_props_aux (isDst : Bool)
    {info : HwxInfo} {ws : Array DecodedWrite} {b d n : Nat} :
    match isDst with
    | true => ∀ {p}, decodeNeMatmulDstPort info ws b d n = .ok p →
        neMatmulDstStridesOk p b d n ∧ (∀ a s, p.target ≠ .inputSurf a s)
    | false => ∀ {p}, decodeNeMatmulSrcPort info ws b d n = .ok p →
        neMatmulSrcStridesOk p b d n ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  cases isDst <;> intro p hOk <;>
  · first | unfold decodeNeMatmulSrcPort at hOk | unfold decodeNeMatmulDstPort at hOk
    obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
    · obtain ⟨_, _, hOk⟩ := except_bind_ok (ex_ite_prop_err hOk).2
      obtain ⟨hb64, hOk⟩ := ex_ite_err hOk; dsimp -zeta only at hOk
      extract_lets -underBinder +onlyGivenNames _expChs _expBatch _l2Bytes jpChs at hOk
      have hOk1 := ex_opt_reg_guard2 hOk; dsimp -zeta only [jpChs] at hOk1
      extract_lets -underBinder +onlyGivenNames jpRow at hOk1
      have hOk2 := ex_opt_reg_guard hOk1; dsimp -zeta only [jpRow] at hOk2
      have hOk2 := (ex_ite_prop_err (ex_ite_err (ex_ite_err hOk2).2).2).2; cases hOk2
      exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl, rfl, rfl⟩, fun _ _ hc => by cases hc⟩
    · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
      obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
      obtain ⟨hb64, hOk⟩ := ex_ite_err (ex_ite_err hOk).2; dsimp -zeta only at hOk
      extract_lets -underBinder +onlyGivenNames _rowBN jpRow at hOk
      have hOk := ex_opt_reg_guard hOk; dsimp -zeta only [jpRow] at hOk
      extract_lets -underBinder +onlyGivenNames jpPl at hOk
      obtain ⟨plSt, hPlGe, hPl64, hOk⟩ := ex_neMatmul_dma_optStride hOk rfl (alignUp_dvd_64 (2 * n))
      dsimp -zeta only [jpPl] at hOk
      extract_lets -underBinder +onlyGivenNames jpNs at hOk
      obtain ⟨nSt, hNsGe, hNs64, hOk⟩ : ∃ nSt, d * plSt ≤ nSt ∧ nSt % 64 = 0 ∧ jpNs nSt = .ok p := by
        first
        | exact ex_neMatmul_dma_optStride hOk rfl (mul_mod_zero_of_right hPl64)
        | exact ex_neMatmul_dma_optStride hOk (alignUp_dvd_64 (2 * n)) (mul_mod_zero_of_right hPl64)
      dsimp -zeta only [jpNs] at hOk
      obtain ⟨tgt, _, hOk⟩ := except_bind_ok hOk
      cases tgt with
      | surface _ =>
        have hOk := (ex_ite_prop_err (ex_ite_err (ex_ite_err hOk).2).2).2; cases hOk
        exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc), hPlGe, hPl64, hNsGe, hNs64⟩, fun _ _ hc => by cases hc⟩
      | scratch _ =>
        have hOk := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases hOk
        exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc), hPlGe, hPl64, hNsGe, hNs64⟩, fun _ _ hc => by cases hc⟩
      | kernel _ | configZero => cases hOk

theorem decodeNeMatmulSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {p : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok p) :
    neMatmulSrcStridesOk p b k n ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  decodeNeMatmulPort_props_aux false hOk

theorem decodeNeMatmulDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {p : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok p) :
    neMatmulDstStridesOk p b m n ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  decodeNeMatmulPort_props_aux true hOk


end Vane.Proofs.MachinePortHelpers
