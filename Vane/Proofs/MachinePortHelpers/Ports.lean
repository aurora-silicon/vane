module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import Vane.Proofs.MachinePortHelpers.Arith

public section

/-!
# Machine Port Strides & Decoders (`Vane.Proofs.MachinePortHelpers.Ports`)

`MemPort` strides/geometry, `writeRegion` / `poisonRange` frame lemmas, `checkIntraTaskL2`, `decodeNeConvDims`, and `PeRedDstPort` decoding & disjointness. Split from `Vane.Proofs.MachinePortHelpers`.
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
-- 2. `MemPort` Strides, Geometry, `writeRegion`, `poisonRange` & Decoders
-- ============================================================================

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
@[expose] def portStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

theorem checkStrides_elim {p : MemPort} {c h w : Nat} {name : String}
    (hOk : p.checkStrides c h w name = .ok ()) : portStridesOk p c h w := by
  unfold MemPort.checkStrides at hOk; unfold portStridesOk
  cases hl : p.layout <;> simp only [hl] at hOk ⊢ <;>
  · obtain ⟨hAlign, hOk⟩ := ex_ite_err hOk
    obtain ⟨hStride, _⟩ := except_ite_error_ok hOk
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, Nat.not_lt] at hAlign hStride
    exact ⟨hAlign.1.1, hAlign.1.2, hAlign.2, hStride.1, hStride.2⟩

theorem port_offset_even {p : MemPort} {c h w : Nat}
    (hs : portStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 := by
  unfold MemPort.offset portStridesOk at *
  obtain ⟨hb2, hc2, hr2⟩ : p.base % 2 = 0 ∧ p.chanStride % 2 = 0 ∧ p.rowStride % 2 = 0 := by
    cases hl : p.layout <;> rw [hl] at hs
    · exact ⟨mod2_of_mod64 hs.1, mod2_of_mod64 hs.2.2.1, mod2_of_mod64 hs.2.1⟩
    · exact ⟨mod2_of_mod64 hs.1, mod2_of_mod16 hs.2.1, mod2_of_mod16 hs.2.2.1⟩
  exact add_mod_zero_of_both
    (add_mod_zero_of_both (add_mod_zero_of_both hb2 (mul_mod_zero_of_right hc2))
      (mul_mod_zero_of_right hr2))
    (Nat.mul_mod_right 2 x)

theorem port_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : portStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 := by
  have he : p.extent c h w % 64 = 0 := by
    unfold MemPort.extent; cases p.layout <;> exact alignUp_dvd_64 _
  have hb : p.base % 64 = 0 := by
    unfold portStridesOk at hs; cases hl : p.layout <;> rw [hl] at hs <;> exact hs.1
  exact add_mod_zero_of_both (mod2_of_mod64 hb) (mod2_of_mod64 he)

theorem port_offset_bounds {p : MemPort} {c h w ch y x : Nat}
    (hs : portStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w := by
  unfold MemPort.offset MemPort.extent portStridesOk at *
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · have hge := alignUp_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride) 64
    have hlt : ch * p.chanStride + y * p.rowStride + 2 * x + 1 <
        2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride := by
      have h0 := add_lt_of_le_lt (Nat.add_le_add (mul_le_pred_mul (s := p.chanStride) hch)
        (mul_le_pred_mul (s := p.rowStride) hy)) (two_mul_add_one_lt hx)
      simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h0
    exact Nat.lt_of_lt_of_le hlt hge
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hge := alignUp_ge (h * p.rowStride) 64
    have h1 : ch * p.chanStride + (2 * x + 1) < c * p.chanStride :=
      mul_add_lt_mul hch (Nat.lt_of_lt_of_le (two_mul_add_one_lt hx) hchan)
    have h2 : y * p.rowStride + (ch * p.chanStride + (2 * x + 1)) < h * p.rowStride :=
      mul_add_lt_mul hy (Nat.lt_of_lt_of_le h1 hrow)
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.add_left_comm, Nat.add_assoc] using h2) hge

theorem port_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : portStridesOk p c h w) (hc0 : 0 < c) (_hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · rw [ite_eq_left hlt]
  · simp only [Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hge), ↓reduceIte]
    unfold MemPort.extent portStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · have hgeExt := alignUp_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride) 64
      by_cases hcond : (b - p.base) / p.chanStride < c ∧
          (b - p.base) % p.chanStride / p.rowStride < h ∧
          (b - p.base) % p.chanStride % p.rowStride % 2 = 0 ∧
          (b - p.base) % p.chanStride % p.rowStride / 2 < w
      · rcases hcond with ⟨hch, hy, _, hx⟩
        have hlt := div_mod_lt_bound2 hch hy (lt_two_mul_of_div2_lt hx)
        have hlt' : b - p.base < alignUp (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride) 64 :=
          Nat.lt_of_lt_of_le (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hlt) hgeExt
        exact False.elim (add_ge_lt_contra hge hlt')
      · exact ite_eq_right hcond
    · rcases hs with ⟨_, _, _, hchan, hrow⟩
      have hgeExt := alignUp_ge (h * p.rowStride) 64
      have hrowPos : 0 < p.rowStride :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hc0 (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hw0) hchan)) hrow
      by_cases hcond : (b - p.base) % p.rowStride / p.chanStride < c ∧
          (b - p.base) / p.rowStride < h ∧
          (b - p.base) % p.rowStride % p.chanStride % 2 = 0 ∧
          (b - p.base) % p.rowStride % p.chanStride / 2 < w
      · exact False.elim (add_ge_lt_contra hge (Nat.lt_of_lt_of_le (div_mod_lt_mul1 hcond.2.1 hrowPos) hgeExt))
      · exact ite_eq_right hcond

theorem port_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) :
    p.inWrittenRow c h w ext b = false := by
  unfold MemPort.inWrittenRow
  cases p.layout
  · have h : (decide (b < p.base) || decide (b ≥ p.base + ext)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hDisj
    simp only [h, ↓reduceIte]
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact hDisj.elim (fun h => Or.inl (Nat.not_le.mpr h)) (fun h => Or.inr (Nat.not_lt.mpr h))

theorem read_writeRegion_outside_cell (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0)
    (hCoord : p.coordOf c h w b = none)
    (hRow : p.inWrittenRow c h w ext b = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w ext val).getD (b / 2) none = buf.getD (b / 2) none :=
  ofFn_getD_outside buf _ (b / 2) _ fun _ => by
    simp only [two_mul_div_two hbEv, hCoord, hRow, Bool.false_eq_true, ↓reduceIte]

theorem poisonRange_getD_outside (buf : Surface UInt16) {lo hi i : Nat}
    (hDisj : hi ≤ 2 * i ∨ 2 * i < lo) :
    (poisonRange buf lo hi).getD i none = buf.getD i none := by
  have hNotIn := not_in_interval_of_disj hDisj
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hNotIn, ↓reduceIte]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl

theorem decodeDmaMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {lo hi rA pA c h w : Nat} {dir : SurfaceDirection} {label : String} {reg : MemRegion}
    (hOk : decodeDmaMemPort info ws lo hi rA pA dir c h w label = .ok reg) :
    portStridesOk reg.port c h w ∧ reg.target ≠ .l2 ∧
    (dir = .input → ∀ a s, reg.target ≠ .outputSurf a s) ∧
    (dir = .output → ∀ a s, reg.target ≠ .inputSurf a s) := by
  unfold decodeDmaMemPort at hOk
  obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
  have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jpRow at hOk
  obtain ⟨row, hOk⟩ : ∃ row, jpRow row = .ok reg := by
    generalize ws.find? (fun x => x.byteAddr == rA) = oRow at hOk
    cases oRow with | some wr => exact ⟨wr.value.toNat, hOk⟩ | none => exact ⟨alignUp (2 * w) 64, (except_ite_fail_ok hOk).2⟩
  dsimp -zeta only [jpRow] at hOk
  extract_lets -underBinder +onlyGivenNames jpPlane at hOk
  obtain ⟨plane, hOk⟩ : ∃ plane, jpPlane plane = .ok reg := by
    generalize ws.find? (fun x => x.byteAddr == pA) = oPl at hOk
    cases oPl with | some wp => exact ⟨wp.value.toNat, hOk⟩ | none => exact ⟨h * row, (except_ite_fail_ok hOk).2⟩
  dsimp -zeta only [jpPlane] at hOk
  obtain ⟨⟨⟩, tgt, hStr, _, hOk⟩ := except_bind_2 hOk
  cases tgt with
  | surface s =>
    have hOk := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases hOk
    refine ⟨checkStrides_elim hStr, (by cases dir <;> intro hc <;> cases hc),
      (fun hdir => by subst hdir; intro _ _ hc; cases hc), (fun hdir => by subst hdir; intro _ _ hc; cases hc)⟩
  | scratch sc =>
    have hOk := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases hOk
    exact ⟨checkStrides_elim hStr, (fun hc => by cases hc), (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
  | kernel _ | configZero => cases hOk

theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {lbl : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w lbl = .ok r) :
    portStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .inputSurf a s) := by
  unfold decodeResMemPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, _, _, ⟨⟩, _, _, _, hStr, hOk⟩ := except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    exact ⟨checkStrides_elim hStr, fun _ _ hc => by cases hc⟩
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨h1, _, _, h4⟩ := decodeDmaMemPort_props (ex_ite_err hOk).2
    exact ⟨h1, h4 rfl⟩


-- ============================================================================
-- 3. `checkIntraTaskL2` & `decodeNeConvDims`
-- ============================================================================

private theorem checkL2Pairwise_mem {a : L2Access} {l : List L2Access}
    (hOk : checkL2Pairwise a l = .ok ()) :
    ∀ b ∈ l, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true := by
  induction l with
  | nil => intro _ hb; cases hb
  | cons x xs ih =>
    unfold checkL2Pairwise at hOk
    obtain ⟨hc, hRest⟩ := ex_ite_err hOk
    intro b hb hW
    rcases List.mem_cons.mp hb with rfl | hmem
    · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
      rcases hc with ⟨ha, hb'⟩ | hd
      · exact hW.elim (fun h => by rw [ha] at h; cases h) (fun h => by rw [hb'] at h; cases h)
      · exact hd
    · exact ih hRest b hmem hW

theorem checkIntraTaskL2_pairs {l : List L2Access}
    (hOk : checkIntraTaskL2 l = .ok ()) :
    ∀ {l1 l2 : List L2Access} {a b : L2Access},
      l = l1 ++ a :: l2 → b ∈ l2 → (a.isWrite = true ∨ b.isWrite = true) →
      a.range.disjoint b.range = true := by
  induction l with
  | nil => intro l1 _ _ _ heq; cases l1 <;> cases heq
  | cons x xs ih =>
    unfold checkIntraTaskL2 at hOk
    obtain ⟨⟨⟩, hPw, hRest⟩ := except_bind_ok hOk
    intro l1 l2 a b heq hb hW
    cases l1 with
    | nil => cases heq; exact checkL2Pairwise_mem hPw b hb hW
    | cons y ys => cases heq; exact ih hRest rfl hb hW

theorem decodeNeConvDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout := by
  unfold decodeNeConvDims at hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip_bind_5 hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip_bind_5 hOk
  obtain ⟨hnz, hOk⟩ := ex_ite_err hOk
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (cin, hin, win, cout, hout, wout) := by
    generalize ws.find? (fun x => x.byteAddr == regBatchN) = oB at hOk
    cases oB with | none => exact hOk | some _ => exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.1.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.1, Nat.pos_of_ne_zero hnz.2,
    Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1.2⟩


-- ============================================================================
-- 4. `PeRedDstPort` Decoding & Disjointness
-- ============================================================================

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

theorem decodePeRedDstPort_props_full {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    peRedDstStridesOk p sN sC ∧
    (∀ a s, p.target ≠ .inputSurf a s) ∧
    (p.isL2 = false → sC > 1 → sN > 1 → p.cStride ≥ sN * p.nStride ∨ p.nStride ≥ sC * p.cStride) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨bV, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨hb64, hOk⟩ := ex_ite_err hOk
    have hOk := (ex_ite_err hOk).2
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames jpC at hOk
    dsimp only at hOk
    obtain ⟨cS, hC1, hC0, hOk⟩ := ex_axis_stride_jp (fun s => s != 16) hOk
    dsimp -zeta only [jpC] at hOk
    extract_lets -underBinder +onlyGivenNames jpN at hOk
    dsimp only at hOk
    obtain ⟨nS, hN1, hN0, hOk⟩ := ex_axis_stride_jp (fun s => s != sC * 16) hOk
    dsimp -zeta only [jpN] at hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl,
      fun h => bne_eq_false_iff_eq.mp (hC1 h), hC0,
      fun h => bne_eq_false_iff_eq.mp (hN1 h), hN0⟩,
      (fun _ _ hc => by cases hc), fun hc => by cases hc⟩
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    have hOk := (ex_ite_err hOk).2
    obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
    obtain ⟨hb64, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
    have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
    let bad64 := fun s => decide (s < 64) || s % 64 != 0
    extract_lets -underBinder +onlyGivenNames jpC at hOk; dsimp only at hOk
    obtain ⟨cS, hC1, hC0, hOk⟩ := ex_axis_stride_jp bad64 hOk
    dsimp -zeta only [jpC] at hOk
    extract_lets -underBinder +onlyGivenNames jpN at hOk; dsimp only at hOk
    obtain ⟨nS, hN1, hN0, hOk⟩ := ex_axis_stride_jp bad64 hOk
    dsimp -zeta only [jpN] at hOk
    obtain ⟨hNoOvl, hOk⟩ := ex_ite_err hOk
    have hOvl : sC > 1 → sN > 1 → cS ≥ sN * nS ∨ nS ≥ sC * cS := fun hc hn => by
      simp only [hc, hn, decide_true, Bool.true_and, Bool.not_eq_false',
        Bool.or_eq_true, decide_eq_true_eq] at hNoOvl; exact hNoOvl
    obtain ⟨tgt, _, hOk⟩ := except_bind_ok hOk
    have hUnpack : ∀ {ext s : Nat}, (ext > 1 → bad64 s = false) → (ext > 1 → 64 ≤ s ∧ s % 64 = 0) := by
      intro _ _ h1 hgt; have hc := h1 hgt
      simp only [bad64, Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hc
      exact ⟨Nat.le_of_not_lt hc.1, hc.2⟩
    cases tgt with
    | surface _ | scratch _ =>
      have hOk := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases hOk
      exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc), hUnpack hC1, hC0, hUnpack hN1, hN0⟩,
        (fun _ _ hc => by cases hc), fun _ => hOvl⟩
    | kernel _ | configZero => cases hOk

private theorem mul_eq_of_gt_one {i dim s1 s2 : Nat}
    (hi : i < dim) (h : dim > 1 → s1 = s2) : i * s1 = i * s2 := by
  by_cases h1 : dim > 1
  · rw [h h1]
  · rw [Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hi (Nat.le_of_not_gt h1)), Nat.zero_mul, Nat.zero_mul]

private theorem div_add_mod2 (j s1 s2 : Nat) :
    j / s1 * s1 + j % s1 / s2 * s2 + j % s1 % s2 = j := by
  rw [Nat.add_assoc, div_mul_add_mod (j % s1) s2, div_mul_add_mod j s1]

theorem peRedDst_disjoint_outside {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sN > 1 → p.nStride = sC * 16))
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none ∧ p.inWrittenRow sN sC b = false := by
  rcases hDisj with hlt | hge
  · exact ⟨by unfold PeRedDstPort.coordOf; rw [ite_eq_left hlt],
           by unfold PeRedDstPort.inWrittenRow; rw [ite_eq_left hlt]⟩
  · have hNotLt : ¬(b < p.base) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hge)
    have hSubGe : p.extent sN sC ≤ b - p.base := Nat.le_sub_of_add_le' hge
    have hContra : ∀ n c rem, n < sN → c < sC → rem < (if p.isL2 then 16 else 64) →
        n * p.nStride + c * p.cStride + rem = b - p.base → False := by
      intro n c rem hn hc hrem heq
      apply Nat.not_le.mpr (heq ▸ ?_) hSubGe
      unfold PeRedDstPort.extent
      cases hli : p.isL2
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
        rw [Nat.add_comm (n * p.nStride)]
        exact Nat.add_lt_add_of_le_of_lt
          (Nat.add_le_add (mul_le_pred_mul hc) (mul_le_pred_mul hn)) hrem
      · simp only [hli, ↓reduceIte] at hrem ⊢
        rw [mul_eq_of_gt_one hc (hL2 hli).1, mul_eq_of_gt_one hn (hL2 hli).2, Nat.add_assoc]
        exact Nat.lt_of_lt_of_le
          (mul_add_lt_mul hn (mul_add_lt_mul hc hrem))
          (Nat.mul_assoc sN sC 16 ▸ alignUp_ge (sN * sC * 16) 64)
    have hLinePos : 0 < (if p.isL2 then 16 else 64) := by cases p.isL2 <;> exact Nat.zero_lt_succ _
    have hNoCoord : ∀ nc, p.coordOf sN sC b ≠ some nc := by
      intro nc hEq; simp only [PeRedDstPort.coordOf, hNotLt, ↓reduceIte] at hEq
      cases h1 : (sN == 1 && sC == 1) <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hEq
      · cases h2 : (sN == 1) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hEq
        · cases h3 : (sC == 1) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hEq
          · by_cases h4 : p.cStride ≥ sN * p.nStride <;> simp only [h4, ↓reduceIte] at hEq
            · obtain ⟨hC, _⟩ := option_ite_some_none hEq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
              exact hContra _ _ 0 hC.1.1 hC.1.2 hLinePos
                (by rw [Nat.add_comm (_ * p.nStride), ← hC.2]; exact div_add_mod2 _ _ _)
            · obtain ⟨hC, _⟩ := option_ite_some_none hEq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
              exact hContra _ _ 0 hC.1.1 hC.1.2 hLinePos (by rw [← hC.2]; exact div_add_mod2 _ _ _)
          · obtain ⟨hC, _⟩ := option_ite_some_none hEq
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
            exact hContra _ 0 0 hC.1 hsC hLinePos
              (by rw [Nat.zero_mul, Nat.add_zero, ← Nat.add_zero (_ * p.nStride), ← hC.2]; exact div_mul_add_mod _ _)
        · obtain ⟨hC, _⟩ := option_ite_some_none hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
          exact hContra 0 _ 0 hsN hC.1 hLinePos (by rw [Nat.zero_mul, Nat.zero_add, ← hC.2]; exact div_mul_add_mod _ _)
      · obtain ⟨hC, _⟩ := option_ite_some_none hEq
        exact hContra 0 0 0 hsN hsC hLinePos (by rw [beq_iff_eq.mp hC, Nat.sub_self, Nat.zero_mul, Nat.zero_mul])
    have hNoRow : p.inWrittenRow sN sC b ≠ true := by
      intro hEq; simp only [PeRedDstPort.inWrittenRow, hNotLt, ↓reduceIte] at hEq
      cases h1 : (sN == 1 && sC == 1) <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hEq
      · cases h2 : (sN == 1) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hEq
        · cases h3 : (sC == 1) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hEq
          · cases hL2b : p.isL2 <;> simp only [hL2b, Bool.false_eq_true, ↓reduceIte] at hEq
            · by_cases h4 : p.cStride ≥ sN * p.nStride <;>
                simp only [h4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hEq
              · exact hContra _ _ _ hEq.1.1 hEq.1.2 (by rw [hL2b]; exact hEq.2)
                  (by rw [Nat.add_comm (_ * p.nStride)]; exact div_add_mod2 _ _ _)
              · exact hContra _ _ _ hEq.1.1 hEq.1.2 (by rw [hL2b]; exact hEq.2) (div_add_mod2 _ _ _)
            · have hExt : p.extent sN sC = alignUp (sN * sC * 16) 64 := by
                unfold PeRedDstPort.extent; rw [hL2b]; rfl
              exact Nat.not_le.mpr (of_decide_eq_true hEq) (hExt ▸ hge)
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
            exact hContra _ 0 _ hEq.1 hsC hEq.2 (by rw [Nat.zero_mul, Nat.add_zero]; exact div_mul_add_mod _ _)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
          exact hContra 0 _ _ hsN hEq.1 hEq.2 (by rw [Nat.zero_mul, Nat.zero_add]; exact div_mul_add_mod _ _)
      · exact hContra 0 0 (b - p.base) hsN hsC
          (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hNotLt) (of_decide_eq_true hEq))
          (by rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add])
    exact ⟨by cases h : p.coordOf sN sC b with | none => rfl | some nc => exact absurd h (hNoCoord nc),
           by cases h : p.inWrittenRow sN sC b with | false => rfl | true => exact absurd h hNoRow⟩

theorem writePeRedDstRegion_getD_outside (buf : Surface UInt16) {p : PeRedDstPort} {sN sC i : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sN > 1 → p.nStride = sC * 16))
    (hDisj : 2 * i < p.base ∨ p.base + p.extent sN sC ≤ 2 * i)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD i none = buf.getD i none := by
  obtain ⟨hCo, hRow⟩ := peRedDst_disjoint_outside hsN hsC hL2 hDisj
  exact ofFn_getD_outside buf _ i _ fun _ => by simp only [hCo, hRow, Bool.false_eq_true, ↓reduceIte]


end Vane.Proofs.MachinePortHelpers
