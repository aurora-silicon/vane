module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Shared Machine Port, Surface Region, Decoder & Pixel-Congruence Proof Helpers

Unifies pure-`Nat` arithmetic, `MemPort` / `PeRedDstPort` / `NeViewDstPort` / `NeMatmulSrcPort` /
`NeMatmulDstPort` stride invariants, `writeRegion` / `poisonRange` frame lemmas, decoder property
extraction, `checkIntraTaskL2` pairwise disjointness, and pixel/cell evaluator read-congruence
lemmas shared between `Vane/Proofs/BackendDag/*` and `Vane/Proofs/MachineFootprint/Common.lean`.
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
-- 1. Pure-Nat Parity, Div/Mod, Interval & `Array.ofFn` Helpers
-- ============================================================================

theorem mod_of_mod_dvd {a b d : Nat} (hab : a % b = 0) (hbd : b % d = 0) : a % d = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hbd) (Nat.dvd_of_mod_eq_zero hab))

theorem mod2_of_mod64 {a : Nat} (h : a % 64 = 0) : a % 2 = 0 :=
  mod_of_mod_dvd h rfl

theorem mod2_of_mod16 {a : Nat} (h : a % 16 = 0) : a % 2 = 0 :=
  mod_of_mod_dvd h rfl

theorem two_mul_div_two {x : Nat} (h : x % 2 = 0) : 2 * (x / 2) = x := by
  have hdm := Nat.div_add_mod x 2
  rwa [h, Nat.add_zero] at hdm

theorem div2_lt_of_lt_even {a b : Nat} (hb : b % 2 = 0) (hlt : a < b) : a / 2 < b / 2 :=
  (Nat.div_lt_iff_lt_mul Nat.two_pos).mpr (by rw [Nat.mul_comm, two_mul_div_two hb]; exact hlt)

theorem two_mul_add_two_le {x w : Nat} (h : x < w) : 2 * x + 2 ≤ 2 * w :=
  Nat.mul_succ 2 x ▸ Nat.mul_le_mul_left 2 h

theorem two_mul_add_one_lt {x w : Nat} (h : x < w) : 2 * x + 1 < 2 * w :=
  two_mul_add_two_le h

theorem two_mul_add_two_le_of_lt_even {i e : Nat} (he : e % 2 = 0) (hlt : 2 * i < e) :
    2 * i + 2 ≤ e := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
  rw [hk] at hlt ⊢
  exact two_mul_add_two_le (Nat.lt_of_mul_lt_mul_left hlt)

theorem lt_two_mul_of_div2_lt {xb n : Nat} (h : xb / 2 < n) : xb < 2 * n := by
  rw [← Nat.div_add_mod xb 2, Nat.mul_comm 2 (xb / 2), Nat.mul_comm 2 n]
  exact mul_add_lt_mul h (Nat.mod_lt xb Nat.two_pos)

theorem mul_le_pred_mul {i n s : Nat} (h : i < n) : i * s ≤ (n - 1) * s :=
  Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt h)

theorem add_lt_of_le_lt {a b c d : Nat} (h1 : a ≤ c) (h2 : b < d) : a + b < c + d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 b) (Nat.add_lt_add_left h2 c)

theorem div_mul_add_mod (x b : Nat) : x / b * b + x % b = x :=
  Nat.mul_comm b (x / b) ▸ Nat.div_add_mod x b

private theorem div_mod_lt_bound1 {j s n r : Nat} (hd : j / s < n) (hr : j % s < r) :
    j < (n - 1) * s + r := by
  rw [← div_mul_add_mod j s]
  exact add_lt_of_le_lt (mul_le_pred_mul hd) hr

theorem div_mod_lt_bound2 {j s1 s2 n1 n2 r : Nat}
    (h1 : j / s1 < n1) (h2 : j % s1 / s2 < n2) (hr : j % s1 % s2 < r) :
    j < (n1 - 1) * s1 + (n2 - 1) * s2 + r := by
  rw [← div_mul_add_mod j s1, Nat.add_assoc]
  exact add_lt_of_le_lt (mul_le_pred_mul h1) (div_mod_lt_bound1 h2 hr)

theorem div_mod_lt_mul1 {j s n : Nat} (hd : j / s < n) (hs : 0 < s) : j < n * s := by
  rw [← div_mul_add_mod j s]
  exact mul_add_lt_mul hd (Nat.mod_lt j hs)

private theorem div_mod_lt_mul2 {j s1 s2 n1 n2 : Nat}
    (h1 : j / s1 < n1) (h2 : j % s1 / s2 < n2) (hrem : j % s1 % s2 < s2) (hfit : n2 * s2 ≤ s1) :
    j < n1 * s1 := by
  rw [← div_mul_add_mod j s1]
  exact mul_add_lt_mul h1 (Nat.lt_of_lt_of_le
    (by rw [← div_mul_add_mod (j % s1) s2]; exact mul_add_lt_mul h2 hrem) hfit)

theorem out_of_interval_of_disj {lo hi base ext x : Nat}
    (hDisj : hi ≤ base ∨ base + ext ≤ lo) (hIn : lo ≤ x ∧ x < hi) :
    x < base ∨ base + ext ≤ x :=
  hDisj.elim (fun h => Or.inl (Nat.lt_of_lt_of_le hIn.2 h))
             (fun h => Or.inr (Nat.le_trans h hIn.1))

private theorem not_in_interval_of_disj {lo hi x : Nat} (h : hi ≤ x ∨ x < lo) :
    ¬(lo ≤ x ∧ x < hi) :=
  fun hIn => h.elim (Nat.not_lt.mpr · hIn.2) (Nat.not_le.mpr · hIn.1)

theorem gt_one_of_pos_ne_one {n : Nat} (hp : 0 < n) (hne : n ≠ 1) : n > 1 :=
  Nat.lt_of_le_of_ne hp (Ne.symm hne)

private theorem int_toNat_lt_of_bounds {x : Int} {n : Nat} (h : 0 ≤ x ∧ x < (n : Int)) :
    x.toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h.1]; exact h.2)

private theorem clamp_int_lt {x : Int} {n : Nat} (hn : n ≠ 0) :
    (if x < 0 then 0 else min (n - 1) x.toNat) < n := by
  by_cases hx : x < 0
  · rw [ite_eq_left hx]; exact Nat.pos_of_ne_zero hn
  · rw [ite_eq_right hx]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)

private theorem add_ge_lt_contra {base ext b : Nat} (hge : base + ext ≤ b) (hlt : b - base < ext) :
    False := by
  have h1 : b < base + ext := by
    have h := Nat.add_lt_add_left hlt base
    rwa [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right base ext) hge)] at h
  exact Nat.not_le_of_gt h1 hge

theorem ofFn_getD_outside (buf : Surface UInt16) (ext2 i : Nat)
    (f : Fin (max buf.size ext2) → Option UInt16)
    (hf : ∀ hlt : i < max buf.size ext2, f ⟨i, hlt⟩ = buf.getD i none) :
    (Array.ofFn f).getD i none = buf.getD i none := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < max buf.size ext2
  · simp only [Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]; exact hf hlt
  · simp only [Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt hlt))]; rfl

theorem alignUp64_add_left {a b : Nat} (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  rw [Nat.add_comm, alignUp_add_dvd b a 64 ha, Nat.add_comm]

private theorem ex_ite_err {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r :=
  except_ite_throw_ok h

private theorem ex_ite_prop_err {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (Except.error msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r :=
  except_ite_prop_throw_ok h

private theorem ex_ite2_throw {α : Type} {c1 c2 : Bool} {t1 t2 : Except String α} {e : String} {r : α}
    (h : (if c1 = true then t1 else if c2 = true then t2 else Except.error e) = .ok r) :
    (c1 = true ∧ t1 = .ok r) ∨ (c1 = false ∧ c2 = true ∧ t2 = .ok r) := by
  cases c1 with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => cases c2 with
    | true => exact Or.inr ⟨rfl, rfl, h⟩
    | false => cases h

private theorem ex_port_mode_split {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String UInt32} {m3 : α1 → Except String α2}
    {bad : α2 → Bool} {eP : String} {eM : UInt32 → String}
    {tL2 tDma : α1 → Except String β} {r : β}
    (h : (do
      let w ← m1
      let mode ← m2 w
      if bad (← m3 w) then Except.error eP
      if mode == portModeL2 then tL2 w
      else if mode == portModeDma then tDma w
      else Except.error (eM mode)) = .ok r) :
    ∃ w, tL2 w = .ok r ∨ tDma w = .ok r := by
  obtain ⟨w, _, h⟩ := except_bind_ok h
  obtain ⟨mode, _, h⟩ := except_bind_ok h
  obtain ⟨p, _, h⟩ := except_bind_ok h
  have h := (ex_ite_err h).2
  rcases ex_ite2_throw h with ⟨_, hL2⟩ | ⟨_, _, hDma⟩
  · exact ⟨w, Or.inl hL2⟩
  · exact ⟨w, Or.inr hDma⟩

private theorem ex_skip_bind_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; k x1 x2 x3 x4 x5) = .ok b) :
    ∃ x1 x2 x3 x4 x5, k x1 x2 x3 x4 x5 = .ok b := by
  obtain ⟨x1, _, h⟩ := except_bind_ok h
  obtain ⟨x2, _, h⟩ := except_bind_ok h
  obtain ⟨x3, _, h⟩ := except_bind_ok h
  obtain ⟨x4, _, h⟩ := except_bind_ok h
  obtain ⟨x5, _, h⟩ := except_bind_ok h
  exact ⟨x1, x2, x3, x4, x5, h⟩

private theorem ex_axis_stride_jp (bad : Nat → Bool) {ext : Nat} {m : Except String UInt32}
    {e1 : UInt32 → String} {e2 : String} {found : Bool} {β : Type} {jp : Nat → Except String β} {r : β}
    (h : (if ext > 1 then
            (m >>= fun v =>
              if bad v.toNat = true then Except.error (e1 v) >>= jp else pure v.toNat >>= jp)
          else if found = true then Except.error e2 >>= jp else pure 0 >>= jp) = .ok r) :
    ∃ sv, (ext > 1 → bad sv = false) ∧ (ext ≤ 1 → sv = 0) ∧ jp sv = .ok r := by
  by_cases hgt : ext > 1
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨v, _, hv⟩ := except_bind_ok h
    cases hb : bad v.toNat <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv
    · exact ⟨v.toNat, fun _ => hb, fun hle => absurd hgt (Nat.not_lt.mpr hle), hv⟩
    · cases hv
  · simp only [hgt, ↓reduceIte] at h
    cases found
    · exact ⟨0, fun h => absurd h hgt, fun _ => rfl, h⟩
    · cases h

private theorem ex_dma_bar_pair {α : Type} {ws : Array DecodedWrite} {loAddr hiAddr : Nat}
    {eLo eHi eSl : String} {k : DecodedWrite → DecodedWrite → UInt8 → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == loAddr) with
      | some wLo =>
        match ws.find? (fun (x : DecodedWrite) => x.byteAddr == hiAddr) with
        | some wHi =>
          match wLo.barSlot with
          | some slot => k wLo wHi slot
          | _ => Except.error eSl
        | _ => Except.error eHi
      | _ => Except.error eLo) = .ok r) :
    ∃ wLo wHi slot, k wLo wHi slot = .ok r := by
  generalize ws.find? (fun (x : DecodedWrite) => x.byteAddr == loAddr) = oLo at h; cases oLo with | none => cases h | some wLo =>
  dsimp -zeta only at h
  generalize ws.find? (fun (x : DecodedWrite) => x.byteAddr == hiAddr) = oHi at h; cases oHi with | none => cases h | some wHi =>
  dsimp -zeta only at h
  generalize wLo.barSlot = oSl at h; cases oSl with | none => cases h | some slot =>
  exact ⟨wLo, wHi, slot, h⟩

private theorem ex_opt_reg_guard {α : Type} {ws : Array DecodedWrite} {addr : Nat}
    {c : DecodedWrite → Bool} {e : DecodedWrite → String} {jp : Unit → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w => if c w = true then Except.error (e w) >>= jp else jp ()
      | _ => jp ()) = .ok r) : jp () = .ok r := by
  cases hF : ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) <;> rw [hF] at h
  · exact h
  · exact (ex_ite_err h).2

private theorem ex_opt_reg_guard2 {α : Type} {ws : Array DecodedWrite} {addr : Nat}
    {c : DecodedWrite → Bool} {e : DecodedWrite → String} {pNone : Prop} [Decidable pNone] {eNone : String}
    {jp : Unit → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w => if c w = true then Except.error (e w) >>= jp else jp ()
      | none => if pNone then Except.error eNone >>= jp else jp ()) = .ok r) : jp () = .ok r := by
  cases hF : ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) <;> rw [hF] at h
  · exact (ex_ite_prop_err h).2
  · exact (ex_ite_err h).2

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

private theorem ex_neMatmul_dma_optStride {α : Type} {ws : Array DecodedWrite}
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

-- ============================================================================
-- 7. Shared Pixel & Cell Evaluator Read-Congruence Lemmas
-- ============================================================================

theorem ite_bounds_congr {a b : Prop} [Decidable a] [Decidable b]
    (hIff : a ↔ b) {α : Type} {x y d : α} (hVal : a → x = y) :
    (if a then x else d) = (if b then y else d) := by
  by_cases ha : a
  · simp only [ha, hIff.mp ha, ↓reduceIte]; exact hVal ha
  · simp only [ha, mt hIff.mpr ha, ↓reduceIte]

private theorem and4_iff {a1 a2 b1 b2 c1 c2 d1 d2 : Prop}
    (h1 : (a1 ∧ a2) ↔ (b1 ∧ b2)) (h2 : (c1 ∧ c2) ↔ (d1 ∧ d2)) :
    (a1 ∧ a2 ∧ c1 ∧ c2) ↔ (b1 ∧ b2 ∧ d1 ∧ d2) :=
  ⟨fun h => ⟨(h1.mp ⟨h.1, h.2.1⟩).1, (h1.mp ⟨h.1, h.2.1⟩).2, (h2.mp ⟨h.2.2.1, h.2.2.2⟩).1, (h2.mp ⟨h.2.2.1, h.2.2.2⟩).2⟩,
   fun h => ⟨(h1.mpr ⟨h.1, h.2.1⟩).1, (h1.mpr ⟨h.1, h.2.1⟩).2, (h2.mpr ⟨h.2.2.1, h.2.2.2⟩).1, (h2.mpr ⟨h.2.2.1, h.2.2.2⟩).2⟩⟩

theorem convPhaseTapSlots_mem_lt {kh kw sy sx tp : Nat}
    (hMem : some tp ∈ (convPhaseTapSlots kh kw sy sx).toList) :
    tp / kw < kh ∧ tp % kw < kw ∧ tp < kh * kw := by
  unfold convPhaseTapSlots at hMem
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨p, _, q, _, r, _, c, _, hIf⟩
  obtain ⟨hCond, hEq⟩ := option_ite_some_none hIf
  cases Option.some.inj hEq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
  rcases hCond with ⟨hky, hkx⟩
  exact ⟨by rw [mul_add_div hkx]; exact hky, by rw [mul_add_mod hkx]; exact hkx, mul_add_lt_mul hky hkx⟩

theorem evalNeConvPixel_congr_gen
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw edgePad : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hEdgeDims : edgePad = true → hin1 = hin2 ∧ win1 = win2)
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox edgePad =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox edgePad := by
  unfold evalNeConvPixel; dsimp only; rw [hBias]; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci hci; rw [List.mem_range] at hci
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    obtain ⟨hky, hkx, htpLt⟩ := convPhaseTapSlots_mem_lt htpMem
    cases edgePad with
    | false =>
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_bounds_congr (and4_iff (hBoundY (tp / kw) hky) (hBoundX (tp % kw) hkx))
        (fun h1 => hRead ci hci _ (int_toNat_lt_of_bounds ⟨h1.1, h1.2.1⟩)
          _ (int_toNat_lt_of_bounds ⟨h1.2.2.1, h1.2.2.2⟩)), hWeight ci hci tp htpLt]
    | true =>
      obtain ⟨rfl, rfl⟩ := hEdgeDims rfl
      dsimp only; simp only [↓reduceIte]
      cases hPos : (hin1 == 0 || win1 == 0)
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPos
        rw [hRead ci hci _ (clamp_int_lt hPos.1) _ (clamp_int_lt hPos.2), hWeight ci hci tp htpLt]
      · rw [ite_eq_left rfl, ite_eq_left rfl, hWeight ci hci tp htpLt]

private theorem pePoolSumAxis_congr (k : Nat) {f g : Nat → F16Exact}
    (h : ∀ i < k, f i = g i) : pePoolSumAxis k f = pePoolSumAxis k g := by
  cases k with | zero => rfl | succ k =>
  cases k with | zero => exact h 0 (Nat.zero_lt_succ 0) | succ k =>
  cases k with
  | zero =>
    change peAdd11 (f 0) (f 1) = peAdd11 (g 0) (g 1)
    rw [h 0 (Nat.zero_lt_succ 1), h 1 (Nat.lt_succ_self 1)]
  | succ k =>
  cases k with
  | zero =>
    change peAdd11 (peAdd11 (f 0) (f 1)) (f 2) = peAdd11 (peAdd11 (g 0) (g 1)) (g 2)
    rw [h 0 (Nat.zero_lt_succ 2), h 1 (Nat.ble_eq.mp rfl), h 2 (Nat.lt_succ_self 2)]
  | succ k =>
  cases k with
  | zero =>
    change peAdd11 (peAdd11 (peAdd11 (f 0) (f 1)) (f 2)) (f 3) = peAdd11 (peAdd11 (peAdd11 (g 0) (g 1)) (g 2)) (g 3)
    rw [h 0 (Nat.zero_lt_succ 3), h 1 (Nat.ble_eq.mp rfl), h 2 (Nat.ble_eq.mp rfl), h 3 (Nat.lt_succ_self 3)]
  | succ k =>
  cases k with
  | zero =>
    change peAdd11 (peAdd11 (peAdd11 (f 0) (f 1)) (f 2)) (peAdd11 (f 3) (f 4)) =
      peAdd11 (peAdd11 (peAdd11 (g 0) (g 1)) (g 2)) (peAdd11 (g 3) (g 4))
    rw [h 0 (Nat.zero_lt_succ 4), h 1 (Nat.ble_eq.mp rfl), h 2 (Nat.ble_eq.mp rfl),
      h 3 (Nat.ble_eq.mp rfl), h 4 (Nat.lt_succ_self 4)]
  | succ _ => rfl

private theorem pool2d_foldl_congr {α : Type}
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (step : α → UInt16 → α) (init : α)
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    (List.range kh).foldl (fun accY ky =>
      let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
      if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then
        (List.range kw).foldl (fun accX kx =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then step accX (readIn1 ch iyInt.toNat ixInt.toNat) else accX) accY
      else accY) init =
    (List.range kh).foldl (fun accY ky =>
      let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
      if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then
        (List.range kw).foldl (fun accX kx =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then step accX (readIn2 ch iyInt.toNat ixInt.toNat) else accX) accY
      else accY) init :=
  list_foldl_congr fun _ ky hky =>
    ite_bounds_congr (hBoundY ky (List.mem_range.mp hky)) fun h1 =>
      list_foldl_congr fun _ kx hkx =>
        ite_bounds_congr (hBoundX kx (List.mem_range.mp hkx)) fun hx1 => by
          rw [hRead _ (int_toNat_lt_of_bounds h1) _ (int_toNat_lt_of_bounds hx1)]

theorem evalPePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalPePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalPePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalPePoolPixel
  cases kind with
  | max =>
    dsimp only; congr 1
    exact pool2d_foldl_congr
      (fun accX u => let v := F16Exact.ofBits u; match accX with | none => some v | some cur => some (if cur.le v then v else cur))
      none hBoundY hBoundX hRead
  | avg excl =>
    dsimp only
    have hSumEq : pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then F16Exact.ofBits (readIn1 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) =
      pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then F16Exact.ofBits (readIn2 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) :=
      pePoolSumAxis_congr kh fun ky hky =>
        ite_bounds_congr (hBoundY ky hky) fun h1 =>
          pePoolSumAxis_congr kw fun kx hkx =>
            ite_bounds_congr (hBoundX kx hkx) fun hx1 => by
              rw [hRead _ (int_toNat_lt_of_bounds h1) _ (int_toNat_lt_of_bounds hx1)]
    have hCntY : (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then c + 1 else c) 0 =
      (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then c + 1 else c) 0 :=
      list_foldl_congr fun _ ky hky => ite_bounds_congr (hBoundY ky (List.mem_range.mp hky)) fun _ => rfl
    have hCntX : (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then c + 1 else c) 0 =
      (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then c + 1 else c) 0 :=
      list_foldl_congr fun _ kx hkx => ite_bounds_congr (hBoundX kx (List.mem_range.mp hkx)) fun _ => rfl
    rw [hSumEq, hCntY, hCntX]

theorem evalNePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalNePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalNePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | max =>
    dsimp only; congr 1
    exact pool2d_foldl_congr
      (fun accX u => let v := neNorm u; match accX with | none => some v | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur))
      none hBoundY hBoundX hRead
  | avg scaleBits =>
    dsimp only; congr 2
    exact pool2d_foldl_congr (fun accX u => macAdd accX (macProd u 0x3c00))
      { val := 0, posInf := false, negInf := false } hBoundY hBoundX hRead

theorem evalPeReduceCell_read_congr
    {sH sD w : Nat} {kind : PeReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ h < sH, ∀ d < sD, ∀ x < w, r1 h d x = r2 h d x) :
    evalPeReduceCell sH sD w kind r1 = evalPeReduceCell sH sD w kind r2 := by
  unfold evalPeReduceCell
  cases (kind.reducer == 2 || kind.reducer == 3)
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    dsimp only
    apply congrArg (evalPeRedPostOp kind.postOp)
    refine (fun (g : F16Exact → F16Exact → F16Exact) {a b : F16Exact} (h : a = b) =>
      show (match kind.eps? with | some ep => g a ep | none => a) =
           (match kind.eps? with | some ep => g b ep | none => b) by rw [h]) _ ?_
    refine (fun (f : F16Exact → F16Exact → F16Exact) {a b : F16Exact} (h : a = b) =>
      show (match kind.scale? with | some sc => f a sc | none => a) =
           (match kind.scale? with | some sc => f b sc | none => b) by rw [h]) _ ?_
    refine list_foldl_congr fun _ h hh => list_foldl_congr fun accD d hd =>
      congrArg (peRedAdd24 accD) <| congrArg (fun p : F16Exact × F16Exact => peRedAdd24 p.1 p.2) <|
      list_foldl_congr fun p s _ =>
      congrArg (fun sv => if (s % 2 == 0) = true then (peRedAdd24 p.1 sv, p.2) else (p.1, peRedAdd24 p.2 sv)) <|
      list_foldl_congr fun sv b _ => ?_
    by_cases hoff : s * 32 + b * 8 ≥ w
    · simp only [hoff, ↓reduceIte]
    · simp only [hoff, ↓reduceIte]
      have hAdd : ∀ {a₁ a₂ b₁ b₂ : F16Exact}, a₁ = a₂ → b₁ = b₂ → peRedAdd11 a₁ b₁ = peRedAdd11 a₂ b₂ :=
        fun ha hb => by rw [ha, hb]
      refine congrArg (fun bv => if (b == 0) = true then bv else peRedAdd11 sv bv) ?_
      repeat (any_goals apply hAdd)
      all_goals
        split
        · rename_i hx; rw [heq h (List.mem_range.mp hh) d (List.mem_range.mp hd) _ hx]
        · rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    dsimp only; congr 1
    exact list_foldl_congr fun _ h hh => list_foldl_congr fun _ d hd =>
      list_foldl_congr fun _ x hx => by
        rw [heq h (List.mem_range.mp hh) d (List.mem_range.mp hd) x (List.mem_range.mp hx)]

theorem evalNeChannelReducePixel_read_congr
    {cin oy ox : Nat} {kind : NeChannelReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ ch < cin, r1 ch oy ox = r2 ch oy ox) :
    evalNeChannelReducePixel cin kind r1 oy ox =
    evalNeChannelReducePixel cin kind r2 oy ox := by
  unfold evalNeChannelReducePixel
  cases kind <;> dsimp only <;>
    first | (congr 1; exact list_foldl_congr fun _ ch hch => by rw [heq ch (List.mem_range.mp hch)])
          | (congr 2; exact list_foldl_congr fun _ ch hch => by rw [heq ch (List.mem_range.mp hch)])

theorem evalNeMatmulCell_read_congr {k : Nat} {scaleBits : UInt16}
    {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k scaleBits a1 b1 = evalNeMatmulCell k scaleBits a2 b2 := by
  unfold evalNeMatmulCell
  rw [list_foldl_congr fun _ ki hki => by
    have hlt := List.mem_range.mp hki; rw [ha ki hlt, hb ki hlt]]

end Vane.Proofs.MachinePortHelpers
