module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Pure-Nat Arithmetic Helpers (`Vane.Proofs.MachinePortHelpers.Arith`)

Pure-`Nat` parity, div/mod, interval & `Array.ofFn` helpers, plus shared `Except` elimination helpers. Split from `Vane.Proofs.MachinePortHelpers`.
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

theorem div_mod_lt_mul2 {j s1 s2 n1 n2 : Nat}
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

theorem not_in_interval_of_disj {lo hi x : Nat} (h : hi ≤ x ∨ x < lo) :
    ¬(lo ≤ x ∧ x < hi) :=
  fun hIn => h.elim (Nat.not_lt.mpr · hIn.2) (Nat.not_le.mpr · hIn.1)

theorem gt_one_of_pos_ne_one {n : Nat} (hp : 0 < n) (hne : n ≠ 1) : n > 1 :=
  Nat.lt_of_le_of_ne hp (Ne.symm hne)

theorem int_toNat_lt_of_bounds {x : Int} {n : Nat} (h : 0 ≤ x ∧ x < (n : Int)) :
    x.toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h.1]; exact h.2)

theorem clamp_int_lt {x : Int} {n : Nat} (hn : n ≠ 0) :
    (if x < 0 then 0 else min (n - 1) x.toNat) < n := by
  by_cases hx : x < 0
  · rw [ite_eq_left hx]; exact Nat.pos_of_ne_zero hn
  · rw [ite_eq_right hx]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)

theorem add_ge_lt_contra {base ext b : Nat} (hge : base + ext ≤ b) (hlt : b - base < ext) :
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

theorem ex_ite_err {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r :=
  except_ite_throw_ok h

theorem ex_ite_prop_err {α : Type} {P : Prop} [Decidable P] {msg : String}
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

theorem ex_port_mode_split {α1 α2 β : Type}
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

theorem ex_skip_bind_5 {α1 α2 α3 α4 α5 β : Type}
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

theorem ex_axis_stride_jp (bad : Nat → Bool) {ext : Nat} {m : Except String UInt32}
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

theorem ex_dma_bar_pair {α : Type} {ws : Array DecodedWrite} {loAddr hiAddr : Nat}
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

theorem ex_opt_reg_guard {α : Type} {ws : Array DecodedWrite} {addr : Nat}
    {c : DecodedWrite → Bool} {e : DecodedWrite → String} {jp : Unit → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w => if c w = true then Except.error (e w) >>= jp else jp ()
      | _ => jp ()) = .ok r) : jp () = .ok r := by
  cases hF : ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) <;> rw [hF] at h
  · exact h
  · exact (ex_ite_err h).2

theorem ex_opt_reg_guard2 {α : Type} {ws : Array DecodedWrite} {addr : Nat}
    {c : DecodedWrite → Bool} {e : DecodedWrite → String} {pNone : Prop} [Decidable pNone] {eNone : String}
    {jp : Unit → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w => if c w = true then Except.error (e w) >>= jp else jp ()
      | none => if pNone then Except.error eNone >>= jp else jp ()) = .ok r) : jp () = .ok r := by
  cases hF : ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) <;> rw [hF] at h
  · exact (ex_ite_prop_err h).2
  · exact (ex_ite_err h).2


end Vane.Proofs.MachinePortHelpers
