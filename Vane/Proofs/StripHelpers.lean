module

public import Vane.Tiling

public section

/-!
# Shared Ceiling-Division & Strip-Band Arithmetic Helpers

Minimal-import (`Vane.Tiling` only) lemmas shared across `BackendPass`, `BackendWStripDag`,
`BackendStripDag`, `CoreToHwx.ConstBinary`, and `CoreToHwx.MatmulView` without pulling heavy
DAG/pass proof modules into each other's closures.
-/

namespace Vane.Proofs.StripHelpers

open Vane.Tiling

theorem ceilDiv_eq_of_pos (a b : Nat) (hb : b > 0) :
    ceilDiv a b = (a + b - 1) / b := by
  unfold ceilDiv; rw [beq_false_of_ne (Nat.ne_of_gt hb)]; rfl

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  rw [ceilDiv_eq_of_pos a b hb]
  have hle : a + (b - 1) ≤ (a + b - 1) / b * b + (b - 1) := by
    conv => lhs; rw [← Nat.add_sub_assoc hb a, ← Nat.div_add_mod' (a + b - 1) b]
    exact Nat.add_le_add_left (Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)) _
  exact Nat.le_of_add_le_add_right hle

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull := by
  rw [ceilDiv_eq_of_pos hFull hOut hb] at hs
  have h1 : s * hOut + hOut ≤ hFull + hOut - 1 :=
    Nat.le_trans (Nat.succ_mul s hOut ▸ Nat.mul_le_mul_right hOut hs)
      (Nat.div_mul_le_self (hFull + hOut - 1) hOut)
  exact Nat.lt_of_add_lt_add_right
    (Nat.lt_of_le_of_lt h1 (Nat.sub_lt (Nat.lt_of_lt_of_le hb (Nat.le_add_left hOut hFull)) Nat.zero_lt_one))

theorem ceilDiv_pred_mul_lt {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (ceilDiv a b - 1) * b < a := by
  have hPos : 0 < ceilDiv a b := Nat.pos_of_ne_zero fun h0 => by
    have hle := ceilDiv_mul_ge (a := a) hb
    rw [h0, Nat.zero_mul] at hle
    exact Nat.not_lt_of_ge hle ha
  exact stripOutBand_lt_full hb (Nat.sub_lt hPos Nat.zero_lt_one)

theorem lt_of_lt_ceilDiv_mul {x a b : Nat} (hx : x < a) (hb : 0 < b) :
    x < ceilDiv a b * b :=
  Nat.lt_of_lt_of_le hx (ceilDiv_mul_ge hb)

theorem mod2_of_mod64 {x : Nat} (h : x % 64 = 0) : x % 2 = 0 := by
  have hdm := Nat.div_add_mod x 64
  rw [h, Nat.add_zero] at hdm
  rw [← hdm, Nat.mul_mod, show (64 : Nat) % 2 = 0 from rfl, Nat.zero_mul, Nat.zero_mod]

theorem sub_eq_succ_lt {a b r : Nat} (h : r + 1 = b - a) : a < b ∧ r = b - (a + 1) := by
  have hlt : a < b := Nat.lt_of_sub_ne_zero fun hz => by rw [hz] at h; cases h
  exact ⟨hlt, Nat.succ.inj (by rw [← Nat.add_one, h, Nat.sub_succ, Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt)])⟩

theorem min_eq_of_ge_left {w a b : Nat} (hwa : w ≤ a) (hab : a ≤ b) : min w b = min w a := by
  rw [Nat.min_eq_left (Nat.le_trans hwa hab), Nat.min_eq_left hwa]

theorem sub_lt_of_le_of_lt {a b c : Nat} (hab : a ≤ b) (hbc : b < c) : b - a < c - a :=
  Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le hab, Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt hab hbc))]; exact hbc)

theorem add_lt_of_sub_lt {a b c d : Nat} (h : c < b - a) (hb : b ≤ d) : a + c < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' h) hb

end Vane.Proofs.StripHelpers
