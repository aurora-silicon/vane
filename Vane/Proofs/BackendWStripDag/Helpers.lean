module
public import Vane.Spec.DagAneDesc

import Vane.Proofs.BackendPe
import Vane.Proofs.StripHelpers

public section

/-!
# BackendWStripDag — Arithmetic & Packed-Output Offset Helpers
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Spec Vane.Spec.Machine Vane.Proofs

-- ============================================================================
-- 0. Compact Zero-Omega Arithmetic Helpers
-- ============================================================================

theorem add_succ_eq_succ_add (a b : Nat) : a + (b + 1) = (a + 1) + b := by
  rw [Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]

theorem ite_prop_map_congr_then {p : Prop} [Decidable p] {α β : Type} (f : α → β) {a b c : α} (h : f a = f b) :
    f (if p then a else c) = f (if p then b else c) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte, h]

-- ============================================================================
-- 1. `packedOutOffset` Arithmetic & Disjointness Lemmas
-- ============================================================================

theorem packedOutOffset_go_shift (outs : Array DagAneOutput) (oi : Nat) :
    ∀ (rem j acc : Nat), rem = min oi outs.size - j →
      packedOutOffset.go outs oi j acc = acc + packedOutOffset.go outs oi j 0
  | 0, j, acc, hrem => by
    unfold packedOutOffset.go; simp only [Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hrem.symm), ↓reduceDIte, Nat.add_zero]
  | r + 1, j, acc, hrem => by
    obtain ⟨hlt, hr⟩ := StripHelpers.sub_eq_succ_lt hrem; unfold packedOutOffset.go; simp only [hlt, ↓reduceDIte]
    have hjLt : j < outs.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    rw [packedOutOffset_go_shift outs oi r (j + 1) (acc + surfSpan (outs[j]'hjLt).dims) hr,
        packedOutOffset_go_shift outs oi r (j + 1) (0 + surfSpan (outs[j]'hjLt).dims) hr, Nat.zero_add, Nat.add_assoc]

theorem packedOutOffset_succ {outs : Array DagAneOutput} {oi : Nat} (hoi : oi < outs.size) :
    packedOutOffset outs (oi + 1) = packedOutOffset outs oi + surfSpan outs[oi].dims := by
  have hMin1 : min (oi + 1) outs.size = oi + 1 := Nat.min_eq_left hoi
  have hMin0 : min oi outs.size = oi := Nat.min_eq_left (Nat.le_of_lt hoi)
  have hGo : ∀ (rem j : Nat), rem = oi - j → j ≤ oi →
      packedOutOffset.go outs (oi + 1) j 0 = packedOutOffset.go outs oi j 0 + surfSpan (outs[oi]'hoi).dims := by
    intro rem; induction rem with
    | zero =>
      intro j hrem hj; obtain rfl : j = oi := Nat.le_antisymm hj (Nat.le_of_sub_eq_zero hrem.symm)
      conv => lhs; unfold packedOutOffset.go
      simp only [hMin1, Nat.lt_succ_self, ↓reduceDIte]
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [hMin1, hMin0, Nat.lt_irrefl, ↓reduceDIte]
    | succ r ih =>
      intro j hrem hj; obtain ⟨hlt, hr⟩ := StripHelpers.sub_eq_succ_lt hrem
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [hMin1, hMin0, Nat.lt_succ_of_lt hlt, hlt, ↓reduceDIte]
      rw [packedOutOffset_go_shift outs (oi + 1) (min (oi + 1) outs.size - (j + 1)) (j + 1) _ rfl,
          packedOutOffset_go_shift outs oi (min oi outs.size - (j + 1)) (j + 1) _ rfl, ih (j + 1) hr hlt]
      simp only [Nat.zero_add, Nat.add_assoc]
  exact hGo oi 0 (Nat.sub_zero oi).symm (Nat.zero_le _)

theorem packedOutOffset_mono {outs : Array DagAneOutput} {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ outs.size) : packedOutOffset outs a ≤ packedOutOffset outs b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · rw [packedOutOffset_succ hb]
      exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb)) (Nat.le_add_right _ _)

theorem packedOutOffset_slot_le {outs : Array DagAneOutput} {oj oi : Nat}
    (hlt : oj < oi) (hoi : oi ≤ outs.size) :
    packedOutOffset outs oj + surfSpan (outs[oj]'(Nat.lt_of_lt_of_le hlt hoi)).dims ≤ packedOutOffset outs oi := by
  rw [← packedOutOffset_succ (Nat.lt_of_lt_of_le hlt hoi)]; exact packedOutOffset_mono hlt hoi

theorem surfOffset_lt_surfSpan {d : TensorDims} {ch r col : Nat}
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w) : surfOffset d ch r col < surfSpan d :=
  surfOffset_lt_span hch hr hcol

theorem packedOutOffset_outside_slot {outs : Array DagAneOutput} {j : Fin outs.size} {oi : Nat}
    (hOiLt : oi < outs.size) (hjNe : j.val ≠ oi)
    {ch : Fin (outs[j]'j.isLt).dims.c} {r : Fin (outs[j]'j.isLt).dims.h} {col : Fin (outs[j]'j.isLt).dims.w} :
    packedOutOffset outs j.val + surfOffset (outs[j]'j.isLt).dims ch.val r.val col.val < packedOutOffset outs oi ∨
    packedOutOffset outs oi + surfSpan (outs[oi]'hOiLt).dims ≤
      packedOutOffset outs j.val + surfOffset (outs[j]'j.isLt).dims ch.val r.val col.val := by
  have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
  rcases Nat.lt_or_gt_of_ne hjNe with hjLt | hoiLt
  · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOffLt _)
      (packedOutOffset_slot_le (outs := outs) hjLt (Nat.le_of_lt hOiLt)))
  · exact Or.inr (Nat.le_trans (packedOutOffset_slot_le (outs := outs) hoiLt (Nat.le_of_lt j.isLt)) (Nat.le_add_right _ _))


end Vane.Proofs
