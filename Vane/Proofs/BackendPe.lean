module

import all Vane.Pe
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
public import Vane.Spec.PeAneDesc
public import Vane.Backend.ValidatePe

public section

/-!
# Shared Planar Engine & surface-layout proof helpers

Provides reusable surface-bound, broadcast-index, and validator-helper lemmas
(`surfOffset_lt_span`, `allCoords_eq_true`, `guardOk_ok`, `guardDims_ok`,
`requireSome_ok`, `requireNone_ok`, `checkChainReg_sound`, `binaryOp_ofWord_regValue`,
`bcastIdx_lt_dim`) consumed by the DAG, H-strip, W-strip, and 2D-strip backend proofs.
-/

namespace Vane.Proofs

open Vane.Float16 Vane.Register Vane.Pe Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 1. Surface Layout & Coordinate Lemmas
-- ============================================================================

private theorem row_col_lt_plane {d : TensorDims} {r col : Nat} (hr : r < d.h) (hw : col < d.w) :
    r * surfRow d + 2 * col < surfPlane d :=
  mul_add_lt_mul hr (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw (Nat.zero_lt_succ 1)) (alignUp_ge _ 64))

theorem surfOffset_lt_span {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col < surfSpan d := by
  unfold surfOffset surfSpan; rw [Nat.add_assoc]; exact mul_add_lt_mul hc (row_col_lt_plane hr hw)

theorem allCoords_eq_true (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := by
  unfold Machine.allCoords; simp only [List.all_eq_true, List.mem_range]
  intro ch hc r hr col hw; exact hf ch hc r hr col hw

-- ============================================================================
-- 2. Bridges Between `ValidatePe` and `Machine`
-- ============================================================================

theorem guardOk_ok {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

theorem guardDims_ok {c h w : Nat} {d : TensorDims} {msg : String}
    (hG : guardOk (c == d.c && h == d.h && w == d.w) msg = .ok ()) :
    c = d.c ∧ h = d.h ∧ w = d.w := by
  have hG := guardOk_ok hG; simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact ⟨hG.1.1, hG.1.2, hG.2⟩

theorem requireSome_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

theorem requireNone_ok {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

theorem checkChainReg_sound {α : Type} [PeScalar α]
    {ws : Array DecodedWrite} {addr : Nat} {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := α) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := by
  unfold checkChainReg at h; unfold Machine.chainConst
  cases expected with
  | none => cases hfind : ws.find? (·.byteAddr == addr) with | none => rfl | some _ => rw [hfind] at h; cases h
  | some c =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => rw [hfind] at h; cases h
    | some w =>
      rw [hfind] at h; dsimp only at h ⊢
      cases hval : (w.value != f16ToF32Bits c) with
      | true => rw [hval] at h; cases h
      | false =>
        rw [hval] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hwid : Machine.isWidenedF16 w.value with
        | false => rw [hwid] at h; cases h
        | true => rw [bne_eq_false_iff_eq.mp hval]; rfl

theorem binaryOp_ofWord_regValue (op : PeBinOp) :
    Machine.BinaryOp.ofWord? op.regValue = some (peBinOpToMachine op) := by cases op <;> rfl

theorem bcastIdx_lt_dim {d dout i : Nat} (hd : 0 < d) (h : d = 1 ∨ d = dout) (hi : i < dout) :
    Machine.bcastIdx d i < d := by
  unfold Machine.bcastIdx
  cases h1 : (d == 1) with | true => exact hd | false => exact (h.resolve_left (beq_eq_false_iff_ne.mp h1)) ▸ hi

end Vane.Proofs
