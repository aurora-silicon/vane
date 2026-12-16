module

public import Vane.Backend.Validate2DStripDag
public import Vane.Proofs.StripHelpers
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.ProofHelpers

public section

/-!
# Verified End-to-End 2D (`W × H`) Spatial Strip Splitting Soundness Proof

Proves:
1. 2D sub-rectangle output write preservation (`writeRegion_preserves_other_2d_cells`) via
   `MemPort.coordOf` and `MemPort.inWrittenRow` for any `x0 % 32 = 0` and `(x1 - x0) % 32 = 0 ∨ x1 = fullW`.
2. Horizontal column-crop `RegionMatches` transport (`cropColRegion_matches`).
3. Exact 2D halo-padded `1x1` and `3x3` (`neConv` and `neConvQuant`) convolution equivalence
   on valid column sub-intervals `[nextCLo, nextCHi)` (`strip2d_neConv_eval_eq`,
   `strip2d_neConvQuantInt_eval_eq`).
4. Single-tile soundness (`validate2DStripSteps_sound`), inner row-loop induction
   (`validate2DStripRowLoop_sound`), outer column-loop induction (`validate2DStripColLoop_sound`),
   and top-level `validate2DStripDagHwx_sound` & `validate2DStripDagHwx_strict_extract`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.Validate2DStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact Monadic & Arithmetic Helpers
-- ============================================================================

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

private theorem ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P :=
  ebind h fun a ha h => ebind h fun b hb h => k a b ha hb h

private theorem ebind_d {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := ebind h fun a _ hf => k a hf

private theorem ebind_g {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by
  cases c with | true => exact k rfl h | false => cases h

private theorem ebind_g2 {β : Type} {P : Prop} {c1 c2 : Bool} {m1 m2 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → f = .ok r → P) : P :=
  ebind_g h fun h1 h => ebind_g h fun h2 h => k h1 h2 h

private theorem ebind_g3 {β : Type} {P : Prop} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → c3 = true → f = .ok r → P) : P :=
  ebind_g2 h fun h1 h2 h => ebind_g h fun h3 h => k h1 h2 h3 h

private theorem guard3_ok {β : Type} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ f = .ok r :=
  ebind_g3 h fun h1 h2 h3 hf => ⟨h1, h2, h3, hf⟩

private theorem ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P := ebind_g h fun hc hf => k (beq_iff_eq.mp hc) hf

private theorem ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P := by
  cases o with | none => cases h | some a => exact k a rfl h

private theorem int_sub_toNat_lt {a b n : Nat} (h0 : 0 ≤ (a : Int) - (b : Int))
    (hLt : (a : Int) - (b : Int) < (n : Int)) : ((a : Int) - (b : Int)).toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hLt)

private theorem lt_min_iff_of_lt_right2d {x a b : Nat} (hb : x < b) : x < min a b ↔ x < a := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]; exact ⟨fun _ => Nat.lt_of_lt_of_le hb h, fun _ => hb⟩

private theorem alignUp64_self_of_mod32 {n : Nat} (h : n % 32 = 0) : alignUp (2 * n) 64 = 2 * n := by
  unfold alignUp
  have h64 : (2 * n) % 64 = 0 := by omega
  simp only [show ((64 : Nat) == 0) = false from rfl, h64, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem alignUp64_add_of_mod32 {x0 w : Nat} (hx0 : x0 % 32 = 0) :
    2 * x0 + alignUp (2 * w) 64 = alignUp (2 * (x0 + w)) 64 := by
  unfold alignUp
  have hMod : (2 * (x0 + w)) % 64 = (2 * w) % 64 := by omega
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hMod]
  split <;> omega

private theorem alignUp64_mono {a b : Nat} (hab : a ≤ b) : alignUp a 64 ≤ alignUp b 64 := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> rename_i h1 h2 <;> simp only [beq_iff_eq] at h1 h2 <;> omega

-- ============================================================================
-- 1. 2D Sub-Rectangle Output Write Preservation & Crop Region Transport
-- ============================================================================

private theorem output2DSurfRegion_outside
    (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 x0 x1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hx01 : x0 < x1) (hx1 : x1 ≤ d.w)
    (hx0Mod : x0 % 32 = 0)
    (hxEdge : (x1 - x0) % 32 = 0 ∨ x1 = d.w)
    (hr : r < d.h) (hcol : col < d.w)
    (hOut : ¬(y0 ≤ r ∧ r < y1 ∧ x0 ≤ col ∧ col < x1)) :
    let p := (output2DSurfRegion out0 d y0 x0).port
    let b := surfOffset d ch r col
    p.coordOf d.c (y1 - y0) (x1 - x0) b = none ∧
    p.inWrittenRow d.c (y1 - y0) (x1 - x0) (p.extent d.c (y1 - y0) (x1 - x0)) b = false := by
  intro p b
  have hRowGe : 2 * d.w ≤ surfRow d := alignUp64_ge (2 * d.w)
  have hRowPos : 0 < surfRow d := by omega
  have hColBound : 2 * x0 + alignUp (2 * (x1 - x0)) 64 ≤ surfRow d := by
    have h1 := alignUp64_add_of_mod32 (w := x1 - x0) hx0Mod
    rw [Nat.add_sub_of_le (Nat.le_of_lt hx01)] at h1
    rw [h1]
    exact alignUp64_mono (by omega)
  have hWriteGe2W : 2 * (x1 - x0) ≤ alignUp (2 * (x1 - x0)) 64 := alignUp64_ge _
  by_cases hltBase : b < p.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase,
           by unfold MemPort.inWrittenRow
              simp only [p, output2DSurfRegion, show b < y0 * surfRow d + 2 * x0 from hltBase,
                decide_true, Bool.true_or, ↓reduceIte]⟩
  · have hGeBase : y0 * surfRow d + 2 * x0 ≤ surfOffset d ch r col := Nat.le_of_not_lt hltBase
    have hKillByY : ∀ (q k xb : Nat), k < d.h → y1 - y0 ≤ k → xb < surfRow d →
        b - p.base = q * surfPlane d + (k * surfRow d + xb) →
        p.coordOf d.c (y1 - y0) (x1 - x0) b = none ∧
        p.inWrittenRow d.c (y1 - y0) (x1 - x0) (p.extent d.c (y1 - y0) (x1 - x0)) b = false := by
      intro q k xb hk hkGe hxb hDiff
      have hRemLt : k * surfRow d + xb < surfPlane d := mul_add_lt_mul hk hxb
      have hRemEq : (b - p.base) % surfPlane d = k * surfRow d + xb := by
        rw [hDiff, (div_mod_linear (a := q) hRemLt).2]
      have hYEq : (b - p.base) % surfPlane d / surfRow d = k := by
        rw [hRemEq, (div_mod_linear (a := k) hxb).1]
      have hNotLt : ¬((b - p.base) % surfPlane d / surfRow d < y1 - y0) := by rw [hYEq]; omega
      refine ⟨?_, ?_⟩
      · unfold MemPort.coordOf
        simp only [p, output2DSurfRegion] at hltBase hNotLt ⊢
        simp only [hltBase, ↓reduceIte, hNotLt, false_and, and_false]
      · dsimp only [MemPort.inWrittenRow, p, output2DSurfRegion]
        split
        · rfl
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inl (Or.inr hNotLt)
    have hKillByX : ∀ (q k xb : Nat), k < d.h → xb < surfRow d →
        alignUp (2 * (x1 - x0)) 64 ≤ xb →
        b - p.base = q * surfPlane d + (k * surfRow d + xb) →
        p.coordOf d.c (y1 - y0) (x1 - x0) b = none ∧
        p.inWrittenRow d.c (y1 - y0) (x1 - x0) (p.extent d.c (y1 - y0) (x1 - x0)) b = false := by
      intro q k xb hk hxb hxbGe hDiff
      have hRemLt : k * surfRow d + xb < surfPlane d := mul_add_lt_mul hk hxb
      have hRemEq : (b - p.base) % surfPlane d = k * surfRow d + xb := by
        rw [hDiff, (div_mod_linear (a := q) hRemLt).2]
      have hXbEq : (b - p.base) % surfPlane d % surfRow d = xb := by
        rw [hRemEq, (div_mod_linear (a := k) hxb).2]
      have hNotX1 : ¬((b - p.base) % surfPlane d % surfRow d / 2 < x1 - x0) := by
        rw [hXbEq]; omega
      have hNotX2 : ¬((b - p.base) % surfPlane d % surfRow d < alignUp (2 * (x1 - x0)) 64) := by
        rw [hXbEq]; omega
      refine ⟨?_, ?_⟩
      · unfold MemPort.coordOf
        simp only [p, output2DSurfRegion] at hltBase hNotX1 ⊢
        simp only [hltBase, ↓reduceIte, hNotX1, and_false]
      · dsimp only [MemPort.inWrittenRow, p, output2DSurfRegion]
        split
        · rfl
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inr hNotX2
    by_cases hColGe : x0 ≤ col
    · by_cases hRGe : y0 ≤ r
      · have hDiff : b - p.base = ch * surfPlane d + ((r - y0) * surfRow d + 2 * (col - x0)) := by
          change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - (y0 * surfRow d + 2 * x0) =
            ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * (col - x0))
          have hSubR : (r - y0) * surfRow d = r * surfRow d - y0 * surfRow d := Nat.sub_mul r y0 (surfRow d)
          have hLeR : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ hRGe
          omega
        by_cases hRlt : r < y1
        · have hColGeX1 : x1 ≤ col := by omega
          have hMod : (x1 - x0) % 32 = 0 := by
            rcases hxEdge with hm | hEq
            · exact hm
            · omega
          have hAlignEq : alignUp (2 * (x1 - x0)) 64 = 2 * (x1 - x0) := alignUp64_self_of_mod32 hMod
          exact hKillByX ch (r - y0) (2 * (col - x0)) (by omega) (by omega) (by omega) hDiff
        · exact hKillByY ch (r - y0) (2 * (col - x0)) (by omega) (by omega) (by omega) hDiff
      · have hRLt : r < y0 := Nat.lt_of_not_le hRGe
        have hChPos : 0 < ch := Nat.pos_of_ne_zero fun hcEq => by
          simp only [surfOffset, hcEq, Nat.zero_mul, Nat.zero_add] at hGeBase
          have h1 : r * surfRow d + 2 * col < y0 * surfRow d := mul_add_lt_mul hRLt (by omega)
          omega
        have hDiff : b - p.base = (ch - 1) * surfPlane d + ((d.h + r - y0) * surfRow d + 2 * (col - x0)) := by
          change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - (y0 * surfRow d + 2 * x0) =
            (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * (col - x0))
          have h1 : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d :=
            (pred_mul_add hChPos).symm
          have h2 : (d.h + r - y0) * surfRow d = d.h * surfRow d + r * surfRow d - y0 * surfRow d := by
            rw [Nat.sub_mul, Nat.add_mul]
          have h3 : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
          omega
        exact hKillByY (ch - 1) (d.h + r - y0) (2 * (col - x0)) (by omega) (by omega) (by omega) hDiff
    · have hColLt : col < x0 := Nat.lt_of_not_le hColGe
      have hXbLt : surfRow d + 2 * col - 2 * x0 < surfRow d := by omega
      have hXbGe : alignUp (2 * (x1 - x0)) 64 ≤ surfRow d + 2 * col - 2 * x0 := by omega
      by_cases hRGt : y0 < r
      · have hDiff : b - p.base = ch * surfPlane d + ((r - 1 - y0) * surfRow d + (surfRow d + 2 * col - 2 * x0)) := by
          change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - (y0 * surfRow d + 2 * x0) =
            ch * (d.h * surfRow d) + ((r - 1 - y0) * surfRow d + (surfRow d + 2 * col - 2 * x0))
          have h1 : (r - 1 - y0) * surfRow d + surfRow d = (r - y0) * surfRow d := by
            rw [← Nat.succ_mul]
            congr 1; omega
          have h2 : (r - y0) * surfRow d = r * surfRow d - y0 * surfRow d := Nat.sub_mul r y0 (surfRow d)
          have h3 : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ (by omega)
          omega
        exact hKillByX ch (r - 1 - y0) (surfRow d + 2 * col - 2 * x0) (by omega) hXbLt hXbGe hDiff
      · have hRLe : r ≤ y0 := Nat.not_lt.mp hRGt
        have hChPos : 0 < ch := Nat.pos_of_ne_zero fun hcEq => by
          simp only [surfOffset, hcEq, Nat.zero_mul, Nat.zero_add] at hGeBase
          have h1 : r * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hRLe
          omega
        have hDiff : b - p.base = (ch - 1) * surfPlane d + ((d.h + r - 1 - y0) * surfRow d + (surfRow d + 2 * col - 2 * x0)) := by
          change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - (y0 * surfRow d + 2 * x0) =
            (ch - 1) * (d.h * surfRow d) + ((d.h + r - 1 - y0) * surfRow d + (surfRow d + 2 * col - 2 * x0))
          have h1 : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d :=
            (pred_mul_add hChPos).symm
          have h2 : (d.h + r - 1 - y0) * surfRow d + surfRow d = (d.h + r - y0) * surfRow d := by
            rw [← Nat.succ_mul]
            congr 1; omega
          have h3 : (d.h + r - y0) * surfRow d = d.h * surfRow d + r * surfRow d - y0 * surfRow d := by
            rw [Nat.sub_mul, Nat.add_mul]
          have h4 : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
          omega
        exact hKillByX (ch - 1) (d.h + r - 1 - y0) (surfRow d + 2 * col - 2 * x0) (by omega) hXbLt hXbGe hDiff

/-- Writing a 2D tile `[y0, y1) × [x0, x1)` through `output2DSurfRegion` preserves every element
    outside `[y0, y1) × [x0, x1)` across ALL channels `0 .. d.c - 1`. -/
theorem writeRegion_preserves_other_2d_cells
    (buf : Surface UInt16) (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 x0 x1 : Nat} (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hx01 : x0 < x1) (hx1 : x1 ≤ d.w)
    (hx0Mod : x0 % 32 = 0) (hxEdge : (x1 - x0) % 32 = 0 ∨ x1 = d.w)
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (hOut : ¬(y0 ≤ r.val ∧ r.val < y1 ∧ x0 ≤ col.val ∧ col.val < x1)) :
    let p := (output2DSurfRegion out0 d y0 x0).port
    (writeRegion buf p d.c (y1 - y0) (x1 - x0) (p.extent d.c (y1 - y0) (x1 - x0)) val).getD
      (surfOffset d ch.val r.val col.val / 2) none =
    buf.getD (surfOffset d ch.val r.val col.val / 2) none := by
  rcases output2DSurfRegion_outside out0 d (ch := ch.val) hy01 hy1 hx01 hx1 hx0Mod hxEdge r.isLt col.isLt hOut with
    ⟨hCoord, hRow⟩
  exact read_writeRegion_outside_cell buf (surfOffset_even d ch.val r.val col.val) hCoord hRow val

/-- Slice a 2D sub-rectangle `[rLo, rHi) × [cLo, cHi)` out of a global fp16 tensor `t`. -/
def sliceTensor2D (fullD : TensorDims) (t : Tensor UInt16 fullD) (rLo rHi cLo cHi : Nat)
    (hRHi : rHi ≤ fullD.h) (hCHi : cHi ≤ fullD.w) :
    Tensor UInt16 { fullD with h := rHi - rLo, w := cHi - cLo } :=
  fun ch oy ox =>
    t ch ⟨rLo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hRHi⟩
         ⟨cLo + ox.val, StripHelpers.add_lt_of_sub_lt ox.isLt hCHi⟩

private theorem surfaceOf_getD_2dInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (t : Tensor UInt16 fullD) {inLo inHi inX0 inX1 : Nat}
    (hRHi : inHi ≤ fullD.h) (hCHi : inX1 ≤ fullD.w)
    (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (ox : Fin (inX1 - inX0)) :
    (surfaceOf fullD t).getD
      ((input2DSurfRegion s fullD inLo inX0).port.offset ch.val oy.val ox.val / 2) none =
    some (sliceTensor2D fullD t inLo inHi inX0 inX1 hRHi hCHi ch oy ox) := by
  simpa only [input2DSurfRegion, sliceTensor2D] using
    surfaceOf_getD_subWindow fullD t (y0 := inLo) (x0 := inX0) (ch := ch) (oy := oy.val) (ox := ox.val)
      (StripHelpers.add_lt_of_sub_lt oy.isLt hRHi) (StripHelpers.add_lt_of_sub_lt ox.isLt hCHi)

private theorem cropColRegion_offset (reg : MemRegion) (colOff ch oy ox : Nat) :
    (cropColRegion reg colOff).port.offset ch oy ox = reg.port.offset ch oy (colOff + ox) := by
  simp only [cropColRegion, MemPort.offset, Nat.mul_add]
  omega

private theorem cropColRegion_matches {st : ProgState} {reg : MemRegion}
    {d : TensorDims} {localT : Tensor UInt16 d} {colOff outW : Nat}
    (hBound : colOff + outW ≤ d.w)
    (hM : RegionMatches st reg d localT) :
    RegionMatches st (cropColRegion reg colOff) { d with w := outW }
      (fun ch oy ox => localT ch oy ⟨colOff + ox.val, by have := ox.isLt; dsimp only at this; omega⟩) := by
  rcases hM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch oy ox => ?_⟩
  rw [cropColRegion_offset]
  exact hElem ch oy ⟨colOff + ox.val, by have := ox.isLt; dsimp only at this; omega⟩

-- ============================================================================
-- 2. 2D Halo-Padded 1x1 & 3x3 `neConv` / `neConvQuant` Exact Equivalence
-- ============================================================================

private theorem strip2d_halo_row_bridge
    {hFull outLo outHi inLo inHi kh kw pt pl oy ky : Nat}
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hoy : oy < outHi - outLo) (hky : ky < kh) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    ((0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) ∧
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int)) ↔
     (0 ≤ (((outLo + oy) + ky : Nat) : Int) - (pt : Int) ∧
      (((outLo + oy) + ky : Nat) : Int) - (pt : Int) < (hFull : Int))) ∧
    (0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) →
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) →
      inLo + (((oy + ky : Nat) : Int) - (stripPt : Int)).toNat =
      ((((outLo + oy) + ky : Nat) : Int) - (pt : Int)).toNat) := by
  rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      haloInBand, Nat.sub_zero, Nat.add_zero, Prod.mk.injEq] at hHalo ⊢
    rw [Nat.min_eq_right hOutBounds.2] at hHalo
    rcases hHalo with ⟨rfl, rfl⟩
    rw [Nat.lt_one_iff.mp hky, Nat.add_zero, Nat.add_zero]
    simp only [Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast,
      hoy, StripHelpers.add_lt_of_sub_lt hoy hOutBounds.2]
    exact fun _ _ => trivial
  · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte, haloInBand, Prod.mk.injEq] at hHalo ⊢
    rcases hHalo with ⟨rfl, rfl⟩
    unfold stripPadTop
    by_cases h0 : outLo = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.not_le.mpr Nat.zero_lt_one, Nat.zero_add, Nat.sub_zero]
      constructor
      · constructor <;> intro ⟨h1, h2⟩ <;> omega
      · intro _ _; trivial
    · have hGe1 : 1 ≤ outLo := Nat.pos_of_ne_zero h0
      simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, hGe1,
        Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast]
      constructor
      · constructor <;> intro h <;> omega
      · intro _ _; omega

private theorem strip2d_halo_col_bridge
    {wFull inX0 inX1 cLo cHi kh kw pt pl ox kx : Nat}
    (hTile : inX0 ≤ cLo ∧ cLo < cHi ∧ cHi ≤ inX1 ∧ inX1 ≤ wFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hox : ox < inX1 - inX0) (hkx : kx < kw)
    (hValidX : (if kh == 3 then (if cLo == 0 then 0 else cLo + 1) else cLo) ≤ inX0 + ox ∧
               inX0 + ox < (if kh == 3 then (if cHi == wFull then wFull else cHi - 1) else cHi)) :
    ((0 ≤ ((ox + kx : Nat) : Int) - (pl : Int) ∧
      ((ox + kx : Nat) : Int) - (pl : Int) < ((inX1 - inX0 : Nat) : Int)) ↔
     (0 ≤ (((inX0 + ox) + kx : Nat) : Int) - (pl : Int) ∧
      (((inX0 + ox) + kx : Nat) : Int) - (pl : Int) < (wFull : Int))) ∧
    (0 ≤ ((ox + kx : Nat) : Int) - (pl : Int) →
      ((ox + kx : Nat) : Int) - (pl : Int) < ((inX1 - inX0 : Nat) : Int) →
      inX0 + (((ox + kx : Nat) : Int) - (pl : Int)).toNat =
        ((((inX0 + ox) + kx : Nat) : Int) - (pl : Int)).toNat ∧
      cLo ≤ inX0 + (((ox + kx : Nat) : Int) - (pl : Int)).toNat ∧
      inX0 + (((ox + kx : Nat) : Int) - (pl : Int)).toNat < cHi) := by
  rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hValidX
    rw [Nat.lt_one_iff.mp hkx, Nat.add_zero, Nat.add_zero]
    constructor
    · constructor <;> intro ⟨h1, h2⟩ <;> omega
    · intro _ _; refine ⟨by omega, by omega, by omega⟩
  · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte] at hValidX
    by_cases hCLo0 : cLo = 0 <;> by_cases hCHiW : cHi = wFull
    · subst cLo; subst cHi
      simp only [beq_self_eq_true, ↓reduceIte] at hValidX
      have hInX0 : inX0 = 0 := by omega
      have hInX1 : inX1 = wFull := by omega
      subst hInX0; subst hInX1
      constructor
      · constructor <;> intro ⟨h1, h2⟩ <;> omega
      · intro h1 h2; refine ⟨by omega, by omega, by omega⟩
    · subst cLo
      simp only [beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hCHiW, Bool.false_eq_true] at hValidX
      have hInX0 : inX0 = 0 := by omega
      subst hInX0
      constructor
      · constructor <;> intro ⟨h1, h2⟩ <;> omega
      · intro h1 h2; refine ⟨by omega, by omega, by omega⟩
    · subst cHi
      simp only [beq_eq_false_iff_ne.mpr hCLo0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hValidX
      have hInX1 : inX1 = wFull := by omega
      subst hInX1
      constructor
      · constructor <;> intro ⟨h1, h2⟩ <;> omega
      · intro h1 h2; refine ⟨by omega, by omega, by omega⟩
    · simp only [beq_eq_false_iff_ne.mpr hCLo0, beq_eq_false_iff_ne.mpr hCHiW, Bool.false_eq_true, ↓reduceIte] at hValidX
      constructor
      · constructor <;> intro ⟨h1, h2⟩ <;> omega
      · intro h1 h2; refine ⟨by omega, by omega, by omega⟩

/-- Exact fp16 MAC equivalence between a 2D halo-padded conv (`1x1` or `3x3`, `sy = sx = 1`,
    `stripPt = stripPadTop outLo`, `pl = 1` for 3x3) and the global full-frame conv at
    `(outLo + oy, inX0 + ox)` whenever `inX0 + ox` lies in the post-conv valid column range. -/
theorem strip2d_neConv_eval_eq
    {inDims : TensorDims} {hFull wFull outLo outHi inLo inHi inX0 inX1 cLo cHi kh kw pt pl cinW : Nat}
    {isDw : Bool} (t : Tensor UInt16 inDims)
    (localT : Tensor UInt16 { inDims with h := inHi - inLo, w := inX1 - inX0 })
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull) (hInW : inDims.w = wFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hTile : inX0 ≤ cLo ∧ cLo < cHi ∧ cHi ≤ inX1 ∧ inX1 ≤ wFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hLocalEq : ∀ (ch : Fin inDims.c) (ly : Fin (inHi - inLo)) (lx : Fin (inX1 - inX0)),
      cLo ≤ inX0 + lx.val → inX0 + lx.val < cHi →
      localT ch ly lx = t ch ⟨inLo + ly.val, StripHelpers.add_lt_of_sub_lt ly.isLt hInHiLe⟩
        ⟨inX0 + lx.val, by omega⟩)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) (hox : ox < inX1 - inX0)
    (hValidX : (if kh == 3 then (if cLo == 0 then 0 else cLo + 1) else cLo) ≤ inX0 + ox ∧
               inX0 + ox < (if kh == 3 then (if cHi == wFull then wFull else cHi - 1) else cHi)) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inX1 - inX0 then
        localT ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) (inX1 - inX0) cinW kh kw 1 1 stripPt pl isDw
      readLocal weightAt biasAt oc oy ox =
    evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
      readGlobal weightAt biasAt oc (outLo + oy) (inX0 + ox) := by
  intro stripPt readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, hkx, _⟩
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
    have hRowB := hInH ▸ strip2d_halo_row_bridge hOutBounds hKernel hHalo hoy hky
    have hColB := strip2d_halo_col_bridge hTile hKernel hox hkx hValidX
    apply congrArg (macAdd _)
    by_cases h1 : 0 ≤ ((oy + tp / kw : Nat) : Int) - (stripPt : Int) ∧
        ((oy + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
        0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
        ((ox + tp % kw : Nat) : Int) - (pl : Int) < ((inX1 - inX0 : Nat) : Int)
    · have h2y := hRowB.1.mp ⟨h1.1, h1.2.1⟩
      have h2x := hColB.1.mp ⟨h1.2.2.1, h1.2.2.2⟩
      have h2 : 0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ (((inX0 + ox) + tp % kw : Nat) : Int) - (pl : Int) ∧
          (((inX0 + ox) + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int) :=
        ⟨h2y.1, h2y.2, h2x.1, hInW.symm ▸ h2x.2⟩
      simp only [h1, h2]
      apply congrArg (macProd · _)
      have hyL := int_sub_toNat_lt h1.1 h1.2.1
      have hyG := int_sub_toNat_lt h2y.1 h2y.2
      have hxL := int_sub_toNat_lt h1.2.2.1 h1.2.2.2
      have hxG := int_sub_toNat_lt h2x.1 (hInW.symm ▸ h2x.2)
      have hYIdx := hRowB.2 h1.1 h1.2.1
      rcases hColB.2 h1.2.2.1 h1.2.2.2 with ⟨hXIdx, hXLo, hXHi⟩
      dsimp only [readLocal, readGlobal]
      by_cases hch : (if isDw = true then oc else ci) < inDims.c
      · simp only [hch, hyL, hyG, hxL, hxG, and_self, ↓reduceDIte]
        rw [hLocalEq ⟨_, hch⟩ ⟨_, hyL⟩ ⟨_, hxL⟩ hXLo hXHi]
        have hF1 : (⟨inLo + (((oy + tp / kw : Nat) : Int) - (stripPt : Int)).toNat,
            StripHelpers.add_lt_of_sub_lt hyL hInHiLe⟩ : Fin inDims.h) = ⟨_, hyG⟩ := Fin.ext hYIdx
        have hF2 : (⟨inX0 + (((ox + tp % kw : Nat) : Int) - (pl : Int)).toNat, by omega⟩ : Fin inDims.w) =
            ⟨_, hxG⟩ := Fin.ext hXIdx
        rw [hF1, hF2]
      · simp only [hch, false_and, ↓reduceDIte]
    · have h2 : ¬(0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ (((inX0 + ox) + tp % kw : Nat) : Int) - (pl : Int) ∧
          (((inX0 + ox) + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)) := fun h2' =>
        let h1y := hRowB.1.mpr ⟨h2'.1, h2'.2.1⟩
        let h1x := hColB.1.mpr ⟨h2'.2.2.1, hInW ▸ h2'.2.2.2⟩
        h1 ⟨h1y.1, h1y.2, h1x.1, h1x.2⟩
      simp only [h1, h2, ↓reduceIte]

/-- Exact quantized integer MAC equivalence for 2D halo-padded `1x1` and `3x3` convs. -/
theorem strip2d_neConvQuantInt_eval_eq
    {inDims : TensorDims} {hFull wFull outLo outHi inLo inHi inX0 inX1 cLo cHi kh kw pt pl : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims)
    (localT : Tensor UInt16 { inDims with h := inHi - inLo, w := inX1 - inX0 })
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scAt biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull) (hInW : inDims.w = wFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hTile : inX0 ≤ cLo ∧ cLo < cHi ∧ cHi ≤ inX1 ∧ inX1 ≤ wFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hLocalEq : ∀ (ch : Fin inDims.c) (ly : Fin (inHi - inLo)) (lx : Fin (inX1 - inX0)),
      cLo ≤ inX0 + lx.val → inX0 + lx.val < cHi →
      localT ch ly lx = t ch ⟨inLo + ly.val, StripHelpers.add_lt_of_sub_lt ly.isLt hInHiLe⟩
        ⟨inX0 + lx.val, by omega⟩)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) (hox : ox < inX1 - inX0)
    (hValidX : (if kh == 3 then (if cLo == 0 then 0 else cLo + 1) else cLo) ≤ inX0 + ox ∧
               inX0 + ox < (if kh == 3 then (if cHi == wFull then wFull else cHi - 1) else cHi)) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inX1 - inX0 then
        localT ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvQuantIntPixel (inHi - inLo) (inX1 - inX0) inDims.c kh kw stripPt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readLocal codeAt zpAt scAt biasAt oc oy ox =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readGlobal codeAt zpAt scAt biasAt oc (outLo + oy) (inX0 + ox) := by
  intro stripPt readLocal readGlobal
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky kx hkx
    have hRowB := (hInH ▸ strip2d_halo_row_bridge hOutBounds hKernel hHalo hoy hky).1
    have hColB := (strip2d_halo_col_bridge hTile hKernel hox hkx hValidX).1
    exact ⟨fun h1 => let hy := hRowB.mp ⟨h1.1, h1.2.1⟩; let hx := hColB.mp ⟨h1.2.2.1, h1.2.2.2⟩
             ⟨hy.1, hy.2, hx.1, hInW.symm ▸ hx.2⟩,
           fun h2 => let hy := hRowB.mpr ⟨h2.1, h2.2.1⟩; let hx := hColB.mpr ⟨h2.2.2.1, hInW ▸ h2.2.2.2⟩
             ⟨hy.1, hy.2, hx.1, hx.2⟩⟩
  · intro ci _ ky hky kx hkx h1 h2
    have hYIdx := (hInH ▸ strip2d_halo_row_bridge hOutBounds hKernel hHalo hoy hky).2 h1.1 h1.2.1
    rcases (strip2d_halo_col_bridge hTile hKernel hox hkx hValidX).2 h1.2.2.1 h1.2.2.2 with ⟨hXIdx, hXLo, hXHi⟩
    have hyL := int_sub_toNat_lt h1.1 h1.2.1
    have hyG := int_sub_toNat_lt h2.1 h2.2.1
    have hxL := int_sub_toNat_lt h1.2.2.1 h1.2.2.2
    have hxG := int_sub_toNat_lt h2.2.2.1 h2.2.2.2
    dsimp only [readLocal, readGlobal]
    by_cases hch : ci < inDims.c
    · simp only [hch, hyL, hyG, hxL, hxG, and_self, ↓reduceDIte]
      rw [hLocalEq ⟨ci, hch⟩ ⟨_, hyL⟩ ⟨_, hxL⟩ hXLo hXHi]
      have hF1 : (⟨inLo + (((oy + ky : Nat) : Int) - (stripPt : Int)).toNat,
          StripHelpers.add_lt_of_sub_lt hyL hInHiLe⟩ : Fin inDims.h) = ⟨_, hyG⟩ := Fin.ext hYIdx
      have hF2 : (⟨inX0 + (((ox + kx : Nat) : Int) - (pl : Int)).toNat, by omega⟩ : Fin inDims.w) =
          ⟨_, hxG⟩ := Fin.ext hXIdx
      rw [hF1, hF2]
    · simp only [hch, false_and, ↓reduceDIte]

private theorem evalNeConvQuantTensor_2d_eq
    {inDims outDims : TensorDims} {hFull wFull outLo outHi inLo inHi inX0 inX1 cLo cHi kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {outT : Tensor UInt16 outDims}
    (localT : Tensor UInt16 { inDims with h := inHi - inLo, w := inX1 - inX0 })
    (hInH : inDims.h = hFull) (hInW : inDims.w = wFull)
    (hOutH : outDims.h = hFull) (hOutW : outDims.w = wFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hTile : inX0 ≤ cLo ∧ cLo < cHi ∧ cHi ≤ inX1 ∧ inX1 ≤ wFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hLocalEq : ∀ (ch : Fin inDims.c) (ly : Fin (inHi - inLo)) (lx : Fin (inX1 - inX0)),
      cLo ≤ inX0 + lx.val → inX0 + lx.val < cHi →
      localT ch ly lx = t ch ⟨inLo + ly.val, StripHelpers.add_lt_of_sub_lt ly.isLt hInHiLe⟩
        ⟨inX0 + lx.val, by omega⟩)
    (hEval : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT) :
    ∃ localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := inX1 - inX0 },
      evalNeConvQuantTensor { inDims with h := inHi - inLo, w := inX1 - inX0 }
        { outDims with h := outHi - outLo, w := inX1 - inX0 }
        kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act localT = some localOut ∧
      ∀ (ch : Fin outDims.c) (oy : Fin (outHi - outLo)) (ox : Fin (inX1 - inX0)),
        (if kh == 3 then (if cLo == 0 then 0 else cLo + 1) else cLo) ≤ inX0 + ox.val →
        inX0 + ox.val < (if kh == 3 then (if cHi == wFull then wFull else cHi - 1) else cHi) →
        localOut ch oy ox = outT ch ⟨outLo + oy.val, by omega⟩ ⟨inX0 + ox.val, by omega⟩ := by
  cases qWeights with
  | pal wWidth pal codes =>
    simp only [evalNeConvQuantTensor, Option.some.injEq] at hEval ⊢
    refine ⟨_, rfl, fun ch oy ox hXLo hXHi => ?_⟩
    rw [← hEval]
    exact congrArg act.eval
      (strip2d_neConv_eval_eq t localT hInH hInW hOutBounds hInHiLe hTile hKernel hHalo hLocalEq
        ch.val oy.val ox.val oy.isLt ox.isLt ⟨hXLo, hXHi⟩)
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    simp only [evalNeConvQuantTensor] at hEval ⊢
    cases bias? with
    | none =>
      simp only [Option.some.injEq] at hEval ⊢
      refine ⟨_, rfl, fun ch oy ox hXLo hXHi => ?_⟩
      rw [← hEval]
      exact congrArg act.eval
        (strip2d_neConvQuantInt_eval_eq t localT hInH hInW hOutBounds hInHiLe hTile hKernel hHalo hLocalEq
          ch.val oy.val ox.val oy.isLt ox.isLt ⟨hXLo, hXHi⟩)
    | some b =>
      dsimp only at hEval ⊢
      cases hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error _ => rw [hFold] at hEval; cases hEval
      | ok pair =>
        rw [hFold] at hEval; simp only [Option.some.injEq] at hEval ⊢
        refine ⟨_, rfl, fun ch oy ox hXLo hXHi => ?_⟩
        rw [← hEval]
        exact congrArg act.eval
          (strip2d_neConvQuantInt_eval_eq t localT hInH hInW hOutBounds hInHiLe hTile hKernel hHalo hLocalEq
            ch.val oy.val ox.val oy.isLt ox.isLt ⟨hXLo, hXHi⟩)

-- ============================================================================
-- 3. Single-Tile Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
def Strip2DInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : Strip2DInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Output surface 0 already matches `tOut` on all previously completed columns `col < x0`
    AND on all previously completed rows `r < rowBound` inside the current column `[x0, x1)`. -/
def Output2DMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (x0 x1 rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (col.val < x0 ∨ (x0 ≤ col.val ∧ col.val < x1 ∧ r.val < rowBound)) →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-2D-tile translation-validation invariant over `loc`. -/
def Strip2DLiveStateMatch (out0 : ValidatedSurface) (hFull wFull inX0 inX1 x0 x1 : Nat)
    (vEnv : DagEnv) (inMap : Strip2DInputMap) (loc : Strip2DLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  Strip2DInputMatch hFull wFull vEnv inMap st ∧
  ∀ v reg d rLo rHi cLo cHi, (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc →
    ∃ (_hRLt : rLo < rHi) (hRHiLe : rHi ≤ hFull)
      (_hCLoGe : inX0 ≤ cLo) (_hCLoHi : cLo < cHi) (_hCHiLe : cHi ≤ inX1)
      (_hRegV : RegionValid reg d)
      (fullD : TensorDims) (t : Tensor UInt16 fullD) (localT : Tensor UInt16 d) (baseX : Nat)
      (hFH : fullD.h = hFull) (hFW : fullD.w = wFull)
      (hDC : d.c = fullD.c) (hDH : d.h = rHi - rLo)
      (hBaseEnd : baseX + d.w ≤ fullD.w),
      ((baseX = inX0 ∧ d.w = inX1 - inX0) ∨ (baseX = x0 ∧ d.w = x1 - x0 ∧ cLo = x0 ∧ cHi = x1)) ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg d localT ∧
      (∀ (ch : Fin d.c) (oy : Fin d.h) (ox : Fin d.w),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localT ch oy ox =
          t ⟨ch.val, by have := ch.isLt; omega⟩ ⟨rLo + oy.val, by have := oy.isLt; omega⟩
            ⟨baseX + ox.val, by have := ox.isLt; omega⟩)

private theorem lookup2DStripInput_mem {inMap : Strip2DInputMap} {v : ValueId}
    {s : ValidatedSurface} {d : TensorDims}
    (h : lookup2DStripInput inMap v = some (s, d)) : (v, s, d) ∈ inMap := by
  induction inMap with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', s', d'⟩
    change (if (v' == v) = true then some (s', d') else lookup2DStripInput tl v) = some (s, d) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem lookup2DStripLoc_mem {loc : Strip2DLiveLocMap} {v : ValueId}
    {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (h : lookup2DStripLoc loc v = some (reg, d, rLo, rHi, cLo, cHi)) :
    (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', r', d', rLo', rHi', cLo', cHi'⟩
    change (if (v' == v) = true then some (r', d', rLo', rHi', cLo', cHi') else lookup2DStripLoc tl v) =
      some (reg, d, rLo, rHi, cLo, cHi) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem resolve2DStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi inX0 inX1 x0 x1 taskId : Nat}
    {isCroppedOut : Bool}
    {vEnv : DagEnv} {inMap : Strip2DInputMap} {loc : Strip2DLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion} {cLo cHi : Nat}
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hInH : fullD.h = hFull) (hInW : fullD.w = wFull)
    (hHi : inHi ≤ hFull)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hRes : resolve2DStripInput inMap loc v
      { fullD with h := inHi - inLo, w := if isCroppedOut then x1 - x0 else inX1 - inX0 }
      inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo, cHi)) :
    let baseX := if isCroppedOut then x0 else inX0
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    baseX ≤ cLo ∧ cLo < cHi ∧ cHi ≤ baseX + tileW ∧ baseX + tileW ≤ wFull ∧
    (isCroppedOut = true → cLo = x0 ∧ cHi = x1) ∧
    ∃ (t : Tensor UInt16 fullD) (localT : Tensor UInt16 { fullD with h := inHi - inLo, w := tileW }),
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo, w := tileW } localT ∧
      (∀ (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (ox : Fin tileW),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localT ch oy ox = t ch ⟨inLo + oy.val, by have := oy.isLt; omega⟩
          ⟨baseX + ox.val, by have := ox.isLt; cases isCroppedOut <;> dsimp [baseX, tileW] at * <;> omega⟩) := by
  intro baseX tileW
  unfold resolve2DStripInput at hRes
  cases hIn : lookup2DStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, surfD⟩
    rw [hIn] at hRes
    rcases hInv.2.1 v surf surfD (lookup2DStripInput_mem hIn) with ⟨_, hSH, hSW, t, htLookup, hRead⟩
    cases isCroppedOut with
    | true =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [↓reduceIte] at hRes ⊢
      apply ebind_g hRes; clear hRes; intro hDEq hPure; cases hPure
      have hD : surfD = fullD := by
        have hEq := of_decide_eq_true hDEq
        cases surfD; cases fullD; simp only [TensorDims.mk.injEq] at hEq hSH hSW hInH hInW ⊢
        exact ⟨hEq.1, hSH.trans hInH.symm, hSW.trans hInW.symm⟩
      subst hD
      refine ⟨Nat.le_refl _, hTileBounds.2.1, by omega, by omega, fun _ => ⟨rfl, rfl⟩,
        t, sliceTensor2D surfD t inLo inHi x0 x1 (by omega) (by omega), htLookup,
        ⟨surfaceOf surfD t, hRead, fun ch oy ox => surfaceOf_getD_2dInputPort surf surfD t (by omega) (by omega) ch oy ox⟩,
        fun ch oy ox _ _ => rfl⟩
    | false =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      apply ebind_g hRes; clear hRes; intro hDEq hPure; cases hPure
      have hD : surfD = fullD := by
        have hEq := of_decide_eq_true hDEq
        cases surfD; cases fullD; simp only [TensorDims.mk.injEq] at hEq hSH hSW hInH hInW ⊢
        exact ⟨hEq.1, hSH.trans hInH.symm, hSW.trans hInW.symm⟩
      subst hD
      refine ⟨Nat.le_refl _, by omega, by omega, by omega, (fun hc => by cases hc),
        t, sliceTensor2D surfD t inLo inHi inX0 inX1 (by omega) (by omega), htLookup,
        ⟨surfaceOf surfD t, hRead, fun ch oy ox => surfaceOf_getD_2dInputPort surf surfD t (by omega) (by omega) ch oy ox⟩,
        fun ch oy ox _ _ => rfl⟩
  | none =>
    rw [hIn] at hRes
    apply ebind_some hRes; clear hRes; rintro ⟨reg, d, vLo, vHi, cLo', cHi'⟩ hLoc hRes
    rcases hInv.2.2 v reg d vLo vHi cLo' cHi' (lookup2DStripLoc_mem hLoc) with
      ⟨hVLoHi, hVHiLe, hCLoGe, hCLoHi, hCHiLe, _, fullD', t, localT, baseX', hFH', hFW', hDC', hDH', _, hBaseCase, htLookup, hRegM, hLocalEq⟩
    cases isCroppedOut with
    | true =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [↓reduceIte] at hRes ⊢
      apply ebind_g2 hRes; clear hRes; intro hMeta hCols hPure; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta hCols
      rcases hMeta with ⟨⟨⟨⟨⟨hVLoEq, hVHiEq⟩, hDC⟩, hDH⟩, hDW⟩, _⟩
      subst vLo; subst vHi
      rcases hCols with ⟨⟨⟨⟨_, hCLoLeX0⟩, _⟩, hX1LeCHi⟩, _⟩
      have hFD : fullD' = fullD := by
        cases fullD'; cases fullD; simp only [TensorDims.mk.injEq] at hFH' hFW' hDC' hDC hInH hInW ⊢
        exact ⟨hDC'.symm.trans hDC, hFH'.trans hInH.symm, hFW'.trans hInW.symm⟩
      subst hFD
      have hBaseXEq : baseX' = inX0 := by
        rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
        · exact hb
        · have hX0Eq : inX0 = x0 := by omega
          exact hb.trans hX0Eq.symm
      subst baseX'
      have hDEq : d = { fullD' with h := inHi - inLo, w := inX1 - inX0 } := by
        cases d; simp only [TensorDims.mk.injEq] at hDC' hDH' hDW ⊢
        exact ⟨hDC', hDH', hDW⟩
      subst d
      let croppedT : Tensor UInt16 { fullD' with h := inHi - inLo, w := x1 - x0 } :=
        fun ch oy ox => localT ch oy ⟨(x0 - inX0) + ox.val, by have := ox.isLt; dsimp only at this; omega⟩
      refine ⟨Nat.le_refl _, hTileBounds.2.1, by omega, by omega, fun _ => ⟨rfl, rfl⟩,
        t, croppedT, htLookup,
        cropColRegion_matches (colOff := x0 - inX0) (outW := x1 - x0) (by omega) hRegM,
        fun ch oy ox _ _ => ?_⟩
      dsimp only [croppedT]
      have hEq1 := hLocalEq ch oy ⟨(x0 - inX0) + ox.val, by have := ox.isLt; omega⟩
        (by dsimp only; omega) (by dsimp only; have := ox.isLt; omega)
      rw [hEq1]
      exact congrArg (t ch _) (Fin.ext (by dsimp only; omega))
    | false =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      apply ebind_g hRes; clear hRes; intro hMeta hPure; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta
      rcases hMeta with ⟨⟨hVLoEq, hVHiEq⟩, hDEq⟩
      subst vLo; subst vHi; subst d
      have hFD : fullD' = fullD := by
        cases fullD'; cases fullD; simp only [TensorDims.mk.injEq] at hFH' hFW' hDC' hInH hInW ⊢
        exact ⟨hDC'.symm, hFH'.trans hInH.symm, hFW'.trans hInW.symm⟩
      subst hFD
      have hBaseXEq : baseX' = inX0 := by
        rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
        · exact hb
        · dsimp only at hdw
          have hX0Eq : inX0 = x0 := by omega
          exact hb.trans hX0Eq.symm
      subst baseX'
      exact ⟨hCLoGe, hCLoHi, by omega, by omega, (fun hc => by cases hc),
        t, localT, htLookup, hRegM, fun ch oy ox h1 h2 => hLocalEq ch oy ox h1 h2⟩

private theorem bget_2d_subrect {d outD : TensorDims} {hFull wFull rLo rHi baseX tileW : Nat}
    (hDH : d.h = hFull) (hDW : d.w = wFull) (hOH : outD.h = hFull) (hOW : outD.w = wFull)
    (hRHi : rHi ≤ hFull) (hBEnd : baseX + tileW ≤ wFull)
    (hB : BcastValid d outD)
    (hBTile : BcastValid { d with h := rHi - rLo, w := tileW } { outD with h := rHi - rLo, w := tileW })
    (t : Tensor UInt16 d) (localT : Tensor UInt16 { d with h := rHi - rLo, w := tileW })
    {cLo cHi : Nat}
    (hLocalEq : ∀ (ch : Fin d.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW),
      cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
      localT ch oy ox = t ch ⟨rLo + oy.val, by have := oy.isLt; omega⟩ ⟨baseX + ox.val, by have := ox.isLt; omega⟩)
    (ch : Fin outD.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW)
    (hXLo : cLo ≤ baseX + ox.val) (hXHi : baseX + ox.val < cHi) :
    localT.bget hBTile ch oy ox =
      t.bget hB ch ⟨rLo + oy.val, by have := oy.isLt; omega⟩ ⟨baseX + ox.val, by have := ox.isLt; omega⟩ := by
  unfold Tensor.bget
  dsimp only
  have hL1 : (⟨Machine.bcastIdx (rHi - rLo) oy.val, by
      unfold Machine.bcastIdx; split
      · exact hBTile.2.1
      · exact oy.isLt⟩ : Fin (rHi - rLo)) = oy := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : rHi - rLo = 1 := beq_iff_eq.mp h1; have := oy.isLt; omega
    · rfl
  have hL2 : (⟨Machine.bcastIdx tileW ox.val, by
      unfold Machine.bcastIdx; split
      · exact hBTile.2.2.1
      · exact ox.isLt⟩ : Fin tileW) = ox := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : tileW = 1 := beq_iff_eq.mp h1; have := ox.isLt; omega
    · rfl
  have hG1 : (⟨Machine.bcastIdx d.h (rLo + oy.val), by
      unfold Machine.bcastIdx; split
      · exact hB.2.1
      · have := oy.isLt; omega⟩ : Fin d.h) = ⟨rLo + oy.val, by have := oy.isLt; omega⟩ := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : d.h = 1 := beq_iff_eq.mp h1; have := oy.isLt; omega
    · rfl
  have hG2 : (⟨Machine.bcastIdx d.w (baseX + ox.val), by
      unfold Machine.bcastIdx; split
      · exact hB.2.2.1
      · have := ox.isLt; omega⟩ : Fin d.w) = ⟨baseX + ox.val, by have := ox.isLt; omega⟩ := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : d.w = 1 := beq_iff_eq.mp h1; have := ox.isLt; omega
    · rfl
  rw [hL1, hL2, hG1, hG2]
  exact hLocalEq _ oy ox hXLo hXHi

private theorem bcastValid_2d_tile {d outD : TensorDims} {h' w' : Nat}
    (hh : 0 < h') (hw : 0 < w') (hB : BcastValid d outD) :
    BcastValid { d with h := h', w := w' } { outD with h := h', w := w' } :=
  ⟨hB.1, hh, hw, hB.2.2.2.1, Or.inr rfl, Or.inr rfl⟩

private theorem validate2DStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut nd task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    let baseX := if isCroppedOut then x0 else inX0
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    ∃ (outT : Tensor UInt16 nd.outDims)
      (localOut : Tensor UInt16 { nd.outDims with h := outHi - outLo, w := tileW })
      (st' : ProgState)
      (_hOutLoHi : outLo < outHi) (hOutHiLe : outHi ≤ hFull)
      (hOutH : nd.outDims.h = hFull) (hOutW : nd.outDims.w = wFull),
      baseX ≤ cLo ∧ cLo < cHi ∧ cHi ≤ baseX + tileW ∧
      (isCroppedOut = true → cLo = x0 ∧ cHi = x1) ∧
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo, w := tileW } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo, w := tileW } localOut ∧
      (∀ (ch : Fin nd.outDims.c) (oy : Fin (outHi - outLo)) (ox : Fin tileW),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localOut ch oy ox = outT ch ⟨outLo + oy.val, by have := oy.isLt; omega⟩
          ⟨baseX + ox.val, by have := ox.isLt; cases isCroppedOut <;> dsimp [baseX, tileW] at * <;> omega⟩) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo, w := tileW } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo, w := tileW } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro baseX tileW
  have hTileWPos : 0 < tileW := by cases isCroppedOut <;> dsimp [tileW] <;> omega
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, hDimW⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, _, _, _, hOpV⟩
    apply ebind hBody; clear hBody; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hOpBody
    apply ebind hOpBody; clear hOpBody; rintro ⟨dst', stages'⟩ hOpOk hPure
    have hP := (Except.ok.inj hPure).symm
    rcases Prod.mk.inj hP with ⟨rfl, hP2⟩
    rcases Prod.mk.inj hP2 with ⟨rfl, hP3⟩
    rcases Prod.mk.inj hP3 with ⟨rfl, rfl⟩
    rcases resolve2DStripInput_sound hInv hDimH hDimW hOutHiLe hTileBounds hResIn with
      ⟨hCLoGe, hCLoHi, hCHiLe, _, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    let localOut : Tensor UInt16 { dims with h := outHi - outLo, w := tileW } :=
      fun ch oy ox => evalDagUnaryOp op (localSrc ch oy ox)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) = some ((outId, ⟨dims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [↓reduceDIte]; rfl
    have hTilePos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < tileW := ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩
    have hRun : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
        RegionValid dst { dims with h := outHi - outLo, w := tileW } ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
        RegionMatches st' dst { dims with h := outHi - outLo, w := tileW } localOut ∧
        OutputsPreservedOutside out0 dst { dims with h := outHi - outLo, w := tileW } st st' ∧
        (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
          regionDisjointFromWrite dst { dims with h := outHi - outLo, w := tileW } liveReg liveD = true →
          (liveReg.target = .l2 → ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
          RegionMatches st' liveReg liveD liveT) := by
      cases op with
      | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | neAct _ =>
        dsimp only [validate2DStripUnaryOp] at hOpOk
        exact validateDagNeActTask_sound hNodupB hTilePos hOpV hInv.1 hSrcM
          (fun hCV => by simpa only [hCV, ↓reduceIte] using hOpOk)
          (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hOpOk)
          (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
    rcases hRun with ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    exact ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hDimH, hDimW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
      hEval, hStep, hDstV, hOuts', hDstM,
      fun ch oy ox h1 h2 => congrArg (evalDagUnaryOp op) (hLocalSrcEq ch oy ox h1 h2), hOutPres, hFrame⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, hxW⟩, hzH⟩, hzW⟩, hoH⟩, hoW⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, _, _, _, _, houtEq, hbx, hbz⟩
    apply ebind2 hBody; clear hBody; rintro ⟨xReg, cLo1, cHi1⟩ ⟨zReg, cLo2, cHi2⟩ hResX hResZ hBody
    apply ebind_g hBody; clear hBody; intro hColOk hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hColOk
    have hBinBody : (do
        guardOk (classifyTask task == TaskKind.peOp) ""
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonTwoSrcValue) ""
        validateDagTwoSrc info out0 task.writes binOp rev
          { xDims with h := outHi - outLo, w := tileW }
          { zDims with h := outHi - outLo, w := tileW }
          { outDims with h := outHi - outLo, w := tileW } xReg zReg taskId) = .ok (dst, stages) ∧
        cLo = max cLo1 cLo2 ∧ cHi = min cHi1 cHi2 := by
      apply ebind_g hBody; clear hBody; intro h1 hBody
      apply ebind hBody; clear hBody; intro w h2 hBody
      apply ebind hBody; clear hBody; intro m h3 hBody
      apply ebind_g hBody; clear hBody; intro h4 hBody
      apply ebind hBody; clear hBody; rintro ⟨d', s'⟩ h5 hPure; cases hPure
      exact ⟨by simp only [guardOk, h1, h2, h3, h4, bind, Except.bind, ↓reduceIte]; exact h5, rfl, rfl⟩
    rcases hBinBody with ⟨hBinOk, rfl, rfl⟩
    rcases resolve2DStripInput_sound hInv hxH hxW hOutHiLe hTileBounds hResX with
      ⟨hCLo1Ge, _, hCHi1Le, hBaseEnd, hCrop1, tx, localX, htxLookup, hxM, hLocalXEq⟩
    rcases resolve2DStripInput_sound hInv hzH hzW hOutHiLe hTileBounds hResZ with
      ⟨hCLo2Ge, _, hCHi2Le, _, hCrop2, tz, localZ, htzLookup, hzM, hLocalZEq⟩
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]
    have hStripHPos : 0 < outHi - outLo := Nat.sub_pos_of_lt hOutLoHi
    have hbxT := bcastValid_2d_tile hStripHPos hTileWPos hbx
    have hbzT := bcastValid_2d_tile hStripHPos hTileWPos hbz
    rcases validateDagTwoSrcTask_sound (dx := { xDims with h := outHi - outLo, w := tileW })
        (dz := { zDims with h := outHi - outLo, w := tileW })
        (dout := { outDims with h := outHi - outLo, w := tileW })
        hNodupB ⟨hc0, hStripHPos, hTileWPos⟩ hbxT hbzT hInv.1 hxM hzM hBinOk with
      ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := fun ch oy ox =>
      let a := localX.bget hbxT ch oy ox; let b := localZ.bget hbzT ch oy ox
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hoH, hoW,
      Nat.le_trans hCLo1Ge (Nat.le_max_left _ _), hColOk.1, Nat.le_trans (Nat.min_le_left _ _) hCHi1Le,
      fun hc => by rcases hCrop1 hc with ⟨rfl, rfl⟩; rcases hCrop2 hc with ⟨rfl, rfl⟩; exact ⟨Nat.max_self _, Nat.min_self _⟩,
      hEval, hStep, hDstV, hOuts', hDstM, fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    dsimp only [localOut, outT]
    have hX1 := bget_2d_subrect hxH hxW hoH hoW hOutHiLe hBaseEnd hbx hbxT tx localX hLocalXEq ch oy ox
      (Nat.le_trans (Nat.le_max_left _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_left _ _))
    have hZ1 := bget_2d_subrect hzH hzW hoH hoW hOutHiLe hBaseEnd hbz hbzT tz localZ hLocalZEq ch oy ox
      (Nat.le_trans (Nat.le_max_right _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_right _ _))
    rw [hX1, hZ1]; rfl
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    simp only [Nat.mul_one] at hEffSome
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
    have hUnpack : ∃ srcReg cLo' cHi',
        ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false)) ∧
        (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
        resolve2DStripInput inMap loc inId { inDims with h := inHi - inLo, w := tileW }
          inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo', cHi') ∧
        classifyTask task = .neConv ∧
        validateDagNeConv hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo, w := tileW } { outDims with h := outHi - outLo, w := tileW }
          kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg = .ok (dst, stages) ∧
        cLo = (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        cHi = (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (kh = 3 → cLo < cHi ∧ cHi ≤ wFull) := by
      apply ebind_g2 hBody1; clear hBody1; intro hKOk hHaloOk hB
      apply ebind hB; clear hB; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hB
      apply ebind_g hB; clear hB; intro hClsB hB
      have hCls : classifyTask task = .neConv := by cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
      apply ebind hB; clear hB; rintro ⟨d', s'⟩ hConv hB
      have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hKOk
        rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
        rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
      rw [hIs3Eq] at hHaloOk hConv hB
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hB
        cases hB
        exact ⟨srcReg, cLo, cHi, Or.inl ⟨rfl, rfl, rfl, rfl⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv, rfl, rfl,
          fun hc => by cases hc⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte] at hB
        apply ebind_g hB; clear hB; intro hNextOk hPure; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hNextOk
        exact ⟨srcReg, cLo', cHi', Or.inr ⟨rfl, rfl, rfl, rfl, hCropF⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv,
          rfl, rfl, fun _ => hNextOk⟩
    rcases hUnpack with ⟨srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
    rcases resolve2DStripInput_sound hInv hInH hInW hInHiLe hTileBounds hResIn with
      ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    rcases validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo, w := tileW })
        (outDims := { outDims with h := outHi - outLo, w := tileW }) (hx := 1) (vy := 1) (edgePad := false)
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩ (Or.inl rfl) (Or.inl rfl) hDwC hActV
        (by simpa only [Nat.mul_one] using hEff) hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    let cinW := if isDw then 1 else inDims.c
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let readLocal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inHi - inLo ∧ x < tileW then localSrc ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (kh * kw) + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw readGlobal weightAt biasAt ch.val r.val col.val)
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := fun ch oy ox =>
      act.eval (evalNeConvPixel (inHi - inLo) tileW cinW kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw
        readLocal weightAt biasAt ch.val oy.val ox.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act 1 1 false) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo, w := tileW } localOut := by
      rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
      exact ⟨dstBuf, hReadDst, fun ch oy ox => by
        rw [hDstElem ch oy ox]; dsimp only [localOut, readLocal]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]; rfl⟩
    have hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
      hKernel.elim Or.inl fun ⟨h1, h2, h3, h4, _⟩ => Or.inr ⟨h1, h2, h3, h4⟩
    have hColRanges : baseX ≤ (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') <
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ≤ baseX + tileW ∧
        (isCroppedOut = true →
          (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') = x0 ∧
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') = x1) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hCropCols⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte]
        have h3 := h3Cols rfl
        refine ⟨by split <;> rename_i h0 <;> simp only [beq_iff_eq] at h0 <;> omega, h3.1,
          by split <;> rename_i hw <;> simp only [beq_iff_eq] at hw <;> omega,
          fun hc => by rw [hCropF] at hc; cases hc⟩
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
      hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
      hEval, ?_, hDstV, hOuts', hDstM', fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    · unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
    · dsimp only [localOut, outT]
      have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
      let localSrcT : Tensor UInt16 { inDims with h := inHi - inLo, w := tileW } := localSrc
      let localSrc' : Tensor UInt16 { inDims with h := inHi - inLo, w := baseX + tileW - baseX } :=
        hTileSub.symm ▸ localSrcT
      have hEqConv := strip2d_neConv_eval_eq (inX0 := baseX) (inX1 := baseX + tileW)
        (cLo := cLo') (cHi := cHi') (cinW := cinW) (isDw := isDw) t localSrc'
        (weightAt := weightAt) (biasAt := biasAt)
        hInH hInW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
        ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo
        (fun c ly lx h1 h2 => by
          have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
              (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
              (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
          dsimp only [localSrc']
          rw [hCast hTileSub.symm localSrcT lx]
          exact hLocalSrcEq c ly ⟨lx.val, by have := lx.isLt; omega⟩ h1 h2)
        ch.val oy.val ox.val oy.isLt (hTileSub.symm ▸ ox.isLt) ⟨hXLo, hXHi⟩
      apply congrArg act.eval
      have hReadEq : (fun ch' y' x' =>
            if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < baseX + tileW - baseX then
              localSrc' ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) = readLocal := by
        funext ch' y' x'; dsimp only [readLocal, localSrc']
        have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
            (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }),
            (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w2 then
              (hw ▸ lt) ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) =
            (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w1 then
              lt ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) := fun hw _ => by subst hw; rfl
        exact hCast hTileSub.symm localSrcT
      rw [hReadEq, hTileSub] at hEqConv
      exact hEqConv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩
    rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    have hUnpack : ∃ srcReg cLo' cHi',
        ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false)) ∧
        (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
        resolve2DStripInput inMap loc inId { inDims with h := inHi - inLo, w := tileW }
          inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo', cHi') ∧
        classifyTask task = .neConv ∧
        validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo, w := tileW } { outDims with h := outHi - outLo, w := tileW }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg = .ok (dst, stages) ∧
        cLo = (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        cHi = (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (kh = 3 → cLo < cHi ∧ cHi ≤ wFull) := by
      apply ebind_g2 hBody1; clear hBody1; intro hKOk hHaloOk hB
      apply ebind hB; clear hB; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hB
      apply ebind_g hB; clear hB; intro hClsB hB
      have hCls : classifyTask task = .neConv := by cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
      apply ebind hB; clear hB; rintro ⟨d', s'⟩ hConv hB
      have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hKOk
        rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
        rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
      rw [hIs3Eq] at hHaloOk hConv hB
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hB
        cases hB
        exact ⟨srcReg, cLo, cHi, Or.inl ⟨rfl, rfl, rfl, rfl⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv, rfl, rfl,
          fun hc => by cases hc⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte] at hB
        apply ebind_g hB; clear hB; intro hNextOk hPure; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hNextOk
        exact ⟨srcReg, cLo', cHi', Or.inr ⟨rfl, rfl, rfl, rfl, hCropF⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv,
          rfl, rfl, fun _ => hNextOk⟩
    rcases hUnpack with ⟨srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
    rcases resolve2DStripInput_sound hInv hInH hInW hInHiLe hTileBounds hResIn with
      ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    rcases evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t with ⟨outT, hEvalQ⟩
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
    have hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
      hKernel.elim Or.inl fun ⟨h1, h2, h3, h4, _⟩ => Or.inr ⟨h1, h2, h3, h4⟩
    have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
    rcases evalNeConvQuantTensor_2d_eq (inX0 := baseX) (inX1 := baseX + tileW) (cLo := cLo') (cHi := cHi')
        (hTileSub.symm ▸ localSrc) hInH hInW hOutH hOutW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
        ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo
        (fun c ly lx h1 h2 => by
          have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
              (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
              (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
          rw [hCast hTileSub.symm localSrc lx]
          exact hLocalSrcEq c ly ⟨lx.val, by have := lx.isLt; omega⟩ h1 h2) hEvalQ with
      ⟨localOutRaw, hEvalLocalRaw, hLocalOutRawEq⟩
    have hCastEval : ∀ {w1 w2 : Nat} (hw : w1 = w2)
        (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 })
        (lo : Tensor UInt16 { outDims with h := outHi - outLo, w := w2 }),
        evalNeConvQuantTensor { inDims with h := inHi - inLo, w := w2 }
          { outDims with h := outHi - outLo, w := w2 }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act (hw ▸ lt) = some lo →
        evalNeConvQuantTensor { inDims with h := inHi - inLo, w := w1 }
          { outDims with h := outHi - outLo, w := w1 }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act lt = some (hw.symm ▸ lo) := by
      intro w1 w2 hw _ _ hE; subst hw; exact hE
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := hTileSub ▸ localOutRaw
    have hEvalLocal : evalNeConvQuantTensor { inDims with h := inHi - inLo, w := tileW }
        { outDims with h := outHi - outLo, w := tileW }
        kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act localSrc = some localOut :=
      hCastEval hTileSub.symm localSrc localOutRaw hEvalLocalRaw
    rcases validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo, w := tileW })
        (outDims := { outDims with h := outHi - outLo, w := tileW })
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩ hActV hEvalLocal hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    have hColRanges : baseX ≤ (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') <
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ≤ baseX + tileW ∧
        (isCroppedOut = true →
          (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') = x0 ∧
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') = x1) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hCropCols⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte]
        have h3 := h3Cols rfl
        refine ⟨by split <;> rename_i h0 <;> simp only [beq_iff_eq] at h0 <;> omega, h3.1,
          by split <;> rename_i hw <;> simp only [beq_iff_eq] at hw <;> omega,
          fun hc => by rw [hCropF] at hc; cases hc⟩
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
      hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
      hEval, ?_, hDstV, hOuts', hDstM, fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    · unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
    · have hCastOut : ∀ {w1 w2 : Nat} (hw : w1 = w2)
          (lo : Tensor UInt16 { outDims with h := outHi - outLo, w := w1 }) (ox' : Fin w2),
          (hw ▸ lo) ch oy ox' = lo ch oy ⟨ox'.val, hw.symm ▸ ox'.isLt⟩ := fun hw _ _ => by subst hw; rfl
      rw [show localOut ch oy ox = localOutRaw ch oy ⟨ox.val, hTileSub.symm ▸ ox.isLt⟩ from
        hCastOut hTileSub localOutRaw ox]
      exact hLocalOutRawEq ch oy ⟨ox.val, hTileSub.symm ▸ ox.isLt⟩ hXLo hXHi
  | _ =>
    dsimp only [validate2DStripNodeTask] at hBody
    exact False.elim (ebind_g2 hBody fun _ _ h => by cases h)

private theorem strip2DLoc_mem_toLiveLoc {loc : Strip2DLiveLocMap}
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) :
    (v, reg, d, false) ∈ strip2DLocToLiveLoc loc :=
  List.mem_map.mpr ⟨(v, reg, d, rLo, rHi, cLo, cHi), hm, rfl⟩

private theorem strip2D_checkDisjointAll_mem {dst : MemRegion} {dstD : TensorDims}
    {taskId : Nat} {loc : Strip2DLiveLocMap}
    (h : checkDisjointAll dst dstD taskId (strip2DLocToLiveLoc loc) = .ok ())
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) :
    regionDisjointFromWrite dst dstD reg d = true :=
  checkDisjointAll_elim h v reg d false (strip2DLoc_mem_toLiveLoc hm)

private theorem strip2D_checkStageDisjointAll_mem {stages : List L2Range}
    {taskId : Nat} {loc : Strip2DLiveLocMap}
    (h : checkStageDisjointAll stages taskId (strip2DLocToLiveLoc loc) = .ok ())
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) (hL2 : reg.target = .l2) :
    ∀ r ∈ stages, r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true :=
  checkStageDisjointAll_elim h v reg d false (strip2DLoc_mem_toLiveLoc hm) hL2

private theorem output2DMatch_after_step
    {out0 : ValidatedSurface} {fullOutDims dstD : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {dst : MemRegion} {st st' : ProgState}
    {y0 y1 x0 x1 outLo outHi cLo cHi : Nat} {isOut : Bool}
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hOutPres : OutputsPreservedOutside out0 dst dstD st st')
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX01 : x0 < x1) (hX1Le : x1 ≤ fullOutDims.w)
    (hX0Mod : x0 % 32 = 0) (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hGate : if isOut then
        outLo = y0 ∧ outHi = y1 ∧ cLo = x0 ∧ cHi = x1 ∧
        dstD = { fullOutDims with h := y1 - y0, w := x1 - x0 } ∧
        dst = output2DSurfRegion out0 fullOutDims y0 x0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) :
    Output2DMatch out0 fullOutDims tOut x0 x1 y0 st' := by
  rcases hOutPrev with ⟨y, hyEq, hPrev⟩
  rcases hOuts' with ⟨y', hy'Eq⟩
  refine ⟨y', hy'Eq, fun ch r col hCond => ?_⟩
  cases isOut with
  | false =>
    have hEq := hOutPres.2.1 hGate
    rw [hyEq, hy'Eq] at hEq
    have hYEq : y' = y := (Prod.mk.inj (Array.singleton_inj.mp hEq)).2
    subst hYEq; exact hPrev ch r col hCond
  | true =>
    rcases hGate with ⟨_, _, _, _, hDEq, hDstEq⟩
    subst hDEq; subst hDstEq
    have hOutside : ¬(y0 ≤ r.val ∧ r.val < y1 ∧ x0 ≤ col.val ∧ col.val < x1) := by
      rcases hCond with hltX0 | ⟨_, _, hltY0⟩ <;> omega
    rcases output2DSurfRegion_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le hX01 hX1Le hX0Mod hXEdge
      r.isLt col.isLt hOutside with ⟨hCoord, hRow⟩
    unfold elem
    rw [hOutPres.2.2 y y' hyEq hy'Eq (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val) hCoord hRow]
    exact hPrev ch r col hCond

private theorem validate2DStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : Strip2DLiveLocMap} {st : ProgState}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX1Le : x1 ≤ fullOutDims.w) (hX0Mod : x0 % 32 = 0)
    (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hVal : validate2DStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi loc = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv' inMap loc' st' ∧
      Output2DMatch out0 fullOutDims tOut x0 x1 y0 st' := by
  unfold validate2DStripStep at hVal
  apply ebind_g hVal; clear hVal; intro hNodupB hVal
  apply ebind hVal; clear hVal; rintro ⟨dst, stages, cLo, cHi⟩ hBody hTail
  dsimp only at hTail
  have hGate :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧ cLo = x0 ∧ cHi = x1 ∧
        { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 } =
          { fullOutDims with h := y1 - y0, w := x1 - x0 } ∧
        dst = output2DSurfRegion out0 fullOutDims y0 x0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      (do
        let liveLoc := strip2DLocToLiveLoc loc
        checkDisjointAll dst { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 } taskId liveLoc
        checkStageDisjointAll stages taskId liveLoc
        pure ((nd.outId, dst, { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 }, outLo, outHi, cLo, cHi) ::
          (loc.filter fun e => lastUse e.1 > localIdx))) = .ok loc' := by
    cases hIsOut : (nd.outId == descOutId) with
    | true =>
      simp only [hIsOut, ↓reduceIte] at hTail ⊢
      apply ebind_g3 hTail; clear hTail; intro hBand hDimsB hRegB hTail
      simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      rcases hBand with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h2, h3, h4, of_decide_eq_true hDimsB, of_decide_eq_true hRegB⟩, hTail⟩
    | false =>
      simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      apply ebind_g hTail; clear hTail; intro hNotOut hTail
      exact ⟨(fun a sp hEq => by rw [hEq] at hNotOut; cases hNotOut), hTail⟩
  rcases hGate with ⟨hOutGate, hTail⟩
  apply ebind2 hTail; clear hTail; intro ⟨⟩ ⟨⟩ hDisjAll hStageAll hPure; cases hPure
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  rcases validate2DStripNodeTask_sound hTileBounds hNodupB hNdV hInv hBody with
    ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
     hEval, hStep, hDstV, hOuts', hDstM, hLocalOutEq, hOutPres, hFrame⟩
  have hInPres : Strip2DInputMatch hFull wFull ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) inMap st' := by
    intro v surf d hm
    rcases hInv.2.1 v surf d hm with ⟨hc, hh, hw, t, htLookup, hRead⟩
    have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htLookup; cases htLookup
    refine ⟨hc, hh, hw, t, ?_, ?_⟩
    · unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup]
    · simp only [ProgState.readBuf, hOutPres.1] at hRead ⊢; exact hRead
  have hLocPres : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1
      ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) inMap
      ((nd.outId, dst, { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 }, outLo, outHi, cLo, cHi) ::
        (loc.filter fun e => lastUse e.1 > localIdx)) st' := by
    refine ⟨hOuts', hInPres, fun v reg d rLo rHi cLo' cHi' hm => ?_⟩
    rcases List.mem_cons.mp hm with hHead | hTailMem
    · cases hHead
      refine ⟨hOutLoHi, hOutHiLe, ?_, hCLoHi, ?_, hDstV,
        nd.outDims, outT, localOut, (if (nd.outId == descOutId) = true then x0 else inX0),
        hOutH, hOutW, rfl, rfl, ?_, ?_, ?_, hDstM, hLocalOutEq⟩
      · cases hIsO : (nd.outId == descOutId) <;> simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCLoGe ⊢ <;> omega
      · cases hIsO : (nd.outId == descOutId) <;> simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCHiLe ⊢ <;> omega
      · cases hIsO : (nd.outId == descOutId) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · cases hIsO : (nd.outId == descOutId)
        · exact Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte], by simp only [Bool.false_eq_true, ↓reduceIte]⟩
        · exact Or.inr ⟨by simp only [↓reduceIte], by simp only [↓reduceIte], (hCropCols hIsO).1, (hCropCols hIsO).2⟩
      · unfold lookupDagVal; simp only [beq_self_eq_true, ↓reduceIte]
    · have hmOld := (List.mem_filter.mp hTailMem).1
      rcases hInv.2.2 v reg d rLo rHi cLo' cHi' hmOld with
        ⟨h1, h2, h3, h4, h5, hRegV, fullD', t', localT', baseX', hFH', hFW', hDC', hDH', hBE', hBC', htLookup', hRegM', hLEq'⟩
      have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htLookup'; cases htLookup'
      refine ⟨h1, h2, h3, h4, h5, hRegV, fullD', t', localT', baseX', hFH', hFW', hDC', hDH', hBE', hBC', ?_,
        hFrame reg d localT' hRegV hRegM'
          (strip2D_checkDisjointAll_mem hDisjAll hmOld)
          (strip2D_checkStageDisjointAll_mem hStageAll hmOld), hLEq'⟩
      unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup']
  exact ⟨_, st', hEval, hStep, domExt_cons hDom nd.outId nd.outDims outT, hLocPres,
    output2DMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hTileBounds.2.1 hX1Le hX0Mod hXEdge hOutGate⟩

private theorem validate2DStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX1Le : x1 ≤ fullOutDims.w) (hX0Mod : x0 % 32 = 0)
    (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    {taskId localIdx : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nodes : List DagAneNode} {tasks : List DecodedTask} {ivs : List ((Nat × Nat) × (Nat × Nat))}
    {loc locFinal : Strip2DLiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hVal : validate2DStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx nodes tasks ivs loc = .ok locFinal) :
    ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
      Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
      Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnvFinal inMap locFinal stFinal ∧
      Output2DMatch out0 fullOutDims tOut x0 x1 y0 stFinal := by
  induction nodes generalizing taskId localIdx sEnv vEnv tasks ivs loc st with
  | nil =>
    cases tasks <;> cases ivs <;> first | (cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv, hOutPrev⟩) | cases hVal
  | cons nd nds ih =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    cases ivs with | nil => cases hVal | cons iv ivs =>
    rcases iv with ⟨⟨outLo, outHi⟩, ⟨inLo, inHi⟩⟩; rcases hNodesV with ⟨hndV, hrestV⟩
    apply ebind hVal; clear hVal; intro loc' hStepVal hRestVal
    rcases validate2DStripStep_sound hTileBounds hY01 hY1Le hX1Le hX0Mod hXEdge hndV hDom hInv hOutPrev hStepVal with
      ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩
    rcases ih hrestV hDom' hInv' hOutPrev' hRestVal with ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩
    exact ⟨vEnvF, stF, by simp only [evalDagNodes, hEv1, hEvRest],
      by simp only [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩

-- ============================================================================
-- 4. Row Loop, Column Loop & Top-Level `validate2DStripDagHwx_sound`
-- ============================================================================

private theorem evalDagNodes_preserves_lookup_2d
    {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode}
    (hV : DagNodesValid sE nds sEO)
    (hD : ∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome)
    (hEv : evalDagNodes vE nds = some vEO) :
    ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val := by
  induction nds generalizing sE vE with
  | nil => intro k val hl; cases hEv; exact hl
  | cons nd rest ih =>
    intro k val hl; rcases hV with ⟨hnd, hrest⟩; unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => rw [h1] at hEv; cases hEv
    | some vE' =>
      rw [h1] at hEv; have hFreshV := lookupDagVal_none_of_shape_none hD hnd.fresh
      rcases evalDagNode_eq_cons h1 with ⟨val', rfl⟩
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome =
          (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; cases hk : (nd.outId == k') <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      exact ih hrest hD' hEv k val (by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl])

private theorem init2DStripInputMap_props (hFull wFull : Nat)
    {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : Strip2DInputMap}
    (hNoSt : ∀ inp ∈ inps, inp.staticData? = none)
    (h : init2DStripInputMap hFull wFull ss inps = .ok inMap) :
    (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
    (∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull) := by
  induction ss generalizing inps inMap with
  | nil => cases inps with | cons _ _ => cases h | nil => cases h; exact ⟨(fun _ _ hm => by cases hm), fun _ _ _ hm => by cases hm⟩
  | cons s ss ih =>
    cases inps with | nil => cases h | cons inp inps =>
    have hInpNone : inp.staticData? = none := hNoSt inp (List.mem_cons_self ..)
    have hRestNone : ∀ x ∈ inps, x.staticData? = none := fun x hx => hNoSt x (List.mem_cons_of_mem _ hx)
    apply ebind_eq h; clear h; intro hSpan h; apply ebind_g h; clear h; intro hDims h
    simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    apply ebind h; clear h; intro rest hRest hPure; cases hPure
    rcases ih hRestNone hRest with ⟨hSpRest, hMapRest⟩
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq
        have hInpEq : ({ id := inp.id, dims := inp.dims : DagAneInput }) = inp := by
          cases inp; simp only [DagAneInput.mk.injEq, true_and]; exact hInpNone.symm
        rw [hInpEq]; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · rcases hMapRest v s' d hm' with ⟨hm', hh', hw'⟩; exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩

private theorem strip2D_init_inputs_match
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 (inputs[i]'i.isLt).dims}
    {hFull wFull : Nat} {inMap : Strip2DInputMap}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    Strip2DInputMatch hFull wFull
      (List.ofFn fun i : Fin inputs.size => ((inputs[i]'i.isLt).id, (⟨(inputs[i]'i.isLt).dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf (inputs[i]'i.isLt).dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  intro v s d hm; rcases hInMapMem v s d hm with ⟨hsMem, hdH, hdW⟩
  rcases init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd hsMem with ⟨i, hd, hid, hValLu, hReadBuf⟩
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]; exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, hValLu, hReadBuf⟩

private theorem validate2DStripRowLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 fullOutDims}
    (hOutH : fullOutDims.h = hFull) (hOutW : fullOutDims.w = wFull)
    (hOutGe1 : 1 ≤ hOut) (hHStripsEq : hStrips = ceilDiv hFull hOut)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hX0Mod : x0 % 32 = 0) (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut outId = some ⟨fullOutDims, tOut⟩) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState)
      (nextTaskId : Nat) (remTasks : List DecodedTask),
      rem = hStrips - s →
      Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull (s * hOut)) st →
      validate2DStripRowLoop hwx info out0 desc outId fullOutDims radii inMap lastUse
        hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks s taskId tasks = .ok (nextTaskId, remTasks) →
      ∃ stFinal pref, tasks = pref ++ remTasks ∧ nextTaskId = taskId + pref.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId pref st = .ok stFinal ∧
        Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stFinal ∧
        Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull (hStrips * hOut)) stFinal := by
  intro rem; induction rem with
  | zero =>
    intro s taskId tasks st nextTaskId remTasks hRem hInM hOutM hLoop
    have hsGe : hStrips ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validate2DStripRowLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    cases hLoop
    rw [StripHelpers.min_eq_of_ge_left (hHStripsEq ▸ StripHelpers.ceilDiv_mul_ge hOutGe1) (Nat.mul_le_mul_right hOut hsGe)] at hOutM
    exact ⟨st, [], rfl, (Nat.add_zero _).symm, rfl, hInM, hOutM⟩
  | succ rem ih =>
    intro s taskId tasks st nextTaskId remTasks hRem hInM hOutM hLoop
    rcases StripHelpers.sub_eq_succ_lt hRem with ⟨hsLt, hRemNext⟩
    unfold validate2DStripRowLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    apply ebind_g2 hLoop; clear hLoop; intro hTakeLenB hBandOk hLoop
    have hTakeLen := beq_iff_eq.mp hTakeLenB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    apply ebind_d hLoop; clear hLoop; intro _ hLoop
    apply ebind_g hLoop; clear hLoop; intro _ hLoop
    apply ebind hLoop; clear hLoop; intro locFinal hStripSteps hLoop
    apply ebind_some hLoop; clear hLoop; rintro ⟨outReg, outDims, outLo, outHi, cLo, cHi⟩ hOutLoc hLoop
    dsimp only at hLoop
    apply ebind_g3 hLoop; clear hLoop; intro hOutBandEq hOutDimsB hOutRegB hRestLoop
    simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    rcases hOutBandEq with ⟨⟨⟨hOLoEq, hOHiEq⟩, hCLoEq⟩, hCHiEq⟩
    subst outLo; subst outHi; subst cLo; subst cHi
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    rw [Nat.min_eq_right (Nat.le_of_lt (StripHelpers.stripOutBand_lt_full hOutGe1 (hHStripsEq ▸ hsLt)))] at hOutM
    rcases hOutM with ⟨y0Buf, hy0Buf, hRows0⟩
    rcases validate2DStripSteps_sound hTileBounds hBandOk.1 (hOutH.symm ▸ hBandOk.2) (by omega)
        hX0Mod hXEdge hNodesV (initMultiDagEnv_dom desc xs)
        (⟨⟨y0Buf, hy0Buf⟩, hInM, fun _ _ _ _ _ _ _ hm => by cases hm⟩ :
          Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 (initMultiDagEnv desc xs) inMap [] st)
        ⟨y0Buf, hy0Buf, by simpa only [hy0Eq] using hRows0⟩ hStripSteps with
      ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩
    have hvEq : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut); subst hvEq
    have hOD := of_decide_eq_true hOutDimsB; subst outDims
    have hOR := of_decide_eq_true hOutRegB; subst outReg
    rcases hInvAfter.2.2 outId _ _ _ _ _ _ (lookup2DStripLoc_mem hOutLoc) with
      ⟨_, _, _, _, _, _, fullD', t', localOut', baseX', _, _, _, _, _, hBaseCase, ht'Lookup, hRegOutM, hLocalOutEq⟩
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨fullOutDims, tOut⟩ := Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    have hfdEq : fullD' = fullOutDims := congrArg Sigma.fst hSigEq; subst fullD'
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2; subst t'
    have hBaseXEq : baseX' = x0 := by
      rcases hBaseCase with ⟨hb, hdw⟩ | ⟨hb, _, _, _⟩
      · dsimp only at hdw; omega
      · exact hb
    subst baseX'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [output2DSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
    subst hReadOut
    have hOutNext : Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hCond => ?_⟩
      rcases hCond with hLtX0 | ⟨hGeX0, hLtX1, hrLt⟩
      · exact hRowsPrev ch r col (Or.inl hLtX0)
      · by_cases hlt0 : r.val < s * hOut
        · exact hRowsPrev ch r col (Or.inr ⟨hGeX0, hLtX1, by simpa only [hy0Eq] using hlt0⟩)
        · have hGe0 : s * hOut ≤ r.val := Nat.le_of_not_lt hlt0
          have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
            rw [hy0Eq, hy1Eq]; exact StripHelpers.sub_lt_of_le_of_lt hGe0 ((by rw [Nat.add_mul, Nat.one_mul] : (s + 1) * hOut = s * hOut + hOut) ▸ hrLt)
          have hoxLt : col.val - x0 < x1 - x0 := StripHelpers.sub_lt_of_le_of_lt hGeX0 hLtX1
          have hOffEq : (output2DSurfRegion out0 fullOutDims (stripOutBand hFull hOut s).1 x0).port.offset
              ch.val (r.val - s * hOut) (col.val - x0) = surfOffset fullOutDims ch.val r.val col.val := by
            simp only [output2DSurfRegion, MemPort.offset, surfOffset, hy0Eq]
            have h1 : (r.val - s * hOut) * surfRow fullOutDims = r.val * surfRow fullOutDims - s * hOut * surfRow fullOutDims :=
              Nat.sub_mul _ _ _
            have h2 : s * hOut * surfRow fullOutDims ≤ r.val * surfRow fullOutDims := Nat.mul_le_mul_right _ hGe0
            omega
          unfold elem
          rw [← hOffEq, hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ ⟨col.val - x0, hoxLt⟩]
          rw [hLocalOutEq ch ⟨r.val - s * hOut, hoyLt⟩ ⟨col.val - x0, hoxLt⟩ (by dsimp only; omega) (by dsimp only; omega)]
          have hFy : (⟨(stripOutBand hFull hOut s).1 + (r.val - s * hOut), by omega⟩ : Fin fullOutDims.h) = r :=
            Fin.ext (Nat.add_sub_of_le hGe0)
          have hFx : (⟨x0 + (col.val - x0), by omega⟩ : Fin fullOutDims.w) = col :=
            Fin.ext (Nat.add_sub_of_le hGeX0)
          rw [hFy, hFx]
    have hInNext : Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := fun v surf inD hm => by
      rcases hInM v surf inD hm with ⟨hc, hh, hw, t, htLookup, _⟩
      rcases hInvAfter.2.1 v surf inD hm with ⟨_, _, _, t2, ht2Lookup, hRead2⟩
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj (Option.some.inj
        ((evalDagNodes_preserves_lookup_2d hNodesV (initMultiDagEnv_dom desc xs) hEvOut v ⟨inD, t⟩ htLookup).symm.trans ht2Lookup))).2
      subst htEq; exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    rcases ih (s + 1) (taskId + desc.nodes.size) (tasks.drop desc.nodes.size) stAfter nextTaskId remTasks
        hRemNext hInNext hOutNext hRestLoop with
      ⟨stFinal, prefRest, hDropEq, hNextIdEq, hRunRest, hInFinal, hOutFinal⟩
    refine ⟨stFinal, tasks.take desc.nodes.size ++ prefRest, ?_, ?_, ?_, hInFinal, hOutFinal⟩
    · rw [List.append_assoc, ← hDropEq, List.take_append_drop]
    · rw [List.length_append, hTakeLen, hNextIdEq, Nat.add_assoc]
    · rw [runTasksFrom_append_dag, hRunStrip]; simp only [bind, Except.bind, hTakeLen]; exact hRunRest

private theorem validate2DStripColLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {totalRad : Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut wStep hStrips wCols totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 fullOutDims}
    (hOutH : fullOutDims.h = hFull) (hOutW : fullOutDims.w = wFull)
    (hOutGe1 : 1 ≤ hOut) (hWStepPos : 0 < wStep) (hWStepMod : wStep % 32 = 0)
    (hHStripsEq : hStrips = ceilDiv hFull hOut) (hWColsEq : wCols = ceilDiv wFull wStep)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut outId = some ⟨fullOutDims, tOut⟩) :
    ∀ (rem c taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = wCols - c →
      Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      Output2DMatch out0 fullOutDims tOut (min wFull (c * wStep)) (min wFull (c * wStep)) 0 st →
      validate2DStripColLoop hwx info out0 desc outId fullOutDims radii totalRad inMap lastUse
        hFull wFull hOut wStep hStrips wCols totalTasks c taskId tasks = .ok () →
      ∃ stFinal, Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        Output2DMatch out0 fullOutDims tOut (min wFull (wCols * wStep)) (min wFull (wCols * wStep)) 0 stFinal := by
  intro rem; induction rem with
  | zero =>
    intro c taskId tasks st hRem _ hOutM hLoop
    have hcGe : wCols ≤ c := Nat.le_of_sub_eq_zero hRem.symm
    unfold validate2DStripColLoop at hLoop; simp only [hcGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    subst hNil
    rw [StripHelpers.min_eq_of_ge_left (hWColsEq ▸ StripHelpers.ceilDiv_mul_ge hWStepPos) (Nat.mul_le_mul_right wStep hcGe)] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | succ rem ih =>
    intro c taskId tasks st hRem hInM hOutM hLoop
    rcases StripHelpers.sub_eq_succ_lt hRem with ⟨hcLt, hRemNext⟩
    unfold validate2DStripColLoop at hLoop; simp only [Nat.not_le.mpr hcLt, ↓reduceIte] at hLoop
    apply ebind_g hLoop; clear hLoop; intro hTileOk hLoop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hTileOk
    rcases hTileOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    apply ebind hLoop; clear hLoop; rintro ⟨nextTaskId, remTasks⟩ hRowLoop hRestLoop
    have hx0Eq : (stripOutBand wFull wStep c).1 = c * wStep := rfl
    have hx1Eq : (stripOutBand wFull wStep c).2 = min wFull (c * wStep + wStep) := rfl
    have hx0Lt : c * wStep < wFull := StripHelpers.stripOutBand_lt_full hWStepPos (hWColsEq ▸ hcLt)
    rw [Nat.min_eq_right (Nat.le_of_lt hx0Lt)] at hOutM
    have hX0Mod : (stripOutBand wFull wStep c).1 % 32 = 0 := by
      rw [hx0Eq]; exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hWStepMod) c)
    have hXEdge : ((stripOutBand wFull wStep c).2 - (stripOutBand wFull wStep c).1) % 32 = 0 ∨
        (stripOutBand wFull wStep c).2 = fullOutDims.w := by
      rw [hx0Eq, hx1Eq]
      by_cases hle : c * wStep + wStep ≤ wFull
      · rw [Nat.min_eq_right hle, Nat.add_sub_cancel_left]; exact Or.inl hWStepMod
      · rw [Nat.min_eq_left (Nat.le_of_not_le hle)]; exact Or.inr hOutW.symm
    have hOutStart : Output2DMatch out0 fullOutDims tOut (stripOutBand wFull wStep c).1
        (stripOutBand wFull wStep c).2 (min hFull (0 * hOut)) st := by
      rcases hOutM with ⟨y, hyEq, hM⟩
      exact ⟨y, hyEq, fun ch r col hCond => hM ch r col (by
        rcases hCond with hlt | ⟨_, _, hrLt⟩
        · exact Or.inl (by simpa only [hx0Eq] using hlt)
        · rw [Nat.zero_mul, Nat.min_zero] at hrLt; exact absurd hrLt (Nat.not_lt_zero _))⟩
    rcases validate2DStripRowLoop_sound hOutH hOutW hOutGe1 hHStripsEq ⟨h1, h2, h3, h4⟩ hX0Mod hXEdge
        hNodesV hEvOut hLookupOut hStrips 0 taskId tasks st nextTaskId remTasks (Nat.sub_zero _).symm
        hInM hOutStart hRowLoop with
      ⟨stAfter, pref, hTasksEq, hNextEq, hRunPref, hInAfter, hOutAfter⟩
    rw [Nat.min_eq_left (hHStripsEq ▸ StripHelpers.ceilDiv_mul_ge hOutGe1)] at hOutAfter
    have hOutNext : Output2DMatch out0 fullOutDims tOut
        (min wFull ((c + 1) * wStep)) (min wFull ((c + 1) * wStep)) 0 stAfter := by
      rcases hOutAfter with ⟨y, hyEq, hM⟩
      refine ⟨y, hyEq, fun ch r col hCond => hM ch r col ?_⟩
      rcases hCond with hLt | ⟨_, _, hrLt⟩
      · by_cases hLt0 : col.val < c * wStep
        · exact Or.inl (by simpa only [hx0Eq] using hLt0)
        · exact Or.inr ⟨by simpa only [hx0Eq] using Nat.le_of_not_lt hLt0,
            by rw [hx1Eq, ← Nat.succ_mul]; exact hLt, hOutH ▸ r.isLt⟩
      · exact absurd hrLt (Nat.not_lt_zero _)
    rcases ih (c + 1) nextTaskId remTasks stAfter hRemNext hInAfter hOutNext hRestLoop with
      ⟨stFinal, hRunRest, hOutFinal⟩
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hTasksEq, runTasksFrom_append_dag, hRunPref]; simp only [bind, Except.bind, ← hNextEq]; exact hRunRest

private theorem all_not_static_of_static_empty_2d {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true) (i : Fin inps.size) :
    (inps[i]'i.isLt).staticData? = none := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hMem : inps[i]'i.isLt ∈ (runtimeDagInputs inps).toList := by
    rw [hRtEq]; exact Array.getElem_mem_toList i.isLt
  have hF : (!(inps[i]'i.isLt).isStatic) = true := by
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  cases hsd : (inps[i]'i.isLt).staticData? with
  | none => rfl
  | some _ => simp only [DagAneInput.isStatic, hsd] at hF; cases hF

private theorem castInps_of_static_empty_2d {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims) :
    ∃ (xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims),
      (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
        Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) ∧
      (List.ofFn fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, dagInputTensor inps xs i⟩ : DagVal))) =
        List.ofFn (fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, xs' i⟩ : DagVal))) := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hRtSz : (runtimeDagInputs inps).size = inps.size := congrArg Array.size hRtEq
  have hElemEq : ∀ (i : Fin inps.size),
      (runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt) = inps[i]'i.isLt := fun i => by
    have hG := congrArg (fun a : Array DagAneInput => a[i.val]?) hRtEq
    rw [Array.getElem?_eq_getElem (hRtSz.symm ▸ i.isLt), Array.getElem?_eq_getElem i.isLt] at hG
    exact Option.some.inj hG
  let xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims := fun i =>
    congrArg DagAneInput.dims (hElemEq i) ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := fun x hx => by
    have hMem : x ∈ (runtimeDagInputs inps).toList := (congrArg Array.toList hRtEq).symm ▸ hx
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  have hDagEq : ∀ i : Fin inps.size, dagInputTensor inps xs i = xs' i := fun i => by
    have hNone := all_not_static_of_static_empty_2d hNoSt i
    have hTakeFilter : ((inps.toList.take i.val).filter (!·.isStatic)).length = i.val := by
      rw [List.filter_eq_self.mpr (fun x hx => hAllRt x (List.mem_of_mem_take hx)),
        List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    unfold dagInputTensor
    split
    · rename_i ws hWs; rw [hNone] at hWs; cases hWs
    · rename_i hN; dsimp only
      have hAux : ∀ (k : Nat) (hk : k < (runtimeDagInputs inps).size)
          (he1 : (runtimeDagInputs inps)[k]'hk = inps[i]'i.isLt)
          (hd2 : ((runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt)).dims = (inps[i]'i.isLt).dims),
          k = i.val → he1 ▸ xs ⟨k, hk⟩ = hd2 ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
        intro k hk he1 hd2 hkEq; subst hkEq
        have h : ∀ (x y : DagAneInput) (he : x = y) (hd : x.dims = y.dims) (t : Tensor UInt16 x.dims),
            he ▸ t = hd ▸ t := fun x y he _ _ => by cases he; rfl
        exact h _ _ he1 hd2 (xs ⟨i.val, hk⟩)
      exact hAux _ _ _ _ hTakeFilter
  have hSurfEq : (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
      Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) := by
    apply Array.ext (by simp only [Array.size_ofFn, hRtSz])
    intro j hj1 hj2
    rw [Array.size_ofFn] at hj2; simp only [Array.getElem_ofFn, xs']
    have hCastS : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
        surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
    exact hCastS (congrArg DagAneInput.dims (hElemEq ⟨j, hj2⟩)) (xs ⟨j, hRtSz.symm ▸ hj2⟩)
  exact ⟨xs', hSurfEq, congrArg List.ofFn (funext fun i => by rw [hDagEq i])⟩

/-- End-to-end soundness of `validate2DStripDagHwx` for single-output 2D (`W × H`) stripped
    DAG HWX programs (`stripAxis = 2`, `stripWidth > 0`, `stripCount = wCols * hStrips > 1`). -/
theorem validate2DStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool) (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validate2DStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  unfold validate2DStripDagHwx at hVal; rw [hDesc] at hVal; dsimp only at hVal
  apply ebind_g3 hVal; clear hVal; intro hNoSt hInLe3B hOutSz1B hVal
  apply ebind_g3 hVal; clear hVal; intro _ _ hOutGe1B hVal
  apply ebind_g hVal; clear hVal; intro hWStepOk hVal
  apply ebind_some hVal; clear hVal; intro out0Spec hOut0Spec hVal
  apply ebind_g2 hVal; clear hVal; intro _ _ hVal
  apply ebind2 hVal; clear hVal; intro text tasks hSlice hDecode hVal
  apply ebind_g3 hVal; clear hVal; intro hTGeB _ hInSzB hVal
  apply ebind_g3 hVal; clear hVal; intro hOutSzB hInNdB hOutNdSB hVal
  apply ebind_some hVal; clear hVal; intro out0 hOut0 hVal
  apply ebind_g hVal; clear hVal; intro _ hVal
  apply ebind hVal; clear hVal; intro inMap hInMap hVal
  apply ebind_d hVal; clear hVal; intro radii hLoop
  have hInLe3 : desc.inputs.size ≤ 3 := of_decide_eq_true hInLe3B
  have hOutSz1 : desc.outputs.size = 1 := beq_iff_eq.mp hOutSz1B
  have hOutGe1 : 1 ≤ aneOut.stripHeight := of_decide_eq_true hOutGe1B
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hWStepOk
  have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGeB
  have hInSz : (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size := beq_iff_eq.mp hInSzB
  have hOutSz : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSzB
  rw [hwxInputSurfaces_eq_inputSurfaces_of_static_empty desc hNoSt
    (Nat.le_trans (Array.size_filter_le ..) hInLe3) xs]
  have hAllNone : ∀ inp ∈ desc.inputs.toList, inp.staticData? = none := fun inp hm => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact all_not_static_of_static_empty_2d hNoSt ⟨i, by simpa using hi⟩
  rcases init2DStripInputMap_props out0Spec.dims.h out0Spec.dims.w hAllNone hInMap with ⟨hSpans, hInMapMem⟩
  obtain ⟨xs', hSurfEq, hInitEq⟩ := castInps_of_static_empty_2d hNoSt xs
  have hDescSurfEq : desc.inputSurfaces xs =
      Array.ofFn (fun i : Fin desc.inputs.size => surfaceOf (desc.inputs[i]'i.isLt).dims (xs' i)) := hSurfEq
  have hDescInitEq : initMultiDagEnv desc xs =
      List.ofFn (fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, (⟨(desc.inputs[i]'i.isLt).dims, xs' i⟩ : DagVal))) := hInitEq
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases extractMultiDagAne_valid hDesc with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  rcases evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV with ⟨vEnvOut, hEvOut, hShapesOut⟩
  have hOut0Mem : out0Spec ∈ desc.outputs.toList := by
    have h0Lt : 0 < desc.outputs.size := by omega
    rw [Array.getElem?_eq_getElem h0Lt] at hOut0Spec
    cases hOut0Spec; exact Array.getElem_mem_toList h0Lt
  rcases hShapesOut out0Spec.id out0Spec.dims (hOutsSpec out0Spec hOut0Mem).2 with ⟨tOut, hLookupOut⟩
  rcases validate2DStripColLoop_sound rfl rfl hOutGe1 hWStepOk.1 hWStepOk.2 rfl rfl
      hNodesV hEvOut hLookupOut (ceilDiv out0Spec.dims.w aneOut.stripWidth) 0 0 tasks.toList st0
      (Nat.sub_zero _).symm
      (by
        dsimp only [st0]; rw [hDescSurfEq, hDescInitEq]
        exact strip2D_init_inputs_match hInSz (by simpa only [Array.toList_map] using of_decide_eq_true hInNdB) hIdNd hInPos hInMapMem)
      ⟨Array.replicate (out0.span.toNat / 2) none,
        by simp only [st0, array_eq_singleton_of_size_one hOutSz hOut0, Array.map_singleton],
        fun _ _ _ hCond => by
          rcases hCond with hlt | ⟨_, _, hrLt⟩
          · rw [Nat.zero_mul, Nat.min_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
          · exact absurd hrLt (Nat.not_lt_zero _)⟩ hLoop with
    ⟨stFinal, hRunAll, ⟨y, hyEq, hAllCols⟩⟩
  rw [Nat.min_eq_left (StripHelpers.ceilDiv_mul_ge hWStepOk.1)] at hAllCols
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdSB
    (by rw [hDescSurfEq, Array.size_ofFn, hInSz])
    (by rw [hDescSurfEq]; exact all_inputSurf_size_eq (xs := xs') hInSz hSpans) hRunAll hyEq, fun oi ch r col => ?_⟩
  have hoi0 : oi.val = 0 := by omega
  have hSpecEq : desc.outputs[oi] = out0Spec := by
    have h0Lt : 0 < desc.outputs.size := by omega
    rw [Array.getElem?_eq_getElem h0Lt] at hOut0Spec
    have h1 := Option.some.inj hOut0Spec
    simpa only [Fin.getElem_fin, hoi0] using h1
  rw [hoi0, packedOutOffset_zero, elemAt_zero_eq_elem]
  have hEvalEq : desc.evalTensor xs oi = some (congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut) := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvOut]; dsimp only
    have hLu : lookupDagVal vEnvOut (desc.outputs[oi]'oi.isLt).id =
        some ⟨(desc.outputs[oi]'oi.isLt).dims, congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut⟩ := by
      have hCast : ∀ (o1 o2 : DagAneOutput) (hEq : o1 = o2) (t' : Tensor UInt16 o2.dims),
          lookupDagVal vEnvOut o2.id = some ⟨o2.dims, t'⟩ →
          lookupDagVal vEnvOut o1.id = some ⟨o1.dims, congrArg DagAneOutput.dims hEq.symm ▸ t'⟩ := by
        intro o1 o2 hEq t' hL; subst hEq; exact hL
      exact hCast _ _ hSpecEq tOut hLookupOut
    rw [hLu]; simp only [↓reduceDIte]
  rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut by
    unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
  have hCastFinal : ∀ (o1 o2 : DagAneOutput) (hEq : o1 = o2) (t' : Tensor UInt16 o2.dims)
      (ch' : Fin o1.dims.c) (r' : Fin o1.dims.h) (col' : Fin o1.dims.w),
      (∀ (c : Fin o2.dims.c) (y' : Fin o2.dims.h) (x' : Fin o2.dims.w),
        elem o2.dims y c y' x' = some (t' c y' x')) →
      elem o1.dims y ch' r' col' = some ((congrArg DagAneOutput.dims hEq.symm ▸ t') ch' r' col') := by
    intro o1 o2 hEq t' ch' r' col' hAll; subst hEq; exact hAll ch' r' col'
  exact hCastFinal _ _ hSpecEq tOut ch r col fun c' r' col' => hAllCols c' r' col' (Or.inl col'.isLt)

/-- When `validate2DStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validate2DStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validate2DStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validate2DStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

end Vane.Proofs
