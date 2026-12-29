module

public import Vane.Backend.Validate2DStripDag
public import Vane.Proofs.StripHelpers
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Shared
public import Vane.Proofs.BackendDag.Core.MemPort

public section

/-!
# Backend2DStripDag `Strip2DConv`

Monadic helpers, 2D sub-rectangle slicing, halo bridges, and 2D convolution equivalence.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.Validate2DStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

theorem strip2d_ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

theorem strip2d_ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P :=
  strip2d_ebind h fun a ha h => strip2d_ebind h fun b hb h => k a b ha hb h

theorem strip2d_ebind_d {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := strip2d_ebind h fun a _ hf => k a hf

theorem strip2d_ebind_g {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by
  cases c with | true => exact k rfl h | false => cases h

theorem strip2d_ebind_g2 {β : Type} {P : Prop} {c1 c2 : Bool} {m1 m2 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → f = .ok r → P) : P :=
  strip2d_ebind_g h fun h1 h => strip2d_ebind_g h fun h2 h => k h1 h2 h

theorem strip2d_ebind_g3 {β : Type} {P : Prop} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → c3 = true → f = .ok r → P) : P :=
  strip2d_ebind_g2 h fun h1 h2 h => strip2d_ebind_g h fun h3 h => k h1 h2 h3 h

theorem strip2d_guard3_ok {β : Type} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ f = .ok r :=
  strip2d_ebind_g3 h fun h1 h2 h3 hf => ⟨h1, h2, h3, hf⟩

theorem strip2d_ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P := strip2d_ebind_g h fun hc hf => k (beq_iff_eq.mp hc) hf

theorem strip2d_ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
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

theorem strip2d_output2DSurfRegion_outside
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
  rcases strip2d_output2DSurfRegion_outside out0 d (ch := ch.val) hy01 hy1 hx01 hx1 hx0Mod hxEdge r.isLt col.isLt hOut with
    ⟨hCoord, hRow⟩
  exact read_writeRegion_outside_cell buf (surfOffset_even d ch.val r.val col.val) hCoord hRow val

/-- Slice a 2D sub-rectangle `[rLo, rHi) × [cLo, cHi)` out of a global fp16 tensor `t`. -/
@[expose] def sliceTensor2D (fullD : TensorDims) (t : Tensor UInt16 fullD) (rLo rHi cLo cHi : Nat)
    (hRHi : rHi ≤ fullD.h) (hCHi : cHi ≤ fullD.w) :
    Tensor UInt16 { fullD with h := rHi - rLo, w := cHi - cLo } :=
  fun ch oy ox =>
    t ch ⟨rLo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hRHi⟩
         ⟨cLo + ox.val, StripHelpers.add_lt_of_sub_lt ox.isLt hCHi⟩

theorem strip2d_surfaceOf_getD_2dInputPort (s : ValidatedSurface) (fullD : TensorDims)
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

theorem strip2d_cropColRegion_matches {st : ProgState} {reg : MemRegion}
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

theorem strip2d_evalNeConvQuantTensor_2d_eq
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

end Vane.Proofs
