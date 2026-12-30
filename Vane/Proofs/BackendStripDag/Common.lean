module
public import Vane.Backend.Cascade
public import Vane.Spec.DagAneDesc
public import Vane.Proofs.BackendDag.Core.MemPort

import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Shared Strip-DAG Proof Helpers (`Vane.Proofs.BackendStripDag.Common`)

Shared monadic `Except String` elimination lemmas, `alignUp64` / halo-band arithmetic,
sub-window surface & port-disjointness lemmas, and static-empty DAG input helpers reused
across `BackendStripDag`, `BackendWStripDag`, and `Backend2DStripDag`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Monadic `Except String` & Guard Elimination Helpers
-- ============================================================================

theorem strip_ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

theorem strip_ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ}
    (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P :=
  strip_ebind h fun a ha h => strip_ebind h fun b hb h => k a b ha hb h

theorem strip_ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  strip_ebind h fun a h1 h => strip_ebind2 h fun b c h2 h3 h => k a b c h1 h2 h3 h

theorem strip_ebind4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ}
    {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → f a b c d = .ok r → P) : P :=
  strip_ebind h fun a h1 h => strip_ebind3 h fun b c d h2 h3 h4 h => k a b c d h1 h2 h3 h4 h

theorem strip_ebind5 {α β γ δ ε ζ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ}
    {m5 : α → β → γ → δ → Except String ε} {f : α → β → γ → δ → ε → Except String ζ} {r : ζ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => f a b c d e) = .ok r)
    (k : ∀ a b c d e, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → f a b c d e = .ok r → P) : P :=
  strip_ebind h fun a h1 h => strip_ebind4 h fun b c d e h2 h3 h4 h5 h => k a b c d e h1 h2 h3 h4 h5 h

theorem strip_ebind_drop {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P :=
  strip_ebind h fun a _ hf => k a hf

theorem strip_ebind_drop2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ}
    (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, f a b = .ok r → P) : P :=
  strip_ebind_drop h fun a h => strip_ebind_drop h fun b h => k a b h

theorem strip_ebind_drop3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, f a b c = .ok r → P) : P :=
  strip_ebind_drop2 h fun a b h => strip_ebind_drop h fun c h => k a b c h

theorem strip_ebind_drop4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ}
    {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, f a b c d = .ok r → P) : P :=
  strip_ebind_drop2 h fun a b h => strip_ebind_drop2 h fun c d h => k a b c d h

theorem strip_ebind_guard {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by
  cases c with | true => exact k rfl h | false => cases h

theorem strip_ebind_guard2 {β : Type} {P : Prop} {c1 c2 : Bool} {m1 m2 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → f = .ok r → P) : P :=
  strip_ebind_guard h fun h1 h => strip_ebind_guard h fun h2 h => k h1 h2 h

theorem strip_ebind_guard3 {β : Type} {P : Prop} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → c3 = true → f = .ok r → P) : P :=
  strip_ebind_guard2 h fun h1 h2 h => strip_ebind_guard h fun h3 h => k h1 h2 h3 h

theorem strip_guard3_ok {β : Type} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ f = .ok r :=
  strip_ebind_guard3 h fun h1 h2 h3 hf => ⟨h1, h2, h3, hf⟩

theorem strip_ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P :=
  strip_ebind_guard h fun hc hf => k (beq_iff_eq.mp hc) hf

theorem strip_ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P := by
  cases o with | none => cases h | some a => exact k a rfl h

theorem strip_ebind_ite_err {β : Type} {P : Prop} {c : Bool} {e : String} {k : Except String β} {r : β}
    (h : (if c = true then (Except.error e : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : c = false → k = .ok r → P) : P := by
  cases c with | true => cases h | false => exact cont rfl h

theorem strip_ebind_ite_err2 {β : Type} {P : Prop} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {r : β}
    (h : (if c1 = true then (Except.error e1 : Except String Unit) >>= fun _ =>
            (if c2 = true then (Except.error e2 : Except String Unit) >>= fun _ => k else k)
          else if c2 = true then (Except.error e2 : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : c1 = false → c2 = false → k = .ok r → P) : P :=
  strip_ebind_ite_err h fun h1 h => strip_ebind_ite_err h fun h2 h => cont h1 h2 h

theorem strip_ebind_ite_prop_err {β : Type} {P Q : Prop} [Decidable Q] {e : String} {k : Except String β} {r : β}
    (h : (if Q then (Except.error e : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : ¬Q → k = .ok r → P) : P := by
  by_cases hq : Q
  · rw [ite_eq_left hq] at h; cases h
  · rw [ite_eq_right hq] at h; exact cont hq h

-- ============================================================================
-- 2. Arithmetic, `alignUp64`, and Halo-Band Helpers
-- ============================================================================

private theorem mod64_of_two_mul_mod32 {n : Nat} (h : n % 32 = 0) : (2 * n) % 64 = 0 := by
  have hdm := Nat.div_add_mod n 32; rw [h, Nat.add_zero] at hdm
  rw [← hdm, ← Nat.mul_assoc, Nat.mul_comm 64]; exact Nat.mul_mod_left _ 64

theorem alignUp64_add_mul64 (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 :=
  Nat.add_comm a b ▸ Nat.add_comm (alignUp b 64) a ▸ alignUp_add_dvd b a 64 ha

theorem alignUp64_self_of_mod32 {n : Nat} (h : n % 32 = 0) : alignUp (2 * n) 64 = 2 * n :=
  alignUp_of_dvd (mod64_of_two_mul_mod32 h)

theorem alignUp64_stripCol_le {d : TensorDims} {w0 w1 : Nat}
    (hw032 : w0 % 32 = 0) (hw01 : w0 ≤ w1) (hw1 : w1 ≤ d.w) :
    2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
  rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) (mod64_of_two_mul_mod32 hw032),
      ← Nat.mul_add, Nat.add_sub_of_le hw01]
  exact alignUp_mono (Nat.mul_le_mul_left 2 hw1)

theorem int_sub_toNat_lt {a b n : Nat} (h0 : 0 ≤ (a : Int) - (b : Int))
    (hLt : (a : Int) - (b : Int) < (n : Int)) : ((a : Int) - (b : Int)).toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hLt)

private theorem lt_min_iff_of_lt_right {x a b : Nat} (hb : x < b) : x < min a b ↔ x < a := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]; exact ⟨fun _ => Nat.lt_of_lt_of_le hb h, fun _ => hb⟩

theorem strip_halo_row_bridge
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
    have hOykLt : outLo + oy + ky < outHi + 2 :=
      Nat.lt_of_succ_lt_succ (by rw [Nat.succ_eq_add_one, Nat.add_right_comm (outLo + oy) ky 1]; exact Nat.add_lt_add_of_le_of_lt (Nat.add_lt_of_lt_sub' hoy) hky)
    unfold stripPadTop
    by_cases h0 : outLo = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.not_le.mpr Nat.zero_lt_one, Nat.zero_add, Nat.sub_zero]
      have hBnd : ∀ (hnn : 0 ≤ ((oy + ky : Nat) : Int) - ((1 : Nat) : Int)),
          ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) < ((min hFull (outHi + 1) : Nat) : Int) ↔
          ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) < (hFull : Int) := fun hnn => by
        have h1Le : 1 ≤ oy + ky := Int.ofNat_le.mp (Int.le_of_sub_nonneg hnn)
        have hSub : ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) = ((oy + ky - 1 : Nat) : Int) := (Int.ofNat_sub h1Le).symm
        rw [hSub, Int.ofNat_lt, Int.ofNat_lt]
        exact lt_min_iff_of_lt_right (Nat.sub_lt_right_of_lt_add h1Le (Nat.zero_add oy ▸ hOykLt))
      exact ⟨⟨fun ⟨h1, h2⟩ => ⟨h1, (hBnd h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hBnd h1).mpr h2⟩⟩, fun _ _ => trivial⟩
    · have hGe1 : 1 ≤ outLo := Nat.pos_of_ne_zero h0
      simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, hGe1,
        Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast]
      have h1LeSum : 1 ≤ outLo + oy + ky := Nat.le_trans hGe1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hSumEq : outLo - 1 + (oy + ky) = outLo + oy + ky - 1 := by
        rw [← Nat.sub_add_comm hGe1, Nat.add_assoc]
      have hSubInt : (((outLo + oy) + ky : Nat) : Int) - ((1 : Nat) : Int) = ((outLo - 1 + (oy + ky) : Nat) : Int) := by
        rw [← Int.ofNat_sub h1LeSum, hSumEq]
      have hLtRight : outLo - 1 + (oy + ky) < outHi + 1 := by
        rw [hSumEq]; exact Nat.sub_lt_right_of_lt_add h1LeSum hOykLt
      rw [hSubInt, Int.toNat_natCast]
      refine ⟨?_, fun _ _ => rfl⟩
      simp only [Int.natCast_nonneg, true_and, Int.ofNat_lt]
      exact ⟨fun h => (lt_min_iff_of_lt_right hLtRight).mp (Nat.add_lt_of_lt_sub' h),
             fun h => Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ (lt_min_iff_of_lt_right hLtRight).mpr h)⟩

-- ============================================================================
-- 3. Port Disjointness & Sub-Window Surface Read Helpers
-- ============================================================================

private theorem lt_two_mul_of_div2_lt {x n : Nat} (h : x / 2 < n) : x < 2 * n := by
  rw [← Nat.div_add_mod x 2, Nat.mul_comm 2 (x / 2), Nat.mul_comm 2 n]
  exact mul_add_lt_mul h (Nat.mod_lt x Nat.two_pos)

theorem chw_outside_of_not_both {p : MemPort} {c h w b : Nat}
    (hLay : p.layout = .chw) (hltBase : ¬ b < p.base)
    (hNotBoth : let rem := (b - p.base) % p.chanStride
      ¬(rem / p.rowStride < h ∧ rem % p.rowStride < alignUp (2 * w) 64)) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false := by
  constructor
  · unfold MemPort.coordOf; simp only [hltBase, ↓reduceIte, hLay]
    exact ite_eq_right fun ⟨_, hy, _, hx⟩ => hNotBoth ⟨hy, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hx) (alignUp64_ge _)⟩
  · unfold MemPort.inWrittenRow; rw [hLay]; dsimp only
    cases hOut : (b < p.base || b ≥ p.base + p.extent c h w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hy : (b - p.base) % p.chanStride / p.rowStride < h
      · simp only [decide_eq_false (show ¬((b - p.base) % p.chanStride % p.rowStride < alignUp (2 * w) 64) from fun h => hNotBoth ⟨hy, h⟩), Bool.and_false]
      · simp only [decide_eq_false hy, Bool.and_false, Bool.false_and]
    · simp only [↓reduceIte]

theorem memPort_outside_of_slot_bounds {p : MemPort} {c h w slotOff slotEnd b : Nat}
    (hs : memPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hBase : slotOff ≤ p.base) (hEnd : p.base + p.extent c h w ≤ slotEnd)
    (hOut : b < slotOff ∨ slotEnd ≤ b) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false :=
  let hDisj := hOut.imp (fun h => Nat.lt_of_lt_of_le h hBase) (Nat.le_trans hEnd)
  ⟨memPort_coordOf_disjoint hs hc hh hw hDisj,
   memPort_inWrittenRow_false_of_disjoint p c h w _ b hDisj⟩

theorem surfaceOf_getD_subWindow (fullD : TensorDims) (t : Tensor UInt16 fullD)
    {y0 x0 : Nat} {ch : Fin fullD.c} {oy ox : Nat}
    (hy : y0 + oy < fullD.h) (hx : x0 + ox < fullD.w) :
    (surfaceOf fullD t).getD
      (({ layout := .chw, base := y0 * surfRow fullD + 2 * x0,
          chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset ch.val oy ox / 2) none =
    some (t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩) := by
  let p : MemPort := { layout := .chw, base := y0 * surfRow fullD + 2 * x0, chanStride := surfPlane fullD, rowStride := surfRow fullD }
  have hOffEq : p.offset ch.val oy ox =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val (y0 + oy) (x0 + ox) := by
    simp only [p, MemPort.offset, Nat.zero_add, Nat.add_mul, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  change (surfaceOf fullD t).getD (p.offset ch.val oy ox / 2) none = _
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩

-- ============================================================================
-- 4. DAG Lookup Preservation & Static-Empty Input Helpers
-- ============================================================================

theorem evalDagNodes_preserves_lookup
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

theorem all_not_static_of_static_empty {inps : Array DagAneInput}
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

private theorem dagInputTensor_of_static_empty {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims)
    (i : Fin inps.size)
    (hRtSz : (runtimeDagInputs inps).size = inps.size)
    (hElemEq : (runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt) = inps[i]'i.isLt) :
    dagInputTensor inps xs i = congrArg DagAneInput.dims hElemEq ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
  have hNone := all_not_static_of_static_empty hNoSt i
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hRtList : (runtimeDagInputs inps).toList = inps.toList := congrArg Array.toList hRtEq
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := fun x hx => by
    have hMem : x ∈ (runtimeDagInputs inps).toList := hRtList.symm ▸ hx
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  have hTakeFilter : ((inps.toList.take i.val).filter (!·.isStatic)).length = i.val := by
    rw [List.filter_eq_self.mpr (fun x hx => hAllRt x (List.mem_of_mem_take hx)),
      List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  unfold dagInputTensor
  split
  · rename_i ws hWs; rw [hNone] at hWs; cases hWs
  · rename_i hN
    dsimp only
    have hAux : ∀ (k : Nat) (hk : k < (runtimeDagInputs inps).size)
        (he1 : (runtimeDagInputs inps)[k]'hk = inps[i]'i.isLt)
        (hd2 : ((runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt)).dims = (inps[i]'i.isLt).dims),
        k = i.val →
        he1 ▸ xs ⟨k, hk⟩ = hd2 ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
      intro k hk he1 hd2 hkEq; subst hkEq
      have h : ∀ (x y : DagAneInput) (he : x = y) (hd : x.dims = y.dims) (t : Tensor UInt16 x.dims),
          he ▸ t = hd ▸ t := fun x y he _ _ => by cases he; rfl
      exact h _ _ he1 hd2 (xs ⟨i.val, hk⟩)
    exact hAux _ _ _ _ hTakeFilter

theorem castInps_of_static_empty {inps : Array DagAneInput}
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
  have hDagEq : ∀ i : Fin inps.size, dagInputTensor inps xs i = xs' i := fun i =>
    dagInputTensor_of_static_empty hNoSt xs i hRtSz (hElemEq i)
  have hSurfEq : (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
      Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) := by
    apply Array.ext (by simp only [Array.size_ofFn, hRtSz])
    intro j hj1 hj2
    rw [Array.size_ofFn] at hj2
    simp only [Array.getElem_ofFn, xs']
    have hCastS : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
        surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
    exact hCastS (congrArg DagAneInput.dims (hElemEq ⟨j, hj2⟩)) (xs ⟨j, hRtSz.symm ▸ hj2⟩)
  exact ⟨xs', hSurfEq, congrArg List.ofFn (funext fun i => by rw [hDagEq i])⟩

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
@[expose] def StripInputMatch (hFull wFull : Nat) (vEnv : DagEnv)
    (inMap : List (ValueId × ValidatedSurface × TensorDims)) (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

theorem strip_init_inputs_match
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 (inputs[i]'i.isLt).dims}
    {hFull wFull : Nat} {inMap : List (ValueId × ValidatedSurface × TensorDims)}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    StripInputMatch hFull wFull
      (List.ofFn fun i : Fin inputs.size => ((inputs[i]'i.isLt).id, (⟨(inputs[i]'i.isLt).dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf (inputs[i]'i.isLt).dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  intro v s d hm; rcases hInMapMem v s d hm with ⟨hsMem, hdH, hdW⟩
  rcases init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd hsMem with ⟨i, hd, hid, hValLu, hReadBuf⟩
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]; exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, hValLu, hReadBuf⟩

end Vane.Proofs
