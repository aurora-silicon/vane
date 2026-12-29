module

public import Vane.Spec.Machine
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.MachinePortHelpers.Arith
public import Vane.Proofs.MachinePortHelpers.Ports
public import Vane.Proofs.MachinePortHelpers.NeView
public import Vane.Proofs.MachinePortHelpers.NeMatmul

public section

/-!
# Shared Machine Port, Surface Region, Decoder & Pixel-Congruence Proof Helpers (`Vane.Proofs.MachinePortHelpers`)

Shared pixel & cell evaluator read-congruence lemmas. Pure-`Nat` arithmetic, port strides/decoders, `NeView`, and `NeMatmul` lemmas live in the `MachinePortHelpers.Arith`, `MachinePortHelpers.Ports`, `MachinePortHelpers.NeView`, and `MachinePortHelpers.NeMatmul` submodules, publicly re-exported above.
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
