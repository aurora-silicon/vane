module

public import Vane.Backend.Validate2DStripDag
public import Vane.Proofs.BackendStripDag.Common
import Vane.Proofs.Backend2DStripDag.Strip2DConv
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Shared
import Vane.Proofs.BackendDag.SingleOp
import Vane.Proofs.BackendDag.Core

public section

/-!
# Backend2DStripDag `Strip2DStep`

2D live-state invariant and single-tile / steps soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.Validate2DStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs

-- 3. Single-Tile Invariant & Step Soundness
-- ============================================================================

/-- Output surface 0 already matches `tOut` on all previously completed columns `col < x0`
    AND on all previously completed rows `r < rowBound` inside the current column `[x0, x1)`. -/
@[expose] def Output2DMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (x0 x1 rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (col.val < x0 ∨ (x0 ≤ col.val ∧ col.val < x1 ∧ r.val < rowBound)) →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-2D-tile translation-validation invariant over `loc`. -/
@[expose] def Strip2DLiveStateMatch (out0 : ValidatedSurface) (hFull wFull inX0 inX1 x0 x1 : Nat)
    (vEnv : DagEnv) (inMap : Strip2DInputMap) (loc : Strip2DLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  StripInputMatch hFull wFull vEnv inMap st ∧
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

-- ============================================================================
-- Small Arithmetic, Bool & CPS Helpers
-- ============================================================================

private theorem add_lt_of_lt_sub_le {a b c d : Nat} (h1 : b < c - a) (h2 : c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' h1) h2

private theorem add_lt_of_lt_add_le {a b w d : Nat} (h1 : b < w) (h2 : a + w ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2

private theorem tile_add_sub_eq {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  Nat.add_sub_of_le h

private theorem sub_add_sub_cancel {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  have h : a + ((b - a) + (c - b)) = a + (c - a) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le h1, Nat.add_sub_of_le h2, Nat.add_sub_of_le (Nat.le_trans h1 h2)]
  exact Nat.add_left_cancel h

private theorem eq_of_sub_eq_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    (heq : d - a = c - b) : a = b := by
  have hLe : b + (d - a) ≤ a + (d - a) := by
    calc b + (d - a) = b + (c - b) := by rw [heq]
      _ = c := Nat.add_sub_of_le h2
      _ ≤ d := h3
      _ = a + (d - a) := (Nat.add_sub_of_le (Nat.le_trans h1 (Nat.le_trans h2 h3))).symm
  exact Nat.le_antisymm h1 (Nat.le_of_add_le_add_right hLe)

private theorem tensorDims_eq_of_ch {d1 d2 : TensorDims} {hFull wFull : Nat}
    (hc : d1.c = d2.c) (h1 : d1.h = hFull) (w1 : d1.w = wFull) (h2 : d2.h = hFull) (w2 : d2.w = wFull) :
    d1 = d2 := by
  cases d1; cases d2; congr; exact h1.trans h2.symm; exact w1.trans w2.symm

private theorem tileW_pos_of_bounds {inX0 inX1 x0 x1 wFull : Nat} (isCroppedOut : Bool)
    (h : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull) :
    0 < (if isCroppedOut then x1 - x0 else inX1 - inX0) := by
  cases isCroppedOut
  · exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt h.1 (Nat.lt_of_lt_of_le h.2.1 h.2.2.1))
  · exact Nat.sub_pos_of_lt h.2.1

private theorem baseX_add_tileW_le {inX0 inX1 x0 x1 wFull : Nat} (isCroppedOut : Bool)
    (h : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull) :
    (if isCroppedOut then x0 else inX0) + (if isCroppedOut then x1 - x0 else inX1 - inX0) ≤ wFull := by
  cases isCroppedOut
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      tile_add_sub_eq (Nat.le_trans h.1 (Nat.le_trans (Nat.le_of_lt h.2.1) h.2.2.1))]
    exact h.2.2.2
  · rw [ite_eq_left rfl, ite_eq_left rfl, tile_add_sub_eq (Nat.le_of_lt h.2.1)]
    exact Nat.le_trans h.2.2.1 h.2.2.2

private theorem bcastIdx_eq_self {n x : Nat} (hx : x < n) : Machine.bcastIdx n x = x := by
  unfold Machine.bcastIdx
  cases h : (n == 1)
  · rfl
  · exact (Nat.lt_one_iff.mp (beq_iff_eq.mp h ▸ hx)).symm

private theorem strip_ebind_cps {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (k : ∀ a, m = .ok a → f a = .ok r → P) : (m >>= f) = .ok r → P :=
  fun h => strip_ebind h k

private theorem strip_eguard_cps {β : Type} {P : Prop} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (cont : c = true → k () = .ok r → P) : (guardOk c msg >>= k) = .ok r → P :=
  fun h => strip_ebind_guard h cont

private theorem strip_eite_true_cps {β : Type} {P : Prop} {c : Bool} {t e : Except String β} {r : β}
    (hc : c = true) (k : t = .ok r → P) : (if c = true then t else e) = .ok r → P := by
  rw [hc]; exact k

private theorem strip_eite_false_cps {β : Type} {P : Prop} {c : Bool} {t e : Except String β} {r : β}
    (hc : c = false) (k : e = .ok r → P) : (if c = true then t else e) = .ok r → P := by
  rw [hc]; exact k

private theorem classifyTask_eq_neConv {task : DecodedTask} (h : (classifyTask task == .neConv) = true) :
    classifyTask task = .neConv := by
  cases hC : classifyTask task <;> rw [hC] at h <;> first | rfl | cases h

private theorem parse_conv_kernel {kh kw pt pl : Nat} {isCroppedOut : Bool}
    (hKOk : ((kh == 1 && kw == 1 && pt == 0 && pl == 0) ||
      ((kh == 3 && kw == 3 && pt == 1 && pl == 1) && !isCroppedOut)) = true) :
    (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hKOk
  rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5⟩

private theorem parse_neConv_spat {hFull wFull sy sx hx vy : Nat} {inDims outDims : TensorDims} {edgePad : Bool}
    (hSpat : (inDims.h == hFull && inDims.w == wFull && outDims.h == hFull && outDims.w == wFull &&
      sy == 1 && sx == 1 && hx == 1 && vy == 1 && !edgePad) = true) :
    inDims.h = hFull ∧ inDims.w = wFull ∧ outDims.h = hFull ∧ outDims.w = wFull ∧
    sy = 1 ∧ sx = 1 ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
  rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem parse_beq4 {a b c d x y z w : Nat}
    (h : (a == x && b == y && c == z && d == w) = true) : a = x ∧ b = y ∧ c = z ∧ d = w := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

private theorem parse_iv_ok {lo hi hFull : Nat}
    (h : (decide (lo < hi) && decide (hi ≤ hFull)) = true) : lo < hi ∧ hi ≤ hFull := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

private theorem parse_binary_spat {hFull wFull inLo inHi outLo outHi : Nat} {xDims zDims outDims : TensorDims}
    (h : (xDims.h == hFull && xDims.w == wFull && zDims.h == hFull && zDims.w == wFull &&
      outDims.h == hFull && outDims.w == wFull && inLo == outLo && inHi == outHi) = true) :
    xDims.h = hFull ∧ xDims.w = wFull ∧ zDims.h = hFull ∧ zDims.w = wFull ∧
    outDims.h = hFull ∧ outDims.w = wFull ∧ inLo = outLo ∧ inHi = outHi := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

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

theorem strip2d_lookup2DStripLoc_mem {loc : Strip2DLiveLocMap} {v : ValueId}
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

private abbrev ResolvePost (hFull wFull inLo inHi inX0 inX1 x0 x1 : Nat) (isCroppedOut : Bool)
    (vEnv : DagEnv) (st : ProgState) (v : ValueId) (fullD : TensorDims)
    (hInH : fullD.h = hFull) (hInW : fullD.w = wFull) (hHi : inHi ≤ hFull)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (srcReg : MemRegion) (cLo cHi : Nat) : Prop :=
  let baseX := if isCroppedOut then x0 else inX0
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  baseX ≤ cLo ∧ cLo < cHi ∧ cHi ≤ baseX + tileW ∧ baseX + tileW ≤ wFull ∧
  (isCroppedOut = true → cLo = x0 ∧ cHi = x1) ∧
  ∃ (t : Tensor UInt16 fullD) (localT : Tensor UInt16 { fullD with h := inHi - inLo, w := tileW }),
    lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
    RegionMatches st srcReg { fullD with h := inHi - inLo, w := tileW } localT ∧
    (∀ (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (ox : Fin tileW),
      cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
      localT ch oy ox = t ch ⟨inLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hInH.symm ▸ hHi)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hInW.symm ▸ baseX_add_tileW_le isCroppedOut hTileBounds)⟩)

private theorem resolve2DStripInput_inMap_sound
    {hFull wFull inLo inHi inX0 inX1 x0 x1 : Nat} {isCroppedOut : Bool}
    {vEnv : DagEnv} {st : ProgState} {v : ValueId} {surf : ValidatedSurface}
    {surfD fullD : TensorDims} {srcReg : MemRegion} {cLo cHi : Nat} {e1 e2 : String}
    (hInH : fullD.h = hFull) (hInW : fullD.w = wFull) (hHi : inHi ≤ hFull)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hSurf : 0 < surfD.c ∧ surfD.h = hFull ∧ surfD.w = wFull ∧
      ∃ t : Tensor UInt16 surfD, lookupDagVal vEnv v = some ⟨surfD, t⟩ ∧
        st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf surfD t))
    (hRes : (let expDims : TensorDims := { fullD with h := inHi - inLo, w := if isCroppedOut then x1 - x0 else inX1 - inX0 }
      if isCroppedOut then do
        guardOk (decide ({ surfD with h := inHi - inLo, w := x1 - x0 } = expDims)) e1
        pure (input2DSurfRegion surf surfD inLo x0, x0, x1)
      else do
        guardOk (decide ({ surfD with h := inHi - inLo, w := inX1 - inX0 } = expDims)) e2
        pure (input2DSurfRegion surf surfD inLo inX0, inX0, inX1)) = .ok (srcReg, cLo, cHi)) :
    ResolvePost hFull wFull inLo inHi inX0 inX1 x0 x1 isCroppedOut vEnv st v fullD
      hInH hInW hHi hTileBounds srcReg cLo cHi := by
  rcases hSurf with ⟨_, hSH, hSW, t, htLookup, hRead⟩
  cases isCroppedOut with
  | true =>
    revert hRes; refine strip_eite_true_cps rfl (strip_eguard_cps fun hDEq hPure => ?_); cases hPure
    have hC : surfD.c = fullD.c := by have hEqD := of_decide_eq_true hDEq; injection hEqD
    have hD : surfD = fullD := tensorDims_eq_of_ch hC hSH hSW hInH hInW
    subst hD
    have hAdd : x0 + (x1 - x0) = x1 := tile_add_sub_eq (Nat.le_of_lt hTileBounds.2.1)
    have hX1Le : x1 ≤ wFull := Nat.le_trans hTileBounds.2.2.1 hTileBounds.2.2.2
    exact ⟨Nat.le_refl _, hTileBounds.2.1, hAdd.symm ▸ Nat.le_refl _, hAdd.symm ▸ hX1Le, fun _ => ⟨rfl, rfl⟩,
      t, sliceTensor2D surfD t inLo inHi x0 x1 (hSH.symm ▸ hHi) (hSW.symm ▸ hX1Le), htLookup,
      ⟨surfaceOf surfD t, hRead, fun ch oy ox =>
        strip2d_surfaceOf_getD_2dInputPort surf surfD t (hSH.symm ▸ hHi) (hSW.symm ▸ hX1Le) ch oy ox⟩,
      fun _ _ _ _ _ => rfl⟩
  | false =>
    revert hRes; refine strip_eite_false_cps rfl (strip_eguard_cps fun hDEq hPure => ?_); cases hPure
    have hC : surfD.c = fullD.c := by have hEqD := of_decide_eq_true hDEq; injection hEqD
    have hD : surfD = fullD := tensorDims_eq_of_ch hC hSH hSW hInH hInW
    subst hD
    have hLt : inX0 < inX1 := Nat.lt_of_le_of_lt hTileBounds.1 (Nat.lt_of_lt_of_le hTileBounds.2.1 hTileBounds.2.2.1)
    have hAdd : inX0 + (inX1 - inX0) = inX1 := tile_add_sub_eq (Nat.le_of_lt hLt)
    exact ⟨Nat.le_refl _, hLt, hAdd.symm ▸ Nat.le_refl _, hAdd.symm ▸ hTileBounds.2.2.2, (fun h => by cases h),
      t, sliceTensor2D surfD t inLo inHi inX0 inX1 (hSH.symm ▸ hHi) (hSW.symm ▸ hTileBounds.2.2.2), htLookup,
      ⟨surfaceOf surfD t, hRead, fun ch oy ox =>
        strip2d_surfaceOf_getD_2dInputPort surf surfD t (hSH.symm ▸ hHi) (hSW.symm ▸ hTileBounds.2.2.2) ch oy ox⟩,
      fun _ _ _ _ _ => rfl⟩

private theorem resolve2DStripInput_loc_sound
    {hFull wFull inLo inHi inX0 inX1 x0 x1 : Nat} {isCroppedOut : Bool}
    {vEnv : DagEnv} {st : ProgState} {v : ValueId} {fullD d : TensorDims}
    {reg srcReg : MemRegion} {vLo vHi cLo' cHi' cLo cHi : Nat} {e1 e2 e3 : String}
    (hInH : fullD.h = hFull) (hInW : fullD.w = wFull) (hHi : inHi ≤ hFull)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hLocEntry : ∃ (_hRLt : vLo < vHi) (hRHiLe : vHi ≤ hFull)
      (_hCLoGe : inX0 ≤ cLo') (_hCLoHi : cLo' < cHi') (_hCHiLe : cHi' ≤ inX1)
      (_hRegV : RegionValid reg d)
      (fullD' : TensorDims) (t : Tensor UInt16 fullD') (localT : Tensor UInt16 d) (baseX' : Nat)
      (hFH' : fullD'.h = hFull) (_hFW' : fullD'.w = wFull)
      (hDC' : d.c = fullD'.c) (hDH' : d.h = vHi - vLo)
      (hBaseEnd : baseX' + d.w ≤ fullD'.w),
      ((baseX' = inX0 ∧ d.w = inX1 - inX0) ∨ (baseX' = x0 ∧ d.w = x1 - x0 ∧ cLo' = x0 ∧ cHi' = x1)) ∧
      lookupDagVal vEnv v = some ⟨fullD', t⟩ ∧
      RegionMatches st reg d localT ∧
      (∀ (ch : Fin d.c) (oy : Fin d.h) (ox : Fin d.w),
        cLo' ≤ baseX' + ox.val → baseX' + ox.val < cHi' →
        localT ch oy ox =
          t ⟨ch.val, by have := ch.isLt; omega⟩ ⟨vLo + oy.val, by have := oy.isLt; omega⟩
            ⟨baseX' + ox.val, by have := ox.isLt; omega⟩))
    (hRes : (let expDims : TensorDims := { fullD with h := inHi - inLo, w := if isCroppedOut then x1 - x0 else inX1 - inX0 }
      if isCroppedOut then do
        guardOk (vLo == inLo && vHi == inHi && d.c == expDims.c && d.h == expDims.h &&
                 d.w == inX1 - inX0 && expDims.w == x1 - x0) e1
        guardOk (inX0 ≤ cLo' && cLo' ≤ x0 && x0 < x1 && x1 ≤ cHi' && cHi' ≤ inX1) e2
        pure (cropColRegion reg (x0 - inX0), x0, x1)
      else do
        guardOk (vLo == inLo && vHi == inHi && decide (d = expDims)) e3
        pure (reg, cLo', cHi')) = .ok (srcReg, cLo, cHi)) :
    ResolvePost hFull wFull inLo inHi inX0 inX1 x0 x1 isCroppedOut vEnv st v fullD
      hInH hInW hHi hTileBounds srcReg cLo cHi := by
  rcases hLocEntry with
    ⟨_, _, hCLoGe, hCLoHi, hCHiLe, _, fullD', t, localT, baseX', hFH', hFW', hDC', hDH', _, hBaseCase, htLookup, hRegM, hLocalEq⟩
  have hInX0LeX1 : inX0 ≤ inX1 := Nat.le_trans hTileBounds.1 (Nat.le_trans (Nat.le_of_lt hTileBounds.2.1) hTileBounds.2.2.1)
  cases isCroppedOut with
  | true =>
    revert hRes; refine strip_eite_true_cps rfl (strip_eguard_cps fun hMeta => strip_eguard_cps fun hCols hPure => ?_)
    cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta hCols
    rcases hMeta with ⟨⟨⟨⟨⟨hLoEq, hHiEq⟩, hDC⟩, _⟩, hDW⟩, _⟩
    subst vLo; subst vHi
    rcases hCols with ⟨⟨⟨⟨_, hCLoLeX0⟩, _⟩, hX1LeCHi⟩, _⟩
    have hFD : fullD' = fullD := tensorDims_eq_of_ch (hDC'.symm.trans hDC) hFH' hFW' hInH hInW
    subst hFD
    have hBaseXEq : baseX' = inX0 := by
      rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
      · exact hb
      · exact hb.trans (eq_of_sub_eq_of_le hTileBounds.1 (Nat.le_of_lt hTileBounds.2.1) hTileBounds.2.2.1 (hDW.symm.trans hdw)).symm
    subst baseX'
    have hDEq : d = { fullD' with h := inHi - inLo, w := inX1 - inX0 } := by
      cases d; simp only [TensorDims.mk.injEq] at hDC' hDH' hDW ⊢; exact ⟨hDC', hDH', hDW⟩
    subst d
    have hOffAdd : (x0 - inX0) + (x1 - x0) ≤ inX1 - inX0 := by
      rw [sub_add_sub_cancel hTileBounds.1 (Nat.le_of_lt hTileBounds.2.1)]
      exact Nat.sub_le_sub_right hTileBounds.2.2.1 inX0
    have hAdd : x0 + (x1 - x0) = x1 := tile_add_sub_eq (Nat.le_of_lt hTileBounds.2.1)
    let croppedT : Tensor UInt16 { fullD' with h := inHi - inLo, w := x1 - x0 } :=
      fun ch oy ox => localT ch oy ⟨(x0 - inX0) + ox.val, add_lt_of_lt_add_le ox.isLt hOffAdd⟩
    refine ⟨Nat.le_refl _, hTileBounds.2.1, hAdd.symm ▸ Nat.le_refl _,
      hAdd.symm ▸ Nat.le_trans hTileBounds.2.2.1 hTileBounds.2.2.2, fun _ => ⟨rfl, rfl⟩,
      t, croppedT, htLookup,
      strip2d_cropColRegion_matches (colOff := x0 - inX0) (outW := x1 - x0) hOffAdd hRegM,
      fun ch oy ox _ _ => ?_⟩
    have hXEq : inX0 + (x0 - inX0 + ox.val) = x0 + ox.val := by
      rw [← Nat.add_assoc, tile_add_sub_eq hTileBounds.1]
    have hEq1 := hLocalEq ch oy ⟨(x0 - inX0) + ox.val, add_lt_of_lt_add_le ox.isLt hOffAdd⟩
      (hXEq.symm ▸ Nat.le_trans hCLoLeX0 (Nat.le_add_right x0 ox.val))
      (hXEq.symm ▸ add_lt_of_lt_sub_le ox.isLt hX1LeCHi)
    exact hEq1.trans (congrArg (t ch _) (Fin.ext hXEq))
  | false =>
    revert hRes; refine strip_eite_false_cps rfl (strip_eguard_cps fun hMeta hPure => ?_)
    cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta
    rcases hMeta with ⟨⟨hLoEq, hHiEq⟩, rfl⟩
    subst hLoEq; subst hHiEq
    have hFD : fullD' = fullD := tensorDims_eq_of_ch hDC'.symm hFH' hFW' hInH hInW
    subst hFD
    have hBaseXEq : baseX' = inX0 := by
      rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
      · exact hb
      · exact hb.trans (eq_of_sub_eq_of_le hTileBounds.1 (Nat.le_of_lt hTileBounds.2.1) hTileBounds.2.2.1 hdw).symm
    subst baseX'
    have hAdd : inX0 + (inX1 - inX0) = inX1 := tile_add_sub_eq hInX0LeX1
    exact ⟨hCLoGe, hCLoHi, hAdd.symm ▸ hCHiLe, hAdd.symm ▸ hTileBounds.2.2.2, (fun hc => by cases hc),
      t, localT, htLookup, hRegM, fun ch oy ox h1 h2 => hLocalEq ch oy ox h1 h2⟩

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
    ResolvePost hFull wFull inLo inHi inX0 inX1 x0 x1 isCroppedOut vEnv st v fullD
      hInH hInW hHi hTileBounds srcReg cLo cHi := by
  unfold resolve2DStripInput at hRes
  cases hIn : lookup2DStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, surfD⟩
    rw [hIn] at hRes
    exact resolve2DStripInput_inMap_sound hInH hInW hHi hTileBounds
      (hInv.2.1 v surf surfD (lookup2DStripInput_mem hIn)) hRes
  | none =>
    rw [hIn] at hRes
    apply strip_ebind_some hRes; clear hRes; rintro ⟨reg, d, vLo, vHi, cLo', cHi'⟩ hLoc hRes
    exact resolve2DStripInput_loc_sound hInH hInW hHi hTileBounds
      (hInv.2.2 v reg d vLo vHi cLo' cHi' (strip2d_lookup2DStripLoc_mem hLoc)) hRes

private theorem bget_2d_subrect {d outD : TensorDims} {hFull wFull rLo rHi baseX tileW : Nat}
    (hDH : d.h = hFull) (hDW : d.w = wFull) (hOH : outD.h = hFull) (hOW : outD.w = wFull)
    (hRHi : rHi ≤ hFull) (hBEnd : baseX + tileW ≤ wFull)
    (hB : BcastValid d outD)
    (hBTile : BcastValid { d with h := rHi - rLo, w := tileW } { outD with h := rHi - rLo, w := tileW })
    (t : Tensor UInt16 d) (localT : Tensor UInt16 { d with h := rHi - rLo, w := tileW })
    {cLo cHi : Nat}
    (hLocalEq : ∀ (ch : Fin d.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW),
      cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
      localT ch oy ox = t ch ⟨rLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hDH.symm ▸ hRHi)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hDW.symm ▸ hBEnd)⟩)
    (ch : Fin outD.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW)
    (hXLo : cLo ≤ baseX + ox.val) (hXHi : baseX + ox.val < cHi) :
    localT.bget hBTile ch oy ox =
      t.bget hB ch ⟨rLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hOH.symm ▸ hRHi)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hOW.symm ▸ hBEnd)⟩ := by
  unfold Tensor.bget; dsimp only
  have hY : rLo + oy.val < d.h := add_lt_of_lt_sub_le oy.isLt (hDH.symm ▸ hRHi)
  have hX : baseX + ox.val < d.w := add_lt_of_lt_add_le ox.isLt (hDW.symm ▸ hBEnd)
  have hL1 : (⟨Machine.bcastIdx (rHi - rLo) oy.val, by
      unfold Machine.bcastIdx; split; exact hBTile.2.1; exact oy.isLt⟩ : Fin (rHi - rLo)) = oy :=
    Fin.ext (bcastIdx_eq_self oy.isLt)
  have hL2 : (⟨Machine.bcastIdx tileW ox.val, by
      unfold Machine.bcastIdx; split; exact hBTile.2.2.1; exact ox.isLt⟩ : Fin tileW) = ox :=
    Fin.ext (bcastIdx_eq_self ox.isLt)
  have hG1 : (⟨Machine.bcastIdx d.h (rLo + oy.val), by
      unfold Machine.bcastIdx; split; exact hB.2.1; exact hY⟩ : Fin d.h) = ⟨rLo + oy.val, hY⟩ :=
    Fin.ext (bcastIdx_eq_self hY)
  have hG2 : (⟨Machine.bcastIdx d.w (baseX + ox.val), by
      unfold Machine.bcastIdx; split; exact hB.2.2.1; exact hX⟩ : Fin d.w) = ⟨baseX + ox.val, hX⟩ :=
    Fin.ext (bcastIdx_eq_self hX)
  rw [hL1, hL2, hG1, hG2]
  exact hLocalEq _ oy ox hXLo hXHi

private theorem bcastValid_2d_tile {d outD : TensorDims} {h' w' : Nat}
    (hh : 0 < h') (hw : 0 < w') (hB : BcastValid d outD) :
    BcastValid { d with h := h', w := w' } { outD with h := h', w := w' } :=
  ⟨hB.1, hh, hw, hB.2.2.2.1, Or.inr rfl, Or.inr rfl⟩

private theorem conv2d_col_ranges {wFull baseX tileW x0 x1 cLo' cHi' kh kw pt pl : Nat} {isCroppedOut : Bool}
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false))
    (hCLo'Ge : baseX ≤ cLo') (hCLo'Hi : cLo' < cHi') (hCHi'Le : cHi' ≤ baseX + tileW)
    (hCropCols : isCroppedOut = true → cLo' = x0 ∧ cHi' = x1)
    (h3Cols : kh = 3 →
      (if cLo' == 0 then 0 else cLo' + 1) < (if cHi' == wFull then wFull else cHi' - 1) ∧
      (if cHi' == wFull then wFull else cHi' - 1) ≤ wFull) :
    baseX ≤ (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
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
    refine ⟨?_, h3.1, ?_, fun hc => by rw [hCropF] at hc; cases hc⟩
    · cases h0 : (cLo' == 0)
      · exact Nat.le_trans hCLo'Ge (Nat.le_succ cLo')
      · rw [beq_iff_eq.mp h0] at hCLo'Ge; exact hCLo'Ge
    · cases hw : (cHi' == wFull)
      · exact Nat.le_trans (Nat.sub_le cHi' 1) hCHi'Le
      · rw [beq_iff_eq.mp hw] at hCHi'Le; exact hCHi'Le

private abbrev NodeTaskPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi : Nat) (isCroppedOut : Bool)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (vEnv : DagEnv) (nd : DagAneNode) (task : DecodedTask) (st : ProgState)
    (dst : MemRegion) (stages : List L2Range) (cLo cHi : Nat) : Prop :=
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
      localOut ch oy ox = outT ch ⟨outLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hOutH.symm ▸ hOutHiLe)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hOutW.symm ▸ baseX_add_tileW_le isCroppedOut hTileBounds)⟩) ∧
    OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo, w := tileW } st st' ∧
    (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo, w := tileW } liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)

private theorem nodeTask_unary_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {dims : TensorDims} {op : DagNodeOp}
    {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : (DagAneNode.unary inId outId dims op).Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.unary inId outId dims op) task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    NodeTaskPost hwx info out0 hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi isCroppedOut hTileBounds
      vEnv (.unary inId outId dims op) task st dst stages cLo cHi := by
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  have hTileWPos : 0 < tileW := tileW_pos_of_bounds isCroppedOut hTileBounds
  unfold validate2DStripNodeTask at hBody; revert hBody
  refine strip_eguard_cps fun hOutIv => strip_eguard_cps fun _ => strip_eguard_cps fun hSpat =>
    strip_ebind_cps fun ⟨srcReg, cLo', cHi'⟩ hResIn =>
    strip_ebind_cps fun ⟨dst', stages'⟩ hOpOk hPure => ?_
  cases hPure
  rcases parse_iv_ok hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  rcases parse_beq4 hSpat with ⟨hDimH, hDimW, hInLoEq, hInHiEq⟩
  subst inLo; subst inHi
  rcases hNdV with ⟨hc0, _, _, _, _, hOpV⟩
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
    | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM hOpOk
    | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM hOpOk
    | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB hTilePos hInv.1 hSrcM hOpOk
    | neAct _ =>
      dsimp only [validate2DStripUnaryOp] at hOpOk
      exact validateDagNeActTask_sound hNodupB hTilePos hOpV hInv.1 hSrcM
        (fun hCV => by rw [ite_eq_left hCV] at hOpOk; exact hOpOk)
        (fun hCV => by rw [ite_eq_right (by rw [hCV]; exact Bool.false_ne_true)] at hOpOk; exact hOpOk)
        (fun _ _ _ _ hE hK => by rw [hE] at hK; exact hK)
        (fun _ _ _ _ _ _ _ hE hK => by rw [hE] at hK; exact hK)
        (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
  rcases hRun with ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  exact ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hDimH, hDimW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
    hEval, hStep, hDstV, hOuts', hDstM,
    fun ch oy ox h1 h2 => congrArg (evalDagUnaryOp op) (hLocalSrcEq ch oy ox h1 h2), hOutPres, hFrame⟩

private theorem unpack_binary_tail {info : HwxInfo} {out0 : ValidatedSurface}
    {task : DecodedTask} {binOp : PeBinOp} {rev : Bool}
    {xTile zTile outTile : TensorDims} {xReg zReg dst : MemRegion} {stages : List L2Range}
    {taskId cLo1 cHi1 cLo2 cHi2 cLo cHi : Nat} {e1 e2 e3 : String}
    (hB : (do
      guardOk (classifyTask task == TaskKind.peOp) e1
      let peComW ← Machine.reg task.writes regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonTwoSrcValue) e2
      let (dst', stages') ← validateDagTwoSrc info out0 task.writes binOp rev xTile zTile outTile xReg zReg taskId
      pure (dst', stages', max cLo1 cLo2, min cHi1 cHi2)) = .ok (dst, stages, cLo, cHi)) :
    (do
      guardOk (classifyTask task == TaskKind.peOp) e3
      let peComW ← Machine.reg task.writes regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonTwoSrcValue) e3
      validateDagTwoSrc info out0 task.writes binOp rev xTile zTile outTile xReg zReg taskId) = .ok (dst, stages) ∧
    cLo = max cLo1 cLo2 ∧ cHi = min cHi1 cHi2 := by
  revert hB
  refine strip_eguard_cps fun h1 => strip_ebind_cps fun w h2 =>
    strip_ebind_cps fun m h3 => strip_eguard_cps fun h4 =>
    strip_ebind_cps fun ⟨d', s'⟩ h5 hPure => ?_
  cases hPure
  exact ⟨by simp only [guardOk, h1, h2, h3, h4, bind, Except.bind, ↓reduceIte]; exact h5, rfl, rfl⟩

private theorem nodeTask_binary_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {xId zId outId : ValueId} {xDims zDims outDims : TensorDims} {binOp : PeBinOp} {rev : Bool}
    {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : (DagAneNode.binary xId zId outId xDims zDims outDims binOp rev).Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.binary xId zId outId xDims zDims outDims binOp rev) task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    NodeTaskPost hwx info out0 hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi isCroppedOut hTileBounds
      vEnv (.binary xId zId outId xDims zDims outDims binOp rev) task st dst stages cLo cHi := by
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  have hTileWPos : 0 < tileW := tileW_pos_of_bounds isCroppedOut hTileBounds
  unfold validate2DStripNodeTask at hBody; revert hBody
  refine strip_eguard_cps fun hOutIv => strip_eguard_cps fun _ => strip_eguard_cps fun hSpat =>
    strip_ebind_cps fun ⟨xReg, cLo1, cHi1⟩ hResX =>
    strip_ebind_cps fun ⟨zReg, cLo2, cHi2⟩ hResZ =>
    strip_eguard_cps fun hColOk hTail => ?_
  rcases parse_iv_ok hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  rcases parse_binary_spat hSpat with ⟨hxH, hxW, hzH, hzW, hoH, hoW, hInLoEq, hInHiEq⟩
  subst inLo; subst inHi
  rcases hNdV with ⟨hc0, _, _, _, _, _, houtEq, hbx, hbz⟩
  have hColLt : max cLo1 cLo2 < min cHi1 cHi2 := (parse_iv_ok hColOk).1
  rcases unpack_binary_tail (e3 := "") hTail with ⟨hBinOk, rfl, rfl⟩
  rcases resolve2DStripInput_sound hInv hxH hxW hOutHiLe hTileBounds hResX with
    ⟨hCLo1Ge, _, hCHi1Le, hBaseEnd, hCrop1, tx, localX, htxLookup, hxM, hLocalXEq⟩
  rcases resolve2DStripInput_sound hInv hzH hzW hOutHiLe hTileBounds hResZ with
    ⟨_, _, _, _, hCrop2, tz, localZ, htzLookup, hzM, hLocalZEq⟩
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
    Nat.le_trans hCLo1Ge (Nat.le_max_left _ _), hColLt, Nat.le_trans (Nat.min_le_left _ _) hCHi1Le,
    fun hc => by rcases hCrop1 hc with ⟨rfl, rfl⟩; rcases hCrop2 hc with ⟨rfl, rfl⟩; exact ⟨Nat.max_self _, Nat.min_self _⟩,
    hEval, hStep, hDstV, hOuts', hDstM, fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
  dsimp only [localOut, outT]
  have hX1 := bget_2d_subrect hxH hxW hoH hoW hOutHiLe hBaseEnd hbx hbxT tx localX hLocalXEq ch oy ox
    (Nat.le_trans (Nat.le_max_left _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_left _ _))
  have hZ1 := bget_2d_subrect hzH hzW hoH hoW hOutHiLe hBaseEnd hbz hbzT tz localZ hLocalZEq ch oy ox
    (Nat.le_trans (Nat.le_max_right _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_right _ _))
  rw [hX1, hZ1]; rfl

private theorem unpack_conv_col_tail {wFull cLo' cHi' cLo cHi : Nat} {is3x3 : Bool}
    {dst' dst : MemRegion} {stages' stages : List L2Range} {msg : String}
    (hB : (if is3x3 then do
        let nextCLo := if cLo' == 0 then 0 else cLo' + 1
        let nextCHi := if cHi' == wFull then wFull else cHi' - 1
        guardOk (nextCLo < nextCHi && nextCHi ≤ wFull) msg
        pure (dst', stages', nextCLo, nextCHi)
      else pure (dst', stages', cLo', cHi')) = .ok (dst, stages, cLo, cHi)) :
    dst' = dst ∧ stages' = stages ∧
    cLo = (if is3x3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
    cHi = (if is3x3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
    (is3x3 = true →
      (if cLo' == 0 then 0 else cLo' + 1) < (if cHi' == wFull then wFull else cHi' - 1) ∧
      (if cHi' == wFull then wFull else cHi' - 1) ≤ wFull) := by
  cases is3x3 with
  | false =>
    cases hB; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
  | true =>
    revert hB; refine strip_eite_true_cps rfl (strip_eguard_cps fun hNextOk hPure => ?_)
    cases hPure; exact ⟨rfl, rfl, rfl, rfl, fun _ => parse_iv_ok hNextOk⟩

private theorem unpack_neConv_task
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {isDw : Bool} {weights : Array UInt16}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {hx vy : Nat} {edgePad : Bool}
    {task : DecodedTask} {loc : Strip2DLiveLocMap}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad)
      task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    outLo < outHi ∧ outHi ≤ hFull ∧ inHi ≤ hFull ∧
    inDims.h = hFull ∧ inDims.w = wFull ∧ outDims.h = hFull ∧ outDims.w = wFull ∧
    sy = 1 ∧ sx = 1 ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false ∧
    ∃ srcReg cLo' cHi',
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
      (kh = 3 →
        (if cLo' == 0 then 0 else cLo' + 1) < (if cHi' == wFull then wFull else cHi' - 1) ∧
        (if cHi' == wFull then wFull else cHi' - 1) ≤ wFull) := by
  unfold validate2DStripNodeTask at hBody; revert hBody
  refine strip_eguard_cps fun hOutIv => strip_eguard_cps fun hInIv => strip_eguard_cps fun hSpat =>
    strip_eguard_cps fun hKOk => strip_eguard_cps fun hHaloOk =>
    strip_ebind_cps fun ⟨srcReg, cLo', cHi'⟩ hResIn =>
    strip_eguard_cps fun hClsB =>
    strip_ebind_cps fun ⟨d', s'⟩ hConv hTail => ?_
  rcases parse_iv_ok hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  rcases parse_iv_ok hInIv with ⟨_, hInHiLe⟩
  rcases parse_neConv_spat hSpat with ⟨hInH, hInW, hOutH, hOutW, hSy, hSx, hHx, hVy, hEp⟩
  have hKernel := parse_conv_kernel hKOk
  have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
  rcases unpack_conv_col_tail hTail with ⟨rfl, rfl, hCLoEq, hCHiEq, h3C⟩
  rw [hIs3Eq] at hHaloOk hConv hCLoEq hCHiEq h3C
  exact ⟨hOutLoHi, hOutHiLe, hInHiLe, hInH, hInW, hOutH, hOutW, hSy, hSx, hHx, hVy, hEp,
    srcReg, cLo', cHi', hKernel, of_decide_eq_true hHaloOk, hResIn, classifyTask_eq_neConv hClsB,
    hConv, hCLoEq, hCHiEq, fun h3 => h3C (beq_iff_eq.mpr h3)⟩

private theorem neConv_local_pixel_eq {inDims outDims : TensorDims}
    {hFull wFull baseX tileW outLo outHi inLo inHi cLo' cHi' kh kw pt pl : Nat}
    {isDw : Bool} {weights : Array UInt16} {effBias? : Option (Array UInt16)} {act : ConvActDesc}
    (t : Tensor UInt16 inDims) (localSrc : Tensor UInt16 { inDims with h := inHi - inLo, w := tileW })
    (hInH : inDims.h = hFull) (hInW : inDims.w = wFull)
    (hOutLoHi : outLo < outHi) (hOutHiLe : outHi ≤ hFull) (hInHiLe : inHi ≤ hFull)
    (hColBounds : baseX ≤ cLo' ∧ cLo' < cHi' ∧ cHi' ≤ baseX + tileW ∧ baseX + tileW ≤ wFull)
    (hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hLocalSrcEq : ∀ (ch : Fin inDims.c) (oy : Fin (inHi - inLo)) (ox : Fin tileW),
      cLo' ≤ baseX + ox.val → baseX + ox.val < cHi' →
      localSrc ch oy ox = t ch ⟨inLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hInH.symm ▸ hInHiLe)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hInW.symm ▸ hColBounds.2.2.2)⟩)
    (ch : Fin outDims.c) (oy : Fin (outHi - outLo)) (ox : Fin tileW)
    (hXLo : (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ≤ baseX + ox.val)
    (hXHi : baseX + ox.val < (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi')) :
    let cinW := if isDw then 1 else inDims.c
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let readLocal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inHi - inLo ∧ x < tileW then localSrc ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (kh * kw) + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    act.eval (evalNeConvPixel (inHi - inLo) tileW cinW kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw
        readLocal weightAt biasAt ch.val oy.val ox.val) =
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
        readGlobal weightAt biasAt ch.val (outLo + oy.val) (baseX + ox.val)) := by
  intro cinW readGlobal readLocal weightAt biasAt
  have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
  let localSrc' : Tensor UInt16 { inDims with h := inHi - inLo, w := baseX + tileW - baseX } :=
    hTileSub.symm ▸ localSrc
  have hEqConv := strip2d_neConv_eval_eq (inX0 := baseX) (inX1 := baseX + tileW)
    (cLo := cLo') (cHi := cHi') (cinW := cinW) (isDw := isDw) t localSrc'
    (weightAt := weightAt) (biasAt := biasAt)
    hInH hInW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
    hColBounds hKernelPlain hHalo
    (fun c ly lx h1 h2 => by
      have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
          (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
          (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
      dsimp only [localSrc']; rw [hCast hTileSub.symm localSrc lx]
      exact hLocalSrcEq c ly ⟨lx.val, Nat.lt_of_lt_of_eq lx.isLt hTileSub⟩ h1 h2)
    ch.val oy.val ox.val oy.isLt (hTileSub.symm ▸ ox.isLt) ⟨hXLo, hXHi⟩
  apply congrArg act.eval
  have hReadEq : (fun ch' y' x' =>
        if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < baseX + tileW - baseX then
          localSrc' ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
        else 0x0000) = readLocal := by
    funext ch' y' x'
    have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
        (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }),
        (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w2 then
          (hw ▸ lt) ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
        else 0x0000) =
        (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w1 then
          lt ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
        else 0x0000) := fun hw _ => by subst hw; rfl
    exact hCast hTileSub.symm localSrc
  rw [hReadEq, hTileSub] at hEqConv
  exact hEqConv

private theorem nodeTask_neConv_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {isDw : Bool} {weights : Array UInt16}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {hx vy : Nat} {edgePad : Bool}
    {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad).Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad)
      task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    NodeTaskPost hwx info out0 hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi isCroppedOut hTileBounds
      vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad)
      task st dst stages cLo cHi := by
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  have hTileWPos : 0 < tileW := tileW_pos_of_bounds isCroppedOut hTileBounds
  rcases unpack_neConv_task hBody with
    ⟨hOutLoHi, hOutHiLe, hInHiLe, hInH, hInW, hOutH, hOutW, rfl, rfl, rfl, rfl, rfl,
     srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
  rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
  simp only [Nat.mul_one] at hEffSome
  cases hEff : effectiveConvBias? outDims.c bias? act with
  | none => rw [hEff] at hEffSome; cases hEffSome
  | some effBias? =>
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
  have hColRanges := conv2d_col_ranges hKernel hCLo'Ge hCLo'Hi hCHi'Le hCropCols h3Cols
  refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
    hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
    hEval, ?_, hDstV, hOuts', hDstM', fun ch oy ox hXLo hXHi =>
      neConv_local_pixel_eq t localSrc hInH hInW hOutLoHi hOutHiLe hInHiLe
        ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo hLocalSrcEq ch oy ox hXLo hXHi,
    hOutPres, hFrame⟩
  unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep

private theorem unpack_neConvQuant_task
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw pt pl : Nat} {qWeights : QuantConvWeights}
    {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {task : DecodedTask} {loc : Strip2DLiveLocMap}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act)
      task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    outLo < outHi ∧ outHi ≤ hFull ∧ inHi ≤ hFull ∧
    inDims.h = hFull ∧ inDims.w = wFull ∧ outDims.h = hFull ∧ outDims.w = wFull ∧
    ∃ srcReg cLo' cHi',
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
      (kh = 3 →
        (if cLo' == 0 then 0 else cLo' + 1) < (if cHi' == wFull then wFull else cHi' - 1) ∧
        (if cHi' == wFull then wFull else cHi' - 1) ≤ wFull) := by
  unfold validate2DStripNodeTask at hBody; revert hBody
  refine strip_eguard_cps fun hOutIv => strip_eguard_cps fun hInIv => strip_eguard_cps fun hSpat =>
    strip_eguard_cps fun hKOk => strip_eguard_cps fun hHaloOk =>
    strip_ebind_cps fun ⟨srcReg, cLo', cHi'⟩ hResIn =>
    strip_eguard_cps fun hClsB =>
    strip_ebind_cps fun ⟨d', s'⟩ hConv hTail => ?_
  rcases parse_iv_ok hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  rcases parse_iv_ok hInIv with ⟨_, hInHiLe⟩
  rcases parse_beq4 hSpat with ⟨hInH, hInW, hOutH, hOutW⟩
  have hKernel := parse_conv_kernel hKOk
  have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
  rcases unpack_conv_col_tail hTail with ⟨rfl, rfl, hCLoEq, hCHiEq, h3C⟩
  rw [hIs3Eq] at hHaloOk hConv hCLoEq hCHiEq h3C
  exact ⟨hOutLoHi, hOutHiLe, hInHiLe, hInH, hInW, hOutH, hOutW,
    srcReg, cLo', cHi', hKernel, of_decide_eq_true hHaloOk, hResIn, classifyTask_eq_neConv hClsB,
    hConv, hCLoEq, hCHiEq, fun h3 => h3C (beq_iff_eq.mpr h3)⟩

private theorem neConvQuant_local_eval {inDims outDims : TensorDims}
    {hFull wFull baseX tileW outLo outHi inLo inHi cLo' cHi' kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    (t : Tensor UInt16 inDims) (outT : Tensor UInt16 outDims)
    (localSrc : Tensor UInt16 { inDims with h := inHi - inLo, w := tileW })
    (hInH : inDims.h = hFull) (hInW : inDims.w = wFull) (hOutH : outDims.h = hFull) (hOutW : outDims.w = wFull)
    (hOutLoHi : outLo < outHi) (hOutHiLe : outHi ≤ hFull) (hInHiLe : inHi ≤ hFull)
    (hColBounds : baseX ≤ cLo' ∧ cLo' < cHi' ∧ cHi' ≤ baseX + tileW ∧ baseX + tileW ≤ wFull)
    (hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hLocalSrcEq : ∀ (ch : Fin inDims.c) (oy : Fin (inHi - inLo)) (ox : Fin tileW),
      cLo' ≤ baseX + ox.val → baseX + ox.val < cHi' →
      localSrc ch oy ox = t ch ⟨inLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hInH.symm ▸ hInHiLe)⟩
        ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hInW.symm ▸ hColBounds.2.2.2)⟩)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT) :
    ∃ localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW },
      evalNeConvQuantTensor { inDims with h := inHi - inLo, w := tileW }
        { outDims with h := outHi - outLo, w := tileW }
        kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act localSrc = some localOut ∧
      ∀ (ch : Fin outDims.c) (oy : Fin (outHi - outLo)) (ox : Fin tileW),
        (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ≤ baseX + ox.val →
        baseX + ox.val < (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') →
        localOut ch oy ox = outT ch ⟨outLo + oy.val, add_lt_of_lt_sub_le oy.isLt (hOutH.symm ▸ hOutHiLe)⟩
          ⟨baseX + ox.val, add_lt_of_lt_add_le ox.isLt (hOutW.symm ▸ hColBounds.2.2.2)⟩ := by
  have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
  rcases strip2d_evalNeConvQuantTensor_2d_eq (inX0 := baseX) (inX1 := baseX + tileW) (cLo := cLo') (cHi := cHi')
      (hTileSub.symm ▸ localSrc) hInH hInW hOutH hOutW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
      hColBounds hKernelPlain hHalo
      (fun c ly lx h1 h2 => by
        have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
            (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
            (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
        rw [hCast hTileSub.symm localSrc lx]
        exact hLocalSrcEq c ly ⟨lx.val, Nat.lt_of_lt_of_eq lx.isLt hTileSub⟩ h1 h2) hEvalQ with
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
  refine ⟨hTileSub ▸ localOutRaw, hCastEval hTileSub.symm localSrc localOutRaw hEvalLocalRaw, fun ch oy ox hXLo hXHi => ?_⟩
  have hCastOut : ∀ {w1 w2 : Nat} (hw : w1 = w2)
      (lo : Tensor UInt16 { outDims with h := outHi - outLo, w := w1 }) (ox' : Fin w2),
      (hw ▸ lo) ch oy ox' = lo ch oy ⟨ox'.val, hw.symm ▸ ox'.isLt⟩ := fun hw _ _ => by subst hw; rfl
  rw [hCastOut hTileSub localOutRaw ox]
  exact hLocalOutRawEq ch oy ⟨ox.val, hTileSub.symm ▸ ox.isLt⟩ hXLo hXHi

private theorem nodeTask_neConvQuant_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw pt pl : Nat} {qWeights : QuantConvWeights}
    {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act)
      task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    NodeTaskPost hwx info out0 hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi isCroppedOut hTileBounds
      vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act)
      task st dst stages cLo cHi := by
  let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
  have hTileWPos : 0 < tileW := tileW_pos_of_bounds isCroppedOut hTileBounds
  rcases unpack_neConvQuant_task hBody with
    ⟨hOutLoHi, hOutHiLe, hInHiLe, hInH, hInW, hOutH, hOutW,
     srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
  rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
  rcases resolve2DStripInput_sound hInv hInH hInW hInHiLe hTileBounds hResIn with
    ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
  rcases evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
    (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t with ⟨outT, hEvalQ⟩
  have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
      some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
    dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
  have hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
    hKernel.elim Or.inl fun ⟨h1, h2, h3, h4, _⟩ => Or.inr ⟨h1, h2, h3, h4⟩
  rcases neConvQuant_local_eval t outT localSrc hInH hInW hOutH hOutW hOutLoHi hOutHiLe hInHiLe
      ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo hLocalSrcEq hEvalQ with
    ⟨localOut, hEvalLocal, hLocalOutEq⟩
  rcases validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo, w := tileW })
      (outDims := { outDims with h := outHi - outLo, w := tileW })
      ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩ hActV hEvalLocal hInv.1 hSrcM hConv with
    ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
  have hColRanges := conv2d_col_ranges hKernel hCLo'Ge hCLo'Hi hCHi'Le hCropCols h3Cols
  refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
    hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
    hEval, ?_, hDstV, hOuts', hDstM, hLocalOutEq, hOutPres, hFrame⟩
  unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep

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
    NodeTaskPost hwx info out0 hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi isCroppedOut hTileBounds
      vEnv nd task st dst stages cLo cHi := by
  match nd, hNdV, hBody with
  | .unary .., hNdV, hBody => exact nodeTask_unary_sound hTileBounds hNodupB hNdV hInv hBody
  | .binary .., hNdV, hBody => exact nodeTask_binary_sound hTileBounds hNodupB hNdV hInv hBody
  | .neConv .., hNdV, hBody => exact nodeTask_neConv_sound hTileBounds hNodupB hNdV hInv hBody
  | .neConvQuant .., hNdV, hBody => exact nodeTask_neConvQuant_sound hTileBounds hNodupB hNdV hInv hBody
  | .pePool .., _, hBody | .nePool .., _, hBody | .cSlice .., _, hBody | .cConcat .., _, hBody
  | .peReduce .., _, hBody | .neChannelReduce .., _, hBody | .reshape .., _, hBody
  | .transpose .., _, hBody | .matmulTr .., _, hBody | .neMatmul .., _, hBody
  | .matmulJoin .., _, hBody | .constAnchor .., _, hBody | .slice4D .., _, hBody | .hwConcat .., _, hBody =>
    dsimp only [validate2DStripNodeTask] at hBody
    exact False.elim (strip_ebind_guard2 hBody fun _ _ h => by cases h)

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
    rcases strip2d_output2DSurfRegion_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le hX01 hX1Le hX0Mod hXEdge
      r.isLt col.isLt hOutside with ⟨hCoord, hRow⟩
    unfold elem
    rw [hOutPres.2.2 y y' hyEq hy'Eq (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val) hCoord hRow]
    exact hPrev ch r col hCond

private theorem unpack_strip2d_gate {out0 : ValidatedSurface} {fullOutDims dstD : TensorDims}
    {dst : MemRegion} {stages : List L2Range} {loc loc' : Strip2DLiveLocMap}
    {ndOutId : ValueId} {lastUse : ValueId → Nat}
    {y0 y1 x0 x1 outLo outHi cLo cHi taskId localIdx : Nat} {isOut : Bool}
    {e1 e2 e3 e4 : String}
    (hTail : (do
      if isOut then
        guardOk (outLo == y0 && outHi == y1 && cLo == x0 && cHi == x1) e1
        guardOk (decide (dstD = { fullOutDims with h := y1 - y0, w := x1 - x0 })) e2
        guardOk (decide (dst = output2DSurfRegion out0 fullOutDims y0 x0)) e3
      else
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) e4
      let liveLoc := strip2DLocToLiveLoc loc
      checkDisjointAll dst dstD taskId liveLoc
      checkStageDisjointAll stages taskId liveLoc
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Nat × Nat × Nat × Nat) => lastUse e.1 > localIdx
      pure ((ndOutId, dst, dstD, outLo, outHi, cLo, cHi) :: pruned)) = .ok loc') :
    (if isOut then
        outLo = y0 ∧ outHi = y1 ∧ cLo = x0 ∧ cHi = x1 ∧
        dstD = { fullOutDims with h := y1 - y0, w := x1 - x0 } ∧
        dst = output2DSurfRegion out0 fullOutDims y0 x0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
    checkDisjointAll dst dstD taskId (strip2DLocToLiveLoc loc) = .ok () ∧
    checkStageDisjointAll stages taskId (strip2DLocToLiveLoc loc) = .ok () ∧
    loc' = (ndOutId, dst, dstD, outLo, outHi, cLo, cHi) ::
      loc.filter fun (e : ValueId × MemRegion × TensorDims × Nat × Nat × Nat × Nat) => lastUse e.1 > localIdx := by
  cases isOut with
  | true =>
    revert hTail
    refine strip_eite_true_cps rfl (strip_eguard_cps fun hBand => strip_eguard_cps fun hDimsB =>
      strip_eguard_cps fun hRegB => strip_ebind_cps fun _ hD => strip_ebind_cps fun _ hS hPure => ?_)
    cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq] at hBand
    rcases hBand with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3, h4, of_decide_eq_true hDimsB, of_decide_eq_true hRegB⟩, hD, hS, rfl⟩
  | false =>
    revert hTail
    refine strip_eite_false_cps rfl (strip_eguard_cps fun hNotOut =>
      strip_ebind_cps fun _ hD => strip_ebind_cps fun _ hS hPure => ?_)
    cases hPure
    exact ⟨(fun a sp hEq => by rw [hEq] at hNotOut; cases hNotOut), hD, hS, rfl⟩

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
  unfold validate2DStripStep at hVal; revert hVal
  refine strip_eguard_cps fun hNodupB => strip_ebind_cps fun ⟨dst, stages, cLo, cHi⟩ hBody hTail => ?_
  rcases unpack_strip2d_gate hTail with ⟨hOutGate, hDisjAll, hStageAll, rfl⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  rcases validate2DStripNodeTask_sound hTileBounds hNodupB hNdV hInv hBody with
    ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
     hEval, hStep, hDstV, hOuts', hDstM, hLocalOutEq, hOutPres, hFrame⟩
  have hInPres : StripInputMatch hFull wFull ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) inMap st' := by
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
        hOutH, hOutW, rfl, rfl, hOutW.symm ▸ baseX_add_tileW_le (nd.outId == descOutId) hTileBounds, ?_, ?_, hDstM, hLocalOutEq⟩
      · cases hIsO : (nd.outId == descOutId)
        · simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCLoGe; exact hCLoGe
        · simp only [hIsO, ↓reduceIte] at hCLoGe; exact Nat.le_trans hTileBounds.1 hCLoGe
      · cases hIsO : (nd.outId == descOutId)
        · simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCHiLe
          exact (tile_add_sub_eq (Nat.le_trans hTileBounds.1 (Nat.le_trans (Nat.le_of_lt hTileBounds.2.1) hTileBounds.2.2.1))) ▸ hCHiLe
        · simp only [hIsO, ↓reduceIte] at hCHiLe
          exact Nat.le_trans ((tile_add_sub_eq (Nat.le_of_lt hTileBounds.2.1)) ▸ hCHiLe) hTileBounds.2.2.1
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

theorem strip2d_validate2DStripSteps_sound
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
    apply strip_ebind hVal; clear hVal; intro loc' hStepVal hRestVal
    rcases validate2DStripStep_sound hTileBounds hY01 hY1Le hX1Le hX0Mod hXEdge hndV hDom hInv hOutPrev hStepVal with
      ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩
    rcases ih hrestV hDom' hInv' hOutPrev' hRestVal with ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩
    exact ⟨vEnvF, stF, by simp only [evalDagNodes, hEv1, hEvRest],
      by simp only [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩

end Vane.Proofs
