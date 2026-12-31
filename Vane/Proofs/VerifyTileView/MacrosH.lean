module

public import Vane.Proofs.ProofHelpers
public import Vane.VerifyTileView
public import Vane.Proofs.VerifyTile.Env
import Vane.Proofs.VerifyTileView.MacrosCommon
import Vane.Proofs.BackendStripDag.StripConv

public section

/-! Submodule of `Vane.Proofs.VerifyTileView`: H-axis view macros. -/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.Hwx Vane.Verify Vane.Pe Vane.Tiling
open Vane.IR Vane.Ane Vane.Backend.SpatialTile Vane.VerifyTile Vane.VerifyTileView
open Vane.Spec Vane.Spec.Machine Vane.Proofs.ProofHelpers
open scoped MacrosCommon

-- ============================================================================
-- 1. Arithmetic, Axis Scaling & Environment Helpers
-- ============================================================================

theorem tensor_getElem_congr {d : TensorDims} (t : Tensor UInt16 d)
    {c1 c2 r1 r2 w1 w2 : Nat}
    {hc1 : c1 < d.c} {hc2 : c2 < d.c} {hr1 : r1 < d.h} {hr2 : r2 < d.h}
    {hw1 : w1 < d.w} {hw2 : w2 < d.w}
    (hc : c1 = c2) (hr : r1 = r2) (hw : w1 = w2) :
    t ⟨c1, hc1⟩ ⟨r1, hr1⟩ ⟨w1, hw1⟩ = t ⟨c2, hc2⟩ ⟨r2, hr2⟩ ⟨w2, hw2⟩ := by
  subst hc; subst hr; subst hw; rfl

theorem scaleUpAxis_sound {st : AxisValidState} {up : Nat}
    (hInv : AxisStateInv st) (hUp : 2 ≤ up) :
    AxisStateInv (scaleUpAxis st up) ∧
    ∀ y, (scaleUpAxis st up).validLo ≤ y → y < (scaleUpAxis st up).validHi →
      st.validLo ≤ y / up ∧ y / up < st.validHi ∧
      (y - st.origin * up) / up = y / up - st.origin ∧
      (y - st.origin * up) % up = y % up := by
  have hUpPos : 0 < up := by omega
  rcases hInv with ⟨h1, h2, h3, h4⟩
  have hOutInv : AxisStateInv (scaleUpAxis st up) := by
    refine ⟨Nat.mul_le_mul_right up h1, Nat.mul_le_mul_right up h2, Nat.mul_le_mul_right up h3, ?_⟩
    dsimp only [scaleUpAxis]; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right up h4
  refine ⟨hOutInv, fun y hyLo hyHi => ?_⟩
  dsimp only [scaleUpAxis] at hyLo hyHi
  have hDivGe : st.validLo ≤ y / up := (Nat.le_div_iff_mul_le hUpPos).mpr hyLo
  have hDivLt : y / up < st.validHi := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyHi)
  have hDivGeOrig : st.origin ≤ y / up := Nat.le_trans h1 hDivGe
  have hYEq : y - st.origin * up = (y / up - st.origin) * up + y % up := by
    have hdm := Nat.div_add_mod y up
    have hm : (y / up - st.origin) * up + st.origin * up = (y / up) * up := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hDivGeOrig]
    have hmc : up * (y / up) = (y / up) * up := Nat.mul_comm _ _
    omega
  exact ⟨hDivGe, hDivLt, by rw [hYEq, mul_add_div (Nat.mod_lt y hUpPos)],
    by rw [hYEq, mul_add_mod (Nat.mod_lt y hUpPos)]⟩

theorem scaleDownAxis_sound {st outSt : AxisValidState} {b : Nat}
    (hInv : AxisStateInv st) (hDown : scaleDownAxis st b = .ok outSt) :
    AxisStateInv outSt ∧ 2 ≤ b ∧
    st.fullDim % b = 0 ∧ st.tileDim % b = 0 ∧ st.origin % b = 0 ∧
    outSt.fullDim = st.fullDim / b ∧ outSt.tileDim = st.tileDim / b ∧ outSt.origin = st.origin / b ∧
    0 < outSt.fullDim ∧ 0 < outSt.tileDim ∧
    ∀ y p, outSt.validLo ≤ y → y < outSt.validHi → p < b →
      st.validLo ≤ y * b + p ∧ y * b + p < st.validHi ∧
      (y - outSt.origin) * b + p = y * b + p - st.origin := by
  unfold scaleDownAxis at hDown
  have h1 := except_ite_prop_throw_ok hDown
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have hPure := except_pure_ok h3.2
  have hB : 2 ≤ b := by omega
  have hBPos : 0 < b := by omega
  have hMods : st.fullDim % b = 0 ∧ st.tileDim % b = 0 ∧ st.origin % b = 0 := by
    have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  have hPos : 0 < st.fullDim / b ∧ 0 < st.tileDim / b := by
    have := h3.1; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact ⟨Nat.pos_of_ne_zero this.1, Nat.pos_of_ne_zero this.2⟩
  rcases hInv with ⟨hi1, hi2, hi3, hi4⟩
  have hOrigLeFull : st.origin / b ≤ st.fullDim / b := Nat.div_le_div_right (by omega)
  have hHiLeFull : st.validHi / b ≤ st.fullDim / b := Nat.div_le_div_right hi3
  by_cases hLe : max (st.origin / b) (ceilDiv st.validLo b) ≤ min (st.origin / b + st.tileDim / b) (st.validHi / b)
  · simp only [hLe, ↓reduceIte] at hPure; subst hPure
    have hOutInv : AxisStateInv {
        fullDim := st.fullDim / b, tileDim := st.tileDim / b, origin := st.origin / b,
        validLo := max (st.origin / b) (ceilDiv st.validLo b),
        validHi := min (st.origin / b + st.tileDim / b) (st.validHi / b) } :=
      ⟨Nat.le_max_left _ _, hLe, Nat.le_trans (Nat.min_le_right _ _) hHiLeFull, Nat.min_le_left _ _⟩
    refine ⟨hOutInv, hB, hMods.1, hMods.2.1, hMods.2.2, rfl, rfl, rfl, hPos.1, hPos.2, fun y p hyLo hyHi hp => ?_⟩
    dsimp only at hyLo hyHi
    have hyGeOrig : st.origin / b ≤ y := Nat.le_trans (Nat.le_max_left _ _) hyLo
    have hyGeCeil : ceilDiv st.validLo b ≤ y := Nat.le_trans (Nat.le_max_right _ _) hyLo
    have hyLtHi : y < st.validHi / b := Nat.lt_of_lt_of_le hyHi (Nat.min_le_right _ _)
    have hOrigMul : (st.origin / b) * b = st.origin := by
      have hdm := Nat.div_add_mod st.origin b; rw [hMods.2.2, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
    have hLoMul : st.validLo ≤ y * b := Nat.le_trans (ceilDiv_mul_ge hBPos) (Nat.mul_le_mul_right b hyGeCeil)
    have hHiMul : (y + 1) * b ≤ st.validHi :=
      Nat.le_trans (Nat.mul_le_mul_right b hyLtHi) (by rw [Nat.mul_comm]; exact Nat.mul_div_le st.validHi b)
    rw [Nat.add_mul, Nat.one_mul] at hHiMul
    have hSubMul : (y - st.origin / b) * b + st.origin = y * b := by
      calc (y - st.origin / b) * b + st.origin = (y - st.origin / b) * b + (st.origin / b) * b := by rw [hOrigMul]
        _ = (y - st.origin / b + st.origin / b) * b := by rw [← Nat.add_mul]
        _ = y * b := by rw [Nat.sub_add_cancel hyGeOrig]
    dsimp only; refine ⟨by omega, by omega, by omega⟩
  · simp only [hLe, ↓reduceIte] at hPure; subst hPure
    have hOutInv : AxisStateInv {
        fullDim := st.fullDim / b, tileDim := st.tileDim / b, origin := st.origin / b,
        validLo := st.origin / b, validHi := st.origin / b } :=
      ⟨Nat.le_refl _, Nat.le_refl _, hOrigLeFull, Nat.le_add_right _ _⟩
    refine ⟨hOutInv, hB, hMods.1, hMods.2.1, hMods.2.2, rfl, rfl, rfl, hPos.1, hPos.2, fun y p hyLo hyHi _ => ?_⟩
    dsimp only at hyLo hyHi; omega

theorem tileEnvMatches_cons_skip2
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {v0 v1 outId : ValueId} {f0 f1 fOut t0 t1 tOut : DagVal} {outSt : TileValState}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hV0 : lookupTileState stEnv v0 = none) (hV1 : lookupTileState stEnv v1 = none)
    (hHead : TileValMatches ((outId, fOut) :: (v1, f1) :: (v0, f0) :: fEnv)
                            ((outId, tOut) :: (v1, t1) :: (v0, t0) :: tEnv) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv)
      ((outId, fOut) :: (v1, f1) :: (v0, f0) :: fEnv)
      ((outId, tOut) :: (v1, t1) :: (v0, t0) :: tEnv) :=
  tileEnvMatches_cons_skip (fSkip := [(v1, f1), (v0, f0)]) (tSkip := [(v1, t1), (v0, t0)]) hPrev
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
    hHead

theorem tileEnvMatches_cons_skip4
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {v0 v1 v2 v3 outId : ValueId} {f0 f1 f2 f3 fOut t0 t1 t2 t3 tOut : DagVal} {outSt : TileValState}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hV0 : lookupTileState stEnv v0 = none) (hV1 : lookupTileState stEnv v1 = none)
    (hV2 : lookupTileState stEnv v2 = none) (hV3 : lookupTileState stEnv v3 = none)
    (hHead : TileValMatches ((outId, fOut) :: (v3, f3) :: (v2, f2) :: (v1, f1) :: (v0, f0) :: fEnv)
                            ((outId, tOut) :: (v3, t3) :: (v2, t2) :: (v1, t1) :: (v0, t0) :: tEnv) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv)
      ((outId, fOut) :: (v3, f3) :: (v2, f2) :: (v1, f1) :: (v0, f0) :: fEnv)
      ((outId, tOut) :: (v3, t3) :: (v2, t2) :: (v1, t1) :: (v0, t0) :: tEnv) :=
  tileEnvMatches_cons_skip
    (fSkip := [(v3, f3), (v2, f2), (v1, f1), (v0, f0)])
    (tSkip := [(v3, t3), (v2, t2), (v1, t1), (v0, t0)]) hPrev
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption)
    hHead

-- ============================================================================
-- 2. Pure Mathematical Evaluation Formulas for View Macro Primitives
-- ============================================================================

theorem eval_transpose_0132 {env env' : DagEnv} {inId outId : ValueId}
    {c h w : Nat}
    (hEv : evalDagNode env (.transpose inId outId { c := c, h := h, w := w }
                                                  { c := c, h := w, w := h } #[0, 1, 3, 2]) = some env') :
    ∃ (tIn : Tensor UInt16 { c := c, h := h, w := w }) (tOut : Tensor UInt16 { c := c, h := w, w := h }),
      lookupDagVal env inId = some ⟨{ c := c, h := h, w := w }, tIn⟩ ∧
      env' = (outId, ⟨{ c := c, h := w, w := h }, tOut⟩) :: env ∧
      ∀ (ch : Fin c) (r : Fin w) (col : Fin h),
        tOut ch r col = tIn ch col r := by
  obtain ⟨tIn, tOut, hLu, rfl, hElem⟩ := eval_transpose_step hEv
  refine ⟨tIn, tOut, hLu, rfl, fun ch r col => ?_⟩
  have h1 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 1 = ch.val := rfl
  have h2 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 2 = col.val := rfl
  have h3 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 3 = r.val := rfl
  have hc : ch.val < c ∧ col.val < h ∧ r.val < w := ⟨ch.isLt, col.isLt, r.isLt⟩
  simpa only [h1, h2, h3, hc, and_self, ↓reduceDIte] using hElem ch r col

theorem eval_d2sH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
    {sH cOut H W : Nat} (hSH : 2 ≤ sH)
    (hEv : evalDagNodes env [
        .reshape inId v0 { c := sH * cOut, h := H, w := W } { c := sH, h := cOut * H, w := W } false,
        .transpose v0 v1 { c := sH, h := cOut * H, w := W } { c := cOut * H, h := sH, w := W } #[0, 2, 1, 3],
        .reshape v1 outId { c := cOut * H, h := sH, w := W } { c := cOut, h := H * sH, w := W } false
      ] = some env') :
    ∃ (tIn : Tensor UInt16 { c := sH * cOut, h := H, w := W })
      (v0Val v1Val : DagVal)
      (tOut : Tensor UInt16 { c := cOut, h := H * sH, w := W }),
      lookupDagVal env inId = some ⟨{ c := sH * cOut, h := H, w := W }, tIn⟩ ∧
      env' = (outId, ⟨{ c := cOut, h := H * sH, w := W }, tOut⟩) :: (v1, v1Val) :: (v0, v0Val) :: env ∧
      ∀ (ch : Fin cOut) (r : Fin (H * sH)) (col : Fin W),
        have hq : r.val / sH < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sH ▸ r.isLt)
        have hp : r.val % sH < sH := Nat.mod_lt r.val (by omega)
        have hch : (r.val % sH) * cOut + ch.val < sH * cOut := mul_add_lt_mul hp ch.isLt
        tOut ch r col = tIn ⟨(r.val % sH) * cOut + ch.val, hch⟩ ⟨r.val / sH, hq⟩ col := by
  obtain ⟨tIn, t0, t1, tOut, hLu0, rfl, _, hR0, hTr, hR2⟩ := eval_rtr_3nodes hEv
  refine ⟨tIn, _, _, tOut, hLu0, rfl, fun ch r col => ?_⟩
  have hq : r.val / sH < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sH ▸ r.isLt)
  have hp : r.val % sH < sH := Nat.mod_lt r.val (by omega)
  have hFlat2 : (ch.val * (H * sH) + r.val) * W + col.val =
      ((ch.val * H + r.val / sH) * sH + r.val % sH) * W + col.val := by
    have hdm := Nat.div_add_mod r.val sH; have hmc : sH * (r.val / sH) = (r.val / sH) * sH := Nat.mul_comm _ _
    have h1' : ch.val * (H * sH) + r.val = (ch.val * H + r.val / sH) * sH + r.val % sH := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rw [h1']
  have hdm2 := div_mod_3 (a := ch.val * H + r.val / sH) hp col.isLt
  obtain ⟨_, _, _, hOutEq⟩ := hR2 ch r col; rw [hOutEq]
  refine (tensor_getElem_congr t1 (c2 := ch.val * H + r.val / sH) (r2 := r.val % sH) (w2 := col.val)
    (hc2 := mul_add_lt_mul ch.isLt hq) (hr2 := hp) (hw2 := col.isLt)
    (by rw [hFlat2]; exact hdm2.1) (by rw [hFlat2]; exact hdm2.2.1) (by rw [hFlat2]; exact hdm2.2.2)).trans ?_
  rw [hTr]
  obtain ⟨_, _, _, hT0Eq⟩ := hR0 ⟨r.val % sH, hp⟩ ⟨ch.val * H + r.val / sH, mul_add_lt_mul ch.isLt hq⟩ col; rw [hT0Eq]
  have hFlat0 : ((r.val % sH) * (cOut * H) + (ch.val * H + r.val / sH)) * W + col.val =
      (((r.val % sH) * cOut + ch.val) * H + r.val / sH) * W + col.val := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hdm0 := div_mod_3 (a := (r.val % sH) * cOut + ch.val) hq col.isLt
  exact tensor_getElem_congr tIn (by rw [hFlat0]; exact hdm0.1) (by rw [hFlat0]; exact hdm0.2.1) (by rw [hFlat0]; exact hdm0.2.2)

theorem eval_s2dH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
    {b cIn H hOut W : Nat} (_hB : 2 ≤ b) (hHEq : H = hOut * b)
    (hEv : evalDagNodes env [
        .reshape inId v0 { c := cIn, h := H, w := W } { c := cIn * hOut, h := b, w := W } false,
        .transpose v0 v1 { c := cIn * hOut, h := b, w := W } { c := b, h := cIn * hOut, w := W } #[0, 2, 1, 3],
        .reshape v1 outId { c := b, h := cIn * hOut, w := W } { c := b * cIn, h := hOut, w := W } false
      ] = some env') :
    ∃ (tIn : Tensor UInt16 { c := cIn, h := H, w := W })
      (v0Val v1Val : DagVal)
      (tOut : Tensor UInt16 { c := b * cIn, h := hOut, w := W }),
      lookupDagVal env inId = some ⟨{ c := cIn, h := H, w := W }, tIn⟩ ∧
      env' = (outId, ⟨{ c := b * cIn, h := hOut, w := W }, tOut⟩) :: (v1, v1Val) :: (v0, v0Val) :: env ∧
      ∀ (ch : Fin (b * cIn)) (r : Fin hOut) (col : Fin W),
        have hcInPos : 0 < cIn := by
          cases hc : cIn
          · exfalso; rw [hc, Nat.mul_zero] at ch; exact Nat.not_lt_zero _ ch.isLt
          · exact Nat.zero_lt_succ _
        have hp : ch.val / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ ch.isLt)
        have hc0 : ch.val % cIn < cIn := Nat.mod_lt ch.val hcInPos
        have hy : r.val * b + ch.val / cIn < H := by rw [hHEq]; exact mul_add_lt_mul r.isLt hp
        tOut ch r col = tIn ⟨ch.val % cIn, hc0⟩ ⟨r.val * b + ch.val / cIn, hy⟩ col := by
  subst hHEq
  obtain ⟨tIn, t0, t1, tOut, hLu0, rfl, hCinPos, hR0, hTr, hR2⟩ := eval_rtr_3nodes hEv
  refine ⟨tIn, _, _, tOut, hLu0, rfl, fun ch r col => ?_⟩
  have hp : ch.val / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ ch.isLt)
  have hc0 : ch.val % cIn < cIn := Nat.mod_lt ch.val hCinPos
  have hMid : (ch.val % cIn) * hOut + r.val < cIn * hOut := mul_add_lt_mul hc0 r.isLt
  have hFlat2 : (ch.val * hOut + r.val) * W + col.val =
      ((ch.val / cIn) * (cIn * hOut) + ((ch.val % cIn) * hOut + r.val)) * W + col.val := by
    have hdm := Nat.div_add_mod ch.val cIn; have hmc : cIn * (ch.val / cIn) = (ch.val / cIn) * cIn := Nat.mul_comm _ _
    have h2' : ch.val = (ch.val / cIn) * cIn + ch.val % cIn := by omega
    have h1' : ch.val * hOut + r.val = (ch.val / cIn) * (cIn * hOut) + ((ch.val % cIn) * hOut + r.val) := by
      conv => lhs; rw [h2']
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [h1']
  have hdm2 := div_mod_3 (a := ch.val / cIn) hMid col.isLt
  obtain ⟨_, _, _, hOutEq⟩ := hR2 ch r col; rw [hOutEq]
  refine (tensor_getElem_congr t1 (c2 := ch.val / cIn) (r2 := (ch.val % cIn) * hOut + r.val) (w2 := col.val)
    (hc2 := hp) (hr2 := hMid) (hw2 := col.isLt)
    (by rw [hFlat2]; exact hdm2.1) (by rw [hFlat2]; exact hdm2.2.1) (by rw [hFlat2]; exact hdm2.2.2)).trans ?_
  rw [hTr]
  obtain ⟨_, _, _, hT0Eq⟩ := hR0 ⟨(ch.val % cIn) * hOut + r.val, hMid⟩ ⟨ch.val / cIn, hp⟩ col; rw [hT0Eq]
  have hFlat0 : (((ch.val % cIn) * hOut + r.val) * b + ch.val / cIn) * W + col.val =
      ((ch.val % cIn) * (hOut * b) + (r.val * b + ch.val / cIn)) * W + col.val := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hdm0 := div_mod_3 (a := ch.val % cIn) (mul_add_lt_mul r.isLt hp) col.isLt
  exact tensor_getElem_congr tIn (by rw [hFlat0]; exact hdm0.1) (by rw [hFlat0]; exact hdm0.2.1) (by rw [hFlat0]; exact hdm0.2.2)

private theorem lookup_eval_hwConcat_replicate_axis2 {env : DagEnv} {v : ValueId}
    {C H W : Nat} (t : Tensor UInt16 { c := C, h := 1, w := W })
    (hLu : lookupDagVal env v = some ⟨{ c := C, h := 1, w := W }, t⟩) :
    ∀ (k : Nat) (ts : List (Σ d : TensorDims, Tensor UInt16 d)),
      lookupDagHwConcatInputs env 2 { c := C, h := H, w := W }
        (List.replicate k v) (List.replicate k { c := C, h := 1, w := W }) = some ts →
      ∀ (ch : Fin C) (r : Fin H) (col : Fin W) (ax : Nat), ax < k →
        evalHwConcatPixel 2 { c := C, h := H, w := W } ts ch r col ax = t ch ⟨0, Nat.zero_lt_one⟩ col
  | 0, _, _, _, _, _, _, hax => absurd hax (Nat.not_lt_zero _)
  | k + 1, ts, hCat, ch, r, col, ax, hax => by
    simp only [List.replicate_succ] at hCat
    unfold lookupDagHwConcatInputs at hCat; rw [hLu] at hCat
    cases hRest : lookupDagHwConcatInputs env 2 { c := C, h := H, w := W }
        (List.replicate k v) (List.replicate k { c := C, h := 1, w := W }) with
    | none => simp [hRest] at hCat
    | some rest =>
      simp only [hRest] at hCat; obtain ⟨_, hSome⟩ := option_dite_some hCat; cases hSome
      unfold evalHwConcatPixel; simp only [↓reduceIte]
      cases ax with
      | zero => simp only [Nat.zero_lt_one, and_self, ↓reduceDIte]
      | succ ax' =>
        have hNC : ¬(ax' + 1 < 1 ∧ True ∧ True) := by omega
        simp only [hNC, ↓reduceDIte]
        exact lookup_eval_hwConcat_replicate_axis2 t hLu k rest hRest ch r col ax' (by omega)

theorem eval_upsampleH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
    {sh C H W : Nat} (_hSH : 2 ≤ sh)
    (hEv : evalDagNodes env [
        .reshape inId v0 { c := C, h := H, w := W } { c := C * H, h := 1, w := W } false,
        .hwConcat (List.replicate sh v0) v1 (List.replicate sh { c := C * H, h := 1, w := W })
                  { c := C * H, h := sh, w := W } 2,
        .reshape v1 outId { c := C * H, h := sh, w := W } { c := C, h := H * sh, w := W } false
      ] = some env') :
    ∃ (tIn : Tensor UInt16 { c := C, h := H, w := W })
      (v0Val v1Val : DagVal)
      (tOut : Tensor UInt16 { c := C, h := H * sh, w := W }),
      lookupDagVal env inId = some ⟨{ c := C, h := H, w := W }, tIn⟩ ∧
      env' = (outId, ⟨{ c := C, h := H * sh, w := W }, tOut⟩) :: (v1, v1Val) :: (v0, v0Val) :: env ∧
      ∀ (ch : Fin C) (r : Fin (H * sh)) (col : Fin W),
        have hq : r.val / sh < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sh ▸ r.isLt)
        tOut ch r col = tIn ch ⟨r.val / sh, hq⟩ col := by
  obtain ⟨e1, e2, h0, h1, h2⟩ := eval_3nodes_split hEv
  obtain ⟨tIn, t0, hLu0, rfl, _, _, _, hR0⟩ := eval_reshape_step h0
  dsimp only [evalDagNode] at h1
  split at h1
  · rename_i ts hCat
    simp only [Option.some.injEq] at h1; subst h1
    obtain ⟨t1', tOut, hLu2, rfl, _, _, _, hR2⟩ := eval_reshape_step h2
    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu2
    cases eq_of_heq hLu2.2
    refine ⟨tIn, _, _, tOut, hLu0, rfl, fun ch r col => ?_⟩
    have hq : r.val / sh < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sh ▸ r.isLt)
    have hp : r.val % sh < sh := Nat.mod_lt r.val (by omega)
    have hFlat2 : (ch.val * (H * sh) + r.val) * W + col.val =
        ((ch.val * H + r.val / sh) * sh + r.val % sh) * W + col.val := by
      have hdm := Nat.div_add_mod r.val sh; have hmc : sh * (r.val / sh) = (r.val / sh) * sh := Nat.mul_comm _ _
      have h1' : ch.val * (H * sh) + r.val = (ch.val * H + r.val / sh) * sh + r.val % sh := by
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      rw [h1']
    have hdm2 := div_mod_3 (a := ch.val * H + r.val / sh) hp col.isLt
    obtain ⟨hc1, hr1, hw1, hOutEq⟩ := hR2 ch r col; rw [hOutEq]; dsimp only
    rw [lookup_eval_hwConcat_replicate_axis2 t0 (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]) sh ts hCat
      _ _ _ _ (by rw [hFlat2, hdm2.2.1]; exact hp)]
    obtain ⟨_, _, _, hT0Eq⟩ := hR0 ⟨_, hc1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨_, hw1⟩; rw [hT0Eq]
    have hFlat0 : ((((ch.val * (H * sh) + r.val) * W + col.val) / (sh * W)) * 1 + 0) * W +
        (((ch.val * (H * sh) + r.val) * W + col.val) % (sh * W)) % W =
        (ch.val * H + r.val / sh) * W + col.val := by
      rw [hFlat2, hdm2.1, hdm2.2.2, Nat.mul_one, Nat.add_zero]
    have hdm0 := div_mod_3 (a := ch.val) hq col.isLt
    exact tensor_getElem_congr tIn (by rw [hFlat0]; exact hdm0.1) (by rw [hFlat0]; exact hdm0.2.1) (by rw [hFlat0]; exact hdm0.2.2)
  · cases h1

end Vane.Proofs
