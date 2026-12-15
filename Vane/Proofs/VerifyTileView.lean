module

public import Vane.Spec.FrozenVerifyTileView
import all Vane.Proofs.VerifyTile
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx

public section

/-!
# Formal End-to-End 2D Spatial Tiling with Spatial View Macros Soundness Proof (`Vane.Proofs.VerifyTileView`)

Proves bit-exact end-to-end concurrent HWX soundness of `Vane.VerifyTileView.validateSpatialTiledWithViews`
and the sealed `VerifiedTiledWithViews` wrapper across:
- All single-node ops from `Vane.VerifyTile` (reusing `Vane.Proofs.validateTileNodes_sound` directly on
  1-element lists with zero duplication), AND
- All 6 multi-node spatial view macro blocks (`d2sH`, `d2sW`, `s2dH`, `s2dW`, `upsampleH`, `upsampleW`).

Key theorems:
- `validateTileNodesWithViews_sound`: 2D spatial locality & translation equivariance of `evalDagNodes`
  across single-node ops and all 6 spatial view macros.
- `validateSpatialTiledWithViews_e2e_concurrent_sound` & `verifyTiledWithViews_e2e_concurrent_sound`:
  proves `Vane.Spec.S_verifyTiledWithViews_e2e_concurrent`.
- `compileVerifiedSpatialTiledWithViews_sound`: direct soundness for `compileVerifiedSpatialTiledWithViews`.
- `e2e_core_to_tiledWithViews_concurrent_sound`: proves `Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.VerifyTileView
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Arithmetic, Axis Scaling & Environment Helpers
-- ============================================================================

private local instance : LawfulBEq TensorDims where
  eq_of_beq {a b} h := by
    rcases a with ⟨c1, h1, w1⟩
    rcases b with ⟨c2, h2, w2⟩
    have h' : (c1 == c2 && (h1 == h2 && w1 == w2)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩; rfl
  rfl {a} := by
    rcases a with ⟨c1, h1, w1⟩
    change (c1 == c1 && (h1 == h1 && w1 == w1)) = true
    simp

private theorem div_mod_3 {a b c B C : Nat} (hb : b < B) (hc : c < C) :
    let flat := (a * B + b) * C + c
    flat / (B * C) = a ∧ (flat % (B * C)) / C = b ∧ (flat % (B * C)) % C = c := by
  intro flat
  have hFlat : flat = a * (B * C) + (b * C + c) := by
    dsimp only [flat]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hRemLt : b * C + c < B * C := mul_add_lt_mul hb hc
  have hDiv : flat / (B * C) = a := by rw [hFlat, mul_add_div hRemLt]
  have hMod : flat % (B * C) = b * C + c := by rw [hFlat, mul_add_mod hRemLt]
  exact ⟨hDiv, by rw [hMod, mul_add_div hc], by rw [hMod, mul_add_mod hc]⟩

private theorem tensor_getElem_congr {d : TensorDims} (t : Tensor UInt16 d)
    {c1 c2 r1 r2 w1 w2 : Nat}
    {hc1 : c1 < d.c} {hc2 : c2 < d.c} {hr1 : r1 < d.h} {hr2 : r2 < d.h}
    {hw1 : w1 < d.w} {hw2 : w2 < d.w}
    (hc : c1 = c2) (hr : r1 = r2) (hw : w1 = w2) :
    t ⟨c1, hc1⟩ ⟨r1, hr1⟩ ⟨w1, hw1⟩ = t ⟨c2, hc2⟩ ⟨r2, hr2⟩ ⟨w2, hw2⟩ := by
  subst hc; subst hr; subst hw; rfl

private theorem scaleUpAxis_sound {st : AxisValidState} {up : Nat}
    (hInv : AxisStateInv st) (hUp : 2 ≤ up) :
    AxisStateInv (scaleUpAxis st up) ∧
    ∀ y, (scaleUpAxis st up).validLo ≤ y → y < (scaleUpAxis st up).validHi →
      st.validLo ≤ y / up ∧ y / up < st.validHi ∧
      (y - st.origin * up) / up = y / up - st.origin ∧
      (y - st.origin * up) % up = y % up := by
  have hUpPos : 0 < up := by omega
  rcases hInv with ⟨h1, h2, h3, h4⟩
  have hOutInv : AxisStateInv (scaleUpAxis st up) := by
    refine ⟨Nat.mul_le_mul_right up h1, Nat.mul_le_mul_right up h2,
      Nat.mul_le_mul_right up h3, ?_⟩
    dsimp only [scaleUpAxis]
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right up h4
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
  refine ⟨hDivGe, hDivLt, ?_, ?_⟩
  · rw [hYEq, mul_add_div (Nat.mod_lt y hUpPos)]
  · rw [hYEq, mul_add_mod (Nat.mod_lt y hUpPos)]

private theorem scaleDownAxis_sound {st outSt : AxisValidState} {b : Nat}
    (hInv : AxisStateInv st) (hDown : scaleDownAxis st b = .ok outSt) :
    AxisStateInv outSt ∧
    2 ≤ b ∧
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
    have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hPos : 0 < st.fullDim / b ∧ 0 < st.tileDim / b := by
    have := h3.1; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact ⟨Nat.pos_of_ne_zero this.1, Nat.pos_of_ne_zero this.2⟩
  rcases hInv with ⟨hi1, hi2, hi3, hi4⟩
  have hOrigLeFull : st.origin / b ≤ st.fullDim / b := Nat.div_le_div_right (by omega)
  have hHiLeFull : st.validHi / b ≤ st.fullDim / b := Nat.div_le_div_right hi3
  by_cases hLe : max (st.origin / b) (ceilDiv st.validLo b) ≤ min (st.origin / b + st.tileDim / b) (st.validHi / b)
  · simp only [hLe, ↓reduceIte] at hPure
    subst hPure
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
      have hdm := Nat.div_add_mod st.origin b
      rw [hMods.2.2, Nat.add_zero, Nat.mul_comm] at hdm
      exact hdm
    have hLoMul : st.validLo ≤ y * b :=
      Nat.le_trans (ceilDiv_mul_ge hBPos) (Nat.mul_le_mul_right b hyGeCeil)
    have hHiMul : (y + 1) * b ≤ st.validHi :=
      Nat.le_trans (Nat.mul_le_mul_right b hyLtHi) (by rw [Nat.mul_comm]; exact Nat.mul_div_le st.validHi b)
    rw [Nat.add_mul, Nat.one_mul] at hHiMul
    have hSubMul : (y - st.origin / b) * b + st.origin = y * b := by
      calc (y - st.origin / b) * b + st.origin
          = (y - st.origin / b) * b + (st.origin / b) * b := by rw [hOrigMul]
        _ = (y - st.origin / b + st.origin / b) * b := by rw [← Nat.add_mul]
        _ = y * b := by rw [Nat.sub_add_cancel hyGeOrig]
    dsimp only
    refine ⟨by omega, by omega, by omega⟩
  · simp only [hLe, ↓reduceIte] at hPure
    subst hPure
    have hOutInv : AxisStateInv {
        fullDim := st.fullDim / b, tileDim := st.tileDim / b, origin := st.origin / b,
        validLo := st.origin / b, validHi := st.origin / b } :=
      ⟨Nat.le_refl _, Nat.le_refl _, hOrigLeFull, Nat.le_add_right _ _⟩
    refine ⟨hOutInv, hB, hMods.1, hMods.2.1, hMods.2.2, rfl, rfl, rfl, hPos.1, hPos.2, fun y p hyLo hyHi _ => ?_⟩
    dsimp only at hyLo hyHi
    omega

private theorem tileEnvMatches_cons_skip2
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {v0 v1 outId : ValueId} {f0 f1 fOut t0 t1 tOut : DagVal} {outSt : TileValState}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hV0 : lookupTileState stEnv v0 = none) (hV1 : lookupTileState stEnv v1 = none)
    (hHead : TileValMatches ((outId, fOut) :: (v1, f1) :: (v0, f0) :: fEnv)
                            ((outId, tOut) :: (v1, t1) :: (v0, t0) :: tEnv) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv)
      ((outId, fOut) :: (v1, f1) :: (v0, f0) :: fEnv)
      ((outId, tOut) :: (v1, t1) :: (v0, t0) :: tEnv) := by
  intro v st hlu
  unfold lookupTileState at hlu
  by_cases hEq : outId == v
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [← beq_iff_eq.mp hEq]; exact hHead
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hlu
    have hNe0 : (v0 == v) = false := by
      cases h : v0 == v
      · rfl
      · exfalso; rw [beq_iff_eq.mp h] at hV0; rw [hlu] at hV0; cases hV0
    have hNe1 : (v1 == v) = false := by
      cases h : v1 == v
      · rfl
      · exfalso; rw [beq_iff_eq.mp h] at hV1; rw [hlu] at hV1; cases hV1
    have hOld := hPrev v st hlu
    cases st with
    | constAnchor => trivial
    | broadcast1x1 =>
      intro fd ft td tt hF hT
      simp only [lookupDagVal, hEq, hNe1, hNe0, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld fd ft td tt hF hT
    | spatial ySt xSt =>
      refine ⟨hOld.1, hOld.2.1, fun fd ft td tt hF hT => ?_⟩
      simp only [lookupDagVal, hEq, hNe1, hNe0, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld.2.2 fd ft td tt hF hT

private theorem tileEnvMatches_cons_skip4
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {v0 v1 v2 v3 outId : ValueId} {f0 f1 f2 f3 fOut t0 t1 t2 t3 tOut : DagVal} {outSt : TileValState}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hV0 : lookupTileState stEnv v0 = none) (hV1 : lookupTileState stEnv v1 = none)
    (hV2 : lookupTileState stEnv v2 = none) (hV3 : lookupTileState stEnv v3 = none)
    (hHead : TileValMatches ((outId, fOut) :: (v3, f3) :: (v2, f2) :: (v1, f1) :: (v0, f0) :: fEnv)
                            ((outId, tOut) :: (v3, t3) :: (v2, t2) :: (v1, t1) :: (v0, t0) :: tEnv) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv)
      ((outId, fOut) :: (v3, f3) :: (v2, f2) :: (v1, f1) :: (v0, f0) :: fEnv)
      ((outId, tOut) :: (v3, t3) :: (v2, t2) :: (v1, t1) :: (v0, t0) :: tEnv) := by
  intro v st hlu
  unfold lookupTileState at hlu
  by_cases hEq : outId == v
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [← beq_iff_eq.mp hEq]; exact hHead
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hlu
    have hNe : ∀ u, lookupTileState stEnv u = none → (u == v) = false := fun u hu => by
      cases h : u == v
      · rfl
      · exfalso; rw [beq_iff_eq.mp h] at hu; rw [hlu] at hu; cases hu
    have hNe0 := hNe v0 hV0; have hNe1 := hNe v1 hV1
    have hNe2 := hNe v2 hV2; have hNe3 := hNe v3 hV3
    have hOld := hPrev v st hlu
    cases st with
    | constAnchor => trivial
    | broadcast1x1 =>
      intro fd ft td tt hF hT
      simp only [lookupDagVal, hEq, hNe3, hNe2, hNe1, hNe0, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld fd ft td tt hF hT
    | spatial ySt xSt =>
      refine ⟨hOld.1, hOld.2.1, fun fd ft td tt hF hT => ?_⟩
      simp only [lookupDagVal, hEq, hNe3, hNe2, hNe1, hNe0, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld.2.2 fd ft td tt hF hT

-- ============================================================================
-- 2. Pure Mathematical Evaluation Formulas for View Macro Primitives
-- ============================================================================

private theorem eval_transpose_0132 {env env' : DagEnv} {inId outId : ValueId}
    {c h w : Nat}
    (hEv : evalDagNode env (.transpose inId outId { c := c, h := h, w := w }
                                                  { c := c, h := w, w := h } #[0, 1, 3, 2]) = some env') :
    ∃ (tIn : Tensor UInt16 { c := c, h := h, w := w }) (tOut : Tensor UInt16 { c := c, h := w, w := h }),
      lookupDagVal env inId = some ⟨{ c := c, h := h, w := w }, tIn⟩ ∧
      env' = (outId, ⟨{ c := c, h := w, w := h }, tOut⟩) :: env ∧
      ∀ (ch : Fin c) (r : Fin w) (col : Fin h),
        tOut ch r col = tIn ch col r := by
  unfold evalDagNode at hEv
  cases hLu : lookupDagVal env inId with
  | none => simp [hLu] at hEv
  | some p =>
    rcases p with ⟨d, t⟩
    simp only [hLu] at hEv
    obtain ⟨rfl, hSome⟩ := option_dite_some hEv
    cases hSome
    refine ⟨t, _, rfl, rfl, fun ch r col => ?_⟩
    have hc : ch.val < c ∧ col.val < h ∧ r.val < w := ⟨ch.isLt, col.isLt, r.isLt⟩
    have h1 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 1 = ch.val := rfl
    have h2 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 2 = col.val := rfl
    have h3 : transposeReadCoord #[0, 1, 3, 2] ch.val r.val col.val 3 = r.val := rfl
    dsimp only
    simp only [h1, h2, h3, hc, and_self, ↓reduceDIte]

private theorem eval_transpose_0213 {env env' : DagEnv} {inId outId : ValueId}
    {c h w : Nat}
    (hEv : evalDagNode env (.transpose inId outId { c := c, h := h, w := w }
                                                  { c := h, h := c, w := w } #[0, 2, 1, 3]) = some env') :
    ∃ (tIn : Tensor UInt16 { c := c, h := h, w := w }) (tOut : Tensor UInt16 { c := h, h := c, w := w }),
      lookupDagVal env inId = some ⟨{ c := c, h := h, w := w }, tIn⟩ ∧
      env' = (outId, ⟨{ c := h, h := c, w := w }, tOut⟩) :: env ∧
      ∀ (ch : Fin h) (r : Fin c) (col : Fin w),
        tOut ch r col = tIn r ch col := by
  unfold evalDagNode at hEv
  cases hLu : lookupDagVal env inId with
  | none => simp [hLu] at hEv
  | some p =>
    rcases p with ⟨d, t⟩
    simp only [hLu] at hEv
    obtain ⟨rfl, hSome⟩ := option_dite_some hEv
    cases hSome
    refine ⟨t, _, rfl, rfl, fun ch r col => ?_⟩
    have hc : r.val < c ∧ ch.val < h ∧ col.val < w := ⟨r.isLt, ch.isLt, col.isLt⟩
    have h1 : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 1 = r.val := rfl
    have h2 : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 2 = ch.val := rfl
    have h3 : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 3 = col.val := rfl
    dsimp only
    simp only [h1, h2, h3, hc, and_self, ↓reduceDIte]

private theorem eval_d2sH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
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
  simp only [evalDagNodes] at hEv
  cases h0 : evalDagNode env (.reshape inId v0 { c := sH * cOut, h := H, w := W } { c := sH, h := cOut * H, w := W } false) with
  | none => simp [h0] at hEv
  | some env1 =>
    simp only [h0] at hEv
    cases h1 : evalDagNode env1 (.transpose v0 v1 { c := sH, h := cOut * H, w := W } { c := cOut * H, h := sH, w := W } #[0, 2, 1, 3]) with
    | none => simp [h1] at hEv
    | some env2 =>
      simp only [h1] at hEv
      cases h2 : evalDagNode env2 (.reshape v1 outId { c := cOut * H, h := sH, w := W } { c := cOut, h := H * sH, w := W } false) with
      | none => simp [h2] at hEv
      | some env3 =>
        simp only [h2] at hEv; cases hEv
        unfold evalDagNode at h0
        cases hLu0 : lookupDagVal env inId with
        | none => simp [hLu0] at h0
        | some p0 =>
          rcases p0 with ⟨d0, tIn⟩
          simp only [hLu0] at h0
          obtain ⟨⟨rfl, _, _, _, _⟩, h0s⟩ := option_dite_some h0; cases h0s
          obtain ⟨t0', t1', hLu1, hEnv2Eq, hTr⟩ := eval_transpose_0213 h1
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu1
          cases eq_of_heq hLu1.2
          subst hEnv2Eq
          unfold evalDagNode at h2
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte] at h2
          obtain ⟨⟨_, _, _, _, _⟩, h2s⟩ := option_dite_some h2; cases h2s
          refine ⟨tIn, _, _, _, rfl, rfl, fun ch r col => ?_⟩
          have hSHPos : 0 < sH := by omega
          have hq : r.val / sH < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sH ▸ r.isLt)
          have hp : r.val % sH < sH := Nat.mod_lt r.val hSHPos
          have hch : (r.val % sH) * cOut + ch.val < sH * cOut := mul_add_lt_mul hp ch.isLt
          have hFlat2 : (ch.val * (H * sH) + r.val) * W + col.val =
              ((ch.val * H + r.val / sH) * sH + r.val % sH) * W + col.val := by
            have hdm := Nat.div_add_mod r.val sH
            have hmc : sH * (r.val / sH) = (r.val / sH) * sH := Nat.mul_comm _ _
            have h1' : ch.val * (H * sH) + r.val = (ch.val * H + r.val / sH) * sH + r.val % sH := by
              rw [Nat.add_mul, Nat.mul_assoc]; omega
            rw [h1']
          have hdm2 := div_mod_3 (a := ch.val * H + r.val / sH) hp col.isLt
          dsimp only at hdm2 ⊢
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (tensor_getElem_congr t1'
            (c2 := ch.val * H + r.val / sH) (r2 := r.val % sH) (w2 := col.val)
            (hc2 := mul_add_lt_mul ch.isLt hq) (hr2 := hp) (hw2 := col.isLt)
            (by rw [hFlat2]; exact hdm2.1) (by rw [hFlat2]; exact hdm2.2.1) (by rw [hFlat2]; exact hdm2.2.2)).trans ?_
          rw [hTr]
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hFlat0 : ((r.val % sH) * (cOut * H) + (ch.val * H + r.val / sH)) * W + col.val =
              (((r.val % sH) * cOut + ch.val) * H + r.val / sH) * W + col.val := by
            simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          have hdm0 := div_mod_3 (a := (r.val % sH) * cOut + ch.val) hq col.isLt
          exact tensor_getElem_congr tIn (by rw [hFlat0]; exact hdm0.1) (by rw [hFlat0]; exact hdm0.2.1) (by rw [hFlat0]; exact hdm0.2.2)

private theorem eval_s2dH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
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
  simp only [evalDagNodes] at hEv
  cases h0 : evalDagNode env (.reshape inId v0 { c := cIn, h := hOut * b, w := W } { c := cIn * hOut, h := b, w := W } false) with
  | none => simp [h0] at hEv
  | some env1 =>
    simp only [h0] at hEv
    cases h1 : evalDagNode env1 (.transpose v0 v1 { c := cIn * hOut, h := b, w := W } { c := b, h := cIn * hOut, w := W } #[0, 2, 1, 3]) with
    | none => simp [h1] at hEv
    | some env2 =>
      simp only [h1] at hEv
      cases h2 : evalDagNode env2 (.reshape v1 outId { c := b, h := cIn * hOut, w := W } { c := b * cIn, h := hOut, w := W } false) with
      | none => simp [h2] at hEv
      | some env3 =>
        simp only [h2] at hEv; cases hEv
        unfold evalDagNode at h0
        cases hLu0 : lookupDagVal env inId with
        | none => simp [hLu0] at h0
        | some p0 =>
          rcases p0 with ⟨d0, tIn⟩
          simp only [hLu0] at h0
          obtain ⟨⟨rfl, hCinPos, _, _, _⟩, h0s⟩ := option_dite_some h0; cases h0s
          obtain ⟨t0', t1', hLu1, hEnv2Eq, hTr⟩ := eval_transpose_0213 h1
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu1
          cases eq_of_heq hLu1.2
          subst hEnv2Eq
          unfold evalDagNode at h2
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte] at h2
          obtain ⟨⟨_, _, _, _, _⟩, h2s⟩ := option_dite_some h2; cases h2s
          refine ⟨tIn, _, _, _, rfl, rfl, fun ch r col => ?_⟩
          have hp : ch.val / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ ch.isLt)
          have hc0 : ch.val % cIn < cIn := Nat.mod_lt ch.val hCinPos
          have hMid : (ch.val % cIn) * hOut + r.val < cIn * hOut := mul_add_lt_mul hc0 r.isLt
          have hFlat2 : (ch.val * hOut + r.val) * W + col.val =
              ((ch.val / cIn) * (cIn * hOut) + ((ch.val % cIn) * hOut + r.val)) * W + col.val := by
            have hdm := Nat.div_add_mod ch.val cIn
            have hmc : cIn * (ch.val / cIn) = (ch.val / cIn) * cIn := Nat.mul_comm _ _
            have h1' : ch.val * hOut + r.val = (ch.val / cIn) * (cIn * hOut) + ((ch.val % cIn) * hOut + r.val) := by
              have h2' : ch.val = (ch.val / cIn) * cIn + ch.val % cIn := by omega
              calc ch.val * hOut + r.val
                  = ((ch.val / cIn) * cIn + ch.val % cIn) * hOut + r.val :=
                    congrArg (fun x => x * hOut + r.val) h2'
                _ = (ch.val / cIn) * (cIn * hOut) + ((ch.val % cIn) * hOut + r.val) := by
                    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            rw [h1']
          have hdm2 := div_mod_3 (a := ch.val / cIn) hMid col.isLt
          dsimp only at hdm2 ⊢
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (tensor_getElem_congr t1'
            (c2 := ch.val / cIn) (r2 := (ch.val % cIn) * hOut + r.val) (w2 := col.val)
            (hc2 := hp) (hr2 := hMid) (hw2 := col.isLt)
            (by rw [hFlat2]; exact hdm2.1) (by rw [hFlat2]; exact hdm2.2.1) (by rw [hFlat2]; exact hdm2.2.2)).trans ?_
          rw [hTr]
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hFlat0 : (((ch.val % cIn) * hOut + r.val) * b + ch.val / cIn) * W + col.val =
              ((ch.val % cIn) * (hOut * b) + (r.val * b + ch.val / cIn)) * W + col.val := by
            simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          have hy : r.val * b + ch.val / cIn < hOut * b := mul_add_lt_mul r.isLt hp
          have hdm0 := div_mod_3 (a := ch.val % cIn) hy col.isLt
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
    unfold lookupDagHwConcatInputs at hCat
    rw [hLu] at hCat
    cases hRest : lookupDagHwConcatInputs env 2 { c := C, h := H, w := W }
        (List.replicate k v) (List.replicate k { c := C, h := 1, w := W }) with
    | none => simp [hRest] at hCat
    | some rest =>
      simp only [hRest] at hCat
      obtain ⟨_, hSome⟩ := option_dite_some hCat; cases hSome
      unfold evalHwConcatPixel
      simp only [↓reduceIte]
      cases ax with
      | zero =>
        simp only [Nat.zero_lt_one, and_self, ↓reduceDIte]
      | succ ax' =>
        have hNC : ¬(ax' + 1 < 1 ∧ True ∧ True) := by omega
        simp only [hNC, ↓reduceDIte]
        exact lookup_eval_hwConcat_replicate_axis2 t hLu k rest hRest ch r col ax' (by omega)

private theorem eval_upsampleH_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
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
  simp only [evalDagNodes] at hEv
  cases h0 : evalDagNode env (.reshape inId v0 { c := C, h := H, w := W } { c := C * H, h := 1, w := W } false) with
  | none => simp [h0] at hEv
  | some env1 =>
    simp only [h0] at hEv
    cases h1 : evalDagNode env1 (.hwConcat (List.replicate sh v0) v1 (List.replicate sh { c := C * H, h := 1, w := W }) { c := C * H, h := sh, w := W } 2) with
    | none => simp [h1] at hEv
    | some env2 =>
      simp only [h1] at hEv
      cases h2 : evalDagNode env2 (.reshape v1 outId { c := C * H, h := sh, w := W } { c := C, h := H * sh, w := W } false) with
      | none => simp [h2] at hEv
      | some env3 =>
        simp only [h2] at hEv; cases hEv
        unfold evalDagNode at h0
        cases hLu0 : lookupDagVal env inId with
        | none => simp [hLu0] at h0
        | some p0 =>
          rcases p0 with ⟨d0, tIn⟩
          simp only [hLu0] at h0
          obtain ⟨⟨rfl, _, _, _, _⟩, h0s⟩ := option_dite_some h0; cases h0s
          dsimp only [evalDagNode] at h1
          split at h1
          · rename_i ts hCat
            simp only [Option.some.injEq] at h1
            subst h1
            unfold evalDagNode at h2
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte] at h2
            obtain ⟨⟨_, _, _, _, _⟩, h2s⟩ := option_dite_some h2; cases h2s
            refine ⟨tIn, _, _, _, rfl, rfl, fun ch r col => ?_⟩
            have hSHPos : 0 < sh := by omega
            have hq : r.val / sh < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H sh ▸ r.isLt)
            have hp : r.val % sh < sh := Nat.mod_lt r.val hSHPos
            have hFlat2 : (ch.val * (H * sh) + r.val) * W + col.val =
                ((ch.val * H + r.val / sh) * sh + r.val % sh) * W + col.val := by
              have hdm := Nat.div_add_mod r.val sh
              have hmc : sh * (r.val / sh) = (r.val / sh) * sh := Nat.mul_comm _ _
              have h1' : ch.val * (H * sh) + r.val = (ch.val * H + r.val / sh) * sh + r.val % sh := by
                rw [Nat.add_mul, Nat.mul_assoc]; omega
              rw [h1']
            have hdm2 := div_mod_3 (a := ch.val * H + r.val / sh) hp col.isLt
            dsimp only at hdm2 ⊢
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [lookup_eval_hwConcat_replicate_axis2 _ (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]; rfl) sh ts hCat
              _ _ _ _ (by rw [hFlat2, hdm2.2.1]; exact hp)]
            dsimp only
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hFlat0 : ((((ch.val * (H * sh) + r.val) * W + col.val) / (sh * W)) * 1 + 0) * W +
                (((ch.val * (H * sh) + r.val) * W + col.val) % (sh * W)) % W =
                (ch.val * H + r.val / sh) * W + col.val := by
              rw [hFlat2, hdm2.1, hdm2.2.2, Nat.mul_one, Nat.add_zero]
            have hdm0 := div_mod_3 (a := ch.val) hq col.isLt
            exact tensor_getElem_congr tIn (by rw [hFlat0]; exact hdm0.1) (by rw [hFlat0]; exact hdm0.2.1) (by rw [hFlat0]; exact hdm0.2.2)
          · cases h1

-- ============================================================================
-- 3. Single-Node Extractor Lemmas & Soundness of All 6 Spatial View Macro Validators
-- ============================================================================

private theorem asReshape?_eq_some {nd : DagAneNode} {inId outId : ValueId}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    (h : asReshape? nd = some (inId, outId, inDims, outDims, applyNorm)) :
    nd = .reshape inId outId inDims outDims applyNorm := by
  cases nd <;> simp [asReshape?] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem asTranspose?_eq_some {nd : DagAneNode} {inId outId : ValueId}
    {inDims outDims : TensorDims} {perm : Array Nat}
    (h : asTranspose? nd = some (inId, outId, inDims, outDims, perm)) :
    nd = .transpose inId outId inDims outDims perm := by
  cases nd <;> simp [asTranspose?] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem asHwConcat?_eq_some {nd : DagAneNode} {inIds : List ValueId} {outId : ValueId}
    {inDims : List TensorDims} {outDims : TensorDims} {axis : Nat}
    (h : asHwConcat? nd = some (inIds, outId, inDims, outDims, axis)) :
    nd = .hwConcat inIds outId inDims outDims axis := by
  cases nd <;> simp [asHwConcat?] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem withReshape_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : ValueId → ValueId → TensorDims → TensorDims → Bool → Except String β} {b : β}
    (h : withReshape err nd k = .ok b) :
    ∃ inId outId inDims outDims applyNorm,
      nd = .reshape inId outId inDims outDims applyNorm ∧
      k inId outId inDims outDims applyNorm = .ok b := by
  unfold withReshape at h
  cases hOpt : asReshape? nd with
  | none => simp [hOpt] at h
  | some x =>
    rcases x with ⟨inId, outId, inDims, outDims, applyNorm⟩
    simp only [hOpt] at h
    exact ⟨inId, outId, inDims, outDims, applyNorm, asReshape?_eq_some hOpt, h⟩

private theorem withTranspose_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : ValueId → ValueId → TensorDims → TensorDims → Array Nat → Except String β} {b : β}
    (h : withTranspose err nd k = .ok b) :
    ∃ inId outId inDims outDims perm,
      nd = .transpose inId outId inDims outDims perm ∧
      k inId outId inDims outDims perm = .ok b := by
  unfold withTranspose at h
  cases hOpt : asTranspose? nd with
  | none => simp [hOpt] at h
  | some x =>
    rcases x with ⟨inId, outId, inDims, outDims, perm⟩
    simp only [hOpt] at h
    exact ⟨inId, outId, inDims, outDims, perm, asTranspose?_eq_some hOpt, h⟩

private theorem withHwConcat_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : List ValueId → ValueId → List TensorDims → TensorDims → Nat → Except String β} {b : β}
    (h : withHwConcat err nd k = .ok b) :
    ∃ inIds outId inDims outDims axis,
      nd = .hwConcat inIds outId inDims outDims axis ∧
      k inIds outId inDims outDims axis = .ok b := by
  unfold withHwConcat at h
  cases hOpt : asHwConcat? nd with
  | none => simp [hOpt] at h
  | some x =>
    rcases x with ⟨inIds, outId, inDims, outDims, axis⟩
    simp only [hOpt] at h
    exact ⟨inIds, outId, inDims, outDims, axis, asHwConcat?_eq_some hOpt, h⟩

private theorem validateD2sH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateD2sH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateD2sH at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fN0, rfl, hV0⟩ := withReshape_ok hVal
  obtain ⟨fIn1, fV1, fD1In, fD1, fP1, rfl, hV1⟩ := withTranspose_ok hV0
  obtain ⟨fIn2, fOut, fD2In, fOutD, fN2, rfl, hV2⟩ := withReshape_ok hV1
  obtain ⟨tIn0, tV0, tInD, tD0, tN0, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨tIn1, tV1, tD1In, tD1, tP1, rfl, hV4⟩ := withTranspose_ok hV3
  obtain ⟨tIn2, tOut, tD2In, tOutD, tN2, rfl, hV5⟩ := withReshape_ok hV4
  have h1 := except_ite_throw_ok hV5
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV0 = fIn1 ∧ tV0 = tIn1 ∧ fV1 = tV1 ∧ fV1 = fIn2 ∧ tV1 = tIn2 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2.symm, this.1.1.1.1.2.symm,
           this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact this
  have hNorms : fN0 = false ∧ tN0 = false ∧ fN2 = false ∧ tN2 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hPerms : fP1 = #[0, 2, 1, 3] ∧ tP1 = #[0, 2, 1, 3] := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact this
  rcases hPerms with ⟨rfl, rfl⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h4; cases h4.2
  | some inSt =>
    rw [hLu] at h4; have h4b := except_bind_pure_ok h4.2
    cases inSt with
    | broadcast1x1 => cases h4b
    | constAnchor => cases h4b
    | spatial yIn xIn =>
      have h5 := except_ite_throw_ok h4b
      have h6 := except_ite_throw_ok h5.2
      have h7 := except_ite_prop_throw_ok h6.2
      have h8 := except_ite_throw_ok h7.2
      have hPure := except_pure_ok h8.2; subst hPure
      let cOut := fOutD.c
      let sH := fOutD.h / yIn.fullDim
      have hSH : 2 ≤ sH := by omega
      have hDims :
          fInD = { c := sH * cOut, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := sH, h := cOut * yIn.fullDim, w := xIn.fullDim } ∧
          fD1In = { c := sH, h := cOut * yIn.fullDim, w := xIn.fullDim } ∧
          fD1 = { c := cOut * yIn.fullDim, h := sH, w := xIn.fullDim } ∧
          fD2In = { c := cOut * yIn.fullDim, h := sH, w := xIn.fullDim } ∧
          fOutD = { c := cOut, h := yIn.fullDim * sH, w := xIn.fullDim } ∧
          tInD = { c := sH * cOut, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := sH, h := cOut * yIn.tileDim, w := xIn.tileDim } ∧
          tD1In = { c := sH, h := cOut * yIn.tileDim, w := xIn.tileDim } ∧
          tD1 = { c := cOut * yIn.tileDim, h := sH, w := xIn.tileDim } ∧
          tD2In = { c := cOut * yIn.tileDim, h := sH, w := xIn.tileDim } ∧
          tOutD = { c := cOut, h := yIn.tileDim * sH, w := xIn.tileDim } := by
        have := h8.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.2,
               this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDims with ⟨hFIn, hFD0, hFD1I, hFD1, hFD2I, hFOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, hFD2I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, hTD2I, hTOut] at hT
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_d2sH_3nodes hSH hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_d2sH_3nodes hSH hT
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hYUpInv, hYUpStep⟩ := scaleUpAxis_sound hInM.1 hSH
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv hFresh.1 hFresh.2 ⟨hYUpInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      obtain ⟨hyDivLo, hyDivHi, hySubDiv, hySubMod⟩ := hYUpStep y hyLo hyHi
      dsimp only [scaleUpAxis] at hyT ⊢
      rw [hTPix ⟨ch, hchT⟩ ⟨y - yIn.origin * sH, hyT⟩ ⟨x - xIn.origin, hxT⟩,
          hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
      have hInEq := hInPix ((y % sH) * cOut + ch) (y / sH) x
        (mul_add_lt_mul (Nat.mod_lt y (by omega)) hchF)
        (mul_add_lt_mul (Nat.mod_lt y (by omega)) hchT)
        hyDivLo hyDivHi hxLo hxHi
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyF)) hxF
        (by rw [← hySubDiv]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sH ▸ hyT)) hxT
      exact (tensor_getElem_congr tInT (by rw [hySubMod]) hySubDiv rfl).trans hInEq

private theorem validateS2dH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateS2dH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateS2dH at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fN0, rfl, hV0⟩ := withReshape_ok hVal
  obtain ⟨fIn1, fV1, fD1In, fD1, fP1, rfl, hV1⟩ := withTranspose_ok hV0
  obtain ⟨fIn2, fOut, fD2In, fOutD, fN2, rfl, hV2⟩ := withReshape_ok hV1
  obtain ⟨tIn0, tV0, tInD, tD0, tN0, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨tIn1, tV1, tD1In, tD1, tP1, rfl, hV4⟩ := withTranspose_ok hV3
  obtain ⟨tIn2, tOut, tD2In, tOutD, tN2, rfl, hV5⟩ := withReshape_ok hV4
  have h1 := except_ite_throw_ok hV5
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV0 = fIn1 ∧ tV0 = tIn1 ∧ fV1 = tV1 ∧ fV1 = fIn2 ∧ tV1 = tIn2 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2.symm, this.1.1.1.1.2.symm,
           this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact this
  have hNorms : fN0 = false ∧ tN0 = false ∧ fN2 = false ∧ tN2 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hPerms : fP1 = #[0, 2, 1, 3] ∧ tP1 = #[0, 2, 1, 3] := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact this
  rcases hPerms with ⟨rfl, rfl⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h4; cases h4.2
  | some inSt =>
    rw [hLu] at h4; have h4b := except_bind_pure_ok h4.2
    cases inSt with
    | broadcast1x1 => cases h4b
    | constAnchor => cases h4b
    | spatial yIn xIn =>
      have h5 := except_ite_throw_ok h4b
      have h6 := except_ite_throw_ok h5.2
      obtain ⟨yOut, hDown, hAfter⟩ := except_bind_ok h6.2
      have h7 := except_ite_throw_ok hAfter
      have hPure := except_pure_ok h7.2; subst hPure
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      let cIn := fInD.c
      let b := yIn.fullDim / fOutD.h
      have hCInPos : 0 < cIn := by
        have := h5.1; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this; omega
      obtain ⟨hYOutInv, hB, hFullMod, hTileMod, _, hYOutFull, hYOutTile, _, _, _, hYDownStep⟩ :=
        scaleDownAxis_sound hInM.1 hDown
      have hFullHEq : yIn.fullDim = yOut.fullDim * b := by
        rw [hYOutFull]; have hdm := Nat.div_add_mod yIn.fullDim b; rw [hFullMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hTileHEq : yIn.tileDim = yOut.tileDim * b := by
        rw [hYOutTile]; have hdm := Nat.div_add_mod yIn.tileDim b; rw [hTileMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hDims :
          fInD = { c := cIn, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := cIn * yOut.fullDim, h := b, w := xIn.fullDim } ∧
          fD1In = { c := cIn * yOut.fullDim, h := b, w := xIn.fullDim } ∧
          fD1 = { c := b, h := cIn * yOut.fullDim, w := xIn.fullDim } ∧
          fD2In = { c := b, h := cIn * yOut.fullDim, w := xIn.fullDim } ∧
          fOutD = { c := b * cIn, h := yOut.fullDim, w := xIn.fullDim } ∧
          tInD = { c := cIn, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := cIn * yOut.tileDim, h := b, w := xIn.tileDim } ∧
          tD1In = { c := cIn * yOut.tileDim, h := b, w := xIn.tileDim } ∧
          tD1 = { c := b, h := cIn * yOut.tileDim, w := xIn.tileDim } ∧
          tD2In = { c := b, h := cIn * yOut.tileDim, w := xIn.tileDim } ∧
          tOutD = { c := b * cIn, h := yOut.tileDim, w := xIn.tileDim } := by
        have := h7.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.2,
               this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDims with ⟨hFIn, hFD0, hFD1I, hFD1, hFD2I, hFOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, hFD2I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, hTD2I, hTOut] at hT
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_s2dH_3nodes hB hFullHEq hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_s2dH_3nodes hB hTileHEq hT
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv hFresh.1 hFresh.2 ⟨hYOutInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      have hp : ch / cIn < b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hchF)
      obtain ⟨hyInLo, hyInHi, hyInSub⟩ := hYDownStep y (ch / cIn) hyLo hyHi hp
      rw [hTPix ⟨ch, hchT⟩ ⟨y - yOut.origin, hyT⟩ ⟨x - xIn.origin, hxT⟩,
          hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
      have hc0 : ch % cIn < cIn := Nat.mod_lt ch hCInPos
      have hyInFull : y * b + ch / cIn < yIn.fullDim := by rw [hFullHEq]; exact mul_add_lt_mul hyF hp
      have hyInTile : (y * b + ch / cIn) - yIn.origin < yIn.tileDim := by
        rw [← hyInSub, hTileHEq]; exact mul_add_lt_mul hyT hp
      have hInEq := hInPix (ch % cIn) (y * b + ch / cIn) x hc0 hc0 hyInLo hyInHi hxLo hxHi hyInFull hxF hyInTile hxT
      exact (tensor_getElem_congr tInT rfl hyInSub rfl).trans hInEq

private theorem validateUpsampleH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateUpsampleH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateUpsampleH at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fN0, rfl, hV0⟩ := withReshape_ok hVal
  obtain ⟨fInIds, fV1, fCatInDs, fD1, fAx, rfl, hV1⟩ := withHwConcat_ok hV0
  obtain ⟨fIn2, fOut, fD2In, fOutD, fN2, rfl, hV2⟩ := withReshape_ok hV1
  obtain ⟨tIn0, tV0, tInD, tD0, tN0, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨tInIds, tV1, tCatInDs, tD1, tAx, rfl, hV4⟩ := withHwConcat_ok hV3
  obtain ⟨tIn2, tOut, tD2In, tOutD, tN2, rfl, hV5⟩ := withReshape_ok hV4
  have h1 := except_ite_throw_ok hV5
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have h5 := except_ite_throw_ok h4.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV1 = tV1 ∧ fV1 = fIn2 ∧ tV1 = tIn2 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact this
  have hNorms : fN0 = false ∧ tN0 = false ∧ fN2 = false ∧ tN2 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hAxes : fAx = 2 ∧ tAx = 2 := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact this
  rcases hAxes with ⟨rfl, rfl⟩
  let sh := fInIds.length
  have hSHRep : 2 ≤ sh ∧ fInIds = List.replicate sh fV0 ∧ tInIds = List.replicate sh fV0 := by
    have := h5.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at this
    exact ⟨by omega, this.1.2, this.2⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h5; cases h5.2
  | some inSt =>
    rw [hLu] at h5; have h5b := except_bind_pure_ok h5.2
    cases inSt with
    | broadcast1x1 => cases h5b
    | constAnchor => cases h5b
    | spatial yIn xIn =>
      have h6 := except_ite_throw_ok h5b
      have h7 := except_ite_throw_ok h6.2
      have hPure := except_pure_ok h7.2; subst hPure
      let c := fInD.c
      have hDims :
          fInD = { c := c, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := c * yIn.fullDim, h := 1, w := xIn.fullDim } ∧
          fCatInDs = List.replicate sh { c := c * yIn.fullDim, h := 1, w := xIn.fullDim } ∧
          fD1 = { c := c * yIn.fullDim, h := sh, w := xIn.fullDim } ∧
          fD2In = { c := c * yIn.fullDim, h := sh, w := xIn.fullDim } ∧
          fOutD = { c := c, h := yIn.fullDim * sh, w := xIn.fullDim } ∧
          tInD = { c := c, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := c * yIn.tileDim, h := 1, w := xIn.tileDim } ∧
          tCatInDs = List.replicate sh { c := c * yIn.tileDim, h := 1, w := xIn.tileDim } ∧
          tD1 = { c := c * yIn.tileDim, h := sh, w := xIn.tileDim } ∧
          tD2In = { c := c * yIn.tileDim, h := sh, w := xIn.tileDim } ∧
          tOutD = { c := c, h := yIn.tileDim * sh, w := xIn.tileDim } := by
        have := h7.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.2,
               this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDims with ⟨hFIn, hFD0, hFCat, hFD1, hFD2I, hFOut, hTIn, hTD0, hTCat, hTD1, hTD2I, hTOut⟩
      rw [hFIn, hFD0, hSHRep.2.1, hFCat, hFD1, hFD2I, hFOut] at hF
      rw [hTIn, hTD0, hSHRep.2.2, hTCat, hTD1, hTD2I, hTOut] at hT
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_upsampleH_3nodes hSHRep.1 hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_upsampleH_3nodes hSHRep.1 hT
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hYUpInv, hYUpStep⟩ := scaleUpAxis_sound hInM.1 hSHRep.1
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv hFresh.1 hFresh.2 ⟨hYUpInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      obtain ⟨hyDivLo, hyDivHi, hySubDiv, _⟩ := hYUpStep y hyLo hyHi
      dsimp only [scaleUpAxis] at hyT ⊢
      rw [hTPix ⟨ch, hchT⟩ ⟨y - yIn.origin * sh, hyT⟩ ⟨x - xIn.origin, hxT⟩,
          hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
      have hInEq := hInPix ch (y / sh) x hchF hchT hyDivLo hyDivHi hxLo hxHi
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyF)) hxF
        (by rw [← hySubDiv]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sh ▸ hyT)) hxT
      exact (tensor_getElem_congr tInT rfl hySubDiv rfl).trans hInEq

private theorem eval_wrap_W5_split {env env' : DagEnv} {n0 n1 n2 n3 n4 : DagAneNode}
    (hEv : evalDagNodes env [n0, n1, n2, n3, n4] = some env') :
    ∃ env1 env4,
      evalDagNode env n0 = some env1 ∧
      evalDagNodes env1 [n1, n2, n3] = some env4 ∧
      evalDagNode env4 n4 = some env' := by
  simp only [evalDagNodes] at hEv
  cases h0 : evalDagNode env n0 with
  | none => simp [h0] at hEv
  | some e1 =>
    simp only [h0] at hEv
    cases h1 : evalDagNode e1 n1 with
    | none => simp [h1] at hEv
    | some e2 =>
      simp only [h1] at hEv
      cases h2 : evalDagNode e2 n2 with
      | none => simp [h2] at hEv
      | some e3 =>
        simp only [h2] at hEv
        cases h3 : evalDagNode e3 n3 with
        | none => simp [h3] at hEv
        | some e4 =>
          simp only [h3] at hEv
          cases h4 : evalDagNode e4 n4 with
          | none => simp [h4] at hEv
          | some e5 =>
            simp only [h4, Option.some.injEq] at hEv
            subst hEv
            exact ⟨e1, e4, rfl, by simp [evalDagNodes, h1, h2, h3], h4⟩

private theorem validateD2sW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateD2sW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateD2sW at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fP0, rfl, hV0⟩ := withTranspose_ok hVal
  obtain ⟨fIn1, fV1, fD1In, fD1, fN1, rfl, hV1⟩ := withReshape_ok hV0
  obtain ⟨fIn2, fV2, fD2In, fD2, fP2, rfl, hV2⟩ := withTranspose_ok hV1
  obtain ⟨fIn3, fV3, fD3In, fD3, fN3, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨fIn4, fOut, fD4In, fOutD, fP4, rfl, hV4⟩ := withTranspose_ok hV3
  obtain ⟨tIn0, tV0, tInD, tD0, tP0, rfl, hV5⟩ := withTranspose_ok hV4
  obtain ⟨tIn1, tV1, tD1In, tD1, tN1, rfl, hV6⟩ := withReshape_ok hV5
  obtain ⟨tIn2, tV2, tD2In, tD2, tP2, rfl, hV7⟩ := withTranspose_ok hV6
  obtain ⟨tIn3, tV3, tD3In, tD3, tN3, rfl, hV8⟩ := withReshape_ok hV7
  obtain ⟨tIn4, tOut, tD4In, tOutD, tP4, rfl, hV9⟩ := withTranspose_ok hV8
  have h1 := except_ite_throw_ok hV9
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV0 = fIn1 ∧ tV0 = tIn1 ∧ fV1 = tV1 ∧ fV1 = fIn2 ∧ tV1 = tIn2 ∧
      fV2 = tV2 ∧ fV2 = fIn3 ∧ tV2 = tIn3 ∧ fV3 = tV3 ∧ fV3 = fIn4 ∧ tV3 = tIn4 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.2.symm,
           this.1.1.1.1.1.1.1.1.1.1.2.symm, this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2.symm, this.1.1.1.1.1.1.1.2.symm,
           this.1.1.1.1.1.1.2, this.1.1.1.1.1.2.symm, this.1.1.1.1.2.symm, this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none ∧
      lookupTileState stEnv fV2 = none ∧ lookupTileState stEnv fV3 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hNorms : fN1 = false ∧ tN1 = false ∧ fN3 = false ∧ tN3 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hPerms : fP0 = #[0, 1, 3, 2] ∧ tP0 = #[0, 1, 3, 2] ∧
      fP2 = #[0, 2, 1, 3] ∧ tP2 = #[0, 2, 1, 3] ∧
      fP4 = #[0, 1, 3, 2] ∧ tP4 = #[0, 1, 3, 2] := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  rcases hPerms with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h4; cases h4.2
  | some inSt =>
    rw [hLu] at h4; have h4b := except_bind_pure_ok h4.2
    cases inSt with
    | broadcast1x1 => cases h4b
    | constAnchor => cases h4b
    | spatial yIn xIn =>
      have h5 := except_ite_throw_ok h4b
      have h6 := except_ite_throw_ok h5.2
      have h7 := except_ite_prop_throw_ok h6.2
      have h8 := except_ite_throw_ok h7.2
      have hPure := except_pure_ok h8.2; subst hPure
      let c1 := fOutD.c
      let sW := fOutD.w / xIn.fullDim
      have hSW : 2 ≤ sW := by omega
      have hDimsF :
          fInD = { c := sW * c1, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := sW * c1, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1In = { c := sW * c1, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1 = { c := sW, h := c1 * xIn.fullDim, w := yIn.fullDim } ∧
          fD2In = { c := sW, h := c1 * xIn.fullDim, w := yIn.fullDim } ∧
          fD2 = { c := c1 * xIn.fullDim, h := sW, w := yIn.fullDim } ∧
          fD3In = { c := c1 * xIn.fullDim, h := sW, w := yIn.fullDim } ∧
          fD3 = { c := c1, h := xIn.fullDim * sW, w := yIn.fullDim } ∧
          fD4In = { c := c1, h := xIn.fullDim * sW, w := yIn.fullDim } ∧
          fOutD = { c := c1, h := yIn.fullDim, w := xIn.fullDim * sW } := by
        have := h8.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        have hf := this.1.1.1.1.1.1.1.1.1.1
        exact ⟨hf.1.1.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.2,
               hf.1.1.1.1.1.2, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
      have hDimsT :
          tInD = { c := sW * c1, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := sW * c1, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1In = { c := sW * c1, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1 = { c := sW, h := c1 * xIn.tileDim, w := yIn.tileDim } ∧
          tD2In = { c := sW, h := c1 * xIn.tileDim, w := yIn.tileDim } ∧
          tD2 = { c := c1 * xIn.tileDim, h := sW, w := yIn.tileDim } ∧
          tD3In = { c := c1 * xIn.tileDim, h := sW, w := yIn.tileDim } ∧
          tD3 = { c := c1, h := xIn.tileDim * sW, w := yIn.tileDim } ∧
          tD4In = { c := c1, h := xIn.tileDim * sW, w := yIn.tileDim } ∧
          tOutD = { c := c1, h := yIn.tileDim, w := xIn.tileDim * sW } := by
        have := h8.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDimsF with ⟨hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I, hFOut⟩
      rcases hDimsT with ⟨hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I, hTOut] at hT
      obtain ⟨fE1, fE4, hF0, hFMid, hF4⟩ := eval_wrap_W5_split hF
      obtain ⟨tE1, tE4, hT0, hTMid, hT4⟩ := eval_wrap_W5_split hT
      obtain ⟨fInT, fT0, hFLu, hFE1Eq, hFTr0⟩ := eval_transpose_0132 hF0
      obtain ⟨tInT, tT0, hTLu, hTE1Eq, hTTr0⟩ := eval_transpose_0132 hT0
      subst hFE1Eq; subst hTE1Eq
      obtain ⟨fT0', fv1, fv2, fT3, hFLu0, hFE4Eq, hFMidPix⟩ := eval_d2sH_3nodes hSW hFMid
      obtain ⟨tT0', tv1, tv2, tT3, hTLu0, hTE4Eq, hTMidPix⟩ := eval_d2sH_3nodes hSW hTMid
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu0 hTLu0
      cases eq_of_heq hFLu0.2; cases eq_of_heq hTLu0.2
      subst hFE4Eq; subst hTE4Eq
      obtain ⟨fT3', fOutT, hFLu3, rfl, hFTr4⟩ := eval_transpose_0132 hF4
      obtain ⟨tT3', tOutT, hTLu3, rfl, hTTr4⟩ := eval_transpose_0132 hT4
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu3 hTLu3
      cases eq_of_heq hFLu3.2; cases eq_of_heq hTLu3.2
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hXUpInv, hXUpStep⟩ := scaleUpAxis_sound hInM.2.1 hSW
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip4 hInv hFresh.1 hFresh.2.1 hFresh.2.2.1 hFresh.2.2.2
        ⟨hInM.1, hXUpInv, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      obtain ⟨hxDivLo, hxDivHi, hxSubDiv, hxSubMod⟩ := hXUpStep x hxLo hxHi
      dsimp only [scaleUpAxis] at hxT ⊢
      rw [hTTr4 ⟨ch, hchT⟩ ⟨y - yIn.origin, hyT⟩ ⟨x - xIn.origin * sW, hxT⟩,
          hTMidPix ⟨ch, hchT⟩ ⟨x - xIn.origin * sW, hxT⟩ ⟨y - yIn.origin, hyT⟩,
          hTTr0,
          hFTr4 ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩,
          hFMidPix ⟨ch, hchF⟩ ⟨x, hxF⟩ ⟨y, hyF⟩,
          hFTr0]
      have hInEq := hInPix ((x % sW) * c1 + ch) y (x / sW)
        (mul_add_lt_mul (Nat.mod_lt x (by omega)) hchF)
        (mul_add_lt_mul (Nat.mod_lt x (by omega)) hchT)
        hyLo hyHi hxDivLo hxDivHi
        hyF (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxF))
        hyT (by rw [← hxSubDiv]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm xIn.tileDim sW ▸ hxT))
      exact (tensor_getElem_congr tInT (by rw [hxSubMod]) rfl hxSubDiv).trans hInEq

private theorem validateS2dW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateS2dW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateS2dW at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fP0, rfl, hV0⟩ := withTranspose_ok hVal
  obtain ⟨fIn1, fV1, fD1In, fD1, fN1, rfl, hV1⟩ := withReshape_ok hV0
  obtain ⟨fIn2, fV2, fD2In, fD2, fP2, rfl, hV2⟩ := withTranspose_ok hV1
  obtain ⟨fIn3, fV3, fD3In, fD3, fN3, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨fIn4, fOut, fD4In, fOutD, fP4, rfl, hV4⟩ := withTranspose_ok hV3
  obtain ⟨tIn0, tV0, tInD, tD0, tP0, rfl, hV5⟩ := withTranspose_ok hV4
  obtain ⟨tIn1, tV1, tD1In, tD1, tN1, rfl, hV6⟩ := withReshape_ok hV5
  obtain ⟨tIn2, tV2, tD2In, tD2, tP2, rfl, hV7⟩ := withTranspose_ok hV6
  obtain ⟨tIn3, tV3, tD3In, tD3, tN3, rfl, hV8⟩ := withReshape_ok hV7
  obtain ⟨tIn4, tOut, tD4In, tOutD, tP4, rfl, hV9⟩ := withTranspose_ok hV8
  have h1 := except_ite_throw_ok hV9
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV0 = fIn1 ∧ tV0 = tIn1 ∧ fV1 = tV1 ∧ fV1 = fIn2 ∧ tV1 = tIn2 ∧
      fV2 = tV2 ∧ fV2 = fIn3 ∧ tV2 = tIn3 ∧ fV3 = tV3 ∧ fV3 = fIn4 ∧ tV3 = tIn4 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.2.symm,
           this.1.1.1.1.1.1.1.1.1.1.2.symm, this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2.symm, this.1.1.1.1.1.1.1.2.symm,
           this.1.1.1.1.1.1.2, this.1.1.1.1.1.2.symm, this.1.1.1.1.2.symm, this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none ∧
      lookupTileState stEnv fV2 = none ∧ lookupTileState stEnv fV3 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hNorms : fN1 = false ∧ tN1 = false ∧ fN3 = false ∧ tN3 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hPerms : fP0 = #[0, 1, 3, 2] ∧ tP0 = #[0, 1, 3, 2] ∧
      fP2 = #[0, 2, 1, 3] ∧ tP2 = #[0, 2, 1, 3] ∧
      fP4 = #[0, 1, 3, 2] ∧ tP4 = #[0, 1, 3, 2] := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  rcases hPerms with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h4; cases h4.2
  | some inSt =>
    rw [hLu] at h4; have h4b := except_bind_pure_ok h4.2
    cases inSt with
    | broadcast1x1 => cases h4b
    | constAnchor => cases h4b
    | spatial yIn xIn =>
      have h5 := except_ite_throw_ok h4b
      have h6 := except_ite_throw_ok h5.2
      obtain ⟨xOut, hDown, hAfter⟩ := except_bind_ok h6.2
      have h7 := except_ite_throw_ok hAfter
      have hPure := except_pure_ok h7.2; subst hPure
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      let cIn := fInD.c
      let b := xIn.fullDim / fOutD.w
      have hCInPos : 0 < cIn := by
        have := h5.1; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this; omega
      obtain ⟨hXOutInv, hB, hFullMod, hTileMod, _, hXOutFull, hXOutTile, _, _, _, hXDownStep⟩ :=
        scaleDownAxis_sound hInM.2.1 hDown
      have hFullWEq : xIn.fullDim = xOut.fullDim * b := by
        rw [hXOutFull]; have hdm := Nat.div_add_mod xIn.fullDim b; rw [hFullMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hTileWEq : xIn.tileDim = xOut.tileDim * b := by
        rw [hXOutTile]; have hdm := Nat.div_add_mod xIn.tileDim b; rw [hTileMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hDimsF :
          fInD = { c := cIn, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := cIn, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1In = { c := cIn, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1 = { c := cIn * xOut.fullDim, h := b, w := yIn.fullDim } ∧
          fD2In = { c := cIn * xOut.fullDim, h := b, w := yIn.fullDim } ∧
          fD2 = { c := b, h := cIn * xOut.fullDim, w := yIn.fullDim } ∧
          fD3In = { c := b, h := cIn * xOut.fullDim, w := yIn.fullDim } ∧
          fD3 = { c := b * cIn, h := xOut.fullDim, w := yIn.fullDim } ∧
          fD4In = { c := b * cIn, h := xOut.fullDim, w := yIn.fullDim } ∧
          fOutD = { c := b * cIn, h := yIn.fullDim, w := xOut.fullDim } := by
        have := h7.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        have hf := this.1.1.1.1.1.1.1.1.1.1
        exact ⟨hf.1.1.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.2,
               hf.1.1.1.1.1.2, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
      have hDimsT :
          tInD = { c := cIn, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := cIn, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1In = { c := cIn, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1 = { c := cIn * xOut.tileDim, h := b, w := yIn.tileDim } ∧
          tD2In = { c := cIn * xOut.tileDim, h := b, w := yIn.tileDim } ∧
          tD2 = { c := b, h := cIn * xOut.tileDim, w := yIn.tileDim } ∧
          tD3In = { c := b, h := cIn * xOut.tileDim, w := yIn.tileDim } ∧
          tD3 = { c := b * cIn, h := xOut.tileDim, w := yIn.tileDim } ∧
          tD4In = { c := b * cIn, h := xOut.tileDim, w := yIn.tileDim } ∧
          tOutD = { c := b * cIn, h := yIn.tileDim, w := xOut.tileDim } := by
        have := h7.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDimsF with ⟨hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I, hFOut⟩
      rcases hDimsT with ⟨hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I, hTOut] at hT
      obtain ⟨fE1, fE4, hF0, hFMid, hF4⟩ := eval_wrap_W5_split hF
      obtain ⟨tE1, tE4, hT0, hTMid, hT4⟩ := eval_wrap_W5_split hT
      obtain ⟨fInT, fT0, hFLu, hFE1Eq, hFTr0⟩ := eval_transpose_0132 hF0
      obtain ⟨tInT, tT0, hTLu, hTE1Eq, hTTr0⟩ := eval_transpose_0132 hT0
      subst hFE1Eq; subst hTE1Eq
      obtain ⟨fT0', fv1, fv2, fT3, hFLu0, hFE4Eq, hFMidPix⟩ := eval_s2dH_3nodes hB hFullWEq hFMid
      obtain ⟨tT0', tv1, tv2, tT3, hTLu0, hTE4Eq, hTMidPix⟩ := eval_s2dH_3nodes hB hTileWEq hTMid
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu0 hTLu0
      cases eq_of_heq hFLu0.2; cases eq_of_heq hTLu0.2
      subst hFE4Eq; subst hTE4Eq
      obtain ⟨fT3', fOutT, hFLu3, rfl, hFTr4⟩ := eval_transpose_0132 hF4
      obtain ⟨tT3', tOutT, hTLu3, rfl, hTTr4⟩ := eval_transpose_0132 hT4
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu3 hTLu3
      cases eq_of_heq hFLu3.2; cases eq_of_heq hTLu3.2
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip4 hInv hFresh.1 hFresh.2.1 hFresh.2.2.1 hFresh.2.2.2
        ⟨hInM.1, hXOutInv, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      have hp : ch / cIn < b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hchF)
      obtain ⟨hxInLo, hxInHi, hxInSub⟩ := hXDownStep x (ch / cIn) hxLo hxHi hp
      rw [hTTr4 ⟨ch, hchT⟩ ⟨y - yIn.origin, hyT⟩ ⟨x - xOut.origin, hxT⟩,
          hTMidPix ⟨ch, hchT⟩ ⟨x - xOut.origin, hxT⟩ ⟨y - yIn.origin, hyT⟩,
          hTTr0,
          hFTr4 ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩,
          hFMidPix ⟨ch, hchF⟩ ⟨x, hxF⟩ ⟨y, hyF⟩,
          hFTr0]
      have hc0 : ch % cIn < cIn := Nat.mod_lt ch hCInPos
      have hxInFull : x * b + ch / cIn < xIn.fullDim := by rw [hFullWEq]; exact mul_add_lt_mul hxF hp
      have hxInTile : (x * b + ch / cIn) - xIn.origin < xIn.tileDim := by
        rw [← hxInSub, hTileWEq]; exact mul_add_lt_mul hxT hp
      have hInEq := hInPix (ch % cIn) y (x * b + ch / cIn) hc0 hc0 hyLo hyHi hxInLo hxInHi hyF hxInFull hyT hxInTile
      exact (tensor_getElem_congr tInT rfl rfl hxInSub).trans hInEq

private theorem validateUpsampleW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateUpsampleW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateUpsampleW at hVal
  obtain ⟨fIn0, fV0, fInD, fD0, fP0, rfl, hV0⟩ := withTranspose_ok hVal
  obtain ⟨fIn1, fV1, fD1In, fD1, fN1, rfl, hV1⟩ := withReshape_ok hV0
  obtain ⟨fInIds, fV2, fCatInDs, fD2, fAx, rfl, hV2⟩ := withHwConcat_ok hV1
  obtain ⟨fIn3, fV3, fD3In, fD3, fN3, rfl, hV3⟩ := withReshape_ok hV2
  obtain ⟨fIn4, fOut, fD4In, fOutD, fP4, rfl, hV4⟩ := withTranspose_ok hV3
  obtain ⟨tIn0, tV0, tInD, tD0, tP0, rfl, hV5⟩ := withTranspose_ok hV4
  obtain ⟨tIn1, tV1, tD1In, tD1, tN1, rfl, hV6⟩ := withReshape_ok hV5
  obtain ⟨tInIds, tV2, tCatInDs, tD2, tAx, rfl, hV7⟩ := withHwConcat_ok hV6
  obtain ⟨tIn3, tV3, tD3In, tD3, tN3, rfl, hV8⟩ := withReshape_ok hV7
  obtain ⟨tIn4, tOut, tD4In, tOutD, tP4, rfl, hV9⟩ := withTranspose_ok hV8
  have h1 := except_ite_throw_ok hV9
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have h5 := except_ite_throw_ok h4.2
  have h6 := except_ite_throw_ok h5.2
  have hIds : fIn0 = tIn0 ∧ fV0 = tV0 ∧ fV0 = fIn1 ∧ tV0 = tIn1 ∧ fV1 = tV1 ∧ fV2 = tV2 ∧
      fV2 = fIn3 ∧ tV2 = tIn3 ∧ fV3 = tV3 ∧ fV3 = fIn4 ∧ tV3 = tIn4 ∧ fOut = tOut := by
    have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.2.symm,
           this.1.1.1.1.1.1.1.1.2.symm, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
           this.1.1.1.1.1.2.symm, this.1.1.1.1.2.symm, this.1.1.1.2, this.1.1.2.symm, this.1.2.symm, this.2⟩
  rcases hIds with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFresh : lookupTileState stEnv fV0 = none ∧ lookupTileState stEnv fV1 = none ∧
      lookupTileState stEnv fV2 = none ∧ lookupTileState stEnv fV3 = none := by
    have := h2.1; simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hNorms : fN1 = false ∧ tN1 = false ∧ fN3 = false ∧ tN3 = false := by
    have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hNorms with ⟨rfl, rfl, rfl, rfl⟩
  have hAxes : fAx = 2 ∧ tAx = 2 := by
    have := h4.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact this
  rcases hAxes with ⟨rfl, rfl⟩
  have hPerms : fP0 = #[0, 1, 3, 2] ∧ tP0 = #[0, 1, 3, 2] ∧ fP4 = #[0, 1, 3, 2] ∧ tP4 = #[0, 1, 3, 2] := by
    have := h5.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  rcases hPerms with ⟨rfl, rfl, rfl, rfl⟩
  let sw := fInIds.length
  have hSWRep : 2 ≤ sw ∧ fInIds = List.replicate sw fV1 ∧ tInIds = List.replicate sw fV1 := by
    have := h6.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at this
    exact ⟨by omega, this.1.2, this.2⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at h6; cases h6.2
  | some inSt =>
    rw [hLu] at h6; have h6b := except_bind_pure_ok h6.2
    cases inSt with
    | broadcast1x1 => cases h6b
    | constAnchor => cases h6b
    | spatial yIn xIn =>
      have h7 := except_ite_throw_ok h6b
      have h8 := except_ite_throw_ok h7.2
      have hPure := except_pure_ok h8.2; subst hPure
      let c := fInD.c
      have hDimsF :
          fInD = { c := c, h := yIn.fullDim, w := xIn.fullDim } ∧
          fD0 = { c := c, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1In = { c := c, h := xIn.fullDim, w := yIn.fullDim } ∧
          fD1 = { c := c * xIn.fullDim, h := 1, w := yIn.fullDim } ∧
          fCatInDs = List.replicate sw { c := c * xIn.fullDim, h := 1, w := yIn.fullDim } ∧
          fD2 = { c := c * xIn.fullDim, h := sw, w := yIn.fullDim } ∧
          fD3In = { c := c * xIn.fullDim, h := sw, w := yIn.fullDim } ∧
          fD3 = { c := c, h := xIn.fullDim * sw, w := yIn.fullDim } ∧
          fD4In = { c := c, h := xIn.fullDim * sw, w := yIn.fullDim } ∧
          fOutD = { c := c, h := yIn.fullDim, w := xIn.fullDim * sw } := by
        have := h8.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        have hf := this.1.1.1.1.1.1.1.1.1.1
        exact ⟨hf.1.1.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.1.2,
               hf.1.1.1.1.1.2, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
      have hDimsT :
          tInD = { c := c, h := yIn.tileDim, w := xIn.tileDim } ∧
          tD0 = { c := c, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1In = { c := c, h := xIn.tileDim, w := yIn.tileDim } ∧
          tD1 = { c := c * xIn.tileDim, h := 1, w := yIn.tileDim } ∧
          tCatInDs = List.replicate sw { c := c * xIn.tileDim, h := 1, w := yIn.tileDim } ∧
          tD2 = { c := c * xIn.tileDim, h := sw, w := yIn.tileDim } ∧
          tD3In = { c := c * xIn.tileDim, h := sw, w := yIn.tileDim } ∧
          tD3 = { c := c, h := xIn.tileDim * sw, w := yIn.tileDim } ∧
          tD4In = { c := c, h := xIn.tileDim * sw, w := yIn.tileDim } ∧
          tOutD = { c := c, h := yIn.tileDim, w := xIn.tileDim * sw } := by
        have := h8.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2,
               this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      rcases hDimsF with ⟨hFIn, hFD0, hFD1I, hFD1, hFCat, hFD2, hFD3I, hFD3, hFD4I, hFOut⟩
      rcases hDimsT with ⟨hTIn, hTD0, hTD1I, hTD1, hTCat, hTD2, hTD3I, hTD3, hTD4I, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, hSWRep.2.1, hFCat, hFD2, hFD3I, hFD3, hFD4I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, hSWRep.2.2, hTCat, hTD2, hTD3I, hTD3, hTD4I, hTOut] at hT
      obtain ⟨fE1, fE4, hF0, hFMid, hF4⟩ := eval_wrap_W5_split hF
      obtain ⟨tE1, tE4, hT0, hTMid, hT4⟩ := eval_wrap_W5_split hT
      obtain ⟨fInT, fT0, hFLu, hFE1Eq, hFTr0⟩ := eval_transpose_0132 hF0
      obtain ⟨tInT, tT0, hTLu, hTE1Eq, hTTr0⟩ := eval_transpose_0132 hT0
      subst hFE1Eq; subst hTE1Eq
      obtain ⟨fT0', fv1, fv2, fT3, hFLu0, hFE4Eq, hFMidPix⟩ := eval_upsampleH_3nodes hSWRep.1 hFMid
      obtain ⟨tT0', tv1, tv2, tT3, hTLu0, hTE4Eq, hTMidPix⟩ := eval_upsampleH_3nodes hSWRep.1 hTMid
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu0 hTLu0
      cases eq_of_heq hFLu0.2; cases eq_of_heq hTLu0.2
      subst hFE4Eq; subst hTE4Eq
      obtain ⟨fT3', fOutT, hFLu3, rfl, hFTr4⟩ := eval_transpose_0132 hF4
      obtain ⟨tT3', tOutT, hTLu3, rfl, hTTr4⟩ := eval_transpose_0132 hT4
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hFLu3 hTLu3
      cases eq_of_heq hFLu3.2; cases eq_of_heq hTLu3.2
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hXUpInv, hXUpStep⟩ := scaleUpAxis_sound hInM.2.1 hSWRep.1
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip4 hInv hFresh.1 hFresh.2.1 hFresh.2.2.1 hFresh.2.2.2
        ⟨hInM.1, hXUpInv, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
      rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
      cases eq_of_heq hft2; cases eq_of_heq htt2
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
      obtain ⟨hxDivLo, hxDivHi, hxSubDiv, _⟩ := hXUpStep x hxLo hxHi
      dsimp only [scaleUpAxis] at hxT ⊢
      rw [hTTr4 ⟨ch, hchT⟩ ⟨y - yIn.origin, hyT⟩ ⟨x - xIn.origin * sw, hxT⟩,
          hTMidPix ⟨ch, hchT⟩ ⟨x - xIn.origin * sw, hxT⟩ ⟨y - yIn.origin, hyT⟩,
          hTTr0,
          hFTr4 ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩,
          hFMidPix ⟨ch, hchF⟩ ⟨x, hxF⟩ ⟨y, hyF⟩,
          hFTr0]
      have hInEq := hInPix ch y (x / sw) hchF hchT hyLo hyHi hxDivLo hxDivHi
        hyF (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxF))
        hyT (by rw [← hxSubDiv]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm xIn.tileDim sw ▸ hxT))
      exact (tensor_getElem_congr tInT rfl rfl hxSubDiv).trans hInEq

private theorem validateMacroH3_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateMacroH3 stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateMacroH3 at hVal
  cases h1 : asTranspose? f1 with
  | some _ =>
    simp only [h1] at hVal
    cases h0 : asReshape? f0 with
    | none => simp [h0] at hVal
    | some r0 =>
      cases h2 : asReshape? f2 with
      | none => simp [h0, h2] at hVal
      | some r2 =>
        simp only [h0, h2] at hVal
        by_cases hgt : r2.2.2.2.1.h > r0.2.2.1.h
        · simp only [hgt, ↓reduceIte] at hVal
          exact validateD2sH_sound hInv hVal hF hT
        · simp only [hgt, ↓reduceIte] at hVal
          exact validateS2dH_sound hInv hVal hF hT
  | none =>
    simp only [h1] at hVal
    cases hc : asHwConcat? f1 with
    | none => simp [hc] at hVal
    | some _ =>
      simp only [hc] at hVal
      exact validateUpsampleH_sound hInv hVal hF hT

private theorem validateMacroW5_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateMacroW5 stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateMacroW5 at hVal
  cases h2 : asTranspose? f2 with
  | some _ =>
    simp only [h2] at hVal
    cases h0 : asTranspose? f0 with
    | none => simp [h0] at hVal
    | some r0 =>
      cases h4 : asTranspose? f4 with
      | none => simp [h0, h4] at hVal
      | some r4 =>
        simp only [h0, h4] at hVal
        by_cases hgt : r4.2.2.2.1.w > r0.2.2.1.w
        · simp only [hgt, ↓reduceIte] at hVal
          exact validateD2sW_sound hInv hVal hF hT
        · simp only [hgt, ↓reduceIte] at hVal
          exact validateS2dW_sound hInv hVal hF hT
  | none =>
    simp only [h2] at hVal
    cases hc : asHwConcat? f2 with
    | none => simp [hc] at hVal
    | some _ =>
      simp only [hc] at hVal
      exact validateUpsampleW_sound hInv hVal hF hT

private theorem evalDagNodes_append {env env' : DagEnv} {xs ys : List DagAneNode}
    (h : evalDagNodes env (xs ++ ys) = some env') :
    ∃ mid, evalDagNodes env xs = some mid ∧ evalDagNodes mid ys = some env' := by
  induction xs generalizing env with
  | nil => exact ⟨env, rfl, h⟩
  | cons x rest ih =>
    simp only [List.cons_append, evalDagNodes] at h ⊢
    cases hx : evalDagNode env x with
    | none => simp [hx] at h
    | some e1 =>
      simp only [hx] at h ⊢
      exact ih h

/-- Soundness of `validateTileNodesWithViews`: delegates single-node steps directly to
    `Vane.Proofs.validateTileNodes_sound` on 1-element lists (zero op-proof duplication)
    and proves exact bit-for-bit 2D spatial equivariance for all 6 view macro blocks. -/
private theorem validateTileNodesWithViews_sound :
    ∀ {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
      {fNodes tNodes : List DagAneNode},
      TileEnvMatches stEnv fEnv tEnv →
      validateTileNodesWithViews stEnv fNodes tNodes = .ok stEnv' →
      evalDagNodes fEnv fNodes = some fEnv' →
      evalDagNodes tEnv tNodes = some tEnv' →
      TileEnvMatches stEnv' fEnv' tEnv' := by
  intro stEnv stEnv' fEnv fEnv' tEnv tEnv' fNodes
  induction hLen : fNodes.length using Nat.strongRecOn generalizing stEnv stEnv' fEnv fEnv' tEnv tEnv' fNodes with
  | _ n ih =>
  intro tNodes hInv hVal hF hT
  cases fNodes with
  | nil =>
    cases tNodes with
    | nil => cases hVal; cases hF; cases hT; exact hInv
    | cons _ _ => cases hVal
  | cons f0 fRest =>
    cases tNodes with
    | nil => cases hVal
    | cons t0 tRest =>
      unfold validateTileNodesWithViews at hVal
      cases hTr : ((asTranspose? f0).isSome && (asTranspose? t0).isSome) with
      | true =>
        simp only [hTr, ↓reduceIte] at hVal
        match fRest, tRest, hVal, hF, hT, hLen with
        | f1 :: f2 :: f3 :: f4 :: fTail, t1 :: t2 :: t3 :: t4 :: tTail, hVal, hF, hT, hLen =>
          obtain ⟨stMid, hMac, hTail⟩ := except_bind_ok hVal
          obtain ⟨fMid, hF5, hFTail⟩ := evalDagNodes_append (xs := [f0, f1, f2, f3, f4]) (ys := fTail) hF
          obtain ⟨tMid, hT5, hTTail⟩ := evalDagNodes_append (xs := [t0, t1, t2, t3, t4]) (ys := tTail) hT
          have hMid := validateMacroW5_sound hInv hMac hF5 hT5
          exact ih fTail.length (by simp at hLen; omega) rfl hMid hTail hFTail hTTail
        | [], _, hVal, _, _, _
        | [_], _, hVal, _, _, _
        | [_, _], _, hVal, _, _, _
        | [_, _, _], _, hVal, _, _, _
        | _ :: _ :: _ :: _ :: _, [], hVal, _, _, _
        | _ :: _ :: _ :: _ :: _, [_], hVal, _, _, _
        | _ :: _ :: _ :: _ :: _, [_, _], hVal, _, _, _
        | _ :: _ :: _ :: _ :: _, [_, _, _], hVal, _, _, _ =>
          cases hVal
      | false =>
        simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hRs : ((asReshape? f0).isSome && (asReshape? t0).isSome) with
        | true =>
          simp only [hRs, ↓reduceIte] at hVal
          match fRest, tRest, hVal, hF, hT, hLen with
          | f1 :: f2 :: fTail, t1 :: t2 :: tTail, hVal, hF, hT, hLen =>
            obtain ⟨stMid, hMac, hTail⟩ := except_bind_ok hVal
            obtain ⟨fMid, hF3, hFTail⟩ := evalDagNodes_append (xs := [f0, f1, f2]) (ys := fTail) hF
            obtain ⟨tMid, hT3, hTTail⟩ := evalDagNodes_append (xs := [t0, t1, t2]) (ys := tTail) hT
            have hMid := validateMacroH3_sound hInv hMac hF3 hT3
            exact ih fTail.length (by simp at hLen; omega) rfl hMid hTail hFTail hTTail
          | [], _, hVal, _, _, _
          | [_], _, hVal, _, _, _
          | _ :: _ :: _, [], hVal, _, _, _
          | _ :: _ :: _, [_], hVal, _, _, _ =>
            cases hVal
        | false =>
          simp only [hRs, Bool.false_eq_true, ↓reduceIte] at hVal
          obtain ⟨stMid, hStep, hRest⟩ := except_bind_ok hVal
          unfold evalDagNodes at hF hT
          cases hFMid : evalDagNode fEnv f0 with
          | none => simp [hFMid] at hF
          | some fMid =>
            cases hTMid : evalDagNode tEnv t0 with
            | none => simp [hTMid] at hT
            | some tMid =>
              simp only [hFMid, hTMid] at hF hT
              have hOneVal : validateTileNodes stEnv [f0] [t0] = .ok stMid := by
                unfold validateTileNodes; rw [hStep]; rfl
              have hOneF : evalDagNodes fEnv [f0] = some fMid := by
                unfold evalDagNodes; rw [hFMid]; rfl
              have hOneT : evalDagNodes tEnv [t0] = some tMid := by
                unfold evalDagNodes; rw [hTMid]; rfl
              have hMid := validateTileNodes_sound hInv hOneVal hOneF hOneT
              exact ih fRest.length (by simp at hLen; omega) rfl hMid hRest hF hT

-- ============================================================================
-- 4. End-to-End 2D Spatial Tiling with Views Concurrent Soundness Theorems
-- ============================================================================

private theorem validateOneTileWithViews_extract
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullInSz : fullDesc.inputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hTileOk : validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW t = .ok ()) :
    let fullIn := fullDesc.inputs[0]'(by omega)
    let initY : AxisValidState := { fullDim := fullIn.dims.h, tileDim := p.inH, origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH }
    let initX : AxisValidState := { fullDim := fullIn.dims.w, tileDim := p.inW, origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW }
    t.inY0 + p.inH ≤ fullIn.dims.h ∧ t.inX0 + p.inW ≤ fullIn.dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∃ envFinalSt,
      validateTileNodesWithViews [(fullIn.id, .spatial initY initX)] fullDesc.nodes.toList tileDesc.nodes.toList = .ok envFinalSt ∧
      validateTileOutputsCovered envFinalSt p t fullOutH fullOutW fullDesc.outputs.toList = .ok () := by
  unfold validateOneTileWithViews at hTileOk
  rw [hProgAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  rw [hDescAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  have h1 := except_ite_throw_ok hTileOk
  have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have h1b := h1.2
  rw [hFullIn0] at h1b; have h1b := except_bind_pure_ok h1b
  have h2 := except_ite_throw_ok h1b
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨envFinalSt, hNodesOk, hOutsCov⟩ := except_bind_ok h3.2
  have hInBnd : t.inY0 + p.inH ≤ (fullDesc.inputs[0]'(by omega)).dims.h ∧
      t.inX0 + p.inW ≤ (fullDesc.inputs[0]'(by omega)).dims.w := by
    have := h2.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  have hCropBnd : t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW := by
    have := h3.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  exact ⟨hInBnd.1, hInBnd.2, hCropBnd.1, hCropBnd.2, envFinalSt, hNodesOk, hOutsCov⟩

private theorem validateOneTileWithViews_eval_sound
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullValid : fullDesc.Valid) (hTileValid : tileDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true) (hTileNoSt : tileDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1) (hTileInSz : tileDesc.runtimeInputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hInId : (tileDesc.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id)
    (hInDims : (tileDesc.runtimeInputs[0]'(by omega)).dims =
      { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW })
    (hTileOutsEq : tileDesc.outputs =
      fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hTileOk : validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW t = .ok ())
    (fullXs : fullDesc.Inputs)
    (tileXs : tileDesc.Inputs)
    (hTileXsEq : tileXs ⟨0, by omega⟩ = hInDims.symm ▸
      extractTileInputTensor (fullDesc.runtimeInputs[0]'(by omega)).dims (fullXs ⟨0, by omega⟩)
        t.inY0 t.inX0 p.inH p.inW) :
    t.inY0 + p.inH ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.h ∧
    t.inX0 + p.inW ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∀ (oi : Fin fullDesc.outputs.size) (oiT : Fin tileDesc.outputs.size), oiT.val = oi.val →
      ∀ (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
      (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
      (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
      t.outY0 ≤ r.val → r.val < t.outY0 + t.outH →
      t.outX0 ≤ col.val → col.val < t.outX0 + t.outW →
      ∀ (hChT : ch.val < (tileDesc.outputs[oiT]'oiT.isLt).dims.c)
        (hYT : t.cropY + (r.val - t.outY0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.h)
        (hXT : t.cropX + (col.val - t.outX0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.w),
      tileDesc.eval hTileValid tileXs oiT ⟨ch.val, hChT⟩
        ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
      fullDesc.eval hFullValid fullXs oi ch r col := by
  have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
  have hFullInSz' : fullDesc.inputs.size = 1 := by rw [← hFullRt]; exact hFullInSz
  obtain ⟨hInBndY, hInBndX, hCropY, hCropX, envFinalSt, hNodesOk, hOutsCov⟩ :=
    validateOneTileWithViews_extract hFullInSz' hProgAt hDescAt hTileOk
  have hFull0 : fullDesc.inputs[0]'(by omega) = fullDesc.runtimeInputs[0]'(by omega) :=
    array_getElem_congr_vt hFullRt.symm _ _
  rw [hFull0] at hInBndY hInBndX hNodesOk
  refine ⟨hInBndY, hInBndX, hCropY, hCropX, ?_⟩
  have hFV := hFullValid; have hTV := hTileValid
  rcases hFV with ⟨_, _, _, _, _, _, _, hFNodesV, _⟩
  rcases hTV with ⟨_, _, _, _, _, _, _, hTNodesV, _⟩
  obtain ⟨fEnvFinal, hFEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc fullXs) hFNodesV
  obtain ⟨tEnvFinal, hTEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch tileDesc tileXs) hTNodesV
  have hInitMatch := validateOneTile_initMatch hFullNoSt hTileNoSt hFullInSz hTileInSz hInId hInDims hInBndY hInBndX fullXs tileXs hTileXsEq
  have hFinalMatch : TileEnvMatches envFinalSt fEnvFinal tEnvFinal :=
    validateTileNodesWithViews_sound hInitMatch hNodesOk hFEval hTEval
  exact fun oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT =>
    eval_eq_of_tileEnvMatches hFullValid hTileValid hTileOutsEq hFullOutsHW
      fullXs tileXs hFEval hTEval hFinalMatch hOutsCov
      oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT

private theorem validateAllTilesWithViews_getElem
    {fullDesc : MultiDagAneDesc} {programs : Array CompiledTileProgram}
    {tileDescs : Array MultiDagAneDesc} {fullOutH fullOutW : Nat} :
    ∀ {tiles : List TilePlacement},
      validateAllTilesWithViews fullDesc programs tileDescs fullOutH fullOutW tiles = .ok () →
      ∀ k (hk : k < tiles.length),
        validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW tiles[k] = .ok ()
  | [], _, _, hk => by cases hk
  | t :: rest, hVal, k, hk => by
    unfold validateAllTilesWithViews at hVal
    obtain ⟨⟨⟩, hOne, hRest⟩ := except_bind_ok hVal
    cases k with
    | zero => exact hOne
    | succ k' => exact validateAllTilesWithViews_getElem hRest k' (Nat.lt_of_succ_lt_succ hk)

private theorem validateTiledWithViews_oneStep_concurrent
    {prog : AneProgram} {fullDesc : MultiDagAneDesc} {tiled : SpatialTiledProgram}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDescsLen : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fullXs : fullDesc.Inputs)
    (hNorm : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fullXs ii ch r col) = fullXs ii ch r col)
    (hNonNaN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fullXs ii ch r col) = false)
    (ti : Fin tiled.tiles.size)
    (tr : List MicroOp) (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState)
    (hTr : ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState tr stEnd)
    (hDone : allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    TileStepSound (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims fullDesc.outputs tiled
      (surfaceOf (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩))
      (fun oi => fullDesc.eval hFullValid fullXs oi) (tiled.tiles[ti]'ti.isLt) tr := by
  let fullInD := (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims
  let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩)
  let pi : Fin tiled.programs.size := ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩
  let p := tiled.programs[pi]'pi.isLt
  let t := tiled.tiles[ti]'ti.isLt
  let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ pi.isLt)
  have hPiVal : validateCompiledTileProgram prog fullDesc pi.val p = .ok td := hEachProg pi.val pi.isLt
  obtain ⟨_, _, _, _, _, _, hTdExt, hTdNoSt, hTdInSz, hTdInId, hTdInDims, hTdOuts, hTdNorm,
          parsedInfo, summary, fps, hParsed, hInfoEq, _, hVer, hExec⟩ :=
    validateCompiledTileProgram_sound hFullNoSt hFullInSz hPiVal
  subst hInfoEq
  have hFpsEq : fps = tileFps pi := by
    obtain ⟨_, hV2⟩ := hTileFps pi
    exact congrArg Prod.snd (ok_eq_of_eq_ok hVer hV2)
  subst hFpsEq
  have hTileValid : td.Valid := extractMultiDagAne_valid hTdExt
  let tileInTen : Tensor UInt16 (td.runtimeInputs[0]'(hTdInSz.symm ▸ Nat.zero_lt_one)).dims :=
    hTdInDims.symm ▸ extractTileInputTensor fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩) t.inY0 t.inX0 p.inH p.inW
  let tileXs : td.Inputs := fun ii =>
    have h0 : ii = ⟨0, hTdInSz.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (hTdInSz ▸ ii.isLt))
    h0 ▸ tileInTen
  obtain ⟨hTileXs0, hSurfEq, hLiftP⟩ := tileInput_cast_props hFullInSz hTdInSz hTdInDims fullXs
  have hTileNorm : td.needsInputNeNorm = true →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (tileXs ii ch r col) = tileXs ii ch r col :=
    fun hTN => hLiftP (fun x => neNorm x = x) rfl (hNorm (hTdNorm ▸ hTN))
  have hTileNonNaN : p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (tileXs ii ch r col) = false :=
    fun hAx hCnt => hLiftP (fun x => isF16NaN x = false) rfl
      (hNonNaN ⟨p, Array.getElem_mem_toList pi.isLt, hAx, hCnt⟩)
  obtain ⟨yTile, _, hRunConc, hOutElem⟩ := hExec tileXs hTileNorm hTileNonNaN
  have hTileOk := hEachTile ti.val ti.isLt
  have hProgAt : tiled.programs[t.programIdx]? = some p := Array.getElem?_eq_getElem hIdx
  have hDescAt : tileDescsList.toArray[t.programIdx]? = some td := by
    rw [Array.getElem?_eq_getElem (by rw [List.size_toArray, hDescsLen]; exact hIdx)]
    rfl
  obtain ⟨_, _, hCropY, hCropX, hEvalEq⟩ := validateOneTileWithViews_eval_sound
    hFullValid hTileValid hFullNoSt hTdNoSt hFullInSz hTdInSz hProgAt hDescAt hTdInId hTdInDims hTdOuts hFullOutsHW
    hTileOk fullXs tileXs hTileXs0
  have hRunTile : runProgramConcurrent p.compiled.hwx p.compiled.info
      #[extractTileInputSurface fullInD fullInSurf t.inY0 t.inX0 p.inH p.inW] tr = .ok #[yTile] := by
    rw [← hSurfEq]; exact hRunConc tr stEnd hTr hDone
  exact ⟨p, p.compiled.info, yTile, hProgAt, hParsed, hRunTile, hCropY, hCropX,
    fun oi ch r col hCont hOi hChT hYT hXT =>
      validateTiled_oneStep_pixel hFullValid hTileValid hTdOuts hCropY hCropX fullXs tileXs
        hOutElem hEvalEq oi ch r col hCont hOi hChT hYT hXT⟩

private theorem validateSpatialTiledWithViews_extract
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledWithViews prog tiled = .ok ()) :
    ∃ (fullDesc : MultiDagAneDesc) (tileDescsList : List MultiDagAneDesc),
      extractMultiDagAne? prog = some fullDesc ∧
      fullDesc.staticInputs.isEmpty = true ∧
      fullDesc.runtimeInputs.size = 1 ∧
      (∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w) ∧
      (∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
        ∀ y x, !(rectContains tiled.tiles[i] y x && rectContains tiled.tiles[j] y x) = true) ∧
      (∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
        ∃ ti : Fin tiled.tiles.size, rectContains tiled.tiles[ti] y.val x.val = true) ∧
      ∃ (hLen : tileDescsList.length = tiled.programs.size),
        (∀ k (hk : k < tiled.programs.size),
          validateCompiledTileProgram prog fullDesc k tiled.programs[k] = .ok (tileDescsList[k]'(hLen.symm ▸ hk))) ∧
        (∀ k (hk : k < tiled.tiles.size),
          validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w tiled.tiles[k] = .ok ()) := by
  unfold validateSpatialTiledWithViews at hVal
  have h1 := except_ite_throw_ok hVal
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨⟨⟩, _, h3a⟩ := except_bind_ok h3.2
  obtain ⟨⟨⟩, _, h3b⟩ := except_bind_ok h3a
  cases hExt : extractMultiDagAne? prog with
  | none => rw [hExt] at h3b; cases h3b
  | some fullDesc =>
    rw [hExt] at h3b; have h3c := except_bind_pure_ok h3b
    have h4 := except_ite_throw_ok h3c
    have h4s := except_ite_throw_ok h4.2
    have h5 := except_ite_throw_ok h4s.2
    have hFullInSz' : fullDesc.inputs.size = 1 := by
      have := h4.1; simp only [bne_eq_false_iff_eq] at this; exact this
    have hFullNoSt : fullDesc.staticInputs.isEmpty = true := by
      have := h4s.1; simp only [Bool.not_eq_false'] at this; exact this
    have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
    have hFullInSz : fullDesc.runtimeInputs.size = 1 := by rw [hFullRt]; exact hFullInSz'
    have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have h5b := h5.2
    rw [hFullIn0] at h5b; have h5b := except_bind_pure_ok h5b
    have h6 := except_ite_throw_ok h5b
    obtain ⟨totalOutC, hFullOutsSp, hAfterSp⟩ := except_bind_ok h6.2
    have h7 := except_ite_throw_ok hAfterSp
    obtain ⟨⟨⟩, hPart, hAfterPart⟩ := except_bind_ok h7.2
    obtain ⟨tileDescsList, hProgsOk, hAfterProgs⟩ := except_bind_ok hAfterPart
    obtain ⟨⟨⟩, _, hTilesOk⟩ := except_bind_ok hAfterProgs
    have hFullOutsHW := validateFullOutputsSpatial_sound hFullOutsSp
    obtain ⟨_, hDisj, hCover⟩ := validateOutputPartition_sound hPart
    obtain ⟨hDescsLen, hEachProg0⟩ := validateAllTilePrograms_sound hProgsOk
    have hDescsLen' : tileDescsList.length = tiled.programs.size := by simpa using hDescsLen
    have hEachTile0 := validateAllTilesWithViews_getElem hTilesOk
    refine ⟨fullDesc, tileDescsList, rfl, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', ?_, ?_⟩
    · intro k hk
      have hAt : tiled.programs.toList[k]'(by simpa using hk) = tiled.programs[k] := rfl
      rw [← hAt]
      simpa only [Nat.zero_add] using hEachProg0 k (by simpa using hk)
    · intro k hk
      have hAt : tiled.tiles.toList[k]'(by simpa using hk) = tiled.tiles[k] := rfl
      rw [← hAt]
      exact hEachTile0 k (by simpa using hk)

private theorem validateSpatialTiledWithViews_runCore
    {prog : AneProgram} {tiled : SpatialTiledProgram} {fullDesc : MultiDagAneDesc}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid) (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDisj : ∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
      ∀ y x, !(rectContains (tiled.tiles[i]'i.isLt) y x && rectContains (tiled.tiles[j]'j.isLt) y x) = true)
    (hCover : ∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
      ∃ ti : Fin tiled.tiles.size, rectContains (tiled.tiles[ti]'ti.isLt) y.val x.val = true)
    (hDescsLen' : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen'.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fXs : fullDesc.Inputs)
    (hN : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fXs ii ch r col) = fXs ii ch r col)
    (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fXs ii ch r col) = false)
    (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (hTraces : ∀ ti : Fin tiled.tiles.size,
      ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
        ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
        allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    let fullInD := (fullDesc.runtimeInputs[0]'(by omega)).dims
    let fullInSurf := surfaceOf fullInD (fXs ⟨0, by omega⟩)
    ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = fullDesc.outputs.size),
      runTiledConcurrent fullInD fullDesc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
      ∀ (oi : Fin fullDesc.outputs.size)
        (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c) (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
        (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
        elem (fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
          some (fullDesc.eval hFullValid fXs oi ch r col) := by
  have hStepOk : ∀ (ti : Fin tiled.tiles.size),
      TileStepSound (fullDesc.runtimeInputs[0]'(by omega)).dims fullDesc.outputs tiled
        (surfaceOf (fullDesc.runtimeInputs[0]'(by omega)).dims (fXs ⟨0, by omega⟩))
        (fun oi => fullDesc.eval hFullValid fXs oi) (tiled.tiles[ti]'ti.isLt) (tileTraces ti) := fun ti => by
    rcases hTraces ti with ⟨hIdx, stEnd, hTr, hDone⟩
    exact validateTiledWithViews_oneStep_concurrent hFullValid hFullNoSt hFullInSz hFullOutsHW hDescsLen'
      hEachProg hEachTile tileFps hTileFps fXs hN hNN ti (tileTraces ti) hIdx stEnd hTr hDone
  unfold runTiledConcurrent
  obtain ⟨outSurfs, hOutSz, hLoopRun, hOutCov⟩ :=
    runTiledConcurrentStep_sound (fun oi => fullDesc.eval hFullValid fXs oi) hDisj hStepOk 0
      (Array.ofFn fun oi : Fin fullDesc.outputs.size => Array.replicate (surfSpan (fullDesc.outputs[oi]'oi.isLt).dims / 2) none)
      Array.size_ofFn (fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
  refine ⟨outSurfs, hOutSz, hLoopRun, fun oi ch r col => ?_⟩
  have hHW := hFullOutsHW (fullDesc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt)
  obtain ⟨tj, hCont⟩ := hCover ⟨r.val, hHW.1 ▸ r.isLt⟩ ⟨col.val, hHW.2 ▸ col.isLt⟩
  exact hOutCov oi ch r col tj hCont

/-- End-to-End 2D Spatial Tiling (with Spatial View Macros) Concurrent Soundness for
    `validateSpatialTiledWithViews`. -/
theorem validateSpatialTiledWithViews_e2e_concurrent_sound
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledWithViews prog tiled = .ok ()) :
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin tiled.programs.size,
        ∃ summary,
          validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
          (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
            (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : (multiDagAneDesc prog hDag).Inputs),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
          (∀ ti : Fin tiled.tiles.size,
            ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let desc := multiDagAneDesc prog hDag
          let fullInD := (desc.runtimeInputs[0]'(by simpa [desc] using hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = desc.outputs.size),
            runTiledConcurrent fullInD desc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin desc.outputs.size)
              (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c) (r : Fin (desc.outputs[oi]'oi.isLt).dims.h)
              (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
              elem (desc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (desc.eval (multiDagAneDesc_valid prog hDag) fullXs oi ch r col) := by
  obtain ⟨fullDesc, tileDescsList, hExt, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', hEachProg, hEachTile⟩ :=
    validateSpatialTiledWithViews_extract hVal
  have hDag : MultiDagAneProgram prog := by simp [MultiDagAneProgram, hExt]
  have hDescEq : multiDagAneDesc prog hDag = fullDesc := by simp [multiDagAneDesc, hExt]
  have hProgFacts : ∀ pi : Fin tiled.programs.size,
      ∃ sf : TaskVerifySummary × Array VerifiedTaskFootprint,
        validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
        (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
        verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
          (tiled.programs[pi]'pi.isLt).compiled.info true = .ok sf := by
    intro pi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, parsedInfo, summary, fps, hParsed, hInfoEq, hHwxTgt, hVer, _⟩ :=
      validateCompiledTileProgram_sound hFullNoSt hFullInSz (hEachProg pi.val pi.isLt)
    subst hInfoEq
    exact ⟨(summary, fps), hParsed, hHwxTgt, hVer⟩
  let tileSum : Fin tiled.programs.size → TaskVerifySummary := fun pi => (hProgFacts pi).choose.1
  let tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint := fun pi => (hProgFacts pi).choose.2
  have hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi) :=
    fun pi => ⟨tileSum pi, (hProgFacts pi).choose_spec.2.2⟩
  refine ⟨hDag, by simpa [hDescEq] using hFullInSz, tileFps, ?_, ?_⟩
  · intro pi
    rcases (hProgFacts pi).choose_spec with ⟨hP, hTgt, hV⟩
    exact ⟨tileSum pi, hP, hTgt, hV⟩
  · intro fullXs hNorm hNonNaN tileTraces hTraces
    have hTransport : ∀ (d : MultiDagAneDesc) (hD : d = fullDesc) (hVd : d.Valid) (hISz : d.runtimeInputs.size = 1)
        (dXs : d.Inputs)
        (hN : d.needsInputNeNorm = true →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (dXs ii ch r col) = dXs ii ch r col)
        (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (dXs ii ch r col) = false),
        let fullInD := (d.runtimeInputs[0]'(by omega)).dims
        let fullInSurf := surfaceOf fullInD (dXs ⟨0, by omega⟩)
        ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = d.outputs.size),
          runTiledConcurrent fullInD d.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
          ∀ (oi : Fin d.outputs.size)
            (ch : Fin (d.outputs[oi]'oi.isLt).dims.c) (r : Fin (d.outputs[oi]'oi.isLt).dims.h)
            (col : Fin (d.outputs[oi]'oi.isLt).dims.w),
            elem (d.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
              some (d.eval hVd dXs oi ch r col) := by
      rintro _ rfl hVd _ dXs hN hNN
      exact validateSpatialTiledWithViews_runCore hVd hFullNoSt hFullInSz hFullOutsHW hDisj hCover hDescsLen'
        hEachProg hEachTile tileFps hTileFps dXs hN hNN tileTraces hTraces
    exact hTransport (multiDagAneDesc prog hDag) hDescEq (multiDagAneDesc_valid prog hDag)
      (by simpa [hDescEq] using hFullInSz) fullXs hNorm hNonNaN

/-- Direct end-to-end concurrent soundness theorem for the sealed `VerifiedTiledWithViews` certificate
    (proving the frozen specification `Vane.Spec.S_verifyTiledWithViews_e2e_concurrent`). -/
theorem verifyTiledWithViews_e2e_concurrent_sound : Vane.Spec.S_verifyTiledWithViews_e2e_concurrent := by
  intro vt hProg
  obtain ⟨hDag, hInSz, tileFps, hProgFps, hSem⟩ :=
    validateSpatialTiledWithViews_e2e_concurrent_sound vt.valid
  have hEq : hDag = hProg := Subsingleton.elim _ _
  subst hEq
  exact ⟨hInSz, tileFps, hProgFps, hSem⟩

/-- End-to-end concurrent soundness for `compileVerifiedSpatialTiledWithViews`. -/
theorem compileVerifiedSpatialTiledWithViews_sound
    {prog : AneProgram} {mode : SpatialTileMode} {stripMode : StripMode} {allowW : Bool}
    {vt : VerifiedTiledWithViews}
    (hComp : compileVerifiedSpatialTiledWithViews prog mode stripMode allowW = .ok vt) :
    vt.prog = prog ∧
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin vt.tiled.programs.size,
        ∃ summary,
          validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
          (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
            (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : MultiDagAneInputs prog hDag),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc prog hDag).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts prog hDag).size),
            runTiledConcurrent fullInD (multiDagAneOuts prog hDag) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts prog hDag).size)
              (ch : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem prog hDag fullXs oi ch r col) := by
  have hProgEq : vt.prog = prog := compileVerifiedSpatialTiledWithViews_ok hComp
  refine ⟨hProgEq, ?_⟩
  clear hComp
  subst hProgEq
  exact validateSpatialTiledWithViews_e2e_concurrent_sound vt.valid

/-- Unbroken CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → `verifyAndSealTiledWithViews` →
    2D Spatially Tiled Concurrent HWX Soundness (proving `Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent`). -/
theorem e2e_core_to_tiledWithViews_concurrent_sound :
    Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent := by
  intro g0 fuel opts aneProg tiled vt hwf0 g2 hLower hSeal
  have hVt := verifyAndSealTiledWithViews_ok hSeal
  have hValidTiled : validateSpatialTiledWithViews aneProg tiled = .ok () := by
    rw [← hVt.1, ← hVt.2]; exact vt.valid
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 opts aneProg hLower
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLowerSem⟩ :=
    lowerCoreToAne_multi_sound g2 opts aneProg hCore hLower
  obtain ⟨fullDesc, _, hFullExt, hFullNoSt, _, _, _, _, _, _, _⟩ :=
    validateSpatialTiledWithViews_extract hValidTiled
  have hFullDescEq : multiDagAneDesc aneProg hDag = fullDesc := by simp [multiDagAneDesc, hFullExt]
  have hNoSt : (multiDagAneDesc aneProg hDag).staticInputs.isEmpty = true := hFullDescEq ▸ hFullNoSt
  have hRtEq : (multiDagAneDesc aneProg hDag).runtimeInputs = (multiDagAneDesc aneProg hDag).inputs :=
    runtimeDagInputs_eq_of_static_empty hNoSt
  obtain ⟨hDag', hInSz', tileFps, hProgFps, hTiledSem⟩ :=
    validateSpatialTiledWithViews_e2e_concurrent_sound hValidTiled
  have hDagEq : hDag' = hDag := Subsingleton.elim _ _
  rw [hDagEq] at hInSz' hTiledSem
  have hInSzFull : (multiDagAneDesc aneProg hDag).inputs.size = 1 := by rw [← hRtEq]; exact hInSz'
  refine ⟨hCore, hDag, hInSzFull, hOutSz, hDims, tileFps, hProgFps, ?_⟩
  intro env ysCore hEnvNorm hEnvNonNaN hCoreEval0 tileTraces hTraces
  have hCoreEval : evalCoreFp16Outputs g2 env = some ysCore :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
      (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hCoreEval0)
  obtain ⟨xs, hLen, hInSurfs, hXsNonNaN, hXsNorm, hCoreOutEq⟩ :=
    hLowerSem env ysCore hEnvNorm hCoreEval
  have hSurfsSing : multiCoreInputSurfaces g2 hCore env =
      some #[surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)] := by
    rw [hInSurfs, inputSurfaces_singleton _ xs hInSz']
  obtain ⟨outSurfs, hOutSurfsSz, hRunTiled, hOutElem⟩ :=
    hTiledSem xs (fun hN => hXsNorm (hEnvNorm (hNormImpl hN)))
      (fun hW => hXsNonNaN (hEnvNonNaN hW)) tileTraces hTraces
  have hInD0 : ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims =
      ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims :=
    congrArg DagAneInput.dims (array_getElem_congr_vt hRtEq _ _)
  let fullInSurf := surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims
    (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)
  have hRunTiled' : runTiledConcurrent ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims
      (multiDagAneDesc aneProg hDag).outputs tiled fullInSurf tileTraces = .ok outSurfs :=
    hInD0 ▸ hRunTiled
  refine ⟨fullInSurf, outSurfs, hOutSurfsSz.trans hOutSz, hLen, hSurfsSing, hRunTiled', fun oi => ?_⟩
  obtain ⟨hsh, hPixCore⟩ := hCoreOutEq oi
  refine ⟨hsh, fun ch r col => ?_⟩
  have hElem := hOutElem ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
    ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
    ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
    ⟨col.val, (hDims oi).symm ▸ col.isLt⟩
  rw [hPixCore ch r col] at hElem
  have hCastElem : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (s : Machine.Surface UInt16)
      (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
      (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
      elem d1 s ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ = elem d2 s ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ := by
    intro d1 d2 heq; subst heq; intros; rfl
  exact (hCastElem _ _ (hDims oi) (outSurfs[oi.val]'(hOutSurfsSz.symm ▸ hOutSz.symm ▸ oi.isLt))
    ch.val r.val col.val _ _ _ ch.isLt r.isLt col.isLt).symm.trans hElem

end Vane.Proofs
