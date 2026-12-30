module

import Vane.Proofs.VerifyTileView.MacrosH
public import Vane.VerifyTileView
import Vane.Proofs.VerifyTile.NodePairs
public import Vane.Proofs.VerifyTile.Env

public section

/-! Submodule of `Vane.Proofs.VerifyTileView`: W-axis view macros. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.VerifyTileView
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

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

private theorem except_ite_throw_4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String}
    {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      if c4 then throw e4
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧ k = .ok b :=
  let h1 := except_ite_throw_ok h
  let h2 := except_ite_throw_3 h1.2
  ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

private theorem validateD2sH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateD2sH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv')
    (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateD2sH at hVal
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fN0, hF0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fP1, hF1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn2, fOut, fD2In, fOutD, fN2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tN0, hT0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tP1, hT1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn2, tOut, tD2In, tOutD, tN2, hT2, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h6, hVal⟩
      replace hVal := except_ite_prop_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h8, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h5 h6
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h8
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩, h1g⟩, h1h⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨h4a, h4b⟩
      subst hVal hF0 hF1 hF2 hT0 hT1 hT2 h1a h1b h1c h1d h1e h1f h1g h1h h3a h3b h3c h3d h4a h4b
      let cOut := fOutD.c
      let sH := fOutD.h / yIn.fullDim
      have hSH : 2 ≤ sH := by omega
      rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTOut⟩
      rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I] at hF
      rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I] at hT
      clear hFIn hFD0 hFD1I hFD1 hFD2I hFOut hTIn hTD0 hTD1I hTD1 hTD2I hTOut h7
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_d2sH_3nodes hSH hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_d2sH_3nodes hSH hT
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hYUpInv, hYUpStep⟩ := scaleUpAxis_sound hInM.1 hSH
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv h2.1 h2.2 ⟨hYUpInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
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
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fN0, hF0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fP1, hF1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn2, fOut, fD2In, fOutD, fN2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tN0, hT0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tP1, hT1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn2, tOut, tD2In, tOutD, tN2, hT2, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h6, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨yOut, hDown, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h6
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h7
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩, h1g⟩, h1h⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨h4a, h4b⟩
      subst hVal hF0 hF1 hF2 hT0 hT1 hT2 h1a h1b h1c h1d h1e h1f h1g h1h h3a h3b h3c h3d h4a h4b
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      let cIn := fInD.c
      let b := yIn.fullDim / fOutD.h
      have hCInPos : 0 < cIn := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5; omega
      clear h5
      obtain ⟨hYOutInv, hB, hFullMod, hTileMod, _, hYOutFull, hYOutTile, _, _, _, hYDownStep⟩ :=
        scaleDownAxis_sound hInM.1 hDown
      have hFullHEq : yIn.fullDim = yOut.fullDim * b := by
        rw [hYOutFull]; have hdm := Nat.div_add_mod yIn.fullDim b; rw [hFullMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hTileHEq : yIn.tileDim = yOut.tileDim * b := by
        rw [hYOutTile]; have hdm := Nat.div_add_mod yIn.tileDim b; rw [hTileMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTOut⟩
      rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I] at hF
      rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I] at hT
      clear hFIn hFD0 hFD1I hFD1 hFD2I hFOut hTIn hTD0 hTD1I hTD1 hTD2I hTOut hDown
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_s2dH_3nodes hB hFullHEq hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_s2dH_3nodes hB hTileHEq hT
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv h2.1 h2.2 ⟨hYOutInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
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
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fN0, hF0, hVal⟩
  replace hVal := withHwConcat_ok hVal; rcases hVal with ⟨fInIds, fV1, fCatInDs, fD1, fAx, hF1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn2, fOut, fD2In, fOutD, fN2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tN0, hT0, hVal⟩
  replace hVal := withHwConcat_ok hVal; rcases hVal with ⟨tInIds, tV1, tCatInDs, tD1, tAx, hT1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn2, tOut, tD2In, tOutD, tN2, hT2, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h6, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h6
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h7
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h5
      rcases h1 with ⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨h4a, h4b⟩
      subst hVal hF0 hF1 hF2 hT0 hT1 hT2 h1a h1b h1c h1d h1e h1f h3a h3b h3c h3d h4a h4b
      let sh := fInIds.length
      have hSH : 2 ≤ sh := by omega
      rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFCat⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTCat⟩, hTD1⟩, hTD2I⟩, hTOut⟩
      rw [hFIn, hFD0, h5.1.2, hFCat, hFD1, hFD2I, hFOut] at hF
      rw [hTIn, hTD0, h5.2, hTCat, hTD1, hTD2I, hTOut] at hT
      clear hFIn hFD0 hFCat hFD1 hFD2I hFOut hTIn hTD0 hTCat hTD1 hTD2I hTOut h5
      obtain ⟨fInT, fv0, fv1, fOutT, hFLu, rfl, hFPix⟩ := eval_upsampleH_3nodes hSH hF
      obtain ⟨tInT, tv0, tv1, tOutT, hTLu, rfl, hTPix⟩ := eval_upsampleH_3nodes hSH hT
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      obtain ⟨hYUpInv, hYUpStep⟩ := scaleUpAxis_sound hInM.1 hSH
      have hInPix := (hInM.2.2 _ fInT _ tInT hFLu hTLu).2.2.2.2.2
      refine tileEnvMatches_cons_skip2 hInv h2.1 h2.2 ⟨hYUpInv, hInM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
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
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fP0, hF0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fN1, hF1, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn2, fV2, fD2In, fD2, fP2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn3, fV3, fD3In, fD3, fN3, hF3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn4, fOut, fD4In, fOutD, fP4, hF4, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tP0, hT0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tN1, hT1, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn2, tV2, tD2In, tD2, tP2, hT2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn3, tV3, tD3In, tD3, tN3, hT3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn4, tOut, tD4In, tOutD, tP4, hT4, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h6, hVal⟩
      replace hVal := except_ite_prop_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h8, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h5 h6
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩, h1g⟩, h1h⟩, h1i⟩, h1j⟩, h1k⟩, h1l⟩, h1m⟩, h1n⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨⟨⟨⟨⟨h4a, h4b⟩, h4c⟩, h4d⟩, h4e⟩, h4f⟩
      subst hVal hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
        h1a h1b h1c h1d h1e h1f h1g h1h h1i h1j h1k h1l h1m h1n h3a h3b h3c h3d h4a h4b h4c h4d h4e h4f
      let c1 := fOutD.c
      let sW := fOutD.w / xIn.fullDim
      have hSW : 2 ≤ sW := by omega
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h8
      rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
        hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
      rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I] at hF
      rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I] at hT
      clear hFIn hFD0 hFD1I hFD1 hFD2I hFD2 hFD3I hFD3 hFD4I hFOut
        hTIn hTD0 hTD1I hTD1 hTD2I hTD2 hTD3I hTD3 hTD4I hTOut h7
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
      refine tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2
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
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fP0, hF0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fN1, hF1, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn2, fV2, fD2In, fD2, fP2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn3, fV3, fD3In, fD3, fN3, hF3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn4, fOut, fD4In, fOutD, fP4, hF4, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tP0, hT0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tN1, hT1, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn2, tV2, tD2In, tD2, tP2, hT2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn3, tV3, tD3In, tD3, tN3, hT3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn4, tOut, tD4In, tOutD, tP4, hT4, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h6, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨xOut, hDown, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h6
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩, h1g⟩, h1h⟩, h1i⟩, h1j⟩, h1k⟩, h1l⟩, h1m⟩, h1n⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨⟨⟨⟨⟨h4a, h4b⟩, h4c⟩, h4d⟩, h4e⟩, h4f⟩
      subst hVal hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
        h1a h1b h1c h1d h1e h1f h1g h1h h1i h1j h1k h1l h1m h1n h3a h3b h3c h3d h4a h4b h4c h4d h4e h4f
      have hInM := hInv fIn0 (.spatial yIn xIn) hLu
      let cIn := fInD.c
      let b := xIn.fullDim / fOutD.w
      have hCInPos : 0 < cIn := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5; omega
      clear h5
      obtain ⟨hXOutInv, hB, hFullMod, hTileMod, _, hXOutFull, hXOutTile, _, _, _, hXDownStep⟩ :=
        scaleDownAxis_sound hInM.2.1 hDown
      have hFullWEq : xIn.fullDim = xOut.fullDim * b := by
        rw [hXOutFull]; have hdm := Nat.div_add_mod xIn.fullDim b; rw [hFullMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hTileWEq : xIn.tileDim = xOut.tileDim * b := by
        rw [hXOutTile]; have hdm := Nat.div_add_mod xIn.tileDim b; rw [hTileMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h7
      rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
        hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
      rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I] at hF
      rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I] at hT
      clear hFIn hFD0 hFD1I hFD1 hFD2I hFD2 hFD3I hFD3 hFD4I hFOut
        hTIn hTD0 hTD1I hTD1 hTD2I hTD2 hTD3I hTD3 hTD4I hTOut hDown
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
      refine tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2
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
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fP0, hF0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fN1, hF1, hVal⟩
  replace hVal := withHwConcat_ok hVal; rcases hVal with ⟨fInIds, fV2, fCatInDs, fD2, fAx, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn3, fV3, fD3In, fD3, fN3, hF3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn4, fOut, fD4In, fOutD, fP4, hF4, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tP0, hT0, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tN1, hT1, hVal⟩
  replace hVal := withHwConcat_ok hVal; rcases hVal with ⟨tInIds, tV2, tCatInDs, tD2, tAx, hT2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn3, tV3, tD3In, tD3, tN3, hT3, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn4, tOut, tD4In, tOutD, tP4, hT4, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  replace hVal := except_ite_throw_2 hVal; rcases hVal with ⟨h5, h6, hVal⟩
  cases hLu : lookupTileState stEnv fIn0 with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | broadcast1x1 => cases hVal
    | constAnchor => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h8, hVal⟩
      replace hVal := except_pure_ok hVal
      clear h7
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h5
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h6
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h1e⟩, h1f⟩, h1g⟩, h1h⟩, h1i⟩, h1j⟩, h1k⟩, h1l⟩
      rcases h3 with ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
      rcases h4 with ⟨h4a, h4b⟩
      rcases h5 with ⟨⟨⟨h5a, h5b⟩, h5c⟩, h5d⟩
      subst hVal hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
        h1a h1b h1c h1d h1e h1f h1g h1h h1i h1j h1k h1l h3a h3b h3c h3d h4a h4b h5a h5b h5c h5d
      let sw := fInIds.length
      have hSW : 2 ≤ sw := by omega
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h8
      rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFCat⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
        hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTCat⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
      rw [hFIn, hFD0, hFD1I, hFD1, h6.1.2, hFCat, hFD2, hFD3I, hFD3, hFD4I, hFOut] at hF
      rw [hTIn, hTD0, hTD1I, hTD1, h6.2, hTCat, hTD2, hTD3I, hTD3, hTD4I, hTOut] at hT
      clear hFIn hFD0 hFD1I hFD1 hFCat hFD2 hFD3I hFD3 hFD4I hFOut
        hTIn hTD0 hTD1I hTD1 hTCat hTD2 hTD3I hTD3 hTD4I hTOut h6
      obtain ⟨fE1, fE4, hF0, hFMid, hF4⟩ := eval_wrap_W5_split hF
      obtain ⟨tE1, tE4, hT0, hTMid, hT4⟩ := eval_wrap_W5_split hT
      obtain ⟨fInT, fT0, hFLu, hFE1Eq, hFTr0⟩ := eval_transpose_0132 hF0
      obtain ⟨tInT, tT0, hTLu, hTE1Eq, hTTr0⟩ := eval_transpose_0132 hT0
      subst hFE1Eq; subst hTE1Eq
      obtain ⟨fT0', fv1, fv2, fT3, hFLu0, hFE4Eq, hFMidPix⟩ := eval_upsampleH_3nodes hSW hFMid
      obtain ⟨tT0', tv1, tv2, tT3, hTLu0, hTE4Eq, hTMidPix⟩ := eval_upsampleH_3nodes hSW hTMid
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
      refine tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2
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
theorem validateTileNodesWithViews_sound :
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


end Vane.Proofs
