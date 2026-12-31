module

import Vane.Proofs.VerifyTileView.MacrosCommon
import Vane.Proofs.VerifyTileView.MacrosH
public import Vane.VerifyTileView
import Vane.Proofs.VerifyTile.NodePairs
public import Vane.Proofs.VerifyTile.Env

public section

/-! Submodule of `Vane.Proofs.VerifyTileView`: W-axis view macros and unified validator soundness. -/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.Hwx Vane.Verify Vane.Pe Vane.Tiling
open Vane.IR Vane.Ane Vane.Backend.SpatialTile Vane.VerifyTile Vane.VerifyTileView
open Vane.Spec Vane.Spec.Machine Vane.Proofs.ProofHelpers
open scoped MacrosCommon

-- ============================================================================
-- 3. Soundness of All 6 Spatial View Macro Validators (H-axis + W-axis Conjugation)
-- ============================================================================

private theorem mul_div_of_mod_zero {n b : Nat} (hMod : n % b = 0) : n = (n / b) * b := by
  have hdm := Nat.div_add_mod n b; rw [hMod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm

private theorem validateD2sH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateD2sH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateD2sH at hVal
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fN0, hF0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fP1, hF1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn2, fOut, fD2In, fOutD, fN2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tN0, hT0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tP1, hT1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn2, tOut, tD2In, tOutD, tN2, hT2, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_ite_throw_ok hVal.2
  replace hVal := except_ite_prop_throw_ok hVal.2; rcases hVal with ⟨h7, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h8, hVal⟩
  have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h8
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨rfl, rfl⟩
  subst hPure hF0 hF1 hF2 hT0 hT1 hT2
  have hSH : 2 ≤ fOutD.h / yIn.fullDim := by omega
  rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTOut⟩
  rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I] at hF; rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I] at hT
  obtain ⟨fInT, _, _, fOutT, hFLu, rfl, hFPix⟩ := eval_d2sH_3nodes hSH hF
  obtain ⟨tInT, _, _, tOutT, hTLu, rfl, hTPix⟩ := eval_d2sH_3nodes hSH hT
  have hIn := spatialPairMatch_of_env hInv hLu hFLu hTLu
  exact spatialPairMatch_to_env (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]) (tileEnvMatches_cons_skip2 hInv h2.1 h2.2)
    (d2sH_spatialMatch hSH hIn (scaleUpAxis_sound hIn.1 hSH)
      (fun ch r col => (hFPix ch r col).trans (tensor_getElem_congr fInT rfl rfl rfl))
      (fun ch r col => (hTPix ch r col).trans (tensor_getElem_congr tInT rfl rfl rfl)))

private theorem validateS2dH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateS2dH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateS2dH at hVal
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn0, fV0, fInD, fD0, fN0, hF0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨fIn1, fV1, fD1In, fD1, fP1, hF1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨fIn2, fOut, fD2In, fOutD, fN2, hF2, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn0, tV0, tInD, tD0, tN0, hT0, hVal⟩
  replace hVal := withTranspose_ok hVal; rcases hVal with ⟨tIn1, tV1, tD1In, tD1, tP1, hT1, hVal⟩
  replace hVal := withReshape_ok hVal; rcases hVal with ⟨tIn2, tOut, tD2In, tOutD, tN2, hT2, hVal⟩
  replace hVal := except_ite_throw_4 hVal; rcases hVal with ⟨h1, h2, h3, h4, hVal⟩
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_bind_ok hVal.2
  rcases hVal with ⟨yOut, hDown, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
  have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h7
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨rfl, rfl⟩
  subst hPure hF0 hF1 hF2 hT0 hT1 hT2
  have hCInPos : 0 < fInD.c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5; omega
  obtain ⟨hYOutInv, hB, hFullMod, hTileMod, _, hYOutFull, hYOutTile, _, _, _, hYDown⟩ :=
    scaleDownAxis_sound (hInv fIn0 (.spatial yIn xIn) hLu).1 hDown
  have hFullHEq : yIn.fullDim = yOut.fullDim * (yIn.fullDim / fOutD.h) := hYOutFull ▸ mul_div_of_mod_zero hFullMod
  have hTileHEq : yIn.tileDim = yOut.tileDim * (yIn.fullDim / fOutD.h) := hYOutTile ▸ mul_div_of_mod_zero hTileMod
  rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTOut⟩
  rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I] at hF; rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I] at hT
  obtain ⟨fInT, _, _, fOutT, hFLu, rfl, hFPix⟩ := eval_s2dH_3nodes hB hFullHEq hF
  obtain ⟨tInT, _, _, tOutT, hTLu, rfl, hTPix⟩ := eval_s2dH_3nodes hB hTileHEq hT
  exact spatialPairMatch_to_env (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]) (tileEnvMatches_cons_skip2 hInv h2.1 h2.2)
    (s2dH_spatialMatch hCInPos hYOutInv hFullHEq hTileHEq hYDown
      (spatialPairMatch_of_env hInv hLu hFLu hTLu)
      (fun ch r col => (hFPix ch r col).trans (tensor_getElem_congr fInT rfl rfl rfl))
      (fun ch r col => (hTPix ch r col).trans (tensor_getElem_congr tInT rfl rfl rfl)))

private theorem validateUpsampleH_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateUpsampleH stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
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
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_ite_throw_ok hVal.2
  rcases hVal with ⟨h7, hVal⟩; have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h7
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h5
  rcases h1 with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨rfl, rfl⟩
  subst hPure hF0 hF1 hF2 hT0 hT1 hT2
  have hSH : 2 ≤ fInIds.length := by omega
  rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFCat⟩, hFD1⟩, hFD2I⟩, hFOut⟩, hTIn⟩, hTD0⟩, hTCat⟩, hTD1⟩, hTD2I⟩, hTOut⟩
  rw [hFIn, hFD0, h5.1.2, hFCat, hFD1, hFD2I, hFOut] at hF
  rw [hTIn, hTD0, h5.2, hTCat, hTD1, hTD2I, hTOut] at hT
  obtain ⟨fInT, _, _, fOutT, hFLu, rfl, hFPix⟩ := eval_upsampleH_3nodes hSH hF
  obtain ⟨tInT, _, _, tOutT, hTLu, rfl, hTPix⟩ := eval_upsampleH_3nodes hSH hT
  have hIn := spatialPairMatch_of_env hInv hLu hFLu hTLu
  exact spatialPairMatch_to_env (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]) (tileEnvMatches_cons_skip2 hInv h2.1 h2.2)
    (upsampleH_spatialMatch hIn (scaleUpAxis_sound hIn.1 hSH)
      (fun ch r col => (hFPix ch r col).trans (tensor_getElem_congr fInT rfl rfl rfl))
      (fun ch r col => (hTPix ch r col).trans (tensor_getElem_congr tInT rfl rfl rfl)))

private theorem validateD2sW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateD2sW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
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
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_ite_throw_ok hVal.2
  replace hVal := except_ite_prop_throw_ok hVal.2; rcases hVal with ⟨h7, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h8, hVal⟩
  have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h8
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  subst hPure hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
  have hSW : 2 ≤ fOutD.w / xIn.fullDim := by omega
  rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
    hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
  rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I] at hF
  rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I] at hT
  obtain ⟨fInT, fT0, _, _, fT3, fOutT, hFLu, rfl, hFTr0, hFMid, hFTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_d2sH_3nodes hSW) hF
  obtain ⟨tInT, tT0, _, _, tT3, tOutT, hTLu, rfl, hTTr0, hTMid, hTTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_d2sH_3nodes hSW) hT
  have hInTr := transpose0132_spatialMatch (spatialPairMatch_of_env hInv hLu hFLu hTLu) hFTr0 hTTr0
  exact spatialPairMatch_to_env
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]; rfl)
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]; rfl)
    (tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2)
    (transpose0132_spatialMatch (d2sH_spatialMatch hSW hInTr (scaleUpAxis_sound hInTr.1 hSW) hFMid hTMid) hFTr4 hTTr4)

private theorem validateS2dW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateS2dW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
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
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h5, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_bind_ok hVal.2
  rcases hVal with ⟨xOut, hDown, hVal⟩
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h7, hVal⟩
  have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h7
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  subst hPure hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
  have hCInPos : 0 < fInD.c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5; omega
  obtain ⟨hXOutInv, hB, hFullMod, hTileMod, _, hXOutFull, hXOutTile, _, _, _, hXDown⟩ :=
    scaleDownAxis_sound (hInv fIn0 (.spatial yIn xIn) hLu).2.1 hDown
  have hFullWEq : xIn.fullDim = xOut.fullDim * (xIn.fullDim / fOutD.w) := hXOutFull ▸ mul_div_of_mod_zero hFullMod
  have hTileWEq : xIn.tileDim = xOut.tileDim * (xIn.fullDim / fOutD.w) := hXOutTile ▸ mul_div_of_mod_zero hTileMod
  rcases h7 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFD2I⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
    hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTD2I⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
  rw [hFOut, hFIn, hFD0, hFD1I, hFD1, hFD2I, hFD2, hFD3I, hFD3, hFD4I] at hF
  rw [hTOut, hTIn, hTD0, hTD1I, hTD1, hTD2I, hTD2, hTD3I, hTD3, hTD4I] at hT
  obtain ⟨fInT, fT0, _, _, fT3, fOutT, hFLu, rfl, hFTr0, hFMid, hFTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_s2dH_3nodes hB hFullWEq) hF
  obtain ⟨tInT, tT0, _, _, tT3, tOutT, hTLu, rfl, hTTr0, hTMid, hTTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_s2dH_3nodes hB hTileWEq) hT
  have hInTr := transpose0132_spatialMatch (spatialPairMatch_of_env hInv hLu hFLu hTLu) hFTr0 hTTr0
  exact spatialPairMatch_to_env (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
    (tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2)
    (transpose0132_spatialMatch (s2dH_spatialMatch hCInPos hXOutInv hFullWEq hTileWEq hXDown hInTr hFMid hTMid) hFTr4 hTTr4)

private theorem validateUpsampleW_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateUpsampleW stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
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
  replace hVal := lookupSpatial_ok hVal; rcases hVal with ⟨yIn, xIn, hLu, hVal⟩
  replace hVal := except_ite_throw_ok hVal; replace hVal := except_ite_throw_ok hVal.2
  rcases hVal with ⟨h8, hVal⟩; have hPure := except_pure_ok hVal; clear hVal
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1 h3 h4 h5 h8
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h6
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases h4 with ⟨rfl, rfl⟩; rcases h5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  subst hPure hF0 hF1 hF2 hF3 hF4 hT0 hT1 hT2 hT3 hT4
  have hSW : 2 ≤ fInIds.length := by omega
  rcases h8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFIn, hFD0⟩, hFD1I⟩, hFD1⟩, hFCat⟩, hFD2⟩, hFD3I⟩, hFD3⟩, hFD4I⟩, hFOut⟩,
    hTIn⟩, hTD0⟩, hTD1I⟩, hTD1⟩, hTCat⟩, hTD2⟩, hTD3I⟩, hTD3⟩, hTD4I⟩, hTOut⟩
  rw [hFIn, hFD0, hFD1I, hFD1, h6.1.2, hFCat, hFD2, hFD3I, hFD3, hFD4I, hFOut] at hF
  rw [hTIn, hTD0, hTD1I, hTD1, h6.2, hTCat, hTD2, hTD3I, hTD3, hTD4I, hTOut] at hT
  obtain ⟨fInT, fT0, _, _, fT3, fOutT, hFLu, rfl, hFTr0, hFMid, hFTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_upsampleH_3nodes hSW) hF
  obtain ⟨tInT, tT0, _, _, tT3, tOutT, hTLu, rfl, hTTr0, hTMid, hTTr4⟩ :=
    eval_wrap_W5_of_H3 eval_transpose_0132 (eval_upsampleH_3nodes hSW) hT
  have hInTr := transpose0132_spatialMatch (spatialPairMatch_of_env hInv hLu hFLu hTLu) hFTr0 hTTr0
  exact spatialPairMatch_to_env
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]; rfl)
    (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]; rfl)
    (tileEnvMatches_cons_skip4 hInv h2.1.1.1 h2.1.1.2 h2.1.2 h2.2)
    (transpose0132_spatialMatch (upsampleH_spatialMatch hInTr (scaleUpAxis_sound hInTr.1 hSW) hFMid hTMid) hFTr4 hTTr4)

private theorem validateMacroH3_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 t0 t1 t2 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateMacroH3 stEnv f0 f1 f2 t0 t1 t2 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateMacroH3 at hVal
  cases h1 : asTranspose? f1 with
  | some _ =>
    simp only [h1] at hVal
    cases h0 : asReshape? f0 with | none => simp [h0] at hVal | some r0 =>
    cases h2 : asReshape? f2 with | none => simp [h0, h2] at hVal | some r2 =>
    simp only [h0, h2] at hVal
    by_cases hgt : r2.2.2.2.1.h > r0.2.2.1.h
    · simp only [hgt, ↓reduceIte] at hVal; exact validateD2sH_sound hInv hVal hF hT
    · simp only [hgt, ↓reduceIte] at hVal; exact validateS2dH_sound hInv hVal hF hT
  | none =>
    simp only [h1] at hVal
    cases hc : asHwConcat? f1 with | none => simp [hc] at hVal | some _ =>
    simp only [hc] at hVal; exact validateUpsampleH_sound hInv hVal hF hT

private theorem validateMacroW5_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hVal : validateMacroW5 stEnv f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 = .ok stEnv')
    (hF : evalDagNodes fEnv [f0, f1, f2, f3, f4] = some fEnv') (hT : evalDagNodes tEnv [t0, t1, t2, t3, t4] = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  unfold validateMacroW5 at hVal
  cases h2 : asTranspose? f2 with
  | some _ =>
    simp only [h2] at hVal
    cases h0 : asTranspose? f0 with | none => simp [h0] at hVal | some r0 =>
    cases h4 : asTranspose? f4 with | none => simp [h0, h4] at hVal | some r4 =>
    simp only [h0, h4] at hVal
    by_cases hgt : r4.2.2.2.1.w > r0.2.2.1.w
    · simp only [hgt, ↓reduceIte] at hVal; exact validateD2sW_sound hInv hVal hF hT
    · simp only [hgt, ↓reduceIte] at hVal; exact validateS2dW_sound hInv hVal hF hT
  | none =>
    simp only [h2] at hVal
    cases hc : asHwConcat? f2 with | none => simp [hc] at hVal | some _ =>
    simp only [hc] at hVal; exact validateUpsampleW_sound hInv hVal hF hT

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
  | nil => cases tNodes with | nil => cases hVal; cases hF; cases hT; exact hInv | cons _ _ => cases hVal
  | cons f0 fRest =>
    cases tNodes with | nil => cases hVal | cons t0 tRest =>
    unfold validateTileNodesWithViews at hVal
    cases hTr : ((asTranspose? f0).isSome && (asTranspose? t0).isSome) with
    | true =>
      simp only [hTr, ↓reduceIte] at hVal
      match fRest, tRest, hVal, hF, hT, hLen with
      | f1 :: f2 :: f3 :: f4 :: fTail, t1 :: t2 :: t3 :: t4 :: tTail, hVal, hF, hT, hLen =>
        obtain ⟨stMid, hMac, hTail⟩ := except_bind_ok hVal
        obtain ⟨fMid, hF5, hFTail⟩ := evalDagNodes_append (xs := [f0, f1, f2, f3, f4]) (ys := fTail) hF
        obtain ⟨tMid, hT5, hTTail⟩ := evalDagNodes_append (xs := [t0, t1, t2, t3, t4]) (ys := tTail) hT
        exact ih fTail.length (by simp at hLen; omega) rfl (validateMacroW5_sound hInv hMac hF5 hT5) hTail hFTail hTTail
      | [], _, hVal, _, _, _ | [_], _, hVal, _, _, _ | [_, _], _, hVal, _, _, _ | [_, _, _], _, hVal, _, _, _
      | _ :: _ :: _ :: _ :: _, [], hVal, _, _, _ | _ :: _ :: _ :: _ :: _, [_], hVal, _, _, _
      | _ :: _ :: _ :: _ :: _, [_, _], hVal, _, _, _ | _ :: _ :: _ :: _ :: _, [_, _, _], hVal, _, _, _ => cases hVal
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
          exact ih fTail.length (by simp at hLen; omega) rfl (validateMacroH3_sound hInv hMac hF3 hT3) hTail hFTail hTTail
        | [], _, hVal, _, _, _ | [_], _, hVal, _, _, _
        | _ :: _ :: _, [], hVal, _, _, _ | _ :: _ :: _, [_], hVal, _, _, _ => cases hVal
      | false =>
        simp only [hRs, Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨stMid, hStep, hRest⟩ := except_bind_ok hVal
        unfold evalDagNodes at hF hT
        cases hFMid : evalDagNode fEnv f0 with | none => simp [hFMid] at hF | some fMid =>
        cases hTMid : evalDagNode tEnv t0 with | none => simp [hTMid] at hT | some tMid =>
        simp only [hFMid, hTMid] at hF hT
        have hMid := validateTileNodes_sound (fNodes := [f0]) (tNodes := [t0]) hInv
          (by unfold validateTileNodes; rw [hStep]; rfl)
          (by unfold evalDagNodes; rw [hFMid]; rfl)
          (by unfold evalDagNodes; rw [hTMid]; rfl)
        exact ih fRest.length (by simp at hLen; omega) rfl hMid hRest hF hT

end Vane.Proofs
