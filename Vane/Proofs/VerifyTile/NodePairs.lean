module

import Vane.Proofs.ProofHelpers
public import Vane.Proofs.VerifyTile.Env
import Vane.Proofs.VerifyTile.Partition

public section

/-! Submodule of `Vane.Proofs.VerifyTile`: NodePairs lemmas. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Tiling
open Vane.Pe
open Vane.Quant
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Pixel-Equivalence Helpers (Keep `omega` Contexts Tiny)
-- ============================================================================

private theorem bget_spatial_eq
    {fd td fOut tOut : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    {hbF : BcastValid fd fOut} {hbT : BcastValid td tOut}
    {ySt xSt : AxisValidState} {ch y x oy ox : Nat}
    {hchF : ch < fOut.c} {hchT : ch < tOut.c}
    {hyF : y < fOut.h} {hxF : x < fOut.w}
    {hyT : y - oy < tOut.h} {hxT : x - ox < tOut.w}
    (hC : fd.c = td.c) (hfH : fd.h = ySt.fullDim) (hfW : fd.w = xSt.fullDim)
    (htH : td.h = ySt.tileDim) (htW : td.w = xSt.tileDim)
    (hO : oy = ySt.origin ∧ ox = xSt.origin)
    (hyLo : ySt.validLo ≤ y) (hyHi : y < ySt.validHi)
    (hxLo : xSt.validLo ≤ x) (hxHi : x < xSt.validHi)
    (hyF' : y < ySt.fullDim) (hxF' : x < xSt.fullDim)
    (hyT' : y - oy < ySt.tileDim) (hxT' : x - ox < xSt.tileDim)
    (hPix : ∀ (ch y x : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (_hyLo : ySt.validLo ≤ y) (_hyHi : y < ySt.validHi)
      (_hxLo : xSt.validLo ≤ x) (_hxHi : x < xSt.validHi)
      (hyF : y < fd.h) (hxF : x < fd.w)
      (hyT : y - ySt.origin < td.h) (hxT : x - xSt.origin < td.w),
      tt ⟨ch, hchT⟩ ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ =
      ft ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩) :
    tt.bget hbT ⟨ch, hchT⟩ ⟨y - oy, hyT⟩ ⟨x - ox, hxT⟩ =
    ft.bget hbF ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩ := by
  rcases hO with ⟨rfl, rfl⟩
  simp only [Tensor.bget]
  have hbyF : bcastIdx fd.h y = y := bcastIdx_id_of_lt (hfH ▸ hyF')
  have hbxF : bcastIdx fd.w x = x := bcastIdx_id_of_lt (hfW ▸ hxF')
  have hbyT : bcastIdx td.h (y - ySt.origin) = y - ySt.origin := bcastIdx_id_of_lt (htH ▸ hyT')
  have hbxT : bcastIdx td.w (x - xSt.origin) = x - xSt.origin := bcastIdx_id_of_lt (htW ▸ hxT')
  have hbcEq : bcastIdx td.c ch = bcastIdx fd.c ch := by rw [hC]
  have hch1 : bcastIdx fd.c ch < fd.c := by
    unfold bcastIdx
    cases h1 : (fd.c == 1) with
    | true => exact hbF.1
    | false => exact (hbF.2.2.2.1.resolve_left (beq_eq_false_iff_ne.mp h1)) ▸ hchF
  have hP := hPix (bcastIdx fd.c ch) y x hch1 (hC ▸ hch1)
    hyLo hyHi hxLo hxHi (hfH ▸ hyF') (hfW ▸ hxF') (htH ▸ hyT') (htW ▸ hxT')
  simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP

private theorem bget_bcast1x1_eq
    {fd td fOut tOut : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    {hbF : BcastValid fd fOut} {hbT : BcastValid td tOut}
    {ch yF xF yT xT : Nat}
    {hchF : ch < fOut.c} {hchT : ch < tOut.c}
    {hyF : yF < fOut.h} {hxF : xF < fOut.w}
    {hyT : yT < tOut.h} {hxT : xT < tOut.w}
    (hC : fd.c = td.c) (hfH : fd.h = 1) (hfW : fd.w = 1) (htH : td.h = 1) (htW : td.w = 1)
    (hPix : ∀ (ch : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (hyF : 0 < fd.h) (hxF : 0 < fd.w) (hyT : 0 < td.h) (hxT : 0 < td.w),
      tt ⟨ch, hchT⟩ ⟨0, hyT⟩ ⟨0, hxT⟩ = ft ⟨ch, hchF⟩ ⟨0, hyF⟩ ⟨0, hxF⟩) :
    tt.bget hbT ⟨ch, hchT⟩ ⟨yT, hyT⟩ ⟨xT, hxT⟩ =
    ft.bget hbF ⟨ch, hchF⟩ ⟨yF, hyF⟩ ⟨xF, hxF⟩ := by
  simp only [Tensor.bget]
  have hbyF : bcastIdx fd.h yF = 0 := by simp [bcastIdx, hfH]
  have hbxF : bcastIdx fd.w xF = 0 := by simp [bcastIdx, hfW]
  have hbyT : bcastIdx td.h yT = 0 := by simp [bcastIdx, htH]
  have hbxT : bcastIdx td.w xT = 0 := by simp [bcastIdx, htW]
  have hbcEq : bcastIdx td.c ch = bcastIdx fd.c ch := by rw [hC]
  have hch1 : bcastIdx fd.c ch < fd.c := by
    unfold bcastIdx
    cases h1 : (fd.c == 1) with
    | true => exact hbF.1
    | false => exact (hbF.2.2.2.1.resolve_left (beq_eq_false_iff_ne.mp h1)) ▸ hchF
  have hP := hPix (bcastIdx fd.c ch) hch1 (hC ▸ hch1) hbF.2.1 hbF.2.2.1 hbT.2.1 hbT.2.2.1
  simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP

private theorem window_tap_dite_eq
    {fd td : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    {yIn xIn : AxisValidState}
    {chIn fYPos tYPos fXPos tXPos fPt tPt fPl tPl : Nat}
    (hC : fd.c = td.c) (hfdH : fd.h = yIn.fullDim) (hfdW : fd.w = xIn.fullDim)
    (htdH : td.h = yIn.tileDim) (htdW : td.w = xIn.tileDim)
    (hY : 0 ≤ (tYPos : Int) - (tPt : Int) → (tYPos : Int) - (tPt : Int) < (yIn.tileDim : Int) →
      yIn.origin + ((tYPos : Int) - (tPt : Int)).toNat = ((fYPos : Int) - (fPt : Int)).toNat ∧
      yIn.validLo ≤ ((fYPos : Int) - (fPt : Int)).toNat ∧
      ((fYPos : Int) - (fPt : Int)).toNat < yIn.validHi)
    (hX : 0 ≤ (tXPos : Int) - (tPl : Int) → (tXPos : Int) - (tPl : Int) < (xIn.tileDim : Int) →
      xIn.origin + ((tXPos : Int) - (tPl : Int)).toNat = ((fXPos : Int) - (fPl : Int)).toNat ∧
      xIn.validLo ≤ ((fXPos : Int) - (fPl : Int)).toNat ∧
      ((fXPos : Int) - (fPl : Int)).toNat < xIn.validHi)
    (hyInHi : yIn.validHi ≤ yIn.fullDim) (hxInHi : xIn.validHi ≤ xIn.fullDim)
    (hy1 : 0 ≤ (tYPos : Int) - (tPt : Int)) (hy2 : (tYPos : Int) - (tPt : Int) < (td.h : Int))
    (hx1 : 0 ≤ (tXPos : Int) - (tPl : Int)) (hx2 : (tXPos : Int) - (tPl : Int) < (td.w : Int))
    (hInPix : ∀ (ch y x : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (_hyLo : yIn.validLo ≤ y) (_hyHi : y < yIn.validHi)
      (_hxLo : xIn.validLo ≤ x) (_hxHi : x < xIn.validHi)
      (hyF : y < fd.h) (hxF : x < fd.w)
      (hyT : y - yIn.origin < td.h) (hxT : x - xIn.origin < td.w),
      tt ⟨ch, hchT⟩ ⟨y - yIn.origin, hyT⟩ ⟨x - xIn.origin, hxT⟩ =
      ft ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩) :
    (if h : chIn < td.c ∧ ((tYPos : Int) - (tPt : Int)).toNat < td.h ∧ ((tXPos : Int) - (tPl : Int)).toNat < td.w
     then tt ⟨chIn, h.1⟩ ⟨((tYPos : Int) - (tPt : Int)).toNat, h.2.1⟩ ⟨((tXPos : Int) - (tPl : Int)).toNat, h.2.2⟩
     else 0) =
    (if h : chIn < fd.c ∧ ((fYPos : Int) - (fPt : Int)).toNat < fd.h ∧ ((fXPos : Int) - (fPl : Int)).toNat < fd.w
     then ft ⟨chIn, h.1⟩ ⟨((fYPos : Int) - (fPt : Int)).toNat, h.2.1⟩ ⟨((fXPos : Int) - (fPl : Int)).toNat, h.2.2⟩
     else 0) := by
  have ⟨hShiftY, hLoY, hHiY⟩ := hY hy1 (htdH ▸ hy2)
  have ⟨hShiftX, hLoX, hHiX⟩ := hX hx1 (htdW ▸ hx2)
  have hy2' : ((tYPos : Int) - (tPt : Int)).toNat < td.h := by omega
  have hx2' : ((tXPos : Int) - (tPl : Int)).toNat < td.w := by omega
  by_cases hChF : chIn < fd.c
  · have hChT : chIn < td.c := hC ▸ hChF
    have h1c : chIn < td.c ∧ ((tYPos : Int) - (tPt : Int)).toNat < td.h ∧
        ((tXPos : Int) - (tPl : Int)).toNat < td.w := ⟨hChT, hy2', hx2'⟩
    have h2c : chIn < fd.c ∧ ((fYPos : Int) - (fPt : Int)).toNat < fd.h ∧
        ((fXPos : Int) - (fPl : Int)).toNat < fd.w := ⟨hChF, by omega, by omega⟩
    rw [dite_pos' h1c, dite_pos' h2c]
    have hSubY : ((fYPos : Int) - (fPt : Int)).toNat - yIn.origin = ((tYPos : Int) - (tPt : Int)).toNat := by omega
    have hSubX : ((fXPos : Int) - (fPl : Int)).toNat - xIn.origin = ((tXPos : Int) - (tPl : Int)).toNat := by omega
    have hP := hInPix chIn ((fYPos : Int) - (fPt : Int)).toNat ((fXPos : Int) - (fPl : Int)).toNat
      hChF hChT hLoY hHiY hLoX hHiX h2c.2.1 h2c.2.2 (hSubY.symm ▸ hy2') (hSubX.symm ▸ hx2')
    simpa only [hSubY, hSubX] using hP
  · have h1c : ¬(chIn < td.c ∧ ((tYPos : Int) - (tPt : Int)).toNat < td.h ∧
        ((tXPos : Int) - (tPl : Int)).toNat < td.w) := fun h => hChF (hC.symm ▸ h.1)
    have h2c : ¬(chIn < fd.c ∧ ((fYPos : Int) - (fPt : Int)).toNat < fd.h ∧
        ((fXPos : Int) - (fPl : Int)).toNat < fd.w) := fun h => hChF h.1
    rw [dite_neg' h1c, dite_neg' h2c]

private theorem window_tap_quant_eq
    {fd td : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    {yIn xIn : AxisValidState}
    {ci fYPos tYPos fXPos tXPos fPt tPt fPl tPl : Nat}
    {hyT : ((tYPos : Int) - (tPt : Int)).toNat < td.h}
    {hxT : ((tXPos : Int) - (tPl : Int)).toNat < td.w}
    {hyF : ((fYPos : Int) - (fPt : Int)).toNat < fd.h}
    {hxF : ((fXPos : Int) - (fPl : Int)).toNat < fd.w}
    (htdH : td.h = yIn.tileDim) (htdW : td.w = xIn.tileDim)
    (hY : 0 ≤ (tYPos : Int) - (tPt : Int) → (tYPos : Int) - (tPt : Int) < (yIn.tileDim : Int) →
      yIn.origin + ((tYPos : Int) - (tPt : Int)).toNat = ((fYPos : Int) - (fPt : Int)).toNat ∧
      yIn.validLo ≤ ((fYPos : Int) - (fPt : Int)).toNat ∧
      ((fYPos : Int) - (fPt : Int)).toNat < yIn.validHi)
    (hX : 0 ≤ (tXPos : Int) - (tPl : Int) → (tXPos : Int) - (tPl : Int) < (xIn.tileDim : Int) →
      xIn.origin + ((tXPos : Int) - (tPl : Int)).toNat = ((fXPos : Int) - (fPl : Int)).toNat ∧
      xIn.validLo ≤ ((fXPos : Int) - (fPl : Int)).toNat ∧
      ((fXPos : Int) - (fPl : Int)).toNat < xIn.validHi)
    (hciT : ci < td.c) (hciF : ci < fd.c)
    (h1y : 0 ≤ (tYPos : Int) - (tPt : Int) ∧ (tYPos : Int) - (tPt : Int) < (td.h : Int))
    (h2x : 0 ≤ (tXPos : Int) - (tPl : Int) ∧ (tXPos : Int) - (tPl : Int) < (td.w : Int))
    (hInPix : ∀ (ch y x : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (_hyLo : yIn.validLo ≤ y) (_hyHi : y < yIn.validHi)
      (_hxLo : xIn.validLo ≤ x) (_hxHi : x < xIn.validHi)
      (hyF : y < fd.h) (hxF : x < fd.w)
      (hyT : y - yIn.origin < td.h) (hxT : x - xIn.origin < td.w),
      tt ⟨ch, hchT⟩ ⟨y - yIn.origin, hyT⟩ ⟨x - xIn.origin, hxT⟩ =
      ft ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩) :
    tt ⟨ci, hciT⟩ ⟨((tYPos : Int) - (tPt : Int)).toNat, hyT⟩ ⟨((tXPos : Int) - (tPl : Int)).toNat, hxT⟩ =
    ft ⟨ci, hciF⟩ ⟨((fYPos : Int) - (fPt : Int)).toNat, hyF⟩ ⟨((fXPos : Int) - (fPl : Int)).toNat, hxF⟩ := by
  have ⟨hShiftY, hLoY, hHiY⟩ := hY h1y.1 (htdH ▸ h1y.2)
  have ⟨hShiftX, hLoX, hHiX⟩ := hX h2x.1 (htdW ▸ h2x.2)
  have hSubY : ((fYPos : Int) - (fPt : Int)).toNat - yIn.origin = ((tYPos : Int) - (tPt : Int)).toNat := by omega
  have hSubX : ((fXPos : Int) - (fPl : Int)).toNat - xIn.origin = ((tXPos : Int) - (tPl : Int)).toNat := by omega
  have hP := hInPix ci ((fYPos : Int) - (fPt : Int)).toNat ((fXPos : Int) - (fPl : Int)).toNat
    hciF hciT hLoY hHiY hLoX hHiX hyF hxF (hSubY.symm ▸ hyT) (hSubX.symm ▸ hxT)
  simpa only [hSubY, hSubX] using hP

private theorem tileEnvMatches_cons_spatial
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {outId : ValueId} {fd td : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    {ySt xSt : AxisValidState}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hyI : AxisStateInv ySt) (hxI : AxisStateInv xSt)
    (hC : fd.c = td.c) (hfH : fd.h = ySt.fullDim) (hfW : fd.w = xSt.fullDim)
    (htH : td.h = ySt.tileDim) (htW : td.w = xSt.tileDim)
    (hPix : ∀ (ch y x : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (_hyLo : ySt.validLo ≤ y) (_hyHi : y < ySt.validHi)
      (_hxLo : xSt.validLo ≤ x) (_hxHi : x < xSt.validHi)
      (hyF : y < fd.h) (hxF : x < fd.w)
      (hyT : y - ySt.origin < td.h) (hxT : x - xSt.origin < td.w),
      tt ⟨ch, hchT⟩ ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ =
      ft ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩) :
    TileEnvMatches ((outId, .spatial ySt xSt) :: stEnv)
      ((outId, ⟨fd, ft⟩) :: fEnv) ((outId, ⟨td, tt⟩) :: tEnv) := by
  refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
  rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
  cases eq_of_heq hft2; cases eq_of_heq htt2
  exact ⟨hC, hfH, hfW, htH, htW, hPix⟩

private theorem tileEnvMatches_cons_bcast1x1
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {outId : ValueId} {fd td : TensorDims} {ft : Tensor UInt16 fd} {tt : Tensor UInt16 td}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hC : fd.c = td.c) (hfH : fd.h = 1) (hfW : fd.w = 1) (htH : td.h = 1) (htW : td.w = 1)
    (hPix : ∀ (ch : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
      (hyF : 0 < fd.h) (hxF : 0 < fd.w) (hyT : 0 < td.h) (hxT : 0 < td.w),
      tt ⟨ch, hchT⟩ ⟨0, hyT⟩ ⟨0, hxT⟩ = ft ⟨ch, hchF⟩ ⟨0, hyF⟩ ⟨0, hxF⟩) :
    TileEnvMatches ((outId, .broadcast1x1) :: stEnv)
      ((outId, ⟨fd, ft⟩) :: fEnv) ((outId, ⟨td, tt⟩) :: tEnv) := by
  refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
  rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
  cases eq_of_heq hft2; cases eq_of_heq htt2
  exact ⟨hC, hfH, hfW, htH, htW, hPix⟩

-- ============================================================================
-- 2. Per-Op Pair Soundness Lemmas (Consume `hVal` Before `subst`!)
-- ============================================================================

private theorem validateTileNodePair_unary_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fD tD : TensorDims} {fOp tOp : DagNodeOp}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.unary fIn fOut fD fOp) (.unary tIn tOut tD tOp) = .ok stEnv')
    (hF : evalDagNode fEnv (.unary fIn fOut fD fOp) = some fEnv')
    (hT : evalDagNode tEnv (.unary tIn tOut tD tOp) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | spatial ySt xSt =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hCEq⟩
      have hInM := hInv fIn (.spatial ySt xSt) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM with ⟨hyI, hxI, hMP⟩
          rcases hMP fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
          exact tileEnvMatches_cons_spatial hInv hyI hxI hC hfH hfW htH htW
            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT =>
              congrArg (evalDagUnaryOp fOp) (hPix ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT)
    | broadcast1x1 =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hCEq⟩
      have hInM := hInv fIn .broadcast1x1 hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
          exact tileEnvMatches_cons_bcast1x1 hInv hC hfH hfW htH htW
            fun ch hchF hchT hyF hxF hyT hxT =>
              congrArg (evalDagUnaryOp fOp) (hPix ch hchF hchT hyF hxF hyT hxT)

private theorem validateTileNodePair_binary_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fX fZ fOut tX tZ tOut : ValueId} {fxD fzD foD txD tzD toD : TensorDims}
    {fOp tOp : Pe.PeBinOp} {fRev tRev : Bool}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.binary fX fZ fOut fxD fzD foD fOp fRev)
      (.binary tX tZ tOut txD tzD toD tOp tRev) = .ok stEnv')
    (hF : evalDagNode fEnv (.binary fX fZ fOut fxD fzD foD fOp fRev) = some fEnv')
    (hT : evalDagNode tEnv (.binary tX tZ tOut txD tzD toD tOp tRev) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLuX : lookupTileState stEnv fX with
  | none => rw [hLuX] at hVal; cases hVal
  | some xSt =>
    rw [hLuX] at hVal; replace hVal := except_bind_pure_ok hVal
    cases hLuZ : lookupTileState stEnv fZ with
    | none => rw [hLuZ] at hVal; cases hVal
    | some zSt =>
      rw [hLuZ] at hVal; replace hVal := except_bind_pure_ok hVal
      have hBinCongr : ∀ a1 a2 b1 b2, a1 = a2 → b1 = b2 →
          (if fRev = true then peF16Binary (peBinOpToMachine fOp) b1 a1
           else peF16Binary (peBinOpToMachine fOp) a1 b1) =
          (if fRev = true then peF16Binary (peBinOpToMachine fOp) b2 a2
           else peF16Binary (peBinOpToMachine fOp) a2 b2) := by
        rintro _ _ _ _ rfl rfl; rfl
      cases xSt with
      | constAnchor => cases zSt <;> cases hVal
      | spatial y0 x0 =>
        cases zSt with
        | constAnchor => cases hVal
        | spatial y1 x1 =>
          replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
          replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h3, hVal⟩
          replace hVal := except_pure_ok hVal; subst hVal
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
          rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hxC⟩, hzC⟩, hoC⟩
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h2
          rcases h2 with ⟨hCompatY, hCompatX⟩
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h3
          have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim :=
            ⟨h3.1.1.1.1.1.1.1.2, h3.1.1.1.1.1.1.2, h3.1.2, h3.2⟩
          clear h3
          have hXM := hInv fX (.spatial y0 x0) hLuX
          have hZM := hInv fZ (.spatial y1 x1) hLuZ
          dsimp -zeta only [evalDagNode] at hF hT
          cases hFXLu : lookupDagVal fEnv fX with
          | none => simp [hFXLu] at hF
          | some fxP =>
            cases hFZLu : lookupDagVal fEnv fZ with
            | none => simp [hFXLu, hFZLu] at hF
            | some fzP =>
              cases hTXLu : lookupDagVal tEnv fX with
              | none => simp [hTXLu] at hT
              | some txP =>
                cases hTZLu : lookupDagVal tEnv fZ with
                | none => simp [hTXLu, hTZLu] at hT
                | some tzP =>
                  rcases fxP with ⟨fxd, fxt⟩; rcases fzP with ⟨fzd, fzt⟩
                  rcases txP with ⟨txd, txt⟩; rcases tzP with ⟨tzd, tzt⟩
                  simp only [hFXLu, hFZLu, hTXLu, hTZLu] at hF hT
                  obtain ⟨⟨rfl, rfl, _⟩, hF1⟩ := option_dite_some hF
                  obtain ⟨hFb, hF2⟩ := option_dite_some hF1; cases hF2
                  obtain ⟨⟨rfl, rfl, _⟩, hT1⟩ := option_dite_some hT
                  obtain ⟨hTb, hT2⟩ := option_dite_some hT1; cases hT2
                  rcases intersectAxis_inv hXM.1 hZM.1 hCompatY with ⟨hiyI, hiyF, hiyT, hiyO, hiyMem⟩
                  rcases intersectAxis_inv hXM.2.1 hZM.2.1 hCompatX with ⟨hixI, hixF, hixT, hixO, hixMem⟩
                  rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                  rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                  unfold axisCompat at hCompatY hCompatX
                  simp only [Bool.and_eq_true, beq_iff_eq] at hCompatY hCompatX
                  refine tileEnvMatches_cons_spatial hInv hiyI hixI hoC
                    (hDims.1.trans hiyF.symm) (hDims.2.1.trans hixF.symm)
                    (hDims.2.2.1.trans hiyT.symm) (hDims.2.2.2.trans hixT.symm)
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
                  have hyM := hiyMem y hyLo hyHi
                  have hxM := hixMem x hxLo hxHi
                  apply hBinCongr
                  · exact bget_spatial_eq hxC hfxH hfxW htxH htxW ⟨hiyO, hixO⟩
                      hyM.1 hyM.2.1 hxM.1 hxM.2.1 (by omega) (by omega) (by omega) (by omega) hXPix
                  · exact bget_spatial_eq hzC hfzH hfzW htzH htzW
                      ⟨hiyO.trans hCompatY.2, hixO.trans hCompatX.2⟩
                      hyM.2.2.1 hyM.2.2.2 hxM.2.2.1 hxM.2.2.2 (by omega) (by omega) (by omega) (by omega) hZPix
        | broadcast1x1 =>
          replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
          replace hVal := except_pure_ok hVal; subst hVal
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
          rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hxC⟩, hzC⟩, hoC⟩
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
          have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim :=
            ⟨h2.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.2, h2.1.2, h2.2⟩
          clear h2
          have hXM := hInv fX (.spatial y0 x0) hLuX
          have hZM := hInv fZ .broadcast1x1 hLuZ
          dsimp -zeta only [evalDagNode] at hF hT
          cases hFXLu : lookupDagVal fEnv fX with
          | none => simp [hFXLu] at hF
          | some fxP =>
            cases hFZLu : lookupDagVal fEnv fZ with
            | none => simp [hFXLu, hFZLu] at hF
            | some fzP =>
              cases hTXLu : lookupDagVal tEnv fX with
              | none => simp [hTXLu] at hT
              | some txP =>
                cases hTZLu : lookupDagVal tEnv fZ with
                | none => simp [hTXLu, hTZLu] at hT
                | some tzP =>
                  rcases fxP with ⟨fxd, fxt⟩; rcases fzP with ⟨fzd, fzt⟩
                  rcases txP with ⟨txd, txt⟩; rcases tzP with ⟨tzd, tzt⟩
                  simp only [hFXLu, hFZLu, hTXLu, hTZLu] at hF hT
                  obtain ⟨⟨rfl, rfl, _⟩, hF1⟩ := option_dite_some hF
                  obtain ⟨hFb, hF2⟩ := option_dite_some hF1; cases hF2
                  obtain ⟨⟨rfl, rfl, _⟩, hT1⟩ := option_dite_some hT
                  obtain ⟨hTb, hT2⟩ := option_dite_some hT1; cases hT2
                  rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                  rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                  refine tileEnvMatches_cons_spatial hInv hXM.1 hXM.2.1 hoC
                    hDims.1 hDims.2.1 hDims.2.2.1 hDims.2.2.2
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
                  apply hBinCongr
                  · exact bget_spatial_eq hxC hfxH hfxW htxH htxW ⟨rfl, rfl⟩
                      hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega) hXPix
                  · exact bget_bcast1x1_eq hzC hfzH hfzW htzH htzW hZPix
      | broadcast1x1 =>
        cases zSt with
        | constAnchor => cases hVal
        | spatial y1 x1 =>
          replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
          replace hVal := except_pure_ok hVal; subst hVal
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
          rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hxC⟩, hzC⟩, hoC⟩
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
          have hDims : foD.h = y1.fullDim ∧ foD.w = x1.fullDim ∧ toD.h = y1.tileDim ∧ toD.w = x1.tileDim :=
            ⟨h2.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.2, h2.1.2, h2.2⟩
          clear h2
          have hXM := hInv fX .broadcast1x1 hLuX
          have hZM := hInv fZ (.spatial y1 x1) hLuZ
          dsimp -zeta only [evalDagNode] at hF hT
          cases hFXLu : lookupDagVal fEnv fX with
          | none => simp [hFXLu] at hF
          | some fxP =>
            cases hFZLu : lookupDagVal fEnv fZ with
            | none => simp [hFXLu, hFZLu] at hF
            | some fzP =>
              cases hTXLu : lookupDagVal tEnv fX with
              | none => simp [hTXLu] at hT
              | some txP =>
                cases hTZLu : lookupDagVal tEnv fZ with
                | none => simp [hTXLu, hTZLu] at hT
                | some tzP =>
                  rcases fxP with ⟨fxd, fxt⟩; rcases fzP with ⟨fzd, fzt⟩
                  rcases txP with ⟨txd, txt⟩; rcases tzP with ⟨tzd, tzt⟩
                  simp only [hFXLu, hFZLu, hTXLu, hTZLu] at hF hT
                  obtain ⟨⟨rfl, rfl, _⟩, hF1⟩ := option_dite_some hF
                  obtain ⟨hFb, hF2⟩ := option_dite_some hF1; cases hF2
                  obtain ⟨⟨rfl, rfl, _⟩, hT1⟩ := option_dite_some hT
                  obtain ⟨hTb, hT2⟩ := option_dite_some hT1; cases hT2
                  rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                  rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                  refine tileEnvMatches_cons_spatial hInv hZM.1 hZM.2.1 hoC
                    hDims.1 hDims.2.1 hDims.2.2.1 hDims.2.2.2
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
                  apply hBinCongr
                  · exact bget_bcast1x1_eq hxC hfxH hfxW htxH htxW hXPix
                  · exact bget_spatial_eq hzC hfzH hfzW htzH htzW ⟨rfl, rfl⟩
                      hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega) hZPix
        | broadcast1x1 =>
          replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
          replace hVal := except_pure_ok hVal; subst hVal
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
          rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hxC⟩, hzC⟩, hoC⟩
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
          have hDims : foD.h = 1 ∧ foD.w = 1 ∧ toD.h = 1 ∧ toD.w = 1 :=
            ⟨h2.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.2, h2.1.2, h2.2⟩
          clear h2
          have hXM := hInv fX .broadcast1x1 hLuX
          have hZM := hInv fZ .broadcast1x1 hLuZ
          dsimp -zeta only [evalDagNode] at hF hT
          cases hFXLu : lookupDagVal fEnv fX with
          | none => simp [hFXLu] at hF
          | some fxP =>
            cases hFZLu : lookupDagVal fEnv fZ with
            | none => simp [hFXLu, hFZLu] at hF
            | some fzP =>
              cases hTXLu : lookupDagVal tEnv fX with
              | none => simp [hTXLu] at hT
              | some txP =>
                cases hTZLu : lookupDagVal tEnv fZ with
                | none => simp [hTXLu, hTZLu] at hT
                | some tzP =>
                  rcases fxP with ⟨fxd, fxt⟩; rcases fzP with ⟨fzd, fzt⟩
                  rcases txP with ⟨txd, txt⟩; rcases tzP with ⟨tzd, tzt⟩
                  simp only [hFXLu, hFZLu, hTXLu, hTZLu] at hF hT
                  obtain ⟨⟨rfl, rfl, _⟩, hF1⟩ := option_dite_some hF
                  obtain ⟨hFb, hF2⟩ := option_dite_some hF1; cases hF2
                  obtain ⟨⟨rfl, rfl, _⟩, hT1⟩ := option_dite_some hT
                  obtain ⟨hTb, hT2⟩ := option_dite_some hT1; cases hT2
                  rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                  rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                  refine tileEnvMatches_cons_bcast1x1 hInv hoC
                    hDims.1 hDims.2.1 hDims.2.2.1 hDims.2.2.2
                    fun ch hchF hchT hyF hxF hyT hxT => ?_
                  apply hBinCongr
                  · exact bget_bcast1x1_eq hxC hfxH hfxW htxH htxW hXPix
                  · exact bget_bcast1x1_eq hzC hfzH hfzW htzH htzW hZPix

private theorem validateTileNodePair_neConv_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fDw tDw : Bool} {fW tW : Array UInt16} {fB tB : Option (Array UInt16)}
    {fAct tAct : ConvActDesc} {fHx fVy tHx tVy : Nat} {fEp tEp : Bool}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.neConv fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fDw fW fB fAct fHx fVy fEp)
      (.neConv tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tDw tW tB tAct tHx tVy tEp) = .ok stEnv')
    (hF : evalDagNode fEnv (.neConv fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fDw fW fB fAct fHx fVy fEp) = some fEnv')
    (hT : evalDagNode tEnv (.neConv tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tDw tW tB tAct tHx tVy tEp) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h3, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨yOut, hStepY, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨xOut, hStepX, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h3
      rcases h3 with ⟨⟨⟨hMod1, hMod2⟩, hMod3⟩, hMod4⟩
      have hInM := hInv fIn (.spatial yIn xIn) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          cases hFBias : effectiveConvBias? (fOutD.c * (fHx * fVy)) fB fAct with
          | none => simp [hFLu, hFBias] at hF
          | some effB =>
            have hTBias : effectiveConvBias? (tOutD.c * (fHx * fVy)) fB fAct = some effB := by
              rw [← hCoutEq]; exact hFBias
            simp only [hFLu, hTLu, hFBias, hTBias] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            rcases hInM with ⟨hyInI, hxInI, hInMP⟩
            rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
            rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
            rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
            have hFOH : fOutD.h = yOut.fullDim := by rw [hyOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod1)]
            have hFOW : fOutD.w = xOut.fullDim := by rw [hxOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod2)]
            have hTOH : tOutD.h = yOut.tileDim := by rw [hyOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod3)]
            have hTOW : tOutD.w = xOut.tileDim := by rw [hxOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod4)]
            refine tileEnvMatches_cons_spatial hInv hyOutI hxOutI hCoutEq hFOH hFOW hTOH hTOW
              fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
            dsimp only
            rcases hyBr y hyLo hyHi with ⟨hPyEq, _, _, _, hYTap⟩
            rcases hxBr x hxLo hxHi with ⟨hPxEq, _, _, _, hXTap⟩
            rw [← hPyEq, ← hPxEq]
            apply congrArg fAct.eval
            have hCinW : (if fDw = true then 1 else td.c) = (if fDw = true then 1 else fd.c) := by rw [hCinEq]
            rw [hCinW]
            exact evalNeConvPixel_window_eq
              (fun ky hky => by simpa only [htdH, hfdH] using (hYTap ky hky).1)
              (fun kx hkx => by simpa only [htdW, hfdW] using (hXTap kx hkx).1)
              (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 =>
                window_tap_dite_eq hCinEq hfdH hfdW htdH htdW
                  (hYTap ky hky).2 (hXTap kx hkx).2 hyInI.2.2.1 hxInI.2.2.1 hy1 hy2 hx1 hx2 hInPix)
    | constAnchor =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at h2
      rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        hfdH⟩, hfdW⟩, htdH⟩, htdW⟩, hfoH⟩, hfoW⟩, htoH⟩, htoW⟩, hAll0⟩
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          cases hFBias : effectiveConvBias? (fOutD.c * (1 * 1)) fB fAct with
          | none => simp only [hFLu, hFBias] at hF; cases hF
          | some effB =>
            have hTBias : effectiveConvBias? (tOutD.c * (1 * 1)) fB fAct = some effB := by
              rw [← hCoutEq]; exact hFBias
            simp only [hFLu, hTLu, hFBias, hTBias] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            refine tileEnvMatches_cons_bcast1x1 hInv hCoutEq hfoH hfoW htoH htoW
              fun ch hchF hchT hyF hxF hyT hxT => ?_
            dsimp only
            apply congrArg fAct.eval
            have hCinW : (if false = true then 1 else td.c) = (if false = true then 1 else fd.c) := by rw [hCinEq]
            rw [hCinW]
            apply evalNeConvPixel_zeroWeights_eq
            intro ci tp
            have hAllList : ∀ x ∈ fW.toList, (x &&& 0x7fff) == 0 := by
              rw [Array.all_eq_true] at hAll0
              intro x hx
              rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
              simpa only [Array.getElem_toList] using hAll0 i (by simpa using hi)
            let idx := (((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp
            by_cases hlt : idx < fW.size
            · unfold Array.getD; rw [dite_pos' hlt]; exact hAllList _ (Array.getElem_mem_toList hlt)
            · unfold Array.getD; rw [dite_neg' hlt]; rfl
    | broadcast1x1 =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
      rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        hfdH⟩, hfdW⟩, htdH⟩, htdW⟩, hfoH⟩, hfoW⟩, htoH⟩, htoW⟩
      have hInM := hInv fIn .broadcast1x1 hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          cases hFBias : effectiveConvBias? (fOutD.c * (1 * 1)) fB fAct with
          | none => simp only [hFLu, hFBias] at hF; cases hF
          | some effB =>
            have hTBias : effectiveConvBias? (tOutD.c * (1 * 1)) fB fAct = some effB := by
              rw [← hCoutEq]; exact hFBias
            simp only [hFLu, hTLu, hFBias, hTBias] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            rcases hInM fd ft td tt hFLu hTLu with ⟨_, _, _, _, _, hInPix⟩
            refine tileEnvMatches_cons_bcast1x1 hInv hCoutEq hfoH hfoW htoH htoW
              fun ch hchF hchT hyF hxF hyT hxT => ?_
            dsimp only
            apply congrArg fAct.eval
            have hCinW : (if fDw = true then 1 else td.c) = (if fDw = true then 1 else fd.c) := by rw [hCinEq]
            rw [hCinW]
            exact evalNeConvPixel_window_eq
              (fun _ _ => by rw [htdH, hfdH])
              (fun _ _ => by rw [htdW, hfdW])
              (fun ci _ ky hky kx hkx _ _ _ _ => by
                have hky0 : ky = 0 := by omega
                have hkx0 : kx = 0 := by omega
                subst hky0; subst hkx0
                have hz0 : (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat = 0 := rfl
                by_cases hInChF : (if fDw = true then ch else ci) < fd.c
                · have hInChT : (if fDw = true then ch else ci) < td.c := hCinEq ▸ hInChF
                  have h1c : (if fDw = true then ch else ci) < td.c ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w :=
                    ⟨hInChT, by omega, by omega⟩
                  have h2c : (if fDw = true then ch else ci) < fd.c ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w :=
                    ⟨hInChF, by omega, by omega⟩
                  rw [dite_pos' h1c, dite_pos' h2c]
                  simpa only [hz0] using hInPix (if fDw = true then ch else ci) hInChF hInChT
                    (by omega) (by omega) (by omega) (by omega)
                · have h1c : ¬((if fDw = true then ch else ci) < td.c ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w) :=
                    fun h => hInChF (hCinEq.symm ▸ h.1)
                  have h2c : ¬((if fDw = true then ch else ci) < fd.c ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                      (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w) :=
                    fun h => hInChF h.1
                  rw [dite_neg' h1c, dite_neg' h2c])

private theorem validateTileNodePair_neConvQuant_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fPt fPl tKh tKw tPt tPl : Nat}
    {fQW tQW : QuantConvWeights} {fB tB : Option (Array UInt16)}
    {fAct tAct : ConvActDesc}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.neConvQuant fIn fOut fInD fOutD fKh fKw fPt fPl fQW fB fAct)
      (.neConvQuant tIn tOut tInD tOutD tKh tKw tPt tPl tQW tB tAct) = .ok stEnv')
    (hF : evalDagNode fEnv (.neConvQuant fIn fOut fInD fOutD fKh fKw fPt fPl fQW fB fAct) = some fEnv')
    (hT : evalDagNode tEnv (.neConvQuant tIn tOut tInD tOutD tKh tKw tPt tPl tQW tB tAct) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | broadcast1x1 => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨yOut, hStepY, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨xOut, hStepX, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hInM := hInv fIn (.spatial yIn xIn) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hF1⟩ := option_dite_some hF
          obtain ⟨rfl, hT1⟩ := option_dite_some hT
          cases hEvF : evalNeConvQuantTensor fd fOutD fKh fKw fPt fPl fQW fB fAct ft with
          | none => rw [hEvF] at hF1; cases hF1
          | some outF =>
            cases hEvT : evalNeConvQuantTensor td tOutD fKh fKw tPt tPl fQW fB fAct tt with
            | none => rw [hEvT] at hT1; cases hT1
            | some outT =>
              rw [hEvF] at hF1; cases hF1
              rw [hEvT] at hT1; cases hT1
              rcases hInM with ⟨hyInI, hxInI, hInMP⟩
              rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
              rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
              rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
              refine tileEnvMatches_cons_spatial hInv hyOutI hxOutI hCoutEq
                (by simpa using hyOutF.symm) (by simpa using hxOutF.symm)
                (by simpa using hyOutT.symm) (by simpa using hxOutT.symm)
                fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
              rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
              rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
              exact evalNeConvQuantTensor_window_eq hCinEq hEvT hEvF hchT hchF hyT hxT hyF hxF
                (fun ky hky => by simpa only [Nat.div_one, Nat.mul_one, htdH, hfdH] using (hYTap ky hky).1)
                (fun kx hkx => by simpa only [Nat.div_one, Nat.mul_one, htdW, hfdW] using (hXTap kx hkx).1)
                (fun ci hciT hciF ky hky kx hkx h1y h2x _ _ =>
                  window_tap_quant_eq htdH htdW
                    (by simpa only [Nat.div_one, Nat.mul_one] using (hYTap ky hky).2)
                    (by simpa only [Nat.div_one, Nat.mul_one] using (hXTap kx hkx).2)
                    hciT hciF h1y h2x hInPix)

private theorem validateTileNodePair_pePool_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fKind tKind : PePoolKind}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.pePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind)
      (.pePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = .ok stEnv')
    (hF : evalDagNode fEnv (.pePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind) = some fEnv')
    (hT : evalDagNode tEnv (.pePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | broadcast1x1 => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨yOut, hStepY, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨xOut, hStepX, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hInM := hInv fIn (.spatial yIn xIn) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM with ⟨hyInI, hxInI, hInMP⟩
          rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
          rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
          rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
          refine tileEnvMatches_cons_spatial hInv hyOutI hxOutI hCoutEq
            (by simpa using hyOutF.symm) (by simpa using hxOutF.symm)
            (by simpa using hyOutT.symm) (by simpa using hxOutT.symm)
            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
          rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
          rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
          exact evalPePoolPixel_window_eq
            (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
            (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
            (fun ky hky kx hkx hy1 hy2 hx1 hx2 =>
              window_tap_dite_eq hCinEq hfdH hfdW htdH htdW
                (by simpa only [Nat.div_one] using (hYTap ky hky).2)
                (by simpa only [Nat.div_one] using (hXTap kx hkx).2)
                hyInI.2.2.1 hxInI.2.2.1 hy1 hy2 hx1 hx2 hInPix)

private theorem validateTileNodePair_nePool_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fKind tKind : NePoolKind}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.nePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind)
      (.nePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = .ok stEnv')
    (hF : evalDagNode fEnv (.nePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind) = some fEnv')
    (hT : evalDagNode tEnv (.nePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | broadcast1x1 => cases hVal
    | spatial yIn xIn =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨yOut, hStepY, hVal⟩
      replace hVal := except_bind_ok hVal; rcases hVal with ⟨xOut, hStepX, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hCinEq⟩, hCoutEq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hInM := hInv fIn (.spatial yIn xIn) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM with ⟨hyInI, hxInI, hInMP⟩
          rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
          rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
          rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
          refine tileEnvMatches_cons_spatial hInv hyOutI hxOutI hCoutEq
            (by simpa using hyOutF.symm) (by simpa using hxOutF.symm)
            (by simpa using hyOutT.symm) (by simpa using hxOutT.symm)
            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
          rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
          rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
          exact evalNePoolPixel_window_eq
            (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
            (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
            (fun ky hky kx hkx hy1 hy2 hx1 hx2 =>
              window_tap_dite_eq hCinEq hfdH hfdW htdH htdW
                (by simpa only [Nat.div_one] using (hYTap ky hky).2)
                (by simpa only [Nat.div_one] using (hXTap kx hkx).2)
                hyInI.2.2.1 hxInI.2.2.1 hy1 hy2 hx1 hx2 hInPix)

private theorem validateTileNodePair_cSlice_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims} {fC0 tC0 : Nat}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.cSlice fIn fOut fInD fOutD fC0) (.cSlice tIn tOut tInD tOutD tC0) = .ok stEnv')
    (hF : evalDagNode fEnv (.cSlice fIn fOut fInD fOutD fC0) = some fEnv')
    (hT : evalDagNode tEnv (.cSlice tIn tOut tInD tOutD tC0) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | spatial ySt xSt =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hCoutEq⟩
      have hInM := hInv fIn (.spatial ySt xSt) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨⟨rfl, hfh, hfw, hfc⟩, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨⟨rfl, hth, htw, htc⟩, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM with ⟨hyI, hxI, hMP⟩
          rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
          exact tileEnvMatches_cons_spatial hInv hyI hxI hCoutEq
            (hfh.trans hfH) (hfw.trans hfW) (hth.trans htH) (htw.trans htW)
            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT =>
              hPix (fC0 + ch) y x (by omega) (by omega) hyLo hyHi hxLo hxHi (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)
    | broadcast1x1 =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hCoutEq⟩
      have hInM := hInv fIn .broadcast1x1 hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨⟨rfl, hfh, hfw, hfc⟩, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨⟨rfl, hth, htw, htc⟩, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
          exact tileEnvMatches_cons_bcast1x1 hInv hCoutEq
            (hfh.trans hfH) (hfw.trans hfW) (hth.trans htH) (htw.trans htW)
            fun ch hchF hchT hyF hxF hyT hxT =>
              hPix (fC0 + ch) (by omega) (by omega) (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)

private theorem validateTileNodePair_cConcat_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIns tIns : List ValueId} {fOut tOut : ValueId}
    {fInDs tInDs : List TensorDims} {fOutD tOutD : TensorDims}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.cConcat fIns fOut fInDs fOutD) (.cConcat tIns tOut tInDs tOutD) = .ok stEnv')
    (hF : evalDagNode fEnv (.cConcat fIns fOut fInDs fOutD) = some fEnv')
    (hT : evalDagNode tEnv (.cConcat tIns tOut tInDs tOutD) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨outSt, hCat, hVal⟩
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
  rcases h1 with ⟨⟨rfl, rfl⟩, hCoutEq⟩
  dsimp -zeta only [evalDagNode] at hF hT
  dsimp only at hF hT
  cases hFLu : lookupDagConcatInputs fEnv fOutD.h fOutD.w fIns fInDs with
  | none => rw [hFLu] at hF; cases hF
  | some fTs =>
    cases hTLu : lookupDagConcatInputs tEnv tOutD.h tOutD.w fIns tInDs with
    | none => rw [hTLu] at hT; cases hT
    | some tTs =>
      rw [hFLu] at hF; cases hF
      rw [hTLu] at hT; cases hT
      rcases validateConcatInputs_sound hInv hCat hFLu hTLu with
        ⟨ySt, xSt, rfl, hyI, hxI, hyF, hxF, hyT, hxT, hPix⟩ | ⟨rfl, h1', h2', h3', h4', hPix⟩
      · replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
        replace hVal := except_pure_ok hVal; subst hVal
        exact tileEnvMatches_cons_spatial hInv hyI hxI hCoutEq hyF.symm hxF.symm hyT.symm hxT.symm
          fun ch y x _ _ hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT' => hPix ch y x hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT'
      · replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨_, hVal⟩
        replace hVal := except_pure_ok hVal; subst hVal
        exact tileEnvMatches_cons_bcast1x1 hInv hCoutEq h1' h2' h3' h4'
          fun ch _ _ hyF' hxF' hyT' hxT' => hPix ch hyF' hxF' hyT' hxT'

private theorem validateTileNodePair_neChannelReduce_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims} {fKind tKind : NeChannelReduceKind}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.neChannelReduce fIn fOut fInD fOutD fKind)
      (.neChannelReduce tIn tOut tInD tOutD tKind) = .ok stEnv')
    (hF : evalDagNode fEnv (.neChannelReduce fIn fOut fInD fOutD fKind) = some fEnv')
    (hT : evalDagNode tEnv (.neChannelReduce tIn tOut tInD tOutD tKind) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some inSt =>
    rw [hLu] at hVal; replace hVal := except_bind_pure_ok hVal
    cases inSt with
    | constAnchor => cases hVal
    | spatial ySt xSt =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hCinEq⟩, hCoutEq⟩
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
      have hDims : fOutD.h = ySt.fullDim ∧ fOutD.w = xSt.fullDim ∧ tOutD.h = ySt.tileDim ∧ tOutD.w = xSt.tileDim :=
        ⟨h2.1.1.1.1.1.2, h2.1.1.1.1.2, h2.1.2, h2.2⟩
      clear h2
      have hInM := hInv fIn (.spatial ySt xSt) hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM with ⟨hyI, hxI, hMP⟩
          rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
          refine tileEnvMatches_cons_spatial hInv hyI hxI hCoutEq hDims.1 hDims.2.1 hDims.2.2.1 hDims.2.2.2
            fun ch y x _ _ hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_
          dsimp only
          exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
            have h1c : ci < td.c ∧ y - ySt.origin < td.h ∧ x - xSt.origin < td.w := ⟨by omega, by omega, by omega⟩
            have h2c : ci < fd.c ∧ y < fd.h ∧ x < fd.w := ⟨hci, by omega, by omega⟩
            rw [dite_pos' h1c, dite_pos' h2c]
            exact hPix ci y x hci h1c.1 hyLo hyHi hxLo hxHi h2c.2.1 h2c.2.2 h1c.2.1 h1c.2.2
    | broadcast1x1 =>
      replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h2, hVal⟩
      replace hVal := except_pure_ok hVal; subst hVal
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
      rcases h1 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hCinEq⟩, hCoutEq⟩
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
      have hDims : fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 :=
        ⟨h2.1.1.1.1.1.2, h2.1.1.1.1.2, h2.1.2, h2.2⟩
      clear h2
      have hInM := hInv fIn .broadcast1x1 hLu
      dsimp -zeta only [evalDagNode] at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
          refine tileEnvMatches_cons_bcast1x1 hInv hCoutEq hDims.1 hDims.2.1 hDims.2.2.1 hDims.2.2.2
            fun ch _ _ hyF hxF hyT hxT => ?_
          dsimp only
          exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
            have h1c : ci < td.c ∧ 0 < td.h ∧ 0 < td.w := ⟨by omega, by omega, by omega⟩
            have h2c : ci < fd.c ∧ 0 < fd.h ∧ 0 < fd.w := ⟨hci, by omega, by omega⟩
            rw [dite_pos' h1c, dite_pos' h2c]
            exact hPix ci hci h1c.1 h2c.2.1 h2c.2.2 h1c.2.1 h1c.2.2

private theorem validateTileNodePair_constAnchor_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD tInD : TensorDims}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.constAnchor fIn fOut fInD) (.constAnchor tIn tOut tInD) = .ok stEnv')
    (hF : evalDagNode fEnv (.constAnchor fIn fOut fInD) = some fEnv')
    (hT : evalDagNode tEnv (.constAnchor tIn tOut tInD) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  dsimp -zeta only [validateTileNodePair] at hVal
  replace hVal := except_ite_throw_ok hVal; rcases hVal with ⟨h1, hVal⟩
  cases hLu : lookupTileState stEnv fIn with
  | none => rw [hLu] at hVal; cases hVal
  | some _ =>
    rw [hLu] at hVal; replace hVal := except_pure_ok hVal; subst hVal
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, _⟩
    dsimp -zeta only [evalDagNode] at hF hT
    cases hFLu : lookupDagVal fEnv fIn with
    | none => simp [hFLu] at hF
    | some fPair =>
      cases hTLu : lookupDagVal tEnv fIn with
      | none => simp [hTLu] at hT
      | some tPair =>
        rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
        simp only [hFLu, hTLu] at hF hT
        obtain ⟨⟨rfl, _, _, _⟩, hFSome⟩ := option_dite_some hF; cases hFSome
        obtain ⟨⟨rfl, _, _, _⟩, hTSome⟩ := option_dite_some hT; cases hTSome
        exact tileEnvMatches_cons hInv trivial

private theorem validateTileNodePair_cOps_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fNd tNd : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv fNd tNd = .ok stEnv')
    (hF : evalDagNode fEnv fNd = some fEnv')
    (hT : evalDagNode tEnv tNd = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  cases fNd with
  | unary _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_unary_sound hInv hVal hF hT | cases hVal
  | binary _ _ _ _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_binary_sound hInv hVal hF hT | cases hVal
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_neConv_sound hInv hVal hF hT | cases hVal
  | neConvQuant _ _ _ _ _ _ _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_neConvQuant_sound hInv hVal hF hT | cases hVal
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_pePool_sound hInv hVal hF hT | cases hVal
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_nePool_sound hInv hVal hF hT | cases hVal
  | cSlice _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_cSlice_sound hInv hVal hF hT | cases hVal
  | cConcat _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_cConcat_sound hInv hVal hF hT | cases hVal
  | neChannelReduce _ _ _ _ _ => cases tNd <;> first | exact validateTileNodePair_neChannelReduce_sound hInv hVal hF hT | cases hVal
  | constAnchor _ _ _ => cases tNd <;> first | exact validateTileNodePair_constAnchor_sound hInv hVal hF hT | cases hVal
  | peReduce _ _ _ _ _ _ _ | reshape _ _ _ _ _ | transpose _ _ _ _ _ | matmulTr _ _ _ _ _
  | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
    cases hVal

/-- Soundness of lockstep DAG spatial validity propagation (`validateTileNodes`). -/
theorem validateTileNodes_sound :
    ∀ {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
      {fNodes tNodes : List DagAneNode},
      TileEnvMatches stEnv fEnv tEnv →
      validateTileNodes stEnv fNodes tNodes = .ok stEnv' →
      evalDagNodes fEnv fNodes = some fEnv' →
      evalDagNodes tEnv tNodes = some tEnv' →
      TileEnvMatches stEnv' fEnv' tEnv'
  | _, _, _, _, _, _, [], [], hInv, hVal, hF, hT => by
    cases hVal; cases hF; cases hT; exact hInv
  | stEnv, stEnv', fEnv, fEnv', tEnv, tEnv', fNd :: fRest, tNd :: tRest, hInv, hVal, hF, hT => by
    unfold validateTileNodes at hVal
    obtain ⟨stMid, hStep, hRest⟩ := except_bind_ok hVal
    unfold evalDagNodes at hF hT
    cases hFMid : evalDagNode fEnv fNd with
    | none => simp [hFMid] at hF
    | some fMid =>
      cases hTMid : evalDagNode tEnv tNd with
      | none => simp [hTMid] at hT
      | some tMid =>
        simp only [hFMid, hTMid] at hF hT
        exact validateTileNodes_sound (validateTileNodePair_cOps_sound hInv hStep hFMid hTMid) hRest hF hT
  | _, _, _, _, _, _, [], _ :: _, _, hVal, _, _ => by cases hVal
  | _, _, _, _, _, _, _ :: _, [], _, hVal, _, _ => by cases hVal

end Vane.Proofs
