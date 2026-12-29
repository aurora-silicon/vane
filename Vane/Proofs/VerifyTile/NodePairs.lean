module

import Vane.Proofs.ProofHelpers
public import Vane.Proofs.VerifyTile.Env
import Vane.Proofs.VerifyTile.Partition
import Vane.Proofs.MachineFootprint.Common.Core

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

private theorem validateTileNodePair_unary_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fD tD : TensorDims} {fOp tOp : DagNodeOp}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.unary fIn fOut fD fOp) (.unary tIn tOut tD tOp) = .ok stEnv')
    (hF : evalDagNode fEnv (.unary fIn fOut fD fOp) = some fEnv')
    (hT : evalDagNode tEnv (.unary tIn tOut tD tOp) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fOp = tOp ∧ fD.c = tD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT
          cases hFSome; cases hTSome
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hC, hfH, hfW, htH, htW, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            exact congrArg (evalDagUnaryOp fOp) (hPix ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hC, hfH, hfW, htH, htW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
            exact congrArg (evalDagUnaryOp fOp) (hPix ch hchF hchT hyF hxF hyT hxT)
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
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fX = tX ∧ fZ = tZ ∧ fOut = tOut ∧ fOp = tOp ∧ fRev = tRev ∧
        fxD.c = txD.c ∧ fzD.c = tzD.c ∧ foD.c = toD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, rfl, rfl, hxC, hzC, hoC⟩
    cases hLuX : lookupTileState stEnv fX with
    | none => rw [hLuX] at h1; cases h1.2
    | some xSt =>
      rw [hLuX] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      cases hLuZ : lookupTileState stEnv fZ with
      | none => rw [hLuZ] at h1; cases h1.2
      | some zSt =>
        rw [hLuZ] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
        have hXM := hInv fX xSt hLuX
        have hZM := hInv fZ zSt hLuZ
        unfold evalDagNode at hF hT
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
                have hBinCongr : ∀ a1 a2 b1 b2, a1 = a2 → b1 = b2 →
                    (if fRev = true then peF16Binary (peBinOpToMachine fOp) b1 a1
                     else peF16Binary (peBinOpToMachine fOp) a1 b1) =
                    (if fRev = true then peF16Binary (peBinOpToMachine fOp) b2 a2
                     else peF16Binary (peBinOpToMachine fOp) a2 b2) := by
                  rintro _ _ _ _ rfl rfl; rfl
                cases xSt with
                | constAnchor => cases zSt <;> cases h1.2
                | spatial y0 x0 =>
                  cases zSt with
                  | constAnchor => cases h1.2
                  | spatial y1 x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have h3 := except_ite_throw_ok h2.2
                    have hPure := except_pure_ok h3.2; subst hPure
                    have hCompatY : axisCompat y0 y1 = true := by
                      have := h2.1
                      cases hy : axisCompat y0 y1 <;> cases hx : axisCompat x0 x1 <;>
                        (simp only [hy, hx, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at this;
                         first | rfl | cases this)
                    have hCompatX : axisCompat x0 x1 = true := by
                      have := h2.1
                      cases hy : axisCompat y0 y1 <;> cases hx : axisCompat x0 x1 <;>
                        (simp only [hy, hx, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at this;
                         first | rfl | cases this)
                    have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim := by
                      have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases intersectAxis_inv hXM.1 hZM.1 hCompatY with ⟨hiyI, hiyF, hiyT, hiyO, hiyMem⟩
                    rcases intersectAxis_inv hXM.2.1 hZM.2.1 hCompatX with ⟨hixI, hixF, hixT, hixO, hixMem⟩
                    rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    have hEqY1 : y1.fullDim = y0.fullDim ∧ y1.tileDim = y0.tileDim ∧ y1.origin = y0.origin := by
                      unfold axisCompat at hCompatY; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatY
                      exact ⟨hCompatY.1.1.symm, hCompatY.1.2.symm, hCompatY.2.symm⟩
                    have hEqX1 : x1.fullDim = x0.fullDim ∧ x1.tileDim = x0.tileDim ∧ x1.origin = x0.origin := by
                      unfold axisCompat at hCompatX; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatX
                      exact ⟨hCompatX.1.1.symm, hCompatX.1.2.symm, hCompatX.2.symm⟩
                    refine tileEnvMatches_cons hInv ⟨hiyI, hixI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1.trans hiyF.symm, hDims.2.1.trans hixF.symm,
                            hDims.2.2.1.trans hiyT.symm, hDims.2.2.2.trans hixT.symm,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    have hyM := hiyMem y hyLo hyHi
                    have hxM := hixMem x hxLo hxHi
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fxd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx txd.h (y - (intersectAxis y0 y1).origin) = y - y0.origin := by
                        rw [hiyO]; exact bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx txd.w (x - (intersectAxis x0 x1).origin) = x - x0.origin := by
                        rw [hixO]; exact bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) y x (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        hyM.1 hyM.2.1 hxM.1 hxM.2.1 (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fzd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx tzd.h (y - (intersectAxis y0 y1).origin) = y - y1.origin := by
                        rw [hiyO, hEqY1.2.2]; exact bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx tzd.w (x - (intersectAxis x0 x1).origin) = x - x1.origin := by
                        rw [hixO, hEqX1.2.2]; exact bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) y x (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        hyM.2.2.1 hyM.2.2.2 hxM.2.2.1 hxM.2.2.2 (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                  | broadcast1x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv ⟨hXM.1, hXM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fxd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx txd.h (y - y0.origin) = y - y0.origin := bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx txd.w (x - x0.origin) = x - x0.origin := bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) y x (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = 0 := by simp [bcastIdx, hfzH]
                      have hbxF : bcastIdx fzd.w x = 0 := by simp [bcastIdx, hfzW]
                      have hbyT : bcastIdx tzd.h (y - y0.origin) = 0 := by simp [bcastIdx, htzH]
                      have hbxT : bcastIdx tzd.w (x - x0.origin) = 0 := by simp [bcastIdx, htzW]
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                | broadcast1x1 =>
                  cases zSt with
                  | constAnchor => cases h1.2
                  | spatial y1 x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = y1.fullDim ∧ foD.w = x1.fullDim ∧ toD.h = y1.tileDim ∧ toD.w = x1.tileDim := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv ⟨hZM.1, hZM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = 0 := by simp [bcastIdx, hfxH]
                      have hbxF : bcastIdx fxd.w x = 0 := by simp [bcastIdx, hfxW]
                      have hbyT : bcastIdx txd.h (y - y1.origin) = 0 := by simp [bcastIdx, htxH]
                      have hbxT : bcastIdx txd.w (x - x1.origin) = 0 := by simp [bcastIdx, htxW]
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fzd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx tzd.h (y - y1.origin) = y - y1.origin := bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx tzd.w (x - x1.origin) = x - x1.origin := bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) y x (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                  | broadcast1x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = 1 ∧ foD.w = 1 ∧ toD.h = 1 ∧ toD.w = 1 := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h 0 = 0 := by simp [bcastIdx, hfxH]
                      have hbxF : bcastIdx fxd.w 0 = 0 := by simp [bcastIdx, hfxW]
                      have hbyT : bcastIdx txd.h 0 = 0 := by simp [bcastIdx, htxH]
                      have hbxT : bcastIdx txd.w 0 = 0 := by simp [bcastIdx, htxW]
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h 0 = 0 := by simp [bcastIdx, hfzH]
                      have hbxF : bcastIdx fzd.w 0 = 0 := by simp [bcastIdx, hfzW]
                      have hbyT : bcastIdx tzd.h 0 = 0 := by simp [bcastIdx, htzH]
                      have hbxT : bcastIdx tzd.w 0 = 0 := by simp [bcastIdx, htzW]
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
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
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧
        fDw = tDw ∧ fW = tW ∧ fB = tB ∧ fAct = tAct ∧
        fHx = tHx ∧ fVy = tVy ∧ fEp = false ∧ tEp = false := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2,
             this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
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
            cases inSt with
            | spatial yIn xIn =>
              have h2 := except_ite_throw_ok h1.2
              have h3 := except_ite_throw_ok h2.2
              obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h3.2
              obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
              have hEqEnv := except_pure_ok hPure; subst hEqEnv
              have hMod : fOutD.h % fVy = 0 ∧ fOutD.w % fHx = 0 ∧ tOutD.h % fVy = 0 ∧ tOutD.w % fHx = 0 := by
                have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
              rcases hInM with ⟨hyInI, hxInI, hInMP⟩
              rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
              rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, qyOff, hyOrig, _, hVyPos, _, _, hyBr⟩
              rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, qxOff, hxOrig, _, hHxPos, _, _, hxBr⟩
              have hFOH : fOutD.h = yOut.fullDim := by rw [hyOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.1)]
              have hFOW : fOutD.w = xOut.fullDim := by rw [hxOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.1)]
              have hTOH : tOutD.h = yOut.tileDim := by rw [hyOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.2.1)]
              have hTOW : tOutD.w = xOut.tileDim := by rw [hxOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.2.2)]
              refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hFOH, hFOW, hTOH, hTOW, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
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
                (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 => by
                  have hyt := hYTap ky hky
                  have hxt := hXTap kx hkx
                  have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 hy1 (by simpa only [htdH] using hy2)
                  have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 hx1 (by simpa only [htdW] using hx2)
                  by_cases hInChF : (if fDw = true then ch else ci) < fd.c
                  · have hInChT : (if fDw = true then ch else ci) < td.c := by omega
                    have h1c : (if fDw = true then ch else ci) < td.c ∧
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w :=
                      ⟨hInChT, by omega, by omega⟩
                    have h2c : (if fDw = true then ch else ci) < fd.c ∧
                        (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                        (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w :=
                      ⟨hInChF, by omega, by omega⟩
                    rw [dite_pos' h1c, dite_pos' h2c]
                    have hSubY : (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                    have hSubX : (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                    have hP := hInPix (if fDw = true then ch else ci)
                      (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                      (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                      hInChF hInChT hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                    simpa only [hSubY, hSubX] using hP
                  · have h1c : ¬((if fDw = true then ch else ci) < td.c ∧
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) :=
                      fun h => hInChF (by omega)
                    have h2c : ¬((if fDw = true then ch else ci) < fd.c ∧
                        (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                        (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) :=
                      fun h => hInChF h.1
                    rw [dite_neg' h1c, dite_neg' h2c])
            | constAnchor =>
              have h2 := except_ite_throw_ok h1.2
              have hPure := except_pure_ok h2.2; subst hPure
              have hCond : fKh = 1 ∧ fKw = 1 ∧ fSy = 1 ∧ fSx = 1 ∧
                  fPt = 0 ∧ fPl = 0 ∧ tPt = 0 ∧ tPl = 0 ∧ fHx = 1 ∧ fVy = 1 ∧ fDw = false ∧
                  fd.h = 1 ∧ fd.w = 1 ∧ td.h = 1 ∧ td.w = 1 ∧
                  fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 ∧
                  fW.all (fun w => (w &&& 0x7fff) == 0) = true := by
                have := h2.1
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at this
                exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2,
                       this.1.1.2, this.1.2, this.2⟩
              rcases hCond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfdH, hfdW, htdH, htdW, hfoH, hfoW, htoH, htoW, hAll0⟩
              refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hfoH, hfoW, htoH, htoW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
              dsimp only
              apply congrArg fAct.eval
              have hCinW : (if false = true then 1 else td.c) = (if false = true then 1 else fd.c) := by rw [hCinEq]
              rw [hCinW]
              apply evalNeConvPixel_zeroWeights_eq
              intro ci tp
              by_cases hlt : ((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci * 1 + tp < fW.size
              · have hMem : fW.getD ((((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp) 0x0000 ∈ fW.toList := by
                  have hIdx : (((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp < fW.size := by omega
                  unfold Array.getD
                  rw [dite_pos' hIdx]
                  exact Array.getElem_mem_toList hIdx
                have hAllList : ∀ x ∈ fW.toList, (x &&& 0x7fff) == 0 := by
                  rw [Array.all_eq_true] at hAll0
                  intro x hx
                  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
                  simpa only [Array.getElem_toList] using hAll0 i (by simpa using hi)
                exact hAllList _ hMem
              · have hGe : fW.size ≤ (((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp := by omega
                unfold Array.getD
                rw [dite_neg' (Nat.not_lt.mpr hGe)]
                rfl
            | broadcast1x1 =>
              have h2 := except_ite_throw_ok h1.2
              have hPure := except_pure_ok h2.2; subst hPure
              have hCond : fKh = 1 ∧ fKw = 1 ∧ fSy = 1 ∧ fSx = 1 ∧
                  fPt = 0 ∧ fPl = 0 ∧ tPt = 0 ∧ tPl = 0 ∧ fHx = 1 ∧ fVy = 1 ∧
                  fd.h = 1 ∧ fd.w = 1 ∧ td.h = 1 ∧ td.w = 1 ∧
                  fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 := by
                have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2,
                       this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
              rcases hCond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfdH, hfdW, htdH, htdW, hfoH, hfoW, htoH, htoW⟩
              rcases hInM fd ft td tt hFLu hTLu with ⟨_, _, _, _, _, hInPix⟩
              refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hfoH, hfoW, htoH, htoW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
              dsimp only
              apply congrArg fAct.eval
              have hCinW : (if fDw = true then 1 else td.c) = (if fDw = true then 1 else fd.c) := by rw [hCinEq]
              rw [hCinW]
              exact evalNeConvPixel_window_eq
                (fun ky hky => by rw [htdH, hfdH])
                (fun kx hkx => by rw [htdW, hfdW])
                (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 => by
                  have hky0 : ky = 0 := by omega
                  have hkx0 : kx = 0 := by omega
                  subst hky0; subst hkx0
                  have hz0 : (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat = 0 := rfl
                  by_cases hInChF : (if fDw = true then ch else ci) < fd.c
                  · have hInChT : (if fDw = true then ch else ci) < td.c := by omega
                    have h1c : (if fDw = true then ch else ci) < td.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w := ⟨hInChT, by omega, by omega⟩
                    have h2c : (if fDw = true then ch else ci) < fd.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w := ⟨hInChF, by omega, by omega⟩
                    rw [dite_pos' h1c, dite_pos' h2c]
                    simpa only [hz0] using hInPix (if fDw = true then ch else ci) hInChF hInChT (by omega) (by omega) (by omega) (by omega)
                  · have h1c : ¬((if fDw = true then ch else ci) < td.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w) := fun h => hInChF (by omega)
                    have h2c : ¬((if fDw = true then ch else ci) < fd.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w) := fun h => hInChF h.1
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
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fQW = tQW ∧ fB = tB ∧ fAct = tAct := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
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
                refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                cases eq_of_heq hft2; cases eq_of_heq htt2
                refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                        by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                        fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
                rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
                exact evalNeConvQuantTensor_window_eq hCinEq hEvT hEvF hchT hchF hyT hxT hyF hxF
                  (fun ky hky => by simpa only [Nat.div_one, Nat.mul_one, htdH, hfdH] using (hYTap ky hky).1)
                  (fun kx hkx => by simpa only [Nat.div_one, Nat.mul_one, htdW, hfdW] using (hXTap kx hkx).1)
                  (fun ci hciT hciF ky hky kx hkx h1y h2x _ _ => by
                    have hyt := hYTap ky hky
                    have hxt := hXTap kx hkx
                    have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one, Nat.mul_one] using h1y.1) (by simpa only [Nat.div_one, Nat.mul_one, htdH] using h1y.2)
                    have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one, Nat.mul_one] using h2x.1) (by simpa only [Nat.div_one, Nat.mul_one, htdW] using h2x.2)
                    simp only [Nat.div_one, Nat.mul_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                    have hSubY : (((y + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                        (((y - yOut.origin + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                    have hSubX : (((x + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                        (((x - xOut.origin + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                    have hP := hInPix ci
                      (((y + ky : Nat) : Int) - (fPt : Int)).toNat
                      (((x + kx : Nat) : Int) - (fPl : Int)).toNat
                      hciF hciT hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                    simpa only [hSubY, hSubX] using hP)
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
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧ fKind = tKind := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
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
            refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                    by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
            rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
            exact evalPePoolPixel_window_eq
              (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
              (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
              (fun ky hky kx hkx hy1 hy2 hx1 hx2 => by
                dsimp only at hy1 hy2 hx1 hx2 ⊢
                have hyInLe := hyInI.2.2.1; have hyInHi := hyInI.2.2.2
                have hxInLe := hxInI.2.2.1; have hxInHi := hxInI.2.2.2
                have hyt := hYTap ky hky; have hxt := hXTap kx hkx
                have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one] using hy1) (by simpa only [Nat.div_one, htdH] using hy2)
                have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one] using hx1) (by simpa only [Nat.div_one, htdW] using hx2)
                simp only [Nat.div_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                by_cases hchIn : ch < fd.c
                · have h1c : ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w := ⟨by omega, by omega, by omega⟩
                  have h2c : ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w := ⟨hchIn, by omega, by omega⟩
                  rw [dite_pos' h1c, dite_pos' h2c]
                  have hSubY : (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                      ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                  have hSubX : (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                  have hP := hInPix ch
                    (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                    (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                    hchIn (by omega) hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                  simpa only [hSubY, hSubX] using hP
                · have h1c : ¬(ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) := fun h => hchIn (by omega)
                  have h2c : ¬(ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) := fun h => hchIn h.1
                  rw [dite_neg' h1c, dite_neg' h2c])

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
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧ fKind = tKind := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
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
            refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                    by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
            rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
            exact evalNePoolPixel_window_eq
              (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
              (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
              (fun ky hky kx hkx hy1 hy2 hx1 hx2 => by
                dsimp only at hy1 hy2 hx1 hx2 ⊢
                have hyInLe := hyInI.2.2.1; have hyInHi := hyInI.2.2.2
                have hxInLe := hxInI.2.2.1; have hxInHi := hxInI.2.2.2
                have hyt := hYTap ky hky; have hxt := hXTap kx hkx
                have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one] using hy1) (by simpa only [Nat.div_one, htdH] using hy2)
                have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one] using hx1) (by simpa only [Nat.div_one, htdW] using hx2)
                simp only [Nat.div_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                by_cases hchIn : ch < fd.c
                · have h1c : ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w := ⟨by omega, by omega, by omega⟩
                  have h2c : ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w := ⟨hchIn, by omega, by omega⟩
                  rw [dite_pos' h1c, dite_pos' h2c]
                  have hSubY : (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                      ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                  have hSubX : (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                  have hP := hInPix ch
                    (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                    (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                    hchIn (by omega) hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                  simpa only [hSubY, hSubX] using hP
                · have h1c : ¬(ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) := fun h => hchIn (by omega)
                  have h2c : ¬(ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) := fun h => hchIn h.1
                  rw [dite_neg' h1c, dite_neg' h2c])

private theorem validateTileNodePair_cOps_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fNd tNd : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv fNd tNd = .ok stEnv')
    (hF : evalDagNode fEnv fNd = some fEnv')
    (hT : evalDagNode tEnv tNd = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  have hVal0 := hVal
  unfold validateTileNodePair at hVal0
  split at hVal0
  · exact validateTileNodePair_unary_sound hInv hVal hF hT
  · exact validateTileNodePair_binary_sound hInv hVal hF hT
  · exact validateTileNodePair_neConv_sound hInv hVal hF hT
  · exact validateTileNodePair_neConvQuant_sound hInv hVal hF hT
  · exact validateTileNodePair_pePool_sound hInv hVal hF hT
  · exact validateTileNodePair_nePool_sound hInv hVal hF hT
  -- 7. cSlice
  · next fIn fOut fInD fOutD fC0 tIn tOut tInD tOutD tC0 =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fC0 = tC0 ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCinEq, hCoutEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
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
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hfh.trans hfH, hfw.trans hfW, hth.trans htH, htw.trans htW,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            exact hPix (fC0 + ch) y x (by omega) (by omega) hyLo hyHi hxLo hxHi (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hfh.trans hfH, hfw.trans hfW, hth.trans htH, htw.trans htW,
                    fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
            exact hPix (fC0 + ch) (by omega) (by omega) (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)
  -- 8. cConcat
  · next fIns fOut fInDs fOutD tIns tOut tInDs tOutD =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIns = tIns ∧ fOut = tOut ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCoutEq⟩
    obtain ⟨outSt, hCat, hAfter⟩ := except_bind_ok h1.2
    unfold evalDagNode at hF hT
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
        · have h2 := except_ite_throw_ok hAfter
          have hPure := except_pure_ok h2.2; subst hPure
          refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
          rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
          cases eq_of_heq hft2; cases eq_of_heq htt2
          exact ⟨hCoutEq, hyF.symm, hxF.symm, hyT.symm, hxT.symm,
                 fun ch y x _ _ hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT' => hPix ch y x hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT'⟩
        · have h2 := except_ite_throw_ok hAfter
          have hPure := except_pure_ok h2.2; subst hPure
          refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
          rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
          cases eq_of_heq hft2; cases eq_of_heq htt2
          exact ⟨hCoutEq, h1', h2', h3', h4', fun ch _ _ hyF' hxF' hyT' hxT' => hPix ch hyF' hxF' hyT' hxT'⟩
  -- 9. neChannelReduce
  · next fIn fOut fInD fOutD fKind tIn tOut tInD tOutD tKind =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fKind = tKind ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCinEq, hCoutEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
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
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            have hDims : fOutD.h = ySt.fullDim ∧ fOutD.w = xSt.fullDim ∧ tOutD.h = ySt.tileDim ∧ tOutD.w = xSt.tileDim := by
              have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
              exact ⟨this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.2, this.2⟩
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                    fun ch y x _ _ hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            dsimp only
            exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
              have h1c : ci < td.c ∧ y - ySt.origin < td.h ∧ x - xSt.origin < td.w := ⟨by omega, by omega, by omega⟩
              have h2c : ci < fd.c ∧ y < fd.h ∧ x < fd.w := ⟨hci, by omega, by omega⟩
              rw [dite_pos' h1c, dite_pos' h2c]
              exact hPix ci y x hci (by omega) hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            have hDims : fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 := by
              have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
              exact ⟨this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.2, this.2⟩
            rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                    fun ch _ _ hyF hxF hyT hxT => ?_⟩
            dsimp only
            exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
              have h1c : ci < td.c ∧ 0 < td.h ∧ 0 < td.w := ⟨by omega, by omega, by omega⟩
              have h2c : ci < fd.c ∧ 0 < fd.h ∧ 0 < fd.w := ⟨hci, by omega, by omega⟩
              rw [dite_pos' h1c, dite_pos' h2c]
              exact hPix ci hci (by omega) (by omega) (by omega) (by omega) (by omega)
  -- 10. constAnchor
  · next fIn fOut fInD tIn tOut tInD =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1, this.1.2⟩
    rcases hEqs with ⟨rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some _ =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hPure := except_pure_ok h1.2; subst hPure
      unfold evalDagNode at hF hT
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
  · cases hVal0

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
