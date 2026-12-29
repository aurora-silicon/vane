module

import Vane.Proofs.E2E.SimDenseConvT2D.Validate2D
public import Vane.Frontend.Lower

public section

/-!\n# 2D ConvTranspose Canonicalization (`Vane.Proofs.E2E.SimDenseConvT2D.Canon`)\n-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem evalOnnxConvTranspose2D_canon
    {attrs : OnnxConvTransposeAttrs} {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    {cin hin win cinW coutPerG kH kW sy sx opY opX : Nat}
    {padY? padX? : Option (Nat × Nat)} {osY? osX? : Option Nat}
    (hXSh : x.shape = [1, cin, hin, win]) (hW4 : wTv.shape = [cinW, coutPerG, kH, kW])
    (hPosB : (cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (hin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose2DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kH kW (attrs.group?.getD 1) bTv? =
      .ok (sy, sx, opY, opX, padY?, padX?, osY?, osX?)) :
    evalOnnxConvTranspose2D attrs x wTv bTv? =
      evalOnnxConvTranspose2D
        { attrs with
          kernelShape? := none
          dilations? := none
          strides? := some #[(sy : Int), (sx : Int)]
          outputPadding? := some #[(opY : Int), (opX : Int)] }
        x wTv bTv? := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSySx, hKsK, hDsK, hBiasK, hStrK, hOpK, _, _⟩ :=
    validateConvTranspose2DAttrs_ok hVal
  have hCoutBB : (coutPerG * attrs.group?.getD 1 == 0 || decide (coutPerG * attrs.group?.getD 1 > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨Nat.ne_of_gt hCoutPos, Nat.not_lt.mpr hCoutLe⟩
  have hGrpB : (!(attrs.group?.getD 1 == 1 || attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin)) = false := by
    rcases hGrpCases0 with h | ⟨h1, h2⟩
    · simp [h]
    · rw [h2, h1]; simp
  have hStrOk : ((sy : Int) != 1 && (sy : Int) != 2 || (sx : Int) != 1 && (sx : Int) != 2) = false := by
    rcases hSySx.1 with h1 | h1 <;> rcases hSySx.2 with h2 | h2 <;> simp [h1, h2]
  have hOpOk : (decide ((opY : Int) < 0) || decide ((opX : Int) < 0)) = false := by simp
  let a1 : OnnxConvTransposeAttrs := { attrs with kernelShape? := none }
  let a2 : OnnxConvTransposeAttrs := { a1 with dilations? := none }
  let a3 : OnnxConvTransposeAttrs := { a2 with strides? := some #[(sy : Int), (sx : Int)] }
  let a4 : OnnxConvTransposeAttrs := { a3 with outputPadding? := some #[(opY : Int), (opX : Int)] }
  have hS1 : evalOnnxConvTranspose2D attrs x wTv bTv? = evalOnnxConvTranspose2D a1 x wTv bTv? := by
    unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]
    rcases hKsK with hK | ⟨ks, khA, kwA, hK, hKL, hKB⟩
    · simp only [a1, hK]
    · simp only [a1, hK, hPosB, hLimB, hCinW, hKL, hKB, Bool.false_eq_true, ↓reduceIte]
  have hS2 : evalOnnxConvTranspose2D a1 x wTv bTv? = evalOnnxConvTranspose2D a2 x wTv bTv? := by
    unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]
    rcases hDsK with hD | ⟨ds, hD, hDL⟩
    · simp only [a1, a2, hD]
    · simp only [a1, a2, hD, hPosB, hLimB, hCinW, hDL, Bool.false_eq_true, ↓reduceIte]
  have hS3 : evalOnnxConvTranspose2D a2 x wTv bTv? = evalOnnxConvTranspose2D a3 x wTv bTv? := by
    unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]
    rcases hStrK with ⟨hS, rfl, rfl⟩ | ⟨st, s0, s1, hS, hSL, hSB, hS0, hS1'⟩
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, hS, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, hS, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, hS, hSL, hSB, hS0, hS1', Int.toNat_natCast, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, hS, hSL, hSB, hS0, hS1', Int.toNat_natCast, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, Bool.false_eq_true, ↓reduceIte]
  have hS4 : evalOnnxConvTranspose2D a3 x wTv bTv? = evalOnnxConvTranspose2D a4 x wTv bTv? := by
    unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]
    rcases hOpK with ⟨hO, rfl, rfl⟩ | ⟨op, o0, o1, hO, hOL, hOB, hO0, hO1⟩
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, a4, hO, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, a4, hO, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, a4, hO, hOL, hOB, hO0, hO1, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, a4, hO, hOL, hOB, hO0, hO1, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
  exact hS1.trans (hS2.trans (hS3.trans hS4))

theorem evalOnnxConvTranspose2D_of_a4
    {attrs : OnnxConvTransposeAttrs} {x wTv yFull yFinal : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    {cin hin win cinW coutPerG kH kW sy sx opY opX outH pT_orig pB_orig outW pL_orig pR_orig : Nat}
    {kFy pTF pBF qConvY kFx0 pLF0 pRF0 qConvX : Nat}
    {padY? padX? : Option (Nat × Nat)} {osY? osX? : Option Nat}
    (hXSh : x.shape = [1, cin, hin, win]) (hW4 : wTv.shape = [cinW, coutPerG, kH, kW])
    (hPosB : (cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (hin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose2DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kH kW (attrs.group?.getD 1) bTv? =
      .ok (sy, sx, opY, opX, padY?, padX?, osY?, osX?))
    (hGeomY : resolveOnnxConvTransposeAxisGeom "H" attrs.autoPad hin kH sy opY padY? osY? = .ok (outH, pT_orig, pB_orig))
    (hGeomX : resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? osX? = .ok (outW, pL_orig, pR_orig))
    (hOutLimB : (decide (outH > 65535) || decide (outW > 65535)) = false)
    (hPolyY : resolveConvTransposePolyphaseAxis "H" hin kH sy pT_orig outH 16 = .ok (kFy, pTF, pBF, qConvY))
    (hPolyX : resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 8 = .ok (kFx0, pLF0, pRF0, qConvX))
    (hEvPC :
      let groups := attrs.group?.getD 1
      let cout := coutPerG * groups
      let isDw := groups == cin && cout == cin && cin > 1
      let (kFx, pLF, pRF) := if isDw && kFy == 1 && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let wPhase := mkConvTranspose2DPhaseWeight cout cinWPhase kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF isDw wTv
      let bPhase? := bTv?.map (expandConvTransposeBias cout (sy * sx))
      evalCorePhaseConvVal kFy kFx 1 1 #[pTF, pLF, pBF, pRF] groups sx sy false .none x wPhase bPhase?
        { shape := #[1, cout, qConvY * sy, qConvX * sx], dtype := .fp16 } = some [yFull])
    (hT :
      (if qConvY * sy == outH && qConvX * sx == outW then pure yFull
       else match evalSlice #[0, 0, 0, 0] #[1, coutPerG * attrs.group?.getD 1, outH, outW] #[1, 1, 1, 1] yFull with
         | some y => pure y
         | none => throw s!"evalOnnxNode: ConvTranspose 2D output slice failed {yFull.shape} -> [1, {coutPerG * attrs.group?.getD 1}, {outH}, {outW}]") =
      Except.ok yFinal) :
    evalOnnxConvTranspose2D
      { attrs with
        kernelShape? := none
        dilations? := none
        strides? := some #[(sy : Int), (sx : Int)]
        outputPadding? := some #[(opY : Int), (opX : Int)] }
      x wTv bTv? = Except.ok yFinal := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSySx, _, _, hBiasK, _, _, hPadK, hOsK⟩ :=
    validateConvTranspose2DAttrs_ok hVal
  have hCoutBB : (coutPerG * attrs.group?.getD 1 == 0 || decide (coutPerG * attrs.group?.getD 1 > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨Nat.ne_of_gt hCoutPos, Nat.not_lt.mpr hCoutLe⟩
  have hGrpB : (!(attrs.group?.getD 1 == 1 || attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin)) = false := by
    rcases hGrpCases0 with h | ⟨h1, h2⟩
    · simp [h]
    · rw [h2, h1]; simp
  have hStrOk : ((sy : Int) != 1 && (sy : Int) != 2 || (sx : Int) != 1 && (sx : Int) != 2) = false := by
    rcases hSySx.1 with h1 | h1 <;> rcases hSySx.2 with h2 | h2 <;> simp [h1, h2]
  have hOpOk : (decide ((opY : Int) < 0) || decide ((opX : Int) < 0)) = false := by simp
  dsimp only at hEvPC
  rcases hPadK with ⟨hP, rfl, rfl⟩ | ⟨ps, pt, pl, pb, pr, hP, hPL, hPB, hPY', hPX'⟩ <;>
  rcases hOsK with ⟨hO, rfl, rfl⟩ | ⟨os, oh, ow, hO, hOL, hOB, hOY', hOX'⟩
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
    | some b =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOB, hOY', hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
    | some b =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOB, hOY', hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPY', hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
    | some b =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPY', hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPY', hPX', hO, hOL, hOB, hOY', hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT
    | some b =>
      unfold evalOnnxConvTranspose2D; rw [hXSh, hW4]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPY', hPX', hO, hOL, hOB, hOY', hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpOk, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomY, hGeomX, hOutLimB, hPolyY, hPolyX]
      rw [hEvPC]; exact hT


end Vane.Proofs.E2E

