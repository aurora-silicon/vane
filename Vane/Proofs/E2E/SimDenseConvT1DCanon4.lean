module
public import Vane.Frontend.Lower
import Vane.Proofs.E2E.SimDenseConvT2D


public section

/-!
# Extended ONNX 1D ConvTranspose Canonicalization, Step 4 (`Vane.Proofs.E2E.SimDenseConvT1DCanon4`)
Canonicalization lemma for `evalOnnxConvTranspose1D` (`evalOnnxConvTranspose1D_canon_4`).

The B3 lowering stages live in `SimDenseConvT1DB3` and the top-level simulation
(`lowerConvTranspose1D_sim`, `lowerConvTranspose_sim`) in `SimDenseConvT1DSim`.
-/


namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem evalOnnxConvTranspose1D_canon_4
    {attrs : OnnxConvTransposeAttrs} {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    {cin win cinW coutPerG kW sx opX : Nat}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hXSh : x.shape = [1, cin, win]) (hW3 : wTv.shape = [cinW, coutPerG, kW])
    (hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose1DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kW (attrs.group?.getD 1) bTv? =
      .ok (sx, opX, padX?, osX?)) :
    evalOnnxConvTranspose1D
        { attrs with
          kernelShape? := none
          dilations? := none
          strides? := some #[(sx : Int)] }
        x wTv bTv? =
      evalOnnxConvTranspose1D
        { attrs with
          kernelShape? := none
          dilations? := none
          strides? := some #[(sx : Int)]
          outputPadding? := some #[(opX : Int)] }
        x wTv bTv? := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSxPos, _, _, hBiasK, _, hOpK, _, _⟩ :=
    validateConvTranspose1DAttrs_ok hVal
  have hCoutBB : (coutPerG * attrs.group?.getD 1 == 0 || decide (coutPerG * attrs.group?.getD 1 > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨Nat.ne_of_gt hCoutPos, Nat.not_lt.mpr hCoutLe⟩
  have hGrpB : (!(attrs.group?.getD 1 == 1 || attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin)) = false := by
    rcases hGrpCases0 with h | ⟨h1, h2⟩
    · simp [h]
    · rw [h2, h1]; simp
  have hStrOk : (decide ((sx : Int) ≤ 0) || decide ((sx : Int) > 128)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hOpF : ((opX : Int) < 0) = False := eq_false (by omega)
  unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]
  rcases hOpK with ⟨hO, rfl⟩ | ⟨op, o0, hO, hOL, hOB, hO0⟩
  · cases hB : bTv? with
    | none => simp only [hO, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
    | some b => simp only [hO, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
  · have hOBF : (o0 < 0) = False := eq_false hOB
    cases hB : bTv? with
    | none => simp only [hO, hOL, hOBF, hO0, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
    | some b => simp only [hO, hOL, hOBF, hO0, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]

end Vane.Proofs.E2E
