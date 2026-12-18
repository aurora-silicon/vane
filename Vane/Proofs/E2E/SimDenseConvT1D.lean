module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimDenseConvT2D
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimCasW1D
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX 1D ConvTranspose & Dispatch Simulation (`Vane.Proofs.E2E.SimDenseConvT1D`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for 1D `ConvTranspose`
(`[1, C, W]` across all 3 polyphase/stride branches) and top-level `lowerConvTranspose_sim`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

private theorem evalOnnxConvTranspose1D_canon_123
    {attrs : OnnxConvTransposeAttrs} {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    {cin win cinW coutPerG kW sx opX : Nat}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hXSh : x.shape = [1, cin, win]) (hW3 : wTv.shape = [cinW, coutPerG, kW])
    (hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose1DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kW (attrs.group?.getD 1) bTv? =
      .ok (sx, opX, padX?, osX?)) :
    evalOnnxConvTranspose1D attrs x wTv bTv? =
      evalOnnxConvTranspose1D
        { attrs with
          kernelShape? := none
          dilations? := none
          strides? := some #[(sx : Int)] }
        x wTv bTv? := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSxPos, hKsK, hDsK, hBiasK, hStrK, _, _, _⟩ :=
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
  let a1 : OnnxConvTransposeAttrs := { attrs with kernelShape? := none }
  let a2 : OnnxConvTransposeAttrs := { a1 with dilations? := none }
  let a3 : OnnxConvTransposeAttrs := { a2 with strides? := some #[(sx : Int)] }
  have hS1 : evalOnnxConvTranspose1D attrs x wTv bTv? = evalOnnxConvTranspose1D a1 x wTv bTv? := by
    unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]
    rcases hKsK with hK | ⟨ks, kwA, hK, hKL, hKB⟩
    · simp only [a1, hK]
    · simp only [a1, hK, hPosB, hLimB, hCinW, hKL, hKB, Bool.false_eq_true, ↓reduceIte]
  have hS2 : evalOnnxConvTranspose1D a1 x wTv bTv? = evalOnnxConvTranspose1D a2 x wTv bTv? := by
    unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]
    rcases hDsK with hD | ⟨ds, hD, hDL⟩
    · simp only [a1, a2, hD]
    · simp only [a1, a2, hD, hPosB, hLimB, hCinW, hDL, Bool.false_eq_true, ↓reduceIte]
  have hS3 : evalOnnxConvTranspose1D a2 x wTv bTv? = evalOnnxConvTranspose1D a3 x wTv bTv? := by
    unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]
    rcases hStrK with ⟨hS, rfl⟩ | ⟨st, s0, hS, hSL, hSB, hS0⟩
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, hS, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, hS, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
    · cases hB : bTv? with
      | none => simp only [a1, a2, a3, hS, hSL, hSB, hS0, Int.toNat_natCast, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, Bool.false_eq_true, ↓reduceIte]
      | some b => simp only [a1, a2, a3, hS, hSL, hSB, hS0, Int.toNat_natCast, hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, Bool.false_eq_true, ↓reduceIte]
  exact hS1.trans (hS2.trans hS3)

private theorem evalOnnxConvTranspose1D_canon_4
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

private theorem evalOnnxConvTranspose1D_of_a4_b1
    {attrs : OnnxConvTransposeAttrs} {x wTv yFull yFinal : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    {cin win cinW coutPerG kW sx opX outW pL_orig pR_orig kFx0 pLF0 pRF0 qConvX : Nat}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hXSh : x.shape = [1, cin, win]) (hW3 : wTv.shape = [cinW, coutPerG, kW])
    (hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose1DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kW (attrs.group?.getD 1) bTv? =
      .ok (sx, opX, padX?, osX?))
    (hGeomX : resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? osX? = .ok (outW, pL_orig, pR_orig))
    (hOutLim : ¬(outW > 65535))
    (hPolyX : resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16 = .ok (kFx0, pLF0, pRF0, qConvX))
    (hS12 : (sx == 1 || sx == 2) = true)
    (hK8 :
      let groups := attrs.group?.getD 1
      let cout := coutPerG * groups
      let isDw := groups == cin && cout == cin && cin > 1
      (if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8)
    (hEvPC :
      let groups := attrs.group?.getD 1
      let cout := coutPerG * groups
      let isDw := groups == cin && cout == cin && cin > 1
      let (kFx, pLF, pRF) := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
      evalCorePhaseConvVal 1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 false .none x
        (mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false wTv)
        bPhase? { shape := #[1, cout, qConvX * sx], dtype := .fp16 } = some [yFull])
    (hSl :
      ((qConvX * sx == outW) = true ∧ yFull = yFinal) ∨
      ((qConvX * sx == outW) = false ∧
        evalSlice #[0, 0, 0] #[1, coutPerG * attrs.group?.getD 1, outW] #[1, 1, 1] yFull = some yFinal)) :
    evalOnnxConvTranspose1D
      { attrs with
        kernelShape? := none
        dilations? := none
        strides? := some #[(sx : Int)]
        outputPadding? := some #[(opX : Int)] }
      x wTv bTv? = Except.ok yFinal := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSxPos, _, _, hBiasK, _, _, hPadK, hOsK⟩ :=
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
  have hOutLimF : (outW > 65535) = False := eq_false hOutLim
  have hK8' : ((if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8) = True := eq_true hK8
  dsimp only at hEvPC
  rcases hPadK with ⟨hP, rfl⟩ | ⟨ps, pl, pr, hP, hPL, hPB, hPX'⟩ <;>
  rcases hOsK with ⟨hO, rfl⟩ | ⟨os, ow, hO, hOL, hOB, hOX'⟩
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8', hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl]

private theorem evalOnnxConvTranspose1D_of_a4_b2
    {attrs : OnnxConvTransposeAttrs} {x wTv x4 xT yTFull yTSl y4 yFinal : TensorVal UInt16}
    {bTv? : Option (TensorVal UInt16)}
    {cin win cinW coutPerG kW sx opX outW pL_orig pR_orig kFx0 pLF0 pRF0 qConvX : Nat}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hXSh : x.shape = [1, cin, win]) (hW3 : wTv.shape = [cinW, coutPerG, kW])
    (hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose1DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kW (attrs.group?.getD 1) bTv? =
      .ok (sx, opX, padX?, osX?))
    (hGeomX : resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? osX? = .ok (outW, pL_orig, pR_orig))
    (hOutLim : ¬(outW > 65535))
    (hPolyX : resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16 = .ok (kFx0, pLF0, pRF0, qConvX))
    (hS12 : (sx == 1 || sx == 2) = true)
    (hK8 :
      let groups := attrs.group?.getD 1
      let cout := coutPerG * groups
      let isDw := groups == cin && cout == cin && cin > 1
      ¬((if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8))
    (hX4 : evalReshape #[1, cin, 1, win] x = some x4)
    (hXT : evalTranspose #[0, 1, 3, 2] x4 = some xT)
    (hEvPC :
      let groups := attrs.group?.getD 1
      let cout := coutPerG * groups
      let isDw := groups == cin && cout == cin && cin > 1
      let (kFx, pLF, pRF) := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
      evalCorePhaseConvVal kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx false .none xT
        (mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true wTv)
        bPhase? { shape := #[1, cout, qConvX * sx, 1], dtype := .fp16 } = some [yTFull])
    (hSl :
      ((qConvX * sx == outW) = true ∧ yTFull = yTSl) ∨
      ((qConvX * sx == outW) = false ∧
        evalSlice #[0, 0, 0, 0] #[1, coutPerG * attrs.group?.getD 1, outW, 1] #[1, 1, 1, 1] yTFull = some yTSl))
    (hY4 : evalTranspose #[0, 1, 3, 2] yTSl = some y4)
    (hY3 : evalReshape #[1, coutPerG * attrs.group?.getD 1, outW] y4 = some yFinal) :
    evalOnnxConvTranspose1D
      { attrs with
        kernelShape? := none
        dilations? := none
        strides? := some #[(sx : Int)]
        outputPadding? := some #[(opX : Int)] }
      x wTv bTv? = Except.ok yFinal := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSxPos, _, _, hBiasK, _, _, hPadK, hOsK⟩ :=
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
  have hOutLimF : (outW > 65535) = False := eq_false hOutLim
  have hK8F : ((if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8) = False := eq_false hK8
  dsimp only at hEvPC
  rcases hPadK with ⟨hP, rfl⟩ | ⟨ps, pl, pr, hP, hPL, hPB, hPX'⟩ <;>
  rcases hOsK with ⟨hO, rfl⟩ | ⟨os, ow, hO, hOL, hOB, hOX'⟩
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hEvPC
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12, hK8F, hX4, hXT, hEvPC]
      rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
      · simp only [hEq, ↓reduceIte, hY4, hY3]
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hEvSl, hY4, hY3]

private theorem evalOnnxConvTranspose1D_of_a4_b3
    {attrs : OnnxConvTransposeAttrs} {x wTv x4 yConv4 y4Ph y4Tr y3Full yFinal : TensorVal UInt16}
    {bTv? : Option (TensorVal UInt16)}
    {cin win cinW coutPerG kW sx opX outW pL_orig pR_orig kFx0 pLF0 pRF0 qConvX : Nat}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hXSh : x.shape = [1, cin, win]) (hW3 : wTv.shape = [cinW, coutPerG, kW])
    (hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535)) = false)
    (hCinW : (cinW != cin) = false)
    (hVal : validateConvTranspose1DAttrs attrs cin (coutPerG * attrs.group?.getD 1) kW (attrs.group?.getD 1) bTv? =
      .ok (sx, opX, padX?, osX?))
    (hGeomX : resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? osX? = .ok (outW, pL_orig, pR_orig))
    (hOutLim : ¬(outW > 65535))
    (hPolyX : resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16 = .ok (kFx0, pLF0, pRF0, qConvX))
    (hS12F : (sx == 1 || sx == 2) = false)
    (hGrp1 : (attrs.group?.getD 1 != 1) = false)
    (hExpLim : ¬(coutPerG * attrs.group?.getD 1 * sx > 65535))
    (hX4 : evalReshape #[1, cin, 1, win] x = some x4)
    (hConv :
      let cout := coutPerG * attrs.group?.getD 1
      let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
      (kFx0 ≤ 8 ∧
        evalCoreConvVal 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 .none x4
          (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv)
          bPhase? { shape := #[1, cout * sx, 1, qConvX], dtype := .fp16 } = some [yConv4]) ∨
      (¬(kFx0 ≤ 8) ∧ ∃ xT yT,
        evalTranspose #[0, 1, 3, 2] x4 = some xT ∧
        evalCoreConvVal kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 .none xT
          (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv)
          bPhase? { shape := #[1, cout * sx, qConvX, 1], dtype := .fp16 } = some [yT] ∧
        evalTranspose #[0, 1, 3, 2] yT = some yConv4))
    (hPh : evalReshape #[1, coutPerG * attrs.group?.getD 1, sx, qConvX] yConv4 = some y4Ph)
    (hTr : evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr)
    (hFull : evalReshape #[1, coutPerG * attrs.group?.getD 1, qConvX * sx] y4Tr = some y3Full)
    (hSl :
      ((qConvX * sx == outW) = true ∧ y3Full = yFinal) ∨
      ((qConvX * sx == outW) = false ∧
        evalSlice #[0, 0, 0] #[1, coutPerG * attrs.group?.getD 1, outW] #[1, 1, 1] y3Full = some yFinal)) :
    evalOnnxConvTranspose1D
      { attrs with
        kernelShape? := none
        dilations? := none
        strides? := some #[(sx : Int)]
        outputPadding? := some #[(opX : Int)] }
      x wTv bTv? = Except.ok yFinal := by
  obtain ⟨⟨hCoutPos, hCoutLe⟩, hGrpCases0, hSxPos, _, _, hBiasK, _, _, hPadK, hOsK⟩ :=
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
  have hOutLimF : (outW > 65535) = False := eq_false hOutLim
  have hExpLimF : (coutPerG * attrs.group?.getD 1 * sx > 65535) = False := eq_false hExpLim
  dsimp only at hConv
  rcases hPadK with ⟨hP, rfl⟩ | ⟨ps, pl, pr, hP, hPL, hPB, hPX'⟩ <;>
  rcases hOsK with ⟨hO, rfl⟩ | ⟨os, ow, hO, hOL, hOB, hOX'⟩
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
  · cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hPL, hPB, hPX', hO, bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
  · have hOsBF : (ow ≤ 0) = False := eq_false hOB
    cases hB : bTv? with
    | none =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
    | some b =>
      unfold evalOnnxConvTranspose1D; rw [hXSh, hW3]; rw [hB] at hConv
      simp only [hP, hPL, hPB, hPX', hO, hOL, hOsBF, hOX', bind, Except.bind, pure, Except.pure,
        hPosB, hLimB, hCinW, hCoutBB, hGrpB, hBiasK b hB, hStrOk, hOpF, Int.toNat_natCast,
        Bool.false_eq_true, ↓reduceIte, hGeomX, hOutLimF, hPolyX, hS12F, hGrp1, hExpLimF, hX4]
      rcases hConv with ⟨hK8, hEvC⟩ | ⟨hK8, xT, yT, hXT, hEvC, hYT⟩
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hEvC, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]
      · rcases hSl with ⟨hEq, rfl⟩ | ⟨hEqF, hEvSl⟩
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEq]
        · simp only [hK8, ↓reduceIte, hXT, hEvC, hYT, hPh, hTr, hFull, hEqF, Bool.false_eq_true, hEvSl]

private def convT1DB3ConvRes
    (baseName : String) (cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid : Nat)
    (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16)) :
    Nat × Nat × List (IRNode CoreOp) :=
  let coutExp := cout * sx
  let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
  let x4Nd : IRNode CoreOp := {
    name := s!"{baseName}_x4"
    op := .reshape #[1, cin, 1, win]
    inputs := #[xVid]
    outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
  }
  if kFx0 <= 8 then
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w"
      op := .const (.fp16 (tensorValToFp16Bytes wExp))
      inputs := #[]
      outputs := #[(nextVid + 1, { shape := wExp.shape.toArray, dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 2, #[nextVid, nextVid + 1], [x4Nd, wNd])
      | some bExp =>
        (nextVid + 3, #[nextVid, nextVid + 1, nextVid + 2],
          [x4Nd, wNd, { name := s!"{baseName}_b", op := .const (.fp16 (tensorValToFp16Bytes bExp)), inputs := #[], outputs := #[(nextVid + 2, { shape := bExp.shape.toArray, dtype := .fp16 })] }])
    (nvW + 1, nvW, wbNds ++ [{ name := s!"{baseName}_conv", op := .conv 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 bPhase?.isSome .none, inputs := cIns, outputs := #[(nvW, { shape := #[1, coutExp, 1, qConvX], dtype := .fp16 })] }])
  else
    let xTNd : IRNode CoreOp := { name := s!"{baseName}_xt", op := .transpose #[0, 1, 3, 2], inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, cin, win, 1], dtype := .fp16 })] }
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
    let wNd : IRNode CoreOp := { name := s!"{baseName}_w", op := .const (.fp16 (tensorValToFp16Bytes wExp)), inputs := #[], outputs := #[(nextVid + 2, { shape := wExp.shape.toArray, dtype := .fp16 })] }
    let (nvW, cIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 3, #[nextVid + 1, nextVid + 2], [x4Nd, xTNd, wNd])
      | some bExp =>
        (nextVid + 4, #[nextVid + 1, nextVid + 2, nextVid + 3],
          [x4Nd, xTNd, wNd, { name := s!"{baseName}_b", op := .const (.fp16 (tensorValToFp16Bytes bExp)), inputs := #[], outputs := #[(nextVid + 3, { shape := bExp.shape.toArray, dtype := .fp16 })] }])
    let (nvTr, ycVid, trBackNds) :=
      emitChunkedTransposeHW s!"{baseName}_ct" nvW coutExp qConvX 1 (nvW + 1)
    (nvTr, ycVid, wbNds ++ [{ name := s!"{baseName}_conv", op := .conv kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 bPhase?.isSome .none, inputs := cIns, outputs := #[(nvW, { shape := #[1, coutExp, qConvX, 1], dtype := .fp16 })] }] ++ trBackNds)

private theorem lowerConvTranspose1D_b3_conv_stage
    {baseName : String} {cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid : Nat}
    {envCur : Env CoreQuantScalar} {x4 wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hCinPos : 0 < cin) (hWinPos : 0 < win) (hCinLe : cin ≤ 65535) (hWinLe : win ≤ 65535)
    (hCExpPos : 0 < cout * sx ∧ cout * sx ≤ 65535)
    (hPX : 1 ≤ kFx0 ∧ kFx0 ≤ 16 ∧ pLF0 < kFx0 ∧ pRF0 < kFx0 ∧ win + pLF0 + pRF0 ≥ kFx0 ∧
      qConvX = win + pLF0 + pRF0 - kFx0 + 1 ∧ 0 < qConvX ∧ qConvX * sx ≤ 65535 ∧
      (!decide ((kFx0 == 2 && pLF0 == 0 && decide (qConvX - 1 + 2 > win)) = true)) = true)
    (hX4Sh : x4.shape = [1, cin, 1, win])
    (hX4Nd : evalNode onnxCoreQuantSem envCur
      { name := s!"{baseName}_x4", op := .reshape #[1, cin, 1, win], inputs := #[xVid],
        outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })] } =
      some (Env.set envCur nextVid (liftFp16Tensor x4))) :
    let convRes := convT1DB3ConvRes baseName cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid wTv bTv?
    ∃ (yConv4 : TensorVal UInt16) (envConv : Env CoreQuantScalar),
      ((kFx0 ≤ 8 ∧
        evalCoreConvVal 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 .none x4
          (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv)
          (bTv?.map (expandConvTransposeBias cout sx)) { shape := #[1, cout * sx, 1, qConvX], dtype := .fp16 } = some [yConv4]) ∨
       (¬(kFx0 ≤ 8) ∧ ∃ xT yT,
          evalTranspose #[0, 1, 3, 2] x4 = some xT ∧
          evalCoreConvVal kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 .none xT
            (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv)
            (bTv?.map (expandConvTransposeBias cout sx)) { shape := #[1, cout * sx, qConvX, 1], dtype := .fp16 } = some [yT] ∧
          evalTranspose #[0, 1, 3, 2] yT = some yConv4)) ∧
      yConv4.shape = [1, cout * sx, 1, qConvX] ∧
      (∀ idx, isF16NaN (yConv4.data idx) = false) ∧
      nextVid ≤ convRes.1 ∧ convRes.2.1 < convRes.1 ∧
      (∀ nd0 ∈ convRes.2.2, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur convRes.2.2 = some envConv ∧
      envConv convRes.2.1 = some (liftFp16Tensor yConv4) ∧
      (∀ v, v < nextVid → envConv v = envCur v) ∧
      (∀ v, convRes.1 ≤ v → envConv v = envCur v) := by
  intro convRes
  let coutExp := cout * sx
  let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
  let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
  have hBPos : ∀ b, bPhase? = some b → b.shape.all (· > 0) = true := by
    intro b hb; dsimp only [bPhase?] at hb; cases bTv? with
    | none => cases hb
    | some b0 =>
      simp only [Option.map_some, Option.some.injEq] at hb; subst hb
      dsimp [expandConvTransposeBias]; simp [hCExpPos.1]
  by_cases hK8 : kFx0 ≤ 8
  · let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
    have hWPos : wExp.shape.all (· > 0) = true := by
      dsimp [wExp, mkConvTranspose1DPhaseWeight]; simp [hCExpPos.1]; omega
    have hInD : logicalToDims? x4.shape = some { c := cin, h := 1, w := win } := by
      rw [hX4Sh]; unfold logicalToDims?; simp; omega
    have hOutD : logicalToDims? [1, coutExp, 1, qConvX] = some { c := coutExp, h := 1, w := qConvX } := by
      unfold logicalToDims?; dsimp only [coutExp]; simp [hCExpPos.1, hPX.2.2.2.2.2.2.1]
    have hGeomC : checkCoreConvGeom? { c := cin, h := 1, w := win } { c := coutExp, h := 1, w := qConvX }
        1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 = some (0, pLF0, false) := by
      unfold checkCoreConvGeom?
      have hPads : (#[0, pLF0, 0, pRF0] : Array Nat).toList = [0, pLF0, 0, pRF0] := rfl
      rw [hPads]; dsimp only
      have hNotDw : (!(1 == 1 && kFx0 == 1 && 1 == 1 && 1 == 1) && 1 == cin && coutExp == cin && cin > 1) = false := by
        by_cases hc1 : cin = 1; · subst hc1; simp
        · simp [beq_false_of_ne (Ne.symm hc1)]
      have hG1 : (if (1 == 1 && kFx0 == 1 && 1 == 1 && 1 == 1) = true then 1 == 1 && 0 == 0 && pLF0 == 0 && 0 == 0 && pRF0 == 0 else 1 == 1 || 1 == cin && coutExp == cin) = true := by
        by_cases hk1 : kFx0 = 1
        · simp [hk1]; omega
        · simp [beq_false_of_ne hk1]
      have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
      have hOv : (kFx0 == 2 && pLF0 == 0 && decide ((qConvX - 1) * 1 + 2 > win)) = false := by
        have h0 := hPX.2.2.2.2.2.2.2.2
        simp only [Bool.not_eq_true'] at h0
        simpa [Nat.mul_one] using h0
      rw [hNotDw, hG1, hQEq, hOv]
      simp [hPX.1, hK8, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1]
    have hWB : coreConvWBShapeOk wExp bPhase? cin coutExp 1 kFx0 false = true := by
      unfold coreConvWBShapeOk; dsimp [wExp, mkConvTranspose1DPhaseWeight, coutExp]
      simp only [beq_self_eq_true, Bool.true_and]
      cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
    obtain ⟨yc, hEvC, hYCSh, hYCNN⟩ := evalCoreConvVal_exists_none (by rw [hX4Sh]; rfl) hInD hOutD hGeomC hWB
    obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
      evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 1) (envCur := envX4) (wTv := wExp) (bTv? := bPhase?) hWPos hBPos
    let nvW := match bPhase? with | none => nextVid + 2 | some _ => nextVid + 3
    let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 2
    have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
      intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
      dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
    have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
    have hEnvWBX4 : envWB nextVid = some (liftFp16Tensor x4) := (hPresWB nextVid (Nat.lt_succ_self _)).trans (Env.set_eq _ _ _)
    have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := nextVid) (wVid := nextVid + 1)
      (outVid := nvW) (bVid? := bVid?) hEnvB' hBNone' hEnvWBX4 hEnvW hEvC hYCSh
    let envC := Env.set envWB nvW (liftFp16Tensor yc)
    refine ⟨yc, envC, Or.inl ⟨hK8, hEvC⟩, hYCSh, hYCNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]; cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega)
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]; cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega)
    · intro nd0 hM a
      dsimp only [convRes, convT1DB3ConvRes] at hM; simp only [hK8, ↓reduceIte] at hM
      cases bTv? <;> (
        simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with (rfl | rfl | rfl) | rfl <;> (intro h; cases h))
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
      cases bTv? <;> (
        dsimp only [bVid?, bPhase?, nvW, Option.map_none, Option.map_some, Option.isSome] at hCNd hEvWB ⊢
        rw [evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only
        have hWB' : evalNodes onnxCoreQuantSem envX4 _ = some envWB := hEvWB
        dsimp only [evalNodes] at hWB'; rw [hWB']; simp only [Option.bind_some]; rw [hCNd]; rfl)
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
      cases bTv? <;> (dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _)
    · intro v hv; have hvN : (v : Nat) < nextVid := hv
      cases bTv? <;> (
        dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some] at *
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
    · intro v hv
      dsimp only [convRes, convT1DB3ConvRes] at hv; simp only [hK8, ↓reduceIte] at hv
      cases bTv? <;> (
        dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some] at *
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)))
  · obtain ⟨xT, hEvXT, hXTSh, _⟩ := evalTranspose_0132_exists hCinPos (by decide : 0 < 1) hWinPos hX4Sh
    have hXTNd := evalNode_transpose_step (nodeName := s!"{baseName}_xt") (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur _ _) hEvXT hXTSh
    let envXT := Env.set envX4 (nextVid + 1) (liftFp16Tensor xT)
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
    have hWPos : wExp.shape.all (· > 0) = true := by
      dsimp [wExp, mkConvTranspose1DPhaseWeight]; simp [hCExpPos.1]; omega
    have hInD : logicalToDims? xT.shape = some { c := cin, h := win, w := 1 } := by
      rw [hXTSh]; unfold logicalToDims?; simp; omega
    have hOutD : logicalToDims? [1, coutExp, qConvX, 1] = some { c := coutExp, h := qConvX, w := 1 } := by
      unfold logicalToDims?; dsimp only [coutExp]; simp [hCExpPos.1, hPX.2.2.2.2.2.2.1]
    have hGeomC : checkCoreConvGeom? { c := cin, h := win, w := 1 } { c := coutExp, h := qConvX, w := 1 }
        kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 = some (pLF0, 0, false) := by
      unfold checkCoreConvGeom?
      have hPads : (#[pLF0, 0, pRF0, 0] : Array Nat).toList = [pLF0, 0, pRF0, 0] := rfl
      rw [hPads]; dsimp only
      have hNe1 : (kFx0 == 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (kFx0 == 2) = false := beq_false_of_ne (by omega)
      have hNotDw : (!(kFx0 == 1 && 1 == 1 && 1 == 1 && 1 == 1) && 1 == cin && coutExp == cin && cin > 1) = false := by
        by_cases hc1 : cin = 1; · subst hc1; simp
        · simp [beq_false_of_ne (Ne.symm hc1)]
      have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
      rw [hNotDw, hNe1, hNe2, hQEq]
      simp [hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1]
    have hWB : coreConvWBShapeOk wExp bPhase? cin coutExp kFx0 1 false = true := by
      unfold coreConvWBShapeOk; dsimp [wExp, mkConvTranspose1DPhaseWeight, coutExp]
      simp only [beq_self_eq_true, Bool.true_and]
      cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
    obtain ⟨yT, hEvC, hYTSh, hYTNN⟩ := evalCoreConvVal_exists_none (by rw [hXTSh]; rfl) hInD hOutD hGeomC hWB
    obtain ⟨yc, hEvYC, hYCSh, hYCNN⟩ := evalTranspose_0132_exists hCExpPos.1 hPX.2.2.2.2.2.2.1 (by decide : 0 < 1) hYTSh
    obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
      evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 2) (envCur := envXT) (wTv := wExp) (bTv? := bPhase?) hWPos hBPos
    let nvW := match bPhase? with | none => nextVid + 3 | some _ => nextVid + 4
    let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 3
    have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
      intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
      dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
    have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
    have hEnvWBXT : envWB (nextVid + 1) = some (liftFp16Tensor xT) := (hPresWB (nextVid + 1) (by omega)).trans (Env.set_eq _ _ _)
    have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := nextVid + 1) (wVid := nextVid + 2)
      (outVid := nvW) (bVid? := bVid?) hEnvB' hBNone' hEnvWBXT hEnvW hEvC hYTSh
    let envYT := Env.set envWB nvW (liftFp16Tensor yT)
    cases hETr : emitChunkedTransposeHW s!"{baseName}_ct" nvW coutExp qConvX 1 (nvW + 1) with
    | mk nvTr pairTr =>
      cases pairTr with
      | mk ycVid trBackNds =>
        obtain ⟨envTrMid, hNvTrEq, hLeTr, hNoLutTr, hEvTrBack, hPresTr, hHiTr⟩ :=
          emitChunkedTransposeHW_sim hETr hCExpPos.1 hPX.2.2.2.2.2.2.1 (by decide : 0 < 1)
            (Nat.lt_succ_self nvW) (Env.set_eq envWB nvW _) hYTSh hEvYC
        let envC := Env.set envTrMid ycVid (liftFp16Tensor yc)
        refine ⟨yc, envC, Or.inr ⟨hK8, xT, yT, hEvXT, hEvC, hEvYC⟩, hYCSh, hYCNN hYTNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hLeTr hNvTrEq ⊢; rw [hETr]; dsimp only; omega)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hNvTrEq ⊢; rw [hETr]; dsimp only; exact hNvTrEq ▸ Nat.lt_succ_self _)
        · intro nd0 hM a
          dsimp only [convRes, convT1DB3ConvRes] at hM; simp only [hK8, ↓reduceIte] at hM
          cases bTv? <;> (
            dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hM
            rw [hETr] at hM
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with ((rfl | rfl | rfl | rfl) | rfl) | hT
            all_goals first | (intro h; cases h) | exact hNoLutTr nd0 hT a)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (
            dsimp only [bVid?, bPhase?, nvW, coutExp, Option.map_none, Option.map_some, Option.isSome] at hETr hCNd hEvWB hEvTrBack ⊢
            rw [hETr]; dsimp only
            rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; rw [hXTNd]; dsimp only
            have hWB' : evalNodes onnxCoreQuantSem envXT _ = some envWB := hEvWB
            dsimp only [evalNodes] at hWB'; rw [hWB']; simp only [Option.bind_some]
            rw [hCNd]; simp only [Option.bind_some]; exact hEvTrBack)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [envC, bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr ⊢; rw [hETr]; dsimp only; exact Env.set_eq _ _ _)
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          cases bTv? <;> (
            dsimp only [envC, envYT, nvW, bPhase?, Option.map_none, Option.map_some] at hLeTr hPresTr hPresWB ⊢
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresTr v (by omega),
              Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
            dsimp only [envXT, envX4]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)])
        · intro v hv
          dsimp only [convRes, convT1DB3ConvRes] at hv; simp only [hK8, ↓reduceIte] at hv
          cases bTv? <;> (
            dsimp only [envC, envYT, nvW, coutExp, bPhase?, Option.map_none, Option.map_some] at hETr hLeTr hNvTrEq hHiTr hHiWB hv ⊢
            rw [hETr] at hv; dsimp only at hv
            have hvN : nvTr ≤ (v : Nat) := hv
            have hYcLtV : ycVid < v := Nat.lt_of_lt_of_le (hNvTrEq ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYcLtV), hHiTr v (Nat.le_of_lt hYcLtV),
              Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
            dsimp only [envXT, envX4]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))])

private def convT1DB3FlatRes (flatName : String) (y4TrVid cout qConvX sx nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, qConvX * sx] nextVid

private theorem lowerConvTranspose1D_b3_flat_step
    {flatName : String} {y4TrVid cout qConvX sx nextVid : Nat}
    {envTr : Env CoreQuantScalar} {y4Tr y3Full : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hQPos : 0 < qConvX) (hSxPos : 0 < sx)
    (hVidLt : y4TrVid < nextVid)
    (hEnvTr : envTr y4TrVid = some (liftFp16Tensor y4Tr))
    (hY4TrSh : y4Tr.shape = [1, cout, qConvX, sx])
    (hEvFull : evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full)
    (_hY3Sh : y3Full.shape = [1, cout, qConvX * sx]) :
    let res := convT1DB3FlatRes flatName y4TrVid cout qConvX sx nextVid
    ∃ envFull : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nextVid ≤ res.2.1 ∧
      (∀ nd ∈ res.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envTr res.2.2 = some envFull ∧
      envFull res.2.1 = some (liftFp16Tensor y3Full) ∧
      (∀ v, v < nextVid → envFull v = envTr v) ∧
      (∀ v, res.1 ≤ v → envFull v = envTr v) := by
  dsimp only [convT1DB3FlatRes]
  cases hEm : emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, qConvX * sx] nextVid with
  | mk nvF rest =>
    cases rest with
    | mk outF ndsF =>
      obtain ⟨envMid, hNvEq, hLe, hNoLut, hEvNds, hPres, hHi⟩ :=
        emitFlattenHWScalable_sim hEm hCoutPos hQPos hSxPos (Or.inl rfl) hVidLt hEnvTr hY4TrSh hEvFull
      refine ⟨Env.set envMid outF (liftFp16Tensor y3Full), hNvEq, hLe, hNoLut, hEvNds, Env.set_eq _ _ _, ?_, ?_⟩
      · intro v hv
        have hvN : (v : Nat) < nextVid := hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPres v hvN
      · intro v hv
        have hvN : nvF ≤ (v : Nat) := hv
        have hOutLt : outF < v := Nat.lt_of_lt_of_le (hNvEq ▸ Nat.lt_succ_self _) hvN
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt)]; exact hHi v (Nat.le_of_lt hOutLt)

private theorem lowerConvTranspose1D_b3_casw_tail
    {baseName : String} {nextVid nvConv yConv4Vid cout sx qConvX outW nv1 outVid : Nat}
    {outSh : List Nat} {convNds nds : List (IRNode CoreOp)}
    {envCur envConv : Env CoreQuantScalar} {yConv4 : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hSxPos : 0 < sx) (hQPos : 0 < qConvX)
    (hOutWPos : 0 < outW) (hOutWLe : outW ≤ qConvX * sx)
    (hLeConv : nextVid ≤ nvConv)
    (hNoLutConv : ∀ nd0 ∈ convNds, ∀ a, nd0.op ≠ .lut a)
    (hEvConvNds : evalNodes onnxCoreQuantSem envCur convNds = some envConv)
    (hEnvConv : envConv yConv4Vid = some (liftFp16Tensor yConv4))
    (hPresConv : ∀ v, v < nextVid → envConv v = envCur v)
    (hHiConv : ∀ v, nvConv ≤ v → envConv v = envCur v)
    (hYC4Sh : yConv4.shape = [1, cout * sx, 1, qConvX])
    (hYC4NN : ∀ idx, isF16NaN (yConv4.data idx) = false)
    (hTail :
      let inter := emitPhaseInterleaveCasW baseName nvConv cout sx qConvX outW (nvConv + 1)
      inter.1 = nv1 ∧ inter.2.1 = outVid ∧ [1, cout, outW] = outSh ∧
      convNds ++ [{
        name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX],
        inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })]
      }] ++ inter.2.2 = nds) :
    ∃ (yOut y4Ph y4Tr y3Full : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph ∧
      evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr ∧
      evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full ∧
      (((qConvX * sx == outW) = true ∧ y3Full = yOut) ∨
       ((qConvX * sx == outW) = false ∧ evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full = some yOut)) ∧
      yOut.shape = [1, cout, outW] ∧
      outSh = [1, cout, outW] ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor yOut) ∧
      (∀ idx, isF16NaN (yOut.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  let phaseW := qConvX * sx
  have hPosPh : ([1, cout, sx, qConvX] : List Nat).all (· > 0) = true := by simp [hCoutPos, hSxPos, hQPos]
  have hProdPh : shapeProd [1, cout, sx, qConvX] = shapeProd yConv4.shape := by
    rw [hYC4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  let y4Ph : TensorVal UInt16 := { shape := [1, cout, sx, qConvX], data := fun idx => yConv4.data ⟨idx.val, hProdPh ▸ idx.isLt⟩ }
  have hEvPh : evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph := evalReshape_exact hPosPh hProdPh
  have hPhNd := evalNode_reshape_step (nodeName := s!"{baseName}_ph_r") (inVid := yConv4Vid) (outVid := nvConv) hEnvConv hEvPh rfl
  obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrNN⟩ := evalTranspose_0132_exists hCoutPos hSxPos hQPos (rfl : y4Ph.shape = [1, cout, sx, qConvX])
  have hPosFull : ([1, cout, phaseW] : List Nat).all (· > 0) = true := by
    simp [hCoutPos, phaseW, Nat.mul_pos hQPos hSxPos]
  have hProdFull : shapeProd [1, cout, phaseW] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp [phaseW, shapeProd, Nat.one_mul, Nat.mul_one]
  let y3Full : TensorVal UInt16 := { shape := [1, cout, phaseW], data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩ }
  have hEvFull : evalReshape #[1, cout, phaseW] y4Tr = some y3Full := evalReshape_exact hPosFull hProdFull
  have hY3FullNN : ∀ idx, isF16NaN (y3Full.data idx) = false := fun idx => hY4TrNN (fun j => hYC4NN _) _
  dsimp only at hTail
  cases hInter : emitPhaseInterleaveCasW baseName nvConv cout sx qConvX outW (nvConv + 1) with
  | mk nvOut pairO =>
    cases pairO with
    | mk outVidO interNds =>
      rw [hInter] at hTail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTail
      by_cases hEqW : (phaseW == outW) = true
      · have hPW : phaseW = outW := beq_iff_eq.mp hEqW
        have hInterSim := emitPhaseInterleaveCasW_sim (baseName := baseName)
          hCoutPos hSxPos hQPos hOutWPos hOutWLe
          (Nat.lt_succ_self nvConv) (Env.set_eq envConv nvConv _) rfl hEvTr hEvFull (Or.inl ⟨hPW, rfl⟩)
        rw [hInter] at hInterSim
        obtain ⟨envOut, hNvOutEq, hLeOut, hNoLutOut, hEvOutNds, hEnvOut, hPresOut, hHiOut⟩ := hInterSim
        refine ⟨y3Full, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inl ⟨hEqW, rfl⟩,
          by dsimp [y3Full]; rw [hPW], rfl, by omega, by omega, ?_, ?_, hEnvOut, hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | rfl) | hI
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · exact hNoLutOut nd0 hI a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; exact hEvOutNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          rw [hPresOut v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresConv v hvN
        · intro v hv; have hvN : nvOut ≤ (v : Nat) := hv
          rw [hHiOut v hvN, Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiConv v (by omega)
      · have hEqWF := Bool.eq_false_iff.mpr hEqW
        have hPWNe : phaseW ≠ outW := fun h => hEqW (beq_iff_eq.mpr h)
        obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
          evalSlice_prefix3D_exists hCoutPos hOutWPos hOutWLe (rfl : y3Full.shape = [1, cout, phaseW])
        have hInterSim := emitPhaseInterleaveCasW_sim (baseName := baseName)
          hCoutPos hSxPos hQPos hOutWPos hOutWLe
          (Nat.lt_succ_self nvConv) (Env.set_eq envConv nvConv _) rfl hEvTr hEvFull (Or.inr ⟨hPWNe, hEvSl⟩)
        rw [hInter] at hInterSim
        obtain ⟨envOut, hNvOutEq, hLeOut, hNoLutOut, hEvOutNds, hEnvOut, hPresOut, hHiOut⟩ := hInterSim
        refine ⟨ySl, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inr ⟨hEqWF, hEvSl⟩,
          hYSlSh, rfl, by omega, by omega, ?_, ?_, hEnvOut, hYSlNN hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | rfl) | hI
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · exact hNoLutOut nd0 hI a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; exact hEvOutNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          rw [hPresOut v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresConv v hvN
        · intro v hv; have hvN : nvOut ≤ (v : Nat) := hv
          rw [hHiOut v hvN, Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiConv v (by omega)

private theorem lowerConvTranspose1D_b3_fallback_tail
    {baseName : String} {nextVid nvConv yConv4Vid cout sx qConvX outW nv1 outVid : Nat}
    {outSh : List Nat} {convNds nds : List (IRNode CoreOp)}
    {envCur envConv : Env CoreQuantScalar} {yConv4 : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hSxPos : 0 < sx) (hQPos : 0 < qConvX)
    (hOutWPos : 0 < outW) (hOutWLe : outW ≤ qConvX * sx)
    (hLeConv : nextVid ≤ nvConv)
    (hNoLutConv : ∀ nd0 ∈ convNds, ∀ a, nd0.op ≠ .lut a)
    (hEvConvNds : evalNodes onnxCoreQuantSem envCur convNds = some envConv)
    (hEnvConv : envConv yConv4Vid = some (liftFp16Tensor yConv4))
    (hPresConv : ∀ v, v < nextVid → envConv v = envCur v)
    (hHiConv : ∀ v, nvConv ≤ v → envConv v = envCur v)
    (hYC4Sh : yConv4.shape = [1, cout * sx, 1, qConvX])
    (hYC4NN : ∀ idx, isF16NaN (yConv4.data idx) = false)
    (hTail :
      ((qConvX * sx == outW) = true ∧
        let flat := convT1DB3FlatRes baseName (nvConv + 1) cout qConvX sx (nvConv + 2)
        flat.1 = nv1 ∧ flat.2.1 = outVid ∧ [1, cout, outW] = outSh ∧
        convNds ++ [
          { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
          { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
        ] ++ flat.2.2 = nds) ∨
      ((qConvX * sx == outW) = false ∧
        let flat := convT1DB3FlatRes s!"{baseName}_ph_u" (nvConv + 1) cout qConvX sx (nvConv + 2)
        flat.1 + 1 = nv1 ∧ flat.1 = outVid ∧ [1, cout, outW] = outSh ∧
        convNds ++ [
          { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
          { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
        ] ++ flat.2.2 ++ [
          { name := baseName, op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1], inputs := #[flat.2.1], outputs := #[(flat.1, { shape := #[1, cout, outW], dtype := .fp16 })] }
        ] = nds)) :
    ∃ (yOut y4Ph y4Tr y3Full : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph ∧
      evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr ∧
      evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full ∧
      (((qConvX * sx == outW) = true ∧ y3Full = yOut) ∨
       ((qConvX * sx == outW) = false ∧ evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full = some yOut)) ∧
      yOut.shape = [1, cout, outW] ∧
      outSh = [1, cout, outW] ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor yOut) ∧
      (∀ idx, isF16NaN (yOut.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  let phaseW := qConvX * sx
  have hPosPh : ([1, cout, sx, qConvX] : List Nat).all (· > 0) = true := by simp [hCoutPos, hSxPos, hQPos]
  have hProdPh : shapeProd [1, cout, sx, qConvX] = shapeProd yConv4.shape := by
    rw [hYC4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  let y4Ph : TensorVal UInt16 := { shape := [1, cout, sx, qConvX], data := fun idx => yConv4.data ⟨idx.val, hProdPh ▸ idx.isLt⟩ }
  have hEvPh : evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph := evalReshape_exact hPosPh hProdPh
  have hPhNd := evalNode_reshape_step (nodeName := s!"{baseName}_ph_r") (inVid := yConv4Vid) (outVid := nvConv) hEnvConv hEvPh rfl
  let envPh := Env.set envConv nvConv (liftFp16Tensor y4Ph)
  obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrNN⟩ := evalTranspose_0132_exists hCoutPos hSxPos hQPos (rfl : y4Ph.shape = [1, cout, sx, qConvX])
  have hTrNd := evalNode_transpose_step (nodeName := s!"{baseName}_ph_t") (inVid := nvConv) (outVid := nvConv + 1) (Env.set_eq envConv _ _) hEvTr hY4TrSh
  let envTr := Env.set envPh (nvConv + 1) (liftFp16Tensor y4Tr)
  have hPosFull : ([1, cout, phaseW] : List Nat).all (· > 0) = true := by
    simp [hCoutPos, phaseW, Nat.mul_pos hQPos hSxPos]
  have hProdFull : shapeProd [1, cout, phaseW] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp [phaseW, shapeProd, Nat.one_mul, Nat.mul_one]
  let y3Full : TensorVal UInt16 := { shape := [1, cout, phaseW], data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩ }
  have hEvFull : evalReshape #[1, cout, phaseW] y4Tr = some y3Full := evalReshape_exact hPosFull hProdFull
  have hY3FullNN : ∀ idx, isF16NaN (y3Full.data idx) = false := fun idx => hY4TrNN (fun j => hYC4NN _) _
  rcases hTail with ⟨hEqW, hEqs⟩ | ⟨hEqWF, hEqs⟩
  · dsimp only [convT1DB3FlatRes] at hEqs
    cases hFlat : emitFlattenHWScalable baseName (nvConv + 1) cout qConvX sx [1, cout, phaseW] (nvConv + 2) with
    | mk nvFlat pairF =>
      cases pairF with
      | mk y3FullVid flatNds =>
        rw [hFlat] at hEqs; dsimp only at hEqs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqs
        obtain ⟨envMid, hNvFlatEq, hLeFlat, hNoLutFlat, hEvFlatNds, hPresFlat, hHiFlat⟩ :=
          emitFlattenHWScalable_sim hFlat hCoutPos hQPos hSxPos (Or.inl rfl)
            (Nat.lt_succ_self (nvConv + 1)) (Env.set_eq envPh _ _) hY4TrSh hEvFull
        let envFull := Env.set envMid y3FullVid (liftFp16Tensor y3Full)
        have hPW : phaseW = outW := beq_iff_eq.mp hEqW
        refine ⟨y3Full, y4Ph, y4Tr, y3Full, envFull, hEvPh, hEvTr, hEvFull, Or.inl ⟨hEqW, rfl⟩,
          by dsimp [y3Full]; rw [hPW], rfl, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | (rfl | rfl)) | hF
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · intro h; cases h
          · exact hNoLutFlat nd0 hF a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; dsimp only; rw [hTrNd]; simp only [Option.bind_some]; exact hEvFlatNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv; dsimp only [envFull]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresFlat v (by omega)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
          exact hPresConv v hvN
        · intro v hv; have hvN : nvFlat ≤ (v : Nat) := hv; dsimp only [envFull]
          have hOutLt : y3FullVid < v := Nat.lt_of_lt_of_le (hNvFlatEq ▸ Nat.lt_succ_self _) hvN
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt), hHiFlat v (Nat.le_of_lt hOutLt)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiConv v (by omega)
  · dsimp only [convT1DB3FlatRes] at hEqs
    cases hFlat : emitFlattenHWScalable s!"{baseName}_ph_u" (nvConv + 1) cout qConvX sx [1, cout, phaseW] (nvConv + 2) with
    | mk nvFlat pairF =>
      cases pairF with
      | mk y3FullVid flatNds =>
        rw [hFlat] at hEqs; dsimp only at hEqs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqs
        obtain ⟨envMid, hNvFlatEq, hLeFlat, hNoLutFlat, hEvFlatNds, hPresFlat, hHiFlat⟩ :=
          emitFlattenHWScalable_sim hFlat hCoutPos hQPos hSxPos (Or.inl rfl)
            (Nat.lt_succ_self (nvConv + 1)) (Env.set_eq envPh _ _) hY4TrSh hEvFull
        let envFull := Env.set envMid y3FullVid (liftFp16Tensor y3Full)
        obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
          evalSlice_prefix3D_exists hCoutPos hOutWPos hOutWLe (rfl : y3Full.shape = [1, cout, phaseW])
        have hSlNd := evalNode_slice_step (nodeName := baseName) (inVid := y3FullVid) (outVid := nvFlat)
          (Env.set_eq envMid y3FullVid _) hEvSl hYSlSh
        let envOut := Env.set envFull nvFlat (liftFp16Tensor ySl)
        refine ⟨ySl, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inr ⟨hEqWF, hEvSl⟩,
          hYSlSh, rfl, by omega, Nat.lt_succ_self _, ?_, ?_, Env.set_eq _ _ _, hYSlNN hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with ((hC | (rfl | rfl)) | hF) | rfl
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · intro h; cases h
          · exact hNoLutFlat nd0 hF a
          · intro h; cases h
        · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; dsimp only; rw [hTrNd]; simp only [Option.bind_some]; rw [hEvFlatNds]; simp only [Option.bind_some, hSlNd]; rfl
        · intro v hv; have hvN : (v : Nat) < nextVid := hv; dsimp only [envOut, envFull]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresFlat v (by omega)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
          exact hPresConv v hvN
        · intro v hv; have hvN : nvFlat + 1 ≤ (v : Nat) := hv; dsimp only [envOut, envFull]
          have hNvLt : nvFlat < v := Nat.lt_of_succ_le hvN
          have hOutLt : y3FullVid < v := Nat.lt_trans (hNvFlatEq ▸ Nat.lt_succ_self y3FullVid) hNvLt
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNvLt), Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt),
            hHiFlat v (Nat.le_of_lt hOutLt)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiConv v (by omega)

private theorem lowerConvTranspose1D_sim
    {baseName : String} {attrs : OnnxConvTransposeAttrs}
    {xVid nextVid nv1 outVid : Nat} {xShape outSh : List Nat}
    {nds : List (IRNode CoreOp)} {envCur : Env CoreQuantScalar}
    {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hStep : lowerConvTranspose1D baseName attrs xVid xShape wTv bTv? nextVid = .ok (nv1, outVid, outSh, nds))
    (hXLt : xVid < nextVid)
    (hXSh : x.shape = xShape)
    (hXEnv : envCur xVid = some (liftFp16Tensor x)) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalOnnxConvTranspose1D attrs x wTv bTv? = .ok y ∧
      y.shape = outSh ∧
      outSh.length = 3 ∧
      (onnxShapeToDims? outSh).isSome = true ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      (∀ idx, isF16NaN (y.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold lowerConvTranspose1D at hStep
  have ⟨cin, win, cinW, coutPerG, kW, hX3, hW3⟩ :
      ∃ cin win cinW coutPerG kW, xShape = [1, cin, win] ∧ wTv.shape = [cinW, coutPerG, kW] := by
    split at hStep
    · exact ⟨_, _, _, _, _, rfl, ‹_›⟩
    · simp only [throw, throwThe, MonadExceptOf.throw] at hStep; cases hStep
  simp only [hX3, hW3] at hStep
  · obtain ⟨hPos, h1⟩ := except_ite_throw_any hStep
    obtain ⟨hLim, h2⟩ := except_ite_throw_any h1
    obtain ⟨hCinW, h3⟩ := except_ite_throw_any h2
    obtain ⟨⟨sx, opX, padX?, osX?⟩, hVal, h12⟩ := except_bind_ok h3; dsimp only at h12
    obtain ⟨⟨outW, pL_orig, pR_orig⟩, hGeomX, h13⟩ := except_bind_ok h12; dsimp only at h13
    obtain ⟨hOutLim, h14⟩ := except_ite_prop_throw_any h13
    obtain ⟨⟨kFx0, pLF0, pRF0, qConvX⟩, hPolyX, h15⟩ := except_bind_ok h14; dsimp only at h15
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hPos hLim
    have hCinEq : cinW = cin := by simpa [bne_eq_false_iff_eq] using hCinW
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    have hCoutPos : 0 < cout := (validateConvTranspose1DAttrs_ok hVal).1.1
    have hCoutLe : cout ≤ 65535 := (validateConvTranspose1DAttrs_ok hVal).1.2
    have hGrpCases0 : attrs.group?.getD 1 = 1 ∨ (attrs.group?.getD 1 = cin ∧ coutPerG * attrs.group?.getD 1 = cin) :=
      (validateConvTranspose1DAttrs_ok hVal).2.1
    have hGrpCases : groups = 1 ∨ (groups = cin ∧ cout = cin) := hGrpCases0
    have hSxPos : 0 < sx ∧ sx ≤ 128 := (validateConvTranspose1DAttrs_ok hVal).2.2.1
    have hOutWPos := resolveOnnxConvTransposeAxisGeom_pos hGeomX
    have hPX := resolveConvTransposePolyphaseAxis_props hSxPos.1 hOutWPos hPolyX
    let isDw := groups == cin && cout == cin && cin > 1
    have hOutDims : (onnxShapeToDims? [1, cout, outW]).isSome = true := by
      unfold onnxShapeToDims? logicalToDims?; simp [hOutWPos, hCoutPos]
    have hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hLimB : (decide (cin > 65535) || decide (win > 65535)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hCanon := (evalOnnxConvTranspose1D_canon_123 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal).trans
      (evalOnnxConvTranspose1D_canon_4 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal)
    let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
    have hBPos : ∀ b, bPhase? = some b → b.shape.all (· > 0) = true := by
      intro b hb; dsimp only [bPhase?] at hb; cases bTv? with
      | none => cases hb
      | some b0 =>
        simp only [Option.map_some, Option.some.injEq] at hb; subst hb
        dsimp [expandConvTransposeBias]
        have : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
        simp [this]
    have hPhaseWPos : 0 < qConvX * sx := Nat.mul_pos hPX.2.2.2.2.2.2.1 hSxPos.1
    by_cases hS12 : (sx == 1 || sx == 2) = true
    · -- Stride 1 or 2
      simp only [hS12, ↓reduceIte] at h15
      have hSx12 : sx = 1 ∨ sx = 2 := by simp only [Bool.or_eq_true, beq_iff_eq] at hS12; exact hS12
      let kTuple := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let kFx := kTuple.1
      let pLF := kTuple.2.1
      let pRF := kTuple.2.2
      let cinWPhase := if isDw then 1 else cin
      let phaseW := qConvX * sx
      have hXAdj : 1 ≤ kFx ∧ kFx ≤ 16 ∧ pLF < kFx ∧ pRF < kFx ∧ win + pLF + pRF ≥ kFx ∧
          (win + pLF + pRF - kFx) / 1 + 1 = qConvX ∧
          (kFx == 2 && pLF == 0 && decide ((qConvX - 1) * 1 + 2 > win)) = false := by
        by_cases hBump : (isDw && kFx0 == 1) = true
        · have hX0 : kFx0 = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hBump; exact hBump.2
          have hp0 : pLF0 = 0 ∧ pRF0 = 0 := by omega
          dsimp [kFx, pLF, pRF, kTuple]; simp only [hBump, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by simp⟩
          have := hPX.2.2.2.2.2.1; rw [hX0, hp0.1, hp0.2] at this; omega
        · have hBF := Bool.eq_false_iff.mpr hBump
          dsimp [kFx, pLF, pRF, kTuple]; simp only [hBF, Bool.false_eq_true, ↓reduceIte]
          have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
          rw [hQEq]
          refine ⟨hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1, rfl, ?_⟩
          have hOv0 := hPX.2.2.2.2.2.2.2.2.2
          simp only [Bool.not_eq_true'] at hOv0
          simpa [Nat.mul_one] using hOv0
      have hGrpOk2 : (if (1 == 1 && kFx == 1 && 1 == 1 && 1 == 1) = true then
          groups == 1 && 0 == 0 && pLF == 0 && 0 == 0 && pRF == 0
          else groups == 1 || groups == cin && cout == cin) = true := by
        by_cases h1 : kFx = 1
        · have hNotDw : isDw = false := by
            cases hD : isDw with
            | false => rfl
            | true =>
              dsimp [kFx, kTuple] at h1
              by_cases hX0 : kFx0 = 1
              · simp [hD, hX0] at h1
              · simp [hD, beq_false_of_ne hX0] at h1; omega
          have hG1 : groups = 1 := by
            rcases hGrpCases with h | ⟨h1', h2'⟩
            · exact h
            · by_cases hc1 : cin = 1
              · omega
              · have : isDw = true := by dsimp [isDw]; rw [h1', h2']; simp; omega
                rw [this] at hNotDw; cases hNotDw
          simp [h1, hG1]; omega
        · simp only [beq_false_of_ne h1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rcases hGrpCases with h | ⟨h1', h2'⟩
          · simp [h]
          · simp [h1', h2']
      have hIsDwEq : (!(1 == 1 && kFx == 1 && 1 == 1 && 1 == 1) && groups == cin && cout == cin && cin > 1) = isDw := by
        by_cases hd : isDw = true
        · have hNe1 : (kFx == 1) = false := by
            dsimp [kFx, kTuple]; by_cases hX0 : kFx0 = 1
            · simp [hd, hX0]
            · simp [hd, beq_false_of_ne hX0]
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = true := hd
          rw [hd]; simp only [Bool.and_assoc] at hd' ⊢
          simp [hNe1, hd']
        · have hdF := Bool.eq_false_iff.mpr hd
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = false := hdF
          rw [hdF]; simp only [Bool.and_assoc] at hd' ⊢
          simp [hd']
      by_cases hK8 : kFx ≤ 8
      · -- Branch 1: sx ∈ {1, 2}, kFx ≤ 8 (direct 3D phaseConv)
        have hK8' : (if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8 := hK8
        simp only [hK8', ↓reduceIte] at h15
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false wTv
        have hWPos : wPhase.shape.all (· > 0) = true := by
          dsimp [wPhase, mkConvTranspose1DPhaseWeight]
          have h1 : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
          have h2 : 0 < cinWPhase := by dsimp [cinWPhase]; split <;> omega
          simp [h1, h2]; omega
        have hInD : logicalToDims? x.shape = some { c := cin, h := 1, w := win } := by
          rw [hXSh, hX3]; unfold logicalToDims?; simp; omega
        have hOutD : logicalToDims? [1, cout, phaseW] = some { c := cout, h := 1, w := phaseW } := by
          unfold logicalToDims?; dsimp only [phaseW]; simp [hCoutPos, hPhaseWPos]
        have hPair : phaseConvShapePairOk x.shape [1, cout, phaseW] 1 1 #[0, pLF, 0, pRF] 1 = true := by
          rw [hXSh, hX3]; rfl
        have hGeomPC : checkCorePhaseConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := phaseW }
            1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 = some (0, pLF, isDw) := by
          unfold checkCorePhaseConvGeom?
          have hPads : (#[0, pLF, 0, pRF] : Array Nat).toList = [0, pLF, 0, pRF] := rfl
          rw [hPads]; dsimp only
          rw [hIsDwEq, hGrpOk2, hXAdj.2.2.2.2.2.1, hXAdj.2.2.2.2.2.2]
          simp [hXAdj.1, hK8, hSx12, hXAdj.2.2.1, hXAdj.2.2.2.1, hXAdj.2.2.2.2.1, phaseW, hPX.2.2.2.2.2.2.2.1]
        have hWB : corePhaseConvWBShapeOk wPhase bPhase? cin cout 1 kFx sx 1 isDw = true := by
          unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkConvTranspose1DPhaseWeight, cinWPhase]
          simp only [Nat.mul_one, beq_self_eq_true, Bool.true_and]
          cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
        obtain ⟨yFull, hEvPC, hYFullSh, hYFullNN⟩ :=
          evalCorePhaseConvVal_exists_none (edgePad := false) hPair hInD hOutD hGeomPC hWB
        obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
          evalWBConstNodes_sim (baseName := baseName) (nv := nextVid) (envCur := envCur) (wTv := wPhase) (bTv? := bPhase?) hWPos hBPos
        let nv1WB := match bPhase? with | none => nextVid + 1 | some _ => nextVid + 2
        let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 1
        have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
          intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
          dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
        have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
        have hEnvWBX : envWB xVid = some (liftFp16Tensor x) := (hPresWB xVid hXLt).trans hXEnv
        have hPCNd := evalNode_phaseConv_step
          (nodeName := if phaseW == outW then baseName else s!"{baseName}_pc")
          (xVid := xVid) (wVid := nextVid) (outVid := nv1WB) (bVid? := bVid?)
          hEnvB' hBNone' hEnvWBX hEnvW hEvPC hYFullSh
        let envPC := Env.set envWB nv1WB (liftFp16Tensor yFull)
        by_cases hEqW : (phaseW == outW) = true
        · have hEqW' : (qConvX * sx == outW) = true := hEqW
          simp only [hEqW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
          have hPW : phaseW = outW := beq_iff_eq.mp hEqW
          refine ⟨yFull, envPC,
            hCanon.trans (evalOnnxConvTranspose1D_of_a4_b1 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvPC (Or.inl ⟨hEqW, rfl⟩)),
            by rw [hYFullSh, hPW], rfl, hOutDims,
            by cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega),
            Nat.lt_succ_self _, ?_, ?_,
            by cases bTv? <;> (dsimp only [envPC, nv1WB, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _),
            hYFullNN, ?_, ?_⟩
          · intro nd0 hM a
            cases bTv? <;> (
              simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
              rcases hM with (rfl | rfl) | rfl | rfl <;> (intro h; cases h))
          · cases bTv? <;> (
              simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqW, ↓reduceIte] at hPCNd hEvWB ⊢
              rw [evalNodes_append, hEvWB]; simp only [Option.bind_some, evalNodes]; rw [hPCNd]; rfl)
          · intro v hv
            cases bTv? <;> (dsimp only [bPhase?, Option.map_none, Option.map_some, envPC, nv1WB] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresWB v hv)
          · intro v hv
            cases bTv? <;> (dsimp only [bPhase?, Option.map_none, Option.map_some, envPC, nv1WB] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiWB v (by omega))
        · have hEqWF := Bool.eq_false_iff.mpr hEqW
          have hEqWF' : (qConvX * sx == outW) = false := hEqWF
          simp only [hEqWF', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
          obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
            evalSlice_prefix3D_exists hCoutPos hOutWPos hPX.2.2.2.2.2.2.2.2.1 hYFullSh
          have hSlNd := evalNode_slice_step (nodeName := baseName) (inVid := nv1WB) (outVid := nv1WB + 1)
            (Env.set_eq envWB _ _) hEvSl hYSlSh
          let envSl := Env.set envPC (nv1WB + 1) (liftFp16Tensor ySl)
          refine ⟨ySl, envSl,
            hCanon.trans (evalOnnxConvTranspose1D_of_a4_b1 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvPC (Or.inr ⟨hEqWF, hEvSl⟩)),
            hYSlSh, rfl, hOutDims,
            by cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega),
            Nat.lt_succ_self _, ?_, ?_,
            by cases bTv? <;> (dsimp only [envSl, nv1WB, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _),
            hYSlNN hYFullNN, ?_, ?_⟩
          · intro nd0 hM a
            cases bTv? <;> (
              simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
              rcases hM with (rfl | rfl) | (rfl | rfl) <;> (intro h; cases h))
          · cases bTv? <;> (
              simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqWF, Bool.false_eq_true, ↓reduceIte] at hPCNd hEvWB hSlNd ⊢
              rw [evalNodes_append, hEvWB]; simp only [Option.bind_some, evalNodes]; rw [hPCNd]; dsimp only; rw [hSlNd]; rfl)
          · intro v hv
            cases bTv? <;> (
              dsimp only [envSl, envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPresWB v hv)
          · intro v hv
            cases bTv? <;> (
              dsimp only [envSl, envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHiWB v (by omega))
      · -- Branch 2: sx ∈ {1, 2}, 9 ≤ kFx ≤ 16 (H-transposed phaseConv)
        have hK8' : ¬(if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8 := hK8
        simp only [hK8', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
        have hKGe9 : 9 ≤ kFx := by omega
        have hPos4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp; omega
        have hProd4 : shapeProd [1, cin, 1, win] = shapeProd x.shape := by
          rw [hXSh, hX3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
        let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => x.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
        have hEvX4 : evalReshape #[1, cin, 1, win] x = some x4 := evalReshape_exact hPos4 hProd4
        have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4") (inVid := xVid) (outVid := nextVid) hXEnv hEvX4 rfl
        let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
        obtain ⟨xT, hEvXT, hXTSh, _⟩ := evalTranspose_0132_exists (by omega : 0 < cin) (by decide : 0 < 1) (by omega : 0 < win) (rfl : x4.shape = [1, cin, 1, win])
        have hXTNd := evalNode_transpose_step (nodeName := s!"{baseName}_xt") (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur _ _) hEvXT hXTSh
        let envXT := Env.set envX4 (nextVid + 1) (liftFp16Tensor xT)
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true wTv
        have hWPos : wPhase.shape.all (· > 0) = true := by
          dsimp [wPhase, mkConvTranspose1DPhaseWeight]
          have h1 : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
          have h2 : 0 < cinWPhase := by dsimp [cinWPhase]; split <;> omega
          simp [h1, h2]; omega
        have hInD : logicalToDims? xT.shape = some { c := cin, h := win, w := 1 } := by
          rw [hXTSh]; unfold logicalToDims?; simp; omega
        have hOutD : logicalToDims? [1, cout, phaseW, 1] = some { c := cout, h := phaseW, w := 1 } := by
          unfold logicalToDims?; dsimp only [phaseW]; simp [hCoutPos, hPhaseWPos]
        have hPair : phaseConvShapePairOk xT.shape [1, cout, phaseW, 1] kFx 1 #[pLF, 0, pRF, 0] sx = true := by
          rw [hXTSh]; rfl
        have hGeomPC : checkCorePhaseConvGeom? { c := cin, h := win, w := 1 } { c := cout, h := phaseW, w := 1 }
            kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx = some (pLF, 0, isDw) := by
          unfold checkCorePhaseConvGeom?
          have hPads : (#[pLF, 0, pRF, 0] : Array Nat).toList = [pLF, 0, pRF, 0] := rfl
          rw [hPads]; dsimp only
          have hNe1 : (kFx == 1) = false := beq_false_of_ne (by omega)
          have hNe2 : (kFx == 2) = false := beq_false_of_ne (by omega)
          have hGrp2 : (groups == 1 || groups == cin && cout == cin) = true := by
            rcases hGrpCases with h | ⟨h1, h2⟩
            · simp [h]
            · simp [h1, h2]
          simp only [hNe1, hNe2, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            hGrp2, hXAdj.2.2.2.2.2.1]
          simp [isDw, hXAdj.1, hXAdj.2.1, hSx12, hXAdj.2.2.1, hXAdj.2.2.2.1, hXAdj.2.2.2.2.1,
            phaseW, hPX.2.2.2.2.2.2.2.1]
        have hWB : corePhaseConvWBShapeOk wPhase bPhase? cin cout kFx 1 1 sx isDw = true := by
          unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkConvTranspose1DPhaseWeight, cinWPhase]
          simp only [Nat.one_mul, beq_self_eq_true, Bool.true_and]
          cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
        obtain ⟨yTFull, hEvPC, hYTFullSh, hYTFullNN⟩ :=
          evalCorePhaseConvVal_exists_none (edgePad := false) hPair hInD hOutD hGeomPC hWB
        obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
          evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 2) (envCur := envXT) (wTv := wPhase) (bTv? := bPhase?) hWPos hBPos
        let nv1WB := match bPhase? with | none => nextVid + 3 | some _ => nextVid + 4
        let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 3
        have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
          intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
          dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
        have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
        have hEnvWBXT : envWB (nextVid + 1) = some (liftFp16Tensor xT) :=
          (hPresWB (nextVid + 1) (by omega)).trans (Env.set_eq _ _ _)
        have hPCNd := evalNode_phaseConv_step (nodeName := s!"{baseName}_pc")
          (xVid := nextVid + 1) (wVid := nextVid + 2) (outVid := nv1WB) (bVid? := bVid?)
          hEnvB' hBNone' hEnvWBXT hEnvW hEvPC hYTFullSh
        let envPC := Env.set envWB nv1WB (liftFp16Tensor yTFull)
        let slRes : Nat × Nat × List (IRNode CoreOp) :=
          if phaseW == outW then (nv1WB + 1, nv1WB, [])
          else (nv1WB + 2, nv1WB + 1,
            [{ name := s!"{baseName}_hsl"
               op := .slice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1]
               inputs := #[nv1WB]
               outputs := #[(nv1WB + 1, { shape := #[1, cout, outW, 1], dtype := .fp16 })] }])
        let nv2 := slRes.1
        let yTSlVid := slRes.2.1
        let slNds := slRes.2.2
        have hSlStage : ∃ (yTSl : TensorVal UInt16) (envSl : Env CoreQuantScalar),
            (((phaseW == outW) = true ∧ yTFull = yTSl) ∨
             ((phaseW == outW) = false ∧ evalSlice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1] yTFull = some yTSl)) ∧
            yTSl.shape = [1, cout, outW, 1] ∧
            (∀ idx, isF16NaN (yTSl.data idx) = false) ∧
            nv1WB + 1 ≤ nv2 ∧ yTSlVid < nv2 ∧
            (∀ nd0 ∈ slNds, ∀ a, nd0.op ≠ .lut a) ∧
            evalNodes onnxCoreQuantSem envPC slNds = some envSl ∧
            envSl yTSlVid = some (liftFp16Tensor yTSl) ∧
            (∀ v, v < nv1WB + 1 → envSl v = envPC v) ∧
            (∀ v, nv2 ≤ v → envSl v = envPC v) := by
          by_cases hEqW : (phaseW == outW) = true
          · have hPW : phaseW = outW := beq_iff_eq.mp hEqW
            refine ⟨yTFull, envPC, Or.inl ⟨hEqW, rfl⟩, by rw [hYTFullSh, hPW], hYTFullNN, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
            · dsimp only [nv2, slRes]; simp only [hEqW, ↓reduceIte]; exact Nat.le_refl _
            · dsimp only [nv2, yTSlVid, slRes]; simp only [hEqW, ↓reduceIte]; exact Nat.lt_succ_self _
            · intro nd0 hM; dsimp only [slNds, slRes] at hM; simp only [hEqW, ↓reduceIte] at hM; cases hM
            · dsimp only [slNds, slRes]; simp only [hEqW, ↓reduceIte]; rfl
            · dsimp only [yTSlVid, slRes]; simp only [hEqW, ↓reduceIte]; exact Env.set_eq _ _ _
          · have hEqWF := Bool.eq_false_iff.mpr hEqW
            obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
              evalSlice_prefix4D_exists (by omega : 0 < cout) hOutWPos (by decide : 0 < 1)
                hPX.2.2.2.2.2.2.2.2.1 (Nat.le_refl 1) hYTFullSh
            have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_hsl") (inVid := nv1WB) (outVid := nv1WB + 1)
              (Env.set_eq envWB _ _) hEvSl hYSlSh
            refine ⟨ySl, Env.set envPC (nv1WB + 1) (liftFp16Tensor ySl),
              Or.inr ⟨hEqWF, hEvSl⟩, hYSlSh, hYSlNN hYTFullNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [nv2, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; omega
            · dsimp only [nv2, yTSlVid, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_self _
            · intro nd0 hM a; dsimp only [slNds, slRes] at hM; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hM; rcases hM with rfl; intro h; cases h
            · dsimp only [slNds, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, evalNodes]; rw [hSlNd]
            · dsimp only [yTSlVid, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; exact Env.set_eq _ _ _
            · intro v hv; exact Env.set_ne _ _ _ v (Nat.ne_of_lt hv)
            · intro v hv; dsimp only [nv2, slRes] at hv; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte] at hv; exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))
        obtain ⟨yTSl, envSl, hEvSlStage, hYTSlSh, hYTSlNN, hLe2, hSlVidLt, hNoLutSl, hEvSlNds, hEnvSl, hPresSl, hHiSl⟩ := hSlStage
        obtain ⟨y4, hEvY4, hY4Sh, hY4NN⟩ := evalTranspose_0132_exists (by omega : 0 < cout) hOutWPos (by decide : 0 < 1) hYTSlSh
        cases hEY4 : emitChunkedTransposeHW s!"{baseName}_yt" yTSlVid cout outW 1 nv2 with
        | mk nv3 pair3 =>
          cases pair3 with
          | mk y4Vid y4Nds =>
            obtain ⟨envY4Mid, hNv3Eq, hLe3, hNoLutY4, hEvY4Nds, hPresY4, hHiY4⟩ :=
              emitChunkedTransposeHW_sim hEY4 (by omega : 0 < cout) hOutWPos (by decide : 0 < 1)
                hSlVidLt hEnvSl hYTSlSh hEvY4
            let envY4 := Env.set envY4Mid y4Vid (liftFp16Tensor y4)
            have hPos3 : ([1, cout, outW] : List Nat).all (· > 0) = true := by simp [hOutWPos]; omega
            have hProd3 : shapeProd [1, cout, outW] = shapeProd y4.shape := by
              rw [hY4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
            let y3 : TensorVal UInt16 := { shape := [1, cout, outW], data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
            have hEvY3 : evalReshape #[1, cout, outW] y4 = some y3 := evalReshape_exact hPos3 hProd3
            have hY3Nd := evalNode_reshape_step (nodeName := baseName) (inVid := y4Vid) (outVid := nv3) (Env.set_eq envY4Mid _ _) hEvY3 rfl
            let envOut := Env.set envY4 nv3 (liftFp16Tensor y3)
            have hY3NN : ∀ idx, isF16NaN (y3.data idx) = false := fun idx => hY4NN hYTSlNN _
            have hEval := hCanon.trans (evalOnnxConvTranspose1D_of_a4_b2 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvX4 hEvXT hEvPC hEvSlStage hEvY4 hEvY3)
            refine ⟨y3, envOut, hEval, rfl, rfl, hOutDims, ?_, ?_, ?_, ?_, ?_, hY3NN, ?_, ?_⟩
            · cases bTv? <;> (
                dsimp only [nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 hLe3 hNv3Eq ⊢
                rw [hEY4]; dsimp only; split at hLe3 <;> omega)
            · cases bTv? <;> (
                dsimp only [nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 ⊢
                rw [hEY4]; dsimp only; exact Nat.lt_succ_self _)
            · intro nd0 hM a
              cases bTv? with
              | none =>
                dsimp only [nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, bPhase?, Option.map_none] at hEY4 hM
                rw [hEY4] at hM
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hM
                rcases hM with rfl | rfl | rfl | rfl | hS | hY4M | rfl
                all_goals first | (intro h; cases h) | exact hNoLutSl nd0 hS a | exact hNoLutY4 nd0 hY4M a
              | some _ =>
                dsimp only [nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, bPhase?, Option.map_some] at hEY4 hM
                rw [hEY4] at hM
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hM
                rcases hM with rfl | rfl | rfl | rfl | rfl | hS | hY4M | rfl
                all_goals first | (intro h; cases h) | exact hNoLutSl nd0 hS a | exact hNoLutY4 nd0 hY4M a
            · cases bTv? <;> (
                dsimp only [bVid?, bPhase?, envPC, nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, Option.map_none, Option.map_some, Option.isSome] at hEY4 hPCNd hEvWB hEvSlNds hEvY4Nds hY3Nd ⊢
                rw [hEY4]; dsimp only
                rw [evalNodes_append, evalNodes_append, evalNodes_append, evalNodes_append]
                dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; rw [hXTNd]; dsimp only
                have hWB' : evalNodes onnxCoreQuantSem envXT _ = some envWB := hEvWB
                dsimp only [evalNodes] at hWB'
                rw [hWB']; simp only [Option.bind_some]
                rw [hPCNd]; simp only [Option.bind_some]
                rw [hEvSlNds]; simp only [Option.bind_some]
                rw [hEvY4Nds]; simp only [Option.bind_some]; rw [hY3Nd])
            · cases bTv? <;> (
                dsimp only [envOut, nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 ⊢
                rw [hEY4]; dsimp only; exact Env.set_eq _ _ _)
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              cases bTv? <;> (
                dsimp only [envOut, envY4, envPC, nv2, slRes, nv1WB, bPhase?, Option.map_none, Option.map_some] at hLe2 hLe3 hNv3Eq hPresY4 hPresSl hPresWB ⊢
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                  hPresY4 v (by omega), hPresSl v (by omega)]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
                dsimp only [envXT, envX4]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)])
            · intro v hv
              cases bTv? <;> (
                dsimp only [envOut, envY4, envPC, nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 hLe2 hLe3 hNv3Eq hHiY4 hHiSl hHiWB hv ⊢
                rw [hEY4] at hv; dsimp only at hv
                have hvN : nv3 + 1 ≤ (v : Nat) := hv
                have hY4LtV : y4Vid < v := Nat.lt_of_lt_of_le (hNv3Eq ▸ Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hvN)
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt hY4LtV),
                  hHiY4 v (Nat.le_of_lt hY4LtV), hHiSl v (by omega),
                  Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
                dsimp only [envXT, envX4]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))])
    · -- Branch 3: 3 ≤ sx ≤ 128, dense (group = 1)
      have hS12F := Bool.eq_false_iff.mpr hS12
      simp only [hS12F, Bool.false_eq_true, ↓reduceIte] at h15
      obtain ⟨hGrp1B, h15a⟩ := except_ite_throw_any h15
      obtain ⟨hCExpLim, h15b⟩ := except_ite_prop_throw_any h15a
      have hGrp1 : groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrp1B
      have hCExpPos : 0 < cout * sx ∧ cout * sx ≤ 65535 :=
        ⟨Nat.mul_pos hCoutPos hSxPos.1, Nat.not_lt.mp hCExpLim⟩
      have hPos4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp; omega
      have hProd4 : shapeProd [1, cin, 1, win] = shapeProd x.shape := by
        rw [hXSh, hX3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => x.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
      have hEvX4 : evalReshape #[1, cin, 1, win] x = some x4 := evalReshape_exact hPos4 hProd4
      have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4") (inVid := xVid) (outVid := nextVid) hXEnv hEvX4 rfl
      let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
      let coutExp := cout * sx
      let convRes := convT1DB3ConvRes baseName cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid wTv bTv?
      let nvConv := convRes.1
      let yConv4Vid := convRes.2.1
      let convNds := convRes.2.2
      obtain ⟨yConv4, envConv, hEvConvStage, hYC4Sh, hYC4NN, hLeConv, hConvVidLt, hNoLutConv, hEvConvNds, hEnvConv, hPresConv, hHiConv⟩ :=
        lowerConvTranspose1D_b3_conv_stage (kW := kW) (pL_orig := pL_orig) (x4 := x4) (wTv := wTv) (bTv? := bTv?)
          (by omega) (by omega) (by omega) (by omega) hCExpPos
          ⟨hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1, hPX.2.2.2.2.2.1, hPX.2.2.2.2.2.2.1, hPX.2.2.2.2.2.2.2.1, hPX.2.2.2.2.2.2.2.2.2⟩
          rfl hX4Nd
      -- Phase interleave via modular tail lemmas (C-as-W or fallback)
      by_cases hCasW : (cout % 32 == 0 && decide (cout ≤ 512) && decide (qConvX * sx ≤ 32000)) = true
      · have hCasW' : (coutPerG * (attrs.group?.getD 1) % 32 == 0 &&
            decide (coutPerG * (attrs.group?.getD 1) ≤ 512) && decide (qConvX * sx ≤ 32000)) = true := hCasW
        simp only [hCasW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
        obtain ⟨yOut, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, hSliceCase, hYOutSh, hOutShEq,
            hLeOut, hOutLt, hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩ :=
          lowerConvTranspose1D_b3_casw_tail (baseName := baseName)
            hCoutPos hSxPos.1 hPX.2.2.2.2.2.2.1 hOutWPos hPX.2.2.2.2.2.2.2.2.1
            hLeConv hNoLutConv hEvConvNds hEnvConv hPresConv hHiConv hYC4Sh hYC4NN h15b
        refine ⟨yOut, envOut,
          hCanon.trans (evalOnnxConvTranspose1D_of_a4_b3 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
            hGeomX hOutLim hPolyX hS12F hGrp1B hCExpLim hEvX4 hEvConvStage hEvPh hEvTr hEvFull hSliceCase),
          hOutShEq ▸ hYOutSh, hOutShEq ▸ rfl, hOutShEq ▸ hOutDims, hLeOut, hOutLt,
          hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩
      · have hCasWF : (coutPerG * (attrs.group?.getD 1) % 32 == 0 &&
            decide (coutPerG * (attrs.group?.getD 1) ≤ 512) && decide (qConvX * sx ≤ 32000)) = false :=
          Bool.eq_false_iff.mpr hCasW
        simp only [hCasWF, Bool.false_eq_true, ↓reduceIte] at h15b
        have hFb :
            ((qConvX * sx == outW) = true ∧
              let flat := convT1DB3FlatRes baseName (nvConv + 1) cout qConvX sx (nvConv + 2)
              flat.1 = nv1 ∧ flat.2.1 = outVid ∧ [1, cout, outW] = outSh ∧
              convNds ++ [
                { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
                { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
              ] ++ flat.2.2 = nds) ∨
            ((qConvX * sx == outW) = false ∧
              let flat := convT1DB3FlatRes s!"{baseName}_ph_u" (nvConv + 1) cout qConvX sx (nvConv + 2)
              flat.1 + 1 = nv1 ∧ flat.1 = outVid ∧ [1, cout, outW] = outSh ∧
              convNds ++ [
                { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
                { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
              ] ++ flat.2.2 ++ [
                { name := baseName, op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1], inputs := #[flat.2.1], outputs := #[(flat.1, { shape := #[1, cout, outW], dtype := .fp16 })] }
              ] = nds) := by
          by_cases hEqW : (qConvX * sx == outW) = true
          · simp only [hEqW, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
            exact Or.inl ⟨hEqW, h15b⟩
          · have hEqWF := Bool.eq_false_iff.mpr hEqW
            simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
            exact Or.inr ⟨hEqWF, h15b⟩
        obtain ⟨yOut, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, hSliceCase, hYOutSh, hOutShEq,
            hLeOut, hOutLt, hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩ :=
          lowerConvTranspose1D_b3_fallback_tail (baseName := baseName)
            hCoutPos hSxPos.1 hPX.2.2.2.2.2.2.1 hOutWPos hPX.2.2.2.2.2.2.2.2.1
            hLeConv hNoLutConv hEvConvNds hEnvConv hPresConv hHiConv hYC4Sh hYC4NN hFb
        refine ⟨yOut, envOut,
          hCanon.trans (evalOnnxConvTranspose1D_of_a4_b3 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
            hGeomX hOutLim hPolyX hS12F hGrp1B hCExpLim hEvX4 hEvConvStage hEvPh hEvTr hEvFull hSliceCase),
          hOutShEq ▸ hYOutSh, hOutShEq ▸ rfl, hOutShEq ▸ hOutDims, hLeOut, hOutLt,
          hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩

private theorem onnxShapeToCoreShape_eq_self_of_len {sh : List Nat}
    (h : sh.length = 3 ∨ sh.length = 4) : onnxShapeToCoreShape sh = sh := by
  rcases h with h3 | h4
  · rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h3 <;> rfl
  · rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h4 <;> rfl

theorem lowerConvTranspose_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "ConvTranspose")
    (hStep : lowerConvTranspose st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConvTranspose at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨attrs, hAttrs, h2⟩ := except_bind_ok h1
  obtain ⟨⟨xVid, xShape⟩, hXAct, h3⟩ := except_bind_ok h2; dsimp only at h3
  cases hWLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with | none => simp [hWLu] at h3 | some wTv =>
  simp only [hWLu] at h3
  obtain ⟨bTv?, hBLu, h4⟩ := except_bind_ok h3
  obtain ⟨⟨nv1, outVid, outSh, outNds⟩, hDispatch, hRet⟩ := except_bind_ok h4; dsimp only at hRet
  cases hRet
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hXLu := lookupActivation_ok hXAct
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hWOnnx := hRel.lookupStaticFp16TensorVal_eq hWLu
  unfold dispatchConvTranspose at hDispatch
  by_cases hLen4 : (xShape.length == 4) = true
  · simp only [hLen4, ↓reduceIte] at hDispatch
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (onnxShapeToCoreShape_eq_self_of_len (Or.inr (by rw [hXSh]; exact beq_iff_eq.mp hLen4)))
    rw [hLiftX] at hXCore
    obtain ⟨yTv, envOut, hEv2D, hYSh, hOutLen4, hOutDims, hLe1, hOutLt, hNoLut, hEvNds, hEnvOut, hYNN, hPres, hHi⟩ :=
      lowerConvTranspose2D_sim hDispatch hXLt hXSh hXCore
    have hLiftY : liftOnnxToCoreTensorVal yTv = yTv :=
      liftOnnxToCoreTensorVal_eq_self yTv (onnxShapeToCoreShape_eq_self_of_len (Or.inr (by rw [hYSh, hOutLen4])))
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxConvTranspose
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hIO, hAttrs, hXOnnx, hWOnnx]
      unfold lookupConvTransposeBias at hBLu
      cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
      | none =>
        simp only [hBN, pure, Except.pure, Except.ok.injEq] at hBLu
        rw [← hBLu] at hEv2D
        simp only [hXSh, hLen4, ↓reduceIte, hEv2D]
      | some bn =>
        simp only [hBN] at hBLu
        cases hBS : lookupStaticFp16TensorVal? st bn with
        | none => simp [hBS] at hBLu
        | some b =>
          simp only [hBS, pure, Except.pure, Except.ok.injEq] at hBLu
          rw [← hBLu] at hEv2D
          simp only [hRel.lookupStaticFp16TensorVal_eq hBS, hXSh, hLen4, ↓reduceIte, hEv2D]
    refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
    · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYSh hOutDims
        (by rw [hLiftY]; exact hEnvOut) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
    · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN
  · have hLen4F := Bool.eq_false_iff.mpr hLen4
    simp only [hLen4F, Bool.false_eq_true, ↓reduceIte] at hDispatch
    by_cases hLen3 : (xShape.length == 3) = true
    · simp only [hLen3, ↓reduceIte] at hDispatch
      have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
        liftOnnxToCoreTensorVal_eq_self xOnnx (onnxShapeToCoreShape_eq_self_of_len (Or.inl (by rw [hXSh]; exact beq_iff_eq.mp hLen3)))
      rw [hLiftX] at hXCore
      obtain ⟨yTv, envOut, hEv1D, hYSh, hOutLen3, hOutDims, hLe1, hOutLt, hNoLut, hEvNds, hEnvOut, hYNN, hPres, hHi⟩ :=
        lowerConvTranspose1D_sim hDispatch hXLt hXSh hXCore
      have hLiftY : liftOnnxToCoreTensorVal yTv = yTv :=
        liftOnnxToCoreTensorVal_eq_self yTv (onnxShapeToCoreShape_eq_self_of_len (Or.inl (by rw [hYSh, hOutLen3])))
      have hEval : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } := by
        unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxConvTranspose
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hIO, hAttrs, hXOnnx, hWOnnx]
        unfold lookupConvTransposeBias at hBLu
        cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
        | none =>
          simp only [hBN, pure, Except.pure, Except.ok.injEq] at hBLu
          rw [← hBLu] at hEv1D
          simp only [hXSh, hLen4F, hLen3, Bool.false_eq_true, ↓reduceIte, hEv1D]
        | some bn =>
          simp only [hBN] at hBLu
          cases hBS : lookupStaticFp16TensorVal? st bn with
          | none => simp [hBS] at hBLu
          | some b =>
            simp only [hBS, pure, Except.pure, Except.ok.injEq] at hBLu
            rw [← hBLu] at hEv1D
            simp only [hRel.lookupStaticFp16TensorVal_eq hBS, hXSh, hLen4F, hLen3, Bool.false_eq_true, ↓reduceIte, hEv1D]
      refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYSh hOutDims
          (by rw [hLiftY]; exact hEnvOut) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
      · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN
    · simp only [Bool.eq_false_iff.mpr hLen3, Bool.false_eq_true, ↓reduceIte] at hDispatch; cases hDispatch

end Vane.Proofs.E2E
