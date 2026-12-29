module
public import Vane.Frontend.Lower
import Vane.Proofs.E2E.SimDenseConvT2D


public section

/-!
# Extended ONNX 1D ConvTranspose Canonicalization, B1–B3 (`Vane.Proofs.E2E.SimDenseConvT1DCanon`)
Canonicalization lemmas for `evalOnnxConvTranspose1D` (`evalOnnxConvTranspose1D_of_a4_b1`,
`evalOnnxConvTranspose1D_of_a4_b2`, `evalOnnxConvTranspose1D_of_a4_b3`).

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

theorem evalOnnxConvTranspose1D_of_a4_b1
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

theorem evalOnnxConvTranspose1D_of_a4_b2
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

theorem evalOnnxConvTranspose1D_of_a4_b3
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

end Vane.Proofs.E2E
