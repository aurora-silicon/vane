module

import Vane.Proofs.E2E.SimDenseConvT2D.Validate2D
public import Vane.Frontend.Lower.ConvTranspose

public section

/-!\n# 2D ConvTranspose Canonicalization (`Vane.Proofs.E2E.SimDenseConvT2D.Canon`)\n-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

private theorem match_shape4D {α : Type} {xs ws : List Nat} {cin hin win cinW coutPerG kH kW : Nat}
    {f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → α} {g : List Nat → List Nat → α}
    (hx : xs = [1, cin, hin, win]) (hw : ws = [cinW, coutPerG, kH, kW]) :
    (match (generalizing := false) xs, ws with
     | [1, cin, hin, win], [cinW, coutPerG, kH, kW] => f cin hin win cinW coutPerG kH kW
     | x_1, x_2 => g x_1 x_2) = f cin hin win cinW coutPerG kH kW := by
  subst hx; subst hw; rfl

private theorem jp_ite_false {ε α : Type} {c : Bool} {e : ε} {k : Except ε α}
    (hc : c = false) :
    (have __do_jp := fun (_ : Unit) => k; if c = true then (throw e >>= __do_jp) else __do_jp ()) = k := by
  subst hc; rfl

private theorem bind_ok_eq {ε α β : Type} {m : Except ε α} {a : α} {k : α → Except ε β}
    (hm : m = .ok a) : (m >>= k) = k a := by
  rw [hm]; rfl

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
  unfold evalOnnxConvTranspose2D
  refine Eq.trans (match_shape4D hXSh hW4) ?_
  refine Eq.trans (jp_ite_false hPosB) ?_
  refine Eq.trans (jp_ite_false hLimB) ?_
  refine Eq.trans (jp_ite_false hCinW) ?_
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j () by
      rcases hKsK with hK | ⟨ks, khA, kwA, hK, hKL, hKB⟩
      · simp only [hK]
      · simp only [hK, hKL, hKB, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j () by
      rcases hDsK with hD | ⟨ds, hD, hDL⟩
      · simp only [hD]
      · simp only [hD, hDL]
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (jp_ite_false hCoutBB) ?_
  refine Eq.trans (jp_ite_false hGrpB) ?_
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j () by
      cases hB : bTv? with
      | none => rfl
      | some b => simp only [hBiasK b hB, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (sy, sx) by
      rcases hStrK with ⟨hS, rfl, rfl⟩ | ⟨st, s0, s1, hS, hSL, hSB, rfl, rfl⟩
      · simp only [hS, bind, Except.bind, pure, Except.pure]
      · simp only [hS, hSL, hSB, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (opY, opX) by
      rcases hOpK with ⟨hO, rfl, rfl⟩ | ⟨op, o0, o1, hO, hOL, hOB, rfl, rfl⟩
      · simp only [hO, bind, Except.bind, pure, Except.pure]
      · simp only [hO, hOL, hOB, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  conv => lhs; dsimp -zetaHave only
  apply Eq.symm
  refine Eq.trans (match_shape4D hXSh hW4) ?_
  refine Eq.trans (jp_ite_false hPosB) ?_
  refine Eq.trans (jp_ite_false hLimB) ?_
  refine Eq.trans (jp_ite_false hCinW) ?_
  conv => lhs; intro j; tactic => rename_i j; exact show _ = j () by rfl
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic => rename_i j; exact show _ = j () by rfl
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (jp_ite_false hCoutBB) ?_
  refine Eq.trans (jp_ite_false hGrpB) ?_
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j () by
      cases hB : bTv? with
      | none => rfl
      | some b => simp only [hBiasK b hB, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (sy, sx) by
      simp only [hStrOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (opY, opX) by
      simp only [hOpOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]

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
  unfold evalOnnxConvTranspose2D
  refine Eq.trans (match_shape4D hXSh hW4) ?_
  refine Eq.trans (jp_ite_false hPosB) ?_
  refine Eq.trans (jp_ite_false hLimB) ?_
  refine Eq.trans (jp_ite_false hCinW) ?_
  conv => lhs; intro j; tactic => rename_i j; exact show _ = j () by rfl
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic => rename_i j; exact show _ = j () by rfl
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (jp_ite_false hCoutBB) ?_
  refine Eq.trans (jp_ite_false hGrpB) ?_
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j () by
      cases hB : bTv? with
      | none => rfl
      | some b => simp only [hBiasK b hB, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (sy, sx) by
      simp only [hStrOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (opY, opX) by
      simp only [hOpOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (padY?, padX?) by
      rcases hPadK with ⟨hP, rfl, rfl⟩ | ⟨ps, pt, pl, pb, pr, hP, hPL, hPB, hPY', hPX'⟩
      · simp only [hP, bind, Except.bind, pure, Except.pure]
      · simp only [hP, hPL, hPB, hPY', hPX', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j (osY?, osX?) by
      rcases hOsK with ⟨hO, rfl, rfl⟩ | ⟨os, oh, ow, hO, hOL, hOB, hOY', hOX'⟩
      · simp only [hO, bind, Except.bind, pure, Except.pure]
      · simp only [hO, hOL, hOB, hOY', hOX', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (bind_ok_eq hGeomY) ?_
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (bind_ok_eq hGeomX) ?_
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (jp_ite_false hOutLimB) ?_
  refine Eq.trans (bind_ok_eq hPolyY) ?_
  conv => lhs; dsimp -zetaHave only
  refine Eq.trans (bind_ok_eq hPolyX) ?_
  conv => lhs; dsimp -zetaHave only
  dsimp only
  rw [hEvPC]
  exact hT


end Vane.Proofs.E2E

