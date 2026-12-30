module
public import Vane.Frontend.Lower.ConvTranspose
import Vane.Proofs.E2E.SimDenseConvT2D


public section

/-!
# Extended ONNX 1D ConvTranspose Canonicalization Aux (`Vane.Proofs.E2E.SimDenseConvT1DCanonAux`)
Canonicalization lemma for `evalOnnxConvTranspose1D` (`evalOnnxConvTranspose1D_canon_4`).

The base lowering stages live in `SimDenseConvT1DBase` and the top-level simulation
(`lowerConvTranspose1D_sim`, `lowerConvTranspose_sim`) in `SimDenseConvT1DSim`.
-/


namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

private theorem match_shape3D {α : Type} {xs ws : List Nat} {cin win cinW coutPerG kW : Nat}
    {f : Nat → Nat → Nat → Nat → Nat → α} {g : List Nat → List Nat → α}
    (hx : xs = [1, cin, win]) (hw : ws = [cinW, coutPerG, kW]) :
    (match (generalizing := false) xs, ws with
     | [1, cin, win], [cinW, coutPerG, kW] => f cin win cinW coutPerG kW
     | x_1, x_2 => g x_1 x_2) = f cin win cinW coutPerG kW := by
  subst hx; subst hw; rfl

private theorem jp_ite_false {ε α : Type} {c : Bool} {e : ε} {k : Except ε α}
    (hc : c = false) :
    (have __do_jp := fun (_ : Unit) => k; if c = true then (throw e >>= __do_jp) else __do_jp ()) = k := by
  subst hc; rfl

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
  unfold evalOnnxConvTranspose1D
  refine Eq.trans (match_shape3D hXSh hW3) ?_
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
    exact show _ = j sx by
      simp only [hStrOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j opX by
      rcases hOpK with ⟨hO, rfl⟩ | ⟨op, o0, hO, hOL, hOB, rfl⟩
      · simp only [hO, bind, Except.bind, pure, Except.pure]
      · have hOBF : (o0 < 0) = False := eq_false hOB
        simp only [hO, hOL, hOBF, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  conv => lhs; dsimp -zetaHave only
  apply Eq.symm
  refine Eq.trans (match_shape3D hXSh hW3) ?_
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
    exact show _ = j sx by
      simp only [hStrOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  conv => lhs; dsimp -zetaHave only
  conv => lhs; intro j; tactic =>
    rename_i j
    exact show _ = j opX by
      simp only [hOpF, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]

end Vane.Proofs.E2E
