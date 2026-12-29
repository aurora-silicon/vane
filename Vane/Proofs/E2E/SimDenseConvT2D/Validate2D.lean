module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Frontend.Lower

public section

/-!\n# 2D ConvTranspose Attribute Validation (`Vane.Proofs.E2E.SimDenseConvT2D.Validate2D`)\n-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem except_ite_error_bool {ε α : Type} {c : Bool} {msg : ε} {k : Except ε α} {v : α}
    (h : (if c = true then Except.error msg else k) = .ok v) : c = false ∧ k = .ok v := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

theorem except_ite_error_prop {ε α : Type} {p : Prop} [Decidable p] {msg : ε} {k : Except ε α} {v : α}
    (h : (if p then Except.error msg else k) = .ok v) : ¬p ∧ k = .ok v := by
  by_cases hp : p
  · simp [hp] at h
  · exact ⟨hp, by simpa [hp] using h⟩

theorem validateConvTranspose2DAttrs_ok
    {attrs : OnnxConvTransposeAttrs} {cin cout kH kW groups sy sx opY opX : Nat}
    {bTv? : Option (TensorVal UInt16)}
    {padY? padX? : Option (Nat × Nat)} {osY? osX? : Option Nat}
    (hVal : validateConvTranspose2DAttrs attrs cin cout kH kW groups bTv? =
      .ok (sy, sx, opY, opX, padY?, padX?, osY?, osX?)) :
    (0 < cout ∧ cout ≤ 65535) ∧
    (groups = 1 ∨ (groups = cin ∧ cout = cin)) ∧
    ((sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2)) ∧
    (attrs.kernelShape? = none ∨ ∃ ks khA kwA, attrs.kernelShape? = some ks ∧
      ks.toList = [khA, kwA] ∧ (khA != (kH : Int) || kwA != (kW : Int)) = false) ∧
    (attrs.dilations? = none ∨ ∃ ds, attrs.dilations? = some ds ∧ ds.toList = [1, 1]) ∧
    (∀ b, bTv? = some b → (b.shape != [cout]) = false) ∧
    ((attrs.strides? = none ∧ sy = 1 ∧ sx = 1) ∨
      ∃ st s0 s1, attrs.strides? = some st ∧ st.toList = [s0, s1] ∧
        (s0 != 1 && s0 != 2 || s1 != 1 && s1 != 2) = false ∧ s0.toNat = sy ∧ s1.toNat = sx) ∧
    ((attrs.outputPadding? = none ∧ opY = 0 ∧ opX = 0) ∨
      ∃ op o0 o1, attrs.outputPadding? = some op ∧ op.toList = [o0, o1] ∧
        (decide (o0 < 0) || decide (o1 < 0)) = false ∧ o0.toNat = opY ∧ o1.toNat = opX) ∧
    ((attrs.pads? = none ∧ padY? = none ∧ padX? = none) ∨
      ∃ ps pt pl pb pr, attrs.pads? = some ps ∧ ps.toList = [pt, pl, pb, pr] ∧
        (decide (pt < 0) || decide (pl < 0) || decide (pb < 0) || decide (pr < 0)) = false ∧
        some (pt.toNat, pb.toNat) = padY? ∧ some (pl.toNat, pr.toNat) = padX?) ∧
    ((attrs.outputShape? = none ∧ osY? = none ∧ osX? = none) ∨
      ∃ os oh ow, attrs.outputShape? = some os ∧ os.toList = [oh, ow] ∧
        (decide (oh ≤ 0) || decide (ow ≤ 0)) = false ∧
        some oh.toNat = osY? ∧ some ow.toNat = osX?) := by
  unfold validateConvTranspose2DAttrs at hVal
  obtain ⟨⟨⟩, hKs, h1⟩ := except_bind_ok hVal
  obtain ⟨⟨⟩, hDs, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, hCout, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hGrp, h4⟩ := except_bind_ok h3
  obtain ⟨⟨⟩, hBias, h5⟩ := except_bind_ok h4
  obtain ⟨⟨sy', sx'⟩, hStr, h6⟩ := except_bind_ok h5; dsimp only at h6
  obtain ⟨⟨opY', opX'⟩, hOp, h7⟩ := except_bind_ok h6; dsimp only at h7
  obtain ⟨⟨padY'?, padX'?⟩, hPad, h8⟩ := except_bind_ok h7; dsimp only at h8
  obtain ⟨⟨osY'?, osX'?⟩, hOs, h9⟩ := except_bind_ok h8; dsimp only at h9
  cases h9
  obtain ⟨hCoutB, _⟩ := except_ite_error_bool hCout
  obtain ⟨hGrpB, _⟩ := except_ite_error_bool hGrp
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hCoutB
  have hGrpCases : groups = 1 ∨ (groups = cin ∧ cout = cin) := by
    simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hGrpB; exact hGrpB
  have hSySx : (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) := by
    cases hS : attrs.strides? with
    | none => simp [hS] at hStr; obtain ⟨rfl, rfl⟩ := hStr; exact ⟨Or.inl rfl, Or.inl rfl⟩
    | some arr =>
      simp only [hS] at hStr
      split at hStr
      · rename_i s0 s1; obtain ⟨hB, hP⟩ := except_ite_error_bool hStr; cases hP
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hB
        exact ⟨by rcases hB.1 with h | h <;> simp [h], by rcases hB.2 with h | h <;> simp [h]⟩
      · cases hStr
  refine ⟨⟨by omega, by omega⟩, hGrpCases, hSySx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hK : attrs.kernelShape? with
    | none => exact Or.inl rfl
    | some ks =>
      simp only [hK] at hKs
      rcases hL : ks.toList with _ | ⟨khA, _ | ⟨kwA, _ | _⟩⟩ <;> simp only [hL] at hKs
      all_goals try cases hKs
      obtain ⟨hB, _⟩ := except_ite_error_bool hKs
      exact Or.inr ⟨ks, khA, kwA, rfl, hL, hB⟩
  · cases hD : attrs.dilations? with
    | none => exact Or.inl rfl
    | some ds =>
      simp only [hD] at hDs
      rcases hL : ds.toList with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp only [hL] at hDs
      all_goals try cases hDs
      by_cases h11 : d0 = 1 ∧ d1 = 1
      · obtain ⟨rfl, rfl⟩ := h11; exact Or.inr ⟨ds, rfl, hL⟩
      · exfalso; split at hDs <;> simp_all
  · intro b hb; rw [hb] at hBias; exact (except_ite_error_bool hBias).1
  · cases hS : attrs.strides? with
    | none => simp [hS] at hStr; obtain ⟨rfl, rfl⟩ := hStr; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some st =>
      simp only [hS] at hStr
      rcases hL : st.toList with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩ <;> simp only [hL] at hStr
      all_goals try cases hStr
      obtain ⟨hB, hP⟩ := except_ite_error_bool hStr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hP
      exact Or.inr ⟨st, s0, s1, rfl, hL, hB, hP.1, hP.2⟩
  · cases hO : attrs.outputPadding? with
    | none => simp [hO] at hOp; obtain ⟨rfl, rfl⟩ := hOp; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some op =>
      simp only [hO] at hOp
      rcases hL : op.toList with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> simp only [hL] at hOp
      all_goals try cases hOp
      obtain ⟨hB, hP⟩ := except_ite_error_bool hOp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hP
      exact Or.inr ⟨op, o0, o1, rfl, hL, hB, hP.1, hP.2⟩
  · cases hP : attrs.pads? with
    | none => simp [hP] at hPad; obtain ⟨rfl, rfl⟩ := hPad; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some ps =>
      simp only [hP] at hPad
      rcases hL : ps.toList with _ | ⟨pt, _ | ⟨pl, _ | ⟨pb, _ | ⟨pr, _ | _⟩⟩⟩⟩ <;> simp only [hL] at hPad
      all_goals try cases hPad
      obtain ⟨hB, hP'⟩ := except_ite_error_bool hPad
      simp only [Except.ok.injEq, Prod.mk.injEq] at hP'
      exact Or.inr ⟨ps, pt, pl, pb, pr, rfl, hL, hB, hP'.1, hP'.2⟩
  · cases hO : attrs.outputShape? with
    | none => simp [hO] at hOs; obtain ⟨rfl, rfl⟩ := hOs; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some os =>
      simp only [hO] at hOs
      rcases hL : os.toList with _ | ⟨oh, _ | ⟨ow, _ | _⟩⟩ <;> simp only [hL] at hOs
      all_goals try cases hOs
      obtain ⟨hB, hP'⟩ := except_ite_error_bool hOs
      simp only [Except.ok.injEq, Prod.mk.injEq] at hP'
      exact Or.inr ⟨os, oh, ow, rfl, hL, hB, hP'.1, hP'.2⟩


end Vane.Proofs.E2E

