module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseResize
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX 2D ConvTranspose Simulation (`Vane.Proofs.E2E.SimDenseConvT2D`)

Shared `ConvTranspose` geometry/attribute invariants and 0-ULP simulation for 2D
`ConvTranspose` (`[1, C, H, W]`, stride `sy, sx ∈ {1, 2}`).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem resolveOnnxConvTransposeAxisGeom_pos
    {axisLabel autoPad : String} {inDim k s outPad outDim pB pE : Nat}
    {padPair? : Option (Nat × Nat)} {outShape? : Option Nat}
    (hRes : resolveOnnxConvTransposeAxisGeom axisLabel autoPad inDim k s outPad padPair? outShape? =
      .ok (outDim, pB, pE)) :
    0 < outDim := by
  unfold resolveOnnxConvTransposeAxisGeom at hRes
  obtain ⟨hPos, h1⟩ := except_ite_throw_any hRes
  obtain ⟨hOp, h2⟩ := except_ite_prop_throw_any h1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPos
  have hinPos : 0 < inDim := by omega
  have hkPos : 0 < k := by omega
  have hsPos : 0 < s := by omega
  cases outShape? with
  | some oDim =>
    obtain ⟨_, h2a⟩ := except_ite_throw_any h2
    obtain ⟨hO, h2b⟩ := except_ite_throw_any h2a
    obtain ⟨_, h2c⟩ := except_ite_throw_any h2b
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hO
    by_cases hSU : (autoPad == "SAME_UPPER") = true
    · simp only [hSU, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2c; omega
    · simp only [Bool.eq_false_iff.mpr hSU, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2c; omega
  | none =>
    by_cases hNS : (autoPad == "NOTSET") = true
    · simp only [hNS, ↓reduceIte] at h2
      obtain ⟨hSpan, h2a⟩ := except_ite_prop_throw_any h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2a; omega
    · simp only [Bool.eq_false_iff.mpr hNS, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hPS : padPair?.isSome = true
      · simp only [hPS, ↓reduceIte] at h2; cases h2
      · simp only [Bool.eq_false_iff.mpr hPS, Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hVal : (autoPad == "VALID") = true
        · simp only [hVal, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2; omega
        · simp only [Bool.eq_false_iff.mpr hVal, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨_, h2a⟩ := except_ite_prop_throw_any h2
          by_cases hSU : (autoPad == "SAME_UPPER") = true
          · simp only [hSU, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2a
            obtain ⟨rfl, _, _⟩ := h2a; exact Nat.mul_pos hinPos hsPos
          · simp only [Bool.eq_false_iff.mpr hSU, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2a
            obtain ⟨rfl, _, _⟩ := h2a; exact Nat.mul_pos hinPos hsPos

theorem resolveConvTransposePolyphaseAxis_props
    {axisLabel : String} {inDim k s padBegin outDim maxK kF pB pE qConv : Nat}
    (hs : 0 < s) (hout : 0 < outDim)
    (hRes : resolveConvTransposePolyphaseAxis axisLabel inDim k s padBegin outDim maxK =
      .ok (kF, pB, pE, qConv)) :
    1 ≤ kF ∧ kF ≤ maxK ∧
    pB < kF ∧ pE < kF ∧ inDim + pB + pE ≥ kF ∧
    qConv = inDim + pB + pE - kF + 1 ∧
    0 < qConv ∧ qConv * s ≤ 65535 ∧ outDim ≤ qConv * s ∧
    !(kF == 2 && pB == 0 && decide ((qConv - 1) + 2 > inDim)) = true := by
  unfold resolveConvTransposePolyphaseAxis at hRes
  dsimp only at hRes
  obtain ⟨hK, h1⟩ := except_ite_throw_any hRes
  obtain ⟨hP, h2⟩ := except_ite_throw_any h1
  obtain ⟨hQ, h3⟩ := except_ite_throw_any h2
  cases h3
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hK hP hQ
  let qOut := (outDim + s - 1) / s
  let pB0 : Nat := if ceilDivIntNat ((padBegin : Int) - ((k - 1 : Nat) : Int)) s < 0
    then (-ceilDivIntNat ((padBegin : Int) - ((k - 1 : Nat) : Int)) s).toNat else 0
  let kF0 : Nat := pB0 + (padBegin + s - 1) / s + 1
  have hqOutPos : 1 ≤ qOut := by
    have : s ≤ outDim + s - 1 := by omega
    exact Nat.le_div_iff_mul_le hs |>.mpr (by omega)
  have hOutLeQOut : outDim ≤ qOut * s := by
    have hMod : qOut * s + (outDim + s - 1) % s = outDim + s - 1 := by
      dsimp only [qOut]; rw [Nat.mul_comm]; exact Nat.div_add_mod (outDim + s - 1) s
    have hModLt := Nat.mod_lt (outDim + s - 1) hs
    omega
  have hQGeQOut : qOut ≤ inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 +
      (if ((((qOut + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 - 1 : Nat) : Int) -
          ((inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 : Nat) : Int)) < 0)
        then 0
        else ((((qOut + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 - 1 : Nat) : Int) -
          ((inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 : Nat) : Int))).toNat) -
      (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 + 1 := by
    by_cases hOv : (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true
    · simp only [hOv, ↓reduceIte]; split <;> omega
    · simp only [Bool.eq_false_iff.mpr hOv, Bool.false_eq_true, ↓reduceIte]; split <;> omega
  have hOutLeQConv : outDim ≤ (inDim + _ + _ - _ + 1) * s :=
    Nat.le_trans hOutLeQOut (Nat.mul_le_mul_right s hQGeQOut)
  have hNoOverhang : !( (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 == 2 &&
      (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 == 0 &&
      decide ((inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 +
        (if ((((qOut + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 - 1 : Nat) : Int) -
            ((inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 : Nat) : Int)) < 0)
          then 0
          else ((((qOut + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 - 1 : Nat) : Int) -
            ((inDim + (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).1 : Nat) : Int))).toNat) -
        (if (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true then (1, 3) else (pB0, kF0)).2 + 1 - 1) + 2 > inDim)) = true := by
    by_cases hOv : (kF0 == 2 && pB0 == 0 && decide (qOut - 1 + 2 > inDim)) = true
    · simp [hOv]
    · simp only [Bool.eq_false_iff.mpr hOv, Bool.false_eq_true, ↓reduceIte]
      by_cases h20 : (kF0 == 2 && pB0 == 0) = true
      · have hK2 : kF0 = 2 := by simp only [Bool.and_eq_true, beq_iff_eq] at h20; exact h20.1
        have hB0 : pB0 = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h20; exact h20.2
        have hLeIn : qOut - 1 + 2 ≤ inDim := by
          by_cases hGt : qOut - 1 + 2 > inDim
          · exfalso; apply hOv; simp [hK2, hB0, hGt]
          · omega
        simp [hK2, hB0]
        split <;> omega
      · simp only [Bool.eq_false_iff.mpr h20, Bool.false_and]; decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, rfl, by omega, by omega, hOutLeQConv, hNoOverhang⟩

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

theorem validateConvTranspose1DAttrs_ok
    {attrs : OnnxConvTransposeAttrs} {cin cout kW groups sx opX : Nat}
    {bTv? : Option (TensorVal UInt16)}
    {padX? : Option (Nat × Nat)} {osX? : Option Nat}
    (hVal : validateConvTranspose1DAttrs attrs cin cout kW groups bTv? =
      .ok (sx, opX, padX?, osX?)) :
    (0 < cout ∧ cout ≤ 65535) ∧
    (groups = 1 ∨ (groups = cin ∧ cout = cin)) ∧
    (0 < sx ∧ sx ≤ 128) ∧
    (attrs.kernelShape? = none ∨ ∃ ks kwA, attrs.kernelShape? = some ks ∧
      ks.toList = [kwA] ∧ (kwA != (kW : Int)) = false) ∧
    (attrs.dilations? = none ∨ ∃ ds, attrs.dilations? = some ds ∧ ds.toList = [1]) ∧
    (∀ b, bTv? = some b → (b.shape != [cout]) = false) ∧
    ((attrs.strides? = none ∧ sx = 1) ∨
      ∃ st s0, attrs.strides? = some st ∧ st.toList = [s0] ∧
        (decide (s0 ≤ 0) || decide (s0 > 128)) = false ∧ s0.toNat = sx) ∧
    ((attrs.outputPadding? = none ∧ opX = 0) ∨
      ∃ op o0, attrs.outputPadding? = some op ∧ op.toList = [o0] ∧ ¬(o0 < 0) ∧ o0.toNat = opX) ∧
    ((attrs.pads? = none ∧ padX? = none) ∨
      ∃ ps pl pr, attrs.pads? = some ps ∧ ps.toList = [pl, pr] ∧
        (decide (pl < 0) || decide (pr < 0)) = false ∧ some (pl.toNat, pr.toNat) = padX?) ∧
    ((attrs.outputShape? = none ∧ osX? = none) ∨
      ∃ os ow, attrs.outputShape? = some os ∧ os.toList = [ow] ∧ ¬(ow ≤ 0) ∧ some ow.toNat = osX?) := by
  unfold validateConvTranspose1DAttrs at hVal
  obtain ⟨⟨⟩, hKs, h1⟩ := except_bind_ok hVal
  obtain ⟨⟨⟩, hDs, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, hCout, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hGrp, h4⟩ := except_bind_ok h3
  obtain ⟨⟨⟩, hBias, h5⟩ := except_bind_ok h4
  obtain ⟨sx', hStr, h6⟩ := except_bind_ok h5
  obtain ⟨opX', hOp, h7⟩ := except_bind_ok h6
  obtain ⟨padX'?, hPad, h8⟩ := except_bind_ok h7
  obtain ⟨osX'?, hOs, h9⟩ := except_bind_ok h8
  cases h9
  obtain ⟨hCoutB, _⟩ := except_ite_error_bool hCout
  obtain ⟨hGrpB, _⟩ := except_ite_error_bool hGrp
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hCoutB
  have hGrpCases : groups = 1 ∨ (groups = cin ∧ cout = cin) := by
    simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hGrpB; exact hGrpB
  have hSxPos : 0 < sx ∧ sx ≤ 128 := by
    cases hS : attrs.strides? with
    | none => simp [hS] at hStr; subst hStr; omega
    | some arr =>
      simp only [hS] at hStr
      split at hStr
      · obtain ⟨hB, hP⟩ := except_ite_error_bool hStr; cases hP
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hB; omega
      · cases hStr
  refine ⟨⟨by omega, by omega⟩, hGrpCases, hSxPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hK : attrs.kernelShape? with
    | none => exact Or.inl rfl
    | some ks =>
      simp only [hK] at hKs
      rcases hL : ks.toList with _ | ⟨kwA, _ | _⟩ <;> simp only [hL] at hKs
      all_goals try cases hKs
      obtain ⟨hB, _⟩ := except_ite_error_bool hKs
      exact Or.inr ⟨ks, kwA, rfl, hL, hB⟩
  · cases hD : attrs.dilations? with
    | none => exact Or.inl rfl
    | some ds =>
      simp only [hD] at hDs
      rcases hL : ds.toList with _ | ⟨d0, _ | _⟩ <;> simp only [hL] at hDs
      all_goals try cases hDs
      by_cases h1 : d0 = 1
      · subst h1; exact Or.inr ⟨ds, rfl, hL⟩
      · exfalso; split at hDs <;> simp_all
  · intro b hb; rw [hb] at hBias; exact (except_ite_error_bool hBias).1
  · cases hS : attrs.strides? with
    | none => simp [hS] at hStr; subst hStr; exact Or.inl ⟨rfl, rfl⟩
    | some st =>
      simp only [hS] at hStr
      rcases hL : st.toList with _ | ⟨s0, _ | _⟩ <;> simp only [hL] at hStr
      all_goals try cases hStr
      obtain ⟨hB, hP⟩ := except_ite_error_bool hStr
      simp only [Except.ok.injEq] at hP
      exact Or.inr ⟨st, s0, rfl, hL, hB, hP⟩
  · cases hO : attrs.outputPadding? with
    | none => simp [hO] at hOp; subst hOp; exact Or.inl ⟨rfl, rfl⟩
    | some op =>
      simp only [hO] at hOp
      rcases hL : op.toList with _ | ⟨o0, _ | _⟩ <;> simp only [hL] at hOp
      all_goals try cases hOp
      obtain ⟨hB, hP⟩ := except_ite_error_prop hOp
      simp only [Except.ok.injEq] at hP
      exact Or.inr ⟨op, o0, rfl, hL, hB, hP⟩
  · cases hP : attrs.pads? with
    | none => simp [hP] at hPad; subst hPad; exact Or.inl ⟨rfl, rfl⟩
    | some ps =>
      simp only [hP] at hPad
      rcases hL : ps.toList with _ | ⟨pl, _ | ⟨pr, _ | _⟩⟩ <;> simp only [hL] at hPad
      all_goals try cases hPad
      obtain ⟨hB, hP'⟩ := except_ite_error_bool hPad
      simp only [Except.ok.injEq] at hP'
      exact Or.inr ⟨ps, pl, pr, rfl, hL, hB, hP'⟩
  · cases hO : attrs.outputShape? with
    | none => simp [hO] at hOs; subst hOs; exact Or.inl ⟨rfl, rfl⟩
    | some os =>
      simp only [hO] at hOs
      rcases hL : os.toList with _ | ⟨ow, _ | _⟩ <;> simp only [hL] at hOs
      all_goals try cases hOs
      obtain ⟨hB, hP'⟩ := except_ite_error_prop hOs
      simp only [Except.ok.injEq] at hP'
      exact Or.inr ⟨os, ow, rfl, hL, hB, hP'⟩

private theorem evalOnnxConvTranspose2D_canon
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

private theorem evalOnnxConvTranspose2D_of_a4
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

theorem lowerConvTranspose2D_sim
    {baseName : String} {attrs : OnnxConvTransposeAttrs}
    {xVid nextVid nv1 outVid : Nat} {xShape outSh : List Nat}
    {nds : List (IRNode CoreOp)} {envCur : Env CoreQuantScalar}
    {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hStep : lowerConvTranspose2D baseName attrs xVid xShape wTv bTv? nextVid = .ok (nv1, outVid, outSh, nds))
    (hXLt : xVid < nextVid)
    (hXSh : x.shape = xShape)
    (hXEnv : envCur xVid = some (liftFp16Tensor x)) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalOnnxConvTranspose2D attrs x wTv bTv? = .ok y ∧
      y.shape = outSh ∧
      outSh.length = 4 ∧
      (onnxShapeToDims? outSh).isSome = true ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      (∀ idx, isF16NaN (y.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold lowerConvTranspose2D at hStep
  have ⟨cin, hin, win, cinW, coutPerG, kH, kW, hX4, hW4⟩ :
      ∃ cin hin win cinW coutPerG kH kW, xShape = [1, cin, hin, win] ∧ wTv.shape = [cinW, coutPerG, kH, kW] := by
    split at hStep
    · exact ⟨_, _, _, _, _, _, _, rfl, ‹_›⟩
    · simp only [throw, throwThe, MonadExceptOf.throw] at hStep; cases hStep
  simp only [hX4, hW4] at hStep
  · obtain ⟨hPos, h1⟩ := except_ite_throw_any hStep
    obtain ⟨hLim, h2⟩ := except_ite_throw_any h1
    obtain ⟨hCinW, h3⟩ := except_ite_throw_any h2
    obtain ⟨⟨sy, sx, opY, opX, padY?, padX?, osY?, osX?⟩, hVal, h12⟩ := except_bind_ok h3; dsimp only at h12
    obtain ⟨⟨outH, pT_orig, pB_orig⟩, hGeomY, h13⟩ := except_bind_ok h12; dsimp only at h13
    obtain ⟨⟨outW, pL_orig, pR_orig⟩, hGeomX, h14⟩ := except_bind_ok h13; dsimp only at h14
    obtain ⟨hOutLim, h15⟩ := except_ite_throw_any h14
    obtain ⟨⟨kFy, pTF, pBF, qConvY⟩, hPolyY, h16⟩ := except_bind_ok h15; dsimp only at h16
    obtain ⟨⟨kFx0, pLF0, pRF0, qConvX⟩, hPolyX, h17⟩ := except_bind_ok h16; dsimp only at h17
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hPos hLim hOutLim
    have hCinEq : cinW = cin := by simpa [bne_eq_false_iff_eq] using hCinW
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    have hCoutPos : 0 < cout := (validateConvTranspose2DAttrs_ok hVal).1.1
    have hCoutLe : cout ≤ 65535 := (validateConvTranspose2DAttrs_ok hVal).1.2
    have hGrpCases0 : attrs.group?.getD 1 = 1 ∨ (attrs.group?.getD 1 = cin ∧ coutPerG * attrs.group?.getD 1 = cin) :=
      (validateConvTranspose2DAttrs_ok hVal).2.1
    have hGrpCases : groups = 1 ∨ (groups = cin ∧ cout = cin) := hGrpCases0
    have hSySx : (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) := (validateConvTranspose2DAttrs_ok hVal).2.2.1
    have hOutHPos := resolveOnnxConvTransposeAxisGeom_pos hGeomY
    have hOutWPos := resolveOnnxConvTransposeAxisGeom_pos hGeomX
    have hPY := resolveConvTransposePolyphaseAxis_props (by omega : 0 < sy) hOutHPos hPolyY
    have hPX := resolveConvTransposePolyphaseAxis_props (by omega : 0 < sx) hOutWPos hPolyX
    let isDw := groups == cin && cout == cin && cin > 1
    let kTuple := if isDw && kFy == 1 && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
    let kFx := kTuple.1
    let pLF := kTuple.2.1
    let pRF := kTuple.2.2
    let cinWPhase := if isDw then 1 else cin
    let wPhase := mkConvTranspose2DPhaseWeight cout cinWPhase kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF isDw wTv
    let bPhase? := bTv?.map (expandConvTransposeBias cout (sy * sx))
    let phaseH := qConvY * sy
    let phaseW := qConvX * sx
    have hPhasePos : 0 < phaseH ∧ 0 < phaseW := ⟨Nat.mul_pos hPY.2.2.2.2.2.2.1 (by omega), Nat.mul_pos hPX.2.2.2.2.2.2.1 (by omega)⟩
    have hWPos : wPhase.shape.all (· > 0) = true := by
      dsimp [wPhase, mkConvTranspose2DPhaseWeight]
      have h1 : 0 < cout * sy * sx := Nat.mul_pos (Nat.mul_pos hCoutPos (by omega)) (by omega)
      have h2 : 0 < cinWPhase := by dsimp [cinWPhase]; split <;> omega
      have h3 : 0 < kFx := by dsimp [kFx, kTuple]; split <;> omega
      simp [h1, h2, h3]; omega
    have hBPos : ∀ b, bPhase? = some b → b.shape.all (· > 0) = true := by
      intro b hb; dsimp only [bPhase?] at hb; cases bTv? with
      | none => cases hb
      | some b0 =>
        simp only [Option.map_some, Option.some.injEq] at hb; subst hb
        dsimp [expandConvTransposeBias]
        have : 0 < cout * (sy * sx) := Nat.mul_pos hCoutPos (Nat.mul_pos (by omega) (by omega))
        simp [this]
    have hInD : logicalToDims? x.shape = some { c := cin, h := hin, w := win } := by
      rw [hXSh, hX4]; unfold logicalToDims?; simp; omega
    have hOutD : logicalToDims? [1, cout, phaseH, phaseW] = some { c := cout, h := phaseH, w := phaseW } := by
      unfold logicalToDims?; simp [hPhasePos.1, hPhasePos.2, hCoutPos]
    have hPair : phaseConvShapePairOk x.shape [1, cout, phaseH, phaseW] kFy 1 #[pTF, pLF, pBF, pRF] sy = true := by
      rw [hXSh, hX4]; rfl
    have hGeomPC : checkCorePhaseConvGeom? { c := cin, h := hin, w := win } { c := cout, h := phaseH, w := phaseW }
        kFy kFx 1 1 #[pTF, pLF, pBF, pRF] groups sx sy = some (pTF, pLF, isDw) := by
      unfold checkCorePhaseConvGeom?
      have hPads : (#[pTF, pLF, pBF, pRF] : Array Nat).toList = [pTF, pLF, pBF, pRF] := rfl
      rw [hPads]; dsimp only
      have hIsDwEq : (!(kFy == 1 && kFx == 1 && 1 == 1 && 1 == 1) && groups == cin && cout == cin && cin > 1) = isDw := by
        by_cases hd : isDw = true
        · have h11 : (kFy == 1 && kFx == 1) = false := by
            dsimp [kFx, kTuple]; by_cases h11' : (kFy == 1 && kFx0 == 1) = true
            · simp [hd, h11']
            · have h11F := Bool.eq_false_iff.mpr h11'
              simp [hd, h11F]
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = true := hd
          rw [hd]; simp only [Bool.and_assoc] at hd' ⊢
          simp [h11, hd']
        · have hdF := Bool.eq_false_iff.mpr hd
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = false := hdF
          rw [hdF]; simp only [Bool.and_assoc] at hd' ⊢
          simp [hd']
      have hGrpOk2 : (if (kFy == 1 && kFx == 1 && 1 == 1 && 1 == 1) = true then
          groups == 1 && pTF == 0 && pLF == 0 && pBF == 0 && pRF == 0
          else groups == 1 || groups == cin && cout == cin) = true := by
        by_cases h11 : (kFy == 1 && kFx == 1 && 1 == 1 && 1 == 1) = true
        · simp only [h11, ↓reduceIte]
          have hY1 : kFy = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at h11; exact h11.1.1.1
          have hX1 : kFx = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at h11; exact h11.1.1.2
          have hNotDw : isDw = false := by
            cases hD : isDw with
            | false => rfl
            | true =>
              dsimp [kFx, kTuple] at hX1
              by_cases hX0 : kFx0 = 1
              · simp [hD, hY1, hX0] at hX1
              · simp [hD, hY1, beq_false_of_ne hX0] at hX1; omega
          have hG1 : groups = 1 := by
            rcases hGrpCases with h | ⟨h1, h2⟩
            · exact h
            · by_cases hc1 : cin = 1
              · omega
              · have : isDw = true := by dsimp [isDw]; rw [h1, h2]; simp; omega
                rw [this] at hNotDw; cases hNotDw
          have hX01 : kFx0 = 1 := by dsimp [kFx, kTuple] at hX1; simp [hNotDw] at hX1; exact hX1
          have hpLF0 : pLF = 0 := by dsimp [pLF, kTuple]; simp [hNotDw]; omega
          have hpRF0 : pRF = 0 := by dsimp [pRF, kTuple]; simp [hNotDw]; omega
          simp [hG1, hpLF0, hpRF0]; omega
        · simp only [Bool.eq_false_iff.mpr h11, Bool.false_eq_true, ↓reduceIte]
          rcases hGrpCases with h | ⟨h1, h2⟩
          · simp [h]
          · simp [h1, h2]
      have hXAdj : 1 ≤ kFx ∧ kFx ≤ 8 ∧ pLF < kFx ∧ pRF < kFx ∧ win + pLF + pRF ≥ kFx ∧
          (win + pLF + pRF - kFx) / 1 + 1 = qConvX ∧
          (kFx == 2 && pLF == 0 && decide ((qConvX - 1) * 1 + 2 > win)) = false := by
        by_cases hBump : (isDw && kFy == 1 && kFx0 == 1) = true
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
      have hQEqY : (hin + pTF + pBF - kFy) / 1 + 1 = qConvY := by omega
      have hOvY : (kFy == 2 && pTF == 0 && decide ((qConvY - 1) * 1 + 2 > hin)) = false := by
        have hOv0 := hPY.2.2.2.2.2.2.2.2.2
        simp only [Bool.not_eq_true'] at hOv0
        simpa [Nat.mul_one] using hOv0
      have hOk : (1 ≤ kFy && kFy ≤ 16 && 1 ≤ kFx && kFx ≤ 8 &&
          (1 == 1 || 1 == 2) && (1 == 1 || 1 == 2) && (sx == 1 || sx == 2) && (sy == 1 || sy == 2) &&
          (if (kFy == 1 && kFx == 1 && 1 == 1 && 1 == 1) = true then
            groups == 1 && pTF == 0 && pLF == 0 && pBF == 0 && pRF == 0
            else groups == 1 || groups == cin && cout == cin) &&
          pTF < kFy && pLF < kFx && pBF < kFy && pRF < kFx &&
          hin + pTF + pBF ≥ kFy && win + pLF + pRF ≥ kFx &&
          phaseH == ((hin + pTF + pBF - kFy) / 1 + 1) * sy &&
          phaseW == ((win + pLF + pRF - kFx) / 1 + 1) * sx &&
          phaseH ≤ 65535 && phaseW ≤ 65535 &&
          !(kFy == 2 && pTF == 0 && decide (((hin + pTF + pBF - kFy) / 1 + 1 - 1) * 1 + 2 > hin)) &&
          !(kFx == 2 && pLF == 0 && decide (((win + pLF + pRF - kFx) / 1 + 1 - 1) * 1 + 2 > win))) = true := by
        rw [hGrpOk2, hQEqY, hXAdj.2.2.2.2.2.1, hOvY, hXAdj.2.2.2.2.2.2]
        simp [hPY.1, hPY.2.1, hXAdj.1, hXAdj.2.1, hSySx.1, hSySx.2, hPY.2.2.1, hXAdj.2.2.1,
          hPY.2.2.2.1, hXAdj.2.2.2.1, hPY.2.2.2.2.1, hXAdj.2.2.2.2.1, phaseH, phaseW,
          hPY.2.2.2.2.2.2.2.1, hPX.2.2.2.2.2.2.2.1]
      rw [hIsDwEq, hOk]; rfl
    have hWB : corePhaseConvWBShapeOk wPhase bPhase? cin cout kFy kFx sx sy isDw = true := by
      unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkConvTranspose2DPhaseWeight, cinWPhase]
      have hLanes : cout * sy * sx = cout * (sx * sy) := by rw [Nat.mul_assoc, Nat.mul_comm sy sx]
      simp only [hLanes, beq_self_eq_true, Bool.true_and]
      cases bTv? with
      | none => rfl
      | some b =>
        dsimp [bPhase?, expandConvTransposeBias]
        rw [Nat.mul_comm sy sx]; simp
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
      (nodeName := if phaseH == outH && phaseW == outW then baseName else s!"{baseName}_pc")
      (xVid := xVid) (wVid := nextVid) (outVid := nv1WB) (bVid? := bVid?)
      hEnvB' hBNone' hEnvWBX hEnvW hEvPC hYFullSh
    let envPC := Env.set envWB nv1WB (liftFp16Tensor yFull)
    have hEvalCore : ∀ yFinal,
        (if phaseH == outH && phaseW == outW then pure yFull
         else match evalSlice #[0, 0, 0, 0] #[1, cout, outH, outW] #[1, 1, 1, 1] yFull with
           | some y => pure y
           | none => throw s!"evalOnnxNode: ConvTranspose 2D output slice failed {yFull.shape} -> [1, {cout}, {outH}, {outW}]") =
        Except.ok yFinal →
        evalOnnxConvTranspose2D attrs x wTv bTv? = .ok yFinal := by
      intro yFinal hT
      have hPosB : (cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hLimB : (decide (cin > 65535) || decide (hin > 65535) || decide (win > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hOutLimB : (decide (outH > 65535) || decide (outW > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [evalOnnxConvTranspose2D_canon (hXSh.trans hX4) hW4 hPosB hLimB hCinW hVal]
      exact evalOnnxConvTranspose2D_of_a4 (hXSh.trans hX4) hW4 hPosB hLimB hCinW hVal
        hGeomY hGeomX hOutLimB hPolyY hPolyX hEvPC hT
    have hOutDims : (onnxShapeToDims? [1, cout, outH, outW]).isSome = true := by
      unfold onnxShapeToDims? logicalToDims?; simp [hOutHPos, hOutWPos, hCoutPos]
    by_cases hEqOut : (phaseH == outH && phaseW == outW) = true
    · have hEqOut' : (qConvY * sy == outH && qConvX * sx == outW) = true := hEqOut
      simp only [hEqOut', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h17
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h17
      have hPEq : phaseH = outH ∧ phaseW = outW := by simp only [Bool.and_eq_true, beq_iff_eq] at hEqOut; exact hEqOut
      refine ⟨yFull, envPC, hEvalCore yFull (by simp [hEqOut, pure, Except.pure]),
        by rw [hYFullSh, hPEq.1, hPEq.2], rfl, hOutDims,
        by cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega),
        Nat.lt_succ_self _, ?_, ?_,
        by cases bTv? <;> (dsimp only [envPC, nv1WB, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _),
        hYFullNN, ?_, ?_⟩
      · intro nd0 hM a
        cases bTv? <;> (
          simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (rfl | rfl) | rfl | rfl <;> (intro h; cases h))
      · cases bTv? <;> (
          simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqOut, ↓reduceIte] at hPCNd hEvWB ⊢
          rw [evalNodes_append, hEvWB]; simp only [Option.bind_some, evalNodes]; rw [hPCNd]; rfl)
      · intro v hv
        cases bTv? <;> (dsimp only [envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresWB v hv)
      · intro v hv
        cases bTv? <;> (dsimp only [envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiWB v (by omega))
    · have hEqOutF := Bool.eq_false_iff.mpr hEqOut
      have hEqOutF' : (qConvY * sy == outH && qConvX * sx == outW) = false := hEqOutF
      simp only [hEqOutF', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h17
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h17
      obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
        evalSlice_prefix4D_exists hCoutPos hOutHPos hOutWPos
          hPY.2.2.2.2.2.2.2.2.1 hPX.2.2.2.2.2.2.2.2.1 hYFullSh
      have hSlNd := evalNode_slice_step (nodeName := baseName) (inVid := nv1WB) (outVid := nv1WB + 1)
        (Env.set_eq envWB _ _) hEvSl hYSlSh
      let envSl := Env.set envPC (nv1WB + 1) (liftFp16Tensor ySl)
      refine ⟨ySl, envSl, hEvalCore ySl (by simp [hEqOutF, hEvSl, pure, Except.pure]),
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
          simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqOutF, Bool.false_eq_true, ↓reduceIte] at hPCNd hEvWB hSlNd ⊢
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


end Vane.Proofs.E2E
