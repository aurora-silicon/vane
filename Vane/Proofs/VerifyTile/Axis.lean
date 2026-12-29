module

public import Vane.VerifyTile
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendStripDag.StripConv

public section

/-! Submodule of `Vane.Proofs.VerifyTile`: Axis lemmas. -/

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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Exact 1D & 2D Receptive-Field / Spatial Locality Soundness
-- ============================================================================

/-- Well-formedness invariant of an `AxisValidState`. -/
@[expose]
def AxisStateInv (st : AxisValidState) : Prop :=
  st.origin ≤ st.validLo ∧
  st.validLo ≤ st.validHi ∧
  st.validHi ≤ st.fullDim ∧
  st.validHi ≤ st.origin + st.tileDim

theorem intersectAxis_inv {a b : AxisValidState}
    (ha : AxisStateInv a) (hb : AxisStateInv b)
    (hCompat : axisCompat a b = true) :
    AxisStateInv (intersectAxis a b) ∧
    (intersectAxis a b).fullDim = a.fullDim ∧
    (intersectAxis a b).tileDim = a.tileDim ∧
    (intersectAxis a b).origin = a.origin ∧
    (∀ y, (intersectAxis a b).validLo ≤ y → y < (intersectAxis a b).validHi →
      a.validLo ≤ y ∧ y < a.validHi ∧ b.validLo ≤ y ∧ y < b.validHi) := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  unfold axisCompat at hCompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hCompat
  rcases hCompat with ⟨⟨hF, hT⟩, hO⟩
  unfold intersectAxis
  dsimp only
  split
  · rename_i hle
    dsimp only [AxisStateInv]
    refine ⟨⟨by omega, hle, by omega, by omega⟩, rfl, rfl, rfl, fun y hlo hhi => ?_⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [AxisStateInv]
    refine ⟨⟨Nat.le_refl _, Nat.le_refl _, by omega, by omega⟩, rfl, rfl, rfl, fun y hlo hhi => by omega⟩

/-- Core 1D windowed-op receptive-field bridge:
    for any full output coordinate `yFull ∈ [outSt.validLo, outSt.validHi)` and any kernel tap `ky < k`,
    1. phase alignment: `yFull % up = (yFull - outSt.origin) % up`,
    2. exact boundary zero-padding equivalence: `iyTile ∈ [0, inTile) ↔ iyFull ∈ [0, inFull)`, AND
    3. exact interior halo agreement: when in-bounds, `inOrig + iyTile.toNat = iyFull.toNat` and
       `inSt.validLo ≤ iyFull.toNat < inSt.validHi`. -/
theorem window_axis_bridge
    {inSt outSt : AxisValidState} {outFullQ outTileQ k s ptFull ptTile up : Nat}
    (hInInv : AxisStateInv inSt)
    (hStep : stepWindowAxis inSt outFullQ outTileQ k s ptFull ptTile up = .ok outSt) :
    AxisStateInv outSt ∧
    outSt.fullDim = outFullQ * up ∧
    outSt.tileDim = outTileQ * up ∧
    (∃ qOff,
      outSt.origin = qOff * up ∧
      inSt.origin + ptFull = qOff * s + ptTile ∧
      0 < up ∧ 0 < s ∧ 0 < k ∧
      ∀ (yFull : Nat), outSt.validLo ≤ yFull → yFull < outSt.validHi →
        let qyFull := yFull / up
        let qyTile := (yFull - outSt.origin) / up
        yFull % up = (yFull - outSt.origin) % up ∧
        qyFull < outFullQ ∧ qyTile < outTileQ ∧
        qOff + qyTile = qyFull ∧
        ∀ ky < k,
          let iyTile : Int := ((qyTile * s + ky : Nat) : Int) - (ptTile : Int)
          let iyFull : Int := ((qyFull * s + ky : Nat) : Int) - (ptFull : Int)
          ((0 ≤ iyTile ∧ iyTile < (inSt.tileDim : Int)) ↔
           (0 ≤ iyFull ∧ iyFull < (inSt.fullDim : Int))) ∧
          (0 ≤ iyTile → iyTile < (inSt.tileDim : Int) →
            inSt.origin + iyTile.toNat = iyFull.toNat ∧
            inSt.validLo ≤ iyFull.toNat ∧ iyFull.toNat < inSt.validHi)) := by
  unfold stepWindowAxis at hStep
  have h1 := except_ite_throw_ok hStep
  have h2 := except_ite_prop_throw_ok h1.2
  have h3 := except_ite_prop_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have h5 := except_ite_prop_throw_ok h4.2
  have hPure := except_pure_ok h5.2
  subst hPure
  have hPos : 0 < outFullQ ∧ 0 < outTileQ ∧ 0 < k ∧ 0 < s ∧ 0 < up := by
    have h1' := h1.1
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1'
    omega
  have hInBox : inSt.origin + inSt.tileDim ≤ inSt.fullDim := by
    have h2' := h2.1; omega
  have hGePt : ptTile ≤ inSt.origin + ptFull := by
    have h3' := h3.1; omega
  have hMod : (inSt.origin + ptFull - ptTile) % s = 0 := by
    have h4' := h4.1; simp only [bne_eq_false_iff_eq] at h4'; exact h4'
  have hQOffLe : (inSt.origin + ptFull - ptTile) / s ≤ outFullQ := by
    have h5' := h5.1; omega
  let qOff := (inSt.origin + ptFull - ptTile) / s
  have hPhase : inSt.origin + ptFull = qOff * s + ptTile := by
    have hdm := Nat.div_add_mod (inSt.origin + ptFull - ptTile) s
    rw [hMod, Nat.add_zero] at hdm
    have hMul : qOff * s = inSt.origin + ptFull - ptTile := by
      dsimp only [qOff]; rw [Nat.mul_comm]; exact hdm
    omega
  let qTileEnd := min outFullQ (qOff + outTileQ)
  let qValLoRaw := if inSt.validLo == 0 then 0 else ceilDiv (inSt.validLo + ptFull) s
  let qValHiRaw :=
    if inSt.validHi == inSt.fullDim then outFullQ
    else if inSt.validHi + ptFull < k then 0
    else (inSt.validHi + ptFull - k) / s + 1
  let qLo0 := max qOff qValLoRaw
  let qHi0 := min qTileEnd qValHiRaw
  let qPair := if qLo0 ≤ qHi0 then (qLo0, qHi0) else (qOff, qOff)
  have hQTileEndGe : qOff ≤ qTileEnd := by dsimp only [qTileEnd]; omega
  have hQInv : qOff ≤ qPair.1 ∧ qPair.1 ≤ qPair.2 ∧ qPair.2 ≤ qTileEnd := by
    dsimp only [qPair]
    split
    · rename_i hle
      exact ⟨Nat.le_max_left _ _, hle, Nat.min_le_left _ _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, hQTileEndGe⟩
  have hOutInv : AxisStateInv {
      fullDim := outFullQ * up, tileDim := outTileQ * up,
      origin := qOff * up, validLo := qPair.1 * up, validHi := qPair.2 * up } := by
    refine ⟨Nat.mul_le_mul_right up hQInv.1, Nat.mul_le_mul_right up hQInv.2.1,
      Nat.mul_le_mul_right up (Nat.le_trans hQInv.2.2 (Nat.min_le_left _ _)), ?_⟩
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right up (Nat.le_trans hQInv.2.2 (Nat.min_le_right _ _))
  refine ⟨hOutInv, rfl, rfl, qOff, rfl, hPhase, hPos.2.2.2.2, hPos.2.2.2.1, hPos.2.2.1, ?_⟩
  intro yFull hyLo hyHi
  have hUpPos : 0 < up := hPos.2.2.2.2
  have hSPos : 0 < s := hPos.2.2.2.1
  have hLeBranch : qLo0 ≤ qHi0 := by
    by_cases hle : qLo0 ≤ qHi0
    · exact hle
    · exfalso
      have hEqPair : qPair = (qOff, qOff) := by dsimp only [qPair]; simp [hle]
      have hlo' : qOff * up ≤ yFull := by change qPair.1 * up ≤ yFull at hyLo; rw [hEqPair] at hyLo; exact hyLo
      have hhi' : yFull < qOff * up := by change yFull < qPair.2 * up at hyHi; rw [hEqPair] at hyHi; exact hyHi
      omega
  have hPairEq : qPair = (qLo0, qHi0) := by dsimp only [qPair]; simp [hLeBranch]
  have hYLo0 : qLo0 * up ≤ yFull := by change qPair.1 * up ≤ yFull at hyLo; rw [hPairEq] at hyLo; exact hyLo
  have hYHi0 : yFull < qHi0 * up := by change yFull < qPair.2 * up at hyHi; rw [hPairEq] at hyHi; exact hyHi
  have hQyGeLo : qLo0 ≤ yFull / up := (Nat.le_div_iff_mul_le hUpPos).mpr hYLo0
  have hQyLtHi : yFull / up < qHi0 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hYHi0)
  have hQyGeOff : qOff ≤ yFull / up := Nat.le_trans (Nat.le_max_left _ _) hQyGeLo
  have hQyGeRaw : qValLoRaw ≤ yFull / up := Nat.le_trans (Nat.le_max_right _ _) hQyGeLo
  have hQyLtEnd : yFull / up < qTileEnd := Nat.lt_of_lt_of_le hQyLtHi (Nat.min_le_left _ _)
  have hQyLtRaw : yFull / up < qValHiRaw := Nat.lt_of_lt_of_le hQyLtHi (Nat.min_le_right _ _)
  have hQyFullLt : yFull / up < outFullQ := Nat.lt_of_lt_of_le hQyLtEnd (Nat.min_le_left _ _)
  have hQyFullLtSum : yFull / up < qOff + outTileQ := Nat.lt_of_lt_of_le hQyLtEnd (Nat.min_le_right _ _)
  have hYGeOrig : qOff * up ≤ yFull := Nat.le_trans (Nat.mul_le_mul_right up (Nat.le_max_left _ _)) hYLo0
  have hSubDiv : (yFull - qOff * up) / up = yFull / up - qOff := by
    have h1 := Nat.div_add_mod yFull up
    have h2 : yFull - qOff * up = (yFull / up - qOff) * up + yFull % up := by
      have hm : (yFull / up - qOff) * up + qOff * up = (yFull / up) * up := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQyGeOff]
      have hmulComm : up * (yFull / up) = (yFull / up) * up := Nat.mul_comm _ _
      omega
    rw [h2, mul_add_div (Nat.mod_lt yFull hUpPos)]
  have hSubMod : (yFull - qOff * up) % up = yFull % up := by
    have h1 := Nat.div_add_mod yFull up
    have h2 : yFull - qOff * up = (yFull / up - qOff) * up + yFull % up := by
      have hm : (yFull / up - qOff) * up + qOff * up = (yFull / up) * up := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQyGeOff]
      have hmulComm : up * (yFull / up) = (yFull / up) * up := Nat.mul_comm _ _
      omega
    rw [h2, (div_mod_linear (a := yFull / up - qOff) (Nat.mod_lt yFull hUpPos)).2]
  have hQyTileLt : (yFull - qOff * up) / up < outTileQ := by rw [hSubDiv]; omega
  have hAddQy : qOff + (yFull - qOff * up) / up = yFull / up := by rw [hSubDiv]; omega
  refine ⟨hSubMod.symm, hQyFullLt, hQyTileLt, hAddQy, fun ky hky => ?_⟩
  let qyFull := yFull / up
  let qyTile := (yFull - qOff * up) / up
  let iyTile : Int := ((qyTile * s + ky : Nat) : Int) - (ptTile : Int)
  let iyFull : Int := ((qyFull * s + ky : Nat) : Int) - (ptFull : Int)
  -- Key shift identity: `iyFull = iyTile + inSt.origin`!
  have hShift : iyFull = iyTile + (inSt.origin : Int) := by
    have hMul : qyFull * s = qOff * s + qyTile * s := by
      rw [← Nat.add_mul, hAddQy]
    dsimp only [iyFull, iyTile]
    omega
  -- Lower bound equivalence + `validLo` guarantee
  have hLow : (0 ≤ iyTile ↔ 0 ≤ iyFull) ∧ (0 ≤ iyFull → inSt.validLo ≤ iyFull.toNat) := by
    by_cases hv0 : inSt.validLo = 0
    · have hOrig0 : inSt.origin = 0 := by have := hInInv.1; omega
      have hEq : iyFull = iyTile := by rw [hShift, hOrig0]; omega
      rw [hEq, hv0]
      exact ⟨Iff.rfl, fun _ => Nat.zero_le _⟩
    · have hCeil : ceilDiv (inSt.validLo + ptFull) s ≤ qyFull := by
        dsimp only [qValLoRaw] at hQyGeRaw
        simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hQyGeRaw
        exact hQyGeRaw
      have hMulGe : inSt.validLo + ptFull ≤ qyFull * s :=
        Nat.le_trans (ceilDiv_mul_ge hSPos) (Nat.mul_le_mul_right s hCeil)
      have hFullGeLo : (inSt.validLo : Int) ≤ iyFull := by dsimp only [iyFull]; omega
      have hFullGe0 : 0 ≤ iyFull := by omega
      have hTileGe0 : 0 ≤ iyTile := by have := hInInv.1; omega
      refine ⟨⟨fun _ => hFullGe0, fun _ => hTileGe0⟩, fun _ => ?_⟩
      omega
  -- Upper bound equivalence + `validHi` guarantee
  have hHigh : (iyTile < (inSt.tileDim : Int) ↔ iyFull < (inSt.fullDim : Int)) ∧
      (iyFull < (inSt.fullDim : Int) → iyFull < (inSt.validHi : Int)) := by
    by_cases hvFull : inSt.validHi = inSt.fullDim
    · have hSumEq : inSt.origin + inSt.tileDim = inSt.fullDim := by
        have := hInInv.2.2.2; omega
      refine ⟨?_, fun hlt => by omega⟩
      constructor <;> intro h <;> omega
    · dsimp only [qValHiRaw] at hQyLtRaw
      simp only [beq_eq_false_iff_ne.mpr hvFull, Bool.false_eq_true, ↓reduceIte] at hQyLtRaw
      by_cases hltK : inSt.validHi + ptFull < k
      · simp only [hltK, ↓reduceIte] at hQyLtRaw; omega
      · simp only [hltK, ↓reduceIte] at hQyLtRaw
        have hQyLeDiv : qyFull ≤ (inSt.validHi + ptFull - k) / s := by omega
        have hMulLe : qyFull * s ≤ inSt.validHi + ptFull - k :=
          Nat.le_trans (Nat.mul_le_mul_right s hQyLeDiv) (Nat.div_mul_le_self _ s)
        have hFullLtHi : iyFull < (inSt.validHi : Int) := by dsimp only [iyFull]; omega
        have hFullLtFull : iyFull < (inSt.fullDim : Int) := by have := hInInv.2.2.1; omega
        have hTileLtTile : iyTile < (inSt.tileDim : Int) := by have := hInInv.2.2.2; omega
        exact ⟨⟨fun _ => hFullLtFull, fun _ => hTileLtTile⟩, fun _ => hFullLtHi⟩
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨hLow.1.mp h1, hHigh.1.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨hLow.1.mpr h1, hHigh.1.mpr h2⟩⟩, fun h1 h2 => ?_⟩
  have hFull0 : 0 ≤ iyFull := hLow.1.mp h1
  have hFullLt : iyFull < (inSt.fullDim : Int) := hHigh.1.mp h2
  have hFullLtHi : iyFull < (inSt.validHi : Int) := hHigh.2 hFullLt
  have hFullGeLo : inSt.validLo ≤ iyFull.toNat := hLow.2 hFull0
  have hTileNN : (iyTile.toNat : Int) = iyTile := Int.toNat_of_nonneg h1
  have hFullNN : (iyFull.toNat : Int) = iyFull := Int.toNat_of_nonneg hFull0
  have hEqInt : ((inSt.origin + iyTile.toNat : Nat) : Int) = (iyFull.toNat : Int) := by
    rw [Int.natCast_add, hTileNN, hFullNN, hShift]; omega
  have hLtInt : (iyFull.toNat : Int) < (inSt.validHi : Int) := by rw [hFullNN]; exact hFullLtHi
  refine ⟨Int.ofNat.inj hEqInt, hFullGeLo, Int.ofNat_lt.mp hLtInt⟩


end Vane.Proofs
