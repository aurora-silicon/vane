module

import Vane.Backend.SyncAndEmit -- shake: keep
public import Vane.Proofs.V2.BackendDag.Core

@[expose] public section

/-!
# Soundness of Verified Pooling Validators (`validateDagPePool_sound`, `validateDagNePool_sound`)

Proves single-task soundness of `validateDagPePool` and `validateDagNePool` against
`Vane.Spec.Machine.stepPePool` and `Vane.Spec.Machine.stepNePool`, together with
`evalPePoolPixel_congr` and `evalNePoolPixel_congr`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

private theorem pePoolKind_eq_of_beq {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 =>
    cases b with
    | avg e2 =>
      simp only [BEq.beq, instBEqPePoolKind.beq] at h
      rw [beq_iff_eq.mp (show (e1 == e2) = true from h)]
    | _ => cases h

private theorem nePoolKind_eq_of_beq {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 =>
    cases b with
    | avg s2 =>
      simp only [BEq.beq, instBEqNePoolKind.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h


private theorem poolBound_iff {dim k s pad outLen o kk : Nat}
    (_hPad : pad < k) (ho : o < outLen) (hkk : kk < k) :
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < ((min dim ((outLen - 1) * s + k - pad) : Nat) : Int)) ↔
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < (dim : Int)) := by
  have hle : o * s ≤ (outLen - 1) * s := Nat.mul_le_mul_right s (by omega)
  by_cases hmin : dim ≤ (outLen - 1) * s + k - pad
  · rw [Nat.min_eq_left hmin]
  · rw [Nat.min_eq_right (by omega)]; omega

private theorem pePoolSumAxis_congr (k : Nat) {f g : Nat → F16Exact}
    (h : ∀ i < k, f i = g i) : pePoolSumAxis k f = pePoolSumAxis k g := by
  unfold pePoolSumAxis
  split
  · exact h 0 (by omega)
  · rw [h 0 (by omega), h 1 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  · rfl

theorem evalPePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalPePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalPePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalPePoolPixel
  cases kind with
  | max =>
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]
  | avg excl =>
    dsimp only
    have hSumEq : pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then F16Exact.ofBits (readIn1 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) =
      pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then F16Exact.ofBits (readIn2 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) := by
      apply pePoolSumAxis_congr
      intro ky hky
      have hby := hBoundY ky hky
      by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
      · have h2 := hby.mp h1
        simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
        apply pePoolSumAxis_congr
        intro kx hkx
        have hbx := hBoundX kx hkx
        by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
        · have hx2 := hbx.mp hx1
          simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
          rw [hRead _ (by omega) _ (by omega)]
        · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
              ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
          simp only [hx1, hx2, ↓reduceIte]
      · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
        simp only [h1, h2, ↓reduceIte]
    have hCntY : (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then c + 1 else c) 0 =
      (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr
      intro c ky hky
      rw [List.mem_range] at hky
      have hby := hBoundY ky hky
      by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
      · have h2 := hby.mp h1; simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
        simp only [h1, h2, ↓reduceIte]
    have hCntX : (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then c + 1 else c) 0 =
      (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr
      intro c kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1; simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    rw [hSumEq, hCntY, hCntX]

theorem evalNePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalNePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalNePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | max =>
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]
  | avg scaleBits =>
    dsimp only
    congr 2
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]

theorem validateDagPePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepPePool info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro readIn outT
  unfold validateDagPePool at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨tgtCfg, hTgtReg, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hTgt0, hVal4⟩ := except_bind_ok_dag hVal3; have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0)
  obtain ⟨peComW, hPeComReg, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨mode, hModeDec, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨_, hModeEq, hVal7⟩ := except_bind_ok_dag hVal6; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal8⟩ := except_bind_ok_dag hVal7; dsimp only at hVal8
  obtain ⟨_, hCfgEq, hVal9⟩ := except_bind_ok_dag hVal8
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨th, hTh, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, hSrc2, hVal11⟩ := except_bind_ok_dag hVal10
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨_, hKindEq, hVal13⟩ := except_bind_ok_dag hVal12
  have hKindEq : dKind = kind := pePoolKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨_, hSrcEq, hVal15⟩ := except_bind_ok_dag hVal14; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨dst', hDecDst, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hOutMatch, hVal18⟩ := except_bind_ok_dag hVal17; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨srcStage?, hDecSrcSt, hVal20⟩ := except_bind_ok_dag hVal19
  obtain ⟨dstStage?, hDecDstSt, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal21
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalPePoolPixel hin win kh kw sy sx pt pl kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        ch.val oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalPePoolPixel_congr
    · intro ky hky; rw [hHinEq]; exact poolBound_iff hPt oy.isLt hky
    · intro kx hkx; rw [hWinEq]; exact poolBound_iff hPl ox.isLt hkx
    · intro y hy x hx
      have hchIn : ch.val < inDims.c := hCC ▸ ch.isLt
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem ch.val hchIn y hy x hx]
      simp [readIn, hchIn, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch oy ox => some (evalPePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepPePool
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hCfg, hTh, hKindDec,
        hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
        bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hCfg, hTh, hv,
        hKindDec, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
        bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagNePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNePool info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro readIn outT
  unfold validateDagNePool at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨dwW, hDwReg, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨pgi, hPgiDec, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨_, hPgi1, hVal7⟩ := except_bind_ok_dag hVal6; have hPgi1 := beq_iff_eq.mp (guardOk_ok_dag hPgi1)
  obtain ⟨neComW, hNeComReg, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨nKind, hKindDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨wide3x3, hWideDec, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, hNcOk, hVal11⟩ := except_bind_ok_dag hVal10
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocg, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨_, hOcg3, hVal14⟩ := except_bind_ok_dag hVal13; have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  obtain ⟨th, hTh, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hSrc2, hVal16⟩ := except_bind_ok_dag hVal15
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec2, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hKindEq, hVal18⟩ := except_bind_ok_dag hVal17
  have hKindEq : dKind = kind := nePoolKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨_, hSrcEq, hVal20⟩ := except_bind_ok_dag hVal19; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨dst', hDecDst, hVal22⟩ := except_bind_ok_dag hVal21
  obtain ⟨_, hOutMatch, hVal23⟩ := except_bind_ok_dag hVal22; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨srcStage?, hDecSrcSt, hVal25⟩ := except_bind_ok_dag hVal24
  obtain ⟨dstStage?, hDecDstSt, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal26
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalNePoolPixel hin win kh kw sy sx pt pl kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        ch.val oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalNePoolPixel_congr
    · intro ky hky; rw [hHinEq]; exact poolBound_iff hPt oy.isLt hky
    · intro kx hkx; rw [hWinEq]; exact poolBound_iff hPl ox.isLt hkx
    · intro y hy x hx
      have hchIn : ch.val < inDims.c := hCC ▸ ch.isLt
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem ch.val hchIn y hy x hx]
      simp [readIn, hchIn, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch oy ox => some (evalNePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNePool
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hCfg, hDwReg, hPgiDec, hPgi1, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hCfg, hDwReg, hPgiDec, hPgi1, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hv, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj


end Vane.Proofs.V2
