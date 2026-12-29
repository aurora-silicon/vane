module

public import Vane.Backend.Validate2DStripDag
import Vane.Proofs.Backend2DStripDag.Strip2DConv
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Shared
import Vane.Proofs.BackendDag.SingleOp
public import Vane.Proofs.BackendDag.Core.MemPort
import Vane.Proofs.BackendDag.Core

public section

/-!
# Backend2DStripDag `Strip2DStep`

2D live-state invariant and single-tile / steps soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.Validate2DStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs

-- 3. Single-Tile Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
@[expose] def Strip2DInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : Strip2DInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Output surface 0 already matches `tOut` on all previously completed columns `col < x0`
    AND on all previously completed rows `r < rowBound` inside the current column `[x0, x1)`. -/
@[expose] def Output2DMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (x0 x1 rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (col.val < x0 ∨ (x0 ≤ col.val ∧ col.val < x1 ∧ r.val < rowBound)) →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-2D-tile translation-validation invariant over `loc`. -/
@[expose] def Strip2DLiveStateMatch (out0 : ValidatedSurface) (hFull wFull inX0 inX1 x0 x1 : Nat)
    (vEnv : DagEnv) (inMap : Strip2DInputMap) (loc : Strip2DLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  Strip2DInputMatch hFull wFull vEnv inMap st ∧
  ∀ v reg d rLo rHi cLo cHi, (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc →
    ∃ (_hRLt : rLo < rHi) (hRHiLe : rHi ≤ hFull)
      (_hCLoGe : inX0 ≤ cLo) (_hCLoHi : cLo < cHi) (_hCHiLe : cHi ≤ inX1)
      (_hRegV : RegionValid reg d)
      (fullD : TensorDims) (t : Tensor UInt16 fullD) (localT : Tensor UInt16 d) (baseX : Nat)
      (hFH : fullD.h = hFull) (hFW : fullD.w = wFull)
      (hDC : d.c = fullD.c) (hDH : d.h = rHi - rLo)
      (hBaseEnd : baseX + d.w ≤ fullD.w),
      ((baseX = inX0 ∧ d.w = inX1 - inX0) ∨ (baseX = x0 ∧ d.w = x1 - x0 ∧ cLo = x0 ∧ cHi = x1)) ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg d localT ∧
      (∀ (ch : Fin d.c) (oy : Fin d.h) (ox : Fin d.w),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localT ch oy ox =
          t ⟨ch.val, by have := ch.isLt; omega⟩ ⟨rLo + oy.val, by have := oy.isLt; omega⟩
            ⟨baseX + ox.val, by have := ox.isLt; omega⟩)

private theorem lookup2DStripInput_mem {inMap : Strip2DInputMap} {v : ValueId}
    {s : ValidatedSurface} {d : TensorDims}
    (h : lookup2DStripInput inMap v = some (s, d)) : (v, s, d) ∈ inMap := by
  induction inMap with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', s', d'⟩
    change (if (v' == v) = true then some (s', d') else lookup2DStripInput tl v) = some (s, d) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

theorem strip2d_lookup2DStripLoc_mem {loc : Strip2DLiveLocMap} {v : ValueId}
    {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (h : lookup2DStripLoc loc v = some (reg, d, rLo, rHi, cLo, cHi)) :
    (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', r', d', rLo', rHi', cLo', cHi'⟩
    change (if (v' == v) = true then some (r', d', rLo', rHi', cLo', cHi') else lookup2DStripLoc tl v) =
      some (reg, d, rLo, rHi, cLo, cHi) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem resolve2DStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi inX0 inX1 x0 x1 taskId : Nat}
    {isCroppedOut : Bool}
    {vEnv : DagEnv} {inMap : Strip2DInputMap} {loc : Strip2DLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion} {cLo cHi : Nat}
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hInH : fullD.h = hFull) (hInW : fullD.w = wFull)
    (hHi : inHi ≤ hFull)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hRes : resolve2DStripInput inMap loc v
      { fullD with h := inHi - inLo, w := if isCroppedOut then x1 - x0 else inX1 - inX0 }
      inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo, cHi)) :
    let baseX := if isCroppedOut then x0 else inX0
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    baseX ≤ cLo ∧ cLo < cHi ∧ cHi ≤ baseX + tileW ∧ baseX + tileW ≤ wFull ∧
    (isCroppedOut = true → cLo = x0 ∧ cHi = x1) ∧
    ∃ (t : Tensor UInt16 fullD) (localT : Tensor UInt16 { fullD with h := inHi - inLo, w := tileW }),
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo, w := tileW } localT ∧
      (∀ (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (ox : Fin tileW),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localT ch oy ox = t ch ⟨inLo + oy.val, by have := oy.isLt; omega⟩
          ⟨baseX + ox.val, by have := ox.isLt; cases isCroppedOut <;> dsimp [baseX, tileW] at * <;> omega⟩) := by
  intro baseX tileW
  unfold resolve2DStripInput at hRes
  cases hIn : lookup2DStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, surfD⟩
    rw [hIn] at hRes
    rcases hInv.2.1 v surf surfD (lookup2DStripInput_mem hIn) with ⟨_, hSH, hSW, t, htLookup, hRead⟩
    cases isCroppedOut with
    | true =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [↓reduceIte] at hRes ⊢
      apply strip2d_ebind_g hRes; clear hRes; intro hDEq hPure; cases hPure
      have hD : surfD = fullD := by
        have hEq := of_decide_eq_true hDEq
        cases surfD; cases fullD; simp only [TensorDims.mk.injEq] at hEq hSH hSW hInH hInW ⊢
        exact ⟨hEq.1, hSH.trans hInH.symm, hSW.trans hInW.symm⟩
      subst hD
      refine ⟨Nat.le_refl _, hTileBounds.2.1, by omega, by omega, fun _ => ⟨rfl, rfl⟩,
        t, sliceTensor2D surfD t inLo inHi x0 x1 (by omega) (by omega), htLookup,
        ⟨surfaceOf surfD t, hRead, fun ch oy ox => strip2d_surfaceOf_getD_2dInputPort surf surfD t (by omega) (by omega) ch oy ox⟩,
        fun ch oy ox _ _ => rfl⟩
    | false =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      apply strip2d_ebind_g hRes; clear hRes; intro hDEq hPure; cases hPure
      have hD : surfD = fullD := by
        have hEq := of_decide_eq_true hDEq
        cases surfD; cases fullD; simp only [TensorDims.mk.injEq] at hEq hSH hSW hInH hInW ⊢
        exact ⟨hEq.1, hSH.trans hInH.symm, hSW.trans hInW.symm⟩
      subst hD
      refine ⟨Nat.le_refl _, by omega, by omega, by omega, (fun hc => by cases hc),
        t, sliceTensor2D surfD t inLo inHi inX0 inX1 (by omega) (by omega), htLookup,
        ⟨surfaceOf surfD t, hRead, fun ch oy ox => strip2d_surfaceOf_getD_2dInputPort surf surfD t (by omega) (by omega) ch oy ox⟩,
        fun ch oy ox _ _ => rfl⟩
  | none =>
    rw [hIn] at hRes
    apply strip2d_ebind_some hRes; clear hRes; rintro ⟨reg, d, vLo, vHi, cLo', cHi'⟩ hLoc hRes
    rcases hInv.2.2 v reg d vLo vHi cLo' cHi' (strip2d_lookup2DStripLoc_mem hLoc) with
      ⟨hVLoHi, hVHiLe, hCLoGe, hCLoHi, hCHiLe, _, fullD', t, localT, baseX', hFH', hFW', hDC', hDH', _, hBaseCase, htLookup, hRegM, hLocalEq⟩
    cases isCroppedOut with
    | true =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [↓reduceIte] at hRes ⊢
      apply strip2d_ebind_g2 hRes; clear hRes; intro hMeta hCols hPure; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta hCols
      rcases hMeta with ⟨⟨⟨⟨⟨hVLoEq, hVHiEq⟩, hDC⟩, hDH⟩, hDW⟩, _⟩
      subst vLo; subst vHi
      rcases hCols with ⟨⟨⟨⟨_, hCLoLeX0⟩, _⟩, hX1LeCHi⟩, _⟩
      have hFD : fullD' = fullD := by
        cases fullD'; cases fullD; simp only [TensorDims.mk.injEq] at hFH' hFW' hDC' hDC hInH hInW ⊢
        exact ⟨hDC'.symm.trans hDC, hFH'.trans hInH.symm, hFW'.trans hInW.symm⟩
      subst hFD
      have hBaseXEq : baseX' = inX0 := by
        rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
        · exact hb
        · have hX0Eq : inX0 = x0 := by omega
          exact hb.trans hX0Eq.symm
      subst baseX'
      have hDEq : d = { fullD' with h := inHi - inLo, w := inX1 - inX0 } := by
        cases d; simp only [TensorDims.mk.injEq] at hDC' hDH' hDW ⊢
        exact ⟨hDC', hDH', hDW⟩
      subst d
      let croppedT : Tensor UInt16 { fullD' with h := inHi - inLo, w := x1 - x0 } :=
        fun ch oy ox => localT ch oy ⟨(x0 - inX0) + ox.val, by have := ox.isLt; dsimp only at this; omega⟩
      refine ⟨Nat.le_refl _, hTileBounds.2.1, by omega, by omega, fun _ => ⟨rfl, rfl⟩,
        t, croppedT, htLookup,
        strip2d_cropColRegion_matches (colOff := x0 - inX0) (outW := x1 - x0) (by omega) hRegM,
        fun ch oy ox _ _ => ?_⟩
      dsimp only [croppedT]
      have hEq1 := hLocalEq ch oy ⟨(x0 - inX0) + ox.val, by have := ox.isLt; omega⟩
        (by dsimp only; omega) (by dsimp only; have := ox.isLt; omega)
      rw [hEq1]
      exact congrArg (t ch _) (Fin.ext (by dsimp only; omega))
    | false =>
      dsimp only [baseX, tileW] at hRes ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      apply strip2d_ebind_g hRes; clear hRes; intro hMeta hPure; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta
      rcases hMeta with ⟨⟨hVLoEq, hVHiEq⟩, hDEq⟩
      subst vLo; subst vHi; subst d
      have hFD : fullD' = fullD := by
        cases fullD'; cases fullD; simp only [TensorDims.mk.injEq] at hFH' hFW' hDC' hInH hInW ⊢
        exact ⟨hDC'.symm, hFH'.trans hInH.symm, hFW'.trans hInW.symm⟩
      subst hFD
      have hBaseXEq : baseX' = inX0 := by
        rcases hBaseCase with ⟨hb, _⟩ | ⟨hb, hdw, _, _⟩
        · exact hb
        · dsimp only at hdw
          have hX0Eq : inX0 = x0 := by omega
          exact hb.trans hX0Eq.symm
      subst baseX'
      exact ⟨hCLoGe, hCLoHi, by omega, by omega, (fun hc => by cases hc),
        t, localT, htLookup, hRegM, fun ch oy ox h1 h2 => hLocalEq ch oy ox h1 h2⟩

private theorem bget_2d_subrect {d outD : TensorDims} {hFull wFull rLo rHi baseX tileW : Nat}
    (hDH : d.h = hFull) (hDW : d.w = wFull) (hOH : outD.h = hFull) (hOW : outD.w = wFull)
    (hRHi : rHi ≤ hFull) (hBEnd : baseX + tileW ≤ wFull)
    (hB : BcastValid d outD)
    (hBTile : BcastValid { d with h := rHi - rLo, w := tileW } { outD with h := rHi - rLo, w := tileW })
    (t : Tensor UInt16 d) (localT : Tensor UInt16 { d with h := rHi - rLo, w := tileW })
    {cLo cHi : Nat}
    (hLocalEq : ∀ (ch : Fin d.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW),
      cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
      localT ch oy ox = t ch ⟨rLo + oy.val, by have := oy.isLt; omega⟩ ⟨baseX + ox.val, by have := ox.isLt; omega⟩)
    (ch : Fin outD.c) (oy : Fin (rHi - rLo)) (ox : Fin tileW)
    (hXLo : cLo ≤ baseX + ox.val) (hXHi : baseX + ox.val < cHi) :
    localT.bget hBTile ch oy ox =
      t.bget hB ch ⟨rLo + oy.val, by have := oy.isLt; omega⟩ ⟨baseX + ox.val, by have := ox.isLt; omega⟩ := by
  unfold Tensor.bget
  dsimp only
  have hL1 : (⟨Machine.bcastIdx (rHi - rLo) oy.val, by
      unfold Machine.bcastIdx; split
      · exact hBTile.2.1
      · exact oy.isLt⟩ : Fin (rHi - rLo)) = oy := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : rHi - rLo = 1 := beq_iff_eq.mp h1; have := oy.isLt; omega
    · rfl
  have hL2 : (⟨Machine.bcastIdx tileW ox.val, by
      unfold Machine.bcastIdx; split
      · exact hBTile.2.2.1
      · exact ox.isLt⟩ : Fin tileW) = ox := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : tileW = 1 := beq_iff_eq.mp h1; have := ox.isLt; omega
    · rfl
  have hG1 : (⟨Machine.bcastIdx d.h (rLo + oy.val), by
      unfold Machine.bcastIdx; split
      · exact hB.2.1
      · have := oy.isLt; omega⟩ : Fin d.h) = ⟨rLo + oy.val, by have := oy.isLt; omega⟩ := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : d.h = 1 := beq_iff_eq.mp h1; have := oy.isLt; omega
    · rfl
  have hG2 : (⟨Machine.bcastIdx d.w (baseX + ox.val), by
      unfold Machine.bcastIdx; split
      · exact hB.2.2.1
      · have := ox.isLt; omega⟩ : Fin d.w) = ⟨baseX + ox.val, by have := ox.isLt; omega⟩ := by
    apply Fin.ext; unfold Machine.bcastIdx; split
    · rename_i h1; have hEq : d.w = 1 := beq_iff_eq.mp h1; have := ox.isLt; omega
    · rfl
  rw [hL1, hL2, hG1, hG2]
  exact hLocalEq _ oy ox hXLo hXHi

private theorem bcastValid_2d_tile {d outD : TensorDims} {h' w' : Nat}
    (hh : 0 < h') (hw : 0 < w') (hB : BcastValid d outD) :
    BcastValid { d with h := h', w := w' } { outD with h := h', w := w' } :=
  ⟨hB.1, hh, hw, hB.2.2.2.1, Or.inr rfl, Or.inr rfl⟩

private theorem validate2DStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {inMap : Strip2DInputMap}
    {hFull wFull inX0 inX1 x0 x1 totalTasks taskId outLo outHi inLo inHi : Nat}
    {isCroppedOut : Bool}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc : Strip2DLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hBody : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut nd task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    let baseX := if isCroppedOut then x0 else inX0
    let tileW := if isCroppedOut then x1 - x0 else inX1 - inX0
    ∃ (outT : Tensor UInt16 nd.outDims)
      (localOut : Tensor UInt16 { nd.outDims with h := outHi - outLo, w := tileW })
      (st' : ProgState)
      (_hOutLoHi : outLo < outHi) (hOutHiLe : outHi ≤ hFull)
      (hOutH : nd.outDims.h = hFull) (hOutW : nd.outDims.w = wFull),
      baseX ≤ cLo ∧ cLo < cHi ∧ cHi ≤ baseX + tileW ∧
      (isCroppedOut = true → cLo = x0 ∧ cHi = x1) ∧
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo, w := tileW } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo, w := tileW } localOut ∧
      (∀ (ch : Fin nd.outDims.c) (oy : Fin (outHi - outLo)) (ox : Fin tileW),
        cLo ≤ baseX + ox.val → baseX + ox.val < cHi →
        localOut ch oy ox = outT ch ⟨outLo + oy.val, by have := oy.isLt; omega⟩
          ⟨baseX + ox.val, by have := ox.isLt; cases isCroppedOut <;> dsimp [baseX, tileW] at * <;> omega⟩) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo, w := tileW } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo, w := tileW } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro baseX tileW
  have hTileWPos : 0 < tileW := by cases isCroppedOut <;> dsimp [tileW] <;> omega
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases strip2d_guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, hDimW⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, _, _, _, hOpV⟩
    apply strip2d_ebind hBody; clear hBody; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hOpBody
    apply strip2d_ebind hOpBody; clear hOpBody; rintro ⟨dst', stages'⟩ hOpOk hPure
    have hP := (Except.ok.inj hPure).symm
    rcases Prod.mk.inj hP with ⟨rfl, hP2⟩
    rcases Prod.mk.inj hP2 with ⟨rfl, hP3⟩
    rcases Prod.mk.inj hP3 with ⟨rfl, rfl⟩
    rcases resolve2DStripInput_sound hInv hDimH hDimW hOutHiLe hTileBounds hResIn with
      ⟨hCLoGe, hCLoHi, hCHiLe, _, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    let localOut : Tensor UInt16 { dims with h := outHi - outLo, w := tileW } :=
      fun ch oy ox => evalDagUnaryOp op (localSrc ch oy ox)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) = some ((outId, ⟨dims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [↓reduceDIte]; rfl
    have hTilePos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < tileW := ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩
    have hRun : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
        RegionValid dst { dims with h := outHi - outLo, w := tileW } ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
        RegionMatches st' dst { dims with h := outHi - outLo, w := tileW } localOut ∧
        OutputsPreservedOutside out0 dst { dims with h := outHi - outLo, w := tileW } st st' ∧
        (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
          regionDisjointFromWrite dst { dims with h := outHi - outLo, w := tileW } liveReg liveD = true →
          (liveReg.target = .l2 → ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
          RegionMatches st' liveReg liveD liveT) := by
      cases op with
      | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB hTilePos hInv.1 hSrcM (by simpa [validate2DStripUnaryOp] using hOpOk)
      | neAct _ =>
        dsimp only [validate2DStripUnaryOp] at hOpOk
        exact validateDagNeActTask_sound hNodupB hTilePos hOpV hInv.1 hSrcM
          (fun hCV => by simpa only [hCV, ↓reduceIte] using hOpOk)
          (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hOpOk)
          (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
    rcases hRun with ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    exact ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hDimH, hDimW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
      hEval, hStep, hDstV, hOuts', hDstM,
      fun ch oy ox h1 h2 => congrArg (evalDagUnaryOp op) (hLocalSrcEq ch oy ox h1 h2), hOutPres, hFrame⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases strip2d_guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, hxW⟩, hzH⟩, hzW⟩, hoH⟩, hoW⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, _, _, _, _, houtEq, hbx, hbz⟩
    apply strip2d_ebind2 hBody; clear hBody; rintro ⟨xReg, cLo1, cHi1⟩ ⟨zReg, cLo2, cHi2⟩ hResX hResZ hBody
    apply strip2d_ebind_g hBody; clear hBody; intro hColOk hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hColOk
    have hBinBody : (do
        guardOk (classifyTask task == TaskKind.peOp) ""
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonTwoSrcValue) ""
        validateDagTwoSrc info out0 task.writes binOp rev
          { xDims with h := outHi - outLo, w := tileW }
          { zDims with h := outHi - outLo, w := tileW }
          { outDims with h := outHi - outLo, w := tileW } xReg zReg taskId) = .ok (dst, stages) ∧
        cLo = max cLo1 cLo2 ∧ cHi = min cHi1 cHi2 := by
      apply strip2d_ebind_g hBody; clear hBody; intro h1 hBody
      apply strip2d_ebind hBody; clear hBody; intro w h2 hBody
      apply strip2d_ebind hBody; clear hBody; intro m h3 hBody
      apply strip2d_ebind_g hBody; clear hBody; intro h4 hBody
      apply strip2d_ebind hBody; clear hBody; rintro ⟨d', s'⟩ h5 hPure; cases hPure
      exact ⟨by simp only [guardOk, h1, h2, h3, h4, bind, Except.bind, ↓reduceIte]; exact h5, rfl, rfl⟩
    rcases hBinBody with ⟨hBinOk, rfl, rfl⟩
    rcases resolve2DStripInput_sound hInv hxH hxW hOutHiLe hTileBounds hResX with
      ⟨hCLo1Ge, _, hCHi1Le, hBaseEnd, hCrop1, tx, localX, htxLookup, hxM, hLocalXEq⟩
    rcases resolve2DStripInput_sound hInv hzH hzW hOutHiLe hTileBounds hResZ with
      ⟨hCLo2Ge, _, hCHi2Le, _, hCrop2, tz, localZ, htzLookup, hzM, hLocalZEq⟩
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]
    have hStripHPos : 0 < outHi - outLo := Nat.sub_pos_of_lt hOutLoHi
    have hbxT := bcastValid_2d_tile hStripHPos hTileWPos hbx
    have hbzT := bcastValid_2d_tile hStripHPos hTileWPos hbz
    rcases validateDagTwoSrcTask_sound (dx := { xDims with h := outHi - outLo, w := tileW })
        (dz := { zDims with h := outHi - outLo, w := tileW })
        (dout := { outDims with h := outHi - outLo, w := tileW })
        hNodupB ⟨hc0, hStripHPos, hTileWPos⟩ hbxT hbzT hInv.1 hxM hzM hBinOk with
      ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := fun ch oy ox =>
      let a := localX.bget hbxT ch oy ox; let b := localZ.bget hbzT ch oy ox
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hoH, hoW,
      Nat.le_trans hCLo1Ge (Nat.le_max_left _ _), hColOk.1, Nat.le_trans (Nat.min_le_left _ _) hCHi1Le,
      fun hc => by rcases hCrop1 hc with ⟨rfl, rfl⟩; rcases hCrop2 hc with ⟨rfl, rfl⟩; exact ⟨Nat.max_self _, Nat.min_self _⟩,
      hEval, hStep, hDstV, hOuts', hDstM, fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    dsimp only [localOut, outT]
    have hX1 := bget_2d_subrect hxH hxW hoH hoW hOutHiLe hBaseEnd hbx hbxT tx localX hLocalXEq ch oy ox
      (Nat.le_trans (Nat.le_max_left _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_left _ _))
    have hZ1 := bget_2d_subrect hzH hzW hoH hoW hOutHiLe hBaseEnd hbz hbzT tz localZ hLocalZEq ch oy ox
      (Nat.le_trans (Nat.le_max_right _ _) hXLo) (Nat.lt_of_lt_of_le hXHi (Nat.min_le_right _ _))
    rw [hX1, hZ1]; rfl
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases strip2d_guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    simp only [Nat.mul_one] at hEffSome
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
    have hUnpack : ∃ srcReg cLo' cHi',
        ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false)) ∧
        (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
        resolve2DStripInput inMap loc inId { inDims with h := inHi - inLo, w := tileW }
          inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo', cHi') ∧
        classifyTask task = .neConv ∧
        validateDagNeConv hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo, w := tileW } { outDims with h := outHi - outLo, w := tileW }
          kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg = .ok (dst, stages) ∧
        cLo = (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        cHi = (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (kh = 3 → cLo < cHi ∧ cHi ≤ wFull) := by
      apply strip2d_ebind_g2 hBody1; clear hBody1; intro hKOk hHaloOk hB
      apply strip2d_ebind hB; clear hB; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hB
      apply strip2d_ebind_g hB; clear hB; intro hClsB hB
      have hCls : classifyTask task = .neConv := by cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
      apply strip2d_ebind hB; clear hB; rintro ⟨d', s'⟩ hConv hB
      have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hKOk
        rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
        rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
      rw [hIs3Eq] at hHaloOk hConv hB
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hB
        cases hB
        exact ⟨srcReg, cLo, cHi, Or.inl ⟨rfl, rfl, rfl, rfl⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv, rfl, rfl,
          fun hc => by cases hc⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte] at hB
        apply strip2d_ebind_g hB; clear hB; intro hNextOk hPure; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hNextOk
        exact ⟨srcReg, cLo', cHi', Or.inr ⟨rfl, rfl, rfl, rfl, hCropF⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv,
          rfl, rfl, fun _ => hNextOk⟩
    rcases hUnpack with ⟨srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
    rcases resolve2DStripInput_sound hInv hInH hInW hInHiLe hTileBounds hResIn with
      ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    rcases validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo, w := tileW })
        (outDims := { outDims with h := outHi - outLo, w := tileW }) (hx := 1) (vy := 1) (edgePad := false)
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩ (Or.inl rfl) (Or.inl rfl) hDwC hActV
        (by simpa only [Nat.mul_one] using hEff) hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    let cinW := if isDw then 1 else inDims.c
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let readLocal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inHi - inLo ∧ x < tileW then localSrc ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (kh * kw) + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw readGlobal weightAt biasAt ch.val r.val col.val)
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := fun ch oy ox =>
      act.eval (evalNeConvPixel (inHi - inLo) tileW cinW kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw
        readLocal weightAt biasAt ch.val oy.val ox.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act 1 1 false) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo, w := tileW } localOut := by
      rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
      exact ⟨dstBuf, hReadDst, fun ch oy ox => by
        rw [hDstElem ch oy ox]; dsimp only [localOut, readLocal]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]; rfl⟩
    have hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
      hKernel.elim Or.inl fun ⟨h1, h2, h3, h4, _⟩ => Or.inr ⟨h1, h2, h3, h4⟩
    have hColRanges : baseX ≤ (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') <
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ≤ baseX + tileW ∧
        (isCroppedOut = true →
          (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') = x0 ∧
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') = x1) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hCropCols⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte]
        have h3 := h3Cols rfl
        refine ⟨by split <;> rename_i h0 <;> simp only [beq_iff_eq] at h0 <;> omega, h3.1,
          by split <;> rename_i hw <;> simp only [beq_iff_eq] at hw <;> omega,
          fun hc => by rw [hCropF] at hc; cases hc⟩
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
      hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
      hEval, ?_, hDstV, hOuts', hDstM', fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    · unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
    · dsimp only [localOut, outT]
      have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
      let localSrcT : Tensor UInt16 { inDims with h := inHi - inLo, w := tileW } := localSrc
      let localSrc' : Tensor UInt16 { inDims with h := inHi - inLo, w := baseX + tileW - baseX } :=
        hTileSub.symm ▸ localSrcT
      have hEqConv := strip2d_neConv_eval_eq (inX0 := baseX) (inX1 := baseX + tileW)
        (cLo := cLo') (cHi := cHi') (cinW := cinW) (isDw := isDw) t localSrc'
        (weightAt := weightAt) (biasAt := biasAt)
        hInH hInW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
        ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo
        (fun c ly lx h1 h2 => by
          have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
              (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
              (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
          dsimp only [localSrc']
          rw [hCast hTileSub.symm localSrcT lx]
          exact hLocalSrcEq c ly ⟨lx.val, by have := lx.isLt; omega⟩ h1 h2)
        ch.val oy.val ox.val oy.isLt (hTileSub.symm ▸ ox.isLt) ⟨hXLo, hXHi⟩
      apply congrArg act.eval
      have hReadEq : (fun ch' y' x' =>
            if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < baseX + tileW - baseX then
              localSrc' ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) = readLocal := by
        funext ch' y' x'; dsimp only [readLocal, localSrc']
        have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
            (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }),
            (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w2 then
              (hw ▸ lt) ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) =
            (if hc : ch' < inDims.c ∧ y' < inHi - inLo ∧ x' < w1 then
              lt ⟨ch', hc.1⟩ ⟨y', hc.2.1⟩ ⟨x', hc.2.2⟩
            else 0x0000) := fun hw _ => by subst hw; rfl
        exact hCast hTileSub.symm localSrcT
      rw [hReadEq, hTileSub] at hEqConv
      exact hEqConv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validate2DStripNodeTask] at hBody
    rcases strip2d_guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩
    rcases hNdV with ⟨hc0, _, _, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    have hUnpack : ∃ srcReg cLo' cHi',
        ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false)) ∧
        (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
        resolve2DStripInput inMap loc inId { inDims with h := inHi - inLo, w := tileW }
          inLo inHi inX0 inX1 x0 x1 isCroppedOut taskId = .ok (srcReg, cLo', cHi') ∧
        classifyTask task = .neConv ∧
        validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo, w := tileW } { outDims with h := outHi - outLo, w := tileW }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg = .ok (dst, stages) ∧
        cLo = (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        cHi = (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (kh = 3 → cLo < cHi ∧ cHi ≤ wFull) := by
      apply strip2d_ebind_g2 hBody1; clear hBody1; intro hKOk hHaloOk hB
      apply strip2d_ebind hB; clear hB; rintro ⟨srcReg, cLo', cHi'⟩ hResIn hB
      apply strip2d_ebind_g hB; clear hB; intro hClsB hB
      have hCls : classifyTask task = .neConv := by cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
      apply strip2d_ebind hB; clear hB; rintro ⟨d', s'⟩ hConv hB
      have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1 ∧ isCroppedOut = false) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hKOk
        rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      have hIs3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
        rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> rfl
      rw [hIs3Eq] at hHaloOk hConv hB
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hB
        cases hB
        exact ⟨srcReg, cLo, cHi, Or.inl ⟨rfl, rfl, rfl, rfl⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv, rfl, rfl,
          fun hc => by cases hc⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte] at hB
        apply strip2d_ebind_g hB; clear hB; intro hNextOk hPure; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hNextOk
        exact ⟨srcReg, cLo', cHi', Or.inr ⟨rfl, rfl, rfl, rfl, hCropF⟩, of_decide_eq_true hHaloOk, hResIn, hCls, hConv,
          rfl, rfl, fun _ => hNextOk⟩
    rcases hUnpack with ⟨srcReg, cLo', cHi', hKernel, hHalo, hResIn, hCls, hConv, rfl, rfl, h3Cols⟩
    rcases resolve2DStripInput_sound hInv hInH hInW hInHiLe hTileBounds hResIn with
      ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd, hCropCols, t, localSrc, htLookup, hSrcM, hLocalSrcEq⟩
    rcases evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t with ⟨outT, hEvalQ⟩
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
    have hKernelPlain : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
      hKernel.elim Or.inl fun ⟨h1, h2, h3, h4, _⟩ => Or.inr ⟨h1, h2, h3, h4⟩
    have hTileSub : baseX + tileW - baseX = tileW := Nat.add_sub_cancel_left baseX tileW
    rcases strip2d_evalNeConvQuantTensor_2d_eq (inX0 := baseX) (inX1 := baseX + tileW) (cLo := cLo') (cHi := cHi')
        (hTileSub.symm ▸ localSrc) hInH hInW hOutH hOutW ⟨hOutLoHi, hOutHiLe⟩ (hInH.symm ▸ hInHiLe)
        ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hBaseEnd⟩ hKernelPlain hHalo
        (fun c ly lx h1 h2 => by
          have hCast : ∀ {w1 w2 : Nat} (hw : w1 = w2)
              (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 }) (lx' : Fin w2),
              (hw ▸ lt) c ly lx' = lt c ly ⟨lx'.val, hw.symm ▸ lx'.isLt⟩ := fun hw _ _ => by subst hw; rfl
          rw [hCast hTileSub.symm localSrc lx]
          exact hLocalSrcEq c ly ⟨lx.val, by have := lx.isLt; omega⟩ h1 h2) hEvalQ with
      ⟨localOutRaw, hEvalLocalRaw, hLocalOutRawEq⟩
    have hCastEval : ∀ {w1 w2 : Nat} (hw : w1 = w2)
        (lt : Tensor UInt16 { inDims with h := inHi - inLo, w := w1 })
        (lo : Tensor UInt16 { outDims with h := outHi - outLo, w := w2 }),
        evalNeConvQuantTensor { inDims with h := inHi - inLo, w := w2 }
          { outDims with h := outHi - outLo, w := w2 }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act (hw ▸ lt) = some lo →
        evalNeConvQuantTensor { inDims with h := inHi - inLo, w := w1 }
          { outDims with h := outHi - outLo, w := w1 }
          kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act lt = some (hw.symm ▸ lo) := by
      intro w1 w2 hw _ _ hE; subst hw; exact hE
    let localOut : Tensor UInt16 { outDims with h := outHi - outLo, w := tileW } := hTileSub ▸ localOutRaw
    have hEvalLocal : evalNeConvQuantTensor { inDims with h := inHi - inLo, w := tileW }
        { outDims with h := outHi - outLo, w := tileW }
        kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act localSrc = some localOut :=
      hCastEval hTileSub.symm localSrc localOutRaw hEvalLocalRaw
    rcases validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo, w := tileW })
        (outDims := { outDims with h := outHi - outLo, w := tileW })
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hTileWPos⟩ hActV hEvalLocal hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    have hColRanges : baseX ≤ (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') ∧
        (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') <
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ∧
        (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') ≤ baseX + tileW ∧
        (isCroppedOut = true →
          (if kh == 3 then (if cLo' == 0 then 0 else cLo' + 1) else cLo') = x0 ∧
          (if kh == 3 then (if cHi' == wFull then wFull else cHi' - 1) else cHi') = x1) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hCropF⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCLo'Ge, hCLo'Hi, hCHi'Le, hCropCols⟩
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte]
        have h3 := h3Cols rfl
        refine ⟨by split <;> rename_i h0 <;> simp only [beq_iff_eq] at h0 <;> omega, h3.1,
          by split <;> rename_i hw <;> simp only [beq_iff_eq] at hw <;> omega,
          fun hc => by rw [hCropF] at hc; cases hc⟩
    refine ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW,
      hColRanges.1, hColRanges.2.1, hColRanges.2.2.1, hColRanges.2.2.2,
      hEval, ?_, hDstV, hOuts', hDstM, fun ch oy ox hXLo hXHi => ?_, hOutPres, hFrame⟩
    · unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
    · have hCastOut : ∀ {w1 w2 : Nat} (hw : w1 = w2)
          (lo : Tensor UInt16 { outDims with h := outHi - outLo, w := w1 }) (ox' : Fin w2),
          (hw ▸ lo) ch oy ox' = lo ch oy ⟨ox'.val, hw.symm ▸ ox'.isLt⟩ := fun hw _ _ => by subst hw; rfl
      rw [show localOut ch oy ox = localOutRaw ch oy ⟨ox.val, hTileSub.symm ▸ ox.isLt⟩ from
        hCastOut hTileSub localOutRaw ox]
      exact hLocalOutRawEq ch oy ⟨ox.val, hTileSub.symm ▸ ox.isLt⟩ hXLo hXHi
  | _ =>
    dsimp only [validate2DStripNodeTask] at hBody
    exact False.elim (strip2d_ebind_g2 hBody fun _ _ h => by cases h)

private theorem strip2DLoc_mem_toLiveLoc {loc : Strip2DLiveLocMap}
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) :
    (v, reg, d, false) ∈ strip2DLocToLiveLoc loc :=
  List.mem_map.mpr ⟨(v, reg, d, rLo, rHi, cLo, cHi), hm, rfl⟩

private theorem strip2D_checkDisjointAll_mem {dst : MemRegion} {dstD : TensorDims}
    {taskId : Nat} {loc : Strip2DLiveLocMap}
    (h : checkDisjointAll dst dstD taskId (strip2DLocToLiveLoc loc) = .ok ())
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) :
    regionDisjointFromWrite dst dstD reg d = true :=
  checkDisjointAll_elim h v reg d false (strip2DLoc_mem_toLiveLoc hm)

private theorem strip2D_checkStageDisjointAll_mem {stages : List L2Range}
    {taskId : Nat} {loc : Strip2DLiveLocMap}
    (h : checkStageDisjointAll stages taskId (strip2DLocToLiveLoc loc) = .ok ())
    {v : ValueId} {reg : MemRegion} {d : TensorDims} {rLo rHi cLo cHi : Nat}
    (hm : (v, reg, d, rLo, rHi, cLo, cHi) ∈ loc) (hL2 : reg.target = .l2) :
    ∀ r ∈ stages, r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true :=
  checkStageDisjointAll_elim h v reg d false (strip2DLoc_mem_toLiveLoc hm) hL2

private theorem output2DMatch_after_step
    {out0 : ValidatedSurface} {fullOutDims dstD : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {dst : MemRegion} {st st' : ProgState}
    {y0 y1 x0 x1 outLo outHi cLo cHi : Nat} {isOut : Bool}
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hOutPres : OutputsPreservedOutside out0 dst dstD st st')
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX01 : x0 < x1) (hX1Le : x1 ≤ fullOutDims.w)
    (hX0Mod : x0 % 32 = 0) (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hGate : if isOut then
        outLo = y0 ∧ outHi = y1 ∧ cLo = x0 ∧ cHi = x1 ∧
        dstD = { fullOutDims with h := y1 - y0, w := x1 - x0 } ∧
        dst = output2DSurfRegion out0 fullOutDims y0 x0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) :
    Output2DMatch out0 fullOutDims tOut x0 x1 y0 st' := by
  rcases hOutPrev with ⟨y, hyEq, hPrev⟩
  rcases hOuts' with ⟨y', hy'Eq⟩
  refine ⟨y', hy'Eq, fun ch r col hCond => ?_⟩
  cases isOut with
  | false =>
    have hEq := hOutPres.2.1 hGate
    rw [hyEq, hy'Eq] at hEq
    have hYEq : y' = y := (Prod.mk.inj (Array.singleton_inj.mp hEq)).2
    subst hYEq; exact hPrev ch r col hCond
  | true =>
    rcases hGate with ⟨_, _, _, _, hDEq, hDstEq⟩
    subst hDEq; subst hDstEq
    have hOutside : ¬(y0 ≤ r.val ∧ r.val < y1 ∧ x0 ≤ col.val ∧ col.val < x1) := by
      rcases hCond with hltX0 | ⟨_, _, hltY0⟩ <;> omega
    rcases strip2d_output2DSurfRegion_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le hX01 hX1Le hX0Mod hXEdge
      r.isLt col.isLt hOutside with ⟨hCoord, hRow⟩
    unfold elem
    rw [hOutPres.2.2 y y' hyEq hy'Eq (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val) hCoord hRow]
    exact hPrev ch r col hCond

private theorem validate2DStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : Strip2DLiveLocMap} {st : ProgState}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX1Le : x1 ≤ fullOutDims.w) (hX0Mod : x0 % 32 = 0)
    (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hVal : validate2DStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi loc = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv' inMap loc' st' ∧
      Output2DMatch out0 fullOutDims tOut x0 x1 y0 st' := by
  unfold validate2DStripStep at hVal
  apply strip2d_ebind_g hVal; clear hVal; intro hNodupB hVal
  apply strip2d_ebind hVal; clear hVal; rintro ⟨dst, stages, cLo, cHi⟩ hBody hTail
  dsimp only at hTail
  have hGate :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧ cLo = x0 ∧ cHi = x1 ∧
        { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 } =
          { fullOutDims with h := y1 - y0, w := x1 - x0 } ∧
        dst = output2DSurfRegion out0 fullOutDims y0 x0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      (do
        let liveLoc := strip2DLocToLiveLoc loc
        checkDisjointAll dst { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 } taskId liveLoc
        checkStageDisjointAll stages taskId liveLoc
        pure ((nd.outId, dst, { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 }, outLo, outHi, cLo, cHi) ::
          (loc.filter fun e => lastUse e.1 > localIdx))) = .ok loc' := by
    cases hIsOut : (nd.outId == descOutId) with
    | true =>
      simp only [hIsOut, ↓reduceIte] at hTail ⊢
      apply strip2d_ebind_g3 hTail; clear hTail; intro hBand hDimsB hRegB hTail
      simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      rcases hBand with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h2, h3, h4, of_decide_eq_true hDimsB, of_decide_eq_true hRegB⟩, hTail⟩
    | false =>
      simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      apply strip2d_ebind_g hTail; clear hTail; intro hNotOut hTail
      exact ⟨(fun a sp hEq => by rw [hEq] at hNotOut; cases hNotOut), hTail⟩
  rcases hGate with ⟨hOutGate, hTail⟩
  apply strip2d_ebind2 hTail; clear hTail; intro ⟨⟩ ⟨⟩ hDisjAll hStageAll hPure; cases hPure
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  rcases validate2DStripNodeTask_sound hTileBounds hNodupB hNdV hInv hBody with
    ⟨outT, localOut, st', hOutLoHi, hOutHiLe, hOutH, hOutW, hCLoGe, hCLoHi, hCHiLe, hCropCols,
     hEval, hStep, hDstV, hOuts', hDstM, hLocalOutEq, hOutPres, hFrame⟩
  have hInPres : Strip2DInputMatch hFull wFull ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) inMap st' := by
    intro v surf d hm
    rcases hInv.2.1 v surf d hm with ⟨hc, hh, hw, t, htLookup, hRead⟩
    have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htLookup; cases htLookup
    refine ⟨hc, hh, hw, t, ?_, ?_⟩
    · unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup]
    · simp only [ProgState.readBuf, hOutPres.1] at hRead ⊢; exact hRead
  have hLocPres : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1
      ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) inMap
      ((nd.outId, dst, { nd.outDims with h := outHi - outLo, w := if (nd.outId == descOutId) = true then x1 - x0 else inX1 - inX0 }, outLo, outHi, cLo, cHi) ::
        (loc.filter fun e => lastUse e.1 > localIdx)) st' := by
    refine ⟨hOuts', hInPres, fun v reg d rLo rHi cLo' cHi' hm => ?_⟩
    rcases List.mem_cons.mp hm with hHead | hTailMem
    · cases hHead
      refine ⟨hOutLoHi, hOutHiLe, ?_, hCLoHi, ?_, hDstV,
        nd.outDims, outT, localOut, (if (nd.outId == descOutId) = true then x0 else inX0),
        hOutH, hOutW, rfl, rfl, ?_, ?_, ?_, hDstM, hLocalOutEq⟩
      · cases hIsO : (nd.outId == descOutId) <;> simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCLoGe ⊢ <;> omega
      · cases hIsO : (nd.outId == descOutId) <;> simp only [hIsO, Bool.false_eq_true, ↓reduceIte] at hCHiLe ⊢ <;> omega
      · cases hIsO : (nd.outId == descOutId) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · cases hIsO : (nd.outId == descOutId)
        · exact Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte], by simp only [Bool.false_eq_true, ↓reduceIte]⟩
        · exact Or.inr ⟨by simp only [↓reduceIte], by simp only [↓reduceIte], (hCropCols hIsO).1, (hCropCols hIsO).2⟩
      · unfold lookupDagVal; simp only [beq_self_eq_true, ↓reduceIte]
    · have hmOld := (List.mem_filter.mp hTailMem).1
      rcases hInv.2.2 v reg d rLo rHi cLo' cHi' hmOld with
        ⟨h1, h2, h3, h4, h5, hRegV, fullD', t', localT', baseX', hFH', hFW', hDC', hDH', hBE', hBC', htLookup', hRegM', hLEq'⟩
      have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htLookup'; cases htLookup'
      refine ⟨h1, h2, h3, h4, h5, hRegV, fullD', t', localT', baseX', hFH', hFW', hDC', hDH', hBE', hBC', ?_,
        hFrame reg d localT' hRegV hRegM'
          (strip2D_checkDisjointAll_mem hDisjAll hmOld)
          (strip2D_checkStageDisjointAll_mem hStageAll hmOld), hLEq'⟩
      unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup']
  exact ⟨_, st', hEval, hStep, domExt_cons hDom nd.outId nd.outDims outT, hLocPres,
    output2DMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hTileBounds.2.1 hX1Le hX0Mod hXEdge hOutGate⟩

theorem strip2d_validate2DStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks : Nat}
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hX1Le : x1 ≤ fullOutDims.w) (hX0Mod : x0 % 32 = 0)
    (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    {taskId localIdx : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nodes : List DagAneNode} {tasks : List DecodedTask} {ivs : List ((Nat × Nat) × (Nat × Nat))}
    {loc locFinal : Strip2DLiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnv inMap loc st)
    (hOutPrev : Output2DMatch out0 fullOutDims tOut x0 x1 y0 st)
    (hVal : validate2DStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull inX0 inX1 x0 x1 y0 y1 totalTasks taskId localIdx nodes tasks ivs loc = .ok locFinal) :
    ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
      Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
      Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 vEnvFinal inMap locFinal stFinal ∧
      Output2DMatch out0 fullOutDims tOut x0 x1 y0 stFinal := by
  induction nodes generalizing taskId localIdx sEnv vEnv tasks ivs loc st with
  | nil =>
    cases tasks <;> cases ivs <;> first | (cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv, hOutPrev⟩) | cases hVal
  | cons nd nds ih =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    cases ivs with | nil => cases hVal | cons iv ivs =>
    rcases iv with ⟨⟨outLo, outHi⟩, ⟨inLo, inHi⟩⟩; rcases hNodesV with ⟨hndV, hrestV⟩
    apply strip2d_ebind hVal; clear hVal; intro loc' hStepVal hRestVal
    rcases validate2DStripStep_sound hTileBounds hY01 hY1Le hX1Le hX0Mod hXEdge hndV hDom hInv hOutPrev hStepVal with
      ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩
    rcases ih hrestV hDom' hInv' hOutPrev' hRestVal with ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩
    exact ⟨vEnvF, stF, by simp only [evalDagNodes, hEv1, hEvRest],
      by simp only [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩

-- ============================================================================
-- 4. Row Loop, Column Loop & Top-Level `validate2DStripDagHwx_sound`
-- ============================================================================

end Vane.Proofs
