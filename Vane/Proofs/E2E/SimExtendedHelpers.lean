module

public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel
public import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
public import Vane.Proofs.E2E.SimExtendedHelpers.Expand
public import Vane.Proofs.E2E.SimExtendedHelpers.GatherSlices
import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers (`Vane.Proofs.E2E.SimExtendedHelpers`)

`emitGatherAxis4D_sim`, `emitPackedRank5Collapse4D_sim`, and `emitPatchifyPackStages_sim`; earlier helpers live in `Vane.Proofs.E2E.SimExtendedHelpers.{StateRel,MaterializeCoords,Expand,GatherSlices}`, re-exported here so downstream importers need no changes.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem emitGatherAxis4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w ax4 : Nat}
    {idxs : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitGatherAxis4D baseName inVid c h w ax4 idxs nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax4 < 4)
    (hNe : idxs ≠ [])
    (hAx0Len : ax4 = 0 → idxs.length = 1)
    (hBounds : ∀ sel ∈ idxs, sel < ([1, c, h, w] : List Nat).getD ax4 0)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    let outSh := ([1, c, h, w] : List Nat).set ax4 idxs.length
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let ciIn := if ax4 = 1 then idxs.getD ci 0 else ci
        let hiIn := if ax4 = 2 then idxs.getD hi 0 else hi
        let wiIn := if ax4 = 3 then idxs.getD wi 0 else wi
        ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd tv.shape),
          y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
  have hKPos : 0 < idxs.length := by
    cases idxs with
    | nil => exact absurd rfl hNe
    | cons _ _ => exact Nat.zero_lt_succ _
  unfold emitGatherAxis4D at hEmit
  by_cases hAx0 : ax4 = 0
  · subst hAx0
    simp only [beq_self_eq_true, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hL1 := hAx0Len rfl
    refine ⟨tv, envCore, Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, hCore,
      (fun _ _ => rfl), (fun _ _ => rfl), (by rw [hTvSh, hL1]; rfl), ?_⟩
    intro ci hi wi _ _ _ ciIn hiIn wiIn h1 h2
    dsimp only [ciIn, hiIn, wiIn] at h2 ⊢
    simp only [hL1]; rfl
  · have hAx0F : (ax4 == 0) = false := beq_false_of_ne hAx0
    simp only [hAx0F, Bool.false_eq_true, ↓reduceIte] at hEmit
    by_cases hAx3 : ax4 = 3
    · subst hAx3
      simp only [beq_self_eq_true, ↓reduceIte] at hEmit
      cases hRun : contiguousRun? idxs with
      | some p =>
        rcases p with ⟨s, len⟩
        rw [hRun] at hEmit
        obtain ⟨rfl, hLenPos, hRunAt⟩ := contiguousRun?_props idxs s len hRun
        have hEndLe : s + idxs.length ≤ w := by
          have hLast : idxs.getD (idxs.length - 1) 0 = s + (idxs.length - 1) := hRunAt (idxs.length - 1) (by omega)
          have hMem : idxs[idxs.length - 1]'(by omega) ∈ idxs := List.getElem_mem _
          have hLtW : idxs[idxs.length - 1]'(by omega) < w := by
            simpa using hBounds _ hMem
          have hEq : idxs.getD (idxs.length - 1) 0 = idxs[idxs.length - 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idxs.length - 1 < idxs.length)]
          omega
        by_cases hAl : s % 32 = 0
        · simp only [hAl, beq_self_eq_true, ↓reduceIte] at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
          obtain ⟨y, hSl, hYSh, hYData⟩ :=
            evalSlice_4d_axis hc hh hw (Or.inr (Or.inr rfl)) hLenPos hEndLe tv hTvSh
          have hNd := evalNode_slice_4d envCore s!"{baseName}_gwsl" #[0, 0, 0, s] #[1, c, h, s + idxs.length]
            inVid nextVid [1, c, h, idxs.length] tv y hCore hSl hYSh
          refine ⟨y, Env.set envCore nextVid (liftFp16Tensor y), Nat.le_succ _, Nat.lt_succ_self _,
            ?_, by simp [evalNodes, hNd], Env.set_eq _ _ _,
            (fun v hv => Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)),
            (fun v hv => Env.set_ne envCore nextVid _ v (by omega)), hYSh, ?_⟩
          · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
          · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
            dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt wi hWi
            have h2' : flatIndex [1, c, h, w] [0, ci, hi, s + wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, hi, idxs.getD wi 0], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, hi, s + wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
        · have hAlF : (s % 32 == 0) = false := beq_false_of_ne hAl
          simp only [hAlF, Bool.false_eq_true, ↓reduceIte] at hEmit
          cases hEm1 : emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid with
          | mk nv1' p1 =>
            rcases p1 with ⟨vTr, tr1Nds⟩
            cases hEm2 : emitChunkedTransposeHW s!"{baseName}_gwt2" nv1' c idxs.length h (nv1' + 1) with
            | mk nv2' p2 =>
              rcases p2 with ⟨outV, tr2Nds⟩
              rw [hEm1, hEm2] at hEmit; cases hEmit
              obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc hh hw tv hTvSh
              obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ :=
                evalSlice_4d_axis hc hw hh (Or.inr (Or.inl rfl)) hLenPos hEndLe tTr hTrSh
              obtain ⟨tOut, hOutEv, hOutSh, hOutData⟩ := evalTranspose_0132_4d_h hc hLenPos hh tSl hSlSh
              obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
                emitChunkedTransposeHW_sim hEm1 hc hh hw hVidLt hCore hTvSh hTrEv
              let envAfter1 := Env.set envMid1 vTr (liftFp16Tensor tTr)
              have hSlNd := evalNode_slice_4d envAfter1 s!"{baseName}_gwsl" #[0, 0, s, 0] #[1, c, s + idxs.length, h]
                vTr (vTr + 1) [1, c, idxs.length, h] tTr tSl (Env.set_eq _ _ _) hSlEv hSlSh
              let envAfterSl := Env.set envAfter1 (vTr + 1) (liftFp16Tensor tSl)
              obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
                emitChunkedTransposeHW_sim hEm2 hc hLenPos hh (Nat.lt_succ_self (vTr + 1))
                  (Env.set_eq envAfter1 (vTr + 1) _) hSlSh hOutEv
              refine ⟨tOut, Env.set envMid2 outV (liftFp16Tensor tOut), by omega, Nat.lt_succ_self _,
                ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hOutSh, ?_⟩
              · intro nd hMem a
                rcases List.mem_append.mp hMem with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact hNoL1 nd hm1 a
                  · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
                · exact hNoL2 nd hm3 a
              · rw [List.append_assoc, evalNodes_append, hEv1, Option.bind_some]
                simp only [List.singleton_append, evalNodes]
                dsimp only [envAfter1] at hSlNd; rw [hSlNd]; exact hEv2
              · intro v hv
                rw [Env.set_ne envMid2 outV _ v (by omega), hLo2 v (by omega),
                    Env.set_ne envAfter1 (vTr + 1) _ v (by omega)]
                dsimp only [envAfter1]
                rw [Env.set_ne envMid1 vTr _ v (by omega), hLo1 v hv]
              · intro v hv
                rw [Env.set_ne envMid2 outV _ v (by omega), hHi2 v (by omega),
                    Env.set_ne envAfter1 (vTr + 1) _ v (by omega)]
                dsimp only [envAfter1]
                rw [Env.set_ne envMid1 vTr _ v (by omega), hHi1 v (by omega)]
              · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
                have hAt := hRunAt wi hWi
                have h2' : flatIndex [1, c, h, w] [0, ci, hi, s + wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
                have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, hi, idxs.getD wi 0], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex [1, c, h, w] [0, ci, hi, s + wi], h2'⟩ := by
                  apply Fin.ext; dsimp only; rw [hAt]
                rw [hEqIn]
                have hSlLt : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSl.shape :=
                  hSlSh ▸ flatIndex_4d_lt' hCi hWi hHi
                have hTrLt : flatIndex [1, c, w, h] [0, ci, s + wi, hi] < shapeProd tTr.shape :=
                  hTrSh ▸ flatIndex_4d_lt' hCi (by omega) hHi
                change tOut.data ⟨flatIndex [1, c, h, idxs.length] [0, ci, hi, wi], h1⟩ = _
                rw [hOutData ci hi wi hCi hHi hWi h1 hSlLt]
                have hSlStep := hSlData ci wi hi hCi hWi hHi hSlLt hTrLt
                simp only [List.set, ite_eq_right (by decide : (2 : Nat) ≠ 1),
                  ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at hSlStep
                rw [hSlStep, hTrData ci (s + wi) hi hCi (by omega) hHi hTrLt h2']
      | none =>
        rw [hRun] at hEmit
        cases hEm1 : emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid with
        | mk nv1' p1 =>
          rcases p1 with ⟨vTr, tr1Nds⟩
          cases hEmSl : emitGatherSlices4D baseName vTr [1, c, w, h] 2 idxs nv1' with
          | mk nv2' pSl =>
            rcases pSl with ⟨slVids, slNds⟩
            rw [hEm1, hEmSl] at hEmit; dsimp only at hEmit
            obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc hh hw tv hTvSh
            obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
              emitChunkedTransposeHW_sim hEm1 hc hh hw hVidLt hCore hTvSh hTrEv
            let envAfter1 := Env.set envMid1 vTr (liftFp16Tensor tTr)
            obtain ⟨ts, envAfterSl, hTLen, hNv2, hVLen, hNoLSl, hEvSl, hLuSl, hLoSl, hHiSl, hAtSl⟩ :=
              emitGatherSlices4D_sim hEmSl hc hw hh (Or.inr rfl) hBounds (Nat.lt_succ_self vTr)
                (Env.set_eq envMid1 vTr _) hTrSh
            -- Combine single-slice vs multi-slice concat into uniform postcondition for `vSel`
            have hTail : ∀ (nv3 vSel : Nat) (catNds : List (IRNode CoreOp))
                (tSel : TensorVal UInt16) (envAfterCat : Env CoreQuantScalar),
                (let (nv4, outV, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c idxs.length h nv3
                 (nv4, outV, tr1Nds ++ slNds ++ catNds ++ tr2Nds)) = (nv1, outVid, nds) →
                nv2' ≤ nv3 → vSel < nv3 →
                (∀ nd ∈ catNds, ∀ a, nd.op ≠ .lut a) →
                evalNodes onnxCoreQuantSem envAfterSl catNds = some envAfterCat →
                envAfterCat vSel = some (liftFp16Tensor tSel) →
                (∀ v, v < nv2' → envAfterCat v = envAfterSl v) →
                (∀ v, nv3 ≤ v → envAfterCat v = envAfterSl v) →
                tSel.shape = [1, c, idxs.length, h] →
                (∀ (ci wi hi : Nat), ci < c → wi < idxs.length → hi < h →
                  ∀ (hA : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSel.shape)
                    (hB : flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi] < shapeProd tTr.shape),
                    tSel.data ⟨flatIndex [1, c, idxs.length, h] [0, ci, wi, hi], hA⟩ =
                      tTr.data ⟨flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi], hB⟩) →
                let outSh := ([1, c, h, w] : List Nat).set 3 idxs.length
                ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
                  nextVid ≤ nv1 ∧ outVid < nv1 ∧
                  (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
                  evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
                  envCore' outVid = some (liftFp16Tensor y) ∧
                  (∀ v, v < nextVid → envCore' v = envCore v) ∧
                  (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
                  y.shape = outSh ∧
                  ∀ (ci hi wi : Nat),
                    ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
                    let ciIn := if 3 = 1 then idxs.getD ci 0 else ci
                    let hiIn := if 3 = 2 then idxs.getD hi 0 else hi
                    let wiIn := if 3 = 3 then idxs.getD wi 0 else wi
                    ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
                      (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd tv.shape),
                      y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
                        tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
              intro nv3 vSel catNds tSel envAfterCat hEmFinal hLe3 hVSelLt hNoLCat hEvCat
                hCoreSel hLoCat hHiCat hSelSh hSelData
              cases hEm2 : emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c idxs.length h nv3 with
              | mk nv4 p4 =>
                rcases p4 with ⟨outV, tr2Nds⟩
                rw [hEm2] at hEmFinal
                rcases Prod.mk.inj hEmFinal with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
                obtain ⟨tOut, hOutEv, hOutSh, hOutData⟩ := evalTranspose_0132_4d_h hc hKPos hh tSel hSelSh
                obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
                  emitChunkedTransposeHW_sim hEm2 hc hKPos hh hVSelLt hCoreSel hSelSh hOutEv
                refine ⟨tOut, Env.set envMid2 outV (liftFp16Tensor tOut), by omega, Nat.lt_succ_self _,
                  ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hOutSh, ?_⟩
                · intro nd hMem a
                  rcases List.mem_append.mp hMem with hm123 | hm4
                  · rcases List.mem_append.mp hm123 with hm12 | hm3
                    · rcases List.mem_append.mp hm12 with hm1 | hm2
                      · exact hNoL1 nd hm1 a
                      · exact hNoLSl nd hm2 a
                    · exact hNoLCat nd hm3 a
                  · exact hNoL2 nd hm4 a
                · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1, Option.bind_some,
                      hEvSl, Option.bind_some, hEvCat, Option.bind_some, hEv2]
                · intro v hv
                  rw [Env.set_ne envMid2 outV _ v (by omega), hLo2 v (by omega), hLoCat v (by omega),
                      hLoSl v (by omega), Env.set_ne envMid1 vTr _ v (by omega), hLo1 v hv]
                · intro v hv
                  rw [Env.set_ne envMid2 outV _ v (by omega), hHi2 v (by omega), hHiCat v (by omega),
                      hHiSl v (by omega), Env.set_ne envMid1 vTr _ v (by omega), hHi1 v (by omega)]
                · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                  dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1),
                    ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
                  have hSelLt : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSel.shape :=
                    hSelSh ▸ flatIndex_4d_lt' hCi hWi hHi
                  have hLtW : idxs.getD wi 0 < w := by
                    have hEq : idxs.getD wi 0 = idxs[wi]'hWi := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWi]
                    rw [hEq]; simpa using hBounds _ (List.getElem_mem _)
                  have hTrLt : flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi] < shapeProd tTr.shape :=
                    hTrSh ▸ flatIndex_4d_lt' hCi hLtW hHi
                  change tOut.data ⟨flatIndex [1, c, h, idxs.length] [0, ci, hi, wi], h1⟩ = _
                  rw [hOutData ci hi wi hCi hHi hWi h1 hSelLt,
                      hSelData ci wi hi hCi hWi hHi hSelLt hTrLt]
                  exact hTrData ci (idxs.getD wi 0) hi hCi hLtW hHi hTrLt h2
            cases hVids : slVids with
            | nil => simp [hVids] at hVLen; omega
            | cons sv0 svRest =>
              cases svRest with
              | nil =>
                rw [hVids] at hEmit; dsimp only at hEmit
                have hLen1 : idxs.length = 1 := by simp [hVids] at hVLen; omega
                cases hTs : ts with
                | nil => simp [hTs] at hTLen; omega
                | cons t0 tRest =>
                  cases tRest with
                  | cons _ _ => simp [hTs] at hTLen; omega
                  | nil =>
                    have hEv0 : envAfterSl sv0 = some (liftFp16Tensor t0) := by
                      rw [hVids, hTs] at hLuSl
                      unfold lookupAll at hLuSl
                      cases hG : envAfterSl sv0 with
                      | none => rw [hG] at hLuSl; cases hLuSl
                      | some v0 =>
                        rw [hG] at hLuSl; simp [lookupAll] at hLuSl; rw [hLuSl]
                    have hSv0Lt : sv0 < nv2' := by
                      cases idxs with
                      | nil => cases hNe rfl
                      | cons _ r =>
                        cases r with
                        | cons _ _ => simp at hLen1
                        | nil =>
                          simp only [emitGatherSlices4D] at hEmSl
                          rcases Prod.mk.inj hEmSl with ⟨rfl, hEm'⟩
                          rcases Prod.mk.inj hEm' with ⟨hVEq, _⟩
                          rw [hVids] at hVEq
                          have hEq := (List.cons.inj hVEq).1
                          subst hEq; exact Nat.lt_succ_self _
                    obtain ⟨hT0Sh, hT0Data⟩ := hAtSl 0 (by omega)
                    subst hTs
                    simp only [List.getElem_cons_zero, ↓reduceIte,
                      ite_eq_right (by decide : (2 : Nat) ≠ 1)] at hT0Sh hT0Data
                    apply hTail nv2' sv0 [] t0 envAfterSl hEmit (Nat.le_refl _) hSv0Lt
                      (fun _ h => by cases h) rfl hEv0 (fun _ _ => rfl) (fun _ _ => rfl)
                      (by rw [hT0Sh, hLen1]; rfl)
                    intro ci wi hi hCi hWi hHi hA hB
                    have hWi0 : wi = 0 := by omega
                    subst hWi0
                    have hGet0 : idxs.getD 0 0 = idxs[0]'(by omega) := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < idxs.length)]
                    have hB' : flatIndex [1, c, w, h] [0, ci, idxs[0]'(by omega), hi] < shapeProd tTr.shape := by
                      rw [← hGet0]; exact hB
                    have hEqB : (⟨flatIndex [1, c, w, h] [0, ci, idxs.getD 0 0, hi], hB⟩ : Fin (shapeProd tTr.shape)) =
                        ⟨flatIndex [1, c, w, h] [0, ci, idxs[0]'(by omega), hi], hB'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq : t0.shape = [1, c, idxs.length, h] := by rw [hT0Sh, hLen1]; rfl
                    have hA' : flatIndex t0.shape [0, ci, 0, hi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, ci, 0, hi] =
                          flatIndex [1, c, idxs.length, h] [0, ci, 0, hi] := by rw [hShEq]
                      rw [hIdx]; exact hA
                    have hEqIdx : (⟨flatIndex [1, c, idxs.length, h] [0, ci, 0, hi], hA⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, ci, 0, hi], hA'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]; rfl
                    rw [hEqIdx]
                    exact hT0Data ci 0 hi (by rw [hT0Sh]; exact hCi) (by rw [hT0Sh]; exact Nat.zero_lt_one)
                      (by rw [hT0Sh]; exact hHi) hA' hB'
              | cons sv1 svRest2 =>
                rw [hVids] at hEmit; dsimp only at hEmit
                have hTsNe : ts ≠ [] := by intro h; subst h; simp at hTLen; omega
                have hShAll : ∀ t ∈ ts, t.shape = ([1, c, w, h] : List Nat).set 2 1 := by
                  intro t ht
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                  exact (hAtSl j (by omega)).1
                obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ :=
                  evalConcat_4d_unit_slices hc hw hh (Or.inr rfl) hTsNe hShAll
                have hCatSh' : tCat.shape = [1, c, idxs.length, h] := by rw [hCatSh, hTLen]; rfl
                have hCatNd : evalNode onnxCoreQuantSem envAfterSl {
                    name := s!"{baseName}_gwcat", op := .concat 2,
                    inputs := (sv0 :: sv1 :: svRest2).toArray,
                    outputs := #[(nv2', { shape := #[1, c, idxs.length, h], dtype := .fp16 })]
                  } = some (Env.set envAfterSl nv2' (liftFp16Tensor tCat)) := by
                  apply evalSingleOutputNode_sem onnxCoreQuantSem envAfterSl _ (ts.map liftFp16Tensor) nv2' _ tCat rfl
                  · simpa [hVids] using hLuSl
                  · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                      evalConcat_liftFp16Tensor hCatEv]
                  · simpa using hCatSh'
                apply hTail (nv2' + 1) nv2' _ tCat (Env.set envAfterSl nv2' (liftFp16Tensor tCat)) hEmit
                  (Nat.le_succ _) (Nat.lt_succ_self _)
                  (fun nd hMem a => by rcases List.mem_singleton.mp hMem with rfl; intro h; cases h)
                  (by unfold evalNodes; rw [hCatNd]; rfl)
                  (Env.set_eq _ _ _)
                  (fun v hv => Env.set_ne envAfterSl nv2' _ v (Nat.ne_of_lt hv))
                  (fun v hv => Env.set_ne envAfterSl nv2' _ v (by omega))
                  hCatSh'
                intro ci wi hi hCi hWi hHi hA hB
                have hWiTs : wi < ts.length := by omega
                have hTwiSh := (hAtSl wi hWi).1
                have hTwiData := (hAtSl wi hWi).2
                have hTwiLt : flatIndex (ts[wi]'hWiTs).shape [0, ci, 0, hi] < shapeProd (ts[wi]'hWiTs).shape := by
                  rw [hTwiSh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hHi
                have hA' : flatIndex ([1, c, w, h].set 2 ts.length) [0, ci, wi, hi] < shapeProd tCat.shape := by
                  rw [hTLen]; exact hA
                have hEqIdx : (⟨flatIndex [1, c, idxs.length, h] [0, ci, wi, hi], hA⟩ : Fin (shapeProd tCat.shape)) =
                    ⟨flatIndex ([1, c, w, h].set 2 ts.length) [0, ci, wi, hi], hA'⟩ := by
                  apply Fin.ext; dsimp only; rw [hTLen]; rfl
                rw [hEqIdx]
                have hC := hCatData ci wi hi hCi hWiTs hHi hWiTs hA' hTwiLt
                rw [hC]
                have hGetWi : idxs.getD wi 0 = idxs[wi]'hWi := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWi]
                have hB' : flatIndex [1, c, w, h] [0, ci, idxs[wi]'hWi, hi] < shapeProd tTr.shape := by
                  rw [← hGetWi]; exact hB
                have hEqB : (⟨flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi], hB⟩ : Fin (shapeProd tTr.shape)) =
                    ⟨flatIndex [1, c, w, h] [0, ci, idxs[wi]'hWi, hi], hB'⟩ := by
                  apply Fin.ext; dsimp only; rw [hGetWi]
                rw [hEqB]
                exact hTwiData ci 0 hi (by rw [hTwiSh]; exact hCi)
                  (by rw [hTwiSh]; exact Nat.zero_lt_one) (by rw [hTwiSh]; exact hHi) hTwiLt hB'
    · -- ax4 = 1 or ax4 = 2
      have hAx3F : (ax4 == 3) = false := beq_false_of_ne hAx3
      simp only [hAx3F, Bool.false_eq_true, ↓reduceIte] at hEmit
      have hAx12 : ax4 = 1 ∨ ax4 = 2 := by omega
      cases hRun : contiguousRun? idxs with
      | some p =>
        rcases p with ⟨s, len⟩
        rw [hRun] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨rfl, hLenPos, hRunAt⟩ := contiguousRun?_props idxs s len hRun
        have hEndLe : s + idxs.length ≤ ([1, c, h, w] : List Nat).getD ax4 0 := by
          have hLast := hRunAt (idxs.length - 1) (by omega)
          have hMem : idxs[idxs.length - 1]'(by omega) ∈ idxs := List.getElem_mem _
          have hLt := hBounds _ hMem
          have hEq : idxs.getD (idxs.length - 1) 0 = idxs[idxs.length - 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idxs.length - 1 < idxs.length)]
          omega
        have hAx3' : ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := hAx12.elim Or.inl (fun h => Or.inr (Or.inl h))
        obtain ⟨y, hSl, hYSh, hYData⟩ := evalSlice_4d_axis hc hh hw hAx3' hLenPos hEndLe tv hTvSh
        have hNd := evalNode_slice_4d envCore s!"{baseName}_gsl"
          ((Array.replicate 4 0).set! ax4 s) (([1, c, h, w] : List Nat).toArray.set! ax4 (s + idxs.length))
          inVid nextVid (([1, c, h, w] : List Nat).set ax4 idxs.length) tv y hCore hSl hYSh
        refine ⟨y, Env.set envCore nextVid (liftFp16Tensor y), Nat.le_succ _, Nat.lt_succ_self _,
          ?_, (by unfold evalNodes; rw [hNd]; rfl), Env.set_eq _ _ _,
          (fun v hv => Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)),
          (fun v hv => Env.set_ne envCore nextVid _ v (by omega)), hYSh, ?_⟩
        · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
        · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
          dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
          rcases hAx12 with rfl | rfl
          · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt ci hCi
            have h2' : flatIndex [1, c, h, w] [0, s + ci, hi, wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, idxs.getD ci 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, s + ci, hi, wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
          · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt hi hHi
            have h2' : flatIndex [1, c, h, w] [0, ci, s + hi, wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD hi 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, s + hi, wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
      | none =>
        rw [hRun] at hEmit
        cases hEmSl : emitGatherSlices4D baseName inVid [1, c, h, w] ax4 idxs nextVid with
        | mk nv1' pSl =>
          rcases pSl with ⟨slVids, slNds⟩
          rw [hEmSl] at hEmit; dsimp only at hEmit
          obtain ⟨ts, env1, hTLen, hNv1, hVLen, hNoLSl, hEvSl, hLuSl, hLoSl, hHiSl, hAtSl⟩ :=
            emitGatherSlices4D_sim hEmSl hc hh hw hAx12 hBounds hVidLt hCore hTvSh
          cases hVids : slVids with
          | nil => simp [hVids] at hVLen; omega
          | cons sv0 svRest =>
            cases svRest with
            | nil =>
              rw [hVids] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              have hLen1 : idxs.length = 1 := by simp [hVids] at hVLen; omega
              cases hTs : ts with
              | nil => simp [hTs] at hTLen; omega
              | cons t0 tRest =>
                cases tRest with
                | cons _ _ => simp [hTs] at hTLen; omega
                | nil =>
                  have hEv0 : env1 sv0 = some (liftFp16Tensor t0) := by
                    rw [hVids, hTs] at hLuSl; unfold lookupAll at hLuSl
                    cases hG : env1 sv0 with
                    | none => rw [hG] at hLuSl; cases hLuSl
                    | some v0 => rw [hG] at hLuSl; simp [lookupAll] at hLuSl; rw [hLuSl]
                  have hSv0Lt : sv0 < nv1' := by
                    cases idxs with
                    | nil => cases hNe rfl
                    | cons _ r =>
                      cases r with
                      | cons _ _ => simp at hLen1
                      | nil =>
                        simp only [emitGatherSlices4D] at hEmSl
                        rcases Prod.mk.inj hEmSl with ⟨rfl, hEm'⟩
                        rcases Prod.mk.inj hEm' with ⟨hVEq, _⟩
                        rw [hVids] at hVEq
                        have hEq := (List.cons.inj hVEq).1
                        subst hEq; exact Nat.lt_succ_self _
                  obtain ⟨hT0Sh, hT0Data⟩ := hAtSl 0 (by omega)
                  subst hTs
                  simp only [List.getElem_cons_zero] at hT0Sh hT0Data
                  refine ⟨t0, env1, by omega, hSv0Lt, hNoLSl, hEvSl, hEv0, hLoSl, hHiSl,
                    (by rw [hT0Sh, hLen1]), ?_⟩
                  intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                  dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                  have hGet0 : idxs.getD 0 0 = idxs[0]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < idxs.length)]
                  rcases hAx12 with rfl | rfl
                  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                    have hCi0 : ci = 0 := by omega
                    subst hCi0
                    have h2' : flatIndex [1, c, h, w] [0, idxs[0]'(by omega), hi, wi] < shapeProd tv.shape := by
                      rw [← hGet0]; exact h2
                    have hEqB : (⟨flatIndex [1, c, h, w] [0, idxs.getD 0 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                        ⟨flatIndex [1, c, h, w] [0, idxs[0]'(by omega), hi, wi], h2'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq1 : t0.shape = ([1, c, h, w] : List Nat).set 1 idxs.length := by rw [hT0Sh, hLen1]
                    have h1' : flatIndex t0.shape [0, 0, hi, wi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, 0, hi, wi] =
                          flatIndex ([1, c, h, w].set 1 idxs.length) [0, 0, hi, wi] := by rw [hShEq1]
                      rw [hIdx]; exact h1
                    have hEqIdx : (⟨flatIndex ([1, c, h, w].set 1 idxs.length) [0, 0, hi, wi], h1⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, 0, hi, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]
                    rw [hEqIdx]
                    have hStep := hT0Data 0 hi wi (by rw [hT0Sh]; exact Nat.zero_lt_one)
                      (by rw [hT0Sh]; exact hHi) (by rw [hT0Sh]; exact hWi) h1' h2'
                    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ↓reduceIte] at hStep
                    exact hStep
                  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                    have hHi0 : hi = 0 := by omega
                    subst hHi0
                    have h2' : flatIndex [1, c, h, w] [0, ci, idxs[0]'(by omega), wi] < shapeProd tv.shape := by
                      rw [← hGet0]; exact h2
                    have hEqB : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD 0 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                        ⟨flatIndex [1, c, h, w] [0, ci, idxs[0]'(by omega), wi], h2'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq2 : t0.shape = ([1, c, h, w] : List Nat).set 2 idxs.length := by rw [hT0Sh, hLen1]
                    have h1' : flatIndex t0.shape [0, ci, 0, wi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, ci, 0, wi] =
                          flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, 0, wi] := by rw [hShEq2]
                      rw [hIdx]; exact h1
                    have hEqIdx : (⟨flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, 0, wi], h1⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, ci, 0, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]
                    rw [hEqIdx]
                    have hStep := hT0Data ci 0 wi (by rw [hT0Sh]; exact hCi)
                      (by rw [hT0Sh]; exact Nat.zero_lt_one) (by rw [hT0Sh]; exact hWi) h1' h2'
                    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ↓reduceIte] at hStep
                    exact hStep
            | cons sv1 svRest2 =>
              rw [hVids] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              have hTsNe : ts ≠ [] := by intro h; subst h; simp at hTLen; omega
              have hShAll : ∀ t ∈ ts, t.shape = ([1, c, h, w] : List Nat).set ax4 1 := by
                intro t ht
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                exact (hAtSl j (by omega)).1
              obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ :=
                evalConcat_4d_unit_slices hc hh hw hAx12 hTsNe hShAll
              have hCatSh' : tCat.shape = ([1, c, h, w] : List Nat).set ax4 idxs.length := by
                rw [hCatSh, hTLen]
              have hCatNd : evalNode onnxCoreQuantSem env1 {
                  name := s!"{baseName}_gcat", op := .concat ax4,
                  inputs := (sv0 :: sv1 :: svRest2).toArray,
                  outputs := #[(nv1', { shape := (([1, c, h, w] : List Nat).set ax4 idxs.length).toArray, dtype := .fp16 })]
                } = some (Env.set env1 nv1' (liftFp16Tensor tCat)) := by
                apply evalSingleOutputNode_sem onnxCoreQuantSem env1 _ (ts.map liftFp16Tensor) nv1' _ tCat rfl
                · simpa [hVids] using hLuSl
                · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                    evalConcat_liftFp16Tensor hCatEv]
                · simpa using hCatSh'
              refine ⟨tCat, Env.set env1 nv1' (liftFp16Tensor tCat), by omega, Nat.lt_succ_self _,
                ?_, by rw [evalNodes_append, hEvSl, Option.bind_some]; simp [evalNodes, hCatNd],
                Env.set_eq _ _ _,
                (fun v hv => by rw [Env.set_ne env1 nv1' _ v (by omega), hLoSl v hv]),
                (fun v hv => by rw [Env.set_ne env1 nv1' _ v (by omega), hHiSl v (by omega)]),
                hCatSh', ?_⟩
              · intro nd hMem a
                rcases List.mem_append.mp hMem with hm1 | hm2
                · exact hNoLSl nd hm1 a
                · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
              · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                rcases hAx12 with rfl | rfl
                · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                  have hCiTs : ci < ts.length := by omega
                  have hTSh := (hAtSl ci hCi).1
                  have hTData := (hAtSl ci hCi).2
                  have hTLt : flatIndex (ts[ci]'hCiTs).shape [0, 0, hi, wi] < shapeProd (ts[ci]'hCiTs).shape := by
                    rw [hTSh]; exact flatIndex_4d_lt' Nat.zero_lt_one hHi hWi
                  have h1' : flatIndex ([1, c, h, w].set 1 ts.length) [0, ci, hi, wi] < shapeProd tCat.shape := by
                    rw [hTLen]; exact h1
                  have hEqIdx : (⟨flatIndex ([1, c, h, w].set 1 idxs.length) [0, ci, hi, wi], h1⟩ : Fin (shapeProd tCat.shape)) =
                      ⟨flatIndex ([1, c, h, w].set 1 ts.length) [0, ci, hi, wi], h1'⟩ := by
                    apply Fin.ext; dsimp only; rw [hTLen]
                  rw [hEqIdx, hCatData ci hi wi hCiTs hHi hWi hCiTs h1' hTLt]
                  have hGetCi : idxs.getD ci 0 = idxs[ci]'hCi := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCi]
                  have h2' : flatIndex [1, c, h, w] [0, idxs[ci]'hCi, hi, wi] < shapeProd tv.shape := by
                    rw [← hGetCi]; exact h2
                  have hEqB : (⟨flatIndex [1, c, h, w] [0, idxs.getD ci 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                      ⟨flatIndex [1, c, h, w] [0, idxs[ci]'hCi, hi, wi], h2'⟩ := by
                    apply Fin.ext; dsimp only; rw [hGetCi]
                  rw [hEqB]
                  exact hTData 0 hi wi (by rw [hTSh]; exact Nat.zero_lt_one)
                    (by rw [hTSh]; exact hHi) (by rw [hTSh]; exact hWi) hTLt h2'
                · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                  have hHiTs : hi < ts.length := by omega
                  have hTSh := (hAtSl hi hHi).1
                  have hTData := (hAtSl hi hHi).2
                  have hTLt : flatIndex (ts[hi]'hHiTs).shape [0, ci, 0, wi] < shapeProd (ts[hi]'hHiTs).shape := by
                    rw [hTSh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hWi
                  have h1' : flatIndex ([1, c, h, w].set 2 ts.length) [0, ci, hi, wi] < shapeProd tCat.shape := by
                    rw [hTLen]; exact h1
                  have hEqIdx : (⟨flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, hi, wi], h1⟩ : Fin (shapeProd tCat.shape)) =
                      ⟨flatIndex ([1, c, h, w].set 2 ts.length) [0, ci, hi, wi], h1'⟩ := by
                    apply Fin.ext; dsimp only; rw [hTLen]
                  rw [hEqIdx, hCatData ci hi wi hCi hHiTs hWi hHiTs h1' hTLt]
                  have hGetHi : idxs.getD hi 0 = idxs[hi]'hHi := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHi]
                  have h2' : flatIndex [1, c, h, w] [0, ci, idxs[hi]'hHi, wi] < shapeProd tv.shape := by
                    rw [← hGetHi]; exact h2
                  have hEqB : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD hi 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                      ⟨flatIndex [1, c, h, w] [0, ci, idxs[hi]'hHi, wi], h2'⟩ := by
                    apply Fin.ext; dsimp only; rw [hGetHi]
                  rw [hEqB]
                  exact hTData ci 0 wi (by rw [hTSh]; exact hCi)
                    (by rw [hTSh]; exact Nat.zero_lt_one) (by rw [hTSh]; exact hWi) hTLt h2'

-- ============================================================================
-- 7. `emitPackedRank5Collapse4D_sim`
-- ============================================================================

private theorem evalTranspose_0213_4d {s h dh : Nat}
    (hs : 0 < s) (hh : 0 < h) (hdh : 0 < dh)
    (t : TensorVal UInt16) (hSh : t.shape = [1, s, h, dh]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 2, 1, 3] t = some y ∧
      y.shape = [1, h, s, dh] ∧
      ∀ (hi si di : Nat), hi < h → si < s → di < dh →
        ∀ (h1 : flatIndex [1, h, s, dh] [0, hi, si, di] < shapeProd y.shape)
          (h2 : flatIndex [1, s, h, dh] [0, si, hi, di] < shapeProd t.shape),
          y.data ⟨flatIndex [1, h, s, dh] [0, hi, si, di], h1⟩ =
            t.data ⟨flatIndex [1, s, h, dh] [0, si, hi, di], h2⟩ := by
  have hPerm : isValidPerm #[0, 2, 1, 3] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hs, hh, hdh]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hs, hh, hdh]
  have hCond : (isValidPerm #[0, 2, 1, 3] && (#[0, 2, 1, 3] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 2, 1, 3] = [1, h, s, dh] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun hi si di hHi hSi hDi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 2, 1, 3]) (flatIndex [1, h, s, dh] [0, hi, si, di])).getD
          ((invPerm #[0, 2, 1, 3]).getD a 0) 0) =
      flatIndex [1, s, h, dh] [0, si, hi, di] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hHi hSi hDi, hSh]
    rw [show List.range ([1, s, h, dh] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 2, 1, 3] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 1 0 = 2 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 3 0 = 3 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem emitPackedRank5Collapse4D_sim
    {baseName : String} {baseVid outVid nextVid nv1 s k h dh idx : Nat}
    {swapSH : Bool} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {baseTv : TensorVal UInt16}
    (hEmit : emitPackedRank5Collapse4D baseName baseVid s k h dh idx swapSH nextVid = .ok (nv1, outVid, nds))
    (hs : 0 < s) (hk : 0 < k) (hh : 0 < h) (hdh : 0 < dh) (hIdx : idx < k)
    (hBaseSh : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh])
    (_hVidLt : baseVid < nextVid)
    (hCore : envCore baseVid = some (liftFp16Tensor baseTv)) :
    let outSh := if swapSH then [1, h, s, dh] else [1, s, h, dh]
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = outSh ∧
      ∀ (si hi di : Nat), si < s → hi < h → di < dh →
        let outFlat := if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di
        let inFlat := ((si * k + idx) * h + hi) * dh + di
        ∀ (h1 : outFlat < shapeProd y.shape) (h2 : inFlat < shapeProd baseTv.shape),
          y.data ⟨outFlat, h1⟩ = baseTv.data ⟨inFlat, h2⟩ := by
  unfold emitPackedRank5Collapse4D at hEmit
  obtain ⟨_, h1⟩ := except_ite_throw_ok hEmit
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  have hProdBase : shapeProd baseTv.shape = s * (k * (h * dh)) := by
    rcases hBaseSh with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
  have hBasePos : baseTv.shape.all (· > 0) = true := by
    have hKhdh : 0 < k * h * dh := Nat.mul_pos (Nat.mul_pos hk hh) hdh
    rcases hBaseSh with hB | hB <;> rw [hB] <;> simp [hs, hKhdh]
  -- Stage 1: reshape baseTv -> [1, s, k, h * dh]
  have hR1Pos : (#[1, s, k, h * dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hk, Nat.mul_pos hh hdh]
  have hR1Prod : shapeProd (#[1, s, k, h * dh] : Array Nat).toList = shapeProd baseTv.shape := by
    rw [hProdBase]; simp [shapeProd]
  let tR1 : TensorVal UInt16 := {
    shape := [1, s, k, h * dh]
    data := fun i => baseTv.data ⟨i.val, hR1Prod ▸ i.isLt⟩
  }
  have hEvR1 : evalReshape #[1, s, k, h * dh] baseTv = some tR1 := by
    unfold evalReshape
    simp only [dite_eq_left hR1Prod, hR1Pos, ↓reduceIte]
    rfl
  have hR1Nd : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r5_1", op := .reshape #[1, s, k, h * dh], inputs := #[baseVid],
      outputs := #[(nextVid, { shape := #[1, s, k, h * dh], dtype := .fp16 })]
    } = some (Env.set envCore nextVid (liftFp16Tensor tR1)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor baseTv] nextVid _ tR1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            evalReshape_liftFp16Tensor #[1, s, k, h * dh] baseTv tR1 hEvR1])
      rfl
  let env1 := Env.set envCore nextVid (liftFp16Tensor tR1)
  -- Stage 2: slice axis 2 [idx, idx + 1) -> [1, s, 1, h * dh]
  obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ :=
    evalSlice_4d_axis hs hk (Nat.mul_pos hh hdh) (Or.inr (Or.inl rfl)) Nat.zero_lt_one
      (by show idx + 1 ≤ k; omega) tR1 rfl
  have hSlNd := evalNode_slice_4d env1 s!"{baseName}_r5_sl" #[0, 0, idx, 0] #[1, s, idx + 1, h * dh]
    nextVid (nextVid + 1) [1, s, 1, h * dh] tR1 tSl (Env.set_eq _ _ _) hSlEv hSlSh
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tSl)
  -- Stage 3: reshape [1, s, 1, h * dh] -> [1, s, h, dh]
  have hR2Pos : (#[1, s, h, dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hh, hdh]
  have hR2Prod : shapeProd (#[1, s, h, dh] : Array Nat).toList = shapeProd tSl.shape := by
    rw [hSlSh]; simp [shapeProd]
  let tR2 : TensorVal UInt16 := {
    shape := [1, s, h, dh]
    data := fun i => tSl.data ⟨i.val, hR2Prod ▸ i.isLt⟩
  }
  have hEvR2 : evalReshape #[1, s, h, dh] tSl = some tR2 := by
    unfold evalReshape
    simp only [dite_eq_left hR2Prod, hR2Pos, ↓reduceIte]
    rfl
  have hR2Nd : ∀ nm, evalNode onnxCoreQuantSem env2 {
      name := nm, op := .reshape #[1, s, h, dh], inputs := #[nextVid + 1],
      outputs := #[(nextVid + 2, { shape := #[1, s, h, dh], dtype := .fp16 })]
    } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tR2)) := fun nm =>
    evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor tSl] (nextVid + 2) _ tR2 rfl
      (by simp [lookupAll, env2, Env.set_eq])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            evalReshape_liftFp16Tensor #[1, s, h, dh] tSl tR2 hEvR2])
      rfl
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor tR2)
  -- Core data lemma for tR2:
  have hR2Data : ∀ (si hi di : Nat), si < s → hi < h → di < dh →
      ∀ (hA : (si * h + hi) * dh + di < shapeProd tR2.shape)
        (hB : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape),
        tR2.data ⟨(si * h + hi) * dh + di, hA⟩ =
          baseTv.data ⟨((si * k + idx) * h + hi) * dh + di, hB⟩ := by
    intro si hi di hSi hHi hDi hA hB
    have hHdLt : hi * dh + di < h * dh := by
      have hMul : (hi + 1) * dh ≤ h * dh := Nat.mul_le_mul_right dh hHi
      rw [Nat.add_mul, Nat.one_mul] at hMul; omega
    have hFlatSl : flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di] = (si * h + hi) * dh + di := by
      rw [flatIndex_4d_eq']; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]; omega
    have hFlatR1 : flatIndex [1, s, k, h * dh] [0, si, idx, hi * dh + di] = ((si * k + idx) * h + hi) * dh + di := by
      rw [flatIndex_4d_eq']
      have h1 : si * (k * (h * dh)) = ((si * k) * h) * dh := by simp [Nat.mul_assoc]
      have h2 : idx * (h * dh) = (idx * h) * dh := (Nat.mul_assoc idx h dh).symm
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, h1, h2]; omega
    have hSlLt : flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di] < shapeProd tSl.shape :=
      hSlSh ▸ flatIndex_4d_lt' hSi Nat.zero_lt_one hHdLt
    have hR1Lt : flatIndex [1, s, k, h * dh] [0, si, idx, hi * dh + di] < shapeProd tR1.shape :=
      flatIndex_4d_lt' hSi hIdx hHdLt
    dsimp only [tR2]
    have hEqSl : (⟨(si * h + hi) * dh + di, hR2Prod ▸ hA⟩ : Fin (shapeProd tSl.shape)) =
        ⟨flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di], hSlLt⟩ := by
      apply Fin.ext; exact hFlatSl.symm
    have hSlStep := hSlData si 0 (hi * dh + di) hSi Nat.zero_lt_one hHdLt hSlLt hR1Lt
    simp only [List.set, ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte, Nat.add_zero] at hSlStep
    rw [hEqSl, hSlStep]
    dsimp only [tR1]
    congr 1; apply Fin.ext; exact hFlatR1
  -- Stage 4: optional transpose [0, 2, 1, 3]
  cases swapSH with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    refine ⟨tR2, env3, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, ?_, ?_, rfl, ?_⟩
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
    · unfold evalNodes; rw [hR1Nd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hSlNd; rw [hSlNd]; dsimp only
      unfold evalNodes; have hR2' := hR2Nd baseName; dsimp only [env2, env1] at hR2'; rw [hR2']; rfl
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 2) _ v (by omega), Env.set_ne _ (nextVid + 1) _ v (by omega),
          Env.set_ne _ nextVid _ v (by omega)]
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 2) _ v (by omega), Env.set_ne _ (nextVid + 1) _ v (by omega),
          Env.set_ne _ nextVid _ v (by omega)]
    · intro si hi di hSi hHi hDi outFlat inFlat hA hB
      dsimp only [outFlat, inFlat] at hA hB ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
      exact hR2Data si hi di hSi hHi hDi hA hB
  | true =>
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0213_4d hs hh hdh tR2 rfl
    have hTrNd : evalNode onnxCoreQuantSem env3 {
        name := baseName, op := .transpose #[0, 2, 1, 3], inputs := #[nextVid + 2],
        outputs := #[(nextVid + 3, { shape := #[1, h, s, dh], dtype := .fp16 })]
      } = some (Env.set env3 (nextVid + 3) (liftFp16Tensor tTr)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env3 _ [liftFp16Tensor tR2] (nextVid + 3) _ tTr rfl
        (by simp [lookupAll, env3, Env.set_eq])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
              evalTranspose_liftFp16Tensor #[0, 2, 1, 3] tR2 tTr hTrEv])
        (by simpa using hTrSh)
    refine ⟨tTr, Env.set env3 (nextVid + 3) (liftFp16Tensor tTr), by omega, by omega,
      ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hTrSh, ?_⟩
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · intro h; cases h
          · rcases List.mem_singleton.mp hm3 with rfl; intro h; cases h
    · unfold evalNodes; rw [hR1Nd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hSlNd; rw [hSlNd]; dsimp only
      unfold evalNodes; have hR2' := hR2Nd s!"{baseName}_r5_2"; dsimp only [env2, env1] at hR2'; rw [hR2']; dsimp only
      unfold evalNodes; dsimp only [env3, env2, env1] at hTrNd; rw [hTrNd]; rfl
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 3) _ v (by omega), Env.set_ne _ (nextVid + 2) _ v (by omega),
          Env.set_ne _ (nextVid + 1) _ v (by omega), Env.set_ne _ nextVid _ v (by omega)]
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 3) _ v (by omega), Env.set_ne _ (nextVid + 2) _ v (by omega),
          Env.set_ne _ (nextVid + 1) _ v (by omega), Env.set_ne _ nextVid _ v (by omega)]
    · intro si hi di hSi hHi hDi outFlat inFlat hA hB
      dsimp only [outFlat, inFlat] at hA hB ⊢
      simp only [↓reduceIte] at hA ⊢
      have hFlatOut : flatIndex [1, h, s, dh] [0, hi, si, di] = (hi * s + si) * dh + di := by
        rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
      have hFlatIn : flatIndex [1, s, h, dh] [0, si, hi, di] = (si * h + hi) * dh + di := by
        rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
      have hOutLt : flatIndex [1, h, s, dh] [0, hi, si, di] < shapeProd tTr.shape := by
        rw [hFlatOut]; exact hA
      have hInLt : flatIndex [1, s, h, dh] [0, si, hi, di] < shapeProd tR2.shape :=
        flatIndex_4d_lt' hSi hHi hDi
      have hEqOut : (⟨(hi * s + si) * dh + di, hA⟩ : Fin (shapeProd tTr.shape)) =
          ⟨flatIndex [1, h, s, dh] [0, hi, si, di], hOutLt⟩ := by
        apply Fin.ext; exact hFlatOut.symm
      rw [hEqOut, hTrData hi si di hHi hSi hDi hOutLt hInLt]
      have hEqIn : (⟨flatIndex [1, s, h, dh] [0, si, hi, di], hInLt⟩ : Fin (shapeProd tR2.shape)) =
          ⟨(si * h + hi) * dh + di, hFlatIn ▸ hInLt⟩ := by
        apply Fin.ext; exact hFlatIn
      rw [hEqIn]
      exact hR2Data si hi di hSi hHi hDi (hFlatIn ▸ hInLt) hB

-- ============================================================================
-- 8. `emitPatchifyPackStages_sim` & Patchify `evalCoreConvVal` Helper
-- ============================================================================

theorem evalCoreConvVal_patchify_2x2_exists
    {c cout h w : Nat} {x wTv : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    (hc : 0 < c) (hcout : 0 < cout)
    (hh : 2 ≤ h ∧ h % 2 = 0)
    (hw : 2 ≤ w ∧ w % 2 = 0)
    (hxSh : x.shape = [1, c, h, w])
    (hwSh : wTv.shape = [cout, c, 2, 2])
    (hbSh : ∀ b, b? = some b → b.shape = [cout]) :
    ∃ y : TensorVal UInt16,
      evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none x wTv b?
        { shape := #[1, cout, h / 2, w / 2], dtype := .fp16 } = some [y] ∧
      y.shape = [1, cout, h / 2, w / 2] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hInD : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?
    simp; omega
  have hOutD : logicalToDims? [1, cout, h / 2, w / 2] = some { c := cout, h := h / 2, w := w / 2 } := by
    unfold logicalToDims?
    simp; omega
  have hGeom : checkCoreConvGeom? { c := c, h := h, w := w } { c := cout, h := h / 2, w := w / 2 }
      2 2 2 2 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
    unfold checkCoreConvGeom?
    have hPads : (#[0, 0, 0, 0] : Array Nat).toList = [0, 0, 0, 0] := rfl
    rw [hPads]; dsimp only
    have hNotDw : ((!(2 == 1 && 2 == 1 && 2 == 1 && 2 == 1) && 1 == c && cout == c && c > 1) : Bool) = false := by
      by_cases hc1 : c = 1
      · subst hc1; simp
      · have h1c : (1 == c) = false := beq_false_of_ne (Ne.symm hc1)
        simp [h1c]
    have hOk : h ≥ 2 ∧ w ≥ 2 ∧
        h / 2 = (h - 2) / 2 + 1 ∧ w / 2 = (w - 2) / 2 + 1 ∧
        (h / 2 - 1) * 2 + 2 ≤ h ∧ (w / 2 - 1) * 2 + 2 ≤ w := by omega
    simp only [hNotDw, Nat.add_zero]
    simp [hOk]; omega
  have hWB : coreConvWBShapeOk wTv b? c cout 2 2 false = true := by
    unfold coreConvWBShapeOk
    simp only [Bool.false_eq_true, ↓reduceIte, hwSh, beq_self_eq_true, Bool.true_and]
    cases b? with
    | none => rfl
    | some b => simp [hbSh b rfl]
  have hPair : convShapePairOk x.shape [1, cout, h / 2, w / 2] 2 2 2 2 #[0, 0, 0, 0] 1 = true := by
    rw [hxSh]; rfl
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD outD actDesc hI hO hA
    have hEq1 : inD = { c := c, h := h, w := w } := Option.some.inj (hI.symm.trans hInD)
    have hEq2 : outD = { c := cout, h := h / 2, w := w / 2 } := Option.some.inj (hO.symm.trans hOutD)
    have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
    subst hEq1; subst hEq2; subst hEq3
    rw [hGeom]; dsimp only; rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical, ConvActDesc.eval]
    exact isF16NaN_q15ToFp16 _
  · rename_i hContra
    exact False.elim (hContra _ _ _ hInD hOutD rfl)

theorem emitPatchifyPackStages_sim
    {baseName : String} :
    ∀ (remStages : Nat) {curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd : Nat}
      {nds : List (IRNode CoreOp)}
      {envCore : Env CoreQuantScalar} {curTv : TensorVal UInt16},
      emitPatchifyPackStages baseName remStages curVid c h w nextVid =
        .ok (nvEnd, endVid, cEnd, hEnd, wEnd, nds) →
      0 < c → 0 < h → 0 < w →
      curVid < nextVid →
      envCore curVid = some (liftFp16Tensor curTv) →
      curTv.shape = [1, c, h, w] →
      ∃ (endTv : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
        runPatchifyPackStages remStages curTv = .ok endTv ∧
        endTv.shape = [1, cEnd, hEnd, wEnd] ∧
        cEnd = c * (4 ^ remStages) ∧
        hEnd = h / (2 ^ remStages) ∧
        wEnd = w / (2 ^ remStages) ∧
        (remStages > 0 → ∀ idx, isF16NaN (endTv.data idx) = false) ∧
        nextVid ≤ nvEnd ∧ endVid < nvEnd ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
        envCore' endVid = some (liftFp16Tensor endTv) ∧
        (∀ v, v < nextVid → envCore' v = envCore v) ∧
        (∀ v, nvEnd ≤ v → envCore' v = envCore v) := by
  intro remStages
  induction remStages with
  | zero =>
    intro curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd nds envCore curTv
      hEmit _ _ _ hVidLt hCore hSh
    cases hEmit
    exact ⟨curTv, envCore, rfl, hSh, by simp, by simp, by simp,
      (fun h => by omega), Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, hCore,
      (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ s ih =>
    intro curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd nds envCore curTv
      hEmit hc hh hw hVidLt hCore hSh
    unfold emitPatchifyPackStages at hEmit
    obtain ⟨hValid, h1⟩ := except_ite_throw_ok hEmit
    dsimp only at h1
    have hCMax : ¬ (4 * c > 65535) := by
      intro hGt
      simp only [hGt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
    simp only [hCMax, ↓reduceIte] at h1
    obtain ⟨⟨nvR, vEnd, cE, hE, wE, ndsR⟩, hRec, hPure⟩ := except_bind_ok h1
    cases hPure
    have hBounds : c ≠ 0 ∧ h ≥ 2 ∧ w ≥ 2 ∧ h % 2 = 0 ∧ w % 2 = 0 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
        decide_eq_false_iff_not] at hValid
      omega
    have h4cLe : 4 * c ≤ 65535 := by omega
    let pW := mkPatchifyPackWeight c
    let pWords := Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx
    let pBytes := f16WordsToBytes pWords
    have hPwPos : ([4 * c, c, 2, 2] : List Nat).all (· > 0) = true := by simp [hc]
    have hPwSz : pBytes.size = 2 * shapeProd [4 * c, c, 2, 2] := by
      simp only [pBytes, f16WordsToBytes_size, pWords, Array.size_ofFn]; rfl
    have hPwEq : TensorVal.mk [4 * c, c, 2, 2]
        (fun idx => (f16BytesToWords pBytes).getD idx.val 0x0000) = pW := by
      apply tensorVal_ext_u16 (show [4 * c, c, 2, 2] = pW.shape from rfl)
      intro i h1' h2'
      dsimp only [pBytes, pWords]
      rw [f16BytesToWords_f16WordsToBytes]
      have hILt : i < (Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx).size := by
        simpa [Array.size_ofFn] using h2'
      change (if h : i < _ then _ else _) = pW.data ⟨i, h2'⟩
      rw [dite_eq_left hILt]; simp
    have hWNd := evalCoreConstNode_sim envCore s!"{baseName}_pw_{s}" pBytes [4 * c, c, 2, 2] nextVid hPwPos hPwSz
    rw [hPwEq] at hWNd
    obtain ⟨nextTv, hConvEv, hNextSh, hNextNN⟩ :=
      evalCoreConvVal_patchify_2x2_exists (wTv := pW) (b? := none) hc (by omega)
        ⟨hBounds.2.1, hBounds.2.2.2.1⟩ ⟨hBounds.2.2.1, hBounds.2.2.2.2⟩
        hSh rfl (fun _ h => by cases h)
    let env1 := Env.set envCore nextVid (liftFp16Tensor pW)
    have hCNd : evalNode onnxCoreQuantSem env1 {
        name := s!"{baseName}_pack_{s}", op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 false .none,
        inputs := #[curVid, nextVid],
        outputs := #[(nextVid + 1, { shape := #[1, 4 * c, h / 2, w / 2], dtype := .fp16 })]
      } = some (Env.set env1 (nextVid + 1) (liftFp16Tensor nextTv)) := by
      apply evalSingleOutputNode_sem onnxCoreQuantSem env1 _
        [liftFp16Tensor curTv, liftFp16Tensor pW] (nextVid + 1) _ nextTv rfl
      · simp only [lookupAll, env1, Env.set_ne envCore nextVid _ curVid (Nat.ne_of_lt hVidLt),
          hCore, Env.set_eq]
      · simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hConvEv]
        rfl
      · simpa using hNextSh
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor nextTv)
    obtain ⟨endTv, env3, hRunR, hEndSh, hCEq, hHEq, hWEq, hNNR, hLeR, hEndLt, hNoLR, hEvR, hCoreR, hLoR, hHiR⟩ :=
      ih hRec (by omega) (by omega) (by omega)
        (Nat.lt_succ_self (nextVid + 1)) (Env.set_eq env1 (nextVid + 1) _) hNextSh
    have hRunFull : runPatchifyPackStages (s + 1) curTv = .ok endTv := by
      unfold runPatchifyPackStages
      rw [hSh]; dsimp only
      simp only [hValid, hCMax, Bool.false_eq_true, ↓reduceIte]
      change (match evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none curTv pW none
          { shape := #[1, 4 * c, h / 2, w / 2], dtype := .fp16 } with
        | some [next] => runPatchifyPackStages s next | _ => _) = .ok endTv
      rw [hConvEv]; exact hRunR
    refine ⟨endTv, env3, hRunFull, hEndSh, ?_, ?_, ?_, ?_, by omega, hEndLt, ?_, ?_, hCoreR, ?_, ?_⟩
    · rw [hCEq, Nat.pow_succ]; rw [Nat.mul_comm 4 c, Nat.mul_assoc]; simp [Nat.mul_comm]
    · rw [hHEq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · rw [hWEq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · intro _
      cases s with
      | zero =>
        simp [runPatchifyPackStages] at hRunR; subst hRunR; exact hNextNN
      | succ s' => exact hNNR (Nat.zero_lt_succ s')
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · exact hNoLR nd hm2 a
    · unfold evalNodes; rw [hWNd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hCNd; rw [hCNd]; exact hEvR
    · intro v hv
      rw [hLoR v (by omega), Env.set_ne env1 (nextVid + 1) _ v (by omega)]
      dsimp only [env1]; exact Env.set_ne envCore nextVid _ v (by omega)
    · intro v hv
      rw [hHiR v hv, Env.set_ne env1 (nextVid + 1) _ v (by omega)]
      dsimp only [env1]; exact Env.set_ne envCore nextVid _ v (by omega)

end Vane.Proofs.E2E
