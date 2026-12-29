module

import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow

import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
import Vane.Proofs.E2E.SimDenseResize.ResizeCore
import Vane.Proofs.E2E.SimDenseResize.RepeatH
public import Vane.Proofs.E2E.OnnxCoreSem

public section

/-!
# Extended ONNX Resize — Nearest Emission (`Vane.Proofs.E2E.SimDenseResize.ResizeNearest`)

Width-repetition and nearest-neighbour resize emission simulations (`emitRepeatW`, `emitResizeNearest`). Split from `Vane.Proofs.E2E.SimDenseResize`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

private theorem emitRepeatW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatW baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h, w * factor] ∧
      (∀ ci hi ox, ci < c → hi < h → ox < w * factor →
        ∀ (h1 : flatIndex [1, c, h, w * factor] [0, ci, hi, ox] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, ox / factor] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h, w * factor] [0, ci, hi, ox], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, hi, ox / factor], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatW at hEmit
  cases hTr1 : emitChunkedTransposeHW s!"{baseName}_tr1" inVid c h w nextVid with
  | mk nvA pA =>
    cases pA with
    | mk vTr1 tr1Nds =>
      cases hRh : emitRepeatH s!"{baseName}_rh" vTr1 c w h factor nvA with
      | mk nvB pB =>
        cases pB with
        | mk vRep repNds =>
          cases hTr2 : emitChunkedTransposeHW baseName vRep c (w * factor) h nvB with
          | mk nvC pC =>
            cases pC with
            | mk vOut tr2Nds =>
              simp only [hTr1, hRh, hTr2] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨t1, hT1Ev, hT1Sh, hT1Data⟩ := evalTranspose_0132_4d_rsz hc hh hw tv hTvSh
              obtain ⟨envM1, hNvA, hTr1Ge, hNoLut1, hEv1, hLo1, hHi1⟩ :=
                emitChunkedTransposeHW_sim hTr1 hc hh hw hVidLt hCore hTvSh hT1Ev
              let env1 := Env.set envM1 vTr1 (liftFp16Tensor t1)
              obtain ⟨t2, env2, hNvB, hRepGe, hNoLut2, hEv2, hEnv2Rep, hT2Sh, hT2Data, hLo2, hHi2⟩ :=
                emitRepeatH_sim hRh hc hw hh hf (by omega) (Env.set_eq _ _ _) hT1Sh
              obtain ⟨y, hYEv, hYSh, hYData⟩ :=
                evalTranspose_0132_4d_rsz hc (Nat.mul_pos hw hf) hh t2 hT2Sh
              obtain ⟨envM3, hNvC, hTr2Ge, hNoLut3, hEv3, hLo3, hHi3⟩ :=
                emitChunkedTransposeHW_sim hTr2 hc (Nat.mul_pos hw hf) hh (by omega) hEnv2Rep hT2Sh hYEv
              let env3 := Env.set envM3 vOut (liftFp16Tensor y)
              refine ⟨y, env3, hNvC, by omega, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_append.mp hM with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact hNoLut1 nd0 h1 a
                  · exact hNoLut2 nd0 h2 a
                · exact hNoLut3 nd0 h3 a
              · rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2]; exact hEv3
              · intro ci hi ox hCi hHi hOx h1 h2
                have hIx : ox / factor < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hLt2 : flatIndex [1, c, w * factor, h] [0, ci, ox, hi] < shapeProd t2.shape := by
                  rw [hT2Sh]; exact flatIndex_4d_lt' hCi hOx hHi
                have hLt1 : flatIndex [1, c, w, h] [0, ci, ox / factor, hi] < shapeProd t1.shape := by
                  rw [hT1Sh]; exact flatIndex_4d_lt' hCi hIx hHi
                rw [hYData ci hi ox hCi hHi hOx h1 hLt2,
                  hT2Data ci ox hi hCi hOx hHi hLt2 hLt1,
                  hT1Data ci (ox / factor) hi hCi hIx hHi hLt1 h2]
              · intro v hv
                dsimp only [env3]
                rw [Env.set_ne envM3 vOut _ v (by omega), hLo3 v (by omega), hLo2 v (by omega)]
                rw [Env.set_ne envM1 vTr1 _ v (by omega), hLo1 v hv]
              · intro v hv
                dsimp only [env3]
                rw [Env.set_ne envM3 vOut _ v (by omega), hHi3 v (by omega), hHi2 v (by omega)]
                rw [Env.set_ne envM1 vTr1 _ v (by omega), hHi1 v (by omega)]

theorem emitResizeNearest_sim
    {baseName : String} {is3D : Bool} {c h w sy sx xVid nextVid nv1 finVid : Nat}
    {finSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {xTv : TensorVal UInt16}
    (hEmit : emitResizeNearest baseName is3D c h w sy sx xVid nextVid = (nv1, finVid, finSh, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hsy : 0 < sy) (hsx : 0 < sx)
    (h3H : is3D = true → h = 1) (h3Sy : is3D = true → sy = 1)
    (hVidLt : xVid < nextVid)
    (hCore : envCur xVid = some (liftFp16Tensor xTv))
    (hXSh : xTv.shape = if is3D then [1, c, w] else [1, c, h, w]) :
    ∃ (envOut : Env CoreQuantScalar),
      let yTv := evalResizeNearestTensor is3D c h w sy sx xTv
      yTv.shape = finSh ∧
      (∀ sh, sh = finSh → (onnxShapeToDims? sh).isSome = true) ∧
      nextVid ≤ nv1 ∧
      finVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut finVid = some (liftFp16Tensor yTv) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  cases is3D with
  | true =>
    have hHEq := h3H rfl; subst hHEq
    have hSyEq := h3Sy rfl; subst hSyEq
    simp only [↓reduceIte] at hXSh
    unfold emitResizeNearest at hEmit
    simp only [↓reduceIte] at hEmit
    by_cases hSx1 : sx ≤ 1
    · have hSxEq : sx = 1 := by omega
      subst hSxEq
      simp only [hSx1, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
      rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
      rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
      have hYEq : evalResizeNearestTensor true c 1 w 1 1 xTv = xTv := by
        apply tensorVal_eq_of_shape_data
        · simp [evalResizeNearestTensor, hXSh]
        · intro i h1 h2
          have hiLt : i < c * w := by rw [hXSh] at h2; simpa [shapeProd] using h2
          have hCi : i / w < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hOx : i % w < w := Nat.mod_lt i hw
          have hDecomp : (i / w) * (w * 1) + i % w = i := by
            rw [Nat.mul_one, Nat.mul_comm (i / w) w]; exact Nat.div_add_mod i w
          have h1' : (i / w) * (w * 1) + i % w <
              shapeProd (evalResizeNearestTensor true c 1 w 1 1 xTv).shape := by rwa [hDecomp]
          have h2' : (i / w) * w + (i % w) / 1 < shapeProd xTv.shape := by
            have hEq : (i / w) * w + (i % w) / 1 = i := by
              rw [Nat.div_one, Nat.mul_comm]; exact Nat.div_add_mod i w
            rwa [hEq]
          have hAt := evalResizeNearestTensor_3d_at hc hw Nat.zero_lt_one xTv hXSh hCi
            (by simpa using hOx) h1' h2'
          have hL : (evalResizeNearestTensor true c 1 w 1 1 xTv).data ⟨i, h1⟩ =
              (evalResizeNearestTensor true c 1 w 1 1 xTv).data ⟨(i / w) * (w * 1) + i % w, h1'⟩ := by
            congr 1; exact Fin.ext hDecomp.symm
          rw [hL, hAt]; congr 1; apply Fin.ext; dsimp only; rw [Nat.div_one, Nat.mul_comm]; exact Nat.div_add_mod i w
      refine ⟨envCur, ?_, ?_, Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, ?_,
        (fun _ _ => rfl), (fun _ _ => rfl)⟩
      · rw [hYEq]; exact hXSh
      · intro sh hEq; subst hEq; unfold onnxShapeToDims? logicalToDims?; simp [hc, hw]
      · rw [hYEq]; exact hCore
    · simp only [hSx1, ↓reduceIte] at hEmit
      cases hRw : emitRepeatW s!"{baseName}_rw" nextVid c 1 w sx (nextVid + 1) with
      | mk nvW pW =>
        cases pW with
        | mk v4Out repNds =>
          rw [hRw] at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
          rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
          rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
          have hProdIn : shapeProd [1, c, 1, w] = shapeProd xTv.shape := by rw [hXSh]; simp [shapeProd]
          let x4 : TensorVal UInt16 := {
            shape := [1, c, 1, w]
            data := fun idx => xTv.data ⟨idx.val, hProdIn ▸ idx.isLt⟩
          }
          have hRIn : evalReshape #[1, c, 1, w] xTv = some x4 :=
            evalReshape_exact (outSh := [1, c, 1, w]) (by simp [hc, hw]) hProdIn
          have hNdIn := evalNode_reshape_step (nodeName := s!"{baseName}_in4d") (inVid := xVid)
            (outVid := nextVid) (outSh := [1, c, 1, w]) hCore hRIn rfl
          let env1 := Env.set envCur nextVid (liftFp16Tensor x4)
          obtain ⟨y4, env2, hNvW, hV4Ge, hNoLutW, hEvW, hEnv2W, hY4Sh, hY4Data, hLoW, hHiW⟩ :=
            emitRepeatW_sim hRw hc Nat.zero_lt_one hw hsx (Nat.lt_succ_self nextVid)
              (Env.set_eq envCur nextVid (liftFp16Tensor x4)) rfl
          have hProdOut : shapeProd [1, c, w * sx] = shapeProd y4.shape := by
            rw [hY4Sh]; simp [shapeProd]
          let y3 : TensorVal UInt16 := {
            shape := [1, c, w * sx]
            data := fun idx => y4.data ⟨idx.val, hProdOut ▸ idx.isLt⟩
          }
          have hROut : evalReshape #[1, c, w * sx] y4 = some y3 :=
            evalReshape_exact (outSh := [1, c, w * sx]) (by simp [hc, Nat.mul_pos hw hsx]) hProdOut
          have hNdOut := evalNode_reshape_step (nodeName := baseName) (inVid := v4Out)
            (outVid := nvW) (outSh := [1, c, w * sx]) hEnv2W hROut rfl
          have hY3Eq : y3 = evalResizeNearestTensor true c 1 w 1 sx xTv := by
            apply tensorVal_eq_of_shape_data
            · rfl
            · intro i h1 h2
              have hiLt : i < c * (w * sx) := by dsimp only [y3] at h1; simpa [shapeProd] using h1
              have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
              have hCi : i / (w * sx) < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hOx : i % (w * sx) < w * sx := Nat.mod_lt i hOutW
              have hIx : (i % (w * sx)) / sx < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm sx w])
              have hDecomp : (i / (w * sx)) * (w * sx) + i % (w * sx) = i := by
                rw [Nat.mul_comm (i / (w * sx)) (w * sx)]; exact Nat.div_add_mod i (w * sx)
              have hFl4 : flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)] = i := by
                rw [flatIndex_4d_eq']; simpa using hDecomp
              have hFlIn : flatIndex [1, c, 1, w] [0, i / (w * sx), 0, (i % (w * sx)) / sx] =
                  (i / (w * sx)) * w + (i % (w * sx)) / sx := by
                rw [flatIndex_4d_eq']; simp
              have hLtY4 : flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)] <
                  shapeProd y4.shape := by rw [hY4Sh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hOx
              have hLtX4 : flatIndex [1, c, 1, w] [0, i / (w * sx), 0, (i % (w * sx)) / sx] <
                  shapeProd x4.shape := flatIndex_4d_lt' hCi Nat.zero_lt_one hIx
              have h2A : (i / (w * sx)) * (w * sx) + i % (w * sx) <
                  shapeProd (evalResizeNearestTensor true c 1 w 1 sx xTv).shape := by rwa [hDecomp]
              have h2B : (i / (w * sx)) * w + (i % (w * sx)) / sx < shapeProd xTv.shape := by
                rw [← hFlIn, ← hProdIn]; exact hLtX4
              dsimp only [y3]
              have hL1 : y4.data ⟨i, hProdOut ▸ h1⟩ =
                  y4.data ⟨flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)], hLtY4⟩ := by
                congr 1; exact Fin.ext hFl4.symm
              rw [hL1, hY4Data (i / (w * sx)) 0 (i % (w * sx)) hCi Nat.zero_lt_one hOx hLtY4 hLtX4]
              dsimp only [x4]
              have hR1 : (evalResizeNearestTensor true c 1 w 1 sx xTv).data ⟨i, h2⟩ =
                  (evalResizeNearestTensor true c 1 w 1 sx xTv).data ⟨(i / (w * sx)) * (w * sx) + i % (w * sx), h2A⟩ := by
                congr 1; exact Fin.ext hDecomp.symm
              rw [hR1, evalResizeNearestTensor_3d_at hc hw hsx xTv hXSh hCi hOx h2A h2B]
              congr 1; exact Fin.ext hFlIn
          refine ⟨Env.set env2 nvW (liftFp16Tensor y3), rfl, ?_, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_⟩
          · intro sh hEq; subst hEq; unfold onnxShapeToDims? logicalToDims?; simp [hc, Nat.mul_pos hw hsx]
          · intro nd0 hM a
            rcases List.mem_cons.mp hM with rfl | hM'
            · intro h; cases h
            · rcases List.mem_append.mp hM' with hW | hS
              · exact hNoLutW nd0 hW a
              · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
          · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdIn]; dsimp only
            rw [evalNodes_append, hEvW]; simp only [Option.bind_some, evalNodes, hNdOut]
          · rw [← hY3Eq]; exact Env.set_eq _ _ _
          · intro v hv
            rw [Env.set_ne _ _ _ v (by omega), hLoW v (by omega)]
            rw [Env.set_ne envCur nextVid (liftFp16Tensor x4) v (Nat.ne_of_lt hv)]
          · intro v hv
            rw [Env.set_ne _ _ _ v (by omega), hHiW v (by omega)]
            rw [Env.set_ne envCur nextVid (liftFp16Tensor x4) v (by omega)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hXSh
    unfold emitResizeNearest at hEmit
    simp only [Bool.false_eq_true, ↓reduceIte] at hEmit
    -- Step 1: optional W-axis repeat
    have hStepW : ∃ (nv1 vW : Nat) (wNds : List (IRNode CoreOp)) (tW : TensorVal UInt16) (env1 : Env CoreQuantScalar),
        (if sx ≤ 1 then (nextVid, xVid, [])
         else emitRepeatW (if sy ≤ 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid) = (nv1, vW, wNds) ∧
        nextVid ≤ nv1 ∧ vW < nv1 ∧
        (∀ nd0 ∈ wNds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur wNds = some env1 ∧
        env1 vW = some (liftFp16Tensor tW) ∧
        tW.shape = [1, c, h, w * sx] ∧
        (∀ ci hi ox, ci < c → hi < h → ox < w * sx →
          ∀ (h1 : flatIndex [1, c, h, w * sx] [0, ci, hi, ox] < shapeProd tW.shape)
            (h2 : flatIndex [1, c, h, w] [0, ci, hi, ox / sx] < shapeProd xTv.shape),
            tW.data ⟨flatIndex [1, c, h, w * sx] [0, ci, hi, ox], h1⟩ =
              xTv.data ⟨flatIndex [1, c, h, w] [0, ci, hi, ox / sx], h2⟩) ∧
        (∀ v, v < nextVid → env1 v = envCur v) ∧
        (∀ v, nv1 ≤ v → env1 v = envCur v) := by
      by_cases hSx1 : sx ≤ 1
      · have hSxEq : sx = 1 := by omega
        subst hSxEq
        refine ⟨nextVid, xVid, [], xTv, envCur, by simp, Nat.le_refl _, hVidLt,
          (fun _ h => by cases h), rfl, hCore, by simpa using hXSh, ?_,
          (fun _ _ => rfl), (fun _ _ => rfl)⟩
        intro ci hi ox hCi hHi hOx h1 h2
        congr 1; apply Fin.ext; dsimp only; simp [flatIndex_4d_eq']
      · cases hRw : emitRepeatW (if sy ≤ 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid with
        | mk nvA pA =>
          cases pA with
          | mk vA ndsA =>
            obtain ⟨tW, env1, hNvA, hVAGe, hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩ :=
              emitRepeatW_sim hRw hc hh hw hsx hVidLt hCore hXSh
            exact ⟨nvA, vA, ndsA, tW, env1, by simp [hSx1], by omega, by omega,
              hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩
    obtain ⟨nvA, vW, wNds, tW, env1, hWEq, hLeA, hVWLt, hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩ := hStepW
    rw [hWEq] at hEmit; dsimp only at hEmit
    -- Step 2: optional H-axis repeat
    have hStepH : ∃ (y : TensorVal UInt16) (env2 : Env CoreQuantScalar),
        nvA ≤ nv1 ∧ finVid < nv1 ∧
        finSh = [1, c, h * sy, w * sx] ∧
        (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur nds = some env2 ∧
        env2 finVid = some (liftFp16Tensor y) ∧
        y.shape = [1, c, h * sy, w * sx] ∧
        (∀ ci oy ox, ci < c → oy < h * sy → ox < w * sx →
          ∀ (h1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] < shapeProd y.shape)
            (h2 : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd xTv.shape),
            y.data ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], h1⟩ =
              xTv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx], h2⟩) ∧
        (∀ v, v < nextVid → env2 v = envCur v) ∧
        (∀ v, nv1 ≤ v → env2 v = envCur v) := by
      by_cases hSy1 : sy ≤ 1
      · have hSyEq : sy = 1 := by omega
        subst hSyEq
        simp only [hSy1, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
        rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
        rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
        refine ⟨tW, env1, Nat.le_refl _, hVWLt, rfl, (by simpa using hNoLutW), (by simpa using hEvW),
          hEnv1W, by simpa using hTWSh, ?_, hLoW, hHiW⟩
        intro ci oy ox hCi hOy hOx h1 h2
        have hOy' : oy < h := by simpa using hOy
        have h1' : flatIndex [1, c, h, w * sx] [0, ci, oy, ox] < shapeProd tW.shape := by
          rw [hTWSh]; exact flatIndex_4d_lt' hCi hOy' hOx
        have h2' : flatIndex [1, c, h, w] [0, ci, oy, ox / sx] < shapeProd xTv.shape := by
          simpa using h2
        have hArg : (⟨flatIndex [1, c, h * 1, w * sx] [0, ci, oy, ox], h1⟩ : Fin (shapeProd tW.shape)) =
            ⟨flatIndex [1, c, h, w * sx] [0, ci, oy, ox], h1'⟩ := by
          apply Fin.ext; dsimp only; simp [flatIndex_4d_eq']
        rw [hArg, hTWData ci oy ox hCi hOy' hOx h1' h2']
        congr 1; apply Fin.ext; dsimp only; simp
      · simp only [hSy1, ↓reduceIte] at hEmit
        cases hRh : emitRepeatH baseName vW c h (w * sx) sy nvA with
        | mk nvB pB =>
          cases pB with
          | mk vOut hNds =>
            rw [hRh] at hEmit; dsimp only at hEmit
            rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
            rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
            rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
            obtain ⟨y, env2, hNvB, hOutGe, hNoLutH, hEvH, hEnv2Out, hYSh, hYData, hLoH, hHiH⟩ :=
              emitRepeatH_sim hRh hc hh (Nat.mul_pos hw hsx) hsy hVWLt hEnv1W hTWSh
            refine ⟨y, env2, by omega, by omega, rfl, ?_, ?_, hEnv2Out, hYSh, ?_, ?_, ?_⟩
            · intro nd0 hM a
              rcases List.mem_append.mp hM with hW | hH
              · exact hNoLutW nd0 hW a
              · exact hNoLutH nd0 hH a
            · rw [evalNodes_append, hEvW]; exact hEvH
            · intro ci oy ox hCi hOy hOx h1 h2
              have hIy : oy / sy < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hLtW : flatIndex [1, c, h, w * sx] [0, ci, oy / sy, ox] < shapeProd tW.shape := by
                rw [hTWSh]; exact flatIndex_4d_lt' hCi hIy hOx
              rw [hYData ci oy ox hCi hOy hOx h1 hLtW,
                hTWData ci (oy / sy) ox hCi hIy hOx hLtW h2]
            · intro v hv; rw [hLoH v (by omega), hLoW v hv]
            · intro v hv; rw [hHiH v hv, hHiW v (by omega)]
    obtain ⟨y, env2, hLeB, hFinLt, hFinSh, hNoLut, hEvNds, hEnvFin, hYSh, hYData, hLo, hHi⟩ := hStepH
    have hYEq : y = evalResizeNearestTensor false c h w sy sx xTv := by
      apply tensorVal_eq_of_shape_data
      · rw [hYSh]; rfl
      · intro i h1 h2
        have h1' : i < shapeProd [1, c, h * sy, w * sx] := by rwa [hYSh] at h1
        obtain ⟨ci, oy, ox, hCi, hOy, hOx, _, hFl⟩ :=
          unflatten_4d_coords' hc (Nat.mul_pos hh hsy) (Nat.mul_pos hw hsx) h1'
        have hLt1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] < shapeProd y.shape := by
          rwa [hFl]
        have hLt2 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] <
            shapeProd (evalResizeNearestTensor false c h w sy sx xTv).shape := by rwa [hFl]
        have hIx : ox / sx < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hIy : oy / sy < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hLtIn : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd xTv.shape := by
          rw [hXSh]; exact flatIndex_4d_lt' hCi hIy hIx
        have hL : y.data ⟨i, h1⟩ = y.data ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], hLt1⟩ := by
          congr 1; exact Fin.ext hFl.symm
        have hR : (evalResizeNearestTensor false c h w sy sx xTv).data ⟨i, h2⟩ =
            (evalResizeNearestTensor false c h w sy sx xTv).data
              ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], hLt2⟩ := by
          congr 1; exact Fin.ext hFl.symm
        rw [hL, hR, hYData ci oy ox hCi hOy hOx hLt1 hLtIn,
          evalResizeNearestTensor_4d_at hc hh hw hsy hsx xTv hXSh hCi hOy hOx hLt2 hLtIn]
    refine ⟨env2, ?_, ?_, by omega, hFinLt, hNoLut, hEvNds, ?_, hLo, hHi⟩
    · rw [← hYEq, hYSh, hFinSh]
    · intro sh hEq; subst hEq; rw [hFinSh]
      unfold onnxShapeToDims? logicalToDims?; simp [hc, Nat.mul_pos hh hsy, Nat.mul_pos hw hsx]
    · rw [← hYEq]; exact hEnvFin

end Vane.Proofs.E2E
