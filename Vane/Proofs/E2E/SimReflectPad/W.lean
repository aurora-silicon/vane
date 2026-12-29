module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimReflectPad.H
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimExtendedHelpers.StateRel
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimCasW1D.Reflect
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Reflect-Pad Width Emission (`Vane.Proofs.E2E.SimReflectPad.W`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

theorem emitReflectW_sim
    {baseName : String} {inVid c h w pL pR nextVid : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hpL : pL < w) (hpR : pR < w)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, h, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitReflectW baseName inVid c h w pL pR nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h, w + pL + pR] ∧
      (∀ ci hi ow, ci < c → hi < h → ow < w + pL + pR →
        ∀ (h1 : flatIndex [1, c, h, w + pL + pR] [0, ci, hi, ow] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, reflectIdx w pL ow] < shapeProd x.shape),
          y.data ⟨flatIndex [1, c, h, w + pL + pR] [0, ci, hi, ow], h1⟩ =
            x.data ⟨flatIndex [1, c, h, w] [0, ci, hi, reflectIdx w pL ow], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitReflectW]
  by_cases hCasW : (h == 1 && c % 32 == 0 && decide (c <= 512) && decide (w + pL + pR <= 32000)) = true
  · simp only [hCasW, ↓reduceIte]
    have hH1 : h = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCasW
      exact hCasW.1.1.1
    subst hH1
    exact emitReflectWCasW_sim hc hw hpL hpR hVidLt hXSh hXEnv
  · simp only [Bool.eq_false_iff.mpr hCasW, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xTr, hTr1, hXTrSh, hXTrAt⟩ := evalTranspose_0132_4d_ext hc hh hw x hXSh
    cases hE1 : emitChunkedTransposeHW s!"{baseName}_wt1" inVid c h w nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk vTr1 tr1Nds =>
        obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
          emitChunkedTransposeHW_sim hE1 hc hh hw hVidLt hXEnv hXSh hTr1
        let env1 := Env.set envM1 vTr1 (liftFp16Tensor xTr)
        have hVTr1Lt : vTr1 < nv1 := hNv1 ▸ Nat.lt_succ_self _
        have hRef := emitReflectH_sim (baseName := s!"{baseName}_wh")
          hc hw hh hpL hpR hVTr1Lt hXTrSh (Env.set_eq envM1 vTr1 _)
        cases hE2 : emitReflectH s!"{baseName}_wh" vTr1 c w h pL pR nv1 with
        | mk nv2 pair2 =>
          cases pair2 with
          | mk vRef refNds =>
            rw [hE2] at hRef
            obtain ⟨yRef, env2, hNv2, hLe2, hNoLut2, hEv2, hYRefEnv, hYRefSh, hYRefAt, hPres2, hHi2⟩ := hRef
            obtain ⟨y, hTr2, hYSh, hYAt⟩ :=
              evalTranspose_0132_4d_ext hc (by omega : 0 < w + pL + pR) hh yRef hYRefSh
            have hVRefLt : vRef < nv2 := hNv2 ▸ Nat.lt_succ_self _
            cases hE3 : emitChunkedTransposeHW baseName vRef c (w + pL + pR) h nv2 with
            | mk nv3 pair3 =>
              cases pair3 with
              | mk vOut tr2Nds =>
                dsimp only
                obtain ⟨envM3, hNv3, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
                  emitChunkedTransposeHW_sim hE3 hc (by omega : 0 < w + pL + pR) hh
                    hVRefLt hYRefEnv hYRefSh hTr2
                let envOut := Env.set envM3 vOut (liftFp16Tensor y)
                refine ⟨y, envOut, hNv3, by omega, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
                · intro nd hnd a
                  simp only [List.mem_append] at hnd
                  rcases hnd with (hm | hm) | hm
                  · exact hNoLut1 nd hm a
                  · exact hNoLut2 nd hm a
                  · exact hNoLut3 nd hm a
                · rw [evalNodes_append, evalNodes_append, hEv1]; simp only [Option.bind_some]
                  rw [hEv2]; simp only [Option.bind_some]; exact hEv3
                · intro ci hi ow hCi hHi hOw h1 h2
                  have hRefLt : reflectIdx w pL ow < w := by
                    unfold reflectIdx; split; · omega
                    split <;> omega
                  have hA : flatIndex [1, c, w + pL + pR, h] [0, ci, ow, hi] < shapeProd yRef.shape := by
                    rw [hYRefSh]; exact flatIndex_4d_lt hCi hOw hHi
                  have hB : flatIndex [1, c, w, h] [0, ci, reflectIdx w pL ow, hi] < shapeProd xTr.shape := by
                    rw [hXTrSh]; exact flatIndex_4d_lt hCi hRefLt hHi
                  have hStep1 := hYAt ci hi ow hCi hHi hOw h1 hA
                  have hStep2 := hYRefAt ci ow hi hCi hOw hHi hA hB
                  have hStep3 := hXTrAt ci (reflectIdx w pL ow) hi hCi hRefLt hHi hB h2
                  rw [hStep1, hStep2, hStep3]
                · intro v hv
                  have hvN : (v : Nat) < nextVid := hv
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres3 v (by omega), hPres2 v (by omega)]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPres1 v hvN
                · intro v hv
                  have hvN : nv3 ≤ (v : Nat) := hv
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHi3 v (by omega), hHi2 v (by omega)]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHi1 v (by omega)
end Vane.Proofs.E2E
