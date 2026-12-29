module

import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers — `Expand` (`Vane.Proofs.E2E.SimExtendedHelpers.Expand`)

`emitExpand4D_sim` and its transpose/concat evaluation helpers; third submodule of `Vane.Proofs.E2E.SimExtendedHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================

theorem evalTranspose_0132_4d_h {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ (ci wi hi : Nat), ci < c → wi < w → hi < h →
        ∀ (h1 : flatIndex [1, c, w, h] [0, ci, wi, hi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, w, h] [0, ci, wi, hi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun ci wi hi hCi hWi hHi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 1, 3, 2]) (flatIndex [1, c, w, h] [0, ci, wi, hi])).getD
          ((invPerm #[0, 1, 3, 2]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hCi hWi hHi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem emitExpand4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c0 h0 w0 c1 h1 w1 : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitExpand4D baseName inVid c0 h0 w0 c1 h1 w1 nextVid = (nv1, outVid, nds))
    (hc0 : 0 < c0) (hh0 : 0 < h0) (hw0 : 0 < w0)
    (hc1 : 0 < c1) (hh1 : 0 < h1) (hw1 : 0 < w1)
    (hBcastC : c0 = c1 ∨ c0 = 1) (hBcastH : h0 = h1 ∨ h0 = 1) (hBcastW : w0 = w1 ∨ w0 = 1)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c0, h0, w0]) :
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = [1, c1, h1, w1] ∧
      ∀ (ci hi wi : Nat), ci < c1 → hi < h1 → wi < w1 →
        let ci0 := if c0 = 1 then 0 else ci
        let hi0 := if h0 = 1 then 0 else hi
        let wi0 := if w0 = 1 then 0 else wi
        ∀ (h1' : flatIndex [1, c1, h1, w1] [0, ci, hi, wi] < shapeProd y.shape)
          (h2' : flatIndex [1, c0, h0, w0] [0, ci0, hi0, wi0] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c1, h1, w1] [0, ci, hi, wi], h1'⟩ =
            tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci0, hi0, wi0], h2'⟩ := by
  unfold emitExpand4D at hEmit
  -- Step 1: expand W
  have hStep1 :
      ∃ (nv1' v1 : Nat) (nds1 : List (IRNode CoreOp)) (t1 : TensorVal UInt16) (env1 : Env CoreQuantScalar),
        (if w0 == w1 then (nextVid, inVid, [])
         else if h0 == 1 then
           let catVid := nextVid
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ewcat", op := .concat 2,
             inputs := Array.replicate w1 inVid,
             outputs := #[(catVid, { shape := #[1, c0, w1, 1], dtype := .fp16 })]
           }
           let (nvT, vT, trNds) := emitChunkedTransposeHW s!"{baseName}_ewtr" catVid c0 w1 1 (nextVid + 1)
           (nvT, vT, catNd :: trNds)
         else
           let (nvT1, vT1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid
           let catVid := nvT1
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ewcat", op := .concat 2,
             inputs := Array.replicate w1 vT1,
             outputs := #[(catVid, { shape := #[1, c0, w1, h0], dtype := .fp16 })]
           }
           let (nvT2, vT2, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_ewt2" catVid c0 w1 h0 (nvT1 + 1)
           (nvT2, vT2, tr1Nds ++ [catNd] ++ tr2Nds)) = (nv1', v1, nds1) ∧
        nextVid ≤ nv1' ∧ v1 < nv1' ∧
        (∀ nd ∈ nds1, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds1 = some env1 ∧
        env1 v1 = some (liftFp16Tensor t1) ∧
        (∀ v, v < nextVid → env1 v = envCore v) ∧
        (∀ v, nv1' ≤ v → env1 v = envCore v) ∧
        t1.shape = [1, c0, h0, w1] ∧
        ∀ (ci hi wi : Nat), ci < c0 → hi < h0 → wi < w1 →
          let wi0 := if w0 = 1 then 0 else wi
          ∀ (hA : flatIndex [1, c0, h0, w1] [0, ci, hi, wi] < shapeProd t1.shape)
            (hB : flatIndex [1, c0, h0, w0] [0, ci, hi, wi0] < shapeProd tv.shape),
            t1.data ⟨flatIndex [1, c0, h0, w1] [0, ci, hi, wi], hA⟩ =
              tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci, hi, wi0], hB⟩ := by
    by_cases hWeq : w0 = w1
    · subst hWeq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨nextVid, inVid, [], tv, envCore, rfl, Nat.le_refl _, hVidLt,
        (fun _ h => by cases h), rfl, hCore, (fun _ _ => rfl), (fun _ _ => rfl), hTvSh, ?_⟩
      intro ci hi wi _ _ hWi hA hB
      by_cases hw1 : w0 = 1
      · subst hw1; have hWi0 : wi = 0 := by omega
        subst hWi0; simp
      · simp [hw1]
    · have hW01 : w0 = 1 := hBcastW.resolve_left hWeq
      subst hW01
      have hWne : (1 == w1) = false := beq_false_of_ne hWeq
      simp only [hWne, Bool.false_eq_true, ↓reduceIte]
      by_cases hH1 : h0 = 1
      · subst hH1
        simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hw1 Nat.zero_lt_one tv hTvSh
        obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc0 hw1 Nat.zero_lt_one tCat hCatSh
        cases hEmT : emitChunkedTransposeHW s!"{baseName}_ewtr" nextVid c0 w1 1 (nextVid + 1) with
        | mk nvT pT =>
          rcases pT with ⟨vT, trNds⟩
          have hCatNd := evalNode_concat_replicate_4d envCore s!"{baseName}_ewcat" 2 w1 inVid nextVid
            [1, c0, w1, 1] tv tCat hCore hCatEv hCatSh
          obtain ⟨envMid, rfl, hGe, hNoLT, hEvT, hLoT, hHiT⟩ :=
            emitChunkedTransposeHW_sim hEmT hc0 hw1 Nat.zero_lt_one (Nat.lt_succ_self nextVid)
              (Env.set_eq envCore nextVid _) hCatSh hTrEv
          refine ⟨vT + 1, vT, _, tTr, Env.set envMid vT (liftFp16Tensor tTr), rfl, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_, hTrSh, ?_⟩
          · intro nd hMem a
            rcases List.mem_cons.mp hMem with rfl | hm
            · intro h; cases h
            · exact hNoLT nd hm a
          · simp only [evalNodes, hCatNd, hEvT]
          · exact Env.set_eq _ _ _
          · intro v hv
            rw [Env.set_ne envMid vT _ v (by omega), hLoT v (by omega), Env.set_ne envCore nextVid _ v (by omega)]
          · intro v hv
            rw [Env.set_ne envMid vT _ v (by omega), hHiT v (by omega), Env.set_ne envCore nextVid _ v (by omega)]
          · intro ci hi wi hCi hHi hWi hA hB
            have hHi0 : hi = 0 := by omega
            subst hHi0
            have hCatLt : flatIndex [1, c0, w1, 1] [0, ci, wi, 0] < shapeProd tCat.shape :=
              hCatSh ▸ flatIndex_4d_lt' hCi hWi Nat.zero_lt_one
            rw [hTrData ci 0 wi hCi Nat.zero_lt_one hWi hA hCatLt,
                hCatData ci wi 0 hCi hWi Nat.zero_lt_one hCatLt hB]
      · have hHne : (h0 == 1) = false := beq_false_of_ne hH1
        simp only [hHne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨tT1, hT1Ev, hT1Sh, hT1Data⟩ := evalTranspose_0132_4d_h hc0 hh0 Nat.zero_lt_one tv hTvSh
        obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hw1 hh0 tT1 hT1Sh
        obtain ⟨tT2, hT2Ev, hT2Sh, hT2Data⟩ := evalTranspose_0132_4d_h hc0 hw1 hh0 tCat hCatSh
        cases hEm1 : emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid with
        | mk nvT1 p1 =>
          rcases p1 with ⟨vT1, tr1Nds⟩
          cases hEm2 : emitChunkedTransposeHW s!"{baseName}_ewt2" nvT1 c0 w1 h0 (nvT1 + 1) with
          | mk nvT2 p2 =>
            rcases p2 with ⟨vT2, tr2Nds⟩
            obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
              emitChunkedTransposeHW_sim hEm1 hc0 hh0 Nat.zero_lt_one hVidLt hCore hTvSh hT1Ev
            let envAfter1 := Env.set envMid1 vT1 (liftFp16Tensor tT1)
            have hCatNd := evalNode_concat_replicate_4d envAfter1 s!"{baseName}_ewcat" 2 w1 vT1 (vT1 + 1)
              [1, c0, w1, h0] tT1 tCat (Env.set_eq _ _ _) hCatEv hCatSh
            let envAfterCat := Env.set envAfter1 (vT1 + 1) (liftFp16Tensor tCat)
            obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
              emitChunkedTransposeHW_sim hEm2 hc0 hw1 hh0 (Nat.lt_succ_self (vT1 + 1))
                (Env.set_eq envAfter1 (vT1 + 1) _) hCatSh hT2Ev
            refine ⟨vT2 + 1, vT2, _, tT2, Env.set envMid2 vT2 (liftFp16Tensor tT2), rfl, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_, hT2Sh, ?_⟩
            · intro nd hMem a
              rcases List.mem_append.mp hMem with hm12 | hm3
              · rcases List.mem_append.mp hm12 with hm1 | hm2
                · exact hNoL1 nd hm1 a
                · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
              · exact hNoL2 nd hm3 a
            · rw [List.append_assoc, evalNodes_append, hEv1, Option.bind_some]
              simp only [List.singleton_append, evalNodes]
              dsimp only [envAfter1] at hCatNd; rw [hCatNd]; exact hEv2
            · exact Env.set_eq _ _ _
            · intro v hv
              rw [Env.set_ne envMid2 vT2 _ v (by omega), hLo2 v (by omega),
                  Env.set_ne envAfter1 (vT1 + 1) _ v (by omega)]
              dsimp only [envAfter1]
              rw [Env.set_ne envMid1 vT1 _ v (by omega), hLo1 v hv]
            · intro v hv
              rw [Env.set_ne envMid2 vT2 _ v (by omega), hHi2 v (by omega),
                  Env.set_ne envAfter1 (vT1 + 1) _ v (by omega)]
              dsimp only [envAfter1]
              rw [Env.set_ne envMid1 vT1 _ v (by omega), hHi1 v (by omega)]
            · intro ci hi wi hCi hHi hWi hA hB
              have hCatLt : flatIndex [1, c0, w1, h0] [0, ci, wi, hi] < shapeProd tCat.shape :=
                hCatSh ▸ flatIndex_4d_lt' hCi hWi hHi
              have hT1Lt : flatIndex [1, c0, 1, h0] [0, ci, 0, hi] < shapeProd tT1.shape :=
                hT1Sh ▸ flatIndex_4d_lt' hCi Nat.zero_lt_one hHi
              rw [hT2Data ci hi wi hCi hHi hWi hA hCatLt,
                  hCatData ci wi hi hCi hWi hHi hCatLt hT1Lt,
                  hT1Data ci 0 hi hCi Nat.zero_lt_one hHi hT1Lt hB]
  obtain ⟨nv1', v1, nds1, t1, env1, hS1Eq, hLe1, hV1Lt, hNoL1, hEv1, hCore1, hLo1, hHi1, hT1Sh, hT1Data⟩ := hStep1
  rw [hS1Eq] at hEmit; dsimp only at hEmit
  -- Step 2: expand H
  have hStep2 :
      ∃ (nv2' v2 : Nat) (nds2 : List (IRNode CoreOp)) (t2 : TensorVal UInt16) (env2 : Env CoreQuantScalar),
        (if h0 == h1 then (nv1', v1, [])
         else
           let catVid := nv1'
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ehcat", op := .concat 2,
             inputs := Array.replicate h1 v1,
             outputs := #[(catVid, { shape := #[1, c0, h1, w1], dtype := .fp16 })]
           }
           (nv1' + 1, catVid, [catNd])) = (nv2', v2, nds2) ∧
        nv1' ≤ nv2' ∧ v2 < nv2' ∧
        (∀ nd ∈ nds2, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem env1 nds2 = some env2 ∧
        env2 v2 = some (liftFp16Tensor t2) ∧
        (∀ v, v < nv1' → env2 v = env1 v) ∧
        (∀ v, nv2' ≤ v → env2 v = env1 v) ∧
        t2.shape = [1, c0, h1, w1] ∧
        ∀ (ci hi wi : Nat), ci < c0 → hi < h1 → wi < w1 →
          let hi0 := if h0 = 1 then 0 else hi
          let wi0 := if w0 = 1 then 0 else wi
          ∀ (hA : flatIndex [1, c0, h1, w1] [0, ci, hi, wi] < shapeProd t2.shape)
            (hB : flatIndex [1, c0, h0, w0] [0, ci, hi0, wi0] < shapeProd tv.shape),
            t2.data ⟨flatIndex [1, c0, h1, w1] [0, ci, hi, wi], hA⟩ =
              tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci, hi0, wi0], hB⟩ := by
    by_cases hHeq : h0 = h1
    · subst hHeq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨nv1', v1, [], t1, env1, rfl, Nat.le_refl _, hV1Lt,
        (fun _ h => by cases h), rfl, hCore1, (fun _ _ => rfl), (fun _ _ => rfl), hT1Sh, ?_⟩
      intro ci hi wi hCi hHi hWi hA hB
      by_cases hh1 : h0 = 1
      · subst hh1
        have hHi0 : hi = 0 := by omega
        subst hHi0
        exact hT1Data ci 0 wi hCi Nat.zero_lt_one hWi hA hB
      · simp only [hh1, ↓reduceIte] at hB ⊢
        exact hT1Data ci hi wi hCi hHi hWi hA hB
    · have hH01 : h0 = 1 := hBcastH.resolve_left hHeq
      subst hH01
      have hHne : (1 == h1) = false := beq_false_of_ne hHeq
      simp only [hHne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hh1 hw1 t1 hT1Sh
      have hCatNd := evalNode_concat_replicate_4d env1 s!"{baseName}_ehcat" 2 h1 v1 nv1'
        [1, c0, h1, w1] t1 tCat hCore1 hCatEv hCatSh
      refine ⟨nv1' + 1, nv1', _, tCat, Env.set env1 nv1' (liftFp16Tensor tCat), rfl,
        Nat.le_succ _, Nat.lt_succ_self _, ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hCatSh, ?_⟩
      · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
      · simp only [evalNodes, hCatNd]
      · intro v hv; exact Env.set_ne env1 nv1' _ v (Nat.ne_of_lt hv)
      · intro v hv; exact Env.set_ne env1 nv1' _ v (by omega)
      · intro ci hi wi hCi hHi hWi hA hB
        have hT1Lt : flatIndex [1, c0, 1, w1] [0, ci, 0, wi] < shapeProd t1.shape :=
          hT1Sh ▸ flatIndex_4d_lt' hCi Nat.zero_lt_one hWi
        rw [hCatData ci hi wi hCi hHi hWi hA hT1Lt, hT1Data ci 0 wi hCi Nat.zero_lt_one hWi hT1Lt hB]
  obtain ⟨nv2', v2, nds2, t2, env2, hS2Eq, hLe2, hV2Lt, hNoL2, hEv2, hCore2, hLo2, hHi2, hT2Sh, hT2Data⟩ := hStep2
  rw [hS2Eq] at hEmit; dsimp only at hEmit
  -- Step 3: expand C
  by_cases hCeq : c0 = c1
  · subst hCeq
    simp only [beq_self_eq_true, ↓reduceIte, List.append_nil] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨t2, env2, Nat.le_trans hLe1 hLe2, hV2Lt, ?_, ?_, hCore2, ?_, ?_, hT2Sh, ?_⟩
    · intro nd hMem a; rcases List.mem_append.mp hMem with hm1 | hm2
      · exact hNoL1 nd hm1 a
      · exact hNoL2 nd hm2 a
    · rw [evalNodes_append, hEv1, Option.bind_some, hEv2]
    · intro v hv; rw [hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv]
    · intro v hv; rw [hHi2 v hv, hHi1 v (Nat.le_trans hLe2 hv)]
    · intro ci hi wi hCi hHi hWi ci0 hi0 wi0 hA hB
      dsimp only [ci0, hi0, wi0] at hB ⊢
      by_cases hc1' : c0 = 1
      · subst hc1'
        have hCi0 : ci = 0 := by omega
        subst hCi0
        exact hT2Data 0 hi wi Nat.zero_lt_one hHi hWi hA hB
      · simp only [hc1', ↓reduceIte] at hB ⊢
        exact hT2Data ci hi wi hCi hHi hWi hA hB
  · have hC01 : c0 = 1 := hBcastC.resolve_left hCeq
    subst hC01
    have hCne : (1 == c1) = false := beq_false_of_ne hCeq
    simp only [hCne, Bool.false_eq_true, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis1 hc1 hh1 hw1 t2 hT2Sh
    have hCatNd := evalNode_concat_replicate_4d env2 s!"{baseName}_eccat" 1 c1 v2 nv2'
      [1, c1, h1, w1] t2 tCat hCore2 hCatEv hCatSh
    refine ⟨tCat, Env.set env2 nv2' (liftFp16Tensor tCat), by omega, Nat.lt_succ_self _,
      ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hCatSh, ?_⟩
    · intro nd hMem a
      rcases List.mem_append.mp hMem with hm12 | hm3
      · rcases List.mem_append.mp hm12 with hm1 | hm2
        · exact hNoL1 nd hm1 a
        · exact hNoL2 nd hm2 a
      · rcases List.mem_singleton.mp hm3 with rfl; intro h; cases h
    · rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some]
      simp only [evalNodes, hCatNd]
    · intro v hv
      rw [Env.set_ne env2 nv2' _ v (by omega), hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv]
    · intro v hv
      rw [Env.set_ne env2 nv2' _ v (by omega), hHi2 v (by omega), hHi1 v (by omega)]
    · intro ci hi wi hCi hHi hWi ci0 hi0 wi0 hA hB
      dsimp only [ci0, hi0, wi0] at hB ⊢
      simp only [↓reduceIte] at hB ⊢
      have hT2Lt : flatIndex [1, 1, h1, w1] [0, 0, hi, wi] < shapeProd t2.shape :=
        hT2Sh ▸ flatIndex_4d_lt' Nat.zero_lt_one hHi hWi
      rw [hCatData ci hi wi hCi hHi hWi hA hT2Lt, hT2Data 0 hi wi Nat.zero_lt_one hHi hWi hT2Lt hB]

end Vane.Proofs.E2E
