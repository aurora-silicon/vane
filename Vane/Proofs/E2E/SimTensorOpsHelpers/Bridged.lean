module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import all Vane.Frontend.Lower
import Vane.Proofs.CoreIR
public import Vane.Proofs.E2E.SimHelpers.Step
import Vane.Proofs.E2E.SimHelpers
public section

/-!
# Bridged Reshape & Chunked 4D Transpose (`Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged`)

Bridged reshape, chunked 4D/3D transpose simulation lemmas, and 2D binary operand lifting. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem emitReshapeBridged_sim
    {baseName : String} {inVid outVid nextVid nv1 : Nat}
    {inCoreSh outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitReshapeBridged baseName inVid inCoreSh outCoreSh nextVid = (nv1, outVid, nds))
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = inCoreSh)
    (hRsh : evalReshape outCoreSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hDirect : (nv1, outVid, nds) = (nextVid + 1, nextVid, [{
      name := baseName, op := .reshape outCoreSh.toArray,
      inputs := #[inVid], outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }]) →
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧ nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
    intro hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
    have hYSh : y.shape = outCoreSh := by
      unfold evalReshape at hRsh
      split at hRsh
      · split at hRsh
        · cases hRsh; simp
        · cases hRsh
      · cases hRsh
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .reshape outCoreSh.toArray,
        inputs := #[inVid], outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCore outVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] outVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh])
        (by simpa using hYSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  have hOutPos : outCoreSh.all (· > 0) = true := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · rename_i hP; simpa [Array.all_toList] using hP
      · cases hRsh
    · cases hRsh
  unfold emitReshapeBridged at hEmit
  split at hEmit
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitRowToChannel_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i _ _ _ hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact emitChannelToRow_sim hEmit (by omega) hVidLt hCore (by rw [hTvSh]; simp [shapeProd]) hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨hCEq, hhGt⟩, hwGt⟩, _⟩, hHwEq⟩
      subst hCEq hHwEq
      exact emitFlattenHW_sim hEmit (by simp at hOutPos; exact hOutPos.1) (by omega) hwGt (Or.inl rfl) hVidLt hCore hTvSh hRsh
    · exact hDirect hEmit.symm
  · split at hEmit
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨hCEq, hhGt⟩, hwGt⟩, _⟩, hHwEq⟩
      subst hCEq hHwEq
      exact emitFlattenHW_sim hEmit (by simp at hOutPos; exact hOutPos.1) (by omega) hwGt (Or.inr rfl) hVidLt hCore hTvSh hRsh
    · exact hDirect hEmit.symm
  · exact hDirect hEmit.symm

theorem emitChunkedTransposeC4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w outC outH : Nat}
    {effPerm : Array Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeC4D baseName inVid c h w outC outH effPerm nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hPerm : (effPerm = #[0, 3, 2, 1] ∧ outC = w ∧ outH = h) ∨
             (effPerm = #[0, 2, 3, 1] ∧ outC = h ∧ outH = w))
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose effPerm tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hOutPos : 0 < outC ∧ 0 < outH := by
    rcases hPerm with ⟨_, hOC, hOH⟩ | ⟨_, hOC, hOH⟩ <;> exact ⟨hOC ▸ ‹_›, hOH ▸ ‹_›⟩
  unfold emitChunkedTransposeC4D at hEmit
  by_cases hLe128 : c ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hYSh : y.shape = [1, outC, outH, c] := by
      rcases hPerm with ⟨rfl, hOC, hOH⟩ | ⟨rfl, hOC, hOH⟩
      · subst hOC hOH
        obtain ⟨yR, hR, hShR, _⟩ := evalTranspose_0321_4d hc hh hw tv hTvSh
        rw [Option.some.inj (hTr.symm.trans hR)]; exact hShR
      · subst hOC hOH
        obtain ⟨yR, hR, hShR, _⟩ := evalTranspose_0231_4d hc hh hw tv hTvSh
        rw [Option.some.inj (hTr.symm.trans hR)]; exact hShR
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose effPerm,
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
        (by simpa using hYSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm c 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit; dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        rcases hPerm with ⟨rfl, hOC, hOH⟩ | ⟨rfl, hOC, hOH⟩
        · subst outC; subst outH
          obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0321_4d hc hh hw tv hTvSh
          have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
          obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
            emitSliceTransposeChunks_sim (inVid := inVid) (total := c) (outC := w) (outH := h)
              (emitFn := emitChunkedTransposeC4DChunks baseName inVid c h w w h #[0, 3, 2, 1]) (tv := tv)
              (P := fun absIdx t loc =>
                ∀ wi hi, wi < w → hi < h →
                  ∀ (h1 : flatIndex t.shape [0, wi, hi, loc] < shapeProd t.shape)
                    (h2 : flatIndex tv.shape [0, absIdx, hi, wi] < shapeProd tv.shape),
                    t.data ⟨flatIndex t.shape [0, wi, hi, loc], h1⟩ =
                      tv.data ⟨flatIndex tv.shape [0, absIdx, hi, wi], h2⟩)
              (fun _ _ => rfl)
              (fun _ _ _ hGe => by unfold emitChunkedTransposeC4DChunks; simp [hGe])
              (fun f off' nv hLt => by
                refine ⟨
                  { name := s!"{baseName}_csl_{off'}",
                    op := .slice #[0, off', 0, 0] #[1, off' + min 128 (c - off'), h, w] #[1, 1, 1, 1],
                    inputs := #[inVid], outputs := #[(nv, { shape := #[1, min 128 (c - off'), h, w], dtype := .fp16 })] },
                  { name := s!"{baseName}_ctr_{off'}",
                    op := .transpose #[0, 3, 2, 1],
                    inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, w, h, min 128 (c - off')], dtype := .fp16 })] },
                  (fun _ h => by cases h), (fun _ h => by cases h),
                  (fun nvR vidsR ndsR hRec => by
                    unfold emitChunkedTransposeC4DChunks
                    simp only [show ¬(off' ≥ c) by omega, ↓reduceIte, hRec]),
                  fun env hEnv => by
                    have hChunkPos : 0 < min 128 (c - off') := by omega
                    have hOffChunk : off' + min 128 (c - off') ≤ c := by omega
                    obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                      evalSlice_axis1_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                    obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                      evalTranspose_0321_4d hChunkPos hh hw tSl hTSlSh
                    refine ⟨tSl, tTr,
                      evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                        (by simp [lookupAll, hEnv])
                        (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                            exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                        (by simpa using hTSlSh),
                      evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                        [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                        (by simp [lookupAll, Env.set])
                        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                        (by simpa using hTTrSh),
                      hTTrSh, fun coord hLtC wi hi hWi hHi h1 h2 => by
                        have h1' : flatIndex [1, w, h, min 128 (c - off')] [0, wi, hi, coord] < shapeProd tTr.shape := by
                          rw [hTTrSh]; exact flatIndex_4d_lt_aux hWi hHi hLtC
                        have hSlLt : flatIndex [1, min 128 (c - off'), h, w] [0, coord, hi, wi] < shapeProd tSl.shape := by
                          rw [hTSlSh]; exact flatIndex_4d_lt_aux hLtC hHi hWi
                        have h2' : flatIndex [1, c, h, w] [0, off' + coord, hi, wi] < shapeProd tv.shape := by
                          rw [hTvSh]; exact flatIndex_4d_lt_aux (by omega) hHi hWi
                        have hA1 : (⟨flatIndex tTr.shape [0, wi, hi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                            ⟨flatIndex [1, w, h, min 128 (c - off')] [0, wi, hi, coord], h1'⟩ :=
                          Fin.ext (by dsimp only; rw [hTTrSh])
                        have hA2 : (⟨flatIndex tv.shape [0, off' + coord, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                            ⟨flatIndex [1, c, h, w] [0, off' + coord, hi, wi], h2'⟩ :=
                          Fin.ext (by dsimp only; rw [hTvSh])
                        rw [hA1, hA2, hTTrData wi hi coord hWi hHi hLtC h1' hSlLt,
                          hTSlData coord hi wi hLtC hHi hWi hSlLt h2']⟩⟩)
              c 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis3_4d hw hh hc tsC (hNEC hc) (by simpa using hSumC) hShsC
          have hCatEq : tCat = y := by
            apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
            intro i h1 h2
            have hi' : i < shapeProd [1, w, h, c] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hWi, hHi, hCi, _, hFlOut⟩ := unflatten_4d_coords hw hh hc hi'
            let wi := i / (h * c); let hi := (i % (h * c)) / c; let ci := i % c
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C ci (by omega)
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, wi, hi, loc] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt_aux hWi hHi hLocLt
            have hFltTv : flatIndex tv.shape [0, 0 + ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt_aux (by omega) hHi hWi
            rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat wi hi hWi hHi hFltSrc hFltTv]
            have hYFlLt : flatIndex [1, w, h, c] [0, wi, hi, ci] < shapeProd y.shape := by rw [hFlOut]; exact h2
            have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
            have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, w, h, c] [0, wi, hi, ci], hYFlLt⟩ :=
              Fin.ext hFlOut.symm
            rw [hArgY, hYRefData wi hi ci hWi hHi hCi hYFlLt hTvFlLt]
            congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
          subst hCatEq
          have hNdCat : evalNode onnxCoreQuantSem envC {
              name := baseName, op := .concat 3,
              inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, w, h, c], dtype := .fp16 })]
            } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
              (by simpa using hLuC)
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa using hTCatSh)
          refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutC nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]
        · subst outC; subst outH
          obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0231_4d hc hh hw tv hTvSh
          have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
          obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
            emitSliceTransposeChunks_sim (inVid := inVid) (total := c) (outC := h) (outH := w)
              (emitFn := emitChunkedTransposeC4DChunks baseName inVid c h w h w #[0, 2, 3, 1]) (tv := tv)
              (P := fun absIdx t loc =>
                ∀ hi wi, hi < h → wi < w →
                  ∀ (h1 : flatIndex t.shape [0, hi, wi, loc] < shapeProd t.shape)
                    (h2 : flatIndex tv.shape [0, absIdx, hi, wi] < shapeProd tv.shape),
                    t.data ⟨flatIndex t.shape [0, hi, wi, loc], h1⟩ =
                      tv.data ⟨flatIndex tv.shape [0, absIdx, hi, wi], h2⟩)
              (fun _ _ => rfl)
              (fun _ _ _ hGe => by unfold emitChunkedTransposeC4DChunks; simp [hGe])
              (fun f off' nv hLt => by
                refine ⟨
                  { name := s!"{baseName}_csl_{off'}",
                    op := .slice #[0, off', 0, 0] #[1, off' + min 128 (c - off'), h, w] #[1, 1, 1, 1],
                    inputs := #[inVid], outputs := #[(nv, { shape := #[1, min 128 (c - off'), h, w], dtype := .fp16 })] },
                  { name := s!"{baseName}_ctr_{off'}",
                    op := .transpose #[0, 2, 3, 1],
                    inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, h, w, min 128 (c - off')], dtype := .fp16 })] },
                  (fun _ h => by cases h), (fun _ h => by cases h),
                  (fun nvR vidsR ndsR hRec => by
                    unfold emitChunkedTransposeC4DChunks
                    simp only [show ¬(off' ≥ c) by omega, ↓reduceIte, hRec]),
                  fun env hEnv => by
                    have hChunkPos : 0 < min 128 (c - off') := by omega
                    have hOffChunk : off' + min 128 (c - off') ≤ c := by omega
                    obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                      evalSlice_axis1_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                    obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                      evalTranspose_0231_4d hChunkPos hh hw tSl hTSlSh
                    refine ⟨tSl, tTr,
                      evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                        (by simp [lookupAll, hEnv])
                        (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                            exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                        (by simpa using hTSlSh),
                      evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                        [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                        (by simp [lookupAll, Env.set])
                        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                        (by simpa using hTTrSh),
                      hTTrSh, fun coord hLtC hi wi hHi hWi h1 h2 => by
                        have h1' : flatIndex [1, h, w, min 128 (c - off')] [0, hi, wi, coord] < shapeProd tTr.shape := by
                          rw [hTTrSh]; exact flatIndex_4d_lt_aux hHi hWi hLtC
                        have hSlLt : flatIndex [1, min 128 (c - off'), h, w] [0, coord, hi, wi] < shapeProd tSl.shape := by
                          rw [hTSlSh]; exact flatIndex_4d_lt_aux hLtC hHi hWi
                        have h2' : flatIndex [1, c, h, w] [0, off' + coord, hi, wi] < shapeProd tv.shape := by
                          rw [hTvSh]; exact flatIndex_4d_lt_aux (by omega) hHi hWi
                        have hA1 : (⟨flatIndex tTr.shape [0, hi, wi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                            ⟨flatIndex [1, h, w, min 128 (c - off')] [0, hi, wi, coord], h1'⟩ :=
                          Fin.ext (by dsimp only; rw [hTTrSh])
                        have hA2 : (⟨flatIndex tv.shape [0, off' + coord, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                            ⟨flatIndex [1, c, h, w] [0, off' + coord, hi, wi], h2'⟩ :=
                          Fin.ext (by dsimp only; rw [hTvSh])
                        rw [hA1, hA2, hTTrData hi wi coord hHi hWi hLtC h1' hSlLt,
                          hTSlData coord hi wi hLtC hHi hWi hSlLt h2']⟩⟩)
              c 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis3_4d hh hw hc tsC (hNEC hc) (by simpa using hSumC) hShsC
          have hCatEq : tCat = y := by
            apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
            intro i h1 h2
            have hi' : i < shapeProd [1, h, w, c] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hHi, hWi, hCi, _, hFlOut⟩ := unflatten_4d_coords hh hw hc hi'
            let hi := i / (w * c); let wi := (i % (w * c)) / c; let ci := i % c
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C ci (by omega)
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, hi, wi, loc] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt_aux hHi hWi hLocLt
            have hFltTv : flatIndex tv.shape [0, 0 + ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt_aux (by omega) hHi hWi
            rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat hi wi hHi hWi hFltSrc hFltTv]
            have hYFlLt : flatIndex [1, h, w, c] [0, hi, wi, ci] < shapeProd y.shape := by rw [hFlOut]; exact h2
            have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
            have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, h, w, c] [0, hi, wi, ci], hYFlLt⟩ :=
              Fin.ext hFlOut.symm
            rw [hArgY, hYRefData hi wi ci hHi hWi hCi hYFlLt hTvFlLt]
            congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
          subst hCatEq
          have hNdCat : evalNode onnxCoreQuantSem envC {
              name := baseName, op := .concat 3,
              inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, h, w, c], dtype := .fp16 })]
            } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
              (by simpa using hLuC)
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa using hTCatSh)
          refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutC nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]

theorem emitChunkedTransposeH312_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeH312 baseName inVid c h w nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose #[0, 3, 1, 2] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0312_4d hc hh hw tv hTvSh
  have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef); subst hYEq
  unfold emitChunkedTransposeH312 at hEmit
  by_cases hLe128 : h ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose #[0, 3, 1, 2],
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, w, c, h], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTrRef])
        (by simpa using hYRefSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeH312Chunks baseName inVid c h w h 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit; dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitSliceTransposeChunks_sim (inVid := inVid) (total := h) (outC := w) (outH := c)
            (emitFn := emitChunkedTransposeH312Chunks baseName inVid c h w) (tv := tv)
            (P := fun absIdx t loc =>
              ∀ wi ci, wi < w → ci < c →
                ∀ (h1 : flatIndex t.shape [0, wi, ci, loc] < shapeProd t.shape)
                  (h2 : flatIndex tv.shape [0, ci, absIdx, wi] < shapeProd tv.shape),
                  t.data ⟨flatIndex t.shape [0, wi, ci, loc], h1⟩ =
                    tv.data ⟨flatIndex tv.shape [0, ci, absIdx, wi], h2⟩)
            (fun _ _ => rfl)
            (fun _ _ _ hGe => by unfold emitChunkedTransposeH312Chunks; simp [hGe])
            (fun f off' nv hLt => by
              refine ⟨
                { name := s!"{baseName}_hsl_{off'}",
                  op := .slice #[0, 0, off', 0] #[1, c, off' + min 128 (h - off'), w] #[1, 1, 1, 1],
                  inputs := #[inVid], outputs := #[(nv, { shape := #[1, c, min 128 (h - off'), w], dtype := .fp16 })] },
                { name := s!"{baseName}_htr_{off'}",
                  op := .transpose #[0, 3, 1, 2],
                  inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, w, c, min 128 (h - off')], dtype := .fp16 })] },
                (fun _ h => by cases h), (fun _ h => by cases h),
                (fun nvR vidsR ndsR hRec => by
                  unfold emitChunkedTransposeH312Chunks
                  simp only [show ¬(off' ≥ h) by omega, ↓reduceIte, hRec]),
                fun env hEnv => by
                  have hChunkPos : 0 < min 128 (h - off') := by omega
                  have hOffChunk : off' + min 128 (h - off') ≤ h := by omega
                  obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
                    evalSlice_axis2_4d hc hh hw hChunkPos hOffChunk tv hTvSh
                  obtain ⟨tTr, hTr', hTTrSh, hTTrData⟩ :=
                    evalTranspose_0312_4d hc hChunkPos hw tSl hTSlSh
                  refine ⟨tSl, tTr,
                    evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
                      (by simp [lookupAll, hEnv])
                      (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                          exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
                      (by simpa using hTSlSh),
                    evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
                      [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
                      (by simp [lookupAll, Env.set])
                      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr'])
                      (by simpa using hTTrSh),
                    hTTrSh, fun coord hLtC wi ci hWi hCi h1 h2 => by
                      have h1' : flatIndex [1, w, c, min 128 (h - off')] [0, wi, ci, coord] < shapeProd tTr.shape := by
                        rw [hTTrSh]; exact flatIndex_4d_lt_aux hWi hCi hLtC
                      have hSlLt : flatIndex [1, c, min 128 (h - off'), w] [0, ci, coord, wi] < shapeProd tSl.shape := by
                        rw [hTSlSh]; exact flatIndex_4d_lt_aux hCi hLtC hWi
                      have h2' : flatIndex [1, c, h, w] [0, ci, off' + coord, wi] < shapeProd tv.shape := by
                        rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) hWi
                      have hA1 : (⟨flatIndex tTr.shape [0, wi, ci, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                          ⟨flatIndex [1, w, c, min 128 (h - off')] [0, wi, ci, coord], h1'⟩ :=
                        Fin.ext (by dsimp only; rw [hTTrSh])
                      have hA2 : (⟨flatIndex tv.shape [0, ci, off' + coord, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                          ⟨flatIndex [1, c, h, w] [0, ci, off' + coord, wi], h2'⟩ :=
                        Fin.ext (by dsimp only; rw [hTvSh])
                      rw [hA1, hA2, hTTrData wi ci coord hWi hCi hLtC h1' hSlLt,
                        hTSlData ci coord wi hCi hLtC hWi hSlLt h2']⟩⟩)
            h 0 nextVid nvC vidsC ndsC envCore hChunks (Nat.zero_le _) (by omega) hVidLt hCore
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d hw hc hh tsC (hNEC hh) (by simpa using hSumC) hShsC
        have hCatEq : tCat = y := by
          apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
          intro i h1 h2
          have hi' : i < shapeProd [1, w, c, h] := by rw [hTCatSh] at h1; exact h1
          obtain ⟨hWi, hCi, hHi, _, hFlOut⟩ := unflatten_4d_coords hw hc hh hi'
          let wi := i / (c * h); let ci := (i % (c * h)) / h; let hi := i % h
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C hi (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
          have hFltSrc : flatIndex tSrc.shape [0, wi, ci, loc] < shapeProd tSrc.shape := by
            rw [hTSrcSh]; exact flatIndex_4d_lt_aux hWi hCi hLocLt
          have hFltTv : flatIndex tv.shape [0, ci, 0 + hi, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) hWi
          rw [hTCatData i h1 tSrc loc hCL hFltSrc, hDat wi ci hWi hCi hFltSrc hFltTv]
          have hYFlLt : flatIndex [1, w, c, h] [0, wi, ci, hi] < shapeProd y.shape := by rw [hFlOut]; exact h2
          have hTvFlLt : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt_aux hCi hHi hWi
          have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) = ⟨flatIndex [1, w, c, h] [0, wi, ci, hi], hYFlLt⟩ :=
            Fin.ext hFlOut.symm
          rw [hArgY, hYRefData wi ci hi hWi hCi hHi hYFlLt hTvFlLt]
          congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
        subst hCatEq
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, w, c, h], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor tCat)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
            (by simpa using hTCatSh)
        refine ⟨envC, rfl, hLeC, ?_, ?_, hFrLoC, hFrHiC⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · exact hNoLutC nd h1 a hOp
          · rcases List.mem_singleton.mp h2 with rfl; cases hOp
        · rw [evalNodes_append, hEvalC]; simp [evalNodes, hNdCat]

theorem emitChunkedTranspose3DCW_sim
    {baseName : String} {inVid outVid nextVid nv1 m k : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTranspose3DCW baseName inVid m k nextVid = (nv1, outVid, nds))
    (hm : 0 < m) (hk : 0 < k)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, m, k])
    (hTr : evalTranspose #[0, 2, 1] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitChunkedTranspose3DCW at hEmit
  dsimp only at hEmit
  cases hC4 : emitChunkedTransposeC4D s!"{baseName}_c4d" nextVid m 1 k k 1 #[0, 3, 2, 1] (nextVid + 1) with
  | mk nvC pairC =>
    cases pairC with
    | mk vTr trNds =>
      rw [hC4] at hEmit; dsimp only at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hP1 : shapeProd (#[1, m, 1, k] : Array Nat).toList = shapeProd tv.shape := by
        rw [hTvSh]; simp [shapeProd]
      have hPos1 : (#[1, m, 1, k] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
        match i with | 0 => simp | 1 => simp [hm] | 2 => simp | 3 => simp [hk]
      let t1 : TensorVal UInt16 := { shape := [1, m, 1, k], data := fun idx => tv.data ⟨idx.val, hP1 ▸ idx.isLt⟩ }
      have hRsh1 : evalReshape #[1, m, 1, k] tv = some t1 := by
        unfold evalReshape; rw [dite_eq_left hP1, ite_eq_left hPos1]
      obtain ⟨t2, hTr2, hT2Sh, hT2Data⟩ := evalTranspose_0321_4d hm (by omega : 0 < 1) hk t1 rfl
      have hRsh2 : evalReshape #[1, k, m] t2 = some y := by
        have hPerm3 : isValidPerm #[0, 2, 1] = true := by
          unfold isValidPerm; rw [← Array.all_toList]; rfl
        have hInv3 : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
        have hPos3 : tv.shape.all (· > 0) = true := by rw [hTvSh]; simp [hm, hk]
        have hNInPos : 0 < shapeProd tv.shape := by rw [hTvSh]; simp [shapeProd]; exact Nat.mul_pos hm hk
        have hTrSh3 : transposeShape tv.shape #[0, 2, 1] = [1, k, m] := by rw [hTvSh]; simp [transposeShape]
        have hCond3 : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == tv.shape.length &&
            tv.shape.all (· > 0)) = true := by rw [hPerm3, hPos3, hTvSh]; rfl
        unfold evalTranspose at hTr
        rw [ite_eq_left hCond3, dite_eq_left hNInPos] at hTr
        cases hTr
        have hP2 : shapeProd (#[1, k, m] : Array Nat).toList = shapeProd t2.shape := by
          rw [hT2Sh]; simp [shapeProd]
        have hPos2 : (#[1, k, m] : Array Nat).all (· > 0) = true := by
          rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
          match i with | 0 => simp | 1 => simp [hk] | 2 => simp [hm]
        unfold evalReshape; rw [dite_eq_left hP2, ite_eq_left hPos2]
        apply congrArg some
        apply tensorVal_ext_u16 (by simpa using hTrSh3.symm)
        intro i h1 h2
        have hi' : i < shapeProd [1, k, 1, m] := by simpa [shapeProd] using h1
        obtain ⟨hKi, _, hMi, _, hFl⟩ := unflatten_4d_coords hk (by omega : 0 < 1) hm hi'
        let ki := i / (1 * m); let mi := i % m
        have hKiLt : ki < k := hKi
        have hMiLt : mi < m := hMi
        have hZ : (i % (1 * m)) / m = 0 := Nat.div_eq_of_lt (by simpa [Nat.one_mul] using Nat.mod_lt i hm)
        have hEqI : flatIndex [1, k, 1, m] [0, ki, 0, mi] = i := by simpa [ki, mi, hZ, Nat.one_mul] using hFl
        have h1' : flatIndex [1, k, 1, m] [0, ki, 0, mi] < shapeProd t2.shape := by rw [hT2Sh]; exact flatIndex_4d_lt_aux hKiLt (by omega) hMiLt
        have h2' : flatIndex [1, m, 1, k] [0, mi, 0, ki] < shapeProd t1.shape := flatIndex_4d_lt_aux hMiLt (by omega) hKiLt
        have hArg : (⟨i, hP2 ▸ h1⟩ : Fin (shapeProd t2.shape)) = ⟨flatIndex [1, k, 1, m] [0, ki, 0, mi], h1'⟩ := Fin.ext hEqI.symm
        dsimp only
        rw [hArg, hT2Data ki 0 mi hKiLt (by omega) hMiLt h1' h2']
        dsimp only [t1]
        have hUnf3 : unflatten [1, k, m] i = [0, ki, mi] := by
          have hILtKM : i < k * m := by simpa [shapeProd] using hi'
          simp [unflatten, shapeProd, ki, mi, Nat.div_eq_of_lt hILtKM, Nat.mod_eq_of_lt hILtKM]
        have hR3 : List.range ([1, m, k] : List Nat).length = [0, 1, 2] := rfl
        have hInC : ((List.range tv.shape.length).map fun a =>
            (unflatten (transposeShape tv.shape #[0, 2, 1]) i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) =
            [0, mi, ki] := by rw [hTrSh3, hUnf3, hInv3, hTvSh, hR3]; simp
        rw [hInC]
        have hLtTv : flatIndex tv.shape [0, mi, ki] < shapeProd tv.shape := by
          rw [hTvSh]; simp [flatIndex, shapeProd]
          have : (mi + 1) * k ≤ m * k := Nat.mul_le_mul_right k hMiLt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        simp only [hLtTv, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; rw [hTvSh]; simp [flatIndex, shapeProd]
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_r4d", op := .reshape #[1, m, 1, k], inputs := #[inVid],
        outputs := #[(nextVid, { shape := #[1, m, 1, k], dtype := .fp16 })]
      }
      let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
      have hNd1 : evalNode onnxCoreQuantSem envCore r1Nd = some env1 :=
        evalSingleOutputNode_sem onnxCoreQuantSem envCore r1Nd [liftFp16Tensor tv] nextVid _ t1 rfl
          (by simp [r1Nd, lookupAll, hCore])
          (by simp [r1Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1])
          rfl
      obtain ⟨envMidTr, hNvCEq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeC4D_sim (envCore := env1) hC4 hm (by omega : 0 < 1) hk
          (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by simp [env1, Env.set]) rfl hTr2
      let env2 := Env.set envMidTr vTr (liftFp16Tensor t2)
      let r2Nd : IRNode CoreOp := {
        name := baseName, op := .reshape #[1, k, m], inputs := #[vTr],
        outputs := #[(nvC, { shape := #[1, k, m], dtype := .fp16 })]
      }
      have hYSh : y.shape = [1, k, m] := by
        unfold evalReshape at hRsh2; split at hRsh2; split at hRsh2; cases hRsh2; rfl; cases hRsh2; cases hRsh2
      have hNd2 : evalNode onnxCoreQuantSem env2 r2Nd = some (Env.set env2 nvC (liftFp16Tensor y)) :=
        evalSingleOutputNode_sem onnxCoreQuantSem env2 r2Nd [liftFp16Tensor t2] nvC _ y rfl
          (by simp [r2Nd, lookupAll, env2, Env.set])
          (by simp [r2Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
          (by simpa [r2Nd] using hYSh)
      refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro nd hnd a hOp
        rcases List.mem_append.mp hnd with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · rcases List.mem_singleton.mp h1a with rfl; cases hOp
          · exact hNoLutTr nd h1b a hOp
        · rcases List.mem_singleton.mp h2 with rfl; cases hOp
      · rw [evalNodes_append, evalNodes_append]
        change ((evalNodes onnxCoreQuantSem envCore [r1Nd]).bind
          (fun e => evalNodes onnxCoreQuantSem e trNds)).bind
          (fun e => evalNodes onnxCoreQuantSem e [r2Nd]) = some (Env.set env2 nvC (liftFp16Tensor y))
        simp [evalNodes, hNd1, hEvalTr, env2, hNd2]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrLoTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrHiTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

theorem emitChunkedTranspose3DBatched_sim
    {baseName : String} {inVid outVid nextVid nv1 h m k : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTranspose3DBatched baseName inVid h m k nextVid = (nv1, outVid, nds))
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [h, m, k])
    (hTr : evalTranspose #[0, 2, 1] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitChunkedTranspose3DBatched at hEmit
  dsimp only at hEmit
  cases hHW : emitChunkedTransposeHW s!"{baseName}_btr" nextVid h m k (nextVid + 1) with
  | mk nvC pairC =>
    cases pairC with
    | mk vTr trNds =>
      rw [hHW] at hEmit; dsimp only at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hP1 : shapeProd (#[1, h, m, k] : Array Nat).toList = shapeProd tv.shape := by
        rw [hTvSh]; simp [shapeProd]
      have hPos1 : (#[1, h, m, k] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
        match i with | 0 => simp | 1 => simp [hh] | 2 => simp [hm] | 3 => simp [hk]
      let t1 : TensorVal UInt16 := { shape := [1, h, m, k], data := fun idx => tv.data ⟨idx.val, hP1 ▸ idx.isLt⟩ }
      have hRsh1 : evalReshape #[1, h, m, k] tv = some t1 := by
        unfold evalReshape; rw [dite_eq_left hP1, ite_eq_left hPos1]
      obtain ⟨t2, hTr2, hT2Sh, hT2Data⟩ := evalTranspose_0132_4d hh hm hk t1 rfl
      have hRsh2 : evalReshape #[h, k, m] t2 = some y := by
        have hPerm3 : isValidPerm #[0, 2, 1] = true := by
          unfold isValidPerm; rw [← Array.all_toList]; rfl
        have hInv3 : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
        have hPos3 : tv.shape.all (· > 0) = true := by rw [hTvSh]; simp [hh, hm, hk]
        have hNInPos : 0 < shapeProd tv.shape := by rw [hTvSh]; simp [shapeProd]; exact Nat.mul_pos hh (Nat.mul_pos hm hk)
        have hTrSh3 : transposeShape tv.shape #[0, 2, 1] = [h, k, m] := by rw [hTvSh]; simp [transposeShape]
        have hCond3 : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == tv.shape.length &&
            tv.shape.all (· > 0)) = true := by rw [hPerm3, hPos3, hTvSh]; rfl
        unfold evalTranspose at hTr
        rw [ite_eq_left hCond3, dite_eq_left hNInPos] at hTr
        cases hTr
        have hP2 : shapeProd (#[h, k, m] : Array Nat).toList = shapeProd t2.shape := by
          rw [hT2Sh]; simp [shapeProd]
        have hPos2 : (#[h, k, m] : Array Nat).all (· > 0) = true := by
          rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
          match i with | 0 => simp [hh] | 1 => simp [hk] | 2 => simp [hm]
        unfold evalReshape; rw [dite_eq_left hP2, ite_eq_left hPos2]
        apply congrArg some
        apply tensorVal_ext_u16 (by simpa using hTrSh3.symm)
        intro i h1 h2
        have hi' : i < shapeProd [1, h, k, m] := by simpa [shapeProd] using h1
        obtain ⟨hHi, hKi, hMi, _, hFl⟩ := unflatten_4d_coords hh hk hm hi'
        let hi := i / (k * m); let ki := (i % (k * m)) / m; let mi := i % m
        have h1' : flatIndex [1, h, k, m] [0, hi, ki, mi] < shapeProd t2.shape := by
          rw [hT2Sh]; exact flatIndex_4d_lt_aux hHi hKi hMi
        have h2' : flatIndex [1, h, m, k] [0, hi, mi, ki] < shapeProd t1.shape :=
          flatIndex_4d_lt_aux hHi hMi hKi
        have hArg : (⟨i, hP2 ▸ h1⟩ : Fin (shapeProd t2.shape)) = ⟨flatIndex [1, h, k, m] [0, hi, ki, mi], h1'⟩ :=
          Fin.ext hFl.symm
        dsimp only
        rw [hArg, hT2Data hi ki mi hHi hKi hMi h1' h2']
        dsimp only [t1]
        have hUnf3 : unflatten [h, k, m] i = [hi, ki, mi] := by
          simp [unflatten, shapeProd, hi, ki, mi, Nat.mod_mod_of_dvd i (Nat.dvd_mul_left m k)]
        have hR3 : List.range ([h, m, k] : List Nat).length = [0, 1, 2] := rfl
        have hInC : ((List.range tv.shape.length).map fun a =>
            (unflatten (transposeShape tv.shape #[0, 2, 1]) i).getD ((invPerm #[0, 2, 1]).getD a 0) 0) =
            [hi, mi, ki] := by rw [hTrSh3, hUnf3, hInv3, hTvSh, hR3]; simp
        rw [hInC]
        have hLtTv : flatIndex tv.shape [hi, mi, ki] < shapeProd tv.shape := by
          rw [hTvSh]
          have := flatIndex_4d_lt_aux hHi hMi hKi
          simpa [flatIndex, shapeProd] using this
        simp only [hLtTv, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; rw [hTvSh]; simp [flatIndex, shapeProd]
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_b4d", op := .reshape #[1, h, m, k], inputs := #[inVid],
        outputs := #[(nextVid, { shape := #[1, h, m, k], dtype := .fp16 })]
      }
      let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
      have hNd1 : evalNode onnxCoreQuantSem envCore r1Nd = some env1 :=
        evalSingleOutputNode_sem onnxCoreQuantSem envCore r1Nd [liftFp16Tensor tv] nextVid _ t1 rfl
          (by simp [r1Nd, lookupAll, hCore])
          (by simp [r1Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1])
          rfl
      obtain ⟨envMidTr, hNvCEq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeHW_sim (envCore := env1) hHW hh hm hk (by omega) (by simp [env1, Env.set]) rfl hTr2
      let env2 := Env.set envMidTr vTr (liftFp16Tensor t2)
      let r2Nd : IRNode CoreOp := {
        name := baseName, op := .reshape #[h, k, m], inputs := #[vTr],
        outputs := #[(nvC, { shape := #[h, k, m], dtype := .fp16 })]
      }
      have hYSh : y.shape = [h, k, m] := by
        unfold evalReshape at hRsh2; split at hRsh2; split at hRsh2; cases hRsh2; rfl; cases hRsh2; cases hRsh2
      have hNd2 : evalNode onnxCoreQuantSem env2 r2Nd = some (Env.set env2 nvC (liftFp16Tensor y)) :=
        evalSingleOutputNode_sem onnxCoreQuantSem env2 r2Nd [liftFp16Tensor t2] nvC _ y rfl
          (by simp [r2Nd, lookupAll, env2, Env.set])
          (by simp [r2Nd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
          (by simpa [r2Nd] using hYSh)
      refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro nd hnd a hOp
        rcases List.mem_append.mp hnd with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · rcases List.mem_singleton.mp h1a with rfl; cases hOp
          · exact hNoLutTr nd h1b a hOp
        · rcases List.mem_singleton.mp h2 with rfl; cases hOp
      · rw [evalNodes_append, evalNodes_append]
        change ((evalNodes onnxCoreQuantSem envCore [r1Nd]).bind
          (fun e => evalNodes onnxCoreQuantSem e trNds)).bind
          (fun e => evalNodes onnxCoreQuantSem e [r2Nd]) = some (Env.set env2 nvC (liftFp16Tensor y))
        simp [evalNodes, hNd1, hEvalTr, env2, hNd2]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrLoTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
      · intro v hv
        simp only [env2, Env.set, beq_false_of_ne (by omega : v ≠ vTr)]
        rw [hFrHiTr v (by omega)]
        simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

-- ============================================================================
-- 2D Binary Operand Lifting (`liftBinaryOperand2D`)
-- ============================================================================

theorem liftBinaryOperand2D_sim
    {opName baseName inName : String} {inits : List OnnxInitSpec}
    {nextVid nv1 : Nat} {vid vid1 : ValueId} {sh sh1 : List Nat} {isConst : Bool}
    {nds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar} {tvO : TensorVal UInt16}
    (hLift : liftBinaryOperand2D opName baseName inits nextVid inName vid sh isConst =
      .ok (nv1, vid1, sh1, nds))
    (hVidLt : vid < nextVid)
    (hOnnx : onnxValEnvLookup envOnnx inName = some tvO)
    (hCore : envCore vid = some (liftFp16Tensor (if isConst then tvO else liftOnnxToCoreTensorVal tvO)))
    (hShO : tvO.shape = sh)
    (hInit : InitEnvMatch inits envOnnx)
    (hPos : sh.all (· > 0) = true) :
    ∃ envMid : Env CoreQuantScalar,
      nextVid ≤ nv1 ∧
      vid1 < nv1 ∧
      sh1 = (liftOnnxTensorVal2DTo3D tvO).shape ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid vid1 = some (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) := by
  unfold liftBinaryOperand2D at hLift
  cases hSh : sh with
  | nil =>
    rw [hSh] at hLift; cases hLift
    have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
      unfold liftOnnxTensorVal2DTo3D; split
      · rename_i _ _ h; rw [hShO, hSh] at h; cases h
      · rfl
    have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
      cases isConst
      · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
      · rfl
    rw [hCoreEq] at hCore
    exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
      rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | cons a r1 =>
    cases r1 with
    | nil =>
      rw [hSh] at hLift; cases hLift
      have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
        unfold liftOnnxTensorVal2DTo3D; split
        · rename_i _ _ h; rw [hShO, hSh] at h; cases h
        · rfl
      have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
        cases isConst
        · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
        · rfl
      rw [hCoreEq] at hCore
      exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
        rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
    | cons b r2 =>
      cases r2 with
      | cons c r3 =>
        rw [hSh] at hLift; cases hLift
        have hEq3 : liftOnnxTensorVal2DTo3D tvO = tvO := by
          unfold liftOnnxTensorVal2DTo3D; split
          · rename_i _ _ h; rw [hShO, hSh] at h; cases h
          · rfl
        have hCoreEq : (if isConst then tvO else liftOnnxToCoreTensorVal tvO) = tvO := by
          cases isConst
          · exact liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO, hSh]; rfl)
          · rfl
        rw [hCoreEq] at hCore
        exact ⟨envCore, Nat.le_refl _, hVidLt, by rw [hEq3, hShO, hSh], (fun _ h => by cases h),
          rfl, by rw [hEq3]; exact hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
      | nil =>
        rw [hSh] at hLift hShO hPos
        have hPosAB : 0 < a ∧ 0 < b := by
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq] at hPos
          exact hPos
        have hLift3Sh : (liftOnnxTensorVal2DTo3D tvO).shape = [1, a, b] := by
          unfold liftOnnxTensorVal2DTo3D; split
          · rename_i m k hEq; rw [hShO] at hEq; injection hEq with h1 h2; injection h2 with h3 _; subst h1 h3; rfl
          · rename_i hC; exact absurd hShO (hC a b)
        cases isConst with
        | true =>
          dsimp only at hLift
          cases hSp : lookupOnnxInitSpec inits inName with
          | none => simp [hSp] at hLift
          | some spec =>
            simp only [hSp] at hLift
            rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
            have hSpecOnnx := hInit inName spec hSp
            have hTvEq : tvO = { shape := spec.shape, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 } :=
              Option.some.inj (hOnnx.symm.trans hSpecOnnx)
            have hSpSh : spec.shape = [a, b] := by
              have : tvO.shape = spec.shape := by rw [hTvEq]
              exact this.symm.trans hShO
            have hSz3 : spec.fp16Bytes.size = 2 * shapeProd [1, a, b] := by
              have hSz := spec.bytesSize
              rw [hSpSh] at hSz
              simpa [shapeProd] using hSz
            have hPos3 : ([1, a, b] : List Nat).all (· > 0) = true := by
              simp [hPosAB.1, hPosAB.2]
            let tvC : TensorVal UInt16 := { shape := [1, a, b], data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 }
            have hEvalC : evalNode onnxCoreQuantSem envCore {
                name := s!"{baseName}_c3d", op := .const (.fp16 spec.fp16Bytes),
                inputs := #[], outputs := #[(nextVid, { shape := #[1, a, b], dtype := .fp16 })]
              } = some (Env.set envCore nextVid (liftFp16Tensor tvC)) :=
              evalCoreConstNode_sim envCore s!"{baseName}_c3d" spec.fp16Bytes [1, a, b] nextVid hPos3 hSz3
            have hTvCEq : tvC = liftOnnxTensorVal2DTo3D tvO := by
              apply tensorVal_ext_u16 hLift3Sh.symm
              intro i h1 h2
              have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [tvC, shapeProd] using h1
              rw [liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2']
              generalize hTvGen : tvO = tvG at hTvEq h2' ⊢
              subst hTvEq; rfl
            refine ⟨Env.set envCore nextVid (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)),
              Nat.le_succ _, Nat.lt_succ_self _, hLift3Sh.symm, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx c hOp; rcases List.mem_singleton.mp hx with rfl; cases hOp
            · unfold evalNodes; rw [hEvalC, hTvCEq]; rfl
            · simp [Env.set]
            · intro v hv; simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)]
            · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLift hCore
          by_cases hGe : (a >= 2 && b >= 1) = true
          · simp only [hGe, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLift
            rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
            have hLiftEq : liftOnnxToCoreTensorVal tvO = liftOnnxTensorVal2DTo3D tvO := by
              apply tensorVal_ext_u16
              · rw [liftOnnxToCoreTensorVal_shape, hShO, hLift3Sh]; simp [onnxShapeToCoreShape, hGe]
              · intro i h1 h2
                have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [hLift3Sh, shapeProd] using h2
                rw [liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2']; rfl
            rw [hLiftEq] at hCore
            exact ⟨envCore, Nat.le_refl _, hVidLt, hLift3Sh.symm, (fun _ h => by cases h),
              rfl, hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          · have hGeF : (a >= 2 && b >= 1) = false := Bool.eq_false_iff.mpr hGe
            simp only [hGeF, Bool.false_eq_true, ↓reduceIte] at hLift
            cases hEmit : emitReshapeBridged s!"{baseName}_r3d" vid (onnxShapeToCoreShape [a, b]) [1, a, b] nextVid with
            | mk nvR pairR =>
              cases pairR with
              | mk outVidR ndsR =>
                rw [hEmit] at hLift
                dsimp only at hLift
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLift
                rcases hLift with ⟨rfl, rfl, rfl, rfl⟩
                have hSelf : liftOnnxToCoreTensorVal tvO = tvO :=
                  liftOnnxToCoreTensorVal_eq_self tvO (by rw [hShO]; simp [onnxShapeToCoreShape, hGeF])
                rw [hSelf] at hCore
                have hTvCoreSh : tvO.shape = onnxShapeToCoreShape [a, b] := by
                  rw [hShO]; simp [onnxShapeToCoreShape, hGeF]
                have hRsh : evalReshape #[1, a, b] tvO = some (liftOnnxTensorVal2DTo3D tvO) := by
                  unfold evalReshape
                  have hProd : shapeProd (#[1, a, b] : Array Nat).toList = shapeProd tvO.shape := by
                    rw [hShO]; simp [shapeProd]
                  have hPosArr : (#[1, a, b] : Array Nat).all (· > 0) = true := by
                    rw [Array.all_eq_true]; intro i hi
                    have : i < 3 := hi
                    match i with | 0 => simp | 1 => simp [hPosAB.1] | 2 => simp [hPosAB.2]
                  rw [dite_eq_left hProd, ite_eq_left hPosArr]
                  congr 1
                  apply tensorVal_ext_u16 hLift3Sh.symm
                  intro i h1 h2
                  have h2' : i < shapeProd tvO.shape := by rw [hShO]; simpa [shapeProd] using h1
                  exact (liftOnnxTensorVal2DTo3D_data tvO hShO i h2 h2').symm
                obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalNds, hFrLo, hFrHi⟩ :=
                  emitReshapeBridged_sim hEmit hVidLt hCore hTvCoreSh hRsh
                refine ⟨Env.set envMid outVidR (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvO)),
                  by rw [hNvEq]; exact Nat.le_succ_of_le hLeOut,
                  by rw [hNvEq]; exact Nat.lt_succ_self _,
                  hLift3Sh.symm, hNoLut, hEvalNds, ?_, ?_, ?_⟩
                · simp [Env.set]
                · intro v hv
                  simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR)]
                  exact hFrLo v hv
                · intro v hv
                  simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR)]
                  exact hFrHi v (by omega)

-- ============================================================================
-- Constant Materialization (`materializeConstAsActivation`)
-- ============================================================================

end Vane.Proofs.E2E
