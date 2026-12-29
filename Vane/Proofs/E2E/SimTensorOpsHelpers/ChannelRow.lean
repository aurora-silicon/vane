module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimHelpers
public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.CoreToHwx.Common.Fp16Lift
public section

/-!
# Channel/Row & Chunked HW Transpose (`Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow`)

Row-to-channel, channel-to-row, chunked HW transpose, and HW flattening simulation lemmas. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem emitRowToChannel_sim
    {baseName : String} {inVid outVid nextVid nv1 n : Nat}
    {outSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitRowToChannel baseName inVid n outSh nextVid = (nv1, outVid, nds))
    (hn : 0 < n)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvProd : shapeProd tv.shape = n)
    (hRsh : evalReshape outSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  unfold emitRowToChannel at hEmit
  rcases Prod.mk.inj hEmit with ⟨rfl, hEmit'⟩
  rcases Prod.mk.inj hEmit' with ⟨rfl, rfl⟩
  have hProd1 : shapeProd (#[1, 1, 1, n] : Array Nat).toList = shapeProd tv.shape := by
    rw [hTvProd]; simp [shapeProd]
  have hPos1 : (#[1, 1, 1, n] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp [hn]
  let t1 : TensorVal UInt16 := { shape := [1, 1, 1, n], data := fun idx => tv.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, 1, 1, n] tv = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  obtain ⟨t2, hTr, hT2Sh, hT2Data⟩ := evalTranspose_0321_111n hn t1 rfl
  have hRsh2 : evalReshape outSh.toArray t2 = some y := by
    unfold evalReshape at hRsh ⊢
    split at hRsh
    · rename_i hPOut
      split at hRsh
      · rename_i hPosOut
        have hPOut2 : shapeProd outSh.toArray.toList = shapeProd t2.shape := by
          rw [hPOut, hTvProd, hT2Sh]; simp [shapeProd]
        rw [dite_eq_left hPOut2, ite_eq_left hPosOut]
        cases hRsh
        apply congrArg some
        apply tensorVal_ext_u16 (by rfl)
        intro i h1 h2
        have h1' : i < shapeProd t1.shape := by rw [hPOut2, hT2Sh] at h1; simpa [t1, shapeProd] using h1
        rw [← hT2Data i h1' (hPOut2 ▸ h1)]
      · cases hRsh
    · cases hRsh
  have hYSh : y.shape = outSh := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · cases hRsh; simp
      · cases hRsh
    · cases hRsh
  let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t2)
  have hNd1 : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r4d", op := .reshape #[1, 1, 1, n],
      inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    } = some env1 :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ t1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1]) rfl
  have hNd2 : evalNode onnxCoreQuantSem env1 {
      name := s!"{baseName}_w2c", op := .transpose #[0, 3, 2, 1],
      inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, n, 1, 1], dtype := .fp16 })]
    } = some env2 :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor t1] (nextVid + 1) _ t2 rfl
      (by simp [lookupAll, env1, Env.set])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
      (by simpa using hT2Sh)
  have hNd3 : evalNode onnxCoreQuantSem env2 {
      name := baseName, op := .reshape outSh.toArray,
      inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor y)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor t2] (nextVid + 2) _ y rfl
      (by simp [lookupAll, env2, Env.set])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
      (by simpa using hYSh)
  refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro nd hnd a hOp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases hOp
  · simp [evalNodes, hNd1, hNd2, hNd3]
  · intro v hv
    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
      beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv
    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
      beq_false_of_ne (by omega : v ≠ nextVid)]

/-- Generic chunk-induction lemma for 128-element slice+transpose emitters
    (`emitChannelToRowChunks` and `emitChunkedTransposeHWChunks`). -/
theorem emitSliceTransposeChunks_sim
    {inVid total outC outH : Nat}
    {emitFn : Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)}
    {tv : TensorVal UInt16}
    {P : Nat → TensorVal UInt16 → Nat → Prop}
    (hZero : ∀ off nv, emitFn 0 off nv = (nv, [], []))
    (hSuccGe : ∀ f off nv, off ≥ total → emitFn (f + 1) off nv = (nv, [], []))
    (hSuccStep : ∀ f off nv, off < total →
      let chunk := min 128 (total - off)
      ∃ (slNd trNd : IRNode CoreOp),
        (∀ a, slNd.op ≠ .lut a) ∧
        (∀ a, trNd.op ≠ .lut a) ∧
        (∀ nvR vidsR ndsR,
          emitFn f (off + chunk) (nv + 2) = (nvR, vidsR, ndsR) →
          emitFn (f + 1) off nv = (nvR, (nv + 1) :: vidsR, slNd :: trNd :: ndsR)) ∧
        (∀ env : Env CoreQuantScalar,
          env inVid = some (liftFp16Tensor tv) →
          ∃ tSl tTr : TensorVal UInt16,
            evalNode onnxCoreQuantSem env slNd = some (Env.set env nv (liftFp16Tensor tSl)) ∧
            evalNode onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) trNd =
              some (Env.set (Env.set env nv (liftFp16Tensor tSl)) (nv + 1) (liftFp16Tensor tTr)) ∧
            tTr.shape = [1, outC, outH, chunk] ∧
            ∀ coord, coord < chunk → P (off + coord) tTr coord))
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar)
    (hEmit : emitFn fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hOffLe : off ≤ total) (hFuel : total - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv)) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < total → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = total - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, outC, outH, d]) ∧
      (∀ coord, coord < total - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          P (off + coord) t loc) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCore with
  | zero =>
    rw [hZero] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hOffEq : off = total := by omega
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), by simp [hOffEq],
      (fun _ h => by cases h), (fun _ h => by omega)⟩
  | succ f ih =>
    by_cases hGe : off ≥ total
    · rw [hSuccGe f off nextVid hGe] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hOffEq : off = total := by omega
      refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), by simp [hOffEq],
        (fun _ h => by cases h), (fun _ h => by omega)⟩
    · have hLt : off < total := by omega
      let chunk := min 128 (total - off)
      have hChunkPos : 0 < chunk := by omega
      have hOffChunkLe : off + chunk ≤ total := by omega
      obtain ⟨slNd, trNd, hSlNoLut, hTrNoLut, hUnf, hStepEval⟩ := hSuccStep f off nextVid hLt
      cases hRec : emitFn f (off + chunk) (nextVid + 2) with
      | mk nvR pairR =>
        rcases pairR with ⟨vidsR, ndsR⟩
        rw [hUnf nvR vidsR ndsR hRec] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨tSl, tTr, hNdSl, hNdTr, hTTrSh, hStepP⟩ := hStepEval envCore hCore
        let env1 := Env.set envCore nextVid (liftFp16Tensor tSl)
        let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tTr)
        have hCore2 : env2 inVid = some (liftFp16Tensor tv) := by
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : inVid ≠ nextVid + 1),
            beq_false_of_ne (by omega : inVid ≠ nextVid), hCore]
        obtain ⟨envMid, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, _, hSumR, hShsR, hCL_R⟩ :=
          ih (off + chunk) (nextVid + 2) nvR vidsR ndsR env2 hRec hOffChunkLe (by omega) (by omega) hCore2
        have hEnvMidTr : envMid (nextVid + 1) = some (liftFp16Tensor tTr) := by
          rw [hFrLoR (nextVid + 1) (by omega)]; simp [env2, Env.set]
        refine ⟨envMid, tTr :: tsR, by omega, ?_, ?_, ?_, ?_, ?_,
          (fun _ => List.cons_ne_nil tTr tsR), ?_, ?_, ?_⟩
        · intro nd hnd a
          rcases List.mem_cons.mp hnd with rfl | hnd1
          · exact hSlNoLut a
          · rcases List.mem_cons.mp hnd1 with rfl | hnd2
            · exact hTrNoLut a
            · exact hNoLutR nd hnd2 a
        · simp only [evalNodes]; rw [hNdSl]; dsimp only; rw [hNdTr]; exact hEvalR
        · simp [lookupAll, hEnvMidTr, hLuR]
        · intro v hv
          rw [hFrLoR v (by omega)]
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
            beq_false_of_ne (by omega : v ≠ nextVid)]
        · intro v hv
          rw [hFrHiR v hv]
          simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
            beq_false_of_ne (by omega : v ≠ nextVid)]
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift_h (fun t : TensorVal UInt16 => t.shape.getD 3 0) tsR, hSumR, hTTrSh]
          simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | htR
          · exact ⟨chunk, hChunkPos, hTTrSh⟩
          · exact hShsR t htR
        · intro coord hCoord
          by_cases hLtC : coord < chunk
          · refine ⟨tTr, coord, by rw [hTTrSh]; exact hLtC, ?_, hStepP coord hLtC⟩
            unfold concatLookup
            simp only [hTTrSh, List.getD_cons_zero, List.getD_cons_succ]
            exact ite_eq_left hLtC
          · obtain ⟨t, loc, hLoc, hCL, hDat⟩ := hCL_R (coord - chunk) (by omega)
            have hIdx : off + chunk + (coord - chunk) = off + coord := by omega
            rw [hIdx] at hDat
            refine ⟨t, loc, hLoc, ?_, hDat⟩
            unfold concatLookup
            simp only [hTTrSh, List.getD_cons_zero, List.getD_cons_succ]
            rw [ite_eq_right hLtC]; exact hCL

private theorem emitChannelToRowChunks_sim
    {baseName : String} {v4d n : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (t1 : TensorVal UInt16)
    (hEmit : emitChannelToRowChunks baseName v4d n fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hn : 0 < n) (hOffLe : off ≤ n) (hFuel : n - off ≤ fuel)
    (hVidLt : v4d < nextVid)
    (hCore : envCore v4d = some (liftFp16Tensor t1))
    (hT1Sh : t1.shape = [1, n, 1, 1]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < n → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = n - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, 1, 1, d]) ∧
      (∀ coord, coord < n - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          ∀ (h1 : loc < shapeProd t.shape) (h2 : off + coord < shapeProd t1.shape),
            t.data ⟨loc, h1⟩ = t1.data ⟨off + coord, h2⟩) :=
  emitSliceTransposeChunks_sim (inVid := v4d) (total := n) (outC := 1) (outH := 1)
    (emitFn := emitChannelToRowChunks baseName v4d n) (tv := t1)
    (P := fun absIdx t loc =>
      ∀ (h1 : loc < shapeProd t.shape) (h2 : absIdx < shapeProd t1.shape),
        t.data ⟨loc, h1⟩ = t1.data ⟨absIdx, h2⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hGe => by unfold emitChannelToRowChunks; simp [hGe])
    (fun f off' nv hLt => by
      refine ⟨
        { name := s!"{baseName}_sl_{off'}",
          op := .slice #[0, off', 0, 0] #[1, off' + min 128 (n - off'), 1, 1] #[1, 1, 1, 1],
          inputs := #[v4d], outputs := #[(nv, { shape := #[1, min 128 (n - off'), 1, 1], dtype := .fp16 })] },
        { name := s!"{baseName}_tr_{off'}",
          op := .transpose #[0, 3, 2, 1],
          inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, 1, 1, min 128 (n - off')], dtype := .fp16 })] },
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun nvR vidsR ndsR hRec => by
          unfold emitChannelToRowChunks
          simp only [show ¬(off' ≥ n) by omega, ↓reduceIte, hRec]),
        fun env hEnv => by
          have hChunkPos : 0 < min 128 (n - off') := by omega
          have hOffChunk : off' + min 128 (n - off') ≤ n := by omega
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ := evalSlice_axis1_1n11 hn hChunkPos hOffChunk t1 hT1Sh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ := evalTranspose_0321_1n11 hChunkPos tSl hTSlSh
          refine ⟨tSl, tTr,
            evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor t1] nv _ tSl rfl
              (by simp [lookupAll, hEnv])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh),
            evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
              [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
              (by simp [lookupAll, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh),
            hTTrSh, fun coord hLtC h1 h2 => by
              have h1' : coord < shapeProd tSl.shape := by rw [hTSlSh]; simpa [shapeProd] using hLtC
              rw [← hTTrData coord h1' h1, hTSlData coord h1' h2]⟩⟩)
    fuel off nextVid nv1 chunkVids chunkNds envCore hEmit hOffLe hFuel hVidLt hCore

theorem emitChannelToRow_sim
    {baseName : String} {inVid outVid nextVid nv1 n : Nat}
    {outSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChannelToRow baseName inVid n outSh nextVid = (nv1, outVid, nds))
    (hn : 0 < n)
    (_hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvProd : shapeProd tv.shape = n)
    (hRsh : evalReshape outSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hProd1 : shapeProd (#[1, n, 1, 1] : Array Nat).toList = shapeProd tv.shape := by
    rw [hTvProd]; simp [shapeProd]
  have hPos1 : (#[1, n, 1, 1] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]; intro i hi; have : i < 4 := hi
    match i with | 0 => simp | 1 => simp [hn] | 2 => simp | 3 => simp
  let t1 : TensorVal UInt16 := { shape := [1, n, 1, 1], data := fun idx => tv.data ⟨idx.val, hProd1 ▸ idx.isLt⟩ }
  have hRsh1 : evalReshape #[1, n, 1, 1] tv = some t1 := by
    unfold evalReshape; rw [dite_eq_left hProd1, ite_eq_left hPos1]
  have hYSh : y.shape = outSh := by
    unfold evalReshape at hRsh
    split at hRsh
    · split at hRsh
      · cases hRsh; simp
      · cases hRsh
    · cases hRsh
  let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
  have hNd1 : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r4d", op := .reshape #[1, n, 1, 1],
      inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, n, 1, 1], dtype := .fp16 })]
    } = some env1 :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ t1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1]) rfl
  have hRshFrom111n : ∀ (tW : TensorVal UInt16), tW.shape = [1, 1, 1, n] →
      (∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd tW.shape),
        t1.data ⟨i, h1⟩ = tW.data ⟨i, h2⟩) →
      evalReshape outSh.toArray tW = some y := by
    intro tW hTWSh hTWData
    unfold evalReshape at hRsh ⊢
    split at hRsh
    · rename_i hPOut
      split at hRsh
      · rename_i hPosOut
        have hPOut2 : shapeProd outSh.toArray.toList = shapeProd tW.shape := by
          rw [hPOut, hTvProd, hTWSh]; simp [shapeProd]
        rw [dite_eq_left hPOut2, ite_eq_left hPosOut]
        cases hRsh
        apply congrArg some
        apply tensorVal_ext_u16 (by rfl)
        intro i h1 h2
        have h1' : i < shapeProd t1.shape := by rw [hPOut2, hTWSh] at h1; simpa [t1, shapeProd] using h1
        rw [← hTWData i h1' (hPOut2 ▸ h1)]
      · cases hRsh
    · cases hRsh
  unfold emitChannelToRow at hEmit
  by_cases hLe128 : n ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    obtain ⟨t2, hTr, hT2Sh, hT2Data⟩ := evalTranspose_0321_1n11 hn t1 rfl
    have hRsh2 := hRshFrom111n t2 hT2Sh hT2Data
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t2)
    have hNd2 : evalNode onnxCoreQuantSem env1 {
        name := s!"{baseName}_c2w", op := .transpose #[0, 3, 2, 1],
        inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, 1, 1, n], dtype := .fp16 })]
      } = some env2 :=
      evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor t1] (nextVid + 1) _ t2 rfl
        (by simp [lookupAll, env1, Env.set])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
        (by simpa using hT2Sh)
    have hNd3 : evalNode onnxCoreQuantSem env2 {
        name := baseName, op := .reshape outSh.toArray,
        inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
      } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor t2] (nextVid + 2) _ y rfl
        (by simp [lookupAll, env2, Env.set])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
        (by simpa using hYSh)
    refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · intro nd hnd a hOp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl <;> cases hOp
    · simp [evalNodes, hNd1, hNd2, hNd3]
    · intro v hv
      simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
        beq_false_of_ne (by omega : v ≠ nextVid)]
    · intro v hv
      simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
        beq_false_of_ne (by omega : v ≠ nextVid)]
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChannelToRowChunks baseName nextVid n n 0 (nextVid + 1) with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitChannelToRowChunks_sim n 0 (nextVid + 1) nvC vidsC ndsC env1 t1 hChunks
            hn (Nat.zero_le _) (by omega) (by omega) (by simp [env1, Env.set]) rfl
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d (by decide : 0 < 1) (by decide : 0 < 1) hn tsC (hNEC hn) (by simpa using hSumC) hShsC
        have hTCatEq : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd tCat.shape),
            t1.data ⟨i, h1⟩ = tCat.data ⟨i, h2⟩ := by
          intro i h1 h2
          have hiLt : i < n := by rw [hTCatSh] at h2; simpa [shapeProd] using h2
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C i (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hCi : i / (1 * n) = 0 := by rw [Nat.one_mul]; exact Nat.div_eq_of_lt hiLt
          have hWi : (i % (1 * n)) / n = 0 := by
            rw [Nat.one_mul, Nat.mod_eq_of_lt hiLt]; exact Nat.div_eq_of_lt hiLt
          have hDi : i % n = i := Nat.mod_eq_of_lt hiLt
          have hFlSrc : flatIndex tSrc.shape [0, 0, 0, loc] = loc := by
            rw [hTSrcSh]; simp [flatIndex, shapeProd]
          have hLocLt : loc < shapeProd tSrc.shape := by
            rw [hTSrcSh] at hLoc ⊢; simpa [shapeProd] using hLoc
          have hFlt : flatIndex tSrc.shape [0, i / (1 * n), (i % (1 * n)) / n, loc] < shapeProd tSrc.shape := by
            rw [hCi, hWi, hFlSrc]; exact hLocLt
          have hCatVal := hTCatData i h2 tSrc loc (by rwa [hDi]) hFlt
          rw [hCatVal]
          have hArg : (⟨flatIndex tSrc.shape [0, i / (1 * n), (i % (1 * n)) / n, loc], hFlt⟩ : Fin (shapeProd tSrc.shape)) =
              ⟨loc, hLocLt⟩ := by apply Fin.ext; dsimp only; rw [hCi, hWi, hFlSrc]
          rw [hArg]
          have hDat' := hDat hLocLt (by simpa using h1)
          rw [hDat']; congr 1; exact Fin.ext (Nat.zero_add i).symm
        have hRsh2 := hRshFrom111n tCat hTCatSh hTCatEq
        let envCat := Env.set envC nvC (liftFp16Tensor tCat)
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := s!"{baseName}_cat", op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, 1, 1, n], dtype := .fp16 })]
          } = some envCat :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ tCat rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
            (by simpa using hTCatSh)
        have hNdR2 : evalNode onnxCoreQuantSem envCat {
            name := baseName, op := .reshape outSh.toArray,
            inputs := #[nvC], outputs := #[(nvC + 1, { shape := outSh.toArray, dtype := .fp16 })]
          } = some (Env.set envCat (nvC + 1) (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCat _ [liftFp16Tensor tCat] (nvC + 1) _ y rfl
            (by simp [lookupAll, envCat, Env.set])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh2])
            (by simpa using hYSh)
        refine ⟨envCat, rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · rcases List.mem_singleton.mp h1a with rfl; cases hOp
            · exact hNoLutC nd h1b a hOp
          · rcases List.mem_cons.mp h2 with rfl | h2b
            · cases hOp
            · rcases List.mem_singleton.mp h2b with rfl; cases hOp
        · rw [evalNodes_append, evalNodes_append]
          simp only [evalNodes, hNd1, Option.bind_some, hEvalC, hNdCat, hNdR2]
        · intro v hv
          simp only [envCat, Env.set, beq_false_of_ne (by omega : v ≠ nvC)]
          rw [hFrLoC v (by omega)]
          simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
        · intro v hv
          simp only [envCat, Env.set, beq_false_of_ne (by omega : v ≠ nvC)]
          rw [hFrHiC v (by omega)]
          simp [env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem emitChunkedTransposeHWChunks_sim
    {baseName : String} {inVid c h w : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitChunkedTransposeHWChunks baseName inVid c h w fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOffLe : off ≤ h) (hFuel : h - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ chunkNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (off < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = h - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, w, d]) ∧
      (∀ coord, coord < h - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 3 0 ∧
          concatLookup 3 ts coord = some (t, loc) ∧
          ∀ ci wi, ci < c → wi < w →
            ∀ (h1 : flatIndex t.shape [0, ci, wi, loc] < shapeProd t.shape)
              (h2 : flatIndex tv.shape [0, ci, off + coord, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, wi, loc], h1⟩ =
                tv.data ⟨flatIndex tv.shape [0, ci, off + coord, wi], h2⟩) :=
  emitSliceTransposeChunks_sim (inVid := inVid) (total := h) (outC := c) (outH := w)
    (emitFn := emitChunkedTransposeHWChunks baseName inVid c h w) (tv := tv)
    (P := fun absIdx t loc =>
      ∀ ci wi, ci < c → wi < w →
        ∀ (h1 : flatIndex t.shape [0, ci, wi, loc] < shapeProd t.shape)
          (h2 : flatIndex tv.shape [0, ci, absIdx, wi] < shapeProd tv.shape),
          t.data ⟨flatIndex t.shape [0, ci, wi, loc], h1⟩ =
            tv.data ⟨flatIndex tv.shape [0, ci, absIdx, wi], h2⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hGe => by unfold emitChunkedTransposeHWChunks; simp [hGe])
    (fun f off' nv hLt => by
      refine ⟨
        { name := s!"{baseName}_sl_{off'}",
          op := .slice #[0, 0, off', 0] #[1, c, off' + min 128 (h - off'), w] #[1, 1, 1, 1],
          inputs := #[inVid], outputs := #[(nv, { shape := #[1, c, min 128 (h - off'), w], dtype := .fp16 })] },
        { name := s!"{baseName}_tr_{off'}",
          op := .transpose #[0, 1, 3, 2],
          inputs := #[nv], outputs := #[(nv + 1, { shape := #[1, c, w, min 128 (h - off')], dtype := .fp16 })] },
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun nvR vidsR ndsR hRec => by
          unfold emitChunkedTransposeHWChunks
          simp only [show ¬(off' ≥ h) by omega, ↓reduceIte, hRec]),
        fun env hEnv => by
          have hChunkPos : 0 < min 128 (h - off') := by omega
          have hOffChunk : off' + min 128 (h - off') ≤ h := by omega
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
            evalSlice_axis2_4d hc hh hw hChunkPos hOffChunk tv hTvSh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ :=
            evalTranspose_0132_4d hc hChunkPos hw tSl hTSlSh
          refine ⟨tSl, tTr,
            evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor tv] nv _ tSl rfl
              (by simp [lookupAll, hEnv])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh),
            evalSingleOutputNode_sem onnxCoreQuantSem (Env.set env nv (liftFp16Tensor tSl)) _
              [liftFp16Tensor tSl] (nv + 1) _ tTr rfl
              (by simp [lookupAll, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh),
            hTTrSh, fun coord hLtC ci wi hCi hWi h1 h2 => by
              have h1' : flatIndex [1, c, w, min 128 (h - off')] [0, ci, wi, coord] < shapeProd tTr.shape := by
                rw [hTTrSh]; exact flatIndex_4d_lt_aux hCi hWi hLtC
              have hSlLt : flatIndex [1, c, min 128 (h - off'), w] [0, ci, coord, wi] < shapeProd tSl.shape := by
                rw [hTSlSh]; exact flatIndex_4d_lt_aux hCi hLtC hWi
              have h2' : flatIndex [1, c, h, w] [0, ci, off' + coord, wi] < shapeProd tv.shape := by
                rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) hWi
              have hArg1 : (⟨flatIndex tTr.shape [0, ci, wi, coord], h1⟩ : Fin (shapeProd tTr.shape)) =
                  ⟨flatIndex [1, c, w, min 128 (h - off')] [0, ci, wi, coord], h1'⟩ := by
                apply Fin.ext; dsimp only; rw [hTTrSh]
              have hArg2 : (⟨flatIndex tv.shape [0, ci, off' + coord, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                  ⟨flatIndex [1, c, h, w] [0, ci, off' + coord, wi], h2'⟩ := by
                apply Fin.ext; dsimp only; rw [hTvSh]
              rw [hArg1, hArg2, hTTrData ci wi coord hCi hWi hLtC h1' hSlLt,
                hTSlData ci coord wi hCi hLtC hWi hSlLt h2']⟩⟩)
    fuel off nextVid nv1 chunkVids chunkNds envCore hEmit hOffLe hFuel hVidLt hCore

theorem emitChunkedTransposeHW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitChunkedTransposeHW baseName inVid c h w nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hTr : evalTranspose #[0, 1, 3, 2] tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  obtain ⟨yRef, hTrRef, hYRefSh, hYRefData⟩ := evalTranspose_0132_4d hc hh hw tv hTvSh
  have hYEq : y = yRef := Option.some.inj (hTr.symm.trans hTrRef)
  subst hYEq
  unfold emitChunkedTransposeHW at hEmit
  by_cases hLe128 : h ≤ 128
  · simp only [hLe128, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hNd : evalNode onnxCoreQuantSem envCore {
        name := baseName, op := .transpose #[0, 1, 3, 2],
        inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, c, w, h], dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor y)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ y rfl
        (by simp [lookupAll, hCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTrRef])
        (by simpa using hYRefSh)
    exact ⟨envCore, rfl, Nat.le_refl _,
      (fun nd hnd a hOp => by rcases List.mem_singleton.mp hnd with rfl; cases hOp),
      by simp [evalNodes, hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [hLe128, ↓reduceIte] at hEmit
    cases hChunks : emitChunkedTransposeHWChunks baseName inVid c h w h 0 nextVid with
    | mk nvC pairC =>
      cases pairC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        dsimp only at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvalC, hLuC, hFrLoC, hFrHiC, hNEC, hSumC, hShsC, hCL_C⟩ :=
          emitChunkedTransposeHWChunks_sim h 0 nextVid nvC vidsC ndsC envCore tv hChunks
            hc hh hw (Nat.zero_le _) (by omega) hVidLt hCore hTvSh
        obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
          evalConcat_axis3_4d hc hw hh tsC (hNEC hh) (by simpa using hSumC) hShsC
        have hCatEq : tCat = y := by
          apply tensorVal_ext_u16 (hTCatSh.trans hYRefSh.symm)
          intro i h1 h2
          have hi' : i < shapeProd [1, c, w, h] := by rw [hTCatSh] at h1; exact h1
          obtain ⟨hCi, hWi, hDi, _, hFlOut⟩ := unflatten_4d_coords hc hw hh hi'
          let ci := i / (w * h)
          let wi := (i % (w * h)) / h
          let di := i % h
          obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCL_C di (by omega)
          obtain ⟨dSrc, _, hTSrcSh⟩ := hShsC tSrc (concatLookup_mem hCL)
          have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
          have hFltSrc : flatIndex tSrc.shape [0, ci, wi, loc] < shapeProd tSrc.shape := by
            rw [hTSrcSh]; exact flatIndex_4d_lt_aux hCi hWi hLocLt
          have hFltTv : flatIndex tv.shape [0, ci, 0 + di, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) hWi
          have hCatVal := hTCatData i h1 tSrc loc hCL hFltSrc
          rw [hCatVal, hDat ci wi hCi hWi hFltSrc hFltTv]
          have hYFlLt : flatIndex [1, c, w, h] [0, ci, wi, di] < shapeProd y.shape := by
            rw [hFlOut]; exact h2
          have hTvFlLt : flatIndex [1, c, h, w] [0, ci, di, wi] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt_aux hCi hDi hWi
          have hArgY : (⟨i, h2⟩ : Fin (shapeProd y.shape)) =
              ⟨flatIndex [1, c, w, h] [0, ci, wi, di], hYFlLt⟩ := Fin.ext hFlOut.symm
          rw [hArgY, hYRefData ci wi di hCi hWi hDi hYFlLt hTvFlLt]
          congr 1; apply Fin.ext; dsimp only; rw [hTvSh, Nat.zero_add]
        subst hCatEq
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 3,
            inputs := vidsC.toArray, outputs := #[(nvC, { shape := #[1, c, w, h], dtype := .fp16 })]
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

private theorem emitFlattenHWRows_sim
    {baseName : String} {inVid c h w : Nat}
    (fuel row nextVid nv1 : Nat) (rowVids : List ValueId) (rowNds : List (IRNode CoreOp))
    (envCore : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitFlattenHWRows baseName inVid c h w fuel row nextVid = (nv1, rowVids, rowNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hRowLe : row ≤ h) (hFuel : h - row ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ rowNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore rowNds = some envMid ∧
      lookupAll envMid rowVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      (row < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = (h - row) * w ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, 1]) ∧
      (∀ coord, coord < (h - row) * w →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 2 0 ∧
          concatLookup 2 ts coord = some (t, loc) ∧
          ∀ ci, ci < c →
            ∀ (h1 : flatIndex t.shape [0, ci, loc, 0] < shapeProd t.shape)
              (h2 : flatIndex tv.shape [0, ci, row + coord / w, coord % w] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, loc, 0], h1⟩ =
                tv.data ⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩) := by
  induction fuel generalizing row nextVid nv1 rowVids rowNds envCore with
  | zero =>
    have hGe : row ≥ h := by omega
    unfold emitFlattenHWRows at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun hLt => by omega),
      (by simp [show h - row = 0 by omega]), (fun _ h => by cases h),
      (fun coord hC => by simp [show h - row = 0 by omega] at hC)⟩
  | succ f ih =>
    unfold emitFlattenHWRows at hEmit
    by_cases hGe : row ≥ h
    · simp only [hGe, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun hLt => by omega),
        (by simp [show h - row = 0 by omega]), (fun _ h => by cases h),
        (fun coord hC => by simp [show h - row = 0 by omega] at hC)⟩
    · simp only [hGe, ↓reduceIte] at hEmit
      cases hRec : emitFlattenHWRows baseName inVid c h w f (row + 1) (nextVid + 2) with
      | mk nvR pairR =>
        cases pairR with
        | mk vidsR ndsR =>
          rw [hRec] at hEmit
          dsimp only at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
          obtain ⟨tSl, hSl, hTSlSh, hTSlData⟩ :=
            evalSlice_axis2_4d hc hh hw (by omega : 0 < 1) (by omega : row + 1 ≤ h) tv hTvSh
          obtain ⟨tTr, hTr, hTTrSh, hTTrData⟩ :=
            evalTranspose_0132_4d hc (by omega : 0 < 1) hw tSl hTSlSh
          let env1 := Env.set envCore nextVid (liftFp16Tensor tSl)
          let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tTr)
          have hNdSl : evalNode onnxCoreQuantSem envCore {
              name := s!"{baseName}_fsl_{row}",
              op := .slice #[0, 0, row, 0] #[1, c, row + 1, w] #[1, 1, 1, 1],
              inputs := #[inVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
            } = some env1 :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor tv] nextVid _ tSl rfl
              (by simp [lookupAll, hCore])
              (by simp only [onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hSl))
              (by simpa using hTSlSh)
          have hNdTr : evalNode onnxCoreQuantSem env1 {
              name := s!"{baseName}_ftr_{row}",
              op := .transpose #[0, 1, 3, 2],
              inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, c, w, 1], dtype := .fp16 })]
            } = some env2 :=
            evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor tSl] (nextVid + 1) _ tTr rfl
              (by simp [lookupAll, env1, Env.set])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr])
              (by simpa using hTTrSh)
          have hCore2 : env2 inVid = some (liftFp16Tensor tv) := by
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : inVid ≠ nextVid + 1),
              beq_false_of_ne (by omega : inVid ≠ nextVid), hCore]
          obtain ⟨envMid, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, _, hSumR, hShsR, hCLR⟩ :=
            ih (row + 1) (nextVid + 2) nvR vidsR ndsR env2 hRec (by omega) (by omega) (by omega) hCore2
          have hSumFold : ∀ (xs : List (TensorVal UInt16)) (a : Nat),
              xs.foldl (fun acc t => acc + t.shape.getD 2 0) a =
              a + xs.foldl (fun acc t => acc + t.shape.getD 2 0) 0 := by
            intro xs; induction xs with
            | nil => intro a; simp
            | cons x rs ihs => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihs, ihs (x.shape.getD 2 0)]; omega
          refine ⟨envMid, tTr :: tsR, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ => by simp), ?_, ?_, ?_⟩
          · intro nd hnd a hOp
            rcases List.mem_cons.mp hnd with rfl | hnd1
            · cases hOp
            · rcases List.mem_cons.mp hnd1 with rfl | hMem
              · cases hOp
              · exact hNoLutR nd hMem a hOp
          · simp only [evalNodes, hNdSl, hNdTr, hEvalR]
          · simp only [lookupAll, List.map_cons]
            rw [hFrLoR (nextVid + 1) (by omega)]
            simp [env2, Env.set, hLuR]
          · intro v hv
            rw [hFrLoR v (by omega)]
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
              beq_false_of_ne (by omega : v ≠ nextVid)]
          · intro v hv
            rw [hFrHiR v hv]
            simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
              beq_false_of_ne (by omega : v ≠ nextVid)]
          · simp only [List.foldl_cons, Nat.zero_add]
            rw [hSumFold tsR (tTr.shape.getD 2 0), hSumR, hTTrSh]
            have hSub : h - row = 1 + (h - (row + 1)) := by omega
            rw [hSub, Nat.add_mul, Nat.one_mul]; rfl
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | hMem
            · exact ⟨w, hw, hTTrSh⟩
            · exact hShsR t hMem
          · intro coord hCoord
            by_cases hLtW : coord < w
            · refine ⟨tTr, coord, by rw [hTTrSh]; exact hLtW, ?_, ?_⟩
              · simp [concatLookup, hTTrSh, hLtW]
              · intro ci hCi h1 h2
                have hDiv0 : coord / w = 0 := Nat.div_eq_of_lt hLtW
                have hModId : coord % w = coord := Nat.mod_eq_of_lt hLtW
                have h1' : flatIndex [1, c, w, 1] [0, ci, coord, 0] < shapeProd tTr.shape := by
                  rw [hTTrSh]; exact flatIndex_4d_lt_aux hCi hLtW (by omega)
                have hSlLt : flatIndex [1, c, 1, w] [0, ci, 0, coord] < shapeProd tSl.shape := by
                  rw [hTSlSh]; exact flatIndex_4d_lt_aux hCi (by omega) hLtW
                have h2' : flatIndex [1, c, h, w] [0, ci, row + 0, coord] < shapeProd tv.shape := by
                  rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) hLtW
                have hA1 : (⟨flatIndex tTr.shape [0, ci, coord, 0], h1⟩ : Fin (shapeProd tTr.shape)) =
                    ⟨flatIndex [1, c, w, 1] [0, ci, coord, 0], h1'⟩ := Fin.ext (by dsimp only; rw [hTTrSh])
                have hA2 : (⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex [1, c, h, w] [0, ci, row + 0, coord], h2'⟩ :=
                  Fin.ext (by dsimp only; rw [hTvSh, hDiv0, hModId])
                rw [hA1, hA2, hTTrData ci coord 0 hCi hLtW (by omega) h1' hSlLt,
                  hTSlData ci 0 coord hCi (by omega) hLtW hSlLt h2']
            · have hGeW : w ≤ coord := Nat.le_of_not_lt hLtW
              have hSub : (h - row) * w = w + (h - (row + 1)) * w := by
                have hS : h - row = 1 + (h - (row + 1)) := by omega
                rw [hS, Nat.add_mul, Nat.one_mul]
              have hRemLt : coord - w < (h - (row + 1)) * w := by omega
              obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCLR (coord - w) hRemLt
              refine ⟨tSrc, loc, hLoc, ?_, ?_⟩
              · simp [concatLookup, hTTrSh, show ¬(coord < w) by omega, hCL]
              · intro ci hCi h1 h2
                have hEqW : coord = (coord - w) + w := by omega
                have hDiv : coord / w = 1 + (coord - w) / w := by
                  have := Nat.add_div_right (coord - w) hw
                  rw [← hEqW] at this; omega
                have hMod : coord % w = (coord - w) % w := by
                  have := Nat.add_mod_right (coord - w) w
                  rw [← hEqW] at this; exact this
                have h2' : flatIndex tv.shape [0, ci, row + 1 + (coord - w) / w, (coord - w) % w] < shapeProd tv.shape := by
                  have hEqC : row + coord / w = row + 1 + (coord - w) / w := by omega
                  rw [← hEqC, ← hMod]; exact h2
                have hArg : (⟨flatIndex tv.shape [0, ci, row + coord / w, coord % w], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex tv.shape [0, ci, row + 1 + (coord - w) / w, (coord - w) % w], h2'⟩ := by
                  apply Fin.ext; dsimp only; rw [hMod, show row + coord / w = row + 1 + (coord - w) / w by omega]
                rw [hArg]
                exact hDat ci hCi h1 h2'

theorem emitFlattenHW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHW baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOutSh : outCoreSh = [1, c, h * w] ∨ outCoreSh = [1, c, 1, h * w])
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w])
    (hRsh : evalReshape outCoreSh.toArray tv = some y) :
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, outVid ≤ v → envMid v = envCore v) := by
  have hHwPos : 0 < h * w := Nat.mul_pos hh hw
  have hProdFlat : shapeProd [1, c, h * w, 1] = shapeProd tv.shape := by
    rw [hTvSh]; simp [shapeProd]
  let tFlatH : TensorVal UInt16 := {
    shape := [1, c, h * w, 1]
    data := fun idx => tv.data ⟨idx.val, hProdFlat ▸ idx.isLt⟩
  }
  unfold emitFlattenHW at hEmit
  dsimp only at hEmit
  have hPre :
      ∃ (nv1Pre vFlatH : Nat) (preNds : List (IRNode CoreOp)) (envPre : Env CoreQuantScalar),
        (if w == 1 then (nextVid, inVid, [])
         else
           let (nvR, rowVids, rowNds) := emitFlattenHWRows baseName inVid c h w h 0 nextVid
           let catVid := nvR
           let catNode : IRNode CoreOp := {
             name := s!"{baseName}_fcat"
             op := .concat 2
             inputs := rowVids.toArray
             outputs := #[(catVid, { shape := #[1, c, h * w, 1], dtype := .fp16 })]
           }
           (nvR + 1, catVid, rowNds ++ [catNode])) = (nv1Pre, vFlatH, preNds) ∧
        nextVid ≤ nv1Pre ∧
        vFlatH < nv1Pre ∧
        (∀ nd ∈ preNds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore preNds = some envPre ∧
        envPre vFlatH = some (liftFp16Tensor tFlatH) ∧
        (∀ v, v < nextVid → envPre v = envCore v) ∧
        (∀ v, nv1Pre ≤ v → envPre v = envCore v) := by
    by_cases hw1 : w = 1
    · subst hw1
      have hTvEq : tv = tFlatH := by
        apply tensorVal_ext_u16 (by rw [hTvSh]; simp [tFlatH])
        intro i _ _; rfl
      refine ⟨nextVid, inVid, [], envCore, by simp, Nat.le_refl _, hVidLt,
        (fun _ h => by cases h), rfl, hTvEq ▸ hCore, (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hw1F : (w == 1) = false := beq_false_of_ne hw1
      cases hRows : emitFlattenHWRows baseName inVid c h w h 0 nextVid with
      | mk nvR pairR =>
        cases pairR with
        | mk vidsR ndsR =>
          obtain ⟨envR, tsR, hLeR, hNoLutR, hEvalR, hLuR, hFrLoR, hFrHiR, hNER, hSumR, hShsR, hCLR⟩ :=
            emitFlattenHWRows_sim h 0 nextVid nvR vidsR ndsR envCore tv hRows
              hc hh hw (Nat.zero_le _) (by omega) hVidLt hCore hTvSh
          obtain ⟨tCat, hCat, hTCatSh, hTCatData⟩ :=
            evalConcat_axis2_4d hc hHwPos (by omega : 0 < 1) tsR (hNER hh) (by simpa using hSumR) hShsR
          have hCatEq : tCat = tFlatH := by
            apply tensorVal_ext_u16 (by rw [hTCatSh])
            intro i h1 h2
            have hi' : i < shapeProd [1, c, h * w, 1] := by rw [hTCatSh] at h1; exact h1
            obtain ⟨hCi, hDi, _, _, hFl⟩ := unflatten_4d_coords hc hHwPos (by omega : 0 < 1) hi'
            let ci := i / (h * w * 1)
            let di := i % (h * w * 1) / 1
            have hDiEq : di = i % (h * w) := by simp [di]
            have hDiLt : di < (h - 0) * w := by rw [hDiEq]; simpa using hDi
            obtain ⟨tSrc, loc, hLoc, hCL, hDat⟩ := hCLR di hDiLt
            obtain ⟨dSrc, _, hTSrcSh⟩ := hShsR tSrc (concatLookup_mem hCL)
            have hLocLt : loc < dSrc := by rw [hTSrcSh] at hLoc; exact hLoc
            have hFltSrc : flatIndex tSrc.shape [0, ci, loc, 0] < shapeProd tSrc.shape := by
              rw [hTSrcSh]; exact flatIndex_4d_lt_aux hCi hLocLt (by omega)
            have hDivLtH : di / w < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hDiEq]; simpa using hDi)
            have hFltTv : flatIndex tv.shape [0, ci, 0 + di / w, di % w] < shapeProd tv.shape := by
              rw [hTvSh]; exact flatIndex_4d_lt_aux hCi (by omega) (Nat.mod_lt di hw)
            have hMod1 : i % 1 = 0 := Nat.mod_one i
            have hFltSrcMod : flatIndex tSrc.shape [0, ci, loc, i % 1] < shapeProd tSrc.shape := by
              rw [hMod1]; exact hFltSrc
            have hCatVal := hTCatData i h1 tSrc loc hCL hFltSrcMod
            rw [hCatVal]
            have hA : (⟨flatIndex tSrc.shape [0, ci, loc, i % 1], hFltSrcMod⟩ : Fin (shapeProd tSrc.shape)) =
                ⟨flatIndex tSrc.shape [0, ci, loc, 0], hFltSrc⟩ := Fin.ext (by dsimp only; rw [hMod1])
            rw [hA, hDat ci hCi hFltSrc hFltTv]
            dsimp only [tFlatH]
            congr 1; apply Fin.ext; dsimp only
            rw [hTvSh]
            simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
            have h1' : ci * (h * w) + di = i := by
              have hFl' := hFl
              simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero,
                Nat.div_one, Nat.mod_one] at hFl'
              simpa [ci, di] using hFl'
            have h2' : di / w * w + di % w = di := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod di w
            rw [h2', h1']
          let catNd : IRNode CoreOp := {
            name := s!"{baseName}_fcat"
            op := .concat 2
            inputs := vidsR.toArray
            outputs := #[(nvR, { shape := #[1, c, h * w, 1], dtype := .fp16 })]
          }
          have hNdCat : evalNode onnxCoreQuantSem envR catNd =
              some (Env.set envR nvR (liftFp16Tensor tFlatH)) := by
            rw [← hCatEq]
            exact evalSingleOutputNode_sem onnxCoreQuantSem envR catNd (tsR.map liftFp16Tensor) nvR _ tCat rfl
              (by simpa [catNd] using hLuR)
              (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat])
              (by simpa [catNd] using hTCatSh)
          refine ⟨nvR + 1, nvR, ndsR ++ [catNd], Env.set envR nvR (liftFp16Tensor tFlatH),
            by simp [hw1F, catNd], by omega, by omega, ?_, ?_,
            by simp [Env.set], ?_, ?_⟩
          · intro nd hnd a hOp
            rcases List.mem_append.mp hnd with h1 | h2
            · exact hNoLutR nd h1 a hOp
            · rcases List.mem_singleton.mp h2 with rfl; cases hOp
          · rw [evalNodes_append, hEvalR]; simp [evalNodes, hNdCat]
          · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nvR), hFrLoR v hv]
          · intro v hv; simp [Env.set, beq_false_of_ne (by omega : v ≠ nvR), hFrHiR v (by omega)]
  obtain ⟨nv1Pre, vFlatH, preNds, envPre, hPreEq, hLePre, hVFlatLt, hNoLutPre, hEvalPre, hEnvFlat, hFrLoPre, hFrHiPre⟩ := hPre
  rw [hPreEq] at hEmit
  dsimp only at hEmit
  obtain ⟨t4d, hTr4d, hT4dSh, hT4dData⟩ := evalTranspose_0132_4d hc hHwPos (by omega : 0 < 1) tFlatH rfl
  have hT4dFlat : ∀ (i : Nat) (h1 : i < shapeProd t4d.shape) (h2 : i < shapeProd tv.shape),
      t4d.data ⟨i, h1⟩ = tv.data ⟨i, h2⟩ := by
    intro i h1 h2
    have hi' : i < shapeProd [1, c, 1, h * w] := by rw [hT4dSh] at h1; exact h1
    obtain ⟨hCi, _, hDi, _, hFl⟩ := unflatten_4d_coords hc (by omega : 0 < 1) hHwPos hi'
    let ci := i / (1 * (h * w))
    let di := i % (h * w)
    have hZ : (i % (1 * (h * w))) / (h * w) = 0 := by
      have : i % (1 * (h * w)) < h * w := by simpa [Nat.one_mul] using Nat.mod_lt i hHwPos
      exact Nat.div_eq_of_lt this
    have hDiLt' : di < h * w := by simpa [di] using hDi
    have h1' : flatIndex [1, c, 1, h * w] [0, ci, 0, di] < shapeProd t4d.shape := by
      rw [hT4dSh]; exact flatIndex_4d_lt_aux hCi (by omega) hDiLt'
    have h2' : flatIndex [1, c, h * w, 1] [0, ci, di, 0] < shapeProd tFlatH.shape :=
      flatIndex_4d_lt_aux hCi hDiLt' (by omega)
    have hEqI : flatIndex [1, c, 1, h * w] [0, ci, 0, di] = i := by
      simpa [ci, di, hZ, Nat.one_mul] using hFl
    have hArg1 : (⟨i, h1⟩ : Fin (shapeProd t4d.shape)) = ⟨flatIndex [1, c, 1, h * w] [0, ci, 0, di], h1'⟩ :=
      Fin.ext hEqI.symm
    rw [hArg1, hT4dData ci 0 di hCi (by omega) hDiLt' h1' h2']
    dsimp only [tFlatH]
    congr 1; apply Fin.ext; dsimp only
    have hEqF : flatIndex [1, c, h * w, 1] [0, ci, di, 0] = flatIndex [1, c, 1, h * w] [0, ci, 0, di] := by
      simp [flatIndex, shapeProd]
    rw [hEqF, hEqI]
  cases hTrEmit : emitChunkedTransposeHW (if outCoreSh.length == 4 then baseName else s!"{baseName}_f4d")
      vFlatH c (h * w) 1 nv1Pre with
  | mk nv2 pair2 =>
    cases pair2 with
    | mk v4d trNds =>
      rw [hTrEmit] at hEmit
      dsimp only at hEmit
      obtain ⟨envMidTr, hNv2Eq, hLeTr, hNoLutTr, hEvalTr, hFrLoTr, hFrHiTr⟩ :=
        emitChunkedTransposeHW_sim hTrEmit hc hHwPos (by omega : 0 < 1) hVFlatLt hEnvFlat rfl hTr4d
      rcases hOutSh with rfl | rfl
      · -- 3D `[1, c, h * w]`
        have hLen3 : ([1, c, h * w] : List Nat).length = 3 := rfl
        have hNe34 : (3 == 4) = false := by decide
        rw [hLen3, hNe34] at hEmit
        simp only [Bool.false_eq_true, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        have hRshOut : evalReshape #[1, c, h * w] t4d = some y := by
          unfold evalReshape at hRsh ⊢
          split at hRsh
          · rename_i hP
            split at hRsh
            · rename_i hPosO
              have hP2 : shapeProd (#[1, c, h * w] : Array Nat).toList = shapeProd t4d.shape := by
                rw [hT4dSh]; simp [shapeProd]
              rw [dite_eq_left hP2, ite_eq_left hPosO]
              cases hRsh
              apply congrArg some
              apply tensorVal_ext_u16 (by simp)
              intro i h1 h2
              exact hT4dFlat i _ _
            · cases hRsh
          · cases hRsh
        let env4 := Env.set envMidTr v4d (liftFp16Tensor t4d)
        let rNd : IRNode CoreOp := {
          name := baseName, op := .reshape #[1, c, h * w], inputs := #[v4d],
          outputs := #[(nv2, { shape := #[1, c, h * w], dtype := .fp16 })]
        }
        have hYSh : y.shape = [1, c, h * w] := by
          unfold evalReshape at hRsh; split at hRsh; split at hRsh; cases hRsh; rfl; cases hRsh; cases hRsh
        have hNdR : evalNode onnxCoreQuantSem env4 rNd = some (Env.set env4 nv2 (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem env4 rNd [liftFp16Tensor t4d] nv2 _ y rfl
            (by simp [rNd, lookupAll, env4, Env.set])
            (by simp [rNd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshOut])
            (by simpa [rNd] using hYSh)
        refine ⟨env4, rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact hNoLutPre nd h1a a hOp
            · exact hNoLutTr nd h1b a hOp
          · rcases List.mem_singleton.mp h2 with rfl; cases hOp
        · rw [evalNodes_append, evalNodes_append, hEvalPre, Option.bind_some, hEvalTr, Option.bind_some]
          change evalNodes onnxCoreQuantSem env4 [rNd] = some (Env.set env4 nv2 (liftFp16Tensor y))
          simp [evalNodes, hNdR]
        · intro v hv
          have hNe : v ≠ v4d := by omega
          simp only [env4, Env.set, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          rw [hFrLoTr v (by omega), hFrLoPre v hv]
        · intro v hv
          have hNe : v ≠ v4d := by omega
          simp only [env4, Env.set, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          rw [hFrHiTr v (by omega), hFrHiPre v (by omega)]
      · -- 4D `[1, c, 1, h * w]`
        have hLen4 : ([1, c, 1, h * w] : List Nat).length = 4 := rfl
        rw [hLen4] at hEmit
        simp only [beq_self_eq_true, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        have hT4dEqY : t4d = y := by
          unfold evalReshape at hRsh
          split at hRsh
          · split at hRsh
            · cases hRsh
              apply tensorVal_ext_u16 (by simpa using hT4dSh)
              intro i h1 h2
              exact hT4dFlat i h1 _
            · cases hRsh
          · cases hRsh
        subst hT4dEqY
        refine ⟨envMidTr, hNv2Eq, by omega, ?_, ?_, ?_, ?_⟩
        · intro nd hnd a hOp
          rcases List.mem_append.mp hnd with h1 | h2
          · exact hNoLutPre nd h1 a hOp
          · exact hNoLutTr nd h2 a hOp
        · rw [evalNodes_append, hEvalPre, Option.bind_some, hEvalTr]
        · intro v hv; rw [hFrLoTr v (by omega), hFrLoPre v hv]
        · intro v hv; rw [hFrHiTr v hv, hFrHiPre v (by omega)]

end Vane.Proofs.E2E
