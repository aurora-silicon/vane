module

import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower

import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
import Vane.Proofs.E2E.SimDenseResize.ResizeCore
import Vane.Proofs.E2E.SimHelpers.LookupConcat
public import Vane.Proofs.E2E.OnnxCoreSem

public section

/-!
# Extended ONNX Resize — Height Repetition (`Vane.Proofs.E2E.SimDenseResize.RepeatH`)

Height-repetition emission simulations (`emitRepeatH*`) used by nearest-neighbour resize. Split from `Vane.Proofs.E2E.SimDenseResize`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

private theorem emitRepeatHFast_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatHFast baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (_hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatHFast at hEmit
  rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
  have hch : 0 < c * h := Nat.mul_pos hc hh
  have hProd0 : shapeProd [1, c * h, 1, w] = shapeProd tv.shape := by
    rw [hTvSh]; simp [shapeProd, Nat.mul_assoc]
  have hPos0 : ([1, c * h, 1, w] : List Nat).all (· > 0) = true := by simp [hch, hw]
  let t0 : TensorVal UInt16 := {
    shape := [1, c * h, 1, w]
    data := fun idx => tv.data ⟨idx.val, hProd0 ▸ idx.isLt⟩
  }
  have hR0 : evalReshape #[1, c * h, 1, w] tv = some t0 :=
    evalReshape_exact (outSh := [1, c * h, 1, w]) hPos0 hProd0
  obtain ⟨t1, hCat, hT1Sh, hT1Data⟩ := evalConcat_replicate_4d_ax2 hch hf hw t0 rfl
  have hProd2 : shapeProd [1, c, h * factor, w] = shapeProd t1.shape := by
    rw [hT1Sh]; simp [shapeProd, Nat.mul_assoc]
  have hPos2 : ([1, c, h * factor, w] : List Nat).all (· > 0) = true := by
    simp [hc, Nat.mul_pos hh hf, hw]
  let y : TensorVal UInt16 := {
    shape := [1, c, h * factor, w]
    data := fun idx => t1.data ⟨idx.val, hProd2 ▸ idx.isLt⟩
  }
  have hR1 : evalReshape #[1, c, h * factor, w] t1 = some y :=
    evalReshape_exact (outSh := [1, c, h * factor, w]) hPos2 hProd2
  have hNd0 := evalNode_reshape_step (nodeName := s!"{baseName}_r0") (inVid := inVid)
    (outVid := nextVid) (outSh := [1, c * h, 1, w]) hCore hR0 rfl
  let env1 := Env.set envCur nextVid (liftFp16Tensor t0)
  have hNd1 := evalNode_concat_replicate_4d env1 s!"{baseName}_cat" 2 factor nextVid (nextVid + 1)
    [1, c * h, factor, w] t0 t1 (Env.set_eq envCur nextVid (liftFp16Tensor t0)) hCat hT1Sh
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t1)
  have hNd2 := evalNode_reshape_step (nodeName := baseName) (inVid := nextVid + 1)
    (outVid := nextVid + 2) (outSh := [1, c, h * factor, w])
    (Env.set_eq env1 (nextVid + 1) (liftFp16Tensor t1)) hR1 rfl
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor y)
  refine ⟨y, env3, rfl, by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_, ?_⟩
  · intro nd0 hM a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl <;> (intro h; cases h)
  · dsimp only [evalNodes]; rw [hNd0]; dsimp only; rw [hNd1]; dsimp only; rw [hNd2]
  · intro ci oy wi hCi hOy hWi h1 h2
    have hIy : oy / factor < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRem : oy % factor < factor := Nat.mod_lt oy hf
    have hChH : ci * h + oy / factor < c * h := by
      have hMul : (ci + 1) * h ≤ c * h := Nat.mul_le_mul_right h hCi
      rw [Nat.add_mul, Nat.one_mul] at hMul; omega
    have hIdx1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] =
        flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi] := by
      rw [flatIndex_4d_eq', flatIndex_4d_eq']
      have hDm := Nat.div_add_mod oy factor
      have hMul1 : ci * (h * factor * w) = ci * h * (factor * w) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have hMul2 : (ci * h + oy / factor) * (factor * w) =
          ci * h * (factor * w) + (oy / factor) * factor * w := by
        rw [Nat.add_mul, Nat.mul_assoc (oy / factor) factor w]
      have hMul3 : oy * w = (oy / factor) * factor * w + (oy % factor) * w := by
        rw [← Nat.add_mul, Nat.mul_comm (oy / factor) factor, hDm]
      omega
    have hIdx0 : flatIndex [1, c * h, 1, w] [0, ci * h + oy / factor, 0, wi] =
        flatIndex [1, c, h, w] [0, ci, oy / factor, wi] := by
      rw [flatIndex_4d_eq', flatIndex_4d_eq']
      simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    have hLt1 : flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi] <
        shapeProd t1.shape := by rw [hT1Sh]; exact flatIndex_4d_lt' hChH hRem hWi
    have hLt0 : flatIndex [1, c * h, 1, w] [0, ci * h + oy / factor, 0, wi] <
        shapeProd t0.shape := flatIndex_4d_lt' hChH Nat.zero_lt_one hWi
    dsimp only [y]
    have hStep1 : t1.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], hProd2 ▸ h1⟩ =
        t1.data ⟨flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi], hLt1⟩ := by
      congr 1; exact Fin.ext hIdx1
    rw [hStep1, hT1Data (ci * h + oy / factor) (oy % factor) wi hChH hRem hWi hLt1 hLt0]
    dsimp only [t0]
    congr 1; exact Fin.ext hIdx0
  · intro v hv
    dsimp only [env3, env2, env1]
    rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
  · intro v hv
    dsimp only [env3, env2, env1]
    rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]

private theorem emitRepeatHChunkC_sim
    {baseName : String} {inVid c h w factor chunkC : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCur : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitRepeatHChunkC baseName inVid c h w factor chunkC fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor) (hChunkPos : 0 < chunkC)
    (hOffLe : off ≤ c) (hFuel : c - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd0 ∈ chunkNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCur v) ∧
      (off < c → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, d, h * factor, w]) ∧
      (∀ coord, coord < c - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 1 0 ∧
          concatLookup 1 ts coord = some (t, loc) ∧
          ∀ oy wi, oy < h * factor → wi < w →
            ∀ (h1 : flatIndex t.shape [0, loc, oy, wi] < shapeProd t.shape)
              (h2 : flatIndex [1, c, h, w] [0, off + coord, oy / factor, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, loc, oy, wi], h1⟩ =
                tv.data ⟨flatIndex [1, c, h, w] [0, off + coord, oy / factor, wi], h2⟩) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCur with
  | zero =>
    unfold emitRepeatHChunkC at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp; omega),
      (fun _ h => by cases h), (fun _ h => by omega)⟩
  | succ fuel ih =>
    unfold emitRepeatHChunkC at hEmit
    by_cases hDone : off ≥ c
    · simp only [hDone, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp; omega),
        (fun _ h => by cases h), (fun _ h => by omega)⟩
    · simp only [hDone, ↓reduceIte] at hEmit
      let chunk := min chunkC (c - off)
      have hChunkGt : 0 < chunk := by dsimp [chunk]; omega
      have hOffChunkLe : off + chunk ≤ c := by dsimp [chunk]; omega
      cases hFast : emitRepeatHFast s!"{baseName}_cf_{off}" nextVid chunk h w factor (nextVid + 1) with
      | mk nvF pF =>
        cases pF with
        | mk repVid repNds =>
          cases hRest : emitRepeatHChunkC baseName inVid c h w factor chunkC fuel (off + chunk) nvF with
          | mk nvR pR =>
            cases pR with
            | mk vidsRest ndsRest =>
              simp only [chunk, hFast, hRest] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨tSl, hSlEv, hTSlSh, hTSlData⟩ := evalSlice_ax1_4d hc hh hw hChunkGt hOffChunkLe tv hTvSh
              have hNdSl := evalNode_slice_step (nodeName := s!"{baseName}_csl_{off}") (inVid := inVid)
                (outVid := nextVid) (outSh := [1, chunk, h, w]) hCore hSlEv hTSlSh
              let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
              obtain ⟨tRep, envRep, hNvF, hRepGe, hNoLutF, hEvF, hEnvRep, hTRepSh, hTRepData, hLoF, hHiF⟩ :=
                emitRepeatHFast_sim hFast hChunkGt hh hw hf (Nat.lt_succ_self nextVid) (Env.set_eq _ _ _) hTSlSh
              have hEnvRepIn : envRep inVid = some (liftFp16Tensor tv) := by
                rw [hLoF inVid (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) inVid (Nat.ne_of_lt hVidLt)]; exact hCore
              obtain ⟨envMid, tsRest, hLeR, hNoLutR, hEvR, hLuR, hLoR, hHiR, _, hSumR, hShsR, hDataR⟩ :=
                ih (off + chunk) nvF nvR vidsRest ndsRest envRep hRest
                  hOffChunkLe (by omega) (by omega) hEnvRepIn
              have hEnvMidRep : envMid repVid = some (liftFp16Tensor tRep) := by
                rw [hLoR repVid (by omega)]; exact hEnvRep
              refine ⟨envMid, tRep :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_cons.mp hM with rfl | hM'
                · intro h; cases h
                · rcases List.mem_append.mp hM' with hF | hR
                  · exact hNoLutF nd0 hF a
                  · exact hNoLutR nd0 hR a
              · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdSl]; dsimp only
                rw [evalNodes_append, hEvF]; exact hEvR
              · simp only [lookupAll, hEnvMidRep, hLuR, List.map_cons]
              · intro v hv
                rw [hLoR v (by omega), hLoF v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (Nat.ne_of_lt hv)]
              · intro v hv
                rw [hHiR v hv, hHiF v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (by omega)]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_shift, hSumR, hTRepSh, show ([1, chunk, h * factor, w] : List Nat).getD 1 0 = chunk from rfl]
                omega
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ⟨chunk, hChunkGt, hTRepSh⟩
                · exact hShsR t ht'
              · intro coord hCoord
                by_cases hLtC : coord < chunk
                · refine ⟨tRep, coord, by rw [hTRepSh]; exact hLtC, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                  · intro oy wi hOy hWi h1 h2
                    have h1' : flatIndex [1, chunk, h * factor, w] [0, coord, oy, wi] < shapeProd tRep.shape := by
                      rw [hTRepSh]; exact flatIndex_4d_lt' hLtC hOy hWi
                    have hSlLt : flatIndex [1, chunk, h, w] [0, coord, oy / factor, wi] < shapeProd tSl.shape := by
                      rw [hTSlSh]; exact flatIndex_4d_lt' hLtC (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hWi
                    have hArg1 : (⟨flatIndex tRep.shape [0, coord, oy, wi], h1⟩ : Fin (shapeProd tRep.shape)) =
                        ⟨flatIndex [1, chunk, h * factor, w] [0, coord, oy, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hTRepSh]
                    rw [hArg1, hTRepData coord oy wi hLtC hOy hWi h1' hSlLt]
                    exact hTSlData coord (oy / factor) wi hLtC (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hWi hSlLt h2
                · obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataR (coord - chunk) (by omega)
                  refine ⟨t, loc, hLocLt, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                    exact hCL
                  · intro oy wi hOy hWi h1 h2
                    have hAdd : off + chunk + (coord - chunk) = off + coord := by omega
                    have h2' : flatIndex [1, c, h, w] [0, off + chunk + (coord - chunk), oy / factor, wi] < shapeProd tv.shape := by
                      rwa [hAdd]
                    rw [hDat oy wi hOy hWi h1 h2']
                    congr 1; apply Fin.ext; dsimp only; rw [hAdd]

private theorem emitRepeatHSmallH_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatHSmallH baseName inVid c h w factor nextVid = (nv1, outVid, nds))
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
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatHSmallH at hEmit
  by_cases hSmall : c * h ≤ 1024
  · simp only [hSmall, ↓reduceIte] at hEmit
    exact emitRepeatHFast_sim hEmit hc hh hw hf hVidLt hCore hTvSh
  · simp only [hSmall, ↓reduceIte] at hEmit
    cases hChunks : emitRepeatHChunkC baseName inVid c h w factor (max 1 (1024 / h)) c 0 nextVid with
    | mk nvC pC =>
      cases pC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvC, hLuC, hLoC, hHiC, hNEC, hSumC, hShsC, hDataC⟩ :=
          emitRepeatHChunkC_sim c 0 nextVid nvC vidsC ndsC envCur tv hChunks
            hc hh hw hf (by omega) (Nat.zero_le c) (by omega) hVidLt hCore hTvSh
        have hSumC' : tsC.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by simpa using hSumC
        obtain ⟨y, hCatEv, hYSh, hYData⟩ :=
          evalConcat_ax1_4d hc (Nat.mul_pos hh hf) hw tsC (hNEC hc) hSumC' hShsC
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 1, inputs := vidsC.toArray,
            outputs := #[(nvC, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ y rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatEv])
            (by simpa using hYSh)
        refine ⟨y, Env.set envC nvC (liftFp16Tensor y), rfl, hLeC, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
        · intro nd0 hM a
          rcases List.mem_append.mp hM with hC | hS
          · exact hNoLutC nd0 hC a
          · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some, evalNodes, hNdCat]
        · intro ci oy wi hCi hOy hWi h1 h2
          obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataC ci (by omega)
          have hTMem := concatLookup_mem hCL
          obtain ⟨d, _, hTSh⟩ := hShsC t hTMem
          have hLocLt' : loc < d := by rw [hTSh] at hLocLt; exact hLocLt
          have hFltT : flatIndex t.shape [0, loc, oy, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt' hLocLt' hOy hWi
          rw [hYData ci oy wi hCi hOy hWi t loc hCL h1 hFltT]
          have h2' : flatIndex [1, c, h, w] [0, 0 + ci, oy / factor, wi] < shapeProd tv.shape := by
            simpa using h2
          rw [hDat oy wi hOy hWi hFltT h2']
          congr 1; apply Fin.ext; dsimp only; simp
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hLoC v hv
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hHiC v (by omega)

private theorem emitRepeatHChunkH_sim
    {baseName : String} {inVid c h w factor : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCur : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitRepeatHChunkH baseName inVid c h w factor fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hOffLe : off ≤ h) (hFuel : h - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd0 ∈ chunkNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCur v) ∧
      (off < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = (h - off) * factor ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, w]) ∧
      (∀ coord, coord < (h - off) * factor →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 2 0 ∧
          concatLookup 2 ts coord = some (t, loc) ∧
          ∀ ci wi, ci < c → wi < w →
            ∀ (h1 : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape)
              (h2 : flatIndex [1, c, h, w] [0, ci, off + coord / factor, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, loc, wi], h1⟩ =
                tv.data ⟨flatIndex [1, c, h, w] [0, ci, off + coord / factor, wi], h2⟩) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCur with
  | zero =>
    unfold emitRepeatHChunkH at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hEq : h - off = 0 := by omega
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp [hEq]),
      (fun _ h => by cases h), (fun _ h => by simp [hEq] at h)⟩
  | succ fuel ih =>
    unfold emitRepeatHChunkH at hEmit
    by_cases hDone : off ≥ h
    · simp only [hDone, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hEq : h - off = 0 := by omega
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp [hEq]),
        (fun _ h => by cases h), (fun _ h => by simp [hEq] at h)⟩
    · simp only [hDone, ↓reduceIte] at hEmit
      let chunk := min 1024 (h - off)
      have hChunkGt : 0 < chunk := by dsimp [chunk]; omega
      have hOffChunkLe : off + chunk ≤ h := by dsimp [chunk]; omega
      cases hSm : emitRepeatHSmallH s!"{baseName}_hf_{off}" nextVid c chunk w factor (nextVid + 1) with
      | mk nvS pS =>
        cases pS with
        | mk repVid repNds =>
          cases hRest : emitRepeatHChunkH baseName inVid c h w factor fuel (off + chunk) nvS with
          | mk nvR pR =>
            cases pR with
            | mk vidsRest ndsRest =>
              simp only [chunk, hSm, hRest] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨tSl, hSlEv, hTSlSh, hTSlData⟩ := evalSlice_ax2_4d hc hh hw hChunkGt hOffChunkLe tv hTvSh
              have hNdSl := evalNode_slice_step (nodeName := s!"{baseName}_hsl_{off}") (inVid := inVid)
                (outVid := nextVid) (outSh := [1, c, chunk, w]) hCore hSlEv hTSlSh
              let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
              obtain ⟨tRep, envRep, hNvS, hRepGe, hNoLutS, hEvS, hEnvRep, hTRepSh, hTRepData, hLoS, hHiS⟩ :=
                emitRepeatHSmallH_sim hSm hc hChunkGt hw hf (Nat.lt_succ_self nextVid) (Env.set_eq _ _ _) hTSlSh
              have hEnvRepIn : envRep inVid = some (liftFp16Tensor tv) := by
                rw [hLoS inVid (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) inVid (Nat.ne_of_lt hVidLt)]; exact hCore
              obtain ⟨envMid, tsRest, hLeR, hNoLutR, hEvR, hLuR, hLoR, hHiR, _, hSumR, hShsR, hDataR⟩ :=
                ih (off + chunk) nvS nvR vidsRest ndsRest envRep hRest
                  hOffChunkLe (by omega) (by omega) hEnvRepIn
              have hEnvMidRep : envMid repVid = some (liftFp16Tensor tRep) := by
                rw [hLoR repVid (by omega)]; exact hEnvRep
              refine ⟨envMid, tRep :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_cons.mp hM with rfl | hM'
                · intro h; cases h
                · rcases List.mem_append.mp hM' with hS | hR
                  · exact hNoLutS nd0 hS a
                  · exact hNoLutR nd0 hR a
              · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdSl]; dsimp only
                rw [evalNodes_append, hEvS]; exact hEvR
              · simp only [lookupAll, hEnvMidRep, hLuR, List.map_cons]
              · intro v hv
                rw [hLoR v (by omega), hLoS v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (Nat.ne_of_lt hv)]
              · intro v hv
                rw [hHiR v hv, hHiS v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (by omega)]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_shift, hSumR, hTRepSh,
                  show ([1, c, chunk * factor, w] : List Nat).getD 2 0 = chunk * factor from rfl,
                  ← Nat.add_mul]
                congr 1; omega
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ⟨chunk * factor, Nat.mul_pos hChunkGt hf, hTRepSh⟩
                · exact hShsR t ht'
              · intro coord hCoord
                by_cases hLtC : coord < chunk * factor
                · refine ⟨tRep, coord, by rw [hTRepSh]; exact hLtC, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                  · intro ci wi hCi hWi h1 h2
                    have h1' : flatIndex [1, c, chunk * factor, w] [0, ci, coord, wi] < shapeProd tRep.shape := by
                      rw [hTRepSh]; exact flatIndex_4d_lt' hCi hLtC hWi
                    have hDivLt : coord / factor < chunk := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                    have hSlLt : flatIndex [1, c, chunk, w] [0, ci, coord / factor, wi] < shapeProd tSl.shape := by
                      rw [hTSlSh]; exact flatIndex_4d_lt' hCi hDivLt hWi
                    have hArg1 : (⟨flatIndex tRep.shape [0, ci, coord, wi], h1⟩ : Fin (shapeProd tRep.shape)) =
                        ⟨flatIndex [1, c, chunk * factor, w] [0, ci, coord, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hTRepSh]
                    rw [hArg1, hTRepData ci coord wi hCi hLtC hWi h1' hSlLt]
                    exact hTSlData ci (coord / factor) wi hCi hDivLt hWi hSlLt h2
                · have hCoordGe : chunk * factor ≤ coord := by omega
                  have hSubLt : coord - chunk * factor < (h - (off + chunk)) * factor := by
                    have hSplit : (h - off) * factor = chunk * factor + (h - (off + chunk)) * factor := by
                      rw [← Nat.add_mul]; congr 1; omega
                    omega
                  obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataR (coord - chunk * factor) hSubLt
                  refine ⟨t, loc, hLocLt, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                    exact hCL
                  · intro ci wi hCi hWi h1 h2
                    have hDivEq : off + chunk + (coord - chunk * factor) / factor = off + coord / factor := by
                      have hStep : (coord - chunk * factor) / factor + chunk = coord / factor := by
                        have hEqC : (coord - chunk * factor) + chunk * factor = coord := Nat.sub_add_cancel hCoordGe
                        rw [← Nat.add_mul_div_right (coord - chunk * factor) chunk hf, hEqC]
                      omega
                    have h2' : flatIndex [1, c, h, w] [0, ci, off + chunk + (coord - chunk * factor) / factor, wi] <
                        shapeProd tv.shape := by rwa [hDivEq]
                    rw [hDat ci wi hCi hWi h1 h2']
                    congr 1; apply Fin.ext; dsimp only; rw [hDivEq]

theorem emitRepeatH_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatH baseName inVid c h w factor nextVid = (nv1, outVid, nds))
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
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatH at hEmit
  by_cases hLe : h ≤ 1024
  · simp only [hLe, ↓reduceIte] at hEmit
    exact emitRepeatHSmallH_sim hEmit hc hh hw hf hVidLt hCore hTvSh
  · simp only [hLe, ↓reduceIte] at hEmit
    cases hChunks : emitRepeatHChunkH baseName inVid c h w factor h 0 nextVid with
    | mk nvC pC =>
      cases pC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvC, hLuC, hLoC, hHiC, hNEC, hSumC, hShsC, hDataC⟩ :=
          emitRepeatHChunkH_sim h 0 nextVid nvC vidsC ndsC envCur tv hChunks
            hc hh hw hf (Nat.zero_le h) (by omega) hVidLt hCore hTvSh
        have hSumC' : tsC.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h * factor := by simpa using hSumC
        obtain ⟨y, hCatEv, hYSh, hYData⟩ :=
          evalConcat_ax2_4d hc (Nat.mul_pos hh hf) hw tsC (hNEC hh) hSumC' hShsC
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 2, inputs := vidsC.toArray,
            outputs := #[(nvC, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ y rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatEv])
            (by simpa using hYSh)
        refine ⟨y, Env.set envC nvC (liftFp16Tensor y), rfl, hLeC, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
        · intro nd0 hM a
          rcases List.mem_append.mp hM with hC | hS
          · exact hNoLutC nd0 hC a
          · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some, evalNodes, hNdCat]
        · intro ci oy wi hCi hOy hWi h1 h2
          obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataC oy (by simpa using hOy)
          have hTMem := concatLookup_mem hCL
          obtain ⟨d, _, hTSh⟩ := hShsC t hTMem
          have hLocLt' : loc < d := by rw [hTSh] at hLocLt; exact hLocLt
          have hFltT : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt' hCi hLocLt' hWi
          rw [hYData ci oy wi hCi hOy hWi t loc hCL h1 hFltT]
          have h2' : flatIndex [1, c, h, w] [0, ci, 0 + oy / factor, wi] < shapeProd tv.shape := by
            simpa using h2
          rw [hDat ci wi hCi hWi hFltT h2']
          congr 1; apply Fin.ext; dsimp only; simp
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hLoC v hv
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hHiC v (by omega)

end Vane.Proofs.E2E
