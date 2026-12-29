module

public import Vane.Proofs.E2E.SimViewHelpers.SliceConcat
public import Vane.Proofs.E2E.SimViewHelpers.FlattenBlock32
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimDenseResize.StepHelpers

public section

/-!
# Shared 4D Pure-View Simulation Helpers (`Vane.Proofs.E2E.SimViewHelpers`)

Provides reusable 0-ULP 4D slice (axes 1, 2, 3, and strided axis 2), concat (axes 1, 2, 3),
and scalable constant-32 flattening simulation lemmas shared by `SimReflectPad`,
`SimDenseConvT1D`, and `SimDilatedConv1D`.
-/

namespace Vane.Proofs.E2E
open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

private theorem emitFlattenHWBlock32_sim
    {baseName : String} {inVid c m w nextVid : Nat}
    (hc : 0 < c) (hm : 0 < m) (hw : 0 < w)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, 32 * m, w])
    (hRsh : evalReshape #[1, c, 1, 32 * m * w] tv = some y) :
    let (nvOut, outVid, nds) := emitFlattenHWBlock32 baseName inVid c m w nextVid
    ∃ envMid : Env CoreQuantScalar,
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some (Env.set envMid outVid (liftFp16Tensor y)) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, outVid ≤ v → envMid v = envCur v) := by
  dsimp only [emitFlattenHWBlock32]
  by_cases hSmall : c ≤ 512
  · simp only [hSmall, ↓reduceIte]
    exact emitFlattenHWBlock32SmallC_sim hc hm hw hVidLt hCore hTvSh hRsh
  · simp only [hSmall, ↓reduceIte]
    have hChunks := emitFlattenHWBlock32ChunkC_sim (baseName := baseName)
      hc hm hw hTvSh c 0 nextVid envCur (Nat.zero_le _) (by omega) hVidLt hCore
    cases hEC : emitFlattenHWBlock32ChunkC baseName inVid c m w c 0 nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk chunkVids chunkNds =>
        rw [hEC] at hChunks
        dsimp only
        obtain ⟨env1, ts, hLe1, _, hNoLutC, hEvC, hLuC, hSumC, hShsC, hNEC, hAtC, hPresC, hHiC⟩ := hChunks
        have hMWPos : 0 < 32 * m * w := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hw
        obtain ⟨yCat, hEvCat, hYCatSh, hYCatAt⟩ :=
          evalConcat_ax1_4d_ext hc (by decide : 0 < 1) hMWPos ts (hNEC hc) (by simpa using hSumC) hShsC
        have hProdY : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
          rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have hYRef : evalReshape #[1, c, 1, 32 * m * w] tv =
            some { shape := [1, c, 1, 32 * m * w], data := fun idx => tv.data ⟨idx.val, hProdY ▸ idx.isLt⟩ } :=
          evalReshape_exact (by simp [hc, hMWPos]) hProdY
        have hYEqCat : yCat = y := by
          rw [Option.some.inj (hRsh.symm.trans hYRef)]
          apply tensorVal_eq_of_4d_ext (c := c) (h := 1) (w := 32 * m * w) hYCatSh rfl
          intro ci hi wi hCi hHi hWi ha hb
          have hHi0 : hi = 0 := by omega
          subst hHi0
          obtain ⟨t, loc, hCL, hDat⟩ := hAtC ci wi (by simpa using hCi) hWi
          have hDivLt : wi / w < 32 * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hWi)
          have hModLt : wi % w < w := Nat.mod_lt wi hw
          have hFlatEq : flatIndex [1, c, 1, 32 * m * w] [0, ci, 0, wi] =
              flatIndex [1, c, 32 * m, w] [0, 0 + ci, wi / w, wi % w] := by
            simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
            have hDM : wi / w * w + wi % w = wi := by rw [Nat.mul_comm]; exact Nat.div_add_mod wi w
            rw [Nat.mul_assoc 32 m w]; omega
          obtain ⟨hTMem, hLocLtD⟩ := concatLookup_mem_and_lt hCL
          obtain ⟨dt, _, hTSh⟩ := hShsC t hTMem
          have hLocLt : loc < dt := by rw [hTSh] at hLocLtD; exact hLocLtD
          have hLocIn : flatIndex t.shape [0, loc, 0, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt hLocLt (by decide : 0 < 1) hWi
          have hSrcIn : flatIndex [1, c, 32 * m, w] [0, 0 + ci, wi / w, wi % w] < shapeProd tv.shape := by
            rw [hTvSh]; exact flatIndex_4d_lt (by simpa using hCi) hDivLt hModLt
          rw [hYCatAt ci 0 wi hCi (by decide : 0 < 1) hWi t loc hCL ha hLocIn, hDat hLocIn hSrcIn]
          apply congrArg tv.data; apply Fin.ext; exact hFlatEq.symm
        subst hYEqCat
        have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (outVid := nv1) hLuC hEvCat hYCatSh
        refine ⟨env1, trivial, hLe1, ?_, ?_, hPresC, hHiC⟩
        · intro nd hnd a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with hm | rfl
          · exact hNoLutC nd hm a
          · intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]

/-- 0-ULP simulation of `emitFlattenHWCasW` (C-as-W contiguous flatten `[1, c, h, w] → outCoreSh`). -/
private theorem emitFlattenHWCasW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHWCasW baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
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
  unfold emitFlattenHWCasW at hEmit
  dsimp only at hEmit
  obtain ⟨t1, hTr1, hT1Sh, hT1At⟩ := evalTranspose_0231_4d_ext hc hh hw tv hTvSh
  cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c h w h w #[0, 2, 3, 1] nextVid with
  | mk nvA pairA =>
    cases pairA with
    | mk vTr1 tr1Nds =>
      rw [hE1] at hEmit
      obtain ⟨envM1, hNvA, hLeA, hNoLut1, hEv1, hPres1, hHi1⟩ :=
        emitChunkedTransposeC4D_sim hE1 hc hh hw (Or.inr ⟨rfl, rfl, rfl⟩) hVidLt hCore hTvSh hTr1
      let env1 := Env.set envM1 vTr1 (liftFp16Tensor t1)
      have hProdF : shapeProd [1, h * w, 1, c] = shapeProd t1.shape := by
        rw [hT1Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let tF : TensorVal UInt16 := {
        shape := [1, h * w, 1, c]
        data := fun idx => t1.data ⟨idx.val, hProdF ▸ idx.isLt⟩
      }
      have hEvF : evalReshape #[1, h * w, 1, c] t1 = some tF :=
        evalReshape_exact (by simp [hHwPos, hc]) hProdF
      have hRFNd := evalNode_reshape_step (nodeName := s!"{baseName}_cwf")
        (inVid := vTr1) (outVid := nvA) (Env.set_eq envM1 vTr1 _) hEvF rfl
      let envF := Env.set env1 nvA (liftFp16Tensor tF)
      obtain ⟨t4, hTr2, hT4Sh, hT4At⟩ := evalTranspose_0321_4d_ext hHwPos (by decide : 0 < 1) hc tF rfl
      have hProd4 : shapeProd [1, c, 1, h * w] = shapeProd tv.shape := by
        rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      let y4 : TensorVal UInt16 := {
        shape := [1, c, 1, h * w]
        data := fun idx => tv.data ⟨idx.val, hProd4 ▸ idx.isLt⟩
      }
      have hT4Eq : t4 = y4 := by
        apply tensorVal_eq_of_4d_ext hT4Sh rfl
        intro ci zi ow hCi hZi hOw h1 h2
        have hZi0 : zi = 0 := by omega
        subst hZi0
        have hHi : ow / w < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hWi : ow % w < w := Nat.mod_lt ow hw
        have hIdxF : flatIndex [1, h * w, 1, c] [0, ow, 0, ci] < shapeProd tF.shape :=
          flatIndex_4d_lt hOw (by decide : 0 < 1) hCi
        have hIdx1 : flatIndex [1, h, w, c] [0, ow / w, ow % w, ci] < shapeProd t1.shape := by
          rw [hT1Sh]; exact flatIndex_4d_lt hHi hWi hCi
        have hIdxTv : flatIndex [1, c, h, w] [0, ci, ow / w, ow % w] < shapeProd tv.shape := by
          rw [hTvSh]; exact flatIndex_4d_lt hCi hHi hWi
        rw [hT4At ci 0 ow hCi (by decide : 0 < 1) hOw h1 hIdxF]
        have hFEq : flatIndex [1, h * w, 1, c] [0, ow, 0, ci] =
            flatIndex [1, h, w, c] [0, ow / w, ow % w, ci] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ow / w * w + ow % w = ow := by
            have := Nat.div_add_mod ow w; rw [Nat.mul_comm] at this; exact this
          rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hDM]
        have hTvEq : flatIndex [1, c, h, w] [0, ci, ow / w, ow % w] =
            flatIndex [1, c, 1, h * w] [0, ci, 0, ow] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ow / w * w + ow % w = ow := by
            have := Nat.div_add_mod ow w; rw [Nat.mul_comm] at this; exact this
          omega
        dsimp only [tF, y4]
        have hFin1 : (⟨flatIndex [1, h * w, 1, c] [0, ow, 0, ci], hProdF ▸ hIdxF⟩ : Fin (shapeProd t1.shape)) =
            ⟨flatIndex [1, h, w, c] [0, ow / w, ow % w, ci], hIdx1⟩ := Fin.ext hFEq
        rw [hFin1, hT1At (ow / w) (ow % w) ci hHi hWi hCi hIdx1 hIdxTv]
        congr 1; exact Fin.ext hTvEq
      subst hT4Eq
      cases hE2 : emitChunkedTransposeC4D (if outCoreSh.length == 4 then baseName else s!"{baseName}_cw2")
          nvA (h * w) 1 c c 1 #[0, 3, 2, 1] (nvA + 1) with
      | mk nvB pairB =>
        cases pairB with
        | mk v4d tr2Nds =>
          rw [hE2] at hEmit
          obtain ⟨envM2, hNvB, hLeB, hNoLut2, hEv2, hPres2, hHi2⟩ :=
            emitChunkedTransposeC4D_sim hE2 hHwPos (by decide : 0 < 1) hc (Or.inl ⟨rfl, rfl, rfl⟩)
              (Nat.lt_succ_self nvA) (Env.set_eq env1 nvA _) rfl hTr2
          rcases hOutSh with rfl | rfl
          · simp only [List.length_cons, List.length_nil, show (3 == 4) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEmit
            rcases hEmit with ⟨rfl, rfl, rfl⟩
            have hProd3 : shapeProd [1, c, h * w] = shapeProd y4.shape := by
              dsimp only [y4]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            let y3 : TensorVal UInt16 := {
              shape := [1, c, h * w]
              data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩
            }
            have hEv3 : evalReshape #[1, c, h * w] y4 = some y3 :=
              evalReshape_exact (by simp [hc, hHwPos]) hProd3
            have hProdY : shapeProd [1, c, h * w] = shapeProd tv.shape := by
              rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have hYEq3 : y = y3 :=
              Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProdY))
            subst hYEq3
            let env2 := Env.set envM2 v4d (liftFp16Tensor y4)
            have hR3Nd := evalNode_reshape_step (nodeName := baseName)
              (inVid := v4d) (outVid := nvB) (Env.set_eq envM2 v4d _) hEv3 rfl
            refine ⟨env2, rfl, by omega, ?_, ?_, ?_, ?_⟩
            · intro nd hnd a
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with ((hm | rfl) | hm) | rfl
              · exact hNoLut1 nd hm a
              · intro h; cases h
              · exact hNoLut2 nd hm a
              · intro h; cases h
            · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
              simp only [Option.bind_some, evalNodes]; rw [hRFNd]; simp only [Option.bind_some]
              rw [hEv2]; simp only [Option.bind_some]; rw [hR3Nd]
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              dsimp only [env2]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres2 v (by omega)]
              dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPres1 v hvN
            · intro v hv
              have hvN : nvB ≤ (v : Nat) := hv
              have hV4dLtV : v4d < v := Nat.lt_of_lt_of_le (hNvB ▸ Nat.lt_succ_self _) hvN
              dsimp only [env2]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hV4dLtV), hHi2 v (Nat.le_of_lt hV4dLtV)]
              dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHi1 v (by omega)
          · simp only [List.length_cons, List.length_nil, show (4 == 4) = true from rfl,
              ↓reduceIte, Prod.mk.injEq] at hEmit
            rcases hEmit with ⟨rfl, rfl, rfl⟩
            have hYEq4 : y = y4 :=
              Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProd4))
            subst hYEq4
            refine ⟨envM2, hNvB, by omega, ?_, ?_, ?_, ?_⟩
            · intro nd hnd a
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with (hm | rfl) | hm
              · exact hNoLut1 nd hm a
              · intro h; cases h
              · exact hNoLut2 nd hm a
            · rw [evalNodes_append, evalNodes_append, hEv1]
              simp only [Option.bind_some, evalNodes]; rw [hRFNd]; simp only [Option.bind_some]
              exact hEv2
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              rw [hPres2 v (by omega)]; dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPres1 v hvN
            · intro v hv
              have hvN : v4d ≤ (v : Nat) := hv
              rw [hHi2 v hvN]; dsimp only [envF, env1]
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHi1 v (by omega)

/-- 0-ULP simulation of `emitFlattenHWScalable`, matching `emitFlattenHW_sim` across all four
    branches (aligned/single-row direct reshape, C-as-W contiguous flatten, constant-32 blocked
    flatten, and general flatten). -/
theorem emitFlattenHWScalable_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w : Nat}
    {outCoreSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv y : TensorVal UInt16}
    (hEmit : emitFlattenHWScalable baseName inVid c h w outCoreSh nextVid = (nv1, outVid, nds))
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
  have hYSh : y.shape = outCoreSh := by
    have hPos : outCoreSh.all (· > 0) = true := by
      rcases hOutSh with rfl | rfl <;> simp [hc, hHwPos]
    have hProd : shapeProd outCoreSh = shapeProd tv.shape := by
      rcases hOutSh with rfl | rfl <;> (rw [hTvSh]; simp [shapeProd])
    have hRef := evalReshape_exact hPos hProd
    rw [Option.some.inj (hRsh.symm.trans hRef)]
  unfold emitFlattenHWScalable at hEmit
  by_cases hDir : (h == 1 || w % 32 == 0) = true
  · simp only [hDir, ↓reduceIte, Prod.mk.injEq] at hEmit
    rcases hEmit with ⟨rfl, rfl, rfl⟩
    have hNd := evalNode_reshape_step (nodeName := baseName) (inVid := inVid) (outVid := nextVid) hCore hRsh hYSh
    exact ⟨envCore, rfl, Nat.le_refl _, (fun nd hnd a => by simp at hnd; subst hnd; intro h; cases h),
      by dsimp only [evalNodes]; rw [hNd], (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · simp only [Bool.eq_false_iff.mpr hDir, Bool.false_eq_true, ↓reduceIte] at hEmit
    by_cases hCasW : (c % 32 == 0 && decide (c <= 512) && decide (h * w <= 32000)) = true
    · simp only [hCasW, ↓reduceIte] at hEmit
      exact emitFlattenHWCasW_sim hEmit hc hh hw hOutSh hVidLt hCore hTvSh hRsh
    · simp only [Bool.eq_false_iff.mpr hCasW, Bool.false_eq_true, ↓reduceIte] at hEmit
      by_cases hBlk : (decide (h > 32) && h % 32 == 0) = true
      · simp only [hBlk, ↓reduceIte] at hEmit
        have hH32 : h > 32 ∧ h % 32 = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBlk; exact hBlk
        let m := h / 32
        have hmPos : 0 < m := by dsimp only [m]; omega
        have hEq32m : 32 * m = h := by dsimp only [m]; omega
        have hTvSh32 : tv.shape = [1, c, 32 * m, w] := by rw [hTvSh, hEq32m]
        have hProd4 : shapeProd [1, c, 1, 32 * m * w] = shapeProd tv.shape := by
          rw [hTvSh32]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        let y4 : TensorVal UInt16 := {
          shape := [1, c, 1, 32 * m * w]
          data := fun idx => tv.data ⟨idx.val, hProd4 ▸ idx.isLt⟩
        }
        have hEv4 : evalReshape #[1, c, 1, 32 * m * w] tv = some y4 :=
          evalReshape_exact (by simp [hc, hEq32m, hHwPos]) hProd4
        have hBlkSim := emitFlattenHWBlock32_sim
          (baseName := if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
          hc hmPos hw hVidLt hCore hTvSh32 hEv4
        cases hEB : emitFlattenHWBlock32 (if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
            inVid c m w nextVid with
        | mk nvB pairB =>
          cases pairB with
          | mk v4d flNds =>
            rw [hEB] at hEmit hBlkSim
            obtain ⟨envM1, hNvB, hLeB, hNoLutB, hEvB, hPresB, hHiB⟩ := hBlkSim
            rcases hOutSh with rfl | rfl
            · simp only [List.length_cons, List.length_nil, show (3 == 4) = false from rfl,
                Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEmit
              rcases hEmit with ⟨rfl, rfl, rfl⟩
              have hProd3 : shapeProd [1, c, h * w] = shapeProd y4.shape := by
                dsimp only [y4]; rw [hEq32m]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              let y3 : TensorVal UInt16 := {
                shape := [1, c, h * w]
                data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩
              }
              have hEv3 : evalReshape #[1, c, h * w] y4 = some y3 :=
                evalReshape_exact (by simp [hc, hHwPos]) hProd3
              have hProdY : shapeProd [1, c, h * w] = shapeProd tv.shape := by
                rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have hYEq3 : y = y3 :=
                Option.some.inj (hRsh.symm.trans (evalReshape_exact (by simp [hc, hHwPos]) hProdY))
              subst hYEq3
              let env1 := Env.set envM1 v4d (liftFp16Tensor y4)
              have hR3Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := v4d) (outVid := nvB) (Env.set_eq envM1 v4d _) hEv3 rfl
              refine ⟨env1, rfl, by omega, ?_, ?_, ?_, ?_⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
                rcases hnd with hm | rfl
                · exact hNoLutB nd hm a
                · intro h; cases h
              · rw [evalNodes_append, hEvB]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hR3Nd]
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresB v hvN
              · intro v hv
                have hvN : nvB ≤ (v : Nat) := hv
                have hV4dLtV : v4d < v := Nat.lt_of_lt_of_le (hNvB ▸ Nat.lt_succ_self _) hvN
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hV4dLtV)]; exact hHiB v (Nat.le_of_lt hV4dLtV)
            · simp only [List.length_cons, List.length_nil, show (4 == 4) = true from rfl,
                ↓reduceIte, Prod.mk.injEq] at hEmit
              rcases hEmit with ⟨rfl, rfl, rfl⟩
              have hYEq4 : y = y4 := by
                have hEv4' : evalReshape #[1, c, 1, h * w] tv = some y4 := by rw [← hEq32m]; exact hEv4
                exact Option.some.inj (hRsh.symm.trans hEv4')
              subst hYEq4
              exact ⟨envM1, hNvB, hLeB, hNoLutB, hEvB, hPresB, hHiB⟩
      · simp only [Bool.eq_false_iff.mpr hBlk, Bool.false_eq_true, ↓reduceIte] at hEmit
        exact emitFlattenHW_sim hEmit hc hh hw hOutSh hVidLt hCore hTvSh hRsh


end Vane.Proofs.E2E

