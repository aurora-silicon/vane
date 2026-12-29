module

public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
import Vane.Proofs.E2E.SimExtendedHelpers.StateRel
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
C-as-W 1D reflect padding simulation (`Vane.Proofs.E2E.SimCasW1D.Reflect`).
-/

namespace Vane.Proofs.E2E
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- ============================================================================
-- 2. C-as-W 1D Reflect Padding Simulation (`emitReflectWCasW_sim`)
-- ============================================================================

private theorem emitReflectChanSlices_sim
    {baseName : String} {inVid c w : Nat}
    (hc : 0 < c) (hw : 0 < w)
    (chs : List Nat) (hChs : ∀ ch ∈ chs, ch < c)
    {nextVid : Nat} (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, 1, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nv1, vids, nds) := emitReflectChanSlices baseName inVid w chs nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nv1 = nextVid + chs.length ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      ∃ hLen : ts.length = chs.length,
        (∀ (k : Nat) (hk : k < ts.length),
          ts[k].shape = [1, 1, 1, w] ∧
          ∀ (wi : Nat), wi < w →
            ∀ (h1 : flatIndex [1, 1, 1, w] [0, 0, 0, wi] < shapeProd ts[k].shape)
              (h2 : flatIndex [1, c, 1, w] [0, chs[k]'(hLen ▸ hk), 0, wi] < shapeProd x.shape),
              ts[k].data ⟨flatIndex [1, 1, 1, w] [0, 0, 0, wi], h1⟩ =
                x.data ⟨flatIndex [1, c, 1, w] [0, chs[k]'(hLen ▸ hk), 0, wi], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction chs generalizing nextVid envCur with
  | nil =>
    dsimp only [emitReflectChanSlices]
    exact ⟨envCur, [], by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, rfl, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | cons ch rest ih =>
    dsimp only [emitReflectChanSlices]
    have hChLt : ch < c := hChs ch (List.mem_cons_self ..)
    obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
      evalSlice_ax1_4d_ext (off := ch) (chunk := 1) hc (by decide : 0 < 1) hw (by decide : 0 < 1)
        (by omega) x hXSh
    have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_c_{ch}_{nextVid}")
      (inVid := inVid) (outVid := nextVid) hXEnv hEvSl hSlSh
    let env1 := Env.set envCur nextVid (liftFp16Tensor tSl)
    have hXEnv1 : env1 inVid = some (liftFp16Tensor x) :=
      (Env.set_ne envCur nextVid _ inVid (Nat.ne_of_lt hVidLt)).trans hXEnv
    specialize ih (fun ch' h' => hChs ch' (List.mem_cons_of_mem _ h')) (by omega : inVid < nextVid + 1) hXEnv1
    cases hRec : emitReflectChanSlices baseName inVid w rest (nextVid + 1) with
    | mk nv' pair =>
      cases pair with
      | mk vidsR ndsR =>
        rw [hRec] at ih
        obtain ⟨envOut, tsR, hNv, hVidsB, hNoLutR, hEvR, hLuR, hLenR, hAtR, hPresR, hHiR⟩ := ih
        refine ⟨envOut, tSl :: tsR, by simp [hNv]; omega, ?_, ?_, ?_, ?_, by simp [hLenR], ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with hEq | hMem
          · subst hEq
            exact ⟨Nat.le_refl _, by rw [hNv]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)⟩
          · exact ⟨Nat.le_trans (Nat.le_succ _) (hVidsB v hMem).1, (hVidsB v hMem).2⟩
        · intro nd hnd a
          rcases List.mem_cons.mp hnd with rfl | hMem
          · intro h; cases h
          · exact hNoLutR nd hMem a
        · dsimp only [evalNodes]; rw [hSlNd]; exact hEvR
        · simp only [lookupAll, List.map_cons]
          have hSelf : envOut nextVid = some (liftFp16Tensor tSl) :=
            (hPresR nextVid (Nat.lt_succ_self _)).trans (Env.set_eq _ _ _)
          rw [hSelf, hLuR]
        · intro k hk
          cases k with
          | zero =>
            refine ⟨hSlSh, fun wi hWi h1 h2 => ?_⟩
            simpa [Nat.add_zero] using hSlAt 0 0 wi (by decide : 0 < 1) (by decide : 0 < 1) hWi h1 h2
          | succ k' =>
            have hk' : k' < tsR.length := by simpa using hk
            exact hAtR k' hk'
        · intro v hv
          exact (hPresR v (by omega)).trans (Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
        · intro v hv
          exact (hHiR v hv).trans (Env.set_ne _ _ _ v (by omega))

private theorem concatLookup_unit_ax1 (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 1 0 = 1) (idx : Nat) (hIdx : idx < ts.length) :
    concatLookup 1 ts idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hIdx
  | cons t rest ih =>
    have ht1 : t.shape.getD 1 0 = 1 := hSh t (List.mem_cons_self ..)
    unfold concatLookup; rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hIdx
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

private theorem concatLookup_skip_unit_ax1 (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 1 0 = 1) (idx : Nat) (hGe : ts.length ≤ idx) :
    concatLookup 1 (ts ++ rest) idx = concatLookup 1 rest (idx - ts.length) := by
  induction ts generalizing idx with
  | nil => simp
  | cons t tl ih =>
    have ht1 : t.shape.getD 1 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]; unfold concatLookup; rw [ht1]
    have hNotLt : ¬(idx < 1) := by simp at hGe; omega
    simp only [hNotLt, ↓reduceIte]
    have hGe' : tl.length ≤ idx - 1 := by simp at hGe; omega
    rw [ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) (idx - 1) hGe']
    have hSub : idx - 1 - tl.length = idx - (t :: tl).length := by
      simp only [List.length_cons, Nat.sub_sub, Nat.add_comm]
    rw [hSub]; cases rest <;> rfl

private theorem concatLookup_prefix_unit_ax1 (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 1 0 = 1) (idx : Nat) (hLt : idx < ts.length) :
    concatLookup 1 (ts ++ rest) idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hLt
  | cons t tl ih =>
    have ht1 : t.shape.getD 1 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]; unfold concatLookup; rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simpa using hLt
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

private theorem foldl_unit_ax1 (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 1 0 = 1) :
    ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, hSh t (List.mem_cons_self ..), List.length_cons]
    rw [foldl_add_init_ext, ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu))]
    omega

private theorem emitReflectC_sim
    {baseName : String} {inVid c w pL pR nextVid : Nat}
    (hc : 0 < c) (hw : 0 < w)
    (hpL : pL < c) (hpR : pR < c)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, 1, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitReflectC baseName inVid c w pL pR nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c + pL + pR, 1, w] ∧
      (∀ oc wi, oc < c + pL + pR → wi < w →
        ∀ (h1 : flatIndex [1, c + pL + pR, 1, w] [0, oc, 0, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, reflectIdx c pL oc, 0, wi] < shapeProd x.shape),
          y.data ⟨flatIndex [1, c + pL + pR, 1, w] [0, oc, 0, wi], h1⟩ =
            x.data ⟨flatIndex [1, c, 1, w] [0, reflectIdx c pL oc, 0, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitReflectC]
  let leftChs := (List.range pL).map (fun k => pL - k)
  let rightChs := (List.range pR).map (fun k => c - 2 - k)
  have hLeftLt : ∀ ch ∈ leftChs, ch < c := by
    intro ch hch
    rcases List.mem_map.mp hch with ⟨k, hk, rfl⟩
    have := List.mem_range.mp hk; omega
  have hRightLt : ∀ ch ∈ rightChs, ch < c := by
    intro ch hch
    rcases List.mem_map.mp hch with ⟨k, hk, rfl⟩
    have := List.mem_range.mp hk; omega
  have hSimL := emitReflectChanSlices_sim (baseName := s!"{baseName}_l") hc hw leftChs hLeftLt hVidLt hXSh hXEnv
  cases hEL : emitReflectChanSlices s!"{baseName}_l" inVid w leftChs nextVid with
  | mk nv1 pairL =>
    cases pairL with
    | mk leftVids leftNds =>
      rw [hEL] at hSimL
      obtain ⟨env1, tsL, hNv1, hVidsL, hNoLutL, hEvL, hLuL, hLenL, hAtL, hPresL, hHiL⟩ := hSimL
      have hXEnv1 : env1 inVid = some (liftFp16Tensor x) := (hPresL inVid hVidLt).trans hXEnv
      have hVidLt1 : inVid < nv1 := by omega
      have hSimR := emitReflectChanSlices_sim (baseName := s!"{baseName}_r") hc hw rightChs hRightLt hVidLt1 hXSh hXEnv1
      cases hER : emitReflectChanSlices s!"{baseName}_r" inVid w rightChs nv1 with
      | mk nv2 pairR =>
        cases pairR with
        | mk rightVids rightNds =>
          rw [hER] at hSimR
          obtain ⟨env2, tsR, hNv2, _, hNoLutR, hEvR, hLuR, hLenR, hAtR, hPresR, hHiR⟩ := hSimR
          dsimp only
          have hLenLEq : tsL.length = pL := by simpa [leftChs] using hLenL
          have hLenREq : tsR.length = pR := by simpa [rightChs] using hLenR
          have hLuL2 : lookupAll env2 leftVids = some (tsL.map liftFp16Tensor) :=
            (lookupAll_env_congr_ext fun v hv => hPresR v (hVidsL v hv).2).trans hLuL
          have hXEnv2 : env2 inVid = some (liftFp16Tensor x) := (hPresR inVid hVidLt1).trans hXEnv1
          let allTs : List (TensorVal UInt16) := tsL ++ [x] ++ tsR
          have hLuAll : lookupAll env2 (leftVids ++ [inVid] ++ rightVids) = some (allTs.map liftFp16Tensor) := by
            have hMid : lookupAll env2 [inVid] = some [liftFp16Tensor x] := by simp [lookupAll, hXEnv2]
            have h12 := lookupAll_append_ext hLuL2 hMid
            have h123 := lookupAll_append_ext h12 hLuR
            simpa [allTs, List.map_append] using h123
          have hAllNe : allTs ≠ [] := by simp [allTs]
          have hLSh1 : ∀ t ∈ tsL, t.shape.getD 1 0 = 1 := by
            intro t ht
            rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
            rw [(hAtL k hk).1]; rfl
          have hRSh1 : ∀ t ∈ tsR, t.shape.getD 1 0 = 1 := by
            intro t ht
            rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
            rw [(hAtR k hk).1]; rfl
          have hAllSh : ∀ t ∈ allTs, ∃ ct, 0 < ct ∧ t.shape = [1, ct, 1, w] := by
            intro t ht
            simp only [allTs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with (hL | rfl) | hR
            · rcases List.getElem_of_mem hL with ⟨k, hk, rfl⟩
              exact ⟨1, by decide, (hAtL k hk).1⟩
            · exact ⟨c, hc, hXSh⟩
            · rcases List.getElem_of_mem hR with ⟨k, hk, rfl⟩
              exact ⟨1, by decide, (hAtR k hk).1⟩
          have hSumC : allTs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c + pL + pR := by
            dsimp only [allTs]
            rw [List.foldl_append, List.foldl_append, foldl_unit_ax1 tsL hLSh1,
              List.foldl_cons, List.foldl_nil, hXSh]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [foldl_add_init_ext, foldl_unit_ax1 tsR hRSh1, hLenLEq, hLenREq]; omega
          obtain ⟨y, hEvCat, hYSh, hYAt⟩ :=
            evalConcat_ax1_4d_ext (c := c + pL + pR) (h := 1) (w := w)
              (by omega : 0 < c + pL + pR) (by decide : 0 < 1) hw allTs hAllNe hSumC hAllSh
          have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (ax := 1)
            (inVids := leftVids ++ [inVid] ++ rightVids) (outVid := nv2)
            (ts := allTs) (y := y) hLuAll hEvCat hYSh
          let envOut := Env.set env2 nv2 (liftFp16Tensor y)
          refine ⟨y, envOut, rfl, by omega, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
          · intro nd hnd a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
            rcases hnd with (hL | hR) | rfl
            · exact hNoLutL nd hL a
            · exact hNoLutR nd hR a
            · intro h; cases h
          · rw [evalNodes_append, evalNodes_append, hEvL]; simp only [Option.bind_some]
            rw [hEvR]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]
          · intro oc wi hOc hWi h1 h2
            by_cases hLtL : oc < pL
            · have hK : oc < tsL.length := by omega
              have hLk : concatLookup 1 allTs oc = some (tsL[oc], 0) := by
                dsimp only [allTs]; rw [List.append_assoc]
                exact concatLookup_prefix_unit_ax1 tsL ([x] ++ tsR) hLSh1 oc hK
              have hShK := (hAtL oc hK).1
              have hRef : reflectIdx c pL oc = leftChs[oc]'(hLenL ▸ hK) := by
                unfold reflectIdx; simp only [hLtL, ↓reduceIte, leftChs, List.getElem_map, List.getElem_range]
              have h3 : flatIndex [1, 1, 1, w] [0, 0, 0, wi] < shapeProd tsL[oc].shape := by
                rw [hShK]; exact flatIndex_4d_lt (by decide : 0 < 1) (by decide : 0 < 1) hWi
              have h3' : flatIndex tsL[oc].shape [0, 0, 0, wi] < shapeProd tsL[oc].shape := by
                rw [hShK]; exact flatIndex_4d_lt (by decide : 0 < 1) (by decide : 0 < 1) hWi
              have h2' : flatIndex [1, c, 1, w] [0, leftChs[oc]'(hLenL ▸ hK), 0, wi] < shapeProd x.shape := by
                rw [← hRef]; exact h2
              rw [hYAt oc 0 wi hOc (by decide : 0 < 1) hWi tsL[oc] 0 hLk h1 h3']
              have hFin3 : (⟨flatIndex tsL[oc].shape [0, 0, 0, wi], h3'⟩ : Fin (shapeProd tsL[oc].shape)) =
                  ⟨flatIndex [1, 1, 1, w] [0, 0, 0, wi], h3⟩ := Fin.ext (by dsimp only; rw [hShK])
              rw [hFin3, (hAtL oc hK).2 wi hWi h3 h2']
              congr 1; exact Fin.ext (by dsimp only; rw [hRef])
            · by_cases hMid : oc < pL + c
              · have hLk : concatLookup 1 allTs oc = some (x, oc - pL) := by
                  dsimp only [allTs]; rw [List.append_assoc]
                  rw [concatLookup_skip_unit_ax1 tsL ([x] ++ tsR) hLSh1 oc (by omega), hLenLEq]
                  simp only [List.cons_append, List.nil_append]
                  unfold concatLookup; rw [hXSh]
                  simp only [List.getD_cons_zero, List.getD_cons_succ, show oc - pL < c by omega, ↓reduceIte]
                have hRef : reflectIdx c pL oc = oc - pL := by
                  unfold reflectIdx; simp only [hLtL, ↓reduceIte, show oc < pL + c by omega]
                have h3 : flatIndex x.shape [0, oc - pL, 0, wi] < shapeProd x.shape := by
                  rw [hXSh]; exact flatIndex_4d_lt (by omega) (by decide : 0 < 1) hWi
                rw [hYAt oc 0 wi hOc (by decide : 0 < 1) hWi x (oc - pL) hLk h1 h3]
                congr 1; exact Fin.ext (by dsimp only; rw [hXSh, hRef])
              · have hK : oc - pL - c < tsR.length := by omega
                have hLk : concatLookup 1 allTs oc = some (tsR[oc - pL - c], 0) := by
                  dsimp only [allTs]; rw [List.append_assoc]
                  rw [concatLookup_skip_unit_ax1 tsL ([x] ++ tsR) hLSh1 oc (by omega), hLenLEq]
                  simp only [List.cons_append, List.nil_append]
                  unfold concatLookup; rw [hXSh]
                  simp only [List.getD_cons_zero, List.getD_cons_succ, show ¬(oc - pL < c) by omega, ↓reduceIte]
                  exact concatLookup_unit_ax1 tsR hRSh1 (oc - pL - c) hK
                have hShK := (hAtR (oc - pL - c) hK).1
                have hRef : reflectIdx c pL oc = rightChs[oc - pL - c]'(hLenR ▸ hK) := by
                  unfold reflectIdx
                  simp only [hLtL, hMid, ↓reduceIte, rightChs, List.getElem_map, List.getElem_range]
                  omega
                have h3 : flatIndex [1, 1, 1, w] [0, 0, 0, wi] < shapeProd tsR[oc - pL - c].shape := by
                  rw [hShK]; exact flatIndex_4d_lt (by decide : 0 < 1) (by decide : 0 < 1) hWi
                have h3' : flatIndex tsR[oc - pL - c].shape [0, 0, 0, wi] < shapeProd tsR[oc - pL - c].shape := by
                  rw [hShK]; exact flatIndex_4d_lt (by decide : 0 < 1) (by decide : 0 < 1) hWi
                have h2' : flatIndex [1, c, 1, w] [0, rightChs[oc - pL - c]'(hLenR ▸ hK), 0, wi] < shapeProd x.shape := by
                  rw [← hRef]; exact h2
                rw [hYAt oc 0 wi hOc (by decide : 0 < 1) hWi tsR[oc - pL - c] 0 hLk h1 h3']
                have hFin3 : (⟨flatIndex tsR[oc - pL - c].shape [0, 0, 0, wi], h3'⟩ : Fin (shapeProd tsR[oc - pL - c].shape)) =
                    ⟨flatIndex [1, 1, 1, w] [0, 0, 0, wi], h3⟩ := Fin.ext (by dsimp only; rw [hShK])
                rw [hFin3, (hAtR (oc - pL - c) hK).2 wi hWi h3 h2']
                congr 1; exact Fin.ext (by dsimp only; rw [hRef])
          · intro v hv
            have hvN : (v : Nat) < nextVid := hv
            dsimp only [envOut]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
            exact (hPresR v (by omega)).trans (hPresL v hvN)
          · intro v hv
            have hvN : nv2 + 1 ≤ (v : Nat) := hv
            dsimp only [envOut]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
            exact (hHiR v (by omega)).trans (hHiL v (by omega))

/-- Bit-exact 0-ULP simulation of `emitReflectWCasW` (`[1, c, 1, w] → [1, c, 1, w + pL + pR]`). -/
theorem emitReflectWCasW_sim
    {baseName : String} {inVid c w pL pR nextVid : Nat}
    (hc : 0 < c) (hw : 0 < w)
    (hpL : pL < w) (hpR : pR < w)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, 1, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitReflectWCasW baseName inVid c w pL pR nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, 1, w + pL + pR] ∧
      (∀ ci hi ow, ci < c → hi < 1 → ow < w + pL + pR →
        ∀ (h1 : flatIndex [1, c, 1, w + pL + pR] [0, ci, hi, ow] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, hi, reflectIdx w pL ow] < shapeProd x.shape),
          y.data ⟨flatIndex [1, c, 1, w + pL + pR] [0, ci, hi, ow], h1⟩ =
            x.data ⟨flatIndex [1, c, 1, w] [0, ci, hi, reflectIdx w pL ow], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitReflectWCasW]
  obtain ⟨xTr, hTr1, hXTrSh, hXTrAt⟩ := evalTranspose_0321_4d_ext hc (by decide : 0 < 1) hw x hXSh
  cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c 1 w w 1 #[0, 3, 2, 1] nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk vTr1 tr1Nds =>
      obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
        emitChunkedTransposeC4D_sim hE1 hc (by decide : 0 < 1) hw (Or.inl ⟨rfl, rfl, rfl⟩) hVidLt hXEnv hXSh hTr1
      have hVTr1Lt : vTr1 < nv1 := hNv1 ▸ Nat.lt_succ_self _
      have hRef := emitReflectC_sim (baseName := s!"{baseName}_wc")
        hw hc hpL hpR hVTr1Lt hXTrSh (Env.set_eq envM1 vTr1 _)
      cases hE2 : emitReflectC s!"{baseName}_wc" vTr1 w c pL pR nv1 with
      | mk nv2 pair2 =>
        cases pair2 with
        | mk vRef refNds =>
          rw [hE2] at hRef
          obtain ⟨yRef, env2, hNv2, hLe2, hNoLut2, hEv2, hYRefEnv, hYRefSh, hYRefAt, hPres2, hHi2⟩ := hRef
          obtain ⟨y, hTr2, hYSh, hYAt⟩ :=
            evalTranspose_0321_4d_ext (by omega : 0 < w + pL + pR) (by decide : 0 < 1) hc yRef hYRefSh
          have hVRefLt : vRef < nv2 := hNv2 ▸ Nat.lt_succ_self _
          cases hE3 : emitChunkedTransposeC4D baseName vRef (w + pL + pR) 1 c c 1 #[0, 3, 2, 1] nv2 with
          | mk nv3 pair3 =>
            cases pair3 with
            | mk vOut tr2Nds =>
              dsimp only
              obtain ⟨envM3, hNv3, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
                emitChunkedTransposeC4D_sim hE3 (by omega : 0 < w + pL + pR) (by decide : 0 < 1) hc
                  (Or.inl ⟨rfl, rfl, rfl⟩) hVRefLt hYRefEnv hYRefSh hTr2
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
                have hHi0 : hi = 0 := by omega
                subst hHi0
                have hRefLt : reflectIdx w pL ow < w := by
                  unfold reflectIdx; split; · omega
                  split <;> omega
                have hA : flatIndex [1, w + pL + pR, 1, c] [0, ow, 0, ci] < shapeProd yRef.shape := by
                  rw [hYRefSh]; exact flatIndex_4d_lt hOw (by decide : 0 < 1) hCi
                have hB : flatIndex [1, w, 1, c] [0, reflectIdx w pL ow, 0, ci] < shapeProd xTr.shape := by
                  rw [hXTrSh]; exact flatIndex_4d_lt hRefLt (by decide : 0 < 1) hCi
                rw [hYAt ci 0 ow hCi (by decide : 0 < 1) hOw h1 hA,
                  hYRefAt ow ci hOw hCi hA hB,
                  hXTrAt (reflectIdx w pL ow) 0 ci hRefLt (by decide : 0 < 1) hCi hB h2]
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

