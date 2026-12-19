module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimCasW1D
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Reflect-Mode Pad Simulation (`Vane.Proofs.E2E.SimReflectPad`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for `Pad(mode="reflect")` across
3D `[1, C, W]` and 4D `[1, C, H, W]` FP16 tensors using pure bit-exact CoreIR view ops.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem emitReflectRowSlices_sim
    {baseName : String} {inVid c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (rows : List Nat) (hRows : ∀ r ∈ rows, r < h)
    {nextVid : Nat} (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, h, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nv1, vids, nds) := emitReflectRowSlices baseName inVid c w rows nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nv1 = nextVid + rows.length ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      ∃ hLen : ts.length = rows.length,
        (∀ (k : Nat) (hk : k < ts.length),
          ts[k].shape = [1, c, 1, w] ∧
          ∀ (ci wi : Nat), ci < c → wi < w →
            ∀ (h1 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd ts[k].shape)
              (h2 : flatIndex [1, c, h, w] [0, ci, rows[k]'(hLen ▸ hk), wi] < shapeProd x.shape),
              ts[k].data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h1⟩ =
                x.data ⟨flatIndex [1, c, h, w] [0, ci, rows[k]'(hLen ▸ hk), wi], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction rows generalizing nextVid envCur with
  | nil =>
    dsimp only [emitReflectRowSlices]
    exact ⟨envCur, [], by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, rfl, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | cons r rest ih =>
    dsimp only [emitReflectRowSlices]
    have hrLt : r < h := hRows r (List.mem_cons_self ..)
    obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
      evalSlice_ax2_4d_ext (off := r) (chunk := 1) hc hh hw (by decide : 0 < 1) (by omega) x hXSh
    have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_r_{r}_{nextVid}")
      (inVid := inVid) (outVid := nextVid) hXEnv hEvSl hSlSh
    let env1 := Env.set envCur nextVid (liftFp16Tensor tSl)
    have hXEnv1 : env1 inVid = some (liftFp16Tensor x) :=
      (Env.set_ne envCur nextVid _ inVid (Nat.ne_of_lt hVidLt)).trans hXEnv
    specialize ih (fun r' hr' => hRows r' (List.mem_cons_of_mem _ hr')) (by omega : inVid < nextVid + 1) hXEnv1
    cases hRec : emitReflectRowSlices baseName inVid c w rest (nextVid + 1) with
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
            refine ⟨hSlSh, fun ci wi hCi hWi h1 h2 => ?_⟩
            simpa [Nat.add_zero] using hSlAt ci 0 wi hCi (by decide : 0 < 1) hWi h1 h2
          | succ k' =>
            have hk' : k' < tsR.length := by simpa using hk
            exact hAtR k' hk'
        · intro v hv
          exact (hPresR v (by omega)).trans (Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
        · intro v hv
          exact (hHiR v hv).trans (Env.set_ne _ _ _ v (by omega))

private theorem concatLookup_unit_rows_ext (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hIdx : idx < ts.length) :
    concatLookup 2 ts idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hIdx
  | cons t rest ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    unfold concatLookup
    rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hIdx
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

private theorem concatLookup_skip_unit_rows_ext (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hGe : ts.length ≤ idx) :
    concatLookup 2 (ts ++ rest) idx = concatLookup 2 rest (idx - ts.length) := by
  induction ts generalizing idx with
  | nil => simp
  | cons t tl ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]
    unfold concatLookup
    rw [ht1]
    have hNotLt : ¬(idx < 1) := by simp at hGe; omega
    simp only [hNotLt, ↓reduceIte]
    have hGe' : tl.length ≤ idx - 1 := by simp at hGe; omega
    rw [ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) (idx - 1) hGe']
    have hSub : idx - 1 - tl.length = idx - (t :: tl).length := by
      simp only [List.length_cons, Nat.sub_sub, Nat.add_comm]
    rw [hSub]; cases rest <;> rfl

private theorem concatLookup_prefix_unit_rows_ext (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hLt : idx < ts.length) :
    concatLookup 2 (ts ++ rest) idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hLt
  | cons t tl ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]
    unfold concatLookup
    rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simpa using hLt
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

private theorem foldl_unit_rows_ext (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) :
    ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, hSh t (List.mem_cons_self ..), List.length_cons]
    rw [foldl_add_init_ext, ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu))]
    omega

private theorem emitReflectH_sim
    {baseName : String} {inVid c h w pT pB nextVid : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hpT : pT < h) (hpB : pB < h)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, c, h, w])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitReflectH baseName inVid c h w pT pB nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h + pT + pB, w] ∧
      (∀ ci oh wi, ci < c → oh < h + pT + pB → wi < w →
        ∀ (h1 : flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi] < shapeProd x.shape),
          y.data ⟨flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi], h1⟩ =
            x.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitReflectH]
  let topRows := (List.range pT).map (fun k => pT - k)
  let botRows := (List.range pB).map (fun k => h - 2 - k)
  have hTopIn : ∀ r ∈ topRows, r < h := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨k, hk, rfl⟩
    have hkLt : k < pT := List.mem_range.mp hk
    omega
  have hBotIn : ∀ r ∈ botRows, r < h := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨k, hk, rfl⟩
    have hkLt : k < pB := List.mem_range.mp hk
    omega
  have hTop := emitReflectRowSlices_sim (baseName := s!"{baseName}_t")
    hc hh hw topRows hTopIn hVidLt hXSh hXEnv
  cases hT : emitReflectRowSlices s!"{baseName}_t" inVid c w topRows nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk topVids topNds =>
      rw [hT] at hTop
      obtain ⟨env1, topTs, hNv1, hTopVidsB, hTopNoLut, hEvTop, hLuTop, hTopLen, hTopAt, hPres1, hHi1⟩ := hTop
      have hXEnv1 : env1 inVid = some (liftFp16Tensor x) := (hPres1 inVid hVidLt).trans hXEnv
      have hBot := emitReflectRowSlices_sim (baseName := s!"{baseName}_b")
        hc hh hw botRows hBotIn (by omega : inVid < nv1) hXSh hXEnv1
      cases hB : emitReflectRowSlices s!"{baseName}_b" inVid c w botRows nv1 with
      | mk nv2 pair2 =>
        cases pair2 with
        | mk botVids botNds =>
          rw [hB] at hBot
          obtain ⟨env2, botTs, hNv2, hBotVidsB, hBotNoLut, hEvBot, hLuBot, hBotLen, hBotAt, hPres2, hHi2⟩ := hBot
          have hTopLenEq : topTs.length = pT := by rw [hTopLen]; simp [topRows]
          have hBotLenEq : botTs.length = pB := by rw [hBotLen]; simp [botRows]
          have hLuTop2 : lookupAll env2 topVids = some (topTs.map liftFp16Tensor) := by
            rw [lookupAll_env_congr_ext (fun v hv => hPres2 v (hTopVidsB v hv).2)]; exact hLuTop
          have hXEnv2 : env2 inVid = some (liftFp16Tensor x) := (hPres2 inVid (by omega)).trans hXEnv1
          have hLuAll : lookupAll env2 (topVids ++ [inVid] ++ botVids) =
              some ((topTs ++ [x] ++ botTs).map liftFp16Tensor) := by
            simp only [List.map_append, List.map_cons, List.map_nil]
            exact lookupAll_append_ext
              (lookupAll_append_ext hLuTop2 (by simp [lookupAll, hXEnv2])) hLuBot
          have hTopSh1 : ∀ t ∈ topTs, t.shape = [1, c, 1, w] := by
            intro t ht
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
            exact (hTopAt k hk).1
          have hBotSh1 : ∀ t ∈ botTs, t.shape = [1, c, 1, w] := by
            intro t ht
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
            exact (hBotAt k hk).1
          have hAllNE : topTs ++ [x] ++ botTs ≠ [] := by simp
          have hAllShs : ∀ t ∈ (topTs ++ [x] ++ botTs), ∃ d, 0 < d ∧ t.shape = [1, c, d, w] := by
            intro t ht
            simp only [List.mem_append, List.mem_singleton] at ht
            rcases ht with (ht | rfl) | ht
            · exact ⟨1, by decide, hTopSh1 t ht⟩
            · exact ⟨h, hh, hXSh⟩
            · exact ⟨1, by decide, hBotSh1 t ht⟩
          have hAllSum : (topTs ++ [x] ++ botTs).foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h + pT + pB := by
            rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [foldl_unit_rows_ext topTs (fun t ht => by rw [hTopSh1 t ht]; rfl)]
            rw [foldl_add_init_ext, foldl_unit_rows_ext botTs (fun t ht => by rw [hBotSh1 t ht]; rfl)]
            rw [hXSh, hTopLenEq, hBotLenEq]
            change pT + h + pB = h + pT + pB; omega
          obtain ⟨y, hEvCat, hYSh, hYAt⟩ :=
            evalConcat_ax2_4d_ext hc (by omega : 0 < h + pT + pB) hw (topTs ++ [x] ++ botTs) hAllNE hAllSum hAllShs
          have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (outVid := nv2) hLuAll hEvCat hYSh
          let envOut := Env.set env2 nv2 (liftFp16Tensor y)
          refine ⟨y, envOut, rfl, by omega, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
          · intro nd hnd a
            simp only [List.mem_append, List.mem_singleton] at hnd
            rcases hnd with (hm | hm) | rfl
            · exact hTopNoLut nd hm a
            · exact hBotNoLut nd hm a
            · intro h; cases h
          · rw [evalNodes_append, evalNodes_append, hEvTop]; simp only [Option.bind_some]
            rw [hEvBot]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]
          · intro ci oh wi hCi hOh hWi h1 h2
            have hTopUnit : ∀ t ∈ topTs, t.shape.getD 2 0 = 1 := fun t ht => by rw [hTopSh1 t ht]; rfl
            have hBotUnit : ∀ t ∈ botTs, t.shape.getD 2 0 = 1 := fun t ht => by rw [hBotSh1 t ht]; rfl
            by_cases hLtT : oh < pT
            · have hCL : concatLookup 2 (topTs ++ [x] ++ botTs) oh = some (topTs[oh]'(by omega), 0) := by
                rw [List.append_assoc]
                exact concatLookup_prefix_unit_rows_ext topTs ([x] ++ botTs) hTopUnit oh (by omega)
              have hRef : reflectIdx h pT oh = pT - oh := by unfold reflectIdx; simp [hLtT]
              have hRowEq : topRows[oh]'(by simp [topRows]; omega) = pT - oh := by
                simp [topRows, List.getElem_map, List.getElem_range]
              have h2' : flatIndex [1, c, h, w] [0, ci, topRows[oh]'(by simp [topRows]; omega), wi] < shapeProd x.shape := by
                rw [hRowEq, ← hRef]; exact h2
              have hTopShK : topTs[oh].shape = [1, c, 1, w] := (hTopAt oh (by omega)).1
              have hS1' : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd topTs[oh].shape := by
                rw [hTopShK]
                simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
                exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hWi (ci * w))
                  (by rw [show ci * w + w = (ci + 1) * w by rw [Nat.add_mul, Nat.one_mul]]; exact Nat.mul_le_mul_right w (by omega))
              have hS1 : flatIndex topTs[oh].shape [0, ci, 0, wi] < shapeProd topTs[oh].shape := by
                simpa [hTopShK] using hS1'
              have hEq1 := hYAt ci oh wi hCi hOh hWi topTs[oh] 0 hCL h1 hS1
              have hEq2 := (hTopAt oh (by omega)).2 ci wi hCi hWi hS1' h2'
              rw [hEq1]
              have hFinEq : (⟨flatIndex topTs[oh].shape [0, ci, 0, wi], hS1⟩ : Fin (shapeProd topTs[oh].shape)) =
                  ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], hS1'⟩ := by
                apply Fin.ext; dsimp only; rw [hTopShK]
              rw [hFinEq, hEq2]
              apply congrArg x.data; apply Fin.ext; dsimp only; rw [hRowEq, hRef]
            · by_cases hLtM : oh < pT + h
              · have hCL : concatLookup 2 (topTs ++ [x] ++ botTs) oh = some (x, oh - pT) := by
                  rw [List.append_assoc, concatLookup_skip_unit_rows_ext topTs ([x] ++ botTs) hTopUnit oh (by omega)]
                  rw [hTopLenEq]
                  simp only [List.cons_append, List.nil_append]
                  unfold concatLookup
                  rw [hXSh]
                  have hGet : ([1, c, h, w] : List Nat).getD 2 0 = h := rfl
                  rw [hGet]
                  have hSubLt : oh - pT < h := by omega
                  simp [hSubLt]
                have hRef : reflectIdx h pT oh = oh - pT := by unfold reflectIdx; simp [hLtT, hLtM]
                have h2' : flatIndex x.shape [0, ci, oh - pT, wi] < shapeProd x.shape := by
                  have hTmp : flatIndex x.shape [0, ci, oh - pT, wi] = flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi] := by
                    rw [hXSh, hRef]
                  rw [hTmp]; exact h2
                have hEq1 := hYAt ci oh wi hCi hOh hWi x (oh - pT) hCL h1 h2'
                rw [hEq1]; apply congrArg x.data; apply Fin.ext; dsimp only; rw [hXSh, hRef]
              · have hSubLt : oh - pT - h < pB := by omega
                have hCL : concatLookup 2 (topTs ++ [x] ++ botTs) oh = some (botTs[oh - pT - h]'(by omega), 0) := by
                  rw [List.append_assoc, concatLookup_skip_unit_rows_ext topTs ([x] ++ botTs) hTopUnit oh (by omega)]
                  rw [hTopLenEq]
                  simp only [List.cons_append, List.nil_append]
                  unfold concatLookup
                  rw [hXSh]
                  have hGet : ([1, c, h, w] : List Nat).getD 2 0 = h := rfl
                  rw [hGet]
                  have hNotLt : ¬(oh - pT < h) := by omega
                  simp only [hNotLt, ↓reduceIte]
                  exact concatLookup_unit_rows_ext botTs hBotUnit (oh - pT - h) (by omega)
                have hRef : reflectIdx h pT oh = h - 2 - (oh - pT - h) := by
                  unfold reflectIdx; simp only [hLtT, hLtM, ↓reduceIte]; omega
                have hRowEq : botRows[oh - pT - h]'(by simp [botRows]; omega) = h - 2 - (oh - pT - h) := by
                  simp [botRows, List.getElem_map, List.getElem_range]
                have h2' : flatIndex [1, c, h, w] [0, ci, botRows[oh - pT - h]'(by simp [botRows]; omega), wi] < shapeProd x.shape := by
                  rw [hRowEq, ← hRef]; exact h2
                have hBotShK : botTs[oh - pT - h].shape = [1, c, 1, w] := (hBotAt (oh - pT - h) (by omega)).1
                have hS1' : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd botTs[oh - pT - h].shape := by
                  rw [hBotShK]
                  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
                  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hWi (ci * w))
                    (by rw [show ci * w + w = (ci + 1) * w by rw [Nat.add_mul, Nat.one_mul]]; exact Nat.mul_le_mul_right w (by omega))
                have hS1 : flatIndex botTs[oh - pT - h].shape [0, ci, 0, wi] < shapeProd botTs[oh - pT - h].shape := by
                  simpa [hBotShK] using hS1'
                have hEq1 := hYAt ci oh wi hCi hOh hWi botTs[oh - pT - h] 0 hCL h1 hS1
                have hEq2 := (hBotAt (oh - pT - h) (by omega)).2 ci wi hCi hWi hS1' h2'
                rw [hEq1]
                have hFinEq : (⟨flatIndex botTs[oh - pT - h].shape [0, ci, 0, wi], hS1⟩ : Fin (shapeProd botTs[oh - pT - h].shape)) =
                    ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], hS1'⟩ := by
                  apply Fin.ext; dsimp only; rw [hBotShK]
                rw [hFinEq, hEq2]
                apply congrArg x.data; apply Fin.ext; dsimp only; rw [hRowEq, hRef]
          · intro v hv
            have hvN : (v : Nat) < nextVid := hv
            dsimp only [envOut]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
            exact (hPres2 v (by omega)).trans (hPres1 v hvN)
          · intro v hv
            have hvN : nv2 + 1 ≤ (v : Nat) := hv
            dsimp only [envOut]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
            exact (hHi2 v (by omega)).trans (hHi1 v (by omega))

private theorem emitReflectW_sim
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

-- ============================================================================
-- 3. Mutual Exclusion vs Constant-Mode `evalOnnxNode` & `lowerPadReflect_sim`
-- ============================================================================

private theorem parseOnnxPadReflectAttrs_disjoint_const (attrs : List OnnxAttribute) {r : OnnxPadAttrs}
    (hRef : parseOnnxPadReflectAttrs attrs = .ok r) :
    ∃ err, parseOnnxPadAttrs attrs = .error err := by
  unfold parseOnnxPadReflectAttrs at hRef
  unfold parseOnnxPadAttrs
  cases attrs with
  | nil => simp [parseOnnxPadReflectAttrsAux] at hRef
  | cons a rest =>
    unfold parseOnnxPadReflectAttrsAux at hRef
    unfold parseOnnxPadAttrsAux
    cases hNm : a.name == "mode" with
    | false =>
      have hNe : a.name ≠ "mode" := beq_eq_false_iff_ne.mp hNm
      split at hRef
      · rename_i hEq; exact absurd hEq hNe
      · cases hRef
    | true =>
      have hEq : a.name = "mode" := beq_iff_eq.mp hNm
      rw [hEq] at hRef ⊢
      dsimp only at hRef ⊢
      by_cases hTy : (a.attrType != 0 && a.attrType != 3) = true
      · simp only [hTy, ↓reduceIte] at hRef; cases hRef
      · have hTyF := Bool.eq_false_iff.mpr hTy
        simp only [hTyF, Bool.false_eq_true, ↓reduceIte] at hRef ⊢
        cases hUtf : String.fromUTF8? a.s with
        | none => simp [hUtf] at hRef
        | some s =>
          simp only [hUtf] at hRef ⊢
          by_cases hIsRef : (s != "reflect") = true
          · simp only [hIsRef, ↓reduceIte] at hRef; cases hRef
          · have hEqRef : s = "reflect" := by
              have hF := Bool.eq_false_iff.mpr hIsRef
              exact bne_eq_false_iff_eq.mp hF
            subst hEqRef
            exact ⟨_, rfl⟩

private theorem evalOnnxNode_pad_error_of_reflect
    {opset : Int} {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap} {env : OnnxValEnv}
    {nd : OnnxNode} {r : OnnxPadAttrs}
    (hOp : nd.opType = "Pad")
    (hRef : parseOnnxPadReflectAttrs nd.attributes.toList = .ok r) :
    ∃ err, evalOnnxNode opset fp16 q i64 deq env nd = .error err := by
  obtain ⟨errP, hPadErr⟩ := parseOnnxPadReflectAttrs_disjoint_const nd.attributes.toList hRef
  unfold evalOnnxNode
  cases hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") with
  | true => exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    cases h1 : checkOutputsDisjointFromInt64 i64 nd.outputs.toList with
    | error e => exact ⟨e, rfl⟩
    | ok _ =>
      cases h2 : checkOutputsDisjointFromQuant q nd.outputs.toList with
      | error e => exact ⟨e, rfl⟩
      | ok _ =>
        cases h3 : checkOutputsDisjointFromDeq deq nd.outputs.toList with
        | error e => exact ⟨e, rfl⟩
        | ok _ =>
          rw [hOp]
          dsimp only
          unfold evalOnnxPad
          by_cases hOps : opset < 11
          · simp only [hOps, ↓reduceIte]; exact ⟨_, rfl⟩
          · simp only [hOps, ↓reduceIte]
            by_cases hIO : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = true
            · simp only [hIO, ↓reduceIte]; exact ⟨_, rfl⟩
            · simp only [Bool.eq_false_iff.mpr hIO, Bool.false_eq_true, ↓reduceIte, hPadErr]
              exact ⟨errP, rfl⟩

/-- 0-ULP simulation of `lowerPadReflect` against `evalOnnxNodeExtended`. -/
theorem lowerPadReflect_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pad")
    (hStep : lowerPadReflect opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerPadReflect at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hNoCv, h3⟩ := except_ite_throw_any h2
  obtain ⟨pAttr, hRefAttr, h4⟩ := except_bind_ok h3
  obtain ⟨⟨xVid, xShape⟩, hAct, h5⟩ := except_bind_ok h4
  dsimp only at h5
  cases hPadSpec : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hPadSpec] at h5
  | some padsSpec =>
    simp only [hPadSpec] at h5
    obtain ⟨hPadRank, h6⟩ := except_ite_throw_any h5
    obtain ⟨padsNat, hPadsNat, h7⟩ := except_bind_ok h6
    have hOut1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
      (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
    have hLu := lookupActivation_ok hAct
    obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hLu
    clear hDimsFn
    simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
    have hPadSpecE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some padsSpec := by
      rw [← hRel.int64InitsEq]; exact hPadSpec
    obtain ⟨errBase, hLegacyErr⟩ := evalOnnxNode_pad_error_of_reflect
      (opset := opset) (fp16 := evalSt.fp16Inits) (q := evalSt.quantInits)
      (i64 := evalSt.int64Inits) (deq := evalSt.deqEnv) (env := evalSt.env) hOp hRefAttr
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    split at h7
    · rename_i c w
      obtain ⟨hDimsOk, h8⟩ := except_ite_throw_any h7
      have hc : 0 < c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hw : 0 < w := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      split at h8
      · rename_i pN0 pC0 pL pN1 pC1 pR
        obtain ⟨hNonSp, h9⟩ := except_ite_throw_any h8
        obtain ⟨hBound, h10⟩ := except_ite_throw_any h9
        obtain ⟨hOutRange, h11⟩ := except_ite_throw_any h10
        have hpL : pL < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpR : pR < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hwOutPos : 0 < w + pL + pR := by omega
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hXSh]; rfl
        have hXCore' : envCore xVid = some (liftFp16Tensor xOnnx) := hLiftX ▸ hXCore
        let ySpec : TensorVal UInt16 := {
          shape := [1, c, w + pL + pR]
          data := fun idx =>
            let ch := idx.val / (w + pL + pR)
            let ow := idx.val % (w + pL + pR)
            let iw := reflectIdx w pL ow
            let srcIdx := ch * w + iw
            if hSrc : srcIdx < shapeProd xOnnx.shape then xOnnx.data ⟨srcIdx, hSrc⟩ else 0x0000
        }
        have hEvExt : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          unfold evalOnnxNodeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hLegacyErr]
          unfold evalOnnxPadReflect
          simp only [bind, Except.bind, pure, Except.pure, hOps, hIO, hNoCv, Bool.false_eq_true, ↓reduceIte,
            hRefAttr, hXOnnx, hPadSpecE, hPadRank, hPadsNat, hXSh, hDimsOk, hNonSp, hBound, hOutRange]
          dsimp only [ySpec]; simp only [hXSh]
        have hYDims : (onnxShapeToDims? [1, c, w + pL + pR]).isSome = true := by
          unfold onnxShapeToDims? logicalToDims?; simp [hc, hwOutPos]
        have hYNN : (∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hNN idx; dsimp only [ySpec]
          split
          · exact hNN _
          · decide
        have hXNonNaN : ∀ (hNN : AllNonNaNExt st evalSt), ∀ idx, isF16NaN (xOnnx.data idx) = false := by
          intro hNN
          obtain ⟨tv', hTv', hTVNN⟩ := hNN.1 _ _ _ hLu
          have hEqTv : tv' = xOnnx := Option.some.inj (hTv'.symm.trans hXOnnx)
          subst hEqTv; exact hTVNN
        have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec := by
          apply liftOnnxToCoreTensorVal_eq_self; rfl
        by_cases hZero : (pL == 0 && pR == 0) = true
        · simp only [hZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          have hpL0 : pL = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hZero; exact hZero.1
          have hpR0 : pR = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hZero; exact hZero.2
          have hYEqX : ySpec = xOnnx := by
            apply tensorVal_ext_u16 (by dsimp only [ySpec]; rw [hXSh, hpL0, hpR0]; simp)
            intro i hi1 hi2
            dsimp only [ySpec]
            have hWOut : w + pL + pR = w := by omega
            have hMod : i % w < w := Nat.mod_lt i hw
            have hRef : reflectIdx w pL (i % (w + pL + pR)) = i % w := by
              rw [hWOut, hpL0]; unfold reflectIdx; simp [hMod]
            have hSrc : i / (w + pL + pR) * w + reflectIdx w pL (i % (w + pL + pR)) = i := by
              rw [hRef, hWOut, Nat.mul_comm]; exact Nat.div_add_mod i w
            simp only [hSrc, hi2, ↓reduceDIte]
          have hYSh : ySpec.shape = [1, c, w] := by rw [hYEqX]; exact hXSh
          refine ⟨_, envCore, hEvExt, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hYSh
              (by unfold onnxShapeToDims? logicalToDims?; simp [hc, hw])
              (by rw [hYEqX]; exact hXCore) (fun _ _ => rfl) (fun v hv => hRel.freshCore v hv)
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
        · have hZeroF := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at h11
          have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by rw [hXSh]; simp [shapeProd]
          let x4 : TensorVal UInt16 := { shape := [1, c, 1, w], data := fun idx => xOnnx.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
          have hEvR0 : evalReshape #[1, c, 1, w] xOnnx = some x4 := evalReshape_exact (by simp [hc, hw]) hProd4
          have hR0Nd := evalNode_reshape_step (nodeName := s!"{baseName}_in4d")
            (inVid := xVid) (outVid := st.nextVid) hXCore' hEvR0 rfl
          let env0 := Env.set envCore st.nextVid (liftFp16Tensor x4)
          have hRefW := emitReflectW_sim (baseName := s!"{baseName}_rw")
            hc (by decide : 0 < 1) hw hpL hpR (Nat.lt_succ_self _) (rfl : x4.shape = [1, c, 1, w])
            (Env.set_eq envCore st.nextVid _)
          cases hEW : emitReflectW s!"{baseName}_rw" st.nextVid c 1 w pL pR (st.nextVid + 1) with
          | mk nv1 pair1 =>
            cases pair1 with
            | mk v4Out refNds =>
              rw [hEW] at h11 hRefW
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
              rcases h11 with ⟨rfl, rfl⟩
              obtain ⟨y4, env1, hNv1, hLe1, hNoLutW, hEvW, hY4Env, hY4Sh, hY4At, hPresW, hHiW⟩ := hRefW
              have hProd3 : shapeProd [1, c, w + pL + pR] = shapeProd y4.shape := by rw [hY4Sh]; simp [shapeProd]
              let y3 : TensorVal UInt16 := { shape := [1, c, w + pL + pR], data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
              have hEvR1 : evalReshape #[1, c, w + pL + pR] y4 = some y3 := evalReshape_exact (by simp [hc, hwOutPos]) hProd3
              have hY3Eq : y3 = ySpec := by
                apply tensorVal_ext_u16 (show y3.shape = ySpec.shape from rfl)
                intro i hi3 hiS
                have hProd3' : shapeProd y3.shape = c * (w + pL + pR) := by dsimp only [y3]; simp [shapeProd]
                have hiCW : i < c * (w + pL + pR) := hProd3' ▸ hi3
                let ch := i / (w + pL + pR)
                let ow := i % (w + pL + pR)
                have hCh : ch < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hiCW)
                have hOw : ow < w + pL + pR := Nat.mod_lt i hwOutPos
                have hRefLt : reflectIdx w pL ow < w := by
                  unfold reflectIdx; split; · omega
                  split <;> omega
                have hFlat4 : flatIndex [1, c, 1, w + pL + pR] [0, ch, 0, ow] = i := by
                  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                  rw [Nat.mul_comm ch (w + pL + pR)]; exact Nat.div_add_mod i (w + pL + pR)
                have hFlatIn : flatIndex [1, c, 1, w] [0, ch, 0, reflectIdx w pL ow] = ch * w + reflectIdx w pL ow := by
                  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                have hSrcLt : ch * w + reflectIdx w pL ow < shapeProd xOnnx.shape := by
                  rw [hXSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
                  have hS1 : ch * w + reflectIdx w pL ow < (ch + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
                  exact Nat.lt_of_lt_of_le hS1 (Nat.mul_le_mul_right w (by omega))
                have hY4Step := hY4At ch 0 ow hCh (by decide : 0 < 1) hOw
                  (by rw [hFlat4]; exact hProd3 ▸ hi3)
                  (by rw [hFlatIn]; exact hProd4.symm ▸ hSrcLt)
                dsimp only [y3]
                have hFin4 : (⟨i, hProd3 ▸ hi3⟩ : Fin (shapeProd y4.shape)) =
                    ⟨flatIndex [1, c, 1, w + pL + pR] [0, ch, 0, ow], by rw [hFlat4]; exact hProd3 ▸ hi3⟩ :=
                  Fin.ext hFlat4.symm
                rw [hFin4, hY4Step]
                dsimp only [x4, ySpec]
                rw [dite_eq_left hSrcLt]
                apply congrArg xOnnx.data; apply Fin.ext; exact hFlatIn
              have hR1Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := v4Out) (outVid := nv1) hY4Env hEvR1 rfl
              let envOut := Env.set env1 nv1 (liftFp16Tensor y3)
              let rInNd : IRNode CoreOp := {
                name := s!"{baseName}_in4d", op := .reshape #[1, c, 1, w],
                inputs := #[xVid], outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
              }
              let rOutNd : IRNode CoreOp := {
                name := baseName, op := .reshape #[1, c, w + pL + pR],
                inputs := #[v4Out], outputs := #[(nv1, { shape := #[1, c, w + pL + pR], dtype := .fp16 })]
              }
              have hNoLutAll : ∀ nd0 ∈ rInNd :: refNds ++ [rOutNd], ∀ a, nd0.op ≠ .lut a := by
                intro nd0 hnd a
                simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hnd
                rcases hnd with hEq | hm | hEq
                · rw [hEq]; intro h; cases h
                · exact hNoLutW nd0 hm a
                · rw [hEq]; intro h; cases h
              have hEvAll : evalNodes onnxCoreQuantSem envCore (rInNd :: refNds ++ [rOutNd]) = some envOut := by
                simp only [List.cons_append]
                dsimp only [evalNodes]; rw [hR0Nd]; dsimp only
                rw [evalNodes_append, hEvW]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hR1Nd]
              refine ⟨_, envOut, hEvExt, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _) rfl hYDims
                  (by rw [hLiftY, ← hY3Eq]; exact Env.set_eq _ _ _)
                  (fun v hv => by
                    have hvN : (v : Nat) < st.nextVid := hv
                    dsimp only [envOut]
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresW v (by omega)]
                    exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
                  (fun v hv => by
                    have hvN : nv1 + 1 ≤ (v : Nat) := hv
                    dsimp only [envOut]
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiW v (by omega)]
                    exact (Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))).trans (hRel.freshCore v (by omega)))
              · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
              · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
      · cases h8
    · rename_i c h w
      obtain ⟨hDimsOk, h8⟩ := except_ite_throw_any h7
      have hc : 0 < c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hh : 0 < h := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hw : 0 < w := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      split at h8
      · rename_i pN0 pC0 pT pL pN1 pC1 pB pR
        obtain ⟨hNonSp, h9⟩ := except_ite_throw_any h8
        obtain ⟨hBound, h10⟩ := except_ite_throw_any h9
        obtain ⟨hOutRange, h11⟩ := except_ite_throw_any h10
        have hpT : pT < h := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpB : pB < h := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpL : pL < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpR : pR < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hhOutPos : 0 < h + pT + pB := by omega
        have hwOutPos : 0 < w + pL + pR := by omega
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hXSh]; rfl
        have hXCore' : envCore xVid = some (liftFp16Tensor xOnnx) := hLiftX ▸ hXCore
        let hOut := h + pT + pB
        let wOut := w + pL + pR
        let hwOut := hOut * wOut
        let ySpec : TensorVal UInt16 := {
          shape := [1, c, hOut, wOut]
          data := fun idx =>
            let ch := idx.val / hwOut
            let rem := idx.val % hwOut
            let oh := rem / wOut
            let ow := rem % wOut
            let ih := reflectIdx h pT oh
            let iw := reflectIdx w pL ow
            let srcIdx := (ch * h + ih) * w + iw
            if hSrc : srcIdx < shapeProd xOnnx.shape then xOnnx.data ⟨srcIdx, hSrc⟩ else 0x0000
        }
        have hEvExt : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          unfold evalOnnxNodeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hLegacyErr]
          unfold evalOnnxPadReflect
          simp only [bind, Except.bind, pure, Except.pure, hOps, hIO, hNoCv, Bool.false_eq_true, ↓reduceIte,
            hRefAttr, hXOnnx, hPadSpecE, hPadRank, hPadsNat, hXSh, hDimsOk, hNonSp, hBound, hOutRange]
          dsimp only [ySpec, hOut, wOut, hwOut]; simp only [hXSh]
        have hYDims : (onnxShapeToDims? [1, c, hOut, wOut]).isSome = true := by
          dsimp only [hOut, wOut]
          unfold onnxShapeToDims? logicalToDims?
          simp only [hc, hhOutPos, hwOutPos, Bool.and_self, decide_true, ↓reduceIte]; rfl
        have hYNN : (∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hNN idx; dsimp only [ySpec]
          split
          · exact hNN _
          · decide
        have hXNonNaN : ∀ (hNN : AllNonNaNExt st evalSt), ∀ idx, isF16NaN (xOnnx.data idx) = false := by
          intro hNN
          obtain ⟨tv', hTv', hTVNN⟩ := hNN.1 _ _ _ hLu
          have hEqTv : tv' = xOnnx := Option.some.inj (hTv'.symm.trans hXOnnx)
          subst hEqTv; exact hTVNN
        have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec := by
          apply liftOnnxToCoreTensorVal_eq_self; rfl
        have hYSpecAt : ∀ ci oh ow, ci < c → oh < hOut → ow < wOut →
            ∀ (h1 : flatIndex [1, c, hOut, wOut] [0, ci, oh, ow] < shapeProd ySpec.shape)
              (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape),
              ySpec.data ⟨flatIndex [1, c, hOut, wOut] [0, ci, oh, ow], h1⟩ =
                xOnnx.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow], h2⟩ := by
          intro ci oh ow hCi hOh hOw h1 h2
          dsimp only [ySpec]
          have hIdx : flatIndex [1, c, hOut, wOut] [0, ci, oh, ow] = ci * hwOut + (oh * wOut + ow) := by
            simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, hwOut]; omega
          have hRemLt : oh * wOut + ow < hwOut := by
            dsimp only [hwOut]
            have h1' : oh * wOut + ow < (oh + 1) * wOut := by rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_right wOut (by omega))
          have hDiv : (ci * hwOut + (oh * wOut + ow)) / hwOut = ci := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hhOutPos hwOutPos),
              Nat.div_eq_of_lt hRemLt, Nat.zero_add]
          have hMod : (ci * hwOut + (oh * wOut + ow)) % hwOut = oh * wOut + ow := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRemLt]
          have hDiv2 : (oh * wOut + ow) / wOut = oh := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwOutPos, Nat.div_eq_of_lt hOw, Nat.zero_add]
          have hMod2 : (oh * wOut + ow) % wOut = ow := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hOw]
          have hSrcEq : (ci * h + reflectIdx h pT oh) * w + reflectIdx w pL ow =
              flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] := by
            simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
            rw [Nat.add_mul, Nat.mul_assoc]; omega
          simp only [hIdx, hDiv, hMod, hDiv2, hMod2, hSrcEq, h2, ↓reduceDIte]
        by_cases hZero : (pT == 0 && pB == 0 && pL == 0 && pR == 0) = true
        · simp only [hZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hZero
          rcases hZero with ⟨⟨⟨hpT0, hpB0⟩, hpL0⟩, hpR0⟩
          have hHEq : hOut = h := by omega
          have hWEq : wOut = w := by omega
          have hYEqX : ySpec = xOnnx := by
            apply tensorVal_eq_of_4d_ext (c := c) (h := h) (w := w)
              (by dsimp only [ySpec]; rw [hHEq, hWEq]) hXSh
            intro ci hi wi hCi hHi hWi ha hb
            have hRefH : reflectIdx h pT hi = hi := by unfold reflectIdx; simp [hpT0, hHi]
            have hRefW : reflectIdx w pL wi = wi := by unfold reflectIdx; simp [hpL0, hWi]
            have h1' : flatIndex [1, c, hOut, wOut] [0, ci, hi, wi] < shapeProd ySpec.shape := by
              rw [hHEq, hWEq]; exact ha
            have h2' : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT hi, reflectIdx w pL wi] < shapeProd xOnnx.shape := by
              rw [hRefH, hRefW]; exact hb
            have hEq := hYSpecAt ci hi wi hCi (hHEq.symm ▸ hHi) (hWEq.symm ▸ hWi) h1' h2'
            have hFinA : (⟨flatIndex [1, c, h, w] [0, ci, hi, wi], ha⟩ : Fin (shapeProd ySpec.shape)) =
                ⟨flatIndex [1, c, hOut, wOut] [0, ci, hi, wi], h1'⟩ := by
              apply Fin.ext; dsimp only; rw [hHEq, hWEq]
            have hFinB : (⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT hi, reflectIdx w pL wi], h2'⟩ : Fin (shapeProd xOnnx.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], hb⟩ := by
              apply Fin.ext; dsimp only; rw [hRefH, hRefW]
            rw [hFinA, hEq, hFinB]
          have hYSh : ySpec.shape = [1, c, h, w] := by rw [hYEqX]; exact hXSh
          refine ⟨_, envCore, hEvExt, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hYSh
              (by unfold onnxShapeToDims? logicalToDims?; simp [hc, hh, hw])
              (by rw [hYEqX]; exact hXCore) (fun _ _ => rfl) (fun v hv => hRel.freshCore v hv)
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
        · have hZeroF := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at h11
          -- Stage 1: H-axis reflect (identity if pT == 0 && pB == 0)
          have hStageH :
              ∃ (nv1 vH : Nat) (hNds : List (IRNode CoreOp)) (yH : TensorVal UInt16) (env1 : Env CoreQuantScalar),
                (if (pT == 0 && pB == 0) = true then (st.nextVid, xVid, [])
                 else emitReflectH (if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                   xVid c h w pT pB st.nextVid) = (nv1, vH, hNds) ∧
                st.nextVid ≤ nv1 ∧ vH < nv1 ∧
                (∀ nd0 ∈ hNds, ∀ a, nd0.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem envCore hNds = some env1 ∧
                env1 vH = some (liftFp16Tensor yH) ∧
                yH.shape = [1, c, hOut, w] ∧
                (∀ ci oh wi, ci < c → oh < hOut → wi < w →
                  ∀ (h1 : flatIndex [1, c, hOut, w] [0, ci, oh, wi] < shapeProd yH.shape)
                    (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi] < shapeProd xOnnx.shape),
                    yH.data ⟨flatIndex [1, c, hOut, w] [0, ci, oh, wi], h1⟩ =
                      xOnnx.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi], h2⟩) ∧
                (∀ v, v < st.nextVid → env1 v = envCore v) ∧
                (∀ v, nv1 ≤ v → env1 v = envCore v) := by
            by_cases hH0 : (pT == 0 && pB == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hH0
              have hHEq : hOut = h := by omega
              refine ⟨st.nextVid, xVid, [], xOnnx, envCore, by simp [hH0], Nat.le_refl _, hXLt,
                (fun _ h => by cases h), rfl, hXCore', by rw [hXSh, hHEq], ?_, (fun _ _ => rfl), (fun _ _ => rfl)⟩
              intro ci oh wi hCi hOh hWi h1 h2
              have hRef : reflectIdx h pT oh = oh := by unfold reflectIdx; simp [hH0.1, hHEq ▸ hOh]
              apply congrArg xOnnx.data; apply Fin.ext; dsimp only; rw [hHEq, hRef]
            · have hH0F := Bool.eq_false_iff.mpr hH0
              have hRH := emitReflectH_sim (baseName := if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                hc hh hw hpT hpB hXLt hXSh hXCore'
              cases hEH : emitReflectH (if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                  xVid c h w pT pB st.nextVid with
              | mk nv1 pair1 =>
                cases pair1 with
                | mk vH hNds =>
                  rw [hEH] at hRH
                  obtain ⟨yH, env1, hNv1, hLe1, hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩ := hRH
                  exact ⟨nv1, vH, hNds, yH, env1, by simp [hH0F], by omega, by omega,
                    hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩
          obtain ⟨nv1, vH, hNds, yH, env1, hHRes, hLeH, hVHLt, hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩ := hStageH
          rw [hHRes] at h11
          -- Stage 2: W-axis reflect (identity if pL == 0 && pR == 0)
          have hStageW :
              ∃ (nv2 vOut : Nat) (wNds : List (IRNode CoreOp)) (yW : TensorVal UInt16) (env2 : Env CoreQuantScalar),
                (if (pL == 0 && pR == 0) = true then (nv1, vH, [])
                 else emitReflectW baseName vH c hOut w pL pR nv1) = (nv2, vOut, wNds) ∧
                nv1 ≤ nv2 ∧ vOut < nv2 ∧
                (∀ nd0 ∈ wNds, ∀ a, nd0.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem env1 wNds = some env2 ∧
                env2 vOut = some (liftFp16Tensor yW) ∧
                yW = ySpec ∧
                (∀ v, v < nv1 → env2 v = env1 v) ∧
                (∀ v, nv2 ≤ v → env2 v = env1 v) := by
            by_cases hW0 : (pL == 0 && pR == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hW0
              have hWEq : wOut = w := by omega
              have hYHEq : yH = ySpec := by
                apply tensorVal_eq_of_4d_ext (c := c) (h := hOut) (w := wOut) (by rw [hYHSh, hWEq]) rfl
                intro ci oh ow hCi hOh hOw ha hb
                have hRefW : reflectIdx w pL ow = ow := by unfold reflectIdx; simp [hW0.1, hWEq ▸ hOw]
                have hRefH : reflectIdx h pT oh < h := by
                  unfold reflectIdx; split; · omega
                  split <;> omega
                have h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape := by
                  rw [hXSh, hRefW]; exact flatIndex_4d_lt hCi hRefH (hWEq ▸ hOw)
                have hS := hYSpecAt ci oh ow hCi hOh hOw hb h2
                have hH := hYHAt ci oh ow hCi hOh (hWEq ▸ hOw) (by rw [← hWEq]; exact ha) (by rw [← hRefW]; exact h2)
                rw [hS]
                have hFinA : (⟨flatIndex [1, c, hOut, wOut] [0, ci, oh, ow], ha⟩ : Fin (shapeProd yH.shape)) =
                    ⟨flatIndex [1, c, hOut, w] [0, ci, oh, ow], by rw [← hWEq]; exact ha⟩ := by
                  apply Fin.ext; dsimp only; rw [hWEq]
                rw [hFinA, hH]
                apply congrArg xOnnx.data; apply Fin.ext; dsimp only; rw [hRefW]
              exact ⟨nv1, vH, [], yH, env1, by simp [hW0], Nat.le_refl _, hVHLt,
                (fun _ h => by cases h), rfl, hYHEnv, hYHEq, (fun _ _ => rfl), (fun _ _ => rfl)⟩
            · have hW0F := Bool.eq_false_iff.mpr hW0
              have hRW := emitReflectW_sim (baseName := baseName) hc hhOutPos hw hpL hpR hVHLt hYHSh hYHEnv
              cases hEW : emitReflectW baseName vH c hOut w pL pR nv1 with
              | mk nv2 pair2 =>
                cases pair2 with
                | mk vOut wNds =>
                  rw [hEW] at hRW
                  obtain ⟨yW, env2, hNv2, hLe2, hNoLutW, hEvW, hYWEnv, hYWSh, hYWAt, hPresW, hHiW⟩ := hRW
                  have hYWEq : yW = ySpec := by
                    apply tensorVal_eq_of_4d_ext (c := c) (h := hOut) (w := wOut) hYWSh rfl
                    intro ci oh ow hCi hOh hOw ha hb
                    have hRefW : reflectIdx w pL ow < w := by
                      unfold reflectIdx; split; · omega
                      split <;> omega
                    have hRefH : reflectIdx h pT oh < h := by
                      unfold reflectIdx; split; · omega
                      split <;> omega
                    have hMid : flatIndex [1, c, hOut, w] [0, ci, oh, reflectIdx w pL ow] < shapeProd yH.shape := by
                      rw [hYHSh]; exact flatIndex_4d_lt hCi hOh hRefW
                    have hSrc : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape := by
                      rw [hXSh]; exact flatIndex_4d_lt hCi hRefH hRefW
                    rw [hYWAt ci oh ow hCi hOh hOw ha hMid, hYHAt ci oh (reflectIdx w pL ow) hCi hOh hRefW hMid hSrc,
                      hYSpecAt ci oh ow hCi hOh hOw hb hSrc]
                  exact ⟨nv2, vOut, wNds, yW, env2, by simp [hW0F], by omega, by omega,
                    hNoLutW, hEvW, hYWEnv, hYWEq, hPresW, hHiW⟩
          obtain ⟨nv2, vOut, wNds, yW, env2, hWRes, hLeW, hVOutLt, hNoLutW, hEvW, hYWEnv, hYWEq, hPresW, hHiW⟩ := hStageW
          rw [hWRes] at h11
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          subst hYWEq
          have hNoLutAll : ∀ nd0 ∈ hNds ++ wNds, ∀ a, nd0.op ≠ .lut a := by
            intro nd0 hnd a
            rcases List.mem_append.mp hnd with hm | hm
            · exact hNoLutH nd0 hm a
            · exact hNoLutW nd0 hm a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (hNds ++ wNds) = some env2 := by
            rw [evalNodes_append, hEvH]; simp only [Option.bind_some]; exact hEvW
          refine ⟨_, env2, hEvExt, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) hVOutLt rfl hYDims
              (by rw [hLiftY]; exact hYWEnv)
              (fun v hv => (hPresW v (by omega)).trans (hPresH v hv))
              (fun v hv => (hHiW v hv).trans ((hHiH v (Nat.le_trans hLeW hv)).trans (hRel.freshCore v (Nat.le_trans hLeH (Nat.le_trans hLeW hv)))))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
      · cases h8
    · cases h7

end Vane.Proofs.E2E
