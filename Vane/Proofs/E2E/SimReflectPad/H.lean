module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimReflectPad.Rows
import Vane.Proofs.E2E.SimReflectPad.Concat
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Reflect-Pad Height Emission (`Vane.Proofs.E2E.SimReflectPad.H`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

private theorem flatIndex_unit_row_lt {c w ci wi : Nat} (hCi : ci < c) (hWi : wi < w) :
    flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd [1, c, 1, w] := by
  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hWi (ci * w))
    (by rw [show ci * w + w = (ci + 1) * w by rw [Nat.add_mul, Nat.one_mul]]; exact Nat.mul_le_mul_right w (by omega))

private theorem emitReflectH_data_eq
    {c h w pT pB : Nat} (hpB : pB < h)
    {x y : TensorVal UInt16} {topTs botTs : List (TensorVal UInt16)}
    (hXSh : x.shape = [1, c, h, w])
    (hTopLenEq : topTs.length = pT)
    (hBotLenEq : botTs.length = pB)
    (hTopAt : ∀ k (hk : k < topTs.length),
      topTs[k].shape = [1, c, 1, w] ∧
      ∀ ci wi, ci < c → wi < w →
        ∀ (h1 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd topTs[k].shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, ((List.range pT).map (fun j => pT - j))[k]'(by simp; omega), wi] < shapeProd x.shape),
          topTs[k].data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h1⟩ =
            x.data ⟨flatIndex [1, c, h, w] [0, ci, ((List.range pT).map (fun j => pT - j))[k]'(by simp; omega), wi], h2⟩)
    (hBotAt : ∀ k (hk : k < botTs.length),
      botTs[k].shape = [1, c, 1, w] ∧
      ∀ ci wi, ci < c → wi < w →
        ∀ (h1 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd botTs[k].shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, ((List.range pB).map (fun j => h - 2 - j))[k]'(by simp; omega), wi] < shapeProd x.shape),
          botTs[k].data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h1⟩ =
            x.data ⟨flatIndex [1, c, h, w] [0, ci, ((List.range pB).map (fun j => h - 2 - j))[k]'(by simp; omega), wi], h2⟩)
    (hYAt : ∀ ci oh wi, ci < c → oh < h + pT + pB → wi < w →
      ∀ (t : TensorVal UInt16) (srcRow : Nat),
        concatLookup 2 (topTs ++ [x] ++ botTs) oh = some (t, srcRow) →
        ∀ (h1 : flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi] < shapeProd y.shape)
          (h2 : flatIndex t.shape [0, ci, srcRow, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi], h1⟩ =
            t.data ⟨flatIndex t.shape [0, ci, srcRow, wi], h2⟩) :
    ∀ ci oh wi, ci < c → oh < h + pT + pB → wi < w →
      ∀ (h1 : flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi] < shapeProd y.shape)
        (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi] < shapeProd x.shape),
        y.data ⟨flatIndex [1, c, h + pT + pB, w] [0, ci, oh, wi], h1⟩ =
          x.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi], h2⟩ := by
  let topRows := (List.range pT).map (fun k => pT - k)
  let botRows := (List.range pB).map (fun k => h - 2 - k)
  have hTopUnit : ∀ t ∈ topTs, t.shape.getD 2 0 = 1 := by
    intro t ht; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht; rw [(hTopAt k hk).1]; rfl
  have hBotUnit : ∀ t ∈ botTs, t.shape.getD 2 0 = 1 := by
    intro t ht; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht; rw [(hBotAt k hk).1]; rfl
  intro ci oh wi hCi hOh hWi h1 h2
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
      rw [hTopShK]; exact flatIndex_unit_row_lt hCi hWi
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
        rw [hBotShK]; exact flatIndex_unit_row_lt hCi hWi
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

theorem emitReflectH_sim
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
          · exact emitReflectH_data_eq hpB hXSh hTopLenEq hBotLenEq hTopAt hBotAt hYAt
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

end Vane.Proofs.E2E
