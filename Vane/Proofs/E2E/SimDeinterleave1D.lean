module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Pure-View 1D Space-to-Batch De-Interleave Simulation (`Vane.Proofs.E2E.SimDeinterleave1D`)

Proves 0-ULP bit-exact simulation for `emitDeinterleave1D` (both general strided H-slice and
scalable constant-32 blocked paths) mapping `[1, cin, 1, q * d]` to `[1, cin, d, q]` with
`out[0, ci, r, j] = in[0, ci, 0, j * d + r]`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

private theorem concatLookup_exists_of_lt_sum {ax : Nat} (ts : List (TensorVal UInt16)) (coord : Nat)
    (hLt : coord < ts.foldl (fun acc t => acc + t.shape.getD ax 0) 0) :
    ∃ t loc, concatLookup ax ts coord = some (t, loc) := by
  induction ts generalizing coord with
  | nil => simp at hLt
  | cons t0 rest ih =>
    simp only [List.foldl_cons, Nat.zero_add] at hLt
    rw [foldl_add_init_ext (fun t => t.shape.getD ax 0) rest (t0.shape.getD ax 0)] at hLt
    unfold concatLookup; dsimp only
    by_cases hC : coord < t0.shape.getD ax 0
    · simp only [hC, ↓reduceIte]; exact ⟨t0, coord, rfl⟩
    · simp only [hC, ↓reduceIte]
      exact ih (coord - t0.shape.getD ax 0) (by omega)

private theorem concatLookup_unit_ax2 (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hIdx : idx < ts.length) :
    concatLookup 2 ts idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hIdx
  | cons t rest ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    unfold concatLookup
    dsimp only
    rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hIdx
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

private theorem emitDeinterleaveGeneralResidues_sim
    {baseName : String} {tr0Vid cin q d : Nat}
    (hc : 0 < cin) (hq : 0 < q) (hd : 0 < d)
    (fuel r : Nat) (hRLe : r ≤ d) (hFuel : d - r ≤ fuel)
    {nextVid : Nat} (hVidLt : tr0Vid < nextVid)
    {envCur : Env CoreQuantScalar} {tTr0 : TensorVal UInt16}
    (hTr0Sh : tTr0.shape = [1, cin, q * d, 1])
    (hTr0Env : envCur tr0Vid = some (liftFp16Tensor tTr0)) :
    let (nv1, vids, nds) := emitDeinterleaveGeneralResidues baseName tr0Vid cin q d fuel r nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      ∃ _hLen : ts.length = d - r,
        (∀ (k : Nat) (hk : k < ts.length),
          ts[k].shape = [1, cin, 1, q] ∧
          ∀ (ci ji : Nat), ci < cin → ji < q →
            ∀ (h1 : flatIndex [1, cin, 1, q] [0, ci, 0, ji] < shapeProd ts[k].shape)
              (h2 : flatIndex [1, cin, q * d, 1] [0, ci, (r + k) + ji * d, 0] < shapeProd tTr0.shape),
              ts[k].data ⟨flatIndex [1, cin, 1, q] [0, ci, 0, ji], h1⟩ =
                tTr0.data ⟨flatIndex [1, cin, q * d, 1] [0, ci, (r + k) + ji * d, 0], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction fuel generalizing r nextVid envCur with
  | zero =>
    have hEq : r = d := by omega
    subst hEq
    dsimp only [emitDeinterleaveGeneralResidues]
    exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, by simp, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    dsimp only [emitDeinterleaveGeneralResidues]
    by_cases hGe : d ≤ r
    · simp only [hGe, ↓reduceIte]
      have hEq : r = d := by omega
      subst hEq
      exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, by simp, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hrLt : r < d := by omega
      simp only [hGe, ↓reduceIte]
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax2_strided_4d_ext hc hq hd hrLt tTr0 hTr0Sh
      have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_rsl_{r}")
        (inVid := tr0Vid) (outVid := nextVid) hTr0Env hEvSl hSlSh
      let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
      obtain ⟨tRes, hEvTr, hResSh, hResAt⟩ :=
        evalTranspose_0132_4d_ext hc hq (by decide : 0 < 1) tSl hSlSh
      cases hTr : emitChunkedTransposeHW s!"{baseName}_rtr_{r}" nextVid cin q 1 (nextVid + 1) with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk trVid trNds =>
          obtain ⟨envMid, hNv1, hLe1, hNoLut1, hEvTrNds, hPres1, hHi1⟩ :=
            emitChunkedTransposeHW_sim hTr hc hq (by decide : 0 < 1) (Nat.lt_succ_self _)
              (Env.set_eq envCur nextVid _) hSlSh hEvTr
          let env1 := Env.set envMid trVid (liftFp16Tensor tRes)
          have hTrVidN : nextVid + 1 ≤ (trVid : Nat) := hLe1
          have hNv1N : nv1 = (trVid : Nat) + 1 := hNv1
          have hTr0Env1 : env1 tr0Vid = some (liftFp16Tensor tTr0) := by
            have hNeTr : tr0Vid ≠ trVid := Nat.ne_of_lt (by omega)
            have hNeSl : tr0Vid ≠ nextVid := Nat.ne_of_lt hVidLt
            dsimp only [env1]
            rw [Env.set_ne envMid trVid _ tr0Vid hNeTr, hPres1 tr0Vid (by omega),
              Env.set_ne envCur nextVid _ tr0Vid hNeSl]
            exact hTr0Env
          have hNv1Gt : tr0Vid < nv1 := by omega
          specialize ih (r + 1) (by omega) (by omega) hNv1Gt hTr0Env1
          cases hRec : emitDeinterleaveGeneralResidues baseName tr0Vid cin q d f (r + 1) nv1 with
          | mk nv2 pair2 =>
            cases pair2 with
            | mk vidsRest ndsRest =>
              rw [hRec] at ih
              obtain ⟨envOut, tsRest, hLe2, hVidsB, hNoLutR, hEvR, hLuR, hLenR, hAtR, hPresR, hHiR⟩ := ih
              refine ⟨envOut, tRes :: tsRest, by omega, ?_, ?_, ?_, ?_, by simp [hLenR]; omega, ?_, ?_, ?_⟩
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hMem
                · exact ⟨by omega, Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hLe2⟩
                · have hB := hVidsB v hMem
                  exact ⟨Nat.le_trans (show nextVid ≤ nv1 by omega) hB.1, hB.2⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons] at hnd
                rcases hnd with (rfl | h1) | h2
                · intro h; cases h
                · exact hNoLut1 nd h1 a
                · exact hNoLutR nd h2 a
              · rw [evalNodes_append]; dsimp only [evalNodes]; rw [hSlNd]
                simp only [Option.bind_some, hEvTrNds]
                exact hEvR
              · simp only [lookupAll, List.map_cons]
                have hTrSelf : envOut trVid = some (liftFp16Tensor tRes) := by
                  rw [hPresR trVid (by omega)]
                  exact Env.set_eq envMid trVid _
                rw [hTrSelf, hLuR]
              · intro k hk
                cases k with
                | zero =>
                  refine ⟨hResSh, fun ci ji hCi hJi h1 h2 => ?_⟩
                  have hSlLt : flatIndex [1, cin, q, 1] [0, ci, ji, 0] < shapeProd tSl.shape := by
                    rw [hSlSh]; exact flatIndex_4d_lt hCi hJi (by decide)
                  have h2' : flatIndex [1, cin, q * d, 1] [0, ci, r + ji * d, 0] < shapeProd tTr0.shape := by
                    simpa [Nat.add_zero] using h2
                  simpa [Nat.add_zero] using
                    (hResAt ci 0 ji hCi (by decide) hJi h1 hSlLt).trans (hSlAt ci ji hCi hJi hSlLt h2')
                | succ k' =>
                  have hk' : k' < tsRest.length := by simpa using hk
                  obtain ⟨hKSh, hKAt⟩ := hAtR k' hk'
                  refine ⟨hKSh, fun ci ji hCi hJi h1 h2 => ?_⟩
                  have hIdxEq : r + (k' + 1) + ji * d = (r + 1) + k' + ji * d := by omega
                  have h2' : flatIndex [1, cin, q * d, 1] [0, ci, (r + 1) + k' + ji * d, 0] < shapeProd tTr0.shape :=
                    hIdxEq ▸ h2
                  have hEq := hKAt ci ji hCi hJi h1 h2'
                  have hFinEq : (⟨flatIndex [1, cin, q * d, 1] [0, ci, (r + 1) + k' + ji * d, 0], h2'⟩ :
                      Fin (shapeProd tTr0.shape)) =
                      ⟨flatIndex [1, cin, q * d, 1] [0, ci, r + (k' + 1) + ji * d, 0], h2⟩ := by
                    apply Fin.ext; simp [hIdxEq]
                  rw [hFinEq] at hEq
                  exact hEq
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                rw [hPresR v (by omega)]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (by omega), hPres1 v (by omega),
                  Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
              · intro v hv
                have hvN : nv2 ≤ (v : Nat) := hv
                rw [hHiR v hv]
                dsimp only [env1]
                rw [Env.set_ne _ _ _ v (by omega), hHi1 v (by omega),
                  Env.set_ne _ _ _ v (by omega)]

private theorem emitDeinterleaveGeneral_sim
    {baseName : String} {inVid cin q d nextVid : Nat}
    (hc : 0 < cin) (hq : 0 < q) (hd : 0 < d)
    (_hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, q * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitDeinterleaveGeneral baseName inVid cin q d nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, cin, d, q] ∧
      (∀ (ci r ji : Nat), ci < cin → r < d → ji < q →
        ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, r, ji] < shapeProd y.shape)
          (h2 : flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + r] < shapeProd x.shape),
          y.data ⟨flatIndex [1, cin, d, q] [0, ci, r, ji], h1⟩ =
            x.data ⟨flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitDeinterleaveGeneral]
  have hQDPos : 0 < q * d := Nat.mul_pos hq hd
  obtain ⟨tTr0, hEvTr0, hTr0Sh, hTr0At⟩ :=
    evalTranspose_0132_4d_ext hc (by decide : 0 < 1) hQDPos x hXSh
  have hTr0Nd := evalNode_transpose_step (nodeName := s!"{baseName}_t0")
    (inVid := inVid) (outVid := nextVid) hXEnv hEvTr0 hTr0Sh
  let env0 := Env.set envCur nextVid (liftFp16Tensor tTr0)
  have hResSim := emitDeinterleaveGeneralResidues_sim (baseName := baseName)
    hc hq hd d 0 (Nat.zero_le d) (Nat.le_refl _) (Nat.lt_succ_self _) hTr0Sh (Env.set_eq envCur nextVid _)
  cases hRes : emitDeinterleaveGeneralResidues baseName nextVid cin q d d 0 (nextVid + 1) with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk resVids resNds =>
      rw [hRes] at hResSim
      obtain ⟨env1, ts, hLe1, _, hNoLutR, hEvR, hLuR, hLen, hAtR, hPres1, hHi1⟩ := hResSim
      have hLenD : ts.length = d := by simpa using hLen
      have hTsPos : ts ≠ [] := by intro hE; rw [hE] at hLenD; simp at hLenD; omega
      have hTsSh : ∀ t ∈ ts, ∃ h0, 0 < h0 ∧ t.shape = [1, cin, h0, q] := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨1, by decide, (hAtR k hk).1⟩
      have hUnitH : ∀ t ∈ ts, t.shape.getD 2 0 = 1 := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        rw [(hAtR k hk).1]; rfl
      have hSum : ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = d := by
        have hGen : ∀ (l : List (TensorVal UInt16)) (a : Nat),
            (∀ t ∈ l, t.shape.getD 2 0 = 1) →
            l.foldl (fun acc t => acc + t.shape.getD 2 0) a = a + l.length := by
          intro l
          induction l with
          | nil => intro a _; simp
          | cons u rest ih =>
            intro a hu
            simp only [List.foldl_cons, hu u (List.mem_cons_self ..), List.length_cons]
            rw [ih (a + 1) (fun v hv => hu v (List.mem_cons_of_mem _ hv))]; omega
        simpa [hLenD] using hGen ts 0 hUnitH
      obtain ⟨y, hEvCat, hYSh, hYAt⟩ := evalConcat_ax2_4d_ext hc hd hq ts hTsPos hSum hTsSh
      have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (ax := 2)
        (inVids := resVids) (outVid := nv1) (outSh := [1, cin, d, q]) hLuR hEvCat hYSh
      let envOut := Env.set env1 nv1 (liftFp16Tensor y)
      refine ⟨y, envOut, rfl, by omega, ?_, ?_, Env.set_eq env1 nv1 _, hYSh, ?_, ?_, ?_⟩
      · intro nd hnd a
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with (rfl | h1) | rfl
        · intro h; cases h
        · exact hNoLutR nd h1 a
        · intro h; cases h
      · rw [evalNodes_append]; dsimp only [evalNodes]; rw [hTr0Nd]
        dsimp only; rw [hEvR]; simp only [Option.bind_some]; rw [hCatNd]
      · intro ci r ji hCi hR hJi h1 h2
        have hRk : r < ts.length := hLenD.symm ▸ hR
        have hCL : concatLookup 2 ts r = some (ts[r], 0) :=
          concatLookup_unit_ax2 ts hUnitH r hRk
        have hTsShR : ts[r].shape = [1, cin, 1, q] := (hAtR r hRk).1
        have hFlat1 : flatIndex ts[r].shape [0, ci, 0, ji] < shapeProd ts[r].shape := by
          rw [hTsShR]; exact flatIndex_4d_lt hCi (by decide) hJi
        have hFlat1' : flatIndex [1, cin, 1, q] [0, ci, 0, ji] < shapeProd ts[r].shape := by
          rw [← hTsShR]; exact hFlat1
        have hFlatTr : flatIndex [1, cin, q * d, 1] [0, ci, (0 + r) + ji * d, 0] < shapeProd tTr0.shape := by
          rw [hTr0Sh]
          have hLt : (0 + r) + ji * d < q * d := by
            have h1' : (ji + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          exact flatIndex_4d_lt hCi hLt (by decide)
        have hCatEq := hYAt ci r ji hCi hR hJi ts[r] 0 hCL h1 hFlat1
        have hResEq := (hAtR r hRk).2 ci ji hCi hJi hFlat1' hFlatTr
        have hComm : (0 + r) + ji * d = ji * d + r := by omega
        have hTrLt : flatIndex [1, cin, q * d, 1] [0, ci, ji * d + r, 0] < shapeProd tTr0.shape :=
          hComm ▸ hFlatTr
        have hTrEq := hTr0At ci (ji * d + r) 0 hCi (by
          have h1' : (ji + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'; omega) (by decide) hTrLt h2
        have hFinR : (⟨flatIndex ts[r].shape [0, ci, 0, ji], hFlat1⟩ : Fin (shapeProd ts[r].shape)) =
            ⟨flatIndex [1, cin, 1, q] [0, ci, 0, ji], hFlat1'⟩ := by
          apply Fin.ext; simp [hTsShR]
        have hFinT : (⟨flatIndex [1, cin, q * d, 1] [0, ci, (0 + r) + ji * d, 0], hFlatTr⟩ :
            Fin (shapeProd tTr0.shape)) =
            ⟨flatIndex [1, cin, q * d, 1] [0, ci, ji * d + r, 0], hTrLt⟩ := by
          apply Fin.ext; dsimp only; rw [hComm]
        rw [hCatEq, hFinR, hResEq, hFinT, hTrEq]
      · intro v hv
        have hvN : (v : Nat) < nextVid := hv
        dsimp only [envOut]
        rw [Env.set_ne _ _ _ v (by omega), hPres1 v (by omega),
          Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
      · intro v hv
        have hvN : nv1 + 1 ≤ (v : Nat) := hv
        dsimp only [envOut]
        rw [Env.set_ne _ _ _ v (by omega), hHi1 v (by omega),
          Env.set_ne _ _ _ v (by omega)]

private theorem emitDeinterleaveBlock32Residues_sim
    {baseName : String} {tr0Vid cin m d : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d)
    (fuel r : Nat) (hRLe : r ≤ d) (hFuel : d - r ≤ fuel)
    {nextVid : Nat} (hVidLt : tr0Vid < nextVid)
    {envCur : Env CoreQuantScalar} {tTr0 : TensorVal UInt16}
    (hTr0Sh : tTr0.shape = [1, cin * m, 32 * d, 1])
    (hTr0Env : envCur tr0Vid = some (liftFp16Tensor tTr0)) :
    let (nv1, vids, nds) := emitDeinterleaveBlock32Residues baseName tr0Vid cin m d fuel r nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nv1 = nextVid + 3 * (d - r) ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      ∃ _hLen : ts.length = d - r,
        (∀ (k : Nat) (hk : k < ts.length),
          ts[k].shape = [1, cin, 1, 32 * m] ∧
          ∀ (ci ji : Nat), ci < cin → ji < 32 * m →
            ∀ (h1 : flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji] < shapeProd ts[k].shape)
              (h2 : flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (r + k) + (ji % 32) * d, 0] < shapeProd tTr0.shape),
              ts[k].data ⟨flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji], h1⟩ =
                tTr0.data ⟨flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (r + k) + (ji % 32) * d, 0], h2⟩) ∧
        (∀ v, v < nextVid → envOut v = envCur v) ∧
        (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction fuel generalizing r nextVid envCur with
  | zero =>
    have hEq : r = d := by omega
    subst hEq
    dsimp only [emitDeinterleaveBlock32Residues]
    exact ⟨envCur, [], by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, by simp, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    dsimp only [emitDeinterleaveBlock32Residues]
    by_cases hGe : d ≤ r
    · simp only [hGe, ↓reduceIte]
      have hEq : r = d := by omega
      subst hEq
      exact ⟨envCur, [], by simp, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, by simp, (fun _ hk => by simp at hk), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hrLt : r < d := by omega
      simp only [hGe, ↓reduceIte]
      have hCMPos : 0 < cin * m := Nat.mul_pos hc hm
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax2_strided_4d_ext hCMPos (by decide : 0 < 32) hd hrLt tTr0 hTr0Sh
      have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_bsl_{r}")
        (inVid := tr0Vid) (outVid := nextVid) hTr0Env hEvSl hSlSh
      let env1 := Env.set envCur nextVid (liftFp16Tensor tSl)
      obtain ⟨tTr, hEvTr, hTrSh, hTrAt⟩ :=
        evalTranspose_0132_4d_ext hCMPos (by decide : 0 < 32) (by decide : 0 < 1) tSl hSlSh
      have hTrNd := evalNode_transpose_step (nodeName := s!"{baseName}_btr_{r}")
        (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur nextVid _) hEvTr hTrSh
      let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tTr)
      have hPosR1 : ([1, cin, 1, 32 * m] : List Nat).all (· > 0) = true := by
        simp [hc, Nat.mul_pos (by decide : 0 < 32) hm]
      have hProdR1 : shapeProd [1, cin, 1, 32 * m] = shapeProd tTr.shape := by
        rw [hTrSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        rw [Nat.mul_comm 32 m, Nat.mul_assoc]
      let tR1 : TensorVal UInt16 := {
        shape := [1, cin, 1, 32 * m]
        data := fun idx => tTr.data ⟨idx.val, hProdR1 ▸ idx.isLt⟩
      }
      have hEvR1 : evalReshape #[1, cin, 1, 32 * m] tTr = some tR1 := evalReshape_exact hPosR1 hProdR1
      have hR1Nd := evalNode_reshape_step (nodeName := s!"{baseName}_br1_{r}")
        (inVid := nextVid + 1) (outVid := nextVid + 2) (Env.set_eq env1 (nextVid + 1) _) hEvR1 rfl
      let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor tR1)
      have hTr0Env3 : env3 tr0Vid = some (liftFp16Tensor tTr0) := by
        dsimp only [env3, env2, env1]
        rw [Env.set_ne _ _ _ tr0Vid (by omega), Env.set_ne _ _ _ tr0Vid (by omega),
          Env.set_ne _ _ _ tr0Vid (by omega)]
        exact hTr0Env
      specialize ih (r + 1) (by omega) (by omega) (by omega : tr0Vid < nextVid + 3) hTr0Env3
      cases hRec : emitDeinterleaveBlock32Residues baseName tr0Vid cin m d f (r + 1) (nextVid + 3) with
      | mk nv' pair' =>
        cases pair' with
        | mk vidsRest ndsRest =>
          rw [hRec] at ih
          obtain ⟨envOut, tsRest, hNv, hVidsB, hNoLutR, hEvR, hLuR, hLenR, hAtR, hPresR, hHiR⟩ := ih
          refine ⟨envOut, tR1 :: tsRest, by omega, ?_, ?_, ?_, ?_, by simp [hLenR]; omega, ?_, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hMem
            · exact ⟨Nat.le_add_right _ _, hNv ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self (nextVid + 2)) (Nat.le_add_right _ _)⟩
            · have hB := hVidsB v hMem
              exact ⟨Nat.le_trans (show nextVid ≤ nextVid + 3 by omega) hB.1, hB.2⟩
          · intro nd hnd a
            rcases List.mem_cons.mp hnd with rfl | h1
            · intro h; cases h
            · rcases List.mem_cons.mp h1 with rfl | h2
              · intro h; cases h
              · rcases List.mem_cons.mp h2 with rfl | h3
                · intro h; cases h
                · exact hNoLutR nd h3 a
          · dsimp only [evalNodes]; rw [hSlNd]; dsimp only; rw [hTrNd]; dsimp only; rw [hR1Nd]; exact hEvR
          · simp only [lookupAll, List.map_cons]
            have hSelf : envOut (nextVid + 2) = some (liftFp16Tensor tR1) :=
              (hPresR (nextVid + 2) (by omega)).trans (Env.set_eq env2 (nextVid + 2) _)
            rw [hSelf, hLuR]
          · intro k hk
            cases k with
            | zero =>
              refine ⟨rfl, fun ci ji hCi hJi h1 h2 => ?_⟩
              simp only [List.getElem_cons_zero]
              dsimp only [tR1]
              have hMiLt : ji / 32 < m := Nat.div_lt_of_lt_mul hJi
              have hK32Lt : ji % 32 < 32 := Nat.mod_lt ji (by decide : 0 < 32)
              have hCMLt : ci * m + ji / 32 < cin * m := by
                have h1' : (ci + 1) * m ≤ cin * m := Nat.mul_le_mul_right m (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1'; omega
              have hFlatEq : flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji] =
                  flatIndex [1, cin * m, 1, 32] [0, ci * m + ji / 32, 0, ji % 32] := by
                simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
                have hDiv : (ji / 32) * 32 + ji % 32 = ji := by rw [Nat.mul_comm]; exact Nat.div_add_mod ji 32
                have h1' : (ci * m + ji / 32) * 32 = ci * (32 * m) + (ji / 32) * 32 := by
                  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm m 32]
                omega
              have hTrLt : flatIndex [1, cin * m, 1, 32] [0, ci * m + ji / 32, 0, ji % 32] < shapeProd tTr.shape :=
                hFlatEq ▸ (hProdR1 ▸ h1)
              have hSlLt : flatIndex [1, cin * m, 32, 1] [0, ci * m + ji / 32, ji % 32, 0] < shapeProd tSl.shape := by
                rw [hSlSh]; exact flatIndex_4d_lt hCMLt hK32Lt (by decide)
              have h2' : flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, r + (ji % 32) * d, 0] < shapeProd tTr0.shape := by
                simpa [Nat.add_zero] using h2
              have hFinTr : (⟨flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji], hProdR1 ▸ h1⟩ :
                  Fin (shapeProd tTr.shape)) =
                  ⟨flatIndex [1, cin * m, 1, 32] [0, ci * m + ji / 32, 0, ji % 32], hTrLt⟩ :=
                Fin.ext hFlatEq
              rw [hFinTr]
              simpa [Nat.add_zero] using
                (hTrAt (ci * m + ji / 32) 0 (ji % 32) hCMLt (by decide) hK32Lt hTrLt hSlLt).trans
                (hSlAt (ci * m + ji / 32) (ji % 32) hCMLt hK32Lt hSlLt h2')
            | succ k' =>
              have hk' : k' < tsRest.length := by simpa using hk
              obtain ⟨hKSh, hKAt⟩ := hAtR k' hk'
              refine ⟨hKSh, fun ci ji hCi hJi h1 h2 => ?_⟩
              have hIdxEq : r + (k' + 1) + (ji % 32) * d = (r + 1) + k' + (ji % 32) * d := by omega
              have h2' : flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (r + 1) + k' + (ji % 32) * d, 0] < shapeProd tTr0.shape :=
                hIdxEq ▸ h2
              have hEq := hKAt ci ji hCi hJi h1 h2'
              have hFinEq : (⟨flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (r + 1) + k' + (ji % 32) * d, 0], h2'⟩ :
                  Fin (shapeProd tTr0.shape)) =
                  ⟨flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, r + (k' + 1) + (ji % 32) * d, 0], h2⟩ := by
                apply Fin.ext; simp [hIdxEq]
              rw [hFinEq] at hEq
              exact hEq
          · intro v hv
            have hvN : (v : Nat) < nextVid := hv
            rw [hPresR v (by omega)]
            dsimp only [env3, env2, env1]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          · intro v hv
            have hvN : nv' ≤ (v : Nat) := hv
            rw [hHiR v hv]
            dsimp only [env3, env2, env1]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]

private theorem emitDeinterleaveBlock32Fast_sim
    {baseName : String} {inVid cin m d nextVid : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d)
    (_hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, 32 * m * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitDeinterleaveBlock32Fast baseName inVid cin m d nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, cin, d, 32 * m] ∧
      (∀ (ci r ji : Nat), ci < cin → r < d → ji < 32 * m →
        ∀ (h1 : flatIndex [1, cin, d, 32 * m] [0, ci, r, ji] < shapeProd y.shape)
          (h2 : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r] < shapeProd x.shape),
          y.data ⟨flatIndex [1, cin, d, 32 * m] [0, ci, r, ji], h1⟩ =
            x.data ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitDeinterleaveBlock32Fast]
  have hCMPos : 0 < cin * m := Nat.mul_pos hc hm
  have h32dPos : 0 < 32 * d := Nat.mul_pos (by decide : 0 < 32) hd
  have h32mPos : 0 < 32 * m := Nat.mul_pos (by decide : 0 < 32) hm
  have hPosR0 : ([1, cin * m, 1, 32 * d] : List Nat).all (· > 0) = true := by simp [hCMPos, h32dPos]
  have hProdR0 : shapeProd [1, cin * m, 1, 32 * d] = shapeProd x.shape := by
    rw [hXSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    rw [Nat.mul_assoc cin m (32 * d), ← Nat.mul_assoc m 32 d, Nat.mul_comm m 32]
  let tR0 : TensorVal UInt16 := {
    shape := [1, cin * m, 1, 32 * d]
    data := fun idx => x.data ⟨idx.val, hProdR0 ▸ idx.isLt⟩
  }
  have hEvR0 : evalReshape #[1, cin * m, 1, 32 * d] x = some tR0 := evalReshape_exact hPosR0 hProdR0
  have hR0Nd := evalNode_reshape_step (nodeName := s!"{baseName}_r0")
    (inVid := inVid) (outVid := nextVid) hXEnv hEvR0 rfl
  let env0 := Env.set envCur nextVid (liftFp16Tensor tR0)
  obtain ⟨tTr0, hEvTr0, hTr0Sh, hTr0At⟩ :=
    evalTranspose_0132_4d_ext hCMPos (by decide : 0 < 1) h32dPos tR0 rfl
  have hTr0Nd := evalNode_transpose_step (nodeName := s!"{baseName}_t0")
    (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur nextVid _) hEvTr0 hTr0Sh
  let env1 := Env.set env0 (nextVid + 1) (liftFp16Tensor tTr0)
  have hResSim := emitDeinterleaveBlock32Residues_sim (baseName := baseName)
    hc hm hd d 0 (Nat.zero_le d) (Nat.le_refl _) (by omega : nextVid + 1 < nextVid + 2)
    hTr0Sh (Env.set_eq env0 (nextVid + 1) _)
  cases hRes : emitDeinterleaveBlock32Residues baseName (nextVid + 1) cin m d d 0 (nextVid + 2) with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk resVids resNds =>
      rw [hRes] at hResSim
      obtain ⟨env2, ts, hNv1, _, hNoLutR, hEvR, hLuR, hLen, hAtR, hPresR, hHiR⟩ := hResSim
      have hLenD : ts.length = d := by simpa using hLen
      have hTsPos : ts ≠ [] := by intro hE; rw [hE] at hLenD; simp at hLenD; omega
      have hTsSh : ∀ t ∈ ts, ∃ h0, 0 < h0 ∧ t.shape = [1, cin, h0, 32 * m] := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨1, by decide, (hAtR k hk).1⟩
      have hUnitH : ∀ t ∈ ts, t.shape.getD 2 0 = 1 := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        rw [(hAtR k hk).1]; rfl
      have hSum : ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = d := by
        have hGen : ∀ (l : List (TensorVal UInt16)) (a : Nat),
            (∀ t ∈ l, t.shape.getD 2 0 = 1) →
            l.foldl (fun acc t => acc + t.shape.getD 2 0) a = a + l.length := by
          intro l
          induction l with
          | nil => intro a _; simp
          | cons u rest ih =>
            intro a hu
            simp only [List.foldl_cons, hu u (List.mem_cons_self ..), List.length_cons]
            rw [ih (a + 1) (fun v hv => hu v (List.mem_cons_of_mem _ hv))]; omega
        simpa [hLenD] using hGen ts 0 hUnitH
      obtain ⟨y, hEvCat, hYSh, hYAt⟩ := evalConcat_ax2_4d_ext hc hd h32mPos ts hTsPos hSum hTsSh
      have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (ax := 2)
        (inVids := resVids) (outVid := nv1) (outSh := [1, cin, d, 32 * m]) hLuR hEvCat hYSh
      let envOut := Env.set env2 nv1 (liftFp16Tensor y)
      refine ⟨y, envOut, rfl, by omega, ?_, ?_, Env.set_eq env2 nv1 _, hYSh, ?_, ?_, ?_⟩
      · intro nd hnd a
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with (rfl | rfl | h1) | rfl
        · intro h; cases h
        · intro h; cases h
        · exact hNoLutR nd h1 a
        · intro h; cases h
      · rw [evalNodes_append]; dsimp only [evalNodes]; rw [hR0Nd]; dsimp only; rw [hTr0Nd]
        dsimp only; rw [hEvR]; simp only [Option.bind_some]; rw [hCatNd]
      · intro ci r ji hCi hR hJi h1 h2
        have hRk : r < ts.length := hLenD.symm ▸ hR
        have hCL : concatLookup 2 ts r = some (ts[r], 0) :=
          concatLookup_unit_ax2 ts hUnitH r hRk
        have hTsShR : ts[r].shape = [1, cin, 1, 32 * m] := (hAtR r hRk).1
        have hFlat1 : flatIndex ts[r].shape [0, ci, 0, ji] < shapeProd ts[r].shape := by
          rw [hTsShR]; exact flatIndex_4d_lt hCi (by decide) hJi
        have hFlat1' : flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji] < shapeProd ts[r].shape := by
          rw [← hTsShR]; exact hFlat1
        have hMiLt : ji / 32 < m := Nat.div_lt_of_lt_mul hJi
        have hK32Lt : ji % 32 < 32 := Nat.mod_lt ji (by decide : 0 < 32)
        have hCMLt : ci * m + ji / 32 < cin * m := by
          have h1' : (ci + 1) * m ≤ cin * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        have hOffLt : r + (ji % 32) * d < 32 * d := by
          have h1' : (ji % 32 + 1) * d ≤ 32 * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        have hFlatTr : flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (0 + r) + (ji % 32) * d, 0] < shapeProd tTr0.shape := by
          rw [hTr0Sh]; exact flatIndex_4d_lt hCMLt (by omega) (by decide)
        have hFlatTr' : flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, r + (ji % 32) * d, 0] < shapeProd tTr0.shape := by
          simpa [Nat.zero_add] using hFlatTr
        have hFlatR0 : flatIndex [1, cin * m, 1, 32 * d] [0, ci * m + ji / 32, 0, r + (ji % 32) * d] < shapeProd tR0.shape :=
          flatIndex_4d_lt hCMLt (by decide) hOffLt
        have hCatEq := hYAt ci r ji hCi hR hJi ts[r] 0 hCL h1 hFlat1
        have hResEq := (hAtR r hRk).2 ci ji hCi hJi hFlat1' hFlatTr
        have hTrEq := hTr0At (ci * m + ji / 32) (r + (ji % 32) * d) 0 hCMLt hOffLt (by decide) hFlatTr' hFlatR0
        have hFinR : (⟨flatIndex ts[r].shape [0, ci, 0, ji], hFlat1⟩ : Fin (shapeProd ts[r].shape)) =
            ⟨flatIndex [1, cin, 1, 32 * m] [0, ci, 0, ji], hFlat1'⟩ := by
          apply Fin.ext; simp [hTsShR]
        have hFinT : (⟨flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, (0 + r) + (ji % 32) * d, 0], hFlatTr⟩ :
            Fin (shapeProd tTr0.shape)) =
            ⟨flatIndex [1, cin * m, 32 * d, 1] [0, ci * m + ji / 32, r + (ji % 32) * d, 0], hFlatTr'⟩ := by
          apply Fin.ext; simp
        rw [hCatEq, hFinR, hResEq, hFinT, hTrEq]
        dsimp only [tR0]
        congr 1; apply Fin.ext
        simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        have hDiv : (ji / 32) * 32 + ji % 32 = ji := by rw [Nat.mul_comm]; exact Nat.div_add_mod ji 32
        have h1' : (ci * m + ji / 32) * (32 * d) = ci * (32 * m * d) + ((ji / 32) * 32) * d := by
          rw [Nat.add_mul, Nat.mul_assoc ci m (32 * d), ← Nat.mul_assoc m 32 d, Nat.mul_comm m 32,
            Nat.mul_assoc (ji / 32) 32 d]
        have h2' : ((ji / 32) * 32) * d + (ji % 32) * d = ji * d := by
          rw [← Nat.add_mul, hDiv]
        omega
      · intro v hv
        have hvN : (v : Nat) < nextVid := hv
        dsimp only [envOut]
        rw [Env.set_ne _ _ _ v (by omega), hPresR v (by omega)]
        dsimp only [env1, env0]
        rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
      · intro v hv
        have hvN : nv1 + 1 ≤ (v : Nat) := hv
        dsimp only [envOut]
        rw [Env.set_ne _ _ _ v (by omega), hHiR v (by omega)]
        dsimp only [env1, env0]
        rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]

private theorem emitDeinterleaveBlock32ChunkM_sim
    {baseName : String} {inVid cin m d chunkM : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d) (hChunkM : 0 < chunkM)
    (fuel offM : Nat) (hOffLe : offM ≤ m) (hFuel : m - offM ≤ fuel)
    {nextVid : Nat} (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, 32 * m * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nv1, vids, nds) := emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM fuel offM nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      (∀ t ∈ ts, ∃ w0, 0 < w0 ∧ t.shape = [1, cin, d, w0]) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = 32 * (m - offM) ∧
      (∀ (jOff : Nat), jOff < 32 * (m - offM) →
        ∀ (t : TensorVal UInt16) (loc : Nat), concatLookup 3 ts jOff = some (t, loc) →
          ∀ (ci r : Nat), ci < cin → r < d →
            ∀ (h1 : flatIndex t.shape [0, ci, r, loc] < shapeProd t.shape)
              (h2 : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * offM + jOff) * d + r] < shapeProd x.shape),
              t.data ⟨flatIndex t.shape [0, ci, r, loc], h1⟩ =
                x.data ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * offM + jOff) * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction fuel generalizing offM nextVid envCur with
  | zero =>
    have hEq : offM = m := by omega
    subst hEq
    dsimp only [emitDeinterleaveBlock32ChunkM]
    exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, (fun _ h => by cases h), by simp, (fun _ h => by omega),
      (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    dsimp only [emitDeinterleaveBlock32ChunkM]
    by_cases hGe : m ≤ offM
    · simp only [hGe, ↓reduceIte]
      have hEq : offM = m := by omega
      subst hEq
      exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, (fun _ h => by cases h), by simp, (fun _ h => by omega),
        (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hOffLt : offM < m := by omega
      simp only [hGe, ↓reduceIte]
      let chunk := min chunkM (m - offM)
      have hChunkPos : 0 < chunk := by dsimp only [chunk]; omega
      have hChunkLe : offM + chunk ≤ m := by dsimp only [chunk]; omega
      have hWPos : 0 < 32 * m * d := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hd
      have hChunkWPos : 0 < 32 * chunk * d := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hChunkPos) hd
      have hOffWLe : 32 * offM * d + 32 * chunk * d ≤ 32 * m * d := by
        have h1' : (32 * offM + 32 * chunk) * d ≤ (32 * m) * d :=
          Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul] at h1'; exact h1'
      have hEndEq : 32 * offM * d + 32 * chunk * d = 32 * (offM + chunk) * d := by
        rw [← Nat.add_mul, ← Nat.mul_add]
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax3_4d_ext hc (by decide : 0 < 1) hWPos hChunkWPos hOffWLe x hXSh
      have hEvSl' : evalSlice #[0, 0, 0, 32 * offM * d] #[1, cin, 1, 32 * (offM + chunk) * d]
          #[1, 1, 1, 1] x = some tSl := hEndEq ▸ hEvSl
      have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_msl_{offM}")
        (inVid := inVid) (outVid := nextVid) hXEnv hEvSl' hSlSh
      let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
      have hFastSim := emitDeinterleaveBlock32Fast_sim (baseName := s!"{baseName}_mf_{offM}")
        hc hChunkPos hd (Nat.lt_succ_self _) hSlSh (Env.set_eq envCur nextVid _)
      cases hF : emitDeinterleaveBlock32Fast s!"{baseName}_mf_{offM}" nextVid cin chunk d (nextVid + 1) with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk dVid dNds =>
          rw [hF] at hFastSim
          obtain ⟨yC, env1, hNv1, hLe1, hNoLut1, hEv1, hYCEnv, hYCSh, hYCAt, hPres1, hHi1⟩ := hFastSim
          have hDVidN : nextVid + 1 ≤ (dVid : Nat) := hLe1
          have hNv1N : nv1 = (dVid : Nat) + 1 := hNv1
          have hXEnv1 : env1 inVid = some (liftFp16Tensor x) := by
            rw [hPres1 inVid (by omega), Env.set_ne _ _ _ inVid (Nat.ne_of_lt hVidLt)]
            exact hXEnv
          specialize ih (offM + chunk) hChunkLe (by omega) (by omega : inVid < nv1) hXEnv1
          cases hRec : emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM f (offM + chunk) nv1 with
          | mk nv2 pair2 =>
            cases pair2 with
            | mk vidsRest ndsRest =>
              rw [hRec] at ih
              obtain ⟨envOut, tsRest, hLe2, hVidsB, hNoLutR, hEvR, hLuR, hShR, hSumR, hAtR, hPresR, hHiR⟩ := ih
              have hSumTotal : (yC :: tsRest).foldl (fun acc t => acc + t.shape.getD 3 0) 0 = 32 * (m - offM) := by
                simp only [List.foldl_cons, Nat.zero_add, hYCSh]
                rw [show ([1, cin, d, 32 * chunk] : List Nat).getD 3 0 = 32 * chunk from rfl]
                rw [foldl_add_init_ext (fun t => t.shape.getD 3 0) tsRest (32 * chunk), hSumR]; omega
              refine ⟨envOut, yC :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, hSumTotal, ?_, ?_, ?_⟩
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hMem
                · exact ⟨by omega, Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hLe2⟩
                · have hB := hVidsB v hMem
                  exact ⟨Nat.le_trans (show nextVid ≤ nv1 by omega) hB.1, hB.2⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons] at hnd
                rcases hnd with (rfl | h1) | h2
                · intro h; cases h
                · exact hNoLut1 nd h1 a
                · exact hNoLutR nd h2 a
              · rw [evalNodes_append]; dsimp only [evalNodes]; rw [hSlNd]
                simp only [Option.bind_some, hEv1]
                exact hEvR
              · simp only [lookupAll, List.map_cons]
                have hSelf : envOut dVid = some (liftFp16Tensor yC) :=
                  (hPresR dVid (by omega)).trans hYCEnv
                rw [hSelf, hLuR]
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | hMem
                · exact ⟨32 * chunk, Nat.mul_pos (by decide : 0 < 32) hChunkPos, hYCSh⟩
                · exact hShR t hMem
              · intro jOff hJOff t loc hCL ci r hCi hR h1 h2
                unfold concatLookup at hCL
                dsimp only at hCL
                rw [hYCSh, show ([1, cin, d, 32 * chunk] : List Nat).getD 3 0 = 32 * chunk from rfl] at hCL
                by_cases hLt : jOff < 32 * chunk
                · simp only [hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCL
                  rcases hCL with ⟨rfl, rfl⟩
                  have h1' : flatIndex [1, cin, d, 32 * chunk] [0, ci, r, jOff] < shapeProd yC.shape := by
                    rw [← hYCSh]; exact h1
                  have hSlLt : flatIndex [1, cin, 1, 32 * chunk * d] [0, ci, 0, jOff * d + r] < shapeProd tSl.shape := by
                    rw [hSlSh]
                    have hLt2 : jOff * d + r < 32 * chunk * d := by
                      have h1' : (jOff + 1) * d ≤ (32 * chunk) * d := Nat.mul_le_mul_right d (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at h1'; omega
                    exact flatIndex_4d_lt hCi (by decide) hLt2
                  have hOffEq : 32 * offM * d + (jOff * d + r) = (32 * offM + jOff) * d + r := by
                    rw [Nat.add_mul, Nat.add_assoc]
                  have h2' : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, 32 * offM * d + (jOff * d + r)] < shapeProd x.shape :=
                    hOffEq.symm ▸ h2
                  have hFin1 : (⟨flatIndex yC.shape [0, ci, r, jOff], h1⟩ : Fin (shapeProd yC.shape)) =
                      ⟨flatIndex [1, cin, d, 32 * chunk] [0, ci, r, jOff], h1'⟩ := by
                    apply Fin.ext; simp [hYCSh]
                  have hFin2 : (⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, 32 * offM * d + (jOff * d + r)], h2'⟩ :
                      Fin (shapeProd x.shape)) =
                      ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * offM + jOff) * d + r], h2⟩ := by
                    apply Fin.ext; simp [hOffEq]
                  rw [hFin1, hYCAt ci r jOff hCi hR hLt h1' hSlLt,
                    hSlAt ci 0 (jOff * d + r) hCi (by decide) (by
                      have h1' : (jOff + 1) * d ≤ (32 * chunk) * d := Nat.mul_le_mul_right d (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at h1'; omega) hSlLt h2', hFin2]
                · simp only [hLt, ↓reduceIte] at hCL
                  have hSumEq : 32 * (offM + chunk) + (jOff - 32 * chunk) = 32 * offM + jOff := by omega
                  have h2' : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * (offM + chunk) + (jOff - 32 * chunk)) * d + r] < shapeProd x.shape :=
                    hSumEq.symm ▸ h2
                  have hEq := hAtR (jOff - 32 * chunk) (by omega) t loc hCL ci r hCi hR h1 h2'
                  have hFin2 : (⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * (offM + chunk) + (jOff - 32 * chunk)) * d + r], h2'⟩ :
                      Fin (shapeProd x.shape)) =
                      ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * offM + jOff) * d + r], h2⟩ := by
                    apply Fin.ext; simp [hSumEq]
                  rw [hFin2] at hEq
                  exact hEq
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                rw [hPresR v (by omega), hPres1 v (by omega)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)
              · intro v hv
                have hvN : nv2 ≤ (v : Nat) := hv
                rw [hHiR v hv, hHi1 v (by omega)]
                exact Env.set_ne _ _ _ v (by omega)

private theorem emitDeinterleaveBlock32SmallC_sim
    {baseName : String} {inVid cin m d nextVid : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, 32 * m * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitDeinterleaveBlock32SmallC baseName inVid cin m d nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, cin, d, 32 * m] ∧
      (∀ (ci r ji : Nat), ci < cin → r < d → ji < 32 * m →
        ∀ (h1 : flatIndex [1, cin, d, 32 * m] [0, ci, r, ji] < shapeProd y.shape)
          (h2 : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r] < shapeProd x.shape),
          y.data ⟨flatIndex [1, cin, d, 32 * m] [0, ci, r, ji], h1⟩ =
            x.data ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitDeinterleaveBlock32SmallC]
  by_cases hSmall : cin * m ≤ 512
  · simp only [hSmall, ↓reduceIte]
    exact emitDeinterleaveBlock32Fast_sim hc hm hd hVidLt hXSh hXEnv
  · simp only [hSmall, ↓reduceIte]
    let chunkM := max 1 (512 / cin)
    have hChunkMPos : 0 < chunkM := by dsimp only [chunkM]; omega
    have hSim := emitDeinterleaveBlock32ChunkM_sim (baseName := baseName)
      hc hm hd hChunkMPos m 0 (Nat.zero_le m) (Nat.le_refl _) hVidLt hXSh hXEnv
    cases hC : emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM m 0 nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk vids chunkNds =>
        rw [hC] at hSim
        obtain ⟨env1, ts, hLe1, _, hNoLut1, hEv1, hLu1, hSh1, hSum1, hAt1, hPres1, hHi1⟩ := hSim
        have hSum32m : ts.foldl (fun acc t => acc + t.shape.getD 3 0) 0 = 32 * m := by
          simpa using hSum1
        have hTsPos : ts ≠ [] := by intro hE; rw [hE] at hSum32m; simp at hSum32m; omega
        have h32mPos : 0 < 32 * m := Nat.mul_pos (by decide : 0 < 32) hm
        obtain ⟨y, hEvCat, hYSh, hYAt⟩ := evalConcat_ax3_4d_ext hc hd h32mPos ts hTsPos hSum32m hSh1
        have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (ax := 3)
          (inVids := vids) (outVid := nv1) (outSh := [1, cin, d, 32 * m]) hLu1 hEvCat hYSh
        let envOut := Env.set env1 nv1 (liftFp16Tensor y)
        refine ⟨y, envOut, trivial, hLe1, ?_, ?_, Env.set_eq env1 nv1 _, hYSh, ?_, ?_, ?_⟩
        · intro nd hnd a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with h1 | rfl
          · exact hNoLut1 nd h1 a
          · intro h; cases h
        · rw [evalNodes_append, hEv1]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]
        · intro ci r ji hCi hR hJi h1 h2
          obtain ⟨t, loc, hCL⟩ := concatLookup_exists_of_lt_sum (ax := 3) (ts := ts) (coord := ji) (by omega)
          obtain ⟨htMem, hLocLt⟩ := concatLookup_mem_and_lt hCL
          obtain ⟨w0, _, hTSh⟩ := hSh1 t htMem
          have hLocLtW0 : loc < w0 := by rw [hTSh] at hLocLt; simpa using hLocLt
          have hFlatT : flatIndex t.shape [0, ci, r, loc] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt hCi hR hLocLtW0
          have hCatEq := hYAt ci r ji hCi hR hJi t loc hCL h1 hFlatT
          have h2' : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, (32 * 0 + ji) * d + r] < shapeProd x.shape := by
            simpa using h2
          simpa using hCatEq.trans (hAt1 ji (by omega) t loc hCL ci r hCi hR hFlatT h2')
        · intro v hv
          have hvN : (v : Nat) < nextVid := hv
          dsimp only [envOut]; rw [Env.set_ne _ _ _ v (by omega)]; exact hPres1 v hv
        · intro v hv
          have hvN : nv1 + 1 ≤ (v : Nat) := hv
          dsimp only [envOut]; rw [Env.set_ne _ _ _ v (by omega)]; exact hHi1 v (by omega)

private theorem emitDeinterleaveBlock32ChunkC_sim
    {baseName : String} {inVid cin m d : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d)
    (fuel offC : Nat) (hOffLe : offC ≤ cin) (hFuel : cin - offC ≤ fuel)
    {nextVid : Nat} (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, 32 * m * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nv1, vids, nds) := emitDeinterleaveBlock32ChunkC baseName inVid cin m d fuel offC nextVid
    ∃ (envOut : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ v ∈ vids, nextVid ≤ v ∧ v < nv1) ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      lookupAll envOut vids = some (ts.map liftFp16Tensor) ∧
      (∀ t ∈ ts, ∃ c0, 0 < c0 ∧ t.shape = [1, c0, d, 32 * m]) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cin - offC ∧
      (∀ (ciOff : Nat), ciOff < cin - offC →
        ∀ (t : TensorVal UInt16) (loc : Nat), concatLookup 1 ts ciOff = some (t, loc) →
          ∀ (r ji : Nat), r < d → ji < 32 * m →
            ∀ (h1 : flatIndex t.shape [0, loc, r, ji] < shapeProd t.shape)
              (h2 : flatIndex [1, cin, 1, 32 * m * d] [0, offC + ciOff, 0, ji * d + r] < shapeProd x.shape),
              t.data ⟨flatIndex t.shape [0, loc, r, ji], h1⟩ =
                x.data ⟨flatIndex [1, cin, 1, 32 * m * d] [0, offC + ciOff, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  induction fuel generalizing offC nextVid envCur with
  | zero =>
    have hEq : offC = cin := by omega
    subst hEq
    dsimp only [emitDeinterleaveBlock32ChunkC]
    exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, rfl, (fun _ h => by cases h), by simp, (fun _ h => by omega),
      (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ f ih =>
    dsimp only [emitDeinterleaveBlock32ChunkC]
    by_cases hGe : cin ≤ offC
    · simp only [hGe, ↓reduceIte]
      have hEq : offC = cin := by omega
      subst hEq
      exact ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, (fun _ h => by cases h), by simp, (fun _ h => by omega),
        (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · have hOffLt : offC < cin := by omega
      simp only [hGe, ↓reduceIte]
      let chunk := min 512 (cin - offC)
      have hChunkPos : 0 < chunk := by dsimp only [chunk]; omega
      have hChunkLe : offC + chunk ≤ cin := by dsimp only [chunk]; omega
      have hWPos : 0 < 32 * m * d := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hm) hd
      obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ :=
        evalSlice_ax1_4d_ext hc (by decide : 0 < 1) hWPos hChunkPos hChunkLe x hXSh
      have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_csl_{offC}")
        (inVid := inVid) (outVid := nextVid) hXEnv hEvSl hSlSh
      let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
      have hSmallSim := emitDeinterleaveBlock32SmallC_sim (baseName := s!"{baseName}_cf_{offC}")
        hChunkPos hm hd (Nat.lt_succ_self _) hSlSh (Env.set_eq envCur nextVid _)
      cases hS : emitDeinterleaveBlock32SmallC s!"{baseName}_cf_{offC}" nextVid chunk m d (nextVid + 1) with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk dVid dNds =>
          rw [hS] at hSmallSim
          obtain ⟨yC, env1, hNv1, hLe1, hNoLut1, hEv1, hYCEnv, hYCSh, hYCAt, hPres1, hHi1⟩ := hSmallSim
          have hDVidN : nextVid + 1 ≤ (dVid : Nat) := hLe1
          have hNv1N : nv1 = (dVid : Nat) + 1 := hNv1
          have hXEnv1 : env1 inVid = some (liftFp16Tensor x) := by
            rw [hPres1 inVid (by omega), Env.set_ne _ _ _ inVid (Nat.ne_of_lt hVidLt)]
            exact hXEnv
          specialize ih (offC + chunk) hChunkLe (by omega) (by omega : inVid < nv1) hXEnv1
          cases hRec : emitDeinterleaveBlock32ChunkC baseName inVid cin m d f (offC + chunk) nv1 with
          | mk nv2 pair2 =>
            cases pair2 with
            | mk vidsRest ndsRest =>
              rw [hRec] at ih
              obtain ⟨envOut, tsRest, hLe2, hVidsB, hNoLutR, hEvR, hLuR, hShR, hSumR, hAtR, hPresR, hHiR⟩ := ih
              have hSumTotal : (yC :: tsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cin - offC := by
                simp only [List.foldl_cons, Nat.zero_add, hYCSh]
                rw [show ([1, chunk, d, 32 * m] : List Nat).getD 1 0 = chunk from rfl]
                rw [foldl_add_init_ext (fun t => t.shape.getD 1 0) tsRest chunk, hSumR]; omega
              refine ⟨envOut, yC :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, hSumTotal, ?_, ?_, ?_⟩
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hMem
                · exact ⟨by omega, Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hLe2⟩
                · have hB := hVidsB v hMem
                  exact ⟨Nat.le_trans (show nextVid ≤ nv1 by omega) hB.1, hB.2⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons] at hnd
                rcases hnd with (rfl | h1) | h2
                · intro h; cases h
                · exact hNoLut1 nd h1 a
                · exact hNoLutR nd h2 a
              · rw [evalNodes_append]; dsimp only [evalNodes]; rw [hSlNd]
                simp only [Option.bind_some, hEv1]
                exact hEvR
              · simp only [lookupAll, List.map_cons]
                have hSelf : envOut dVid = some (liftFp16Tensor yC) :=
                  (hPresR dVid (by omega)).trans hYCEnv
                rw [hSelf, hLuR]
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | hMem
                · exact ⟨chunk, hChunkPos, hYCSh⟩
                · exact hShR t hMem
              · intro ciOff hCiOff t loc hCL r ji hR hJi h1 h2
                unfold concatLookup at hCL
                dsimp only at hCL
                rw [hYCSh, show ([1, chunk, d, 32 * m] : List Nat).getD 1 0 = chunk from rfl] at hCL
                by_cases hLt : ciOff < chunk
                · simp only [hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCL
                  rcases hCL with ⟨rfl, rfl⟩
                  have h1' : flatIndex [1, chunk, d, 32 * m] [0, ciOff, r, ji] < shapeProd yC.shape := by
                    rw [← hYCSh]; exact h1
                  have hWLt : ji * d + r < 32 * m * d := by
                    have h1' : (ji + 1) * d ≤ (32 * m) * d := Nat.mul_le_mul_right d (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at h1'; omega
                  have hSlLt : flatIndex [1, chunk, 1, 32 * m * d] [0, ciOff, 0, ji * d + r] < shapeProd tSl.shape := by
                    rw [hSlSh]; exact flatIndex_4d_lt hLt (by decide) hWLt
                  have hFin1 : (⟨flatIndex yC.shape [0, ciOff, r, ji], h1⟩ : Fin (shapeProd yC.shape)) =
                      ⟨flatIndex [1, chunk, d, 32 * m] [0, ciOff, r, ji], h1'⟩ := by
                    apply Fin.ext; simp [hYCSh]
                  rw [hFin1, hYCAt ciOff r ji hLt hR hJi h1' hSlLt,
                    hSlAt ciOff 0 (ji * d + r) hLt (by decide) hWLt hSlLt h2]
                · simp only [hLt, ↓reduceIte] at hCL
                  have hSumEq : offC + chunk + (ciOff - chunk) = offC + ciOff := by omega
                  have h2' : flatIndex [1, cin, 1, 32 * m * d] [0, offC + chunk + (ciOff - chunk), 0, ji * d + r] < shapeProd x.shape :=
                    hSumEq.symm ▸ h2
                  have hEq := hAtR (ciOff - chunk) (by omega) t loc hCL r ji hR hJi h1 h2'
                  have hFin2 : (⟨flatIndex [1, cin, 1, 32 * m * d] [0, offC + chunk + (ciOff - chunk), 0, ji * d + r], h2'⟩ :
                      Fin (shapeProd x.shape)) =
                      ⟨flatIndex [1, cin, 1, 32 * m * d] [0, offC + ciOff, 0, ji * d + r], h2⟩ := by
                    apply Fin.ext; simp [hSumEq]
                  rw [hFin2] at hEq
                  exact hEq
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                rw [hPresR v (by omega), hPres1 v (by omega)]
                exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)
              · intro v hv
                have hvN : nv2 ≤ (v : Nat) := hv
                rw [hHiR v hv, hHi1 v (by omega)]
                exact Env.set_ne _ _ _ v (by omega)

private theorem emitDeinterleaveBlock32_sim
    {baseName : String} {inVid cin m d nextVid : Nat}
    (hc : 0 < cin) (hm : 0 < m) (hd : 0 < d)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, 32 * m * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitDeinterleaveBlock32 baseName inVid cin m d nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, cin, d, 32 * m] ∧
      (∀ (ci r ji : Nat), ci < cin → r < d → ji < 32 * m →
        ∀ (h1 : flatIndex [1, cin, d, 32 * m] [0, ci, r, ji] < shapeProd y.shape)
          (h2 : flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r] < shapeProd x.shape),
          y.data ⟨flatIndex [1, cin, d, 32 * m] [0, ci, r, ji], h1⟩ =
            x.data ⟨flatIndex [1, cin, 1, 32 * m * d] [0, ci, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitDeinterleaveBlock32]
  by_cases hSmall : cin ≤ 512
  · simp only [hSmall, ↓reduceIte]
    exact emitDeinterleaveBlock32SmallC_sim hc hm hd hVidLt hXSh hXEnv
  · simp only [hSmall, ↓reduceIte]
    have hSim := emitDeinterleaveBlock32ChunkC_sim (baseName := baseName)
      hc hm hd cin 0 (Nat.zero_le cin) (Nat.le_refl _) hVidLt hXSh hXEnv
    cases hC : emitDeinterleaveBlock32ChunkC baseName inVid cin m d cin 0 nextVid with
    | mk nv1 pair1 =>
      cases pair1 with
      | mk vids chunkNds =>
        rw [hC] at hSim
        obtain ⟨env1, ts, hLe1, _, hNoLut1, hEv1, hLu1, hSh1, hSum1, hAt1, hPres1, hHi1⟩ := hSim
        have hSumC : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cin := by simpa using hSum1
        have hTsPos : ts ≠ [] := by intro hE; rw [hE] at hSumC; simp at hSumC; omega
        have h32mPos : 0 < 32 * m := Nat.mul_pos (by decide : 0 < 32) hm
        obtain ⟨y, hEvCat, hYSh, hYAt⟩ := evalConcat_ax1_4d_ext hc hd h32mPos ts hTsPos hSumC hSh1
        have hCatNd := evalNode_concat_step_ext (nodeName := baseName) (ax := 1)
          (inVids := vids) (outVid := nv1) (outSh := [1, cin, d, 32 * m]) hLu1 hEvCat hYSh
        let envOut := Env.set env1 nv1 (liftFp16Tensor y)
        refine ⟨y, envOut, trivial, hLe1, ?_, ?_, Env.set_eq env1 nv1 _, hYSh, ?_, ?_, ?_⟩
        · intro nd hnd a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
          rcases hnd with h1 | rfl
          · exact hNoLut1 nd h1 a
          · intro h; cases h
        · rw [evalNodes_append, hEv1]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hCatNd]
        · intro ci r ji hCi hR hJi h1 h2
          obtain ⟨t, loc, hCL⟩ := concatLookup_exists_of_lt_sum (ax := 1) (ts := ts) (coord := ci) (by omega)
          obtain ⟨htMem, hLocLt⟩ := concatLookup_mem_and_lt hCL
          obtain ⟨c0, _, hTSh⟩ := hSh1 t htMem
          have hLocLtC0 : loc < c0 := by rw [hTSh] at hLocLt; simpa using hLocLt
          have hFlatT : flatIndex t.shape [0, loc, r, ji] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt hLocLtC0 hR hJi
          have hCatEq := hYAt ci r ji hCi hR hJi t loc hCL h1 hFlatT
          have h2' : flatIndex [1, cin, 1, 32 * m * d] [0, 0 + ci, 0, ji * d + r] < shapeProd x.shape := by
            simpa using h2
          simpa using hCatEq.trans (hAt1 ci (by omega) t loc hCL r ji hR hJi hFlatT h2')
        · intro v hv
          have hvN : (v : Nat) < nextVid := hv
          dsimp only [envOut]; rw [Env.set_ne _ _ _ v (by omega)]; exact hPres1 v hv
        · intro v hv
          have hvN : nv1 + 1 ≤ (v : Nat) := hv
          dsimp only [envOut]; rw [Env.set_ne _ _ _ v (by omega)]; exact hHi1 v (by omega)

/-- Bit-exact 0-ULP simulation of `emitDeinterleave1D` mapping `[1, cin, 1, q * d]` to
    `[1, cin, d, q]` with `out[0, ci, r, j] = in[0, ci, 0, j * d + r]`. -/
theorem emitDeinterleave1D_sim
    {baseName : String} {inVid cin q d nextVid : Nat}
    (hc : 0 < cin) (hq : 0 < q) (hd : 0 < d)
    (hVidLt : inVid < nextVid)
    {envCur : Env CoreQuantScalar} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, 1, q * d])
    (hXEnv : envCur inVid = some (liftFp16Tensor x)) :
    let (nvOut, outVid, nds) := emitDeinterleave1D baseName inVid cin q d nextVid
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nvOut = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, cin, d, q] ∧
      (∀ (ci r ji : Nat), ci < cin → r < d → ji < q →
        ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, r, ji] < shapeProd y.shape)
          (h2 : flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + r] < shapeProd x.shape),
          y.data ⟨flatIndex [1, cin, d, q] [0, ci, r, ji], h1⟩ =
            x.data ⟨flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + r], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nvOut ≤ v → envOut v = envCur v) := by
  dsimp only [emitDeinterleave1D]
  by_cases hBlk : (decide (q > 32) && q % 32 == 0) = true
  · simp only [hBlk, ↓reduceIte]
    have hQ32 : q > 32 ∧ q % 32 = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBlk; exact hBlk
    let m := q / 32
    have hmPos : 0 < m := by dsimp only [m]; omega
    have hEq32m : 32 * m = q := by dsimp only [m]; omega
    have hXSh32 : x.shape = [1, cin, 1, 32 * m * d] := by rw [hXSh, hEq32m]
    have hSim := emitDeinterleaveBlock32_sim (baseName := baseName) hc hmPos hd hVidLt hXSh32 hXEnv
    simpa only [hEq32m] using hSim
  · simp only [Bool.eq_false_iff.mpr hBlk, Bool.false_eq_true, ↓reduceIte]
    exact emitDeinterleaveGeneral_sim hc hq hd hVidLt hXSh hXEnv

end Vane.Proofs.E2E
