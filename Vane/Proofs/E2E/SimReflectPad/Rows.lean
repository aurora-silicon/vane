module

import all Vane.Frontend.Lower
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
import Vane.Proofs.E2E.SimExtendedHelpers.StateRel
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Reflect-Pad Row Slices (`Vane.Proofs.E2E.SimReflectPad.Rows`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

theorem emitReflectRowSlices_sim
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

end Vane.Proofs.E2E
