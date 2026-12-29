module

public import Vane.Proofs.E2E.SimCasW1D.SharedInterleave
public import Vane.Proofs.E2E.SimCasW1D.Reflect
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# C-as-W Contiguous 1D Lowering Simulation (`Vane.Proofs.E2E.SimCasW1D`)

Bit-exact (0-ULP) CoreIR simulation lemmas for C-as-W contiguous 1D lowerings:
1. `emitPhaseInterleaveCasW_sim`: C-as-W phase interleave for scalable 1D `ConvTranspose`.
2. `emitReflectWCasW_sim`: C-as-W 1D reflect padding (`H = 1`) via C-axis slices & concat.
3. `emitDilatedConv1DCasWDeint_sim` & `emitDilatedConv1DCasWReint_sim`: C-as-W dilated 1D `Conv`
   space-to-batch de-interleave (with native `win % d ≠ 0` right-zero-padding) and re-interleave.
-/

namespace Vane.Proofs.E2E
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec


-- ============================================================================
-- 3. C-as-W Dilated 1D Conv De-Interleave & Re-Interleave Simulation
-- ============================================================================

/-- Logical right-zero-padded 3D tensor `[1, cin, q * d]` extending `x : [1, cin, win]`
    with `0x0000` for indices `win ≤ ix < q * d`. -/
def padDilatedInput3D (cin win q d : Nat) (x : TensorVal UInt16) : TensorVal UInt16 := {
  shape := [1, cin, q * d]
  data := fun idx =>
    let ci := idx.val / (q * d)
    let ix := idx.val % (q * d)
    if ix < win then
      let flat := ci * win + ix
      if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
    else 0x0000
}

theorem padDilatedInput3D_shape (cin win q d : Nat) (x : TensorVal UInt16) :
    (padDilatedInput3D cin win q d x).shape = [1, cin, q * d] := by rfl

theorem padDilatedInput3D_at {cin win q d : Nat} {x : TensorVal UInt16}
    (_hXSh : x.shape = [1, cin, win]) (hqd : 0 < q * d)
    {ci ix : Nat} (_hCi : ci < cin) (hIx : ix < q * d)
    (h1 : flatIndex [1, cin, q * d] [0, ci, ix] < shapeProd (padDilatedInput3D cin win q d x).shape) :
    (padDilatedInput3D cin win q d x).data ⟨flatIndex [1, cin, q * d] [0, ci, ix], h1⟩ =
      if ix < win then
        let flat := ci * win + ix
        if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
      else 0x0000 := by
  dsimp only [padDilatedInput3D]
  have hFlatEq : flatIndex [1, cin, q * d] [0, ci, ix] = ci * (q * d) + ix := by
    simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
  have hDiv : (ci * (q * d) + ix) / (q * d) = ci := by
    rw [Nat.mul_comm, Nat.mul_add_div hqd, Nat.div_eq_of_lt hIx, Nat.add_zero]
  have hMod : (ci * (q * d) + ix) % (q * d) = ix := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hIx]
  simp only [hFlatEq, hDiv, hMod]

/-- Bit-exact 0-ULP simulation of `emitDilatedConv1DCasWDeint` (covering both `win % d = 0` and
    native `win % d ≠ 0` right-zero-padding, and both `kLe8 = true` (`[1, cin, d, q]`) and
    `kLe8 = false` (`[1, cin, q, d]`)). -/
theorem emitDilatedConv1DCasWDeint_sim
    {baseName : String} {x4Vid cin win q d nextVid : Nat} {kLe8 : Bool}
    (hc : 0 < cin) (hWin : 0 < win) (hq : 0 < q) (hd : 0 < d)
    (hWinLe : win ≤ q * d) (_hRLt : q * d - win < d)
    (hVidLt : x4Vid < nextVid)
    {envCur : Env CoreQuantScalar} {x x4 : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, win])
    (hX4Sh : x4.shape = [1, cin, 1, win])
    (hX4At : ∀ (ci ix : Nat), ci < cin → ix < win →
      ∀ (h1 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape)
        (h2 : ci * win + ix < shapeProd x.shape),
        x4.data ⟨flatIndex [1, cin, 1, win] [0, ci, 0, ix], h1⟩ = x.data ⟨ci * win + ix, h2⟩)
    (hX4Env : envCur x4Vid = some (liftFp16Tensor x4)) :
    let res := emitDilatedConv1DCasWDeint baseName x4Vid cin win q d kLe8 nextVid
    let xPad := padDilatedInput3D cin win q d x
    ∃ (xOut : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      res.1 = res.2.1 + 1 ∧
      nextVid ≤ res.2.1 ∧
      (∀ nd ∈ res.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur res.2.2 = some envOut ∧
      envOut res.2.1 = some (liftFp16Tensor xOut) ∧
      (if kLe8 then
        xOut.shape = [1, cin, d, q] ∧
        ∀ (ci ph ji : Nat), ci < cin → ph < d → ji < q →
          ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xOut.shape)
            (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xPad.shape),
            xOut.data ⟨flatIndex [1, cin, d, q] [0, ci, ph, ji], h1⟩ =
              xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩
      else
        xOut.shape = [1, cin, q, d] ∧
        ∀ (ci ji ph : Nat), ci < cin → ji < q → ph < d →
          ∀ (h1 : flatIndex [1, cin, q, d] [0, ci, ji, ph] < shapeProd xOut.shape)
            (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xPad.shape),
            xOut.data ⟨flatIndex [1, cin, q, d] [0, ci, ji, ph], h1⟩ =
              xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, res.1 ≤ v → envOut v = envCur v) := by
  have hqdPos : 0 < q * d := Nat.mul_pos hq hd
  dsimp only [emitDilatedConv1DCasWDeint]
  let xPad := padDilatedInput3D cin win q d x
  let r := q * d - win
  obtain ⟨xCw, hTr1, hXCwSh, hXCwAt⟩ := evalTranspose_0321_4d_ext hc (by decide : 0 < 1) hWin x4 hX4Sh
  cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw_in" x4Vid cin 1 win win 1 #[0, 3, 2, 1] nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk xCwVid cwInNds =>
      obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
        emitChunkedTransposeC4D_sim hE1 hc (by decide : 0 < 1) hWin (Or.inl ⟨rfl, rfl, rfl⟩)
          hVidLt hX4Env hX4Sh hTr1
      let env1 := Env.set envM1 xCwVid (liftFp16Tensor xCw)
      have hXCwLt : xCwVid < nv1 := hNv1 ▸ Nat.lt_succ_self _
      -- Step 2: optional C-axis right-zero-padding by r
      have hPadStep : ∃ (xPadCw : TensorVal UInt16) (env2 : Env CoreQuantScalar),
          let p2 := if r == 0 then (nv1, xCwVid, [])
            else emitPadAxis baseName "cw_pad" 1 xCwVid [1, 0, 1, cin] [1, r, 1, cin] [1, q * d, 1, cin]
              0 r 0x0000 nv1
          p2.2.1 < p2.1 ∧ nv1 ≤ p2.1 ∧
          (∀ nd ∈ p2.2.2, ∀ a, nd.op ≠ .lut a) ∧
          evalNodes onnxCoreQuantSem env1 p2.2.2 = some env2 ∧
          env2 p2.2.1 = some (liftFp16Tensor xPadCw) ∧
          xPadCw.shape = [1, q * d, 1, cin] ∧
          (∀ (ix ci : Nat), ix < q * d → ci < cin →
            ∀ (h1 : flatIndex [1, q * d, 1, cin] [0, ix, 0, ci] < shapeProd xPadCw.shape)
              (h2 : flatIndex [1, cin, q * d] [0, ci, ix] < shapeProd xPad.shape),
              xPadCw.data ⟨flatIndex [1, q * d, 1, cin] [0, ix, 0, ci], h1⟩ =
                xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ix], h2⟩) ∧
          (∀ v, v < nv1 → env2 v = env1 v) ∧
          (∀ v, p2.1 ≤ v → env2 v = env1 v) := by
        by_cases hr0 : (r == 0) = true
        · simp only [hr0, ↓reduceIte]
          have hWinEq : win = q * d := by
            have hrN : r = 0 := beq_iff_eq.mp hr0
            dsimp only [r] at hrN; omega
          refine ⟨xCw, env1, hXCwLt, Nat.le_refl _, (fun _ h => by cases h), rfl,
            Env.set_eq _ _ _, by rw [hXCwSh, hWinEq], ?_, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          intro ix ci hIx hCi h1 h2
          have hIxW : ix < win := by omega
          have hIdx4 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape := by
            rw [hX4Sh]; exact flatIndex_4d_lt hCi (by decide : 0 < 1) hIxW
          have hIdxX : ci * win + ix < shapeProd x.shape := by
            rw [hXSh]
            have h3 := flatIndex_3d_lt hCi hIxW
            simpa [flatIndex, shapeProd] using h3
          rw [padDilatedInput3D_at hXSh hqdPos hCi hIx h2]
          simp only [hIxW, ↓reduceIte, hIdxX, ↓reduceDIte]
          have h1' : flatIndex [1, win, 1, cin] [0, ix, 0, ci] < shapeProd xCw.shape := by
            rw [hXCwSh]; exact flatIndex_4d_lt hIxW (by decide : 0 < 1) hCi
          have hEqFin : (⟨flatIndex [1, q * d, 1, cin] [0, ix, 0, ci], h1⟩ : Fin (shapeProd xCw.shape)) =
              ⟨flatIndex [1, win, 1, cin] [0, ix, 0, ci], h1'⟩ := Fin.ext (by dsimp only; rw [hWinEq])
          rw [hEqFin, hXCwAt ix 0 ci hIxW (by decide : 0 < 1) hCi h1' hIdx4, hX4At ci ix hCi hIxW hIdx4 hIdxX]
        · simp only [Bool.eq_false_iff.mpr hr0, Bool.false_eq_true, ↓reduceIte]
          have hrPos : 0 < r := by
            have hrNe : r ≠ 0 := fun h => hr0 (beq_iff_eq.mpr h)
            omega
          have hPadEq : emitPadAxis baseName "cw_pad" 1 xCwVid [1, 0, 1, cin] [1, r, 1, cin] [1, q * d, 1, cin]
              0 r 0x0000 nv1 = (nv1 + 2, nv1 + 1, [
                { name := s!"{baseName}_{"cw_pad"}_post",
                  op := .const (.fp16 (repeatFillBytes 0x0000 (shapeProd [1, r, 1, cin]))),
                  inputs := #[],
                  outputs := #[(nv1, { shape := #[1, r, 1, cin], dtype := .fp16 })] },
                { name := s!"{baseName}_{"cw_pad"}",
                  op := .concat 1,
                  inputs := #[xCwVid, nv1],
                  outputs := #[(nv1 + 1, { shape := #[1, q * d, 1, cin], dtype := .fp16 })] }
              ]) := by
            unfold emitPadAxis
            have h0 : ¬(0 > 0) := Nat.not_lt_zero 0
            simp [hrPos, h0]
          rw [hPadEq]; dsimp only
          have hZPos : ([1, r, 1, cin] : List Nat).all (· > 0) = true := by simp [hrPos, hc]
          have hZNd := evalNode_const_zero_fp16 (nodeName := s!"{baseName}_{"cw_pad"}_post")
            (outVid := nv1) (envCur := env1) hZPos
          let zTv : TensorVal UInt16 := { shape := [1, r, 1, cin], data := fun _ => 0x0000 }
          let envZ := Env.set env1 nv1 (liftFp16Tensor zTv)
          have hXCwZ : envZ xCwVid = some (liftFp16Tensor xCw) :=
            (Env.set_ne env1 nv1 _ xCwVid (Nat.ne_of_lt hXCwLt)).trans (Env.set_eq _ _ _)
          have hLuCat : lookupAll envZ [xCwVid, nv1] = some ([xCw, zTv].map liftFp16Tensor) := by
            simp [lookupAll, hXCwZ, envZ, Env.set_eq]
          have hSumC : ([xCw, zTv] : List (TensorVal UInt16)).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = q * d := by
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hXCwSh, zTv,
              List.getD_cons_zero, List.getD_cons_succ]
            dsimp only [r]; omega
          have hShs : ∀ t ∈ ([xCw, zTv] : List (TensorVal UInt16)), ∃ ct, 0 < ct ∧ t.shape = [1, ct, 1, cin] := by
            intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact ⟨win, hWin, hXCwSh⟩
            · exact ⟨r, hrPos, rfl⟩
          obtain ⟨xPadCw, hEvCat, hPadCwSh, hPadCwAt⟩ :=
            evalConcat_ax1_4d_ext (c := q * d) (h := 1) (w := cin) hqdPos (by decide : 0 < 1) hc
              [xCw, zTv] (by simp) hSumC hShs
          have hCatNd := evalNode_concat_step_ext (nodeName := s!"{baseName}_{"cw_pad"}") (ax := 1)
            (inVids := [xCwVid, nv1]) (outVid := nv1 + 1) (ts := [xCw, zTv]) (y := xPadCw)
            hLuCat hEvCat hPadCwSh
          let env2 := Env.set envZ (nv1 + 1) (liftFp16Tensor xPadCw)
          refine ⟨xPadCw, env2, Nat.lt_succ_self _, by omega, ?_, ?_, Env.set_eq _ _ _, hPadCwSh, ?_, ?_, ?_⟩
          · intro nd hnd a
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
            rcases hnd with rfl | rfl <;> (intro h; cases h)
          · dsimp only [evalNodes]; rw [hZNd]; dsimp only; rw [hCatNd]
          · intro ix ci hIx hCi h1 h2
            rw [padDilatedInput3D_at hXSh hqdPos hCi hIx h2]
            by_cases hIxW : ix < win
            · have hLk : concatLookup 1 [xCw, zTv] ix = some (xCw, ix) := by
                unfold concatLookup; rw [hXCwSh]
                simp only [List.getD_cons_zero, List.getD_cons_succ, hIxW, ↓reduceIte]
              have hIdxCw : flatIndex xCw.shape [0, ix, 0, ci] < shapeProd xCw.shape := by
                rw [hXCwSh]; exact flatIndex_4d_lt hIxW (by decide : 0 < 1) hCi
              have hIdx4 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape := by
                rw [hX4Sh]; exact flatIndex_4d_lt hCi (by decide : 0 < 1) hIxW
              have hIdxX : ci * win + ix < shapeProd x.shape := by
                rw [hXSh]
                have h3 := flatIndex_3d_lt hCi hIxW
                simpa [flatIndex, shapeProd] using h3
              simp only [hIxW, ↓reduceIte, hIdxX, ↓reduceDIte]
              rw [hPadCwAt ix 0 ci hIx (by decide : 0 < 1) hCi xCw ix hLk h1 hIdxCw]
              have hFinCw : (⟨flatIndex xCw.shape [0, ix, 0, ci], hIdxCw⟩ : Fin (shapeProd xCw.shape)) =
                  ⟨flatIndex [1, win, 1, cin] [0, ix, 0, ci], by rw [← hXCwSh]; exact hIdxCw⟩ :=
                Fin.ext (by dsimp only; rw [hXCwSh])
              rw [hFinCw, hXCwAt ix 0 ci hIxW (by decide : 0 < 1) hCi _ hIdx4, hX4At ci ix hCi hIxW hIdx4 hIdxX]
            · have hLk : concatLookup 1 [xCw, zTv] ix = some (zTv, ix - win) := by
                unfold concatLookup; rw [hXCwSh]
                simp only [List.getD_cons_zero, List.getD_cons_succ, hIxW, ↓reduceIte]
                unfold concatLookup; dsimp only [zTv]
                simp only [List.getD_cons_zero, List.getD_cons_succ, show ix - win < r by dsimp only [r]; omega, ↓reduceIte]
              have hIdxZ : flatIndex zTv.shape [0, ix - win, 0, ci] < shapeProd zTv.shape := by
                dsimp only [zTv]; exact flatIndex_4d_lt (by dsimp only [r]; omega) (by decide : 0 < 1) hCi
              simp only [hIxW, ↓reduceIte]
              rw [hPadCwAt ix 0 ci hIx (by decide : 0 < 1) hCi zTv (ix - win) hLk h1 hIdxZ]
          · intro v hv
            dsimp only [env2, envZ]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
          · intro v hv
            dsimp only [env2, envZ]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
      cases hP2 : (if r == 0 then (nv1, xCwVid, ([] : List (IRNode CoreOp)))
        else emitPadAxis baseName "cw_pad" 1 xCwVid [1, 0, 1, cin] [1, r, 1, cin] [1, q * d, 1, cin]
          0 r 0x0000 nv1) with
      | mk nv2 pair2 =>
        cases pair2 with
        | mk xPadVid padNds =>
          rw [hP2] at hPadStep
          obtain ⟨xPadCw, env2, hPadVidLt, hNv1LeNv2, hNoLutPad, hEvPad, hEnvPad, hPadCwSh, hPadCwAt, hPresPad, hHiPad⟩ :=
            hPadStep
          -- Step 3: Reshape [1, q * d, 1, cin] → [1, q, d, cin]
          have hProdQd : shapeProd [1, q, d, cin] = shapeProd xPadCw.shape := by
            rw [hPadCwSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
          let xQd : TensorVal UInt16 := {
            shape := [1, q, d, cin]
            data := fun idx => xPadCw.data ⟨idx.val, hProdQd ▸ idx.isLt⟩
          }
          have hEvQd : evalReshape #[1, q, d, cin] xPadCw = some xQd :=
            evalReshape_exact (by simp [hq, hd, hc]) hProdQd
          have hQdNd := evalNode_reshape_step (nodeName := s!"{baseName}_cw_rqd")
            (inVid := xPadVid) (outVid := nv2) hEnvPad hEvQd rfl
          let envQd := Env.set env2 nv2 (liftFp16Tensor xQd)
          have hXQdAt : ∀ (ji ph ci : Nat), ji < q → ph < d → ci < cin →
              ∀ (h1 : flatIndex [1, q, d, cin] [0, ji, ph, ci] < shapeProd xQd.shape)
                (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xPad.shape),
                xQd.data ⟨flatIndex [1, q, d, cin] [0, ji, ph, ci], h1⟩ =
                  xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩ := by
            intro ji ph ci hJi hPh hCi h1 h2
            have hIxLt : ji * d + ph < q * d := by
              have : ji * d + ph < (ji + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
              exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right d (by omega))
            have hIdxP : flatIndex [1, q * d, 1, cin] [0, ji * d + ph, 0, ci] < shapeProd xPadCw.shape := by
              rw [hPadCwSh]; exact flatIndex_4d_lt hIxLt (by decide : 0 < 1) hCi
            have hFlatEq : flatIndex [1, q, d, cin] [0, ji, ph, ci] =
                flatIndex [1, q * d, 1, cin] [0, ji * d + ph, 0, ci] := by
              simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
              rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
            dsimp only [xQd]
            have hFin : (⟨flatIndex [1, q, d, cin] [0, ji, ph, ci], hProdQd ▸ h1⟩ : Fin (shapeProd xPadCw.shape)) =
                ⟨flatIndex [1, q * d, 1, cin] [0, ji * d + ph, 0, ci], hIdxP⟩ := Fin.ext hFlatEq
            rw [hFin]
            exact hPadCwAt (ji * d + ph) ci hIxLt hCi hIdxP h2
          -- Step 4: branch on kLe8
          cases kLe8 with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨xDq, hTrP, hXDqSh, hXDqAt⟩ := evalTranspose_0213_4d_ext hq hd hc xQd rfl
            have hTrPNd := evalNode_transpose_step (nodeName := s!"{baseName}_cw_trp")
              (inVid := nv2) (outVid := nv2 + 1) (Env.set_eq env2 nv2 _) hTrP hXDqSh
            let envDq := Env.set envQd (nv2 + 1) (liftFp16Tensor xDq)
            obtain ⟨xDeint, hTrH, hXDeintSh, hXDeintAt⟩ := evalTranspose_0312_4d_ext hd hq hc xDq hXDqSh
            cases hE3 : emitChunkedTransposeH312 s!"{baseName}_cw_deint" (nv2 + 1) d q cin (nv2 + 2) with
            | mk nv3 pair3 =>
              cases pair3 with
              | mk xDeintVid deintNds =>
                dsimp only
                obtain ⟨envM3, hNv3, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
                  emitChunkedTransposeH312_sim hE3 hd hq hc (Nat.lt_succ_self _)
                    (Env.set_eq envQd (nv2 + 1) _) hXDqSh hTrH
                let envOut := Env.set envM3 xDeintVid (liftFp16Tensor xDeint)
                refine ⟨xDeint, envOut, hNv3, by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hXDeintSh, ?_⟩, ?_, ?_⟩
                · intro nd hnd a
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
                  rcases hnd with ((hm | hm) | (rfl | rfl)) | hm
                  · exact hNoLut1 nd hm a
                  · exact hNoLutPad nd hm a
                  · intro h; cases h
                  · intro h; cases h
                  · exact hNoLut3 nd hm a
                · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
                  simp only [Option.bind_some]; rw [hEvPad]; simp only [Option.bind_some]
                  dsimp only [evalNodes]; rw [hQdNd]; dsimp only
                  rw [hTrPNd]; exact hEv3
                · intro ci ph ji hCi hPh hJi h1 h2
                  have hIdxDq : flatIndex [1, d, q, cin] [0, ph, ji, ci] < shapeProd xDq.shape := by
                    rw [hXDqSh]; exact flatIndex_4d_lt hPh hJi hCi
                  have hIdxQd : flatIndex [1, q, d, cin] [0, ji, ph, ci] < shapeProd xQd.shape :=
                    flatIndex_4d_lt hJi hPh hCi
                  rw [hXDeintAt ci ph ji hCi hPh hJi h1 hIdxDq,
                    hXDqAt ph ji ci hPh hJi hCi hIdxDq hIdxQd,
                    hXQdAt ji ph ci hJi hPh hCi hIdxQd h2]
                · intro v hv
                  have hvN : (v : Nat) < nextVid := hv
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres3 v (by omega)]
                  dsimp only [envDq, envQd]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                    Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                    hPresPad v (by omega)]
                  dsimp only [env1]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
                  exact hPres1 v hvN
                · intro v hv
                  have hvN : nv3 ≤ (v : Nat) := hv
                  have hOutLtV : xDeintVid < v := Nat.lt_of_lt_of_le (hNv3 ▸ Nat.lt_succ_self _) hvN
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLtV), hHi3 v (Nat.le_of_lt hOutLtV)]
                  dsimp only [envDq, envQd]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                    Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
                    hHiPad v (by omega)]
                  dsimp only [env1]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
                  exact hHi1 v (by omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨xDeint, hTrH, hXDeintSh, hXDeintAt⟩ := evalTranspose_0312_4d_ext hq hd hc xQd rfl
            cases hE3 : emitChunkedTransposeH312 s!"{baseName}_cw_deint" nv2 q d cin (nv2 + 1) with
            | mk nv3 pair3 =>
              cases pair3 with
              | mk xDeintVid deintNds =>
                dsimp only
                obtain ⟨envM3, hNv3, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
                  emitChunkedTransposeH312_sim hE3 hq hd hc (Nat.lt_succ_self _)
                    (Env.set_eq env2 nv2 _) rfl hTrH
                let envOut := Env.set envM3 xDeintVid (liftFp16Tensor xDeint)
                refine ⟨xDeint, envOut, hNv3, by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hXDeintSh, ?_⟩, ?_, ?_⟩
                · intro nd hnd a
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
                  rcases hnd with ((hm | hm) | rfl) | hm
                  · exact hNoLut1 nd hm a
                  · exact hNoLutPad nd hm a
                  · intro h; cases h
                  · exact hNoLut3 nd hm a
                · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
                  simp only [Option.bind_some]; rw [hEvPad]; simp only [Option.bind_some]
                  dsimp only [evalNodes]; rw [hQdNd]; simp only [Option.bind_some]; exact hEv3
                · intro ci ji ph hCi hJi hPh h1 h2
                  have hIdxQd : flatIndex [1, q, d, cin] [0, ji, ph, ci] < shapeProd xQd.shape :=
                    flatIndex_4d_lt hJi hPh hCi
                  rw [hXDeintAt ci ji ph hCi hJi hPh h1 hIdxQd,
                    hXQdAt ji ph ci hJi hPh hCi hIdxQd h2]
                · intro v hv
                  have hvN : (v : Nat) < nextVid := hv
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPres3 v (by omega)]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresPad v (by omega)]
                  dsimp only [env1]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
                  exact hPres1 v hvN
                · intro v hv
                  have hvN : nv3 ≤ (v : Nat) := hv
                  have hOutLtV : xDeintVid < v := Nat.lt_of_lt_of_le (hNv3 ▸ Nat.lt_succ_self _) hvN
                  dsimp only [envOut]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLtV), hHi3 v (Nat.le_of_lt hOutLtV)]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiPad v (by omega)]
                  dsimp only [env1]
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
                  exact hHi1 v (by omega)

/-- Bit-exact 0-ULP simulation of `emitDilatedConv1DCasWReint`:
    re-interleaves `[1, cout, d, qOut]` (`kLe8 = true`) or `[1, cout, qOut, d]` (`kLe8 = false`)
    back to `[1, cout, wout]`, matching prefix `ox < wout` of `ySpecPad : [1, cout, qOut * d]`. -/
theorem emitDilatedConv1DCasWReint_sim
    {baseName : String} {cVid cout qOut d wout nextVid : Nat} {kLe8 : Bool}
    (hCout : 0 < cout) (hqOut : 0 < qOut) (hd : 0 < d)
    (hWoutPos : 0 < wout) (hWoutLe : wout ≤ qOut * d)
    (hVidLt : cVid < nextVid)
    {envCur : Env CoreQuantScalar} {cVal y4Tr ySpecPad ySpec : TensorVal UInt16}
    (hEnv : envCur cVid = some (liftFp16Tensor cVal))
    (hY4TrSh : y4Tr.shape = [1, cout, qOut, d])
    (hEvFull : evalReshape #[1, cout, qOut * d] y4Tr = some ySpecPad)
    (hCVal : if kLe8 then
        cVal.shape = [1, cout, d, qOut] ∧ evalTranspose #[0, 1, 3, 2] cVal = some y4Tr
      else cVal = y4Tr)
    (hYSpecSh : ySpec.shape = [1, cout, wout])
    (hYSpecTrim : ∀ (oc ox : Nat), oc < cout → ox < wout →
      ∀ (h1 : flatIndex [1, cout, wout] [0, oc, ox] < shapeProd ySpec.shape)
        (h2 : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPad.shape),
        ySpec.data ⟨flatIndex [1, cout, wout] [0, oc, ox], h1⟩ =
          ySpecPad.data ⟨flatIndex [1, cout, qOut * d] [0, oc, ox], h2⟩) :
    let res := emitDilatedConv1DCasWReint baseName cVid cout qOut d wout kLe8 nextVid
    ∃ envOut : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nextVid ≤ res.2.1 ∧
      (∀ nd ∈ res.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur res.2.2 = some envOut ∧
      envOut res.2.1 = some (liftFp16Tensor ySpec) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, res.1 ≤ v → envOut v = envCur v) := by
  have hFWPos : 0 < qOut * d := Nat.mul_pos hqOut hd
  have hProdFull : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  let ySpecPadRef : TensorVal UInt16 := {
    shape := [1, cout, qOut * d]
    data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩
  }
  have hYPadEq : ySpecPad = ySpecPadRef :=
    Option.some.inj (hEvFull.symm.trans (evalReshape_exact (by simp [hCout, hFWPos]) hProdFull))
  subst hYPadEq
  dsimp only [emitDilatedConv1DCasWReint]
  -- Step 1: transpose conv output into [1, qOut, d, cout]
  have hTr1Step : ∃ (yQd : TensorVal UInt16) (env1 : Env CoreQuantScalar),
      let p1 := if kLe8 then
          emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout d qOut qOut d #[0, 3, 2, 1] nextVid
        else
          emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout qOut d qOut d #[0, 2, 3, 1] nextVid
      p1.1 = p1.2.1 + 1 ∧ nextVid ≤ p1.2.1 ∧
      (∀ nd ∈ p1.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur p1.2.2 = some env1 ∧
      env1 p1.2.1 = some (liftFp16Tensor yQd) ∧
      yQd.shape = [1, qOut, d, cout] ∧
      (∀ (ji ph oc : Nat), ji < qOut → ph < d → oc < cout →
        ∀ (h1 : flatIndex [1, qOut, d, cout] [0, ji, ph, oc] < shapeProd yQd.shape)
          (h2 : flatIndex [1, cout, qOut, d] [0, oc, ji, ph] < shapeProd y4Tr.shape),
          yQd.data ⟨flatIndex [1, qOut, d, cout] [0, ji, ph, oc], h1⟩ =
            y4Tr.data ⟨flatIndex [1, cout, qOut, d] [0, oc, ji, ph], h2⟩) ∧
      (∀ v, v < nextVid → env1 v = envCur v) ∧
      (∀ v, p1.1 ≤ v → env1 v = envCur v) := by
    cases kLe8 with
    | true =>
      simp only [↓reduceIte] at hCVal ⊢
      obtain ⟨hCSh, hEvTr⟩ := hCVal
      obtain ⟨y4TrRef, hEvTrRef, _, hY4TrAt⟩ := evalTranspose_0132_4d_ext hCout hd hqOut cVal hCSh
      have hTrEq : y4Tr = y4TrRef := Option.some.inj (hEvTr.symm.trans hEvTrRef); subst hTrEq
      obtain ⟨yQd, hTr1, hYQdSh, hYQdAt⟩ := evalTranspose_0321_4d_ext hCout hd hqOut cVal hCSh
      cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout d qOut qOut d #[0, 3, 2, 1] nextVid with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk yQdVid yTrNds =>
          obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
            emitChunkedTransposeC4D_sim hE1 hCout hd hqOut (Or.inl ⟨rfl, rfl, rfl⟩) hVidLt hEnv hCSh hTr1
          let env1 := Env.set envM1 yQdVid (liftFp16Tensor yQd)
          refine ⟨yQd, env1, hNv1, hLe1, hNoLut1, hEv1, Env.set_eq _ _ _, hYQdSh, ?_, ?_, ?_⟩
          · intro ji ph oc hJi hPh hOc h1 h2
            have hIdxC : flatIndex [1, cout, d, qOut] [0, oc, ph, ji] < shapeProd cVal.shape := by
              rw [hCSh]; exact flatIndex_4d_lt hOc hPh hJi
            rw [hYQdAt ji ph oc hJi hPh hOc h1 hIdxC, hY4TrAt oc ji ph hOc hJi hPh h2 hIdxC]
          · intro v hv
            dsimp only [env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
            exact hPres1 v hv
          · intro v hv
            have hLtV : yQdVid < v := Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hv
            dsimp only [env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hLtV)]
            exact hHi1 v (Nat.le_of_lt hLtV)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCVal ⊢
      have hCSh : cVal.shape = [1, cout, qOut, d] := hCVal ▸ hY4TrSh
      obtain ⟨yQd, hTr1, hYQdSh, hYQdAt⟩ := evalTranspose_0231_4d_ext hCout hqOut hd cVal hCSh
      cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout qOut d qOut d #[0, 2, 3, 1] nextVid with
      | mk nv1 pair1 =>
        cases pair1 with
        | mk yQdVid yTrNds =>
          obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
            emitChunkedTransposeC4D_sim hE1 hCout hqOut hd (Or.inr ⟨rfl, rfl, rfl⟩) hVidLt hEnv hCSh hTr1
          let env1 := Env.set envM1 yQdVid (liftFp16Tensor yQd)
          refine ⟨yQd, env1, hNv1, hLe1, hNoLut1, hEv1, Env.set_eq _ _ _, hYQdSh, ?_, ?_, ?_⟩
          · intro ji ph oc hJi hPh hOc h1 h2
            have h2' : flatIndex [1, cout, qOut, d] [0, oc, ji, ph] < shapeProd cVal.shape := hCVal ▸ h2
            rw [hYQdAt ji ph oc hJi hPh hOc h1 h2']; subst hCVal; rfl
          · intro v hv
            dsimp only [env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
            exact hPres1 v hv
          · intro v hv
            have hLtV : yQdVid < v := Nat.lt_of_lt_of_le (hNv1 ▸ Nat.lt_succ_self _) hv
            dsimp only [env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hLtV)]
            exact hHi1 v (Nat.le_of_lt hLtV)
  cases hP1 : (if kLe8 then
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout d qOut qOut d #[0, 3, 2, 1] nextVid
    else
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout qOut d qOut d #[0, 2, 3, 1] nextVid) with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk yQdVid yTrNds =>
      rw [hP1] at hTr1Step
      obtain ⟨yQd, env1, hNv1, hLe1, hNoLut1, hEv1, hEnv1, hYQdSh, hYQdAt, hPres1, hHi1⟩ := hTr1Step
      -- Step 2: Reshape [1, qOut, d, cout] → [1, qOut * d, 1, cout]
      have hProdF : shapeProd [1, qOut * d, 1, cout] = shapeProd yQd.shape := by
        rw [hYQdSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let yFlat : TensorVal UInt16 := {
        shape := [1, qOut * d, 1, cout]
        data := fun idx => yQd.data ⟨idx.val, hProdF ▸ idx.isLt⟩
      }
      have hEvF : evalReshape #[1, qOut * d, 1, cout] yQd = some yFlat :=
        evalReshape_exact (by simp [hFWPos, hCout]) hProdF
      have hRFNd := evalNode_reshape_step (nodeName := s!"{baseName}_cw_rf")
        (inVid := yQdVid) (outVid := nv1) hEnv1 hEvF rfl
      let envF := Env.set env1 nv1 (liftFp16Tensor yFlat)
      have hYFlatAt : ∀ (ox oc : Nat), ox < qOut * d → oc < cout →
          ∀ (h1 : flatIndex [1, qOut * d, 1, cout] [0, ox, 0, oc] < shapeProd yFlat.shape)
            (h2 : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPadRef.shape),
            yFlat.data ⟨flatIndex [1, qOut * d, 1, cout] [0, ox, 0, oc], h1⟩ =
              ySpecPadRef.data ⟨flatIndex [1, cout, qOut * d] [0, oc, ox], h2⟩ := by
        intro ox oc hOx hOc h1 h2
        have hJi : ox / d < qOut := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hPh : ox % d < d := Nat.mod_lt ox hd
        have hIdxQd : flatIndex [1, qOut, d, cout] [0, ox / d, ox % d, oc] < shapeProd yQd.shape := by
          rw [hYQdSh]; exact flatIndex_4d_lt hJi hPh hOc
        have hIdxTr : flatIndex [1, cout, qOut, d] [0, oc, ox / d, ox % d] < shapeProd y4Tr.shape := by
          rw [hY4TrSh]; exact flatIndex_4d_lt hOc hJi hPh
        have hFEq : flatIndex [1, qOut * d, 1, cout] [0, ox, 0, oc] =
            flatIndex [1, qOut, d, cout] [0, ox / d, ox % d, oc] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ox / d * d + ox % d = ox := by
            have := Nat.div_add_mod ox d; rw [Nat.mul_comm] at this; exact this
          rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hDM]
        have hTrEq : flatIndex [1, cout, qOut, d] [0, oc, ox / d, ox % d] =
            flatIndex [1, cout, qOut * d] [0, oc, ox] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
          have hDM := Nat.div_add_mod ox d
          rw [Nat.mul_comm] at hDM; omega
        dsimp only [yFlat, ySpecPadRef]
        have hFin1 : (⟨flatIndex [1, qOut * d, 1, cout] [0, ox, 0, oc], hProdF ▸ h1⟩ : Fin (shapeProd yQd.shape)) =
            ⟨flatIndex [1, qOut, d, cout] [0, ox / d, ox % d, oc], hIdxQd⟩ := Fin.ext hFEq
        have hFin2 : (⟨flatIndex [1, cout, qOut * d] [0, oc, ox], hProdFull ▸ h2⟩ : Fin (shapeProd y4Tr.shape)) =
            ⟨flatIndex [1, cout, qOut, d] [0, oc, ox / d, ox % d], hIdxTr⟩ := Fin.ext hTrEq.symm
        rw [hFin1, hFin2]
        exact hYQdAt (ox / d) (ox % d) oc hJi hPh hOc hIdxQd hIdxTr
      -- Step 3: optional C-slice [0, wout)
      have hTrimStep : ∃ (yTrim : TensorVal UInt16) (env2 : Env CoreQuantScalar),
          let p2 := if qOut * d == wout then (nv1 + 1, nv1, [])
            else (nv1 + 2, nv1 + 1, [{
              name := s!"{baseName}_cw_sl"
              op := .slice #[0, 0, 0, 0] #[1, wout, 1, cout] #[1, 1, 1, 1]
              inputs := #[nv1]
              outputs := #[(nv1 + 1, { shape := #[1, wout, 1, cout], dtype := .fp16 })]
            }])
          p2.2.1 < p2.1 ∧ nv1 ≤ p2.2.1 ∧ nv1 + 1 ≤ p2.1 ∧
          (∀ nd ∈ p2.2.2, ∀ a, nd.op ≠ .lut a) ∧
          evalNodes onnxCoreQuantSem envF p2.2.2 = some env2 ∧
          env2 p2.2.1 = some (liftFp16Tensor yTrim) ∧
          yTrim.shape = [1, wout, 1, cout] ∧
          (∀ (ox oc : Nat), ox < wout → oc < cout →
            ∀ (h1 : flatIndex [1, wout, 1, cout] [0, ox, 0, oc] < shapeProd yTrim.shape)
              (h2 : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPadRef.shape),
              yTrim.data ⟨flatIndex [1, wout, 1, cout] [0, ox, 0, oc], h1⟩ =
                ySpecPadRef.data ⟨flatIndex [1, cout, qOut * d] [0, oc, ox], h2⟩) ∧
          (∀ v, v < nv1 + 1 → env2 v = envF v) ∧
          (∀ v, p2.1 ≤ v → env2 v = envF v) := by
        by_cases hEqW : (qOut * d == wout) = true
        · simp only [hEqW, ↓reduceIte]
          have hEqN : qOut * d = wout := beq_iff_eq.mp hEqW
          refine ⟨yFlat, envF, Nat.lt_succ_self _, Nat.le_refl _, Nat.le_refl _, (fun _ h => by cases h), rfl,
            Env.set_eq _ _ _, by dsimp only [yFlat]; rw [hEqN], ?_, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          intro ox oc hOx hOc h1 h2
          subst hEqN
          exact hYFlatAt ox oc hOx hOc h1 h2
        · simp only [Bool.eq_false_iff.mpr hEqW, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ySl, hEvSl, hSlSh, hSlAt⟩ := evalSlice_c_prefix_4d hFWPos hCout hWoutPos hWoutLe yFlat rfl
          have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_cw_sl")
            (inVid := nv1) (outVid := nv1 + 1) (Env.set_eq env1 nv1 _) hEvSl hSlSh
          let env2 := Env.set envF (nv1 + 1) (liftFp16Tensor ySl)
          refine ⟨ySl, env2, Nat.lt_succ_self _, Nat.le_succ _, by omega,
            (fun nd hnd a => by simp at hnd; subst hnd; intro h; cases h),
            by dsimp only [evalNodes]; rw [hSlNd], Env.set_eq _ _ _, hSlSh, ?_, ?_, ?_⟩
          · intro ox oc hOx hOc h1 h2
            have hOxFW : ox < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLe
            have hIdxF : flatIndex [1, qOut * d, 1, cout] [0, ox, 0, oc] < shapeProd yFlat.shape :=
              flatIndex_4d_lt hOxFW (by decide : 0 < 1) hOc
            rw [hSlAt ox oc hOx hOc h1 hIdxF]
            exact hYFlatAt ox oc hOxFW hOc hIdxF h2
          · intro v hv; exact Env.set_ne _ _ _ v (Nat.ne_of_lt hv)
          · intro v hv; exact Env.set_ne _ _ _ v (by omega)
      cases hP2 : (if qOut * d == wout then (nv1 + 1, nv1, ([] : List (IRNode CoreOp)))
        else (nv1 + 2, nv1 + 1, [{
          name := s!"{baseName}_cw_sl"
          op := .slice #[0, 0, 0, 0] #[1, wout, 1, cout] #[1, 1, 1, 1]
          inputs := #[nv1]
          outputs := #[(nv1 + 1, { shape := #[1, wout, 1, cout], dtype := .fp16 })]
        }])) with
      | mk nv2 pair2 =>
        cases pair2 with
        | mk yTrimVid trimNds =>
          rw [hP2] at hTrimStep
          obtain ⟨yTrim, env2, hTrimLt, hNv1LeTrim, hNv1SuccLeNv2, hNoLutTrim, hEvTrim, hEnvTrim, hTrimSh, hTrimAt, hPresTrim, hHiTrim⟩ :=
            hTrimStep
          obtain ⟨y4Out, hTr2, hY4OutSh, hY4OutAt⟩ :=
            evalTranspose_0321_4d_ext hWoutPos (by decide : 0 < 1) hCout yTrim hTrimSh
          cases hE2 : emitChunkedTransposeC4D s!"{baseName}_cw_out" yTrimVid wout 1 cout cout 1 #[0, 3, 2, 1] nv2 with
          | mk nv3 pair3 =>
            cases pair3 with
            | mk y4OutVid cwOutNds =>
              dsimp only
              obtain ⟨envM3, hNv3, hLe3, hNoLut2, hEv2, hPres2, hHi2⟩ :=
                emitChunkedTransposeC4D_sim hE2 hWoutPos (by decide : 0 < 1) hCout (Or.inl ⟨rfl, rfl, rfl⟩)
                  hTrimLt hEnvTrim hTrimSh hTr2
              let env3 := Env.set envM3 y4OutVid (liftFp16Tensor y4Out)
              have hProdOut : shapeProd [1, cout, wout] = shapeProd y4Out.shape := by
                rw [hY4OutSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              let y3Res : TensorVal UInt16 := {
                shape := [1, cout, wout]
                data := fun idx => y4Out.data ⟨idx.val, hProdOut ▸ idx.isLt⟩
              }
              have hEvR3 : evalReshape #[1, cout, wout] y4Out = some y3Res :=
                evalReshape_exact (by simp [hCout, hWoutPos]) hProdOut
              have hY3Eq : y3Res = ySpec := by
                apply tensorVal_eq_of_3d_ext hCout hWoutPos rfl hYSpecSh
                intro oc ox hOc hOx h1 h2
                have hOxFW : ox < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLe
                have hIdx4 : flatIndex [1, cout, 1, wout] [0, oc, 0, ox] < shapeProd y4Out.shape := by
                  rw [hY4OutSh]; exact flatIndex_4d_lt hOc (by decide : 0 < 1) hOx
                have hIdxTrim : flatIndex [1, wout, 1, cout] [0, ox, 0, oc] < shapeProd yTrim.shape := by
                  rw [hTrimSh]; exact flatIndex_4d_lt hOx (by decide : 0 < 1) hOc
                have hIdxPad : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPadRef.shape :=
                  flatIndex_3d_lt hOc hOxFW
                dsimp only [y3Res]
                have hFin : (⟨flatIndex [1, cout, wout] [0, oc, ox], hProdOut ▸ h1⟩ : Fin (shapeProd y4Out.shape)) =
                    ⟨flatIndex [1, cout, 1, wout] [0, oc, 0, ox], hIdx4⟩ :=
                  Fin.ext (flatIndex_3d_eq_4d_h1 cout wout oc ox)
                rw [hFin, hY4OutAt oc 0 ox hOc (by decide : 0 < 1) hOx hIdx4 hIdxTrim,
                  hTrimAt ox oc hOx hOc hIdxTrim hIdxPad, hYSpecTrim oc ox hOc hOx h2 hIdxPad]
              rw [hY3Eq] at hEvR3
              have hR3Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := y4OutVid) (outVid := nv3) (Env.set_eq envM3 y4OutVid _) hEvR3 hYSpecSh
              let envOut := Env.set env3 nv3 (liftFp16Tensor ySpec)
              refine ⟨envOut, rfl, by omega, ?_, ?_, Env.set_eq _ _ _, ?_, ?_⟩
              · intro nd hnd a
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
                rcases hnd with (((hm | rfl) | hm) | hm) | rfl
                · exact hNoLut1 nd hm a
                · intro h; cases h
                · exact hNoLutTrim nd hm a
                · exact hNoLut2 nd hm a
                · intro h; cases h
              · rw [evalNodes_append, evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
                simp only [Option.bind_some, evalNodes]; rw [hRFNd]; simp only [Option.bind_some]
                rw [hEvTrim]; simp only [Option.bind_some]
                rw [hEv2]; simp only [Option.bind_some]; rw [hR3Nd]
              · intro v hv
                have hvN : (v : Nat) < nextVid := hv
                dsimp only [envOut, env3]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                  Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                  hPres2 v (by omega), hPresTrim v (by omega)]
                dsimp only [envF]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
                exact hPres1 v hvN
              · intro v hv
                have hvN : nv3 + 1 ≤ (v : Nat) := hv
                have hNv3LtV : nv3 < v := Nat.lt_of_succ_le hvN
                have hY4LtV : y4OutVid < v := Nat.lt_trans (hNv3 ▸ Nat.lt_succ_self _) hNv3LtV
                have hNv2LeV : nv2 ≤ v := Nat.le_trans hLe3 (Nat.le_of_lt hY4LtV)
                have hNv1LtV : nv1 < v := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv1) hNv1SuccLeNv2) hNv2LeV
                dsimp only [envOut, env3]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNv3LtV),
                  Env.set_ne _ _ _ v (Nat.ne_of_gt hY4LtV),
                  hHi2 v (Nat.le_of_lt hY4LtV), hHiTrim v hNv2LeV]
                dsimp only [envF]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNv1LtV)]
                exact hHi1 v (Nat.le_of_lt hNv1LtV)

/-- Reading `xPad := padDilatedInput3D cin win q d x` at any signed index `ixSigned` with
    `0 ≤ ixSigned < q * d` yields the exact same FP16 word as reading `x` with bounds
    `0 ≤ ixSigned < win` (and `0x0000` outside). -/
theorem padDilatedInput3D_read_eq {cin win q d : Nat} {x : TensorVal UInt16}
    (hXSh : x.shape = [1, cin, win]) (hqd : 0 < q * d) (hWinLe : win ≤ q * d)
    (inCh : Nat) (hCh : inCh < cin) (ixSigned : Int) :
    (if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
      let flat := inCh * (q * d) + ixSigned.toNat
      if hFlat : flat < shapeProd (padDilatedInput3D cin win q d x).shape then
        (padDilatedInput3D cin win q d x).data ⟨flat, hFlat⟩
      else 0x0000
    else 0x0000) =
    (if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
      let flat := inCh * win + ixSigned.toNat
      if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
    else 0x0000) := by
  by_cases hInPad : 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int)
  · have hIxLt : ixSigned.toNat < q * d := by omega
    have hFlatEq : flatIndex [1, cin, q * d] [0, inCh, ixSigned.toNat] = inCh * (q * d) + ixSigned.toNat := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hFlatLt : inCh * (q * d) + ixSigned.toNat < shapeProd (padDilatedInput3D cin win q d x).shape := by
      rw [← hFlatEq]; exact flatIndex_3d_lt hCh hIxLt
    have hAt := padDilatedInput3D_at hXSh hqd hCh hIxLt (by rw [hFlatEq]; exact hFlatLt)
    have hFin : (⟨inCh * (q * d) + ixSigned.toNat, hFlatLt⟩ :
        Fin (shapeProd (padDilatedInput3D cin win q d x).shape)) =
        ⟨flatIndex [1, cin, q * d] [0, inCh, ixSigned.toNat], by rw [hFlatEq]; exact hFlatLt⟩ :=
      Fin.ext hFlatEq.symm
    rw [ite_eq_left hInPad, dite_eq_left hFlatLt, hFin, hAt]
    by_cases hInWin : 0 ≤ ixSigned ∧ ixSigned < (win : Int)
    · have hLtW : ixSigned.toNat < win := by omega
      rw [ite_eq_left hInWin, ite_eq_left hLtW]
    · have hNotLtW : ¬(ixSigned.toNat < win) := by omega
      rw [ite_eq_right hInWin, ite_eq_right hNotLtW]
  · have hNotWin : ¬(0 ≤ ixSigned ∧ ixSigned < (win : Int)) := by omega
    rw [ite_eq_right hInPad, ite_eq_right hNotWin]


end Vane.Proofs.E2E

