module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
Shared helpers and C-as-W phase interleave simulation (`Vane.Proofs.E2E.SimCasW1D.SharedInterleave`).
-/

namespace Vane.Proofs.E2E
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- ============================================================================
-- 0. Shared Helper Lemmas
-- ============================================================================

theorem evalSlice_c_prefix_4d {c w outC : Nat}
    (hc : 0 < c) (hw : 0 < w) (hOutPos : 0 < outC) (hLe : outC ≤ c)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, 0, 0, 0] #[1, outC, 1, w] #[1, 1, 1, 1] t = some y ∧
      y.shape = [1, outC, 1, w] ∧
      ∀ (ci wi : Nat), ci < outC → wi < w →
        ∀ (h1 : flatIndex [1, outC, 1, w] [0, ci, 0, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, outC, 1, w] [0, ci, 0, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h2⟩ := by
  obtain ⟨y, hEv, hYSh, hAt⟩ :=
    evalSlice_ax1_4d_ext (off := 0) (chunk := outC) hc (by decide : 0 < 1) hw hOutPos
      (by omega) t hSh
  simp only [Nat.zero_add] at hEv hAt
  refine ⟨y, hEv, hYSh, fun ci wi hCi hWi h1 h2 => ?_⟩
  exact hAt ci 0 wi hCi (by decide : 0 < 1) hWi h1 h2

theorem flatIndex_3d_eq_4d_h1 (c w ci wi : Nat) :
    flatIndex [1, c, w] [0, ci, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by
  simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]

theorem flatIndex_3d_lt {c w ci wi : Nat} (hCi : ci < c) (hWi : wi < w) :
    flatIndex [1, c, w] [0, ci, wi] < shapeProd [1, c, w] := by
  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
  have h1 : ci * w + wi < (ci + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right w (by omega))

theorem tensorVal_eq_of_3d_ext {c w : Nat} {a b : TensorVal UInt16}
    (_hc : 0 < c) (hw : 0 < w)
    (ha : a.shape = [1, c, w]) (hb : b.shape = [1, c, w])
    (hAt : ∀ (ci wi : Nat), ci < c → wi < w →
      ∀ (h1 : flatIndex [1, c, w] [0, ci, wi] < shapeProd a.shape)
        (h2 : flatIndex [1, c, w] [0, ci, wi] < shapeProd b.shape),
        a.data ⟨flatIndex [1, c, w] [0, ci, wi], h1⟩ =
          b.data ⟨flatIndex [1, c, w] [0, ci, wi], h2⟩) :
    a = b := by
  cases a with
  | mk sa da =>
    cases b with
    | mk sb db =>
      dsimp only at ha hb hAt
      subst ha; subst hb
      congr 1
      funext ⟨i, hi⟩
      have hi' : i < c * w := by simpa [shapeProd] using hi
      have hCi : i / w < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hWi : i % w < w := Nat.mod_lt i hw
      have hFlat : flatIndex [1, c, w] [0, i / w, i % w] = i := by
        simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
        have hDM := Nat.div_add_mod i w
        rw [Nat.mul_comm] at hDM; exact hDM
      have h1 : flatIndex [1, c, w] [0, i / w, i % w] < shapeProd [1, c, w] :=
        flatIndex_3d_lt hCi hWi
      have hEq := hAt (i / w) (i % w) hCi hWi h1 h1
      have hFin : (⟨flatIndex [1, c, w] [0, i / w, i % w], h1⟩ : Fin (shapeProd [1, c, w])) =
          ⟨i, hi⟩ := Fin.ext hFlat
      rw [hFin] at hEq
      exact hEq

private theorem f16BytesToWords_repeatFillBytes_zero_getD (n i : Nat) :
    (f16BytesToWords (repeatFillBytes 0x0000 n)).getD i 0x0000 = 0x0000 := by
  have hLen : (repeatFillBytes 0x0000 n).size = 2 * n := by
    unfold repeatFillBytes; simp [ByteArray.size]
  have hSz : (f16BytesToWords (repeatFillBytes 0x0000 n)).size = n := by
    unfold f16BytesToWords; simp [hLen]
  have hByte0 : ∀ k (hk : k < (repeatFillBytes 0x0000 n).size),
      (repeatFillBytes 0x0000 n)[k] = 0 := by
    intro k hk
    have hk2 : k < 2 * n := by omega
    change (Array.ofFn (n := 2 * n) fun j =>
      if (j.val % 2 == 0) = true then UInt16.toUInt8 0 else ((0 : UInt16) >>> 8).toUInt8)[k]'(by simp [hk2]) = 0
    rw [Array.getElem_ofFn]
    split <;> decide
  by_cases hi : i < n
  · unfold Array.getD
    simp only [hSz, hi, ↓reduceDIte]
    unfold f16BytesToWords
    change (Array.ofFn (n := (repeatFillBytes 0x0000 n).size / 2) fun j =>
      let lo := (repeatFillBytes 0x0000 n)[2 * j.val]'(by omega)
      let hi := (repeatFillBytes 0x0000 n)[2 * j.val + 1]'(by omega)
      lo.toUInt16 ||| (hi.toUInt16 <<< 8))[i]'(by simp [hLen]; omega) = 0x0000
    simp only [Array.getElem_ofFn]
    rw [hByte0 (2 * i) (by omega), hByte0 (2 * i + 1) (by omega)]
    decide
  · unfold Array.getD
    simp only [hSz, hi, ↓reduceDIte]

theorem evalNode_const_zero_fp16 {nodeName : String} {outVid : ValueId}
    {envCur : Env CoreQuantScalar} {sh : List Nat}
    (hPos : sh.all (· > 0) = true) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .const (.fp16 (repeatFillBytes 0x0000 (shapeProd sh)))
      inputs := #[]
      outputs := #[(outVid, { shape := sh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor {
      shape := sh
      data := fun _ => 0x0000
    })) := by
  let zTv : TensorVal UInt16 := { shape := sh, data := fun _ => 0x0000 }
  have hBytes : (repeatFillBytes 0x0000 (shapeProd sh)).size = 2 * shapeProd sh := by
    unfold repeatFillBytes; simp [ByteArray.size]
  have hPosArr : ({ shape := sh.toArray, dtype := .fp16 } : TensorType).hasPositiveDims = true := by
    unfold TensorType.hasPositiveDims; rw [← Array.all_toList]; simpa using hPos
  have hEq : ({
    shape := sh
    data := fun idx => (f16BytesToWords (repeatFillBytes 0x0000 (shapeProd sh))).getD idx.val 0x0000
  } : TensorVal UInt16) = zTv := by
    dsimp only [zTv]
    congr 1; funext idx
    exact f16BytesToWords_repeatFillBytes_zero_getD (shapeProd sh) idx.val
  exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [] outVid _ zTv rfl
    (by simp [lookupAll])
    (by
      simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
        coreFp16QuantEvalCompute, unliftFp16Tensors?, coreFp16EvalCompute,
        constPayloadToF16Words?, List.toList_toArray, hPosArr, hBytes,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Option.map_some, List.map_cons, List.map_nil]
      rw [hEq])
    (by simp [zTv])

private theorem evalSlice_prefix3D_at {c w ow : Nat}
    (hc : 0 < c) (how : 0 < ow) (hLeW : ow ≤ w)
    {x y : TensorVal UInt16} (hSh : x.shape = [1, c, w])
    (hSl : evalSlice #[0, 0, 0] #[1, c, ow] #[1, 1, 1] x = some y) :
    y.shape = [1, c, ow] ∧
    ∀ (ci wi : Nat), ci < c → wi < ow →
      ∀ (h1 : flatIndex [1, c, ow] [0, ci, wi] < shapeProd y.shape)
        (h2 : flatIndex [1, c, w] [0, ci, wi] < shapeProd x.shape),
        y.data ⟨flatIndex [1, c, ow] [0, ci, wi], h1⟩ =
          x.data ⟨flatIndex [1, c, w] [0, ci, wi], h2⟩ := by
  have hProdPos : 0 < shapeProd x.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (by omega)
  have hValid : (List.range 3).all (fun i =>
      let b := (#[0, 0, 0] : Array Nat).getD i 0
      let e := (#[1, c, ow] : Array Nat).getD i 0
      let s := (#[1, 1, 1] : Array Nat).getD i 0
      let d := x.shape.getD i 0
      s > 0 && b < e && e ≤ d) = true := by
    rw [hSh]; simp [List.range_succ, hc, how, hLeW]
  have hDim1 : ∀ n, 0 < n → sliceAxisDim 0 n 1 = n := fun n hn => by
    unfold sliceAxisDim; simp [show ¬(n ≤ 0) by omega]
  have hOutSh : (List.range 3).map (fun i =>
      sliceAxisDim ((#[0, 0, 0] : Array Nat).getD i 0) ((#[1, c, ow] : Array Nat).getD i 0)
        ((#[1, 1, 1] : Array Nat).getD i 0)) = [1, c, ow] := by
    simp [List.range_succ, hDim1 1 (by decide), hDim1 c hc, hDim1 ow how]
  have hLen : x.shape.length = 3 := by rw [hSh]; rfl
  have hV : validSliceParams x.shape #[0, 0, 0] #[1, c, ow] #[1, 1, 1] = true := by
    unfold validSliceParams; rw [hLen]
    simpa [show (#[0, 0, 0] : Array Nat).size = 3 from rfl,
      show (#[1, c, ow] : Array Nat).size = 3 from rfl,
      show (#[1, 1, 1] : Array Nat).size = 3 from rfl] using hValid
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp; omega
  unfold evalSlice at hSl
  simp only [hV, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hProdPos] at hSl
  have hYEq := Option.some.inj hSl
  subst hYEq
  have hSliceSh : sliceShape x.shape #[0, 0, 0] #[1, c, ow] #[1, 1, 1] = [1, c, ow] := by
    unfold sliceShape; rw [hLen]; exact hOutSh
  refine ⟨hSliceSh, fun ci wi hCi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten [1, c, ow] (flatIndex [1, c, ow] [0, ci, wi]) = [0, ci, wi] := by
    simp only [unflatten, shapeProd, Nat.mul_one, flatIndex, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero]
    have hBound : ci * ow + wi < c * ow := by
      have : ci * ow + wi < (ci + 1) * ow := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right ow (by omega))
    have h1' : (ci * ow + wi) / (c * ow) = 0 := Nat.div_eq_of_lt hBound
    have h2' : (ci * ow + wi) % (c * ow) = ci * ow + wi := Nat.mod_eq_of_lt hBound
    have h3' : (ci * ow + wi) / ow = ci := by
      rw [Nat.mul_comm, Nat.mul_add_div how, Nat.div_eq_of_lt hWi, Nat.add_zero]
    have h4' : (ci * ow + wi) % ow = wi := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hWi]
    simp [h1', h2', h3', h4']
  have hSrcIdx : flatIndex x.shape
      ((List.range x.shape.length).map fun a =>
        (#[0, 0, 0] : Array Nat).getD a 0 +
          (unflatten (sliceShape x.shape #[0, 0, 0] #[1, c, ow] #[1, 1, 1])
            (flatIndex [1, c, ow] [0, ci, wi])).getD a 0 *
          (#[1, 1, 1] : Array Nat).getD a 0) =
      flatIndex [1, c, w] [0, ci, wi] := by
    rw [hLen, hSliceSh, hUnf, hSh]
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hSrcIdx, h2, ↓reduceDIte]

-- ============================================================================
-- 1. C-as-W Phase Interleave Simulation (`emitPhaseInterleaveCasW_sim`)
-- ============================================================================

/-- Bit-exact 0-ULP simulation of `emitPhaseInterleaveCasW`:
    `[1, cout, sx, qConvX] → [1, cout, outW]` matches the reference
    `Transpose #[0, 1, 3, 2] → Reshape #[1, cout, qConvX * sx] → optional Slice [0..outW)`. -/
theorem emitPhaseInterleaveCasW_sim
    {baseName : String} {inVid cout sx qConvX outW nextVid : Nat}
    {envCur : Env CoreQuantScalar} {y4Ph y4Tr y3Full yOut : TensorVal UInt16}
    (hCout : 0 < cout) (hSx : 0 < sx) (hQ : 0 < qConvX)
    (hOutPos : 0 < outW) (hOutLe : outW ≤ qConvX * sx)
    (hVidLt : inVid < nextVid)
    (hEnv : envCur inVid = some (liftFp16Tensor y4Ph))
    (hPhSh : y4Ph.shape = [1, cout, sx, qConvX])
    (hEvTr : evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr)
    (hEvFull : evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full)
    (hOutSpec : (qConvX * sx = outW ∧ yOut = y3Full) ∨
      (qConvX * sx ≠ outW ∧ evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full = some yOut)) :
    let res := emitPhaseInterleaveCasW baseName inVid cout sx qConvX outW nextVid
    ∃ envOut : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nextVid ≤ res.2.1 ∧
      (∀ nd ∈ res.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur res.2.2 = some envOut ∧
      envOut res.2.1 = some (liftFp16Tensor yOut) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, res.1 ≤ v → envOut v = envCur v) := by
  have hPWPos : 0 < qConvX * sx := Nat.mul_pos hQ hSx
  obtain ⟨y4TrRef, hEvTrRef, hY4TrSh, hY4TrAt⟩ := evalTranspose_0132_4d_ext hCout hSx hQ y4Ph hPhSh
  have hY4TrEq : y4Tr = y4TrRef := Option.some.inj (hEvTr.symm.trans hEvTrRef); subst hY4TrEq
  have hProdFull : shapeProd [1, cout, qConvX * sx] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  let y3FullRef : TensorVal UInt16 := {
    shape := [1, cout, qConvX * sx]
    data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩
  }
  have hY3FullEq : y3Full = y3FullRef :=
    Option.some.inj (hEvFull.symm.trans (evalReshape_exact (by simp [hCout, hPWPos]) hProdFull))
  subst hY3FullEq
  have hYOutSh : yOut.shape = [1, cout, outW] := by
    rcases hOutSpec with ⟨hEq, rfl⟩ | ⟨_, hSl⟩
    · dsimp only [y3FullRef]; rw [hEq]
    · obtain ⟨ySlRef, hEvSlRef, hSlSh, _⟩ :=
        evalSlice_prefix3D_exists hCout hOutPos hOutLe (rfl : y3FullRef.shape = [1, cout, qConvX * sx])
      rw [Option.some.inj (hSl.symm.trans hEvSlRef)]; exact hSlSh
  have hYOutAt : ∀ (ci ow : Nat), ci < cout → ow < outW →
      ∀ (h1 : flatIndex [1, cout, outW] [0, ci, ow] < shapeProd yOut.shape)
        (h2 : flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx] < shapeProd y4Ph.shape),
        yOut.data ⟨flatIndex [1, cout, outW] [0, ci, ow], h1⟩ =
          y4Ph.data ⟨flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx], h2⟩ := by
    intro ci ow hCi hOw h1 h2
    have hOwPW : ow < qConvX * sx := Nat.lt_of_lt_of_le hOw hOutLe
    have hQIdx : ow / sx < qConvX := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRIdx : ow % sx < sx := Nat.mod_lt ow hSx
    have hIdxTr : flatIndex [1, cout, qConvX, sx] [0, ci, ow / sx, ow % sx] < shapeProd y4Tr.shape := by
      rw [hY4TrSh]; exact flatIndex_4d_lt hCi hQIdx hRIdx
    have hFlatTr : flatIndex [1, cout, qConvX, sx] [0, ci, ow / sx, ow % sx] =
        flatIndex [1, cout, qConvX * sx] [0, ci, ow] := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
      have hDM := Nat.div_add_mod ow sx
      rw [Nat.mul_comm] at hDM; omega
    have hFullVal : ∀ hF : flatIndex [1, cout, qConvX * sx] [0, ci, ow] < shapeProd y3FullRef.shape,
        y3FullRef.data ⟨flatIndex [1, cout, qConvX * sx] [0, ci, ow], hF⟩ =
          y4Ph.data ⟨flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx], h2⟩ := by
      intro hF
      dsimp only [y3FullRef]
      have hFin : (⟨flatIndex [1, cout, qConvX * sx] [0, ci, ow], hProdFull ▸ hF⟩ : Fin (shapeProd y4Tr.shape)) =
          ⟨flatIndex [1, cout, qConvX, sx] [0, ci, ow / sx, ow % sx], hIdxTr⟩ := Fin.ext hFlatTr.symm
      rw [hFin]
      exact hY4TrAt ci (ow / sx) (ow % sx) hCi hQIdx hRIdx hIdxTr h2
    rcases hOutSpec with ⟨hEq, rfl⟩ | ⟨_, hSl⟩
    · subst hEq
      exact hFullVal h1
    · have hF : flatIndex [1, cout, qConvX * sx] [0, ci, ow] < shapeProd y3FullRef.shape :=
        flatIndex_3d_lt hCi hOwPW
      have ⟨_, hSlAt⟩ := evalSlice_prefix3D_at hCout hOutPos hOutLe rfl hSl
      rw [hSlAt ci ow hCi hOw h1 hF, hFullVal hF]
  -- Now simulate `emitPhaseInterleaveCasW` step by step
  dsimp only [emitPhaseInterleaveCasW]
  obtain ⟨t1, hTr1, hT1Sh, hT1At⟩ := evalTranspose_0321_4d_ext hCout hSx hQ y4Ph hPhSh
  cases hE1 : emitChunkedTransposeC4D s!"{baseName}_cw1" inVid cout sx qConvX qConvX sx #[0, 3, 2, 1] nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk vTr1 tr1Nds =>
      obtain ⟨envM1, hNv1, hLe1, hNoLut1, hEv1, hPres1, hHi1⟩ :=
        emitChunkedTransposeC4D_sim hE1 hCout hSx hQ (Or.inl ⟨rfl, rfl, rfl⟩) hVidLt hEnv hPhSh hTr1
      let env1 := Env.set envM1 vTr1 (liftFp16Tensor t1)
      have hProdF : shapeProd [1, qConvX * sx, 1, cout] = shapeProd t1.shape := by
        rw [hT1Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      let tF : TensorVal UInt16 := {
        shape := [1, qConvX * sx, 1, cout]
        data := fun idx => t1.data ⟨idx.val, hProdF ▸ idx.isLt⟩
      }
      have hEvF : evalReshape #[1, qConvX * sx, 1, cout] t1 = some tF :=
        evalReshape_exact (by simp [hPWPos, hCout]) hProdF
      have hRFNd := evalNode_reshape_step (nodeName := s!"{baseName}_cwf")
        (inVid := vTr1) (outVid := nv1) (Env.set_eq envM1 vTr1 _) hEvF rfl
      let envF := Env.set env1 nv1 (liftFp16Tensor tF)
      have hTFAt : ∀ (ow ci : Nat), ow < qConvX * sx → ci < cout →
          ∀ (h1 : flatIndex [1, qConvX * sx, 1, cout] [0, ow, 0, ci] < shapeProd tF.shape)
            (h2 : flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx] < shapeProd y4Ph.shape),
            tF.data ⟨flatIndex [1, qConvX * sx, 1, cout] [0, ow, 0, ci], h1⟩ =
              y4Ph.data ⟨flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx], h2⟩ := by
        intro ow ci hOw hCi h1 h2
        have hQIdx : ow / sx < qConvX := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hRIdx : ow % sx < sx := Nat.mod_lt ow hSx
        have hIdx1 : flatIndex [1, qConvX, sx, cout] [0, ow / sx, ow % sx, ci] < shapeProd t1.shape := by
          rw [hT1Sh]; exact flatIndex_4d_lt hQIdx hRIdx hCi
        have hFEq : flatIndex [1, qConvX * sx, 1, cout] [0, ow, 0, ci] =
            flatIndex [1, qConvX, sx, cout] [0, ow / sx, ow % sx, ci] := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          have hDM : ow / sx * sx + ow % sx = ow := by
            have := Nat.div_add_mod ow sx; rw [Nat.mul_comm] at this; exact this
          rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hDM]
        dsimp only [tF]
        have hFin : (⟨flatIndex [1, qConvX * sx, 1, cout] [0, ow, 0, ci], hProdF ▸ h1⟩ : Fin (shapeProd t1.shape)) =
            ⟨flatIndex [1, qConvX, sx, cout] [0, ow / sx, ow % sx, ci], hIdx1⟩ := Fin.ext hFEq
        rw [hFin]
        exact hT1At (ow / sx) (ow % sx) ci hQIdx hRIdx hCi hIdx1 h2
      -- Step 3: optional C-slice [0, outW)
      have hTrimStep : ∃ (tTrim : TensorVal UInt16) (env2 : Env CoreQuantScalar),
          let p2 := if qConvX * sx == outW then (nv1 + 1, nv1, [])
            else (nv1 + 2, nv1 + 1, [{
              name := s!"{baseName}_cwsl"
              op := .slice #[0, 0, 0, 0] #[1, outW, 1, cout] #[1, 1, 1, 1]
              inputs := #[nv1]
              outputs := #[(nv1 + 1, { shape := #[1, outW, 1, cout], dtype := .fp16 })]
            }])
          p2.2.1 < p2.1 ∧ nv1 ≤ p2.2.1 ∧ nv1 + 1 ≤ p2.1 ∧
          (∀ nd ∈ p2.2.2, ∀ a, nd.op ≠ .lut a) ∧
          evalNodes onnxCoreQuantSem envF p2.2.2 = some env2 ∧
          env2 p2.2.1 = some (liftFp16Tensor tTrim) ∧
          tTrim.shape = [1, outW, 1, cout] ∧
          (∀ (ow ci : Nat), ow < outW → ci < cout →
            ∀ (h1 : flatIndex [1, outW, 1, cout] [0, ow, 0, ci] < shapeProd tTrim.shape)
              (h2 : flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx] < shapeProd y4Ph.shape),
              tTrim.data ⟨flatIndex [1, outW, 1, cout] [0, ow, 0, ci], h1⟩ =
                y4Ph.data ⟨flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx], h2⟩) ∧
          (∀ v, v < nv1 + 1 → env2 v = envF v) ∧
          (∀ v, p2.1 ≤ v → env2 v = envF v) := by
        by_cases hEqW : (qConvX * sx == outW) = true
        · simp only [hEqW, ↓reduceIte]
          have hEqN : qConvX * sx = outW := beq_iff_eq.mp hEqW
          refine ⟨tF, envF, Nat.lt_succ_self _, Nat.le_refl _, Nat.le_refl _, (fun _ h => by cases h), rfl,
            Env.set_eq _ _ _, by dsimp only [tF]; rw [hEqN], ?_, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          intro ow ci hOw hCi h1 h2
          subst hEqN
          exact hTFAt ow ci hOw hCi h1 h2
        · simp only [Bool.eq_false_iff.mpr hEqW, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨tSl, hEvSl, hSlSh, hSlAt⟩ := evalSlice_c_prefix_4d hPWPos hCout hOutPos hOutLe tF rfl
          have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_cwsl")
            (inVid := nv1) (outVid := nv1 + 1) (Env.set_eq env1 nv1 _) hEvSl hSlSh
          let env2 := Env.set envF (nv1 + 1) (liftFp16Tensor tSl)
          refine ⟨tSl, env2, Nat.lt_succ_self _, Nat.le_succ _, by omega,
            (fun nd hnd a => by simp at hnd; subst hnd; intro h; cases h),
            by dsimp only [evalNodes]; rw [hSlNd], Env.set_eq _ _ _, hSlSh, ?_, ?_, ?_⟩
          · intro ow ci hOw hCi h1 h2
            have hOwPW : ow < qConvX * sx := Nat.lt_of_lt_of_le hOw hOutLe
            have hIdxF : flatIndex [1, qConvX * sx, 1, cout] [0, ow, 0, ci] < shapeProd tF.shape :=
              flatIndex_4d_lt hOwPW (by decide : 0 < 1) hCi
            rw [hSlAt ow ci hOw hCi h1 hIdxF]
            exact hTFAt ow ci hOwPW hCi hIdxF h2
          · intro v hv; exact Env.set_ne _ _ _ v (Nat.ne_of_lt hv)
          · intro v hv; exact Env.set_ne _ _ _ v (by omega)
      cases hP2 : (if qConvX * sx == outW then (nv1 + 1, nv1, ([] : List (IRNode CoreOp)))
        else (nv1 + 2, nv1 + 1, [{
          name := s!"{baseName}_cwsl"
          op := .slice #[0, 0, 0, 0] #[1, outW, 1, cout] #[1, 1, 1, 1]
          inputs := #[nv1]
          outputs := #[(nv1 + 1, { shape := #[1, outW, 1, cout], dtype := .fp16 })]
        }])) with
      | mk nv2 pair2 =>
        cases pair2 with
        | mk vTrim trimNds =>
          rw [hP2] at hTrimStep
          obtain ⟨tTrim, env2, hVTrimLt, hNv1LeTrim, hNv1SuccLeNv2, hNoLutTrim, hEvTrim, hEnvTrim, hTrimSh, hTrimAt, hPresTrim, hHiTrim⟩ :=
            hTrimStep
          obtain ⟨t4, hTr2, hT4Sh, hT4At⟩ :=
            evalTranspose_0321_4d_ext hOutPos (by decide : 0 < 1) hCout tTrim hTrimSh
          cases hE2 : emitChunkedTransposeC4D s!"{baseName}_cw2" vTrim outW 1 cout cout 1 #[0, 3, 2, 1] nv2 with
          | mk nv3 pair3 =>
            cases pair3 with
            | mk v4d tr2Nds =>
              dsimp only
              obtain ⟨envM3, hNv3, hLe3, hNoLut2, hEv2, hPres2, hHi2⟩ :=
                emitChunkedTransposeC4D_sim hE2 hOutPos (by decide : 0 < 1) hCout (Or.inl ⟨rfl, rfl, rfl⟩)
                  hVTrimLt hEnvTrim hTrimSh hTr2
              let env3 := Env.set envM3 v4d (liftFp16Tensor t4)
              have hProdOut : shapeProd [1, cout, outW] = shapeProd t4.shape := by
                rw [hT4Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              let y3Res : TensorVal UInt16 := {
                shape := [1, cout, outW]
                data := fun idx => t4.data ⟨idx.val, hProdOut ▸ idx.isLt⟩
              }
              have hEvR3 : evalReshape #[1, cout, outW] t4 = some y3Res :=
                evalReshape_exact (by simp [hCout, hOutPos]) hProdOut
              have hY3Eq : y3Res = yOut := by
                apply tensorVal_eq_of_3d_ext hCout hOutPos rfl hYOutSh
                intro ci ow hCi hOw h1 h2
                have hOwPW : ow < qConvX * sx := Nat.lt_of_lt_of_le hOw hOutLe
                have hQIdx : ow / sx < qConvX := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hRIdx : ow % sx < sx := Nat.mod_lt ow hSx
                have hIdx4 : flatIndex [1, cout, 1, outW] [0, ci, 0, ow] < shapeProd t4.shape := by
                  rw [hT4Sh]; exact flatIndex_4d_lt hCi (by decide : 0 < 1) hOw
                have hIdxTrim : flatIndex [1, outW, 1, cout] [0, ow, 0, ci] < shapeProd tTrim.shape := by
                  rw [hTrimSh]; exact flatIndex_4d_lt hOw (by decide : 0 < 1) hCi
                have hIdxPh : flatIndex [1, cout, sx, qConvX] [0, ci, ow % sx, ow / sx] < shapeProd y4Ph.shape := by
                  rw [hPhSh]; exact flatIndex_4d_lt hCi hRIdx hQIdx
                dsimp only [y3Res]
                have hFin : (⟨flatIndex [1, cout, outW] [0, ci, ow], hProdOut ▸ h1⟩ : Fin (shapeProd t4.shape)) =
                    ⟨flatIndex [1, cout, 1, outW] [0, ci, 0, ow], hIdx4⟩ :=
                  Fin.ext (flatIndex_3d_eq_4d_h1 cout outW ci ow)
                rw [hFin, hT4At ci 0 ow hCi (by decide : 0 < 1) hOw hIdx4 hIdxTrim,
                  hTrimAt ow ci hOw hCi hIdxTrim hIdxPh, hYOutAt ci ow hCi hOw h2 hIdxPh]
              rw [hY3Eq] at hEvR3
              have hR3Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := v4d) (outVid := nv3) (Env.set_eq envM3 v4d _) hEvR3 hYOutSh
              let envOut := Env.set env3 nv3 (liftFp16Tensor yOut)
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
                dsimp only [envF, env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                  Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
                exact hPres1 v hvN
              · intro v hv
                have hvN : nv3 + 1 ≤ (v : Nat) := hv
                have hNv3LtV : nv3 < v := Nat.lt_of_succ_le hvN
                have hV4dLtV : v4d < v := Nat.lt_trans (hNv3 ▸ Nat.lt_succ_self _) hNv3LtV
                have hNv2LeV : nv2 ≤ v := Nat.le_trans hLe3 (Nat.le_of_lt hV4dLtV)
                have hNv1LtV : nv1 < v := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv1) hNv1SuccLeNv2) hNv2LeV
                have hVTr1LtV : vTr1 < v := Nat.lt_trans (hNv1 ▸ Nat.lt_succ_self _) hNv1LtV
                dsimp only [envOut, env3]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNv3LtV),
                  Env.set_ne _ _ _ v (Nat.ne_of_gt hV4dLtV),
                  hHi2 v (Nat.le_of_lt hV4dLtV), hHiTrim v hNv2LeV]
                dsimp only [envF, env1]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNv1LtV),
                  Env.set_ne _ _ _ v (Nat.ne_of_gt hVTr1LtV)]
                exact hHi1 v (Nat.le_of_lt hVTr1LtV)


end Vane.Proofs.E2E

