module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower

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
-- 0. Shared Helper Lemmas
-- ============================================================================

private theorem evalSlice_c_prefix_4d {c w outC : Nat}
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

private theorem flatIndex_3d_eq_4d_h1 (c w ci wi : Nat) :
    flatIndex [1, c, w] [0, ci, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by
  simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.add_zero]

private theorem flatIndex_3d_lt {c w ci wi : Nat} (hCi : ci < c) (hWi : wi < w) :
    flatIndex [1, c, w] [0, ci, wi] < shapeProd [1, c, w] := by
  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
  have h1 : ci * w + wi < (ci + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right w (by omega))

private theorem tensorVal_eq_of_3d_ext {c w : Nat} {a b : TensorVal UInt16}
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

private theorem evalNode_const_zero_fp16 {nodeName : String} {outVid : ValueId}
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
