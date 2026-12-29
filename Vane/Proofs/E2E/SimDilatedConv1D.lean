module

import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimDeinterleave1D
import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimDilatedConv1D.Basic
import Vane.Proofs.E2E.SimDilatedConv1D.Core
import Vane.Proofs.E2E.SimDilatedConv1D.Stage
import Vane.Proofs.E2E.SimDilatedConv1D.CasW
import Vane.Proofs.E2E.SimDilatedConv1D.Lower
import Vane.Proofs.E2E.SimExtendedBase

import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimExtendedRuntime.State
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# Extended ONNX Dilated 1D Conv Simulation (`Vane.Proofs.E2E.SimDilatedConv1D`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for dilated 3D ONNX 1D `Conv`
(`dilations = [d]`, `d ≥ 2`, `stride = 1`, `1 ≤ K ≤ 16`, `group ∈ {1, Cin}`,
`win % d == 0`, `pL % d == 0`, `pR % d == 0`) via `emitDeinterleave1D`, single native
`d = 1` `CoreOp.conv` (`1×K` when `K ≤ 8`, `K×1` when `9 ≤ K ≤ 16`), and
`emitFlattenHWScalable`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

/-- Complete 0-ULP single-node simulation of `lowerConv1DDilated` against `evalOnnxNodeExtended`
    (for 3D FP16 dilated 1D `Conv` with `d ≥ 2`, `s = 1`, `1 ≤ K ≤ 16`, `group ∈ {1, Cin}`,
    `pL % d == 0`, `pR % d == 0`, including native `win % d ≠ 0` on the C-as-W fast path). -/
theorem lowerConv1DDilated_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hNotQ : (decide (nd.inputs.size ≥ 2) && (lookupDeqLowerMap st.deqMp nd.inputs[1]!).isSome) = false)
    (hStep : lowerConv1DDilated st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  unfold lowerConv1DDilated at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  have hIO' : (nd.inputs.size = 2 ∨ nd.inputs.size = 3) ∧ nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO
  obtain ⟨⟨xVid, xShape⟩, hLuX, h2⟩ := except_bind_ok h1
  have hXAct := lookupActivation_ok hLuX
  obtain ⟨hXLt, xTv, hXOnnx, hXEnv, hXTvSh, _⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXAct
  cases hWSpec : onnxFp16InitLookup st.fp16Inits nd.inputs[1]! with
  | none => simp [hWSpec] at h2
  | some wSpec =>
    rw [hWSpec] at h2
    have hWSpecEval : onnxFp16InitLookup evalSt.fp16Inits nd.inputs[1]! = some wSpec :=
      hRel.fp16InitsEq ▸ hWSpec
    have hWOnnx : onnxValEnvLookup evalSt.env nd.inputs[1]! = some {
        shape := wSpec.shape
        data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
      } := hRel.fp16InitsMatch nd.inputs[1]! wSpec (onnxFp16InitLookup_eq_lookupOnnxInitSpec _ _ ▸ hWSpec)
    obtain ⟨bSpec?, hBLu, h3⟩ := except_bind_ok h2
    have hBSpecNone : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none →
        bSpec? = none := by
      intro hN; unfold lookupDilatedConv1DBias at hBLu; rw [hN] at hBLu
      simp only [pure, Except.pure, Except.ok.injEq] at hBLu; exact hBLu.symm
    have hBSpecEval : ∀ bn, (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some bn →
        ∃ bs, bSpec? = some bs ∧ onnxFp16InitLookup evalSt.fp16Inits bn = some bs ∧
          onnxValEnvLookup evalSt.env bn = some {
            shape := bs.shape
            data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
          } := by
      intro bn hBn; unfold lookupDilatedConv1DBias at hBLu; rw [hBn] at hBLu
      cases hLu : onnxFp16InitLookup st.fp16Inits bn with
      | none => simp [hLu] at hBLu
      | some bs =>
        simp only [hLu, pure, Except.pure, Except.ok.injEq] at hBLu
        exact ⟨bs, hBLu.symm, hRel.fp16InitsEq ▸ hLu,
          hRel.fp16InitsMatch bn bs (onnxFp16InitLookup_eq_lookupOnnxInitSpec _ _ ▸ hLu)⟩
    obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
    obtain ⟨hDGe2N, h5⟩ := except_jp_ite h4
    have hDGe2 : 2 ≤ attrs.dilation?.getD 1 := by omega
    have hDPos : 0 < attrs.dilation?.getD 1 := by omega
    have ⟨cin, win, cout, cinW, k, hX3, hW3⟩ :
        ∃ cin win cout cinW k, xShape = [1, cin, win] ∧ wSpec.shape = [cout, cinW, k] := by
      split at h5
      · exact ⟨_, _, _, _, _, rfl, ‹_›⟩
      · simp only [throw, throwThe, MonadExceptOf.throw] at h5; cases h5
    simp only [hX3, hW3] at h5
    obtain ⟨hPosN, h6⟩ := except_jp_ite h5
    obtain ⟨hLimN, h7⟩ := except_jp_ite h6
    have hPosB : (cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || decide (k > 16)) = false := Bool.eq_false_iff.mpr hPosN
    have hLimB : (decide (cin > 65535) || decide (win > 65535) || decide (cout > 65535)) = false := Bool.eq_false_iff.mpr hLimN
    have hDimsPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hPosB; omega
    have hDimsLim : cin ≤ 65535 ∧ win ≤ 65535 ∧ cout ≤ 65535 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hLimB; omega
    obtain ⟨hKAN, h8⟩ := except_jp_ite h7
    have hKA : ∀ kA, attrs.kernelShape? = some kA → kA = k := by
      intro kA hk; rw [hk] at hKAN
      exact beq_iff_eq.mp (by simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hKAN)
    obtain ⟨hGrpN, h9⟩ := except_jp_ite h8
    have hGrpB := Bool.eq_false_iff.mpr hGrpN
    have hGrp : attrs.group?.getD 1 = 1 ∨ (attrs.group?.getD 1 = cin ∧ cout = cin ∧ 1 < cin) := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGrpB
      rcases hGrpB.1.1.1 with h | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    have hCinW : cinW = cin / attrs.group?.getD 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hGrpB; exact hGrpB.2
    obtain ⟨hBiasN, h10⟩ := except_jp_ite h9
    have hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout] := by
      intro bs hbs; rw [hbs] at hBiasN
      exact beq_iff_eq.mp (by simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hBiasN)
    obtain ⟨hS1N, h11⟩ := except_jp_ite h10
    have hS1B := Bool.eq_false_iff.mpr hS1N
    have hS1 : attrs.stride?.getD 1 = 1 := by simp only [bne_eq_false_iff_eq] at hS1B; exact hS1B
    obtain ⟨⟨pl, pr⟩, hPads, h12⟩ := except_bind_ok h11
    obtain ⟨hEffGeN, h13⟩ := except_jp_ite h12
    obtain ⟨hWoutLimN, h14⟩ := except_jp_ite h13
    obtain ⟨hPadDivN, h14b⟩ := except_jp_ite h14
    obtain ⟨hWinDivN, h15⟩ := except_jp_ite h14b
    obtain ⟨hSubPadN, h16⟩ := except_jp_ite h15
    obtain ⟨hK1N, h17⟩ := except_jp_ite h16
    obtain ⟨hK2N, h18⟩ := except_jp_ite h17
    have hWoutLimB := Bool.eq_false_iff.mpr hWoutLimN
    have hPadDivB := Bool.eq_false_iff.mpr hPadDivN
    have hWinDivB := Bool.eq_false_iff.mpr hWinDivN
    have hSubPadB := Bool.eq_false_iff.mpr hSubPadN
    have hK1B := Bool.eq_false_iff.mpr hK1N
    have hK2B := Bool.eq_false_iff.mpr hK2N
    let d := attrs.dilation?.getD 1
    let groups := attrs.group?.getD 1
    let effK := (k - 1) * d + 1
    let wout := (win + pl + pr - effK) / 1 + 1
    let r := (d - win % d) % d
    let winPad := win + r
    let q := winPad / d; let pLSub := pl / d; let pRSub := pr / d
    let qOut := q + pLSub + pRSub - k + 1
    let useCasW : Bool := cin % 32 == 0 && cout % 32 == 0 && cin <= 512 && cout <= 512 &&
      q * d <= 32000 && qOut * d <= 32000
    have hPadDiv : pl % d = 0 ∧ pr % d = 0 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hPadDivB; exact hPadDivB
    have hRLt : r < d := Nat.mod_lt _ hDPos
    have hWinPadMod : winPad % d = 0 := by
      dsimp only [winPad, r]
      have hModLt : win % d < d := Nat.mod_lt win hDPos
      by_cases hM0 : win % d = 0
      · simp [hM0]
      · have hSub : (d - win % d) % d = d - win % d := Nat.mod_eq_of_lt (by omega)
        rw [hSub]
        have hEq : win + (d - win % d) = (win / d + 1) * d := by
          have := Nat.div_add_mod win d
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (win / d) d]; omega
        rw [hEq, Nat.mul_mod_left]
    have hWinPadEq : win + r = q * d := by
      dsimp only [q, winPad]
      have := Nat.div_add_mod (win + r) d
      rw [hWinPadMod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hWinLeQD : win ≤ q * d := by omega
    have hREqSub : q * d - win = r := by omega
    have hPlEq : pl = pLSub * d := by
      dsimp only [pLSub]; have := Nat.div_add_mod pl d; rw [hPadDiv.1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hPrEq : pr = pRSub * d := by
      dsimp only [pRSub]; have := Nat.div_add_mod pr d; rw [hPadDiv.2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hQPos : 0 < q := by
      have : 0 < q * d := by omega
      exact Nat.pos_of_ne_zero fun hZ => by rw [hZ, Nat.zero_mul] at this; omega
    have hPadGe : q + pLSub + pRSub ≥ k := by
      have h1' : (q + pLSub + pRSub) * d ≥ (k - 1) * d + 1 := by
        rw [Nat.add_mul, Nat.add_mul, ← hWinPadEq, ← hPlEq, ← hPrEq]; dsimp only [d]; omega
      by_cases hLt : q + pLSub + pRSub < k
      · have := Nat.mul_le_mul_right d (show q + pLSub + pRSub ≤ k - 1 by omega); omega
      · omega
    have hQOutMul : qOut * d = wout + r := by
      dsimp only [wout, qOut, effK]
      have h1' : win + r + pl + pr = (q + pLSub + pRSub) * d := by
        rw [Nat.add_mul, Nat.add_mul, ← hWinPadEq, ← hPlEq, ← hPrEq]
      have hSub : (k - 1) * d + 1 ≤ (q + pLSub + pRSub) * d := by
        have := Nat.mul_le_mul_right d (show k - 1 + 1 ≤ q + pLSub + pRSub from by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2' : (q + pLSub + pRSub) * d - ((k - 1) * d + 1) + 1 = (q + pLSub + pRSub - (k - 1)) * d := by
        rw [Nat.sub_mul (q + pLSub + pRSub) (k - 1) d]; omega
      have h3' : win + pl + pr ≥ (k - 1) * d + 1 := by dsimp only [d]; omega
      rw [show q + pLSub + pRSub - k + 1 = q + pLSub + pRSub - (k - 1) by omega, ← h2', Nat.div_one]
      omega
    have hWoutLeQD : wout ≤ qOut * d := by omega
    have hWoutLim : 0 < wout ∧ wout ≤ 65535 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, hS1] at hWoutLimB
      dsimp only [wout, effK, d]; omega
    have hSubPad : pLSub < k ∧ pRSub < k := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSubPadB
      dsimp only [pLSub, pRSub, d]; omega
    have hK1Grp : ¬(k = 1 ∧ groups ≠ 1) := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hK1B
      intro ⟨h1', h2'⟩; rcases hK1B with hA | hB; exact hA h1'; exact h2' hB
    have hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q) := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hK2B
      intro ⟨h1', h2', h3'⟩
      dsimp only [qOut, q, winPad, r, pLSub, pRSub, d] at h2' h3'
      rcases hK2B with (hA | hB) | hC
      · exact hA h1'
      · exact hB h2'
      · exact hC h3'
    have hXSh3 : xTv.shape = [1, cin, win] := by rw [hXTvSh, hX3]
    have hLiftX : liftOnnxToCoreTensorVal xTv = xTv :=
      liftOnnxToCoreTensorVal_eq_self xTv (by rw [hXTvSh, hX3]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, hLiftX] at hXEnv
    have hPosX4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp [hDimsPos.1, hDimsPos.2.1]
    have hProdX4 : shapeProd [1, cin, 1, win] = shapeProd xTv.shape := by rw [hXTvSh, hX3]; simp [shapeProd]
    let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => xTv.data ⟨idx.val, hProdX4 ▸ idx.isLt⟩ }
    have hEvX4 : evalReshape #[1, cin, 1, win] xTv = some x4 := evalReshape_exact hPosX4 hProdX4
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    let x4Nd : IRNode CoreOp := {
      name := s!"{baseName}_x4", op := .reshape #[1, cin, 1, win],
      inputs := #[xVid], outputs := #[(st.nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
    }
    have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4")
      (inVid := xVid) (outVid := st.nextVid) hXEnv hEvX4 rfl
    let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
    let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
      { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
    let isDw : Bool := groups == cin && cout == cin && cin > 1
    let ySpec : TensorVal UInt16 := {
      shape := [1, cout, wout]
      data := fun idx =>
        let oc := idx.val / wout; let ox := idx.val % wout
        let acc0 := Machine.biasToQ15 (match bOnnx? with
          | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
        let acc := (List.range cinW).foldl (fun accCi ci =>
          let inCh := if isDw then oc else ci
          (List.range k).foldl (fun accKx kx =>
            let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
            let xv : UInt16 :=
              if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                let flat := inCh * win + ixSigned.toNat
                if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
              else 0x0000
            let wFlat := (oc * cinW + ci) * k + kx
            let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
            Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
        Machine.q15ToFp16 acc
    }
    -- Execute either C-as-W path or fallback path, producing unified `(nv3, outVid, envOut)`
    have hExecBranch : ∃ (nv3 outVid : Nat) (envOut : Env CoreQuantScalar),
        st' = { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp } ∧
        nv3 = outVid + 1 ∧
        st.nextVid < outVid ∧
        (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envOut ∧
        envOut outVid = some (liftFp16Tensor ySpec) ∧
        (∀ idx, isF16NaN (ySpec.data idx) = false) ∧
        (∀ v, v < st.nextVid → envOut v = envCore v) ∧
        (∀ v, nv3 ≤ v → envOut v = envCore v) := by
      by_cases hCW : useCasW = true
      · have hCWLim : q * d ≤ 32000 ∧ qOut * d ≤ 32000 := by
          dsimp only [useCasW] at hCW
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCW
          exact ⟨hCW.1.2, hCW.2⟩
        have hX4At : ∀ (ci ix : Nat), ci < cin → ix < win →
            ∀ (h1 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape)
              (h2 : ci * win + ix < shapeProd xTv.shape),
              x4.data ⟨flatIndex [1, cin, 1, win] [0, ci, 0, ix], h1⟩ = xTv.data ⟨ci * win + ix, h2⟩ := by
          intro ci ix _ _ h1 h2
          dsimp only [x4]; congr 1; apply Fin.ext
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hRLtSub : q * d - win < d := by rw [hREqSub]; exact hRLt
        have hWinPadLe65 : q * d ≤ 65535 := Nat.le_trans hCWLim.1 (by omega)
        have hWoutPadLe65 : qOut * d ≤ 65535 := Nat.le_trans hCWLim.2 (by omega)
        rcases hStg : dilatedConv1DCasWStage baseName st.nextVid cin win cout cinW k q d pLSub pRSub qOut wout groups (st.nextVid + 1) wSpec bSpec? with ⟨nv3, outVid, stgNds⟩
        obtain ⟨envOut, hNv3Eq, hLe3, hNoLut3, hEv3, hOutEnv, hYNN, hPres3, hHi3⟩ :=
          dilatedConv1DCasWStage_sim (baseName := baseName) hStg
            hDimsPos.1 hDimsPos.2.1 hDimsPos.2.2.1 hDimsPos.2.2.2.1
            hDimsPos.2.2.2.2.1 hDimsPos.2.2.2.2.2 hQPos hDPos hWoutLim.1 hWinLeQD hRLtSub hWoutLeQD
            hDimsLim.1 hDimsLim.2.2 hWinPadLe65 hWoutPadLe65 hGrp hCinW
            hSubPad.1 hSubPad.2 hPadGe rfl hK1Grp hK2Edge
            (Nat.lt_succ_self st.nextVid) hXSh3 rfl hX4At (Env.set_eq envCore st.nextVid _) hW3 hBiasOk rfl
        have h18Eq : st' = { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp } ∧
            nds = x4Nd :: stgNds := by
          have hStg' := hStg; unfold dilatedConv1DCasWStage dilatedConv1DCasWWB at hStg'
          have hCW' : (cin % 32 == 0 && cout % 32 == 0 && decide (cin ≤ 512) && decide (cout ≤ 512) &&
              decide ((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 * attrs.dilation?.getD 1 ≤ 32000) &&
              decide (((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 + pl / attrs.dilation?.getD 1 + pr / attrs.dilation?.getD 1 - k + 1) *
                attrs.dilation?.getD 1 ≤ 32000)) = true := hCW
          simp only [hCW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hS1, List.cons_append] at h18
          cases hBS : bSpec? <;>
            (simp only [hBS, Option.isSome_none, Option.isSome_some, Prod.mk.injEq] at hStg' h18
             rcases hStg' with ⟨rfl, rfl, rfl⟩
             exact ⟨h18.1.symm, h18.2.symm⟩)
        refine ⟨nv3, outVid, envOut, h18Eq.1, hNv3Eq, by omega, ?_, ?_, hOutEnv, hYNN, ?_, ?_⟩
        · rw [h18Eq.2]; intro nd0 hnd0 a
          rcases List.mem_cons.mp hnd0 with rfl | hMem
          · intro h; cases h
          · exact hNoLut3 nd0 hMem a
        · rw [h18Eq.2]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; exact hEv3
        · intro v hv; rw [hPres3 v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
        · intro v hv; rw [hHi3 v hv, Env.set_ne _ _ _ v (by omega)]
      · have hCWF : useCasW = false := Bool.eq_false_iff.mpr hCW
        have hWinMod0 : win % d = 0 := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hWinDivB
          rcases hWinDivB with hM | hT
          · exact hM
          · exact absurd hT hCW
        have hR0 : r = 0 := by dsimp only [r]; simp [hWinMod0]
        have hWinEq : win = q * d := by omega
        have hWoutEq : wout = qOut * d := by omega
        have hXShQD : xTv.shape = [1, cin, q * d] := by rw [hXSh3, hWinEq]
        have hX4ShQD : x4.shape = [1, cin, 1, q * d] := by dsimp only [x4]; rw [hWinEq]
        have hDeintSim := emitDeinterleave1D_sim (baseName := s!"{baseName}_deint")
          hDimsPos.1 hQPos hDPos (Nat.lt_succ_self _) hX4ShQD (Env.set_eq envCore st.nextVid _)
        rcases hDeint : emitDeinterleave1D s!"{baseName}_deint" st.nextVid cin q d (st.nextVid + 1) with ⟨nv1, xDeintVid, deintNds⟩
        rw [hDeint] at hDeintSim
        obtain ⟨xDeint, env1, hNv1Eq, hLe1, hNoLut1, hEv1, hDeintEnv, hDeintSh, hDeintAt, hPres1, hHi1⟩ := hDeintSim
        have hDeintAtX : ∀ (ci ph ji : Nat), ci < cin → ph < d → ji < q →
            ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xDeint.shape)
              (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xTv.shape),
              xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, ph, ji], h1⟩ =
                xTv.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩ := by
          intro ci ph ji hCi hPh hJi h1 h2
          have hWLt : ji * d + ph < q * d := by
            have h1' : (ji + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          have hX4Lt : flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + ph] < shapeProd x4.shape := by
            rw [hX4ShQD]; exact flatIndex_4d_lt hCi (by decide) hWLt
          rw [hDeintAt ci ph ji hCi hPh hJi h1 hX4Lt]; dsimp only [x4]; congr 1; apply Fin.ext
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]; rfl
        have hWinLeQDLim : q * d ≤ 65535 := hWinEq ▸ hDimsLim.2.1
        have hWoutLimQD : qOut * d ≤ 65535 := hWoutEq ▸ hWoutLim.2
        obtain ⟨y4Tr, hY4TrSh, hY4TrNN, hY4RshSpec0, hConvCase⟩ :=
          evalCoreConvVal_dilated_eq_spec
            hDimsPos.1 hDimsPos.2.2.1 hQPos hDPos hDimsPos.2.2.2.2.1 hDimsPos.2.2.2.2.2
            hDimsLim.1 hDimsLim.2.2 hWinLeQDLim hWoutLimQD hGrp hCinW
            hSubPad.1 hSubPad.2 hPadGe rfl hK1Grp hK2Edge
            hXShQD hDeintSh hDeintAtX hW3 hBiasOk
        have hY4RshSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
          have hSpecEq : ({
            shape := [1, cout, qOut * d]
            data := fun idx =>
              let oc := idx.val / (qOut * d); let ox := idx.val % (qOut * d)
              let acc0 := Machine.biasToQ15 (match bOnnx? with
                | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
              let acc := (List.range cinW).foldl (fun accCi ci =>
                let inCh := if isDw then oc else ci
                (List.range k).foldl (fun accKx kx =>
                  let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
                  let xv : UInt16 :=
                    if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
                      let flat := inCh * (q * d) + ixSigned.toNat
                      if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
                    else 0x0000
                  let wFlat := (oc * cinW + ci) * k + kx
                  let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
                  Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
              Machine.q15ToFp16 acc
          } : TensorVal UInt16) = ySpec := by
            dsimp only [ySpec]
            apply tensorVal_ext_u16 (by rw [hWoutEq])
            intro i _ _; simp only [hWoutEq, hWinEq]
          rw [← hSpecEq]; exact hY4RshSpec0
        have hConvSim := dilatedConvStage_sim (baseName := baseName)
          hDimsPos.1 hDimsPos.2.2.1 hDimsPos.2.2.2.1 hDimsPos.2.2.2.2.1
          hQPos hDPos (by omega : 0 < qOut) (show xDeintVid < nv1 from hNv1Eq ▸ Nat.lt_succ_self xDeintVid)
          hDeintEnv hDeintSh hY4TrSh hW3 hBiasOk hConvCase
        rcases hCS : dilatedConvStage baseName xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 wSpec bSpec? with ⟨nv2, y4TrVid, convStageNds⟩
        rw [hCS] at hConvSim
        obtain ⟨env2, hNv2Eq, hLe2, hNoLut2, hEv2, hY4Env, hPres2, hHi2⟩ := hConvSim
        dsimp only at hNv2Eq hLe2 hNoLut2 hEv2 hY4Env hPres2 hHi2
        have h18' : (let (nv3, outVid, flatNds) :=
              emitFlattenHWScalable baseName y4TrVid cout qOut d [1, cout, qOut * d] nv2
            (Except.ok ({ st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp },
              x4Nd :: deintNds ++ convStageNds ++ flatNds) : Except String (LowerState × List (IRNode CoreOp)))) = .ok (st', nds) := by
          have hCS' := hCS; unfold dilatedConvStage at hCS'
          dsimp only [useCasW, d, groups, q, winPad, r, pLSub, pRSub, qOut, wout, effK, baseName, x4Nd] at hCWF hCS' hDeint ⊢
          have hCWF' : (cin % 32 == 0 && cout % 32 == 0 && decide (cin ≤ 512) && decide (cout ≤ 512) &&
              decide ((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 * attrs.dilation?.getD 1 ≤ 32000) &&
              decide (((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 + pl / attrs.dilation?.getD 1 + pr / attrs.dilation?.getD 1 - k + 1) *
                attrs.dilation?.getD 1 ≤ 32000)) = false := hCWF
          simp only [hCWF', Bool.false_eq_true, ↓reduceIte, hDeint] at h18
          by_cases hK8 : k ≤ 8 <;> cases hBS : bSpec? <;>
            (simp only [hK8, hBS, ↓reduceIte, Option.isSome_none, Option.isSome_some, Prod.mk.injEq] at hCS' h18
             rcases hCS' with ⟨hC1, hC2, hC3⟩
             rw [← hC1, ← hC2, ← hC3]
             simpa only [pure, Except.pure, hS1] using h18)
        rcases hFlat : emitFlattenHWScalable baseName y4TrVid cout qOut d [1, cout, qOut * d] nv2 with ⟨nv3, outVid, flatNds⟩
        rw [hFlat] at h18'
        simp only [Except.ok.injEq, Prod.mk.injEq] at h18'
        rcases h18' with ⟨hStEq, hNdsEq⟩
        obtain ⟨envMid3, hNv3Eq, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
          emitFlattenHWScalable_sim hFlat hDimsPos.2.2.1 (by omega : 0 < qOut) hDPos
            (Or.inl rfl) (show y4TrVid < nv2 from hNv2Eq ▸ Nat.lt_succ_self y4TrVid) hY4Env hY4TrSh hY4RshSpec
        let envOut := Env.set envMid3 outVid (liftFp16Tensor ySpec)
        have hYNN : ∀ idx, isF16NaN (ySpec.data idx) = false := by
          have hPos3 : ([1, cout, qOut * d] : List Nat).all (· > 0) = true := by simp [hDimsPos.2.2.1, hWoutEq ▸ hWoutLim.1]
          have hProd3 : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; simp [shapeProd]; rfl
          have hEq : ySpec = { shape := [1, cout, qOut * d], data := fun idx => y4Tr.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ } :=
            Option.some.inj (hY4RshSpec.symm.trans (evalReshape_exact hPos3 hProd3))
          rw [hEq]; intro idx; exact hY4TrNN _
        refine ⟨nv3, outVid, envOut, hStEq.symm, hNv3Eq, by omega, ?_, ?_, Env.set_eq _ _ _, hYNN, ?_, ?_⟩
        · rw [← hNdsEq]; intro nd0 hnd0 a
          simp only [List.mem_append, List.mem_cons] at hnd0
          rcases hnd0 with ((rfl | h1') | h2') | h3'
          · intro h; cases h
          · exact hNoLut1 nd0 h1' a
          · exact hNoLut2 nd0 h2' a
          · exact hNoLut3 nd0 h3' a
        · rw [← hNdsEq, evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]
          dsimp only; rw [hEv1]; simp only [Option.bind_some, hEv2]; exact hEv3
        · intro v hv; have hvN : (v : Nat) < st.nextVid := hv
          dsimp only [envOut]
          rw [Env.set_ne _ _ _ v (by omega), hPres3 v (by omega),
            hPres2 v (by omega), hPres1 v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
        · intro v hv; have hvN : nv3 ≤ (v : Nat) := hv
          dsimp only [envOut]
          have hOutLt : outVid < v := Nat.lt_of_lt_of_le (hNv3Eq ▸ Nat.lt_succ_self _) hvN
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt), hHi3 v (Nat.le_of_lt hOutLt),
            hHi2 v (by omega), hHi1 v (by omega), Env.set_ne _ _ _ v (by omega)]
    obtain ⟨nv3, outVid, envOut, hSt'Eq, hNv3Eq, hOutGtNext, hNoLutAll, hEvNds, hOutEnv, hYNN, hPresAll, hHiAll⟩ := hExecBranch
    clear hStep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h14b h15 h16 h17 h18
    subst hSt'Eq
    obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
    have hOutMem : nd.outputs[0]! ∈ nd.outputs.toList := by
      have h0 : 0 < nd.outputs.size := by rw [hIO'.2]; decide
      simp [getElem!_pos nd.outputs 0 h0]
    have hOutNotEmpty : nd.outputs[0]!.isEmpty = false := (hOutProps _ hOutMem).1
    have hOutFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
      (isNameBoundInState_false_parts (hOutProps _ hOutMem).2).1
    have hOutFreshEval : (onnxValEnvLookup evalSt.env nd.outputs[0]!).isSome = false := by
      rw [hOutFreshEnv]; rfl
    have hNotQE : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup evalSt.deqEnv nd.inputs[1]!).isSome) = false := by
      rw [← hRel.deqRel.1]; exact hNotQ
    obtain ⟨_, hLegErr⟩ := evalOnnxNode_conv_error_of_dilated
      (opset := opset) (fp16Inits := evalSt.fp16Inits) (qInits := evalSt.quantInits) (i64Inits := evalSt.int64Inits)
      hOp (by rcases hIO'.1 with h | h <;> simp [h]) hXOnnx (by simp [hXSh3]) hNotQE hAttrs hDGe2
    have hEvDil : evalOnnxConv1DDilated evalSt.fp16Inits evalSt.env nd =
        .ok ((nd.outputs[0]!, ySpec) :: evalSt.env) :=
      evalOnnxConv1DDilated_of_lower hIO hOutNotEmpty hOutFreshEval hXOnnx hWSpecEval hWOnnx
        hAttrs hDGe2N hXSh3 hW3 hPosB hLimB hKA hGrpB hBiasOk hBSpecNone hBSpecEval hS1 hPads
        hEffGeN hWoutLimB hPlEq rfl
    have hEvExt : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
      have hGe1 : nd.inputs.size ≥ 1 := by rcases hIO'.1 with h | h <;> simp [h]
      unfold evalOnnxNodeExtended
      rw [hDom, hOp]
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hFreshEval,
        hGe1, hXOnnx, hXSh3, List.length_cons, List.length_nil, beq_self_eq_true,
        hNotQE, Bool.true_or, Bool.not_false, Bool.and_self, hLegErr, hEvDil]
    have hOutDims : (onnxShapeToDims? [1, cout, wout]).isSome = true := by
      unfold onnxShapeToDims? logicalToDims?
      simp [hDimsPos.2.2.1, hWoutLim.1]
    have hYSh : ySpec.shape = [1, cout, wout] := rfl
    have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec :=
      liftOnnxToCoreTensorVal_eq_self ySpec (by simp [ySpec]; rfl)
    have hNextLeNv3 : st.nextVid ≤ nv3 :=
      Nat.le_of_lt (Nat.lt_trans hOutGtNext (hNv3Eq ▸ Nat.lt_succ_self outVid))
    have hRel' : LowerStateRel
        { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp }
        { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } envOut :=
      lowerStateRel_add_mp_act hRel hOutFreshEnv hNextLeNv3
        (show outVid < nv3 from hNv3Eq ▸ Nat.lt_succ_self outVid) hYSh hOutDims
        (by rw [hLiftY]; exact hOutEnv) hPresAll
        (fun v hv => by rw [hHiAll v hv]; exact hRel.freshCore v (Nat.le_trans hNextLeNv3 hv))
    refine ⟨_, envOut, hEvExt, hEvNds, hRel', fun hNN => ⟨?_, ?_⟩⟩
    · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRel hOutFreshEnv hNN hYNN

end Vane.Proofs.E2E
