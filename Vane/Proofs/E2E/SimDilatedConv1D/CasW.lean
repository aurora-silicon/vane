module

import Vane.Proofs.E2E.SimCasW1D
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimDilatedConv1D.Basic
import Vane.Proofs.E2E.SimDilatedConv1D.Core
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Dilated 1D Conv C-as-W Stage (`Vane.Proofs.E2E.SimDilatedConv1D.CasW`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

@[expose]
def dilatedConv1DCasWWB (baseName : String) (xConvInVid cout cinW k nv1 : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × Array Nat × List (IRNode CoreOp) :=
  let wShape4 := if decide (k <= 8) then #[cout, cinW, 1, k] else #[cout, cinW, k, 1]
  let wNd : IRNode CoreOp := {
    name := s!"{baseName}_w"
    op := .const (.fp16 wSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(nv1, { shape := wShape4, dtype := .fp16 })]
  }
  match bSpec? with
  | none => (nv1 + 1, #[xConvInVid, nv1], [wNd])
  | some bs =>
    let bNd : IRNode CoreOp := {
      name := s!"{baseName}_b"
      op := .const (.fp16 bs.fp16Bytes)
      inputs := #[]
      outputs := #[(nv1 + 1, { shape := #[cout], dtype := .fp16 })]
    }
    (nv1 + 2, #[xConvInVid, nv1, nv1 + 1], [wNd, bNd])

@[expose]
def dilatedConv1DCasWStage
    (baseName : String) (x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × ValueId × List (IRNode CoreOp) :=
  let kLe8 := decide (k <= 8)
  let (nv1, xConvInVid, deintNds) :=
    emitDilatedConv1DCasWDeint baseName x4Vid cin win q d kLe8 nextVid
  let (nvW, cIns, wbNds) := dilatedConv1DCasWWB baseName xConvInVid cout cinW k nv1 wSpec bSpec?
  let cVid := nvW
  let cOp : CoreOp :=
    if kLe8 then .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
    else .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
  let cOutSh := if kLe8 then #[1, cout, d, qOut] else #[1, cout, qOut, d]
  let cNd : IRNode CoreOp := {
    name := s!"{baseName}_conv"
    op := cOp
    inputs := cIns
    outputs := #[(cVid, { shape := cOutSh, dtype := .fp16 })]
  }
  let (nv3, outVid, reintNds) :=
    emitDilatedConv1DCasWReint baseName cVid cout qOut d wout kLe8 (nvW + 1)
  (nv3, outVid, deintNds ++ wbNds ++ [cNd] ++ reintNds)

theorem dilatedConv1DCasWStage_sim
    {baseName : String} {x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid nv3 outVid : Nat}
    {stgNds : List (IRNode CoreOp)}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {envX4 : Env CoreQuantScalar} {x x4 ySpec : TensorVal UInt16}
    (hStg : dilatedConv1DCasWStage baseName x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid wSpec bSpec? =
      (nv3, outVid, stgNds))
    (hc : 0 < cin) (hWin : 0 < win) (hcout : 0 < cout) (hcinW : 0 < cinW)
    (hkPos : 0 < k) (hkLe : k ≤ 16) (hq : 0 < q) (hd : 0 < d)
    (hWoutPos : 0 < wout) (hWinLe : win ≤ q * d) (hRLt : q * d - win < d)
    (hWoutLeQD : wout ≤ qOut * d)
    (hCinLe : cin ≤ 65535) (hCoutLe : cout ≤ 65535) (hWinPadLe : q * d ≤ 65535) (hWoutPadLe : qOut * d ≤ 65535)
    (hGrp : groups = 1 ∨ (groups = cin ∧ cout = cin ∧ 1 < cin))
    (hCinW : cinW = cin / groups)
    (hPLLt : pLSub < k) (hPRLt : pRSub < k)
    (hPadGe : q + pLSub + pRSub ≥ k) (hQOut : qOut = q + pLSub + pRSub - k + 1)
    (hK1Grp : ¬(k = 1 ∧ groups ≠ 1)) (hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q))
    (hX4Lt : x4Vid < nextVid)
    (hXSh : x.shape = [1, cin, win])
    (hX4Sh : x4.shape = [1, cin, 1, win])
    (hX4At : ∀ (ci ix : Nat), ci < cin → ix < win →
      ∀ (h1 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape)
        (h2 : ci * win + ix < shapeProd x.shape),
        x4.data ⟨flatIndex [1, cin, 1, win] [0, ci, 0, ix], h1⟩ = x.data ⟨ci * win + ix, h2⟩)
    (hX4Env : envX4 x4Vid = some (liftFp16Tensor x4))
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hYSpecEq :
      let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      let isDw : Bool := groups == cin && cout == cin && cin > 1
      ySpec = {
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
                  if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
                else 0x0000
              let wFlat := (oc * cinW + ci) * k + kx
              let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
              Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
          Machine.q15ToFp16 acc
      }) :
    ∃ envOut : Env CoreQuantScalar,
      nv3 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ stgNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envX4 stgNds = some envOut ∧
      envOut outVid = some (liftFp16Tensor ySpec) ∧
      (∀ idx, isF16NaN (ySpec.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envX4 v) ∧
      (∀ v, nv3 ≤ v → envOut v = envX4 v) := by
  have hQOutPos : 0 < qOut := by omega
  have hqdPos : 0 < q * d := Nat.mul_pos hq hd
  have hFWPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
  let xPad := padDilatedInput3D cin win q d x
  let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
  let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
    { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
  let isDw : Bool := groups == cin && cout == cin && cin > 1
  let ySpecPad : TensorVal UInt16 := {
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
              if hFlat : flat < shapeProd xPad.shape then xPad.data ⟨flat, hFlat⟩ else 0x0000
            else 0x0000
          let wFlat := (oc * cinW + ci) * k + kx
          let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
          Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
      Machine.q15ToFp16 acc
  }
  have hYSpecSh : ySpec.shape = [1, cout, wout] := by rw [hYSpecEq]
  have hTrimEq : ∀ (oc ox : Nat), oc < cout → ox < wout →
      ∀ (h1 : flatIndex [1, cout, wout] [0, oc, ox] < shapeProd ySpec.shape)
        (h2 : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPad.shape),
        ySpec.data ⟨flatIndex [1, cout, wout] [0, oc, ox], h1⟩ =
          ySpecPad.data ⟨flatIndex [1, cout, qOut * d] [0, oc, ox], h2⟩ := by
    intro oc ox hOc hOx h1 h2
    have hOxFW : ox < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLeQD
    have hF1 : flatIndex [1, cout, wout] [0, oc, ox] = oc * wout + ox := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hF2 : flatIndex [1, cout, qOut * d] [0, oc, ox] = oc * (qOut * d) + ox := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hDiv1 : (oc * wout + ox) / wout = oc := by
      rw [Nat.mul_comm, Nat.mul_add_div hWoutPos, Nat.div_eq_of_lt hOx, Nat.add_zero]
    have hMod1 : (oc * wout + ox) % wout = ox := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
    have hDiv2 : (oc * (qOut * d) + ox) / (qOut * d) = oc := by
      rw [Nat.mul_comm, Nat.mul_add_div hFWPos, Nat.div_eq_of_lt hOxFW, Nat.add_zero]
    have hMod2 : (oc * (qOut * d) + ox) % (qOut * d) = ox := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hOxFW]
    subst hYSpecEq
    dsimp only [ySpecPad]
    simp only [hF1, hF2, hDiv1, hMod1, hDiv2, hMod2]
    congr 1
    apply foldl_congr_mem
    intro ci hCiMem accCi
    have hCiLt : ci < cinW := List.mem_range.mp hCiMem
    have hInChLt : (if isDw then oc else ci) < cin := by
      rcases hGrp with hG1 | ⟨hGC, hCC, hC1⟩
      · have hDwF : isDw = false := by
          dsimp only [isDw]; rw [hG1]
          cases h1 : (1 == cin) <;> simp_all [beq_iff_eq]
        rw [hDwF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hCinW, hG1, Nat.div_one] at hCiLt; exact hCiLt
      · have hDwT : isDw = true := by dsimp only [isDw]; simp [hGC, hCC, hC1]
        rw [hDwT]; simp only [↓reduceIte]; omega
    apply foldl_congr_mem
    intro kx _ accKx
    have hRd := padDilatedInput3D_read_eq hXSh hqdPos hWinLe (if isDw then oc else ci) hInChLt
      ((ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int))
    rw [hRd]
  -- De-interleave via C-as-W
  unfold dilatedConv1DCasWStage at hStg; dsimp only at hStg
  have hDeintSim := emitDilatedConv1DCasWDeint_sim (baseName := baseName) (kLe8 := decide (k <= 8))
    hc hWin hq hd hWinLe hRLt hX4Lt hXSh hX4Sh hX4At hX4Env
  cases hDeint : emitDilatedConv1DCasWDeint baseName x4Vid cin win q d (decide (k <= 8)) nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk xConvInVid deintNds =>
      rw [hDeint] at hDeintSim hStg; dsimp only at hStg
      obtain ⟨xConvIn, env1, hNv1Eq, hLe1, hNoLut1, hEv1, hConvInEnv, hConvInSpec, hPres1, hHi1⟩ := hDeintSim
      dsimp only at hNv1Eq hLe1 hNoLut1 hEv1 hConvInEnv hConvInSpec hPres1 hHi1
      have hXConvInLt : xConvInVid < nv1 := hNv1Eq ▸ Nat.lt_succ_self _
      -- Construct logical xDeint : [1, cin, d, q] to invoke `evalCoreConvVal_dilated_eq_spec`
      have hDeintExists : ∃ xDeint : TensorVal UInt16,
          xDeint.shape = [1, cin, d, q] ∧
          (∀ (ci ph ji : Nat), ci < cin → ph < d → ji < q →
            ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xDeint.shape)
              (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xPad.shape),
              xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, ph, ji], h1⟩ =
                xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩) ∧
          (if k ≤ 8 then xConvIn = xDeint
           else evalTranspose #[0, 1, 3, 2] xDeint = some xConvIn) := by
        by_cases hK8 : k ≤ 8
        · simp only [decide_eq_true_eq.mpr hK8, ↓reduceIte] at hConvInSpec
          exact ⟨xConvIn, hConvInSpec.1, hConvInSpec.2, by simp [hK8]⟩
        · simp only [decide_eq_false hK8, Bool.false_eq_true, ↓reduceIte] at hConvInSpec
          obtain ⟨xD, hTrBack, hXDSh, hXDAt⟩ := evalTranspose_0132_4d_ext hc hq hd xConvIn hConvInSpec.1
          obtain ⟨xTCheck, hTrFwd, hXTCheckSh, hXTCheckAt⟩ := evalTranspose_0132_4d_ext hc hd hq xD hXDSh
          have hXTEq : xTCheck = xConvIn := by
            apply tensorVal_eq_of_4d_ext hXTCheckSh hConvInSpec.1
            intro ci ji ph hCi hJi hPh h1 h2
            have hIdxD : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xD.shape := by
              rw [hXDSh]; exact flatIndex_4d_lt hCi hPh hJi
            rw [hXTCheckAt ci ji ph hCi hJi hPh h1 hIdxD, hXDAt ci ph ji hCi hPh hJi hIdxD h2]
          rw [hXTEq] at hTrFwd
          refine ⟨xD, hXDSh, ?_, by simp [hK8, hTrFwd]⟩
          intro ci ph ji hCi hPh hJi h1 h2
          have hIdxCI : flatIndex [1, cin, q, d] [0, ci, ji, ph] < shapeProd xConvIn.shape := by
            rw [hConvInSpec.1]; exact flatIndex_4d_lt hCi hJi hPh
          rw [hXDAt ci ph ji hCi hPh hJi h1 hIdxCI, hConvInSpec.2 ci ji ph hCi hJi hPh hIdxCI h2]
      obtain ⟨xDeint, hDeintSh, hDeintAt, hConvInRel⟩ := hDeintExists
      obtain ⟨y4Tr, hY4TrSh, hY4TrNN, hY4RshSpec, hConvCase⟩ :=
        evalCoreConvVal_dilated_eq_spec
          hc hcout hq hd hkPos hkLe hCinLe hCoutLe hWinPadLe hWoutPadLe hGrp hCinW
          hPLLt hPRLt hPadGe hQOut hK1Grp hK2Edge
          (padDilatedInput3D_shape cin win q d x) hDeintSh hDeintAt hW3 hBiasOk
      have hYSpecNN : ∀ idx, isF16NaN (ySpec.data idx) = false := by
        have hProd3 : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by
          rw [hY4TrSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        have hYPadEq : ySpecPad = { shape := [1, cout, qOut * d], data := fun idx => y4Tr.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ } :=
          Option.some.inj (hY4RshSpec.symm.trans (evalReshape_exact (by simp [hcout, hFWPos]) hProd3))
        intro ⟨i, hi⟩
        have hi' : i < cout * wout := by rw [hYSpecSh] at hi; simpa [shapeProd] using hi
        have hOc : i / wout < cout := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hOx : i % wout < wout := Nat.mod_lt i hWoutPos
        have hFlat1 : flatIndex [1, cout, wout] [0, i / wout, i % wout] = i := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
          have hDM := Nat.div_add_mod i wout; rw [Nat.mul_comm] at hDM; exact hDM
        have h1' : flatIndex [1, cout, wout] [0, i / wout, i % wout] < shapeProd ySpec.shape := by
          rw [hFlat1]; exact hi
        have h2' : flatIndex [1, cout, qOut * d] [0, i / wout, i % wout] < shapeProd ySpecPad.shape := by
          dsimp only [ySpecPad]
          have hOxFW : i % wout < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLeQD
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
          have hMul : (i / wout + 1) * (qOut * d) ≤ cout * (qOut * d) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hMul; omega
        have hEq1 : ySpec.data ⟨i, hi⟩ = ySpecPad.data ⟨flatIndex [1, cout, qOut * d] [0, i / wout, i % wout], h2'⟩ := by
          have hFin : (⟨i, hi⟩ : Fin (shapeProd ySpec.shape)) =
              ⟨flatIndex [1, cout, wout] [0, i / wout, i % wout], h1'⟩ := Fin.ext hFlat1.symm
          rw [hFin]; exact hTrimEq (i / wout) (i % wout) hOc hOx h1' h2'
        have hNNPad : ∀ j, isF16NaN (ySpecPad.data j) = false := by
          rw [hYPadEq]; intro j; exact hY4TrNN _
        rw [hEq1]; exact hNNPad _
      -- Evaluate wNd, optional bNd, cNd
      let kLe8 := decide (k <= 8)
      let pW := dilatedConv1DCasWWB baseName xConvInVid cout cinW k nv1 wSpec bSpec?
      let cOp : CoreOp :=
        if kLe8 then .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
        else .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
      let cOutSh := if kLe8 then #[1, cout, d, qOut] else #[1, cout, qOut, d]
      let cNd : IRNode CoreOp := {
        name := s!"{baseName}_conv", op := cOp, inputs := pW.2.1,
        outputs := #[(pW.1, { shape := cOutSh, dtype := .fp16 })]
      }
      have hConvExec : ∃ (cVal : TensorVal UInt16) (envC : Env CoreQuantScalar),
          nv1 < pW.1 ∧
          (∀ nd0 ∈ pW.2.2 ++ [cNd], ∀ a, nd0.op ≠ .lut a) ∧
          evalNodes onnxCoreQuantSem env1 (pW.2.2 ++ [cNd]) = some envC ∧
          envC pW.1 = some (liftFp16Tensor cVal) ∧
          (if kLe8 then cVal.shape = [1, cout, d, qOut] ∧ evalTranspose #[0, 1, 3, 2] cVal = some y4Tr
           else cVal = y4Tr) ∧
          (∀ v, v < nv1 → envC v = env1 v) ∧
          (∀ v, pW.1 + 1 ≤ v → envC v = env1 v) := by
        by_cases hK8 : k ≤ 8
        · have hK8T : decide (k ≤ 8) = true := decide_eq_true_eq.mpr hK8
          simp only [hK8, ↓reduceIte] at hConvCase hConvInRel
          subst hConvInRel
          obtain ⟨yc, hEvC, hYCSh, hEvTrY⟩ := hConvCase
          have hWPos : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hkPos]
          have hWProd : shapeProd [cout, cinW, 1, k] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
          have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
          let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
          let envW := Env.set env1 nv1 (liftFp16Tensor w4)
          have hXInW : envW xConvInVid = some (liftFp16Tensor xConvIn) :=
            (Env.set_ne _ _ _ xConvInVid (Nat.ne_of_lt hXConvInLt)).trans hConvInEnv
          cases hBS : bSpec? with
          | none =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8T, hBS, ↓reduceIte, Option.isSome_none, Option.map_none] at hEvC ⊢
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 1)
              (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXInW (Env.set_eq env1 nv1 _) hEvC hYCSh
            refine ⟨yc, Env.set envW (nv1 + 1) (liftFp16Tensor yc), by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hYCSh, hEvTrY⟩, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only
              dsimp only [envW, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          | some bs =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8T, hBS, ↓reduceIte, Option.isSome_some, Option.map_some] at hEvC ⊢
            have hBSh : bs.shape = [cout] := hBiasOk bs hBS
            rw [hBSh] at hEvC
            have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
            have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBSh]
            have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
            let b1 : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
            let envB := Env.set envW (nv1 + 1) (liftFp16Tensor b1)
            have hXInB : envB xConvInVid = some (liftFp16Tensor xConvIn) :=
              (Env.set_ne _ _ _ xConvInVid (by omega)).trans hXInW
            have hWInB : envB nv1 = some (liftFp16Tensor w4) :=
              (Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _)
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 2)
              (b? := some b1) (bVid? := some (nv1 + 1)) (fun _ hb => by cases hb; exact ⟨nv1 + 1, rfl, Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
              hXInB hWInB hEvC hYCSh
            refine ⟨yc, Env.set envB (nv1 + 2) (liftFp16Tensor yc), by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hYCSh, hEvTrY⟩, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]; dsimp only
              dsimp only [envB, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
        · have hK8F : decide (k ≤ 8) = false := decide_eq_false hK8
          simp only [hK8, ↓reduceIte] at hConvCase hConvInRel
          obtain ⟨xT, hEvTrX, _, hEvC⟩ := hConvCase
          have hXTEq : xT = xConvIn := Option.some.inj (hEvTrX.symm.trans hConvInRel)
          rw [hXTEq] at hEvC
          have hWPos : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hkPos]
          have hWProd : shapeProd [cout, cinW, k, 1] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
          have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
          let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
          let envW := Env.set env1 nv1 (liftFp16Tensor w4)
          have hXInW : envW xConvInVid = some (liftFp16Tensor xConvIn) :=
            (Env.set_ne _ _ _ xConvInVid (Nat.ne_of_lt hXConvInLt)).trans hConvInEnv
          cases hBS : bSpec? with
          | none =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8F, Bool.false_eq_true, hBS, ↓reduceIte, Option.isSome_none, Option.map_none] at hEvC ⊢
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 1)
              (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXInW (Env.set_eq env1 nv1 _) hEvC hY4TrSh
            refine ⟨y4Tr, Env.set envW (nv1 + 1) (liftFp16Tensor y4Tr), by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only
              dsimp only [envW, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          | some bs =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8F, Bool.false_eq_true, hBS, ↓reduceIte, Option.isSome_some, Option.map_some] at hEvC ⊢
            have hBSh : bs.shape = [cout] := hBiasOk bs hBS
            rw [hBSh] at hEvC
            have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
            have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBSh]
            have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
            let b1 : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
            let envB := Env.set envW (nv1 + 1) (liftFp16Tensor b1)
            have hXInB : envB xConvInVid = some (liftFp16Tensor xConvIn) :=
              (Env.set_ne _ _ _ xConvInVid (by omega)).trans hXInW
            have hWInB : envB nv1 = some (liftFp16Tensor w4) :=
              (Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _)
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 2)
              (b? := some b1) (bVid? := some (nv1 + 1)) (fun _ hb => by cases hb; exact ⟨nv1 + 1, rfl, Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
              hXInB hWInB hEvC hY4TrSh
            refine ⟨y4Tr, Env.set envB (nv1 + 2) (liftFp16Tensor y4Tr), by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]; dsimp only
              dsimp only [envB, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
      -- Combine conv + C-as-W re-interleave
      obtain ⟨cVal, envC, hNv1LtW, hNoLutC, hEvC, hCValEnv, hCValSpec, hPresC, hHiC⟩ := hConvExec
      have hReintSim := emitDilatedConv1DCasWReint_sim (baseName := baseName) (kLe8 := kLe8)
        hcout hQOutPos hd hWoutPos hWoutLeQD (Nat.lt_succ_self pW.1) hCValEnv hY4TrSh hY4RshSpec hCValSpec
        hYSpecSh hTrimEq
      cases hReint : emitDilatedConv1DCasWReint baseName pW.1 cout qOut d wout kLe8 (pW.1 + 1) with
      | mk nv3' pair3 =>
        cases pair3 with
        | mk outVid' reintNds =>
          rw [hReint] at hReintSim
          obtain ⟨envOut, hNv3Eq, hLe3, hNoLut3, hEv3, hOutEnv, hPres3, hHi3⟩ := hReintSim
          dsimp only at hNv3Eq hLe3 hNoLut3 hEv3 hOutEnv hPres3 hHi3
          have hStg' : (nv3', outVid', deintNds ++ pW.2.2 ++ [cNd] ++ reintNds) = (nv3, outVid, stgNds) := by
            have hR : emitDilatedConv1DCasWReint baseName pW.1 cout qOut d wout (decide (k ≤ 8)) (pW.1 + 1) = (nv3', outVid', reintNds) := hReint
            dsimp only [pW] at hR
            rw [hR] at hStg
            exact hStg
          simp only [Prod.mk.injEq] at hStg'
          rcases hStg' with ⟨rfl, rfl, rfl⟩
          refine ⟨envOut, hNv3Eq, by omega, ?_, ?_, hOutEnv, hYSpecNN, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append] at hnd0
            rcases hnd0 with ((h1' | h2') | h3') | h4'
            · exact hNoLut1 nd0 h1' a
            · exact hNoLutC nd0 (List.mem_append_left _ h2') a
            · exact hNoLutC nd0 (List.mem_append_right _ h3') a
            · exact hNoLut3 nd0 h4' a
          · rw [List.append_assoc deintNds pW.2.2, evalNodes_append, evalNodes_append, hEv1]
            simp only [Option.bind_some]; rw [hEvC]; simp only [Option.bind_some]; exact hEv3
          · intro v hv
            have hvN : (v : Nat) < nextVid := hv
            rw [hPres3 v (by omega), hPresC v (by omega)]; exact hPres1 v hvN
          · intro v hv
            have hvN : nv3' ≤ (v : Nat) := hv
            rw [hHi3 v hvN, hHiC v (by omega)]; exact hHi1 v (by omega)

end Vane.Proofs.E2E
