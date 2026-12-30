module
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimCasW1D.SharedInterleave

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimDenseConvT1DBase.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

@[expose]
def convT1DB3ConvRes
    (baseName : String) (cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid : Nat)
    (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16)) :
    Nat × Nat × List (IRNode CoreOp) :=
  let coutExp := cout * sx
  let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
  let x4Nd : IRNode CoreOp := {
    name := s!"{baseName}_x4"
    op := .reshape #[1, cin, 1, win]
    inputs := #[xVid]
    outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
  }
  if kFx0 <= 8 then
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w"
      op := .const (.fp16 (tensorValToFp16Bytes wExp))
      inputs := #[]
      outputs := #[(nextVid + 1, { shape := wExp.shape.toArray, dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 2, #[nextVid, nextVid + 1], [x4Nd, wNd])
      | some bExp =>
        (nextVid + 3, #[nextVid, nextVid + 1, nextVid + 2],
          [x4Nd, wNd, { name := s!"{baseName}_b", op := .const (.fp16 (tensorValToFp16Bytes bExp)), inputs := #[], outputs := #[(nextVid + 2, { shape := bExp.shape.toArray, dtype := .fp16 })] }])
    (nvW + 1, nvW, wbNds ++ [{ name := s!"{baseName}_conv", op := .conv 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 bPhase?.isSome .none, inputs := cIns, outputs := #[(nvW, { shape := #[1, coutExp, 1, qConvX], dtype := .fp16 })] }])
  else
    let xTNd : IRNode CoreOp := { name := s!"{baseName}_xt", op := .transpose #[0, 1, 3, 2], inputs := #[nextVid], outputs := #[(nextVid + 1, { shape := #[1, cin, win, 1], dtype := .fp16 })] }
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
    let wNd : IRNode CoreOp := { name := s!"{baseName}_w", op := .const (.fp16 (tensorValToFp16Bytes wExp)), inputs := #[], outputs := #[(nextVid + 2, { shape := wExp.shape.toArray, dtype := .fp16 })] }
    let (nvW, cIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 3, #[nextVid + 1, nextVid + 2], [x4Nd, xTNd, wNd])
      | some bExp =>
        (nextVid + 4, #[nextVid + 1, nextVid + 2, nextVid + 3],
          [x4Nd, xTNd, wNd, { name := s!"{baseName}_b", op := .const (.fp16 (tensorValToFp16Bytes bExp)), inputs := #[], outputs := #[(nextVid + 3, { shape := bExp.shape.toArray, dtype := .fp16 })] }])
    let (nvTr, ycVid, trBackNds) :=
      emitChunkedTransposeHW s!"{baseName}_ct" nvW coutExp qConvX 1 (nvW + 1)
    (nvTr, ycVid, wbNds ++ [{ name := s!"{baseName}_conv", op := .conv kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 bPhase?.isSome .none, inputs := cIns, outputs := #[(nvW, { shape := #[1, coutExp, qConvX, 1], dtype := .fp16 })] }] ++ trBackNds)

theorem lowerConvTranspose1D_b3_conv_stage
    {baseName : String} {cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid : Nat}
    {envCur : Env CoreQuantScalar} {x4 wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hCinPos : 0 < cin) (hWinPos : 0 < win) (hCinLe : cin ≤ 65535) (hWinLe : win ≤ 65535)
    (hCExpPos : 0 < cout * sx ∧ cout * sx ≤ 65535)
    (hPX : 1 ≤ kFx0 ∧ kFx0 ≤ 16 ∧ pLF0 < kFx0 ∧ pRF0 < kFx0 ∧ win + pLF0 + pRF0 ≥ kFx0 ∧
      qConvX = win + pLF0 + pRF0 - kFx0 + 1 ∧ 0 < qConvX ∧ qConvX * sx ≤ 65535 ∧
      (!decide ((kFx0 == 2 && pLF0 == 0 && decide (qConvX - 1 + 2 > win)) = true)) = true)
    (hX4Sh : x4.shape = [1, cin, 1, win])
    (hX4Nd : evalNode onnxCoreQuantSem envCur
      { name := s!"{baseName}_x4", op := .reshape #[1, cin, 1, win], inputs := #[xVid],
        outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })] } =
      some (Env.set envCur nextVid (liftFp16Tensor x4))) :
    let convRes := convT1DB3ConvRes baseName cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid wTv bTv?
    ∃ (yConv4 : TensorVal UInt16) (envConv : Env CoreQuantScalar),
      ((kFx0 ≤ 8 ∧
        evalCoreConvVal 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 .none x4
          (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv)
          (bTv?.map (expandConvTransposeBias cout sx)) { shape := #[1, cout * sx, 1, qConvX], dtype := .fp16 } = some [yConv4]) ∨
       (¬(kFx0 ≤ 8) ∧ ∃ xT yT,
          evalTranspose #[0, 1, 3, 2] x4 = some xT ∧
          evalCoreConvVal kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 .none xT
            (mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv)
            (bTv?.map (expandConvTransposeBias cout sx)) { shape := #[1, cout * sx, qConvX, 1], dtype := .fp16 } = some [yT] ∧
          evalTranspose #[0, 1, 3, 2] yT = some yConv4)) ∧
      yConv4.shape = [1, cout * sx, 1, qConvX] ∧
      (∀ idx, isF16NaN (yConv4.data idx) = false) ∧
      nextVid ≤ convRes.1 ∧ convRes.2.1 < convRes.1 ∧
      (∀ nd0 ∈ convRes.2.2, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur convRes.2.2 = some envConv ∧
      envConv convRes.2.1 = some (liftFp16Tensor yConv4) ∧
      (∀ v, v < nextVid → envConv v = envCur v) ∧
      (∀ v, convRes.1 ≤ v → envConv v = envCur v) := by
  intro convRes
  let coutExp := cout * sx
  let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
  let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
  have hBPos : ∀ b, bPhase? = some b → b.shape.all (· > 0) = true := by
    intro b hb; dsimp only [bPhase?] at hb; cases bTv? with
    | none => cases hb
    | some b0 =>
      simp only [Option.map_some, Option.some.injEq] at hb; subst hb
      dsimp [expandConvTransposeBias]; simp [hCExpPos.1]
  by_cases hK8 : kFx0 ≤ 8
  · let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
    have hWPos : wExp.shape.all (· > 0) = true := by
      dsimp [wExp, mkConvTranspose1DPhaseWeight]; simp [hCExpPos.1]; omega
    have hInD : logicalToDims? x4.shape = some { c := cin, h := 1, w := win } := by
      rw [hX4Sh]; unfold logicalToDims?; simp; omega
    have hOutD : logicalToDims? [1, coutExp, 1, qConvX] = some { c := coutExp, h := 1, w := qConvX } := by
      unfold logicalToDims?; dsimp only [coutExp]; simp [hCExpPos.1, hPX.2.2.2.2.2.2.1]
    have hGeomC : checkCoreConvGeom? { c := cin, h := 1, w := win } { c := coutExp, h := 1, w := qConvX }
        1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 = some (0, pLF0, false) := by
      unfold checkCoreConvGeom?
      have hPads : (#[0, pLF0, 0, pRF0] : Array Nat).toList = [0, pLF0, 0, pRF0] := rfl
      rw [hPads]; dsimp only
      have hNotDw : (!(1 == 1 && kFx0 == 1 && 1 == 1 && 1 == 1) && 1 == cin && coutExp == cin && cin > 1) = false := by
        by_cases hc1 : cin = 1; · subst hc1; simp
        · simp [beq_false_of_ne (Ne.symm hc1)]
      have hG1 : (if (1 == 1 && kFx0 == 1 && 1 == 1 && 1 == 1) = true then 1 == 1 && 0 == 0 && pLF0 == 0 && 0 == 0 && pRF0 == 0 else 1 == 1 || 1 == cin && coutExp == cin) = true := by
        by_cases hk1 : kFx0 = 1
        · simp [hk1]; omega
        · simp [beq_false_of_ne hk1]
      have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
      have hOv : (kFx0 == 2 && pLF0 == 0 && decide ((qConvX - 1) * 1 + 2 > win)) = false := by
        have h0 := hPX.2.2.2.2.2.2.2.2
        simp only [Bool.not_eq_true'] at h0
        simpa [Nat.mul_one] using h0
      rw [hNotDw, hG1, hQEq, hOv]
      simp [hPX.1, hK8, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1]
    have hWB : coreConvWBShapeOk wExp bPhase? cin coutExp 1 kFx0 false = true := by
      unfold coreConvWBShapeOk; dsimp [wExp, mkConvTranspose1DPhaseWeight, coutExp]
      simp only [beq_self_eq_true, Bool.true_and]
      cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
    obtain ⟨yc, hEvC, hYCSh, hYCNN⟩ := evalCoreConvVal_exists_none (by rw [hX4Sh]; rfl) hInD hOutD hGeomC hWB
    obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
      evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 1) (envCur := envX4) (wTv := wExp) (bTv? := bPhase?) hWPos hBPos
    let nvW := match bPhase? with | none => nextVid + 2 | some _ => nextVid + 3
    let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 2
    have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
      intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
      dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
    have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
    have hEnvWBX4 : envWB nextVid = some (liftFp16Tensor x4) := (hPresWB nextVid (Nat.lt_succ_self _)).trans (Env.set_eq _ _ _)
    have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := nextVid) (wVid := nextVid + 1)
      (outVid := nvW) (bVid? := bVid?) hEnvB' hBNone' hEnvWBX4 hEnvW hEvC hYCSh
    let envC := Env.set envWB nvW (liftFp16Tensor yc)
    refine ⟨yc, envC, Or.inl ⟨hK8, hEvC⟩, hYCSh, hYCNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]; cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega)
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]; cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega)
    · intro nd0 hM a
      dsimp only [convRes, convT1DB3ConvRes] at hM; simp only [hK8, ↓reduceIte] at hM
      cases bTv? <;> (
        simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with (rfl | rfl | rfl) | rfl <;> (intro h; cases h))
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
      cases bTv? <;> (
        dsimp only [bVid?, bPhase?, nvW, Option.map_none, Option.map_some, Option.isSome] at hCNd hEvWB ⊢
        rw [evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only
        have hWB' : evalNodes onnxCoreQuantSem envX4 _ = some envWB := hEvWB
        dsimp only [evalNodes] at hWB'; rw [hWB']; simp only [Option.bind_some]; rw [hCNd]; rfl)
    · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
      cases bTv? <;> (dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _)
    · intro v hv; have hvN : (v : Nat) < nextVid := hv
      cases bTv? <;> (
        dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some] at *
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
    · intro v hv
      dsimp only [convRes, convT1DB3ConvRes] at hv; simp only [hK8, ↓reduceIte] at hv
      cases bTv? <;> (
        dsimp only [envC, nvW, bPhase?, Option.map_none, Option.map_some] at *
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
        exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)))
  · obtain ⟨xT, hEvXT, hXTSh, _⟩ := evalTranspose_0132_exists hCinPos (by decide : 0 < 1) hWinPos hX4Sh
    have hXTNd := evalNode_transpose_step (nodeName := s!"{baseName}_xt") (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur _ _) hEvXT hXTSh
    let envXT := Env.set envX4 (nextVid + 1) (liftFp16Tensor xT)
    let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
    have hWPos : wExp.shape.all (· > 0) = true := by
      dsimp [wExp, mkConvTranspose1DPhaseWeight]; simp [hCExpPos.1]; omega
    have hInD : logicalToDims? xT.shape = some { c := cin, h := win, w := 1 } := by
      rw [hXTSh]; unfold logicalToDims?; simp; omega
    have hOutD : logicalToDims? [1, coutExp, qConvX, 1] = some { c := coutExp, h := qConvX, w := 1 } := by
      unfold logicalToDims?; dsimp only [coutExp]; simp [hCExpPos.1, hPX.2.2.2.2.2.2.1]
    have hGeomC : checkCoreConvGeom? { c := cin, h := win, w := 1 } { c := coutExp, h := qConvX, w := 1 }
        kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 = some (pLF0, 0, false) := by
      unfold checkCoreConvGeom?
      have hPads : (#[pLF0, 0, pRF0, 0] : Array Nat).toList = [pLF0, 0, pRF0, 0] := rfl
      rw [hPads]; dsimp only
      have hNe1 : (kFx0 == 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (kFx0 == 2) = false := beq_false_of_ne (by omega)
      have hNotDw : (!(kFx0 == 1 && 1 == 1 && 1 == 1 && 1 == 1) && 1 == cin && coutExp == cin && cin > 1) = false := by
        by_cases hc1 : cin = 1; · subst hc1; simp
        · simp [beq_false_of_ne (Ne.symm hc1)]
      have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
      rw [hNotDw, hNe1, hNe2, hQEq]
      simp [hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1]
    have hWB : coreConvWBShapeOk wExp bPhase? cin coutExp kFx0 1 false = true := by
      unfold coreConvWBShapeOk; dsimp [wExp, mkConvTranspose1DPhaseWeight, coutExp]
      simp only [beq_self_eq_true, Bool.true_and]
      cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
    obtain ⟨yT, hEvC, hYTSh, hYTNN⟩ := evalCoreConvVal_exists_none (by rw [hXTSh]; rfl) hInD hOutD hGeomC hWB
    obtain ⟨yc, hEvYC, hYCSh, hYCNN⟩ := evalTranspose_0132_exists hCExpPos.1 hPX.2.2.2.2.2.2.1 (by decide : 0 < 1) hYTSh
    obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
      evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 2) (envCur := envXT) (wTv := wExp) (bTv? := bPhase?) hWPos hBPos
    let nvW := match bPhase? with | none => nextVid + 3 | some _ => nextVid + 4
    let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 3
    have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
      intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
      dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
    have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
    have hEnvWBXT : envWB (nextVid + 1) = some (liftFp16Tensor xT) := (hPresWB (nextVid + 1) (by omega)).trans (Env.set_eq _ _ _)
    have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := nextVid + 1) (wVid := nextVid + 2)
      (outVid := nvW) (bVid? := bVid?) hEnvB' hBNone' hEnvWBXT hEnvW hEvC hYTSh
    let envYT := Env.set envWB nvW (liftFp16Tensor yT)
    cases hETr : emitChunkedTransposeHW s!"{baseName}_ct" nvW coutExp qConvX 1 (nvW + 1) with
    | mk nvTr pairTr =>
      cases pairTr with
      | mk ycVid trBackNds =>
        obtain ⟨envTrMid, hNvTrEq, hLeTr, hNoLutTr, hEvTrBack, hPresTr, hHiTr⟩ :=
          emitChunkedTransposeHW_sim hETr hCExpPos.1 hPX.2.2.2.2.2.2.1 (by decide : 0 < 1)
            (Nat.lt_succ_self nvW) (Env.set_eq envWB nvW _) hYTSh hEvYC
        let envC := Env.set envTrMid ycVid (liftFp16Tensor yc)
        refine ⟨yc, envC, Or.inr ⟨hK8, xT, yT, hEvXT, hEvC, hEvYC⟩, hYCSh, hYCNN hYTNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hLeTr hNvTrEq ⊢; rw [hETr]; dsimp only; omega)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hNvTrEq ⊢; rw [hETr]; dsimp only; exact hNvTrEq ▸ Nat.lt_succ_self _)
        · intro nd0 hM a
          dsimp only [convRes, convT1DB3ConvRes] at hM; simp only [hK8, ↓reduceIte] at hM
          cases bTv? <;> (
            dsimp only [bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr hM
            rw [hETr] at hM
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with ((rfl | rfl | rfl | rfl) | rfl) | hT
            all_goals first | (intro h; cases h) | exact hNoLutTr nd0 hT a)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (
            dsimp only [bVid?, bPhase?, nvW, coutExp, Option.map_none, Option.map_some, Option.isSome] at hETr hCNd hEvWB hEvTrBack ⊢
            rw [hETr]; dsimp only
            rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; rw [hXTNd]; dsimp only
            have hWB' : evalNodes onnxCoreQuantSem envXT _ = some envWB := hEvWB
            dsimp only [evalNodes] at hWB'; rw [hWB']; simp only [Option.bind_some]
            rw [hCNd]; simp only [Option.bind_some]; exact hEvTrBack)
        · dsimp only [convRes, convT1DB3ConvRes]; simp only [hK8, ↓reduceIte]
          cases bTv? <;> (dsimp only [envC, bPhase?, nvW, coutExp, Option.map_none, Option.map_some] at hETr ⊢; rw [hETr]; dsimp only; exact Env.set_eq _ _ _)
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          cases bTv? <;> (
            dsimp only [envC, envYT, nvW, bPhase?, Option.map_none, Option.map_some] at hLeTr hPresTr hPresWB ⊢
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresTr v (by omega),
              Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
            dsimp only [envXT, envX4]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)])
        · intro v hv
          dsimp only [convRes, convT1DB3ConvRes] at hv; simp only [hK8, ↓reduceIte] at hv
          cases bTv? <;> (
            dsimp only [envC, envYT, nvW, coutExp, bPhase?, Option.map_none, Option.map_some] at hETr hLeTr hNvTrEq hHiTr hHiWB hv ⊢
            rw [hETr] at hv; dsimp only at hv
            have hvN : nvTr ≤ (v : Nat) := hv
            have hYcLtV : ycVid < v := Nat.lt_of_lt_of_le (hNvTrEq ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYcLtV), hHiTr v (Nat.le_of_lt hYcLtV),
              Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
            dsimp only [envXT, envX4]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))])

@[expose]
def convT1DB3FlatRes (flatName : String) (y4TrVid cout qConvX sx nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, qConvX * sx] nextVid

private theorem lowerConvTranspose1D_b3_flat_step
    {flatName : String} {y4TrVid cout qConvX sx nextVid : Nat}
    {envTr : Env CoreQuantScalar} {y4Tr y3Full : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hQPos : 0 < qConvX) (hSxPos : 0 < sx)
    (hVidLt : y4TrVid < nextVid)
    (hEnvTr : envTr y4TrVid = some (liftFp16Tensor y4Tr))
    (hY4TrSh : y4Tr.shape = [1, cout, qConvX, sx])
    (hEvFull : evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full)
    (_hY3Sh : y3Full.shape = [1, cout, qConvX * sx]) :
    let res := convT1DB3FlatRes flatName y4TrVid cout qConvX sx nextVid
    ∃ envFull : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nextVid ≤ res.2.1 ∧
      (∀ nd ∈ res.2.2, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envTr res.2.2 = some envFull ∧
      envFull res.2.1 = some (liftFp16Tensor y3Full) ∧
      (∀ v, v < nextVid → envFull v = envTr v) ∧
      (∀ v, res.1 ≤ v → envFull v = envTr v) := by
  dsimp only [convT1DB3FlatRes]
  cases hEm : emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, qConvX * sx] nextVid with
  | mk nvF rest =>
    cases rest with
    | mk outF ndsF =>
      obtain ⟨envMid, hNvEq, hLe, hNoLut, hEvNds, hPres, hHi⟩ :=
        emitFlattenHWScalable_sim hEm hCoutPos hQPos hSxPos (Or.inl rfl) hVidLt hEnvTr hY4TrSh hEvFull
      refine ⟨Env.set envMid outF (liftFp16Tensor y3Full), hNvEq, hLe, hNoLut, hEvNds, Env.set_eq _ _ _, ?_, ?_⟩
      · intro v hv
        have hvN : (v : Nat) < nextVid := hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPres v hvN
      · intro v hv
        have hvN : nvF ≤ (v : Nat) := hv
        have hOutLt : outF < v := Nat.lt_of_lt_of_le (hNvEq ▸ Nat.lt_succ_self _) hvN
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt)]; exact hHi v (Nat.le_of_lt hOutLt)

theorem lowerConvTranspose1D_b3_casw_tail
    {baseName : String} {nextVid nvConv yConv4Vid cout sx qConvX outW nv1 outVid : Nat}
    {outSh : List Nat} {convNds nds : List (IRNode CoreOp)}
    {envCur envConv : Env CoreQuantScalar} {yConv4 : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hSxPos : 0 < sx) (hQPos : 0 < qConvX)
    (hOutWPos : 0 < outW) (hOutWLe : outW ≤ qConvX * sx)
    (hLeConv : nextVid ≤ nvConv)
    (hNoLutConv : ∀ nd0 ∈ convNds, ∀ a, nd0.op ≠ .lut a)
    (hEvConvNds : evalNodes onnxCoreQuantSem envCur convNds = some envConv)
    (hEnvConv : envConv yConv4Vid = some (liftFp16Tensor yConv4))
    (hPresConv : ∀ v, v < nextVid → envConv v = envCur v)
    (hHiConv : ∀ v, nvConv ≤ v → envConv v = envCur v)
    (hYC4Sh : yConv4.shape = [1, cout * sx, 1, qConvX])
    (hYC4NN : ∀ idx, isF16NaN (yConv4.data idx) = false)
    (hTail :
      let inter := emitPhaseInterleaveCasW baseName nvConv cout sx qConvX outW (nvConv + 1)
      inter.1 = nv1 ∧ inter.2.1 = outVid ∧ [1, cout, outW] = outSh ∧
      convNds ++ [{
        name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX],
        inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })]
      }] ++ inter.2.2 = nds) :
    ∃ (yOut y4Ph y4Tr y3Full : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph ∧
      evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr ∧
      evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full ∧
      (((qConvX * sx == outW) = true ∧ y3Full = yOut) ∨
       ((qConvX * sx == outW) = false ∧ evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full = some yOut)) ∧
      yOut.shape = [1, cout, outW] ∧
      outSh = [1, cout, outW] ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor yOut) ∧
      (∀ idx, isF16NaN (yOut.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  let phaseW := qConvX * sx
  have hPosPh : ([1, cout, sx, qConvX] : List Nat).all (· > 0) = true := by simp [hCoutPos, hSxPos, hQPos]
  have hProdPh : shapeProd [1, cout, sx, qConvX] = shapeProd yConv4.shape := by
    rw [hYC4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  let y4Ph : TensorVal UInt16 := { shape := [1, cout, sx, qConvX], data := fun idx => yConv4.data ⟨idx.val, hProdPh ▸ idx.isLt⟩ }
  have hEvPh : evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph := evalReshape_exact hPosPh hProdPh
  have hPhNd := evalNode_reshape_step (nodeName := s!"{baseName}_ph_r") (inVid := yConv4Vid) (outVid := nvConv) hEnvConv hEvPh rfl
  obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrNN⟩ := evalTranspose_0132_exists hCoutPos hSxPos hQPos (rfl : y4Ph.shape = [1, cout, sx, qConvX])
  have hPosFull : ([1, cout, phaseW] : List Nat).all (· > 0) = true := by
    simp [hCoutPos, phaseW, Nat.mul_pos hQPos hSxPos]
  have hProdFull : shapeProd [1, cout, phaseW] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp [phaseW, shapeProd, Nat.one_mul, Nat.mul_one]
  let y3Full : TensorVal UInt16 := { shape := [1, cout, phaseW], data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩ }
  have hEvFull : evalReshape #[1, cout, phaseW] y4Tr = some y3Full := evalReshape_exact hPosFull hProdFull
  have hY3FullNN : ∀ idx, isF16NaN (y3Full.data idx) = false := fun idx => hY4TrNN (fun j => hYC4NN _) _
  dsimp only at hTail
  cases hInter : emitPhaseInterleaveCasW baseName nvConv cout sx qConvX outW (nvConv + 1) with
  | mk nvOut pairO =>
    cases pairO with
    | mk outVidO interNds =>
      rw [hInter] at hTail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTail
      by_cases hEqW : (phaseW == outW) = true
      · have hPW : phaseW = outW := beq_iff_eq.mp hEqW
        have hInterSim := emitPhaseInterleaveCasW_sim (baseName := baseName)
          hCoutPos hSxPos hQPos hOutWPos hOutWLe
          (Nat.lt_succ_self nvConv) (Env.set_eq envConv nvConv _) rfl hEvTr hEvFull (Or.inl ⟨hPW, rfl⟩)
        rw [hInter] at hInterSim
        obtain ⟨envOut, hNvOutEq, hLeOut, hNoLutOut, hEvOutNds, hEnvOut, hPresOut, hHiOut⟩ := hInterSim
        refine ⟨y3Full, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inl ⟨hEqW, rfl⟩,
          by dsimp [y3Full]; rw [hPW], rfl, by omega, by omega, ?_, ?_, hEnvOut, hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | rfl) | hI
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · exact hNoLutOut nd0 hI a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; exact hEvOutNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          rw [hPresOut v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresConv v hvN
        · intro v hv; have hvN : nvOut ≤ (v : Nat) := hv
          rw [hHiOut v hvN, Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiConv v (by omega)
      · have hEqWF := Bool.eq_false_iff.mpr hEqW
        have hPWNe : phaseW ≠ outW := fun h => hEqW (beq_iff_eq.mpr h)
        obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
          evalSlice_prefix3D_exists hCoutPos hOutWPos hOutWLe (rfl : y3Full.shape = [1, cout, phaseW])
        have hInterSim := emitPhaseInterleaveCasW_sim (baseName := baseName)
          hCoutPos hSxPos hQPos hOutWPos hOutWLe
          (Nat.lt_succ_self nvConv) (Env.set_eq envConv nvConv _) rfl hEvTr hEvFull (Or.inr ⟨hPWNe, hEvSl⟩)
        rw [hInter] at hInterSim
        obtain ⟨envOut, hNvOutEq, hLeOut, hNoLutOut, hEvOutNds, hEnvOut, hPresOut, hHiOut⟩ := hInterSim
        refine ⟨ySl, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inr ⟨hEqWF, hEvSl⟩,
          hYSlSh, rfl, by omega, by omega, ?_, ?_, hEnvOut, hYSlNN hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | rfl) | hI
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · exact hNoLutOut nd0 hI a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; exact hEvOutNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv
          rw [hPresOut v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresConv v hvN
        · intro v hv; have hvN : nvOut ≤ (v : Nat) := hv
          rw [hHiOut v hvN, Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiConv v (by omega)

theorem lowerConvTranspose1D_b3_fallback_tail
    {baseName : String} {nextVid nvConv yConv4Vid cout sx qConvX outW nv1 outVid : Nat}
    {outSh : List Nat} {convNds nds : List (IRNode CoreOp)}
    {envCur envConv : Env CoreQuantScalar} {yConv4 : TensorVal UInt16}
    (hCoutPos : 0 < cout) (hSxPos : 0 < sx) (hQPos : 0 < qConvX)
    (hOutWPos : 0 < outW) (hOutWLe : outW ≤ qConvX * sx)
    (hLeConv : nextVid ≤ nvConv)
    (hNoLutConv : ∀ nd0 ∈ convNds, ∀ a, nd0.op ≠ .lut a)
    (hEvConvNds : evalNodes onnxCoreQuantSem envCur convNds = some envConv)
    (hEnvConv : envConv yConv4Vid = some (liftFp16Tensor yConv4))
    (hPresConv : ∀ v, v < nextVid → envConv v = envCur v)
    (hHiConv : ∀ v, nvConv ≤ v → envConv v = envCur v)
    (hYC4Sh : yConv4.shape = [1, cout * sx, 1, qConvX])
    (hYC4NN : ∀ idx, isF16NaN (yConv4.data idx) = false)
    (hTail :
      ((qConvX * sx == outW) = true ∧
        let flat := convT1DB3FlatRes baseName (nvConv + 1) cout qConvX sx (nvConv + 2)
        flat.1 = nv1 ∧ flat.2.1 = outVid ∧ [1, cout, outW] = outSh ∧
        convNds ++ [
          { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
          { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
        ] ++ flat.2.2 = nds) ∨
      ((qConvX * sx == outW) = false ∧
        let flat := convT1DB3FlatRes s!"{baseName}_ph_u" (nvConv + 1) cout qConvX sx (nvConv + 2)
        flat.1 + 1 = nv1 ∧ flat.1 = outVid ∧ [1, cout, outW] = outSh ∧
        convNds ++ [
          { name := s!"{baseName}_ph_r", op := .reshape #[1, cout, sx, qConvX], inputs := #[yConv4Vid], outputs := #[(nvConv, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })] },
          { name := s!"{baseName}_ph_t", op := .transpose #[0, 1, 3, 2], inputs := #[nvConv], outputs := #[(nvConv + 1, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })] }
        ] ++ flat.2.2 ++ [
          { name := baseName, op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1], inputs := #[flat.2.1], outputs := #[(flat.1, { shape := #[1, cout, outW], dtype := .fp16 })] }
        ] = nds)) :
    ∃ (yOut y4Ph y4Tr y3Full : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph ∧
      evalTranspose #[0, 1, 3, 2] y4Ph = some y4Tr ∧
      evalReshape #[1, cout, qConvX * sx] y4Tr = some y3Full ∧
      (((qConvX * sx == outW) = true ∧ y3Full = yOut) ∨
       ((qConvX * sx == outW) = false ∧ evalSlice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1] y3Full = some yOut)) ∧
      yOut.shape = [1, cout, outW] ∧
      outSh = [1, cout, outW] ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor yOut) ∧
      (∀ idx, isF16NaN (yOut.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  let phaseW := qConvX * sx
  have hPosPh : ([1, cout, sx, qConvX] : List Nat).all (· > 0) = true := by simp [hCoutPos, hSxPos, hQPos]
  have hProdPh : shapeProd [1, cout, sx, qConvX] = shapeProd yConv4.shape := by
    rw [hYC4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  let y4Ph : TensorVal UInt16 := { shape := [1, cout, sx, qConvX], data := fun idx => yConv4.data ⟨idx.val, hProdPh ▸ idx.isLt⟩ }
  have hEvPh : evalReshape #[1, cout, sx, qConvX] yConv4 = some y4Ph := evalReshape_exact hPosPh hProdPh
  have hPhNd := evalNode_reshape_step (nodeName := s!"{baseName}_ph_r") (inVid := yConv4Vid) (outVid := nvConv) hEnvConv hEvPh rfl
  let envPh := Env.set envConv nvConv (liftFp16Tensor y4Ph)
  obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrNN⟩ := evalTranspose_0132_exists hCoutPos hSxPos hQPos (rfl : y4Ph.shape = [1, cout, sx, qConvX])
  have hTrNd := evalNode_transpose_step (nodeName := s!"{baseName}_ph_t") (inVid := nvConv) (outVid := nvConv + 1) (Env.set_eq envConv _ _) hEvTr hY4TrSh
  let envTr := Env.set envPh (nvConv + 1) (liftFp16Tensor y4Tr)
  have hPosFull : ([1, cout, phaseW] : List Nat).all (· > 0) = true := by
    simp [hCoutPos, phaseW, Nat.mul_pos hQPos hSxPos]
  have hProdFull : shapeProd [1, cout, phaseW] = shapeProd y4Tr.shape := by
    rw [hY4TrSh]; simp [phaseW, shapeProd, Nat.one_mul, Nat.mul_one]
  let y3Full : TensorVal UInt16 := { shape := [1, cout, phaseW], data := fun idx => y4Tr.data ⟨idx.val, hProdFull ▸ idx.isLt⟩ }
  have hEvFull : evalReshape #[1, cout, phaseW] y4Tr = some y3Full := evalReshape_exact hPosFull hProdFull
  have hY3FullNN : ∀ idx, isF16NaN (y3Full.data idx) = false := fun idx => hY4TrNN (fun j => hYC4NN _) _
  rcases hTail with ⟨hEqW, hEqs⟩ | ⟨hEqWF, hEqs⟩
  · dsimp only [convT1DB3FlatRes] at hEqs
    cases hFlat : emitFlattenHWScalable baseName (nvConv + 1) cout qConvX sx [1, cout, phaseW] (nvConv + 2) with
    | mk nvFlat pairF =>
      cases pairF with
      | mk y3FullVid flatNds =>
        rw [hFlat] at hEqs; dsimp only at hEqs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqs
        obtain ⟨envMid, hNvFlatEq, hLeFlat, hNoLutFlat, hEvFlatNds, hPresFlat, hHiFlat⟩ :=
          emitFlattenHWScalable_sim hFlat hCoutPos hQPos hSxPos (Or.inl rfl)
            (Nat.lt_succ_self (nvConv + 1)) (Env.set_eq envPh _ _) hY4TrSh hEvFull
        let envFull := Env.set envMid y3FullVid (liftFp16Tensor y3Full)
        have hPW : phaseW = outW := beq_iff_eq.mp hEqW
        refine ⟨y3Full, y4Ph, y4Tr, y3Full, envFull, hEvPh, hEvTr, hEvFull, Or.inl ⟨hEqW, rfl⟩,
          by dsimp [y3Full]; rw [hPW], rfl, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with (hC | (rfl | rfl)) | hF
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · intro h; cases h
          · exact hNoLutFlat nd0 hF a
        · rw [evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; dsimp only; rw [hTrNd]; simp only [Option.bind_some]; exact hEvFlatNds
        · intro v hv; have hvN : (v : Nat) < nextVid := hv; dsimp only [envFull]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresFlat v (by omega)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
          exact hPresConv v hvN
        · intro v hv; have hvN : nvFlat ≤ (v : Nat) := hv; dsimp only [envFull]
          have hOutLt : y3FullVid < v := Nat.lt_of_lt_of_le (hNvFlatEq ▸ Nat.lt_succ_self _) hvN
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt), hHiFlat v (Nat.le_of_lt hOutLt)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiConv v (by omega)
  · dsimp only [convT1DB3FlatRes] at hEqs
    cases hFlat : emitFlattenHWScalable s!"{baseName}_ph_u" (nvConv + 1) cout qConvX sx [1, cout, phaseW] (nvConv + 2) with
    | mk nvFlat pairF =>
      cases pairF with
      | mk y3FullVid flatNds =>
        rw [hFlat] at hEqs; dsimp only at hEqs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqs
        obtain ⟨envMid, hNvFlatEq, hLeFlat, hNoLutFlat, hEvFlatNds, hPresFlat, hHiFlat⟩ :=
          emitFlattenHWScalable_sim hFlat hCoutPos hQPos hSxPos (Or.inl rfl)
            (Nat.lt_succ_self (nvConv + 1)) (Env.set_eq envPh _ _) hY4TrSh hEvFull
        let envFull := Env.set envMid y3FullVid (liftFp16Tensor y3Full)
        obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
          evalSlice_prefix3D_exists hCoutPos hOutWPos hOutWLe (rfl : y3Full.shape = [1, cout, phaseW])
        have hSlNd := evalNode_slice_step (nodeName := baseName) (inVid := y3FullVid) (outVid := nvFlat)
          (Env.set_eq envMid y3FullVid _) hEvSl hYSlSh
        let envOut := Env.set envFull nvFlat (liftFp16Tensor ySl)
        refine ⟨ySl, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, Or.inr ⟨hEqWF, hEvSl⟩,
          hYSlSh, rfl, by omega, Nat.lt_succ_self _, ?_, ?_, Env.set_eq _ _ _, hYSlNN hY3FullNN, ?_, ?_⟩
        · intro nd0 hM a; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with ((hC | (rfl | rfl)) | hF) | rfl
          · exact hNoLutConv nd0 hC a
          · intro h; cases h
          · intro h; cases h
          · exact hNoLutFlat nd0 hF a
          · intro h; cases h
        · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEvConvNds]; simp only [Option.bind_some, evalNodes]
          rw [hPhNd]; dsimp only; rw [hTrNd]; simp only [Option.bind_some]; rw [hEvFlatNds]; simp only [Option.bind_some, hSlNd]; rfl
        · intro v hv; have hvN : (v : Nat) < nextVid := hv; dsimp only [envOut, envFull]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresFlat v (by omega)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
          exact hPresConv v hvN
        · intro v hv; have hvN : nvFlat + 1 ≤ (v : Nat) := hv; dsimp only [envOut, envFull]
          have hNvLt : nvFlat < v := Nat.lt_of_succ_le hvN
          have hOutLt : y3FullVid < v := Nat.lt_trans (hNvFlatEq ▸ Nat.lt_succ_self y3FullVid) hNvLt
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hNvLt), Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt),
            hHiFlat v (Nat.le_of_lt hOutLt)]
          dsimp only [envTr, envPh]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiConv v (by omega)


end Vane.Proofs.E2E
