module
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimDenseConvT2D
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimDenseConvT1D
import Vane.Proofs.E2E.SimDenseConvT1DB3
import Vane.Proofs.E2E.SimDenseConvT1DCanon
import Vane.Proofs.E2E.SimDenseConvT1DCanon4
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimExtendedRuntime.State
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimDenseConvT1DSim.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

set_option maxHeartbeats 800000 in
private theorem lowerConvTranspose1D_sim
    {baseName : String} {attrs : OnnxConvTransposeAttrs}
    {xVid nextVid nv1 outVid : Nat} {xShape outSh : List Nat}
    {nds : List (IRNode CoreOp)} {envCur : Env CoreQuantScalar}
    {x wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hStep : lowerConvTranspose1D baseName attrs xVid xShape wTv bTv? nextVid = .ok (nv1, outVid, outSh, nds))
    (hXLt : xVid < nextVid)
    (hXSh : x.shape = xShape)
    (hXEnv : envCur xVid = some (liftFp16Tensor x)) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalOnnxConvTranspose1D attrs x wTv bTv? = .ok y ∧
      y.shape = outSh ∧
      outSh.length = 3 ∧
      (onnxShapeToDims? outSh).isSome = true ∧
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      (∀ idx, isF16NaN (y.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold lowerConvTranspose1D at hStep
  have ⟨cin, win, cinW, coutPerG, kW, hX3, hW3⟩ :
      ∃ cin win cinW coutPerG kW, xShape = [1, cin, win] ∧ wTv.shape = [cinW, coutPerG, kW] := by
    split at hStep
    · exact ⟨_, _, _, _, _, rfl, ‹_›⟩
    · simp only [throw, throwThe, MonadExceptOf.throw] at hStep; cases hStep
  simp only [hX3, hW3] at hStep
  · obtain ⟨hPos, h1⟩ := except_ite_throw_any hStep
    obtain ⟨hLim, h2⟩ := except_ite_throw_any h1
    obtain ⟨hCinW, h3⟩ := except_ite_throw_any h2
    obtain ⟨⟨sx, opX, padX?, osX?⟩, hVal, h12⟩ := except_bind_ok h3; dsimp only at h12
    obtain ⟨⟨outW, pL_orig, pR_orig⟩, hGeomX, h13⟩ := except_bind_ok h12; dsimp only at h13
    obtain ⟨hOutLim, h14⟩ := except_ite_prop_throw_any h13
    obtain ⟨⟨kFx0, pLF0, pRF0, qConvX⟩, hPolyX, h15⟩ := except_bind_ok h14; dsimp only at h15
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hPos hLim
    have hCinEq : cinW = cin := by simpa [bne_eq_false_iff_eq] using hCinW
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    have hCoutPos : 0 < cout := (validateConvTranspose1DAttrs_ok hVal).1.1
    have hCoutLe : cout ≤ 65535 := (validateConvTranspose1DAttrs_ok hVal).1.2
    have hGrpCases0 : attrs.group?.getD 1 = 1 ∨ (attrs.group?.getD 1 = cin ∧ coutPerG * attrs.group?.getD 1 = cin) :=
      (validateConvTranspose1DAttrs_ok hVal).2.1
    have hGrpCases : groups = 1 ∨ (groups = cin ∧ cout = cin) := hGrpCases0
    have hSxPos : 0 < sx ∧ sx ≤ 128 := (validateConvTranspose1DAttrs_ok hVal).2.2.1
    have hOutWPos := resolveOnnxConvTransposeAxisGeom_pos hGeomX
    have hPX := resolveConvTransposePolyphaseAxis_props hSxPos.1 hOutWPos hPolyX
    let isDw := groups == cin && cout == cin && cin > 1
    have hOutDims : (onnxShapeToDims? [1, cout, outW]).isSome = true := by
      unfold onnxShapeToDims? logicalToDims?; simp [hOutWPos, hCoutPos]
    have hPosB : (cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hLimB : (decide (cin > 65535) || decide (win > 65535)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hCanon := (evalOnnxConvTranspose1D_canon_123 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal).trans
      (evalOnnxConvTranspose1D_canon_4 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal)
    let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
    have hBPos : ∀ b, bPhase? = some b → b.shape.all (· > 0) = true := by
      intro b hb; dsimp only [bPhase?] at hb; cases bTv? with
      | none => cases hb
      | some b0 =>
        simp only [Option.map_some, Option.some.injEq] at hb; subst hb
        dsimp [expandConvTransposeBias]
        have : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
        simp [this]
    have hPhaseWPos : 0 < qConvX * sx := Nat.mul_pos hPX.2.2.2.2.2.2.1 hSxPos.1
    by_cases hS12 : (sx == 1 || sx == 2) = true
    · -- Stride 1 or 2
      simp only [hS12, ↓reduceIte] at h15
      have hSx12 : sx = 1 ∨ sx = 2 := by simp only [Bool.or_eq_true, beq_iff_eq] at hS12; exact hS12
      let kTuple := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let kFx := kTuple.1
      let pLF := kTuple.2.1
      let pRF := kTuple.2.2
      let cinWPhase := if isDw then 1 else cin
      let phaseW := qConvX * sx
      have hXAdj : 1 ≤ kFx ∧ kFx ≤ 16 ∧ pLF < kFx ∧ pRF < kFx ∧ win + pLF + pRF ≥ kFx ∧
          (win + pLF + pRF - kFx) / 1 + 1 = qConvX ∧
          (kFx == 2 && pLF == 0 && decide ((qConvX - 1) * 1 + 2 > win)) = false := by
        by_cases hBump : (isDw && kFx0 == 1) = true
        · have hX0 : kFx0 = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hBump; exact hBump.2
          have hp0 : pLF0 = 0 ∧ pRF0 = 0 := by omega
          dsimp [kFx, pLF, pRF, kTuple]; simp only [hBump, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by simp⟩
          have := hPX.2.2.2.2.2.1; rw [hX0, hp0.1, hp0.2] at this; omega
        · have hBF := Bool.eq_false_iff.mpr hBump
          dsimp [kFx, pLF, pRF, kTuple]; simp only [hBF, Bool.false_eq_true, ↓reduceIte]
          have hQEq : (win + pLF0 + pRF0 - kFx0) / 1 + 1 = qConvX := by omega
          rw [hQEq]
          refine ⟨hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1, rfl, ?_⟩
          have hOv0 := hPX.2.2.2.2.2.2.2.2.2
          simp only [Bool.not_eq_true'] at hOv0
          simpa [Nat.mul_one] using hOv0
      have hGrpOk2 : (if (1 == 1 && kFx == 1 && 1 == 1 && 1 == 1) = true then
          groups == 1 && 0 == 0 && pLF == 0 && 0 == 0 && pRF == 0
          else groups == 1 || groups == cin && cout == cin) = true := by
        by_cases h1 : kFx = 1
        · have hNotDw : isDw = false := by
            cases hD : isDw with
            | false => rfl
            | true =>
              dsimp [kFx, kTuple] at h1
              by_cases hX0 : kFx0 = 1
              · simp [hD, hX0] at h1
              · simp [hD, beq_false_of_ne hX0] at h1; omega
          have hG1 : groups = 1 := by
            rcases hGrpCases with h | ⟨h1', h2'⟩
            · exact h
            · by_cases hc1 : cin = 1
              · omega
              · have : isDw = true := by dsimp [isDw]; rw [h1', h2']; simp; omega
                rw [this] at hNotDw; cases hNotDw
          simp [h1, hG1]; omega
        · simp only [beq_false_of_ne h1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rcases hGrpCases with h | ⟨h1', h2'⟩
          · simp [h]
          · simp [h1', h2']
      have hIsDwEq : (!(1 == 1 && kFx == 1 && 1 == 1 && 1 == 1) && groups == cin && cout == cin && cin > 1) = isDw := by
        by_cases hd : isDw = true
        · have hNe1 : (kFx == 1) = false := by
            dsimp [kFx, kTuple]; by_cases hX0 : kFx0 = 1
            · simp [hd, hX0]
            · simp [hd, beq_false_of_ne hX0]
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = true := hd
          rw [hd]; simp only [Bool.and_assoc] at hd' ⊢
          simp [hNe1, hd']
        · have hdF := Bool.eq_false_iff.mpr hd
          have hd' : (groups == cin && cout == cin && decide (cin > 1)) = false := hdF
          rw [hdF]; simp only [Bool.and_assoc] at hd' ⊢
          simp [hd']
      by_cases hK8 : kFx ≤ 8
      · -- Branch 1: sx ∈ {1, 2}, kFx ≤ 8 (direct 3D phaseConv)
        have hK8' : (if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8 := hK8
        simp only [hK8', ↓reduceIte] at h15
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false wTv
        have hWPos : wPhase.shape.all (· > 0) = true := by
          dsimp [wPhase, mkConvTranspose1DPhaseWeight]
          have h1 : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
          have h2 : 0 < cinWPhase := by dsimp [cinWPhase]; split <;> omega
          simp [h1, h2]; omega
        have hInD : logicalToDims? x.shape = some { c := cin, h := 1, w := win } := by
          rw [hXSh, hX3]; unfold logicalToDims?; simp; omega
        have hOutD : logicalToDims? [1, cout, phaseW] = some { c := cout, h := 1, w := phaseW } := by
          unfold logicalToDims?; dsimp only [phaseW]; simp [hCoutPos, hPhaseWPos]
        have hPair : phaseConvShapePairOk x.shape [1, cout, phaseW] 1 1 #[0, pLF, 0, pRF] 1 = true := by
          rw [hXSh, hX3]; rfl
        have hGeomPC : checkCorePhaseConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := phaseW }
            1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 = some (0, pLF, isDw) := by
          unfold checkCorePhaseConvGeom?
          have hPads : (#[0, pLF, 0, pRF] : Array Nat).toList = [0, pLF, 0, pRF] := rfl
          rw [hPads]; dsimp only
          rw [hIsDwEq, hGrpOk2, hXAdj.2.2.2.2.2.1, hXAdj.2.2.2.2.2.2]
          simp [hXAdj.1, hK8, hSx12, hXAdj.2.2.1, hXAdj.2.2.2.1, hXAdj.2.2.2.2.1, phaseW, hPX.2.2.2.2.2.2.2.1]
        have hWB : corePhaseConvWBShapeOk wPhase bPhase? cin cout 1 kFx sx 1 isDw = true := by
          unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkConvTranspose1DPhaseWeight, cinWPhase]
          simp only [Nat.mul_one, beq_self_eq_true, Bool.true_and]
          cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
        obtain ⟨yFull, hEvPC, hYFullSh, hYFullNN⟩ :=
          evalCorePhaseConvVal_exists_none (edgePad := false) hPair hInD hOutD hGeomPC hWB
        obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
          evalWBConstNodes_sim (baseName := baseName) (nv := nextVid) (envCur := envCur) (wTv := wPhase) (bTv? := bPhase?) hWPos hBPos
        let nv1WB := match bPhase? with | none => nextVid + 1 | some _ => nextVid + 2
        let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 1
        have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
          intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
          dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
        have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
        have hEnvWBX : envWB xVid = some (liftFp16Tensor x) := (hPresWB xVid hXLt).trans hXEnv
        have hPCNd := evalNode_phaseConv_step
          (nodeName := if phaseW == outW then baseName else s!"{baseName}_pc")
          (xVid := xVid) (wVid := nextVid) (outVid := nv1WB) (bVid? := bVid?)
          hEnvB' hBNone' hEnvWBX hEnvW hEvPC hYFullSh
        let envPC := Env.set envWB nv1WB (liftFp16Tensor yFull)
        by_cases hEqW : (phaseW == outW) = true
        · have hEqW' : (qConvX * sx == outW) = true := hEqW
          simp only [hEqW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
          have hPW : phaseW = outW := beq_iff_eq.mp hEqW
          refine ⟨yFull, envPC,
            hCanon.trans (evalOnnxConvTranspose1D_of_a4_b1 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvPC (Or.inl ⟨hEqW, rfl⟩)),
            by rw [hYFullSh, hPW], rfl, hOutDims,
            by cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega),
            Nat.lt_succ_self _, ?_, ?_,
            by cases bTv? <;> (dsimp only [envPC, nv1WB, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _),
            hYFullNN, ?_, ?_⟩
          · intro nd0 hM a
            cases bTv? <;> (
              simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
              rcases hM with (rfl | rfl) | rfl | rfl <;> (intro h; cases h))
          · cases bTv? <;> (
              simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqW, ↓reduceIte] at hPCNd hEvWB ⊢
              rw [evalNodes_append, hEvWB]; simp only [Option.bind_some, evalNodes]; rw [hPCNd]; rfl)
          · intro v hv
            cases bTv? <;> (dsimp only [bPhase?, Option.map_none, Option.map_some, envPC, nv1WB] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]; exact hPresWB v hv)
          · intro v hv
            cases bTv? <;> (dsimp only [bPhase?, Option.map_none, Option.map_some, envPC, nv1WB] at *; rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]; exact hHiWB v (by omega))
        · have hEqWF := Bool.eq_false_iff.mpr hEqW
          have hEqWF' : (qConvX * sx == outW) = false := hEqWF
          simp only [hEqWF', Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
          obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
            evalSlice_prefix3D_exists hCoutPos hOutWPos hPX.2.2.2.2.2.2.2.2.1 hYFullSh
          have hSlNd := evalNode_slice_step (nodeName := baseName) (inVid := nv1WB) (outVid := nv1WB + 1)
            (Env.set_eq envWB _ _) hEvSl hYSlSh
          let envSl := Env.set envPC (nv1WB + 1) (liftFp16Tensor ySl)
          refine ⟨ySl, envSl,
            hCanon.trans (evalOnnxConvTranspose1D_of_a4_b1 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvPC (Or.inr ⟨hEqWF, hEvSl⟩)),
            hYSlSh, rfl, hOutDims,
            by cases bTv? <;> (dsimp only [Option.map_none, Option.map_some]; omega),
            Nat.lt_succ_self _, ?_, ?_,
            by cases bTv? <;> (dsimp only [envSl, nv1WB, bPhase?, Option.map_none, Option.map_some]; exact Env.set_eq _ _ _),
            hYSlNN hYFullNN, ?_, ?_⟩
          · intro nd0 hM a
            cases bTv? <;> (
              simp only [Option.map_none, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
              rcases hM with (rfl | rfl) | (rfl | rfl) <;> (intro h; cases h))
          · cases bTv? <;> (
              simp only [bVid?, bPhase?, nv1WB, Option.map_none, Option.map_some, Option.isSome, hEqWF, Bool.false_eq_true, ↓reduceIte] at hPCNd hEvWB hSlNd ⊢
              rw [evalNodes_append, hEvWB]; simp only [Option.bind_some, evalNodes]; rw [hPCNd]; dsimp only; rw [hSlNd]; rfl)
          · intro v hv
            cases bTv? <;> (
              dsimp only [envSl, envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *
              rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega))]
              exact hPresWB v hv)
          · intro v hv
            cases bTv? <;> (
              dsimp only [envSl, envPC, nv1WB, bPhase?, Option.map_none, Option.map_some] at *
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
              exact hHiWB v (by omega))
      · -- Branch 2: sx ∈ {1, 2}, 9 ≤ kFx ≤ 16 (H-transposed phaseConv)
        have hK8' : ¬(if (attrs.group?.getD 1 == cin && coutPerG * attrs.group?.getD 1 == cin && decide (cin > 1) && kFx0 == 1) = true then (3, 1, 1) else (kFx0, pLF0, pRF0)).1 ≤ 8 := hK8
        simp only [hK8', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h15
        have hKGe9 : 9 ≤ kFx := by omega
        have hPos4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp; omega
        have hProd4 : shapeProd [1, cin, 1, win] = shapeProd x.shape := by
          rw [hXSh, hX3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
        let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => x.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
        have hEvX4 : evalReshape #[1, cin, 1, win] x = some x4 := evalReshape_exact hPos4 hProd4
        have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4") (inVid := xVid) (outVid := nextVid) hXEnv hEvX4 rfl
        let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
        obtain ⟨xT, hEvXT, hXTSh, _⟩ := evalTranspose_0132_exists (by omega : 0 < cin) (by decide : 0 < 1) (by omega : 0 < win) (rfl : x4.shape = [1, cin, 1, win])
        have hXTNd := evalNode_transpose_step (nodeName := s!"{baseName}_xt") (inVid := nextVid) (outVid := nextVid + 1) (Env.set_eq envCur _ _) hEvXT hXTSh
        let envXT := Env.set envX4 (nextVid + 1) (liftFp16Tensor xT)
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true wTv
        have hWPos : wPhase.shape.all (· > 0) = true := by
          dsimp [wPhase, mkConvTranspose1DPhaseWeight]
          have h1 : 0 < cout * sx := Nat.mul_pos hCoutPos hSxPos.1
          have h2 : 0 < cinWPhase := by dsimp [cinWPhase]; split <;> omega
          simp [h1, h2]; omega
        have hInD : logicalToDims? xT.shape = some { c := cin, h := win, w := 1 } := by
          rw [hXTSh]; unfold logicalToDims?; simp; omega
        have hOutD : logicalToDims? [1, cout, phaseW, 1] = some { c := cout, h := phaseW, w := 1 } := by
          unfold logicalToDims?; dsimp only [phaseW]; simp [hCoutPos, hPhaseWPos]
        have hPair : phaseConvShapePairOk xT.shape [1, cout, phaseW, 1] kFx 1 #[pLF, 0, pRF, 0] sx = true := by
          rw [hXTSh]; rfl
        have hGeomPC : checkCorePhaseConvGeom? { c := cin, h := win, w := 1 } { c := cout, h := phaseW, w := 1 }
            kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx = some (pLF, 0, isDw) := by
          unfold checkCorePhaseConvGeom?
          have hPads : (#[pLF, 0, pRF, 0] : Array Nat).toList = [pLF, 0, pRF, 0] := rfl
          rw [hPads]; dsimp only
          have hNe1 : (kFx == 1) = false := beq_false_of_ne (by omega)
          have hNe2 : (kFx == 2) = false := beq_false_of_ne (by omega)
          have hGrp2 : (groups == 1 || groups == cin && cout == cin) = true := by
            rcases hGrpCases with h | ⟨h1, h2⟩
            · simp [h]
            · simp [h1, h2]
          simp only [hNe1, hNe2, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            hGrp2, hXAdj.2.2.2.2.2.1]
          simp [isDw, hXAdj.1, hXAdj.2.1, hSx12, hXAdj.2.2.1, hXAdj.2.2.2.1, hXAdj.2.2.2.2.1,
            phaseW, hPX.2.2.2.2.2.2.2.1]
        have hWB : corePhaseConvWBShapeOk wPhase bPhase? cin cout kFx 1 1 sx isDw = true := by
          unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkConvTranspose1DPhaseWeight, cinWPhase]
          simp only [Nat.one_mul, beq_self_eq_true, Bool.true_and]
          cases bTv? <;> simp [bPhase?, expandConvTransposeBias]
        obtain ⟨yTFull, hEvPC, hYTFullSh, hYTFullNN⟩ :=
          evalCorePhaseConvVal_exists_none (edgePad := false) hPair hInD hOutD hGeomPC hWB
        obtain ⟨envWB, hLtWB, hNoLutWB, hEvWB, hEnvW, hEnvB, hBNone, hPresWB, hHiWB⟩ :=
          evalWBConstNodes_sim (baseName := baseName) (nv := nextVid + 2) (envCur := envXT) (wTv := wPhase) (bTv? := bPhase?) hWPos hBPos
        let nv1WB := match bPhase? with | none => nextVid + 3 | some _ => nextVid + 4
        let bVid? : Option Nat := bPhase?.map fun _ => nextVid + 3
        have hEnvB' : ∀ b, bPhase? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b) := by
          intro b hb; obtain ⟨bv, hbv, hev⟩ := hEnvB b hb; refine ⟨bv, ?_, hev⟩
          dsimp only [bVid?]; simp only [hb, Option.map_some]; simpa [hb] using hbv
        have hBNone' : bPhase? = none → bVid? = none := fun h => by dsimp only [bVid?]; simp only [h, Option.map_none]
        have hEnvWBXT : envWB (nextVid + 1) = some (liftFp16Tensor xT) :=
          (hPresWB (nextVid + 1) (by omega)).trans (Env.set_eq _ _ _)
        have hPCNd := evalNode_phaseConv_step (nodeName := s!"{baseName}_pc")
          (xVid := nextVid + 1) (wVid := nextVid + 2) (outVid := nv1WB) (bVid? := bVid?)
          hEnvB' hBNone' hEnvWBXT hEnvW hEvPC hYTFullSh
        let envPC := Env.set envWB nv1WB (liftFp16Tensor yTFull)
        let slRes : Nat × Nat × List (IRNode CoreOp) :=
          if phaseW == outW then (nv1WB + 1, nv1WB, [])
          else (nv1WB + 2, nv1WB + 1,
            [{ name := s!"{baseName}_hsl"
               op := .slice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1]
               inputs := #[nv1WB]
               outputs := #[(nv1WB + 1, { shape := #[1, cout, outW, 1], dtype := .fp16 })] }])
        let nv2 := slRes.1
        let yTSlVid := slRes.2.1
        let slNds := slRes.2.2
        have hSlStage : ∃ (yTSl : TensorVal UInt16) (envSl : Env CoreQuantScalar),
            (((phaseW == outW) = true ∧ yTFull = yTSl) ∨
             ((phaseW == outW) = false ∧ evalSlice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1] yTFull = some yTSl)) ∧
            yTSl.shape = [1, cout, outW, 1] ∧
            (∀ idx, isF16NaN (yTSl.data idx) = false) ∧
            nv1WB + 1 ≤ nv2 ∧ yTSlVid < nv2 ∧
            (∀ nd0 ∈ slNds, ∀ a, nd0.op ≠ .lut a) ∧
            evalNodes onnxCoreQuantSem envPC slNds = some envSl ∧
            envSl yTSlVid = some (liftFp16Tensor yTSl) ∧
            (∀ v, v < nv1WB + 1 → envSl v = envPC v) ∧
            (∀ v, nv2 ≤ v → envSl v = envPC v) := by
          by_cases hEqW : (phaseW == outW) = true
          · have hPW : phaseW = outW := beq_iff_eq.mp hEqW
            refine ⟨yTFull, envPC, Or.inl ⟨hEqW, rfl⟩, by rw [hYTFullSh, hPW], hYTFullNN, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
            · dsimp only [nv2, slRes]; simp only [hEqW, ↓reduceIte]; exact Nat.le_refl _
            · dsimp only [nv2, yTSlVid, slRes]; simp only [hEqW, ↓reduceIte]; exact Nat.lt_succ_self _
            · intro nd0 hM; dsimp only [slNds, slRes] at hM; simp only [hEqW, ↓reduceIte] at hM; cases hM
            · dsimp only [slNds, slRes]; simp only [hEqW, ↓reduceIte]; rfl
            · dsimp only [yTSlVid, slRes]; simp only [hEqW, ↓reduceIte]; exact Env.set_eq _ _ _
          · have hEqWF := Bool.eq_false_iff.mpr hEqW
            obtain ⟨ySl, hEvSl, hYSlSh, hYSlNN⟩ :=
              evalSlice_prefix4D_exists (by omega : 0 < cout) hOutWPos (by decide : 0 < 1)
                hPX.2.2.2.2.2.2.2.2.1 (Nat.le_refl 1) hYTFullSh
            have hSlNd := evalNode_slice_step (nodeName := s!"{baseName}_hsl") (inVid := nv1WB) (outVid := nv1WB + 1)
              (Env.set_eq envWB _ _) hEvSl hYSlSh
            refine ⟨ySl, Env.set envPC (nv1WB + 1) (liftFp16Tensor ySl),
              Or.inr ⟨hEqWF, hEvSl⟩, hYSlSh, hYSlNN hYTFullNN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [nv2, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; omega
            · dsimp only [nv2, yTSlVid, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_self _
            · intro nd0 hM a; dsimp only [slNds, slRes] at hM; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hM; rcases hM with rfl; intro h; cases h
            · dsimp only [slNds, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, evalNodes]; rw [hSlNd]
            · dsimp only [yTSlVid, slRes]; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte]; exact Env.set_eq _ _ _
            · intro v hv; exact Env.set_ne _ _ _ v (Nat.ne_of_lt hv)
            · intro v hv; dsimp only [nv2, slRes] at hv; simp only [hEqWF, Bool.false_eq_true, ↓reduceIte] at hv; exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))
        obtain ⟨yTSl, envSl, hEvSlStage, hYTSlSh, hYTSlNN, hLe2, hSlVidLt, hNoLutSl, hEvSlNds, hEnvSl, hPresSl, hHiSl⟩ := hSlStage
        obtain ⟨y4, hEvY4, hY4Sh, hY4NN⟩ := evalTranspose_0132_exists (by omega : 0 < cout) hOutWPos (by decide : 0 < 1) hYTSlSh
        cases hEY4 : emitChunkedTransposeHW s!"{baseName}_yt" yTSlVid cout outW 1 nv2 with
        | mk nv3 pair3 =>
          cases pair3 with
          | mk y4Vid y4Nds =>
            obtain ⟨envY4Mid, hNv3Eq, hLe3, hNoLutY4, hEvY4Nds, hPresY4, hHiY4⟩ :=
              emitChunkedTransposeHW_sim hEY4 (by omega : 0 < cout) hOutWPos (by decide : 0 < 1)
                hSlVidLt hEnvSl hYTSlSh hEvY4
            let envY4 := Env.set envY4Mid y4Vid (liftFp16Tensor y4)
            have hPos3 : ([1, cout, outW] : List Nat).all (· > 0) = true := by simp [hOutWPos]; omega
            have hProd3 : shapeProd [1, cout, outW] = shapeProd y4.shape := by
              rw [hY4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
            let y3 : TensorVal UInt16 := { shape := [1, cout, outW], data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
            have hEvY3 : evalReshape #[1, cout, outW] y4 = some y3 := evalReshape_exact hPos3 hProd3
            have hY3Nd := evalNode_reshape_step (nodeName := baseName) (inVid := y4Vid) (outVid := nv3) (Env.set_eq envY4Mid _ _) hEvY3 rfl
            let envOut := Env.set envY4 nv3 (liftFp16Tensor y3)
            have hY3NN : ∀ idx, isF16NaN (y3.data idx) = false := fun idx => hY4NN hYTSlNN _
            have hEval := hCanon.trans (evalOnnxConvTranspose1D_of_a4_b2 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
              hGeomX hOutLim hPolyX hS12 hK8 hEvX4 hEvXT hEvPC hEvSlStage hEvY4 hEvY3)
            refine ⟨y3, envOut, hEval, rfl, rfl, hOutDims, ?_, ?_, ?_, ?_, ?_, hY3NN, ?_, ?_⟩
            · cases bTv? <;> (
                dsimp only [nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 hLe3 hNv3Eq ⊢
                rw [hEY4]; dsimp only; split at hLe3 <;> omega)
            · cases bTv? <;> (
                dsimp only [nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 ⊢
                rw [hEY4]; dsimp only; exact Nat.lt_succ_self _)
            · intro nd0 hM a
              cases bTv? with
              | none =>
                dsimp only [nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, bPhase?, Option.map_none] at hEY4 hM
                rw [hEY4] at hM
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hM
                rcases hM with rfl | rfl | rfl | rfl | hS | hY4M | rfl
                all_goals first | (intro h; cases h) | exact hNoLutSl nd0 hS a | exact hNoLutY4 nd0 hY4M a
              | some _ =>
                dsimp only [nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, bPhase?, Option.map_some] at hEY4 hM
                rw [hEY4] at hM
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hM
                rcases hM with rfl | rfl | rfl | rfl | rfl | hS | hY4M | rfl
                all_goals first | (intro h; cases h) | exact hNoLutSl nd0 hS a | exact hNoLutY4 nd0 hY4M a
            · cases bTv? <;> (
                dsimp only [bVid?, bPhase?, envPC, nv2, yTSlVid, slNds, slRes, nv1WB, phaseW, Option.map_none, Option.map_some, Option.isSome] at hEY4 hPCNd hEvWB hEvSlNds hEvY4Nds hY3Nd ⊢
                rw [hEY4]; dsimp only
                rw [evalNodes_append, evalNodes_append, evalNodes_append, evalNodes_append]
                dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; rw [hXTNd]; dsimp only
                have hWB' : evalNodes onnxCoreQuantSem envXT _ = some envWB := hEvWB
                dsimp only [evalNodes] at hWB'
                rw [hWB']; simp only [Option.bind_some]
                rw [hPCNd]; simp only [Option.bind_some]
                rw [hEvSlNds]; simp only [Option.bind_some]
                rw [hEvY4Nds]; simp only [Option.bind_some]; rw [hY3Nd])
            · cases bTv? <;> (
                dsimp only [envOut, nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 ⊢
                rw [hEY4]; dsimp only; exact Env.set_eq _ _ _)
            · intro v hv
              have hvN : (v : Nat) < nextVid := hv
              cases bTv? <;> (
                dsimp only [envOut, envY4, envPC, nv2, slRes, nv1WB, bPhase?, Option.map_none, Option.map_some] at hLe2 hLe3 hNv3Eq hPresY4 hPresSl hPresWB ⊢
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
                  hPresY4 v (by omega), hPresSl v (by omega)]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresWB v (by omega)]
                dsimp only [envXT, envX4]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)])
            · intro v hv
              cases bTv? <;> (
                dsimp only [envOut, envY4, envPC, nv2, yTSlVid, slRes, nv1WB, phaseW, bPhase?, Option.map_none, Option.map_some] at hEY4 hLe2 hLe3 hNv3Eq hHiY4 hHiSl hHiWB hv ⊢
                rw [hEY4] at hv; dsimp only at hv
                have hvN : nv3 + 1 ≤ (v : Nat) := hv
                have hY4LtV : y4Vid < v := Nat.lt_of_lt_of_le (hNv3Eq ▸ Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hvN)
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt hY4LtV),
                  hHiY4 v (Nat.le_of_lt hY4LtV), hHiSl v (by omega),
                  Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiWB v (by omega)]
                dsimp only [envXT, envX4]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))])
    · -- Branch 3: 3 ≤ sx ≤ 128, dense (group = 1)
      have hS12F := Bool.eq_false_iff.mpr hS12
      simp only [hS12F, Bool.false_eq_true, ↓reduceIte] at h15
      obtain ⟨hGrp1B, h15a⟩ := except_ite_throw_any h15
      obtain ⟨hCExpLim, h15b⟩ := except_ite_prop_throw_any h15a
      have hGrp1 : groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrp1B
      have hCExpPos : 0 < cout * sx ∧ cout * sx ≤ 65535 :=
        ⟨Nat.mul_pos hCoutPos hSxPos.1, Nat.not_lt.mp hCExpLim⟩
      have hPos4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp; omega
      have hProd4 : shapeProd [1, cin, 1, win] = shapeProd x.shape := by
        rw [hXSh, hX3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => x.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
      have hEvX4 : evalReshape #[1, cin, 1, win] x = some x4 := evalReshape_exact hPos4 hProd4
      have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4") (inVid := xVid) (outVid := nextVid) hXEnv hEvX4 rfl
      let envX4 := Env.set envCur nextVid (liftFp16Tensor x4)
      let coutExp := cout * sx
      let convRes := convT1DB3ConvRes baseName cin win cout kW sx pL_orig kFx0 pLF0 pRF0 qConvX xVid nextVid wTv bTv?
      let nvConv := convRes.1
      let yConv4Vid := convRes.2.1
      let convNds := convRes.2.2
      obtain ⟨yConv4, envConv, hEvConvStage, hYC4Sh, hYC4NN, hLeConv, hConvVidLt, hNoLutConv, hEvConvNds, hEnvConv, hPresConv, hHiConv⟩ :=
        lowerConvTranspose1D_b3_conv_stage (kW := kW) (pL_orig := pL_orig) (x4 := x4) (wTv := wTv) (bTv? := bTv?)
          (by omega) (by omega) (by omega) (by omega) hCExpPos
          ⟨hPX.1, hPX.2.1, hPX.2.2.1, hPX.2.2.2.1, hPX.2.2.2.2.1, hPX.2.2.2.2.2.1, hPX.2.2.2.2.2.2.1, hPX.2.2.2.2.2.2.2.1, hPX.2.2.2.2.2.2.2.2.2⟩
          rfl hX4Nd
      -- Phase interleave via modular tail lemmas (C-as-W or fallback)
      by_cases hCasW : (cout % 32 == 0 && decide (cout ≤ 512) && decide (qConvX * sx ≤ 32000)) = true
      · have hCasW' : (coutPerG * (attrs.group?.getD 1) % 32 == 0 &&
            decide (coutPerG * (attrs.group?.getD 1) ≤ 512) && decide (qConvX * sx ≤ 32000)) = true := hCasW
        simp only [hCasW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
        obtain ⟨yOut, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, hSliceCase, hYOutSh, hOutShEq,
            hLeOut, hOutLt, hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩ :=
          lowerConvTranspose1D_b3_casw_tail (baseName := baseName)
            hCoutPos hSxPos.1 hPX.2.2.2.2.2.2.1 hOutWPos hPX.2.2.2.2.2.2.2.2.1
            hLeConv hNoLutConv hEvConvNds hEnvConv hPresConv hHiConv hYC4Sh hYC4NN h15b
        refine ⟨yOut, envOut,
          hCanon.trans (evalOnnxConvTranspose1D_of_a4_b3 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
            hGeomX hOutLim hPolyX hS12F hGrp1B hCExpLim hEvX4 hEvConvStage hEvPh hEvTr hEvFull hSliceCase),
          hOutShEq ▸ hYOutSh, hOutShEq ▸ rfl, hOutShEq ▸ hOutDims, hLeOut, hOutLt,
          hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩
      · have hCasWF : (coutPerG * (attrs.group?.getD 1) % 32 == 0 &&
            decide (coutPerG * (attrs.group?.getD 1) ≤ 512) && decide (qConvX * sx ≤ 32000)) = false :=
          Bool.eq_false_iff.mpr hCasW
        simp only [hCasWF, Bool.false_eq_true, ↓reduceIte] at h15b
        have hFb :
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
              ] = nds) := by
          by_cases hEqW : (qConvX * sx == outW) = true
          · simp only [hEqW, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
            exact Or.inl ⟨hEqW, h15b⟩
          · have hEqWF := Bool.eq_false_iff.mpr hEqW
            simp only [hEqWF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h15b
            exact Or.inr ⟨hEqWF, h15b⟩
        obtain ⟨yOut, y4Ph, y4Tr, y3Full, envOut, hEvPh, hEvTr, hEvFull, hSliceCase, hYOutSh, hOutShEq,
            hLeOut, hOutLt, hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩ :=
          lowerConvTranspose1D_b3_fallback_tail (baseName := baseName)
            hCoutPos hSxPos.1 hPX.2.2.2.2.2.2.1 hOutWPos hPX.2.2.2.2.2.2.2.2.1
            hLeConv hNoLutConv hEvConvNds hEnvConv hPresConv hHiConv hYC4Sh hYC4NN hFb
        refine ⟨yOut, envOut,
          hCanon.trans (evalOnnxConvTranspose1D_of_a4_b3 (hXSh.trans hX3) hW3 hPosB hLimB hCinW hVal
            hGeomX hOutLim hPolyX hS12F hGrp1B hCExpLim hEvX4 hEvConvStage hEvPh hEvTr hEvFull hSliceCase),
          hOutShEq ▸ hYOutSh, hOutShEq ▸ rfl, hOutShEq ▸ hOutDims, hLeOut, hOutLt,
          hNoLutAll, hEvAll, hEnvOut, hYOutNN, hPresOut, hHiOut⟩

private theorem onnxShapeToCoreShape_eq_self_of_len {sh : List Nat}
    (h : sh.length = 3 ∨ sh.length = 4) : onnxShapeToCoreShape sh = sh := by
  rcases h with h3 | h4
  · rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h3 <;> rfl
  · rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h4 <;> rfl

theorem lowerConvTranspose_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "ConvTranspose")
    (hStep : lowerConvTranspose st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConvTranspose at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨attrs, hAttrs, h2⟩ := except_bind_ok h1
  obtain ⟨⟨xVid, xShape⟩, hXAct, h3⟩ := except_bind_ok h2; dsimp only at h3
  cases hWLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with | none => simp [hWLu] at h3 | some wTv =>
  simp only [hWLu] at h3
  obtain ⟨bTv?, hBLu, h4⟩ := except_bind_ok h3
  obtain ⟨⟨nv1, outVid, outSh, outNds⟩, hDispatch, hRet⟩ := except_bind_ok h4; dsimp only at hRet
  cases hRet
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hXLu := lookupActivation_ok hXAct
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hWOnnx := hRel.lookupStaticFp16TensorVal_eq hWLu
  unfold dispatchConvTranspose at hDispatch
  by_cases hLen4 : (xShape.length == 4) = true
  · simp only [hLen4, ↓reduceIte] at hDispatch
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (onnxShapeToCoreShape_eq_self_of_len (Or.inr (by rw [hXSh]; exact beq_iff_eq.mp hLen4)))
    rw [hLiftX] at hXCore
    obtain ⟨yTv, envOut, hEv2D, hYSh, hOutLen4, hOutDims, hLe1, hOutLt, hNoLut, hEvNds, hEnvOut, hYNN, hPres, hHi⟩ :=
      lowerConvTranspose2D_sim hDispatch hXLt hXSh hXCore
    have hLiftY : liftOnnxToCoreTensorVal yTv = yTv :=
      liftOnnxToCoreTensorVal_eq_self yTv (onnxShapeToCoreShape_eq_self_of_len (Or.inr (by rw [hYSh, hOutLen4])))
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxConvTranspose
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hIO, hAttrs, hXOnnx, hWOnnx]
      unfold lookupConvTransposeBias at hBLu
      cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
      | none =>
        simp only [hBN, pure, Except.pure, Except.ok.injEq] at hBLu
        rw [← hBLu] at hEv2D
        simp only [hXSh, hLen4, ↓reduceIte, hEv2D]
      | some bn =>
        simp only [hBN] at hBLu
        cases hBS : lookupStaticFp16TensorVal? st bn with
        | none => simp [hBS] at hBLu
        | some b =>
          simp only [hBS, pure, Except.pure, Except.ok.injEq] at hBLu
          rw [← hBLu] at hEv2D
          simp only [hRel.lookupStaticFp16TensorVal_eq hBS, hXSh, hLen4, ↓reduceIte, hEv2D]
    refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
    · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYSh hOutDims
        (by rw [hLiftY]; exact hEnvOut) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
    · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN
  · have hLen4F := Bool.eq_false_iff.mpr hLen4
    simp only [hLen4F, Bool.false_eq_true, ↓reduceIte] at hDispatch
    by_cases hLen3 : (xShape.length == 3) = true
    · simp only [hLen3, ↓reduceIte] at hDispatch
      have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
        liftOnnxToCoreTensorVal_eq_self xOnnx (onnxShapeToCoreShape_eq_self_of_len (Or.inl (by rw [hXSh]; exact beq_iff_eq.mp hLen3)))
      rw [hLiftX] at hXCore
      obtain ⟨yTv, envOut, hEv1D, hYSh, hOutLen3, hOutDims, hLe1, hOutLt, hNoLut, hEvNds, hEnvOut, hYNN, hPres, hHi⟩ :=
        lowerConvTranspose1D_sim hDispatch hXLt hXSh hXCore
      have hLiftY : liftOnnxToCoreTensorVal yTv = yTv :=
        liftOnnxToCoreTensorVal_eq_self yTv (onnxShapeToCoreShape_eq_self_of_len (Or.inl (by rw [hYSh, hOutLen3])))
      have hEval : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } := by
        unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxConvTranspose
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hIO, hAttrs, hXOnnx, hWOnnx]
        unfold lookupConvTransposeBias at hBLu
        cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
        | none =>
          simp only [hBN, pure, Except.pure, Except.ok.injEq] at hBLu
          rw [← hBLu] at hEv1D
          simp only [hXSh, hLen4F, hLen3, Bool.false_eq_true, ↓reduceIte, hEv1D]
        | some bn =>
          simp only [hBN] at hBLu
          cases hBS : lookupStaticFp16TensorVal? st bn with
          | none => simp [hBS] at hBLu
          | some b =>
            simp only [hBS, pure, Except.pure, Except.ok.injEq] at hBLu
            rw [← hBLu] at hEv1D
            simp only [hRel.lookupStaticFp16TensorVal_eq hBS, hXSh, hLen4F, hLen3, Bool.false_eq_true, ↓reduceIte, hEv1D]
      refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYSh hOutDims
          (by rw [hLiftY]; exact hEnvOut) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
      · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN
    · simp only [Bool.eq_false_iff.mpr hLen3, Bool.false_eq_true, ↓reduceIte] at hDispatch; cases hDispatch


end Vane.Proofs.E2E
