module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimNormActHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Trigonometric Lowering Simulation (`Vane.Proofs.E2E.SimTrig`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerCos_sim` (`Cos`, opset ≥ 7, 4-fold tent reduction + `LutSpec.sinHalfPi`)
- `lowerSin_sim` (`Sin`, opset ≥ 7, phase shift `x - π/2` + 4-fold tent reduction + `LutSpec.sinHalfPi`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Float16
open Vane.Proofs.ProofHelpers

private theorem emitCosChain_sim
    {opName baseName : String} {inShape coreSh : List Nat}
    {inVid nextVid : Nat} {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hLut : checkUnshiftedGeneralLut opName .sinHalfPi = .ok ())
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ (yOnnx : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      evalOnnxCosTensor opName xOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      evalNodes onnxCoreQuantSem envCur (emitCosChain baseName inVid coreSh nextVid).2.2 = some envOut ∧
      evalNodes coreFp16QuantSem envCur (emitCosChain baseName inVid coreSh nextVid).2.2 = some envOut ∧
      envOut (nextVid + 8) = some (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nextVid + 9 ≤ v → envOut v = envCur v) := by
  dsimp only [emitCosChain]
  obtain ⟨a, hEvA, hASh, hNdA⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .abs) (nodeName := s!"{baseName}_abs0")
      (outVid := nextVid) (dagOp := .peAbs) rfl hVal hXSh hEnv
  let env0 := Env.set envCur nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal a))
  obtain ⟨b0, hEvB0, hB0Sh, hNdB0⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarSub f16FourPiBits) (nodeName := s!"{baseName}_sub4")
      (outVid := nextVid + 1) (dagOp := .peChain none (some (negF16CanonicalZero f16FourPiBits)) none)
      rfl hVal hASh (Env.set_eq envCur nextVid _)
  let env1 := Env.set env0 (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal b0))
  obtain ⟨b, hEvB, hBSh, hNdB⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .abs) (nodeName := s!"{baseName}_abs1")
      (outVid := nextVid + 2) (dagOp := .peAbs) rfl hVal hB0Sh (Env.set_eq env0 (nextVid + 1) _)
  let env2 := Env.set env1 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal b))
  obtain ⟨c0, hEvC0, hC0Sh, hNdC0⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarSub f16TwoPiBits) (nodeName := s!"{baseName}_sub2")
      (outVid := nextVid + 3) (dagOp := .peChain none (some (negF16CanonicalZero f16TwoPiBits)) none)
      rfl hVal hBSh (Env.set_eq env1 (nextVid + 2) _)
  let env3 := Env.set env2 (nextVid + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal c0))
  obtain ⟨c, hEvC, hCSh, hNdC⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .abs) (nodeName := s!"{baseName}_abs2")
      (outVid := nextVid + 4) (dagOp := .peAbs) rfl hVal hC0Sh (Env.set_eq env2 (nextVid + 3) _)
  let env4 := Env.set env3 (nextVid + 4) (liftFp16Tensor (liftOnnxToCoreTensorVal c))
  obtain ⟨d0, hEvD0, hD0Sh, hNdD0⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarSub f16PiBits) (nodeName := s!"{baseName}_sub1")
      (outVid := nextVid + 5) (dagOp := .peChain none (some (negF16CanonicalZero f16PiBits)) none)
      rfl hVal hCSh (Env.set_eq env3 (nextVid + 4) _)
  let env5 := Env.set env4 (nextVid + 5) (liftFp16Tensor (liftOnnxToCoreTensorVal d0))
  obtain ⟨d, hEvD, hDSh, hNdD⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .abs) (nodeName := s!"{baseName}_abs3")
      (outVid := nextVid + 6) (dagOp := .peAbs) rfl hVal hD0Sh (Env.set_eq env4 (nextVid + 5) _)
  let env6 := Env.set env5 (nextVid + 6) (liftFp16Tensor (liftOnnxToCoreTensorVal d))
  obtain ⟨e, hEvE, hESh, hNdE⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarSub f16HalfPiBits) (nodeName := s!"{baseName}_subh")
      (outVid := nextVid + 7) (dagOp := .peChain none (some (negF16CanonicalZero f16HalfPiBits)) none)
      rfl hVal hDSh (Env.set_eq env5 (nextVid + 6) _)
  let env7 := Env.set env6 (nextVid + 7) (liftFp16Tensor (liftOnnxToCoreTensorVal e))
  obtain ⟨yOnnx, hEvY, hYSh, hYNN, hNdYOnnx, hNdYCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := baseName) (outVid := nextVid + 8)
      hVal hLut hESh (Env.set_eq env6 (nextVid + 7) _)
  let env8 := Env.set env7 (nextVid + 8) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))
  have hEvCos : evalOnnxCosTensor opName xOnnx = .ok yOnnx := by
    unfold evalOnnxCosTensor
    simp only [bind, Except.bind, hEvA, hEvB0, hEvB, hEvC0, hEvC, hEvD0, hEvD, hEvE, hEvY]
  have hNdAC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdA
  have hNdB0C := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdB0
  have hNdBC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdB
  have hNdC0C := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdC0
  have hNdCC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdC
  have hNdD0C := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdD0
  have hNdDC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdD
  have hNdEC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdE
  refine ⟨yOnnx, env8, hEvCos, hYSh, hYNN, ?_, ?_, Env.set_eq _ _ _, ?_, ?_⟩
  · dsimp only [evalNodes]
    rw [hNdA]; dsimp only
    rw [hNdB0]; dsimp only
    dsimp only [env0] at hNdB; rw [hNdB]; dsimp only
    dsimp only [env1, env0] at hNdC0; rw [hNdC0]; dsimp only
    dsimp only [env2, env1, env0] at hNdC; rw [hNdC]; dsimp only
    dsimp only [env3, env2, env1, env0] at hNdD0; rw [hNdD0]; dsimp only
    dsimp only [env4, env3, env2, env1, env0] at hNdD; rw [hNdD]; dsimp only
    dsimp only [env5, env4, env3, env2, env1, env0] at hNdE; rw [hNdE]; dsimp only
    dsimp only [env6, env5, env4, env3, env2, env1, env0] at hNdYOnnx; rw [hNdYOnnx]
  · dsimp only [evalNodes]
    rw [hNdAC]; dsimp only
    rw [hNdB0C]; dsimp only
    dsimp only [env0] at hNdBC; rw [hNdBC]; dsimp only
    dsimp only [env1, env0] at hNdC0C; rw [hNdC0C]; dsimp only
    dsimp only [env2, env1, env0] at hNdCC; rw [hNdCC]; dsimp only
    dsimp only [env3, env2, env1, env0] at hNdD0C; rw [hNdD0C]; dsimp only
    dsimp only [env4, env3, env2, env1, env0] at hNdDC; rw [hNdDC]; dsimp only
    dsimp only [env5, env4, env3, env2, env1, env0] at hNdEC; rw [hNdEC]; dsimp only
    dsimp only [env6, env5, env4, env3, env2, env1, env0] at hNdYCore; rw [hNdYCore]
  · intro v hv
    dsimp only [env8, env7, env6, env5, env4, env3, env2, env1, env0]
    repeat (rw [Env.set_ne _ _ _ v (by omega)])
  · intro v hv
    dsimp only [env8, env7, env6, env5, env4, env3, env2, env1, env0]
    repeat (rw [Env.set_ne _ _ _ v (by omega)])

/-- 0-ULP simulation of `lowerCos` against `evalOnnxNodeExtended`. -/
theorem lowerCos_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Cos")
    (hStep : lowerCos opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerCos at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨⟨⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨⟨inVid, inShape⟩, hAct, h5⟩ := except_bind_ok h4
  dsimp only at h5
  obtain ⟨coreSh, hValSh, h6⟩ := except_bind_ok h5
  obtain ⟨⟨⟩, hLut, h7⟩ := except_bind_ok h6
  dsimp only [emitCosChain] at h7
  cases h7
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, envOut, hEvCos, hYSh, hYNN, hEvOnnx, hEvCore, hOutVal, hPres, hHi⟩ :=
    emitCosChain_sim (baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (nextVid := st.nextVid) hValSh hLut hTvSh hCoreIn
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxCos
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAt, hOnnxIn, hEvCos]
  refine ⟨_, envOut, hEval, hEvOnnx, ?_, fun hNN => ⟨hEvCore, allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN⟩⟩
  exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_add_right _ 9) (Nat.lt_succ_self _) hYSh (hDimsFn rfl)
    hOutVal hPres (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans (Nat.le_add_right _ 9) hv)))

/-- 0-ULP simulation of `lowerSin` against `evalOnnxNodeExtended`. -/
theorem lowerSin_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sin")
    (hStep : lowerSin opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerSin at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨⟨⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨⟨inVid, inShape⟩, hAct, h5⟩ := except_bind_ok h4
  dsimp only at h5
  obtain ⟨coreSh, hValSh, h6⟩ := except_bind_ok h5
  obtain ⟨⟨⟩, hLut, h7⟩ := except_bind_ok h6
  dsimp only [emitCosChain] at h7
  cases h7
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨xShift, hEvShift, hShiftSh, hNdShift⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarSub f16HalfPiBits)
      (nodeName := s!"{baseName}_shift") (outVid := st.nextVid)
      (dagOp := .peChain none (some (negF16CanonicalZero f16HalfPiBits)) none)
      rfl hValSh hTvSh hCoreIn
  have hNdShiftC := (evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNdShift
  let envS := Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal xShift))
  obtain ⟨yOnnx, envOut, hEvCos, hYSh, hYNN, hEvOnnx, hEvCore, hOutVal, hPres, hHi⟩ :=
    emitCosChain_sim (baseName := baseName) (nextVid := st.nextVid + 1)
      hValSh hLut hShiftSh (Env.set_eq envCore st.nextVid _)
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxSin
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAt, hOnnxIn, hEvShift, hEvCos]
  refine ⟨_, envOut, hEval, ?_, ?_, fun hNN => ⟨?_, allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN⟩⟩
  · dsimp only [evalNodes]; rw [hNdShift]; exact hEvOnnx
  · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_add_right _ 10) (Nat.lt_succ_self _) hYSh (hDimsFn rfl)
      hOutVal
      (fun v hv => (hPres v (Nat.lt_succ_of_lt hv)).trans (Env.set_ne _ _ _ v (Nat.ne_of_lt hv)))
      (fun v hv => (hHi v hv).trans ((Env.set_ne _ _ _ v (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by omega) hv))).trans
        (hRel.freshCore v (Nat.le_trans (Nat.le_add_right _ 10) hv))))
  · dsimp only [evalNodes]; rw [hNdShiftC]; exact hEvCore

end Vane.Proofs.E2E
