module

public import Vane.Proofs.E2E.Sim.BasicOps
public import Vane.Proofs.E2E.Sim.PoolFlattenGemm
public import Vane.Proofs.E2E.Sim.LutVariants
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimNormAct
import Vane.Proofs.E2E.SimTensorOps
import Vane.Proofs.E2E.SimQuant
import Vane.Proofs.E2E.SimConv1DSplit
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.CoreToHwx.SynOk

public section

/-!
# ONNX → CoreIR Node Simulation & Input/Output Bridges (`Vane.Proofs.E2E.Sim`)

Proves `lowerOnnxNodes_sim` by dispatching to per-op simulation lemmas in `Vane.Proofs.E2E.Sim.{BasicOps,PoolFlattenGemm,LutVariants}` (re-exported here), plus `lowerOnnxNode_step_sim`, `resolveOnnxOutputs_sim`, and input/surface alignment helpers used by `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`.

Every step proves unconditional bit-exact simulation under `onnxCoreQuantSem` (including arbitrary NaN payloads) and conditional agreement with `coreFp16QuantSem` under `AllNonNaN`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem lowerOnnxNodes_sim
    (opset : Int) (inits : List OnnxInitSpec) (int64Inits int64Inits' : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nodes : List OnnxNode)
    (nextVid nextVid' : Nat) (mp mp' : OnnxLowerMap)
    (deqMp deqMp' : OnnxDeqLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp nodes acc =
      .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits nodes
      nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
  induction nodes generalizing int64Inits nextVid mp deqMp acc envOnnx deqEnv envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    exact ⟨envOnnx, deqEnv, envCore, [], by simp, rfl, rfl, hRel, hDeqRel, fun h => ⟨rfl, h⟩⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at hLower
    obtain ⟨⟨nv1, mp1, int64Inits1, deqMp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok hLower
    have hStepUnf := hStep
    unfold lowerOnnxNode at hStepUnf
    obtain ⟨hDomOk, hS0⟩ := except_ite_throw_ok hStepUnf
    obtain ⟨⟨⟩, hDisj, hS0q⟩ := except_bind_ok hS0
    obtain ⟨⟨⟩, hDisjQ, hS0d⟩ := except_bind_ok hS0q
    obtain ⟨⟨⟩, hDisjD, hS1⟩ := except_bind_ok hS0d
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    cases hOp : nd.opType with
    | _ =>
      rw [hOp] at hS1
      split at hS1
      · rename_i hStr
        exact lowerCastQuantToInt64_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hS1 hTail hRel hDeqRel hInit ih
      · rename_i hStr
        exact lowerGatherPal_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hS1 hTail hRel hDeqRel hInit ih
      · rename_i hStr
        obtain ⟨⟨nv1', mp1', deqMp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact lowerDequantizeLinear_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hL hTail hRel hDeqRel hInit ih
      · rename_i hStr
        by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
        · simp only [hQ, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          by_cases hIs3D : ∃ wEntry, lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry ∧ wEntry.shape.length = 3
          · exact lowerConvQuant1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ hIs3D
              hL hTail hRel hDeqRel hInit ih
          · exact lowerConvQuant_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ
              (fun wEntry hLu h3 => hIs3D ⟨wEntry, hLu, h3⟩)
              hL hTail hRel hDeqRel hInit ih
        · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
            Bool.eq_false_iff.mpr hQ
          have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hDeqRel.1]; exact hQF
          simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
          split at hS1
          · split at hS1
            · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
              cases hPure
              exact lowerNodesQuantSim_of_step
                (lowerConv1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQF hL hRel hDeqRel hInit)
                hDeqRel hInit hTail ih
            · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
              cases hPure
              exact lowerNodesQuantSim_of_step
                (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
                hDeqRel hInit hTail ih
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hS1
            obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact lowerNodesQuantSim_of_step
              (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
              hDeqRel hInit hTail ih
      · rename_i hStr
        by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
        · simp only [hQ, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact lowerGemmQuant_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ
            hL hTail hRel hDeqRel hInit ih
        · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
            Bool.eq_false_iff.mpr hQ
          have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hDeqRel.1]; exact hQF
          simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact lowerNodesQuantSim_of_step
            (lowerGemm_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel hInit)
            hDeqRel hInit hTail ih
      · rename_i hStr
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact lowerNodesQuantSim_of_step
          (lowerSplit_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
          hDeqRel hInit hTail ih
      · dsimp only at hS1
        have finishStep {k : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))}
            (hBind : (k >>= fun p => pure (p.1, p.2.1, int64Inits, deqMp, p.2.2)) =
              .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
            (hSim : k = .ok (nv1, mp1, coreNds) →
              LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
                deqEnv envOnnx envCore) :
            LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits (nd :: rest)
              nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hBind
          cases hPure
          exact lowerNodesQuantSim_of_step (hSim hL) hDeqRel hInit hTail ih
        split at hS1
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerRelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerClip_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerTanh_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSwish_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReciprocal_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqrt_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerNeg_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inl rfl)
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inl rfl))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inl rfl)))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inr rfl)))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGlobalAveragePool_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReduceMean_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSoftmax_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerLayerNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerRmsNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGroupNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerBatchNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .max) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .avg) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerFlatten_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerConcat_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReshape_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerTranspose_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSlice_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerUnsqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPad_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerMatMul_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · cases hS1

theorem resolveOnnxOutputs_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRes : resolveOnnxOutputs mp vis = .ok outVids)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    ∃ (ysCore : List (TensorVal UInt16)) (outSurfs : List (Machine.Surface UInt16)),
      lookupAll envCore outVids = some (ysCore.map liftFp16Tensor) ∧
      collectOnnxOutputs envOnnx vis = .ok outSurfs ∧
      ∃ hLen : outSurfs.length = ysCore.length,
        ∀ (i : Nat) (hi : i < ysCore.length),
          ∃ (d : TensorDims) (hsh : logicalToDims? ysCore[i].shape = some d),
            outSurfs[i]'(hLen.symm ▸ hi) = surfaceOf d (tensorValToTensorLogical d ysCore[i] hsh) := by
  induction vis generalizing outVids with
  | nil =>
    unfold resolveOnnxOutputs at hRes
    cases hRes
    exact ⟨[], [], rfl, rfl, rfl, fun i hi => by cases hi⟩
  | cons vi rest ih =>
    unfold resolveOnnxOutputs at hRes
    cases hLu : lookupLowerMap mp vi.name with
    | none => simp [hLu] at hRes
    | some p =>
      rcases p with ⟨outVid, outShape, outIsC⟩
      simp only [hLu] at hRes
      obtain ⟨hNotC, hRes0⟩ := except_ite_throw_ok hRes
      obtain ⟨⟨⟩, hChk, hRes1⟩ := except_bind_ok hRes0
      obtain ⟨tailVids, hRest, hPure⟩ := except_bind_ok hRes1
      cases hPure
      obtain ⟨_, tv, hOnnx, hCore, hTvSh, hDimsFn⟩ := hRel.2.1 vi.name outVid outShape outIsC hLu
      have hDimsSome : (onnxShapeToDims? outShape).isSome = true := hDimsFn hNotC
      obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
      have hDCore : logicalToDims? (onnxShapeToCoreShape tv.shape) = some d := by
        rw [hTvSh]; exact (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans hDOnnx
      have hCore' : envCore outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tv)) := by
        simpa [hNotC] using hCore
      obtain ⟨ysTail, surfsTail, hEvTail, hColTail, hLenTail, hAtTail⟩ := ih tailVids hRest
      have hDCore' : logicalToDims? (liftOnnxToCoreTensorVal tv).shape = some d := hDCore
      refine ⟨liftOnnxToCoreTensorVal tv :: ysTail,
        surfaceOf d (tensorValToTensorLogical d (liftOnnxToCoreTensorVal tv) hDCore') :: surfsTail,
        ?_, ?_, by simp [hLenTail], fun i hi => ?_⟩
      · unfold lookupAll
        rw [hCore', hEvTail]; rfl
      · unfold collectOnnxOutputs
        have hChk' : checkOnnxOutputInfo vi tv.shape = .ok () := hTvSh.symm ▸ hChk
        simp only [bind, Except.bind, hOnnx, hChk']
        split
        · rename_i d2 hLog
          have hEqD : d2 = d := by
            have h1 : onnxShapeToDims? tv.shape = some d2 := onnxShapeToDims?_of_logicalToDims? hLog
            have h2 : onnxShapeToDims? tv.shape = some d := hTvSh.symm ▸ hDOnnx
            exact Option.some.inj (h1.symm.trans h2)
          subst hEqD
          have hLiftSelf : liftOnnxToCoreTensorVal tv = tv := liftOnnxToCoreTensorVal_of_logicalToDims hLog
          have hTenEq : tensorValToTensorLogical d2 tv hLog =
              tensorValToTensorLogical d2 (liftOnnxToCoreTensorVal tv) hDCore' := by
            have hCong : ∀ (t1 t2 : TensorVal UInt16)
                (h1 : logicalToDims? t1.shape = some d2) (h2 : logicalToDims? t2.shape = some d2),
                t1 = t2 → tensorValToTensorLogical d2 t1 h1 = tensorValToTensorLogical d2 t2 h2 := by
              intro t1 t2 h1 h2 hEq; subst hEq; rfl
            exact hCong tv (liftOnnxToCoreTensorVal tv) hLog hDCore' hLiftSelf.symm
          simp only [hColTail, pure, Except.pure, hTenEq]
        · rename_i hLog
          split
          · rename_i d2 hCore2
            have hEqD : d2 = d := Option.some.inj (hCore2.symm.trans hDCore)
            subst hEqD
            simp only [hColTail, pure, Except.pure]
            rfl
          · rename_i hNone
            rw [hDCore] at hNone; cases hNone
      · cases i with
        | zero => exact ⟨d, hDCore', rfl⟩
        | succ i' => exact hAtTail i' (Nat.lt_of_succ_lt_succ hi)

theorem unliftFp16Tensors_map_liftFp16Tensor (ys : List (TensorVal UInt16)) :
    unliftFp16Tensors? (ys.map liftFp16Tensor) = some ys := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    rw [List.map_cons]
    unfold unliftFp16Tensors?
    rw [unliftFp16Tensor_liftFp16Tensor, ih]

theorem registerOnnxInputs_inputs_list
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (ValueId × String × TensorType)) :
    (registerOnnxInputs specs nextVid mp acc).2.2 =
      acc.reverse ++ specs.zipIdx.map (fun p =>
        (nextVid + p.2, p.1.name, { shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 })) := by
  induction specs generalizing nextVid mp acc with
  | nil => simp [registerOnnxInputs]
  | cons s rest ih =>
    unfold registerOnnxInputs
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.zipIdx_cons,
      List.map_cons, Nat.add_zero]
    congr 1; congr 1
    rw [List.zipIdx_succ, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    have : nextVid + 1 + p.2 = nextVid + (p.2 + 1) := by omega
    rw [this]

theorem inputShapesMatch_of_specs
    (specs : List OnnxInputSpec) (envCore : Env CoreQuantScalar) (base : Nat)
    (hAt : ∀ (i : Fin specs.length),
      ∃ tv : TensorVal UInt16,
        envCore (base + i.val) = some (liftFp16Tensor tv) ∧
        tv.shape = onnxShapeToCoreShape (specs[i]'i.isLt).shape) :
    inputShapesMatch envCore (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) = true := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨tv0, hEnv0, hSh0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
    rw [Nat.add_zero] at hEnv0
    have hSh0' : tv0.shape = onnxShapeToCoreShape s.shape := hSh0
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold inputShapesMatch
    rw [hEnv0]
    simp only [liftFp16Tensor, hSh0', beq_self_eq_true, Bool.true_and]
    rw [List.zipIdx_succ, List.map_map]
    have hMap : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap]
    exact ih (base + 1) fun i => by
      obtain ⟨tvk, hEk, hSk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      refine ⟨tvk, ?_, hSk⟩
      have : (base + 1) + i.val = base + (i.val + 1) := by omega
      rw [this]; exact hEk

theorem coreInputSurfacesLogicalList_eq
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (env : Env UInt16) (base : Nat)
    (hLen : surfs.length = specs.length)
    (hAt : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
        env (base + i.val) = some (tensorToTensorValLogical (onnxShapeToCoreShape (specs[i]'i.isLt).shape)
          (specs[i]'i.isLt).dims
          ((onnxShapeToDims?_eq_logicalToDims?_core (specs[i]'i.isLt).shape).symm.trans (specs[i]'i.isLt).shapeValid)
          t)) :
    coreInputSurfacesLogicalList
      (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput))
      (specs.map (fun s => onnxShapeToCoreShape s.shape))
      env = some surfs := by
  induction specs generalizing surfs base with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil => rfl
  | cons s rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      have hCore0 : logicalToDims? (onnxShapeToCoreShape s.shape) = some s.dims :=
        (onnxShapeToDims?_eq_logicalToDims?_core s.shape).symm.trans s.shapeValid
      obtain ⟨t0, hSurf0, hEnv0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0 hEnv0
      rw [Nat.add_zero] at hEnv0
      simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
      unfold coreInputSurfacesLogicalList
      have hHead : coreInputSurfaceLogical? { id := base, dims := s.dims } (onnxShapeToCoreShape s.shape) env = some surf := by
        unfold coreInputSurfaceLogical?
        have hEnv0' : env base = some (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) := hEnv0
        rw [hEnv0']
        simp only [tensorToTensorValLogical, hCore0, ↓reduceDIte]
        have hT0 : tensorValToTensorLogical s.dims
            (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) hCore0 = t0 :=
          tensorValToTensorLogical_tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0
        change some (surfaceOf s.dims
          (tensorValToTensorLogical s.dims (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) hCore0)) = some surf
        have hSurf0' : surf = surfaceOf s.dims t0 := hSurf0
        rw [hT0, hSurf0']
      rw [hHead]
      rw [List.zipIdx_succ, List.map_map]
      have hMapEq : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat => ({ id := base + p.2, dims := p.1.dims } : DagAneInput)) ∘
          fun p => (p.1, p.2 + 1))) =
          rest.zipIdx.map (fun p => ({ id := (base + 1) + p.2, dims := p.1.dims } : DagAneInput)) := by
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply]
        have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
        rw [this]
      rw [hMapEq]
      have hRest := ih srest (base + 1) (by simpa using hLen) (fun i => by
        obtain ⟨tk, hSk, hEk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        refine ⟨tk, hSk, ?_⟩
        have : (base + 1) + i.val = base + (i.val + 1) := by omega
        rw [this]; exact hEk)
      rw [hRest]

theorem extractDagInputsLogical_of_specs (specs : List OnnxInputSpec) (base : Nat) :
    extractDagInputsLogical (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) =
      some (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput),
        specs.map (fun s => onnxShapeToCoreShape s.shape)) := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    have hCore0 : logicalToDims? (onnxShapeToCoreShape s.shape) = some s.dims :=
      (onnxShapeToDims?_eq_logicalToDims?_core s.shape).symm.trans s.shapeValid
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold extractDagInputsLogical
    simp only [hCore0]
    rw [List.zipIdx_succ, List.map_map]
    have hMap1 : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap1, ih (base + 1)]
    have hNotAny : ((rest.zipIdx.map fun p => ({ id := base + 1 + p.2, dims := p.1.dims } : DagAneInput)).any
        fun inp => inp.id == base) = false := by
      rw [List.any_eq_false]
      intro inp hMem
      rw [List.mem_map] at hMem
      rcases hMem with ⟨p, _, rfl⟩
      simp only [beq_iff_eq]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self base) (Nat.le_add_right _ _))
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    rw [hFp]
    dsimp only
    rw [hNotAny]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
    congr 1; congr 1; congr 1
    apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
    have : (base + 1) + p.2 = base + (p.2 + 1) := by omega
    rw [this]


-- ============================================================================
-- Single-Node Simulation Wrapper (`lowerOnnxNode_step_sim`)
-- ============================================================================

private theorem bindOutputs_preserves_lt {α : Type} (bound : Nat)
    (env : Env α) (outs : List (ValueId × TensorType)) (vals : List (TensorVal α))
    (hGe : ∀ out ∈ outs, bound ≤ out.1) :
    ∀ v, v < bound → bindOutputs env outs vals v = env v := by
  induction outs generalizing env vals with
  | nil => intro _ _; rfl
  | cons o rest ih =>
    cases vals with
    | nil => intro _ _; rfl
    | cons t ts =>
      intro v hv
      rcases o with ⟨vid, ty⟩
      unfold bindOutputs
      rw [ih (Env.set env vid t) ts (fun x hx => hGe x (List.mem_cons_of_mem _ hx)) v hv]
      have hB : bound ≤ vid := hGe (vid, ty) List.mem_cons_self
      simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hB)),
        Bool.false_eq_true, ↓reduceIte]

private theorem evalNodes_preserves_lt_of_outputs_ge {Op α : Type}
    (sem : OpSemantics Op α) (bound : Nat) (env env' : Env α) (nds : List (IRNode Op))
    (hEv : evalNodes sem env nds = some env')
    (hOutGe : ∀ n ∈ nds, ∀ out ∈ n.outputs.toList, bound ≤ out.1) :
    ∀ v, v < bound → env' v = env v := by
  induction nds generalizing env with
  | nil =>
    cases hEv; intro _ _; rfl
  | cons nd rest ih =>
    unfold evalNodes at hEv
    cases hNd : evalNode sem env nd with
    | none => simp [hNd] at hEv
    | some env1 =>
      simp only [hNd] at hEv
      intro v hv
      rw [ih env1 hEv (fun n hn => hOutGe n (List.mem_cons_of_mem _ hn)) v hv]
      unfold evalNode at hNd
      cases hIns : lookupAll env nd.inputs.toList with
      | none => simp [hIns] at hNd
      | some inVals =>
        simp only [hIns] at hNd
        cases hOp : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hOp] at hNd
        | some outVals =>
          simp only [hOp] at hNd
          split at hNd
          · cases hNd
            exact bindOutputs_preserves_lt bound env nd.outputs.toList outVals
              (hOutGe nd List.mem_cons_self) v hv
          · cases hNd

private theorem emitDeqWeightNodes_outputs_ge (baseName : String) (nextVid cout cin kh kw : Nat)
    (qSpec : Quant.QuantWeightSpec) :
    ∀ n ∈ emitDeqWeightNodes baseName nextVid cout cin kh kw qSpec,
      ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  intro n hn out hout
  unfold emitDeqWeightNodes at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> simp only [List.mem_singleton] at hout <;>
    subst hout <;> omega

private theorem lowerCastQuantToInt64_ge {opset : Int} {int64Inits int64Inits1 : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerCastQuantToInt64 opset int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerCastQuantToInt64 at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  cases hQ : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hQ] at h4
  | some qInit =>
    simp only [hQ] at h4
    obtain ⟨_, h5⟩ := except_ite_throw_ok h4
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    cases h6
    exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩

private theorem lowerGatherPal_ge {inits : List OnnxInitSpec} {int64Inits int64Inits1 : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerGatherPal inits int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerGatherPal at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  cases hD : onnxFp16InitLookup inits nd.inputs[0]! with
  | none => simp [hD] at h4
  | some dataSpec =>
    simp only [hD] at h4
    obtain ⟨⟨numEntries, wBits⟩, _, h5⟩ := except_bind_ok h4
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    obtain ⟨_, h7⟩ := except_ite_throw_ok h6
    cases hI : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
    | none => simp [hI] at h7
    | some idxSpec =>
      simp only [hI] at h7
      obtain ⟨⟨cout, cin, kh, kw⟩, _, h8⟩ := except_bind_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      split at h9
      · cases h9
        exact ⟨by omega, emitDeqWeightNodes_outputs_ge _ nextVid cout cin kh kw _⟩
      · cases h9

private theorem lowerDequantizeLinear_ge {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerDequantizeLinear opset inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerDequantizeLinear at h
  obtain ⟨_, h1⟩ := except_ite_prop_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, h5⟩ := except_ite_throw_ok h4
  cases hX : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hX] at h5
  | some xSpec =>
    simp only [hX] at h5
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    obtain ⟨⟨cout, cin, kh, kw⟩, _, h7⟩ := except_bind_ok h6
    obtain ⟨_, h8⟩ := except_ite_throw_ok h7
    cases hS : onnxFp16InitLookup inits nd.inputs[1]! with
    | none => simp [hS] at h8
    | some scaleSpec =>
      simp only [hS] at h8
      obtain ⟨_, _, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, _⟩, _, h10⟩ := except_bind_ok h9
      obtain ⟨_, _, h11⟩ := except_bind_ok h10
      split at h11
      · cases h11
        exact ⟨by omega, emitDeqWeightNodes_outputs_ge _ nextVid cout cin kh kw _⟩
      · cases h11

private theorem lowerConvQuant_ge {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {mp mp1 : OnnxLowerMap} {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerConvQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerConvQuant at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨⟨_, xShape⟩, _, h4⟩ := except_bind_ok h3
  cases hW : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hW] at h4
  | some wEntry =>
    simp only [hW] at h4
    split at h4
    · obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
      obtain ⟨_, _, h7⟩ := except_bind_ok h6
      obtain ⟨_, _, h8⟩ := except_bind_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      obtain ⟨_, h10⟩ := except_ite_throw_ok h9
      obtain ⟨_, h11⟩ := except_ite_throw_ok h10
      cases h11
      refine ⟨by omega, fun n hn out hout => ?_⟩
      simp only [List.mem_singleton] at hn; subst hn
      simp only [List.mem_singleton] at hout; subst hout; omega
    · split at h4
      · obtain ⟨_, h5⟩ := except_ite_throw_ok h4
        obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
        obtain ⟨_, _, h7⟩ := except_bind_ok h6
        obtain ⟨_, _, h8⟩ := except_bind_ok h7
        obtain ⟨_, h9⟩ := except_ite_throw_ok h8
        obtain ⟨_, h10⟩ := except_ite_throw_ok h9
        obtain ⟨_, h11⟩ := except_ite_throw_ok h10
        obtain ⟨_, h12⟩ := except_ite_throw_ok h11
        cases h12
        refine ⟨by omega, fun n hn out hout => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl <;>
          simp only [List.mem_singleton] at hout <;> subst hout <;> omega
      · cases h4
    · cases h4

private theorem lowerGemmQuant_ge {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {mp mp1 : OnnxLowerMap} {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerGemmQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerGemmQuant at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  obtain ⟨⟨_, _⟩, _, h5⟩ := except_bind_ok h4
  cases hW : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hW] at h5
  | some wEntry =>
    simp only [hW] at h5
    obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
    obtain ⟨_, _, h7⟩ := except_bind_ok h6
    obtain ⟨⟨_, _⟩, _, h8⟩ := except_bind_ok h7
    obtain ⟨_, h9⟩ := except_ite_throw_ok h8
    obtain ⟨_, h10⟩ := except_ite_throw_ok h9
    obtain ⟨_, _, h11⟩ := except_bind_ok h10
    obtain ⟨_, h12⟩ := except_ite_throw_ok h11
    cases h12
    refine ⟨by omega, fun n hn out hout => ?_⟩
    simp only [List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hout; subst hout; omega

/-- Single-node simulation of `lowerOnnxNode`, exposing `nextVid ≤ nv1` and preservation of all
    existing CoreIR bindings `< nextVid` so `SimExtended` can compose legacy lowering with
    deferred symbolic views. -/
theorem lowerOnnxNode_step_sim
    (opset : Int) (inits : List OnnxInitSpec) (int64Inits int64Inits1 : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap)
    (deqMp deqMp1 : OnnxDeqLowerMap) (coreNds : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar)
    (hStep : lowerOnnxNode opset inits int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧
      (∀ v, v < nextVid → envCore1 v = envCore v) ∧
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (envOnnx1, int64Inits1, deqEnv1) ∧
      evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
      LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
      DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
      (AllNonNaN mp envOnnx →
        evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
        AllNonNaN mp1 envOnnx1) := by
  have stepOfNodesSim
      (hLe : nextVid ≤ nv1)
      (hOutGe : ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1) :
      ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
        nextVid ≤ nv1 ∧
        (∀ v, v < nextVid → envCore1 v = envCore v) ∧
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (envOnnx1, int64Inits1, deqEnv1) ∧
        evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
        LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
        DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
        (AllNonNaN mp envOnnx →
          evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
          AllNonNaN mp1 envOnnx1) := by
    have hNodes1 : lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp [nd] [] =
        .ok (nv1, mp1, int64Inits1, deqMp1, coreNds) := by
      unfold lowerOnnxNodes
      simp only [bind, Except.bind, hStep]
      unfold lowerOnnxNodes
      simp only [List.append_nil, List.reverse_reverse]
    obtain ⟨envOnnx1, deqEnv1, envCore1, newNodes, hEqNds, hEvOnnx, hEvCore, hRel1, hDeq1, hNN⟩ :=
      lowerOnnxNodes_sim opset inits int64Inits int64Inits1 quantInits [nd] nextVid nv1 mp mp1
        deqMp deqMp1 [] coreNds envOnnx deqEnv envCore hNodes1 hRel hDeqRel hInit
    simp only [List.reverse_nil, List.nil_append] at hEqNds
    subst hEqNds
    have hEvNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (envOnnx1, int64Inits1, deqEnv1) := by
      unfold evalOnnxNodes at hEvOnnx
      obtain ⟨⟨e1, i1, d1⟩, hNd, hTail⟩ := except_bind_ok hEvOnnx
      cases hTail; exact hNd
    exact ⟨envOnnx1, deqEnv1, envCore1, hLe,
      evalNodes_preserves_lt_of_outputs_ge onnxCoreQuantSem nextVid envCore envCore1 coreNds hEvCore hOutGe,
      hEvNd, hEvCore, hRel1, hDeq1, hNN⟩
  have stepOfSingle
      (hI64 : int64Inits1 = int64Inits) (hDeqEq : deqMp1 = deqMp)
      (hRes : LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
        deqEnv envOnnx envCore) :
      ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
        nextVid ≤ nv1 ∧
        (∀ v, v < nextVid → envCore1 v = envCore v) ∧
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (envOnnx1, int64Inits1, deqEnv1) ∧
        evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
        LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
        DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
        (AllNonNaN mp envOnnx →
          evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
          AllNonNaN mp1 envOnnx1) := by
    subst hI64; subst hDeqEq
    obtain ⟨envOnnx1, envCore1, hLe, hPres, _, hEvOnnx, hEvCore, hRel1, hNN⟩ := hRes
    exact ⟨envOnnx1, deqEnv, envCore1, hLe, hPres, hEvOnnx, hEvCore, hRel1,
      DeqEnvRel.mono hDeqRel hLe hPres, hNN⟩
  have hStepUnf := hStep
  unfold lowerOnnxNode at hStepUnf
  obtain ⟨hDomOk, hS0⟩ := except_ite_throw_ok hStepUnf
  obtain ⟨⟨⟩, hDisj, hS0q⟩ := except_bind_ok hS0
  obtain ⟨⟨⟩, hDisjQ, hS0d⟩ := except_bind_ok hS0q
  obtain ⟨⟨⟩, hDisjD, hS1⟩ := except_bind_ok hS0d
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at hS1
    split at hS1
    · obtain ⟨hLe, hOutGe⟩ := lowerCastQuantToInt64_ge hS1
      exact stepOfNodesSim hLe hOutGe
    · obtain ⟨hLe, hOutGe⟩ := lowerGatherPal_ge hS1
      exact stepOfNodesSim hLe hOutGe
    · obtain ⟨⟨nv1', mp1', deqMp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
      cases hPure
      obtain ⟨hLe, hOutGe⟩ := lowerDequantizeLinear_ge hL
      exact stepOfNodesSim hLe hOutGe
    · rename_i hStr
      by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
      · simp only [hQ, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        obtain ⟨hLe, hOutGe⟩ := lowerConvQuant_ge hL
        exact stepOfNodesSim hLe hOutGe
      · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
          Bool.eq_false_iff.mpr hQ
        have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
          rw [← hDeqRel.1]; exact hQF
        simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
        split at hS1
        · split at hS1
          · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact stepOfSingle rfl rfl
              (lowerConv1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQF hL hRel hDeqRel hInit)
          · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact stepOfSingle rfl rfl
              (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact stepOfSingle rfl rfl
            (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
    · rename_i hStr
      by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
      · simp only [hQ, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        obtain ⟨hLe, hOutGe⟩ := lowerGemmQuant_ge hL
        exact stepOfNodesSim hLe hOutGe
      · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
          Bool.eq_false_iff.mpr hQ
        have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
          rw [← hDeqRel.1]; exact hQF
        simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact stepOfSingle rfl rfl
          (lowerGemm_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel hInit)
    · rename_i hStr
      obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
      cases hPure
      exact stepOfSingle rfl rfl
        (lowerSplit_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
    · dsimp only at hS1
      have finishStep {k : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))}
          (hBind : (k >>= fun p => pure (p.1, p.2.1, int64Inits, deqMp, p.2.2)) =
            .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
          (hSim : k = .ok (nv1, mp1, coreNds) →
            LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
              deqEnv envOnnx envCore) :
          ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
            nextVid ≤ nv1 ∧
            (∀ v, v < nextVid → envCore1 v = envCore v) ∧
            evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
              .ok (envOnnx1, int64Inits1, deqEnv1) ∧
            evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
            LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
            DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
            (AllNonNaN mp envOnnx →
              evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
              AllNonNaN mp1 envOnnx1) := by
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hBind
        cases hPure
        exact stepOfSingle rfl rfl (hSim hL)
      split at hS1
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerRelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerClip_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerTanh_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSwish_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReciprocal_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqrt_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerNeg_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inl rfl)
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inl rfl))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inl rfl)))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inr rfl)))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGlobalAveragePool_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReduceMean_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSoftmax_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerLayerNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerRmsNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGroupNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerBatchNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .max) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .avg) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerFlatten_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerConcat_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReshape_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerTranspose_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSlice_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerUnsqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPad_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerMatMul_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · cases hS1

end Vane.Proofs.E2E
