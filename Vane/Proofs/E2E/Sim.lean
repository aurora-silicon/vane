module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx
import Vane.Proofs.E2E.Surface

public section

/-!
# ONNX → CoreIR Node Simulation & Input/Output Bridges (`Vane.Proofs.E2E.Sim`)

Proves `lowerOnnxNodes_sim` by dispatching to clean per-op simulation lemmas
(`lowerRelu_sim`, `lowerClip_sim`, `lowerSigmoid_sim`, `lowerHardSigmoid_sim`, `lowerHardSwish_sim`,
`lowerOnnxPeBinary_sim`, `lowerConv_sim`, `lowerGlobalAveragePool_sim`, `lowerPool_sim`,
`lowerFlatten_sim`, `lowerGemm_sim`, `lowerConcat_sim`) built on
the shared `lowerOnnxNodes_sim_compose` step combinator, plus
`resolveOnnxOutputs_sim` and input/surface alignment helpers used by
`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Shared optional-bias and per-op simulation lemmas
-- ============================================================================

private theorem lookupOptionalConstInit_sim
    {opName : String} {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {name? : Option String} {info? : Option (ValueId × List Nat)}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hOk : lookupOptionalConstInit opName mp name? = .ok info?) :
    ∃ (tvO? tvC? : Option (TensorVal UInt16)),
      ((name? = none ∧ tvO? = none) ∨
       (∃ nm tv, name? = some nm ∧ onnxValEnvLookup envOnnx nm = some tv ∧ tvO? = some tv)) ∧
      tvO?.map TensorVal.shape = info?.map Prod.snd ∧
      tvC?.map TensorVal.shape = info?.map Prod.snd ∧
      (match info?.map Prod.fst, tvC? with
        | none, none => True
        | some vid, some tv => vid < nextVid ∧ envCore vid = some (liftFp16Tensor tv)
        | _, _ => False) ∧
      (AllNonNaNAndEq mp envOnnx envCore → tvO? = tvC?) := by
  rcases lookupOptionalConstInit_ok hOk with ⟨rfl, rfl⟩ | ⟨nm, vid, sh, rfl, rfl, hLu⟩
  · exact ⟨none, none, Or.inl ⟨rfl, rfl⟩, rfl, rfl, trivial, fun _ => rfl⟩
  · obtain ⟨hLt, tvO, tvC, hOnnx, hCore, hShO, hShC, _⟩ := hRel.2.1 nm vid sh true hLu
    exact ⟨some tvO, some tvC, Or.inr ⟨nm, tvO, rfl, hOnnx, rfl⟩,
      by simp [hShO], by simp [hShC], ⟨hLt, hCore⟩,
      fun hNN => congrArg some (allNonNaNAndEq_val_eq hNN hLu hOnnx hCore).1⟩

private theorem lowerOnnxPeBinary_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {opName : String} {bop : ElemBinaryOp}
    (hBop : IsSupportedPeBin bop)
    (hEvalOnnxEq : evalOnnxNode envOnnx nd = evalOnnxPeBinary opName bop envOnnx nd)
    (hBinOk : lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerOnnxPeBinary at hBinOk
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hBinOk
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨lhsVid, lhsShape⟩, hLhsAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨rhsVid, rhsShape⟩, hRhsAct, hS5'⟩ := except_bind_ok hS5
  have hLuL := lookupActivation_ok hLhsAct
  have hLuR := lookupActivation_ok hRhsAct
  cases hBcast : onnxBroadcastShape? lhsShape rhsShape with
  | none => simp [hBcast] at hS5'
  | some outShape =>
    simp only [hBcast] at hS5'
    cases hOutD : logicalToDims? outShape with
    | none => simp [hOutD] at hS5'
    | some outD =>
      simp only [hOutD] at hS5'
      cases hLhsD : alignToLogical? lhsShape outShape with
      | none => simp [hLhsD] at hS5'
      | some lhsD =>
        simp only [hLhsD] at hS5'
        cases hRhsD : alignToLogical? rhsShape outShape with
        | none => simp [hRhsD] at hS5'
        | some rhsD =>
          simp only [hRhsD] at hS5'
          obtain ⟨hGeomOk, hS6⟩ := except_ite_throw_ok hS5'
          cases hS6
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hGeomOk
          obtain ⟨hRankEq, hBcTrue⟩ := hGeomOk
          obtain ⟨hLhsLt, tvLO, tvLC, hOnnxL, hCoreL, hShLO, hShLC, _⟩ :=
            hRel.2.1 nd.inputs[0]! lhsVid lhsShape false hLuL
          obtain ⟨hRhsLt, tvRO, tvRC, hOnnxR, hCoreR, hShRO, hShRC, _⟩ :=
            hRel.2.1 nd.inputs[1]! rhsVid rhsShape false hLuR
          simp only [Bool.false_eq_true, ↓reduceIte] at hShLC hShRC
          obtain ⟨hLhsDCore, hLhsLenCore⟩ := alignToLogical_onnxShapeToCoreShape hOutD hLhsD
          obtain ⟨hRhsDCore, hRhsLenCore⟩ := alignToLogical_onnxShapeToCoreShape hOutD hRhsD
          have hLenGeL : lhsShape.length ≤ (onnxShapeToCoreShape lhsShape).length := by
            unfold onnxShapeToCoreShape; split
            · split <;> simp [*]
            · exact Nat.le_refl _
          have hLenGeR : rhsShape.length ≤ (onnxShapeToCoreShape rhsShape).length := by
            unfold onnxShapeToCoreShape; split
            · split <;> simp [*]
            · exact Nat.le_refl _
          have hRankCore : max (onnxShapeToCoreShape lhsShape).length (onnxShapeToCoreShape rhsShape).length = outShape.length := by
            omega
          obtain ⟨yOnnx, hEvalBinO, hYOnnxSh, hYOnnxNN⟩ :=
            evalCoreBinaryVal_pe_exists bop hBop tvLO tvRO outShape outD lhsD rhsD hOutD
              (hShLO.symm ▸ hLhsD) (hShRO.symm ▸ hRhsD)
              (by rw [hShLO, hShRO]; exact hRankEq) hBcTrue
          obtain ⟨yCore, hEvalBinC, hYCoreSh, _⟩ :=
            evalCoreBinaryVal_pe_exists bop hBop tvLC tvRC outShape outD lhsD rhsD hOutD
              (hShLC.symm ▸ hLhsDCore) (hShRC.symm ▸ hRhsDCore)
              (by rw [hShLC, hShRC]; exact hRankCore) hBcTrue
          let outName := nd.outputs[0]!
          have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
            rw [← hRel.1 outName]; exact hNotDup
          have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
            rw [hEvalOnnxEq]; unfold evalOnnxPeBinary
            simp only [bind, Except.bind, hArity, hAttrs, hOutNonEmpty]
            have hBcastO : onnxBroadcastShape? tvLO.shape tvRO.shape = some outShape := by
              rw [hShLO, hShRO]; exact hBcast
            simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
              hOnnxL, hOnnxR, hBcastO, hEvalBinO, pure, Except.pure]
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .elemBinary bop
            inputs := #[lhsVid, rhsVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
          }
          have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
              some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
            have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef
              [liftFp16Tensor tvLC, liftFp16Tensor tvRC] nextVid _ yCore rfl
              (by simp [coreNdDef, lookupAll, hCoreL, hCoreR])
              (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                    unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalBinC])
              (by simpa using hYCoreSh)
            simp [evalNodes, hNd]
          have hYEqOfInputEq :
              tvLC = liftOnnxToCoreTensorVal tvLO →
              tvRC = liftOnnxToCoreTensorVal tvRO →
              yCore = liftOnnxToCoreTensorVal yOnnx := by
            intro hLE hRE
            rw [liftOnnxToCoreTensorVal_of_logicalToDims (hYOnnxSh.symm ▸ hOutD)]
            rw [hLE, hRE, evalCoreBinaryVal_liftOnnxToCore bop hBop tvLO tvRO outShape outD lhsD rhsD hOutD
              (hShLO.symm ▸ hLhsD) (hShRO.symm ▸ hRhsD) (by rw [hShLO, hShRO]; exact hRankEq) hBcTrue] at hEvalBinC
            have hS := Option.some.inj (hEvalBinC.symm.trans hEvalBinO)
            cases hS; rfl
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
            hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
            hYOnnxSh (hYCoreSh.trans (onnxShapeToCoreShape_of_logicalToDims? hOutD).symm)
            (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
          exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
            hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
            (fun hNN =>
              ⟨hYEqOfInputEq
                (allNonNaNAndEq_val_eq_lift hNN hLuL hOnnxL hCoreL).1
                (allNonNaNAndEq_val_eq_lift hNN hLuR hOnnxR hCoreR).1,
               hYOnnxNN⟩)
            (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
            (fun _ _ hCorePres hMapPres hVidPres => ⟨
              (fun cNd hcNd _ _ _ x z out outTy hInEq hOutEq hX hZ => by
                simp only [List.mem_singleton] at hcNd; subst hcNd
                have hInList := congrArg Array.toList hInEq
                have hOutList := congrArg Array.toList hOutEq
                simp only [coreNdDef, List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
                rcases hInList with ⟨rfl, rfl⟩; rcases hOutList with ⟨rfl, _⟩
                have hLE := onnxCoreVidEq_input_eq hNotDup hLuL hLhsLt hOnnxL hCoreL hCorePres hMapPres hX
                have hRE := onnxCoreVidEq_input_eq hNotDup hLuR hRhsLt hOnnxR hCoreR hCorePres hMapPres hZ
                exact hVidPres nextVid (Nat.lt_succ_self _)
                  (onnxCoreVidEq_out_step false hRel (hYEqOfInputEq hLE hRE))),
              (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
              (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
              (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerLut_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (onnxFn : UInt16 → UInt16)
    (inVid : ValueId) (inShape : List Nat)
    (hAct : extractNeActOp? actSpec = some actOp)
    (hAgree : ∀ u, isF16NaN u = false → onnxFn u = actOp.eval u)
    (hPresNN : ∀ u, isF16NaN u = false → isF16NaN (onnxFn u) = false)
    (hLu : lookupLowerMap mp nd.inputs[0]! = some (inVid, inShape, false))
    (hNotDup : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hEvalOnnxFn : ∀ tvInO, onnxValEnvLookup envOnnx nd.inputs[0]! = some tvInO →
      evalOnnxNode envOnnx nd = .ok ((nd.outputs[0]!, {
        shape := tvInO.shape
        data := fun idx => onnxFn (tvInO.data idx)
      }) :: envOnnx))
    (hEqTuple : (nv1, mp1, coreNds) = (nextVid + 1, (nd.outputs[0]!, nextVid, inShape, false) :: mp, [{
      name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      op := .lut actSpec
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 })]
    }]))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  rcases Prod.mk.inj hEqTuple with ⟨rfl, hTuple2⟩
  rcases Prod.mk.inj hTuple2 with ⟨rfl, rfl⟩
  obtain ⟨_, tvInO, tvInC, hOnnxIn, hCoreIn, hTvOSh, hTvCSh, hDimsFn⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hTvCSh
  have hDimsSome : (onnxShapeToDims? inShape).isSome = true := hDimsFn rfl
  obtain ⟨dIn, hDInOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hDIn : logicalToDims? (onnxShapeToCoreShape inShape) = some dIn :=
    (onnxShapeToDims?_eq_logicalToDims?_core inShape).symm.trans hDInOnnx
  let outName := nd.outputs[0]!
  let yOnnx : TensorVal UInt16 := {
    shape := tvInO.shape
    data := fun idx => onnxFn (tvInO.data idx)
  }
  let yCore : TensorVal UInt16 := tensorToTensorValLogical (onnxShapeToCoreShape inShape) dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col))
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut actSpec
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 })]
  }
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvInC] nextVid _ yCore rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            evalCoreLutVal_any actSpec actOp hAct (onnxShapeToCoreShape inShape) dIn hDIn tvInC hTvCSh, yCore])
      (by simp [yCore, tensorToTensorValLogical])
    simp [evalNodes, hNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) (yCore := yCore)
    false hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hTvOSh rfl (fun _ => hDimsSome)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) (hEvalOnnxFn tvInO hOnnxIn) hEvalCoreStep
    (fun hNN => by
      obtain ⟨hEqIn, hNNFn⟩ := allNonNaNAndEq_val_eq_lift hNN hLu hOnnxIn hCoreIn
      have hInNN := hNNFn rfl
      refine ⟨?_, fun idx => hPresNN _ (hInNN idx)⟩
      have hLiftYSh : (liftOnnxToCoreTensorVal yOnnx).shape = onnxShapeToCoreShape inShape := by
        simp [liftOnnxToCoreTensorVal, yOnnx, hTvOSh]
      have hEqAct : (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col)) =
          tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal yOnnx) (hLiftYSh ▸ hDIn) := by
        funext ch r col
        subst hEqIn
        dsimp only [tensorValToTensorLogical, liftOnnxToCoreTensorVal, yOnnx]
        exact (hAgree _ (hInNN _)).symm
      dsimp only [yCore]; rw [hEqAct]
      exact tensorToTensorValLogical_tensorValToTensorLogical
        (onnxShapeToCoreShape inShape) dIn hDIn (liftOnnxToCoreTensorVal yOnnx) hLiftYSh)
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ _ _ _ => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
      (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerRelu_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "Relu")
    (hStep : lowerRelu nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerRelu at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  cases hS5
  exact lowerLut_sim .relu .relu onnxFp16Relu inVid inShape rfl
    onnxFp16Relu_eq_neRelu isF16NaN_onnxFp16Relu (lookupActivation_ok hInAct) hNotDup
    (fun tvInO hOnnxIn => by
      unfold evalOnnxNode
      simp only [bind, Except.bind, hDomOk, hOp, hArity, hAttrs, hOutNonEmpty]
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
      simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, pure, Except.pure])
    rfl hTail hRel hInit ih

private theorem lowerClip_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "Clip")
    (hStep : lowerClip inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerClip at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => simp [hMin] at hS5
  | some minSpec =>
    simp only [hMin] at hS5
    cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => simp [hMax] at hS5
    | some maxSpec =>
      simp only [hMax] at hS5
      obtain ⟨hRank0, hS6⟩ := except_ite_throw_ok hS5
      obtain ⟨⟨actSpec, lo, hi⟩, hClipRes, hS7⟩ := except_bind_ok hS6
      cases hS7
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hRank0
      obtain ⟨hMinEmpty, hMaxEmpty⟩ := hRank0
      obtain ⟨_, hLoN, hHiN, actOp, hActOp, hAgree⟩ := resolveOnnxClip_props hClipRes
      have hOnnxMin := hInit nd.inputs[1]! minSpec hMin
      have hOnnxMax := hInit nd.inputs[2]! maxSpec hMax
      exact lowerLut_sim actSpec actOp (onnxFp16Clip lo hi) inVid inShape hActOp
        hAgree (fun u hU => isF16NaN_onnxFp16Clip lo hi u hLoN hHiN hU)
        (lookupActivation_ok hInAct) hNotDup
        (fun tvInO hOnnxIn => by
          unfold evalOnnxNode
          simp only [bind, Except.bind, hDomOk, hOp, hArity, hAttrs, hOutNonEmpty]
          have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
            rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
          simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hOnnxMin, hOnnxMax]
          split
          · simp only [hClipRes, pure, Except.pure]
          · rename_i hContra
            exact False.elim (hContra hMinEmpty hMaxEmpty))
        rfl hTail hRel hInit ih

private theorem lowerConv_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "Conv")
    (hStep : lowerConv nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerConv at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨xVid, xShape⟩, hXAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨wVid, wShape⟩, hWConst, hS5⟩ := except_bind_ok hS4
  obtain ⟨bInfo?, hBRes, hS6⟩ := except_bind_ok hS5
  obtain ⟨attrs, hAttrs, hS7⟩ := except_bind_ok hS6
  obtain ⟨rc, hRc, hS8⟩ := except_bind_ok hS7
  cases hS8
  have hLuX := lookupActivation_ok hXAct
  have hLuW := lookupConstTensor_ok hWConst
  obtain ⟨tvBO?, tvBC?, hBiasOnnx, hShBOEq, hShBCEq, hBiasCore, hBiasEqOfNN⟩ :=
    lookupOptionalConstInit_sim hRel hBRes
  obtain ⟨_, tvXO, tvXC, hOnnxX, hCoreX, hShXO, hShXC, _⟩ :=
    hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
  obtain ⟨_, tvWO, tvWC, hOnnxW, hCoreW, hShWO, hShWC, _⟩ :=
    hRel.2.1 nd.inputs[1]! wVid wShape true hLuW
  have hXSh4D : ∃ c h w, xShape = [1, c, h, w] := by
    unfold resolveOnnxConv at hRc; split at hRc
    · exact ⟨_, _, _, rfl⟩
    · cases hRc
  have hXNoLift : onnxShapeToCoreShape xShape = xShape := by
    rcases hXSh4D with ⟨c, h, w, rfl⟩; rfl
  have hShXC' : tvXC.shape = xShape := by simpa [hXNoLift] using hShXC
  have hRcO : resolveOnnxConv attrs tvXO.shape tvWO.shape (tvBO?.map (·.shape)) = .ok rc := by
    rw [hShXO, hShWO, hShBOEq]; exact hRc
  have hRcC : resolveOnnxConv attrs tvXC.shape tvWC.shape (tvBC?.map (·.shape)) = .ok rc := by
    rw [hShXC', hShWC, hShBCEq]; exact hRc
  obtain ⟨hOutDimsSome, yOnnx, hEvalConvO, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreConvVal_exists attrs tvXO tvWO tvBO? rc hRcO
  obtain ⟨_, yCore, hEvalConvC, hYCoreSh, _⟩ :=
    evalCoreConvVal_exists attrs tvXC tvWC tvBC? rc hRcC
  obtain ⟨outD, hOutD⟩ := Option.isSome_iff_exists.mp hOutDimsSome
  have hOutNoLift : onnxShapeToCoreShape rc.outShape = rc.outShape :=
    onnxShapeToCoreShape_of_logicalToDims? hOutD
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hOp, hArity, hOutNonEmpty,
      outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxX, hOnnxW]
    rcases hBiasOnnx with ⟨hBN, rfl⟩ | ⟨bn, b, hBN, hLuB, rfl⟩
    · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hBN
      rw [hBN']; dsimp only; simp only [pure, Except.pure, hAttrs, hRcO, hEvalConvO]
    · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some bn := hBN
      rw [hBN']; dsimp only; rw [hLuB]; dsimp only; simp only [pure, Except.pure, hAttrs, hRcO, hEvalConvO]
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xVid, wVid]
      | some (bVid, _) => #[xVid, wVid, bVid]
    outputs := #[(nextVid, { shape := rc.outShape.toArray, dtype := .fp16 })]
  }
  have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    cases bInfo? with
    | none =>
      cases tvBC? with
      | none =>
        exact evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef
          [liftFp16Tensor tvXC, liftFp16Tensor tvWC] nextVid _ yCore rfl
          (by simp [coreNdDef, lookupAll, hCoreX, hCoreW])
          (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalConvC])
          (by simpa using hYCoreSh)
      | some _ => simp at hBiasCore
    | some bp =>
      rcases bp with ⟨bVid, bSh⟩
      cases tvBC? with
      | none => simp at hBiasCore
      | some tvB =>
        simp only [Option.map_some] at hBiasCore
        exact evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef
          [liftFp16Tensor tvXC, liftFp16Tensor tvWC, liftFp16Tensor tvB] nextVid _ yCore rfl
          (by simp [coreNdDef, lookupAll, hCoreX, hCoreW, hBiasCore.2])
          (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalConvC])
          (by simpa using hYCoreSh)
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    simp [evalNodes, hEvalCoreNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    hYOnnxSh (by simpa [hOutNoLift] using hYCoreSh)
    (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
  have hTail' : lowerOnnxNodes inits (nextVid + 1) ((outName, nextVid, rc.outShape, false) :: mp)
      rest ([coreNdDef].reverse ++ acc) = .ok (nextVid', mp', coreNodes) := by
    cases bInfo? <;> exact hTail
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
    (fun hNN => by
      refine ⟨?_, hYOnnxNN⟩
      rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hOutNoLift])]
      have hXE := (allNonNaNAndEq_val_eq hNN hLuX hOnnxX hCoreX (Or.inr (by rw [hShXO, hXNoLift]))).1
      have hWE := (allNonNaNAndEq_val_eq hNN hLuW hOnnxW hCoreW).1
      have hBE := hBiasEqOfNN hNN
      rw [hXE, hWE, hBE] at hEvalConvO
      have hS := Option.some.inj (hEvalConvC.symm.trans hEvalConvO)
      cases hS; rfl)
    (ih (nextVid + 1) _ _ _ _ hTail' hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ _ _ _ => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
      (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerGlobalAveragePool_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOpGap : nd.opType = "GlobalAveragePool")
    (hStep : lowerGlobalAveragePool nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerGlobalAveragePool at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨c, h', w'⟩, hShOk, hS6⟩ := except_bind_ok hS5
  obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
  have hBoundsProps : (0 < c ∧ c ≤ 65535) ∧ (0 < h' ∧ h' ≤ 65535) ∧ (0 < w' ∧ w' ≤ 65535) := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hBounds
    omega
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    expectShape1CHW_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hShInO, hShInC, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] false hLu'
  obtain ⟨yOnnx, hEvalRedO, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreReduceVal_meanHW_exists tvInO c h' w' hShInO
      hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
  obtain ⟨yCore, hEvalRedC, hYCoreSh, _⟩ :=
    evalCoreReduceVal_meanHW_exists tvInC c h' w' hShInC
      hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
  let outName := nd.outputs[0]!
  let outShape : List Nat := [1, c, 1, 1]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNode
    simp only [hDomOk, hOpGap, hArity, hAttrs, hOutNonEmpty,
      outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShInO,
      hBounds, hEvalRedO, pure, Except.pure]
  have hOutD : (onnxShapeToDims? outShape).isSome = true := by
    simp [outShape, onnxShapeToDims?, logicalToDims?, hBoundsProps.1.1]
  have hYEqOfInputEq : tvInO = tvInC → yCore = liftOnnxToCoreTensorVal yOnnx := by
    intro hE; subst hE
    rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; rfl)]
    have hS := Option.some.inj (hEvalRedC.symm.trans hEvalRedO)
    cases hS; rfl
  by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
  · simp only [hSplit, ↓reduceIte] at hS7
    cases hS7
    have hCBig : maxMultiPassPeReduceChannels < c := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit; exact hSplit.1
    let baseName := if nd.name.isEmpty then outName else nd.name
    let splitRes := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
    let nvMid := splitRes.1
    let chunkNodes := splitRes.2.1
    let redVids := splitRes.2.2
    let concatNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := redVids.toArray
      outputs := #[(nvMid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    obtain ⟨hNvLe, hChunkProps⟩ :=
      buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le _) hCBig
    obtain ⟨envMid, chunkYs, _, hEvalChunks, hMidPresLo, hMidPresHi,
      hLookupRed, hChunkShapes, hChunkSum, hChunkConcat, hChunkNonEmpty⟩ :=
      buildGapSplitChunks_sim baseName inVid c h' w' 0 nextVid envCore tvInC yCore
        (Nat.zero_le _) hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
        hInLt hCoreIn hShInC hEvalRedC
    have hEvalConcat : evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yCore) :=
      evalConcat_cGap_liftFp16 chunkYs yCore c hBoundsProps.1.1
        (hChunkNonEmpty hBoundsProps.1.1) hYCoreSh hChunkShapes
        (by simpa using hChunkSum) hChunkConcat
    have hEvalConcatNd : evalNode coreFp16QuantSem envMid concatNode =
        some (Env.set envMid nvMid (liftFp16Tensor yCore)) :=
      evalSingleOutputNode_coreFp16QuantSem envMid concatNode (chunkYs.map liftFp16Tensor) nvMid _ yCore rfl
        (by simpa [concatNode] using hLookupRed)
        (by simp [concatNode, coreFp16QuantSem, mkCoreSemantics, hEvalConcat])
        (by simpa using hYCoreSh)
    have hEvalAllGap : evalNodes coreFp16QuantSem envCore (chunkNodes ++ [concatNode]) =
        some (Env.set envMid nvMid (liftFp16Tensor yCore)) := by
      rw [evalNodes_append, hEvalChunks]
      simp only [Option.bind_some, evalNodes, hEvalConcatNd]
    have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (outName := outName) false
      hRel hNvLe hMidPresLo hMidPresHi hYOnnxSh hYCoreSh (fun _ => hOutD)
    exact lowerOnnxNodes_sim_compose (emitted := chunkNodes ++ [concatNode]) (envMid := envMid)
      hRel hNotDup hNvLe hMidPresLo hEvalNd hEvalAllGap
      (fun hNN => ⟨hYEqOfInputEq (allNonNaNAndEq_val_eq hNN hLu' hOnnxIn hCoreIn).1, hYOnnxNN⟩)
      (ih (nvMid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
      (fun _ _ _ _ hVidPres => ⟨
        (fun cNd hcNd bop' _ hOpBin => by
          rcases List.mem_append.mp hcNd with hInCh | hInCc
          · exact absurd hOpBin ((hChunkProps cNd hInCh).2.1 bop')
          · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpBin),
        (fun cNd hcNd hOpRed _ out outTy _ hOutEq _ => by
          rcases List.mem_append.mp hcNd with hInCh | hInCc
          · have hOutMem : (out, outTy) ∈ cNd.outputs.toList := by rw [hOutEq]; simp
            obtain ⟨hOutGe, hOutLt⟩ := (hChunkProps cNd hInCh).2.2.2.2 out outTy hOutMem
            have hOutLt' : out < nvMid := hOutLt
            apply hVidPres out (Nat.lt_succ_of_lt hOutLt')
            intro nm sh isC hLu1
            unfold lookupLowerMap at hLu1
            by_cases hEq : (outName == nm) = true
            · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
              rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV.symm (Nat.ne_of_lt hOutLt')
            · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
              rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
              exact absurd (hRel.2.1 nm out sh isC hLu1).1 (Nat.not_lt.mpr hOutGe)
          · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpRed),
        (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by
          rcases List.mem_append.mp hcNd with hInCh | hInCc
          · rcases (hChunkProps cNd hInCh).2.2.2.1 with ⟨_, _, _, _, hS, _⟩ | hR
            · rw [hS] at hOpPool; cases hOpPool
            · rw [hR] at hOpPool; cases hOpPool
          · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpPool),
        (fun cNd hcNd c' hOpR => by
          rcases List.mem_append.mp hcNd with hInCh | hInCc
          · exact absurd hOpR ((hChunkProps cNd hInCh).2.2.1 c')
          · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpR)⟩)
  · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
      Bool.eq_false_iff.mpr hSplit
    simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at hS7
    cases hS7
    let coreNdDef : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .reduce .mean #[2, 3] true 0
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
        some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
      have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvInC] nextVid _ yCore rfl
        (by simp [coreNdDef, lookupAll, hCoreIn])
        (by simp [coreNdDef, outShape, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
              unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalRedC])
        (by simpa [outShape] using hYCoreSh)
      simp [evalNodes, hNd]
    have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
      hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh hYCoreSh (fun _ => hOutD)
    exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
      hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
      (fun hNN => ⟨hYEqOfInputEq (allNonNaNAndEq_val_eq hNN hLu' hOnnxIn hCoreIn).1, hYOnnxNN⟩)
      (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
      (fun _ _ hCorePres hMapPres hVidPres => ⟨
        (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
        (fun cNd hcNd _ x out outTy hInEq hOutEq hX => by
          simp only [List.mem_singleton] at hcNd; subst hcNd
          have hInList := congrArg Array.toList hInEq
          have hOutList := congrArg Array.toList hOutEq
          simp only [coreNdDef, List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
          subst hInList; rcases hOutList with ⟨rfl, _⟩
          have hIE := onnxCoreVidEq_input_eq hNotDup hLu' hInLt hOnnxIn hCoreIn hCorePres hMapPres hX
          have hIE' : tvInO = tvInC := by
            simpa [liftOnnxToCoreTensorVal_eq_self tvInO (by rw [hShInO]; rfl)] using hIE.symm
          exact hVidPres nextVid (Nat.lt_succ_self _)
            (onnxCoreVidEq_out_step false hRel (hYEqOfInputEq hIE'))),
        (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
        (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerPool_sim
    {inits : List OnnxInitSpec} {kind : PoolKind} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hEvalHead : evalOnnxNode envOnnx nd =
      evalOnnxPool (match kind with | .max => "MaxPool" | .avg => "AveragePool") kind envOnnx nd)
    (hStep : lowerPool kind nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  let opName := match kind with | .max => "MaxPool" | .avg => "AveragePool"
  unfold lowerPool at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨c, h', w'⟩, hShOk, hS5⟩ := except_bind_ok hS4
  obtain ⟨attrs, hAttrs, hS6⟩ := except_bind_ok hS5
  obtain ⟨resolved, hResOnnx, hS7⟩ := except_bind_ok hS6
  obtain ⟨⟨backend, gh, gw⟩, hResBack, hS8⟩ := except_bind_ok hS7
  obtain ⟨hGuardOr, hS9⟩ := except_ite_throw_ok hS8
  cases hS9
  have hInShEq : inShape = [1, c, h', w'] := expectShape1CHW_ok hShOk
  subst hInShEq
  obtain ⟨hCPos, hHPos, hWPos, backend0, gh0, gw0, hRes0, hOutSh0, hGhPos, hGwPos, hOutDimsSome⟩ :=
    resolveOnnxPool_props hResOnnx
  have hBackEq : (backend, gh, gw) = (backend0, gh0, gw0) :=
    Except.ok.inj (hResBack.symm.trans hRes0)
  rcases Prod.mk.inj hBackEq with ⟨rfl, hGhwEq⟩
  rcases Prod.mk.inj hGhwEq with ⟨rfl, rfl⟩
  have hGuard : poolBackendGuardOk kind { c := c, h := h', w := w' }
      resolved.kh resolved.kw resolved.excludePad backend gh gw = true := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hGuardOr
    exact hGuardOr.2
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    lookupActivation_ok hInAct
  obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hShInO, hShInC, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] false hLu'
  obtain ⟨yOnnx, hEvalPoolO, hYOnnxSh, hYOnnxNN⟩ :=
    evalCorePoolVal_exists kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad
      resolved.excludePad tvInO c h' w' backend gh gw hShInO
      ⟨hCPos, hHPos, hWPos⟩ ⟨hGhPos, hGwPos⟩ hResBack hGuard
  obtain ⟨yCore, hEvalPoolC, hYCoreSh, _⟩ :=
    evalCorePoolVal_exists kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad
      resolved.excludePad tvInC c h' w' backend gh gw hShInC
      ⟨hCPos, hHPos, hWPos⟩ ⟨hGhPos, hGwPos⟩ hResBack hGuard
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    rw [hEvalHead]
    unfold evalOnnxPool
    cases kind <;> (
      dsimp only [opName] at hAttrs hResOnnx
      simp only [bind, Except.bind, hArity, hOutNonEmpty, outName, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShInO, pure, Except.pure]
      cases h0 : parseOnnxPoolAttrs _ _ nd.attributes.toList with
      | error _ => simp only [hAttrs, hResOnnx, hOutSh0, hEvalPoolO]
      | ok a' =>
        have hEq : a' = attrs :=
          Except.ok.inj ((parseOnnxPoolAttrsAux_false_imp_true h0).symm.trans hAttrs)
        subst hEq
        simp only [hResOnnx, hOutSh0, hEvalPoolO])
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := resolved.outShape.toArray, dtype := .fp16 })]
  }
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvInC] nextVid _ yCore rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, hOutSh0, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalPoolC])
      (by simpa [hOutSh0] using hYCoreSh)
    simp [evalNodes, hNd]
  have hYEqOfInputEq : tvInO = tvInC → yCore = liftOnnxToCoreTensorVal yOnnx := by
    intro hE; subst hE
    rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; rfl)]
    have hS := Option.some.inj (hEvalPoolC.symm.trans hEvalPoolO)
    cases hS; rfl
  have hOutNoLift : onnxShapeToCoreShape resolved.outShape = resolved.outShape := by
    rw [hOutSh0]; rfl
  have hOutDimsOnnx : (onnxShapeToDims? resolved.outShape).isSome = true := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
    rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    (hYOnnxSh.trans hOutSh0.symm) (by simpa [hOutNoLift] using hYCoreSh.trans hOutSh0.symm) (fun _ => hOutDimsOnnx)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
    (fun hNN => ⟨hYEqOfInputEq (allNonNaNAndEq_val_eq hNN hLu' hOnnxIn hCoreIn).1, hYOnnxNN⟩)
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ hCorePres hMapPres hVidPres => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ _ x out outTy hInEq hOutEq hX => by
        simp only [List.mem_singleton] at hcNd; subst hcNd
        have hInList := congrArg Array.toList hInEq
        have hOutList := congrArg Array.toList hOutEq
        simp only [coreNdDef, List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
        subst hInList; rcases hOutList with ⟨rfl, _⟩
        have hIE := onnxCoreVidEq_input_eq hNotDup hLu' hInLt hOnnxIn hCoreIn hCorePres hMapPres hX
        have hIE' : tvInO = tvInC := by
          simpa [liftOnnxToCoreTensorVal_eq_self tvInO (by rw [hShInO]; rfl)] using hIE.symm
        exact hVidPres nextVid (Nat.lt_succ_self _)
          (onnxCoreVidEq_out_step false hRel (hYEqOfInputEq hIE'))),
      (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerFlatten_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOpFlat : nd.opType = "Flatten")
    (hStep : lowerFlatten nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerFlatten at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨axis, hAxis, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨c, hShOk, hS6⟩ := except_bind_ok hS5
  obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
  obtain ⟨hAxisOk, hS8⟩ := except_ite_throw_ok hS7
  cases hS8
  have hCPos : 0 < c := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBounds
    omega
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], false) :=
    expectShape1C11_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hShInO, hShInC, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, 1, 1] false hLu'
  obtain ⟨yOnnx, hEvalReshO, hYOnnxSh, hYOnnxElem⟩ :=
    evalReshape_flatten_exists tvInO c hShInO hCPos
  obtain ⟨yCore, hEvalReshC, hYCoreSh, _⟩ :=
    evalReshape_flatten_exists tvInC c hShInC hCPos
  let outName := nd.outputs[0]!
  let outShape : List Nat := [1, c]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hOpFlat, hArity, hAxis, hOutNonEmpty,
      outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShInO,
      hBounds, hAxisOk, hEvalReshO, pure, Except.pure]
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .reshape #[1, c]
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvInC] nextVid _ yCore rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c] tvInC yCore hEvalReshC])
      (by simpa [outShape] using hYCoreSh)
    simp [evalNodes, hNd]
  have hOutD : (onnxShapeToDims? outShape).isSome = true := by
    simp [outShape, onnxShapeToDims?, logicalToDims?, hCPos]
  have hYEqOfInputEq : tvInO = tvInC → yCore = liftOnnxToCoreTensorVal yOnnx := by
    intro hE; subst hE
    rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])]
    exact Option.some.inj (hEvalReshC.symm.trans hEvalReshO)
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    hYOnnxSh (by simpa [outShape, onnxShapeToCoreShape] using hYCoreSh) (fun _ => hOutD)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
    (fun hNN => by
      obtain ⟨hEqIn, hInNNFn⟩ := allNonNaNAndEq_val_eq hNN hLu' hOnnxIn hCoreIn
      refine ⟨hYEqOfInputEq hEqIn, fun idx => ?_⟩
      obtain ⟨idx', hIdxEq⟩ := hYOnnxElem idx
      rw [hIdxEq]; exact hInNNFn rfl idx')
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ hCorePres hMapPres hVidPres => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
      (fun cNd hcNd _ _ x out outTy hInEq hOutEq hX => by
        simp only [List.mem_singleton] at hcNd; subst hcNd
        have hInList := congrArg Array.toList hInEq
        have hOutList := congrArg Array.toList hOutEq
        simp only [coreNdDef, List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
        subst hInList; rcases hOutList with ⟨rfl, _⟩
        have hIE := onnxCoreVidEq_input_eq hNotDup hLu' hInLt hOnnxIn hCoreIn hCorePres hMapPres hX
        have hIE' : tvInO = tvInC := by
          simpa [liftOnnxToCoreTensorVal_eq_self tvInO (by rw [hShInO]; rfl)] using hIE.symm
        exact hVidPres nextVid (Nat.lt_succ_self _)
          (onnxCoreVidEq_out_step false hRel (hYEqOfInputEq hIE')))⟩)

private theorem lowerGemm_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOpGemm : nd.opType = "Gemm")
    (hStep : lowerGemm inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerGemm at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  cases hAttrs : parseOnnxGemmAttrs nd.attributes.toList with
  | ok u =>
    cases u
    simp only [hAttrs] at hS2
    obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS2
    obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
    obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
    cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
    | none => simp [hInitB] at hS5
    | some bSpec =>
      simp only [hInitB] at hS5
      obtain ⟨cInfo?, hCRes, hS6⟩ := except_bind_ok hS5
      obtain ⟨cin, hAShOk, hS7⟩ := except_bind_ok hS6
      obtain ⟨⟨cout, cinB⟩, hBShOk, hS8⟩ := except_bind_ok hS7
      obtain ⟨hCinNe, hS9⟩ := except_ite_throw_ok hS8
      obtain ⟨hBounds, hS10⟩ := except_ite_throw_ok hS9
      obtain ⟨⟨⟩, hBiasChk, hS11⟩ := except_bind_ok hS10
      cases hS11
      have hASh : aShape = [1, cin] := expectShape1C_ok hAShOk
      have hBSh : bSpec.shape = [cout, cinB] := expectShape2D_ok hBShOk
      obtain ⟨tvCO?, tvCC?, hBiasOnnx, hShCOEq, hShCCEq, hBiasCore, hBiasEqOfNN⟩ :=
        lookupOptionalConstInit_sim hRel hCRes
      have hCinEq : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinNe
      have hDimsPos : 0 < cin ∧ 0 < cout := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hBounds
        omega
      have hCShapeOk := checkGemmBiasShape_ok hBiasChk
      have hCOShapeOk : ∀ b, tvCO? = some b → b.shape = [cout] := by
        intro b hb; have hm := hShCOEq; rw [hb, Option.map_some] at hm
        cases hc : cInfo? with
        | none => rw [hc] at hm; cases hm
        | some c => rw [hc, Option.map_some, Option.some.injEq] at hm; exact hm.trans (hCShapeOk c hc)
      have hCCShapeOk : ∀ b, tvCC? = some b → b.shape = [cout] := by
        intro b hb; have hm := hShCCEq; rw [hb, Option.map_some] at hm
        cases hc : cInfo? with
        | none => rw [hc] at hm; cases hm
        | some c => rw [hc, Option.map_some, Option.some.injEq] at hm; exact hm.trans (hCShapeOk c hc)
      have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [1, cin], false) :=
        hASh ▸ lookupActivation_ok hAAct
      obtain ⟨hALt, tvAO, tvAC, hOnnxA, hCoreA, hShAO, hShAC, _⟩ :=
        hRel.2.1 nd.inputs[0]! aVid [1, cin] false hLuA'
      have hShAC' : tvAC.shape = [1, cin] := by simpa [onnxShapeToCoreShape] using hShAC
      have hOnnxB := hInit nd.inputs[1]! bSpec hInitB
      let outName := nd.outputs[0]!
      let w4D : TensorVal UInt16 := {
        shape := [cout, cin, 1, 1]
        data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
      }
      have hProd4D : shapeProd [cout, cin, 1, 1] = shapeProd bSpec.shape := by
        rw [hBSh, hCinEq]; simp [shapeProd]
      let spec4D : OnnxInitSpec := {
        name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
        shape := [cout, cin, 1, 1]
        fp16Bytes := bSpec.fp16Bytes
        posDims := by
          simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨hDimsPos.2, hDimsPos.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
        bytesSize := by rw [hProd4D]; exact bSpec.bytesSize
      }
      obtain ⟨hOutDimsSome, yOnnx, hEvalConvO, hYOnnxSh, hYOnnxNN⟩ :=
        evalCoreConvVal_exists_gemm tvAO w4D tvCO? cin cout hShAO rfl hCOShapeOk hDimsPos.1 hDimsPos.2
      obtain ⟨_, yCore, hEvalConvC, hYCoreSh, _⟩ :=
        evalCoreConvVal_exists_gemm tvAC w4D tvCC? cin cout hShAC' rfl hCCShapeOk hDimsPos.1 hDimsPos.2
      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
        rw [← hRel.1 outName]; exact hNotDup
      have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
        unfold evalOnnxNode
        simp only [bind, Except.bind, hDomOk, hOpGemm, hArity, hAttrs, hOutNonEmpty,
          outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
        rcases hBiasOnnx with ⟨hCN, hTvNone⟩ | ⟨cn, cVal, hCN, hLuC, hTvSome⟩
        · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hCN
          rw [hCN']; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvNone
          split
          · rename_i cin_o cout_o cinB_o hAShO hBShO
            have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShAO
            have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
            have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
            have hCoutO : cout_o = cout := by injection hB2
            have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
            rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
            simp only [hCinNe, hBounds, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvAO w4D none { shape := #[1, cout], dtype := .fp16 } with
              | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
            rw [hEvalConvO]
          · rename_i hContra; exact False.elim (hContra cin cout cinB hShAO hBSh)
        · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some cn := hCN
          rw [hCN']; dsimp only; rw [hLuC]; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvSome
          have hCValNe : (cVal.shape != [cout]) = false := by rw [hCOShapeOk cVal rfl]; simp
          split
          · rename_i cin_o cout_o cinB_o hAShO hBShO
            have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShAO
            have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
            have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
            have hCoutO : cout_o = cout := by injection hB2
            have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
            rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
            simp only [hCinNe, hBounds, hCValNe, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvAO w4D (some cVal) { shape := #[1, cout], dtype := .fp16 } with
              | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
            rw [hEvalConvO]
          · rename_i hContra; exact False.elim (hContra cin cout cinB hShAO hBSh)
      let w4DNodeDef : IRNode CoreOp := {
        name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
        op := .const (.fp16 bSpec.fp16Bytes)
        inputs := #[]
        outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
      }
      let convNodeDef : IRNode CoreOp := {
        name := if nd.name.isEmpty then outName else nd.name
        op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
        inputs := match cInfo? with
          | none => #[aVid, nextVid]
          | some (cVid, _) => #[aVid, nextVid, cVid]
        outputs := #[(nextVid + 1, { shape := #[1, cout], dtype := .fp16 })]
      }
      let envMid := Env.set envCore nextVid (liftFp16Tensor w4D)
      have hEvalW4D : evalNode coreFp16QuantSem envCore w4DNodeDef = some envMid :=
        evalSingleOutputNode_coreFp16QuantSem envCore w4DNodeDef [] nextVid _ w4D rfl rfl
          (by simp [w4DNodeDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                unliftFp16Tensors?, evalCoreConstVal_initSpec spec4D, spec4D, w4D])
          rfl
      have hCoreA1 : envMid aVid = some (liftFp16Tensor tvAC) := by
        simp only [envMid, Env.set]
        have hNe : (aVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hALt)
        rw [hNe]; exact hCoreA
      have hCoreW1 : envMid nextVid = some (liftFp16Tensor w4D) := by simp [envMid, Env.set]
      have hEvalConv : evalNode coreFp16QuantSem envMid convNodeDef =
          some (Env.set envMid (nextVid + 1) (liftFp16Tensor yCore)) := by
        cases cInfo? with
        | none =>
          cases tvCC? with
          | none =>
            exact evalSingleOutputNode_coreFp16QuantSem envMid convNodeDef
              [liftFp16Tensor tvAC, liftFp16Tensor w4D] (nextVid + 1) _ yCore rfl
              (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1])
              (by simp [convNodeDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                    unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalConvC])
              (by simpa using hYCoreSh)
          | some _ => cases hBiasCore
        | some cp =>
          rcases cp with ⟨cVid, cSh⟩
          cases tvCC? with
          | none => cases hBiasCore
          | some tvC =>
            have hCoreC1 : envMid cVid = some (liftFp16Tensor tvC) := by
              simp only [envMid, Env.set]
              have hNe : (cVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hBiasCore.1)
              rw [hNe]; exact hBiasCore.2
            exact evalSingleOutputNode_coreFp16QuantSem envMid convNodeDef
              [liftFp16Tensor tvAC, liftFp16Tensor w4D, liftFp16Tensor tvC] (nextVid + 1) _ yCore rfl
              (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1, hCoreC1])
              (by simp [convNodeDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                    unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalConvC])
              (by simpa using hYCoreSh)
      have hEvalGemm : evalNodes coreFp16QuantSem envCore [w4DNodeDef, convNodeDef] =
          some (Env.set envMid (nextVid + 1) (liftFp16Tensor yCore)) := by
        simp [evalNodes, hEvalW4D, hEvalConv]
      have hMidLo : ∀ v, v < nextVid → envMid v = envCore v := fun v hv => by
        simp only [envMid, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
      have hMidHi : ∀ v, nextVid + 1 ≤ v → envMid v = envCore v := fun v hv => by
        simp only [envMid, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
      have hOutDimsOnnx : (onnxShapeToDims? [1, cout]).isSome = true := by
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
        rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
      have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (outName := outName) false
        hRel (Nat.le_succ _) hMidLo hMidHi hYOnnxSh (by simpa [onnxShapeToCoreShape] using hYCoreSh) (fun _ => hOutDimsOnnx)
      exact lowerOnnxNodes_sim_compose (emitted := [w4DNodeDef, convNodeDef]) (envMid := envMid)
        hRel hNotDup (Nat.le_succ _) hMidLo hEvalNd hEvalGemm
        (fun hNN => by
          refine ⟨?_, hYOnnxNN⟩
          rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])]
          have hAE := (allNonNaNAndEq_val_eq hNN hLuA' hOnnxA hCoreA).1
          have hCE := hBiasEqOfNN hNN
          rw [hAE, hCE] at hEvalConvO
          have hS := Option.some.inj (hEvalConvC.symm.trans hEvalConvO)
          cases hS; rfl)
        (ih (nextVid + 2) _ _ _ _ (by cases cInfo? <;> exact hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
        (fun _ _ _ _ _ => ⟨
          (fun cNd hcNd _ _ hOpBin => by
            rcases List.mem_cons.mp hcNd with rfl | hM1
            · cases hOpBin
            · simp only [List.mem_singleton] at hM1; subst hM1; cases hOpBin),
          (fun cNd hcNd hOpRed => by
            rcases List.mem_cons.mp hcNd with rfl | hM1
            · cases hOpRed
            · simp only [List.mem_singleton] at hM1; subst hM1; cases hOpRed),
          (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by
            rcases List.mem_cons.mp hcNd with rfl | hM1
            · cases hOpPool
            · simp only [List.mem_singleton] at hM1; subst hM1; cases hOpPool),
          (fun cNd hcNd _ hOpR => by
            rcases List.mem_cons.mp hcNd with rfl | hM1
            · cases hOpR
            · simp only [List.mem_singleton] at hM1; subst hM1; cases hOpR)⟩)
  | error e =>
    simp only [hAttrs] at hS2
    cases hMode : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hMode] at hS2
    | ok mode =>
      cases mode with
      | staticMatVec => simp [hMode] at hS2
      | dynamicMatMul scaleBits =>
        simp only [hMode] at hS2
        obtain ⟨hNoC, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
        obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
        obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
        obtain ⟨⟨bVid, bShape⟩, hBAct, hS6⟩ := except_bind_ok hS5
        cases hASh : aShape with
        | nil => simp [hASh] at hS6
        | cons m rA1 =>
          cases rA1 with
          | nil => simp [hASh] at hS6
          | cons k rA2 =>
            cases rA2 with
            | cons _ _ => simp [hASh] at hS6
            | nil =>
              cases hBSh : bShape with
              | nil => simp [hASh, hBSh] at hS6
              | cons kB rB1 =>
                cases rB1 with
                | nil => simp [hASh, hBSh] at hS6
                | cons n rB2 =>
                  cases rB2 with
                  | cons _ _ => simp [hASh, hBSh] at hS6
                  | nil =>
                    simp only [hASh, hBSh] at hS6
                    split at hS6
                    · cases hS6
                    · rename_i hGuardNeg
                      cases hS6
                      have hGuard : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                          decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535)) = true := by
                        cases hG : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                            decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535))
                        · simp [hG] at hGuardNeg
                        · rfl
                      have hGuardProps : k = kB ∧ 2 ≤ m ∧ m ≤ 2048 ∧ 2 ≤ k ∧ k ≤ 32768 ∧ 1 ≤ n ∧ n ≤ 65535 := by
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
                        exact ⟨hGuard.1.1.1.1.1.1, hGuard.1.1.1.1.1.2, hGuard.1.1.1.1.2,
                          hGuard.1.1.1.2, hGuard.1.1.2, hGuard.1.2, hGuard.2⟩
                      rcases hGuardProps with ⟨hKeq, hMGe, hMLe, hKGe, hKLe, hNGe, hNLe⟩
                      subst hKeq
                      obtain ⟨hFin, hNz⟩ := parseOnnxGemmMode_dynamicMatMul_scale_ok hMode
                      have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [m, k], false) :=
                        hASh ▸ lookupActivation_ok hAAct
                      have hLuB' : lookupLowerMap mp nd.inputs[1]! = some (bVid, [k, n], false) :=
                        hBSh ▸ lookupActivation_ok hBAct
                      obtain ⟨_, tvAO, tvAC, hOnnxA, hCoreA, hShAO, hShAC, _⟩ :=
                        hRel.2.1 nd.inputs[0]! aVid [m, k] false hLuA'
                      obtain ⟨_, tvBO, tvBC, hOnnxB, hCoreB, hShBO, hShBC, _⟩ :=
                        hRel.2.1 nd.inputs[1]! bVid [k, n] false hLuB'
                      have hCoreShA : onnxShapeToCoreShape [m, k] = [1, m, k] := by
                        unfold onnxShapeToCoreShape
                        simp [show m ≥ 2 by omega, show k ≥ 1 by omega]
                      have hCoreShB : onnxShapeToCoreShape [k, n] = [1, k, n] := by
                        unfold onnxShapeToCoreShape
                        simp [show k ≥ 2 by omega, show n ≥ 1 by omega]
                      have hCoreShY : onnxShapeToCoreShape [m, n] = [1, m, n] := by
                        unfold onnxShapeToCoreShape
                        simp [show m ≥ 2 by omega, show n ≥ 1 by omega]
                      have hShAC' : tvAC.shape = [1, m, k] := by simpa [hCoreShA] using hShAC
                      have hShBC' : tvBC.shape = [1, k, n] := by simpa [hCoreShB] using hShBC
                      let a3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvAO
                      let b3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvBO
                      have hShA3O : a3O.shape = [1, m, k] := by
                        simp [a3O, liftOnnxToCoreTensorVal, hShAO, hCoreShA]
                      have hShB3O : b3O.shape = [1, k, n] := by
                        simp [b3O, liftOnnxToCoreTensorVal, hShBO, hCoreShB]
                      obtain ⟨y3O, hEvalMmO, hY3OSh, hY3ONN⟩ :=
                        evalCoreMatmulVal_exists_2d scaleBits a3O b3O m k n hShA3O hShB3O
                          ⟨hMGe, hMLe⟩ ⟨hKGe, hKLe⟩ ⟨hNGe, hNLe⟩ hFin hNz
                      obtain ⟨yCore, hEvalMmC, hYCoreSh, _⟩ :=
                        evalCoreMatmulVal_exists_2d scaleBits tvAC tvBC m k n hShAC' hShBC'
                          ⟨hMGe, hMLe⟩ ⟨hKGe, hKLe⟩ ⟨hNGe, hNLe⟩ hFin hNz
                      have hProdY : shapeProd [m, n] = shapeProd y3O.shape := by
                        rw [hY3OSh]; simp [shapeProd]
                      let yOnnx : TensorVal UInt16 := {
                        shape := [m, n]
                        data := fun idx => y3O.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
                      }
                      have hYOnnxNN : ∀ idx, isF16NaN (yOnnx.data idx) = false :=
                        fun idx => hY3ONN _
                      have hTvMkEq : ∀ {s1 s2 : List Nat} (hs : s1 = s2)
                          (d1 : Fin (shapeProd s1) → UInt16) (d2 : Fin (shapeProd s2) → UInt16),
                          (∀ i : Fin (shapeProd s1), d1 i = d2 ⟨i.val, hs ▸ i.isLt⟩) →
                          (⟨s1, d1⟩ : TensorVal UInt16) = ⟨s2, d2⟩ := by
                        intro s1 s2 hs d1 d2 hd
                        subst hs; congr 1; funext i; exact hd i
                      have hLiftY : y3O = liftOnnxToCoreTensorVal yOnnx := by
                        cases y3O with
                        | mk sh3 d3 =>
                          dsimp only at hY3OSh
                          subst hY3OSh
                          dsimp only [liftOnnxToCoreTensorVal, yOnnx]
                          have hShEq : ([1, m, n] : List Nat) = onnxShapeToCoreShape [m, n] := hCoreShY.symm
                          exact hTvMkEq hShEq _ _ (fun _ => rfl)
                      let outName := nd.outputs[0]!
                      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                        rw [← hRel.1 outName]; exact hNotDup
                      have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                        unfold evalOnnxNode
                        simp only [hDomOk, hOpGemm, hArity, hAttrs, hMode, hNoC,
                          hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                          hOnnxA, hOnnxB]
                        split
                        · rename_i m_o k_o kB_o n_o hAO hBO
                          have hA2 : [m_o, k_o] = [m, k] := hAO.symm.trans hShAO
                          have hB2 : [kB_o, n_o] = [k, n] := hBO.symm.trans hShBO
                          have hmEq : m_o = m := by injection hA2
                          have hkEq : k_o = k := by injection hA2 with _ hA3; injection hA3
                          have hkBEq : kB_o = k := by injection hB2
                          have hnEq : n_o = n := by injection hB2 with _ hB3; injection hB3
                          rcases hmEq.symm with rfl; rcases hkEq.symm with rfl; rcases hkBEq.symm with rfl; rcases hnEq.symm with rfl
                          simp only [hGuard, ↓reduceDIte]
                          have hA3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, m, k]), idx.val < shapeProd tvAO.shape),
                              (⟨[1, m, k], fun idx => tvAO.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = a3O := by
                            intro hP
                            dsimp only [a3O, liftOnnxToCoreTensorVal]
                            have hEq : ([1, m, k] : List Nat) = onnxShapeToCoreShape tvAO.shape := by
                              rw [hShAO, hCoreShA]
                            exact hTvMkEq hEq _ _ (fun _ => rfl)
                          have hB3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, k, n]), idx.val < shapeProd tvBO.shape),
                              (⟨[1, k, n], fun idx => tvBO.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = b3O := by
                            intro hP
                            dsimp only [b3O, liftOnnxToCoreTensorVal]
                            have hEq : ([1, k, n] : List Nat) = onnxShapeToCoreShape tvBO.shape := by
                              rw [hShBO, hCoreShB]
                            exact hTvMkEq hEq _ _ (fun _ => rfl)
                          rw [hA3Eq, hB3Eq, hEvalMmO]
                          simp only [hY3OSh, ↓reduceDIte, pure, Except.pure]
                          rfl
                        · rename_i hContra
                          exact False.elim (hContra m k k n hShAO hShBO)
                      let coreNdDef : IRNode CoreOp := {
                        name := if nd.name.isEmpty then outName else nd.name
                        op := .matmul false false scaleBits
                        inputs := #[aVid, bVid]
                        outputs := #[(nextVid, { shape := #[1, m, n], dtype := .fp16 })]
                      }
                      have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
                          some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
                        have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef
                          [liftFp16Tensor tvAC, liftFp16Tensor tvBC] nextVid _ yCore rfl
                          (by simp [coreNdDef, lookupAll, hCoreA, hCoreB])
                          (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                                unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalMmC])
                          (by simpa using hYCoreSh)
                        simp [evalNodes, hNd]
                      have hOutDimsOnnx : (onnxShapeToDims? [m, n]).isSome = true := by
                        rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY]
                        unfold logicalToDims?
                        simp [show m > 0 by omega, show n > 0 by omega]
                      have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName)
                        (outShape := [m, n]) (yOnnx := yOnnx) (yCore := yCore) false
                        hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
                        rfl (by simpa [hCoreShY] using hYCoreSh) (fun _ => hOutDimsOnnx)
                      exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
                        hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
                        (fun hNN => by
                          refine ⟨?_, hYOnnxNN⟩
                          have hAE : tvAC = a3O := (allNonNaNAndEq_val_eq_lift hNN hLuA' hOnnxA hCoreA).1
                          have hBE : tvBC = b3O := (allNonNaNAndEq_val_eq_lift hNN hLuB' hOnnxB hCoreB).1
                          rw [hAE, hBE] at hEvalMmC
                          have hS := Option.some.inj (hEvalMmC.symm.trans hEvalMmO)
                          cases hS
                          exact hLiftY)
                        (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                        (fun _ _ _ _ _ => ⟨
                          (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
                          (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
                          (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
                          (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerConcat_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOpCat : nd.opType = "Concat")
    (hStep : lowerConcat nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerConcat at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨ax, hAxis, hS2⟩ := except_bind_ok hS1
  have hAxOne : ax = 1 := parseOnnxConcatAxis_eq_one hAxis
  subst hAxOne
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨inInfos, hInActs, hS4⟩ := except_bind_ok hS3
  obtain ⟨outShape, hResCat, hS5⟩ := except_bind_ok hS4
  cases hS5
  obtain ⟨tsO, tsC, hOnnxIns, hCoreIns, hShO, hShC, hNNIns⟩ := lookupActivations_sim hRel hInActs
  have hResCatO : resolveOnnxConcat (tsO.map (·.shape)) = .ok outShape := by
    rw [hShO]; exact hResCat
  have hAllSh4D : ∀ sh ∈ inInfos.map Prod.snd, sh.length = 4 := by
    have hCat := hResCat
    cases hList : inInfos.map Prod.snd with
    | nil => rw [hList] at hCat; unfold resolveOnnxConcat at hCat; cases hCat
    | cons s0 rest0 =>
      cases rest0 with
      | nil => rw [hList] at hCat; unfold resolveOnnxConcat at hCat; cases hCat
      | cons s1 rest1 =>
        rw [hList] at hCat
        unfold resolveOnnxConcat at hCat
        dsimp only at hCat
        split at hCat
        · obtain ⟨_, h1⟩ := except_ite_throw_ok hCat
          obtain ⟨totalC, hAux, _⟩ := except_bind_ok h1
          intro sh hMem
          rcases List.mem_cons.mp hMem with rfl | hMemRest
          · rfl
          · have hAuxAll : ∀ (h0 w0 accC tot : Nat) (ls : List (List Nat)),
                resolveOnnxConcatShapesAux h0 w0 accC ls = .ok tot →
                ∀ s ∈ ls, s.length = 4 := by
              intro h0 w0 accC tot ls hA
              induction ls generalizing accC with
              | nil => intro _ hm; cases hm
              | cons a tl ihA =>
                unfold resolveOnnxConcatShapesAux at hA
                split at hA
                · split at hA
                  · cases hA
                  · split at hA
                    · cases hA
                    · intro s hs
                      rcases List.mem_cons.mp hs with rfl | hs'
                      · rfl
                      · exact ihA _ hA s hs'
                · cases hA
            exact hAuxAll _ _ _ _ _ hAux sh hMemRest
        · cases hCat
  have hCoreLen4 : ∀ sh : List Nat, sh.length = 4 → onnxShapeToCoreShape sh = sh := by
    intro sh hLen
    rcases sh with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp [onnxShapeToCoreShape] at hLen ⊢
  have hMapIdOf : ∀ {α : Type} (f : α → α) (l : List α), (∀ x ∈ l, f x = x) → l.map f = l := by
    intro α f l hf
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
  have hMapCoreId : (inInfos.map Prod.snd).map onnxShapeToCoreShape = inInfos.map Prod.snd :=
    hMapIdOf _ _ (fun sh hMem => hCoreLen4 sh (hAllSh4D sh hMem))
  have hResCatC : resolveOnnxConcat (tsC.map (·.shape)) = .ok outShape := by
    rw [hShC, hMapCoreId]; exact hResCat
  obtain ⟨hOutDimsSome, yOnnx, hEvalCatO, hYOnnxSh, hYOnnxNN⟩ := evalConcat_1_exists_4d hResCatO
  obtain ⟨_, yCore, hEvalCatC, hYCoreSh, _⟩ := evalConcat_1_exists_4d hResCatC
  obtain ⟨outD, hOutD⟩ := Option.isSome_iff_exists.mp hOutDimsSome
  have hOutNoLift : onnxShapeToCoreShape outShape = outShape :=
    onnxShapeToCoreShape_of_logicalToDims? hOutD
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNode
    simp only [hDomOk, hOpCat, Bool.false_eq_true, ↓reduceIte]
    unfold evalOnnxConcat
    simp only [bind, Except.bind, hArity, hAxis, outName, hOutNonEmpty, hNotDupOnnx,
      Bool.false_eq_true, ↓reduceIte, hOnnxIns, hResCatO, hEvalCatO, pure, Except.pure]
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .concat 1
    inputs := (inInfos.map Prod.fst).toArray
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef (tsC.map liftFp16Tensor) nextVid _ yCore rfl
      (by simpa [coreNdDef] using hCoreIns)
      (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEvalCatC])
      (by simpa using hYCoreSh)
    simp [evalNodes, hNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    hYOnnxSh (by simpa [hOutNoLift] using hYCoreSh)
    (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) hEvalNd hEvalCoreStep
    (fun hNN => by
      obtain ⟨hTsEq, hTsNN⟩ := hNNIns hNN
      have hLiftId : tsO.map liftOnnxToCoreTensorVal = tsO :=
        hMapIdOf _ _ (fun t ht =>
          liftOnnxToCoreTensorVal_eq_self t
            (hCoreLen4 t.shape (hAllSh4D t.shape (hShO ▸ List.mem_map_of_mem ht))))
      have hTsEq' : tsC = tsO := hTsEq.trans hLiftId
      have hYEq : yCore = liftOnnxToCoreTensorVal yOnnx := by
        rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hOutNoLift])]
        rw [hTsEq'] at hEvalCatC
        exact Option.some.inj (hEvalCatC.symm.trans hEvalCatO)
      exact ⟨hYEq, hYOnnxNN hTsNN⟩)
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ _ _ _ => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
      (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerGeneralLut_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (lspec : Lut.LutSpec) (tbl : Machine.LutTable) (preScale : UInt16)
    (inVid : ValueId) (inShape : List Nat) (dIn : TensorDims)
    (hAct : extractNeActOp? (.lut lspec) = some (.generalLut tbl preScale none))
    (hDIn : logicalToDims? inShape = some dIn)
    (hLu : lookupLowerMap mp nd.inputs[0]! = some (inVid, inShape, false))
    (hNotDup : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hEvalOnnxFn : ∀ tvInO yOnnx,
      onnxValEnvLookup envOnnx nd.inputs[0]! = some tvInO →
      tvInO.shape = inShape →
      evalCoreLutVal (.lut lspec) tvInO { shape := inShape.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode envOnnx nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx))
    (hEqTuple : (nv1, mp1, coreNds) = (nextVid + 1, (nd.outputs[0]!, nextVid, inShape, false) :: mp, [{
      name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      op := .lut (.lut lspec)
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
    }]))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  rcases Prod.mk.inj hEqTuple with ⟨rfl, hTuple2⟩
  rcases Prod.mk.inj hTuple2 with ⟨rfl, rfl⟩
  obtain ⟨_, tvInO, tvInC, hOnnxIn, hCoreIn, hTvOSh, hTvCSh, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  have hInNoLift : onnxShapeToCoreShape inShape = inShape := onnxShapeToCoreShape_of_logicalToDims? hDIn
  have hTvCSh' : tvInC.shape = inShape := by simpa [hInNoLift] using hTvCSh
  let actOp : NeActOpDesc := .generalLut tbl preScale none
  let outName := nd.outputs[0]!
  let yOnnx : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInO (hTvOSh ▸ hDIn) ch r col))
  let yCore : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh' ▸ hDIn) ch r col))
  have hEvalO : evalCoreLutVal (.lut lspec) tvInO { shape := inShape.toArray, dtype := .fp16 } = some [yOnnx] :=
    evalCoreLutVal_any (.lut lspec) actOp hAct inShape dIn hDIn tvInO hTvOSh
  have hEvalC : coreFp16EvalCompute (.lut (.lut lspec)) [tvInC] [{ shape := inShape.toArray, dtype := .fp16 }] = some [yCore] :=
    evalCoreLutVal_any (.lut lspec) actOp hAct inShape dIn hDIn tvInC hTvCSh'
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut (.lut lspec)
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
  }
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor yCore)) := by
    have hNd := evalSingleOutputNode_coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvInC] nextVid _ yCore rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalC])
      (by simp [yCore, tensorToTensorValLogical])
    simp [evalNodes, hNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (outShape := inShape)
    (yOnnx := yOnnx) (yCore := yCore)
    false hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (by simp [yCore, tensorToTensorValLogical, hInNoLift])
    (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hDIn]; rfl)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hRel hNotDup (Nat.le_refl _) (fun _ _ => rfl) (hEvalOnnxFn tvInO yOnnx hOnnxIn hTvOSh hEvalO) hEvalCoreStep
    (fun hNN => by
      obtain ⟨hEqIn, _⟩ := allNonNaNAndEq_val_eq hNN hLu hOnnxIn hCoreIn (Or.inr (by rw [hTvOSh, hInNoLift]))
      refine ⟨?_, fun idx => ?_⟩
      · rw [liftOnnxToCoreTensorVal_of_logicalToDims (by simpa [yOnnx, tensorToTensorValLogical] using hDIn)]
        subst hEqIn; rfl
      · dsimp only [yOnnx, tensorToTensorValLogical, actOp, NeActOpDesc.eval]
        exact isF16NaN_lutTable_eval tbl preScale none _ false)
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ _ _ _ => ⟨
      (fun cNd hcNd _ _ hOpBin => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpBin),
      (fun cNd hcNd hOpRed => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpPool),
      (fun cNd hcNd _ hOpR => by simp only [List.mem_singleton] at hcNd; subst hcNd; cases hOpR)⟩)

private theorem lowerSigmoid_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "Sigmoid")
    (hStep : lowerSigmoid nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerSigmoid at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨dIn, hValSh, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨⟩, hLutOk, hS6⟩ := except_bind_ok hS5
  cases hS6
  obtain ⟨hDIn, _⟩ := validateOnnxActShape_ok hValSh
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLutOk
  exact lowerGeneralLut_sim .sigmoid tbl preScale inVid inShape dIn hEx hDIn
    (lookupActivation_ok hInAct) hNotDup
    (fun tvInO yOnnx hOnnxIn hTvOSh hEvalO => by
      unfold evalOnnxNode
      simp only [hDomOk, hOp, Bool.false_eq_true, ↓reduceIte]
      unfold evalOnnxSigmoid
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
      simp only [bind, Except.bind, hArity, hAttrs, hOutNonEmpty, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hTvOSh, hValSh, hEvalO, pure, Except.pure])
    rfl hTail hRel hInit ih

private theorem lowerHardSigmoid_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "HardSigmoid")
    (hStep : lowerHardSigmoid nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerHardSigmoid at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hs, hHsAttrs, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨dIn, hValSh, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨⟩, hLutOk, hS6⟩ := except_bind_ok hS5
  cases hS6
  obtain ⟨hDIn, _⟩ := validateOnnxActShape_ok hValSh
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLutOk
  exact lowerGeneralLut_sim (.hardSigmoid hs.alpha 0.5) tbl preScale inVid inShape dIn hEx hDIn
    (lookupActivation_ok hInAct) hNotDup
    (fun tvInO yOnnx hOnnxIn hTvOSh hEvalO => by
      unfold evalOnnxNode
      simp only [hDomOk, hOp, Bool.false_eq_true, ↓reduceIte]
      unfold evalOnnxHardSigmoid
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
      simp only [bind, Except.bind, hArity, hHsAttrs, hOutNonEmpty, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hTvOSh, hValSh, hEvalO, pure, Except.pure])
    rfl hTail hRel hInit ih

private theorem lowerHardSwish_sim
    {inits : List OnnxInitSpec} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hOp : nd.opType = "HardSwish")
    (hStep : lowerHardSwish nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult rest nextVid nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult (nd :: rest) nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerHardSwish at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨dIn, hValSh, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨⟩, hLutOk, hS6⟩ := except_bind_ok hS5
  cases hS6
  obtain ⟨hDIn, _⟩ := validateOnnxActShape_ok hValSh
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLutOk
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hTvOSh, hTvCSh, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  have hInNoLift : onnxShapeToCoreShape inShape = inShape := onnxShapeToCoreShape_of_logicalToDims? hDIn
  have hTvCSh' : tvInC.shape = inShape := by simpa [hInNoLift] using hTvCSh
  obtain ⟨hAlignSelf, hBcSelf⟩ := alignToLogical_self_of_logicalToDims hDIn
  let actOp : NeActOpDesc := .generalLut tbl preScale none
  let lspec : Lut.LutSpec := .hardSigmoid hardSwishAlpha 0.5
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let hOnnx : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInO (hTvOSh ▸ hDIn) ch r col))
  let hCore : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh' ▸ hDIn) ch r col))
  have hEvalHO : evalCoreLutVal (.lut lspec) tvInO outTy = some [hOnnx] :=
    evalCoreLutVal_any (.lut lspec) actOp hEx inShape dIn hDIn tvInO hTvOSh
  have hEvalHC : coreFp16EvalCompute (.lut (.lut lspec)) [tvInC] [outTy] = some [hCore] :=
    evalCoreLutVal_any (.lut lspec) actOp hEx inShape dIn hDIn tvInC hTvCSh'
  have hHOnnxSh : hOnnx.shape = inShape := rfl
  have hHCoreSh : hCore.shape = inShape := rfl
  obtain ⟨yOnnx, hEvalMulO, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreBinaryVal_pe_exists .mul (Or.inr (Or.inr rfl)) tvInO hOnnx inShape dIn dIn dIn hDIn
      (hTvOSh.symm ▸ hAlignSelf) (hHOnnxSh.symm ▸ hAlignSelf)
      (by rw [hTvOSh, hHOnnxSh]; exact Nat.max_self _) hBcSelf
  obtain ⟨yCore, hEvalMulC, hYCoreSh, _⟩ :=
    evalCoreBinaryVal_pe_exists .mul (Or.inr (Or.inr rfl)) tvInC hCore inShape dIn dIn dIn hDIn
      (hTvCSh'.symm ▸ hAlignSelf) (hHCoreSh.symm ▸ hAlignSelf)
      (by rw [hTvCSh', hHCoreSh]; exact Nat.max_self _) hBcSelf
  let outName := nd.outputs[0]!
  let baseName := if nd.name.isEmpty then outName else nd.name
  let hNode : IRNode CoreOp := {
    name := s!"{baseName}_hsig"
    op := .lut (.lut lspec)
    inputs := #[inVid]
    outputs := #[(nextVid, outTy)]
  }
  let mulNode : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[inVid, nextVid]
    outputs := #[(nextVid + 1, outTy)]
  }
  let envMid : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor hCore)
  have hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v := fun v hv => by
    simp only [envMid, Env.set]
    have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
    simp [hNe]
  have hMidPresHi : ∀ v, nextVid + 1 ≤ v → envMid v = envCore v := fun v hv => by
    simp only [envMid, Env.set]
    have hNe : (v == nextVid) = false := beq_false_of_ne (by omega)
    simp [hNe]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNode
    simp only [hDomOk, hOp, Bool.false_eq_true, ↓reduceIte]
    unfold evalOnnxHardSwish
    simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
      Bool.false_eq_true, ↓reduceIte, hOnnxIn, hTvOSh, hValSh, pure, Except.pure]
    change (match evalCoreLutVal (.lut lspec) tvInO outTy with
      | some [h] =>
        match evalCoreBinaryVal .mul tvInO h outTy with
        | some [y] => Except.ok ((outName, y) :: envOnnx)
        | _ => _
      | _ => _) = Except.ok ((outName, yOnnx) :: envOnnx)
    rw [hEvalHO]
    dsimp only [outTy]
    rw [hEvalMulO]
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [hNode, mulNode] =
      some (Env.set envMid (nextVid + 1) (liftFp16Tensor yCore)) := by
    have hNd1 := evalSingleOutputNode_coreFp16QuantSem envCore hNode [liftFp16Tensor tvInC] nextVid outTy hCore rfl
      (by simp [hNode, lookupAll, hCoreIn])
      (by simp [hNode, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalHC])
      (by simp [outTy, hHCoreSh])
    have hEnvMidIn : envMid inVid = some (liftFp16Tensor tvInC) := by
      rw [hMidPresLo inVid hInLt]; exact hCoreIn
    have hEnvMidH : envMid nextVid = some (liftFp16Tensor hCore) := by
      simp [envMid, Env.set]
    have hNd2 := evalSingleOutputNode_coreFp16QuantSem envMid mulNode
      [liftFp16Tensor tvInC, liftFp16Tensor hCore] (nextVid + 1) outTy yCore rfl
      (by simp [mulNode, lookupAll, hEnvMidIn, hEnvMidH])
      (by simp [mulNode, outTy, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvalMulC])
      (by simpa [outTy] using hYCoreSh)
    simp [evalNodes, hNd1, envMid, hNd2]
  have hYEqOfInputEq : tvInO = tvInC → yCore = liftOnnxToCoreTensorVal yOnnx := by
    intro hE; subst hE
    rw [liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hInNoLift])]
    have hHEq : hCore = hOnnx := rfl
    rw [hHEq] at hEvalMulC
    have hS := Option.some.inj (hEvalMulC.symm.trans hEvalMulO)
    cases hS; rfl
  have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (outName := outName) false
    hRel (Nat.le_succ _) hMidPresLo hMidPresHi hYOnnxSh (by simpa [hInNoLift] using hYCoreSh)
    (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hDIn]; rfl)
  exact lowerOnnxNodes_sim_compose (emitted := [hNode, mulNode]) (envMid := envMid) (nvMid := nextVid + 1)
    hRel hNotDup (Nat.le_succ _) hMidPresLo hEvalNd hEvalCoreStep
    (fun hNN => ⟨hYEqOfInputEq (allNonNaNAndEq_val_eq hNN hLu hOnnxIn hCoreIn (Or.inr (by rw [hTvOSh, hInNoLift]))).1, hYOnnxNN⟩)
    (ih (nextVid + 2) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    (fun _ _ hCorePres hMapPres hVidPres => ⟨
      (fun cNd hcNd _ _ hOpBin x z out outTy' hInEq hOutEq hX _ => by
        rcases List.mem_cons.mp hcNd with rfl | hcNd1
        · cases hOpBin
        · simp only [List.mem_singleton] at hcNd1; subst hcNd1
          have hInList := congrArg Array.toList hInEq
          have hOutList := congrArg Array.toList hOutEq
          simp only [mulNode, List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
          rcases hInList with ⟨rfl, rfl⟩; rcases hOutList with ⟨rfl, _⟩
          have hIE := onnxCoreVidEq_input_eq_mid hNotDup hLu hInLt (Nat.le_succ _) hMidPresLo
            hOnnxIn hCoreIn hCorePres hMapPres hX
          have hIE' : tvInO = tvInC := by
            simpa [liftOnnxToCoreTensorVal_eq_self tvInO (by rw [hTvOSh, hInNoLift])] using hIE.symm
          exact hVidPres (nextVid + 1) (Nat.lt_succ_self _)
            (onnxCoreVidEq_out_step_mid false hRel (Nat.le_succ _) (hYEqOfInputEq hIE'))),
      (fun cNd hcNd hOpRed => by
        rcases List.mem_cons.mp hcNd with rfl | hcNd1
        · cases hOpRed
        · simp only [List.mem_singleton] at hcNd1; subst hcNd1; cases hOpRed),
      (fun cNd hcNd _ _ _ _ _ _ _ hOpPool => by
        rcases List.mem_cons.mp hcNd with rfl | hcNd1
        · cases hOpPool
        · simp only [List.mem_singleton] at hcNd1; subst hcNd1; cases hOpPool),
      (fun cNd hcNd _ hOpR => by
        rcases List.mem_cons.mp hcNd with rfl | hcNd1
        · cases hOpR
        · simp only [List.mem_singleton] at hcNd1; subst hcNd1; cases hOpR)⟩)

theorem lowerOnnxNodes_sim
    (inits : List OnnxInitSpec) (nodes : List OnnxNode)
    (nextVid nextVid' : Nat) (mp mp' : OnnxLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerNodesSimResult nodes nextVid nextVid' mp mp' acc coreNodes envOnnx envCore := by
  induction nodes generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    refine ⟨envOnnx, envCore, [], by simp, rfl, rfl, hRel, id,
      fun _ _ => rfl, fun _ _ _ _ h => ⟨h, rfl⟩, fun _ _ h => h,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at hLower
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok hLower
    have hStepUnf := hStep
    unfold lowerOnnxNode at hStepUnf
    obtain ⟨hDomOk, hS1⟩ := except_ite_throw_ok hStepUnf
    cases hOp : nd.opType with
    | _ =>
      rw [hOp] at hS1
      split at hS1
      · rename_i hStr
        exact lowerRelu_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerClip_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerSigmoid_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerHardSigmoid_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerHardSwish_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerOnnxPeBinary_sim (Or.inl rfl)
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hStr, Bool.false_eq_true, ↓reduceIte])
          hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerOnnxPeBinary_sim (Or.inr (Or.inl rfl))
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hStr, Bool.false_eq_true, ↓reduceIte])
          hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerOnnxPeBinary_sim (Or.inr (Or.inr rfl))
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hStr, Bool.false_eq_true, ↓reduceIte])
          hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerConv_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerGlobalAveragePool_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerPool_sim (kind := .max)
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hStr, Bool.false_eq_true, ↓reduceIte])
          hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerPool_sim (kind := .avg)
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hStr, Bool.false_eq_true, ↓reduceIte])
          hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerFlatten_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerGemm_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · rename_i hStr
        exact lowerConcat_sim hDomOk (hOp.trans hStr) hS1 hTail hRel hInit ih
      · cases hS1

theorem resolveOnnxOutputs_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRes : resolveOnnxOutputs mp vis = .ok outVids)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hOutsEq : ∀ v ∈ outVids, OnnxCoreVidEq mp envOnnx envCore v) :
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
      obtain ⟨_, tvO, tvC, hOnnxR, hCoreR, hTvOSh, _, hDimsFn⟩ := hRel.2.1 vi.name outVid outShape outIsC hLu
      have hDimsSome : (onnxShapeToDims? outShape).isSome = true := hDimsFn hNotC
      obtain ⟨tv, hOnnx, hCore⟩ := hOutsEq outVid List.mem_cons_self vi.name outShape outIsC hLu
      have hTvEqO : tv = tvO := Option.some.inj (hOnnx.symm.trans hOnnxR)
      have hTvSh : tv.shape = outShape := hTvEqO ▸ hTvOSh
      obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
      have hDCore : logicalToDims? (onnxShapeToCoreShape tv.shape) = some d := by
        rw [hTvSh]; exact (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans hDOnnx
      have hCore' : envCore outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tv)) := by
        simpa [hNotC] using hCore
      obtain ⟨ysTail, surfsTail, hEvTail, hColTail, hLenTail, hAtTail⟩ :=
        ih tailVids hRest (fun v hv => hOutsEq v (List.mem_cons_of_mem _ hv))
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

end Vane.Proofs.E2E
