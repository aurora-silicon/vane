module

public import Vane.Proofs.E2E.ValidateBridge.SameShapeEvalSteps

public section

/-!
# Node-level and graph-level ONNX-to-core evaluation agreement for extracted nodes. (`Vane.Proofs.E2E.ValidateBridge.NodeAgreement`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Lut
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Float16
open Vane.Tiling

set_option maxHeartbeats 800000 in
private theorem evalNode_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {envO envO' envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNode onnxCoreQuantSem envO nd = some envO') :
    ∃ envC', evalNode coreFp16QuantSem envC nd = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv envO' envC' := by
  rcases nd with ⟨name, op, inputs, outputs⟩
  cases hOutList : outputs.toList with
  | nil => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
    | nil =>
      rcases o with ⟨outId, outTy⟩
      cases hDup : ((lookupLogicalShape envS outId).isSome ||
          (lookupCoreConst cEnv outId).isSome || (lookupCoreQuant mat.qEnv outId).isSome) with
      | true =>
        unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
        rw [hDup] at hExt; cases hExt
      | false =>
        have hDup' := hDup
        simp only [Bool.or_eq_false_iff] at hDup'
        have hFreshS : (lookupLogicalShape envS outId).isSome = false := hDup'.1.1
        have hFreshC : (lookupCoreConst cEnv outId).isSome = false := hDup'.1.2
        have hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false := hDup'.2
        obtain ⟨insO, yO, hLuO, hOpO, hYShTy, rfl⟩ := evalNode_single_elim hOutList hEvalO
        cases op with
        | const payload =>
          have hNeLut : ∀ act, CoreOp.const payload ≠ .lut act := fun _ h => by cases h
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          cases payload with
          | quant q =>
            dsimp only at hExt
            split at hExt
            · cases hExt
            · rename_i hCnd
              have hEmpty : inputs.toList = [] := by
                cases hIL : inputs.toList with
                | nil => rfl
                | cons _ _ =>
                  have : inputs.isEmpty = false := by
                    simp [Array.isEmpty, ← Array.length_toList, hIL]
                  simp [this] at hCnd
              rw [hEmpty] at hLuO; unfold lookupAll at hLuO; cases hLuO
              split at hExt
              · split at hExt
                · cases hExt
                  refine ⟨Env.set envC outId yO,
                    evalNode_single_intro hOutList (by rw [hEmpty]; rfl) hOpO hYShTy,
                    sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
                      (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])
                      (fun hc => by rw [hFreshC] at hc; cases hc)⟩
                · cases hExt
              · cases hExt
          | fp16 _ | f32 _ =>
            dsimp only at hExt
            split at hExt
            · cases hExt
            · rename_i hCnd
              have hEmpty : inputs.toList = [] := by
                cases hIL : inputs.toList with
                | nil => rfl
                | cons _ _ =>
                  have : inputs.isEmpty = false := by
                    simp [Array.isEmpty, ← Array.length_toList, hIL]
                  simp [this] at hCnd
              rw [hEmpty] at hLuO; unfold lookupAll at hLuO; cases hLuO
              split at hExt
              · cases hExt
                have hFpYO : IsFp16Val yO := by
                  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hOpO
                  dsimp only [unliftFp16Tensors?] at hOpO
                  simp only [Option.map_eq_some_iff] at hOpO
                  rcases hOpO with ⟨ysF, _, hMap⟩
                  cases ysF with
                  | nil => cases hMap
                  | cons yF rest =>
                    cases rest with
                    | cons _ _ => cases hMap
                    | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMap
                      subst hMap; exact isFp16Val_liftFp16Tensor yF
                refine ⟨Env.set envC outId yO,
                  evalNode_single_intro hOutList (by rw [hEmpty]; rfl) hOpO hYShTy,
                  sameShapeAndConst_set_eq hInv hFreshS
                    (fun v hne => by rw [lookupCoreConst_cons_ne hne]) (fun _ _ => rfl)
                    (fun _ => hFpYO)⟩
              · cases hExt
        | dequantize fmt =>
          have hNeLut : ∀ act, CoreOp.dequantize fmt ≠ .lut act := fun _ h => by cases h
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt
          · cases hExt
          · cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons qId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt hLuO; dsimp only at hExt
                cases hQ : lookupCoreQuant mat.qEnv qId with
                | none => rw [hQ] at hExt; cases hExt
                | some qEnt =>
                  rcases qEnt with ⟨isD, qSh, qW⟩
                  cases isD with
                  | true => rw [hQ] at hExt; cases hExt
                  | false =>
                    rw [hQ] at hExt; dsimp only at hExt
                    split at hExt
                    · cases hExt
                      obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
                      obtain ⟨xC, hxC, _, _, hEq⟩ := sameShapeAndConst_lookup hInv hxO
                      have hxEq : xO = xC := hEq (Or.inr (by simp [hQ]))
                      subst hxEq
                      refine ⟨Env.set envC outId yO,
                        evalNode_single_intro hOutList (by rw [hInList]; simp [lookupAll, hxC]) hOpO hYShTy,
                        sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
                          (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])
                          (fun hc => by rw [hFreshC] at hc; cases hc)⟩
                    · cases hExt
        | elemUnary uop =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            split at hExt; · cases hExt
            split at hExt
            · cases hExt; exact ⟨rfl, rfl, rfl⟩
            · split at hExt
              · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
              · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
              · cases hExt
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact eval_single_compute_step hOutList hInList (by simp [hInS])
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ _ _ hSh hE => evalCoreUnaryVal_sameShape hSh hE)
            (fun _ _ hUn => by
              unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
              dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | lut act =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, hInList, hExt⟩ := unary_in_extract_elim hExt
          cases hInS : lookupLogicalShape envS inId with
          | none => rw [hInS] at hExt; cases hExt
          | some p =>
            cases hAct : extractNeActOp? act with
            | none => rw [hInS, hAct] at hExt; cases hExt
            | some actOp =>
              rw [hInS, hAct] at hExt; dsimp only at hExt
              split at hExt; · cases hExt
              cases hExt
              exact eval_single_compute_step hOutList hInList (by simp [hInS])
                hFreshC hFreshQ hInv hLuO hOpO hYShTy
                (fun _ _ _ hSh hE => onnxLut_to_coreLut_sameShape hSh hE)
                (fun _ _ hUn => by
                  simp [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
                    onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                    unliftFp16Tensors_single hUn])
        | pool kind kh kw sh sw pad excl =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, inLog, inDims, _, hInList, hInS, hExt⟩ := unary_extract_guard_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            split at hExt; · cases hExt
            split at hExt
            · split at hExt
              · cases kind <;> split at hExt <;> (dsimp only at hExt; split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩)
              · cases hExt
            · cases hExt
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact eval_single_compute_step hOutList hInList (by rw [hInS]; rfl)
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ _ _ hSh hE => evalCorePoolVal_sameShape hSh hE)
            (fun _ _ hUn => by
              unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
              dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | reduce rop axes keepDims eps =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          rw [hDup] at hExt; rw [ite_eq_else Bool.false_ne_true] at hExt
          obtain ⟨outD, inId, inLog, inDims, _, hInList, hInS, hExt⟩ := unary_extract_guard_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
            | none => rw [hAx] at hExt; cases hExt
            | some ax =>
              rcases ax with ⟨rc, rh, rw_⟩
              rw [hAx] at hExt; dsimp only at hExt
              by_cases hExp : (expectedReduceLogicalShape? inLog rc rh rw_ != some outTy.shape.toList) = true
              · rw [ite_eq_then hExp] at hExt; cases hExt
              · rw [ite_eq_else hExp] at hExt
                by_cases hDimBad : (outD.c != (if rc then 1 else inDims.c) ||
                    outD.h != (if rh then 1 else inDims.h) || outD.w != (if rw_ then 1 else inDims.w)) = true
                · rw [ite_eq_then hDimBad] at hExt; cases hExt
                · rw [ite_eq_else hDimBad] at hExt
                  by_cases hW : (rw_ || inDims.w == 1) = true
                  · rw [ite_eq_then hW] at hExt
                    split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
                  · rw [ite_eq_else hW] at hExt
                    by_cases hCh : (rc && !rh && !rw_ && inDims.w > 1) = true
                    · rw [ite_eq_then hCh] at hExt
                      by_cases hSup : rop.isNeChannelSupported = true
                      · rw [ite_eq_then hSup] at hExt
                        split at hExt
                        · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
                        · cases hExt
                      · rw [ite_eq_else hSup] at hExt
                        by_cases hCLe : inDims.c ≤ 65535
                        · rw [ite_eq_then hCLe] at hExt
                          cases rop with
                          | rsqrtMeanSquare | rsqrtSumSquare =>
                            dsimp only at hExt
                            split at hExt; · cases hExt
                            split at hExt; · cases hExt
                            · split at hExt <;> cases hExt <;> exact ⟨rfl, rfl, rfl⟩
                          | sumSquare => dsimp only at hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
                          | l2 | invSum =>
                            dsimp only at hExt; split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
                          | _ => dsimp only at hExt; cases hExt
                        · rw [ite_eq_else hCLe] at hExt; cases hExt
                    · rw [ite_eq_else hCh] at hExt; cases hExt
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact eval_single_compute_step hOutList hInList (by simp [hInS])
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ _ _ hSh hE => evalCoreReduceVal_sameShape hSh hE)
            (fun _ _ hUn => by
              unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
              dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | slice beg en st =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact evalNode_unary_view_of_extracted hOutList hInList (by rw [hInS]; rfl)
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ => by unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics; exact ⟨rfl, rfl⟩)
            (fun hSh hO hC hE => evalSlice_sameShape hSh hO hC hE)
        | reshape targetShape =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact evalNode_unary_view_of_extracted hOutList hInList (by rw [hInS]; rfl)
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ => by unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics; exact ⟨rfl, rfl⟩)
            (fun hSh hO hC hE => evalReshape_sameShape hSh hO hC hE)
        | transpose perm =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
          have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
          rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
          exact evalNode_unary_view_of_extracted hOutList hInList (by rw [hInS]; rfl)
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun _ => by unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics; exact ⟨rfl, rfl⟩)
            (fun hSh hO hC hE => evalTranspose_sameShape hSh hO hC hE)
        | concat axis =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            cases hRes : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid inputs.toList with
            | none => rw [hRes] at hExt; cases hExt
            | some rC =>
              rcases rC with ⟨rIns, inPairs, mat1, nid1⟩
              rw [hRes] at hExt; dsimp only at hExt
              have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                  cEnv' = cEnv ∧ mat' = mat1 := by
                repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
              rcases hEnvEq with ⟨rfl, rfl, rfl⟩
              obtain ⟨hMem, hQEq⟩ := resolveCoreConcatInputs_mem_and_qEnv hRes
              rw [hQEq]
              obtain ⟨insC, hLuC, hShIns, hFpO, hFpC⟩ :=
                lookupAll_sameShape_fp16 hInv hMem hLuO
              unfold onnxCoreQuantSem mkCoreSemantics at hOpO; dsimp only at hOpO
              simp only [Option.map_eq_some_iff] at hOpO
              rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
              obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalConcat_sameShape hShIns hFpO hFpC hyO'
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList hLuC
                  (by unfold coreFp16QuantSem mkCoreSemantics; dsimp only; rw [hyC]; rfl)
                  (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | matmul trA trB scaleBits =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, aId, bId, hInList, hExt⟩ := binary_extract_elim hExt
          cases hAS : lookupLogicalShape envS aId with
          | none => rw [hAS] at hExt; cases hExt
          | some pA =>
            cases hBS : lookupLogicalShape envS bId with
            | none => rw [hAS, hBS] at hExt; cases hExt
            | some pB =>
              rw [hAS, hBS] at hExt; dsimp only at hExt
              split at hExt
              · cases hExt
                exact eval_pair_compute_step hOutList hInList
                  (Or.inl (by simp [hAS])) (Or.inl (by simp [hBS]))
                  hFreshC hFreshQ hInv hLuO hOpO hYShTy
                  (fun a b => by
                    unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                      onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
                    dsimp only; cases unliftFp16Tensors? [a, b] <;> exact ⟨rfl, rfl⟩)
                  (fun _ _ _ _ _ hA hB hE => evalCoreMatmulVal_sameShape hA hB hE)
              · cases hExt
        | elemBinary bop =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨outD, xId, zId, hInList, hExt⟩ := binary_extract_elim hExt
          have hInfo :
              ((lookupLogicalShape envS xId).isSome = true ∨ (lookupCoreConst cEnv xId).isSome = true) ∧
              ((lookupLogicalShape envS zId).isSome = true ∨ (lookupCoreConst cEnv zId).isSome = true) ∧
              envS' = (outId, outTy.shape.toList, outD) :: envS ∧
              cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
            cases hX : lookupLogicalShape envS xId with
            | some pX =>
              rcases pX with ⟨xLog, xDims⟩
              cases hZ : lookupLogicalShape envS zId with
              | some pZ =>
                rcases pZ with ⟨zLog, zDims⟩
                rw [hX, hZ] at hExt; dsimp only at hExt
                split at hExt; · cases hExt
                split at hExt
                · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
                · split at hExt; · cases hExt
                  · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
              | none =>
                rw [hX, hZ] at hExt; dsimp only at hExt
                cases hCZ : lookupCoreConst cEnv zId with
                | none => rw [hCZ] at hExt; cases hExt
                | some cZ =>
                  rcases cZ with ⟨cSh, cWords⟩
                  rw [hCZ] at hExt; dsimp only at hExt
                  simp only [Option.map_eq_some_iff] at hExt
                  rcases hExt with ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩
                  cases hEq
                  exact ⟨Or.inl rfl, Or.inr rfl, rfl, rfl, extractCoreConstBinary_qEnv hCB⟩
            | none =>
              cases hZ : lookupLogicalShape envS zId with
              | none => rw [hX, hZ] at hExt; cases hExt
              | some pZ =>
                rcases pZ with ⟨zLog, zDims⟩
                rw [hX, hZ] at hExt; dsimp only at hExt
                cases hCX : lookupCoreConst cEnv xId with
                | none => rw [hCX] at hExt; cases hExt
                | some cX =>
                  rcases cX with ⟨cSh, cWords⟩
                  rw [hCX] at hExt; dsimp only at hExt
                  simp only [Option.map_eq_some_iff] at hExt
                  rcases hExt with ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩
                  cases hEq
                  exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl, extractCoreConstBinary_qEnv hCB⟩
          rcases hInfo with ⟨hXOk, hZOk, rfl, rfl, hQEq⟩; rw [hQEq]
          exact eval_pair_compute_step hOutList hInList hXOk hZOk
            hFreshC hFreshQ hInv hLuO hOpO hYShTy
            (fun a b => by
              unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
              dsimp only; cases unliftFp16Tensors? [a, b] <;> exact ⟨rfl, rfl⟩)
            (fun _ _ _ _ _ hX hZ hE => evalCoreBinaryVal_sameShape hX hZ hE)
        | phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            rename_i xId wId bId? hParsed
            obtain ⟨hIL, hHB0, hHB1⟩ := conv_parsed_inputs_elim hParsed
            have hInfo :
                (lookupLogicalShape envS xId).isSome = true ∧
                ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
                (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
                envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
              cases hXS : lookupLogicalShape envS xId with
              | none => rw [hXS] at hExt; cases hExt
              | some pX =>
                rw [hXS] at hExt; dsimp only at hExt
                cases hCW : lookupCoreConst cEnv wId with
                | none => rw [hCW] at hExt; cases hExt
                | some wEnt =>
                  rw [hCW] at hExt
                  cases hAct : extractConvAct? act with
                  | none => rw [hAct] at hExt; cases hExt
                  | some actDesc =>
                    rw [hAct] at hExt; dsimp only at hExt
                    split at hExt; · cases hExt
                    cases hGeom : checkCorePhaseConvGeom? pX.2 outD kh kw sh sw pads groups hx vy with
                    | none => rw [hGeom] at hExt; cases hExt
                    | some geom =>
                      rw [hGeom] at hExt; dsimp only at hExt
                      by_cases hWSh : (wEnt.1 != [outD.c * (hx * vy), if geom.2.2 then 1 else pX.2.c, kh, kw]) = true
                      · rw [ite_eq_then hWSh] at hExt; cases hExt
                      · rw [ite_eq_else hWSh] at hExt
                        cases bId? with
                        | none =>
                          dsimp only at hExt
                          split at hExt
                          · cases hExt
                            exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                          · cases hExt
                        | some bId =>
                          dsimp only at hExt
                          cases hCB : lookupCoreConst cEnv bId with
                          | none => rw [hCB] at hExt; cases hExt
                          | some bEnt =>
                            rw [hCB] at hExt; dsimp only at hExt
                            split at hExt; · cases hExt
                            split at hExt
                            · cases hExt
                              exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                            · cases hExt
            rcases hInfo with ⟨hXS, hWOk, hBOk, rfl, rfl, hQEq⟩
            rw [hQEq]
            have hPCStep :
                ∀ (xO xC w bVal : TensorVal CoreQuantScalar) (insO insC : List (TensorVal CoreQuantScalar)),
                  (bId? = none → insO = [xO, w] ∧ insC = [xC, w]) →
                  (∀ bId, bId? = some bId → insO = [xO, w, bVal] ∧ insC = [xC, w, bVal]) →
                  xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC →
                  onnxCoreQuantSem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) insO [outTy] = some [yO] →
                  ∃ yC, coreFp16QuantSem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) insC [outTy] = some [yC] ∧
                    yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
              intro xO xC w bVal insO insC hNone hSome hShX hFpXO hFpXC hOpO'
              obtain ⟨xOF, hUnXO, hShXO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
              obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
              have hShXF : xOF.shape = xCF.shape := by rw [hShXO, hShX, hShXC]
              cases bId? with
              | none =>
                obtain ⟨rfl, rfl⟩ := hNone rfl
                have hHB : hasBias = false := hHB0 rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [unliftFp16Tensors?, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | none => simp only [hUnW] at hOpO'; cases hOpO'
                | some wF =>
                  simp only [hUnW, Option.map_eq_some_iff] at hOpO' ⊢
                  rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                  unfold coreFp16EvalCompute at hCompO
                  simp only [hHB, Bool.false_eq_true, ↓reduceIte] at hCompO
                  cases ysOF with
                  | nil => cases hMapO
                  | cons yOF rest =>
                    cases rest with
                    | cons _ _ => cases hMapO
                    | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                      subst hMapO
                      obtain ⟨yCF, hCompC, hYSh⟩ := evalCorePhaseConvVal_sameShape hShXF hCompO
                      exact ⟨liftFp16Tensor yCF, ⟨[yCF], by unfold coreFp16EvalCompute; simp only [hHB, Bool.false_eq_true, ↓reduceIte]; exact hCompC, rfl⟩,
                        by simpa [liftFp16Tensor] using hYSh,
                        isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
              | some bId =>
                obtain ⟨rfl, rfl⟩ := hSome bId rfl
                have hHB : hasBias = true := hHB1 bId rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [unliftFp16Tensors?, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | none => simp only [hUnW] at hOpO'; cases hOpO'
                | some wF =>
                  cases hUnB : unliftFp16Tensor? bVal with
                  | none => simp only [hUnW, hUnB] at hOpO'; cases hOpO'
                  | some bF =>
                    simp only [hUnW, hUnB, Option.map_eq_some_iff] at hOpO' ⊢
                    rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                    unfold coreFp16EvalCompute at hCompO
                    simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCompO
                    cases ysOF with
                    | nil => cases hMapO
                    | cons yOF rest =>
                      cases rest with
                      | cons _ _ => cases hMapO
                      | nil =>
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                        subst hMapO
                        obtain ⟨yCF, hCompC, hYSh⟩ := evalCorePhaseConvVal_sameShape hShXF hCompO
                        exact ⟨liftFp16Tensor yCF, ⟨[yCF], by unfold coreFp16EvalCompute; simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hCompC, rfl⟩,
                          by simpa [liftFp16Tensor] using hYSh,
                          isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
            cases hB : bId? with
            | none =>
              rw [hB] at hIL hPCStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, hxO, hwO, rfl⟩ := evalNodes_lookup_pair hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              subst hwEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hPCStep xO xC wO wO [xO, wO] [xC, wO] (fun _ => ⟨rfl, rfl⟩)
                  (fun _ h => by cases h) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
            | some bId =>
              rw [hB] at hIL hPCStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, bO, hxO, hwO, hbO, rfl⟩ := evalNodes_lookup_triple hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨bC, hbC, _, _, hEqB⟩ := sameShapeAndConst_lookup hInv hbO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              have hbEq : bO = bC := hEqB (Or.inl (hBOk bId hB))
              subst hwEq; subst hbEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hPCStep xO xC wO bO [xO, wO, bO] [xC, wO, bO]
                  (fun h => by cases h) (fun _ _ => ⟨rfl, rfl⟩) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC, hbC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | conv kh kw sh sw pads groups hasBias act =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            rename_i xId wId bId? hParsed
            obtain ⟨hIL, hHB0, hHB1⟩ := conv_parsed_inputs_elim hParsed
            have hInfo :
                (lookupLogicalShape envS xId).isSome = true ∧
                ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
                (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
                envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
              cases hXS : lookupLogicalShape envS xId with
              | none => rw [hXS] at hExt; cases hExt
              | some pX =>
                rw [hXS] at hExt; dsimp only at hExt
                cases hCW : lookupCoreConst cEnv wId with
                | some wEnt =>
                  rw [hCW] at hExt; dsimp only at hExt
                  split at hExt; · cases hExt
                  split at hExt; · cases hExt
                  cases hGeom : checkCoreConvGeom? pX.2 outD kh kw sh sw pads groups with
                  | none => rw [hGeom] at hExt; cases hExt
                  | some geom =>
                    rw [hGeom] at hExt; dsimp only at hExt
                    by_cases hWSh : (wEnt.1 != [outD.c, if geom.2.2 then 1 else pX.2.c, kh, kw]) = true
                    · rw [ite_eq_then hWSh] at hExt; cases hExt
                    · rw [ite_eq_else hWSh] at hExt
                      cases bId? with
                      | none =>
                        dsimp only at hExt
                        split at hExt
                        · cases hExt
                          exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                        · cases hExt
                      | some bId =>
                        dsimp only at hExt
                        cases hCB : lookupCoreConst cEnv bId with
                        | none => rw [hCB] at hExt; cases hExt
                        | some bEnt =>
                          rw [hCB] at hExt; dsimp only at hExt
                          split at hExt; · cases hExt
                          split at hExt
                          · cases hExt
                            exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                          · cases hExt
                | none =>
                  rw [hCW] at hExt; dsimp only at hExt
                  cases hQW : lookupCoreQuant mat.qEnv wId with
                  | none => rw [hQW] at hExt; cases hExt
                  | some qEnt =>
                    rcases qEnt with ⟨isD, wSh, qW⟩
                    cases isD with
                    | false => rw [hQW] at hExt; cases hExt
                    | true =>
                      rw [hQW] at hExt
                      split at hExt
                      · split at hExt; · cases hExt
                        split at hExt
                        · cases bId? with
                          | none =>
                            dsimp only at hExt; cases hExt
                            exact ⟨rfl, Or.inr rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                          | some bId =>
                            dsimp only at hExt
                            cases hCB : lookupCoreConst cEnv bId with
                            | none => rw [hCB] at hExt; cases hExt
                            | some bEnt =>
                              rw [hCB] at hExt; dsimp only at hExt
                              split at hExt
                              · cases hExt
                                exact ⟨rfl, Or.inr rfl, (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                              · cases hExt
                        · cases hExt
                      · cases hExt
            rcases hInfo with ⟨hXS, hWOk, hBOk, rfl, rfl, hQEq⟩
            rw [hQEq]
            have hConvStep :
                ∀ (xO xC w b? : TensorVal CoreQuantScalar) (insO insC : List (TensorVal CoreQuantScalar)),
                  (bId? = none → insO = [xO, w] ∧ insC = [xC, w]) →
                  (∀ bId, bId? = some bId → insO = [xO, w, b?] ∧ insC = [xC, w, b?]) →
                  xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC →
                  onnxCoreQuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insO [outTy] = some [yO] →
                  ∃ yC, coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insC [outTy] = some [yC] ∧
                    yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
              intro xO xC w bVal insO insC hNone hSome hShX hFpXO hFpXC hOpO'
              obtain ⟨xOF, hUnXO, hShXO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
              obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
              have hShXF : xOF.shape = xCF.shape := by rw [hShXO, hShX, hShXC]
              cases bId? with
              | none =>
                obtain ⟨rfl, rfl⟩ := hNone rfl
                have hHB : hasBias = false := hHB0 rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [hHB, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | some wF =>
                  simp only [hUnW, Option.map_eq_some_iff] at hOpO' ⊢
                  rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                  cases ysOF with
                  | nil => cases hMapO
                  | cons yOF rest =>
                    cases rest with
                    | cons _ _ => cases hMapO
                    | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                      subst hMapO
                      obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
                      rw [hCompC]
                      exact ⟨liftFp16Tensor yCF, ⟨[yCF], rfl, rfl⟩, by simpa [liftFp16Tensor] using hYSh,
                        isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
                | none =>
                  simp only [hUnW] at hOpO' ⊢
                  exact evalCoreConvQuantVal_sameShape hShXF hOpO'
              | some bId =>
                obtain ⟨rfl, rfl⟩ := hSome bId rfl
                have hHB : hasBias = true := hHB1 bId rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | some wF =>
                  cases hUnB : unliftFp16Tensor? bVal with
                  | some bF =>
                    simp only [hUnW, hUnB, Option.map_eq_some_iff] at hOpO' ⊢
                    rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                    cases ysOF with
                    | nil => cases hMapO
                    | cons yOF rest =>
                      cases rest with
                      | cons _ _ => cases hMapO
                      | nil =>
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                        subst hMapO
                        obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
                        rw [hCompC]
                        exact ⟨liftFp16Tensor yCF, ⟨[yCF], rfl, rfl⟩, by simpa [liftFp16Tensor] using hYSh,
                          isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
                  | none => simp only [hUnB] at hOpO'; cases hOpO'
                | none =>
                  cases hUnB : unliftFp16Tensor? bVal with
                  | some bF =>
                    simp only [hUnW, hUnB] at hOpO' ⊢
                    exact evalCoreConvQuantVal_sameShape hShXF hOpO'
                  | none => simp only [hUnB] at hOpO'; cases hOpO'
            cases hB : bId? with
            | none =>
              rw [hB] at hIL hConvStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, hxO, hwO, rfl⟩ := evalNodes_lookup_pair hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              subst hwEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hConvStep xO xC wO wO [xO, wO] [xC, wO] (fun _ => ⟨rfl, rfl⟩)
                  (fun _ h => by cases h) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
            | some bId =>
              rw [hB] at hIL hConvStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, bO, hxO, hwO, hbO, rfl⟩ := evalNodes_lookup_triple hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨bC, hbC, _, _, hEqB⟩ := sameShapeAndConst_lookup hInv hbO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              have hbEq : bO = bC := hEqB (Or.inl (hBOk bId hB))
              subst hwEq; subst hbEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hConvStep xO xC wO bO [xO, wO, bO] [xC, wO, bO]
                  (fun h => by cases h) (fun _ _ => ⟨rfl, rfl⟩) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC, hbC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩

theorem evalNodes_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envSF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {nid nidF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    {envO envOF envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNodes allowLogical envS cEnv aEnv mat nid nodes =
      some (cNodes, envSF, cEnvF, aEnvF, matF, nidF))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNodes onnxCoreQuantSem envO nodes = some envOF) :
    ∃ envCF, evalNodes coreFp16QuantSem envC nodes = some envCF ∧
      SameShapeAndConst envSF cEnvF matF.qEnv envOF envCF := by
  induction nodes generalizing envS cEnv aEnv mat nid cNodes envO envC with
  | nil =>
    unfold extractCoreDagNodes at hExt; cases hExt
    unfold evalNodes at hEvalO; cases hEvalO
    exact ⟨envC, rfl, hInv⟩
  | cons nd rest ih =>
    unfold extractCoreDagNodes at hExt
    cases h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd with
    | none => rw [h1] at hExt; cases hExt
    | some r1 =>
      rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩
      rw [h1] at hExt; dsimp only at hExt
      cases h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 rest with
      | none => rw [h2] at hExt; cases hExt
      | some r2 =>
        rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
        rw [h2] at hExt; cases hExt
        unfold evalNodes at hEvalO
        cases hEO1 : evalNode onnxCoreQuantSem envO nd with
        | none => rw [hEO1] at hEvalO; cases hEvalO
        | some envO1 =>
          rw [hEO1] at hEvalO; dsimp only at hEvalO
          obtain ⟨envC1, hEC1, hInv1⟩ := evalNode_onnx_to_core_of_extracted h1 hInv hEO1
          obtain ⟨envCF, hECF, hInvF⟩ := ih h2 hInv1 hEvalO
          exact ⟨envCF, by unfold evalNodes; rw [hEC1]; exact hECF, hInvF⟩


end Vane.Proofs.E2E
