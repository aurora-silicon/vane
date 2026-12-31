module

public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.CoreToHwx
import Vane.Proofs.VerifyChain.StageBridge
import Vane.Proofs.E2E.Surface
import Vane.Proofs.CoreIR
import Vane.Proofs.E2E.ValidateBridge.ShapePreservation
import Vane.Proofs.E2E.ValidateBridge.SameShapeEvalSteps
import Vane.Proofs.E2E.ValidateBridge.NodeAgreement
import Vane.Proofs.E2E.ValidateBridge.SsaPeInvariants
import Vane.Proofs.E2E.ValidateBridge.ExtractDagNodePe
import Vane.Proofs.E2E.ValidateBridge.ValidatorPreservation

public section

/-!
# Generic CoreIR → ANE Validator Bridge (`Vane.Proofs.E2E.ValidateBridge`)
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


/-! Top-level bridge theorems; supporting lemmas live in the `ValidateBridge.*` sub-modules. -/
/-- **Generic pure-PE validator bridge** (covers all 13 `CoreOp`s, all 18 `DagAneNode`s,
    and arbitrary `viewSimplify` outputs without per-op whitelists):
    whenever a well-formed CoreIR graph `g` validates against an `AneProgram` whose nodes
    are all PE ops (`aneProgHasNeNormOp aneProg = false`), evaluating `g` under ONNX-exact
    NaN semantics (`onnxCoreQuantSem`) yields the exact same output tensors as hardware-exact
    `coreFp16QuantSem` on every fp16 input (including arbitrary NaNs). -/
theorem validateCoreToAne_noNeNorm_onnxCore_eq
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {aneProg : AneProgram}
    (hVal : validateCoreToAne g aneProg = .ok ())
    (hNoNe : aneProgHasNeNormOp aneProg = false)
    (env : Env UInt16) {ys : List (TensorVal CoreQuantScalar)}
    (hEvalOnnx : evalGraphOutputs onnxCoreQuantSem g (liftFp16Env env) = some ys) :
    evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some ys := by
  let envInit := liftFp16Env env
  change evalGraphOutputs onnxCoreQuantSem g envInit = some ys at hEvalOnnx
  change evalGraphOutputs coreFp16QuantSem g envInit = some ys
  unfold evalGraphOutputs evalGraph at hEvalOnnx ⊢
  have hInM : inputShapesMatch envInit g.inputs.toList = true := by
    cases h : inputShapesMatch envInit g.inputs.toList with
    | true => rfl
    | false => simp [h] at hEvalOnnx
  simp only [hInM, ↓reduceIte] at hEvalOnnx ⊢
  cases hNodesO : evalNodes onnxCoreQuantSem envInit g.nodes.toList with
  | none => rw [hNodesO] at hEvalOnnx; cases hEvalOnnx
  | some envOF =>
    rw [hNodesO] at hEvalOnnx; dsimp only at hEvalOnnx
    unfold validateCoreToAne at hVal
    cases hCoreExt : extractMultiCoreDag? g with
    | none => rw [hCoreExt] at hVal; cases hVal
    | some cdesc =>
      rw [hCoreExt] at hVal; dsimp only at hVal
      cases hAneExt : extractMultiDagAne? aneProg with
      | none => rw [hAneExt] at hVal; cases hVal
      | some adesc =>
        rw [hAneExt] at hVal; dsimp only at hVal
        split at hVal; · cases hVal
        split at hVal; · cases hVal
        cases hMatchIn : matchInputs adesc.runtimeInputs.toList cdesc.inputs.toList with
        | error _ => rw [hMatchIn] at hVal; cases hVal
        | ok relRt =>
          rw [hMatchIn] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
          split at hVal; · cases hVal
          cases hMatchSt : matchStaticInputs cdesc.staticInputs.toList adesc.staticInputs.toList with
          | error _ => rw [hMatchSt] at hVal; cases hVal
          | ok relSt =>
            rw [hMatchSt] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
            let rel0 := relSt ++ relRt
            cases hValNds : validateDagNodes cdesc.nodes.toList
                (closeIdentitySlices cdesc.nodes.toList rel0) adesc.nodes.toList with
            | error _ => rw [hValNds] at hVal; cases hVal
            | ok relF =>
              rw [hValNds] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
              -- Unpack `extractMultiCoreDag? g = some cdesc`
              unfold extractMultiCoreDag? at hCoreExt
              split at hCoreExt; · cases hCoreExt
              cases hInL : extractDagInputsLogical g.inputs.toList with
              | none => rw [hInL] at hCoreExt; cases hCoreExt
              | some inPair =>
                rcases inPair with ⟨inps, shs⟩
                rw [hInL] at hCoreExt; dsimp only at hCoreExt
                cases inps with
                | nil => cases hCoreExt
                | cons in0 restInps =>
                  cases shs with
                  | nil => cases hCoreExt
                  | cons sh0 restShs =>
                    dsimp only at hCoreExt
                    let env0 := dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)
                    let mat0 : CoreMatState := {}
                    let nextSynth0 := maxGraphValueId g + 1
                    cases hExtNds : extractCoreDagNodes true env0 [] [] mat0 nextSynth0 g.nodes.toList with
                    | none => rw [hExtNds] at hCoreExt; cases hCoreExt
                    | some rExt =>
                      rcases rExt with ⟨cNodes, envFinal, cEnvF, aEnvF, matF, nextSynthF⟩
                      rw [hExtNds] at hCoreExt; dsimp only at hCoreExt
                      split at hCoreExt; · cases hCoreExt
                      cases hResOuts : resolveCoreOutputs env0 envFinal aEnvF cNodes nextSynthF g.outputs.toList with
                      | none => rw [hResOuts] at hCoreExt; cases hCoreExt
                      | some rOuts =>
                        rcases rOuts with ⟨copyNodes, outs, nextIdF⟩
                        rw [hResOuts] at hCoreExt; cases hCoreExt
                        -- Part 1: `evalNodes coreFp16QuantSem` succeeds with `envCF`
                        have hExtNdsDrop : extractCoreDagNodes true env0 [] [] mat0 nextSynth0 (g.nodes.toList.drop 0) =
                            some (cNodes, envFinal, cEnvF, aEnvF, matF, nextSynthF) := by
                          simpa using hExtNds
                        have hInv0 : SameShapeAndConst env0 [] mat0.qEnv envInit envInit := by
                          intro v
                          cases hV : envInit v with
                          | none => exact Or.inl ⟨rfl, rfl⟩
                          | some tv =>
                            have hFp : IsFp16Val tv := by
                              cases hE : env v with
                              | none => simp [envInit, liftFp16Env, hE] at hV
                              | some x => simp [envInit, liftFp16Env, hE] at hV; subst hV; exact fun i => ⟨x.data i, rfl⟩
                            exact Or.inr ⟨tv, tv, rfl, rfl, rfl, fun _ => ⟨hFp, hFp⟩, fun _ => rfl, fun _ => ⟨hFp, hFp⟩⟩
                        obtain ⟨envCF, hNodesC, _⟩ := evalNodes_onnx_to_core_of_extracted hExtNds hInv0 hNodesO
                        rw [hNodesC]; dsimp only
                        -- Part 4: All-13-CoreOp PE invariants on `cNodes`
                        have hInIds := extractDagInputsLogical_ids hInL
                        have hInitAgree : ∀ u, u ≤ maxGraphValueId g →
                            ¬ u ∈ g.nodes.toList.flatMap IRNode.outputIds →
                            envOF u = envCF u := by
                          intro u _ hNoOut
                          rw [evalNodes_unaffected onnxCoreQuantSem hNodesO hNoOut,
                            evalNodes_unaffected coreFp16QuantSem hNodesC hNoOut]
                        obtain ⟨hLeSynth, hMAF, _, hAliasBF, hAliasEqF, _, _, hLocAll⟩ :=
                          extractCoreDagNodes_pe_invariants hwf hNodesO hNodesC hExtNdsDrop
                            (Nat.lt_succ_self _)
                            ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                            (fun _ hv => hv)
                            (fun _ h => h)
                            (fun _ h => by cases h)
                        obtain ⟨hCopyNoPe, hResOutsSpec⟩ := resolveCoreOutputs_pe_invariants hResOuts
                        let staticIds : List ValueId := matF.staticInputs.map (·.id)
                        have hStaticBounds : ∀ v ∈ staticIds, maxGraphValueId g < v ∧ v < nextSynthF := by
                          intro v hv
                          obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hv
                          exact hMAF.1 inp hinp
                        have hStaticAbove : ∀ v ∈ staticIds, maxGraphValueId g < v :=
                          fun v hv => (hStaticBounds v hv).1
                        -- Lift `LocalPeStepOk` on `cNodes` to `GlobalPeOk` on `cNodes ++ copyNodes`
                        have hGlobalOk : ∀ cNd ∈ cNodes ++ copyNodes,
                            GlobalPeOk g (cNodes ++ copyNodes) staticIds nextSynthF envOF envCF cNd := by
                          intro cNd hc hPe
                          rcases List.mem_append.mp hc with hc1 | hc2
                          · rcases hLocAll cNd hc1 hPe with h1 | h2 | ⟨hGe, hLt, hNotInC⟩
                            · exact Or.inl h1
                            · exact Or.inr (Or.inl h2)
                            · refine Or.inr (Or.inr ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hGe, hLt, fun cNd2 hc2' hPe2 => ?_⟩)
                              rcases List.mem_append.mp hc2' with hc21 | hc22
                              · exact hNotInC cNd2 hc21 hPe2
                              · exfalso; rcases hPe2 with hp1 | hp2
                                · exact (hCopyNoPe cNd2 hc22).1 hp1
                                · exact (hCopyNoPe cNd2 hc22).2 hp2
                          · exfalso; rcases hPe with hp1 | hp2
                            · exact (hCopyNoPe cNd hc2).1 hp1
                            · exact (hCopyNoPe cNd hc2).2 hp2
                        -- Part 5: Validator preserves `ValidRelVid` on all pure-PE ANE nodes
                        have hAneAllPe := aneProgHasNeNormOp_false_allPe hNoNe
                        obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
                          extractMultiDagAne_components hAneExt
                        have hAPurePe : ∀ aNd ∈ adesc.nodes.toList, IsPurePeDagNode aNd := by
                          have hD := extractDagNodes_allPe_isPurePe hAneAllPe hFullNds
                          simpa [hFullNdsArr] using hD
                        have hRel0Valid : ∀ p ∈ rel0,
                            ValidRelVid g (cNodes ++ copyNodes) staticIds nextSynthF envOF envCF p.2 := by
                          intro p hp
                          rcases List.mem_append.mp hp with hpSt | hpRt
                          · have hMemSt : p.2 ∈ staticIds := by
                              simpa [staticIds] using matchStaticInputs_mem_right hMatchSt p hpSt
                            exact Or.inr (Or.inl hMemSt)
                          · have hMem : p.2 ∈ (in0 :: restInps).map (·.id) := by
                              simpa using matchInputs_mem_right hMatchIn p hpRt
                            rw [hInIds] at hMem
                            have hLe : p.2 ≤ maxGraphValueId g := input_le_maxGraphValueId hMem
                            have hNotOut : ¬ p.2 ∈ g.nodes.toList.flatMap IRNode.outputIds := by
                              have hDef0 : p.2 ∈ g.allDefinedIdsBefore 0 := by
                                unfold SSAGraph.allDefinedIdsBefore
                                simp only [List.take_zero, List.flatMap_nil, List.append_nil]
                                exact hMem
                              have hDrop := Vane.Proofs.wellFormed_not_in_drop hwf hDef0
                              simpa using hDrop
                            exact Or.inl ⟨hLe, hInitAgree p.2 hLe hNotOut⟩
                        have hRel0Closed := closeIdentitySlices_preserves_valid hStaticAbove hGlobalOk
                          (cNodes ++ copyNodes) rel0 (fun _ h => h) hRel0Valid
                        have hRelFValid := validateDagNodes_preserves_valid hStaticAbove hGlobalOk
                          adesc.nodes.toList (closeIdentitySlices (cNodes ++ copyNodes) rel0) relF
                          hAPurePe hRel0Closed (by simpa using hValNds)
                        -- Conclude `envOF outId = envCF outId` for every `outId ∈ g.outputs.toList`
                        have hOutAgree : ∀ outId ∈ g.outputs.toList, envOF outId = envCF outId := by
                          intro outId hOutMem
                          obtain ⟨outSpec, hOutSpecMem, hSpecEqOrGe⟩ := hResOutsSpec outId hOutMem
                          obtain ⟨aId, hPairMem⟩ := checkOutputsRelated_mem hVal outSpec (by simpa using hOutSpecMem)
                          have hSpecValid := hRelFValid (aId, outSpec.id) hPairMem
                          have hSpecEq : outSpec.id = resolveAlias aEnvF outId := by
                            rcases hSpecEqOrGe with hEq | hGe
                            · exact hEq
                            · exfalso
                              rcases hSpecValid with ⟨hLe, _⟩ | hSt | ⟨_, hLt, _⟩
                              · (try dsimp only [ValueId] at *; omega)
                              · have := (hStaticBounds _ hSt).2; (try dsimp only [ValueId] at *; omega)
                              · (try dsimp only [ValueId] at *; omega)
                          rw [hSpecEq] at hSpecValid
                          have hRaLe : resolveAlias aEnvF outId ≤ maxGraphValueId g :=
                            hAliasBF outId (output_le_maxGraphValueId hOutMem)
                          have hRaEq : envOF (resolveAlias aEnvF outId) = envCF (resolveAlias aEnvF outId) := by
                            rcases hSpecValid with ⟨_, hEq⟩ | hSt | ⟨hGt, _, _⟩
                            · exact hEq
                            · have := hStaticAbove _ hSt; (try dsimp only [ValueId] at *; omega)
                            · (try dsimp only [ValueId] at *; omega)
                          exact hAliasEqF outId hRaEq
                        rw [← lookupAll_congr_env hOutAgree]
                        exact hEvalOnnx

theorem lowerCoreToAne_needsInputNeNorm_eq
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g2) (hDag : MultiDagAneProgram aneProg)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    (multiCoreDagDesc g2 hCore).needsInputNeNorm = (multiDagAneDesc aneProg hDag).needsInputNeNorm := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  rw [extractMultiCoreDag_eq_some_desc hCore, extractMultiDagAne_eq_some_desc hDag] at hVal
  dsimp only at hVal
  cases hNe : (((multiCoreDagDesc g2 hCore).needsInputNeNorm != (multiDagAneDesc aneProg hDag).needsInputNeNorm) ||
      (dagNeedsInputNeNorm (multiCoreDagDesc g2 hCore).nodes.toList
          ((multiCoreDagDesc g2 hCore).outputs.toList.map (·.id))
          (staticNormedIds (multiCoreDagDesc g2 hCore).staticInputs.toList) !=
        dagNeedsInputNeNorm (multiDagAneDesc aneProg hDag).nodes.toList
          ((multiDagAneDesc aneProg hDag).outputs.toList.map (·.id))
          (staticNormedIds (multiDagAneDesc aneProg hDag).inputs.toList))) with
  | true => rw [hNe] at hVal; cases hVal
  | false => exact bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hNe).1

theorem lowerCoreToAne_dagNeedsInputNeNorm_eq
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g2) (hDag : MultiDagAneProgram aneProg)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    dagNeedsInputNeNorm (multiCoreDagDesc g2 hCore).nodes.toList
      ((multiCoreDagDesc g2 hCore).outputs.toList.map (·.id))
      (staticNormedIds (multiCoreDagDesc g2 hCore).staticInputs.toList) =
    dagNeedsInputNeNorm (multiDagAneDesc aneProg hDag).nodes.toList
      ((multiDagAneDesc aneProg hDag).outputs.toList.map (·.id))
      (staticNormedIds (multiDagAneDesc aneProg hDag).inputs.toList) := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  rw [extractMultiCoreDag_eq_some_desc hCore, extractMultiDagAne_eq_some_desc hDag] at hVal
  dsimp only at hVal
  cases hNe : (((multiCoreDagDesc g2 hCore).needsInputNeNorm != (multiDagAneDesc aneProg hDag).needsInputNeNorm) ||
      (dagNeedsInputNeNorm (multiCoreDagDesc g2 hCore).nodes.toList
          ((multiCoreDagDesc g2 hCore).outputs.toList.map (·.id))
          (staticNormedIds (multiCoreDagDesc g2 hCore).staticInputs.toList) !=
        dagNeedsInputNeNorm (multiDagAneDesc aneProg hDag).nodes.toList
          ((multiDagAneDesc aneProg hDag).outputs.toList.map (·.id))
          (staticNormedIds (multiDagAneDesc aneProg hDag).inputs.toList))) with
  | true => rw [hNe] at hVal; cases hVal
  | false => exact bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hNe).2


end Vane.Proofs.E2E
