module

public import Vane.Spec.FrozenE2E
import Vane.Proofs.WeightTemplate
import Vane.Proofs.E2E.Surface
import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.ValidateBridge
import Vane.Proofs.E2E.Sim
import Vane.Proofs.E2E.SimExtended
import Vane.Proofs.CoreIR
import Vane.Proofs.Fusion
import Vane.Proofs.ViewSimplify
import Vane.Proofs.LayoutLift
import Vane.Proofs.UnifiedChain
import all Vane.Proofs.VerifyChain
import all Vane.Proofs.VerifyTileView
import all Vane.Proofs.CoreToHwx
import all Vane.Frontend.Lower
import all Vane.UnifiedChain
import all Vane.VerifyChain
import all Vane.VerifyTileView
import all Vane.Backend.ValidateCoreToAne
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase.Implies
import Vane.Proofs.E2E.SimExtendedBase.Init

public section

/-!
# Top-Level End-to-End ONNX → HWX Soundness Proof (`Vane.Proofs.E2E`)

Proves `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound`
by composing:
1. `Vane.Proofs.E2E.Surface`: scalar FP16 `neNorm`/`isF16NaN` lemmas and canonical 64B-row-stride
   padding preservation for `unpackOutputSurface` and `scatterTileOutput`.
2. `Vane.Proofs.E2E.OnnxCoreSem`: NaN-exact ONNX CoreIR semantics (`onnxCoreQuantSem`) with
   unconditional `CoreViewLawful`, `dce`, `viewSimplify`, and `fuseConvActBitExactCore` soundness
   across all 13 `CoreOp`s.
3. `Vane.Proofs.E2E.ValidateBridge`: generic all-13-`CoreOp` / all-18-`DagAneNode`
   `validateCoreToAne_noNeNorm_onnxCore_eq` bridge and `needsInputNeNorm` agreement.
4. `Vane.Proofs.E2E.{SimHelpers,SimTensorOpsHelpers,SimTensorOps,SimNormActHelpers,SimNormAct,SimQuant,SimConv1DSplit,Sim}`:
   `lowerOnnxNodes_sim` across all 38 ONNX ops and ONNX/CoreIR input/output surface simulation.
5. `e2e_core_to_chain_concurrent_sound_aux` (for `.dag` single-HWX & `--partition` chains),
   `lowerCoreToAne_multi_sound` + `validateSpatialTiledWithViews_e2e_concurrent_sound`
   (for `.spatialTile` chains), and `unifiedChain_e2e_concurrent_sound`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifyChain
open Vane.VerifyTileView
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Proofs.ProofHelpers

private theorem safeUnifiedChain_of_multiDag
    (uc : VerifiedUnifiedChain) (hProg : MultiDagAneProgram (unifiedChainProg uc)) :
    SafeUnifiedChain uc := by
  obtain ⟨stepFps, hSteps, _⟩ := unifiedChain_e2e_concurrent_sound uc hProg
  refine ⟨fun i hi => ?_, fun s => ?_⟩
  · have hTgt : uc.kind.target = (unifiedChainProg uc).graph.target := by
      cases hK : uc.kind <;> simp [UnifiedChainKind.target, unifiedChainProg, hK]
    exact ⟨uc.stageHwxEq i hi, hTgt ▸ uc.stageHwxSealed i hi⟩
  · obtain ⟨hwx, info, summary, hStepHwx, hVal, hVer⟩ := hSteps s
    refine ⟨hwx, info, summary, stepFps s, hStepHwx, ?_, hVal, hVer⟩
    cases hK : uc.kind with
    | dag vc =>
      have hs : s.val < vc.part.stages.size := by simpa [unifiedChainStepCount, hK] using s.isLt
      have hi : s.val < uc.stageHwx.size := by
        have hSz := uc.hwxSizeEq; simp only [hK] at hSz; omega
      have hEqSlot := uc.stageHwxEq s.val hi
      simp only [hK, unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hs, Option.map_some,
        Option.some.injEq] at hEqSlot
      simp only [unifiedChainStepHwx?, hK, Array.getElem?_eq_getElem hs, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hStepHwx
      exact ⟨s.val, hi, hEqSlot.symm.trans hStepHwx.1⟩
    | spatialTile vt =>
      have hs : s.val < vt.tiled.tiles.size := by simpa [unifiedChainStepCount, hK] using s.isLt
      simp only [unifiedChainStepHwx?, hK, Array.getElem?_eq_getElem hs, Option.bind_some] at hStepHwx
      cases hP : vt.tiled.programs[(vt.tiled.tiles[s.val]'hs).programIdx]? with
      | none => simp [hP] at hStepHwx
      | some p =>
        obtain ⟨hpLt, hpEq⟩ := Array.getElem?_eq_some_iff.mp hP
        simp only [hP, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hStepHwx
        have hi : (vt.tiled.tiles[s.val]'hs).programIdx < uc.stageHwx.size := by
          have hSz := uc.hwxSizeEq; simp only [hK] at hSz; omega
        have hEqSlot := uc.stageHwxEq _ hi
        simp only [hK, unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hpLt, Option.map_some,
          Option.some.injEq] at hEqSlot
        exact ⟨_, hi, hEqSlot.symm.trans (by rw [hpEq]; exact hStepHwx.1)⟩

private theorem sealUnifiedPartitioned_kind
    {prog : AneProgram} {part : PartitionedProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedPartitioned prog part = .ok chain) :
    ∃ vc : VerifiedChain, chain.kind = .dag vc ∧ vc.prog = prog ∧ vc.part = part := by
  unfold sealUnifiedPartitioned at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vc hVc
      split at h
      · cases h
      · cases h
        unfold verifyAndSealChain at hVc
        split at hVc
        · cases hVc; exact ⟨_, rfl, rfl, rfl⟩
        · cases hVc

private theorem sealUnifiedSingle_kind
    {prog finalAne : AneProgram} {cm : CompiledMachineProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedSingle prog cm finalAne = .ok chain) :
    ∃ (part : PartitionedProgram) (vc : VerifiedChain),
      chain.kind = .dag vc ∧ vc.prog = prog ∧ vc.part = part := by
  unfold sealUnifiedSingle at h
  obtain ⟨part, _, hSeal⟩ := except_bind_ok h
  obtain ⟨vc, hK, hP, hPt⟩ := sealUnifiedPartitioned_kind hSeal
  exact ⟨part, vc, hK, hP, hPt⟩

private theorem sealUnifiedSpatialTiled_kind
    {prog : AneProgram} {tiled : SpatialTiledProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedSpatialTiled prog tiled = .ok chain) :
    ∃ vt : VerifiedTiledWithViews,
      chain.kind = .spatialTile vt ∧ verifyAndSealTiledWithViews prog tiled = .ok vt ∧
      vt.prog = prog ∧ vt.tiled = tiled := by
  unfold sealUnifiedSpatialTiled at h
  split at h
  · cases h
  · rename_i vt hVt
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        have hOk := verifyAndSealTiledWithViews_ok hVt
        exact ⟨vt, rfl, hVt, hOk.1, hOk.2⟩

private theorem runTiledConcurrent_cast
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput)
    {td1 td2 : SpatialTiledProgram} (heq : td1 = td2)
    (fullInSurf : Machine.Surface UInt16)
    (stepTraces : Array (List MicroOp))
    (hTr1 : stepTraces.size = td1.tiles.size)
    (hTr2 : stepTraces.size = td2.tiles.size)
    (outSurfs : Array (Machine.Surface UInt16))
    (hRun : runTiledConcurrent fullInD outSpecs td2 fullInSurf
      (fun ti => stepTraces[ti.val]'(hTr2.symm ▸ ti.isLt)) = .ok outSurfs) :
    runTiledConcurrent fullInD outSpecs td1 fullInSurf
      (fun ti => stepTraces[ti.val]'(hTr1.symm ▸ ti.isLt)) = .ok outSurfs := by
  subst heq; exact hRun

private theorem outSurfs_eq_onnxOutSurfs
    (g : SSAGraph CoreOp) (hCore : MultiCoreDagGraph g)
    (aneOuts : Array DagAneOutput) (ysCore : List (TensorVal UInt16))
    (onnxOutSurfsList : List (Machine.Surface UInt16))
    (outSurfs : Array (Machine.Surface UInt16))
    (hOutSz : outSurfs.size = (multiCoreDagOuts g hCore).size)
    (hOutSurfsLen : onnxOutSurfsList.length = ysCore.length)
    (hLenYs : ysCore.length = (multiCoreDagOuts g hCore).size)
    (hOutSzA : aneOuts.size = (multiCoreDagOuts g hCore).size)
    (hPadSz : outSurfs.size = aneOuts.size)
    (hDimsA : ∀ i : Fin (multiCoreDagOuts g hCore).size,
      (aneOuts[i.val]'(hOutSzA.symm ▸ i.isLt)).dims = ((multiCoreDagOuts g hCore)[i.val]'i.isLt).dims)
    (hPadAt : ∀ i : Fin aneOuts.size,
      SurfaceHasCanonicalPadding (aneOuts[i.val]'i.isLt).dims (outSurfs[i.val]'(hPadSz.symm ▸ i.isLt)))
    (hOutSurfsAt : ∀ (i : Nat) (hi : i < ysCore.length),
      ∃ (d : TensorDims) (hsh : logicalToDims? ysCore[i].shape = some d),
        onnxOutSurfsList[i]'(hOutSurfsLen.symm ▸ hi) =
          surfaceOf d (tensorValToTensorLogical d ysCore[i] hsh))
    (hElems : ∀ i : Fin (multiCoreDagOuts g hCore).size,
      ∃ hsh : logicalToDims? (ysCore[i.val]'(hLenYs.symm ▸ i.isLt)).shape =
          some ((multiCoreDagOuts g hCore)[i.val]'i.isLt).dims,
        ∀ ch r col,
          elem ((multiCoreDagOuts g hCore)[i.val]'i.isLt).dims
            (outSurfs[i.val]'(hOutSz.symm ▸ i.isLt)) ch r col =
          some (tensorValToTensorLogical ((multiCoreDagOuts g hCore)[i.val]'i.isLt).dims
            (ysCore[i.val]'(hLenYs.symm ▸ i.isLt)) hsh ch r col)) :
    outSurfs = onnxOutSurfsList.toArray := by
  apply Array.ext
  · simp [hOutSz, hOutSurfsLen, hLenYs]
  · intro oi hOi1 hOi2
    have hOiCore : oi < (multiCoreDagOuts g hCore).size := hOutSz ▸ hOi1
    have hOiYs : oi < ysCore.length := hLenYs.symm ▸ hOiCore
    obtain ⟨hShCore, hElemCore⟩ := hElems ⟨oi, hOiCore⟩
    obtain ⟨dOnnx, hShOnnx, hSurfOnnx⟩ := hOutSurfsAt oi hOiYs
    have hDimEq : dOnnx = ((multiCoreDagOuts g hCore)[oi]'hOiCore).dims :=
      Option.some.inj (hShOnnx.symm.trans hShCore)
    subst hDimEq
    have hDimAne : (aneOuts[oi]'(hOutSzA.symm ▸ hOiCore)).dims =
        ((multiCoreDagOuts g hCore)[oi]'hOiCore).dims := hDimsA ⟨oi, hOiCore⟩
    have hPadOi : SurfaceHasCanonicalPadding ((multiCoreDagOuts g hCore)[oi]'hOiCore).dims
        (outSurfs[oi]'hOi1) := by
      have hp := hPadAt ⟨oi, hOutSzA.symm ▸ hOiCore⟩
      rw [← hDimAne]
      exact hp
    have hGetOnnx : onnxOutSurfsList.toArray[oi]'hOi2 =
        surfaceOf _ (tensorValToTensorLogical _ (ysCore[oi]'hOiYs) hShOnnx) := by
      simpa using hSurfOnnx
    rw [hGetOnnx]
    exact surface_eq_surfaceOf_of_canonical _ _ _ hPadOi (fun ch r col => hElemCore ch r col)

private theorem extractDefaultOnnxOpsetGo_ge7 {found? : Option Int}
    {ops : List Vane.Frontend.Onnx.OnnxOpsetImport} {v : Int}
    (hFound : ∀ f, found? = some f → f ≥ 7)
    (h : extractDefaultOnnxOpsetGo found? ops = .ok v) : v ≥ 7 := by
  induction ops generalizing found? with
  | nil =>
    unfold extractDefaultOnnxOpsetGo at h
    cases hF : found? with
    | none => simp [hF] at h
    | some f => simp [hF] at h; subst h; exact hFound f hF
  | cons op rest ih =>
    unfold extractDefaultOnnxOpsetGo at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hNotLt
          exact ih (fun f hf => by cases hf; omega) h
    · exact ih hFound h

private theorem extractDefaultOnnxOpset_ge7 {ops : List Vane.Frontend.Onnx.OnnxOpsetImport} {v : Int}
    (h : extractDefaultOnnxOpset ops = .ok v) : v ≥ 7 :=
  extractDefaultOnnxOpsetGo_ge7 (fun _ hF => by cases hF) h

private theorem onnxCoreQuantSem_layoutLiftSem : Vane.Proofs.LayoutLiftSem onnxCoreQuantSem where
  viewLaw := onnxCoreQuantSem_viewLaw
  nonLut := onnxCoreQuantSem_evalOp_ne_lut
  lutEval := ⟨onnxNeActEval, fun act x outTy => by
    unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
    dsimp only
    have hu : unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
      simp [unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor]
    rw [hu]; rfl⟩
  lutUnlift := fun act ins outTys outs h => by
    unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute at h
    dsimp only at h
    cases hu : unliftFp16Tensors? ins with
    | none => rw [hu] at h; cases h
    | some insF => exact ⟨insF, rfl⟩

/-- All successful in-memory compilations implement the current ONNX graph,
    for every possible hint, including one prepared from an unrelated model. -/
theorem compileOnnxModel_e2e_sound (model : Vane.Frontend.Onnx.OnnxModel)
    (opts : CompileOnnxOpts) (hint : Option Vane.WeightTemplate.Template)
    (chain : VerifiedUnifiedChain) (hComp : compileOnnxModel model opts hint = .ok chain) :
    SafeUnifiedChain chain ∧
    ∀ (inputs : Array (Surface UInt16)) (stepTraces : Array (List MicroOp))
      (inSpecs : Array OnnxInputSpec), extractOnnxInputSpecs model.graph = .ok inSpecs →
      ∀ (hSz : inputs.size = inSpecs.size),
      (∀ i : Fin inSpecs.size, ∃ t : Tensor UInt16 (inSpecs[i]'i.isLt).dims,
        inputs[i.val]'(hSz.symm ▸ i.isLt) = surfaceOf (inSpecs[i]'i.isLt).dims t) →
      (unifiedChainRequiresNonNaNInputs chain = true → InputsNonNaN inputs) →
      (unifiedChainRequiresNeNormInputs chain = true → InputsNeNorm inputs) →
      ValidCompleteSchedule chain stepTraces →
      ∃ opset outSurfs, extractDefaultOnnxOpset model.opsetImports.toList = .ok opset ∧
        runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs ∧
        evalOnnxGraph opset model.graph inputs = .ok outSurfs := by
  unfold compileOnnxModel at hComp
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok hComp
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h2
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hLowerUnf := hLowerOnnx
  unfold lowerOnnxToCore at hLowerUnf
  obtain ⟨opset, hOpsetOk, hL00⟩ := except_bind_ok hLowerUnf
  obtain ⟨⟨initSpecs, int64Inits, quantInits, f32Inits⟩, hInitSpecs, hL0⟩ := except_bind_ok hL00
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := except_bind_ok hL0
  obtain ⟨hOutsNonEmpty, hL2⟩ := except_ite_throw_ok hL1
  obtain ⟨⟨stFinal, coreNodes⟩, hNodesLower, hL3⟩ := except_bind_ok hL2
  obtain ⟨coreOutputs, hOutsResolve, hL4⟩ := except_bind_ok hL3
  obtain ⟨⟨⟩, hValG0, hPureG0⟩ := except_bind_ok hL4
  cases hPureG0
  have hRegNext : ∀ (ls : List OnnxInputSpec) (n : Nat) (m : OnnxLowerMap) (a : List (ValueId × String × TensorType)),
      (registerOnnxInputs ls n m a).1 = n + ls.length := by
    intro ls; induction ls with
    | nil => intro n m a; simp [registerOnnxInputs]
    | cons _ rs ih => intro n m a; simp [registerOnnxInputs, ih]; omega
  let resIn := registerOnnxInputs inSpecs.toList 0 [] []
  let resInit := registerOnnxInitializers initSpecs.toList resIn.1 resIn.2.1 []
  have hResInNext : resIn.1 = inSpecs.toList.length := by
    simpa [resIn] using hRegNext inSpecs.toList 0 [] []
  let g0Def : SSAGraph CoreOp := {
    target := opts.target
    inputs := resIn.2.2.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  have hwf0 : WellFormed g0Def := validateGraph_ok_implies_wellFormed g0Def hValG0
  let gLift : SSAGraph CoreOp := layoutLiftCore g0Def
  have hwfLift : WellFormed gLift := Vane.Proofs.wellFormed_layoutLiftCore g0Def hwf0
  generalize hg1Eq : (fuseConvActBitExactCore gLift).1 = g1 at hLowerAne
  have hwf1 : WellFormed g1 := by rw [← hg1Eq]; exact wellFormed_fuseConvActBitExactCore gLift hwfLift
  have hwfDce : WellFormed (dce g1) := Vane.Proofs.wellFormed_dce g1 hwf1
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) (compileOnnxViewFuelFor (dce g1))
  have hwf2 : WellFormed g2 :=
    (Vane.Proofs.evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw (compileOnnxViewFuelFor (dce g1))).1 (dce g1) hwfDce
  let g3 : SSAGraph CoreOp := (fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0).1
  have hwf3 : WellFormed g3 :=
    Vane.Proofs.fuseMatmulTransposeBitExactLoop_wf (g2.nodes.size + 1) g2 0 hwf2
  have hG3In : g3.inputs = g0Def.inputs :=
    (Vane.Proofs.fuseMatmulTransposeBitExactLoop_inputs (g2.nodes.size + 1) g2 0 hwf2).trans
      ((viewSimplify_inputs (dce g1) (compileOnnxViewFuelFor (dce g1))).trans
        ((show g1.inputs = gLift.inputs from by rw [← hg1Eq]; exact fuseConvActBitExactCore_inputs gLift).trans
          (Vane.Proofs.layoutLiftCore_inputs g0Def)))
  have hCore : MultiCoreDagGraph g3 := lowerCoreToAne_strict_multiCoreDag g3 _ aneProg hLowerAne
  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def, resIn]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g3 _ aneProg hCore hLowerAne
  have hCoreNeedsEq : (multiCoreDagDesc g3 hCore).needsInputNeNorm =
      (multiDagAneDesc aneProg hDag).needsInputNeNorm :=
    lowerCoreToAne_needsInputNeNorm_eq g3 _ aneProg hCore hDag hLowerAne

  have hChainProgAndBranch :
      unifiedChainProg chain = aneProg ∧
      (aneProgHasNeNormOp aneProg = true → unifiedChainRequiresNonNaNInputs chain = true) ∧
      ((∃ vc : VerifiedChain, chain.kind = .dag vc ∧ vc.prog = aneProg) ∨
       (∃ (tiled : SpatialTiledProgram) (vt : VerifiedTiledWithViews),
          chain.kind = .spatialTile vt ∧
          verifyAndSealTiledWithViews aneProg tiled = .ok vt ∧
          vt.prog = aneProg ∧ vt.tiled = tiled)) := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨tiled, _, hSealSp⟩ := except_bind_ok h4
      obtain ⟨vt, hK, hVt, hP, hT⟩ := sealUnifiedSpatialTiled_kind hSealSp
      refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inr ⟨tiled, vt, hK, hVt, hP, hT⟩⟩
      simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨cm, finalAne, hSealS⟩ := compileSingle_sealed h4
        obtain ⟨_, vc, hK, hP, _⟩ := sealUnifiedSingle_kind hSealS
        refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨part, _, hSealP⟩ := except_bind_ok h4
        obtain ⟨vc, hK, hP, _⟩ := sealUnifiedPartitioned_kind hSealP
        refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]

  obtain ⟨hUcProg, hNeReqNonNaN, hBranch⟩ := hChainProgAndBranch
  have hUcDag : MultiDagAneProgram (unifiedChainProg chain) := hUcProg.symm ▸ hDag
  have hUcExt := extractMultiDagAne_eq_some_desc hUcDag

  refine ⟨safeUnifiedChain_of_multiDag chain hUcDag, ?_⟩

  intro inputs stepTraces inSpecs' hInSpecs' hInSz hSurfAt hNonNaN hNeNorm hSched
  rw [hInSpecs] at hInSpecs'; cases hInSpecs'
  have hSurfsList : ∀ (i : Fin inSpecs.toList.length),
      ∃ t : Tensor UInt16 (inSpecs.toList[i]'i.isLt).dims,
        inputs.toList[i.val]'(by simp [hInSz]) = surfaceOf (inSpecs.toList[i]'i.isLt).dims t := by
    intro i
    have hiArr : i.val < inSpecs.size := by simp
    obtain ⟨t, ht⟩ := hSurfAt ⟨i.val, hiArr⟩
    exact ⟨t, by simpa using ht⟩
  have hRelInit : LowerEnvRel 0 [] [] (fun _ => none) := by
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro _ _ _ _ h; cases h
  obtain ⟨envOnnx0, envCore0Q, hBuildEnv, hRel0, hNN0, _, hCore0At⟩ :=
    registerOnnxInputs_rel inSpecs.toList inputs.toList 0 [] [] [] (fun _ => none)
      (by simpa using hInSz) hSurfsList hRelInit
  let env0 : Env UInt16 := fun v => (envCore0Q v).bind unliftFp16Tensor?
  have hEnv0Lift : liftFp16Env env0 = envCore0Q := by
    funext v
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, _, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [liftFp16Env, env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.map_some]
    · have hGe : resIn.1 ≤ v := by
        rw [hResInNext]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [liftFp16Env, env0, hNone]
  have hEnv0Prop : ∀ (P : UInt16 → Prop),
      (∀ (i : Fin inputs.size) (j : Fin (inputs[i.val]'i.isLt).size) (u : UInt16),
        (inputs[i.val]'i.isLt)[j.val]'j.isLt = some u → P u) →
      ∀ v tv, env0 v = some tv → ∀ idx, P (tv.data idx) := by
    intro P hInP v tv hEv idx
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, hS, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.some.injEq] at hEv
      subst hEv
      have hiArr : v < inSpecs.size := by simpa using hv
      have hInLt : v < inputs.size := hInSz.symm ▸ hiArr
      dsimp only [tensorToTensorValLogical]
      apply surfaceOf_getElem_some_prop P _ t
      intro j u hju
      have hSArr : inputs[v]'hInLt = surfaceOf (inSpecs.toList[v]'hv).dims t := by simpa using hS
      have hJLt : j.val < (inputs[v]'hInLt).size := by rw [hSArr]; exact j.isLt
      exact hInP ⟨v, hInLt⟩ ⟨j.val, hJLt⟩ u (by simpa [hSArr] using hju)
    · have hGe : resIn.1 ≤ v := by
        rw [hResInNext]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [env0, hNone] at hEv
  have hEnv0NonNaN : InputsNonNaN inputs → EnvNonNaN env0 :=
    hEnv0Prop (fun u => isF16NaN u = false)
  have hEnv0NeNorm : InputsNeNorm inputs → EnvNeNorm env0 :=
    hEnv0Prop (fun u => neNorm u = u)

  obtain ⟨_, initNodes, envCore1Q, hInitRev, _, hEvalInitOnnx, hEvalInitCore, hRel1, hNNInit⟩ :=
    registerOnnxInitializers_sim initSpecs.toList resIn.1 resIn.2.1 [] envOnnx0 envCore0Q hRel0
  simp only [List.reverse_nil, List.nil_append] at hInitRev

  have hInitNodup : (initSpecs.toList.map (·.name)).Nodup :=
    extractOnnxAllInitSpecsWithF32_nodup hInitSpecs

  have hDeqRelInit : DeqEnvRel resInit.1 [] [] envCore1Q :=
    ⟨fun _ => rfl, fun _ _ h => by cases h⟩

  let st0 : LowerState := {
    fp16Inits := initSpecs.toList
    constSpecs := []
    quantInits := quantInits
    int64Inits := int64Inits
    f32Inits := f32Inits
    deqMp := []
    nextVid := resInit.1
    mp := resInit.2.1
    staticFp16 := []
    symViews := []
  }
  let evalSt0 : OnnxEvalState := {
    fp16Inits := initSpecs.toList
    quantInits := quantInits
    int64Inits := int64Inits
    f32Inits := f32Inits
    deqEnv := []
    env := buildOnnxInitEnv initSpecs.toList envOnnx0
  }
  have hRelSt0 : LowerStateRel st0 evalSt0 envCore1Q := {
    fp16InitsEq := rfl
    quantInitsEq := rfl
    int64InitsEq := rfl
    f32InitsEq := rfl
    deqRel := hDeqRelInit
    envDom := fun nm => by
      have hD := hRel1.1 nm
      simpa [st0, evalSt0, lookupStaticFp16, lookupSymView] using hD
    mpValid := hRel1.2.1
    freshCore := hRel1.2.2
    staticValid := fun _ _ h => by cases h
    symValid := fun _ _ h => by cases h
    fp16InitsMatch := buildOnnxInitEnv_initEnvMatch initSpecs.toList envOnnx0 hInitNodup
    constSpecsMatch := fun _ _ h => by cases h
  }

  obtain ⟨evalStFinal, envCoreFinal, hEvalOnnxNodesExt, hEvalAllOnnx, hRelFinal, hNNNodes⟩ :=
    lowerOnnxNodesExtended_sim opset model.graph.nodes.toList st0 stFinal resInit.2.2 coreNodes
      evalSt0 envCore0Q envCore1Q hNodesLower (by rw [hInitRev]; exact hEvalInitOnnx) hRelSt0

  obtain ⟨ysCore, onnxOutSurfsList, hEvalCoreVals, hCollectOnnxOuts, hOutSurfsLen, hOutSurfsAt⟩ :=
    resolveOnnxOutputs_ext_sim model.graph.outputs.toList coreOutputs hOutsResolve hRelFinal

  have hInMatch : inputShapesMatch envCore0Q g0Def.inputs.toList = true := by
    rw [hG0InList]
    exact inputShapesMatch_of_specs inSpecs.toList envCore0Q 0 fun i => by
      obtain ⟨t, _, hCv⟩ := hCore0At i
      exact ⟨tensorToTensorValLogical (onnxShapeToCoreShape (inSpecs.toList[i]'i.isLt).shape)
        (inSpecs.toList[i]'i.isLt).dims
        ((onnxShapeToDims?_eq_logicalToDims?_core (inSpecs.toList[i]'i.isLt).shape).symm.trans
          (inSpecs.toList[i]'i.isLt).shapeValid) t, hCv, rfl⟩

  have hEvalOnnxG0 : evalGraphOutputs onnxCoreQuantSem g0Def (liftFp16Env env0) =
      some (ysCore.map liftFp16Tensor) := by
    unfold evalGraphOutputs evalGraph
    rw [hEnv0Lift]
    simp only [hInMatch, ↓reduceIte]
    simp only [g0Def, hEvalAllOnnx, hEvalCoreVals]

  have hEvalOnnxG3 : evalGraphOutputs onnxCoreQuantSem g3 (liftFp16Env env0) =
      some (ysCore.map liftFp16Tensor) := by
    have hGLift : evalGraphOutputs onnxCoreQuantSem gLift (liftFp16Env env0) =
        some (ysCore.map liftFp16Tensor) :=
      Vane.Proofs.layoutLiftCore_sound onnxCoreQuantSem_layoutLiftSem g0Def hwf0 (liftFp16Env env0) _ hEvalOnnxG0
    have hG1 : evalGraphOutputs onnxCoreQuantSem g1 (liftFp16Env env0) = some (ysCore.map liftFp16Tensor) := by
      rw [← hg1Eq]
      exact fuseConvActBitExactCore_bitExact_onnxCoreQuantSem gLift hwfLift env0 _ hGLift
    have hDce : evalGraphOutputs onnxCoreQuantSem (dce g1) (liftFp16Env env0) =
        some (ysCore.map liftFp16Tensor) :=
      Vane.Proofs.evalGraph_dce onnxCoreQuantSem g1 hwf1 (liftFp16Env env0) _ hG1
    have hG2 : evalGraphOutputs onnxCoreQuantSem g2 (liftFp16Env env0) =
        some (ysCore.map liftFp16Tensor) :=
      (Vane.Proofs.evalGraph_viewSimplify onnxCoreQuantSem onnxCoreQuantSem_viewLaw (compileOnnxViewFuelFor (dce g1))).2
        (dce g1) hwfDce (liftFp16Env env0) _ hDce
    exact fuseMatmulTransposeBitExactLoop_bitExact_onnxCoreQuantSem (g2.nodes.size + 1) g2 0 hwf2
      (liftFp16Env env0) _ hG2

  have hEvalCoreG3Q : evalGraphOutputs coreFp16QuantSem g3 (liftFp16Env env0) =
      some (ysCore.map liftFp16Tensor) := by
    by_cases hHasNe : aneProgHasNeNormOp aneProg = true
    · have hInNonNaN : InputsNonNaN inputs := hNonNaN (hNeReqNonNaN hHasNe)
      have hAllNN0 : AllNonNaN resIn.2.1 envOnnx0 := by
        apply hNN0
        refine ⟨(fun _ _ _ _ h => by cases h), fun i t hSt ch r col => ?_⟩
        apply surfaceOf_getElem_some_prop (fun u => isF16NaN u = false) _ t
        intro j u hju
        have hiArr : i.val < inSpecs.size := by simp
        have hInLt : i.val < inputs.size := hInSz.symm ▸ hiArr
        have hSArr : inputs[i.val]'hInLt = surfaceOf (inSpecs.toList[i]'i.isLt).dims t := by
          simpa [Array.getElem_toList] using hSt
        have hJLt : j.val < (inputs[i.val]'hInLt).size := by rw [hSArr]; exact j.isLt
        exact hInNonNaN ⟨i.val, hInLt⟩ ⟨j.val, hJLt⟩ u (by simpa [hSArr] using hju)
      have hAllNNExt0 : AllNonNaNExt st0 evalSt0 :=
        ⟨fun nm vid sh hLu => hNNInit hAllNN0 nm vid sh false hLu rfl, fun _ _ h => by cases h⟩
      have hEvalAllCore := (hNNNodes (by rw [hInitRev]; exact hEvalInitCore) hAllNNExt0).1
      have hG0 : evalGraphOutputs coreFp16QuantSem g0Def (liftFp16Env env0) =
          some (ysCore.map liftFp16Tensor) := by
        unfold evalGraphOutputs evalGraph
        rw [hEnv0Lift]
        simp only [hInMatch, ↓reduceIte]
        simp only [g0Def, hEvalAllCore, hEvalCoreVals]
      have hGLift : evalGraphOutputs coreFp16QuantSem gLift (liftFp16Env env0) =
          some (ysCore.map liftFp16Tensor) :=
        Vane.Proofs.layoutLiftCore_sound_coreFp16QuantSem g0Def hwf0 (liftFp16Env env0) _ hG0
      have hG1 : evalGraphOutputs coreFp16QuantSem g1 (liftFp16Env env0) = some (ysCore.map liftFp16Tensor) := by
        rw [← hg1Eq]
        exact fuseConvActBitExactCore_bitExact_coreFp16QuantSem gLift hwfLift env0 _ hGLift
      have hDce : evalGraphOutputs coreFp16QuantSem (dce g1) (liftFp16Env env0) =
          some (ysCore.map liftFp16Tensor) :=
        Vane.Proofs.evalGraph_dce coreFp16QuantSem g1 hwf1 (liftFp16Env env0) _ hG1
      have hG2 : evalGraphOutputs coreFp16QuantSem g2 (liftFp16Env env0) =
          some (ysCore.map liftFp16Tensor) :=
        (Vane.Proofs.evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw (compileOnnxViewFuelFor (dce g1))).2
          (dce g1) hwfDce (liftFp16Env env0) _ hDce
      exact Vane.Proofs.fuseMatmulTransposeBitExactLoop_bitExact_coreFp16QuantSem (g2.nodes.size + 1) g2 0 hwf2
        (liftFp16Env env0) _ hG2
    · have hNoNe : aneProgHasNeNormOp aneProg = false := Bool.eq_false_iff.mpr hHasNe
      exact validateCoreToAne_noNeNorm_onnxCore_eq hwf3
        (lowerCoreToAne_validated g3 _ aneProg hLowerAne) hNoNe env0 hEvalOnnxG3

  have hEvalCoreG3 : evalCoreFp16Outputs g3 env0 = some ysCore := by
    unfold evalCoreFp16Outputs
    rw [hEvalCoreG3Q]
    exact unliftFp16Tensors_map_liftFp16Tensor ysCore

  have hEvalOnnxModelOk : evalOnnxGraph opset model.graph inputs = .ok onnxOutSurfsList.toArray := by
    have hExtOk : evalOnnxGraphExtended opset model.graph inputs = .ok onnxOutSurfsList.toArray := by
      unfold evalOnnxGraphExtended
      simp only [bind, Except.bind, hInitSpecs, hInSpecs, hOutsNonEmpty,
        Bool.false_eq_true, ↓reduceIte, hBuildEnv, pure, Except.pure]
      change (evalOnnxNodesExtended opset evalSt0 model.graph.nodes.toList >>=
        fun stFinal => collectOnnxOutputs stFinal.env model.graph.outputs.toList >>=
          fun outs => pure outs.toArray) = .ok onnxOutSurfsList.toArray
      simp only [bind, Except.bind, hEvalOnnxNodesExt, hCollectOnnxOuts, pure, Except.pure]
    exact evalOnnxGraph_of_extended (extractDefaultOnnxOpset_ge7 hOpsetOk) hExtOk

  have hCoreInSurfs : multiCoreInputSurfaces g3 hCore env0 = some inputs := by
    have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
    have hDescIn : (multiCoreDagDesc g3 hCore).inputs.toList =
        inSpecs.toList.zipIdx.map (fun p => ({ id := 0 + p.2, dims := p.1.dims } : DagAneInput)) ∧
        (multiCoreDagDesc g3 hCore).inputShapes.toList = inSpecs.toList.map (fun s => onnxShapeToCoreShape s.shape) := by
      unfold extractMultiCoreDag? at hCoreExt
      split at hCoreExt
      · cases hCoreExt
      · rw [hG3In, hG0InList, extractDagInputsLogical_of_specs inSpecs.toList 0] at hCoreExt
        cases hSpecsList : inSpecs.toList with
        | nil => simp [hSpecsList] at hCoreExt
        | cons sp0 spRest =>
          simp only [hSpecsList, List.zipIdx_cons, List.map_cons] at hCoreExt
          cases hNds : extractCoreDagNodes true _ [] [] _ _ g3.nodes.toList with
          | none => rw [hNds] at hCoreExt; cases hCoreExt
          | some rNds =>
            rw [hNds] at hCoreExt; dsimp only at hCoreExt
            split at hCoreExt
            · cases hCoreExt
            · cases hOuts : resolveCoreOutputs _ _ _ _ _ g3.outputs.toList with
              | none => rw [hOuts] at hCoreExt; cases hCoreExt
              | some rOuts =>
                rw [hOuts] at hCoreExt
                have hDescEq := Option.some.inj hCoreExt
                rw [← hDescEq]
                simp
    unfold multiCoreInputSurfaces
    dsimp only
    rw [hDescIn.1, hDescIn.2]
    have hListEq := coreInputSurfacesLogicalList_eq inSpecs.toList inputs.toList env0 0
      (by simpa using hInSz) (fun i => by
        obtain ⟨t, hS, hCv⟩ := hCore0At i
        refine ⟨t, hS, ?_⟩
        simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor])
    rw [hListEq]
    simp

  rcases hSched with ⟨hTrSz, hStepTraces⟩
  rcases hBranch with ⟨vc, hKind, hVcProg⟩ | ⟨tiled, vt, hKind, hSealVt, hVtProg, hVtTiled⟩
  · -- Branch 1: `.dag vc`
    obtain ⟨hCore', stageSummaries, stageFps, hStageVer, hCoreChainRun⟩ :=
      e2e_core_to_chain_concurrent_sound_aux g3 _ vc (hVcProg.symm ▸ hLowerAne)
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    rw [hCoreEq] at hCoreChainRun
    have hEnvNonNaNCond : chainHasWStrip vc.part = true → EnvNonNaN env0 := fun hW =>
      hEnv0NonNaN (hNonNaN (by simp [unifiedChainRequiresNonNaNInputs, hKind, hW]))
    have hDagVc : MultiDagAneProgram vc.prog := hVcProg.symm ▸ hDag
    have hEnvNeNormCond :
        ((dagNeedsInputNeNorm (multiCoreDagDesc g3 hCore).nodes.toList
            ((multiCoreDagDesc g3 hCore).outputs.toList.map (·.id))
            (staticNormedIds (multiCoreDagDesc g3 hCore).staticInputs.toList) ||
          chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env0) := by
      intro hFlag
      have hChainNeed : chainNeedsInputNeNorm vc.part = true := by
        rcases Bool.or_eq_true _ _ |>.mp hFlag with hC | hCh
        · have hCoreDagEq :=
            Vane.Proofs.E2E.lowerCoreToAne_dagNeedsInputNeNorm_eq g3 _ aneProg hCore hDag hLowerAne
          have hAneNeed : dagNeedsInputNeNorm (multiDagAneDesc aneProg hDag).nodes.toList
              ((multiDagAneDesc aneProg hDag).outputs.toList.map (·.id))
              (staticNormedIds (multiDagAneDesc aneProg hDag).inputs.toList) = true :=
            hCoreDagEq ▸ hC
          have hVcNeed : dagNeedsInputNeNorm (multiDagAneDesc vc.prog hDagVc).nodes.toList
              ((multiDagAneDesc vc.prog hDagVc).outputs.toList.map (·.id))
              (staticNormedIds (multiDagAneDesc vc.prog hDagVc).inputs.toList) = true := by
            have hEq : ∀ (p1 p2 : AneProgram) (hp : p1 = p2) (h1 : MultiDagAneProgram p1) (h2 : MultiDagAneProgram p2),
                dagNeedsInputNeNorm (multiDagAneDesc p1 h1).nodes.toList
                  ((multiDagAneDesc p1 h1).outputs.toList.map (·.id))
                  (staticNormedIds (multiDagAneDesc p1 h1).inputs.toList) =
                dagNeedsInputNeNorm (multiDagAneDesc p2 h2).nodes.toList
                  ((multiDagAneDesc p2 h2).outputs.toList.map (·.id))
                  (staticNormedIds (multiDagAneDesc p2 h2).inputs.toList) := by
              rintro _ _ rfl h1 h2; rw [Subsingleton.elim h1 h2]
            rw [hEq vc.prog aneProg hVcProg hDagVc hDag]; exact hAneNeed
          exact verifiedChain_dagNeedsInputNeNorm_implies_chainNeedsInputNeNorm vc hDagVc hVcNeed
        · exact hCh
      exact hEnv0NeNorm (hNeNorm (by simpa [unifiedChainRequiresNeNormInputs, hKind] using hChainNeed))
    obtain ⟨inSurfs, outSurfs, hInSurfsEq, hRunAll, hLenYs, hOutSz, hElems⟩ :=
      hCoreChainRun env0 ysCore hEnvNonNaNCond hEnvNeNormCond hEvalCoreG3
    rw [hCoreInSurfs, Option.some.injEq] at hInSurfsEq
    subst hInSurfsEq
    have hStepEq : unifiedChainStepCount chain = vc.part.stages.size := by
      simp [unifiedChainStepCount, hKind]
    have hTrSz' : stepTraces.size = vc.part.stages.size := hTrSz.trans hStepEq
    have hRunChain : runChainConcurrent vc.part inputs stepTraces = .ok outSurfs := by
      apply hRunAll stepTraces hTrSz'
      intro i
      let s : Fin (unifiedChainStepCount chain) := ⟨i.val, hStepEq.symm ▸ i.isLt⟩
      obtain ⟨hwx, info, summary, fps, stEnd, hStepHwx, hVal, hVer, hCT, hDone⟩ := hStepTraces s
      have hStepEq' : unifiedChainStepHwx? chain i.val =
          some ((vc.part.stages[i.val]'i.isLt).compiled.hwx, (vc.part.stages[i.val]'i.isLt).compiled.info) := by
        simp [unifiedChainStepHwx?, hKind]
      have hPair : (hwx, info) = ((vc.part.stages[i.val]'i.isLt).compiled.hwx, (vc.part.stages[i.val]'i.isLt).compiled.info) :=
        Option.some.inj (hStepHwx.symm.trans hStepEq')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨hValI, hVerI, _⟩ := hStageVer i
      have hVerPair : (summary, fps) = (stageSummaries i, stageFps i) :=
        Except.ok.inj (hVer.symm.trans hVerI)
      obtain ⟨_, rfl⟩ := Prod.mk.inj hVerPair
      exact ⟨stEnd, hCT, hDone⟩
    obtain ⟨hPadSz, hPadAt⟩ :=
      runChainConcurrent_canonicalPadding_verified vc hDagVc inputs stepTraces outSurfs hRunChain
    obtain ⟨hDag2, hOutSzA, hDimsA, _, _⟩ := lowerCoreToAne_multi_sound g3 _ vc.prog hCore (hVcProg.symm ▸ hLowerAne)
    have hDagEq : hDag2 = hDagVc := Subsingleton.elim _ _
    rw [hDagEq] at hOutSzA hDimsA
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray :=
      outSurfs_eq_onnxOutSurfs g3 hCore (multiDagAneOuts vc.prog hDagVc) ysCore onnxOutSurfsList outSurfs
        hOutSz hOutSurfsLen hLenYs hOutSzA hPadSz hDimsA hPadAt hOutSurfsAt hElems
    refine ⟨opset, outSurfs, hOpsetOk, ?_, hOutSurfsEq ▸ hEvalOnnxModelOk⟩
    unfold runUnifiedChainConcurrentOnnx
    rw [hUcExt]
    simpa [runUnifiedChainConcurrent, hKind] using hRunChain
  · -- Branch 2: `.spatialTile vt`
    have hValidTiled : validateSpatialTiledWithViews aneProg tiled = .ok () := by
      rw [← hVtProg, ← hVtTiled]; exact vt.valid
    obtain ⟨hDagL, hOutSzA, hDimsA, hNormImpl, hLowerSem⟩ :=
      lowerCoreToAne_multi_sound g3 _ aneProg hCore hLowerAne
    obtain ⟨hDagT, hInSz', tileFps, hProgFps, hTiledSem⟩ :=
      validateSpatialTiledWithViews_e2e_concurrent_sound hValidTiled
    have hDagLEq : hDagL = hDag := Subsingleton.elim _ _
    have hDagTEq : hDagT = hDag := Subsingleton.elim _ _
    rw [hDagLEq] at hOutSzA hDimsA hNormImpl hLowerSem
    rw [hDagTEq] at hInSz' hTiledSem
    have hStepEq : unifiedChainStepCount chain = vt.tiled.tiles.size := by
      simp [unifiedChainStepCount, hKind]
    have hTrSz' : stepTraces.size = vt.tiled.tiles.size := hTrSz.trans hStepEq
    let tileTraces : Fin vt.tiled.tiles.size → List MicroOp :=
      fun ti => stepTraces[ti.val]'(hTrSz'.symm ▸ ti.isLt)
    have hIdxAll : ∀ ti : Fin vt.tiled.tiles.size,
        (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size := by
      intro ti
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hEachTile⟩ :=
        validateSpatialTiledWithViews_extract vt.valid
      have hT := hEachTile ti.val ti.isLt
      unfold validateOneTileWithViews at hT
      dsimp only at hT
      cases hG : vt.tiled.programs[(vt.tiled.tiles[ti.val]'ti.isLt).programIdx]? with
      | none => rw [hG] at hT; cases hT
      | some _ => exact (Array.getElem?_eq_some_iff.mp hG).1
    have hTileTr : ∀ ti : Fin tiled.tiles.size,
        ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
          ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩)
            initConcState (tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) stEnd ∧
          allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd := by
      intro ti
      have htiVt : ti.val < vt.tiled.tiles.size := hVtTiled.symm ▸ ti.isLt
      let s : Fin (unifiedChainStepCount chain) := ⟨ti.val, hStepEq.symm ▸ htiVt⟩
      obtain ⟨hwx, info, summary, fps, stEnd, hStepHwx, hVal, hVer, hCT, hDone⟩ := hStepTraces s
      have hIdxVt := hIdxAll ⟨ti.val, htiVt⟩
      have hIdxT : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size := by
        simpa [hVtTiled] using hIdxVt
      let pi : Fin tiled.programs.size := ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdxT⟩
      have hStepEq' : unifiedChainStepHwx? chain ti.val =
          some ((tiled.programs[pi]'pi.isLt).compiled.hwx, (tiled.programs[pi]'pi.isLt).compiled.info) := by
        simp only [unifiedChainStepHwx?, hKind, hVtTiled, Array.getElem?_eq_getElem ti.isLt, Option.bind_some]
        have hIdxVal : (tiled.tiles[ti.val]'ti.isLt).programIdx < tiled.programs.size := hIdxT
        rw [Array.getElem?_eq_getElem hIdxVal]
        rfl
      have hPair : (hwx, info) = ((tiled.programs[pi]'pi.isLt).compiled.hwx, (tiled.programs[pi]'pi.isLt).compiled.info) :=
        Option.some.inj (hStepHwx.symm.trans hStepEq')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨summaryP, _, _, hVerP⟩ := hProgFps pi
      have hVerPair : (summary, fps) = (summaryP, tileFps pi) :=
        Except.ok.inj (hVer.symm.trans hVerP)
      obtain ⟨_, rfl⟩ := Prod.mk.inj hVerPair
      exact ⟨hIdxT, stEnd, hCT, hDone⟩
    have hTiledEnvNonNaN :
        (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          EnvNonNaN env0 := by
      rintro ⟨p, hpMem, hAx, hCnt⟩
      apply hEnv0NonNaN
      apply hNonNaN
      have hAny : vt.tiled.programs.any (fun p => p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1) = true := by
        rw [hVtTiled]
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hpMem)
        exact Array.any_eq_true.mpr ⟨i, hi, by simp [hAx, hCnt]⟩
      simp [unifiedChainRequiresNonNaNInputs, hKind, hAny]
    have hTiledEnvNeNorm : (multiCoreDagDesc g3 hCore).needsInputNeNorm = true → EnvNeNorm env0 := by
      intro hC
      have hAneNeed : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true := hCoreNeedsEq ▸ hC
      apply hEnv0NeNorm
      apply hNeNorm
      simp only [unifiedChainRequiresNeNormInputs, hKind, hVtProg, extractMultiDagAne_eq_some_desc hDag]
      exact hAneNeed
    obtain ⟨fullDescV, _, hFullExtV, hFullNoStV, _, _, _, _, _, _, _⟩ :=
      validateSpatialTiledWithViews_extract vt.valid
    have hFullDescEq : multiDagAneDesc aneProg hDag = fullDescV := by
      have hExtA : extractMultiDagAne? aneProg = some fullDescV := hVtProg ▸ hFullExtV
      simp [multiDagAneDesc, hExtA]
    have hNoSt : (multiDagAneDesc aneProg hDag).staticInputs.isEmpty = true :=
      hFullDescEq ▸ hFullNoStV
    have hRtEq : (multiDagAneDesc aneProg hDag).runtimeInputs = (multiDagAneDesc aneProg hDag).inputs :=
      runtimeDagInputs_eq_of_static_empty hNoSt
    have hInSzFull : (multiDagAneDesc aneProg hDag).inputs.size = 1 := by
      rw [← hRtEq]; exact hInSz'
    have hInD0 : ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims =
        ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims :=
      congrArg DagAneInput.dims (array_getElem_congr_vt hRtEq _ _)
    obtain ⟨xs, hLenYs, hInSurfsLower, hXsNonNaN, hXsNorm, hCoreOutEq⟩ :=
      hLowerSem env0 ysCore hTiledEnvNeNorm hEvalCoreG3
    let fullInSurf := surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims
      (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)
    have hInSing : multiCoreInputSurfaces g3 hCore env0 = some #[fullInSurf] := by
      rw [hInSurfsLower, inputSurfaces_singleton _ xs hInSz']
    obtain ⟨outSurfs, hOutSurfsSz, hRunTiled, hOutElem⟩ :=
      hTiledSem xs (fun hN => hXsNorm (hTiledEnvNeNorm (hNormImpl hN)))
        (fun hW => hXsNonNaN (hTiledEnvNonNaN hW))
        (fun ti => tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) hTileTr
    have hOutSz : outSurfs.size = (multiCoreDagOuts g3 hCore).size := hOutSurfsSz.trans hOutSzA
    have hElems : ∀ i : Fin (multiCoreDagOuts g3 hCore).size,
        ∃ hsh : logicalToDims? (ysCore[i.val]'(hLenYs.symm ▸ i.isLt)).shape =
            some ((multiCoreDagOuts g3 hCore)[i.val]'i.isLt).dims,
          ∀ ch r col,
            elem ((multiCoreDagOuts g3 hCore)[i.val]'i.isLt).dims
              (outSurfs[i.val]'(hOutSz.symm ▸ i.isLt)) ch r col =
            some (tensorValToTensorLogical ((multiCoreDagOuts g3 hCore)[i.val]'i.isLt).dims
              (ysCore[i.val]'(hLenYs.symm ▸ i.isLt)) hsh ch r col) := by
      intro oi
      obtain ⟨hsh, hPixCore⟩ := hCoreOutEq oi
      refine ⟨hsh, fun ch r col => ?_⟩
      have hElem := hOutElem ⟨oi.val, hOutSzA.symm ▸ oi.isLt⟩
        ⟨ch.val, (hDimsA oi).symm ▸ ch.isLt⟩
        ⟨r.val, (hDimsA oi).symm ▸ r.isLt⟩
        ⟨col.val, (hDimsA oi).symm ▸ col.isLt⟩
      rw [hPixCore ch r col] at hElem
      have hCastElem : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (s : Machine.Surface UInt16)
          (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
          (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
          elem d1 s ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ = elem d2 s ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ := by
        intro d1 d2 heq; subst heq; intros; rfl
      exact (hCastElem _ _ (hDimsA oi) (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt))
        ch.val r.val col.val _ _ _ ch.isLt r.isLt col.isLt).symm.trans hElem
    rw [hCoreInSurfs, Option.some.injEq] at hInSing
    have hInputsEq : inputs = #[fullInSurf] := hInSing
    have hRunUc : runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs := by
      unfold runUnifiedChainConcurrentOnnx
      rw [hUcExt]
      unfold runUnifiedChainConcurrent
      have hDescEq : multiDagAneDesc (unifiedChainProg chain) hUcDag = multiDagAneDesc aneProg hDag := by
        have hEq : ∀ (p1 p2 : AneProgram) (hp : p1 = p2) (h1 : MultiDagAneProgram p1) (h2 : MultiDagAneProgram p2),
            multiDagAneDesc p1 h1 = multiDagAneDesc p2 h2 := by
          rintro _ _ rfl h1 h2; rw [Subsingleton.elim h1 h2]
        exact hEq _ _ hUcProg hUcDag hDag
      rw [hDescEq]
      simp only [hKind, hInSzFull, hTrSz', ↓reduceDIte, hInputsEq]
      have hGet0 : (#[fullInSurf] : Array (Machine.Surface UInt16))[0]? = some fullInSurf := rfl
      rw [hGet0]
      exact hInD0 ▸ runTiledConcurrent_cast _ _ hVtTiled fullInSurf stepTraces hTrSz'
        (hVtTiled ▸ hTrSz') outSurfs hRunTiled
    obtain ⟨hPadSz, hPadAt⟩ :=
      runTiledConcurrent_canonicalPadding _ _ _ _ _ outSurfs hRunTiled
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray :=
      outSurfs_eq_onnxOutSurfs g3 hCore (multiDagAneDesc aneProg hDag).outputs ysCore onnxOutSurfsList outSurfs
        hOutSz hOutSurfsLen hLenYs hOutSzA hPadSz hDimsA hPadAt hOutSurfsAt hElems
    exact ⟨opset, outSurfs, hOpsetOk, hRunUc, hOutSurfsEq ▸ hEvalOnnxModelOk⟩

/-- Single unbroken top-level End-to-End ONNX → HWX Soundness Theorem
    (proving `Vane.Spec.S_compileOnnxBytes_e2e_sound`). -/
theorem compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound := by
  intro rawOnnx opts chain hComp
  unfold compileOnnxBytes at hComp
  obtain ⟨model, hParse, hModel⟩ := except_bind_ok hComp
  obtain ⟨hSafe, hSound⟩ := compileOnnxModel_e2e_sound model opts none chain hModel
  refine ⟨hSafe, ?_⟩
  rintro inputs traces ⟨model', specs, hParse', hSpecs, hSz, hSurf⟩ hNN hNorm hSched
  rw [hParse] at hParse'
  cases hParse'
  obtain ⟨opset, out, hOpset, hRun, hEval⟩ := hSound inputs traces specs hSpecs hSz hSurf hNN hNorm hSched
  exact ⟨out, hRun, by simpa only [evalOnnxBytes, bind, Except.bind, hParse, hOpset] using hEval⟩

private theorem matchInputs_dims_eq :
    ∀ {aInps cInps : List DagAneInput} {rel : List (ValueId × ValueId)},
      Vane.Backend.ValidateCoreToAne.matchInputs aInps cInps = .ok rel →
      ∃ hLen : aInps.length = cInps.length,
        ∀ i (hi : i < aInps.length), (aInps[i]'hi).dims = (cInps[i]'(hLen ▸ hi)).dims
  | [], [], _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, h => by unfold Vane.Backend.ValidateCoreToAne.matchInputs at h; cases h
  | [], _ :: _, _, h => by unfold Vane.Backend.ValidateCoreToAne.matchInputs at h; cases h
  | a :: as, c :: cs, _, h => by
    unfold Vane.Backend.ValidateCoreToAne.matchInputs at h
    split at h
    · cases h
    · rename_i hNe
      obtain ⟨rest, hRest, _⟩ := except_bind_ok h
      obtain ⟨hLen, hAt⟩ := matchInputs_dims_eq hRest
      have hDims : a.dims = c.dims := by
        cases hd : (a.dims == c.dims) with
        | true => exact beq_iff_eq.mp hd
        | false =>
          exfalso; apply hNe
          simp [bne, hd]
      refine ⟨by simp [hLen], fun i hi => ?_⟩
      cases i with
      | zero => exact hDims
      | succ j => exact hAt j (by simpa using hi)

theorem compileOnnxBytes_dag_desc_inputs
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vc : VerifiedChain}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .dag vc) :
    ∃ (model : Vane.Frontend.Onnx.OnnxModel) (inSpecs : Array OnnxInputSpec)
      (fullDesc : MultiDagAneDesc),
      Vane.Frontend.Onnx.parseOnnx rawOnnx = .ok model ∧
      extractOnnxInputSpecs model.graph = .ok inSpecs ∧
      extractMultiDagAne? vc.prog = some fullDesc ∧
      ∃ hRtInSz : fullDesc.runtimeInputs.size = inSpecs.size,
        ∀ i (hi : i < fullDesc.runtimeInputs.size),
          (fullDesc.runtimeInputs[i]'hi).dims = (inSpecs[i]'(hRtInSz ▸ hi)).dims := by
  unfold compileOnnxBytes at hComp
  obtain ⟨model, hParse, hModel⟩ := except_bind_ok hComp
  unfold compileOnnxModel at hModel
  obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok hModel
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h1
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hLowerUnf := hLowerOnnx
  unfold lowerOnnxToCore at hLowerUnf
  obtain ⟨_, _, hL00⟩ := except_bind_ok hLowerUnf
  obtain ⟨⟨initSpecs, _, _, _⟩, _, hL0⟩ := except_bind_ok hL00
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := except_bind_ok hL0
  obtain ⟨_, hL2⟩ := except_ite_throw_ok hL1
  obtain ⟨⟨_, coreNodes⟩, _, hL3⟩ := except_bind_ok hL2
  obtain ⟨coreOutputs, _, hL4⟩ := except_bind_ok hL3
  obtain ⟨⟨⟩, hValG0, hPureG0⟩ := except_bind_ok hL4
  cases hPureG0
  let resIn := registerOnnxInputs inSpecs.toList 0 [] []
  let g0Def : SSAGraph CoreOp := {
    target := opts.target
    inputs := resIn.2.2.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  have hwf0 : WellFormed g0Def := validateGraph_ok_implies_wellFormed g0Def hValG0
  let gLift : SSAGraph CoreOp := layoutLiftCore g0Def
  have hwfLift : WellFormed gLift := Vane.Proofs.wellFormed_layoutLiftCore g0Def hwf0
  generalize hg1Eq : (fuseConvActBitExactCore gLift).1 = g1 at hLowerAne
  have hwf1 : WellFormed g1 := by rw [← hg1Eq]; exact wellFormed_fuseConvActBitExactCore gLift hwfLift
  have hwfDce : WellFormed (dce g1) := Vane.Proofs.wellFormed_dce g1 hwf1
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) (compileOnnxViewFuelFor (dce g1))
  have hwf2 : WellFormed g2 :=
    (Vane.Proofs.evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw (compileOnnxViewFuelFor (dce g1))).1 (dce g1) hwfDce
  let g3 : SSAGraph CoreOp := (fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0).1
  have hG3In : g3.inputs = g0Def.inputs :=
    (Vane.Proofs.fuseMatmulTransposeBitExactLoop_inputs (g2.nodes.size + 1) g2 0 hwf2).trans
      ((viewSimplify_inputs (dce g1) (compileOnnxViewFuelFor (dce g1))).trans
        ((show g1.inputs = gLift.inputs from by rw [← hg1Eq]; exact fuseConvActBitExactCore_inputs gLift).trans
          (Vane.Proofs.layoutLiftCore_inputs g0Def)))
  have hCore : MultiCoreDagGraph g3 := lowerCoreToAne_strict_multiCoreDag g3 _ aneProg hLowerAne
  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def, resIn]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g3 _ aneProg hCore hLowerAne
  have hVcProg : vc.prog = aneProg := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨_, _, hSealSp⟩ := except_bind_ok h4
      obtain ⟨_, hK, _, _, _⟩ := sealUnifiedSpatialTiled_kind hSealSp
      rw [hK] at hKind; cases hKind
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨_, _, hSealS⟩ := compileSingle_sealed h4
        obtain ⟨_, vc', hK, hP, _⟩ := sealUnifiedSingle_kind hSealS
        rw [hK] at hKind; cases hKind; exact hP
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨_, _, hSealP⟩ := except_bind_ok h4
        obtain ⟨vc', hK, hP, _⟩ := sealUnifiedPartitioned_kind hSealP
        rw [hK] at hKind; cases hKind; exact hP
  let fullDesc : MultiDagAneDesc := multiDagAneDesc aneProg hDag
  have hFullExt : extractMultiDagAne? vc.prog = some fullDesc := by
    rw [hVcProg]; exact extractMultiDagAne_eq_some_desc hDag
  have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
  have hDescIn : (multiCoreDagDesc g3 hCore).inputs.toList =
      inSpecs.toList.zipIdx.map (fun p => ({ id := 0 + p.2, dims := p.1.dims } : DagAneInput)) := by
    unfold extractMultiCoreDag? at hCoreExt
    split at hCoreExt
    · cases hCoreExt
    · rw [hG3In, hG0InList, extractDagInputsLogical_of_specs inSpecs.toList 0] at hCoreExt
      cases hSpecsList : inSpecs.toList with
      | nil => simp [hSpecsList] at hCoreExt
      | cons sp0 spRest =>
        simp only [hSpecsList, List.zipIdx_cons, List.map_cons] at hCoreExt
        cases hNds : extractCoreDagNodes true _ [] [] _ _ g3.nodes.toList with
        | none => rw [hNds] at hCoreExt; cases hCoreExt
        | some rNds =>
          rw [hNds] at hCoreExt; dsimp only at hCoreExt
          split at hCoreExt
          · cases hCoreExt
          · cases hOuts : resolveCoreOutputs _ _ _ _ _ g3.outputs.toList with
            | none => rw [hOuts] at hCoreExt; cases hCoreExt
            | some rOuts =>
              rw [hOuts] at hCoreExt
              have hDescEq := Option.some.inj hCoreExt
              rw [← hDescEq]; simp
  have hValCore := lowerCoreToAne_validated g3 _ aneProg hLowerAne
  have hMatchRt : ∃ relRt,
      Vane.Backend.ValidateCoreToAne.matchInputs fullDesc.runtimeInputs.toList
        (multiCoreDagDesc g3 hCore).inputs.toList = .ok relRt := by
    unfold Vane.Backend.ValidateCoreToAne.validateCoreToAne at hValCore
    rw [hCoreExt, extractMultiDagAne_eq_some_desc hDag] at hValCore
    dsimp only at hValCore
    split at hValCore
    · cases hValCore
    · split at hValCore
      · cases hValCore
      · obtain ⟨relRt, hM, _⟩ := except_bind_ok hValCore
        exact ⟨relRt, hM⟩
  obtain ⟨relRt, hMatchRt⟩ := hMatchRt
  obtain ⟨hMatchLen, hMatchDims⟩ := matchInputs_dims_eq hMatchRt
  have hRtInSz : fullDesc.runtimeInputs.size = inSpecs.size := by
    have h1 := hMatchLen
    rw [hDescIn] at h1
    simpa [Array.length_toList] using h1
  refine ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, fun i hi => ?_⟩
  have h1 : (fullDesc.runtimeInputs[i]'hi).dims =
      ((multiCoreDagDesc g3 hCore).inputs.toList[i]'(hMatchLen ▸ (by simpa using hi))).dims := by
    rw [← Array.getElem_toList]
    exact hMatchDims i (by simpa using hi)
  have h2 : ((multiCoreDagDesc g3 hCore).inputs.toList[i]'(hMatchLen ▸ (by simpa using hi))).dims =
      (inSpecs[i]'(hRtInSz ▸ hi)).dims := by
    have hcongr : ∀ {l1 l2 : List DagAneInput} (he : l1 = l2) (j : Nat) (hj1 : j < l1.length) (hj2 : j < l2.length),
        l1[j]'hj1 = l2[j]'hj2 := by intro l1 l2 he; subst he; intros; rfl
    have hiSp : i < inSpecs.size := hRtInSz ▸ hi
    rw [hcongr hDescIn i (hMatchLen ▸ (by simpa using hi)) (by simp [hiSp])]
    simp
  exact h1.trans h2

/-- For any `.dag vc` chain compiled by `compileOnnxBytes rawOnnx opts = .ok chain` and any
    well-shaped ONNX input frame `ValidOnnxInputs rawOnnx opts frame` (without requiring
    `FramePreconditionsOk`), extracts `fullDesc : MultiDagAneDesc` and typed `xs : fullDesc.Inputs`
    matching `frame`, propagating `InputsNonNaN`/`InputsNeNorm` and proving exact input byte sizes
    against `vc.part.inputs`. -/
theorem compileOnnxBytes_dag_input_bridge
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vc : VerifiedChain}
    {frame : Array (Machine.Surface UInt16)}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .dag vc)
    (hValid : ValidOnnxInputs rawOnnx opts frame) :
    ∃ fullDesc : MultiDagAneDesc,
      extractMultiDagAne? vc.prog = some fullDesc ∧
      ∃ xs : fullDesc.Inputs,
        frame = fullDesc.inputSurfaces xs ∧
        (InputsNonNaN frame →
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) ∧
        (InputsNeNorm frame →
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) ∧
        ∃ hSz : frame.size = vc.part.inputs.size,
          ∀ gi (hgi : gi < vc.part.inputs.size),
            (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (vc.part.inputs[gi]'hgi).bytes := by
  obtain ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, hRtInDims⟩ :=
    compileOnnxBytes_dag_desc_inputs hComp hKind
  rcases hValid with ⟨model', inSpecs', hParse', hInSpecs', hInSz, hSurfAt⟩
  rw [hParse] at hParse'; cases hParse'
  rw [hInSpecs] at hInSpecs'; cases hInSpecs'
  let xs : fullDesc.Inputs := fun ii ch r col =>
    let t := Classical.choose (hSurfAt ⟨ii.val, hRtInSz ▸ ii.isLt⟩)
    t ⟨ch.val, (hRtInDims ii.val ii.isLt) ▸ ch.isLt⟩
      ⟨r.val, (hRtInDims ii.val ii.isLt) ▸ r.isLt⟩
      ⟨col.val, (hRtInDims ii.val ii.isLt) ▸ col.isLt⟩
  have hFrameEq : frame = fullDesc.inputSurfaces xs := by
    apply Array.ext
    · simp [MultiDagAneDesc.inputSurfaces, hInSz, hRtInSz]
    · intro i hi1 hi2
      have hiRt : i < fullDesc.runtimeInputs.size := by simpa [MultiDagAneDesc.inputSurfaces] using hi2
      have hiSp : i < inSpecs.size := hRtInSz ▸ hiRt
      have hSurfI : frame[i]'hi1 = surfaceOf (inSpecs[i]'hiSp).dims (Classical.choose (hSurfAt ⟨i, hiSp⟩)) :=
        Classical.choose_spec (hSurfAt ⟨i, hiSp⟩)
      rw [hSurfI]
      simp only [MultiDagAneDesc.inputSurfaces, Array.getElem_ofFn]
      have hCastSurf : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t : Tensor UInt16 d2),
          surfaceOf d2 t = surfaceOf d1 (fun ch r col =>
            t ⟨ch.val, hd ▸ ch.isLt⟩ ⟨r.val, hd ▸ r.isLt⟩ ⟨col.val, hd ▸ col.isLt⟩) := by
        intro d1 d2 hd t; subst hd; rfl
      exact hCastSurf (fullDesc.runtimeInputs[i]'hiRt).dims (inSpecs[i]'hiSp).dims
        (hRtInDims i hiRt) (Classical.choose (hSurfAt ⟨i, hiSp⟩))
  have hPropLift : ∀ (P : UInt16 → Prop),
      (∀ (i : Fin frame.size) (j : Fin (frame[i.val]'i.isLt).size) (u : UInt16),
        (frame[i.val]'i.isLt)[j.val]'j.isLt = some u → P u) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        P (xs ii ch r col) := by
    intro P hP ii ch r col
    have hSurfAtIi : frame[ii.val]'(by omega) = surfaceOf (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims (xs ii) := by
      have hcongr : ∀ {a b : Array (Machine.Surface UInt16)} (he : a = b) (k : Nat) (h1 : k < a.size) (h2 : k < b.size),
          a[k]'h1 = b[k]'h2 := by intro a b he; subst he; intros; rfl
      have h := hcongr hFrameEq ii.val (by omega) (by simp [MultiDagAneDesc.inputSurfaces])
      simpa [MultiDagAneDesc.inputSurfaces] using h
    refine surfaceOf_getElem_some_prop P (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims (xs ii) ?_ ch r col
    intro j u hju
    have hJLt : j.val < (frame[ii.val]'(by omega)).size := by rw [hSurfAtIi]; exact j.isLt
    exact hP ⟨ii.val, by omega⟩ ⟨j.val, hJLt⟩ u (by simpa [hSurfAtIi] using hju)
  obtain ⟨hVcInSz, hVcInBytes⟩ := Vane.Proofs.verifiedChain_inputs_bytes vc fullDesc hFullExt
  refine ⟨fullDesc, hFullExt, xs, hFrameEq,
    hPropLift (fun u => isF16NaN u = false),
    hPropLift (fun u => neNorm u = u),
    hInSz.trans (hRtInSz.symm.trans hVcInSz.symm), fun gi hgi => ?_⟩
  have hgiRt : gi < fullDesc.runtimeInputs.size := hVcInSz ▸ hgi
  have hSurfGi : frame[gi]'(by omega) = surfaceOf (fullDesc.runtimeInputs[gi]'hgiRt).dims (xs ⟨gi, hgiRt⟩) := by
    have hcongr : ∀ {a b : Array (Machine.Surface UInt16)} (he : a = b) (k : Nat) (h1 : k < a.size) (h2 : k < b.size),
        a[k]'h1 = b[k]'h2 := by intro a b he; subst he; intros; rfl
    have h := hcongr hFrameEq gi (by omega) (by simp [MultiDagAneDesc.inputSurfaces, hgiRt])
    simpa [MultiDagAneDesc.inputSurfaces] using h
  rw [hSurfGi, hVcInBytes gi hgiRt]
  simp only [surfaceOf, Array.size_ofFn]
  have hEv : surfSpan (fullDesc.runtimeInputs[gi]'hgiRt).dims % 2 = 0 := by
    unfold surfSpan surfPlane surfRow Vane.Binary.alignUp
    simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hRow : (let rem := 2 * (fullDesc.runtimeInputs[gi]'hgiRt).dims.w % 64
        if (rem == 0) = true then 2 * (fullDesc.runtimeInputs[gi]'hgiRt).dims.w
        else 2 * (fullDesc.runtimeInputs[gi]'hgiRt).dims.w + (64 - rem)) % 2 = 0 := by
      dsimp only; split <;> omega
    rw [Nat.mul_mod, Nat.mul_mod (fullDesc.runtimeInputs[gi]'hgiRt).dims.h, hRow]
    simp
  omega

end Vane.Proofs.E2E
