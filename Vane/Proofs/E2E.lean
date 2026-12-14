module

public import Vane.Spec.FrozenE2E
import Vane.Proofs.E2E.Surface
import Vane.Proofs.E2E.Supported
import Vane.Proofs.E2E.ValidateBridge
import Vane.Proofs.E2E.Sim
import Vane.Proofs.CoreIR
import Vane.Proofs.Fusion
import Vane.Proofs.UnifiedChain
import all Vane.Proofs.VerifyChain
import all Vane.Proofs.VerifyTileView
import all Vane.Proofs.CoreToHwx
import all Vane.Frontend.Lower
import all Vane.UnifiedChain
import all Vane.VerifyChain
import all Vane.VerifyTileView
import Vane.Proofs.ProofHelpers

public section

/-!
# Top-Level End-to-End ONNX → HWX Soundness Proof (`Vane.Proofs.E2E`)

Proves `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound`
by composing:
1. `Vane.Proofs.E2E.Surface`: scalar FP16 `neNorm`/`isF16NaN` lemmas and canonical 64B-row-stride
   padding preservation for `unpackOutputSurface` and `scatterTileOutput`.
2. `Vane.Proofs.E2E.Supported`: supported CoreIR op invariants, shape-matching, DCE/viewSimplify,
   and `fuseConvActBitExactCore` preservation.
3. `Vane.Proofs.E2E.ValidateBridge`: `validateCoreToAne` no-`neNorm` output bridge and
   `needsInputNeNorm` agreement.
4. `Vane.Proofs.E2E.SimHelpers` + `Vane.Proofs.E2E.Sim`: `lowerOnnxNodes_sim` and ONNX/CoreIR
   input/output surface simulation.
5. `e2e_core_to_chain_concurrent_sound` (for `.dag` single-HWX & `--partition` chains),
   `e2e_core_to_tiledWithViews_concurrent_sound` (for `.spatialTile` chains), and
   `unifiedChain_e2e_concurrent_sound`.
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

private theorem applyRewrites_fuseConvActBitExact_quant_sem
    (fuel : Nat) (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    WellFormed (applyRewrites fuel [ruleFuseConvActBitExact] g) ∧
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (applyRewrites fuel [ruleFuseConvActBitExact] g)
        (liftFp16Env env) = some qOuts := by
  induction fuel generalizing g with
  | zero => exact ⟨hwf, fun _ _ h => h⟩
  | succ k ih =>
    unfold applyRewrites applyFirstRule
    cases hApp : ruleFuseConvActBitExact.apply g with
    | none => exact ⟨hwf, fun _ _ h => h⟩
    | some g1 =>
      have hwf1 : WellFormed g1 := ruleFuseConvActBitExact_preservesWF g g1 hwf hApp
      have hStep : ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
          evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
          evalGraphOutputs coreFp16QuantSem g1 (liftFp16Env env) = some qOuts :=
        ruleFuseConvActBitExact_apply_some hApp fun _ hidx _ hjLt hjSz _ _ _ _ _
            _ _ _ _ _ _ _ _ hIOp hIIn hIOut hBitAct hna hJOp hJOut hTyEq hLegal hg1 => by
          rw [hg1]
          exact Vane.Proofs.convAct_rewriteInPlace_bitExact_quant_sem hwf hidx hjLt hjSz
            hIOp hIIn hIOut hna hBitAct hJOp (hTyEq ▸ hJOut) hLegal
      obtain ⟨hwf2, hSem2⟩ := ih g1 hwf1
      exact ⟨hwf2, fun env outs hout => hSem2 env outs (hStep env outs hout)⟩

private theorem fuseConvActBitExactCore_bitExact_coreFp16QuantSem
    (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (fuseConvActBitExactCore g).1 (liftFp16Env env) = some qOuts := by
  rw [fuseConvActBitExactCore_fst]
  obtain ⟨hwf1, hSem1⟩ := applyRewrites_fuseConvActBitExact_quant_sem (g.nodes.size + 1) g hwf
  exact fun env outs hout => evalGraph_dce coreFp16QuantSem _ hwf1 (liftFp16Env env) outs (hSem1 env outs hout)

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

/-- Single unbroken top-level End-to-End ONNX → HWX Soundness Theorem
    (proving `Vane.Spec.S_compileOnnxBytes_e2e_sound`). -/
theorem compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound := by
  intro rawOnnx opts chain hComp
  unfold compileOnnxBytes at hComp
  obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok hComp
  obtain ⟨model, hParse, h2⟩ := except_bind_ok h1
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h2
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hLowerUnf := hLowerOnnx
  unfold lowerOnnxToCore at hLowerUnf
  obtain ⟨⟨⟩, hOpsetOk, hL00⟩ := except_bind_ok hLowerUnf
  obtain ⟨initSpecs, hInitSpecs, hL0⟩ := except_bind_ok hL00
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := except_bind_ok hL0
  obtain ⟨hOutsNonEmpty, hL2⟩ := except_ite_throw_ok hL1
  obtain ⟨⟨nvF, mpF, coreNodes⟩, hNodesLower, hL3⟩ := except_bind_ok hL2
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
  let isConstVidG0 : ValueId → Prop := isConstVidOfNodes g0Def.nodes.toList
  have hG0Sup : SupportedCoreNodes isConstVidG0 g0Def.nodes.toList := by
    have hInSupInv : LowerSupInv [] resIn.1 resIn.2.1 :=
      registerOnnxInputs_lowerSupInv inSpecs.toList 0 [] []
        ⟨(fun _ hm => by cases hm), (fun _ _ _ _ h => by cases h),
         (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    have hInitSupInv : LowerSupInv resInit.2.2 resInit.1 resInit.2.1 :=
      registerOnnxInitializers_lowerSupInv initSpecs.toList resIn.1 resIn.2.1 [] hInSupInv
    simpa [g0Def, isConstVidG0] using lowerOnnxNodes_supported hInitSupInv hNodesLower
  have hG0Reshape4D : ReshapeInputsExact4D g0Def := by
    have hInShape : MapShapeMatchesGraph resIn.2.2 [] resIn.1 resIn.2.1 :=
      registerOnnxInputs_shapeMatches inSpecs.toList 0 [] []
        ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨hInitShape, hInitNoResh⟩ :=
      registerOnnxInitializers_shapeMatches initSpecs.toList resIn.2.2 resIn.1 resIn.2.1 []
        hInShape (fun _ h => by cases h)
    have hReshNodes :=
      lowerOnnxNodes_shapeMatches hInitShape
        ⟨fun nd hMem c hOp => absurd hOp ((hInitNoResh nd hMem).1 c),
         fun nd hMem c0 c1 h w hOp => absurd hOp ((hInitNoResh nd hMem).2 c0 c1 h w)⟩
        hNodesLower
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem c0 c1 h w hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hReshNodes.1 nd (by simpa [g0Def] using hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨_, hInInp, hInNd⟩ := hI inId hIns
      exact ⟨fun inp hM => hInInp inp (by simpa [g0Def] using hM),
        fun pnd hM => hInNd pnd (by simpa [g0Def] using hM)⟩
    · obtain ⟨_, hInInp, hInNd⟩ := hReshNodes.2 nd (by simpa [g0Def] using hMem) c0 c1 h w hOp inId hIns
      exact ⟨fun inp hM => hInInp inp (by simpa [g0Def] using hM),
        fun pnd hM => hInNd pnd (by simpa [g0Def] using hM)⟩
  generalize hg1Eq : (fuseConvActBitExactCore g0Def).1 = g1 at hLowerAne
  have hwf1 : WellFormed g1 := by rw [← hg1Eq]; exact wellFormed_fuseConvActBitExactCore g0Def hwf0
  obtain ⟨hG1Sup, hG1Sub, hG1Reshape4D, hG1In, hG1Out⟩ := by
    have h := fuseConvActBitExactCore_preserves_sup_sub g0Def hG0Sup hG0Reshape4D
    rwa [hg1Eq] at h
  have hDceSublist : ∀ nd ∈ (dce g1).nodes.toList, nd ∈ g1.nodes.toList := fun nd hMem =>
    dceNodes_sublist g1.nodes.toList g1.outputs.toList nd (by simpa [dce] using hMem)
  have hDceSup : SupportedCoreNodes isConstVidG0 (dce g1).nodes.toList := fun nd hMem =>
    hG1Sup nd (hDceSublist nd hMem)
  have hDceReshape4D : ReshapeInputsExact4D (dce g1) :=
    reshapeInputsExact4D_of_sublist hG1Reshape4D rfl hDceSublist
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) compileOnnxViewFuel
  have hG2EqDce : g2 = dce (dce g1) := viewSimplify_eq_dce_of_supported (dce g1) compileOnnxViewFuel hDceSup hDceReshape4D
  have hG2Sublist1 : ∀ nd ∈ g2.nodes.toList, nd ∈ g1.nodes.toList := by
    rw [hG2EqDce]
    exact fun nd hMem => hDceSublist nd (dceNodes_sublist (dce g1).nodes.toList (dce g1).outputs.toList nd (by simpa [dce] using hMem))
  have hG2SubSublist : ∀ nd ∈ g2.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Def.nodes.toList :=
    fun nd hMem hPeOp => hG1Sub nd (hG2Sublist1 nd hMem) hPeOp
  have hG2Sup : SupportedCoreNodes isConstVidG0 g2.nodes.toList := fun nd hMem => hG1Sup nd (hG2Sublist1 nd hMem)
  have hG2In : g2.inputs = g0Def.inputs := by rw [hG2EqDce]; exact hG1In
  have hG2Out : g2.outputs = g0Def.outputs := by rw [hG2EqDce]; exact hG1Out
  have hG2Reshape4D : ReshapeInputsExact4D g2 :=
    reshapeInputsExact4D_of_sublist hG1Reshape4D (hG2In.trans hG1In.symm) hG2Sublist1
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 _ aneProg hLowerAne
  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def, resIn]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []
  have hInSpecsLogExists : ∀ (i : Fin inSpecs.toList.length),
      ∃ d : TensorDims, logicalToDims? (inSpecs.toList[i]'i.isLt).shape = some d := by
    have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
    unfold extractMultiCoreDag? at hCoreExt
    split at hCoreExt
    · cases hCoreExt
    · rw [hG2In, hG0InList] at hCoreExt
      cases hExt : extractDagInputsLogical (inSpecs.toList.zipIdx.map fun p =>
          (0 + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) with
      | none => rw [hExt] at hCoreExt; cases hCoreExt
      | some p => exact extractDagInputsLogical_some_logical inSpecs.toList 0 hExt
  have hInSpecsLog : ∀ (i : Fin inSpecs.toList.length),
      logicalToDims? (inSpecs.toList[i]'i.isLt).shape = some (inSpecs.toList[i]'i.isLt).dims := by
    intro i
    obtain ⟨d, hD⟩ := hInSpecsLogExists i
    rcases hSp : inSpecs.toList[i]'i.isLt with ⟨_, sh, dims, hV⟩
    rw [hSp] at hD
    dsimp only at hD ⊢
    have hEq : d = dims := by
      have hV' := hV
      simp [hD] at hV'
      exact hV'
    exact hEq ▸ hD
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g2 _ aneProg hCore hLowerAne
  have hCoreNeedsEq : (multiCoreDagDesc g2 hCore).needsInputNeNorm =
      (multiDagAneDesc aneProg hDag).needsInputNeNorm :=
    lowerCoreToAne_needsInputNeNorm_eq g2 _ aneProg hCore hDag hLowerAne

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
        obtain ⟨⟨finalAne, cm⟩, _, hSealS⟩ := except_bind_ok h4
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

  intro inputs stepTraces hValid hNonNaN hNeNorm hSched
  rcases hValid with ⟨model', inSpecs', hParse', hInSpecs', hInSz, hSurfAt⟩
  rw [hParse] at hParse'; cases hParse'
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
  obtain ⟨envOnnx0, envCore0Q, hBuildEnv, hRel0, hEq0, hNN0, _, hCore0At⟩ :=
    registerOnnxInputs_rel inSpecs.toList inputs.toList 0 [] [] [] (fun _ => none)
      (by simpa using hInSz) hInSpecsLog hSurfsList hRelInit (fun _ hv => by cases hv)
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

  obtain ⟨hResInitNext, initNodes, envCore1Q, hInitRev, hNoSubInit, hEvalInitNodes, hRel1, hEq1, hNNInit⟩ :=
    registerOnnxInitializers_sim initSpecs.toList resIn.1 resIn.2.1 [] envOnnx0 envCore0Q hRel0 hEq0
  simp only [List.reverse_nil, List.nil_append] at hInitRev

  have hInitNodup : (initSpecs.toList.map (·.name)).Nodup := by
    unfold extractOnnxInitSpecs at hInitSpecs
    obtain ⟨specsList, hAux, hPure⟩ := except_bind_ok hInitSpecs
    cases hPure
    simpa using extractOnnxInitSpecsAux_nodup hAux

  obtain ⟨envOnnxFinal, envCoreFinal, newNodes, hNodesEq, hEvalOnnxNodes, hEvalCoreNodes, hRelFinal,
    hNNNodes, _, _, hVidPres, hSubPres, hRedPres, hPoolPres, hReshPres⟩ :=
    lowerOnnxNodes_sim initSpecs.toList model.graph.nodes.toList resInit.1 nvF resInit.2.1 mpF resInit.2.2 coreNodes
      (buildOnnxInitEnv initSpecs.toList envOnnx0) envCore1Q hNodesLower hRel1
      (buildOnnxInitEnv_initEnvMatch initSpecs.toList envOnnx0 hInitNodup)
  have hCoreNodesSplit : coreNodes = initNodes ++ newNodes := by
    rw [hNodesEq, hInitRev]

  have hOutsVidEq : ∀ v ∈ coreOutputs, OnnxCoreVidEq mpF envOnnxFinal envCoreFinal v := by
    by_cases hHasNe : aneProgHasNeNormOp aneProg = true
    · have hInNonNaN : InputsNonNaN inputs := hNonNaN (hNeReqNonNaN hHasNe)
      have hNNAll : AllNonNaNAndEq mpF envOnnxFinal envCoreFinal := by
        apply hNNNodes
        apply hNNInit
        apply hNN0
        refine ⟨(fun _ _ _ _ h => by cases h), fun i t hSt ch r col => ?_⟩
        apply surfaceOf_getElem_some_prop (fun u => isF16NaN u = false) _ t
        intro j u hju
        have hiArr : i.val < inSpecs.size := by simp
        have hInLt : i.val < inputs.size := hInSz.symm ▸ hiArr
        have hSArr : inputs[i.val]'hInLt = surfaceOf (inSpecs.toList[i]'i.isLt).dims t := by
          simpa [Array.getElem_toList] using hSt
        have hJLt : j.val < (inputs[i.val]'hInLt).size := by rw [hSArr]; exact j.isLt
        have hAt := hInNonNaN ⟨i.val, hInLt⟩ ⟨j.val, hJLt⟩ u
        apply hAt
        simpa [hSArr] using hju
      intro v _ nm sh isC hLu
      obtain ⟨tv, hO, hC, _⟩ := hNNAll nm v sh isC hLu
      exact ⟨tv, hO, hC⟩
    · have hNoNe : aneProgHasNeNormOp aneProg = false := Bool.eq_false_iff.mpr hHasNe
      have hOutP := validateCoreToAne_noNeNorm_outputs
        (P := OnnxCoreVidEq mpF envOnnxFinal envCoreFinal)
        hG2Sup hG2Reshape4D hG2SubSublist hLowerAne hNoNe
        (fun inp hInp => by
          rw [hG2In, hG0InList, List.mem_map] at hInp
          rcases hInp with ⟨p, hpMem, rfl⟩
          have hpLt : p.2 < inSpecs.toList.length := by
            have := List.mem_zipIdx hpMem
            omega
          have hLtInit : 0 + p.2 < resInit.1 := by
            rw [hResInitNext, hResInNext]; omega
          exact hVidPres (0 + p.2) hLtInit (hEq1 (0 + p.2) hLtInit))
        (fun nd hNdMem bop hBop hOpBin x z out outTy hInEq hOutEq hX hZ => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · rcases hNoSubInit nd hInInit with ⟨_, hC⟩; rw [hC] at hOpBin; cases hOpBin
          · exact hSubPres nd hInNew bop hBop hOpBin x z out outTy hInEq hOutEq hX hZ)
        (fun nd hNdMem hOpRed x out outTy hInEq hOutEq hX => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · rcases hNoSubInit nd hInInit with ⟨_, hC⟩; rw [hC] at hOpRed; cases hOpRed
          · exact hRedPres nd hInNew hOpRed x out outTy hInEq hOutEq hX)
        (fun nd hNdMem kind kh kw sh sw pad excl hOpPool x out outTy hInEq hOutEq hX => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · rcases hNoSubInit nd hInInit with ⟨_, hC⟩; rw [hC] at hOpPool; cases hOpPool
          · exact hPoolPres nd hInNew kind kh kw sh sw pad excl hOpPool x out outTy hInEq hOutEq hX)
        (fun nd hNdMem c hOpR x out outTy hInEq hOutEq hX => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · rcases hNoSubInit nd hInInit with ⟨_, hC⟩; rw [hC] at hOpR; cases hOpR
          · exact hReshPres nd hInNew c hOpR x out outTy hInEq hOutEq hX)
      intro v hv
      exact hOutP v (by rw [hG2Out]; exact hv)

  obtain ⟨ysCore, onnxOutSurfsList, hEvalCoreVals, hCollectOnnxOuts, hOutSurfsLen, hOutSurfsAt⟩ :=
    resolveOnnxOutputs_sim model.graph.outputs.toList coreOutputs nvF mpF envOnnxFinal envCoreFinal
      hOutsResolve hRelFinal hOutsVidEq

  have hEvalCoreG0 : evalCoreFp16Outputs g0Def env0 = some ysCore := by
    unfold evalCoreFp16Outputs evalGraphOutputs evalGraph
    rw [hEnv0Lift]
    have hInMatch : inputShapesMatch envCore0Q g0Def.inputs.toList = true := by
      rw [hG0InList]
      exact inputShapesMatch_of_specs inSpecs.toList envCore0Q 0 fun i => by
        obtain ⟨t, _, hCv⟩ := hCore0At i
        exact ⟨tensorToTensorValLogical (inSpecs.toList[i]'i.isLt).shape
          (inSpecs.toList[i]'i.isLt).dims (hInSpecsLog i) t, hCv, rfl⟩
    simp only [hInMatch, ↓reduceIte]
    have hEvalAll : evalNodes coreFp16QuantSem envCore0Q g0Def.nodes.toList = some envCoreFinal := by
      simp only [g0Def, hCoreNodesSplit, evalNodes_append, hEvalInitNodes, Option.bind_some, hEvalCoreNodes]
    simp only [g0Def, hEvalAll, hEvalCoreVals]
    exact unliftFp16Tensors_map_liftFp16Tensor ysCore

  have hEvalCoreG1 : evalCoreFp16Outputs g1 env0 = some ysCore := by
    unfold evalCoreFp16Outputs at hEvalCoreG0 ⊢
    cases hev0 : evalGraphOutputs coreFp16QuantSem g0Def (liftFp16Env env0) with
    | none => rw [hev0] at hEvalCoreG0; cases hEvalCoreG0
    | some qOuts =>
      simp only [hev0, Option.bind_some] at hEvalCoreG0
      rw [← hg1Eq, fuseConvActBitExactCore_bitExact_coreFp16QuantSem g0Def hwf0 env0 qOuts hev0]
      exact hEvalCoreG0

  have hEvalOnnxBytesOk : evalOnnxBytes rawOnnx opts inputs = .ok onnxOutSurfsList.toArray := by
    unfold evalOnnxBytes evalOnnxGraph
    simp only [bind, Except.bind, hParse, hOpsetOk, hInitSpecs, hInSpecs, hOutsNonEmpty, Bool.false_eq_true, ↓reduceIte,
      hBuildEnv, hEvalOnnxNodes, hCollectOnnxOuts, pure, Except.pure]

  have hCoreInSurfs : multiCoreInputSurfaces g2 hCore env0 = some inputs := by
    have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
    have hDescIn : (multiCoreDagDesc g2 hCore).inputs.toList =
        inSpecs.toList.zipIdx.map (fun p => ({ id := 0 + p.2, dims := p.1.dims } : DagAneInput)) ∧
        (multiCoreDagDesc g2 hCore).inputShapes.toList = inSpecs.toList.map (·.shape) := by
      unfold extractMultiCoreDag? at hCoreExt
      split at hCoreExt
      · cases hCoreExt
      · rw [hG2In, hG0InList, extractDagInputsLogical_of_specs inSpecs.toList 0 hInSpecsLog] at hCoreExt
        cases hSpecsList : inSpecs.toList with
        | nil => simp [hSpecsList] at hCoreExt
        | cons sp0 spRest =>
          simp only [hSpecsList, List.zipIdx_cons, List.map_cons] at hCoreExt
          cases hNds : extractCoreDagNodes true _ [] [] _ _ g2.nodes.toList with
          | none => rw [hNds] at hCoreExt; cases hCoreExt
          | some rNds =>
            rw [hNds] at hCoreExt; dsimp only at hCoreExt
            split at hCoreExt
            · cases hCoreExt
            · cases hOuts : resolveCoreOutputs _ _ _ _ _ g2.outputs.toList with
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
      (by simpa using hInSz) hInSpecsLog (fun i => by
        obtain ⟨t, hS, hCv⟩ := hCore0At i
        refine ⟨t, hS, ?_⟩
        simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor])
    rw [hListEq]
    simp

  rcases hSched with ⟨hTrSz, hStepTraces⟩
  rcases hBranch with ⟨vc, hKind, hVcProg⟩ | ⟨tiled, vt, hKind, hSealVt, hVtProg, hVtTiled⟩
  · -- Branch 1: `.dag vc`
    obtain ⟨hCore', stageSummaries, stageFps, hStageVer, hCoreChainRun⟩ :=
      e2e_core_to_chain_concurrent_sound g1 compileOnnxViewFuel _ aneProg vc hwf1 hLowerAne hVcProg
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    rw [hCoreEq] at hCoreChainRun
    have hEnvNonNaNCond : chainHasWStrip vc.part = true → EnvNonNaN env0 := fun hW =>
      hEnv0NonNaN (hNonNaN (by simp [unifiedChainRequiresNonNaNInputs, hKind, hW]))
    have hDagVc : MultiDagAneProgram vc.prog := hVcProg.symm ▸ hDag
    have hEnvNeNormCond :
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env0) := by
      intro hFlag
      have hChainNeed : chainNeedsInputNeNorm vc.part = true := by
        rcases Bool.or_eq_true _ _ |>.mp hFlag with hC | hCh
        · have hAneNeed : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true := hCoreNeedsEq ▸ hC
          have hVcNeed : (multiDagAneDesc vc.prog hDagVc).needsInputNeNorm = true := by
            have hEq : ∀ (p1 p2 : AneProgram) (hp : p1 = p2) (h1 : MultiDagAneProgram p1) (h2 : MultiDagAneProgram p2),
                (multiDagAneDesc p1 h1).needsInputNeNorm = (multiDagAneDesc p2 h2).needsInputNeNorm := by
              rintro _ _ rfl h1 h2; rw [Subsingleton.elim h1 h2]
            rw [hEq vc.prog aneProg hVcProg hDagVc hDag]; exact hAneNeed
          exact verifiedChain_needsInputNeNorm_implies_chainNeedsInputNeNorm vc hDagVc hVcNeed
        · exact hCh
      exact hEnv0NeNorm (hNeNorm (by simpa [unifiedChainRequiresNeNormInputs, hKind] using hChainNeed))
    obtain ⟨inSurfs, outSurfs, hInSurfsEq, hRunAll, hLenYs, hOutSz, hElems⟩ :=
      hCoreChainRun env0 ysCore hEnvNonNaNCond hEnvNeNormCond hEvalCoreG1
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
    obtain ⟨hDag2, hOutSzA, hDimsA, _, _⟩ := lowerCoreToAne_multi_sound g2 _ vc.prog hCore (hVcProg.symm ▸ hLowerAne)
    have hDagEq : hDag2 = hDagVc := Subsingleton.elim _ _
    rw [hDagEq] at hOutSzA hDimsA
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray :=
      outSurfs_eq_onnxOutSurfs g2 hCore (multiDagAneOuts vc.prog hDagVc) ysCore onnxOutSurfsList outSurfs
        hOutSz hOutSurfsLen hLenYs hOutSzA hPadSz hDimsA hPadAt hOutSurfsAt hElems
    refine ⟨outSurfs, ?_, hOutSurfsEq ▸ hEvalOnnxBytesOk⟩
    unfold runUnifiedChainConcurrentOnnx
    rw [hUcExt]
    simpa [runUnifiedChainConcurrent, hKind] using hRunChain
  · -- Branch 2: `.spatialTile vt`
    obtain ⟨hCore', hDag', hInSz', hOutSzA, hDimsA, tileFps, hProgFps, hTiledSem⟩ :=
      e2e_core_to_tiledWithViews_concurrent_sound g1 compileOnnxViewFuel _ aneProg tiled vt
        hwf1 hLowerAne hSealVt
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    have hDagEq : hDag' = hDag := Subsingleton.elim _ _
    rw [hDagEq] at hInSz' hOutSzA hDimsA hTiledSem
    rw [hCoreEq] at hOutSzA hDimsA hTiledSem
    have hStepEq : unifiedChainStepCount chain = vt.tiled.tiles.size := by
      simp [unifiedChainStepCount, hKind]
    have hTrSz' : stepTraces.size = vt.tiled.tiles.size := hTrSz.trans hStepEq
    let tileTraces : Fin vt.tiled.tiles.size → List MicroOp :=
      fun ti => stepTraces[ti.val]'(hTrSz'.symm ▸ ti.isLt)
    have hIdxAll : ∀ ti : Fin vt.tiled.tiles.size,
        (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size := by
      intro ti
      obtain ⟨_, _, _, _, _, _, _, _, _, hEachTile⟩ :=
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
    obtain ⟨fullInSurf, outSurfs, hOutSz, hLenYs, hInSing, hRunTiled, hElems⟩ :=
      hTiledSem env0 ysCore
        (fun hC => by
          have hAneNeed : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true := hCoreNeedsEq ▸ hC
          apply hEnv0NeNorm
          apply hNeNorm
          simp only [unifiedChainRequiresNeNormInputs, hKind, hVtProg, extractMultiDagAne_eq_some_desc hDag]
          exact hAneNeed)
        hTiledEnvNonNaN
        hEvalCoreG1 (fun ti => tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) hTileTr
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
      simp only [hKind, hInSz', hTrSz', ↓reduceDIte, hInputsEq]
      have hGet0 : (#[fullInSurf] : Array (Machine.Surface UInt16))[0]? = some fullInSurf := rfl
      rw [hGet0]
      unfold multiDagAneOuts at hRunTiled
      exact runTiledConcurrent_cast _ _ hVtTiled fullInSurf stepTraces hTrSz'
        (hVtTiled ▸ hTrSz') outSurfs hRunTiled
    obtain ⟨hPadSz, hPadAt⟩ :=
      runTiledConcurrent_canonicalPadding _ _ _ _ _ outSurfs hRunTiled
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray :=
      outSurfs_eq_onnxOutSurfs g2 hCore (multiDagAneDesc aneProg hDag).outputs ysCore onnxOutSurfsList outSurfs
        hOutSz hOutSurfsLen hLenYs hOutSzA hPadSz hDimsA hPadAt hOutSurfsAt hElems
    exact ⟨outSurfs, hRunUc, hOutSurfsEq ▸ hEvalOnnxBytesOk⟩

end Vane.Proofs.E2E
