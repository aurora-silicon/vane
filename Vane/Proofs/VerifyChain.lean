module

public import Vane.Spec.FrozenVerifyChain
import all Vane.VerifyChain
import all Vane.Backend.Partition
import all Vane.View
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreToHwx
public import Vane.Proofs.VerifyChain.Validate
public import Vane.Proofs.VerifyChain.DagNorm
public import Vane.Proofs.VerifyChain.DagSubEnv
public import Vane.Proofs.VerifyChain.DagExtract
public import Vane.Proofs.VerifyChain.StageBridge
import Vane.Proofs.VerifyChain.Surface
import Vane.Proofs.VerifyChain.StageInit
import Vane.Proofs.VerifyChain.StageInputs
import Vane.Proofs.VerifyChain.StageStep

public section

/-!
# Formal End-to-End Multi-Stage Concurrent Chain Soundness Proof

Proves against the frozen multi-stage concurrent execution semantics (`Vane.Spec.runChainConcurrent`)
and specifications in `Vane.Spec.FrozenVerifyChain`:

1. `verifyChain_e2e_concurrent_sound` & `verifyChain_e2e_concurrent_spec`: For any sealed
   `vc : VerifiedChain` and any `hProg : MultiDagAneProgram vc.prog`, executing `runChainConcurrent`
   over ANY complete per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints`
   produces bit-for-bit `multiDagAneSem vc.prog hProg xs` on every whole-graph output and every coordinate.
2. `compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound` and
   `compileVerifiedPartitionedAneProgram_e2e_concurrent_sound`: Direct corollaries for
   `compileVerifiedPartitionedAneProgramWithMaxTasks` and `compileVerifiedPartitionedAneProgram`.
3. `e2e_core_to_chain_concurrent_sound` & `e2e_core_to_chain_concurrent_spec`: Unbroken end-to-end
   CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → sealed multi-stage chain →
   `runChainConcurrent` soundness against `evalCoreFp16Outputs g0 env`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- End-to-End Multi-Stage Concurrent Chain Soundness:
    For any sealed `vc : VerifiedChain` and any `hProg : MultiDagAneProgram vc.prog`:
    1. Every stage `i` parses cleanly via `validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info`
       and has independently verified footprints `(stageSummaries i, stageFps i)`
       satisfying `verifyHwxTasksWithFootprints ... true = .ok (stageSummaries i, stageFps i)`
       and `ScratchDepDistFresh (stageFps i)`.
    2. For any whole-graph inputs `xs` (under the minimal non-NaN hypothesis when some stage is
       W-stripped and the minimal `neNorm` hypothesis when some graph-input-reading stage requires
       it), executing `runChainConcurrent` over ANY complete per-stage concurrent hardware traces
       permitted by `stageFps` deterministically yields `outSurfs` agreeing bit-for-bit with
       `multiDagAneSem vc.prog hProg xs` on every output and every coordinate. -/
theorem verifyChain_e2e_concurrent_sound
    (vc : VerifiedChain)
    (hProg : MultiDagAneProgram vc.prog) :
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs vc.prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN vc.prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm vc.prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces vc.prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts vc.prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts vc.prog hProg).size)
              (ch : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.w),
              elem (multiDagAneOuts vc.prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem vc.prog hProg xs goi ch r col) :=
  verifyChain_e2e_concurrent_sound_aux vc (multiDagAneDesc vc.prog hProg) (Option.some_get hProg).symm

/-- Frozen specification form of `verifyChain_e2e_concurrent_sound`. -/
theorem verifyChain_e2e_concurrent_spec : Vane.Spec.S_verifyChain_e2e_concurrent :=
  verifyChain_e2e_concurrent_sound

private def dagNormedAfterStep (normed : List ValueId) (nd : DagAneNode) : List ValueId :=
  match nd with
  | .reshape inId outId inD outD false =>
    if inD == outD then
      if normed.contains inId then outId :: normed else normed
    else
      outId :: normed
  | .transpose inId outId _ _ perm =>
    if perm == #[0, 1, 2, 3] then
      if normed.contains inId then outId :: normed else normed
    else
      outId :: normed
  | _ => nd.outId :: normed

private def dagNormedAfter (normed : List ValueId) (nodes : List DagAneNode) : List ValueId :=
  nodes.foldl dagNormedAfterStep normed

private theorem dagNormedAfterStep_sub (normed : List ValueId) (nd : DagAneNode) :
    ∀ v ∈ normed, v ∈ dagNormedAfterStep normed nd := by
  intro v hv
  unfold dagNormedAfterStep
  split
  · split
    · split
      · exact List.mem_cons_of_mem _ hv
      · exact hv
    · exact List.mem_cons_of_mem _ hv
  · split
    · split
      · exact List.mem_cons_of_mem _ hv
      · exact hv
    · exact List.mem_cons_of_mem _ hv
  · exact List.mem_cons_of_mem _ hv

private theorem dagNormedAfter_sub (normed : List ValueId) (nodes : List DagAneNode) :
    ∀ v ∈ normed, v ∈ dagNormedAfter normed nodes := by
  induction nodes generalizing normed with
  | nil => intro v hv; exact hv
  | cons nd rest ih => intro v hv; exact ih _ v (dagNormedAfterStep_sub normed nd v hv)

private theorem dagOutputsUncondNorm_step (m normed stOuts outIds : List ValueId)
    (stNodes rest : List DagAneNode)
    (hSub : ∀ v ∈ m, v ∈ normed)
    (hU : dagOutputsUncondNorm m stOuts stNodes = true) :
    dagNormFreeAux normed outIds (stNodes ++ rest) =
      dagNormFreeAux (dagNormedAfter normed stNodes) outIds rest ∧
    ∀ o ∈ stOuts, o ∈ dagNormedAfter normed stNodes := by
  induction stNodes generalizing m normed with
  | nil =>
    unfold dagOutputsUncondNorm at hU
    refine ⟨rfl, fun o ho => ?_⟩
    have hCm := List.all_eq_true.mp hU o ho
    exact hSub o (by simpa [List.contains_eq_mem] using hCm)
  | cons nd tl ih =>
    have hConsSub : ∀ (x : ValueId), ∀ v ∈ x :: m, v ∈ x :: normed := fun x v hv =>
      (List.mem_cons.mp hv).elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (hSub v h))
    have hInNorm : ∀ v, m.contains v = true → normed.contains v = true := fun v hv => by
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hv ⊢
      exact hSub v hv
    have hAllNorm : ∀ vs : List ValueId, vs.all (m.contains ·) = true → vs.all (normed.contains ·) = true :=
      fun vs hvs => List.all_eq_true.mpr fun v hv => hInNorm v (List.all_eq_true.mp hvs v hv)
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
      | false =>
        unfold dagOutputsUncondNorm at hU
        rw [List.cons_append, dagNormFreeAux]
        simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
        by_cases hEq : (inD == outD) = true
        · simp only [hEq, ↓reduceIte] at hU ⊢
          by_cases hCm : m.contains inId = true
          · have hCn := hInNorm inId hCm
            simp only [hCm, hCn, ↓reduceIte] at hU ⊢
            exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
          · have hCmF : m.contains inId = false := Bool.eq_false_iff.mpr hCm
            simp only [hCmF, Bool.false_eq_true, ↓reduceIte] at hU
            by_cases hCn : normed.contains inId = true
            · simp only [hCn, ↓reduceIte]
              exact ih m (outId :: normed) (fun v hv => List.mem_cons_of_mem _ (hSub v hv)) hU
            · have hCnF : normed.contains inId = false := Bool.eq_false_iff.mpr hCn
              simp only [hCnF, Bool.false_eq_true, ↓reduceIte]
              exact ih m normed hSub hU
        · have hEqF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hU ⊢
          simp only [hInNorm inId hU.1, Bool.true_and]
          exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | transpose inId outId inD outD perm =>
      unfold dagOutputsUncondNorm at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
      by_cases hEq : (perm == #[0, 1, 2, 3]) = true
      · simp only [hEq, ↓reduceIte] at hU ⊢
        by_cases hCm : m.contains inId = true
        · have hCn := hInNorm inId hCm
          simp only [hCm, hCn, ↓reduceIte] at hU ⊢
          exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
        · have hCmF : m.contains inId = false := Bool.eq_false_iff.mpr hCm
          simp only [hCmF, Bool.false_eq_true, ↓reduceIte] at hU
          by_cases hCn : normed.contains inId = true
          · simp only [hCn, ↓reduceIte]
            exact ih m (outId :: normed) (fun v hv => List.mem_cons_of_mem _ (hSub v hv)) hU
          · have hCnF : normed.contains inId = false := Bool.eq_false_iff.mpr hCn
            simp only [hCnF, Bool.false_eq_true, ↓reduceIte]
            exact ih m normed hSub hU
      · have hEqF : (perm == #[0, 1, 2, 3]) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hU ⊢
        simp only [hInNorm inId hU.1, Bool.true_and]
        exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | cSlice inId outId inD outD cStart =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInNorm inId hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | cConcat inIds outId inD outD =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllNorm inIds hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInNorm inId hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | hwConcat inIds outId inD outD ax =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllNorm inIds hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | matmulJoin inIds outId heads totalM n sliceMs =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih (_ :: m) (_ :: normed) (hConsSub _) hU

private theorem dagNodesValid_normed_step
    {sEnv sEnvF : List (ValueId × TensorDims)}
    {normed outIds : List ValueId} {stNodes rest : List DagAneNode}
    (hV : DagNodesValid sEnv stNodes sEnvF)
    (hCov : ∀ v d, lookupShape sEnv v = some d → v ∈ normed) :
    dagNormFreeAux normed outIds (stNodes ++ rest) =
      dagNormFreeAux (dagNormedAfter normed stNodes) outIds rest ∧
    ∀ v d, lookupShape sEnvF v = some d → v ∈ dagNormedAfter normed stNodes := by
  induction stNodes generalizing sEnv normed with
  | nil =>
    cases hV
    exact ⟨rfl, hCov⟩
  | cons nd tl ih =>
    rcases hV with ⟨hNdV, hRestV⟩
    have hCovCons : ∀ v d, lookupShape ((nd.outId, nd.outDims) :: sEnv) v = some d → v ∈ nd.outId :: normed := by
      intro v d hLu
      unfold lookupShape at hLu
      by_cases hEq : (nd.outId == v) = true
      · exact (beq_iff_eq.mp hEq) ▸ List.mem_cons_self
      · have hF : (nd.outId == v) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        exact List.mem_cons_of_mem _ (hCov v d hLu)
    have hZipAll : ∀ {inIds : List ValueId} {inDs : List TensorDims},
        inIds.length = inDs.length →
        (∀ p ∈ inIds.zip inDs, lookupShape sEnv p.1 = some p.2) →
        inIds.all (normed.contains ·) = true := by
      intro inIds inDs hLen hAll
      refine List.all_eq_true.mpr fun v hv => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hkD : k < inDs.length := hLen ▸ hk
      have hMemZip : (inIds[k]'hk, inDs[k]'hkD) ∈ inIds.zip inDs := by
        have hZipLt : k < (inIds.zip inDs).length := by simp only [List.length_zip]; omega
        have hGet : (inIds.zip inDs)[k]'hZipLt = (inIds[k]'hk, inDs[k]'hkD) := List.getElem_zip
        exact hGet ▸ List.getElem_mem hZipLt
      have hVIn := hCov _ _ (hAll _ hMemZip)
      simpa [List.contains_eq_mem] using hVIn
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih hRestV hCovCons
      | false =>
        have hInMem : normed.contains inId = true := by
          simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
        rw [List.cons_append, dagNormFreeAux]
        simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
        by_cases hEq : (inD == outD) = true
        · simp only [hEq, hInMem, ↓reduceIte]
          exact ih hRestV hCovCons
        · have hF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF, hInMem, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          exact ih hRestV hCovCons
    | transpose inId outId inD outD perm =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
      by_cases hEq : (perm == #[0, 1, 2, 3]) = true
      · simp only [hEq, hInMem, ↓reduceIte]
        exact ih hRestV hCovCons
      · have hF : (perm == #[0, 1, 2, 3]) = false := Bool.eq_false_iff.mpr hEq
        simp only [hF, hInMem, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        exact ih hRestV hCovCons
    | cSlice inId outId inD outD cStart =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInMem, Bool.true_and]
      exact ih hRestV hCovCons
    | cConcat inIds outId inDs outD =>
      have hAllMem : inIds.all (normed.contains ·) = true :=
        hZipAll hNdV.2.2.2.2.2.1 (fun p hp => (hNdV.2.2.2.2.2.2.1 p hp).1)
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllMem, Bool.true_and]
      exact ih hRestV hCovCons
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInMem, Bool.true_and]
      exact ih hRestV hCovCons
    | hwConcat inIds outId inDs outD ax =>
      have hAllMem : inIds.all (normed.contains ·) = true :=
        hZipAll hNdV.2.2.2.2.2.2.1 (fun p hp => (hNdV.2.2.2.2.2.2.2.1 p hp).1)
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllMem, Bool.true_and]
      exact ih hRestV hCovCons
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih hRestV hCovCons

private theorem list_drop_eq_extract_append_drop {α : Type} (a : Array α) {lo hi : Nat}
    (hLoHi : lo ≤ hi) (hHiLe : hi ≤ a.size) :
    a.toList.drop lo = (a.extract lo hi).toList ++ a.toList.drop hi := by
  have hExtLen : (a.extract lo hi).toList.length = hi - lo := by
    simp only [Array.length_toList, Array.size_extract]; omega
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_append, hExtLen, Array.length_toList]; omega
  · intro idx h1 h2
    simp only [List.getElem_drop, Array.getElem_toList]
    by_cases hlt : idx < hi - lo
    · rw [List.getElem_append_left (by omega)]
      simp only [Array.getElem_toList, Array.getElem_extract]
    · rw [List.getElem_append_right (by omega)]
      simp only [hExtLen, List.getElem_drop, Array.getElem_toList]
      congr 1; omega

private theorem dagNormedAfter_append (normed : List ValueId) (l1 l2 : List DagAneNode) :
    dagNormedAfter normed (l1 ++ l2) = dagNormedAfter (dagNormedAfter normed l1) l2 :=
  List.foldl_append

private theorem lookupShape_dagInputShapeEnv_mem (inps : List DagAneInput)
    {v : ValueId} {d : TensorDims} (h : lookupShape (dagInputShapeEnv inps) v = some d) :
    ∃ inp ∈ inps, inp.id = v := by
  induction inps with
  | nil => unfold dagInputShapeEnv lookupShape at h; cases h
  | cons hd tl ih =>
    unfold dagInputShapeEnv lookupShape at h
    by_cases hEq : (hd.id == v) = true
    · exact ⟨hd, List.mem_cons_self, beq_iff_eq.mp hEq⟩
    · have hF : (hd.id == v) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨inp, hMem, hId⟩ := ih h
      exact ⟨inp, List.mem_cons_of_mem _ hMem, hId⟩

/-- Any sealed `VerifiedChain` whose whole-graph pure DAG normalization check
    `dagNeedsInputNeNorm` is `true` also has `chainNeedsInputNeNorm vc.part = true`. -/
theorem verifiedChain_dagNeedsInputNeNorm_implies_chainNeedsInputNeNorm
    (vc : VerifiedChain) (hProg : MultiDagAneProgram vc.prog) :
    dagNeedsInputNeNorm (multiDagAneDesc vc.prog hProg).nodes.toList
      ((multiDagAneDesc vc.prog hProg).outputs.toList.map (·.id))
      (staticNormedIds (multiDagAneDesc vc.prog hProg).inputs.toList) = true →
    chainNeedsInputNeNorm vc.part = true := by
  intro hNeed
  cases hChain : chainNeedsInputNeNorm vc.part with
  | true => rfl
  | false =>
    exfalso
    let fullDesc := multiDagAneDesc vc.prog hProg
    let m0 := staticNormedIds fullDesc.inputs.toList
    have hFullExt : extractMultiDagAne? vc.prog = some fullDesc := (Option.some_get hProg).symm
    have hFacts := validatePartitionedChain_elim vc.valid hFullExt
    obtain ⟨_, fullDNodes, _, fullOuts, _, hFullNds, hFullOuts, _, hFullNdsArr, hFullOutsArr⟩ :=
      extractMultiDagAne_components hFullExt
    have hFullNdLen : fullDNodes.length = vc.prog.graph.nodes.toList.length :=
      (extractDagNodes_getElem hFullNds).1
    have hFullNodesSz : fullDesc.nodes.size = vc.prog.graph.nodes.size := by
      rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
    have hStageInd : ∀ (i : Nat), (hiLe : i ≤ vc.part.stages.size) →
        let cutIdx := if hLt : i < vc.part.stages.size then (vc.part.stages[i]'hLt).startIdx else fullDesc.nodes.size
        let pref := fullDesc.nodes.toList.take cutIdx
        let normed := dagNormedAfter m0 pref
        dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux normed (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop cutIdx) ∧
        ∀ (s : Nat) (hs : s < i) (hsP : s < vc.part.stages.size) (oi : Nat) (hoi : oi < (vc.part.stages[s]'hsP).outputs.size),
          ((vc.part.stages[s]'hsP).outputs[oi]'hoi).vid ∈ normed := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0Lt : 0 < vc.part.stages.size := by have := hFacts.stagesNonEmpty; omega
        have hCut0 : (if hLt : 0 < vc.part.stages.size then (vc.part.stages[0]'hLt).startIdx else fullDesc.nodes.size) = 0 := by
          simp only [h0Lt, ↓reduceDIte]; exact hFacts.startZero
        show dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCut0]
        exact ⟨by simp [dagNormedAfter], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hkSuccLe
        have hkLt : k < vc.part.stages.size := by omega
        obtain ⟨hFreeK, hOutK⟩ := ih (Nat.le_of_succ_le hkSuccLe)
        simp only [hkLt, ↓reduceDIte] at hFreeK hOutK
        let st := vc.part.stages[k]'hkLt
        have hStFacts := hFacts.stagesOk k hkLt
        obtain ⟨stDesc, physRtCount, hStExt, hStRtSz, hRtInOk, hConstSpec, hStNodesEq⟩ := hStFacts.stDesc
        have hCutNext : (if hLt : k + 1 < vc.part.stages.size then (vc.part.stages[k + 1]'hLt).startIdx else fullDesc.nodes.size) =
            st.endIdx := by
          by_cases hNext : k + 1 < vc.part.stages.size
          · simp only [hNext, ↓reduceDIte]; exact (hStFacts.contiguous hNext).symm
          · simp only [hNext, ↓reduceDIte]
            have hkLast : k = vc.part.stages.size - 1 := by omega
            have hEnd := hFacts.endFull
            have hStEq : st = vc.part.stages[vc.part.stages.size - 1]'(by omega) := by
              simp only [st, hkLast]
            rw [hStEq]
            exact hFullNodesSz.trans hEnd.symm
        show dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCutNext]
        have hTakeSplit : fullDesc.nodes.toList.take st.endIdx =
            fullDesc.nodes.toList.take st.startIdx ++ stDesc.nodes.toList := by
          rw [hStNodesEq]
          exact list_take_add_extract fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        have hNormedNext : dagNormedAfter m0 (fullDesc.nodes.toList.take st.endIdx) =
            dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          rw [hTakeSplit, dagNormedAfter_append]
        have hDropSplit : fullDesc.nodes.toList.drop st.startIdx =
            stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx := by
          rw [hStNodesEq]
          exact list_drop_eq_extract_append_drop fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        rw [hDropSplit] at hFreeK
        obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hkLt hFullExt hStFacts hStExt
        have hStStaticSubM0 : ∀ v ∈ staticNormedIds stDesc.inputs.toList, v ∈ m0 := by
          intro v hv
          simp only [m0, staticNormedIds, List.mem_map, List.mem_filter] at hv ⊢
          rcases hv with ⟨stInp, ⟨hMemIn, hSw⟩, rfl⟩
          have hIsSt : stInp.isStatic = true := by
            cases hsd : stInp.staticData? with
            | none => rw [hsd] at hSw; cases hSw
            | some _ => unfold DagAneInput.isStatic; rw [hsd]; rfl
          have hMemSt : stInp ∈ stDesc.staticInputs.toList := by
            change stInp ∈ (stDesc.inputs.filter (·.isStatic)).toList
            rw [Array.toList_filter, List.mem_filter]
            exact ⟨hMemIn, hIsSt⟩
          rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, hStaticSub, _⟩
          · have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
            have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
            rw [hNil] at hMemSt; cases hMemSt
          · obtain ⟨f, hfMem, hfId, _, hfData⟩ := hStaticSub stInp hMemSt
            have hfMemIn : f ∈ fullDesc.inputs.toList := by
              change f ∈ (fullDesc.inputs.filter (·.isStatic)).toList at hfMem
              rw [Array.toList_filter] at hfMem
              exact (List.mem_filter.mp hfMem).1
            exact ⟨f, ⟨hfMemIn, hfData ▸ hSw⟩, hfId⟩
        have hStepBoth :
            dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
              (fullDesc.outputs.toList.map (·.id))
              (stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx) =
            dagNormFreeAux (dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList)
              (fullDesc.outputs.toList.map (·.id))
              (fullDesc.nodes.toList.drop st.endIdx) ∧
            ∀ (oi : Nat) (hoi : oi < st.outputs.size),
              (st.outputs[oi]'hoi).vid ∈
                dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          have hStFalse := array_any_false_elim hChain hkLt
          simp only [Bool.and_eq_false_iff] at hStFalse
          rcases hStFalse with hNoG | hUncond
          · obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ :=
              extractMultiDagAne_components hStExt
            obtain ⟨hStRtLen, hStRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hStInps
            have hStRtListEq : stDesc.runtimeInputs.toList = stInps.filter (!·.isStatic) := by
              simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hStInpsArr, Array.toList_filter]
            have hStRtRawEq := runtimeGraphInputs_toList_eq st.slicedProgram
            have hRtInNorm : ∀ v ∈ stDesc.runtimeInputs.toList.map (·.id),
                v ∈ dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx) := by
              intro v hv
              rw [List.mem_map] at hv
              rcases hv with ⟨inp, hInpMem, rfl⟩
              obtain ⟨j, hjLt, hInpAt⟩ := List.getElem_of_mem hInpMem
              have hjRtDesc : j < stDesc.runtimeInputs.size := by simpa using hjLt
              have hjRtArr : j < (runtimeGraphInputs st.slicedProgram).size := hStRtSz ▸ hjRtDesc
              have hjRtRaw : j < (st.slicedProgram.graph.inputs.toList.filter
                  (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
                rw [← hStRtRawEq, Array.length_toList]; exact hjRtArr
              have hStRawAt : (st.slicedProgram.graph.inputs.toList.filter
                  (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1)))[j]'hjRtRaw =
                  (runtimeGraphInputs st.slicedProgram)[j]'hjRtArr := by
                have h1 := congrArg (fun l => l[j]?) hStRtRawEq.symm
                rw [List.getElem?_eq_getElem (by rw [← hStRtRawEq, Array.length_toList]; exact hjRtArr),
                  List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hjRtArr)] at h1
                exact Option.some.inj h1
              have hGetEq : stDesc.runtimeInputs.toList[j]'hjLt =
                  (stInps.filter (!·.isStatic))[j]'(by rw [hStRtLen]; exact hjRtRaw) := by
                have h1 := congrArg (fun l : List DagAneInput => l[j]?) hStRtListEq
                rw [List.getElem?_eq_getElem hjLt,
                  List.getElem?_eq_getElem (by rw [hStRtLen]; exact hjRtRaw)] at h1
                exact Option.some.inj h1
              have hVId : inp.id = ((runtimeGraphInputs st.slicedProgram)[j]'hjRtArr).1 := by
                rw [← hInpAt, hGetEq, (hStRtAt j hjRtRaw).1, hStRawAt]
              obtain ⟨leaf, hLeaf, hNoGraphLeaf⟩ := stage_valid_leaf_for_rt hStRtSz hRtInOk j hjRtDesc
              cases leaf with
              | graphInput _ => exact False.elim (hNoGraphLeaf hNoG)
              | stageOutput srcStage srcOut =>
                obtain ⟨hSrcLt, hSrcSz, hSrcOutLt, _, hVidEq, _⟩ := hLeaf
                rw [hVId, hVidEq]
                exact hOutK srcStage hSrcLt hSrcSz srcOut hSrcOutLt
            rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hUncondRtSt⟩
            · have hStValid := extractMultiDagAne_valid hStExt
              rcases hStValid with ⟨_, _, _, _, _, _, stEnvF, hStNodesV, hStOutProps⟩
              have hCov : ∀ v d, lookupShape (dagInputShapeEnv stDesc.inputs.toList) v = some d →
                  v ∈ dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx) := by
                intro v d hLu
                obtain ⟨inp, hInpMem, hInpId⟩ := lookupShape_dagInputShapeEnv_mem stDesc.inputs.toList hLu
                have hNotSt : inp.isStatic = false := by
                  cases hb : inp.isStatic with
                  | false => rfl
                  | true =>
                    have hMem : inp ∈ stDesc.staticInputs.toList := by
                      change inp ∈ (stDesc.inputs.filter (·.isStatic)).toList
                      rw [Array.toList_filter, List.mem_filter]
                      exact ⟨hInpMem, hb⟩
                    have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
                    have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
                    rw [hNil] at hMem; cases hMem
                have hMemRt : inp ∈ stDesc.runtimeInputs.toList := by
                  change inp ∈ (stDesc.inputs.filter (!·.isStatic)).toList
                  rw [Array.toList_filter, List.mem_filter]
                  exact ⟨hInpMem, by simp [hNotSt]⟩
                exact hRtInNorm v (List.mem_map.mpr ⟨inp, hMemRt, hInpId⟩)
              obtain ⟨hStepFree, hStepEnv⟩ := dagNodesValid_normed_step hStNodesV hCov
              refine ⟨hStepFree, fun oi hoi => ?_⟩
              have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
              have hOutIdEq := (hStOutDims oi hoiD).1
              have hOutShape := (hStOutProps (stDesc.outputs[oi]'hoiD) (Array.getElem_mem_toList hoiD)).2
              rw [← hOutIdEq]
              exact hStepEnv _ _ hOutShape
            · obtain ⟨hStepFree, hStepOuts⟩ :=
                dagOutputsUncondNorm_step
                  (stDesc.runtimeInputs.toList.map (·.id) ++ staticNormedIds stDesc.inputs.toList)
                  (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
                  (stDesc.outputs.toList.map (·.id)) (fullDesc.outputs.toList.map (·.id))
                  stDesc.nodes.toList (fullDesc.nodes.toList.drop st.endIdx)
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hRt | hSt
                    · exact hRtInNorm v hRt
                    · exact dagNormedAfter_sub _ _ _ (hStStaticSubM0 v hSt))
                  hUncondRtSt
              refine ⟨hStepFree, fun oi hoi => ?_⟩
              have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
              have hOutIdEq := (hStOutDims oi hoiD).1
              have hMemMap : (stDesc.outputs[oi]'hoiD).id ∈ stDesc.outputs.toList.map (·.id) :=
                List.mem_map.mpr ⟨stDesc.outputs[oi]'hoiD, Array.getElem_mem_toList hoiD, rfl⟩
              rw [← hOutIdEq]
              exact hStepOuts _ hMemMap
          · rw [hStExt] at hUncond; dsimp only at hUncond
            have hU1 := (Bool.or_eq_false_iff.mp hUncond).1
            have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
              cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                  (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
              | true => rfl
              | false => rw [hU] at hU1; cases hU1
            obtain ⟨hStepFree, hStepOuts⟩ :=
              dagOutputsUncondNorm_step (staticNormedIds stDesc.inputs.toList)
                (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
                (stDesc.outputs.toList.map (·.id)) (fullDesc.outputs.toList.map (·.id))
                stDesc.nodes.toList (fullDesc.nodes.toList.drop st.endIdx)
                (fun v hv => dagNormedAfter_sub _ _ _ (hStStaticSubM0 v hv)) hUncondT
            refine ⟨hStepFree, fun oi hoi => ?_⟩
            have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
            have hOutIdEq := (hStOutDims oi hoiD).1
            have hMemMap : (stDesc.outputs[oi]'hoiD).id ∈ stDesc.outputs.toList.map (·.id) :=
              List.mem_map.mpr ⟨stDesc.outputs[oi]'hoiD, Array.getElem_mem_toList hoiD, rfl⟩
            rw [← hOutIdEq]
            exact hStepOuts _ hMemMap
        rw [hNormedNext]
        refine ⟨hFreeK.trans hStepBoth.1, fun s hs hsP oi hoi => ?_⟩
        by_cases hsk : s < k
        · exact dagNormedAfter_sub _ _ _ (hOutK s hsk hsP oi hoi)
        · have hsEq : s = k := by omega
          subst hsEq
          exact hStepBoth.2 oi hoi
    obtain ⟨hFreeEnd, hOutEnd⟩ := hStageInd vc.part.stages.size (Nat.le_refl _)
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hFreeEnd hOutEnd
    have hDropNil : fullDesc.nodes.toList.drop fullDesc.nodes.size = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hDropNil] at hFreeEnd
    change dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
      (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter m0 (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) at hFreeEnd
    obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
    have hAllIn : (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter m0 (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) = true := by
      refine List.all_eq_true.mpr fun v hv => ?_
      simp only [List.contains_eq_mem, decide_eq_true_eq]
      rw [List.mem_map] at hv
      rcases hv with ⟨outD, hOutMem, rfl⟩
      obtain ⟨goi, hGoiLt, hOutAt⟩ := List.getElem_of_mem hOutMem
      have hGoiRaw : goi < vc.prog.graph.outputs.toList.length := by
        have hLenEq : fullDesc.outputs.toList.length = vc.prog.graph.outputs.toList.length := by
          simpa [hFullOutsArr] using hFullOutLen
        omega
      have hGoiRawArr : goi < vc.prog.graph.outputs.size := by simpa using hGoiRaw
      have hGoiPart : goi < vc.part.outputs.size := hFacts.outSizeEq.symm ▸ hGoiRawArr
      have hIdEq : outD.id = vc.prog.graph.outputs[goi]'hGoiRawArr := by
        have hGetEq : fullDesc.outputs.toList[goi]'hGoiLt = fullOuts[goi]'(hFullOutLen.symm ▸ hGoiRaw) := by
          simp [hFullOutsArr]
        rw [← hOutAt, hGetEq, hFullOutAt goi hGoiRaw]
        rfl
      obtain ⟨hSrcSz, hSrcOutLt, hVidEq⟩ := hFacts.chainOutsOk goi hGoiRawArr hGoiPart
      rw [hIdEq, ← hVidEq]
      exact hOutEnd _ hSrcSz hSrcSz _ hSrcOutLt
    rw [hAllIn] at hFreeEnd
    have hNeedFalse : dagNeedsInputNeNorm fullDesc.nodes.toList (fullDesc.outputs.toList.map (·.id)) m0 = false := by
      unfold dagNeedsInputNeNorm
      rw [hFreeEnd]; rfl
    exact absurd (hNeedFalse.symm.trans hNeed) (by decide)

/-- Direct corollary for `compileVerifiedPartitionedAneProgramWithMaxTasks`: any `vc` returned by
    `compileVerifiedPartitionedAneProgramWithMaxTasks prog mode stripMode allowW maxTasks? = .ok vc`
    executes bit-for-bit identically to `multiDagAneSem prog hProg xs` across all valid concurrent traces. -/
theorem compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound
    (prog : AneProgram) (mode : PartitionMode) (stripMode : StripMode) (allowW : Bool)
    (maxTasks? : Option Nat)
    (vc : VerifiedChain)
    (hComp : compileVerifiedPartitionedAneProgramWithMaxTasks prog mode stripMode allowW maxTasks? = .ok vc)
    (hProg : MultiDagAneProgram prog) :
    vc.prog = prog ∧
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts prog hProg).size)
              (ch : Fin (multiDagAneOuts prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts prog hProg)[goi].dims.w),
              elem (multiDagAneOuts prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem prog hProg xs goi ch r col) := by
  unfold compileVerifiedPartitionedAneProgramWithMaxTasks at hComp
  refine eb_ok hComp fun part _ hSeal => ?_
  unfold verifyAndSealChain at hSeal
  split at hSeal
  · cases hSeal
    exact ⟨rfl, verifyChain_e2e_concurrent_sound ⟨prog, part, _⟩ hProg⟩
  · cases hSeal

/-- Direct corollary for `compileVerifiedPartitionedAneProgram`: any `vc` returned by
    `compileVerifiedPartitionedAneProgram prog mode stripMode allowW = .ok vc` executes
    bit-for-bit identically to `multiDagAneSem prog hProg xs` across all valid concurrent traces. -/
theorem compileVerifiedPartitionedAneProgram_e2e_concurrent_sound
    (prog : AneProgram) (mode : PartitionMode) (stripMode : StripMode) (allowW : Bool)
    (vc : VerifiedChain)
    (hComp : compileVerifiedPartitionedAneProgram prog mode stripMode allowW = .ok vc)
    (hProg : MultiDagAneProgram prog) :
    vc.prog = prog ∧
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts prog hProg).size)
              (ch : Fin (multiDagAneOuts prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts prog hProg)[goi].dims.w),
              elem (multiDagAneOuts prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem prog hProg xs goi ch r col) :=
  compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound
    prog mode stripMode allowW none vc hComp hProg

private theorem e2e_core_to_chain_concurrent_sound_aux
    (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (vc : VerifiedChain)
    (hLower : lowerCoreToAne g opts = .ok vc.prog) :
    ∃ (hCore : MultiCoreDagGraph g)
      (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (chainHasWStrip vc.part = true → EnvNonNaN env) →
        ((dagNeedsInputNeNorm (multiCoreDagDesc g hCore).nodes.toList
            ((multiCoreDagDesc g hCore).outputs.toList.map (·.id))
            (staticNormedIds (multiCoreDagDesc g hCore).staticInputs.toList) ||
          chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16))
          (outSurfs : Array (Machine.Surface UInt16)),
          multiCoreInputSurfaces g hCore env = some inSurfs ∧
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part inSurfs stageTraces = .ok outSurfs) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size)
            (hOutSz : outSurfs.size = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  have hCore := lowerCoreToAne_strict_multiCoreDag g opts vc.prog hLower
  obtain ⟨hDag, hOutSzA, hDims, _, hLow⟩ := lowerCoreToAne_multi_sound_dagNorm g opts vc.prog hCore hLower
  obtain ⟨stageSummaries, stageFps, hStageVer, hChainRun⟩ := verifyChain_e2e_concurrent_sound vc hDag
  refine ⟨hCore, stageSummaries, stageFps, hStageVer, fun env ysCore hNonNaN hNeNorm hEval => ?_⟩
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hNeNormXs, hOutAll⟩ :=
    hLow env ysCore (fun hC => hNeNorm (by simp [hC])) hEval
  obtain ⟨outSurfs, hRun, hOutSz, hElems⟩ :=
    hChainRun xs (fun hW => hNonNaNxs (hNonNaN hW)) (fun hN => hNeNormXs (hNeNorm (by simp [hN])))
  refine ⟨multiDagAneInputSurfaces vc.prog hDag xs, outSurfs, hSurfs, hRun, hLen,
    hOutSz.trans hOutSzA, fun oi => ?_⟩
  obtain ⟨hsh, hCoreElem⟩ := hOutAll oi
  refine ⟨hsh, fun ch r col => ?_⟩
  let oiA : Fin (multiDagAneOuts vc.prog hDag).size := ⟨oi.val, hOutSzA.symm ▸ oi.isLt⟩
  have hDimOi : (multiDagAneOuts vc.prog hDag)[oiA].dims = (multiCoreDagOuts g hCore)[oi].dims := hDims oi
  have h1 := hElems oiA ⟨ch.val, hDimOi.symm ▸ ch.isLt⟩ ⟨r.val, hDimOi.symm ▸ r.isLt⟩ ⟨col.val, hDimOi.symm ▸ col.isLt⟩
  rw [← elem_cast_vc hDimOi.symm _ ch r col]
  exact h1.trans (congrArg some (hCoreElem ch r col))

/-- Unbroken End-to-End CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` →
    Sealed Multi-Stage Chain → `runChainConcurrent` Soundness:
    For ANY `WellFormed g0`, letting `g2 := viewSimplify (dce g0) fuel` lowered via
    `lowerCoreToAne g2 opts = .ok prog` and sealed into ANY verified multi-stage chain
    `vc : VerifiedChain` (`vc.prog = prog`), running `runChainConcurrent` on ANY complete
    per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints` produces
    exact bit-for-bit `evalCoreFp16Outputs g0 env` on every output tensor and every coordinate. -/
theorem e2e_core_to_chain_concurrent_sound
    (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (prog : AneProgram) (vc : VerifiedChain)
    (hwf0 : WellFormed g0) :
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok prog →
    vc.prog = prog →
    ∃ (hCore : MultiCoreDagGraph g2)
      (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (chainHasWStrip vc.part = true → EnvNonNaN env) →
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16))
          (outSurfs : Array (Machine.Surface UInt16)),
          multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part inSurfs stageTraces = .ok outSurfs) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
            (hOutSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  intro g2 hLower hVcProg
  obtain ⟨hCore, stageSummaries, stageFps, hStageVer, hRun⟩ :=
    e2e_core_to_chain_concurrent_sound_aux g2 opts vc (hVcProg.symm ▸ hLower)
  refine ⟨hCore, stageSummaries, stageFps, hStageVer, fun env ysCore hNonNaN hNeNorm hEval0 => ?_⟩
  have hEval2 : evalCoreFp16Outputs g2 env = some ysCore :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
      (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hEval0)
  have hNeNorm' :
      (dagNeedsInputNeNorm (multiCoreDagDesc g2 hCore).nodes.toList
        ((multiCoreDagDesc g2 hCore).outputs.toList.map (·.id))
        (staticNormedIds (multiCoreDagDesc g2 hCore).staticInputs.toList) ||
        chainNeedsInputNeNorm vc.part) = true → EnvNeNorm env := by
    intro hFlag
    apply hNeNorm
    rcases Bool.or_eq_true _ _ |>.mp hFlag with hD | hC
    · simp [MultiCoreDagDesc.needsInputNeNorm, hD]
    · simp [hC]
  exact hRun env ysCore hNonNaN hNeNorm' hEval2

/-- Frozen specification form of `e2e_core_to_chain_concurrent_sound`. -/
theorem e2e_core_to_chain_concurrent_spec : Vane.Spec.S_e2e_core_to_chain_concurrent :=
  e2e_core_to_chain_concurrent_sound


end Vane.Proofs
