module

import all Vane.VerifyChain
public import Vane.Proofs.VerifyChain.Validate
public import Vane.Proofs.VerifyChain.DagNorm
public import Vane.Spec.MachineMicroOp
import Vane.Proofs.VerifyChain.DagSubEnv
import Vane.Proofs.VerifyChain.StageBridge
import Vane.Proofs.BackendDag.InitState
import Vane.Proofs.BackendDag.PackedInput

public section

/-!
# Stage Concurrent Specification and Initial Environment Lemmas (`Vane.Proofs.VerifyChain.StageInit`)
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

/-- Concurrent soundness contract for a single compiled stage. -/
@[expose]
def StageConcurrentSpec
    (st : CompiledStage) (stDesc : MultiDagAneDesc)
    (hStExt : extractMultiDagAne? st.slicedProgram = some stDesc)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint) : Prop :=
  validateHwx st.compiled.hwx = .ok st.compiled.info ∧
  verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (summary, fps) ∧
  ScratchDepDistFresh fps ∧
  ∀ (xsI : stDesc.Inputs),
    (st.aneProgram.stripAxis = 3 →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
        (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
        isF16NaN (xsI ii ch r col) = false) →
    (stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
        (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col) →
    ∃ (yHwx : Machine.Surface UInt16),
      Machine.runProgram st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xsI) = .ok #[yHwx] ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent st.compiled.hwx st.compiled.info
          (stDesc.hwxInputSurfaces xsI) tr = .ok #[yHwx]) ∧
      ∀ (oi : Fin stDesc.outputs.size)
        (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
        (col : Fin stDesc.outputs[oi].dims.w),
        elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
          some (stDesc.eval (extractMultiDagAne_valid hStExt) xsI oi ch r col)

theorem verifyChain_graphInput_lookup
    {fullDesc : MultiDagAneDesc} {xs : fullDesc.Inputs}
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    {sEnvMid : List (ValueId × TensorDims)} {vEnvMid : DagEnv} {prefixNds : List DagAneNode}
    (hPrefV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList) prefixNds sEnvMid)
    (hPrefEv : evalDagNodes (initMultiDagEnv fullDesc xs) prefixNds = some vEnvMid)
    (gi : Fin fullDesc.inputs.size) :
    lookupDagVal vEnvMid fullDesc.inputs[gi].id =
      some ⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ := by
  have hLu0 : lookupDagVal (initMultiDagEnv fullDesc xs) fullDesc.inputs[gi].id =
      some ⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ := by
    have hMem : (fullDesc.inputs[gi].id, (⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ : DagVal)) ∈
        initMultiDagEnv fullDesc xs := by
      unfold initMultiDagEnv
      exact List.mem_ofFn.mpr ⟨gi, rfl⟩
    have hNd : ((initMultiDagEnv fullDesc xs).map Prod.fst).Nodup := by
      have hEq : (initMultiDagEnv fullDesc xs).map Prod.fst = fullDesc.inputs.toList.map (·.id) := by
        unfold initMultiDagEnv
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp
      rw [hEq]; exact hFullInNd
    exact lookupDagVal_of_mem_nodup hNd hMem
  have hSh0 : lookupShape (dagInputShapeEnv fullDesc.inputs.toList) fullDesc.inputs[gi].id =
      some fullDesc.inputs[gi].dims := by
    have hDom := initMultiDagEnv_dom fullDesc xs fullDesc.inputs[gi].id
    rw [hLu0] at hDom
    cases hS : lookupShape (dagInputShapeEnv fullDesc.inputs.toList) fullDesc.inputs[gi].id with
    | none => rw [hS] at hDom; cases hDom
    | some d =>
      obtain ⟨t, ht⟩ := initMultiDagEnv_shapesMatch fullDesc xs _ _ hS
      rw [hLu0, Option.some.injEq, Sigma.mk.injEq] at ht
      rcases ht with ⟨rfl, _⟩; rfl
  rw [evalDagNodes_preserves_lookup_vc hPrefV hPrefEv hSh0]
  exact hLu0

private theorem initMultiDagEnv_lookup_at_vc {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup) (i : Fin desc.inputs.size) :
    lookupDagVal (initMultiDagEnv desc xs) desc.inputs[i].id =
      some ⟨desc.inputs[i].dims, dagInputTensor desc.inputs xs i⟩ :=
  verifyChain_graphInput_lookup hInNd (prefixNds := []) (by constructor) rfl i

private theorem wordsToTensor_neNorm_of_staticWordsNeNorm {d : TensorDims} {ws : Array UInt16}
    (hNorm : staticWordsNeNorm (some ws) = true) :
    TensorAllP (fun u => neNorm u = u) d (wordsToTensor d ws) := by
  intro ch r col
  unfold wordsToTensor Array.getD
  split
  · rename_i hLt
    simp only [staticWordsNeNorm, Array.all_eq_true, beq_iff_eq] at hNorm
    exact hNorm _ hLt
  · rfl

theorem initMultiDagEnv_staticNormed_setAllP {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup) :
    EnvSetAllP (fun u => neNorm u = u) (staticNormedIds desc.inputs.toList) (initMultiDagEnv desc xs) := by
  intro v hv d t hl
  simp only [staticNormedIds, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter] at hv
  rcases hv with ⟨inp, ⟨hMem, hSw⟩, rfl⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hMem
  have hkArr : k < desc.inputs.size := by simpa using hk
  have hLu := initMultiDagEnv_lookup_at_vc (xs := xs) hInNd ⟨k, hkArr⟩
  change lookupDagVal (initMultiDagEnv desc xs) (desc.inputs.toList[k]'hk).id = _ at hLu
  rw [hLu, Option.some.injEq, Sigma.mk.injEq] at hl
  rcases hl with ⟨rfl, htEq⟩
  have htEq' := eq_of_heq htEq; subst htEq'
  cases hsd : (desc.inputs[k]'hkArr).staticData? with
  | none => simp only [Array.getElem_toList, hsd, staticWordsNeNorm] at hSw; cases hSw
  | some ws =>
    have hDagW : dagInputTensor desc.inputs xs ⟨k, hkArr⟩ = wordsToTensor (desc.inputs[k]'hkArr).dims ws := by
      unfold dagInputTensor
      split
      · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hsd] at hWs'; cases hWs'; rfl
      · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hsd] at hNone; cases hNone
    rw [hDagW]
    exact wordsToTensor_neNorm_of_staticWordsNeNorm (by simpa only [Array.getElem_toList, hsd] using hSw)

theorem initMultiDagEnv_rt_and_staticNormed_setAllP {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hRbs : runtimeBeforeStatic desc.inputs.toList = true)
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup)
    (hRt : ∀ i : Fin desc.runtimeInputs.size, TensorAllP (fun u => neNorm u = u) desc.runtimeInputs[i].dims (xs i)) :
    EnvSetAllP (fun u => neNorm u = u)
      (desc.runtimeInputs.toList.map (·.id) ++ staticNormedIds desc.inputs.toList)
      (initMultiDagEnv desc xs) := by
  intro v hv d t hl
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hv
  rcases hv with hRtM | hStM
  · rw [List.mem_map] at hRtM
    rcases hRtM with ⟨inp, hMem, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hMem
    have hkArr : k < desc.runtimeInputs.size := by simpa using hk
    obtain ⟨hgiIn, hEq, hDagEq⟩ := dagInputTensor_at_runtime hRbs xs ⟨k, hkArr⟩
    have hLu := initMultiDagEnv_lookup_at_vc (xs := xs) hInNd ⟨k, hgiIn⟩
    have hIdEq : (desc.inputs[k]'hgiIn).id = (desc.runtimeInputs.toList[k]'hk).id :=
      congrArg DagAneInput.id hEq.symm
    simp only [Fin.getElem_fin] at hLu
    rw [hIdEq, hDagEq] at hLu
    rw [hLu, Option.some.injEq, Sigma.mk.injEq] at hl
    rcases hl with ⟨rfl, htEq⟩
    have htEq' := eq_of_heq htEq; subst htEq'
    have hCastP : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t1 : Tensor UInt16 d1),
        TensorAllP (fun u => neNorm u = u) d1 t1 → TensorAllP (fun u => neNorm u = u) d2 (hd ▸ t1) :=
      fun hd _ ht => by cases hd; exact ht
    exact hCastP (congrArg DagAneInput.dims hEq) (xs ⟨k, hkArr⟩) (hRt ⟨k, hkArr⟩)
  · exact initMultiDagEnv_staticNormed_setAllP hInNd v (by simpa [List.contains_eq_mem] using hStM) d t hl

theorem initMultiDagEnv_dom_staticNormed {desc : MultiDagAneDesc}
    (v : ValueId) (hv : (staticNormedIds desc.inputs.toList).contains v = true) :
    (lookupShape (dagInputShapeEnv desc.inputs.toList) v).isSome = true := by
  simp only [staticNormedIds, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter] at hv
  rcases hv with ⟨inp, ⟨hMem, _⟩, rfl⟩
  have hGo : ∀ l : List DagAneInput, inp ∈ l → (lookupShape (dagInputShapeEnv l) inp.id).isSome = true := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      unfold dagInputShapeEnv lookupShape
      by_cases hEq : hd.id == inp.id
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hl with rfl | hl'
        · simp at hEq
        · exact ih hl'
  exact hGo desc.inputs.toList hMem

theorem initMultiDagEnv_dom_rt_and_staticNormed {desc : MultiDagAneDesc}
    (v : ValueId)
    (hv : (desc.runtimeInputs.toList.map (·.id) ++ staticNormedIds desc.inputs.toList).contains v = true) :
    (lookupShape (dagInputShapeEnv desc.inputs.toList) v).isSome = true := by
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hv
  rcases hv with hRtM | hStM
  · rw [List.mem_map] at hRtM
    rcases hRtM with ⟨inp, hMem, rfl⟩
    have hMemIn : inp ∈ desc.inputs.toList := by
      change inp ∈ (desc.inputs.filter (!·.isStatic)).toList at hMem
      rw [Array.toList_filter] at hMem
      exact (List.mem_filter.mp hMem).1
    have hGo : ∀ l : List DagAneInput, inp ∈ l → (lookupShape (dagInputShapeEnv l) inp.id).isSome = true := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons hd tl ih =>
        unfold dagInputShapeEnv lookupShape
        by_cases hEq : hd.id == inp.id
        · simp [hEq]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp at hEq
          · exact ih hl'
    exact hGo desc.inputs.toList hMemIn
  · exact initMultiDagEnv_dom_staticNormed v (by simpa [List.contains_eq_mem] using hStM)

theorem array_getElem_congr_vc {α : Type} {a b : Array α} (h : a = b) {i : Nat}
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  cases h; rfl

theorem elemAt_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (byteOff : Nat)
    (y : Machine.Surface UInt16) (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    elemAt d1 byteOff y ch r col =
      elemAt d2 byteOff y ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by
  cases h; rfl

theorem sigma_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d1, t⟩ : DagVal) = ⟨d2, h ▸ t⟩ := by
  cases h; rfl

theorem tensorAllP_cast_vc {P : UInt16 → Prop} {d1 d2 : TensorDims} (h : d1 = d2)
    {t : Tensor UInt16 d1} (ht : TensorAllP P d1 t) : TensorAllP P d2 (h ▸ t) := by
  cases h; exact ht

theorem surfaceOf_heq_vc {d1 d2 : TensorDims} (hD : d1 = d2)
    {t1 : Tensor UInt16 d1} {t2 : Tensor UInt16 d2} (hT : t1 ≍ t2) :
    surfaceOf d1 t1 = surfaceOf d2 t2 := by
  cases hD; rw [eq_of_heq hT]

theorem runtimeBeforeStatic_lt_of_not_static
    {inps : List DagAneInput} (hRbs : runtimeBeforeStatic inps = true)
    {k : Nat} (hk : k < inps.length) (hNotSt : (inps[k]'hk).isStatic = false) :
    k < (inps.filter (!·.isStatic)).length := by
  have hAllSt : ∀ l : List DagAneInput, runtimeBeforeStaticAux true l = true →
      ∀ m (hm : m < l.length), (l[m]'hm).isStatic = true := by
    intro l hl
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        intro m hm
        cases m with
        | zero => exact hx
        | succ m' => exact ih hl m' (Nat.lt_of_succ_lt_succ hm)
      | false => simp only [hx, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
  have hGo : ∀ l : List DagAneInput, runtimeBeforeStaticAux false l = true →
      ∀ m (hm : m < l.length), (l[m]'hm).isStatic = false → m < (l.filter (!·.isStatic)).length := by
    intro l hl
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        intro m hm hF
        cases m with
        | zero => simp [hx] at hF
        | succ m' =>
          have hT := hAllSt xs hl m' (Nat.lt_of_succ_lt_succ hm)
          simp [hT] at hF
      | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at hl
        simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, List.length_cons]
        intro m hm hF
        cases m with
        | zero => exact Nat.zero_lt_succ _
        | succ m' => exact Nat.succ_lt_succ (ih hl m' (Nat.lt_of_succ_lt_succ hm) hF)
  exact hGo inps hRbs k hk hNotSt

theorem stage_valid_leaf_for_rt
    {prog : AneProgram} {part : PartitionedProgram}
    {i : Nat} {hiLt : i < part.stages.size}
    {stDesc : MultiDagAneDesc} {physRtCount : Nat}
    (hStRtSz : stDesc.runtimeInputs.size = (runtimeGraphInputs (part.stages[i]'hiLt).slicedProgram).size)
    (hRtInOk : StageRtInputRefsOk prog part i hiLt stDesc physRtCount)
    (j : Nat) (hj : j < stDesc.runtimeInputs.size) :
    let st := part.stages[i]'hiLt
    ∃ leaf : StageInputLeafRef,
      ValidLeafRef (runtimeGraphInputs prog) part i
        ((runtimeGraphInputs st.slicedProgram)[j]'(hStRtSz ▸ hj)) leaf ∧
      (stageHasGraphInput st = false →
        match leaf with
        | .graphInput _ => False
        | .stageOutput _ _ => True) := by
  dsimp only
  let st := part.stages[i]'hiLt
  have hjSIn : j < (runtimeGraphInputs st.slicedProgram).size := hStRtSz ▸ hj
  rcases hRtInOk with ⟨_, _, hUnpOk⟩ | ⟨_, _, hDedOk, hPackRef, slots, hRefPack, _, _, _, hSlotsOk⟩
  · obtain ⟨hjRef, hRefP⟩ := validateStageInputRefsAux_elim hUnpOk j hjSIn
    cases hRef : st.inputRefs[j]'hjRef with
    | graphInput gi =>
      rw [hRef] at hRefP
      refine ⟨.graphInput gi, hRefP, fun hNoG => ?_⟩
      have hHas : stageHasGraphInput st = true := by
        unfold stageHasGraphInput
        exact array_any_true_of_elem hjRef (by rw [hRef])
      rw [hHas] at hNoG; cases hNoG
    | stageOutput srcStage srcOut =>
      rw [hRef] at hRefP
      exact ⟨.stageOutput srcStage srcOut, hRefP, fun _ => trivial⟩
    | staticConst _ _ => rw [hRef] at hRefP; exact False.elim hRefP
    | packed _ _ => rw [hRef] at hRefP; exact False.elim hRefP
  · have hjList : j < (stDesc.inputs.toList.filter (!·.isStatic)).length := by
      have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
        rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
      omega
    rcases packRuntimeInputPlan_covers_vc stDesc.inputs.toList stDesc.nodes.toList j hjList with hMemDed | ⟨sl, hSlMem, hSlRt⟩
    · obtain ⟨m, hm, hAt⟩ := List.getElem_of_mem hMemDed
      obtain ⟨hRtM, hRefM, hRefP⟩ := validateDedicatedInputRefsAux_elim hDedOk m hm
      have hAt' : (packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).dedicatedRtIdxs[m]'hm = j := hAt
      cases hRef : st.inputRefs[0 + m]'hRefM with
      | graphInput gi =>
        rw [hRef] at hRefP
        have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
            ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (.graphInput gi) := by
          simpa only [hAt'] using hRefP
        refine ⟨.graphInput gi, hValid, fun hNoG => ?_⟩
        have hHas : stageHasGraphInput st = true := by
          unfold stageHasGraphInput
          exact array_any_true_of_elem hRefM (by rw [hRef])
        rw [hHas] at hNoG; cases hNoG
      | stageOutput srcStage srcOut =>
        rw [hRef] at hRefP
        have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
            ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (.stageOutput srcStage srcOut) := by
          simpa only [hAt'] using hRefP
        exact ⟨.stageOutput srcStage srcOut, hValid, fun _ => trivial⟩
      | staticConst _ _ => rw [hRef] at hRefP; exact False.elim hRefP
      | packed _ _ => rw [hRef] at hRefP; exact False.elim hRefP
    · obtain ⟨m, hm, hSlAt⟩ := List.getElem_of_mem hSlMem
      obtain ⟨hSlotM, hRtM, _, _, hValidLeaf⟩ := (validatePackedInputSlotsAux_elim hSlotsOk).2 m hm
      have hRtEq : ((packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).packedSlots[m]'hm).rtIdx = j := by
        rw [hSlAt, hSlRt]
      have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
          ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (slots[0 + m]'hSlotM).src := by
        simpa only [hRtEq] using hValidLeaf
      refine ⟨(slots[0 + m]'hSlotM).src, hValid, fun hNoG => ?_⟩
      cases hSrc : (slots[0 + m]'hSlotM).src with
      | graphInput gi =>
        have hHas : stageHasGraphInput st = true := by
          unfold stageHasGraphInput
          refine array_any_true_of_elem hPackRef ?_
          rw [hRefPack]; dsimp only
          exact array_any_true_of_elem hSlotM (by rw [hSrc])
        rw [hHas] at hNoG; cases hNoG
      | stageOutput _ _ => trivial

end Vane.Proofs
