module

import all Vane.VerifyChain
public import Vane.Proofs.VerifyChain.StageInit
public import Vane.Proofs.VerifyChain.StageInputs
import Vane.Proofs.VerifyChain.DagExtract
import Vane.Proofs.VerifyChain.Surface
import Vane.Proofs.BackendDag.DagCont
import Vane.Proofs.BackendDag.PackedInput

public section

/-!
# Stage Step, Collect Outputs, and Concurrent Soundness Auxiliary (`Vane.Proofs.VerifyChain.StageStep`)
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

theorem verifyChain_stage_step
    (ctx : ChainCtx)
    (i : Nat) (hiLt : i < ctx.part.stages.size)
    {stDesc : MultiDagAneDesc}
    (hStExt : extractMultiDagAne? (ctx.part.stages[i]'hiLt).slicedProgram = some stDesc)
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hStSpec : StageConcurrentSpec (ctx.part.stages[i]'hiLt) stDesc hStExt summary fps)
    {completed : Array (Array (Machine.Surface UInt16))}
    (hInv : ChainPrefixInv ctx.part ctx.fullVEnvFinal completed i) :
    ∃ (yHwx : Machine.Surface UInt16) (stageInSurfs : Array (Machine.Surface UInt16)),
      resolveStageInputs ctx.part.constantsBlob (ctx.fullDesc.inputSurfaces ctx.xs) completed (ctx.part.stages[i]'hiLt).inputRefs =
        .ok stageInSurfs ∧
      Machine.runProgram (ctx.part.stages[i]'hiLt).compiled.hwx (ctx.part.stages[i]'hiLt).compiled.info
        stageInSurfs = .ok #[yHwx] ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent (ctx.part.stages[i]'hiLt).compiled.hwx (ctx.part.stages[i]'hiLt).compiled.info
          stageInSurfs tr = .ok #[yHwx]) ∧
      ChainPrefixInv ctx.part ctx.fullVEnvFinal
        (completed.push (unpackStageOutputs (ctx.part.stages[i]'hiLt) yHwx)) (i + 1) := by
  have hStepInputs := fun {sEnvPre' sEnvPost vEnvPre vEnvPost} hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop =>
    verifyChain_stage_inputs ⟨ctx, i, hiLt, stDesc, hStExt, sEnvPre', sEnvPost, vEnvPre, vEnvPost,
      hPrefV', hSliceV, hDropPostV, hEvPre, hEvPost, hEvDrop, completed, hInv⟩
  rcases ctx with ⟨prog, part, fullDesc, hFullExt, fullSEnvFinal, fullVEnvFinal, xs, hFacts,
    hFullInNd, hFullRbs, hFullNodesV, hFullEv, hWNonNaN, hNeedNorm⟩
  obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  obtain ⟨d', _, hExt', _, _, hConstSpec, hStNodesSlice⟩ := hStFacts.stDesc
  rw [hStExt] at hExt'; cases hExt'

  -- Split `fullDesc.nodes.toList` at `st.startIdx` and `st.endIdx`
  have hEndLeFull : st.endIdx ≤ fullDesc.nodes.size := hFullNodesSz.symm ▸ hStFacts.endLeNodes
  have hStartLeEnd : st.startIdx ≤ st.endIdx := Nat.le_of_lt hStFacts.startLtEnd
  have hSplit2 : fullDesc.nodes.toList = fullDesc.nodes.toList.take st.endIdx ++
      fullDesc.nodes.toList.drop st.endIdx := (List.take_append_drop st.endIdx _).symm
  have hTakeEnd : fullDesc.nodes.toList.take st.endIdx =
      fullDesc.nodes.toList.take st.startIdx ++ stDesc.nodes.toList := by
    rw [hStNodesSlice]
    exact list_take_add_extract fullDesc.nodes hStartLeEnd hEndLeFull

  obtain ⟨sEnvPost, hPostV, hDropPostV⟩ := dagNodesValid_append_split (hSplit2 ▸ hFullNodesV)
  obtain ⟨sEnvPre', hPrefV', hSliceV⟩ := dagNodesValid_append_split (hTakeEnd ▸ hPostV)
  obtain ⟨vEnvPre, hEvPre, hShapesPre⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc xs) hPrefV'
  obtain ⟨vEnvPost, hEvPost, hShapesPost⟩ := evalDagNodes_valid hShapesPre hSliceV
  obtain ⟨vEnvDrop, hEvDrop, _⟩ := evalDagNodes_valid hShapesPost hDropPostV
  have hFullEvSplit : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some vEnvDrop := by
    rw [hSplit2, evalDagNodes_append_some (by rw [hTakeEnd, evalDagNodes_append_some hEvPre]; exact hEvPost)]
    exact hEvDrop
  rw [hFullEv] at hFullEvSplit; cases hFullEvSplit

  obtain ⟨xsI, hSubInit, hResolve, hXsNonNaN, hXsNeedNorm, hXsNormNoGraph⟩ :=
    hStepInputs hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop

  have hStValid := extractMultiDagAne_valid hStExt
  rcases hStValid with ⟨_, ⟨_, hStRbs⟩, _, _, hStInNd, _, stSEnvF, hStNodesV, hStOutSpecs⟩
  obtain ⟨stVEnvF, hStEv, hStShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch stDesc xsI) hStNodesV
  obtain ⟨vEnvPost', hEvPost', hSubPost⟩ := evalDagNodes_subenv hSubInit hStEv
  rw [hEvPost] at hEvPost'; cases hEvPost'

  have hStageNonNaN : st.aneProgram.stripAxis = 3 →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xsI ii ch r col) = false := by
    intro hAx3 ii ch r col
    have hChainW : chainHasWStrip part = true := by
      unfold chainHasWStrip
      exact array_any_true_of_elem hiLt (beq_iff_eq.mpr hAx3)
    exact hXsNonNaN ii hChainW ch r col

  have hStageNorm : stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col := by
    intro hStNeed ii ch r col
    cases hChainNeed : chainNeedsInputNeNorm part with
    | true => exact hXsNeedNorm ii hChainNeed ch r col
    | false =>
      have hStFalse := array_any_false_elim hChainNeed hiLt
      simp only [Bool.and_eq_false_iff] at hStFalse
      rcases hStFalse with hNoG | hUncond
      · exact hXsNormNoGraph ii hNoG ch r col
      · rw [hStExt] at hUncond; dsimp only at hUncond
        rcases Bool.or_eq_false_iff.mp hUncond with ⟨hU1, hU2⟩
        have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
            (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
          cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
              (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
          | true => rfl
          | false => rw [hU] at hU1; cases hU1
        have hFreeT := dagOutputsUncondNorm_implies_dagNormFreeAux (staticNormedIds stDesc.inputs.toList) _ _ hUncondT
        unfold MultiDagAneDesc.needsInputNeNorm dagNeedsInputNeNorm at hStNeed
        rw [hFreeT] at hStNeed
        simp only [Bool.not_true, Bool.false_or, hU2] at hStNeed
        cases hStNeed

  obtain ⟨yHwx, hStSeq, hStConc, hStElems⟩ := hStSpec.2.2.2 xsI hStageNonNaN hStageNorm

  obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hiLt hFullExt hStFacts hStExt
  refine ⟨yHwx, stDesc.hwxInputSurfaces xsI, hResolve, hStSeq, hStConc, ?_⟩
  refine ⟨by simp [hInv.1], fun s hs hsP => ?_⟩
  have hCSz : completed.size = i := hInv.1
  by_cases hsi : s < i
  · have hPushLt : (completed.push (unpackStageOutputs st yHwx))[s]'(by simp [hCSz]; omega) =
        completed[s]'(by omega) := Array.getElem_push_lt (by omega)
    have hPrev := hInv.2 s hsi hsP
    refine ⟨by rw [hPushLt]; exact hPrev.1, fun oi hoi => ?_⟩
    obtain ⟨t, hLu, hSurf, hNm⟩ := hPrev.2 oi hoi
    exact ⟨t, hLu, (array_getElem_congr_vc hPushLt _ _).trans hSurf, hNm⟩
  · have hEq : s = i := by omega
    subst s
    have hPushEq : (completed.push (unpackStageOutputs st yHwx))[i]'(by simp [hCSz]) =
        unpackStageOutputs st yHwx := by
      have := Array.getElem_push_eq (xs := completed) (x := unpackStageOutputs st yHwx)
      simpa only [hCSz] using this
    refine ⟨by rw [hPushEq]; unfold unpackStageOutputs; simp; rfl, fun oi hoi => ?_⟩
    have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
    obtain ⟨hOutIdEq, hOutDimEq⟩ := hStOutDims oi hoiD
    let oiFin : Fin stDesc.outputs.size := ⟨oi, hoiD⟩
    let outD := stDesc.outputs[oi]'hoiD
    let tEval : Tensor UInt16 outD.dims :=
      stDesc.eval (extractMultiDagAne_valid hStExt) xsI oiFin
    let t : Tensor UInt16 (shape4DToDims (st.outputs[oi]'hoi).shape) := hOutDimEq.symm ▸ tEval
    have hOutSpec := (hStOutSpecs outD (Array.getElem_mem_toList hoiD)).2
    obtain ⟨tOut, htOutLu⟩ := hStShapes outD.id outD.dims hOutSpec
    have htEvalEq : tEval = tOut := by
      unfold tEval MultiDagAneDesc.eval
      have hEvT : stDesc.evalTensor xsI oiFin = some tOut := by
        unfold MultiDagAneDesc.evalTensor; rw [hStEv]; dsimp only [oiFin]
        simp only [Fin.getElem_fin]; dsimp only [outD] at htOutLu; rw [htOutLu]; simp only [↓reduceDIte]
      simp only [hEvT, Option.get_some]
    have hLuPost : lookupDagVal vEnvPost outD.id = some ⟨outD.dims, tEval⟩ := by
      rw [htEvalEq]; exact hSubPost _ _ htOutLu
    have hFindO := validateStageOutputsAux_elim hStFacts.outsOk oi hoi
    obtain ⟨ni, hNiLt, _, hNiEnd, oty, hMemOty, _⟩ := findNodeOutputShape_elim hFindO
    have hNiTakePost : ni < (fullDesc.nodes.toList.take st.endIdx).length := by
      have hStEndEq : st.endIdx = (part.stages[i]'hiLt).endIdx := rfl
      simp only [List.length_take, Array.length_toList, hFullNodesSz]; omega
    have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
    obtain ⟨outId, _, _, hNdOuts, _, hFullId, _⟩ := hFullNdAt ni hNiRaw
    rw [Array.getElem_toList] at hNdOuts
    rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
    have hOutIdAtPost : ((fullDesc.nodes.toList.take st.endIdx)[ni]'hNiTakePost).outId = (st.outputs[oi]'hoi).vid := by
      simp only [List.getElem_take, Array.getElem_toList]
      have hArr : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullNdLen]; exact hNiRaw) := by
        simp only [hFullNdsArr, List.getElem_toArray]
      rw [hArr, hFullId, hMemOty.1]
    have hShPost : lookupShape sEnvPost (st.outputs[oi]'hoi).vid = some ((fullDesc.nodes.toList.take st.endIdx)[ni]'hNiTakePost).outDims := by
      rw [← hOutIdAtPost]
      exact dagNodesValid_lookup_at hPostV hNiTakePost
    have hLuFinal : lookupDagVal fullVEnvFinal (st.outputs[oi]'hoi).vid = some ⟨shape4DToDims (st.outputs[oi]'hoi).shape, t⟩ := by
      rw [evalDagNodes_preserves_lookup_vc hDropPostV hEvDrop hShPost, ← hOutIdEq, hLuPost]
      exact congrArg some (sigma_cast_vc hOutDimEq.symm tEval)
    have hOffEq : stagePackedOutOffset st.outputs oi = packedOutOffset stDesc.outputs oi :=
      stagePackedOutOffset_eq_packedOutOffset hStOutSz (fun j => (hStOutDims j.val j.isLt).2) oi
    have hUnpackSurf : ((completed.push (unpackStageOutputs st yHwx))[i]'(by simp [hCSz]))[oi]'(by rw [hPushEq]; unfold unpackStageOutputs; simp; exact hoi) =
        surfaceOf (shape4DToDims (st.outputs[oi]'hoi).shape) t := by
      rw [array_getElem_congr_vc hPushEq _ (by unfold unpackStageOutputs; simp; exact hoi)]
      simp only [unpackStageOutputs, Array.getElem_ofFn, Fin.getElem_fin, hOffEq]
      apply unpackOutputSurface_eq_surfaceOf
      intro ch r col
      have hE := hStElems oiFin ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩
      have hElemCast : elemAt (shape4DToDims (st.outputs[oi]'hoi).shape) (packedOutOffset stDesc.outputs oi) yHwx ch r col =
          elemAt outD.dims (packedOutOffset stDesc.outputs oi) yHwx
            ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩ :=
        elemAt_cast_vc hOutDimEq (packedOutOffset stDesc.outputs oi) yHwx ch r col
      exact hElemCast.trans (hE.trans (congrArg some
        (tensor_cast_apply_vc hOutDimEq.symm tEval
          ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩).symm))
    have hMemOutId : outD.id ∈ stDesc.outputs.toList.map (·.id) :=
      List.mem_map.mpr ⟨outD, Array.getElem_mem_toList hoiD, rfl⟩
    have hOutNormOfRt : (∀ ii : Fin stDesc.runtimeInputs.size,
        TensorAllP (fun u => neNorm u = u) (stDesc.runtimeInputs[ii.val]'ii.isLt).dims (xsI ii)) →
        TensorAllP (fun u => neNorm u = u) outD.dims tEval := by
      intro hRtN
      rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hUncondRtSt⟩
      · have hAllInN : EnvAllP (fun u => neNorm u = u) (initMultiDagEnv stDesc xsI) := by
          apply initMultiDagEnv_allP
          intro k
          have hNotSt : (stDesc.inputs[k.val]'k.isLt).isStatic = false := by
            cases hb : (stDesc.inputs[k.val]'k.isLt).isStatic with
            | false => rfl
            | true =>
              have hMem : stDesc.inputs[k.val]'k.isLt ∈ stDesc.staticInputs.toList := by
                change stDesc.inputs[k.val]'k.isLt ∈ (stDesc.inputs.filter (·.isStatic)).toList
                rw [Array.toList_filter, List.mem_filter]
                exact ⟨Array.getElem_mem_toList k.isLt, hb⟩
              have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
              have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
              rw [hNil] at hMem; cases hMem
          have hkLtRt : k.val < stDesc.runtimeInputs.size := by
            have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
              rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
            rw [hLen]
            exact runtimeBeforeStatic_lt_of_not_static hStRbs
              (k := k.val) (by rw [Array.length_toList]; exact k.isLt)
              (by simpa [Array.getElem_toList] using hNotSt)
          obtain ⟨_, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime hStRbs xsI ⟨k.val, hkLtRt⟩
          have hDagEq' : dagInputTensor stDesc.inputs xsI k = congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩ :=
            hDagEq
          rw [hDagEq']
          exact tensorAllP_cast_vc (congrArg DagAneInput.dims hEqIn) (hRtN ⟨k.val, hkLtRt⟩)
        have hAllOutN := evalDagNodes_preserves_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hStNodesV hAllInN hStEv
        rw [htEvalEq]; exact hAllOutN _ _ _ htOutLu
      · rw [htEvalEq]
        exact dagOutputsUncondNorm_sound hStNodesV
          initMultiDagEnv_dom_rt_and_staticNormed
          (initMultiDagEnv_rt_and_staticNormed_setAllP hStRbs hStInNd hRtN)
          hStEv hUncondRtSt _ hMemOutId _ _ htOutLu
    have hTEvalNorm : TensorAllP (fun u => neNorm u = u) outD.dims tEval := by
      cases hChainNeed : chainNeedsInputNeNorm part with
      | true => exact hOutNormOfRt (fun ii => hXsNeedNorm ii hChainNeed)
      | false =>
        have hStFalse := array_any_false_elim hChainNeed hiLt
        simp only [Bool.and_eq_false_iff] at hStFalse
        rcases hStFalse with hNoG | hUncond
        · exact hOutNormOfRt (fun ii => hXsNormNoGraph ii hNoG)
        · rw [hStExt] at hUncond; dsimp only at hUncond
          have hU1 := (Bool.or_eq_false_iff.mp hUncond).1
          have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
              (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
            cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
            | true => rfl
            | false => rw [hU] at hU1; cases hU1
          rw [htEvalEq]
          exact dagOutputsUncondNorm_sound hStNodesV
            initMultiDagEnv_dom_staticNormed
            (initMultiDagEnv_staticNormed_setAllP hStInNd)
            hStEv hUncondT _ hMemOutId _ _ htOutLu
    exact ⟨t, hLuFinal, hUnpackSurf, tensorAllP_cast_vc hOutDimEq.symm hTEvalNorm⟩

theorem verifyChain_collect_outputs
    (ctx : ChainCtx)
    (hFullShapes : EnvShapesMatch ctx.fullSEnvFinal ctx.fullVEnvFinal)
    (hFullOutSpecs : ∀ out ∈ ctx.fullDesc.outputs.toList,
      lookupShape (dagInputShapeEnv ctx.fullDesc.inputs.toList) out.id = none ∧
      lookupShape ctx.fullSEnvFinal out.id = some out.dims)
    {finalStageOuts : Array (Array (Machine.Surface UInt16))}
    (hFinalInv : ChainPrefixInv ctx.part ctx.fullVEnvFinal finalStageOuts ctx.part.stages.size) :
    ∃ (targetOutSurfs : Array (Machine.Surface UInt16)),
      collectChainOutputs finalStageOuts ctx.part.outputs = .ok targetOutSurfs ∧
      ∃ (hOutSz : targetOutSurfs.size = ctx.fullDesc.outputs.size),
        ∀ (goi : Fin ctx.fullDesc.outputs.size)
          (ch : Fin (ctx.fullDesc.outputs[goi.val]'goi.isLt).dims.c)
          (r : Fin (ctx.fullDesc.outputs[goi.val]'goi.isLt).dims.h)
          (col : Fin (ctx.fullDesc.outputs[goi.val]'goi.isLt).dims.w),
          elem (ctx.fullDesc.outputs[goi.val]'goi.isLt).dims
            (targetOutSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
            some (ctx.fullDesc.eval (extractMultiDagAne_valid ctx.hFullExt) ctx.xs goi ch r col) := by
  rcases ctx with ⟨prog, part, fullDesc, hFullExt, fullSEnvFinal, fullVEnvFinal, xs, hFacts,
    _, _, _, hFullEv, _, _⟩
  dsimp only
  obtain ⟨_, _, _, fullOuts, _, _, hFullOuts, _, _, hFullOutsArr⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
  have hFullOutsSz : fullDesc.outputs.size = prog.graph.outputs.size := by
    rw [hFullOutsArr, List.size_toArray, hFullOutLen, Array.length_toList]
  have hPartOutSz : part.outputs.size = prog.graph.outputs.size := hFacts.outSizeEq
  have hPartEqFull : part.outputs.size = fullDesc.outputs.size := hPartOutSz.trans hFullOutsSz.symm
  have hOutCollect : ∀ goi : Fin part.outputs.size,
      let hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
      let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
      let o := part.outputs[goi.val]'goi.isLt
      finalStageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) =
        some (surfaceOf (fullDesc.outputs[goi.val]'hGoiF).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull)) := by
    intro goi
    dsimp only
    have hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
    let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
    have hgoiRaw : goi.val < prog.graph.outputs.size := hFacts.outSizeEq ▸ goi.isLt
    obtain ⟨hs, ho, hVidEq⟩ := hFacts.chainOutsOk goi.val hgoiRaw goi.isLt
    let o := part.outputs[goi.val]'goi.isLt
    have hSInv := hFinalInv.2 o.stageIdx hs hs
    obtain ⟨t, hLuFinal, hSurfEq, _⟩ := hSInv.2 o.outputIdx ho
    have hC1 : finalStageOuts[o.stageIdx]? = some (finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs)) :=
      getElem?_pos finalStageOuts o.stageIdx (by rw [hFinalInv.1]; exact hs)
    have hC2 : (finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs))[o.outputIdx]? =
        some ((finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs))[o.outputIdx]'(by rw [hSInv.1]; exact ho)) :=
      getElem?_pos _ o.outputIdx (by rw [hSInv.1]; exact ho)
    rw [hC1, Option.bind_some, hC2, hSurfEq, Option.some.injEq]
    have hFullOutId : (fullDesc.outputs[goi.val]'hGoiF).id = ((part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).vid := by
      have hA := hFullOutAt goi.val (by simpa using hgoiRaw)
      have hB : fullDesc.outputs[goi.val]'hGoiF = fullOuts[goi.val]'(by rw [hFullOutLen]; simpa using hgoiRaw) := by
        simp only [hFullOutsArr, List.getElem_toArray]
      rw [hB, hA, Array.getElem_toList]
      exact hVidEq.symm
    have hOutSpec := (hFullOutSpecs (fullDesc.outputs[goi.val]'hGoiF) (Array.getElem_mem_toList hGoiF)).2
    obtain ⟨tFull, htFullLu⟩ := hFullShapes (fullDesc.outputs[goi.val]'hGoiF).id (fullDesc.outputs[goi.val]'hGoiF).dims hOutSpec
    have hEvalFullEq : fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull = tFull := by
      unfold MultiDagAneDesc.eval
      have hEvT : fullDesc.evalTensor xs goiFull = some tFull := by
        unfold MultiDagAneDesc.evalTensor; rw [hFullEv]; dsimp only [goiFull]
        simp only [Fin.getElem_fin]; rw [htFullLu]; simp only [↓reduceDIte]
      simp only [hEvT, Option.get_some]
    rw [hFullOutId] at htFullLu
    rw [hLuFinal, Option.some.injEq, Sigma.mk.injEq] at htFullLu
    rcases htFullLu with ⟨hDEq, hTEq⟩
    rw [hEvalFullEq]
    exact surfaceOf_heq_vc hDEq hTEq
  let targetOutSurfs : Array (Machine.Surface UInt16) :=
    Array.ofFn (n := part.outputs.size) fun goi =>
      let hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
      let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
      surfaceOf (fullDesc.outputs[goi.val]'hGoiF).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull)
  have hCollectOk : collectChainOutputs finalStageOuts part.outputs = .ok targetOutSurfs :=
    collectChainOutputs_eq_ofFn _ hOutCollect
  have hOutSz : targetOutSurfs.size = fullDesc.outputs.size := by
    simp only [targetOutSurfs, Array.size_ofFn, hPartEqFull]
  refine ⟨targetOutSurfs, hCollectOk, hOutSz, fun goi ch r col => ?_⟩
  have hGet : targetOutSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt) =
      surfaceOf (fullDesc.outputs[goi.val]'goi.isLt).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goi) := by
    simp only [targetOutSurfs, Array.getElem_ofFn]
  rw [hGet]
  exact elem_surfaceOf (fullDesc.outputs[goi.val]'goi.isLt).dims _ ch r col

theorem verifyChain_e2e_concurrent_sound_aux
    (vc : VerifiedChain)
    (fullDesc : MultiDagAneDesc)
    (hFullExt : extractMultiDagAne? vc.prog = some fullDesc) :
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : fullDesc.Inputs),
        (chainHasWStrip vc.part = true →
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (chainNeedsInputNeNorm vc.part = true →
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (fullDesc.inputSurfaces xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = fullDesc.outputs.size),
            ∀ (goi : Fin fullDesc.outputs.size)
              (ch : Fin fullDesc.outputs[goi].dims.c)
              (r : Fin fullDesc.outputs[goi].dims.h)
              (col : Fin fullDesc.outputs[goi].dims.w),
              elem fullDesc.outputs[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goi ch r col) := by
  have hFacts : ValidChainFacts vc.prog vc.part fullDesc := validatePartitionedChain_elim vc.valid hFullExt
  have hFullValid := extractMultiDagAne_valid hFullExt

  -- Extract per-stage verified footprints and sound stage bridges
  obtain ⟨stageDescs, hStageExt⟩ :
      ∃ stageDescs : (i : Fin vc.part.stages.size) → MultiDagAneDesc,
        ∀ i : Fin vc.part.stages.size,
          extractMultiDagAne? vc.part.stages[i.val].slicedProgram = some (stageDescs i) :=
    ⟨fun i => Classical.choose (hFacts.stagesOk i.val i.isLt).stDesc,
     fun i => (Classical.choose_spec (Classical.choose_spec (hFacts.stagesOk i.val i.isLt).stDesc)).1⟩
  have hStageBundle : ∀ i : Fin vc.part.stages.size,
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        StageConcurrentSpec vc.part.stages[i.val] (stageDescs i) (hStageExt i) summary fps := by
    intro i
    exact stage_concurrent_sound (hFacts.stagesOk i.val i.isLt).hwxOk (hStageExt i)
  obtain ⟨stageSummaries, stageFps, hStageSpec⟩ :
      ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
        (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
        ∀ i : Fin vc.part.stages.size,
          StageConcurrentSpec vc.part.stages[i.val] (stageDescs i) (hStageExt i) (stageSummaries i) (stageFps i) :=
    ⟨fun i => Classical.choose (hStageBundle i),
     fun i => Classical.choose (Classical.choose_spec (hStageBundle i)),
     fun i => Classical.choose_spec (Classical.choose_spec (hStageBundle i))⟩
  refine ⟨stageSummaries, stageFps, fun i => ⟨(hStageSpec i).1, (hStageSpec i).2.1, (hStageSpec i).2.2.1⟩,
    fun xs hWNonNaN hNeedNorm => ?_⟩

  -- Full pure DAG evaluation of `vc.prog` on `xs`
  rcases hFullValid with ⟨_, ⟨_, hFullRbs⟩, _, _, hFullInNd, _, fullSEnvFinal, hFullNodesV, hFullOutSpecs⟩
  obtain ⟨fullVEnvFinal, hFullEv, hFullShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc xs) hFullNodesV
  let chainCtx : ChainCtx := {
    prog := vc.prog, part := vc.part, fullDesc := fullDesc, hFullExt := hFullExt,
    fullSEnvFinal := fullSEnvFinal, fullVEnvFinal := fullVEnvFinal, xs := xs,
    hFacts := hFacts, hFullInNd := hFullInNd, hFullRbs := hFullRbs,
    hFullNodesV := hFullNodesV, hFullEv := hFullEv,
    hWNonNaN := hWNonNaN, hNeedNorm := hNeedNorm
  }

  -- Stage-by-stage deterministic execution induction
  have hStageInd : ∀ (rem i : Nat) (completed : Array (Array (Machine.Surface UInt16))),
      rem = vc.part.stages.size - i → i ≤ vc.part.stages.size →
      ChainPrefixInv vc.part fullVEnvFinal completed i →
      ∃ finalStageOuts : Array (Array (Machine.Surface UInt16)),
        ChainPrefixInv vc.part fullVEnvFinal finalStageOuts vc.part.stages.size ∧
        ∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
          (∀ s : Fin vc.part.stages.size,
            ∃ stEnd : ConcState,
              ConcTrace (stageFps s) initConcState (stageTraces[s.val]'(hTrSz.symm ▸ s.isLt)) stEnd ∧
              allDone (stageFps s).size stEnd) →
          runChainStagesConcurrent vc.part.constantsBlob vc.part.stages (fullDesc.inputSurfaces xs) stageTraces i completed =
            .ok finalStageOuts := by
    intro rem
    induction rem with
    | zero =>
      intro i completed hrem hiLe hInv
      have hiEq : i = vc.part.stages.size := by omega
      subst hiEq
      refine ⟨completed, hInv, fun stageTraces _ _ => ?_⟩
      unfold runChainStagesConcurrent
      simp only [Nat.lt_irrefl, ↓reduceDIte]
    | succ r ih =>
      intro i completed hrem hiLe hInv
      have hiLt : i < vc.part.stages.size := by omega
      let iFin : Fin vc.part.stages.size := ⟨i, hiLt⟩
      obtain ⟨yHwx, stageInSurfs, hResolve, _, hStConc, hNextInv⟩ :=
        verifyChain_stage_step chainCtx i hiLt (hStageExt iFin) (hStageSpec iFin) hInv
      have hrem' : r = vc.part.stages.size - (i + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      obtain ⟨finalStageOuts, hFinalInv, hRestRun⟩ :=
        ih (i + 1) (completed.push (unpackStageOutputs vc.part.stages[i] yHwx)) hrem' (by omega) hNextInv
      refine ⟨finalStageOuts, hFinalInv, fun stageTraces hTrSz hTrs => ?_⟩
      unfold runChainStagesConcurrent
      simp only [hiLt, ↓reduceDIte]
      have hTrGet : stageTraces[i]? = some (stageTraces[i]'(hTrSz.symm ▸ hiLt)) :=
        getElem?_pos stageTraces i (hTrSz.symm ▸ hiLt)
      rw [hTrGet, hResolve, (hStageSpec iFin).1]; dsimp only
      obtain ⟨stEnd, hConcTr, hDone⟩ := hTrs iFin
      have hRunI := hStConc (stageTraces[i]'(hTrSz.symm ▸ hiLt)) stEnd hConcTr hDone
      rw [hRunI]; dsimp only
      exact hRestRun stageTraces hTrSz hTrs

  -- Instantiate stage induction from `i = 0, completed = #[]`
  obtain ⟨finalStageOuts, hFinalInv, hStagesRun⟩ :=
    hStageInd vc.part.stages.size 0 #[] (Nat.sub_zero _) (Nat.zero_le _)
      ⟨rfl, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩

  obtain ⟨targetOutSurfs, hCollectOk, hOutSz, hElems⟩ :=
    verifyChain_collect_outputs chainCtx hFullShapes hFullOutSpecs hFinalInv
  refine ⟨targetOutSurfs, fun stageTraces hTrSz hTrs => ?_, hOutSz, hElems⟩
  unfold runChainConcurrent
  have hNeF : (stageTraces.size != vc.part.stages.size) = false := by
    simp [hTrSz]
  simp only [hNeF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [hStagesRun stageTraces hTrSz hTrs]
  exact hCollectOk

end Vane.Proofs
