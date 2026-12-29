module

public import Vane.Proofs.VerifyChain.DagSubEnv
import Vane.Proofs.VerifyChain.DagExtract
public import Vane.Proofs.VerifyChain.StageBridge
import Vane.Proofs.VerifyChain.StageInit
import Vane.Proofs.VerifyChain.Surface
import Vane.Proofs.BackendDag.PackedInput

public section

/-!
# Chain Context and Stage Input Verification (`Vane.Proofs.VerifyChain.StageInputs`)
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

structure ChainCtx where
  prog : AneProgram
  part : PartitionedProgram
  fullDesc : MultiDagAneDesc
  hFullExt : extractMultiDagAne? prog = some fullDesc
  fullSEnvFinal : List (ValueId × TensorDims)
  fullVEnvFinal : DagEnv
  xs : fullDesc.Inputs
  hFacts : ValidChainFacts prog part fullDesc
  hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup
  hFullRbs : runtimeBeforeStatic fullDesc.inputs.toList = true
  hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
    fullDesc.nodes.toList fullSEnvFinal
  hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal
  hWNonNaN : chainHasWStrip part = true →
    ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
      (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
      isF16NaN (xs ii ch r col) = false
  hNeedNorm : chainNeedsInputNeNorm part = true →
    ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
      (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
      neNorm (xs ii ch r col) = xs ii ch r col

structure ChainStageCtx extends ChainCtx where
  i : Nat
  hiLt : i < part.stages.size
  stDesc : MultiDagAneDesc
  hStExt : extractMultiDagAne? (part.stages[i]'hiLt).slicedProgram = some stDesc
  sEnvPre' : List (ValueId × TensorDims)
  sEnvPost : List (ValueId × TensorDims)
  vEnvPre : DagEnv
  vEnvPost : DagEnv
  hPrefV' : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
    (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) sEnvPre'
  hSliceV : DagNodesValid sEnvPre' stDesc.nodes.toList sEnvPost
  hDropPostV : DagNodesValid sEnvPost
    (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) fullSEnvFinal
  hEvPre : evalDagNodes (initMultiDagEnv fullDesc xs)
    (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) = some vEnvPre
  hEvPost : evalDagNodes vEnvPre stDesc.nodes.toList = some vEnvPost
  hEvDrop : evalDagNodes vEnvPost (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) = some fullVEnvFinal
  completed : Array (Array (Machine.Surface UInt16))
  hInv : ChainPrefixInv part fullVEnvFinal completed i

private theorem verifyChain_stage_input_leaf
    (ctx : ChainStageCtx)
    (j : Fin ctx.stDesc.runtimeInputs.size)
    (hjSIn : j.val < (runtimeGraphInputs (ctx.part.stages[ctx.i]'ctx.hiLt).slicedProgram).size)
    (leaf : StageInputLeafRef)
    (hLeaf : ValidLeafRef (runtimeGraphInputs ctx.prog) ctx.part ctx.i
      ((runtimeGraphInputs (ctx.part.stages[ctx.i]'ctx.hiLt).slicedProgram)[j.val]'hjSIn) leaf) :
    let inp := ctx.stDesc.runtimeInputs[j.val]'j.isLt
    ∃ (t : Tensor UInt16 inp.dims),
      lookupDagVal ctx.vEnvPre inp.id = some ⟨inp.dims, t⟩ ∧
      lookupDagVal ctx.fullVEnvFinal inp.id = some ⟨inp.dims, t⟩ ∧
      resolveStageInputLeaf (ctx.fullDesc.inputSurfaces ctx.xs) ctx.completed leaf = .ok (surfaceOf inp.dims t) ∧
      (chainHasWStrip ctx.part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims t) ∧
      (chainNeedsInputNeNorm ctx.part = true → TensorAllP (fun u => neNorm u = u) inp.dims t) ∧
      ((match leaf with | .graphInput _ => False | .stageOutput _ _ => True) →
        TensorAllP (fun u => neNorm u = u) inp.dims t) := by
  rcases ctx with ⟨⟨prog, part, fullDesc, hFullExt, fullSEnvFinal, fullVEnvFinal, xs, hFacts,
    hFullInNd, hFullRbs, hFullNodesV, hFullEv, hWNonNaN, hNeedNorm⟩,
    i, hiLt, stDesc, hStExt, sEnvPre', sEnvPost, vEnvPre, vEnvPost,
    hPrefV', hSliceV, hDropPostV, hEvPre, hEvPost, hEvDrop, completed, hInv⟩
  dsimp only
  let st := part.stages[i]'hiLt
  let inp := stDesc.runtimeInputs[j.val]'j.isLt
  obtain ⟨fullInps, fullDNodes, _, _, hFullInps, hFullNds, _,
    hFullInpsArr, hFullNdsArr, _⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullRtLen, hFullRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hFullInps
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
  have hFullRtListEq : fullDesc.runtimeInputs.toList = fullInps.filter (!·.isStatic) := by
    simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hFullInpsArr, Array.toList_filter]
  have hFullRtRawEq := runtimeGraphInputs_toList_eq prog
  have hFullRtSz : fullDesc.runtimeInputs.size = (runtimeGraphInputs prog).size := by
    have h1 : fullDesc.runtimeInputs.toList.length = (runtimeGraphInputs prog).toList.length := by
      rw [hFullRtListEq, hFullRtRawEq]; exact hFullRtLen
    simpa only [Array.length_toList] using h1
  obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ := extractMultiDagAne_components hStExt
  obtain ⟨hStRtLen, hStRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hStInps
  have hStRtListEq : stDesc.runtimeInputs.toList = stInps.filter (!·.isStatic) := by
    simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hStInpsArr, Array.toList_filter]
  have hStRtRawEq := runtimeGraphInputs_toList_eq st.slicedProgram
  have hjRtRaw : j.val < (st.slicedProgram.graph.inputs.toList.filter
      (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
    rw [← hStRtRawEq, Array.length_toList]; exact hjSIn
  have hStInJ := hStRtAt j.val hjRtRaw
  have hStDescInJ : inp = (stInps.filter (!·.isStatic))[j.val]'(by rw [hStRtLen]; exact hjRtRaw) := by
    have h1 := congrArg (fun l : List DagAneInput => l[j.val]?) hStRtListEq
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact j.isLt),
      List.getElem?_eq_getElem (by rw [hStRtLen]; exact hjRtRaw)] at h1
    exact Option.some.inj h1
  have hStRawAt : (st.slicedProgram.graph.inputs.toList.filter
      (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1)))[j.val]'hjRtRaw =
      (runtimeGraphInputs st.slicedProgram)[j.val]'hjSIn := by
    have h1 := congrArg (fun l => l[j.val]?) hStRtRawEq.symm
    rw [List.getElem?_eq_getElem (by rw [← hStRtRawEq, Array.length_toList]; exact hjSIn),
      List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hjSIn)] at h1
    exact Option.some.inj h1
  cases leaf with
  | graphInput gi =>
    rcases hLeaf with ⟨hgi, hIdEq, hTyEq⟩
    have hgiFull : gi < fullDesc.runtimeInputs.size := hFullRtSz.symm ▸ hgi
    have hgiRtRaw : gi < (prog.graph.inputs.toList.filter
        (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
      rw [← hFullRtRawEq, Array.length_toList]; exact hgi
    have hFullInG := hFullRtAt gi hgiRtRaw
    have hFullDescInG : fullDesc.runtimeInputs[gi]'hgiFull =
        (fullInps.filter (!·.isStatic))[gi]'(by rw [hFullRtLen]; exact hgiRtRaw) := by
      have h1 := congrArg (fun l : List DagAneInput => l[gi]?) hFullRtListEq
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hgiFull),
        List.getElem?_eq_getElem (by rw [hFullRtLen]; exact hgiRtRaw)] at h1
      exact Option.some.inj h1
    have hFullRawAt : (prog.graph.inputs.toList.filter
        (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1)))[gi]'hgiRtRaw =
        (runtimeGraphInputs prog)[gi]'hgi := by
      have h1 := congrArg (fun l => l[gi]?) hFullRtRawEq.symm
      rw [List.getElem?_eq_getElem (by rw [← hFullRtRawEq, Array.length_toList]; exact hgi),
        List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hgi)] at h1
      exact Option.some.inj h1
    have hIdMatch : inp.id = (fullDesc.runtimeInputs[gi]'hgiFull).id := by
      rw [hStDescInJ, hStInJ.1, hStRawAt, hIdEq, hFullDescInG, hFullInG.1, hFullRawAt]
    have hDimMatch : (fullDesc.runtimeInputs[gi]'hgiFull).dims = inp.dims := by
      have hp1 := hStInJ.2
      have hp2 := hFullInG.2
      rw [hStRawAt, hTyEq, ← hFullRawAt, hp2] at hp1
      have hD := Option.some.inj hp1
      rw [hStDescInJ, hFullDescInG, hD]
    obtain ⟨hgiIn, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime hFullRbs xs ⟨gi, hgiFull⟩
    have hFullRtId : (fullDesc.inputs[gi]'hgiIn).id = (fullDesc.runtimeInputs[gi]'hgiFull).id :=
      congrArg DagAneInput.id hEqIn.symm
    let t : Tensor UInt16 inp.dims := hDimMatch ▸ xs ⟨gi, hgiFull⟩
    have hSigCast : (⟨(fullDesc.inputs[gi]'hgiIn).dims, dagInputTensor fullDesc.inputs xs ⟨gi, hgiIn⟩⟩ : DagVal) =
        ⟨inp.dims, t⟩ := by
      rw [hDagEq]
      have hAux : ∀ {d0 d1 d2 : TensorDims} (h1 : d0 = d1) (h2 : d0 = d2) (v : Tensor UInt16 d0),
          (⟨d1, h1 ▸ v⟩ : DagVal) = ⟨d2, h2 ▸ v⟩ := by
        intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
      exact hAux (congrArg DagAneInput.dims hEqIn) hDimMatch (xs ⟨gi, hgiFull⟩)
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch, ← hFullRtId]
      have hLu := verifyChain_graphInput_lookup hFullInNd hPrefV' hEvPre ⟨gi, hgiIn⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu, hSigCast]
    · rw [hIdMatch, ← hFullRtId]
      have hLu := verifyChain_graphInput_lookup hFullInNd hFullNodesV hFullEv ⟨gi, hgiIn⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu, hSigCast]
    · unfold resolveStageInputLeaf; dsimp only
      have hGet : (fullDesc.inputSurfaces xs)[gi]? = some (surfaceOf inp.dims t) := by
        simp only [MultiDagAneDesc.inputSurfaces, getElem?_pos,
          Array.size_ofFn, hgiFull, Array.getElem_ofFn, Option.some.injEq]
        exact (surfaceOf_eq_cast_vc hDimMatch (xs ⟨gi, hgiFull⟩)).symm
      rw [hGet]
    · intro hW
      exact tensorAllP_cast_vc hDimMatch (hWNonNaN hW ⟨gi, hgiFull⟩)
    · intro hN
      exact tensorAllP_cast_vc hDimMatch (hNeedNorm hN ⟨gi, hgiFull⟩)
    · intro hFalse
      exact False.elim hFalse
  | stageOutput srcStage srcOut =>
    rcases hLeaf with ⟨hSrcLt, hSrcSz, hSoLt, _, hIdEq, hShEq⟩
    have hSrcDone := hInv.2 srcStage hSrcLt hSrcSz
    obtain ⟨tSrc, hSrcLuFinal, hSrcSurf, hSrcNorm⟩ := hSrcDone.2 srcOut hSoLt
    let prodOut := (part.stages[srcStage]'hSrcSz).outputs[srcOut]'hSoLt
    have hIdMatch : inp.id = prodOut.vid := by
      rw [hStDescInJ, hStInJ.1, hStRawAt, hIdEq]
    have hDimMatch : shape4DToDims prodOut.shape = inp.dims := by
      have hp1 := hStInJ.2
      rw [hStRawAt, ← hStDescInJ] at hp1
      exact shape4DToDims_eq_of_parseDims4D hShEq hp1
    have hProdFind := validateStageOutputsAux_elim (hFacts.stagesOk srcStage hSrcSz).outsOk srcOut hSoLt
    obtain ⟨ni, hNiLt, _, hNiLtSrcEnd, oty, hMemOty, _⟩ := findNodeOutputShape_elim hProdFind
    have hNiLtStart : ni < st.startIdx :=
      Nat.lt_of_lt_of_le hNiLtSrcEnd (stage_bounds_prefix hFacts srcStage i hSrcSz hiLt hSrcLt)
    have hNiTake : ni < (fullDesc.nodes.toList.take st.startIdx).length := by
      simp only [List.length_take, Array.length_toList, hFullNodesSz]; omega
    have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
    obtain ⟨outId, _, _, hNdOuts, _, hFullId, _⟩ := hFullNdAt ni hNiRaw
    rw [Array.getElem_toList] at hNdOuts
    rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
    have hOutIdEq : ((fullDesc.nodes.toList.take st.startIdx)[ni]'hNiTake).outId = prodOut.vid := by
      simp only [List.getElem_take, Array.getElem_toList]
      have hArr : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullNdLen]; exact hNiRaw) := by
        simp only [hFullNdsArr, List.getElem_toArray]
      rw [hArr, hFullId, hMemOty.1]
    have hShPre : lookupShape sEnvPre' prodOut.vid = some ((fullDesc.nodes.toList.take st.startIdx)[ni]'hNiTake).outDims := by
      rw [← hOutIdEq]
      exact dagNodesValid_lookup_at hPrefV' hNiTake
    have hPresPost : lookupDagVal vEnvPost prodOut.vid = lookupDagVal vEnvPre prodOut.vid :=
      evalDagNodes_preserves_lookup_vc hSliceV hEvPost hShPre
    have hPresFinal : lookupDagVal fullVEnvFinal prodOut.vid = lookupDagVal vEnvPost prodOut.vid :=
      evalDagNodes_preserves_lookup_vc hDropPostV hEvDrop (dagNodesValid_preserves_shape hSliceV hShPre)
    have hSrcLuPre : lookupDagVal vEnvPre prodOut.vid = some ⟨shape4DToDims prodOut.shape, tSrc⟩ := by
      rw [← hPresPost, ← hPresFinal]; exact hSrcLuFinal
    let t : Tensor UInt16 inp.dims := hDimMatch ▸ tSrc
    have hTNorm : TensorAllP (fun u => neNorm u = u) inp.dims t := tensorAllP_cast_vc hDimMatch hSrcNorm
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch, hSrcLuPre]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · rw [hIdMatch, hSrcLuFinal]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · unfold resolveStageInputLeaf; dsimp only
      have hC1 : completed[srcStage]? = some (completed[srcStage]'(hInv.1.symm ▸ hSrcLt)) :=
        getElem?_pos completed srcStage (hInv.1.symm ▸ hSrcLt)
      have hC2 : (completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]? =
          some ((completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]'(hSrcDone.1.symm ▸ hSoLt)) :=
        getElem?_pos _ srcOut (hSrcDone.1.symm ▸ hSoLt)
      rw [hC1, Option.bind_some, hC2, hSrcSurf]
      exact congrArg Except.ok (surfaceOf_eq_cast_vc hDimMatch tSrc).symm
    · intro _ ch r col
      exact isF16NaN_false_of_neNorm (hTNorm ch r col)
    · intro _
      exact hTNorm
    · intro _
      exact hTNorm

theorem verifyChain_stage_inputs (ctx : ChainStageCtx) :
    let st := ctx.part.stages[ctx.i]'ctx.hiLt
    ∃ (xsI : ctx.stDesc.Inputs),
      SubValEnv (initMultiDagEnv ctx.stDesc xsI) ctx.vEnvPre ∧
      resolveStageInputs ctx.part.constantsBlob (ctx.fullDesc.inputSurfaces ctx.xs) ctx.completed st.inputRefs =
        .ok (ctx.stDesc.hwxInputSurfaces xsI) ∧
      (∀ j : Fin ctx.stDesc.runtimeInputs.size,
        chainHasWStrip ctx.part = true →
        TensorAllP (fun u => isF16NaN u = false) (ctx.stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) ∧
      (∀ j : Fin ctx.stDesc.runtimeInputs.size,
        chainNeedsInputNeNorm ctx.part = true →
        TensorAllP (fun u => neNorm u = u) (ctx.stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) ∧
      (∀ j : Fin ctx.stDesc.runtimeInputs.size,
        stageHasGraphInput st = false →
        TensorAllP (fun u => neNorm u = u) (ctx.stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) := by
  have hLeafCall := verifyChain_stage_input_leaf ctx
  rcases ctx with ⟨⟨prog, part, fullDesc, hFullExt, fullSEnvFinal, fullVEnvFinal, xs, hFacts,
    hFullInNd, hFullRbs, hFullNodesV, hFullEv, hWNonNaN, hNeedNorm⟩,
    i, hiLt, stDesc, hStExt, sEnvPre', sEnvPost, vEnvPre, vEnvPost,
    hPrefV', hSliceV, hDropPostV, hEvPre, hEvPost, hEvDrop, completed, hInv⟩
  dsimp only
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  obtain ⟨d', physRtCount, hExt', hStRtSz, hRtInOk, hConstSpec, _⟩ := hStFacts.stDesc
  rw [hStExt] at hExt'; cases hExt'
  have hStValid := extractMultiDagAne_valid hStExt
  have hStRbs : runtimeBeforeStatic stDesc.inputs.toList = true := hStValid.2.1.2
  have hStageInMatch : ∀ j : Fin stDesc.runtimeInputs.size,
      let inp := stDesc.runtimeInputs[j.val]'j.isLt
      ∃ (t : Tensor UInt16 inp.dims),
        lookupDagVal vEnvPre inp.id = some ⟨inp.dims, t⟩ ∧
        lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, t⟩ ∧
        (chainHasWStrip part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims t) ∧
        (chainNeedsInputNeNorm part = true → TensorAllP (fun u => neNorm u = u) inp.dims t) ∧
        (stageHasGraphInput st = false → TensorAllP (fun u => neNorm u = u) inp.dims t) := by
    intro j
    obtain ⟨leaf, hLeaf, hNoGraphLeaf⟩ := stage_valid_leaf_for_rt hStRtSz hRtInOk j.val j.isLt
    obtain ⟨t, hPre, hFin, _, hW, hN, hNG⟩ := hLeafCall j (hStRtSz ▸ j.isLt) leaf hLeaf
    exact ⟨t, hPre, hFin, hW, hN, fun hNoG => hNG (by cases leaf <;> exact hNoGraphLeaf hNoG)⟩
  obtain ⟨xsI, hXsSpec⟩ :
      ∃ xsI : stDesc.Inputs,
        ∀ j : Fin stDesc.runtimeInputs.size,
          let inp := stDesc.runtimeInputs[j.val]'j.isLt
          lookupDagVal vEnvPre inp.id = some ⟨inp.dims, xsI j⟩ ∧
          lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, xsI j⟩ ∧
          (chainHasWStrip part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims (xsI j)) ∧
          (chainNeedsInputNeNorm part = true → TensorAllP (fun u => neNorm u = u) inp.dims (xsI j)) ∧
          (stageHasGraphInput st = false → TensorAllP (fun u => neNorm u = u) inp.dims (xsI j)) :=
    ⟨fun j => Classical.choose (hStageInMatch j),
     fun j => Classical.choose_spec (hStageInMatch j)⟩

  have hLeafResolveEq : ∀ (j : Fin stDesc.runtimeInputs.size)
      (hjSIn : j.val < (runtimeGraphInputs st.slicedProgram).size)
      (leaf : StageInputLeafRef),
      ValidLeafRef (runtimeGraphInputs prog) part i
        ((runtimeGraphInputs st.slicedProgram)[j.val]'hjSIn) leaf →
      resolveStageInputLeaf (fullDesc.inputSurfaces xs) completed leaf =
        .ok (surfaceOf (stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) := by
    intro j hjSIn leaf hLeaf
    obtain ⟨t, hPre, _, hRes, _, _, _⟩ := hLeafCall j hjSIn leaf hLeaf
    have hPreXs := (hXsSpec j).1
    rw [hPreXs, Option.some.injEq, Sigma.mk.injEq] at hPre
    have htEq : t = xsI j := (eq_of_heq hPre.2).symm
    subst htEq
    exact hRes

  have hAllStPre : ∀ k : Fin stDesc.inputs.size,
      lookupDagVal vEnvPre stDesc.inputs[k].id =
        some ⟨stDesc.inputs[k].dims, dagInputTensor stDesc.inputs xsI k⟩ := by
    intro k
    cases hIsSt : (stDesc.inputs[k.val]'k.isLt).isStatic with
    | false =>
      have hkLtRt : k.val < stDesc.runtimeInputs.size := by
        have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
          rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
        rw [hLen]
        exact runtimeBeforeStatic_lt_of_not_static hStRbs
          (k := k.val) (by rw [Array.length_toList]; exact k.isLt)
          (by simpa [Array.getElem_toList] using hIsSt)
      obtain ⟨hkiIn, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime hStRbs xsI ⟨k.val, hkLtRt⟩
      have hPreK := (hXsSpec ⟨k.val, hkLtRt⟩).1
      have hIdEq : (stDesc.inputs[k.val]'k.isLt).id = (stDesc.runtimeInputs[k.val]'hkLtRt).id :=
        congrArg DagAneInput.id hEqIn.symm
      have hDagEq' : dagInputTensor stDesc.inputs xsI k = congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩ :=
        hDagEq
      have hGoal : lookupDagVal vEnvPre (stDesc.inputs[k.val]'k.isLt).id =
          some ⟨(stDesc.inputs[k.val]'k.isLt).dims, congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩⟩ := by
        rw [hIdEq, hPreK]
        exact congrArg some (sigma_cast_vc (congrArg DagAneInput.dims hEqIn) (xsI ⟨k.val, hkLtRt⟩))
      simpa only [Fin.getElem_fin, hDagEq'] using hGoal
    | true =>
      have hMemSt : stDesc.inputs[k.val]'k.isLt ∈ stDesc.staticInputs.toList := by
        change stDesc.inputs[k.val]'k.isLt ∈ (stDesc.inputs.filter (·.isStatic)).toList
        rw [Array.toList_filter, List.mem_filter]
        exact ⟨Array.getElem_mem_toList k.isLt, hIsSt⟩
      have hNotEmpty : stDesc.staticInputs.isEmpty = false := by
        cases hE : stDesc.staticInputs.isEmpty with
        | false => rfl
        | true =>
          have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hE
          have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
          rw [hNil] at hMemSt; cases hMemSt
      rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, hStaticSub, _⟩
      · rw [hNotEmpty] at hEmp; cases hEmp
      · obtain ⟨f, hfMem, hfId, hfDims, hfData⟩ := hStaticSub (stDesc.inputs[k.val]'k.isLt) hMemSt
        have hfMemIn : f ∈ fullDesc.inputs.toList := by
          change f ∈ (fullDesc.inputs.filter (·.isStatic)).toList at hfMem
          rw [Array.toList_filter] at hfMem
          exact (List.mem_filter.mp hfMem).1
        obtain ⟨m, hmLt, hfAt⟩ := List.mem_iff_getElem.mp hfMemIn
        have hmArr : m < fullDesc.inputs.size := by simpa using hmLt
        have hLu := verifyChain_graphInput_lookup hFullInNd hPrefV' hEvPre ⟨m, hmArr⟩
        simp only [Fin.getElem_fin] at hLu ⊢
        have hfArr : fullDesc.inputs[m]'hmArr = f := by simpa [Array.getElem_toList] using hfAt
        cases hsd : (stDesc.inputs[k.val]'k.isLt).staticData? with
        | none => unfold DagAneInput.isStatic at hIsSt; rw [hsd] at hIsSt; cases hIsSt
        | some ws =>
          have hfSd : (fullDesc.inputs[m]'hmArr).staticData? = some ws := by
            rw [hfArr, hfData, hsd]
          have hDagF : dagInputTensor fullDesc.inputs xs ⟨m, hmArr⟩ = wordsToTensor (fullDesc.inputs[m]'hmArr).dims ws := by
            unfold dagInputTensor
            split
            · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hfSd] at hWs'; cases hWs'; rfl
            · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hfSd] at hNone; cases hNone
          have hDagSt : dagInputTensor stDesc.inputs xsI k = wordsToTensor (stDesc.inputs[k.val]'k.isLt).dims ws := by
            unfold dagInputTensor
            split
            · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hsd] at hWs'; cases hWs'; rfl
            · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hsd] at hNone; cases hNone
          rw [hDagF] at hLu
          rw [hDagSt, ← hfId, ← hfDims, ← hfArr, hLu]

  have hSubInit : SubValEnv (initMultiDagEnv stDesc xsI) vEnvPre := by
    intro v dv hl
    unfold initMultiDagEnv at hl
    have hGo : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (k : Fin n) → Tensor UInt16 (f k).dims),
        (∀ k, lookupDagVal vEnvPre (f k).id = some ⟨(f k).dims, g k⟩) →
        lookupDagVal (List.ofFn fun k : Fin n => ((f k).id, ⟨(f k).dims, g k⟩)) v = some dv →
        lookupDagVal vEnvPre v = some dv := by
      intro n
      induction n with
      | zero => intro _ _ _ h; cases h
      | succ m ih =>
        intro f g hg h
        rw [List.ofFn_succ] at h
        unfold lookupDagVal at h
        by_cases hEq : (f 0).id == v
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
          rw [← beq_iff_eq.mp hEq, ← h]; exact hg 0
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun k => f k.succ) (fun k => g k.succ) (fun k => hg k.succ) h
    exact hGo (fun k => stDesc.inputs[k.val]'k.isLt) (fun k => dagInputTensor stDesc.inputs xsI k) hAllStPre hl

  let plan := packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList
  let rtSurfs := stDesc.inputSurfaces xsI
  have hRtSurfsAt : ∀ (rtIdx : Nat) (hRt : rtIdx < stDesc.runtimeInputs.size),
      rtSurfs.getD rtIdx #[] = surfaceOf (stDesc.runtimeInputs[rtIdx]'hRt).dims (xsI ⟨rtIdx, hRt⟩) := by
    intro rtIdx hRt
    have hSz : rtSurfs.size = stDesc.runtimeInputs.size := by
      unfold rtSurfs MultiDagAneDesc.inputSurfaces; exact Array.size_ofFn
    have hGetD : rtSurfs.getD rtIdx #[] = rtSurfs[rtIdx]'(hSz.symm ▸ hRt) := by
      simp [Array.getD, hSz, hRt]
    rw [hGetD]
    unfold rtSurfs MultiDagAneDesc.inputSurfaces
    rw [Array.getElem_ofFn]; rfl
  have hLeafOkUnpack : ∀ {leaf : StageInputLeafRef} {surf : Machine.Surface UInt16},
      resolveStageInputLeaf (fullDesc.inputSurfaces xs) completed leaf = .ok surf →
      match leaf with
      | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some surf
      | .stageOutput srcStage srcOut => completed[srcStage]?.bind (·[srcOut]?) = some surf := by
    intro leaf surf hOk
    unfold resolveStageInputLeaf at hOk
    cases leaf with
    | graphInput gi =>
      dsimp only at hOk ⊢
      cases hG : (fullDesc.inputSurfaces xs)[gi]? with
      | none => rw [hG] at hOk; cases hOk
      | some s => rw [hG] at hOk; cases hOk; rfl
    | stageOutput srcStage srcOut =>
      dsimp only at hOk ⊢
      cases hG : completed[srcStage]?.bind (·[srcOut]?) with
      | none => rw [hG] at hOk; cases hOk
      | some s => rw [hG] at hOk; cases hOk; rfl

  have hResolve : resolveStageInputs part.constantsBlob (fullDesc.inputSurfaces xs) completed st.inputRefs =
      .ok (stDesc.hwxInputSurfaces xsI) := by
    have hPhysRtTarget : ∃ (physRtSurfs : Array (Machine.Surface UInt16))
        (hPhysRtSz : physRtSurfs.size = physRtCount),
        physRtSurfs =
          (let ded := if !plan.isPacked then rtSurfs
            else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
           if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded) ∧
        ∀ (k : Nat) (hk : k < physRtCount) (hkRef : k < st.inputRefs.size),
          match st.inputRefs[k]'hkRef with
          | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk))
          | .stageOutput srcStage srcOut =>
            completed[srcStage]?.bind (·[srcOut]?) = some (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk))
          | .staticConst off bytes =>
            off + bytes ≤ part.constantsBlob.size ∧
            decodeBytesToSurface (part.constantsBlob.extract off (off + bytes)) = physRtSurfs[k]'(hPhysRtSz.symm ▸ hk)
          | .packed physBytes slots =>
            resolvePackedInputSlots (fullDesc.inputSurfaces xs) completed physBytes slots =
              .ok (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk)) := by
      rcases hRtInOk with ⟨hNotPacked, hPhysEq, hUnpOk⟩ |
        ⟨hPacked, hPhysEq, hDedOk, hPackRef, slots, hRefPack, hPos, hMod, hNotEmpty, hSlotsOk⟩
      · have hNotPacked' : plan.isPacked = false := hNotPacked
        have hRtSzEq : rtSurfs.size = physRtCount := by
          simp only [rtSurfs, MultiDagAneDesc.inputSurfaces, Array.size_ofFn]
          exact hStRtSz.trans hPhysEq.symm
        refine ⟨rtSurfs, hRtSzEq, by dsimp only; rw [hNotPacked']; simp, fun k hk hkRef => ?_⟩
        have hkSIn : k < (runtimeGraphInputs st.slicedProgram).size := hPhysEq ▸ hk
        have hkRt : k < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hkSIn
        obtain ⟨_, hRefP⟩ := validateStageInputRefsAux_elim hUnpOk k hkSIn
        have hTargetAt : rtSurfs[k]'(hRtSzEq.symm ▸ hk) =
            surfaceOf (stDesc.runtimeInputs[k]'hkRt).dims (xsI ⟨k, hkRt⟩) := by
          unfold rtSurfs MultiDagAneDesc.inputSurfaces
          rw [Array.getElem_ofFn]; rfl
        rw [hTargetAt]
        cases hR : st.inputRefs[k]'hkRef with
        | graphInput gi =>
          rw [hR] at hRefP
          exact hLeafOkUnpack (hLeafResolveEq ⟨k, hkRt⟩ hkSIn (.graphInput gi) hRefP)
        | stageOutput srcStage srcOut =>
          rw [hR] at hRefP
          exact hLeafOkUnpack (hLeafResolveEq ⟨k, hkRt⟩ hkSIn (.stageOutput srcStage srcOut) hRefP)
        | staticConst _ _ => rw [hR] at hRefP; exact False.elim hRefP
        | packed _ _ => rw [hR] at hRefP; exact False.elim hRefP
      · have hPacked' : plan.isPacked = true := hPacked
        have hPhysEq' : plan.dedicatedRtIdxs.length + 1 = physRtCount := hPhysEq.symm
        let ded := (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
        let physArr := ded.push (packRuntimeInputSurface plan rtSurfs)
        have hDedSz : ded.size = plan.dedicatedRtIdxs.length := by simp [ded]
        have hPhysSz : physArr.size = physRtCount := by
          simp only [physArr, Array.size_push, hDedSz, hPhysEq']
        refine ⟨physArr, hPhysSz, by dsimp only; rw [hPacked']; simp [physArr, ded], fun k hk hkRef => ?_⟩
        by_cases hkDed : k < plan.dedicatedRtIdxs.length
        · have hAt : physArr[k]'(hPhysSz.symm ▸ hk) = rtSurfs.getD (plan.dedicatedRtIdxs[k]'hkDed) #[] := by
            simp only [physArr]
            rw [Array.getElem_push_lt (by omega)]
            simp [ded]
          obtain ⟨hRtK, hRefK, hRefP⟩ := validateDedicatedInputRefsAux_elim hDedOk k hkDed
          have hRtK' : plan.dedicatedRtIdxs[k]'hkDed < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hRtK
          rw [hAt, hRtSurfsAt _ hRtK']
          have hRefP' : match st.inputRefs[k]'hkRef with
              | .graphInput gi =>
                ValidLeafRef (runtimeGraphInputs prog) part i
                  ((runtimeGraphInputs st.slicedProgram)[plan.dedicatedRtIdxs[k]'hkDed]'hRtK) (.graphInput gi)
              | .stageOutput srcStage srcOut =>
                ValidLeafRef (runtimeGraphInputs prog) part i
                  ((runtimeGraphInputs st.slicedProgram)[plan.dedicatedRtIdxs[k]'hkDed]'hRtK) (.stageOutput srcStage srcOut)
              | .staticConst _ _ => False
              | .packed _ _ => False := by
            simp only [Nat.zero_add] at hRefP
            exact hRefP
          cases hR : st.inputRefs[k]'hkRef with
          | graphInput gi =>
            rw [hR] at hRefP'
            exact hLeafOkUnpack (hLeafResolveEq ⟨plan.dedicatedRtIdxs[k]'hkDed, hRtK'⟩ hRtK (.graphInput gi) hRefP')
          | stageOutput srcStage srcOut =>
            rw [hR] at hRefP'
            exact hLeafOkUnpack (hLeafResolveEq ⟨plan.dedicatedRtIdxs[k]'hkDed, hRtK'⟩ hRtK (.stageOutput srcStage srcOut) hRefP')
          | staticConst _ _ => rw [hR] at hRefP'; exact False.elim hRefP'
          | packed _ _ => rw [hR] at hRefP'; exact False.elim hRefP'
        · have hkEq : k = plan.dedicatedRtIdxs.length := by omega
          have hAt : physArr[k]'(hPhysSz.symm ▸ hk) = packRuntimeInputSurface plan rtSurfs := by
            simp only [physArr]
            have hGetEq : (ded.push (packRuntimeInputSurface plan rtSurfs))[k]'(by simp [hDedSz]; omega) =
                (ded.push (packRuntimeInputSurface plan rtSurfs))[ded.size]'(by simp) := by
              congr 1; omega
            rw [hGetEq, Array.getElem_push_eq]
          have hRefAtK : st.inputRefs[k]'hkRef = .packed (surfSpan plan.packedSurfDims) slots := by
            simpa only [hkEq] using hRefPack
          rw [hRefAtK, hAt]
          unfold resolvePackedInputSlots packRuntimeInputSurface
          have hPos' : 0 < surfSpan plan.packedSurfDims := hPos
          have hMod' : surfSpan plan.packedSurfDims % 64 = 0 := hMod
          have hGuardF : (surfSpan plan.packedSurfDims == 0 ||
              surfSpan plan.packedSurfDims % 64 != 0 || slots.isEmpty) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
            exact ⟨⟨by omega, hMod'⟩, hNotEmpty⟩
          simp only [hGuardF, Bool.false_eq_true, ↓reduceIte]
          apply resolvePackedInputSlots_go_eq_blit (rtGraphInps := runtimeGraphInputs prog)
            (part := part) (i := i) (st := st) (stRtInps := runtimeGraphInputs st.slicedProgram)
            plan.packedSlots 0 0 (zeroSurface (surfSpan plan.packedSurfDims)) hSlotsOk
          intro m hm hkSlot
          obtain ⟨hSlotM, hRtM, _, _, hLeafM⟩ := (validatePackedInputSlotsAux_elim hSlotsOk).2 m hm
          have hRtM' : (plan.packedSlots[m]'hm).rtIdx < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hRtM
          have hResM := hLeafResolveEq ⟨(plan.packedSlots[m]'hm).rtIdx, hRtM'⟩ hRtM
            (slots[0 + m]'hkSlot).src hLeafM
          rw [hRtSurfsAt _ hRtM']
          refine ⟨hResM, ?_⟩
          rw [surfaceOf_size_mul_two]
          obtain ⟨hSlRtLt, hSlInpEq⟩ := packRuntimeInputPlan_slot_rtIdx (List.getElem_mem hm)
          have hInpEq : (plan.packedSlots[m]'hm).inp = stDesc.runtimeInputs[(plan.packedSlots[m]'hm).rtIdx]'hRtM' := by
            rw [← hSlInpEq]
            have hListEq : stDesc.runtimeInputs.toList = stDesc.inputs.toList.filter (!·.isStatic) := by
              simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
            have h1 := congrArg (fun l : List DagAneInput => l[(plan.packedSlots[m]'hm).rtIdx]?) hListEq.symm
            rw [List.getElem?_eq_getElem hSlRtLt,
              List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hRtM')] at h1
            exact Option.some.inj h1
          rw [hInpEq]

    obtain ⟨physRtSurfs, hPhysRtSz, hPhysRtDef, hPhysRtMatch⟩ := hPhysRtTarget
    rcases hConstSpec with ⟨hEmpty, hRefSz⟩ | ⟨hNotEmpty, hRefSz, hConst, off, bytes, hRefC, hOffLe, hBytesEq, _, _⟩
    · have hRefSz' : st.inputRefs.size = physRtCount := hRefSz
      have hRes := resolveStageInputs_eq_ofFn
        (constantsBlob := part.constantsBlob)
        (graphInputs := fullDesc.inputSurfaces xs)
        (prevStageOuts := completed) (refs := st.inputRefs)
        (fun j : Fin st.inputRefs.size => physRtSurfs[j.val]'(by omega))
        (fun j => by
          have hjLt : j.val < physRtCount := hRefSz' ▸ j.isLt
          exact hPhysRtMatch j.val hjLt j.isLt)
      rw [hRes]; congr 1
      unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
      have hStListEmpty : stDesc.staticInputs.toList.isEmpty = true := by
        have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmpty
        have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
        simp [hNil]
      simp only [hStListEmpty, ↓reduceIte]
      change Array.ofFn (fun j : Fin st.inputRefs.size => physRtSurfs[j.val]'(by omega)) =
        (let ded := if !plan.isPacked then rtSurfs
          else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
         if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded)
      rw [← hPhysRtDef]
      apply Array.ext (by simp [hRefSz', hPhysRtSz])
      intro k hk1 hk2; simp
    · have hRefSz' : st.inputRefs.size = physRtCount + 1 := hRefSz
      let target : Fin st.inputRefs.size → Machine.Surface UInt16 := fun j =>
        if hj : j.val < physRtCount then
          physRtSurfs[j.val]'(by omega)
        else
          packStaticConstSurface stDesc.staticInputs.toList
      have hRes := resolveStageInputs_eq_ofFn
        (constantsBlob := part.constantsBlob)
        (graphInputs := fullDesc.inputSurfaces xs)
        (prevStageOuts := completed) (refs := st.inputRefs)
        target
        (fun j => by
          by_cases hj : j.val < physRtCount
          · simp only [target, hj, ↓reduceDIte, Fin.getElem_fin]
            exact hPhysRtMatch j.val hj j.isLt
          · have hjEq : j.val = physRtCount := by have := j.isLt; omega
            have hGetC : st.inputRefs[j] = .staticConst off bytes := by
              simpa only [Fin.getElem_fin, hjEq] using hRefC
            rw [hGetC]
            simp only [target, hj, ↓reduceDIte]
            exact ⟨hOffLe, by rw [hBytesEq]; rfl⟩)
      rw [hRes]; congr 1
      unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
      have hStListNotEmpty : stDesc.staticInputs.toList.isEmpty = false := by
        rw [array_toList_isEmpty]; exact hNotEmpty
      simp only [hStListNotEmpty, Bool.false_eq_true, ↓reduceIte]
      change Array.ofFn target =
        (let ded := if !plan.isPacked then rtSurfs
          else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
         if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded).push
          (packStaticConstSurface stDesc.staticInputs.toList)
      rw [← hPhysRtDef]
      apply Array.ext (by simp [hRefSz', hPhysRtSz])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn, target]
      by_cases hk : k < physRtCount
      · simp only [hk, ↓reduceDIte]
        rw [Array.getElem_push_lt (by omega)]
      · have hkEq : k = physRtCount := by simp [hRefSz'] at hk1; omega
        simp only [hk, ↓reduceDIte]
        have hGetEq : (physRtSurfs.push (packStaticConstSurface stDesc.staticInputs.toList))[k]'(by simp [hPhysRtSz]; omega) =
            (physRtSurfs.push (packStaticConstSurface stDesc.staticInputs.toList))[physRtSurfs.size]'(by simp) := by
          congr 1; omega
        rw [hGetEq, Array.getElem_push_eq]

  exact ⟨xsI, hSubInit, hResolve,
    fun j => (hXsSpec j).2.2.1,
    fun j => (hXsSpec j).2.2.2.1,
    fun j => (hXsSpec j).2.2.2.2⟩

end Vane.Proofs
