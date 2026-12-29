module

public import Vane.Spec.FrozenVerifyChain
import all Vane.VerifyChain
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.BackendStripDag
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Proofs.VerifyChain.Validate
public import Vane.Proofs.VerifyChain.DagNorm
import Vane.Proofs.VerifyChain.DagExtract
import Vane.Proofs.VerifyChain.DagSubEnv

public section

/-!
# Per-Stage Concurrent Bridge & Multi-Stage Induction (`Vane.Proofs.VerifyChain.StageBridge`)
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

theorem extractMultiDagAne_components
    {prog : AneProgram} {desc : MultiDagAneDesc}
    (h : extractMultiDagAne? prog = some desc) :
    ∃ (inps : List DagAneInput) (dNodes : List DagAneNode) (envFinal : List (ValueId × TensorDims))
      (outs : List DagAneOutput),
      extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList = some inps ∧
      extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList = some (dNodes, envFinal) ∧
      extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList = some outs ∧
      desc.inputs = inps.toArray ∧
      desc.nodes = dNodes.toArray ∧
      desc.outputs = outs.toArray := by
  unfold extractMultiDagAne? at h
  split at h
  · cases h
  · cases hi : extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
    | none => rw [hi] at h; cases h
    | some inps =>
      rw [hi] at h; dsimp only at h
      split at h
      · cases h
      · cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
        | none => rw [hn] at h; cases h
        | some p =>
          rw [hn] at h; dsimp only at h
          rcases p with ⟨dNodes, envFinal⟩
          cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList with
          | none => rw [ho] at h; cases h
          | some outs =>
            rw [ho] at h; cases h
            exact ⟨inps, dNodes, envFinal, outs, rfl, hn, ho, rfl, rfl, rfl⟩

theorem stage_outputs_dims_match
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc stDesc : MultiDagAneDesc}
    {i : Nat} (hi : i < part.stages.size)
    (hFull : extractMultiDagAne? prog = some fullDesc)
    (hStage : ValidStageFacts prog part fullDesc.staticInputs.toList fullDesc.nodes i hi)
    (hStExt : extractMultiDagAne? part.stages[i].slicedProgram = some stDesc) :
    ∃ hOutSz : part.stages[i].outputs.size = stDesc.outputs.size,
      ∀ (oi : Nat) (hoi : oi < stDesc.outputs.size),
        stDesc.outputs[oi].id = (part.stages[i].outputs[oi]'(hOutSz.symm ▸ hoi)).vid ∧
        shape4DToDims (part.stages[i].outputs[oi]'(hOutSz.symm ▸ hoi)).shape = stDesc.outputs[oi].dims := by
  let st := part.stages[i]
  obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ := extractMultiDagAne_components hFull
  obtain ⟨stInps, stDNodes, stEnvF, stOuts, _, hStNds, hStOuts, _, hStNdsArr, hStOutsArr⟩ :=
    extractMultiDagAne_components hStExt
  obtain ⟨hFullLen, hFullAt⟩ := extractDagNodes_getElem hFullNds
  obtain ⟨hStOutLen, hStOutAt⟩ := extractDagOutputs_getElem hStOuts
  have hStOutSz : st.outputs.size = stDesc.outputs.size := by
    have h1 : stDesc.outputs.size = st.slicedProgram.graph.outputs.size := by
      rw [hStOutsArr, List.size_toArray, hStOutLen, Array.length_toList]
    have h2 : st.slicedProgram.graph.outputs.size = st.outputs.size := by
      rw [hStage.outVidsEq, Array.size_map]
    omega
  refine ⟨hStOutSz, fun oi hoi => ?_⟩
  have hoiS : oi < st.outputs.size := hStOutSz.symm ▸ hoi
  have hoiRaw : oi < st.slicedProgram.graph.outputs.toList.length := by
    rw [Array.length_toList, hStage.outVidsEq, Array.size_map]; exact hoiS
  have hIdEq : stDesc.outputs[oi].id = st.outputs[oi].vid := by
    have hA := hStOutAt oi hoiRaw
    have hB : stDesc.outputs[oi] = stOuts[oi]'(by rw [hStOutLen]; exact hoiRaw) := by
      simp only [hStOutsArr, List.getElem_toArray]
    rw [hB, hA]
    simp only [Array.getElem_toList, hStage.outVidsEq, Array.getElem_map]
    rfl
  refine ⟨hIdEq, ?_⟩
  have hFind := validateStageOutputsAux_elim hStage.outsOk oi hoiS
  obtain ⟨ni, hNiLt, hLoLe, hNiHi, oty, hMemOty, hShape4D⟩ := findNodeOutputShape_elim hFind
  have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
  obtain ⟨outId, outTy, outDims, hNdOuts, hParse, hFullId, hFullDims⟩ := hFullAt ni hNiRaw
  rw [Array.getElem_toList] at hNdOuts
  rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
  rcases hMemOty with ⟨hVidEq, hTyEq⟩
  subst hTyEq
  have hShEq : shape4DToDims st.outputs[oi].shape = outDims :=
    shape4DToDims_eq_of_parseDims4D hShape4D hParse
  obtain ⟨stDesc', _, hStExt', _, _, _, hNodesSlice⟩ := hStage.stDesc
  rw [hStExt] at hStExt'; cases hStExt'
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullLen, Array.length_toList]
  have hStStartEq : st.startIdx = part.stages[i].startIdx := rfl
  have hStEndEq : st.endIdx = part.stages[i].endIdx := rfl
  have hK : ni - st.startIdx < stDesc.nodes.size := by
    rw [hNodesSlice, Array.size_extract, Nat.min_eq_left (hFullNodesSz.symm ▸ hStage.endLeNodes)]
    omega
  have hNodeAtK : stDesc.nodes[ni - st.startIdx]'hK = fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) := by
    have hGet : (fullDesc.nodes.extract st.startIdx st.endIdx)[ni - st.startIdx]'(by
        rw [Array.size_extract, Nat.min_eq_left (hFullNodesSz.symm ▸ hStage.endLeNodes)]; omega) =
        fullDesc.nodes[st.startIdx + (ni - st.startIdx)]'(by omega) := Array.getElem_extract ..
    simp only [hNodesSlice]
    rw [hGet]
    congr 1; omega
  have hFullNdEq : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullLen]; exact hNiRaw) := by
    simp only [hFullNdsArr, List.getElem_toArray]
  have hValidSt := extractMultiDagAne_valid hStExt
  rcases hValidSt with ⟨_, _, _, _, _, _, stEnvF', hStNodesV, hStOutProps⟩
  have hKLen : ni - st.startIdx < stDesc.nodes.toList.length := by simpa using hK
  have hLu1 := dagNodesValid_lookup_at hStNodesV hKLen
  simp only [Array.getElem_toList] at hLu1
  rw [hNodeAtK, hFullNdEq, hFullId, hFullDims] at hLu1
  have hLu2 := (hStOutProps stDesc.outputs[oi] (Array.getElem_mem_toList hoi)).2
  rw [hIdEq, hVidEq] at hLu2
  rw [hLu1] at hLu2
  cases hLu2
  exact hShEq

theorem stage_concurrent_sound
    {st : CompiledStage} {stDesc : MultiDagAneDesc}
    (hHwx : validateStageHwx st = .ok ())
    (hStExt : extractMultiDagAne? st.slicedProgram = some stDesc) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      validateHwx st.compiled.hwx = .ok st.compiled.info ∧
      verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (summary, fps) ∧
      ScratchDepDistFresh fps ∧
      ∀ (xs : stDesc.Inputs),
        (st.aneProgram.stripAxis = 3 →
          ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
            (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (stDesc.needsInputNeNorm = true →
          ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
            (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ∃ (yHwx : Machine.Surface UInt16),
          Machine.runProgram st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xs) = .ok #[yHwx] ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xs) tr = .ok #[yHwx]) ∧
          ∀ (oi : Fin stDesc.outputs.size)
            (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
            (col : Fin stDesc.outputs[oi].dims.w),
            elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
              some (stDesc.eval (extractMultiDagAne_valid hStExt) xs oi ch r col) := by
  obtain ⟨hValHwx, summary, fps, hFp, hFresh, hBranch⟩ := validateStageHwx_elim hHwx
  refine ⟨summary, fps, hValHwx, hFp, hFresh, fun xs hNonNaN hNorm => ?_⟩
  have hSeq : ∃ yHwx,
      Machine.runProgram st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin stDesc.outputs.size)
        (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
        (col : Fin stDesc.outputs[oi].dims.w),
        elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
          some (stDesc.eval (extractMultiDagAne_valid hStExt) xs oi ch r col) := by
    rcases hBranch with ⟨_, hMulti⟩ | ⟨_, _, hStrip⟩ | ⟨hAx3, _, hWStrip⟩
    · exact validateMultiDagHwx_sound st.slicedProgram st.compiled.hwx st.compiled.info true stDesc hStExt hMulti xs hNorm
    · exact validateMultiStripDagHwx_sound st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true stDesc hStExt hStrip xs
    · exact validateWStripDagHwx_sound st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true stDesc hStExt hWStrip xs (hNonNaN hAx3)
  obtain ⟨yHwx, hRun, hElems⟩ := hSeq
  exact ⟨yHwx, hRun, fun tr stEnd hTr hDone =>
    runProgramConcurrent_eq_runProgram st.compiled.hwx st.compiled.info summary fps
      (stDesc.hwxInputSurfaces xs) #[yHwx] hFp hRun tr stEnd hTr hDone, hElems⟩

theorem resolvePackedInputSlots_go_eq_blit
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {stRtInps : Array (ValueId × String × TensorType)}
    {graphInputs : Array (Machine.Surface UInt16)}
    {prevStageOuts : Array (Array (Machine.Surface UInt16))}
    {physBytes : Nat} {slots : Array StageInputSlot}
    {rtSurfs : Array (Machine.Surface UInt16)} :
    ∀ (planSlots : List PackedRuntimeSlot) (k prevEnd : Nat) (acc : Machine.Surface UInt16),
      validatePackedInputSlotsAux rtGraphInps part i st stRtInps physBytes slots planSlots k prevEnd = .ok () →
      (∀ (m : Nat) (hm : m < planSlots.length) (hk : k + m < slots.size),
        resolveStageInputLeaf graphInputs prevStageOuts (slots[k + m]'hk).src =
          .ok (rtSurfs.getD (planSlots[m]'hm).rtIdx #[]) ∧
        (rtSurfs.getD (planSlots[m]'hm).rtIdx #[]).size * 2 = surfSpan (planSlots[m]'hm).inp.dims) →
      resolvePackedInputSlots.go graphInputs prevStageOuts physBytes slots k prevEnd acc =
        .ok (blitSurfaceSlots acc (planSlots.map fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])))
  | [], k, prevEnd, acc, hVal, _ => by
    unfold validatePackedInputSlotsAux guardChain at hVal
    split at hVal
    · rename_i hEq
      have hK : k = slots.size := beq_iff_eq.mp hEq
      unfold resolvePackedInputSlots.go
      simp only [hK, Nat.lt_irrefl, ↓reduceDIte]
      rfl
    · cases hVal
  | psl :: rest, k, prevEnd, acc, hVal, hLeaf => by
    unfold validatePackedInputSlotsAux at hVal
    split at hVal
    · rename_i hSlot
      split at hVal
      · rename_i hRt
        refine eb_guard_beq hVal fun hOff h1 => eb_guard_beq h1 fun hBytes h2 =>
          eb_guard h2 fun hBounds h3 => eb_ok h3 fun ⟨⟩ _ hRest => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBounds
        rcases hBounds with ⟨⟨hMod, hMono⟩, hBound⟩
        obtain ⟨hRes0, hSz0⟩ := hLeaf 0 (Nat.zero_lt_succ _) (by simpa using hSlot)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hRes0 hSz0
        unfold resolvePackedInputSlots.go
        simp only [hSlot, ↓reduceDIte]
        have hBadF : ((slots[k]'hSlot).offsetBytes % 64 != 0 ||
            prevEnd > (slots[k]'hSlot).offsetBytes ||
            (slots[k]'hSlot).offsetBytes + (slots[k]'hSlot).byteSize > physBytes) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
          exact ⟨⟨hMod, by omega⟩, by omega⟩
        simp only [hBadF, Bool.false_eq_true, ↓reduceIte, hRes0]
        have hSzNeF : ((rtSurfs.getD psl.rtIdx #[]).size * 2 != (slots[k]'hSlot).byteSize) = false := by
          rw [bne_eq_false_iff_eq, hSz0, hBytes]
        simp only [hSzNeF, Bool.false_eq_true, ↓reduceIte]
        have hRec := resolvePackedInputSlots_go_eq_blit rest (k + 1)
          ((slots[k]'hSlot).offsetBytes + (slots[k]'hSlot).byteSize)
          (writeSurfaceSlice acc ((slots[k]'hSlot).offsetBytes / 2) (rtSurfs.getD psl.rtIdx #[]))
          hRest (fun m hm hk => by
            simpa only [Nat.add_succ, Nat.succ_add, List.getElem_cons_succ] using
              hLeaf (m + 1) (Nat.succ_lt_succ hm) (by omega))
        rw [hRec, hOff]; rfl
      · cases hVal
    · cases hVal

theorem surfaceOf_size_mul_two (d : TensorDims) (t : Tensor UInt16 d) :
    (surfaceOf d t).size * 2 = surfSpan d := by
  have hSz : (surfaceOf d t).size = surfSpan d / 2 := by
    unfold surfaceOf surfSpan; simp only [Array.size_ofFn]
  have hEven : surfSpan d % 2 = 0 := by
    unfold surfSpan surfPlane surfRow
    have h64 : alignUp (2 * d.w) 64 % 64 = 0 := by
      unfold alignUp
      have h64nz : (64 == 0) = false := rfl
      rw [h64nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : 2 * d.w % 64 = 0
      · have hb : (2 * d.w % 64 == 0) = true := beq_iff_eq.mpr h0
        rw [hb]; simp only [↓reduceIte]; exact h0
      · have hb : (2 * d.w % 64 == 0) = false := beq_false_of_ne h0
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have h2 : alignUp (2 * d.w) 64 % 2 = 0 := by omega
    rw [Nat.mul_mod, Nat.mul_mod d.h, h2]
    simp
  rw [hSz]; omega

theorem resolveStageInputs_eq_ofFn
    {constantsBlob : ByteArray}
    {graphInputs : Array (Machine.Surface UInt16)}
    {prevStageOuts : Array (Array (Machine.Surface UInt16))}
    {refs : Array StageInputRef}
    (target : (j : Fin refs.size) → Machine.Surface UInt16)
    (hMatch : ∀ j : Fin refs.size,
      match refs[j] with
      | .graphInput gi => graphInputs[gi]? = some (target j)
      | .stageOutput srcStage srcOut =>
        prevStageOuts[srcStage]?.bind (·[srcOut]?) = some (target j)
      | .staticConst off bytes =>
        off + bytes ≤ constantsBlob.size ∧
        decodeBytesToSurface (constantsBlob.extract off (off + bytes)) = target j
      | .packed physBytes slots =>
        resolvePackedInputSlots graphInputs prevStageOuts physBytes slots = .ok (target j)) :
    resolveStageInputs constantsBlob graphInputs prevStageOuts refs = .ok (Array.ofFn target) := by
  unfold resolveStageInputs
  have hGo : ∀ (rem j : Nat) (acc : Array (Machine.Surface UInt16)),
      rem = refs.size - j → (hjLe : j ≤ refs.size) →
      (hAccSz : acc.size = j) →
      (∀ (k : Nat) (hk : k < j), acc[k]'(by omega) = target ⟨k, by omega⟩) →
      resolveStageInputs.go constantsBlob graphInputs prevStageOuts refs j acc = .ok (Array.ofFn target) := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjEq : j = refs.size := by omega
      unfold resolveStageInputs.go
      simp only [hjEq, Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq]
      apply Array.ext (by simp [hAccSz, hjEq])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn]
      exact hAccEq k (by omega)
    | succ r ih =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjLt : j < refs.size := by omega
      unfold resolveStageInputs.go
      simp only [hjLt, ↓reduceDIte]
      have hM := hMatch ⟨j, hjLt⟩
      simp only [Fin.getElem_fin] at hM
      have hrem' : r = refs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      have hPushEq : ∀ (k : Nat) (hk : k < j + 1),
          (acc.push (target ⟨j, hjLt⟩))[k]'(by simp [hAccSz]; omega) = target ⟨k, by omega⟩ := by
        intro k hk
        by_cases hkj : k < j
        · rw [Array.getElem_push_lt (by omega)]; exact hAccEq k hkj
        · have hkEq : k = j := by omega
          subst hkEq
          simpa only [hAccSz] using Array.getElem_push_eq (xs := acc) (x := target ⟨k, hjLt⟩)
      cases hRef : refs[j] with
      | graphInput gi =>
        rw [hRef] at hM; dsimp only at hM ⊢; rw [hM]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
      | stageOutput srcStage srcOut =>
        rw [hRef] at hM; dsimp only at hM ⊢; rw [hM]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
      | staticConst off bytes =>
        rw [hRef] at hM; dsimp only at hM ⊢
        rcases hM with ⟨hLe, hDec⟩
        simp only [hLe, ↓reduceIte, hDec]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
      | packed physBytes slots =>
        rw [hRef] at hM; dsimp only at hM ⊢; rw [hM]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
  exact hGo refs.size 0 (Array.mkEmpty refs.size) (Nat.sub_zero _) (Nat.zero_le _) rfl
    (fun k hk => absurd hk (Nat.not_lt_zero _))

theorem collectChainOutputs_eq_ofFn
    {stageOuts : Array (Array (Machine.Surface UInt16))}
    {outRefs : Array ChainOutputRef}
    (target : (j : Fin outRefs.size) → Machine.Surface UInt16)
    (hMatch : ∀ j : Fin outRefs.size,
      stageOuts[outRefs[j].stageIdx]?.bind (·[outRefs[j].outputIdx]?) = some (target j)) :
    collectChainOutputs stageOuts outRefs = .ok (Array.ofFn target) := by
  unfold collectChainOutputs
  have hGo : ∀ (rem j : Nat) (acc : Array (Machine.Surface UInt16)),
      rem = outRefs.size - j → (hjLe : j ≤ outRefs.size) →
      (hAccSz : acc.size = j) →
      (∀ (k : Nat) (hk : k < j), acc[k]'(by omega) = target ⟨k, by omega⟩) →
      collectChainOutputs.go stageOuts outRefs j acc = .ok (Array.ofFn target) := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjEq : j = outRefs.size := by omega
      unfold collectChainOutputs.go
      simp only [hjEq, Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq]
      apply Array.ext (by simp [hAccSz, hjEq])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn]
      exact hAccEq k (by omega)
    | succ r ih =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjLt : j < outRefs.size := by omega
      unfold collectChainOutputs.go
      simp only [hjLt, ↓reduceDIte]
      have hM := hMatch ⟨j, hjLt⟩
      simp only [Fin.getElem_fin] at hM
      rw [hM]
      have hrem' : r = outRefs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      refine ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) fun k hk => ?_
      by_cases hkj : k < j
      · rw [Array.getElem_push_lt (by omega)]; exact hAccEq k hkj
      · have hkEq : k = j := by omega
        subst hkEq
        simpa only [hAccSz] using Array.getElem_push_eq (xs := acc) (x := target ⟨k, hjLt⟩)
  exact hGo outRefs.size 0 (Array.mkEmpty outRefs.size) (Nat.sub_zero _) (Nat.zero_le _) rfl
    (fun k hk => absurd hk (Nat.not_lt_zero _))

theorem stage_bounds_prefix
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFacts : ValidChainFacts prog part fullDesc) :
    ∀ (s i : Nat) (hs : s < part.stages.size) (hi : i < part.stages.size),
      s < i → part.stages[s].endIdx ≤ part.stages[i].startIdx := by
  intro s i hs hi hsi
  induction i with
  | zero => cases hsi
  | succ m ih =>
    have hmLt : m < part.stages.size := by omega
    have hContig := (hFacts.stagesOk m hmLt).contiguous hi
    by_cases hsm : s = m
    · subst hsm; exact Nat.le_of_eq hContig
    · have hLtM : s < m := by omega
      have hLe := ih hmLt hLtM
      have hStartLt := (hFacts.stagesOk m hmLt).startLtEnd
      omega

theorem list_take_add_extract {α : Type} (a : Array α) {lo hi : Nat}
    (hLoHi : lo ≤ hi) (hHiLe : hi ≤ a.size) :
    a.toList.take hi = a.toList.take lo ++ (a.extract lo hi).toList := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hHiLe]; omega
  · intro idx h1 h2
    simp only [List.getElem_take, Array.getElem_toList]
    by_cases hlt : idx < lo
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take, Array.getElem_toList]
    · have hLenTake : (a.toList.take lo).length = lo := by simp; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hLenTake, Array.getElem_toList, Array.getElem_extract]
      congr 1; omega

theorem array_any_false_elim {α : Type} {a : Array α} {p : α → Bool}
    (h : a.any p = false) {i : Nat} (hi : i < a.size) : p a[i] = false := by
  cases hp : p a[i] with
  | false => rfl
  | true =>
    have hT : a.any p = true := Array.any_iff_exists.mpr ⟨i, hi, Nat.zero_le _, hi, hp⟩
    rw [hT] at h; cases h

theorem array_any_true_of_elem {α : Type} {a : Array α} {p : α → Bool}
    {i : Nat} (hi : i < a.size) (hp : p a[i] = true) : a.any p = true :=
  Array.any_iff_exists.mpr ⟨i, hi, Nat.zero_le _, hi, hp⟩

/-- Stage-prefix invariant maintained across `runChainStagesConcurrent`:
    every completed stage `s < i` has unpacked output surfaces equal to `surfaceOf d t`
    where `t` is the exact tensor bound to `o.vid` in the full program's `fullVEnvFinal`,
    and is unconditionally `neNorm`-normalized whenever `chainNeedsInputNeNorm part = false`. -/
@[expose]
def ChainPrefixInv
    (part : PartitionedProgram)
    (fullVEnvFinal : DagEnv)
    (completed : Array (Array (Machine.Surface UInt16)))
    (i : Nat) : Prop :=
  ∃ hSz : completed.size = i,
    ∀ (s : Nat) (hs : s < i) (hsP : s < part.stages.size),
      ∃ hOutSz : (completed[s]'(hSz.symm ▸ hs)).size = part.stages[s].outputs.size,
        ∀ (oi : Nat) (hoi : oi < part.stages[s].outputs.size),
          let o := part.stages[s].outputs[oi]
          let d := shape4DToDims o.shape
          ∃ t : Tensor UInt16 d,
            lookupDagVal fullVEnvFinal o.vid = some ⟨d, t⟩ ∧
            (completed[s]'(hSz.symm ▸ hs))[oi]'(hOutSz.symm ▸ hoi) = surfaceOf d t ∧
            TensorAllP (fun u => neNorm u = u) d t

end Vane.Proofs
